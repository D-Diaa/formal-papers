module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.Module.PUnit

/-!
# Obstruction Theory, Mapping Cone Acyclicity, and Truncation Towers

Reusable Layer 3 homological obstruction theory, mapping cone acyclicity, contracting homotopies,
universal-coefficient transfer, inductive Whitehead surjectivity, and truncated unit/isomorphism
lifting over arbitrary rings and categories.

## Main declarations

- **Complexes, homology & mapping cones**: `LinearMap.GradedHomology`,
  `LinearMap.GradedHomology.mk`, `LinearMap.GradedHomology.mk_def`,
  `LinearMap.GradedHomology.mk_apply`, `LinearMap.GradedHomology.mk_surjective`,
  `LinearMap.GradedHomology.mk_eq_zero_iff`, `LinearMap.GradedHomology.mk_eq_mk_iff`,
  `LinearMap.subsingleton_gradedHomology_iff`, `LinearMap.gradedHomologyMap`,
  `LinearMap.gradedHomologyMap_def`, `LinearMap.gradedHomologyMap_mk`,
  `LinearMap.gradedHomologyMap_id`, `LinearMap.gradedHomologyMap_comp`,
  `LinearMap.gradedHomologyMap_comp_gradedHomologyMap`,
  `LinearMap.gradedHomologyMap_injective_iff`, `LinearMap.gradedHomologyMap_surjective_iff`,
  `LinearMap.mappingConeObj`, `LinearMap.mappingConeDiff`, `LinearMap.mappingConeDiff_def`,
  `LinearMap.mappingConeDiff_sub_one_apply`, `LinearMap.mappingConeDiff_of_ne`,
  `LinearMap.mappingConeDiff_comp_self`, `LinearMap.subsingleton_mappingConeHomology_iff`.
- **Homotopies, transfer, obstruction towers & units**:
  `LinearMap.subsingleton_gradedHomology_of_contractingHomotopy`,
  `LinearMap.exists_contractingHomotopy_of_boundedBelow_splitting`,
  `LinearMap.exists_contractingHomotopy_of_boundedBelow_projective`, `LinearMap.rTensorDiff`,
  `LinearMap.rTensorDiff_def`, `LinearMap.rTensorDiff_tmul`, `LinearMap.rTensorDiff_comp_self`,
  `LinearMap.subsingleton_rTensor_gradedHomology_of_contractingHomotopy`,
  `LinearMap.exists_hasNextExtension_iff_homologyClass_eq_zero`,
  `LinearMap.exists_hasNextExtension_of_subsingleton_homology`,
  `LinearMap.surjective_of_mappingCone_obstruction_tower`,
  `IsIdempotentElem.mul_eq_self_of_surjective_mul`,
  `IsIdempotentElem.self_mul_eq_self_of_surjective_mul_right`,
  `IsIdempotentElem.eq_one_of_surjective_mul`, `isUnit_iff_map_isUnit_of_surjective_mul`,
  `isUnit_iff_map_isUnit_of_surjective_mul_right`,
  `CategoryTheory.isIso_iff_map_isIso_of_surjective_comp`,
  `CategoryTheory.isIso_iff_map_isIso_of_surjective_comp_right`.
- **Witnesses**: `LinearMap.mappingCone_twoTerm_int_witness`,
  `LinearMap.mappingCone_mulTwo_obstruction_sharpness_witness`,
  `isUnit_zmodFour_to_zmodTwo_witness`, `not_isUnit_int_to_zmodTwo_sharpness_witness`.
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

/-! ### `ℤ`-graded chain complexes of `R`-modules and homology -/

section IdxEquiv

private def idxEquiv (R : Type*) [Ring R] (F : ℤ → Type*) [∀ i, AddCommGroup (F i)]
    [∀ i, Module R (F i)] {a b : ℤ} (h : a = b) : F a ≃ₗ[R] F b := h ▸ LinearEquiv.refl R (F a)

private theorem idxEquiv_rfl (R : Type*) [Ring R] (F : ℤ → Type*) [∀ i, AddCommGroup (F i)]
    [∀ i, Module R (F i)] (a : ℤ) (x : F a) : idxEquiv R F (rfl : a = a) x = x := rfl

private theorem idxEquiv_trans (R : Type*) [Ring R] (F : ℤ → Type*) [∀ i, AddCommGroup (F i)]
    [∀ i, Module R (F i)] {a b c : ℤ} (hab : a = b) (hbc : b = c) (x : F a) :
    idxEquiv R F hbc (idxEquiv R F hab x) = idxEquiv R F (hab.trans hbc) x := by subst hab hbc; rfl

private theorem idxEquiv_eq_rec (R : Type*) [Ring R] (F : ℤ → Type*) [∀ i, AddCommGroup (F i)]
    [∀ i, Module R (F i)] {a b : ℤ} (h : a = b) (x : F a) :
    (h ▸ x) = idxEquiv R F h x := by subst h; rfl

private theorem d_idxEquiv_left {R : Type*} [Ring R] {C : ℤ → Type*} [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] (d : ∀ i j : ℤ, C i →ₗ[R] C j) {a b j : ℤ} (h : a = b) (x : C a) :
    d b j (idxEquiv R C h x) = d a j x := by subst h; rfl

private theorem d_idxEquiv_right {R : Type*} [Ring R] {C : ℤ → Type*} [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] (d : ∀ i j : ℤ, C i →ₗ[R] C j) {i a b : ℤ} (h : a = b) (x : C i) :
    idxEquiv R C h (d i a x) = d i b x := by subst h; rfl

private theorem d_idxEquiv_both {R : Type*} [Ring R] {C : ℤ → Type*} [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (C i)] (d : ∀ i j : ℤ, C i →ₗ[R] C j) {a b c e : ℤ} (h₁ : a = b) (h₂ : c = e)
    (x : C a) : d b e (idxEquiv R C h₁ x) = idxEquiv R C h₂ (d a c x) := by subst h₁ h₂; rfl

private theorem familyMap_idxEquiv {R : Type*} [Ring R] {C D : ℤ → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, AddCommGroup (D i)]
    [∀ i, Module R (D i)] (f : ∀ i, C i →ₗ[R] D i) {a b : ℤ} (h : a = b) (x : C a) :
    f b (idxEquiv R C h x) = idxEquiv R D h (f a x) := by subst h; rfl

private theorem diff_comp_diff_eq_zero {R : Type*} [Ring R] {C : ℤ → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) {i j k : ℤ} (hij : j = i - 1)
    (hjk : k = j - 1) (x : C i) : d j k (d i j x) = 0 :=
  have hi : i = j + 1 := by omega
  by subst hi hjk; exact LinearMap.congr_fun (hd j) x

end IdxEquiv

section GradedHomology

variable {R : Type*} [Ring R] {C : ℤ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

/-- Degree-`i` homology `ker(d_{i, i-1}) ⧸ im(d_{i+1, i})` of a `ℤ`-graded chain complex. -/
abbrev GradedHomology (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (_hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) : Type _ :=
  LinearMap.ker (d i (i - 1)) ⧸
    (LinearMap.range (d (i + 1) i)).comap (LinearMap.ker (d i (i - 1))).subtype

/-- Canonical `R`-linear quotient map sending a degree-`i` cycle to its homology class. -/
def GradedHomology.mk (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) :
    LinearMap.ker (d i (i - 1)) →ₗ[R] GradedHomology d hd i :=
  ((LinearMap.range (d (i + 1) i)).comap (LinearMap.ker (d i (i - 1))).subtype).mkQ

theorem GradedHomology.mk_def (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) : GradedHomology.mk d hd i =
      ((LinearMap.range (d (i + 1) i)).comap (LinearMap.ker (d i (i - 1))).subtype).mkQ := rfl

@[grind =] theorem GradedHomology.mk_apply (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) (z : LinearMap.ker (d i (i - 1))) :
    GradedHomology.mk d hd i z = Submodule.Quotient.mk z := rfl

theorem GradedHomology.mk_surjective (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) :
    Function.Surjective (GradedHomology.mk d hd i) := Submodule.mkQ_surjective _

@[simp, grind =] theorem GradedHomology.mk_eq_zero_iff (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) (z : LinearMap.ker (d i (i - 1))) :
    GradedHomology.mk d hd i z = 0 ↔ (z : C i) ∈ LinearMap.range (d (i + 1) i) := by
  rw [GradedHomology.mk_apply, Submodule.Quotient.mk_eq_zero]; rfl

theorem GradedHomology.mk_eq_mk_iff (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ)
    (z₁ z₂ : LinearMap.ker (d i (i - 1))) : GradedHomology.mk d hd i z₁ =
      GradedHomology.mk d hd i z₂ ↔ (z₁ : C i) - (z₂ : C i) ∈ LinearMap.range (d (i + 1) i) := by
  rw [← sub_eq_zero, ← map_sub, GradedHomology.mk_eq_zero_iff, Submodule.coe_sub]

/-- Degree-`i` homology of `(C, d)` is subsingleton iff every degree-`i` cycle is a boundary. -/
theorem subsingleton_gradedHomology_iff (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) :
    Subsingleton (GradedHomology d hd i) ↔
      LinearMap.ker (d i (i - 1)) ≤ LinearMap.range (d (i + 1) i) := by
  refine ⟨fun _ z hz ↦ (GradedHomology.mk_eq_zero_iff d hd i ⟨z, hz⟩).mp (Subsingleton.elim _ _),
    fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨z₁, rfl⟩ := GradedHomology.mk_surjective d hd i a
  obtain ⟨z₂, rfl⟩ := GradedHomology.mk_surjective d hd i b
  rw [GradedHomology.mk_eq_mk_iff]; exact h (z₁ - z₂).2

end GradedHomology

section GradedHomologyMap

variable {R : Type*} [Ring R]
  {C : ℤ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
  {D : ℤ → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]
  (dC : ∀ i j : ℤ, C i →ₗ[R] C j) (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i)

/-- The `R`-linear map on degree-`i` homology induced by a chain map `f : C → D`. -/
def gradedHomologyMap (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1))) (i : ℤ) :
    GradedHomology dC hdC i →ₗ[R] GradedHomology dD hdD i :=
  ((LinearMap.range (dC (i + 1) i)).comap (LinearMap.ker (dC i (i - 1))).subtype).mapQ
    ((LinearMap.range (dD (i + 1) i)).comap (LinearMap.ker (dD i (i - 1))).subtype)
    ((f i).restrict fun z hz ↦ by
      simpa [LinearMap.mem_ker.mp hz] using LinearMap.congr_fun (hf i) z)
    (by
      rintro z ⟨w, hw⟩; refine ⟨f (i + 1) w, ?_⟩
      have h1 : i + 1 - 1 = i := by omega
      have hc := LinearMap.congr_fun (hf (i + 1)) w; simp only [LinearMap.comp_apply] at hc
      generalize i + 1 - 1 = k at *; subst h1; rw [hc, hw]; rfl)

theorem gradedHomologyMap_def (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1))) (i : ℤ) :
    gradedHomologyMap dC dD f hdC hdD hf i =
      ((LinearMap.range (dC (i + 1) i)).comap (LinearMap.ker (dC i (i - 1))).subtype).mapQ
        ((LinearMap.range (dD (i + 1) i)).comap (LinearMap.ker (dD i (i - 1))).subtype)
        ((f i).restrict fun z hz ↦ by
          simpa [LinearMap.mem_ker.mp hz] using LinearMap.congr_fun (hf i) z)
        (by
          rintro z ⟨w, hw⟩; refine ⟨f (i + 1) w, ?_⟩
          have h1 : i + 1 - 1 = i := by omega
          have hc := LinearMap.congr_fun (hf (i + 1)) w; simp only [LinearMap.comp_apply] at hc
          generalize i + 1 - 1 = k at *; subst h1; rw [hc, hw]; rfl) := rfl

@[simp, grind =] theorem gradedHomologyMap_mk
    (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1)))
    (i : ℤ) (z : LinearMap.ker (dC i (i - 1))) :
    gradedHomologyMap dC dD f hdC hdD hf i (GradedHomology.mk dC hdC i z) =
      GradedHomology.mk dD hdD i ⟨f i z, by
        simpa [LinearMap.mem_ker.mp z.2] using LinearMap.congr_fun (hf i) z.1⟩ := rfl

@[simp] theorem gradedHomologyMap_id (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (i : ℤ) : gradedHomologyMap dC dC (fun _ ↦ LinearMap.id) hdC hdC (fun _ ↦ rfl) i =
      LinearMap.id := by ext z; rfl

theorem gradedHomologyMap_injective_iff (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1))) (i : ℤ) :
    Function.Injective (gradedHomologyMap dC dD f hdC hdD hf i) ↔
      ∀ x ∈ LinearMap.ker (dC i (i - 1)),
        f i x ∈ LinearMap.range (dD (i + 1) i) → x ∈ LinearMap.range (dC (i + 1) i) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; refine ⟨fun h x hx hfx ↦ ?_, fun h c hc ↦ ?_⟩
  · have hz := h (GradedHomology.mk dC hdC i ⟨x, hx⟩) (by
      rw [LinearMap.mem_ker, gradedHomologyMap_mk, GradedHomology.mk_eq_zero_iff]; exact hfx)
    rwa [GradedHomology.mk_eq_zero_iff] at hz
  · obtain ⟨z, rfl⟩ := GradedHomology.mk_surjective dC hdC i c
    simp only [LinearMap.mem_ker, gradedHomologyMap_mk, GradedHomology.mk_eq_zero_iff] at hc ⊢
    exact h z.1 z.2 hc

theorem gradedHomologyMap_surjective_iff (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1))) (i : ℤ) :
    Function.Surjective (gradedHomologyMap dC dD f hdC hdD hf i) ↔
      ∀ y ∈ LinearMap.ker (dD i (i - 1)),
        ∃ x ∈ LinearMap.ker (dC i (i - 1)), y - f i x ∈ LinearMap.range (dD (i + 1) i) := by
  refine ⟨fun h y hy ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (GradedHomology.mk dD hdD i ⟨y, hy⟩)
    obtain ⟨z, rfl⟩ := GradedHomology.mk_surjective dC hdC i c
    rw [gradedHomologyMap_mk, eq_comm, GradedHomology.mk_eq_mk_iff] at hc; exact ⟨z.1, z.2, hc⟩
  · obtain ⟨y, rfl⟩ := GradedHomology.mk_surjective dD hdD i c
    obtain ⟨x, hx, hyfx⟩ := h y.1 y.2; refine ⟨GradedHomology.mk dC hdC i ⟨x, hx⟩, ?_⟩
    rw [gradedHomologyMap_mk, GradedHomology.mk_eq_mk_iff]
    simpa [neg_sub] using Submodule.neg_mem _ hyfx

/-- Functoriality of `gradedHomologyMap` with respect to composition of chain maps. -/
theorem gradedHomologyMap_comp {E : ℤ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    (dE : ∀ i j : ℤ, E i →ₗ[R] E j) (g : ∀ i, D i →ₗ[R] E i)
    (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hdE : ∀ i, (dE i (i - 1)).comp (dE (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1)))
    (hg : ∀ i, (dE i (i - 1)).comp (g i) = (g (i - 1)).comp (dD i (i - 1))) (i : ℤ) :
    gradedHomologyMap dC dE (fun k ↦ (g k).comp (f k)) hdC hdE (fun k ↦ by
        rw [← LinearMap.comp_assoc, hg k, LinearMap.comp_assoc, hf k, ← LinearMap.comp_assoc]) i =
      (gradedHomologyMap dD dE g hdD hdE hg i).comp (gradedHomologyMap dC dD f hdC hdD hf i) := by
  ext z; rfl

@[simp] theorem gradedHomologyMap_comp_gradedHomologyMap {E : ℤ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] (dE : ∀ i j : ℤ, E i →ₗ[R] E j)
    (g : ∀ i, D i →ₗ[R] E i) (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hdE : ∀ i, (dE i (i - 1)).comp (dE (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1)))
    (hg : ∀ i, (dE i (i - 1)).comp (g i) = (g (i - 1)).comp (dD i (i - 1))) (i : ℤ) :
    (gradedHomologyMap dD dE g hdD hdE hg i).comp (gradedHomologyMap dC dD f hdC hdD hf i) =
      gradedHomologyMap dC dE (fun k ↦ (g k).comp (f k)) hdC hdE (fun k ↦ by
        rw [← LinearMap.comp_assoc, hg k, LinearMap.comp_assoc, hf k, ← LinearMap.comp_assoc]) i :=
  (gradedHomologyMap_comp dC dD f dE g hdC hdD hdE hf hg i).symm

end GradedHomologyMap

/-! ### Algebraic mapping cones on `ℤ`-graded chain complexes -/

section MappingCone

variable {R : Type*} [Ring R]
  {C : ℤ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
  {D : ℤ → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]

/-- Degree-`i` object `C (i - 1) × D i` of the algebraic mapping cone of a chain map `C → D`. -/
abbrev mappingConeObj (C D : ℤ → Type*) (i : ℤ) : Type _ := C (i - 1) × D i

/-- Differential of the algebraic mapping cone of `f : C → D`. -/
def mappingConeDiff (dC : ∀ i j : ℤ, C i →ₗ[R] C j) (dD : ∀ i j : ℤ, D i →ₗ[R] D j)
    (f : ∀ i, C i →ₗ[R] D i) (i j : ℤ) : mappingConeObj C D i →ₗ[R] mappingConeObj C D j :=
  if h : j = i - 1 then
    Eq.mpr (congrArg (fun k ↦ mappingConeObj C D i →ₗ[R] mappingConeObj C D k) h)
      ((((-dC (i - 1) (i - 1 - 1)).comp (LinearMap.fst R (C (i - 1)) (D i))).prod
        ((f (i - 1)).coprod (dD i (i - 1)))) :
          mappingConeObj C D i →ₗ[R] mappingConeObj C D (i - 1))
  else 0

theorem mappingConeDiff_def (dC : ∀ i j : ℤ, C i →ₗ[R] C j) (dD : ∀ i j : ℤ, D i →ₗ[R] D j)
    (f : ∀ i, C i →ₗ[R] D i) (i j : ℤ) : mappingConeDiff dC dD f i j = if h : j = i - 1 then
      Eq.mpr (congrArg (fun k ↦ mappingConeObj C D i →ₗ[R] mappingConeObj C D k) h)
        ((((-dC (i - 1) (i - 1 - 1)).comp (LinearMap.fst R (C (i - 1)) (D i))).prod
          ((f (i - 1)).coprod (dD i (i - 1)))) :
            mappingConeObj C D i →ₗ[R] mappingConeObj C D (i - 1)) else 0 := rfl

@[simp, grind =] theorem mappingConeDiff_sub_one_apply (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i) (i : ℤ) (x : C (i - 1)) (y : D i) :
    mappingConeDiff dC dD f i (i - 1) (x, y) =
      (-dC (i - 1) (i - 1 - 1) x, f (i - 1) x + dD i (i - 1) y) := by simp [mappingConeDiff]

@[simp] theorem mappingConeDiff_of_ne (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i) {i j : ℤ} (h : j ≠ i - 1) :
    mappingConeDiff dC dD f i j = 0 := by simp [mappingConeDiff, h]

private theorem mappingConeDiff_eq_apply (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i) {i j : ℤ} (h : j = i - 1)
    (x : C (i - 1)) (y : D i) : mappingConeDiff dC dD f i j (x, y) =
      (idxEquiv R C (by omega : i - 1 - 1 = j - 1) (-dC (i - 1) (i - 1 - 1) x),
        idxEquiv R D h.symm (f (i - 1) x + dD i (i - 1) y)) := by subst h; simp [idxEquiv_rfl]

private theorem mappingConeDiff_succ_apply (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i) (i : ℤ) (a : C i) (b : D (i + 1)) :
    mappingConeDiff dC dD f (i + 1) i (idxEquiv R C (by omega) a, b) =
      (-dC i (i - 1) a, f i a + dD (i + 1) i b) := by
  have h : i = i + 1 - 1 := by omega
  rw [mappingConeDiff_eq_apply dC dD f h]; apply Prod.ext
  · rw [d_idxEquiv_both dC h (by omega : i - 1 = i + 1 - 1 - 1), ← map_neg, idxEquiv_trans,
      idxEquiv_rfl]
  · rw [familyMap_idxEquiv f h a, ← d_idxEquiv_right dD h b, ← map_add, idxEquiv_trans,
      idxEquiv_rfl]

private theorem mem_range_mappingConeDiff_iff (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i) (i : ℤ) (x : C (i - 1)) (y : D i) :
    (x, y) ∈ LinearMap.range (mappingConeDiff dC dD f (i + 1) i) ↔
      ∃ (a : C i) (b : D (i + 1)), -dC i (i - 1) a = x ∧ f i a + dD (i + 1) i b = y := by
  constructor
  · rintro ⟨⟨a', b⟩, hab⟩; let a : C i := idxEquiv R C (by omega) a'
    have ha' : idxEquiv R C (by omega : i = i + 1 - 1) a = a' := by
      rw [idxEquiv_trans, idxEquiv_rfl]
    rw [← ha', mappingConeDiff_succ_apply] at hab
    exact ⟨a, b, congrArg Prod.fst hab, congrArg Prod.snd hab⟩
  · rintro ⟨a, b, hax, hay⟩; exact ⟨(idxEquiv R C (by omega) a, b), by
      rw [mappingConeDiff_succ_apply, hax, hay]⟩

private theorem mappingConeDiff_comp_self_of_eq (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i)
    (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1)))
    {k i j : ℤ} (hki : i = k - 1) (hij : j = i - 1) :
    (mappingConeDiff dC dD f i j).comp (mappingConeDiff dC dD f k i) = 0 := by
  subst hki hij; refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
  · simp only [LinearMap.comp_apply, mappingConeDiff_sub_one_apply, LinearMap.zero_apply,
      Prod.fst_zero, map_neg, neg_neg]; exact diff_comp_diff_eq_zero dC hdC rfl rfl x
  · simp only [LinearMap.comp_apply, mappingConeDiff_sub_one_apply, LinearMap.zero_apply,
      Prod.snd_zero, map_neg, map_add]
    have hc := LinearMap.congr_fun (hf (k - 1)) x; simp only [LinearMap.comp_apply] at hc
    rw [hc, diff_comp_diff_eq_zero dD hdD rfl rfl y, add_zero, neg_add_cancel]

/-- The algebraic mapping cone differential of a chain map satisfies `d_cone² = 0`. -/
theorem mappingConeDiff_comp_self (dC : ∀ i j : ℤ, C i →ₗ[R] C j) (dD : ∀ i j : ℤ, D i →ₗ[R] D j)
    (f : ∀ i, C i →ₗ[R] D i) (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1))) (i : ℤ) :
    (mappingConeDiff dC dD f i (i - 1)).comp (mappingConeDiff dC dD f (i + 1) i) = 0 :=
  mappingConeDiff_comp_self_of_eq dC dD f hdC hdD hf (by omega) rfl

private theorem mem_ker_mappingConeDiff_eq (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i) {i j : ℤ} (h : j = i - 1)
    {z : mappingConeObj C D i} (hz : mappingConeDiff dC dD f i j z = 0) :
    z ∈ LinearMap.ker (mappingConeDiff dC dD f i (i - 1)) := by subst h; exact hz

/-- **Mapping Cone Acyclicity Theorem**: the algebraic mapping cone of `f : C → D` is acyclic in
every degree iff `f` induces a bijection on homology in every degree. -/
theorem subsingleton_mappingConeHomology_iff (dC : ∀ i j : ℤ, C i →ₗ[R] C j)
    (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i)
    (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1))) :
    (∀ i : ℤ, Subsingleton (GradedHomology (mappingConeDiff dC dD f)
      (mappingConeDiff_comp_self dC dD f hdC hdD hf) i)) ↔
      (∀ i : ℤ, Function.Bijective (gradedHomologyMap dC dD f hdC hdD hf i)) := by
  simp_rw [subsingleton_gradedHomology_iff, Function.Bijective,
    gradedHomologyMap_injective_iff, gradedHomologyMap_surjective_iff]; constructor
  · intro hcone i; refine ⟨fun x hx ⟨y, hy⟩ ↦ ?_, fun y hy ↦ ?_⟩
    · have hker := mem_ker_mappingConeDiff_eq dC dD f (by omega : i = i + 1 - 1) (by
        rw [mappingConeDiff_succ_apply, LinearMap.mem_ker.mp hx, neg_zero, map_neg, hy,
          add_neg_cancel]; rfl)
      obtain ⟨a, _, ha, _⟩ := (mem_range_mappingConeDiff_iff dC dD f (i + 1) _ _).mp
        (hcone (i + 1) hker)
      refine ⟨-a, ?_⟩; have hxa := congrArg (idxEquiv R C (by omega : i + 1 - 1 = i)) ha
      rwa [idxEquiv_trans, idxEquiv_rfl, ← map_neg, d_idxEquiv_right dC] at hxa
    · obtain ⟨a, b, ha, hb⟩ := (mem_range_mappingConeDiff_iff dC dD f i _ _).mp
        (hcone i (x := ((0 : C (i - 1)), y)) (by simp [LinearMap.mem_ker.mp hy]))
      exact ⟨a, LinearMap.mem_ker.mpr (neg_eq_zero.mp ha), b, by rw [← hb]; abel⟩
  · rintro hbij i ⟨x, y⟩ hxy
    simp only [LinearMap.mem_ker, mappingConeDiff_sub_one_apply, Prod.mk_eq_zero,
      neg_eq_zero] at hxy
    obtain ⟨hx, hxy⟩ := hxy
    have hfx : f (i - 1) x ∈ LinearMap.range (dD (i - 1 + 1) (i - 1)) := by
      refine ⟨idxEquiv R D (by omega : i = i - 1 + 1) (-y), ?_⟩
      rw [d_idxEquiv_left dD (by omega : i = i - 1 + 1), map_neg, ← eq_neg_of_add_eq_zero_left hxy]
    obtain ⟨a', ha'⟩ := (hbij (i - 1)).1 x hx hfx
    let a : C i := idxEquiv R C (sub_add_cancel i 1) a'
    have ha : dC i (i - 1) a = x := by rw [d_idxEquiv_left dC (sub_add_cancel i 1), ha']
    have hfa := LinearMap.congr_fun (hf i) a; simp only [LinearMap.comp_apply] at hfa
    have hyker : y + f i a ∈ LinearMap.ker (dD i (i - 1)) := by
      rw [LinearMap.mem_ker, map_add, hfa, ha, add_comm]; exact hxy
    obtain ⟨a₂, ha₂ker, b, hb⟩ := (hbij i).2 (y + f i a) hyker
    rw [mem_range_mappingConeDiff_iff]; refine ⟨-a + a₂, b, ?_, ?_⟩
    · rw [map_add, map_neg, ha, LinearMap.mem_ker.mp ha₂ker, add_zero, neg_neg]
    · rw [map_add, map_neg, hb]; abel

end MappingCone

/-! ### Contracting homotopies, bounded-below projective complexes, and base-change transfer -/

section ContractingHomotopy

variable {R : Type*} [Ring R] {C : ℤ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

/-- A `ℤ`-graded chain complex admitting a contracting homotopy `d ∘ s + s ∘ d = id` has
subsingleton homology in every degree. -/
theorem subsingleton_gradedHomology_of_contractingHomotopy
    (d : ∀ i j : ℤ, C i →ₗ[R] C j) (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0)
    (s : ∀ i, C i →ₗ[R] C (i + 1)) (hs : ∀ i (x : C i),
      d (i + 1) i (s i x) + (sub_add_cancel i 1 ▸ s (i - 1) (d i (i - 1) x)) = x) :
    ∀ i : ℤ, Subsingleton (GradedHomology d hd i) := by
  intro i; rw [subsingleton_gradedHomology_iff]; intro x hx; refine ⟨s i x, ?_⟩
  have h := hs i x
  rw [LinearMap.mem_ker.mp hx, map_zero, idxEquiv_eq_rec R C, map_zero, add_zero] at h; exact h

private theorem exists_contractingHomotopy_of_boundedBelow_lift
    (d : ∀ i j : ℤ, C i →ₗ[R] C j) (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0)
    (hbound : ∃ N : ℤ, ∀ i < N, Subsingleton (C i))
    (hlift : ∀ (i : ℤ) (g : C i →ₗ[R] LinearMap.ker (d i (i - 1))),
      ∃ s : C i →ₗ[R] C (i + 1), ∀ x : C i, d (i + 1) i (s x) = (g x).1) :
    ∃ s : ∀ i, C i →ₗ[R] C (i + 1), ∀ i (x : C i),
      d (i + 1) i (s i x) + (sub_add_cancel i 1 ▸ s (i - 1) (d i (i - 1) x)) = x := by
  classical
  obtain ⟨N, hN⟩ := hbound
  let step : (n : ℕ) → Σ' (sPrev : C (N + ↑n - 1) →ₗ[R] C (N + ↑n - 1 + 1))
      (sCurr : C (N + ↑n) →ₗ[R] C (N + ↑n + 1)), ∀ x : C (N + ↑n),
        d (N + ↑n + 1) (N + ↑n) (sCurr x) +
          idxEquiv R C (by omega : N + ↑n - 1 + 1 = N + ↑n)
            (sPrev (d (N + ↑n) (N + ↑n - 1) x)) = x :=
    Nat.rec
      (let f₀ : C (N + ↑(0 : ℕ)) →ₗ[R] LinearMap.ker (d (N + ↑(0 : ℕ)) (N + ↑(0 : ℕ) - 1)) :=
        LinearMap.id.codRestrict _ fun _ ↦ @Subsingleton.elim _ (hN _ (by omega)) _ 0
      let hex := hlift (N + ↑(0 : ℕ)) f₀
      ⟨0, hex.choose, fun x ↦ by
        rw [LinearMap.zero_apply, map_zero, add_zero, hex.choose_spec x]; rfl⟩)
      (fun k ih ↦
        let sPrev' : C (N + ↑(k + 1) - 1) →ₗ[R] C (N + ↑(k + 1) - 1 + 1) :=
          (idxEquiv R C (by omega : N + ↑k + 1 = N + ↑(k + 1) - 1 + 1)).toLinearMap.comp
            (ih.2.1.comp (idxEquiv R C (by omega : N + ↑(k + 1) - 1 = N + ↑k)).toLinearMap)
        let g : C (N + ↑(k + 1)) →ₗ[R] C (N + ↑(k + 1)) := LinearMap.id -
          (idxEquiv R C (by omega : N + ↑(k + 1) - 1 + 1 = N + ↑(k + 1))).toLinearMap.comp
            (sPrev'.comp (d (N + ↑(k + 1)) (N + ↑(k + 1) - 1)))
        have hg_ker : ∀ x : C (N + ↑(k + 1)),
            g x ∈ LinearMap.ker (d (N + ↑(k + 1)) (N + ↑(k + 1) - 1)) := by
          intro x; rw [LinearMap.mem_ker]; dsimp only [g, LinearMap.sub_apply,
            LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, sPrev']
          set y : C (N + ↑k) := idxEquiv R C (by omega : N + ↑(k + 1) - 1 = N + ↑k)
            (d (N + ↑(k + 1)) (N + ↑(k + 1) - 1) x)
          have hy : d (N + ↑(k + 1)) (N + ↑(k + 1) - 1) x =
              idxEquiv R C (by omega : N + ↑k = N + ↑(k + 1) - 1) y := by
            dsimp only [y]; rw [idxEquiv_trans, idxEquiv_rfl]
          have hsub : y - d (N + ↑k + 1) (N + ↑k) (ih.2.1 y) = idxEquiv R C
              (by omega : N + ↑k - 1 + 1 = N + ↑k) (ih.1 (d (N + ↑k) (N + ↑k - 1) y)) :=
            sub_eq_iff_eq_add'.mpr (ih.2.2 y).symm
          have hdd : d (N + ↑k) (N + ↑k - 1) y = 0 := by
            dsimp only [y]; rw [d_idxEquiv_left d (by omega : N + ↑(k + 1) - 1 = N + ↑k)]
            exact diff_comp_diff_eq_zero d hd (by omega) (by omega) x
          rw [map_sub, hy]; simp only [idxEquiv_trans]
          rw [d_idxEquiv_left d (by omega : N + ↑k + 1 = N + ↑(k + 1)),
            ← d_idxEquiv_right d (by omega : N + ↑k = N + ↑(k + 1) - 1) (ih.2.1 y),
            ← map_sub, hsub, hdd, map_zero, map_zero, map_zero]
        let hex := hlift (N + ↑(k + 1)) (g.codRestrict _ hg_ker)
        ⟨sPrev', hex.choose, fun x ↦ by
          rw [hex.choose_spec x]; change g x + _ = x
          dsimp only [g, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe]; exact sub_add_cancel _ _⟩)
  let s : ∀ i, C i →ₗ[R] C (i + 1) := fun i ↦ if h : i < N then 0 else
    let n := (i - N).toNat; have hn : N + ↑n = i := by omega
    (idxEquiv R C (by omega : N + ↑n + 1 = i + 1)).toLinearMap.comp
      ((step n).2.1.comp (idxEquiv R C hn.symm).toLinearMap)
  refine ⟨s, fun i x ↦ ?_⟩
  by_cases hi : i < N
  · exact @Subsingleton.elim _ (hN i hi) _ _
  · have hs_prev : ∀ (m : ℕ) (hm : N + ↑m = i),
        idxEquiv R C (sub_add_cancel i 1) (s (i - 1) (d i (i - 1) x)) =
          idxEquiv R C hm (idxEquiv R C (by omega : N + ↑m - 1 + 1 = N + ↑m)
            ((step m).1 (d (N + ↑m) (N + ↑m - 1) (idxEquiv R C hm.symm x)))) := fun m hm ↦ by
      cases m with
      | zero =>
        have : Subsingleton (C (i - 1)) := hN _ (by omega)
        have : Subsingleton (C (N + ↑(0 : ℕ) - 1)) := hN _ (by omega)
        rw [Subsingleton.elim (d i (i - 1) x) 0, Subsingleton.elim
          (d (N + ↑(0 : ℕ)) (N + ↑(0 : ℕ) - 1) (idxEquiv R C hm.symm x)) 0]; simp only [map_zero]
      | succ k =>
        have hn1 : ¬ i - 1 < N := by omega
        have hk : (i - 1 - N).toNat = k := by omega
        have hk_eq : N + ↑k = i - 1 := by omega
        have hs_sub : ∀ (p : ℕ) (_ : (i - 1 - N).toNat = p) (hp_eq : N + ↑p = i - 1),
            s (i - 1) (d i (i - 1) x) = idxEquiv R C (by omega : N + ↑p + 1 = i - 1 + 1)
              ((step p).2.1 (idxEquiv R C hp_eq.symm (d i (i - 1) x))) := by
          intro p hp _; subst hp; simp [s, hn1]
        have hsp : (step (k + 1)).1 =
            (idxEquiv R C (by omega : N + ↑k + 1 = N + ↑(k + 1) - 1 + 1)).toLinearMap.comp
              ((step k).2.1.comp
                (idxEquiv R C (by omega : N + ↑(k + 1) - 1 = N + ↑k)).toLinearMap) := rfl
        have hdx : idxEquiv R C hk_eq.symm (d i (i - 1) x) =
            idxEquiv R C (by omega : N + ↑(k + 1) - 1 = N + ↑k)
              (d (N + ↑(k + 1)) (N + ↑(k + 1) - 1) (idxEquiv R C hm.symm x)) := by
          rw [d_idxEquiv_left d hm.symm, ← d_idxEquiv_right d (by omega : N + ↑(k + 1) - 1 = i - 1),
            idxEquiv_trans]
        rw [hs_sub k hk hk_eq, hsp, hdx]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, idxEquiv_trans]
    set n := (i - N).toNat; have hn : N + ↑n = i := by omega
    have hs_i : s i x = idxEquiv R C (by omega : N + ↑n + 1 = i + 1)
        ((step n).2.1 (idxEquiv R C hn.symm x)) := by simp [s, hi, n]
    rw [hs_i, idxEquiv_eq_rec R C, hs_prev n hn, d_idxEquiv_left d (by omega : N + ↑n + 1 = i + 1),
      ← d_idxEquiv_right d hn, ← map_add, (step n).2.2 (idxEquiv R C hn.symm x), idxEquiv_trans,
      idxEquiv_rfl]

/-- **Bounded-below split-cycle acyclic complexes are contractible**. -/
theorem exists_contractingHomotopy_of_boundedBelow_splitting
    (d : ∀ i j : ℤ, C i →ₗ[R] C j) (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0)
    (hbound : ∃ N : ℤ, ∀ i < N, Subsingleton (C i))
    (hsplit : ∀ i : ℤ, ∃ sec : LinearMap.ker (d i (i - 1)) →ₗ[R] C (i + 1),
      ∀ z : LinearMap.ker (d i (i - 1)), d (i + 1) i (sec z) = z.1) :
    ∃ s : ∀ i, C i →ₗ[R] C (i + 1), ∀ i (x : C i),
      d (i + 1) i (s i x) + (sub_add_cancel i 1 ▸ s (i - 1) (d i (i - 1) x)) = x :=
  exists_contractingHomotopy_of_boundedBelow_lift d hd hbound fun i g ↦ by
    obtain ⟨sec, hsec⟩ := hsplit i; exact ⟨sec.comp g, fun x ↦ hsec (g x)⟩

/-- **Bounded-below projective acyclic complexes are contractible**. -/
theorem exists_contractingHomotopy_of_boundedBelow_projective
    [∀ i, Module.Projective R (C i)] (d : ∀ i j : ℤ, C i →ₗ[R] C j)
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0)
    (hbound : ∃ N : ℤ, ∀ i < N, Subsingleton (C i))
    (hacyc : ∀ i : ℤ, Subsingleton (GradedHomology d hd i)) :
    ∃ s : ∀ i, C i →ₗ[R] C (i + 1), ∀ i (x : C i),
      d (i + 1) i (s i x) + (sub_add_cancel i 1 ▸ s (i - 1) (d i (i - 1) x)) = x :=
  exists_contractingHomotopy_of_boundedBelow_lift d hd hbound fun i g ↦ by
    let dToKer : C (i + 1) →ₗ[R] LinearMap.ker (d i (i - 1)) :=
      (d (i + 1) i).codRestrict _ fun x ↦ LinearMap.congr_fun (hd i) x
    obtain ⟨s, hs⟩ := Module.projective_lifting_property dToKer g fun ⟨_, hz⟩ ↦
      let ⟨w, hw⟩ := (subsingleton_gradedHomology_iff d hd i).mp (hacyc i) hz; ⟨w, Subtype.ext hw⟩
    exact ⟨s, fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hs x)⟩

end ContractingHomotopy

section UniversalCoefficientTransfer

variable {R : Type*} [CommRing R] {C : ℤ → Type*} [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] (d : ∀ i j : ℤ, C i →ₗ[R] C j) (G : Type*) [AddCommGroup G] [Module R G]

/-- The differential induced on `(fun i ↦ C i ⊗[R] G)` by `LinearMap.rTensor G`. -/
def rTensorDiff (i j : ℤ) : (C i ⊗[R] G) →ₗ[R] (C j ⊗[R] G) := (d i j).rTensor G

theorem rTensorDiff_def (i j : ℤ) : rTensorDiff d G i j = (d i j).rTensor G := rfl

@[simp, grind =] theorem rTensorDiff_tmul (i j : ℤ) (x : C i) (g : G) :
    rTensorDiff d G i j (x ⊗ₜ[R] g) = d i j x ⊗ₜ[R] g := rfl

theorem rTensorDiff_comp_self (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (i : ℤ) :
    (rTensorDiff d G i (i - 1)).comp (rTensorDiff d G (i + 1) i) = 0 := by
  rw [rTensorDiff_def, rTensorDiff_def, ← LinearMap.rTensor_comp, hd i, LinearMap.rTensor_zero]

private theorem rTensor_eq_rec_tmul {a b : ℤ} (h : a = b) (x : C a) (g : G) :
    (h ▸ (x ⊗ₜ[R] g)) = (h ▸ x) ⊗ₜ[R] g := by subst h; rfl

private theorem eq_rec_add_tensor {a b : ℤ} (h : a = b) (u v : C a ⊗[R] G) :
    (h ▸ (u + v)) = (h ▸ u) + (h ▸ v) := by subst h; rfl

/-- **Universal coefficient acyclicity transfer**: a complex with a contracting homotopy remains
acyclic after tensoring with any `R`-module `G`. -/
theorem subsingleton_rTensor_gradedHomology_of_contractingHomotopy
    (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0) (s : ∀ i, C i →ₗ[R] C (i + 1))
    (hs : ∀ i (x : C i),
      d (i + 1) i (s i x) + (sub_add_cancel i 1 ▸ s (i - 1) (d i (i - 1) x)) = x) :
    ∀ i : ℤ, Subsingleton (GradedHomology (rTensorDiff d G) (rTensorDiff_comp_self d G hd) i) := by
  let sG : ∀ i, (C i ⊗[R] G) →ₗ[R] (C (i + 1) ⊗[R] G) := fun i ↦ (s i).rTensor G
  refine subsingleton_gradedHomology_of_contractingHomotopy (rTensorDiff d G)
    (rTensorDiff_comp_self d G hd) sG fun i z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x g =>
    simp only [rTensorDiff_tmul, sG, LinearMap.rTensor_tmul]
    rw [rTensor_eq_rec_tmul, ← TensorProduct.add_tmul, hs i x]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, eq_rec_add_tensor]; rw [add_add_add_comm, ih₁, ih₂]

end UniversalCoefficientTransfer

/-! ### Abstract obstruction-lifting theorem and Whitehead surjectivity tower -/

section ObstructionLifting

variable {R : Type*} [Ring R] {C : ℤ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
  (d : ∀ i j : ℤ, C i →ₗ[R] C j) (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0)

/-- **Abstract Obstruction-Lifting Theorem**: an extension exists iff the homology class of
`obstruction e₀` vanishes. -/
theorem exists_hasNextExtension_iff_homologyClass_eq_zero
    {m : ℤ} {E : Type*} (HasNextExtension : E → Prop) (obstruction : E → C m)
    (hclosed : ∀ e, d m (m - 1) (obstruction e) = 0)
    (hexact : ∀ e (b : C (m + 1)), ∃ e', obstruction e' = obstruction e + d (m + 1) m b)
    (hclass_eq : ∀ e₁ e₂, obstruction e₁ - obstruction e₂ ∈ LinearMap.range (d (m + 1) m))
    (hlift_iff : ∀ e, HasNextExtension e ↔ obstruction e = 0) (e₀ : E) :
    (∃ e, HasNextExtension e) ↔ GradedHomology.mk d hd m ⟨obstruction e₀, hclosed e₀⟩ = 0 := by
  rw [GradedHomology.mk_eq_zero_iff]; refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · simpa [(hlift_iff e).mp he] using hclass_eq e₀ e
  · obtain ⟨e', he'⟩ := hexact e₀ (-b)
    exact ⟨e', (hlift_iff e').mpr (by rw [he', map_neg, hb, add_neg_cancel])⟩

/-- Corollary of `exists_hasNextExtension_iff_homologyClass_eq_zero`. -/
theorem exists_hasNextExtension_of_subsingleton_homology
    {m : ℤ} {E : Type*} [Nonempty E] (HasNextExtension : E → Prop) (obstruction : E → C m)
    (hclosed : ∀ e, d m (m - 1) (obstruction e) = 0)
    (hexact : ∀ e (b : C (m + 1)), ∃ e', obstruction e' = obstruction e + d (m + 1) m b)
    (hclass_eq : ∀ e₁ e₂, obstruction e₁ - obstruction e₂ ∈ LinearMap.range (d (m + 1) m))
    (hlift_iff : ∀ e, HasNextExtension e ↔ obstruction e = 0)
    (hsub : Subsingleton (GradedHomology d hd m)) : ∃ e, HasNextExtension e :=
  (exists_hasNextExtension_iff_homologyClass_eq_zero d hd HasNextExtension obstruction
    hclosed hexact hclass_eq hlift_iff (Classical.arbitrary E)).mpr (Subsingleton.elim _ _)

/-- **Inductive Whitehead Surjectivity Theorem along a Truncation Tower**. -/
theorem surjective_of_mappingCone_obstruction_tower
    {A B : ℕ → Type*} (Φ : ∀ k : ℕ, A k → B k)
    (truncA : ∀ k, A (k + 1) → A k) (truncB : ∀ k, B (k + 1) → B k)
    (hcomm : ∀ k (a : A (k + 1)), truncB k (Φ (k + 1) a) = Φ k (truncA k a))
    (htruncA : ∀ k, Function.Surjective (truncA k))
    {D : ℤ → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]
    (dC : ∀ i j : ℤ, C i →ₗ[R] C j) (dD : ∀ i j : ℤ, D i →ₗ[R] D j) (f : ∀ i, C i →ₗ[R] D i)
    (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
    (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
    (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1)))
    (hbij : ∀ i : ℤ, Function.Bijective (gradedHomologyMap dC dD f hdC hdD hf i))
    (n : ℕ) (hsurj₀ : Function.Surjective (Φ 0))
    (hlift_step : ∀ k < n, ∀ (b : B (k + 1)) (a₀ : A (k + 1)),
      truncB k (Φ (k + 1) a₀) = truncB k b →
      ∃ (m : ℤ) (E : Type*) (_ : Nonempty E) (HasNextExtension : E → Prop)
        (obstruction : E → mappingConeObj C D m),
        (∀ e, mappingConeDiff dC dD f m (m - 1) (obstruction e) = 0) ∧
        (∀ e (c : mappingConeObj C D (m + 1)),
          ∃ e', obstruction e' = obstruction e + mappingConeDiff dC dD f (m + 1) m c) ∧
        (∀ e₁ e₂, obstruction e₁ - obstruction e₂ ∈
          LinearMap.range (mappingConeDiff dC dD f (m + 1) m)) ∧
        (∀ e, HasNextExtension e ↔ obstruction e = 0) ∧
        (∀ e, HasNextExtension e → ∃ a' : A (k + 1), Φ (k + 1) a' = b)) :
    ∀ k ≤ n, Function.Surjective (Φ k) := by
  have hcone := (subsingleton_mappingConeHomology_iff dC dD f hdC hdD hf).mpr hbij
  intro k hk; induction k with
  | zero => exact hsurj₀
  | succ k ih =>
    intro b; obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hk) (truncB k b)
    obtain ⟨a₀, ha₀⟩ := htruncA k a
    obtain ⟨m, E, hE, HasNext, obs, hclosed, hexact, hclass, hlift, hdecode⟩ :=
      hlift_step k (Nat.lt_of_succ_le hk) b a₀ (by rw [hcomm k a₀, ha₀, ha])
    exact hdecode _ (exists_hasNextExtension_of_subsingleton_homology (mappingConeDiff dC dD f)
      (mappingConeDiff_comp_self dC dD f hdC hdD hf) HasNext obs hclosed hexact hclass hlift
      (hcone m)).choose_spec

end ObstructionLifting

end LinearMap

/-! ### Truncated monoid unit detection and categorical isomorphism lifting -/

section MonoidUnitDetection

/-- An idempotent element with surjective left multiplication acts as a left identity. -/
theorem IsIdempotentElem.mul_eq_self_of_surjective_mul {M : Type*} [Semigroup M] {e : M}
    (he : IsIdempotentElem e) (hsurj : Function.Surjective (e * ·)) (x : M) : e * x = x :=
  let ⟨_, hy⟩ := hsurj x; hy ▸ by rw [← mul_assoc, he.eq]

/-- An idempotent element with surjective right multiplication acts as a right identity. -/
theorem IsIdempotentElem.self_mul_eq_self_of_surjective_mul_right {M : Type*} [Semigroup M] {e : M}
    (he : IsIdempotentElem e) (hsurj : Function.Surjective (· * e)) (x : M) : x * e = x :=
  let ⟨_, hy⟩ := hsurj x; hy ▸ by rw [mul_assoc, he.eq]

/-- In a monoid, an idempotent element with surjective left multiplication equals `1`. -/
theorem IsIdempotentElem.eq_one_of_surjective_mul {M : Type*} [Monoid M] {e : M}
    (he : IsIdempotentElem e) (hsurj : Function.Surjective (e * ·)) : e = 1 := by
  simpa using he.mul_eq_self_of_surjective_mul hsurj 1

/-- **Monoid unit detection along a truncation homomorphism** (left-multiplication form). -/
theorem isUnit_iff_map_isUnit_of_surjective_mul {M M₀ : Type*} [Monoid M] [Monoid M₀]
    (τ : M →* M₀) (hsurj : ∀ β : M, IsUnit (τ β) → Function.Surjective (β * ·)) (β : M) :
    IsUnit β ↔ IsUnit (τ β) := by
  refine ⟨fun h ↦ h.map τ, fun h ↦ ?_⟩
  obtain ⟨γ, hβγ⟩ := hsurj β h 1; dsimp only at hβγ
  have hτγ : IsUnit (τ γ) := by
    obtain ⟨u, hu⟩ := h
    rw [show τ γ = (u⁻¹ : M₀ˣ) by
      rw [← one_mul (τ γ), ← Units.inv_mul u, mul_assoc, hu, ← map_mul, hβγ, map_one, mul_one]]
    exact u⁻¹.isUnit
  have he_idem : IsIdempotentElem (γ * β) := by
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc β γ β, hβγ, one_mul]
  have he_surj : Function.Surjective ((γ * β) * ·) := by
    rw [show ((γ * β) * ·) = (γ * ·) ∘ (β * ·) by funext x; simp [mul_assoc]]
    exact (hsurj γ hτγ).comp (hsurj β h)
  exact ⟨⟨β, γ, hβγ, he_idem.eq_one_of_surjective_mul he_surj⟩, rfl⟩

/-- Right-multiplication counterpart of `isUnit_iff_map_isUnit_of_surjective_mul`. -/
theorem isUnit_iff_map_isUnit_of_surjective_mul_right {M M₀ : Type*} [Monoid M] [Monoid M₀]
    (τ : M →* M₀) (hsurj : ∀ β : M, IsUnit (τ β) → Function.Surjective (· * β)) (β : M) :
    IsUnit β ↔ IsUnit (τ β) := by
  refine ⟨fun h ↦ h.map τ, fun h ↦ ?_⟩
  obtain ⟨γ, hγβ⟩ := hsurj β h 1; dsimp only at hγβ
  have hτγ : IsUnit (τ γ) := by
    obtain ⟨u, hu⟩ := h
    rw [show τ γ = (u⁻¹ : M₀ˣ) by
      rw [← mul_one (τ γ), ← Units.mul_inv u, ← mul_assoc, hu, ← map_mul, hγβ, map_one, one_mul]]
    exact u⁻¹.isUnit
  obtain ⟨δ, hδγ⟩ := hsurj γ hτγ 1; dsimp only at hδγ
  exact ⟨⟨β, γ, (by rw [← mul_one δ, ← hγβ, ← mul_assoc, hδγ, one_mul] : δ = β) ▸ hδγ, hγβ⟩, rfl⟩

end MonoidUnitDetection

namespace CategoryTheory

/-- **Categorical isomorphism lifting** (precomposition form). -/
theorem isIso_iff_map_isIso_of_surjective_comp {C C₀ : Type*} [Category C] [Category C₀]
    (τ : C ⥤ C₀) (hsurj : ∀ {X Y : C} (α : X ⟶ Y), IsIso (τ.map α) →
      Function.Surjective (fun β : Y ⟶ X ↦ β ≫ α)) {X Y : C} (α : X ⟶ Y) :
    IsIso α ↔ IsIso (τ.map α) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  obtain ⟨γ, hγα⟩ := hsurj α h (𝟙 Y); dsimp only at hγα
  have hτγ : IsIso (τ.map γ) := by
    obtain ⟨u, hu₁, hu₂⟩ := h.out
    rw [show τ.map γ = u by rw [← Category.comp_id (τ.map γ), ← hu₁, ← Category.assoc,
      ← τ.map_comp, hγα, τ.map_id, Category.id_comp]]; exact ⟨⟨τ.map α, hu₂, hu₁⟩⟩
  obtain ⟨δ, hδγ⟩ := hsurj γ hτγ (𝟙 X); dsimp only at hδγ
  exact ⟨⟨γ, (by rw [← Category.comp_id δ, ← hγα, ← Category.assoc, hδγ, Category.id_comp] :
    δ = α) ▸ hδγ, hγα⟩⟩

/-- Postcomposition counterpart of `CategoryTheory.isIso_iff_map_isIso_of_surjective_comp`. -/
theorem isIso_iff_map_isIso_of_surjective_comp_right {C C₀ : Type*} [Category C] [Category C₀]
    (τ : C ⥤ C₀) (hsurj : ∀ {X Y : C} (α : X ⟶ Y), IsIso (τ.map α) →
      Function.Surjective (fun β : Y ⟶ X ↦ α ≫ β)) {X Y : C} (α : X ⟶ Y) :
    IsIso α ↔ IsIso (τ.map α) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  obtain ⟨γ, hαγ⟩ := hsurj α h (𝟙 X); dsimp only at hαγ
  have hτγ : IsIso (τ.map γ) := by
    obtain ⟨u, hu₁, hu₂⟩ := h.out
    rw [show τ.map γ = u by rw [← Category.id_comp (τ.map γ), ← hu₂, Category.assoc,
      ← τ.map_comp, hαγ, τ.map_id, Category.comp_id]]; exact ⟨⟨τ.map α, hu₂, hu₁⟩⟩
  obtain ⟨δ, hγδ⟩ := hsurj γ hτγ (𝟙 Y); dsimp only at hγδ
  exact ⟨⟨γ, hαγ, (by rw [← Category.id_comp δ, ← hαγ, Category.assoc, hγδ, Category.comp_id] :
    δ = α) ▸ hγδ⟩⟩

end CategoryTheory

/-! ### Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

private abbrev twoTermIntObj (M₁ M₀ : Type) : ℤ → Type
  | .ofNat 0 => M₀ | .ofNat 1 => M₁ | _ => PUnit

private instance (M₁ M₀ : Type) [AddCommGroup M₁] [AddCommGroup M₀] (i : ℤ) :
    AddCommGroup (twoTermIntObj M₁ M₀ i) :=
  match i with
  | .ofNat 0 => inferInstanceAs (AddCommGroup M₀) | .ofNat 1 => inferInstanceAs (AddCommGroup M₁)
  | .ofNat (_ + 2) | .negSucc _ => inferInstanceAs (AddCommGroup PUnit)

private theorem twoTermIntObj_subsingleton {M₁ M₀ : Type} (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Subsingleton (twoTermIntObj M₁ M₀ i) := by
  match i with
  | .ofNat 0 => exact absurd rfl h0 | .ofNat 1 => exact absurd rfl h1
  | .ofNat (_ + 2) | .negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

namespace LinearMap

/-- Positive `[Nontrivial]` witness for `subsingleton_mappingConeHomology_iff`. -/
theorem mappingCone_twoTerm_int_witness :
    ∃ (C D : ℤ → Type) (_ : ∀ i, AddCommGroup (C i)) (_ : ∀ i, Module ℤ (C i))
      (_ : ∀ i, AddCommGroup (D i)) (_ : ∀ i, Module ℤ (D i))
      (dC : ∀ i j : ℤ, C i →ₗ[ℤ] C j) (dD : ∀ i j : ℤ, D i →ₗ[ℤ] D j) (f : ∀ i, C i →ₗ[ℤ] D i)
      (hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0)
      (hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0)
      (hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1))),
      dC 1 0 ≠ 0 ∧ Nontrivial (GradedHomology dC hdC 0) ∧ Nontrivial (GradedHomology dD hdD 0) ∧
        (∀ i : ℤ, Function.Bijective (gradedHomologyMap dC dD f hdC hdD hf i)) ∧
        (∀ i : ℤ, Subsingleton (@GradedHomology ℤ _ (mappingConeObj C D) _
          (fun _ ↦ Prod.instModule) (mappingConeDiff dC dD f)
          (mappingConeDiff_comp_self dC dD f hdC hdD hf) i)) := by
  let dC : ∀ i j : ℤ, twoTermIntObj ℤ (ℤ × ℤ) i →ₗ[ℤ] twoTermIntObj ℤ (ℤ × ℤ) j := fun i j ↦
    match i, j with | .ofNat 1, .ofNat 0 => LinearMap.inr ℤ ℤ ℤ | _, _ => 0
  let dD : ∀ i j : ℤ, twoTermIntObj PUnit ℤ i →ₗ[ℤ] twoTermIntObj PUnit ℤ j := fun _ _ ↦ 0
  let f : ∀ i, twoTermIntObj ℤ (ℤ × ℤ) i →ₗ[ℤ] twoTermIntObj PUnit ℤ i := fun i ↦
    match i with | .ofNat 0 => LinearMap.fst ℤ ℤ ℤ | _ => 0
  have hdC_ne : dC 1 0 ≠ 0 := fun h ↦ by
    have h1 := LinearMap.congr_fun h (1 : ℤ)
    change ((0 : ℤ), (1 : ℤ)) = (0, 0) at h1; exact one_ne_zero (congrArg Prod.snd h1)
  have hdC_zero : ∀ i j : ℤ, i ≠ 1 ∨ j ≠ 0 → dC i j = 0 := fun i j hij ↦ by
    match i, j with
    | .ofNat 1, .ofNat 0 => exact False.elim (hij.elim (fun h ↦ h rfl) (fun h ↦ h rfl))
    | .ofNat 1, .ofNat (_ + 1) | .ofNat 1, .negSucc _ | .ofNat 0, _
    | .ofNat (_ + 2), _ | .negSucc _, _ => rfl
  have hdC : ∀ i, (dC i (i - 1)).comp (dC (i + 1) i) = 0 := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | h0
    · rw [hdC_zero 0 (0 - 1) (Or.inl (by omega)), LinearMap.zero_comp]
    · rw [hdC_zero (i + 1) i (Or.inr h0), LinearMap.comp_zero]
  have hdD : ∀ i, (dD i (i - 1)).comp (dD (i + 1) i) = 0 := fun _ ↦ LinearMap.zero_comp _
  have hf : ∀ i, (dD i (i - 1)).comp (f i) = (f (i - 1)).comp (dC i (i - 1)) := fun i ↦ by
    rw [LinearMap.zero_comp]; rcases eq_or_ne i 1 with rfl | h1
    · exact LinearMap.ext fun _ ↦ rfl
    · rw [hdC_zero i (i - 1) (Or.inl h1), LinearMap.comp_zero]
  have hntC : Nontrivial (GradedHomology dC hdC 0) :=
    ⟨GradedHomology.mk dC hdC 0 ⟨((1 : ℤ), (0 : ℤ)), rfl⟩, 0, fun h ↦ by
      rw [GradedHomology.mk_eq_zero_iff] at h; obtain ⟨w, hw⟩ := h
      change ((0 : ℤ), (w : ℤ)) = ((1 : ℤ), (0 : ℤ)) at hw
      exact one_ne_zero (congrArg Prod.fst hw).symm⟩
  have hntD : Nontrivial (GradedHomology dD hdD 0) :=
    ⟨GradedHomology.mk dD hdD 0 ⟨(1 : ℤ), rfl⟩, 0, fun h ↦ by
      rw [GradedHomology.mk_eq_zero_iff] at h; obtain ⟨w, hw⟩ := h
      change (0 : ℤ) = (1 : ℤ) at hw; exact zero_ne_one hw⟩
  have hbij : ∀ i : ℤ, Function.Bijective (gradedHomologyMap dC dD f hdC hdD hf i) := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | h0
    · rw [Function.Bijective, gradedHomologyMap_injective_iff, gradedHomologyMap_surjective_iff]
      refine ⟨fun ⟨a, b⟩ _ ⟨_, hfa⟩ ↦ ⟨b, by
        have ha : a = 0 := (show (0 : ℤ) = a from hfa).symm; subst ha; rfl⟩,
        fun y _ ↦ ⟨((y : ℤ), (0 : ℤ)), rfl, PUnit.unit, (sub_self _).symm⟩⟩
    · have hsubC : Subsingleton (GradedHomology dC hdC i) := by
        rw [subsingleton_gradedHomology_iff]; intro x hx; rcases eq_or_ne i 1 with rfl | h1
        · have hx0 : (x : ℤ) = 0 := congrArg Prod.snd
            (show ((0 : ℤ), (x : ℤ)) = (0, 0) from LinearMap.mem_ker.mp hx)
          rw [show x = 0 from hx0]; exact Submodule.zero_mem _
        · have := twoTermIntObj_subsingleton (M₁ := ℤ) (M₀ := ℤ × ℤ) i h0 h1
          rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
      have hsubD : Subsingleton (GradedHomology dD hdD i) := by
        rw [subsingleton_gradedHomology_iff]; intro y _; rcases eq_or_ne i 1 with rfl | h1
        · exact ⟨PUnit.unit, @Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _⟩
        · have := twoTermIntObj_subsingleton (M₁ := PUnit) (M₀ := ℤ) i h0 h1
          rw [Subsingleton.elim y 0]; exact Submodule.zero_mem _
      exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨twoTermIntObj ℤ (ℤ × ℤ), twoTermIntObj PUnit ℤ, inferInstance, inferInstance,
    inferInstance, inferInstance, dC, dD, f, hdC, hdD, hf, hdC_ne, hntC, hntD, hbij,
    (subsingleton_mappingConeHomology_iff dC dD f hdC hdD hf).mpr hbij⟩

/-- Sharpness witness for `subsingleton_mappingConeHomology_iff` and
`exists_hasNextExtension_iff_homologyClass_eq_zero`. -/
theorem mappingCone_mulTwo_obstruction_sharpness_witness :
    ∃ (C : ℤ → Type) (_ : ∀ i, AddCommGroup (C i)) (_ : ∀ i, Module ℤ (C i))
      (d : ∀ i j : ℤ, C i →ₗ[ℤ] C j) (f : ∀ i, C i →ₗ[ℤ] C i)
      (hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0)
      (hf : ∀ i, (d i (i - 1)).comp (f i) = (f (i - 1)).comp (d i (i - 1))),
      Nontrivial (@GradedHomology ℤ _ (mappingConeObj C C) _ (fun _ ↦ Prod.instModule)
        (mappingConeDiff d d f) (mappingConeDiff_comp_self d d f hd hd hf) 0) ∧
      (¬ ∀ i : ℤ, Function.Bijective (gradedHomologyMap d d f hd hd hf i)) ∧
      ∃ (obstruction : ℤ → mappingConeObj C C 0)
        (hclosed : ∀ e, mappingConeDiff d d f 0 (0 - 1) (obstruction e) = 0),
        (∀ e (c : mappingConeObj C C (0 + 1)),
          ∃ e', obstruction e' = obstruction e + mappingConeDiff d d f (0 + 1) 0 c) ∧
        (∀ e₁ e₂, ∃ c : mappingConeObj C C (0 + 1),
          mappingConeDiff d d f (0 + 1) 0 c = obstruction e₁ - obstruction e₂) ∧
        (@GradedHomology.mk ℤ _ (mappingConeObj C C) _ (fun _ ↦ Prod.instModule)
          (mappingConeDiff d d f) (mappingConeDiff_comp_self d d f hd hd hf) 0
          ⟨obstruction 0, hclosed 0⟩ ≠ 0) ∧ ¬ (∃ e : ℤ, obstruction e = 0) := by
  let d : ∀ i j : ℤ, twoTermIntObj PUnit ℤ i →ₗ[ℤ] twoTermIntObj PUnit ℤ j := fun _ _ ↦ 0
  let f : ∀ i, twoTermIntObj PUnit ℤ i →ₗ[ℤ] twoTermIntObj PUnit ℤ i := fun i ↦
    match i with | .ofNat 0 => 2 • LinearMap.id | _ => 0
  have hd : ∀ i, (d i (i - 1)).comp (d (i + 1) i) = 0 := fun _ ↦ LinearMap.zero_comp _
  have hf : ∀ i, (d i (i - 1)).comp (f i) = (f (i - 1)).comp (d i (i - 1)) := fun i ↦ by
    rw [LinearMap.zero_comp]; change 0 = (f (i - 1)).comp 0; rw [LinearMap.comp_zero]
  let hcone := mappingConeDiff_comp_self d d f hd hd hf
  let obs : ℤ → mappingConeObj (twoTermIntObj PUnit ℤ) (twoTermIntObj PUnit ℤ) 0 :=
    fun k ↦ (PUnit.unit, (2 * k + 1 : ℤ))
  have hclosed : ∀ e, mappingConeDiff d d f 0 (0 - 1) (obs e) = 0 := fun _ ↦ rfl
  let cls : @GradedHomology ℤ _ (mappingConeObj (twoTermIntObj PUnit ℤ)
      (twoTermIntObj PUnit ℤ)) _ (fun _ ↦ Prod.instModule) (mappingConeDiff d d f) hcone 0 :=
    @GradedHomology.mk ℤ _ (mappingConeObj (twoTermIntObj PUnit ℤ) (twoTermIntObj PUnit ℤ))
      _ (fun _ ↦ Prod.instModule) (mappingConeDiff d d f) hcone 0 ⟨obs 0, hclosed 0⟩
  have hmk_ne : cls ≠ 0 := fun h0 ↦ by
    have hmem := (@GradedHomology.mk_eq_zero_iff ℤ _ (mappingConeObj (twoTermIntObj PUnit ℤ)
      (twoTermIntObj PUnit ℤ)) _ (fun _ ↦ Prod.instModule)
      (mappingConeDiff d d f) hcone 0 ⟨obs 0, hclosed 0⟩).mp h0
    rw [mem_range_mappingConeDiff_iff] at hmem; obtain ⟨a, _, _, hb⟩ := hmem
    let a' : ℤ := a
    have ha : a' + a' = 1 := by
      simpa [two_smul] using (show (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) a' + 0 = (1 : ℤ) from hb)
    omega
  have hnt : Nontrivial (@GradedHomology ℤ _ (mappingConeObj (twoTermIntObj PUnit ℤ)
      (twoTermIntObj PUnit ℤ)) _ (fun _ ↦ Prod.instModule) (mappingConeDiff d d f) hcone 0) :=
    ⟨cls, 0, hmk_ne⟩
  have hnot_bij : ¬ ∀ i : ℤ, Function.Bijective (gradedHomologyMap d d f hd hd hf i) := fun hbij ↦
    @false_of_nontrivial_of_subsingleton _ hnt
      ((subsingleton_mappingConeHomology_iff d d f hd hd hf).mpr hbij 0)
  have hsubm1 : Subsingleton (twoTermIntObj PUnit ℤ (0 - 1)) :=
    twoTermIntObj_subsingleton (0 - 1) (by omega) (by omega)
  have hdiff : ∀ (u : ℤ) (v : PUnit), mappingConeDiff d d f (0 + 1) 0
      ((u : twoTermIntObj PUnit ℤ (0 + 1 - 1)), (v : twoTermIntObj PUnit ℤ (0 + 1))) =
      (PUnit.unit, (2 * u : ℤ)) := fun u v ↦ by
    let u' : twoTermIntObj PUnit ℤ 0 := u
    have hu : idxEquiv ℤ (twoTermIntObj PUnit ℤ) (by omega : (0 : ℤ) = 0 + 1 - 1) u' = u := rfl
    have hsub := mappingConeDiff_succ_apply d d f 0 u' v; rw [hu] at hsub; rw [hsub]
    exact Prod.ext (@Subsingleton.elim _ hsubm1 _ _)
      (by change (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) u + (0 : ℤ) = 2 * u; simp [two_smul]; ring)
  refine ⟨twoTermIntObj PUnit ℤ, inferInstance, inferInstance, d, f, hd, hf, hnt, hnot_bij,
    obs, hclosed, ?_, ?_, hmk_ne,
    fun ⟨e, he⟩ ↦ by have h0 := congrArg Prod.snd he; change (2 * e + 1 : ℤ) = 0 at h0; omega⟩
  · intro e ⟨a, b⟩; let a' : ℤ := a; let b' : PUnit := b; refine ⟨e + a', ?_⟩
    rw [show (a, b) = ((a' : twoTermIntObj PUnit ℤ (0 + 1 - 1)),
      (b' : twoTermIntObj PUnit ℤ (0 + 1))) from rfl, hdiff a' b']
    exact Prod.ext (@Subsingleton.elim _ hsubm1 _ _)
      (by change (2 * (e + a') + 1 : ℤ) = (2 * e + 1 : ℤ) + 2 * a'; ring)
  · intro e₁ e₂; refine ⟨((e₁ - e₂ : twoTermIntObj PUnit ℤ (0 + 1 - 1)), PUnit.unit), ?_⟩
    rw [hdiff (e₁ - e₂) PUnit.unit]; exact Prod.ext (@Subsingleton.elim _ hsubm1 _ _)
      (by change (2 * (e₁ - e₂) : ℤ) = (2 * e₁ + 1 : ℤ) - (2 * e₂ + 1 : ℤ); ring)

end LinearMap

/-- Positive `[Nontrivial]` witness for `isUnit_iff_map_isUnit_of_surjective_mul`: along
`ZMod.castHom : ZMod 4 →* ZMod 2`, `IsUnit β ↔ IsUnit (τ β)` holds on `ZMod 4`. -/
theorem isUnit_zmodFour_to_zmodTwo_witness :
    let τ : ZMod 4 →* ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toMonoidHom
    Nontrivial (ZMod 4) ∧ Nontrivial (ZMod 2) ∧ (∀ β : ZMod 4, IsUnit β ↔ IsUnit (τ β)) ∧
      IsUnit (3 : ZMod 4) ∧ ¬ IsUnit (2 : ZMod 4) := by
  intro τ
  have hsurj : ∀ β : ZMod 4, IsUnit (τ β) → Function.Surjective (β * ·) := fun β hβ ↦ by
    have hcase : β = 1 ∨ β = 3 := by
      rcases (show β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 by
        match β with
        | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))) with rfl | rfl | rfl | rfl
      · exact False.elim (not_isUnit_zero ((show τ 0 = 0 by decide) ▸ hβ))
      · exact Or.inl rfl
      · exact False.elim (not_isUnit_zero ((show τ 2 = 0 by decide) ▸ hβ))
      · exact Or.inr rfl
    rcases hcase with rfl | rfl
    · exact fun y ↦ ⟨y, one_mul y⟩
    · exact fun y ↦ ⟨3 * y, by change 3 * (3 * y) = y; rw [← mul_assoc]; decide +revert⟩
  have hiff := isUnit_iff_map_isUnit_of_surjective_mul τ hsurj
  refine ⟨⟨⟨1, 0, by decide⟩⟩, ⟨⟨1, 0, by decide⟩⟩, hiff,
    (hiff 3).mpr ((show τ 3 = 1 by decide) ▸ isUnit_one),
    fun h2 ↦ not_isUnit_zero ((show τ 2 = 0 by decide) ▸ (hiff 2).mp h2)⟩

/-- Sharpness counterexample for `isUnit_iff_map_isUnit_of_surjective_mul`: along
`ℤ →* ZMod 2`, `3 : ℤ` maps to a unit in `ZMod 2`, yet `¬ IsUnit (3 : ℤ)`. -/
theorem not_isUnit_int_to_zmodTwo_sharpness_witness :
    let τ : ℤ →* ZMod 2 := (Int.castRingHom (ZMod 2)).toMonoidHom
    IsUnit (τ 3) ∧ ¬ Function.Surjective ((3 : ℤ) * ·) ∧ ¬ IsUnit (3 : ℤ) := by
  intro τ; refine ⟨(show τ 3 = 1 by decide) ▸ isUnit_one, fun hsurj ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hsurj 1; dsimp only at hy; omega
  · have hmul : (u : ℤ) * (u⁻¹ : ℤˣ) = 1 := Units.mul_inv u; rw [hu] at hmul; omega

end Witnesses

end
