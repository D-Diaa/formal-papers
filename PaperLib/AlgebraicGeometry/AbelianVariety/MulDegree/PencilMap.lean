/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CoordLine
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

/-!
# Universal Pencil of Lines Through `[1 : 0 : … : 0]` in `ℙᵍ`

For `g ≥ 1` and a field `K`, let `R_a = K[a₀, …, a_{g-2}]` be the coordinate ring of the
`(g - 1)`-dimensional affine space parametrizing lines through `[1 : 0 : … : 0] ∈ ℙᵍ` not
contained in the hyperplane `{Z_g = 0}`.

This module constructs the universal pencil morphism
`pencilMap K g hg : projectiveLine (pencilBaseRing K g) ⟶ projSpace K g`,
`([s₀ : s₁], a) ↦ [s₁ : a₀ s₀ : … : a_{g-2} s₀ : s₀]`,
via `Proj.map`, and establishes its four structural properties:
1. `pencilMap_over`: `pencilMap` lies over `Spec R_a ⟶ Spec K`;
2. `infinitySection_comp_pencilMap`: the infinity section `[0 : 1]` maps constantly to
   `coordPointZero K g = [1 : 0 : … : 0]`;
3. `isIso_morphismRestrict_pencilMap_last`: `pencilMap` restricts to an isomorphism over
   `D₊(X_g) ⊆ ℙᵍ` (identifying `D₊(s₀) ≅ Spec R_a[t]` with
   `D₊(X_g) ≅ Spec K[Y₀, …, Y_{g-1}]`);
4. `pencilOriginIncl_comp_pencilMap`: the fiber over the origin `a = 0` of `Spec R_a` is the
   coordinate line `coordLineIncl K g`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization Opposite TopologicalSpace
open scoped Polynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section PencilMapDef

variable (K : Type u) [CommRing K]

/-- Coordinate ring `K[a₀, …, a_{g-2}]` of the parameter space of the universal pencil. -/
abbrev pencilBaseRing (g : ℕ) : Type u := MvPolynomial (Fin (g - 1)) K

/-- The ring homomorphism `K[Z₀, …, Z_g] →+* Sym_{R_a}(R_a²)` defining the universal pencil
`([s₀ : s₁], a) ↦ [s₁ : a₀ s₀ : … : a_{g-2} s₀ : s₀]`. -/
noncomputable def pencilRingHom (g : ℕ) :
    MvPolynomial (Fin (g + 1)) K →+*
      _root_.SymmetricAlgebra (pencilBaseRing K g) (Fin 2 → pencilBaseRing K g) :=
  let R := pencilBaseRing K g
  MvPolynomial.eval₂Hom
    ((algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R))).comp (algebraMap K R))
    (fun j : Fin (g + 1) ↦
      if h0 : j = 0 then projectiveLine.coord R 1
      else if hlast : j = Fin.last g then projectiveLine.coord R 0
      else
        algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R))
          (MvPolynomial.X ⟨j.val - 1, by
            have h1 : 0 < j.val := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
            have h2 : j.val < g := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              fun hz ↦ hlast (Fin.ext hz)
            omega⟩) * projectiveLine.coord R 0)

@[simp]
lemma pencilRingHom_C (g : ℕ) (c : K) :
    pencilRingHom K g (MvPolynomial.C c) =
      algebraMap (pencilBaseRing K g)
        (_root_.SymmetricAlgebra (pencilBaseRing K g) (Fin 2 → pencilBaseRing K g))
        (MvPolynomial.C c) := by
  simp [pencilRingHom, MvPolynomial.algebraMap_eq]

@[simp]
lemma pencilRingHom_X_zero (g : ℕ) :
    pencilRingHom K g (MvPolynomial.X 0) = projectiveLine.coord (pencilBaseRing K g) 1 := by
  simp [pencilRingHom]

lemma pencilRingHom_X_last (g : ℕ) (hg : 1 ≤ g) :
    pencilRingHom K g (MvPolynomial.X (Fin.last g)) =
      projectiveLine.coord (pencilBaseRing K g) 0 := by
  have hne : (Fin.last g : Fin (g + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [pencilRingHom, hne]

lemma pencilRingHom_X_mid (g : ℕ) (j : Fin (g + 1)) (h0 : j ≠ 0) (hlast : j ≠ Fin.last g) :
    pencilRingHom K g (MvPolynomial.X j) =
      algebraMap (pencilBaseRing K g)
        (_root_.SymmetricAlgebra (pencilBaseRing K g) (Fin 2 → pencilBaseRing K g))
        (MvPolynomial.X ⟨j.val - 1, by
          have h1 : 0 < j.val := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
          have h2 : j.val < g := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
            fun hz ↦ hlast (Fin.ext hz)
          omega⟩) * projectiveLine.coord (pencilBaseRing K g) 0 := by
  simp [pencilRingHom, h0, hlast]

lemma pencilRingHom_mem_graded (g : ℕ) {d : ℕ} {p : MvPolynomial (Fin (g + 1)) K}
    (hp : p ∈ projSpaceGraded K g d) :
    pencilRingHom K g p ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule (pencilBaseRing K g)
        (Fin 2 → pencilBaseRing K g) d := by
  let R := pencilBaseRing K g
  have h1 : ∀ j : Fin (g + 1),
      pencilRingHom K g (MvPolynomial.X j) ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, pencilRingHom_X_zero]; exact projectiveLine.coord_mem R 1
    · by_cases hlast : j = Fin.last g
      · have hg : 1 ≤ g := by
          have h1 : 0 < j.val := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
          exact Nat.succ_le_of_lt (by simpa [hlast] using h1)
        rw [hlast, pencilRingHom_X_last K g hg]; exact projectiveLine.coord_mem R 0
      · rw [pencilRingHom_X_mid K g j h0 hlast, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (projectiveLine.coord_mem R 0)
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  rw [MvPolynomial.as_sum p, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hdeg : ∑ j : Fin (g + 1), s j = d := by
    have hmem := hp (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hmem
  rw [MvPolynomial.monomial_eq, map_mul, pencilRingHom_C, ← Algebra.smul_def,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  refine Submodule.smul_mem _ (MvPolynomial.C (p.coeff s)) ?_
  rw [← hdeg]
  have hprod : ∀ (S : Finset (Fin (g + 1))),
      (∏ j ∈ S, pencilRingHom K g (MvPolynomial.X j ^ s j)) ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) (∑ j ∈ S, s j) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact ⟨1, one_smul R (1 : _root_.SymmetricAlgebra R (Fin 2 → R))⟩
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
      exact SetLike.mul_mem_graded (by simpa using SetLike.pow_mem_graded (s a) (h1 a)) ih
  exact hprod Finset.univ

/-- The graded ring homomorphism `K[Z₀, …, Z_g] →+*ᵍ Sym_{R_a}(R_a²)` of the universal
pencil. -/
noncomputable def pencilGradedHom (g : ℕ) :
    projSpaceGraded K g →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule (pencilBaseRing K g)
        (Fin 2 → pencilBaseRing K g) where
  toRingHom := pencilRingHom K g
  map_mem := fun hp ↦ pencilRingHom_mem_graded K g hp

@[simp]
lemma pencilGradedHom_apply (g : ℕ) (p : MvPolynomial (Fin (g + 1)) K) :
    pencilGradedHom K g p = pencilRingHom K g p := by rfl

lemma pencilGradedHom_irrelevant_le (g : ℕ) (hg : 1 ≤ g) :
    HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule (pencilBaseRing K g)
          (Fin 2 → pencilBaseRing K g)) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGraded K g)).map (pencilGradedHom K g) := by
  let R := pencilBaseRing K g
  let I : Ideal (_root_.SymmetricAlgebra R (Fin 2 → R)) :=
    ((HomogeneousIdeal.irrelevant (projSpaceGraded K g)).map (pencilGradedHom K g)).toIdeal
  have hs0 : projectiveLine.coord R 0 ∈ I := by
    rw [← pencilRingHom_X_last K g hg]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      (X_mem_projSpaceGraded K g (Fin.last g)))
  have hs1 : projectiveLine.coord R 1 ∈ I := by
    rw [← pencilRingHom_X_zero K g]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      (X_mem_projSpaceGraded K g 0))
  have hsub : ∀ z : _root_.SymmetricAlgebra R (Fin 2 → R),
      z - algebraMap R _ (_root_.SymmetricAlgebra.algebraMapInv z) ∈ I := by
    intro z
    induction z using _root_.SymmetricAlgebra.induction with
    | algebraMap r =>
      have haug : _root_.SymmetricAlgebra.algebraMapInv
          (algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r) = r :=
        _root_.SymmetricAlgebra.algebraMap_leftInverse (Fin 2 → R) r
      rw [haug, sub_self]
      exact I.zero_mem
    | ι v =>
      have haug : _root_.SymmetricAlgebra.algebraMapInv
          (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v) = 0 :=
        _root_.SymmetricAlgebra.algebraMapInv_ι v
      rw [haug, map_zero, sub_zero, projectiveLine.ι_eq_smul_coord_add_smul_coord R 0 v,
        show (0 : Fin 2).rev = 1 from rfl, Algebra.smul_def, Algebra.smul_def]
      exact I.add_mem (I.mul_mem_left _ hs0) (I.mul_mem_left _ hs1)
    | add a b ha hb =>
      rw [map_add, map_add, add_sub_add_comm]
      exact I.add_mem ha hb
    | mul a b ha hb =>
      rw [map_mul, map_mul]
      have heq : a * b - algebraMap R _ (_root_.SymmetricAlgebra.algebraMapInv a) *
            algebraMap R _ (_root_.SymmetricAlgebra.algebraMapInv b) =
          (a - algebraMap R _ (_root_.SymmetricAlgebra.algebraMapInv a)) * b +
            algebraMap R _ (_root_.SymmetricAlgebra.algebraMapInv a) *
              (b - algebraMap R _ (_root_.SymmetricAlgebra.algebraMapInv b)) := by ring
      rw [heq]
      exact I.add_mem (I.mul_mem_right b ha) (I.mul_mem_left _ hb)
  intro z hz
  have haug : _root_.SymmetricAlgebra.algebraMapInv z = 0 :=
    TauCeti.SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp hz
  have hzI := hsub z
  rw [haug, map_zero, sub_zero] at hzI
  exact hzI

/-- The universal pencil morphism `ℙ¹_{R_a} ⟶ ℙᵍ_K`,
`([s₀ : s₁], a) ↦ [s₁ : a₀ s₀ : … : a_{g-2} s₀ : s₀]`. -/
noncomputable def pencilMap (g : ℕ) (hg : 1 ≤ g) :
    projectiveLine (pencilBaseRing K g) ⟶ projSpace K g :=
  Proj.map (pencilGradedHom K g) (pencilGradedHom_irrelevant_le K g hg)

private lemma away_val_cast_sym {R : Type u} [CommRing R]
    {t₁ t₂ : _root_.SymmetricAlgebra R (Fin 2 → R)} (ht : t₁ = t₂)
    (w : Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) t₁) :
    (cast (by rw [ht]) w :
      Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) t₂).val =
      cast (by rw [ht]) w.val := by
  subst ht; rfl

lemma awayι_comp_pencilMap (g : ℕ) (hg : 1 ≤ g) (i : Fin 2) (m : Fin (g + 1))
    (hm : pencilGradedHom K g (MvPolynomial.X m) = projectiveLine.coord (pencilBaseRing K g) i) :
    projectiveLine.awayι (pencilBaseRing K g) i ≫ pencilMap K g hg =
      Spec.map (CommRingCat.ofHom (cast (by rw [hm])
        (Away.map (pencilGradedHom K g) (MvPolynomial.X m)))) ≫
        Proj.awayι (projSpaceGraded K g) (MvPolynomial.X m)
          (X_mem_projSpaceGraded K g m) one_pos := by
  let R := pencilBaseRing K g
  have haux : ∀ (t : _root_.SymmetricAlgebra R (Fin 2 → R))
      (ht : t = projectiveLine.coord R i)
      (hmem : t ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) 1)
      (f : Away (projSpaceGraded K g) (MvPolynomial.X m) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) t)
      (_ : Proj.awayι _ t hmem one_pos ≫ pencilMap K g hg =
        Spec.map (CommRingCat.ofHom f) ≫
          Proj.awayι (projSpaceGraded K g) (MvPolynomial.X m)
            (X_mem_projSpaceGraded K g m) one_pos),
      projectiveLine.awayι R i ≫ pencilMap K g hg =
        Spec.map (CommRingCat.ofHom (cast (by rw [ht]) f)) ≫
          Proj.awayι (projSpaceGraded K g) (MvPolynomial.X m)
            (X_mem_projSpaceGraded K g m) one_pos := by
    rintro t rfl _ _ h; exact h
  have h' := Proj.awayι_comp_map (pencilGradedHom K g)
    (pencilGradedHom_irrelevant_le K g hg) one_pos (MvPolynomial.X m)
    (X_mem_projSpaceGraded K g m)
  exact haux _ hm _ _ h'

private lemma away_map_pencil_algebraMap (g : ℕ) (m : Fin (g + 1)) (c : K) :
    Away.map (pencilGradedHom K g) (MvPolynomial.X m)
        (algebraMap K (Away (projSpaceGraded K g) (MvPolynomial.X m)) c) =
      algebraMap (pencilBaseRing K g)
        (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule (pencilBaseRing K g)
          (Fin 2 → pencilBaseRing K g))
          (pencilGradedHom K g (MvPolynomial.X m)))
        (algebraMap K (pencilBaseRing K g) c) := by
  let R := pencilBaseRing K g
  rw [HomogeneousLocalization.algebraMap_eq_comp, HomogeneousLocalization.algebraMap_eq_comp]
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.map (pencilGradedHom K g) _
      (HomogeneousLocalization.mk ⟨0, algebraMap K _ c, 1, one_mem _⟩)).val =
    (HomogeneousLocalization.mk ⟨0, algebraMap R _ (algebraMap K R c), 1, one_mem _⟩).val
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk]
  congr 1
  · change pencilRingHom K g (MvPolynomial.C c) = algebraMap R _ (MvPolynomial.C c)
    exact pencilRingHom_C K g c
  · exact Subtype.ext (map_one _)

/-- `pencilMap` lies over the structure map `Spec R_a ⟶ Spec K`. -/
lemma pencilMap_over (g : ℕ) (hg : 1 ≤ g) :
    pencilMap K g hg ≫ (projSpace K g ↘ Spec (.of K)) =
      (projectiveLine (pencilBaseRing K g) ↘ Spec (.of (pencilBaseRing K g))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (pencilBaseRing K g))) := by
  let R := pencilBaseRing K g
  let 𝒰 : (projectiveLine R).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) _ (projectiveLine.awayι R) (projectiveLine.exists_eq_awayι R)
  refine 𝒰.hom_ext _ _ fun (i : Fin 2) ↦ ?_
  change projectiveLine.awayι R i ≫ pencilMap K g hg ≫ (projSpace K g ↘ Spec (.of K)) =
    projectiveLine.awayι R i ≫ (projectiveLine R ↘ Spec (.of R)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R))
  have hchart (m : Fin (g + 1))
      (hm : pencilGradedHom K g (MvPolynomial.X m) = projectiveLine.coord R i) :
      projectiveLine.awayι R i ≫ pencilMap K g hg ≫ (projSpace K g ↘ Spec (.of K)) =
        projectiveLine.awayι R i ≫ (projectiveLine R ↘ Spec (.of R)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [← Category.assoc (projectiveLine.awayι R i) (projectiveLine R ↘ Spec (.of R)),
      projectiveLine.awayι_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← Category.assoc (projectiveLine.awayι R i) (pencilMap K g hg),
      awayι_comp_pencilMap K g hg i m hm, Category.assoc, over_projSpace,
      Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro c
    apply HomogeneousLocalization.val_injective
    have hcast_apply : ∀ (t : _root_.SymmetricAlgebra R (Fin 2 → R))
        (ht : t = projectiveLine.coord R i)
        (f : Away (projSpaceGraded K g) (MvPolynomial.X m) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) t)
        (x : Away (projSpaceGraded K g) (MvPolynomial.X m)),
        ((cast (by rw [ht]) f : Away (projSpaceGraded K g) (MvPolynomial.X m) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
            (projectiveLine.coord R i)) x) =
          cast (by rw [ht]) (f x) := by
      rintro t rfl f x; rfl
    change ((cast (by rw [hm]) (Away.map (pencilGradedHom K g) (MvPolynomial.X m)) :
      Away (projSpaceGraded K g) (MvPolynomial.X m) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
          (projectiveLine.coord R i))
        (algebraMap K (Away (projSpaceGraded K g) (MvPolynomial.X m)) c)).val = _
    rw [hcast_apply _ hm, away_val_cast_sym hm, away_map_pencil_algebraMap K g m c]
    generalize pencilGradedHom K g (MvPolynomial.X m) = t at hm
    subst hm
    rfl
  fin_cases i
  · exact hchart (Fin.last g) (pencilRingHom_X_last K g hg)
  · exact hchart 0 (pencilRingHom_X_zero K g)

/-- The infinity section `[0 : 1]` of `ℙ¹_{R_a}` maps constantly to `coordPointZero K g` under
`pencilMap`. -/
lemma infinitySection_comp_pencilMap (g : ℕ) (hg : 1 ≤ g) :
    projectiveLine.infinitySection (pencilBaseRing K g) ≫ pencilMap K g hg =
      Spec.map (CommRingCat.ofHom (algebraMap K (pencilBaseRing K g))) ≫
        coordPointZero K g := by
  let R := pencilBaseRing K g
  have hm0 : pencilGradedHom K g (MvPolynomial.X 0) = projectiveLine.coord R 1 :=
    pencilRingHom_X_zero K g
  rw [projectiveLine.infinitySection_def, projectiveLine.polynomialChartι_def,
    Category.assoc, Category.assoc, awayι_comp_pencilMap K g hg 1 0 hm0,
    coordPointZero_def, projSpaceChartIso_inv_eq, Category.assoc,
    Proj.basicOpenIsoSpec_inv_ι]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded K g)
    (X_mem_projSpaceGraded K g 0) z
  have hcast_apply : ∀ (t : _root_.SymmetricAlgebra R (Fin 2 → R))
      (ht : t = projectiveLine.coord R 1)
      (f : Away (projSpaceGraded K g) (MvPolynomial.X 0) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) t)
      (x : Away (projSpaceGraded K g) (MvPolynomial.X 0)),
      ((cast (by rw [ht]) f : Away (projSpaceGraded K g) (MvPolynomial.X 0) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
          (projectiveLine.coord R 1)) x) =
        cast (by rw [ht]) (f x) := by
    rintro t rfl f x; rfl
  have hmap_mk :
      (cast (by rw [hm0]) (Away.map (pencilGradedHom K g) (MvPolynomial.X 0)) :
        Away (projSpaceGraded K g) (MvPolynomial.X 0) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
            (projectiveLine.coord R 1))
        (Away.mk (projSpaceGraded K g) (X_mem_projSpaceGraded K g 0) n p hp) =
      Away.mk (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
        (projectiveLine.coord_mem R 1) n (pencilRingHom K g p)
        (pencilRingHom_mem_graded K g hp) := by
    apply HomogeneousLocalization.val_injective
    rw [hcast_apply _ hm0, away_val_cast_sym hm0, Away.val_mk]
    have h1 : Away.map (pencilGradedHom K g) (MvPolynomial.X 0)
        (Away.mk (projSpaceGraded K g) (X_mem_projSpaceGraded K g 0) n p hp) =
        Away.mk (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
          ((pencilGradedHom K g).map_mem (X_mem_projSpaceGraded K g 0)) n
          (pencilGradedHom K g p) ((pencilGradedHom K g).map_mem hp) :=
      Away.map_mk (pencilGradedHom K g) (MvPolynomial.X 0)
        (X_mem_projSpaceGraded K g 0) n p hp
    rw [h1, Away.val_mk]
    clear h1
    generalize pencilGradedHom K g (MvPolynomial.X 0) = t at hm0
    subst hm0
    rfl
  change Polynomial.evalRingHom (0 : R)
      (projectiveLine.awayEquivPolynomial R 1
        ((cast (by rw [hm0]) (Away.map (pencilGradedHom K g) (MvPolynomial.X 0)) :
          Away (projSpaceGraded K g) (MvPolynomial.X 0) →+*
            Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
              (projectiveLine.coord R 1))
          (Away.mk (projSpaceGraded K g) (X_mem_projSpaceGraded K g 0) n p hp))) =
    algebraMap K R (MvPolynomial.eval (0 : Fin g → K)
      (projSpaceAwayEquiv K g 0
        (Away.mk (projSpaceGraded K g) (X_mem_projSpaceGraded K g 0) n p hp)))
  rw [hmap_mk, projectiveLine.awayEquivPolynomial_mk, projSpaceAwayEquiv_mk]
  -- Compare two ring homs `MvPolynomial (Fin (g + 1)) K →+* R` on generators `C c` and `X j`.
  have heval :
      ((Polynomial.evalRingHom (0 : R)).comp
          ((projectiveLine.dehomogenize R 1).toRingHom.comp (pencilRingHom K g))) p =
        ((algebraMap K R).comp ((MvPolynomial.eval (0 : Fin g → K)).comp
          (TauCeti.dehomogenize (R := K) 0).toRingHom)) p := by
    suffices hring :
        (Polynomial.evalRingHom (0 : R)).comp
          ((projectiveLine.dehomogenize R 1).toRingHom.comp (pencilRingHom K g)) =
        (algebraMap K R).comp ((MvPolynomial.eval (0 : Fin g → K)).comp
          (TauCeti.dehomogenize (R := K) 0).toRingHom) from DFunLike.congr_fun hring p
    apply MvPolynomial.ringHom_ext
    · intro c
      change Polynomial.eval (0 : R)
          (projectiveLine.dehomogenize R 1 (pencilRingHom K g (MvPolynomial.C c))) =
        algebraMap K R (MvPolynomial.eval (0 : Fin g → K)
          (TauCeti.dehomogenize (R := K) 0 (MvPolynomial.C c)))
      rw [pencilRingHom_C, AlgHom.commutes, MvPolynomial.C_eq_algebraMap,
        MvPolynomial.C_eq_algebraMap, AlgHom.commutes, Polynomial.algebraMap_eq,
        Polynomial.eval_C]
      simp only [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
      rfl
    · intro j
      change Polynomial.eval (0 : R)
          (projectiveLine.dehomogenize R 1 (pencilRingHom K g (MvPolynomial.X j))) =
        algebraMap K R (MvPolynomial.eval (0 : Fin g → K)
          (TauCeti.dehomogenize (R := K) 0 (MvPolynomial.X j)))
      by_cases h0 : j = 0
      · subst h0
        rw [pencilRingHom_X_zero, projectiveLine.dehomogenize_coord_self, Polynomial.eval_one,
          TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one, map_one]
      · have hdehom_X : MvPolynomial.eval (0 : Fin g → K)
            (TauCeti.dehomogenize (R := K) 0 (MvPolynomial.X j)) = 0 := by
          obtain ⟨r, rfl⟩ : ∃ r : Fin g, r.succ = j := Fin.exists_succ_eq.mpr h0
          rw [show (r.succ : Fin (g + 1)) = (0 : Fin (g + 1)).succAbove r from rfl,
            TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove, MvPolynomial.eval_X,
            Pi.zero_apply]
        by_cases hlast : j = Fin.last g
        · subst hlast
          rw [pencilRingHom_X_last K g hg, show (0 : Fin 2) = (1 : Fin 2).rev from rfl,
            projectiveLine.dehomogenize_coord_rev, Polynomial.eval_X, hdehom_X, map_zero]
        · rw [pencilRingHom_X_mid K g j h0 hlast, map_mul, AlgHom.commutes,
            show (0 : Fin 2) = (1 : Fin 2).rev from rfl, projectiveLine.dehomogenize_coord_rev,
            Polynomial.eval_mul, Polynomial.eval_X, mul_zero, hdehom_X, map_zero]
  exact heval

/-- Explicit polynomial equivalence `K[Y₀, …, Y_{g-1}] ≃ₐ[K] (K[a₀, …, a_{g-2}])[T]`
sending `Y₀ ↦ T` and `Y_{1+i} ↦ C(a_i)`. -/
private noncomputable def pencilChartAlgEquiv (g : ℕ) (hg : 1 ≤ g) :
    MvPolynomial (Fin g) K ≃ₐ[K] (pencilBaseRing K g)[X] := by
  let R := pencilBaseRing K g
  let toFun : MvPolynomial (Fin g) K →ₐ[K] R[X] :=
    MvPolynomial.aeval fun i : Fin g ↦
      if h0 : i.val = 0 then Polynomial.X
      else Polynomial.C (MvPolynomial.X ⟨i.val - 1, by omega⟩)
  let baseToMv : R →ₐ[K] MvPolynomial (Fin g) K :=
    MvPolynomial.aeval fun k : Fin (g - 1) ↦
      MvPolynomial.X ⟨k.val + 1, by omega⟩
  let invFun : R[X] →ₐ[K] MvPolynomial (Fin g) K :=
    Polynomial.eval₂AlgHom baseToMv (MvPolynomial.X ⟨0, by omega⟩) (fun _ ↦ Commute.all _ _)
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · apply Polynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro k
      have hne : (⟨k.val + 1, by omega⟩ : Fin g).val ≠ 0 := Nat.succ_ne_zero k.val
      change toFun (invFun (Polynomial.C (MvPolynomial.X k))) = Polynomial.C (MvPolynomial.X k)
      dsimp only [invFun, baseToMv, toFun]
      rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, invFun, Polynomial.eval₂AlgHom_apply,
        Polynomial.eval₂_X, toFun, MvPolynomial.aeval_X, ↓reduceDIte]
  · apply MvPolynomial.algHom_ext
    intro i
    by_cases h0 : i.val = 0
    · have hi : (⟨0, by omega⟩ : Fin g) = i := Fin.ext h0.symm
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toFun, MvPolynomial.aeval_X, h0, ↓reduceDIte,
        invFun, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X, hi]
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin g) = i :=
        Fin.ext (show i.val - 1 + 1 = i.val by omega)
      change invFun (toFun (MvPolynomial.X i)) = MvPolynomial.X i
      dsimp only [toFun, invFun, baseToMv]
      rw [MvPolynomial.aeval_X]
      simp only [h0, ↓reduceDIte]
      rw [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_C, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_X, hi]

/-- The preimage of `D₊(X_g)` under `pencilMap` is the affine-line chart `D₊(s₀)`. -/
lemma pencilMap_preimage_basicOpen_last (g : ℕ) (hg : 1 ≤ g) :
    pencilMap K g hg ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g)) =
      Proj.basicOpen
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule (pencilBaseRing K g)
          (Fin 2 → pencilBaseRing K g))
        (projectiveLine.coord (pencilBaseRing K g) 0) := by
  rw [pencilMap, Proj.map_preimage_basicOpen, pencilGradedHom_apply, pencilRingHom_X_last K g hg]

/-- **Chart isomorphism**: `pencilMap` restricts over `D₊(X_g) ⊆ ℙᵍ` to an isomorphism
`D₊(s₀) ≅ D₊(X_g)`. -/
theorem isIso_morphismRestrict_pencilMap_last (g : ℕ) (hg : 1 ≤ g) :
    IsIso (pencilMap K g hg ∣_
      Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))) := by
  let R := pencilBaseRing K g
  let D_last : (projSpace K g).Opens :=
    Proj.basicOpen (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))
  let D_0 : (projectiveLine R).Opens :=
    Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
      (projectiveLine.coord R 0)
  have hm_last : pencilGradedHom K g (MvPolynomial.X (Fin.last g)) = projectiveLine.coord R 0 :=
    pencilRingHom_X_last K g hg
  let φ_away : Away (projSpaceGraded K g) (MvPolynomial.X (Fin.last g)) →+*
      Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
        (projectiveLine.coord R 0) :=
    cast (by rw [hm_last]) (Away.map (pencilGradedHom K g) (MvPolynomial.X (Fin.last g)))
  -- Prove `φ_away` is bijective by identifying it with `pencilChartAlgEquiv K g hg`.
  have hφ_eq : (projectiveLine.awayEquivPolynomial R 0).toRingHom.comp φ_away =
      (pencilChartAlgEquiv K g hg).toAlgHom.toRingHom.comp
        (projSpaceAwayEquiv K g (Fin.last g)).toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded K g)
      (X_mem_projSpaceGraded K g (Fin.last g)) z
    have hcast_apply : ∀ (t : _root_.SymmetricAlgebra R (Fin 2 → R))
        (ht : t = projectiveLine.coord R 0)
        (f : Away (projSpaceGraded K g) (MvPolynomial.X (Fin.last g)) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) t)
        (x : Away (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))),
        ((cast (by rw [ht]) f : Away (projSpaceGraded K g) (MvPolynomial.X (Fin.last g)) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
            (projectiveLine.coord R 0)) x) =
          cast (by rw [ht]) (f x) := by
      rintro t rfl f x; rfl
    have hmap_mk : φ_away (Away.mk (projSpaceGraded K g)
          (X_mem_projSpaceGraded K g (Fin.last g)) n p hp) =
        Away.mk (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
          (projectiveLine.coord_mem R 0) n (pencilRingHom K g p)
          (pencilRingHom_mem_graded K g hp) := by
      apply HomogeneousLocalization.val_injective
      dsimp only [φ_away]
      rw [hcast_apply _ hm_last, away_val_cast_sym hm_last, Away.val_mk]
      have h1 := Away.map_mk (pencilGradedHom K g) (MvPolynomial.X (Fin.last g))
        (X_mem_projSpaceGraded K g (Fin.last g)) n p hp
      rw [h1, Away.val_mk]
      clear φ_away h1
      generalize pencilGradedHom K g (MvPolynomial.X (Fin.last g)) = t at hm_last
      subst hm_last
      rfl
    change projectiveLine.awayEquivPolynomial R 0
        (φ_away (Away.mk (projSpaceGraded K g) (X_mem_projSpaceGraded K g (Fin.last g)) n p hp)) =
      pencilChartAlgEquiv K g hg
        (projSpaceAwayEquiv K g (Fin.last g)
          (Away.mk (projSpaceGraded K g) (X_mem_projSpaceGraded K g (Fin.last g)) n p hp))
    rw [hmap_mk, projectiveLine.awayEquivPolynomial_mk, projSpaceAwayEquiv_mk]
    suffices hring :
        (projectiveLine.dehomogenize R 0).toRingHom.comp (pencilRingHom K g) =
        (pencilChartAlgEquiv K g hg).toAlgHom.toRingHom.comp
          (TauCeti.dehomogenize (R := K) (Fin.last g)).toRingHom from DFunLike.congr_fun hring p
    apply MvPolynomial.ringHom_ext
    · intro c
      change (projectiveLine.dehomogenize R 0) (pencilRingHom K g (MvPolynomial.C c)) =
        pencilChartAlgEquiv K g hg
          (TauCeti.dehomogenize (R := K) (Fin.last g) (MvPolynomial.C c))
      rw [pencilRingHom_C, AlgHom.commutes, MvPolynomial.C_eq_algebraMap,
        MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgEquiv.commutes]
      exact (IsScalarTower.algebraMap_apply K R R[X] c).symm
    · intro j
      change (projectiveLine.dehomogenize R 0) (pencilRingHom K g (MvPolynomial.X j)) =
        pencilChartAlgEquiv K g hg
          (TauCeti.dehomogenize (R := K) (Fin.last g) (MvPolynomial.X j))
      by_cases hlast : j = Fin.last g
      · subst hlast
        rw [pencilRingHom_X_last K g hg, projectiveLine.dehomogenize_coord_self,
          TauCeti.dehomogenize_X, Fin.insertNth_apply_same, map_one]
      · obtain ⟨i, rfl⟩ : ∃ i : Fin g, j = i.castSucc :=
          ⟨⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              fun h ↦ hlast (Fin.ext h)⟩, Fin.ext rfl⟩
        have hsucc : (i.castSucc : Fin (g + 1)) = (Fin.last g).succAbove i :=
          (congrFun Fin.succAbove_last i).symm
        rw [hsucc, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove, ← hsucc]
        by_cases h0 : i.val = 0
        · have h0c : (i.castSucc : Fin (g + 1)) = 0 := Fin.ext h0
          rw [h0c, pencilRingHom_X_zero, show (1 : Fin 2) = (0 : Fin 2).rev from rfl,
            projectiveLine.dehomogenize_coord_rev]
          simp [pencilChartAlgEquiv, h0]
        · have h0c : (i.castSucc : Fin (g + 1)) ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
          rw [pencilRingHom_X_mid K g i.castSucc h0c hlast, map_mul, AlgHom.commutes,
            projectiveLine.dehomogenize_coord_self, mul_one, Polynomial.algebraMap_eq]
          simp [pencilChartAlgEquiv, h0]
  have hbij : Function.Bijective φ_away := by
    have hcomp_bij : Function.Bijective
        ((projectiveLine.awayEquivPolynomial R 0).toRingHom.comp φ_away) := by
      rw [hφ_eq]
      exact (pencilChartAlgEquiv K g hg).bijective.comp
        (projSpaceAwayEquiv K g (Fin.last g)).bijective
    exact (Function.Bijective.of_comp_iff'
      (projectiveLine.awayEquivPolynomial R 0).bijective φ_away).mp hcomp_bij
  have hiso_ring : IsIso (CommRingCat.ofHom φ_away) :=
    (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom φ_away)).mpr hbij
  have hiso_spec : IsIso (Spec.map (CommRingCat.ofHom φ_away)) := inferInstance
  -- Transfer `IsIso` from `Spec.map (ofHom φ_away)` to `pencilMap ∣_ D_last`.
  let e_src : Spec (.of (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
      (projectiveLine.coord R 0))) ≅ (pencilMap K g hg ⁻¹ᵁ D_last : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq
      (projectiveLine.awayι R 0) (pencilMap K g hg ⁻¹ᵁ D_last).ι (by
        rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι,
          pencilMap_preimage_basicOpen_last K g hg])
  let e_tgt : Spec (.of (Away (projSpaceGraded K g) (MvPolynomial.X (Fin.last g)))) ≅
      (D_last : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq
      (Proj.awayι (projSpaceGraded K g) (MvPolynomial.X (Fin.last g))
        (X_mem_projSpaceGraded K g (Fin.last g)) one_pos)
      D_last.ι
      (by rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι])
  have hcomm : e_src.hom ≫ (pencilMap K g hg ∣_ D_last) =
      Spec.map (CommRingCat.ofHom φ_away) ≫ e_tgt.hom := by
    rw [← cancel_mono D_last.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact awayι_comp_pencilMap K g hg 0 (Fin.last g) hm_last
  have hfactor : pencilMap K g hg ∣_ D_last =
      e_src.inv ≫ Spec.map (CommRingCat.ofHom φ_away) ≫ e_tgt.hom := by
    rw [← hcomm, Iso.inv_hom_id_assoc]
  rw [hfactor]
  infer_instance

/-- The inclusion of the origin fiber `ℙ¹_K ⟶ ℙ¹_{R_a}` over
`a = 0 : Spec K ⟶ Spec R_a`. -/
noncomputable def pencilOriginIncl (g : ℕ) :
    projectiveLine K ⟶ projectiveLine (pencilBaseRing K g) :=
  let R := pencilBaseRing K g
  let _ : Algebra R K := (MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K))).toAlgebra
  (Proj.symmetricAlgebraMapIso K (TensorProduct.piScalarRight R K K (Fin 2))).hom ≫
    (Proj.symmetricAlgebraScalarTensorIso R K (Fin 2 → R)).hom ≫
      Proj.baseChangeProjection
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) K

/-- The origin inclusion `pencilOriginIncl` identifies `ℙ¹_K` with the scheme-theoretic fiber of
`ℙ¹_{R_a} ⟶ Spec R_a` over `a = 0`. -/
theorem isPullback_pencilOriginIncl (g : ℕ) :
    IsPullback (pencilOriginIncl K g) (projectiveLine K ↘ Spec (.of K))
      (projectiveLine (pencilBaseRing K g) ↘ Spec (.of (pencilBaseRing K g)))
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K))))) := by
  let R := pencilBaseRing K g
  let _ : Algebra R K := (MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K))).toAlgebra
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  refine (Proj.isPullback_symmetricAlgebra_baseChange R K (Fin 2 → R)).of_iso
    (Proj.symmetricAlgebraMapIso K (TensorProduct.piScalarRight R K K (Fin 2))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, pencilOriginIncl, Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
      Proj.symmetricAlgebraMapIso_hom_projToSpec]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

/-- **Specialization to the origin**: the fiber of `pencilMap` over the origin `a = 0` of
`Spec R_a` is the coordinate line `coordLineIncl K g`. -/
theorem pencilOriginIncl_comp_pencilMap (g : ℕ) (hg : 1 ≤ g) :
    pencilOriginIncl K g ≫ pencilMap K g hg = coordLineIncl K g hg := by
  let R := pencilBaseRing K g
  let _ : Algebra R K := (MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K))).toAlgebra
  have halg_eq : ∀ r : R, algebraMap R K r =
      MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K)) r := fun _ ↦ rfl
  have hcomp_eq : pencilOriginIncl K g ≫ pencilMap K g hg =
      Proj.map (coordLineGradedHom K g) (coordLineGradedHom_irrelevant_le K g hg) := by
    rw [pencilOriginIncl, pencilMap, Proj.symmetricAlgebraMapIso_hom,
      Proj.symmetricAlgebraScalarTensorIso_hom, Proj.baseChangeProjection_def,
      Category.assoc, Category.assoc, ← Proj.map_comp, ← Proj.map_comp, ← Proj.map_comp]
    refine Proj.map_congr ?_ _ _
    apply GradedRingHom.ext
    intro p
    let mapLin := _root_.SymmetricAlgebra.map K
      (TensorProduct.piScalarRight R K K (Fin 2)).toLinearMap
    let scalEq := _root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := K)
      (M := Fin 2 → R)
    simp only [GradedRingHom.comp_apply, _root_.SymmetricAlgebra.gradedMap_apply,
      TauCeti.GradedAlgebra.baseChangeMap_apply, pencilGradedHom_apply, coordLineGradedHom_apply]
    rw [show TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom
        (1 ⊗ₜ[R] pencilRingHom K g p) = scalEq (1 ⊗ₜ[R] pencilRingHom K g p) from
      TensorProduct.scalarTensorGradedAlgHom_apply _]
    change mapLin (scalEq (1 ⊗ₜ[R] pencilRingHom K g p)) = coordLineAlgHom K g p
    let Φ : MvPolynomial (Fin (g + 1)) K →+* _root_.SymmetricAlgebra K (Fin 2 → K) :=
      mapLin.toRingHom.comp (scalEq.toAlgEquiv.toAlgHom.toRingHom.comp
        ((Algebra.TensorProduct.includeRight (R := R) (A := K)
          (B := _root_.SymmetricAlgebra R (Fin 2 → R))).toRingHom.comp (pencilRingHom K g)))
    suffices hring : Φ = (coordLineAlgHom K g).toRingHom from DFunLike.congr_fun hring p
    have hcoord_eq (S : Type u) [CommRing S] (i : Fin 2) :
        projectiveLine.coord S i =
          _root_.SymmetricAlgebra.ι S (Fin 2 → S) (Pi.single i (1 : S)) := by
      have hne : i.rev ≠ i := by fin_cases i <;> decide
      rw [projectiveLine.ι_eq_smul_coord_add_smul_coord S i (Pi.single i (1 : S)),
        Pi.single_eq_same, Pi.single_eq_of_ne hne, one_smul, zero_smul, add_zero]
    have hcoord : ∀ i : Fin 2,
        mapLin (scalEq (1 ⊗ₜ[R] projectiveLine.coord R i)) = projectiveLine.coord K i := by
      intro i
      rw [hcoord_eq R i, hcoord_eq K i,
        show scalEq (1 ⊗ₜ[R]
            _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i (1 : R))) =
          _root_.SymmetricAlgebra.ι K (K ⊗[R] (Fin 2 → R))
            (1 ⊗ₜ[R] Pi.single i (1 : R)) from
        _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι _ _,
        show mapLin (_root_.SymmetricAlgebra.ι K (K ⊗[R] (Fin 2 → R))
            (1 ⊗ₜ[R] Pi.single i (1 : R))) =
          _root_.SymmetricAlgebra.ι K (Fin 2 → K)
            ((TensorProduct.piScalarRight R K K (Fin 2)) (1 ⊗ₜ[R] Pi.single i (1 : R))) from
        _root_.SymmetricAlgebra.map_apply_ι K _ _]
      congr 1
      ext k
      rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
      change algebraMap R K (Pi.single (M := fun _ ↦ R) i (1 : R) k) * (1 : K) =
        Pi.single (M := fun _ ↦ K) i (1 : K) k
      rw [mul_one, halg_eq]
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have halg_R : ∀ r : R,
        mapLin (scalEq (1 ⊗ₜ[R] algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r)) =
        algebraMap K (_root_.SymmetricAlgebra K (Fin 2 → K))
          (MvPolynomial.eval (fun _ : Fin (g - 1) ↦ (0 : K)) r) := by
      intro r
      have htmul : (1 : K) ⊗ₜ[R] algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r =
          algebraMap K (K ⊗[R] _root_.SymmetricAlgebra R (Fin 2 → R)) (algebraMap R K r) := by
        rw [Algebra.TensorProduct.algebraMap_apply,
          show algebraMap K K (algebraMap R K r) = algebraMap R K r from rfl,
          ← mul_one (algebraMap R K r), ← Algebra.smul_def, TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
      rw [htmul]
      have h1 := scalEq.toAlgEquiv.commutes (algebraMap R K r)
      change mapLin (scalEq.toAlgEquiv (algebraMap K _ (algebraMap R K r))) = _
      rw [h1, AlgHom.commutes, halg_eq]
    apply MvPolynomial.ringHom_ext
    · intro c
      change mapLin (scalEq (1 ⊗ₜ[R] pencilRingHom K g (MvPolynomial.C c))) =
        coordLineAlgHom K g (MvPolynomial.C c)
      rw [pencilRingHom_C, halg_R, MvPolynomial.eval_C, MvPolynomial.C_eq_algebraMap,
        AlgHom.commutes]
    · intro j
      change mapLin (scalEq (1 ⊗ₜ[R] pencilRingHom K g (MvPolynomial.X j))) =
        coordLineAlgHom K g (MvPolynomial.X j)
      by_cases h0 : j = 0
      · subst h0
        rw [pencilRingHom_X_zero, hcoord 1, coordLineAlgHom_X]
        simp
      · by_cases hlast : j = Fin.last g
        · subst hlast
          rw [pencilRingHom_X_last K g hg, hcoord 0, coordLineAlgHom_X]
          simp [h0]
        · have hj0 : j.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hjl : j.val ≠ g := fun h ↦ hlast (Fin.ext h)
          have hidx : j.val - 1 < g - 1 := by have := j.isLt; omega
          rw [pencilRingHom_X_mid K g j h0 hlast,
            show (1 : K) ⊗ₜ[R] (algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R))
                (MvPolynomial.X ⟨j.val - 1, hidx⟩) * projectiveLine.coord R 0) =
              ((1 : K) ⊗ₜ[R] algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R))
                (MvPolynomial.X ⟨j.val - 1, hidx⟩)) *
              ((1 : K) ⊗ₜ[R] projectiveLine.coord R 0) by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one],
            map_mul, map_mul, halg_R, MvPolynomial.eval_X, map_zero, zero_mul, coordLineAlgHom_X]
          simp [h0, hlast]
  rw [hcomp_eq]
  -- Compare `Proj.map (coordLineGradedHom K g) _` and `coordLineIncl K g hg` on both charts.
  have h0_ne : (0 : Fin (g + 1)) ≠ Fin.last g := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  let 𝒰 : (projectiveLine K).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) _ (projectiveLine.awayι K) (projectiveLine.exists_eq_awayι K)
  refine 𝒰.hom_ext _ _ fun (i : Fin 2) ↦ ?_
  change projectiveLine.awayι K i ≫
      Proj.map (coordLineGradedHom K g) (coordLineGradedHom_irrelevant_le K g hg) =
    projectiveLine.awayι K i ≫ coordLineIncl K g hg
  have hchart (m : Fin (g + 1)) (hm : coordLineGradedHom K g (MvPolynomial.X m) =
      projectiveLine.coord K i) :
      projectiveLine.awayι K i ≫
          Proj.map (coordLineGradedHom K g) (coordLineGradedHom_irrelevant_le K g hg) =
        projectiveLine.awayι K i ≫ coordLineIncl K g hg := by
    rw [awayι_comp_coordLineIncl K g hg i m hm]
    have haux : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
        (ht : t = projectiveLine.coord K i)
        (hmem : t ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) 1)
        (f : Away (projSpaceGraded K g) (MvPolynomial.X m) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t)
        (_ : Proj.awayι _ t hmem one_pos ≫
          Proj.map (coordLineGradedHom K g) (coordLineGradedHom_irrelevant_le K g hg) =
          Spec.map (CommRingCat.ofHom f) ≫
            Proj.awayι (projSpaceGraded K g) (MvPolynomial.X m)
              (X_mem_projSpaceGraded K g m) one_pos),
        projectiveLine.awayι K i ≫
          Proj.map (coordLineGradedHom K g) (coordLineGradedHom_irrelevant_le K g hg) =
          Spec.map (CommRingCat.ofHom (cast (by rw [ht]) f)) ≫
            Proj.awayι (projSpaceGraded K g) (MvPolynomial.X m)
              (X_mem_projSpaceGraded K g m) one_pos := by
      rintro t rfl _ _ h; exact h
    exact haux _ hm _ _ (Proj.awayι_comp_map (coordLineGradedHom K g)
      (coordLineGradedHom_irrelevant_le K g hg) one_pos (MvPolynomial.X m)
      (X_mem_projSpaceGraded K g m))
  fin_cases i
  · exact hchart (Fin.last g) (by simp [h0_ne.symm])
  · exact hchart 0 (by simp)

end PencilMapDef

end TauCeti.AlgebraicGeometry.AbelianVariety
