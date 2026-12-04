/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.ProjSpaceSlice

/-!
# The Coordinate Line in `ℙᵍ` and Chart Ideal Computations

This module constructs the coordinate line closed immersion
`coordLineIncl K g hg : projectiveLine K ⟶ projSpace K g`,
`[X₀ : X₁] ↦ [X₁ : 0 : … : 0 : X₀]`, proves that it sends `projectiveLine.infinitySection K`
(`= [0 : 1]`) to `coordPointZero K g` (`= [1 : 0 : … : 0]`), and computes the explicit affine
chart ideals of both `coordLineIncl K g hg` and `coordPointZero K g` on every standard chart
`D₊(Xₘ)` of `projSpace K g`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization Opposite TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

section CoordLineDef

variable (K : Type u) [CommRing K]

/-- The graded `K`-algebra map `K[Z₀, …, Z_g] → Sym_K(K²)` defining the coordinate line
`[X₀ : X₁] ↦ [X₁ : 0 : … : 0 : X₀]`. -/
noncomputable def coordLineAlgHom (g : ℕ) :
    MvPolynomial (Fin (g + 1)) K →ₐ[K] _root_.SymmetricAlgebra K (Fin 2 → K) :=
  MvPolynomial.aeval fun j : Fin (g + 1) ↦
    if j = 0 then projectiveLine.coord K 1
    else if j = Fin.last g then projectiveLine.coord K 0
    else 0

@[simp]
lemma coordLineAlgHom_X (g : ℕ) (j : Fin (g + 1)) :
    coordLineAlgHom K g (X j) =
      if j = 0 then projectiveLine.coord K 1
      else if j = Fin.last g then projectiveLine.coord K 0
      else 0 := by
  simp [coordLineAlgHom]

lemma coordLineAlgHom_mem_graded (g : ℕ) {d : ℕ} {p : MvPolynomial (Fin (g + 1)) K}
    (hp : p ∈ projSpaceGraded K g d) :
    coordLineAlgHom K g p ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) d := by
  have h1 : ∀ j : Fin (g + 1),
      coordLineAlgHom K g (X j) ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) 1 := by
    intro j
    rw [coordLineAlgHom_X]
    split_ifs
    · exact projectiveLine.coord_mem K 1
    · exact projectiveLine.coord_mem K 0
    · exact zero_mem _
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  rw [MvPolynomial.as_sum p, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hdeg : ∑ j : Fin (g + 1), s j = d := by
    have hmem := hp (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hmem
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  refine Submodule.smul_mem _ (p.coeff s) ?_
  rw [← hdeg]
  have hprod : ∀ (S : Finset (Fin (g + 1))),
      (∏ j ∈ S, coordLineAlgHom K g (X j ^ s j)) ∈
        TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) (∑ j ∈ S, s j) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
      exact SetLike.mul_mem_graded (by simpa using SetLike.pow_mem_graded (s a) (h1 a)) ih
  exact hprod Finset.univ

/-- The graded ring homomorphism `K[Z₀, …, Z_g] →+*ᵍ Sym_K(K²)` of the coordinate line. -/
noncomputable def coordLineGradedHom (g : ℕ) :
    projSpaceGraded K g →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) where
  toRingHom := (coordLineAlgHom K g).toRingHom
  map_mem := fun hp ↦ coordLineAlgHom_mem_graded K g hp

@[simp]
lemma coordLineGradedHom_apply (g : ℕ) (p : MvPolynomial (Fin (g + 1)) K) :
    coordLineGradedHom K g p = coordLineAlgHom K g p := by rfl

lemma coordLineGradedHom_surjective (g : ℕ) (hg : 1 ≤ g) :
    Function.Surjective (coordLineGradedHom K g) := by
  have h0_ne : (0 : Fin (g + 1)) ≠ Fin.last g := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  suffices hmem : ∀ z : _root_.SymmetricAlgebra K (Fin 2 → K),
      z ∈ (coordLineAlgHom K g).range from fun y ↦ hmem y
  intro z
  induction z using _root_.SymmetricAlgebra.induction with
  | algebraMap r =>
    exact ⟨algebraMap K _ r, AlgHom.commutes (coordLineAlgHom K g) r⟩
  | ι v =>
    rw [projectiveLine.ι_eq_smul_coord_add_smul_coord K 0 v]
    have h0 : projectiveLine.coord K 0 ∈ (coordLineAlgHom K g).range :=
      ⟨X (Fin.last g), by simp [h0_ne.symm]⟩
    have h1 : projectiveLine.coord K 1 ∈ (coordLineAlgHom K g).range :=
      ⟨X 0, by simp⟩
    exact add_mem (Subalgebra.smul_mem _ h0 _) (Subalgebra.smul_mem _ h1 _)
  | add _ _ ha hb => exact add_mem ha hb
  | mul _ _ ha hb => exact mul_mem ha hb

lemma coordLineGradedHom_irrelevant_le (g : ℕ) (hg : 1 ≤ g) :
    HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGraded K g)).map (coordLineGradedHom K g) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (coordLineGradedHom_surjective K g hg)

/-- The coordinate line `ℙ¹_K ⟶ ℙᵍ_K`, `[X₀ : X₁] ↦ [X₁ : 0 : … : 0 : X₀]` (for `g ≥ 1`). -/
noncomputable def coordLineIncl (g : ℕ) (hg : 1 ≤ g) : projectiveLine K ⟶ projSpace K g :=
  Proj.map (coordLineGradedHom K g) (coordLineGradedHom_irrelevant_le K g hg)

instance isClosedImmersion_coordLineIncl (g : ℕ) (hg : 1 ≤ g) :
    IsClosedImmersion (coordLineIncl K g hg) :=
  Proj.isClosedImmersion_map _ _ (coordLineGradedHom_surjective K g hg)

private lemma away_val_cast {t₁ t₂ : _root_.SymmetricAlgebra K (Fin 2 → K)} (ht : t₁ = t₂)
    (w : Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t₁) :
    (cast (by rw [ht]) w :
      Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t₂).val =
      cast (by rw [ht]) w.val := by
  subst ht; rfl

private lemma away_map_coordLine_algebraMap (g : ℕ) (m : Fin (g + 1)) (c : K) :
    Away.map (coordLineGradedHom K g) (X m)
        (algebraMap K (Away (projSpaceGraded K g) (X m)) c) =
      algebraMap K (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (coordLineGradedHom K g (X m))) c := by
  rw [HomogeneousLocalization.algebraMap_eq_comp, HomogeneousLocalization.algebraMap_eq_comp]
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.map (coordLineGradedHom K g) _
      (HomogeneousLocalization.mk ⟨0, algebraMap K _ c, 1, one_mem _⟩)).val =
    (HomogeneousLocalization.mk ⟨0, algebraMap K _ c, 1, one_mem _⟩).val
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    HomogeneousLocalization.val_mk]
  congr 1
  · change coordLineAlgHom K g (algebraMap K _ c) = algebraMap K _ c
    exact AlgHom.commutes (coordLineAlgHom K g) c
  · exact Subtype.ext (map_one _)

lemma awayι_comp_coordLineIncl (g : ℕ) (hg : 1 ≤ g) (i : Fin 2) (m : Fin (g + 1))
    (hm : coordLineGradedHom K g (X m) = projectiveLine.coord K i) :
    projectiveLine.awayι K i ≫ coordLineIncl K g hg =
      Spec.map (CommRingCat.ofHom (cast (by rw [hm])
        (Away.map (coordLineGradedHom K g) (X m)))) ≫
        Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos := by
  have haux : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
      (ht : t = projectiveLine.coord K i)
      (hmem : t ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) 1)
      (f : Away (projSpaceGraded K g) (X m) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t)
      (_ : Proj.awayι _ t hmem one_pos ≫ coordLineIncl K g hg =
        Spec.map (CommRingCat.ofHom f) ≫
          Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos),
      projectiveLine.awayι K i ≫ coordLineIncl K g hg =
        Spec.map (CommRingCat.ofHom (cast (by rw [ht]) f)) ≫
          Proj.awayι (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m) one_pos := by
    rintro t rfl _ _ h; exact h
  have h' := Proj.awayι_comp_map (coordLineGradedHom K g)
    (coordLineGradedHom_irrelevant_le K g hg) one_pos (X m) (X_mem_projSpaceGraded K g m)
  exact haux _ hm _ _ h'

lemma coordLineIncl_over (g : ℕ) (hg : 1 ≤ g) :
    coordLineIncl K g hg ≫ (projSpace K g ↘ Spec (.of K)) =
      projectiveLine K ↘ Spec (.of K) := by
  have h0_ne : (0 : Fin (g + 1)) ≠ Fin.last g := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  let 𝒰 : (projectiveLine K).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) _ (projectiveLine.awayι K) (projectiveLine.exists_eq_awayι K)
  refine 𝒰.hom_ext _ _ fun (i : Fin 2) ↦ ?_
  change projectiveLine.awayι K i ≫ coordLineIncl K g hg ≫ (projSpace K g ↘ Spec (.of K)) =
    projectiveLine.awayι K i ≫ (projectiveLine K ↘ Spec (.of K))
  have hchart (m : Fin (g + 1)) (hm : coordLineGradedHom K g (X m) = projectiveLine.coord K i) :
      projectiveLine.awayι K i ≫ coordLineIncl K g hg ≫ (projSpace K g ↘ Spec (.of K)) =
        projectiveLine.awayι K i ≫ (projectiveLine K ↘ Spec (.of K)) := by
    rw [projectiveLine.awayι_over, ← Category.assoc,
      awayι_comp_coordLineIncl K g hg i m hm, Category.assoc, over_projSpace,
      Proj.awayι_toSpecCoeff, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro c
    apply HomogeneousLocalization.val_injective
    have hcast_apply : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
        (ht : t = projectiveLine.coord K i)
        (f : Away (projSpaceGraded K g) (X m) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t)
        (x : Away (projSpaceGraded K g) (X m)),
        ((cast (by rw [ht]) f : Away (projSpaceGraded K g) (X m) →+*
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
            (projectiveLine.coord K i)) x) =
          cast (by rw [ht]) (f x) := by
      rintro t rfl f x; rfl
    change ((cast (by rw [hm]) (Away.map (coordLineGradedHom K g) (X m)) :
      Away (projSpaceGraded K g) (X m) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
          (projectiveLine.coord K i))
        (algebraMap K (Away (projSpaceGraded K g) (X m)) c)).val = _
    rw [hcast_apply _ hm, away_val_cast K hm, away_map_coordLine_algebraMap K g m c]
    generalize coordLineGradedHom K g (X m) = t at hm
    subst hm
    rfl
  fin_cases i
  · exact hchart (Fin.last g) (by simp [h0_ne.symm])
  · exact hchart 0 (by simp)

instance isOver_coordLineIncl (g : ℕ) (hg : 1 ≤ g) :
    (coordLineIncl K g hg).IsOver (Spec (.of K)) :=
  ⟨coordLineIncl_over K g hg⟩

lemma coordLineIncl_preimage_basicOpen (g : ℕ) (hg : 1 ≤ g)
    (p : MvPolynomial (Fin (g + 1)) K) :
    coordLineIncl K g hg ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K g) p =
      Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (coordLineGradedHom K g p) :=
  Proj.map_preimage_basicOpen (coordLineGradedHom K g)
    (coordLineGradedHom_irrelevant_le K g hg) p

/-- The section `Xⱼ / Xₘ` on the standard affine open `D₊(Xₘ)` of `projSpace K g`. -/
noncomputable def projSpaceChartSec (g : ℕ) (m j : Fin (g + 1)) :
    Γ(projSpace K g, Proj.basicOpen (projSpaceGraded K g) (X m)) :=
  Proj.awayToSection (projSpaceGraded K g) (X m) (projSpaceAwayCoord K g m j)

lemma projSpaceChartSec_def (g : ℕ) (m j : Fin (g + 1)) :
    projSpaceChartSec K g m j =
      Proj.awayToSection (projSpaceGraded K g) (X m) (projSpaceAwayCoord K g m j) := by rfl

@[simp]
lemma projSpaceChartSec_self (g : ℕ) (m : Fin (g + 1)) :
    projSpaceChartSec K g m m = 1 := by
  simp [projSpaceChartSec, projSpaceAwayCoord_self]

private noncomputable def projSpaceAwaySecEquiv (g : ℕ) (m : Fin (g + 1)) :
    Away (projSpaceGraded K g) (X m) ≃+*
      Γ(projSpace K g, Proj.basicOpen (projSpaceGraded K g) (X m)) :=
  (Proj.basicOpenIsoAway (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m)
    one_pos).commRingCatIsoToRingEquiv

private lemma projSpaceAwaySecEquiv_apply (g : ℕ) (m : Fin (g + 1))
    (z : Away (projSpaceGraded K g) (X m)) :
    projSpaceAwaySecEquiv K g m z = Proj.awayToSection (projSpaceGraded K g) (X m) z := by
  change (Proj.basicOpenIsoAway (projSpaceGraded K g) (X m) (X_mem_projSpaceGraded K g m)
    one_pos).hom z = _
  rw [Proj.basicOpenIsoAway_hom]

private lemma away_cast_algebraMap {t₁ t₂ : _root_.SymmetricAlgebra K (Fin 2 → K)}
    (ht : t₁ = t₂) (c : K) :
    (cast (by rw [ht]) (algebraMap K
      (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t₁) c) :
      Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t₂) =
      algebraMap K _ c := by
  subst ht; rfl

private lemma away_map_coordLine_projSpaceAwayCoord (g : ℕ) (i : Fin 2) (m j : Fin (g + 1))
    (hm : coordLineGradedHom K g (X m) = projectiveLine.coord K i) :
    (cast (by rw [hm]) (Away.map (coordLineGradedHom K g) (X m)
      (projSpaceAwayCoord K g m j)) :
      Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (projectiveLine.coord K i)) =
      Away.mk (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (projectiveLine.coord_mem K i) 1 (coordLineAlgHom K g (X j))
        (by
          rw [smul_eq_mul, mul_one]
          exact coordLineAlgHom_mem_graded K g (X_mem_projSpaceGraded K g j)) := by
  apply HomogeneousLocalization.val_injective
  rw [away_val_cast K hm, Away.val_mk]
  have h1 : Away.map (coordLineGradedHom K g) (X m) (projSpaceAwayCoord K g m j) =
      Away.mk (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        ((coordLineGradedHom K g).map_mem (X_mem_projSpaceGraded K g m)) 1
        (coordLineGradedHom K g (X j))
        (by
          rw [smul_eq_mul, mul_one]
          exact (coordLineGradedHom K g).map_mem (X_mem_projSpaceGraded K g j)) := by
    rw [projSpaceAwayCoord_def, Away.map_mk]
  rw [h1, Away.val_mk]
  have hcast : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
      (ht : t = projectiveLine.coord K i),
      (cast (by rw [ht]) (Localization.mk (coordLineGradedHom K g (X j))
        (⟨t ^ 1, 1, rfl⟩ : Submonoid.powers t)) :
        Localization (Submonoid.powers (projectiveLine.coord K i))) =
      Localization.mk (coordLineAlgHom K g (X j))
        (⟨projectiveLine.coord K i ^ 1, 1, rfl⟩ :
          Submonoid.powers (projectiveLine.coord K i)) := by
    rintro t rfl; rfl
  exact hcast _ hm

/-- Helper identifying the ring map induced by `coordLineIncl` on a chart `D₊(Xₘ)` with
`coordLineGradedHom K g (X m) = projectiveLine.coord K i`. -/
private lemma coordLineIncl_away_chart_ringHom (g : ℕ) (hg : 1 ≤ g) (i : Fin 2)
    (m : Fin (g + 1)) (hm : coordLineGradedHom K g (X m) = projectiveLine.coord K i)
    (r₀ : Fin g)
    (hr₀ : ∀ r : Fin g, coordLineAlgHom K g (X (m.succAbove r)) =
      if r = r₀ then projectiveLine.coord K i.rev else 0) :
    let W_m := Proj.basicOpen (projSpaceGraded K g) (X m)
    let eTarget : Γ(projectiveLine K, coordLineIncl K g hg ⁻¹ᵁ W_m) ≃+* Polynomial K :=
      ((projectiveLine K).presheaf.mapIso (eqToIso (by
          rw [projectiveLine.image_awayι_top, ← hm]; rfl)).op).commRingCatIsoToRingEquiv.trans
        (projectiveLine.chartSectionsEquiv K i)
    let eDom : MvPolynomial (Fin g) K ≃+* Γ(projSpace K g, W_m) :=
      (projSpaceAwayEquiv K g m).symm.toRingEquiv.trans (projSpaceAwaySecEquiv K g m)
    eTarget.toRingHom.comp (((coordLineIncl K g hg).app W_m).hom.comp eDom.toRingHom) =
      (MvPolynomial.aeval (R := K) (S₁ := Polynomial K)
        (fun r : Fin g ↦ if r = r₀ then Polynomial.X else 0)).toRingHom := by
  dsimp only
  let W_m := Proj.basicOpen (projSpaceGraded K g) (X m)
  let eSec := projSpaceAwaySecEquiv K g m
  have heSec_apply := projSpaceAwaySecEquiv_apply K g m
  let eTarget : Γ(projectiveLine K, coordLineIncl K g hg ⁻¹ᵁ W_m) ≃+* Polynomial K :=
    ((projectiveLine K).presheaf.mapIso (eqToIso (by
        rw [projectiveLine.image_awayι_top, ← hm]; rfl)).op).commRingCatIsoToRingEquiv.trans
      (projectiveLine.chartSectionsEquiv K i)
  let eDom : MvPolynomial (Fin g) K ≃+* Γ(projSpace K g, W_m) :=
    (projSpaceAwayEquiv K g m).symm.toRingEquiv.trans eSec
  have happ_away : Proj.awayToSection (projSpaceGraded K g) (X m) ≫
      (coordLineIncl K g hg).app W_m =
      CommRingCat.ofHom (Away.map (coordLineGradedHom K g) (X m)) ≫
        Proj.awayToSection (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
          (coordLineGradedHom K g (X m)) := by
    dsimp only [W_m, coordLineIncl]
    rw [Scheme.Hom.app_eq_appLE]
    exact Proj.awayToSection_comp_appLE (coordLineGradedHom K g)
      (coordLineGradedHom_irrelevant_le K g hg) (X_mem_projSpaceGraded K g m)
  have heval : ∀ z : Away (projSpaceGraded K g) (X m),
      eTarget (((coordLineIncl K g hg).app W_m).hom (eSec z)) =
        projectiveLine.awayEquivPolynomial K i
          (cast (by rw [hm]) (Away.map (coordLineGradedHom K g) (X m) z)) := by
    intro z
    rw [heSec_apply]
    have hz := ConcreteCategory.congr_hom happ_away z
    change ((coordLineIncl K g hg).app W_m).hom
        (Proj.awayToSection (projSpaceGraded K g) (X m) z) =
      Proj.awayToSection _ (coordLineGradedHom K g (X m))
        (Away.map (coordLineGradedHom K g) (X m) z) at hz
    rw [hz]
    have hcast : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
        (ht : t = projectiveLine.coord K i)
        (w : Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t),
        projectiveLine.chartSectionsEquiv K i
          ((projectiveLine K).presheaf.map
            (eqToHom (by rw [ht, projectiveLine.image_awayι_top])).op
            (Proj.awayToSection _ t w)) =
          projectiveLine.awayEquivPolynomial K i (cast (by rw [ht]) w) := by
      rintro t rfl w
      exact projectiveLine.chartSectionsEquiv_awayToSection K i w
    exact hcast _ hm _
  apply RingHom.ext
  intro p
  change eTarget (((coordLineIncl K g hg).app W_m).hom (eDom p)) = _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : (projSpaceAwayEquiv K g m).symm (MvPolynomial.C c) =
        algebraMap K (Away (projSpaceGraded K g) (X m)) c := by
      rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes]
    change eTarget (((coordLineIncl K g hg).app W_m).hom
      (eSec ((projSpaceAwayEquiv K g m).symm (MvPolynomial.C c)))) = _
    rw [hC, heval, away_map_coordLine_algebraMap K g m c, away_cast_algebraMap K hm c,
      AlgEquiv.commutes]
    change Polynomial.C c = (MvPolynomial.aeval (R := K) _ (MvPolynomial.C c))
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
  | mul_X a r ha =>
    simp only [map_mul, ha]
    congr 1
    change eTarget (((coordLineIncl K g hg).app W_m).hom
      (eSec ((projSpaceAwayEquiv K g m).symm (X r)))) =
      (MvPolynomial.aeval (R := K) (S₁ := Polynomial K)
        (fun r : Fin g ↦ if r = r₀ then Polynomial.X else 0)) (X r)
    rw [heval, projSpaceAwayEquiv_symm_X, aeval_X,
      away_map_coordLine_projSpaceAwayCoord K g i m (m.succAbove r) hm,
      projectiveLine.awayEquivPolynomial_mk, hr₀ r]
    split_ifs
    · exact projectiveLine.dehomogenize_coord_rev K i
    · exact map_zero _

lemma infinitySection_comp_coordLineIncl (g : ℕ) (hg : 1 ≤ g) :
    projectiveLine.infinitySection K ≫ coordLineIncl K g hg = coordPointZero K g := by
  have hX0 : coordLineGradedHom K g (X 0) = projectiveLine.coord K 1 := by simp
  rw [projectiveLine.infinitySection_def, projectiveLine.polynomialChartι_def,
    Category.assoc, Category.assoc,
    awayι_comp_coordLineIncl K g hg 1 0 hX0, coordPointZero_def, projSpaceChartIso_inv_eq,
    Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  simp only [← Category.assoc]
  congr 1
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  have hcast_apply : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
      (ht : t = projectiveLine.coord K 1)
      (f : Away (projSpaceGraded K g) (X 0) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t)
      (x : Away (projSpaceGraded K g) (X 0)),
      ((cast (by rw [ht]) f : Away (projSpaceGraded K g) (X 0) →+*
        Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
          (projectiveLine.coord K 1)) x) =
        cast (by rw [ht]) (f x) := by
    rintro t rfl f x; rfl
  -- Compare via precomposition with `(projSpaceAwayEquiv K g 0).symm`.
  suffices hsuff : ∀ p : MvPolynomial (Fin g) K,
      (Polynomial.evalRingHom (0 : K))
        (projectiveLine.awayEquivPolynomial K 1
          (cast (by rw [hX0])
            (Away.map (coordLineGradedHom K g) (X 0) ((projSpaceAwayEquiv K g 0).symm p)))) =
        MvPolynomial.eval (0 : Fin g → K) p by
    apply RingHom.ext
    intro z
    have hz := hsuff (projSpaceAwayEquiv K g 0 z)
    rw [AlgEquiv.symm_apply_apply] at hz
    change (Polynomial.evalRingHom (0 : K))
        (projectiveLine.awayEquivPolynomial K 1
          ((cast (by rw [hX0]) (Away.map (coordLineGradedHom K g) (X 0)) :
            Away (projSpaceGraded K g) (X 0) →+*
              Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
                (projectiveLine.coord K 1)) z)) =
      MvPolynomial.eval (0 : Fin g → K) (projSpaceAwayEquiv K g 0 z)
    rw [hcast_apply _ hX0]
    exact hz
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : (projSpaceAwayEquiv K g 0).symm (MvPolynomial.C c) =
        algebraMap K (Away (projSpaceGraded K g) (X 0)) c := by
      rw [MvPolynomial.C_eq_algebraMap, AlgEquiv.commutes]
    rw [hC, MvPolynomial.eval_C, away_map_coordLine_algebraMap K g 0 c,
      away_cast_algebraMap K hX0 c, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_eq]
  | add a b ha hb =>
    have hcast_add : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
        (ht : t = projectiveLine.coord K 1)
        (u v : Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t),
        (cast (by rw [ht]) (u + v) :
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
            (projectiveLine.coord K 1)) =
          cast (by rw [ht]) u + cast (by rw [ht]) v := by
      rintro t rfl u v; rfl
    rw [map_add, map_add, hcast_add _ hX0, map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    have hcast_mul : ∀ (t : _root_.SymmetricAlgebra K (Fin 2 → K))
        (ht : t = projectiveLine.coord K 1)
        (u v : Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) t),
        (cast (by rw [ht]) (u * v) :
          Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
            (projectiveLine.coord K 1)) =
          cast (by rw [ht]) u * cast (by rw [ht]) v := by
      rintro t rfl u v; rfl
    rw [map_mul, map_mul, hcast_mul _ hX0, map_mul, map_mul, map_mul, ha, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, projSpaceAwayEquiv_symm_X,
      away_map_coordLine_projSpaceAwayCoord K g 1 0 (Fin.succAbove 0 j) hX0,
      projectiveLine.awayEquivPolynomial_mk, Fin.succAbove_zero, coordLineAlgHom_X]
    simp only [Fin.succ_ne_zero, ↓reduceIte]
    split_ifs
    · rw [show (0 : Fin 2) = (1 : Fin 2).rev by decide, projectiveLine.dehomogenize_coord_rev]
      simp
    · simp

/-- Kernel of `p ↦ aeval v p` when `v r = Polynomial.X` for `r = r₀` and `0` otherwise. -/
private lemma ker_aeval_single_X {n : ℕ} (r₀ : Fin n) :
    RingHom.ker (MvPolynomial.aeval (R := K) (S₁ := Polynomial K)
      (fun r : Fin n ↦ if r = r₀ then Polynomial.X else 0)).toRingHom =
      Ideal.span {MvPolynomial.X r | r ≠ r₀} := by
  let φ : MvPolynomial (Fin n) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval fun r ↦ if r = r₀ then Polynomial.X else 0
  let ψ : Polynomial K →ₐ[K] MvPolynomial (Fin n) K := Polynomial.aeval (MvPolynomial.X r₀)
  let J : Ideal (MvPolynomial (Fin n) K) := Ideal.span {MvPolynomial.X r | r ≠ r₀}
  have hsub_all : ∀ p : MvPolynomial (Fin n) K, p - ψ (φ p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : ψ (φ (MvPolynomial.C c)) = MvPolynomial.C c := by
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes]
      rw [hc, sub_self]
      exact J.zero_mem
    | add a b ha hb =>
      have : (a + b) - ψ (φ (a + b)) = (a - ψ (φ a)) + (b - ψ (φ b)) := by
        simp only [map_add]; ring
      rw [this]
      exact J.add_mem ha hb
    | mul_X a r ha =>
      by_cases hr : r = r₀
      · subst hr
        have h1 : a * X r - ψ (φ (a * X r)) = (a - ψ (φ a)) * X r := by
          simp [φ, ψ]; ring
        rw [h1]
        exact J.mul_mem_right _ ha
      · have h1 : a * X r - ψ (φ (a * X r)) = a * X r := by simp [φ, hr]
        rw [h1]
        exact J.mul_mem_left a (Ideal.subset_span ⟨r, hr, rfl⟩)
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have h0 : ψ (φ p) = 0 := by
      change ψ (φ.toRingHom p) = 0
      rw [hp, map_zero]
    have hsub := hsub_all p
    rw [h0, sub_zero] at hsub
    exact hsub
  · rw [Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    change φ (X r) = 0
    simp [φ, hr]

/-- Kernel of `MvPolynomial.eval 0` is generated by all variables `X r`. -/
private lemma ker_eval_zero (n : ℕ) :
    RingHom.ker (MvPolynomial.eval (0 : Fin n → K)) =
      Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) := by
  let J : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))
  have hsub_all : ∀ p : MvPolynomial (Fin n) K,
      p - MvPolynomial.C (MvPolynomial.eval (0 : Fin n → K) p) ∈ J := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb =>
      have : (a + b) - C (eval 0 (a + b)) = (a - C (eval 0 a)) + (b - C (eval 0 b)) := by
        simp only [map_add]; ring
      rw [this]
      exact J.add_mem ha hb
    | mul_X a r _ =>
      simp only [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
      exact J.mul_mem_left a (Ideal.subset_span ⟨r, rfl⟩)
  refine le_antisymm ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have hsub := hsub_all p
    rw [hp, map_zero, sub_zero] at hsub
    exact hsub
  · rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    simp [RingHom.mem_ker]

private lemma ker_eq_map_ker_comp_ringEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (e : R ≃+* S) (f : S →+* T) :
    RingHom.ker f = (RingHom.ker (f.comp e.toRingHom)).map e.toRingHom := by
  ext y
  constructor
  · intro hy
    have hx : e.symm y ∈ RingHom.ker (f.comp e.toRingHom) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply]
      exact hy
    have hmem := Ideal.mem_map_of_mem e.toRingHom hx
    rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at hmem
  · intro hy
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hx

/-- On every standard affine chart `D₊(Xₘ)` of `ℙᵍ`, the ideal of `coordLineIncl K g` is
generated by the coordinate sections `X_{i+1} / Xₘ` for `i : Fin (g - 1)`. -/
lemma ker_coordLineIncl_ideal (g : ℕ) (hg : 2 ≤ g) (m : Fin (g + 1)) :
    (coordLineIncl K g (by omega)).ker.ideal
        ⟨Proj.basicOpen (projSpaceGraded K g) (X m),
          Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K g m) one_pos⟩ =
      Ideal.span (Set.range fun i : Fin (g - 1) ↦
        projSpaceChartSec K g m ⟨i.1 + 1, by omega⟩) := by
  have hg1 : 1 ≤ g := by omega
  let W_m := Proj.basicOpen (projSpaceGraded K g) (X m)
  have hWm_aff : IsAffineOpen W_m :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K g m) one_pos
  let eSec := projSpaceAwaySecEquiv K g m
  have hker_of_chart (i : Fin 2) (hm : coordLineGradedHom K g (X m) = projectiveLine.coord K i)
      (r₀ : Fin g)
      (hr₀ : ∀ r : Fin g, coordLineAlgHom K g (X (m.succAbove r)) =
        if r = r₀ then projectiveLine.coord K i.rev else 0) :
      (coordLineIncl K g hg1).ker.ideal ⟨W_m, hWm_aff⟩ =
        Ideal.span {projSpaceChartSec K g m (m.succAbove r) | r ≠ r₀} := by
    let eTarget : Γ(projectiveLine K, coordLineIncl K g hg1 ⁻¹ᵁ W_m) ≃+* Polynomial K :=
      ((projectiveLine K).presheaf.mapIso (eqToIso (by
          rw [projectiveLine.image_awayι_top, ← hm]; rfl)).op).commRingCatIsoToRingEquiv.trans
        (projectiveLine.chartSectionsEquiv K i)
    let eDom : MvPolynomial (Fin g) K ≃+* Γ(projSpace K g, W_m) :=
      (projSpaceAwayEquiv K g m).symm.toRingEquiv.trans eSec
    have hcomp := coordLineIncl_away_chart_ringHom K g hg1 i m hm r₀ hr₀
    rw [Scheme.Hom.ker_apply]
    have hker_dom : RingHom.ker (((coordLineIncl K g hg1).app W_m).hom.comp eDom.toRingHom) =
        Ideal.span {MvPolynomial.X r | r ≠ r₀} := by
      have h1 : RingHom.ker (eTarget.toRingHom.comp
          (((coordLineIncl K g hg1).app W_m).hom.comp eDom.toRingHom)) =
          RingHom.ker (((coordLineIncl K g hg1).app W_m).hom.comp eDom.toRingHom) := by
        ext x; simp [RingHom.mem_ker]
      rw [← h1, hcomp, ker_aeval_single_X]
    rw [ker_eq_map_ker_comp_ringEquiv eDom ((coordLineIncl K g hg1).app W_m).hom,
      hker_dom, Ideal.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have heDom_X (r : Fin g) :
        eDom (X r) = projSpaceChartSec K g m (m.succAbove r) := by
      dsimp only [eDom, eSec]
      rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, projSpaceAwayEquiv_symm_X,
        projSpaceAwaySecEquiv_apply, projSpaceChartSec]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, (heDom_X r).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨X r, ⟨r, hr, rfl⟩, heDom_X r⟩
  by_cases hm0 : m = 0
  · subst hm0
    rw [hker_of_chart 1 (by simp) ⟨g - 1, by omega⟩ (fun r ↦ by
      rw [Fin.succAbove_zero, coordLineAlgHom_X]
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      have hiff : r.succ = Fin.last g ↔ r = ⟨g - 1, by omega⟩ := by
        constructor <;> intro h <;> apply Fin.ext <;> have hv := congrArg Fin.val h <;>
          simp at hv ⊢ <;> omega
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl)]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrlt : r.1 < g - 1 := by
        have hne : r.1 ≠ g - 1 := fun heq ↦ hr (Fin.ext heq)
        omega
      exact ⟨⟨r.1, hrlt⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this; omega, rfl⟩
  · by_cases hml : m = Fin.last g
    · subst hml
      have h0_ne : (0 : Fin (g + 1)) ≠ Fin.last g := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      rw [hker_of_chart 0 (by simp [h0_ne.symm]) ⟨0, by omega⟩ (fun r ↦ by
        rw [Fin.succAbove_last, coordLineAlgHom_X]
        have hne_last : r.castSucc ≠ Fin.last g := Fin.castSucc_ne_last r
        have hiff : r.castSucc = 0 ↔ r = ⟨0, by omega⟩ := by
          constructor <;> intro h <;> apply Fin.ext <;> have hv := congrArg Fin.val h <;>
            simpa using hv
        simp only [hne_last, ↓reduceIte]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl)]
      congr 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hrpos : 0 < r.1 := by
          have hne : r.1 ≠ 0 := fun heq ↦ hr (Fin.ext heq)
          omega
        refine ⟨⟨r.1 - 1, by omega⟩, ?_⟩
        have hidx : (⟨(⟨r.1 - 1, by omega⟩ : Fin (g - 1)).1 + 1, by omega⟩ : Fin (g + 1)) =
            (Fin.last g).succAbove r := by
          apply Fin.ext; rw [Fin.succAbove_last]; dsimp; omega
        rw [hidx]
      · rintro ⟨i, rfl⟩
        refine ⟨⟨i.1 + 1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; simp at this, ?_⟩
        have hidx : (Fin.last g).succAbove ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
          apply Fin.ext; rw [Fin.succAbove_last]; rfl
        rw [hidx]
    · have hXm0 : coordLineGradedHom K g (X m) = 0 := by simp [hm0, hml]
      have hpre_bot : coordLineIncl K g hg1 ⁻¹ᵁ W_m = ⊥ := by
        change Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
          (coordLineGradedHom K g (X m)) = ⊥
        rw [hXm0]
        ext p
        exact iff_of_false (fun hp ↦ hp (zero_mem _)) id
      have hsub : Subsingleton Γ(projectiveLine K, coordLineIncl K g hg1 ⁻¹ᵁ W_m) := by
        rw [hpre_bot]
        exact CommRingCat.subsingleton_of_isTerminal ((projectiveLine K).sheaf.isTerminalOfEmpty)
      have hker_top : (coordLineIncl K g hg1).ker.ideal ⟨W_m, hWm_aff⟩ = ⊤ := by
        rw [Scheme.Hom.ker_apply, eq_top_iff]
        intro a _; rw [RingHom.mem_ker]; exact Subsingleton.elim _ _
      have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero fun h ↦ hm0 (Fin.ext h)
      have hm_lt : m.1 < g := lt_of_le_of_ne (Nat.le_of_lt_succ m.2) fun h ↦ hml (Fin.ext h)
      have h1_mem : (1 : Γ(projSpace K g, W_m)) ∈
          Ideal.span (Set.range fun i : Fin (g - 1) ↦
            projSpaceChartSec K g m ⟨i.1 + 1, by omega⟩) := by
        have hsec1 : projSpaceChartSec K g m ⟨(⟨m.1 - 1, by omega⟩ : Fin (g - 1)).1 + 1,
            by omega⟩ = 1 := by
          have hidx : (⟨(⟨m.1 - 1, by omega⟩ : Fin (g - 1)).1 + 1, by omega⟩ : Fin (g + 1)) =
              m := Fin.ext (by dsimp; omega)
          rw [hidx, projSpaceChartSec_self]
        rw [← hsec1]
        exact Ideal.subset_span ⟨⟨m.1 - 1, by omega⟩, rfl⟩
      rw [hker_top, eq_comm, Ideal.eq_top_iff_one]
      exact h1_mem

end CoordLineDef

section CoordPointZeroIdeal

/-- On every standard affine chart `D₊(Xₘ)` of `ℙᵍ`, the ideal of `coordPointZero K g` is
generated by the coordinate sections `X_{i.succ} / Xₘ` for `i : Fin g`. -/
lemma ker_coordPointZero_ideal {K : Type u} [Field K] (g : ℕ) (m : Fin (g + 1)) :
    (coordPointZero K g).ker.ideal
        ⟨Proj.basicOpen (projSpaceGraded K g) (X m),
          Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K g m) one_pos⟩ =
      Ideal.span (Set.range fun i : Fin g ↦ projSpaceChartSec K g m i.succ) := by
  let W_m := Proj.basicOpen (projSpaceGraded K g) (X m)
  have hWm_aff : IsAffineOpen W_m :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K g m) one_pos
  let eSec := projSpaceAwaySecEquiv K g m
  by_cases hm0 : m = 0
  · subst hm0
    have hpre_top : coordPointZero K g ⁻¹ᵁ W_m = ⊤ := by
      ext pt
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change coordPointZero K g pt ∈ W_m
      have hpt : pt = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rw [hpt, Proj.mem_basicOpen, coordPointZero_apply_mem_iff g one_pos
        (X_mem_projSpaceGraded K g 0)]
      simp
    let eTarget : Γ(Spec (.of K), coordPointZero K g ⁻¹ᵁ W_m) ≃+* K :=
      (((Spec (.of K)).presheaf.mapIso (eqToIso hpre_top.symm).op) ≪≫
        Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    let eDom : MvPolynomial (Fin g) K ≃+* Γ(projSpace K g, W_m) :=
      (projSpaceAwayEquiv K g 0).symm.toRingEquiv.trans eSec
    have haway_pre : ⊤ ≤ (Proj.awayι (projSpaceGraded K g) (X 0)
        (X_mem_projSpaceGraded K g 0) one_pos) ⁻¹ᵁ W_m := by
      dsimp only [W_m]
      rw [← Proj.opensRange_awayι (projSpaceGraded K g) (X 0)
        (X_mem_projSpaceGraded K g 0) one_pos]
      exact (Scheme.Hom.preimage_opensRange _).ge
    have hcomp_ring :
        eTarget.toRingHom.comp (((coordPointZero K g).app W_m).hom.comp eDom.toRingHom) =
          MvPolynomial.eval (0 : Fin g → K) := by
      have hfac : coordPointZero K g =
          Spec.map (CommRingCat.ofHom ((MvPolynomial.eval (0 : Fin g → K)).comp
            (projSpaceAwayEquiv K g 0).toRingHom)) ≫
            Proj.awayι (projSpaceGraded K g) (X 0) (X_mem_projSpaceGraded K g 0) one_pos := by
        rw [coordPointZero_def, projSpaceChartIso_inv_eq, Category.assoc,
          Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have haway_app :
          Proj.awayToSection (projSpaceGraded K g) (X 0) ≫
            (Proj.awayι (projSpaceGraded K g) (X 0) (X_mem_projSpaceGraded K g 0) one_pos).appLE
              W_m ⊤ haway_pre =
            (Scheme.ΓSpecIso (.of (Away (projSpaceGraded K g) (X 0)))).inv := by
        have := (Proj.basicOpenIsoAway (projSpaceGraded K g) (X 0)
          (X_mem_projSpaceGraded K g 0) one_pos).isIso_hom
        rw [Proj.basicOpenIsoAway_hom] at this
        rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
        refine IsIso.eq_inv_of_inv_hom_id ?_
        rw [← cancel_mono W_m.topIso.inv]
        simp only [Category.assoc, Category.id_comp]
        rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom (projSpaceGraded K g)
          (X 0) (X_mem_projSpaceGraded K g 0) one_pos, Scheme.Hom.app_eq_appLE]
        refine (Scheme.Hom.appLE_comp_appLE _ (Proj.awayι (projSpaceGraded K g) (X 0)
          (X_mem_projSpaceGraded K g 0) one_pos) _ ⊤ _ _ le_rfl).trans ?_
        simp only [Proj.awayι, Iso.hom_inv_id_assoc]
        rfl
      have htot :
          Proj.awayToSection (projSpaceGraded K g) (X 0) ≫
            (coordPointZero K g).app W_m ≫
            (Spec (.of K)).presheaf.map (eqToHom hpre_top.symm).op ≫
            (Scheme.ΓSpecIso (.of K)).hom =
            CommRingCat.ofHom ((MvPolynomial.eval (0 : Fin g → K)).comp
              (projSpaceAwayEquiv K g 0).toRingHom) := by
        have hcomp_app : (coordPointZero K g).app W_m ≫
            (Spec (.of K)).presheaf.map (eqToHom hpre_top.symm).op =
            (coordPointZero K g).appLE W_m ⊤ hpre_top.ge := by
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
        rw [← Category.assoc ((coordPointZero K g).app W_m), hcomp_app]
        have hsplit : (coordPointZero K g).appLE W_m ⊤ hpre_top.ge =
            (Proj.awayι (projSpaceGraded K g) (X 0) (X_mem_projSpaceGraded K g 0) one_pos).appLE
              W_m ⊤ haway_pre ≫
            (Spec.map (CommRingCat.ofHom ((MvPolynomial.eval (0 : Fin g → K)).comp
              (projSpaceAwayEquiv K g 0).toRingHom))).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
          have h1 := Scheme.Hom.appLE_comp_appLE
            (Spec.map (CommRingCat.ofHom ((MvPolynomial.eval (0 : Fin g → K)).comp
              (projSpaceAwayEquiv K g 0).toRingHom)))
            (Proj.awayι (projSpaceGraded K g) (X 0) (X_mem_projSpaceGraded K g 0) one_pos)
            W_m ⊤ ⊤ haway_pre (Scheme.Hom.preimage_top _).ge
          have heq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) (U' : B.Opens) (V' : A.Opens)
              (ef : V' ≤ f ⁻¹ᵁ U') (eg : V' ≤ g ⁻¹ᵁ U'),
              f.appLE U' V' ef = g.appLE U' V' eg := by
            rintro _ _ _ _ rfl _ _ _ _; rfl
          exact (heq hfac W_m ⊤ _ _).trans h1.symm
        rw [hsplit, ← Category.assoc, ← Category.assoc, haway_app, Category.assoc]
        have htop : (Spec.map (CommRingCat.ofHom ((MvPolynomial.eval (0 : Fin g → K)).comp
            (projSpaceAwayEquiv K g 0).toRingHom))).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge =
            (Spec.map (CommRingCat.ofHom ((MvPolynomial.eval (0 : Fin g → K)).comp
              (projSpaceAwayEquiv K g 0).toRingHom))).appTop :=
          Scheme.Hom.appLE_eq_app _
        rw [htop, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
      apply RingHom.ext
      intro p
      have hp := ConcreteCategory.congr_hom htot ((projSpaceAwayEquiv K g 0).symm p)
      change eTarget (((coordPointZero K g).app W_m).hom (eDom p)) = MvPolynomial.eval 0 p
      have heDom : eDom p = Proj.awayToSection (projSpaceGraded K g) (X 0)
          ((projSpaceAwayEquiv K g 0).symm p) := by
        dsimp only [eDom, eSec]
        rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, projSpaceAwaySecEquiv_apply]
      rw [heDom]
      have hp' : (Scheme.ΓSpecIso (.of K)).hom
          ((Spec (.of K)).presheaf.map (eqToHom hpre_top.symm).op
            ((coordPointZero K g).app W_m
              (Proj.awayToSection (projSpaceGraded K g) (X 0)
                ((projSpaceAwayEquiv K g 0).symm p)))) =
          MvPolynomial.eval 0 p := by
        simpa [CommRingCat.comp_apply] using hp
      exact hp'
    rw [Scheme.Hom.ker_apply]
    have hker_dom : RingHom.ker (((coordPointZero K g).app W_m).hom.comp eDom.toRingHom) =
        Ideal.span (Set.range (MvPolynomial.X : Fin g → MvPolynomial (Fin g) K)) := by
      have h1 : RingHom.ker (eTarget.toRingHom.comp
          (((coordPointZero K g).app W_m).hom.comp eDom.toRingHom)) =
          RingHom.ker (((coordPointZero K g).app W_m).hom.comp eDom.toRingHom) := by
        ext x; simp [RingHom.mem_ker]
      rw [← h1, hcomp_ring, ker_eval_zero]
    rw [ker_eq_map_ker_comp_ringEquiv eDom ((coordPointZero K g).app W_m).hom,
      hker_dom, Ideal.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range]
    have heDom_X (i : Fin g) : eDom (X i) = projSpaceChartSec K g 0 i.succ := by
      dsimp only [eDom, eSec]
      rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, projSpaceAwayEquiv_symm_X,
        projSpaceAwaySecEquiv_apply, projSpaceChartSec, Fin.succAbove_zero]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (heDom_X i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨X i, ⟨i, rfl⟩, heDom_X i⟩
  · have hpre_bot : coordPointZero K g ⁻¹ᵁ W_m = ⊥ := by
      ext pt
      refine iff_of_false (fun hmem ↦ ?_) id
      have hmem' : coordPointZero K g pt ∈ W_m := hmem
      have hpt : pt = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rw [hpt, Proj.mem_basicOpen, coordPointZero_apply_mem_iff g one_pos
        (X_mem_projSpaceGraded K g m)] at hmem'
      exact hmem' (by simp [Pi.single_eq_of_ne hm0])
    have hsub : Subsingleton Γ(Spec (.of K), coordPointZero K g ⁻¹ᵁ W_m) := by
      rw [hpre_bot]
      exact CommRingCat.subsingleton_of_isTerminal ((Spec (.of K)).sheaf.isTerminalOfEmpty)
    have hker_top : (coordPointZero K g).ker.ideal ⟨W_m, hWm_aff⟩ = ⊤ := by
      rw [Scheme.Hom.ker_apply, eq_top_iff]
      intro a _; rw [RingHom.mem_ker]; exact Subsingleton.elim _ _
    have h1_mem : (1 : Γ(projSpace K g, W_m)) ∈
        Ideal.span (Set.range fun i : Fin g ↦ projSpaceChartSec K g m i.succ) := by
      have hsec1 : projSpaceChartSec K g m (m.pred hm0).succ = 1 := by
        rw [Fin.succ_pred, projSpaceChartSec_self]
      rw [← hsec1]
      exact Ideal.subset_span ⟨m.pred hm0, rfl⟩
    rw [hker_top, eq_comm, Ideal.eq_top_iff_one]
    exact h1_mem

end CoordPointZeroIdeal

end TauCeti.AlgebraicGeometry.AbelianVariety

end
