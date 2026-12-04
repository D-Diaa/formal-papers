module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Birational.Irreducible
public import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import PaperLib.AlgebraicGeometry.Singularity.Surface.SegreEmbedding

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Chow's Lemma over an Affine Base

This module proves Chow's lemma (`PaperLib.AlgebraicGeometry.exists_isProjectiveOver_modification`):
every proper integral Noetherian scheme `X` over an affine base `Spec R` admits a projective
modification `g : Z ⟶ X` over `Spec R` with `Z` integral and `Z.IsProjectiveOver R`.

## Main declarations

* `PaperLib.AlgebraicGeometry.exists_isProjectiveOver_modification`: Chow's lemma for proper
  integral Noetherian schemes over `Spec R`.

## References

* W.-L. Chow, *On the projective embedding of homogeneous varieties*, in: *Algebraic Geometry and
  Topology (A Symposium in Honor of S. Lefschetz)*, Princeton Univ. Press, 1957, pp. 122–128.
* A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), §5.6.
* The Stacks Project, Lemma 30.18.1 (tag `0200`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

section ChowLemma

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `Proj (R[X₀, …, Xₙ] ⧸ I)` is projective over `Spec R`. -/
private lemma isProjectiveOver_proj_quotientGrading {R : Type u} [CommRing R] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    (Proj I.quotientGrading).IsProjectiveOver R := by
  let 𝒜 := I.quotientGrading
  let φ₁ : (Fin (n + 1) → R) →ₗ[R] 𝒜 1 :=
    Fintype.linearCombination R fun j : Fin (n + 1) ↦
      ⟨Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j), I.mk_X_mem_quotientGrading j⟩
  have hφ₁ : ∀ d, 0 < d → (𝒜 d : Set (MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) ⊆
      Algebra.adjoin R
        (Set.range fun v ↦ (φ₁ v : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) := by
    intro d _ a _
    have htop : Algebra.adjoin R
        (Set.range fun v ↦ (φ₁ v : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) = ⊤ := by
      rw [eq_top_iff]
      have hall : ∀ y : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal,
          y ∈ Algebra.adjoin R
            (Set.range fun v ↦ (φ₁ v : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) := by
        intro y
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
        induction p using MvPolynomial.induction_on with
        | C r => exact Subalgebra.algebraMap_mem _ r
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p j hp =>
            rw [map_mul]
            refine mul_mem hp (Algebra.subset_adjoin ⟨Pi.single j 1, ?_⟩)
            simp [φ₁, Fintype.linearCombination_apply, Pi.single_apply]
      exact fun y _ ↦ hall y
    rw [htop]
    exact Algebra.mem_top
  let j : Proj 𝒜 ⟶ Proj (homogeneousSubmodule R (Fin (n + 1) → R)) :=
    Proj.map (SymmetricAlgebra.gradedLift R 𝒜 φ₁)
      (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun d hd ↦
        (hφ₁ d hd).trans (SymmetricAlgebra.adjoin_range_subset_range_gradedLift R 𝒜 φ₁))
  have hj_ci : IsClosedImmersion j := Proj.isClosedImmersion_map_gradedLift 𝒜 hφ₁
  have hj_over : j.IsOver (Spec (.of R)) := ⟨by
    rw [HomogeneousIdeal.over_proj_quotientGrading, over_eq_projToSpec,
      ← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.map_toSpecCoeff _ _ _
      (SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R 𝒜 φ₁)⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R j

/-- Bundled scheme over `Spec R` for clean recursive fiber products. -/
private structure ProjSchemeOver (R : Type u) [CommRing R] where
  scheme : Scheme.{u}
  hom : scheme ⟶ Spec (.of R)
  isProj : @Scheme.IsProjectiveOver R _ scheme ⟨hom⟩

private def fibProdPair {R : Type u} [CommRing R] (A B : ProjSchemeOver R) : ProjSchemeOver R :=
  let _ : A.scheme.Over (Spec (.of R)) := ⟨A.hom⟩
  let _ : B.scheme.Over (Spec (.of R)) := ⟨B.hom⟩
  let _ := A.isProj
  let _ := B.isProj
  { scheme := pullback A.hom B.hom
    hom := pullback.fst A.hom B.hom ≫ A.hom
    isProj := isProjectiveOver_pullback (R := R) }

private def fibProdPairFst {R : Type u} [CommRing R] (A B : ProjSchemeOver R) :
    (fibProdPair A B).scheme ⟶ A.scheme :=
  pullback.fst A.hom B.hom

private def fibProdPairSnd {R : Type u} [CommRing R] (A B : ProjSchemeOver R) :
    (fibProdPair A B).scheme ⟶ B.scheme :=
  pullback.snd A.hom B.hom

private lemma fibProdPairFst_over {R : Type u} [CommRing R] (A B : ProjSchemeOver R) :
    fibProdPairFst A B ≫ A.hom = (fibProdPair A B).hom := rfl

private lemma fibProdPairSnd_over {R : Type u} [CommRing R] (A B : ProjSchemeOver R) :
    fibProdPairSnd A B ≫ B.hom = (fibProdPair A B).hom :=
  pullback.condition.symm

private def fibProdPairLift {R : Type u} [CommRing R] {U : Scheme.{u}} (A B : ProjSchemeOver R)
    (fA : U ⟶ A.scheme) (fB : U ⟶ B.scheme) (h : fA ≫ A.hom = fB ≫ B.hom) :
    U ⟶ (fibProdPair A B).scheme :=
  pullback.lift fA fB h

private lemma fibProdPairLift_fst {R : Type u} [CommRing R] {U : Scheme.{u}}
    (A B : ProjSchemeOver R) (fA : U ⟶ A.scheme) (fB : U ⟶ B.scheme)
    (h : fA ≫ A.hom = fB ≫ B.hom) :
    fibProdPairLift A B fA fB h ≫ fibProdPairFst A B = fA :=
  pullback.lift_fst fA fB h

private lemma fibProdPairLift_snd {R : Type u} [CommRing R] {U : Scheme.{u}}
    (A B : ProjSchemeOver R) (fA : U ⟶ A.scheme) (fB : U ⟶ B.scheme)
    (h : fA ≫ A.hom = fB ≫ B.hom) :
    fibProdPairLift A B fA fB h ≫ fibProdPairSnd A B = fB :=
  pullback.lift_snd fA fB h

/-- Finite iterated fiber product of `k + 1` projective `R`-schemes. -/
private def finFibProd {R : Type u} [CommRing R] :
    (k : ℕ) → (Fin (k + 1) → ProjSchemeOver R) → ProjSchemeOver R
  | 0, P => P 0
  | k + 1, P => fibProdPair (finFibProd k (fun i ↦ P i.castSucc)) (P (Fin.last (k + 1)))

private def finFibProdProj {R : Type u} [CommRing R] :
    (k : ℕ) → (P : Fin (k + 1) → ProjSchemeOver R) → (i : Fin (k + 1)) →
      (finFibProd k P).scheme ⟶ (P i).scheme
  | 0, P, i => eqToHom (congrArg (fun j ↦ (P j).scheme) (Fin.eq_zero i).symm)
  | k + 1, P, i =>
      Fin.lastCases (fibProdPairSnd (finFibProd k (fun j ↦ P j.castSucc)) (P (Fin.last (k + 1))))
        (fun j ↦ fibProdPairFst (finFibProd k (fun j ↦ P j.castSucc)) (P (Fin.last (k + 1))) ≫
          finFibProdProj k (fun j ↦ P j.castSucc) j) i

private lemma finFibProdProj_over {R : Type u} [CommRing R] :
    ∀ (k : ℕ) (P : Fin (k + 1) → ProjSchemeOver R) (i : Fin (k + 1)),
      finFibProdProj k P i ≫ (P i).hom = (finFibProd k P).hom
  | 0, P, i => by
      obtain rfl : i = 0 := Fin.eq_zero i
      exact Category.id_comp _
  | k + 1, P, i => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [finFibProd, finFibProdProj, Fin.lastCases_last]
        exact fibProdPairSnd_over (finFibProd k (fun j ↦ P j.castSucc)) (P (Fin.last (k + 1)))
      · simp only [finFibProd, finFibProdProj, Fin.lastCases_castSucc]
        rw [Category.assoc, finFibProdProj_over k (fun j ↦ P j.castSucc) j]
        exact fibProdPairFst_over (finFibProd k (fun j ↦ P j.castSucc)) (P (Fin.last (k + 1)))

private def finFibProdLift {R : Type u} [CommRing R] {U : Scheme.{u}} (fU : U ⟶ Spec (.of R)) :
    (k : ℕ) → (P : Fin (k + 1) → ProjSchemeOver R) → (g : ∀ i, U ⟶ (P i).scheme) →
      (∀ i, g i ≫ (P i).hom = fU) →
      { h : U ⟶ (finFibProd k P).scheme // h ≫ (finFibProd k P).hom = fU }
  | 0, _, g, hg => ⟨g 0, hg 0⟩
  | k + 1, P, g, hg =>
      let prev := finFibProdLift fU k (fun j ↦ P j.castSucc) (fun j ↦ g j.castSucc)
        (fun j ↦ hg j.castSucc)
      ⟨fibProdPairLift (finFibProd k (fun j ↦ P j.castSucc)) (P (Fin.last (k + 1)))
          prev.1 (g (Fin.last (k + 1))) (by rw [prev.2, hg]),
        by
          dsimp only [finFibProd]
          rw [← fibProdPairFst_over, ← Category.assoc, fibProdPairLift_fst, prev.2]⟩

private lemma finFibProdLift_proj {R : Type u} [CommRing R] {U : Scheme.{u}}
    (fU : U ⟶ Spec (.of R)) :
    ∀ (k : ℕ) (P : Fin (k + 1) → ProjSchemeOver R) (g : ∀ i, U ⟶ (P i).scheme)
      (hg : ∀ i, g i ≫ (P i).hom = fU) (i : Fin (k + 1)),
      (finFibProdLift fU k P g hg).1 ≫ finFibProdProj k P i = g i
  | 0, _, g, _, i => by
      obtain rfl : i = 0 := Fin.eq_zero i
      exact Category.comp_id _
  | k + 1, P, g, hg, i => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [finFibProd, finFibProdLift, finFibProdProj, Fin.lastCases_last]
        exact fibProdPairLift_snd (finFibProd k (fun j ↦ P j.castSucc)) (P (Fin.last (k + 1)))
          _ _ _
      · simp only [finFibProd, finFibProdLift, finFibProdProj, Fin.lastCases_castSucc]
        rw [← Category.assoc, fibProdPairLift_fst]
        exact finFibProdLift_proj fU k (fun j ↦ P j.castSucc) (fun j ↦ g j.castSucc)
          (fun j ↦ hg j.castSucc) j

/-- **Chow's Lemma over an affine base** (Grothendieck, EGA II §5.6; Stacks 0200): every proper
integral Noetherian scheme `X` over `Spec R` admits a projective modification `g : Z ⟶ X` over
`Spec R` with `Z` integral and `Z.IsProjectiveOver R`. -/
theorem exists_isProjectiveOver_modification {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsIntegral X] [IsNoetherian X]
    [IsProper (X ↘ Spec (.of R))] :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of R))) (_ : Z.IsProjectiveOver R) (_ : IsIntegral Z)
      (g : Z ⟶ X), g.IsOver (Spec (.of R)) ∧ IsModification g := by
  -- Step 1: Cover `X` by finitely many nonempty affine opens `V : Fin (k + 1) → X.Opens`.
  have hcov : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V := fun x ↦ by
    obtain ⟨U, hU⟩ := X.affineCover.covers x
    exact ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange,
      isAffineOpen_opensRange _, ⟨U, hU⟩⟩
  choose Vx hVx_aff hVx_mem using hcov
  have hcomp : IsCompact (Set.univ : Set X) := isCompact_univ
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun x : X ↦ (Vx x : Set X))
    (fun x ↦ (Vx x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hVx_mem x⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hx₀ : x₀ ∈ ⋃ i ∈ s, (Vx i : Set X) := hs (Set.mem_univ x₀)
    obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp hx₀
    exact ⟨i, hi⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hs_ne)
  let e : Fin (k + 1) ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s |>.trans hk)).symm
  let V : Fin (k + 1) → X.Opens := fun i ↦ Vx (e i).1
  have hV_aff : ∀ i, IsAffineOpen (V i) := fun i ↦ hVx_aff (e i).1
  have hV_ne : ∀ i, (V i : Set X).Nonempty := fun i ↦ ⟨(e i).1, hVx_mem (e i).1⟩
  have hV_top : ⨆ i, V i = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨e.symm ⟨y, hy⟩, by simpa [V] using hxy⟩
  -- Step 2: Embed each affine chart `V i` openly into a projective `R`-scheme `P' i`.
  have hemp : ∀ i : Fin (k + 1), ∃ (P' : ProjSchemeOver R) (j : (V i).toScheme ⟶ P'.scheme),
      IsOpenImmersion j ∧ j ≫ P'.hom = (V i).ι ≫ (X ↘ Spec (.of R)) := by
    intro i
    have : IsAffine (V i).toScheme := hV_aff i
    let f_i : (V i).toScheme ⟶ Spec (.of R) := (V i).ι ≫ (X ↘ Spec (.of R))
    have hft : f_i.appTop.hom.FiniteType :=
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
    let rmap : R →+* Γ((V i).toScheme, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f_i.appTop).hom
    have hrmap_ft : rmap.FiniteType := by
      have hcomp_eq : rmap =
          f_i.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := rfl
      rw [hcomp_eq]
      exact RingHom.FiniteType.comp hft
        (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)
    let _ : Algebra R Γ((V i).toScheme, ⊤) := rmap.toAlgebra
    obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hrmap_ft
    let eQ := Ideal.quotientKerAlgEquivOfSurjective hπ
    let C := DenseCompactification.projectiveClosure (RingHom.ker π)
    let P'_i : ProjSchemeOver R :=
      ⟨Proj ((RingHom.ker π).homogenization 0).quotientGrading,
        Proj ((RingHom.ker π).homogenization 0).quotientGrading ↘ Spec (.of R),
        isProjectiveOver_proj_quotientGrading _⟩
    refine ⟨P'_i,
      (V i).toScheme.isoSpec.hom ≫ Spec.map eQ.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j,
      inferInstance, ?_⟩
    have hC : C.obj.j ≫ P'_i.hom =
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R ⧸ RingHom.ker π))) :=
      C.obj.obj.ι_π
    rw [Category.assoc, Category.assoc, hC, ← Spec.map_comp]
    have he : CommRingCat.ofHom (algebraMap R _) ≫ eQ.toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom rmap := by
      ext1; exact eQ.toAlgHom.comp_algebraMap
    rw [he]
    change (V i).toScheme.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ f_i.appTop) = f_i
    rw [← cancel_mono (Spec (.of R)).isoSpec.hom, Category.assoc, Scheme.isoSpec_Spec_hom,
      ← Spec.map_comp, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
      ← Scheme.isoSpec_Spec_hom, ← Scheme.isoSpec_hom_naturality]
  choose P' j hj_open hj_over using hemp
  -- Step 3: Form `P = ∏ P' i`, `U = ⋂ V i`, and the graph closure `Z` of `gU : U ⟶ P`.
  let P : ProjSchemeOver R := finFibProd k P'
  let _ : P.scheme.Over (Spec (.of R)) := ⟨P.hom⟩
  have hP_proj : P.scheme.IsProjectiveOver R := P.isProj
  let U : X.Opens := ⨅ i, V i
  have hU_le : ∀ i, U ≤ V i := fun i ↦ iInf_le V i
  have hU_ne : (U : Set X).Nonempty := by
    have hne : ∀ (s : Finset (Fin (k + 1))), (⋂ i ∈ s, (V i : Set X)).Nonempty := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
          exact ⟨x₀, by simp⟩
      | @insert a s _ ih =>
          rw [Finset.set_biInter_insert]
          have hopen : IsOpen (⋂ i ∈ s, (V i : Set X)) :=
            isOpen_biInter_finset fun i _ ↦ (V i).isOpen
          exact nonempty_preirreducible_inter (V a).isOpen hopen (hV_ne a) ih
    have heq : (U : Set X) = ⋂ i ∈ (Finset.univ : Finset (Fin (k + 1))), (V i : Set X) := by
      ext x
      simp only [U, Opens.coe_iInf, Set.mem_iInter, Finset.mem_univ, true_implies]
    rw [heq]
    exact hne Finset.univ
  have hU_dense : Dense (U : Set X) := U.isOpen.dense hU_ne
  let gU_pair := finFibProdLift (U.ι ≫ (X ↘ Spec (.of R))) k P'
    (fun i ↦ X.homOfLE (hU_le i) ≫ j i)
    (fun i ↦ by rw [Category.assoc, hj_over i, Scheme.homOfLE_ι_assoc])
  let gU : U.toScheme ⟶ P.scheme := gU_pair.1
  have hgU : gU ≫ (P.scheme ↘ Spec (.of R)) = U.ι ≫ (X ↘ Spec (.of R)) := gU_pair.2
  let Z : Scheme.{u} := graphClosure (X ↘ Spec (.of R)) (P.scheme ↘ Spec (.of R)) U gU hgU
  let gFst : Z ⟶ X := graphClosureFst (X ↘ Spec (.of R)) (P.scheme ↘ Spec (.of R)) U gU hgU
  let gSnd : Z ⟶ P.scheme :=
    graphClosureSnd (X ↘ Spec (.of R)) (P.scheme ↘ Spec (.of R)) U gU hgU
  let _ : Z.Over (Spec (.of R)) := ⟨gSnd ≫ (P.scheme ↘ Spec (.of R))⟩
  have hmod : IsModification gFst :=
    isModification_graphClosureFst hU_dense
  have hP'_sep : ∀ i, IsSeparated (P' i).hom := fun i ↦ by
    let _ : (P' i).scheme.Over (Spec (.of R)) := ⟨(P' i).hom⟩
    let _ := (P' i).isProj
    change IsSeparated ((P' i).scheme ↘ Spec (.of R))
    infer_instance
  have himm : IsImmersion gSnd :=
    isImmersion_graphClosureSnd hV_top hU_le (P' := fun i ↦ (P' i).scheme)
      (q' := fun i ↦ (P' i).hom) (h := fun i ↦ finFibProdProj k P' i)
      (fun i ↦ finFibProdProj_over k P' i) hj_over
      (fun i ↦ finFibProdLift_proj _ k P' _ _ i)
  have hgSnd_ci : IsClosedImmersion gSnd :=
    IsClosedImmersion.of_isPreimmersion gSnd gSnd.isClosedMap.isClosed_range
  have hgSnd_over : gSnd.IsOver (Spec (.of R)) := ⟨rfl⟩
  have hZ_proj : Z.IsProjectiveOver R :=
    Scheme.IsProjectiveOver.of_isClosedImmersion R gSnd
  have hZ_irred : IrreducibleSpace Z := (IsModification.birational gFst).irreducibleSpace
  have hZ_int : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  have hgFst_over : gFst.IsOver (Spec (.of R)) := ⟨graphClosureFst_comp _ _ _ _ _⟩
  exact ⟨Z, inferInstance, hZ_proj, hZ_int, gFst, hgFst_over, hmod⟩

end ChowLemma

end

end PaperLib.AlgebraicGeometry
