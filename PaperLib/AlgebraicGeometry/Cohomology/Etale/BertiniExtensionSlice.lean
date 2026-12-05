/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.QuadricBertini
public import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.Hypersurface
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-!
# Projective Hypersurface Complements and Extension-Field Quadric Bertini

Self-contained projective-geometry and characteristic-universal extension-field Bertini engine
under standard Lean axioms:
1. Projective-space base change `projSpaceBaseChangeIso` over arbitrary commutative rings,
   projective hypersurface sections and image characterization, chart coordinate homs
   `chartCoordRingHom` with base-change naturality, affine chart identifications
   `hypersurfaceSection_chart_iso`, and tensor base change `openPullback_tensorAlgEquiv`.
2. Characteristic-universal extension-field algebraic Bertini span criterion over arbitrary fields
   (`exists_nonzero_poly_span_top_baseChange_of_domain`,
   `exists_nonzero_poly_span_top_baseChange_of_isStandardSmooth`), and extension-field quadric
   Bertini (`exists_nonzero_poly_quadric_bertini_baseChange`) yielding both smoothness of relative
   dimension `d - 1` and chartwise `IsSMulRegular` on every standard chart `U_l`.

## References
* P. Deligne and N. M. Katz (eds.), *Groupes de monodromie en géométrie algébrique. II* (SGA 7 II),
  LNM 340, Springer-Verlag, 1973, Exp. XVII (pp. 212–253), ISBN 3-540-06433-8, MR0354657,
  Zbl 0258.00005 / 0284.14006.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), 273–307, MR0340258,
  Zbl 0287.14001.
* B. Poonen, *Bertini theorems over finite fields*, Ann. of Math. (2) 160 (2004), no. 3, 1099–1127,
  MR2144974, Zbl 1084.14025.
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open HomogeneousLocalization Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TensorProduct BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
universe u
/-! ### Section 1: Projective Embeddings, Hypersurface Complements, and Charted Transfers -/
section ProjSpaceBaseChange
/-- Graded ring homomorphism `R[X₀, …, X_N] →+*ᵍ S[X₀, …, X_N]` induced by `algebraMap R S`. -/
@[expose] def projSpaceBaseChangeGradedHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) : projSpaceGraded R N →+*ᵍ projSpaceGraded S N where
  toRingHom := MvPolynomial.map (algebraMap R S)
  map_mem {n p} hp := (MvPolynomial.mem_homogeneousSubmodule n _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule n p).mp hp).map (algebraMap R S))

private lemma projSpaceBaseChange_comm_alg (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) (r : R) :
    projSpaceBaseChangeGradedHom R S N (algebraMap R (MvPolynomial (Fin (N + 1)) R) r) =
      algebraMap R (MvPolynomial (Fin (N + 1)) S) r :=
  MvPolynomial.map_C (algebraMap R S) r

private lemma projSpaceBaseChange_isBaseChange (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N : ℕ) :
    IsBaseChange S (AlgHom.mk (projSpaceBaseChangeGradedHom R S N).toRingHom
      (projSpaceBaseChange_comm_alg R S N)).toLinearMap :=
  IsBaseChange.of_equiv (MvPolynomial.algebraTensorAlgEquiv R S).toLinearEquiv fun p ↦ by
    simp [projSpaceBaseChangeGradedHom]

private lemma isPullback_projSpaceBaseChange (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N : ℕ) :
    IsPullback (Proj.map (projSpaceBaseChangeGradedHom R S N)
      (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ _
        (projSpaceBaseChange_comm_alg R S N) (projSpaceBaseChange_isBaseChange R S N)))
      (projSpace S N ↘ Spec (.of S)) (projSpace R N ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange (𝒜 := projSpaceGraded R N) (ℬ := projSpaceGraded S N)
    (projSpaceBaseChangeGradedHom R S N) (projSpaceBaseChange_comm_alg R S N)
    (projSpaceBaseChange_isBaseChange R S N)

/-- Base change of projective space `ℙ^N_S ≅ ℙ^N_R ×_{Spec R} Spec S` for any `R`-algebra `S`. -/
def projSpaceBaseChangeIso (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ) :
    projSpace S N ≅
      pullback (projSpace R N ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (isPullback_projSpaceBaseChange R S N).isoPullback

@[reassoc (attr := simp)]
theorem projSpaceBaseChangeIso_hom_snd (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) :
    (projSpaceBaseChangeIso R S N).hom ≫
        pullback.snd (projSpace R N ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      (projSpace S N ↘ Spec (.of S)) :=
  (isPullback_projSpaceBaseChange R S N).isoPullback_hom_snd

@[simp]
theorem projSpaceBaseChangeIso_inv_over (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) :
    (projSpaceBaseChangeIso R S N).inv ≫ (projSpace S N ↘ Spec (.of S)) =
      pullback.snd (projSpace R N ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [← projSpaceBaseChangeIso_hom_snd R S N, Iso.inv_hom_id_assoc]

theorem projSpaceBaseChangeIso_hom_fst_eq_map (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N : ℕ) :
    ∃ hIrr, (projSpaceBaseChangeIso R S N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      Proj.map (projSpaceBaseChangeGradedHom R S N) hIrr :=
  ⟨_, (isPullback_projSpaceBaseChange R S N).isoPullback_hom_fst⟩

private lemma projSpaceBaseChange_awayι_comm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {N : ℕ} (l : Fin (N + 1)) {fx : MvPolynomial (Fin (N + 1)) S} (hfx : fx = X l)
    (hfx_mem : fx ∈ projSpaceGraded S N 1)
    {ψ : Away (projSpaceGraded R N) (X l) →+* Away (projSpaceGraded S N) fx}
    (hψ : ∀ m p hp, ψ (Away.mk (projSpaceGraded R N) (X_mem_projSpaceGraded R N l) m p hp) =
      Away.mk (projSpaceGraded S N) hfx_mem m (MvPolynomial.map (algebraMap R S) p)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (((MvPolynomial.mem_homogeneousSubmodule _ p).mp hp).map (algebraMap R S))))
    {F : projSpace S N ⟶ projSpace R N}
    (haway : Proj.awayι (projSpaceGraded S N) fx hfx_mem one_pos ≫ F =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (projSpaceGraded R N) (X l) (X_mem_projSpaceGraded R N l) one_pos) :
    Spec.map (CommRingCat.ofHom (projSpaceAwayEquiv S N l).toRingHom) ≫
        Proj.awayι (projSpaceGraded S N) (X l) (X_mem_projSpaceGraded S N l) one_pos ≫ F =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S))) ≫
        Spec.map (CommRingCat.ofHom (projSpaceAwayEquiv R N l).toRingHom) ≫
        Proj.awayι (projSpaceGraded R N) (X l) (X_mem_projSpaceGraded R N l) one_pos := by
  subst hfx
  rw [haway, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext
  apply RingHom.ext; intro z
  obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded R N)
    (X_mem_projSpaceGraded R N l) z
  change projSpaceAwayEquiv S N l (ψ _) =
    MvPolynomial.map (algebraMap R S) (projSpaceAwayEquiv R N l _)
  rw [hψ, projSpaceAwayEquiv_mk, projSpaceAwayEquiv_mk]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.map_X, hp, TauCeti.dehomogenize_X]; congr 1
    by_cases hjl : j = l
    · subst hjl; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hjl; simp

/-- Under `projSpaceBaseChangeIso`, standard chart `D₊(X_l)` on `ℙ^N_S` maps to `D₊(X_l)` on
`ℙ^N_R` via polynomial coefficient base change `R[Y₀, …, Y_{N-1}] → S[Y₀, …, Y_{N-1}]`. -/
theorem projSpaceBaseChangeIso_chart_comm (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) (l : Fin (N + 1)) :
    (projSpaceChartIso S N l).inv ≫ (Proj.basicOpen (projSpaceGraded S N) (X l)).ι ≫
        (projSpaceBaseChangeIso R S N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S))) ≫
        (projSpaceChartIso R N l).inv ≫ (Proj.basicOpen (projSpaceGraded R N) (X l)).ι := by
  obtain ⟨hIrr, hfst⟩ := projSpaceBaseChangeIso_hom_fst_eq_map R S N
  rw [hfst, projSpaceChartIso_inv_eq, projSpaceChartIso_inv_eq]
  simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc]
  exact projSpaceBaseChange_awayι_comm l (MvPolynomial.map_X (algebraMap R S) l)
    ((projSpaceBaseChangeGradedHom R S N).map_mem (X_mem_projSpaceGraded R N l))
    (fun m p hp ↦ Away.map_mk (projSpaceBaseChangeGradedHom R S N) (X l)
      (X_mem_projSpaceGraded R N l) m p hp)
    (Proj.awayι_comp_map (projSpaceBaseChangeGradedHom R S N) hIrr one_pos (X l)
      (X_mem_projSpaceGraded R N l))

/-- Preimage of `D₊(X_l)` under `projSpaceBaseChangeIso` projection is `D₊(X_l)`. -/
theorem projSpaceBaseChangeIso_preimage_basicOpen (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N : ℕ) (l : Fin (N + 1)) :
    ((projSpaceBaseChangeIso R S N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S)))) ⁻¹ᵁ
        Proj.basicOpen (projSpaceGraded R N) (X l) =
      Proj.basicOpen (projSpaceGraded S N) (X l) := by
  obtain ⟨hIrr, hfst⟩ := projSpaceBaseChangeIso_hom_fst_eq_map R S N
  rw [hfst, Proj.map_preimage_basicOpen]
  change Proj.basicOpen (projSpaceGraded S N) (MvPolynomial.map (algebraMap R S) (X l)) = _
  rw [MvPolynomial.map_X]
end ProjSpaceBaseChange
section HypersurfaceComplements
/-- Projective hypersurface section `Y ×_{ℙ^N_R} V₊(Q)` over any commutative ring `R`. -/
abbrev projHypersurfaceSection {R : Type u} [CommRing R] {N e : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace R N) (Q : MvPolynomial (Fin (N + 1)) R) (hQ : Q.IsHomogeneous e) :
    Scheme.{u} :=
  pullback i_Y (projectiveHypersurface.ι hQ)

/-- Closed immersion `projHypersurfaceSection i_Y Q hQ ⟶ Y`. -/
abbrev projHypersurfaceSectionProj {R : Type u} [CommRing R] {N e : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace R N) (Q : MvPolynomial (Fin (N + 1)) R) (hQ : Q.IsHomogeneous e) :
    projHypersurfaceSection i_Y Q hQ ⟶ Y :=
  pullback.fst i_Y (projectiveHypersurface.ι hQ)

private lemma mem_range_projectiveHypersurface_ι_iff {R : Type u} [CommRing R] {N e : ℕ}
    {Q : MvPolynomial (Fin (N + 1)) R} (hQ : Q.IsHomogeneous e) (z : projSpace R N) :
    z ∈ Set.range (projectiveHypersurface.ι hQ) ↔ Q ∈ z.asHomogeneousIdeal := by
  have hcl : Set.range (projectiveHypersurface.ι hQ) =
      ((projectiveHypersurface.ι hQ).ker.support : Set (projSpace R N)) := by
    rw [Scheme.Hom.support_ker,
      (projectiveHypersurface.ι hQ).isClosedEmbedding.isClosed_range.closure_eq]
  rw [hcl]
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_X_eq_top R N).symm ▸ Opens.mem_top z)
  change z ∈ (projectiveHypersurface.ι hQ).ker.supportSet ↔ _
  rw [(projectiveHypersurface.ι hQ).ker.mem_supportSet_iff_of_mem
      (U := projectiveHypersurface.chartAffineOpen R l) hl,
    projectiveHypersurface.ker_ideal_basicOpen, Scheme.zeroLocus_span,
    show Set.singleton _ = {_} from rfl, Scheme.zeroLocus_singleton, Set.mem_compl_iff,
    SetLike.mem_coe, projectiveHypersurface.chartEquationAway_def,
    Proj.basicOpen_awayToSection_mk (X_mem_projSpaceGraded R N l) e Q (by simpa using hQ),
    Proj.basicOpen_mul, Opens.mem_inf, not_and, Proj.mem_basicOpen, Proj.mem_basicOpen, not_not]
  exact ⟨fun h ↦ h hl, fun h _ ↦ h⟩

/-- Set-theoretic image characterization of `projHypersurfaceSectionProj` over any commutative
ring `R`. -/
theorem mem_range_projHypersurfaceSectionProj_iff {R : Type u} [CommRing R] {N e : ℕ}
    {Y : Scheme.{u}} (i_Y : Y ⟶ projSpace R N) {Q : MvPolynomial (Fin (N + 1)) R}
    (hQ : Q.IsHomogeneous e) (y : Y) :
    y ∈ Set.range (projHypersurfaceSectionProj i_Y Q hQ) ↔ Q ∈ (i_Y y).asHomogeneousIdeal := by
  rw [projHypersurfaceSectionProj, Scheme.Pullback.range_fst, Set.mem_preimage,
    mem_range_projectiveHypersurface_ι_iff hQ]
end HypersurfaceComplements
section CommRingChartIso
/-- Coordinate `R`-algebra homomorphism `R[Y₀, …, Y_{N-1}] →+* Γ(Y, U)` on any open
`U ≤ i_Y ⁻¹ᵁ D₊(X_l)` over an arbitrary commutative ring `R`. -/
def chartCoordRingHom {R : Type u} [CommRing R] {N : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace R N) (l : Fin (N + 1)) (U : Y.Opens)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l)) :
    MvPolynomial (Fin N) R →+* Γ(Y, U) :=
  let g : (U : Scheme.{u}) ⟶ Spec (.of (MvPolynomial (Fin N) R)) :=
    i_Y.resLE (Proj.basicOpen (projSpaceGraded R N) (X l)) U hUle ≫ (projSpaceChartIso R N l).hom
  ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).inv ≫ g.appTop ≫ U.topIso.hom).hom

theorem SpecMap_chartCoordRingHom {R : Type u} [CommRing R] {N : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace R N) (l : Fin (N + 1)) (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l)) :
    hUaff.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (chartCoordRingHom i_Y l U hUle)) =
      i_Y.resLE (Proj.basicOpen (projSpaceGraded R N) (X l)) U hUle ≫
        (projSpaceChartIso R N l).hom := by
  let g : (U : Scheme.{u}) ⟶ Spec (.of (MvPolynomial (Fin N) R)) :=
    i_Y.resLE (Proj.basicOpen (projSpaceGraded R N) (X l)) U hUle ≫ (projSpaceChartIso R N l).hom
  have hφ_def : CommRingCat.ofHom (chartCoordRingHom i_Y l U hUle) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin N) R))).inv ≫ g.appTop ≫ U.topIso.hom :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  rw [hφ_def, hUaff.isoSpec_hom, Scheme.Opens.toSpecΓ, Spec.map_comp, Spec.map_comp]
  simp only [Category.assoc]
  rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem chartCoordRingHom_eq_chartCoordAlgHom {K : Type u} [Field K] {N : ℕ} {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [i_Y.IsOver (Spec (.of K))]
    (l : Fin (N + 1)) (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)) (p : MvPolynomial (Fin N) K) :
    let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
    chartCoordRingHom i_Y l U hUle p = (chartCoordAlgHom i_Y l U hUle) p := by
  let _ : Algebra K Γ(Y, U) := ((Y.baseRingToStructurePresheaf K).app (op U)).hom.toAlgebra
  have hspec : Spec.map (CommRingCat.ofHom (chartCoordRingHom i_Y l U hUle)) =
      Spec.map (CommRingCat.ofHom (chartCoordAlgHom i_Y l U hUle).toRingHom) :=
    (cancel_epi hUaff.isoSpec.hom).mp
      ((SpecMap_chartCoordRingHom i_Y l U hUaff hUle).trans
        (SpecMap_chartCoordAlgHom i_Y l U hUaff hUle).symm)
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) p

private lemma pullback_baseChange_projSpace_fst {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of R))] (i_Y : Y ⟶ projSpace R N)
    [i_Y.IsOver (Spec (.of R))] :
    let g_S : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let i_S : pullback (Y ↘ Spec (.of R)) g_S ⟶ projSpace S N :=
      pullback.map (Y ↘ Spec (.of R)) g_S (projSpace R N ↘ Spec (.of R)) g_S i_Y (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ (projSpaceBaseChangeIso R S N).inv
    i_S ≫ (projSpaceBaseChangeIso R S N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R)) g_S =
      pullback.fst (Y ↘ Spec (.of R)) g_S ≫ i_Y := by
  intro g_S i_S; dsimp only [i_S]
  rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

private lemma isoSpec_comp_SpecMap_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) :
    hV.isoSpec.hom ≫ Spec.map (f.appLE U V hVU) = f.resLE U V hVU ≫ hU.isoSpec.hom := by
  rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, hU.isoSpec_hom_fromSpec,
    Scheme.Hom.resLE_comp_ι, ← hV.isoSpec_hom_fromSpec, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU]

private lemma chartCoordRingHom_baseChange_of_comm {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {N : ℕ} {Y Y_S : Scheme.{u}} (i_Y : Y ⟶ projSpace R N)
    (p : Y_S ⟶ Y) (i_S : Y_S ⟶ projSpace S N)
    (hi : i_S ≫ (projSpaceBaseChangeIso R S N).hom ≫
      pullback.fst (projSpace R N ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) =
      p ≫ i_Y)
    (l : Fin (N + 1)) (U : Y.Opens) (hUaff : IsAffineOpen U) (hUS_aff : IsAffineOpen (p ⁻¹ᵁ U))
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l))
    (hUS_le : p ⁻¹ᵁ U ≤ i_S ⁻¹ᵁ Proj.basicOpen (projSpaceGraded S N) (X l))
    (q : MvPolynomial (Fin N) R) :
    chartCoordRingHom i_S l (p ⁻¹ᵁ U) hUS_le (MvPolynomial.map (algebraMap R S) q) =
      (p.appLE U (p ⁻¹ᵁ U) le_rfl).hom (chartCoordRingHom i_Y l U hUle q) := by
  have hspec : Spec.map (CommRingCat.ofHom (chartCoordRingHom i_S l (p ⁻¹ᵁ U) hUS_le)) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap R S))) =
      Spec.map (p.appLE U (p ⁻¹ᵁ U) le_rfl) ≫
        Spec.map (CommRingCat.ofHom (chartCoordRingHom i_Y l U hUle)) := by
    rw [← cancel_epi hUS_aff.isoSpec.hom, ← Category.assoc,
      SpecMap_chartCoordRingHom i_S l _ hUS_aff hUS_le, ← Category.assoc,
      isoSpec_comp_SpecMap_appLE p hUaff hUS_aff le_rfl, Category.assoc, Category.assoc,
      SpecMap_chartCoordRingHom i_Y l U hUaff hUle,
      ← cancel_mono ((projSpaceChartIso R N l).inv ≫
        (Proj.basicOpen (projSpaceGraded R N) (X l)).ι)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← projSpaceBaseChangeIso_chart_comm R S N l]
    simp only [Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι_assoc]
    rw [hi, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc]
  have hring : CommRingCat.ofHom (MvPolynomial.map (algebraMap R S)) ≫
        CommRingCat.ofHom (chartCoordRingHom i_S l (p ⁻¹ᵁ U) hUS_le) =
      CommRingCat.ofHom (chartCoordRingHom i_Y l U hUle) ≫ p.appLE U (p ⁻¹ᵁ U) le_rfl :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp]; exact hspec)
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using
    congrArg (fun f ↦ f.hom q) hring

/-- Base-change naturality of `chartCoordRingHom` along any ring homomorphism `R → S`. -/
theorem chartCoordRingHom_baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of R))] (i_Y : Y ⟶ projSpace R N)
    [i_Y.IsOver (Spec (.of R))] (l : Fin (N + 1)) (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l)) :
    let g_S : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let Y_S := pullback (Y ↘ Spec (.of R)) g_S
    let i_S : Y_S ⟶ projSpace S N :=
      pullback.map (Y ↘ Spec (.of R)) g_S (projSpace R N ↘ Spec (.of R)) g_S i_Y (𝟙 _) (𝟙 _)
        (by simp) (by simp) ≫ (projSpaceBaseChangeIso R S N).inv
    let U_S : Y_S.Opens := pullback.fst (Y ↘ Spec (.of R)) g_S ⁻¹ᵁ U
    have hUS_le : U_S ≤ i_S ⁻¹ᵁ Proj.basicOpen (projSpaceGraded S N) (X l) := fun x hx ↦ by
      change i_S x ∈ Proj.basicOpen (projSpaceGraded S N) (X l)
      rw [← projSpaceBaseChangeIso_preimage_basicOpen R S N l, Scheme.Hom.mem_preimage]
      change (i_S ≫ (projSpaceBaseChangeIso R S N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R)) g_S) x ∈ _
      rw [pullback_baseChange_projSpace_fst (S := S) i_Y]; exact hUle hx
    ∀ p : MvPolynomial (Fin N) R,
      chartCoordRingHom i_S l U_S hUS_le (MvPolynomial.map (algebraMap R S) p) =
        ((pullback.fst (Y ↘ Spec (.of R)) g_S).appLE U U_S le_rfl).hom
          (chartCoordRingHom i_Y l U hUle p) := by
  intro g_S Y_S i_S U_S hUS_le
  have _ : IsAffineHom g_S := isAffineHom_of_isAffine g_S
  have _ : IsAffineHom (pullback.fst (Y ↘ Spec (.of R)) g_S) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  exact chartCoordRingHom_baseChange_of_comm i_Y (pullback.fst (Y ↘ Spec (.of R)) g_S) i_S
    (pullback_baseChange_projSpace_fst (S := S) i_Y) l U hUaff
    (hUaff.preimage (pullback.fst (Y ↘ Spec (.of R)) g_S)) hUle hUS_le

/-- **Affine chart identification for `hypersurfaceSection` over ANY commutative ring `R`**:
on any affine open `U ≤ i_Y ⁻¹ᵁ D₊(X_l)`, the preimage of `U` in `hypersurfaceSection i_Y Q hQ`
is isomorphic to `Spec (Γ(Y, U) ⧸ Ideal.span {chartCoordRingHom i_Y l U hUle (dehomogenize l Q)})`
compatibly with `hypersurfaceSectionProj`. -/
theorem hypersurfaceSection_chart_iso {R : Type u} [CommRing R] {N e : ℕ} {Y : Scheme.{u}}
    (i_Y : Y ⟶ projSpace R N) (Q : MvPolynomial (Fin (N + 1)) R) (hQ : Q.IsHomogeneous e)
    (l : Fin (N + 1)) (U : Y.Opens) (hUaff : IsAffineOpen U)
    (hUle : U ≤ i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded R N) (X l)) :
    let f : Γ(Y, U) := chartCoordRingHom i_Y l U hUle (TauCeti.dehomogenize l Q)
    ∃ eIso : (projHypersurfaceSectionProj i_Y Q hQ ⁻¹ᵁ U : Scheme.{u}) ≅
        Spec (.of (Γ(Y, U) ⧸ Ideal.span {f})),
      eIso.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
        (projHypersurfaceSectionProj i_Y Q hQ ∣_ U) ≫ hUaff.isoSpec.hom := by
  let I := projectiveHypersurface.ideal hQ; let φ := chartCoordRingHom i_Y l U hUle
  let I_l : Ideal (MvPolynomial (Fin N) R) := Ideal.span {TauCeti.dehomogenize l Q}
  let f : Γ(Y, U) := φ (TauCeti.dehomogenize l Q); let j := projHypersurfaceSectionProj i_Y Q hQ
  let iI := projectiveHypersurface.ι hQ; let W_l := Proj.basicOpen (projSpaceGraded R N) (X l)
  let V_l := Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l))
  have hpre_I : iI ⁻¹ᵁ W_l = V_l := projectiveHypersurface.ι_preimage_basicOpen hQ (X l)
  have hmk_mem : Ideal.Quotient.mk I.toIdeal (X l) ∈ I.quotientGrading 1 :=
    I.mk_X_mem_quotientGrading l
  let e_V : (V_l : Scheme.{u}) ≅ Spec (.of (MvPolynomial (Fin N) R ⧸ I_l)) :=
    Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l)) hmk_mem one_pos ≪≫
      Scheme.Spec.mapIso
        (projectiveHypersurface.chartAwayAlgEquiv hQ l).symm.toRingEquiv.toCommRingCatIso.op
  have hiI_chart : e_V.inv ≫ iI.resLE W_l V_l hpre_I.ge ≫ (projSpaceChartIso R N l).hom =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I_l)) := by
    let qmap : Away (projSpaceGraded R N) (X l) →+*
        Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l)) :=
      Away.map (projectiveHypersurface.quotientGradedHom I) (X l)
    have hmap_away : Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X l))
          hmk_mem one_pos ≫ iI =
        Spec.map (CommRingCat.ofHom qmap) ≫
          Proj.awayι (projSpaceGraded R N) (X l) (X_mem_projSpaceGraded R N l) one_pos := by
      dsimp only [iI, qmap]; rw [projectiveHypersurface.ι_def hQ]
      exact Proj.awayι_comp_map (projectiveHypersurface.quotientGradedHom I) _ one_pos (X l)
        (X_mem_projSpaceGraded R N l)
    have hkey : (Proj.basicOpenIsoSpec I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (X l)) hmk_mem one_pos).inv ≫
        iI.resLE W_l V_l hpre_I.ge ≫
        (Proj.basicOpenIsoSpec (projSpaceGraded R N) (X l)
          (X_mem_projSpaceGraded R N l) one_pos).hom =
        Spec.map (CommRingCat.ofHom qmap) := by
      rw [← cancel_mono (Proj.awayι (projSpaceGraded R N) (X l)
          (X_mem_projSpaceGraded R N l) one_pos), Category.assoc, Category.assoc,
        ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, hmap_away, Proj.basicOpenIsoSpec_inv_ι]
    rw [← cancel_mono (projSpaceChartIso R N l).inv, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, projSpaceChartIso_inv_eq,
      ← cancel_mono (Proj.basicOpenIsoSpec (projSpaceGraded R N) (X l)
        (X_mem_projSpaceGraded R N l) one_pos).hom]
    simp only [e_V, Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hkey]
    simp only [Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded R N)
      (X_mem_projSpaceGraded R N l) z
    change projectiveHypersurface.chartAwayAlgEquiv hQ l (qmap _) =
      Ideal.Quotient.mk I_l (projSpaceAwayEquiv R N l _)
    have hqm : qmap (Away.mk (projSpaceGraded R N) (X_mem_projSpaceGraded R N l) m p hp) =
        Away.mk I.quotientGrading hmk_mem m (Ideal.Quotient.mk I.toIdeal p)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp) :=
      Away.map_mk (projectiveHypersurface.quotientGradedHom I) (X l)
        (X_mem_projSpaceGraded R N l) m p hp
    rw [hqm, projectiveHypersurface.chartAwayAlgEquiv_mk, projSpaceAwayEquiv_mk]
  have hfst_le : j ⁻¹ᵁ U ≤ (pullback.snd i_Y iI) ⁻¹ᵁ V_l := fun x hx ↦ by
    change pullback.snd i_Y iI x ∈ V_l
    rw [← hpre_I, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, ← pullback.condition,
      Scheme.Hom.comp_apply]; exact hUle hx
  let q_V : (j ⁻¹ᵁ U : Scheme.{u}) ⟶ (V_l : Scheme.{u}) :=
    (pullback.snd i_Y iI).resLE V_l (j ⁻¹ᵁ U) hfst_le
  have hpb_open : IsPullback (j ∣_ U) q_V (i_Y.resLE W_l U hUle) (iI.resLE W_l V_l hpre_I.ge) := by
    have hcomm : (j ∣_ U) ≫ i_Y.resLE W_l U hUle = q_V ≫ iI.resLE W_l V_l hpre_I.ge := by
      rw [← cancel_mono W_l.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι, morphismRestrict_ι_assoc]
      dsimp only [q_V, j]; rw [Scheme.Hom.resLE_comp_ι_assoc, pullback.condition]
    have houter : IsPullback (j ∣_ U) (q_V ≫ V_l.ι) (i_Y.resLE W_l U hUle ≫ W_l.ι) iI := by
      rw [Scheme.Hom.resLE_comp_ι (pullback.snd i_Y iI) hfst_le, Scheme.Hom.resLE_comp_ι i_Y hUle]
      exact (isPullback_morphismRestrict j U).paste_vert (IsPullback.of_hasPullback i_Y iI)
    have hbot : ∀ (V' : (Proj I.quotientGrading).Opens) (h : iI ⁻¹ᵁ W_l = V'),
        IsPullback (iI.resLE W_l V' h.ge) V'.ι W_l.ι iI := by
      rintro V' rfl
      rw [show iI.resLE W_l (iI ⁻¹ᵁ W_l) le_rfl = iI ∣_ W_l from by
        rw [← cancel_mono W_l.ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]]
      exact isPullback_morphismRestrict iI W_l
    exact IsPullback.of_bot houter hcomm (hbot V_l hpre_I)
  have hpb_spec : IsPullback ((j ∣_ U) ≫ hUaff.isoSpec.hom) (q_V ≫ e_V.hom)
      (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I_l))) :=
    hpb_open.of_iso (Iso.refl _) hUaff.isoSpec e_V (projSpaceChartIso R N l) (by simp) (by simp)
      (SpecMap_chartCoordRingHom i_Y l U hUaff hUle).symm
      (by rw [← hiI_chart, Iso.hom_inv_id_assoc])
  let _ : Algebra (MvPolynomial (Fin N) R) Γ(Y, U) := φ.toAlgebra
  have hJ : I_l.map φ = Ideal.span {f} := by
    dsimp only [I_l, f]; rw [Ideal.map_span, Set.image_singleton]
  let htensor_iso : CommRingCat.of (Γ(Y, U) ⧸ Ideal.span {f}) ≅
      CommRingCat.of (Γ(Y, U) ⊗[MvPolynomial (Fin N) R] (MvPolynomial (Fin N) R ⧸ I_l)) :=
    ((Ideal.quotEquivOfEq hJ.symm).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(Y, U) I_l).toRingEquiv).toCommRingCatIso
  refine ⟨hpb_spec.isoPullback ≪≫
    pullbackSpecIso (MvPolynomial (Fin N) R) Γ(Y, U) (MvPolynomial (Fin N) R ⧸ I_l) ≪≫
    Scheme.Spec.mapIso htensor_iso.op, ?_⟩
  change (hpb_spec.isoPullback.hom ≫
      (pullbackSpecIso (MvPolynomial (Fin N) R) Γ(Y, U) (MvPolynomial (Fin N) R ⧸ I_l)).hom ≫
      Spec.map htensor_iso.hom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
    (j ∣_ U) ≫ hUaff.isoSpec.hom
  simp only [Category.assoc]; rw [← Spec.map_comp]
  have hring_mk : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})) ≫ htensor_iso.hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := MvPolynomial (Fin N) R) (A := Γ(Y, U)) (B := MvPolynomial (Fin N) R ⧸ I_l)) :=
    CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  rw [hring_mk, pullbackSpecIso_hom_fst]; exact hpb_spec.isoPullback_hom_fst
end CommRingChartIso

/-! ### Section 2: Characteristic-Universal Extension-Field Quadric Bertini -/
section ExtensionFieldBertini
/-- **Extension-field algebraic Bertini span criterion over a domain**: for a finitely generated
`K`-domain `A` of Krull dimension `≤ d` and `W : Matrix (Fin (d + 1)) ι A` with right inverse `R`,
there exists a nonzero polynomial `G ∈ K[T_r]` such that for EVERY field extension `L / K` and
every `t : ι → L` with `aeval t G ≠ 0`, the elements `∑ r, t r ⊗ₜ W i r` generate `⊤` in
`L ⊗[K] A`. -/
theorem exists_nonzero_poly_span_top_baseChange_of_domain {K A : Type u} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] {d : ℕ} (hdim : ringKrullDim A ≤ d)
    {ι : Type} [Fintype ι] (W : Matrix (Fin (d + 1)) ι A) (R : Matrix ι (Fin (d + 1)) A)
    (hWR : W * R = 1) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧
      ∀ (L : Type u) [Field L] [Algebra K L] (t : ι → L), MvPolynomial.aeval t G ≠ 0 →
        Ideal.span (Set.range fun i : Fin (d + 1) ↦ ∑ r : ι, t r ⊗ₜ[K] W i r) =
          (⊤ : Ideal (L ⊗[K] A)) := by
  classical
  let Y : Fin (d + 1) → MvPolynomial ι A := fun i ↦ ∑ r : ι, C (W i r) * X r
  let J : Ideal (MvPolynomial ι A) := Ideal.span (Set.range Y)
  let ψ : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun r : ι ↦ X r - ∑ i : Fin (d + 1), C (R r i) * Y i)
  have hsub_J : ∀ p : MvPolynomial ι A, p - ψ p ∈ J := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ, MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      rw [map_add, show p + q - (ψ p + ψ q) = (p - ψ p) + (q - ψ q) by ring]
      exact J.add_mem hp hq
    | mul_X p r hp =>
      have hXr : X r - ψ (X r) ∈ J := by
        rw [show X r - ψ (X r) = ∑ i : Fin (d + 1), C (R r i) * Y i by
          simp only [ψ, aeval_X, sub_sub_cancel]]
        exact J.sum_mem fun i _ ↦ J.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
      rw [map_mul, show p * X r - ψ p * ψ (X r) = (p - ψ p) * X r + ψ p * (X r - ψ (X r)) by ring]
      exact J.add_mem (J.mul_mem_right _ hp) (J.mul_mem_left _ hXr)
  have hker_le : RingHom.ker ψ.toRingHom ≤ J := fun p hp ↦ by
    have h0 : ψ p = 0 := hp; simpa [h0] using hsub_J p
  let F := FractionRing A; let ιAF : A →+* F := algebraMap A F
  let WF : Matrix (Fin (d + 1)) ι F := W.map ιAF; let RF : Matrix ι (Fin (d + 1)) F := R.map ιAF
  have hWRF : WF * RF = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrArg ιAF (congrFun (congrFun hWR i) j)
    rw [Matrix.mul_apply, Matrix.one_apply, map_sum] at h
    simpa [WF, RF, map_mul, apply_ite ιAF] using h
  let YF : Fin (d + 1) → MvPolynomial ι F := fun i ↦ ∑ r : ι, C (WF i r) * X r
  let ψF : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
    MvPolynomial.aeval (fun r : ι ↦ X r - ∑ i : Fin (d + 1), C (RF r i) * YF i)
  let mapAF : MvPolynomial ι A →+* MvPolynomial ι F := MvPolynomial.map ιAF
  have hcomm : ∀ p : MvPolynomial ι A, mapAF (ψ p) = ψF (mapAF p) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C a => simp [mapAF, ψ, ψF, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p r hp =>
      have hX : mapAF (ψ (X r)) = ψF (mapAF (X r)) := by simp [mapAF, ψ, ψF, Y, YF, WF, RF]
      simp [map_mul, hp, hX]
  let P : Matrix ι ι F := 1 - RF * WF
  have hPW : WF * P = 0 := by
    simp [P, Matrix.mul_sub, ← Matrix.mul_assoc, hWRF]
  have hPT_WT : P.transpose * WF.transpose = 0 := by rw [← Matrix.transpose_mul, hPW]; simp
  have hRT_WT : RF.transpose * WF.transpose = 1 := by rw [← Matrix.transpose_mul, hWRF]; simp
  have hWT_inj : Function.Injective (Matrix.mulVecLin WF.transpose) := fun v w hvw ↦ by
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hRT_WT, Matrix.one_mulVec] using
      congrArg (Matrix.mulVecLin RF.transpose) hvw
  have hdim_ker : d + 1 ≤ Module.finrank F (LinearMap.ker (Matrix.mulVecLin P.transpose)) := by
    rw [← show Module.finrank F (LinearMap.range (Matrix.mulVecLin WF.transpose)) = d + 1 by
      rw [LinearMap.finrank_range_of_inj hWT_inj, Module.finrank_fin_fun]]
    exact Submodule.finrank_mono fun _ ⟨v, hv⟩ ↦ by
      rw [← hv, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hPT_WT, Matrix.zero_mulVec]
  let k : ℕ := Module.finrank F (LinearMap.range (Matrix.mulVecLin P.transpose))
  have hk_add : k + (d + 1) ≤ Fintype.card ι := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P.transpose)
    rw [Module.finrank_fintype_fun_eq_card F] at hrn; omega
  have hψF_X (r : ι) : ψF (X r) = ∑ s : ι, C (P r s) * X s := by
    have h1 : ψF (X r) = X r - ∑ s : ι, C ((RF * WF) r s) * X s := by
      simp only [ψF, aeval_X, YF, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
    rw [h1]; conv_lhs => rw [show (X r : MvPolynomial ι F) =
      ∑ s : ι, C ((1 : Matrix ι ι F) r s) * X s by simp [Matrix.one_apply]]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by simp [P, sub_mul]
  let linMap : (ι → F) →ₗ[F] MvPolynomial ι F :=
    { toFun := fun v ↦ ∑ s : ι, C (v s) * X s
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum,
          RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  let b := Module.finBasis F (LinearMap.range (Matrix.mulVecLin P.transpose))
  let SF : Subalgebra F (MvPolynomial ι F) := Algebra.adjoin F (Set.range fun j ↦ linMap (b j).1)
  have hψF_mem (r : ι) : ψF (X r) ∈ SF := by
    let w : LinearMap.range (Matrix.mulVecLin P.transpose) :=
      ⟨P.transpose.mulVec (Pi.single r 1), ⟨Pi.single r 1, rfl⟩⟩
    have hw_eq : w.1 = fun s ↦ P r s := funext fun s ↦ by
      simp [w, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply]
    have hrepr : w.1 = ∑ j : Fin k, b.repr w j • (b j).1 := by
      have h := congrArg Subtype.val (b.sum_repr w)
      simp only [Submodule.coe_sum, SetLike.val_smul] at h; exact h.symm
    rw [show ψF (X r) = linMap w.1 from (hψF_X r).trans (by rw [hw_eq]; rfl), hrepr, map_sum]
    exact SF.sum_mem fun j _ ↦ by
      rw [map_smul]; exact SF.smul_mem (Algebra.subset_adjoin ⟨j, rfl⟩) _
  let φ_u : MvPolynomial (Fin k) F →ₐ[F] SF :=
    MvPolynomial.aeval (fun j ↦ (⟨linMap (b j).1, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : SF))
  have hφ_u_surj : Function.Surjective φ_u := fun ⟨x, hx⟩ ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact ⟨X j, by simp [φ_u]⟩
    | algebraMap c => exact ⟨C c, by ext; simp [φ_u, MvPolynomial.algebraMap_eq]⟩
    | add _ _ _ _ ihx ihy =>
      obtain ⟨p, hp⟩ := ihx; obtain ⟨q, hq⟩ := ihy
      exact ⟨p + q, Subtype.ext (by simp [map_add, congrArg Subtype.val hp,
        congrArg Subtype.val hq])⟩
    | mul _ _ _ _ ihx ihy =>
      obtain ⟨p, hp⟩ := ihx; obtain ⟨q, hq⟩ := ihy
      exact ⟨p * q, Subtype.ext (by simp [map_mul, congrArg Subtype.val hp,
        congrArg Subtype.val hq])⟩
  have htrdeg_F : Algebra.trdeg F SF ≤ (k : Cardinal.{u}) :=
    (_root_.trdeg_le_of_surjective φ_u hφ_u_surj).trans
      (by rw [MvPolynomial.trdeg_of_isDomain]; simp)
  have htrdeg_KF : Algebra.trdeg K F ≤ (d : Cardinal.{u}) := by
    have _ : Algebra.IsAlgebraic A F := ⟨fun x ↦ by
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x
      refine ⟨Polynomial.C (s : A) * Polynomial.X - Polynomial.C a, fun h0 ↦
        nonZeroDivisors.ne_zero s.2 (by
          simpa using congrArg (fun p : Polynomial A ↦ p.coeff 1) h0), by
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [mul_comm, ← hs, sub_self]⟩⟩
    have htrdeg_add := _root_.trdeg_add_eq (A := F) K A
    rw [_root_.trdeg_eq_zero (R := A) (A := F), add_zero] at htrdeg_add
    have hfin_KF : Algebra.trdeg K F < Cardinal.aleph0 :=
      htrdeg_add ▸ _root_.trdeg_lt_aleph0_of_finiteType
    have htoNat_le : (Algebra.trdeg K F).toNat ≤ d := by
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K A F] at hdim; exact_mod_cast hdim
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin_KF]; exact_mod_cast htoNat_le
  have htrdeg_K_SF : Algebra.trdeg K SF < (Fintype.card ι : Cardinal.{u}) := by
    have _ : Nontrivial SF := ⟨⟨0, SF.zero_mem⟩, ⟨1, SF.one_mem⟩, fun h ↦
      zero_ne_one (congrArg Subtype.val h)⟩
    have _ : FaithfulSMul F SF :=
      (faithfulSMul_iff_algebraMap_injective F SF).mpr (RingHom.injective _)
    rw [← _root_.trdeg_add_eq (A := SF) K F]
    exact lt_of_le_of_lt (add_le_add htrdeg_KF htrdeg_F) (by norm_cast; omega)
  let θ : MvPolynomial ι K →ₐ[K] SF :=
    MvPolynomial.aeval (fun r : ι ↦ (⟨ψF (X r), hψF_mem r⟩ : SF))
  have hnot_inj : ¬ Function.Injective θ := fun hinj ↦ by
    have hle := _root_.trdeg_le_of_injective θ hinj
    rw [MvPolynomial.trdeg_of_isDomain] at hle
    exact not_lt_of_ge (by simpa using hle) htrdeg_K_SF
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨p₁, p₂, hθeq, hne⟩ := hnot_inj
  let G : MvPolynomial ι K := p₁ - p₂
  have hψF_G : ψF (MvPolynomial.map (algebraMap K F) G) = 0 := by
    have hval : ∀ p : MvPolynomial ι K,
        (θ p : MvPolynomial ι F) = ψF (MvPolynomial.map (algebraMap K F) p) := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c =>
        dsimp only [θ, ψF]; rw [MvPolynomial.map_C, aeval_C, aeval_C]
        exact (IsScalarTower.algebraMap_apply K F (MvPolynomial ι F) c)
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p r hp => simp [θ, map_mul, hp]
    rw [← hval G]; simp [G, map_sub, hθeq]
  have hG_mem_J : MvPolynomial.map (algebraMap K A) G ∈ J := hker_le <| by
    apply MvPolynomial.map_injective ιAF (IsFractionRing.injective A F)
    change mapAF (ψ (MvPolynomial.map (algebraMap K A) G)) = mapAF 0
    rw [map_zero, hcomm, show mapAF (MvPolynomial.map (algebraMap K A) G) =
        MvPolynomial.map (algebraMap K F) G by
      dsimp only [mapAF]; rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq K A F]]
    exact hψF_G
  refine ⟨G, sub_ne_zero.mpr hne, fun L _ _ t ht ↦ ?_⟩
  let ev : MvPolynomial ι A →+* L ⊗[K] A :=
    MvPolynomial.eval₂Hom Algebra.TensorProduct.includeRight.toRingHom (fun r : ι ↦ t r ⊗ₜ[K] 1)
  have hev_G : ev (MvPolynomial.map (algebraMap K A) G) = MvPolynomial.aeval t G ⊗ₜ[K] 1 := by
    have hcomp : ∀ p : MvPolynomial ι K,
        ev (MvPolynomial.map (algebraMap K A) p) = MvPolynomial.aeval t p ⊗ₜ[K] 1 := fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp only [ev, MvPolynomial.map_C, eval₂Hom_C, aeval_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
      | add p q hp hq => simp [map_add, hp, hq, TensorProduct.add_tmul]
      | mul_X p r hp =>
        simp only [ev, map_mul, MvPolynomial.map_X, eval₂Hom_X', aeval_X, hp,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact hcomp G
  have hev_Y (i : Fin (d + 1)) : ev (Y i) = ∑ r : ι, t r ⊗ₜ[K] W i r := by
    simp only [Y, ev, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hmem : MvPolynomial.aeval t G ⊗ₜ[K] (1 : A) ∈ J.map ev :=
    hev_G ▸ Ideal.mem_map_of_mem ev hG_mem_J
  have hJ_map : J.map ev =
      Ideal.span (Set.range fun i : Fin (d + 1) ↦ ∑ r : ι, t r ⊗ₜ[K] W i r) := by
    rw [Ideal.map_span, ← Set.range_comp]; congr 1; ext a; simp [hev_Y]
  rw [hJ_map] at hmem
  exact Ideal.eq_top_of_isUnit_mem _ hmem
    (isUnit_iff_exists_inv.mpr ⟨(MvPolynomial.aeval t G)⁻¹ ⊗ₜ[K] 1, by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ ht, mul_one]; rfl⟩)

/-- **Extension-field algebraic Bertini span criterion for any standard smooth `K`-algebra `A`** of
relative dimension `d`: single nonzero polynomial `G ∈ K[T_r]` working over EVERY extension `L / K`.
-/
theorem exists_nonzero_poly_span_top_baseChange_of_isStandardSmooth {K A : Type u} [Field K]
    [CommRing A] [Algebra K A] {d : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension d K A]
    {ι : Type} [Fintype ι] (W : Matrix (Fin (d + 1)) ι A) (R : Matrix ι (Fin (d + 1)) A)
    (hWR : W * R = 1) :
    ∃ G : MvPolynomial ι K, G ≠ 0 ∧
      ∀ (L : Type u) [Field L] [Algebra K L] (t : ι → L), MvPolynomial.aeval t G ≠ 0 →
        Ideal.span (Set.range fun i : Fin (d + 1) ↦ ∑ r : ι, t r ⊗ₜ[K] W i r) =
          (⊤ : Ideal (L ⊗[K] A)) := by
  classical
  have _ : Algebra.IsStandardSmooth K A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  have hex (p : hfin.toFinset) : ∃ Gp : MvPolynomial ι K, Gp ≠ 0 ∧
      ∀ (L : Type u) [Field L] [Algebra K L] (t : ι → L), MvPolynomial.aeval t Gp ≠ 0 →
        Ideal.span (Set.range fun i : Fin (d + 1) ↦
          ∑ r : ι, t r ⊗ₜ[K] Ideal.Quotient.mk p.1 (W i r)) = (⊤ : Ideal (L ⊗[K] (A ⧸ p.1))) := by
    have hp : p.1 ∈ minimalPrimes A := hfin.mem_toFinset.mp p.2
    have _ : p.1.IsPrime := hp.1.1
    have hdim_p : ringKrullDim (A ⧸ p.1) ≤ d :=
      (TauCeti.ringKrullDim_quotient_of_isStandardSmoothOfRelativeDimension K d hp).le
    have hWR_p : W.map (Ideal.Quotient.mk p.1) * R.map (Ideal.Quotient.mk p.1) = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have h := congrArg (Ideal.Quotient.mk p.1) (congrFun (congrFun hWR i) j)
      rw [Matrix.mul_apply, Matrix.one_apply, map_sum] at h
      simpa [map_mul, apply_ite (Ideal.Quotient.mk p.1)] using h
    exact exists_nonzero_poly_span_top_baseChange_of_domain hdim_p
      (W.map (Ideal.Quotient.mk p.1)) (R.map (Ideal.Quotient.mk p.1)) hWR_p
  choose Gp hGp_ne hGp_top using hex
  refine ⟨∏ p : hfin.toFinset, Gp p, Finset.prod_ne_zero_iff.mpr fun p _ ↦ hGp_ne p,
    fun L _ _ t ht ↦ ?_⟩
  by_contra hne_top
  obtain ⟨M, hM_max, hI_le_M⟩ := Ideal.exists_le_maximal _ hne_top
  let ιR := (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := A)).toRingHom
  have _ : (M.comap ιR).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (J := M.comap ιR) bot_le
  let ps : hfin.toFinset := ⟨p, hfin.mem_toFinset.mpr hp_min⟩
  have htop_p := hGp_top ps L t fun h0 ↦ ht <| by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ps) h0
  let F := (L ⊗[K] A) ⧸ M; have _ : M.IsMaximal := hM_max; have _ : Nontrivial F := inferInstance
  let qA : A ⧸ p →ₐ[K] F := Ideal.Quotient.liftₐ p
    ((Ideal.Quotient.mkₐ K M).comp Algebra.TensorProduct.includeRight) fun a ha ↦ by
      change Ideal.Quotient.mk M ((1 : L) ⊗ₜ[K] a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact hp_le ha
  let ψ : L ⊗[K] (A ⧸ p) →ₐ[L] F := Algebra.TensorProduct.lift (Algebra.ofId L F) qA fun _ _ ↦
    Commute.all _ _
  have hψ_le : Ideal.span (Set.range fun i : Fin (d + 1) ↦
      ∑ r : ι, t r ⊗ₜ[K] Ideal.Quotient.mk p (W i r)) ≤ RingHom.ker ψ.toRingHom := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    change ψ (∑ r : ι, t r ⊗ₜ[K] Ideal.Quotient.mk p (W i r)) = 0
    have heq : ψ (∑ r : ι, t r ⊗ₜ[K] Ideal.Quotient.mk p (W i r)) =
        Ideal.Quotient.mk M (∑ r : ι, t r ⊗ₜ[K] W i r) := by
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [ψ, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, qA,
        Ideal.Quotient.liftₐ_apply]
      change Ideal.Quotient.mk M (t r ⊗ₜ[K] (1 : A)) * Ideal.Quotient.mk M ((1 : L) ⊗ₜ[K] W i r) =
        Ideal.Quotient.mk M (t r ⊗ₜ[K] W i r)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [heq, Ideal.Quotient.eq_zero_iff_mem]; exact hI_le_M (Ideal.subset_span ⟨i, rfl⟩)
  rw [htop_p] at hψ_le
  exact (one_ne_zero : (1 : F) ≠ 0)
    (by simpa using hψ_le (Submodule.mem_top : (1 : L ⊗[K] (A ⧸ p)) ∈ ⊤))

private def baseChangeDerivation {K L A : Type u} [Field K] [Field L] [CommRing A]
    [Algebra K L] [Algebra K A] (D : Derivation K A A) :
    Derivation L (L ⊗[K] A) (L ⊗[K] A) where
  toLinearMap := LinearMap.baseChange L D.toLinearMap
  map_one_eq_zero' := by
    change LinearMap.baseChange L D.toLinearMap ((1 : L) ⊗ₜ[K] (1 : A)) = 0
    simp [LinearMap.baseChange_tmul]
  leibniz' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul c₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul c₂ a₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul,
          Derivation.coeFn_coe, D.leibniz, smul_eq_mul, TensorProduct.tmul_add]; rw [mul_comm c₂ c₁]
      | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_eq_mul, add_mul]; abel
    | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, smul_eq_mul, mul_add]; abel

private lemma baseChangeDerivation_tmul {K L A : Type u} [Field K] [Field L] [CommRing A]
    [Algebra K L] [Algebra K A] (D : Derivation K A A) (c : L) (a : A) :
    baseChangeDerivation (L := L) D (c ⊗ₜ[K] a) = c ⊗ₜ[K] D a :=
  LinearMap.baseChange_tmul D.toLinearMap c a

private lemma allQuadricRightInv' {K A : Type u} [Field K] [CommRing A] [Algebra K A] {N : ℕ}
    (φ : MvPolynomial (Fin N) K →ₐ[K] A) (l : Fin (N + 1)) :
    ∃ RU : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) A,
      Matrix.of (fun a : Fin (N + 1) ↦ fun r : Fin (N + 1) × Fin (N + 1) ↦
        Fin.cases (motive := fun _ ↦ A) (φ (TauCeti.dehomogenize l (X r.1 * X r.2)))
          (fun j ↦ φ (pderiv j (TauCeti.dehomogenize l (X r.1 * X r.2)))) a) * RU = 1 := by
  let ell : Fin (N + 1) × Fin (N + 1) := (l, l)
  let el : Fin N → Fin (N + 1) × Fin (N + 1) := fun j ↦ (l.succAbove j, l)
  refine ⟨Matrix.of fun r b ↦ Fin.cases (motive := fun _ ↦ A) (if r = ell then (1 : A) else 0)
    (fun j ↦ (if r = el j then (1 : A) else 0) - (if r = ell then φ (X j) else 0)) b, ?_⟩
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [ell, map_mul, TauCeti.dehomogenize_X, mul_ite]
  · simp [ell, el, map_mul, TauCeti.dehomogenize_X, mul_sub, Finset.sum_sub_distrib,
      mul_ite, (Fin.succ_ne_zero j).symm]
  · simp [ell, map_mul, TauCeti.dehomogenize_X, mul_ite, Fin.succ_ne_zero]
  · simp only [el, ell, Matrix.of_apply, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul,
      TauCeti.dehomogenize_X, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, pderiv_X,
      Derivation.map_one_eq_zero, map_zero, zero_mul, sub_zero, Fin.succ_inj, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

private lemma exists_poly_local_quadric_baseChange {K : Type} [Field K] {N d : ℕ}
    {Y : Scheme.{0}} [Y.Over (Spec (.of K))] (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y]
    [i_Y.IsOver (Spec (.of K))] (l : Fin (N + 1))
    (h : Γ(Y, i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)))
    (hsm : ((Y.baseRingToStructurePresheaf K).app
      (op (Y.basicOpen h))).hom.IsStandardSmoothOfRelativeDimension d)
    [Algebra K Γ(Y, Y.basicOpen h)]
    (halg : algebraMap K Γ(Y, Y.basicOpen h) =
      ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h))).hom) :
    ∃ G : MvPolynomial (Fin (N + 1) × Fin (N + 1)) K, G ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] (t : Fin (N + 1) × Fin (N + 1) → Ω'),
        MvPolynomial.aeval t G ≠ 0 →
        let f : Ω' ⊗[K] Γ(Y, Y.basicOpen h) :=
          ∑ r : Fin (N + 1) × Fin (N + 1),
            t r ⊗ₜ[K] chartCoordRingHom i_Y l (Y.basicOpen h) (Y.basicOpen_le h)
              (TauCeti.dehomogenize l (X r.1 * X r.2))
        ∀ (Q : Ideal (Ω' ⊗[K] Γ(Y, Y.basicOpen h))) [Q.IsPrime], f ∈ Q →
          algebraMap (Ω' ⊗[K] Γ(Y, Y.basicOpen h)) (Localization.AtPrime Q) f ∉
            IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  have hAlg_eq : ‹Algebra K Γ(Y, Y.basicOpen h)› =
      ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h))).hom.toAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun halg)
  subst hAlg_eq; let V := Y.basicOpen h
  let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
  have hVaff : IsAffineOpen V := ((Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X l)
    (X_mem_projSpaceGraded K N l) one_pos).preimage i_Y).basicOpen h
  have _ : Algebra.IsStandardSmoothOfRelativeDimension d K Γ(Y, V) := hsm.toAlgebra
  let φ : MvPolynomial (Fin N) K →ₐ[K] Γ(Y, V) := chartCoordAlgHom i_Y l V (Y.basicOpen_le h)
  let q (r : Fin (N + 1) × Fin (N + 1)) : MvPolynomial (Fin N) K :=
    TauCeti.dehomogenize l (X r.1 * X r.2)
  simp_rw [show ∀ r, chartCoordRingHom i_Y l (Y.basicOpen h) (Y.basicOpen_le h)
      (TauCeti.dehomogenize l (X r.1 * X r.2)) = φ (q r) from fun r ↦
    chartCoordRingHom_eq_chartCoordAlgHom i_Y l V hVaff (Y.basicOpen_le h) (q r)]
  by_cases hnt : Nontrivial Γ(Y, V)
  · have hspan := span_kaehlerDifferential_chartCoordAlgHom_basicOpen i_Y l h
    obtain ⟨D, M, hJM⟩ := exists_derivations_rightInv_of_isStandardSmooth (d := d) φ hspan
    obtain ⟨RU, hRU⟩ := allQuadricRightInv' φ l
    let U : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) Γ(Y, V) :=
      Matrix.of fun a r ↦ Fin.cases (motive := fun _ ↦ Γ(Y, V)) (φ (q r))
        (fun j ↦ φ (pderiv j (q r))) a
    let Bmat : Matrix (Fin (d + 1)) (Fin (N + 1)) Γ(Y, V) :=
      Matrix.of fun a b ↦ Fin.cases (motive := fun _ ↦ Γ(Y, V))
        (Fin.cases (motive := fun _ ↦ Γ(Y, V)) (1 : Γ(Y, V)) (fun _ ↦ 0) b)
        (fun i ↦ Fin.cases (motive := fun _ ↦ Γ(Y, V)) (0 : Γ(Y, V)) (fun j ↦ D i (φ (X j))) b) a
    let Mext : Matrix (Fin (N + 1)) (Fin (d + 1)) Γ(Y, V) :=
      Matrix.of fun b c ↦ Fin.cases (motive := fun _ ↦ Γ(Y, V))
        (Fin.cases (motive := fun _ ↦ Γ(Y, V)) (1 : Γ(Y, V)) (fun _ ↦ 0) c)
        (fun j ↦ Fin.cases (motive := fun _ ↦ Γ(Y, V)) (0 : Γ(Y, V)) (fun k ↦ M j k) c) b
    have hBM : Bmat * Mext = 1 := by
      ext a c; refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun k ↦ ?_) c
      · simp [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero k).symm]
      · simp [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
      · have h1 := congrFun (congrFun hJM i) k
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at h1
        simpa [Bmat, Mext, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h1
    let W : Matrix (Fin (d + 1)) (Fin (N + 1) × Fin (N + 1)) Γ(Y, V) :=
      Matrix.of fun a r ↦ Fin.cases (motive := fun _ ↦ Γ(Y, V)) (φ (q r))
        (fun i ↦ D i (φ (q r))) a
    have hW_eq : W = Bmat * U := by
      ext a r; refine Fin.cases ?_ (fun i ↦ ?_) a
      · simp [W, Bmat, U, Matrix.mul_apply, Fin.sum_univ_succ]
      · have hchain : ∀ p : MvPolynomial (Fin N) K,
            D i (φ p) = ∑ j : Fin N, D i (φ (X j)) * φ (pderiv j p) := fun p ↦ by
          induction p using MvPolynomial.induction_on with
          | C c => simp [Derivation.map_algebraMap]
          | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂, mul_add, Finset.sum_add_distrib]
          | mul_X p k hp =>
            rw [map_mul, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
            have hterm (j : Fin N) : D i (φ (X j)) * φ (pderiv j (p * X k)) =
                φ (X k) * (D i (φ (X j)) * φ (pderiv j p)) +
                  (if j = k then φ p * D i (φ (X j)) else 0) := by
              rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
              by_cases hjk : j = k
              · subst hjk; simp only [↓reduceIte, smul_eq_mul, mul_one, map_add, map_mul]; ring
              · simp only [hjk, Ne.symm hjk, ↓reduceIte, smul_eq_mul, mul_zero, zero_add,
                  add_zero, map_mul]; ring
            simp_rw [hterm, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rw [add_comm]
        simp only [W, Bmat, U, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        exact hchain (q r)
    have hWR : W * (RU * Mext) = 1 := by
      rw [hW_eq, Matrix.mul_assoc, ← Matrix.mul_assoc U RU Mext, hRU, Matrix.one_mul, hBM]
    obtain ⟨G, hG_ne, hG_top⟩ :=
      exists_nonzero_poly_span_top_baseChange_of_isStandardSmooth (K := K) W (RU * Mext) hWR
    refine ⟨G, hG_ne, fun Ω' _ _ t ht Q _ hfQ ↦ ?_⟩
    have htop := hG_top Ω' t ht
    obtain ⟨i, hi⟩ : ∃ i : Fin d, baseChangeDerivation (L := Ω') (D i)
        (∑ r, t r ⊗ₜ[K] φ (q r)) ∉ Q := by
      by_contra hall; push Not at hall
      have hle : Ideal.span (Set.range fun a : Fin (d + 1) ↦ ∑ r, t r ⊗ₜ[K] W a r) ≤ Q := by
        rw [Ideal.span_le]; rintro _ ⟨a, rfl⟩
        refine Fin.cases (by simpa [W] using hfQ) (fun i ↦ ?_) a
        have hDi : baseChangeDerivation (L := Ω') (D i) (∑ r, t r ⊗ₜ[K] φ (q r)) =
            ∑ r, t r ⊗ₜ[K] D i (φ (q r)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ baseChangeDerivation_tmul ..
        simpa [W, ← hDi] using hall i
      exact ‹Q.IsPrime›.ne_top (top_le_iff.mp (htop ▸ hle))
    exact (baseChangeDerivation (L := Ω') (D i)).algebraMap_notMem_maximalIdeal_sq hi
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, one_ne_zero, fun Ω' _ _ t _ Q _ _ ↦ ?_⟩
    have _ : Subsingleton (Ω' ⊗[K] Γ(Y, V)) := inferInstance
    exact absurd (Subsingleton.elim (1 : Ω' ⊗[K] Γ(Y, V)) 0)
      (fun h10 ↦ ‹Q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem Q (h10 ▸ Q.zero_mem) isUnit_one))

/-- Base-change tensor equivalence `S ⊗[R] Γ(Y, V) ≃ₐ[S] Γ(Y_S, V_S)` for an affine open `V ⊆ Y`
over arbitrary commutative rings `R → S`. -/
theorem openPullback_tensorAlgEquiv {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {Y : Scheme.{0}} [Y.Over (Spec (.of R))] (V : Y.Opens) (hVaff : IsAffineOpen V) :
    let g_S : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let Y_S := pullback (Y ↘ Spec (.of R)) g_S
    let V_S : Y_S.Opens := pullback.fst (Y ↘ Spec (.of R)) g_S ⁻¹ᵁ V
    let _ : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    let _ : Y_S.Over (Spec (.of S)) := ⟨pullback.snd (Y ↘ Spec (.of R)) g_S⟩
    let _ : Algebra S Γ(Y_S, V_S) :=
      ((Y_S.baseRingToStructurePresheaf S).app (op V_S)).hom.toAlgebra
    ∃ e : S ⊗[R] Γ(Y, V) ≃ₐ[S] Γ(Y_S, V_S),
      ∀ (c : S) (a : Γ(Y, V)), e (c ⊗ₜ[R] a) =
        algebraMap S Γ(Y_S, V_S) c *
          ((pullback.fst (Y ↘ Spec (.of R)) g_S).appLE V V_S le_rfl).hom a := by
  intro g_S Y_S V_S _ _ _
  have _ : IsAffineHom g_S := isAffineHom_of_isAffine g_S
  have _ : IsAffineHom (pullback.fst (Y ↘ Spec (.of R)) g_S) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have hVS_aff : IsAffineOpen V_S := hVaff.preimage (pullback.fst (Y ↘ Spec (.of R)) g_S)
  have hV_spec : hVaff.fromSpec ≫ (Y ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, V))) :=
    (IsAffineOpen.fromSpec_comp_eq_SpecMap (Y ↘ Spec (.of R)) hVaff).trans <|
      congrArg Spec.map (Scheme.baseRingToStructurePresheaf_app_eq_appLE R Y V).symm
  have hpb : IsPullback ((pullback.fst (Y ↘ Spec (.of R)) g_S ∣_ V) ≫ hVaff.isoSpec.hom)
      (V_S.ι ≫ pullback.snd (Y ↘ Spec (.of R)) g_S)
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(Y, V)))) g_S :=
    ((isPullback_morphismRestrict (pullback.fst (Y ↘ Spec (.of R)) g_S) V).paste_vert
      (IsPullback.of_hasPullback (Y ↘ Spec (.of R)) g_S)).of_iso (Iso.refl _) hVaff.isoSpec
      (Iso.refl _) (Iso.refl _) (by simp) rfl
      (by rw [← hV_spec, Iso.refl_hom, Category.comp_id, ← hVaff.isoSpec_inv_ι, Category.assoc,
        Iso.hom_inv_id_assoc]) (by simp)
  let eSch : (V_S : Scheme.{0}) ≅ Spec (.of (S ⊗[R] Γ(Y, V))) :=
    hpb.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso R S Γ(Y, V)
  let eSpec : Spec (.of Γ(Y_S, V_S)) ≅ Spec (.of (S ⊗[R] Γ(Y, V))) := hVS_aff.isoSpec.symm ≪≫ eSch
  have he_snd : eSch.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] Γ(Y, V)))) =
      V_S.ι ≫ pullback.snd (Y ↘ Spec (.of R)) g_S := by
    simp only [eSch, Iso.trans_hom, Category.assoc]
    rw [pullbackSpecIso_hom_fst R S Γ(Y, V), pullbackSymmetry_hom_comp_fst,
      hpb.isoPullback_hom_snd]
  have he_fst : eSch.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := Γ(Y, V)) :
          Γ(Y, V) →+* S ⊗[R] Γ(Y, V))) =
      (pullback.fst (Y ↘ Spec (.of R)) g_S ∣_ V) ≫ hVaff.isoSpec.hom := by
    simp only [eSch, Iso.trans_hom, Category.assoc]
    rw [pullbackSpecIso_hom_snd R S Γ(Y, V), pullbackSymmetry_hom_comp_snd,
      hpb.isoPullback_hom_fst]
  let φ_ring : CommRingCat.of (S ⊗[R] Γ(Y, V)) ≅ Γ(Y_S, V_S) :=
    (Scheme.Spec.preimageIso eSpec).unop
  have hφ_spec : Spec.map φ_ring.hom = eSpec.hom := Scheme.Spec.map_preimage eSpec.hom
  have hcomm_S : CommRingCat.ofHom (algebraMap S (S ⊗[R] Γ(Y, V))) ≫ φ_ring.hom =
      CommRingCat.ofHom (algebraMap S Γ(Y_S, V_S)) := Spec.map_injective <| by
    rw [Spec.map_comp, hφ_spec]
    change (hVS_aff.isoSpec.inv ≫ eSch.hom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[R] Γ(Y, V)))) = _
    rw [Category.assoc, he_snd, ← Category.assoc, hVS_aff.isoSpec_inv_ι]
    exact (IsAffineOpen.fromSpec_comp_eq_SpecMap (Y_S ↘ Spec (.of S)) hVS_aff).trans <|
      congrArg Spec.map (Scheme.baseRingToStructurePresheaf_app_eq_appLE S Y_S V_S).symm
  have hcomm_A : CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := Γ(Y, V)) :
          Γ(Y, V) →+* S ⊗[R] Γ(Y, V)) ≫
        φ_ring.hom = (pullback.fst (Y ↘ Spec (.of R)) g_S).appLE V V_S le_rfl :=
    Spec.map_injective <| by
      rw [Spec.map_comp, hφ_spec]
      change (hVS_aff.isoSpec.inv ≫ eSch.hom) ≫ Spec.map _ = _
      rw [Category.assoc, he_fst, ← cancel_epi hVS_aff.isoSpec.hom, Iso.hom_inv_id_assoc,
        ← cancel_mono hVaff.fromSpec, Category.assoc, hVaff.isoSpec_hom_fromSpec,
        morphismRestrict_ι, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec _ hVaff hVS_aff
          le_rfl, ← Category.assoc hVS_aff.isoSpec.hom, hVS_aff.isoSpec_hom_fromSpec]
  let e : S ⊗[R] Γ(Y, V) ≃ₐ[S] Γ(Y_S, V_S) :=
    { φ_ring.commRingCatIsoToRingEquiv with
      commutes' := fun c ↦ (show φ_ring.commRingCatIsoToRingEquiv _ = φ_ring.hom.hom _ from
        rfl).trans (ConcreteCategory.congr_hom hcomm_S c) }
  refine ⟨e, fun c a ↦ ?_⟩
  rw [show c ⊗ₜ[R] a = (c ⊗ₜ[R] (1 : Γ(Y, V))) * ((1 : S) ⊗ₜ[R] a) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul]
  exact congrArg₂ (· * ·) (e.commutes c) ((show φ_ring.commRingCatIsoToRingEquiv _ =
    φ_ring.hom.hom _ from rfl).trans (ConcreteCategory.congr_hom hcomm_A a))

private lemma isSMulRegular_of_notMem_minimalPrimes {A : Type*} [CommRing A] [IsReduced A]
    {f : A} (hf : ∀ p ∈ minimalPrimes A, f ∉ p) : IsSMulRegular A f := fun a b hab ↦ by
  have hsub : f * (a - b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hab
  have hmem : a - b ∈ nilradical A := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]; intro q hq; have _ : q.IsPrime := hq
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le (J := q) bot_le
    have _ : p.IsPrime := hp_min.1.1
    exact hp_le ((‹p.IsPrime›.mem_or_mem (hsub.symm ▸ p.zero_mem)).resolve_left (hf p hp_min))
  rw [nilradical_eq_zero] at hmem; exact sub_eq_zero.mp hmem

private lemma ker_eq_of_chart_iso {Y W : Scheme.{0}} (j : W ⟶ Y) [IsClosedImmersion j]
    (U : Y.affineOpens) (f : Γ(Y, U.1))
    (e : (j ⁻¹ᵁ U.1 : Scheme.{0}) ≅ Spec (.of (Γ(Y, U.1) ⧸ Ideal.span {f})))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
      (j ∣_ U.1) ≫ U.2.isoSpec.hom) : j.ker.ideal U = Ideal.span {f} := by
  have hUaff : IsAffineOpen U.1 := U.2
  have hpre : IsAffineOpen (j ⁻¹ᵁ U.1) := hUaff.preimage j
  have hspec : (hpre.isoSpec.inv ≫ e.hom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
      Spec.map (j.app U.1) := by
    rw [Category.assoc, he, ← cancel_epi hpre.isoSpec.hom, Iso.hom_inv_id_assoc,
      ← cancel_mono hUaff.fromSpec, Category.assoc, hUaff.isoSpec_hom_fromSpec, morphismRestrict_ι,
      Scheme.Hom.app_eq_appLE, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec j hUaff hpre le_rfl,
      ← Category.assoc hpre.isoSpec.hom, hpre.isoSpec_hom_fromSpec]
  let φ : CommRingCat.of (Γ(Y, U.1) ⧸ Ideal.span {f}) ≅ Γ(W, j ⁻¹ᵁ U.1) :=
    (Scheme.Spec.preimageIso (hpre.isoSpec.symm ≪≫ e)).unop
  have hφ : Spec.map φ.hom = hpre.isoSpec.inv ≫ e.hom :=
    Scheme.Spec.map_preimage (hpre.isoSpec.symm ≪≫ e).hom
  have hring : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})) ≫ φ.hom = j.app U.1 :=
    Spec.map_injective (by rw [Spec.map_comp, hφ]; exact hspec)
  rw [j.ker_apply U, ← hring]; ext x
  simp only [RingHom.mem_ker, CommRingCat.hom_comp, RingHom.comp_apply]
  change φ.commRingCatIsoToRingEquiv (Ideal.Quotient.mk (Ideal.span {f}) x) = 0 ↔ _
  rw [map_eq_zero_iff _ φ.commRingCatIsoToRingEquiv.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma mem_primeIdealOf_of_chart_iso {Y W : Scheme.{0}} (j : W ⟶ Y) (V : Y.Opens)
    (hVaff : IsAffineOpen V) (f : Γ(Y, V))
    (e : (j ⁻¹ᵁ V : Scheme.{0}) ≅ Spec (.of (Γ(Y, V) ⧸ Ideal.span {f})))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) =
      (j ∣_ V) ≫ hVaff.isoSpec.hom) {z : Y} (hz : z ∈ V) (x : W) (hx : j x = z) :
    f ∈ (hVaff.primeIdealOf ⟨z, hz⟩).asIdeal := by
  let xV : (j ⁻¹ᵁ V : Scheme.{0}) := ⟨x, by change j x ∈ V; rw [hx]; exact hz⟩
  have hspec : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) (e.hom xV) =
      hVaff.primeIdealOf ⟨z, hz⟩ := by
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply]; congr 1; apply Subtype.ext
    change V.ι ((j ∣_ V) xV) = z; rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; exact hx
  rw [← hspec]; change Ideal.Quotient.mk (Ideal.span {f}) f ∈ (e.hom xV).asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]; exact Ideal.zero_mem _

private lemma ringEquiv_mem_maximalIdeal {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {a : A}
    (ha : a ∈ IsLocalRing.maximalIdeal A) : e a ∈ IsLocalRing.maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu; apply ha; have h1 := hu.map e.symm.toRingHom
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply] at h1; exact h1

/-- **Global Extension-Field Quadric Bertini**: for any smooth projective scheme `Y ↪ ℙ^N_K` of
relative dimension `d ≥ 1` over an arbitrary field `K`, there exists a single nonzero polynomial
`G ∈ K[T_{a,b}]` such that for EVERY algebraically closed field extension `Ω' / K` and EVERY
`t : Fin (N + 1) × Fin (N + 1) → Ω'` with `aeval t G ≠ 0`, the quadric `Q = ∑ t_{a,b} X_a X_b`
cuts out a smooth hypersurface section `W_{Ω'} = Y_{Ω'} ∩ V₊(Q)` of relative dimension `d - 1`
whose local defining equation on every standard chart `U_l = i_{Ω'} ⁻¹ᵁ D₊(X_l)` is a
nonzerodivisor in `Γ(Y_{Ω'}, U_l)`. -/
theorem exists_nonzero_poly_quadric_bertini_baseChange {K : Type} [Field K] {N d : ℕ} (hd : 1 ≤ d)
    {Y : Scheme.{0}} [Y.Over (Spec (.of K))] [SmoothOfRelativeDimension d (Y ↘ Spec (.of K))]
    (i_Y : Y ⟶ projSpace K N) [IsClosedImmersion i_Y] [i_Y.IsOver (Spec (.of K))] :
    ∃ G : MvPolynomial (Fin (N + 1) × Fin (N + 1)) K, G ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω']
        (t : Fin (N + 1) × Fin (N + 1) → Ω'), MvPolynomial.aeval t G ≠ 0 →
        let Q : MvPolynomial (Fin (N + 1)) Ω' := ∑ r, C (t r) * (X r.1 * X r.2)
        have hQ : Q.IsHomogeneous 2 :=
          MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun r _ ↦
            (isHomogeneous_C _ (t r)).mul ((isHomogeneous_X Ω' r.1).mul (isHomogeneous_X Ω' r.2))
        let g_Ω : Spec (.of Ω') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω'))
        let Y_Ω := pullback (Y ↘ Spec (.of K)) g_Ω
        let i_Ω : Y_Ω ⟶ projSpace Ω' N :=
          pullback.map (Y ↘ Spec (.of K)) g_Ω (projSpace K N ↘ Spec (.of K)) g_Ω i_Y (𝟙 _) (𝟙 _)
            (by simp) (by simp) ≫ (projSpaceBaseChangeIso K Ω' N).inv
        SmoothOfRelativeDimension (d - 1)
          (projHypersurfaceSectionProj i_Ω Q hQ ≫ pullback.snd (Y ↘ Spec (.of K)) g_Ω) ∧
        ∀ l : Fin (N + 1),
          IsSMulRegular Γ(Y_Ω, i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l))
            (chartCoordRingHom i_Ω l (i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l)) le_rfl
              (TauCeti.dehomogenize l Q)) := by
  classical
  have hY_prop : IsProper (Y ↘ Spec (.of K)) := by
    have h1 : IsProper (i_Y ≫ (projSpace K N ↘ Spec (.of K))) :=
      MorphismProperty.comp_mem _ _ _ inferInstance (instIsProperProjSpace K N)
    rwa [comp_over i_Y (Spec (.of K))] at h1
  have hY_comp : CompactSpace Y := compactSpace_of_universallyClosed (Y ↘ Spec (.of K))
  have htop_sm : SmoothOfRelativeDimension d ((⊤ : Y.Opens).ι ≫ (Y ↘ Spec (.of K))) := by
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
      ((⊤ : Y.Opens).ι ≫ (Y ↘ Spec (.of K))))
  have hpt (y : Y) : ∃ (l : Fin (N + 1))
      (h : Γ(Y, i_Y ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (X l)))
      (G : MvPolynomial (Fin (N + 1) × Fin (N + 1)) K),
      y ∈ Y.basicOpen h ∧ G ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] (t : Fin (N + 1) × Fin (N + 1) → Ω'),
        MvPolynomial.aeval t G ≠ 0 →
        ∀ [Algebra K Γ(Y, Y.basicOpen h)],
          algebraMap K Γ(Y, Y.basicOpen h) =
            ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h))).hom →
          let f : Ω' ⊗[K] Γ(Y, Y.basicOpen h) :=
            ∑ r, t r ⊗ₜ[K] chartCoordRingHom i_Y l (Y.basicOpen h) (Y.basicOpen_le h)
              (TauCeti.dehomogenize l (X r.1 * X r.2))
          ∀ (Q : Ideal (Ω' ⊗[K] Γ(Y, Y.basicOpen h))) [Q.IsPrime], f ∈ Q →
            algebraMap (Ω' ⊗[K] Γ(Y, Y.basicOpen h)) (Localization.AtPrime Q) f ∉
              IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_projSpace_eq_top K N).symm ▸
      Opens.mem_top (i_Y y))
    obtain ⟨h, hyh, -, hsm⟩ := exists_standardSmooth_basicOpen_of_mem_open i_Y ⊤ d l
      (Opens.mem_top y) hl
    let _ : Algebra K Γ(Y, Y.basicOpen h) :=
      ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h))).hom.toAlgebra
    obtain ⟨G, hG_ne, hG⟩ := exists_poly_local_quadric_baseChange i_Y l h hsm rfl
    refine ⟨l, h, G, hyh, hG_ne, fun Ω' _ _ t ht _ halg ↦ ?_⟩
    have hEq : ‹Algebra K Γ(Y, Y.basicOpen h)› =
        ((Y.baseRingToStructurePresheaf K).app (op (Y.basicOpen h))).hom.toAlgebra :=
      Algebra.algebra_ext _ _ (RingHom.congr_fun halg)
    subst hEq; exact hG Ω' t ht
  choose ly hy Gy hy_mem hGy_ne hGy using hpt
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun y ↦ (Y.basicOpen (hy y) : Set Y))
    (fun y _ ↦ (Y.basicOpen (hy y)).isOpen.mem_nhds (hy_mem y))
  refine ⟨∏ y ∈ T, Gy y, Finset.prod_ne_zero_iff.mpr fun y _ ↦ hGy_ne y,
    fun Ω' _ _ _ t ht ↦ ?_⟩
  dsimp only
  let Q : MvPolynomial (Fin (N + 1)) Ω' := ∑ r, C (t r) * (X r.1 * X r.2)
  have hQ : Q.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun r _ ↦
    (isHomogeneous_C _ (t r)).mul ((isHomogeneous_X Ω' r.1).mul (isHomogeneous_X Ω' r.2))
  have hQmem : Q ∈ projSpaceGraded Ω' N 2 := (MvPolynomial.mem_homogeneousSubmodule 2 Q).mpr hQ
  let g_Ω : Spec (.of Ω') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω'))
  let Y_Ω := pullback (Y ↘ Spec (.of K)) g_Ω
  let _ : Y_Ω.Over (Spec (.of Ω')) := ⟨pullback.snd (Y ↘ Spec (.of K)) g_Ω⟩
  let i_Ω : Y_Ω ⟶ projSpace Ω' N :=
    pullback.map (Y ↘ Spec (.of K)) g_Ω (projSpace K N ↘ Spec (.of K)) g_Ω i_Y (𝟙 _) (𝟙 _)
      (by simp) (by simp) ≫ (projSpaceBaseChangeIso K Ω' N).inv
  have _ : IsAffineHom g_Ω := isAffineHom_of_isAffine g_Ω
  have _ : IsAffineHom (pullback.fst (Y ↘ Spec (.of K)) g_Ω) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have hi_Ω_over : i_Ω.IsOver (Spec (.of Ω')) := ⟨by
    change i_Ω ≫ (projSpace Ω' N ↘ Spec (.of Ω')) = pullback.snd (Y ↘ Spec (.of K)) g_Ω
    dsimp only [i_Ω]; rw [Category.assoc, projSpaceBaseChangeIso_inv_over, pullback.lift_snd,
      Category.comp_id]⟩
  have hpb_i : IsPullback (pullback.map (Y ↘ Spec (.of K)) g_Ω (projSpace K N ↘ Spec (.of K)) g_Ω
      i_Y (𝟙 _) (𝟙 _) (by simp) (by simp)) (pullback.fst (Y ↘ Spec (.of K)) g_Ω)
      (pullback.fst (projSpace K N ↘ Spec (.of K)) g_Ω) i_Y := by
    have houter : IsPullback (pullback.fst (Y ↘ Spec (.of K)) g_Ω)
        (pullback.snd (Y ↘ Spec (.of K)) g_Ω) (i_Y ≫ (projSpace K N ↘ Spec (.of K))) g_Ω := by
      rw [comp_over i_Y (Spec (.of K))]; exact IsPullback.of_hasPullback ..
    have houter' : IsPullback
        (pullback.map (Y ↘ Spec (.of K)) g_Ω (projSpace K N ↘ Spec (.of K)) g_Ω i_Y (𝟙 _) (𝟙 _)
          (by simp) (by simp) ≫ pullback.snd (projSpace K N ↘ Spec (.of K)) g_Ω)
        (pullback.fst (Y ↘ Spec (.of K)) g_Ω) g_Ω (i_Y ≫ (projSpace K N ↘ Spec (.of K))) := by
      rw [pullback.lift_snd, Category.comp_id]; exact houter.flip
    exact IsPullback.of_right houter' (by simp) (IsPullback.of_hasPullback ..).flip
  have _ : IsClosedImmersion i_Ω := by
    have _ : IsClosedImmersion (pullback.map (Y ↘ Spec (.of K)) g_Ω
        (projSpace K N ↘ Spec (.of K)) g_Ω i_Y (𝟙 _) (𝟙 _) (by simp) (by simp)) :=
      MorphismProperty.of_isPullback hpb_i.flip inferInstance
    exact inferInstance
  have _ : SmoothOfRelativeDimension d (Y_Ω ↘ Spec (.of Ω')) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (Y ↘ Spec (.of K)) g_Ω) inferInstance
  have _ : Smooth (Y_Ω ↘ Spec (.of Ω')) := SmoothOfRelativeDimension.smooth d _
  have _ : LocallyOfFiniteType (Y_Ω ↘ Spec (.of Ω')) := inferInstance
  have hV_aff (y₀ : Y) : IsAffineOpen (Y.basicOpen (hy y₀)) :=
    ((Proj.isAffineOpen_basicOpen (projSpaceGraded K N) (X (ly y₀))
      (X_mem_projSpaceGraded K N (ly y₀)) one_pos).preimage i_Y).basicOpen (hy y₀)
  have hVΩ_aff (y₀ : Y) : IsAffineOpen (pullback.fst (Y ↘ Spec (.of K)) g_Ω ⁻¹ᵁ
      Y.basicOpen (hy y₀)) := (hV_aff y₀).preimage (pullback.fst (Y ↘ Spec (.of K)) g_Ω)
  have hVΩ_le (y₀ : Y) : pullback.fst (Y ↘ Spec (.of K)) g_Ω ⁻¹ᵁ Y.basicOpen (hy y₀) ≤
      i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X (ly y₀)) := by
    intro z hz; change i_Ω z ∈ Proj.basicOpen (projSpaceGraded Ω' N) (X (ly y₀))
    rw [← projSpaceBaseChangeIso_preimage_basicOpen K Ω' N (ly y₀), Scheme.Hom.mem_preimage]
    change (i_Ω ≫ (projSpaceBaseChangeIso K Ω' N).hom ≫
      pullback.fst (projSpace K N ↘ Spec (.of K)) g_Ω) z ∈ _
    rw [pullback_baseChange_projSpace_fst (S := Ω') i_Y]
    exact Y.basicOpen_le (hy y₀) hz
  have hchart_not_sq : ∀ (y₀ : Y) (_ : y₀ ∈ T),
      let l := ly y₀; let V_Ω := pullback.fst (Y ↘ Spec (.of K)) g_Ω ⁻¹ᵁ Y.basicOpen (hy y₀)
      let _ : Algebra Ω' Γ(Y_Ω, V_Ω) :=
        ((Y_Ω.baseRingToStructurePresheaf Ω').app (op V_Ω)).hom.toAlgebra
      let f_Ω := chartCoordAlgHom i_Ω l V_Ω (hVΩ_le y₀) (TauCeti.dehomogenize l Q)
      ∀ (P : Ideal Γ(Y_Ω, V_Ω)) [P.IsPrime], f_Ω ∈ P →
        algebraMap Γ(Y_Ω, V_Ω) (Localization.AtPrime P) f_Ω ∉
          IsLocalRing.maximalIdeal (Localization.AtPrime P) ^ 2 := by
    intro y₀ hy₀T l V_Ω _ f_Ω P _ hfP
    let V := Y.basicOpen (hy y₀)
    have ht_y₀ : MvPolynomial.aeval t (Gy y₀) ≠ 0 := fun h0 ↦ ht <| by
      rw [map_prod]; exact Finset.prod_eq_zero hy₀T h0
    let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (op V)).hom.toAlgebra
    obtain ⟨e, he⟩ := openPullback_tensorAlgEquiv (R := K) (S := Ω') V (hV_aff y₀)
    have hf_img : e (∑ r, t r ⊗ₜ[K] chartCoordRingHom i_Y l V (Y.basicOpen_le (hy y₀))
        (TauCeti.dehomogenize l (X r.1 * X r.2))) = f_Ω := by
      have hdehom : TauCeti.dehomogenize l Q =
          ∑ r, C (t r) * MvPolynomial.map (algebraMap K Ω')
            (TauCeti.dehomogenize l (X r.1 * X r.2)) := by
        dsimp only [Q]; rw [map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
        congr 1; simp only [map_mul, TauCeti.dehomogenize_X]
        congr 1
        · by_cases h1 : r.1 = l
          · rw [h1]; simp
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h1; rw [← hk]; simp
        · by_cases h2 : r.2 = l
          · rw [h2]; simp
          · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2; rw [← hk]; simp
      dsimp only [f_Ω]; rw [hdehom, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [he, map_mul (chartCoordAlgHom i_Ω l V_Ω (hVΩ_le y₀)), ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes]
      congr 1
      rw [← chartCoordRingHom_eq_chartCoordAlgHom i_Ω l V_Ω (hVΩ_aff y₀) (hVΩ_le y₀)]
      exact (chartCoordRingHom_baseChange (S := Ω') i_Y l V (hV_aff y₀) (Y.basicOpen_le (hy y₀))
        (TauCeti.dehomogenize l (X r.1 * X r.2))).symm
    let Q_pre : Ideal (Ω' ⊗[K] Γ(Y, V)) := P.comap e.toRingHom
    have _ : Q_pre.IsPrime := Ideal.IsPrime.comap _
    have hf_pre : (∑ r, t r ⊗ₜ[K] chartCoordRingHom i_Y l V (Y.basicOpen_le (hy y₀))
        (TauCeti.dehomogenize l (X r.1 * X r.2))) ∈ Q_pre := by
      change e _ ∈ P; rw [hf_img]; exact hfP
    have hnot := hGy y₀ Ω' t ht_y₀ rfl Q_pre hf_pre
    intro hsq; apply hnot
    let eLoc : Localization.AtPrime Q_pre ≃+* Localization.AtPrime P :=
      IsLocalization.ringEquivOfRingEquiv (M := Q_pre.primeCompl) (T := P.primeCompl)
        (Localization.AtPrime Q_pre) (Localization.AtPrime P) e.toRingEquiv (by
          ext x; constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hx; exact ⟨e.symm x, by change e (e.symm x) ∉ P; simpa using hx,
              e.apply_symm_apply x⟩)
    have heLoc_f : eLoc (algebraMap _ (Localization.AtPrime Q_pre)
        (∑ r, t r ⊗ₜ[K] chartCoordRingHom i_Y l V (Y.basicOpen_le (hy y₀))
          (TauCeti.dehomogenize l (X r.1 * X r.2)))) =
        algebraMap Γ(Y_Ω, V_Ω) (Localization.AtPrime P) f_Ω := by
      rw [IsLocalization.ringEquivOfRingEquiv_eq]; exact congrArg (algebraMap _ _) hf_img
    have hmem_sq : eLoc (algebraMap _ (Localization.AtPrime Q_pre)
        (∑ r, t r ⊗ₜ[K] chartCoordRingHom i_Y l V (Y.basicOpen_le (hy y₀))
          (TauCeti.dehomogenize l (X r.1 * X r.2)))) ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime Q_pre) ^ 2).map eLoc.toRingHom := by
      have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime Q_pre)).map eLoc.toRingHom =
          IsLocalRing.maximalIdeal (Localization.AtPrime P) := Ideal.ext fun z ↦
        ⟨fun hz ↦ by
            obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective eLoc.toRingHom
              eLoc.surjective).mp hz
            exact ringEquiv_mem_maximalIdeal eLoc hw,
          fun hz ↦ eLoc.apply_symm_apply z ▸
            Ideal.mem_map_of_mem _ (ringEquiv_mem_maximalIdeal eLoc.symm hz)⟩
      rw [heLoc_f, Ideal.map_pow, hmax]; exact hsq
    obtain ⟨w, hw, hw_eq⟩ := (Ideal.mem_map_iff_of_surjective eLoc.toRingHom eLoc.surjective).mp
      hmem_sq
    exact (eLoc.injective hw_eq) ▸ hw
  have hcov_Ω (z : Y_Ω) :
      ∃ y₀ ∈ T, pullback.fst (Y ↘ Spec (.of K)) g_Ω z ∈ Y.basicOpen (hy y₀) := by
    obtain ⟨y₀, hy₀T, hz⟩ := Set.mem_iUnion₂.mp
      (hT (Set.mem_univ (pullback.fst (Y ↘ Spec (.of K)) g_Ω z)))
    exact ⟨y₀, hy₀T, hz⟩
  refine ⟨?_, ?_⟩
  · let W_Ω := hypersurfaceSlice i_Ω Q hQmem; let j_Ω := sliceProj i_Ω Q hQmem
    let _ : W_Ω.Over (Spec (.of Ω')) := ⟨j_Ω ≫ (Y_Ω ↘ Spec (.of Ω'))⟩
    have _ : LocallyOfFiniteType (W_Ω ↘ Spec (.of Ω')) :=
      inferInstanceAs (LocallyOfFiniteType (j_Ω ≫ (Y_Ω ↘ Spec (.of Ω'))))
    have hpt_sm_dim (x : W_Ω) : x ∈ (W_Ω ↘ Spec (.of Ω')).smoothLocus ∧
        ringKrullDim (W_Ω.presheaf.stalk x) + 1 = ringKrullDim (Y_Ω.presheaf.stalk (j_Ω x)) := by
      obtain ⟨y₀, hy₀T, hz⟩ := hcov_Ω (j_Ω x)
      let l := ly y₀; let V_Ω := pullback.fst (Y ↘ Spec (.of K)) g_Ω ⁻¹ᵁ Y.basicOpen (hy y₀)
      have hy_sm : j_Ω x ∈ (Y_Ω ↘ Spec (.of Ω')).smoothLocus := by
        rw [Scheme.Hom.smoothLocus_eq_top (Y_Ω ↘ Spec (.of Ω'))]; trivial
      let _ : Algebra Ω' Γ(Y_Ω, V_Ω) :=
        ((Y_Ω.baseRingToStructurePresheaf Ω').app (op V_Ω)).hom.toAlgebra
      obtain ⟨e_sl, he_sl⟩ := hypersurfaceSlice_chart_iso i_Ω Q hQmem l V_Ω (hVΩ_aff y₀) (hVΩ_le y₀)
      exact slice_regular_and_dim_drop_at_point i_Ω hQmem l V_Ω (hVΩ_aff y₀) (hVΩ_le y₀) x hz hy_sm
        (hchart_not_sq y₀ hy₀T ((hVΩ_aff y₀).primeIdealOf ⟨j_Ω x, hz⟩).asIdeal
          (mem_primeIdealOf_of_chart_iso j_Ω V_Ω (hVΩ_aff y₀) _ e_sl he_sl hz x rfl))
    have hsm_W : SmoothOfRelativeDimension (d - 1) ((⊤ : W_Ω.Opens).ι ≫ (W_Ω ↘ Spec (.of Ω'))) :=
      smoothOfRelativeDimension_of_open_subset_smoothLocus ⊤ (fun x _ ↦ (hpt_sm_dim x).1) (d - 1)
        fun x _ hx_cl ↦ by
          have hjx_cl : IsClosed ({j_Ω x} : Set Y_Ω) := by
            simpa [Set.image_singleton] using j_Ω.isClosedEmbedding.isClosedMap {x} hx_cl
          have hdimY : ringKrullDim (Y_Ω.presheaf.stalk (j_Ω x)) = (d : WithBot ℕ∞) :=
            ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
              (Y_Ω ↘ Spec (.of Ω')) d).mp inferInstance).2 (j_Ω x) hjx_cl
          have hdrop := (hpt_sm_dim x).2; rw [hdimY] at hdrop
          cases hst : ringKrullDim (W_Ω.presheaf.stalk x) with
          | bot => simp [hst] at hdrop
          | coe a =>
            rw [hst] at hdrop
            cases a with
            | top =>
              have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = (d : WithBot ℕ∞) := hdrop
              rw [show (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) from rfl,
                ← WithBot.coe_add] at htop
              exact absurd (WithBot.coe_injective htop) (by simp)
            | coe m =>
              have hm : m + 1 = d := by exact_mod_cast hdrop
              have hmd : m = d - 1 := by omega
              rw [hmd]; rfl
    have _ : IsIso (⊤ : W_Ω.Opens).ι := inferInstanceAs (IsIso (Scheme.topIso W_Ω).hom)
    have hsm_W' : SmoothOfRelativeDimension (d - 1) (j_Ω ≫ (Y_Ω ↘ Spec (.of Ω'))) := by
      have hfac : j_Ω ≫ (Y_Ω ↘ Spec (.of Ω')) =
          (asIso (⊤ : W_Ω.Opens).ι).inv ≫ ((⊤ : W_Ω.Opens).ι ≫ (W_Ω ↘ Spec (.of Ω'))) := by
        change W_Ω ↘ Spec (.of Ω') = _; simp
      rw [hfac]; simpa [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + (d - 1))
        ((asIso (⊤ : W_Ω.Opens).ι).inv ≫ ((⊤ : W_Ω.Opens).ι ≫ (W_Ω ↘ Spec (.of Ω')))))
    let Ucov : Fin (N + 1) → Y_Ω.affineOpens := fun l ↦
      ⟨i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l),
        (Proj.isAffineOpen_basicOpen (projSpaceGraded Ω' N) (X l)
          (X_mem_projSpaceGraded Ω' N l) one_pos).preimage i_Ω⟩
    have hcov_top : ⨆ l : Fin (N + 1), (Ucov l).1 = ⊤ := top_unique fun z _ ↦ by
      obtain ⟨l, hl⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_projSpace_eq_top Ω' N).symm ▸
        Opens.mem_top (i_Ω z))
      exact Opens.mem_iSup.mpr ⟨l, hl⟩
    have hker_eq : j_Ω.ker = (projHypersurfaceSectionProj i_Ω Q hQ).ker :=
      Scheme.IdealSheafData.ext_of_iSup_eq_top Ucov hcov_top fun l ↦ by
        let _ : Algebra Ω' Γ(Y_Ω, (Ucov l).1) :=
          ((Y_Ω.baseRingToStructurePresheaf Ω').app (op (Ucov l).1)).hom.toAlgebra
        obtain ⟨e₁, he₁⟩ := hypersurfaceSlice_chart_iso i_Ω Q hQmem l (Ucov l).1 (Ucov l).2 le_rfl
        obtain ⟨e₂, he₂⟩ := hypersurfaceSection_chart_iso i_Ω Q hQ l (Ucov l).1 (Ucov l).2 le_rfl
        rw [ker_eq_of_chart_iso j_Ω (Ucov l) _ e₁ he₁,
          ker_eq_of_chart_iso (projHypersurfaceSectionProj i_Ω Q hQ) (Ucov l) _ e₂ he₂,
          chartCoordRingHom_eq_chartCoordAlgHom i_Ω l (Ucov l).1 (Ucov l).2 le_rfl]
    have _ : IsIso (IsClosedImmersion.lift j_Ω (projHypersurfaceSectionProj i_Ω Q hQ)
        hker_eq.le) := IsClosedImmersion.isIso_lift j_Ω _ hker_eq
    have hfac2 : projHypersurfaceSectionProj i_Ω Q hQ ≫ pullback.snd (Y ↘ Spec (.of K)) g_Ω =
        IsClosedImmersion.lift j_Ω (projHypersurfaceSectionProj i_Ω Q hQ) hker_eq.le ≫
          (j_Ω ≫ (Y_Ω ↘ Spec (.of Ω'))) := by rw [← Category.assoc, IsClosedImmersion.lift_fac]; rfl
    rw [hfac2]; simpa [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + (d - 1))
      (IsClosedImmersion.lift j_Ω (projHypersurfaceSectionProj i_Ω Q hQ) hker_eq.le ≫
        (j_Ω ≫ (Y_Ω ↘ Spec (.of Ω')))))
  · intro l; let U_l : Y_Ω.Opens := i_Ω ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Ω' N) (X l)
    have hUl_aff : IsAffineOpen U_l := (Proj.isAffineOpen_basicOpen (projSpaceGraded Ω' N) (X l)
      (X_mem_projSpaceGraded Ω' N l) one_pos).preimage i_Ω
    let _ : Algebra Ω' Γ(Y_Ω, U_l) :=
      ((Y_Ω.baseRingToStructurePresheaf Ω').app (op U_l)).hom.toAlgebra
    have hUl_spec : hUl_aff.fromSpec ≫ (Y_Ω ↘ Spec (.of Ω')) =
        Spec.map (CommRingCat.ofHom (algebraMap Ω' Γ(Y_Ω, U_l))) :=
      (IsAffineOpen.fromSpec_comp_eq_SpecMap (Y_Ω ↘ Spec (.of Ω')) hUl_aff).trans <|
        congrArg Spec.map (Scheme.baseRingToStructurePresheaf_app_eq_appLE Ω' Y_Ω U_l).symm
    have hUl_lft : LocallyOfFiniteType (hUl_aff.fromSpec ≫ (Y_Ω ↘ Spec (.of Ω'))) := inferInstance
    have _ : Algebra.FiniteType Ω' Γ(Y_Ω, U_l) := RingHom.finiteType_algebraMap.mp <| by
      rwa [hUl_spec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hUl_lft
    have _ : IsNoetherianRing Γ(Y_Ω, U_l) := Algebra.FiniteType.isNoetherianRing Ω' Γ(Y_Ω, U_l)
    have _ : IsReduced Y_Ω := (Y_Ω ↘ Spec (.of Ω')).isReduced_of_smooth
    have _ : IsReduced Γ(Y_Ω, U_l) := inferInstance
    refine isSMulRegular_of_notMem_minimalPrimes fun p hp hfp ↦ ?_; have _ : p.IsPrime := hp.1.1
    let pt_p : PrimeSpectrum Γ(Y_Ω, U_l) := ⟨p, hp.1.1⟩; let z : Y_Ω := hUl_aff.fromSpec pt_p
    obtain ⟨y₀, hy₀T, hz_V⟩ := hcov_Ω z
    let l₀ := ly y₀; let V_Ω := pullback.fst (Y ↘ Spec (.of K)) g_Ω ⁻¹ᵁ Y.basicOpen (hy y₀)
    let _ : Algebra Ω' Γ(Y_Ω, V_Ω) :=
      ((Y_Ω.baseRingToStructurePresheaf Ω').app (op V_Ω)).hom.toAlgebra
    have hz_range : z ∈ Set.range (projHypersurfaceSectionProj i_Ω Q hQ) := by
      obtain ⟨e_sl, he_sl⟩ := hypersurfaceSection_chart_iso i_Ω Q hQ l U_l hUl_aff le_rfl
      have hf_le : Ideal.span {chartCoordRingHom i_Ω l U_l le_rfl (TauCeti.dehomogenize l Q)} ≤ p :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfp)
      let pt_q : Spec (.of (Γ(Y_Ω, U_l) ⧸
          Ideal.span {chartCoordRingHom i_Ω l U_l le_rfl (TauCeti.dehomogenize l Q)})) :=
        ⟨p.map (Ideal.Quotient.mk _), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hf_le)⟩
      refine ⟨(projHypersurfaceSectionProj i_Ω Q hQ ⁻¹ᵁ U_l).ι (e_sl.inv pt_q), ?_⟩
      have hx : projHypersurfaceSectionProj i_Ω Q hQ
          ((projHypersurfaceSectionProj i_Ω Q hQ ⁻¹ᵁ U_l).ι (e_sl.inv pt_q)) =
          U_l.ι ((projHypersurfaceSectionProj i_Ω Q hQ ∣_ U_l) (e_sl.inv pt_q)) := by
        change ((projHypersurfaceSectionProj i_Ω Q hQ ⁻¹ᵁ U_l).ι ≫
          projHypersurfaceSectionProj i_Ω Q hQ) (e_sl.inv pt_q) = _; rw [← morphismRestrict_ι]; rfl
      rw [hx, ← hUl_aff.isoSpec_hom_fromSpec, Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply _ hUl_aff.isoSpec.hom, ← he_sl,
        ← Scheme.Hom.comp_apply e_sl.inv, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      congr 1; apply PrimeSpectrum.ext
      change (p.map (Ideal.Quotient.mk _)).comap (Ideal.Quotient.mk _) = p
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hf_le]
    obtain ⟨x, hx⟩ := hz_range
    obtain ⟨e_sl, he_sl⟩ := hypersurfaceSection_chart_iso i_Ω Q hQ l₀ V_Ω (hVΩ_aff y₀) (hVΩ_le y₀)
    have hfV_mem : chartCoordAlgHom i_Ω l₀ V_Ω (hVΩ_le y₀) (TauCeti.dehomogenize l₀ Q) ∈
        ((hVΩ_aff y₀).primeIdealOf ⟨z, hz_V⟩).asIdeal := by
      rw [← chartCoordRingHom_eq_chartCoordAlgHom i_Ω l₀ V_Ω (hVΩ_aff y₀) (hVΩ_le y₀)]
      exact mem_primeIdealOf_of_chart_iso (projHypersurfaceSectionProj i_Ω Q hQ) V_Ω (hVΩ_aff y₀)
        _ e_sl he_sl hz_V x hx
    have hnot_sq := hchart_not_sq y₀ hy₀T ((hVΩ_aff y₀).primeIdealOf ⟨z, hz_V⟩).asIdeal hfV_mem
    have hreg_z : IsRegularLocalRing (Y_Ω.presheaf.stalk z) :=
      isRegularLocalRing_stalk_of_smooth (Y_Ω ↘ Spec (.of Ω')) z
    have _ : IsIso (hUl_aff.fromSpec.stalkMap pt_p) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := hUl_aff.fromSpec)).mp inferInstance).2 pt_p
    let eStalkU : Y_Ω.presheaf.stalk z ≅ CommRingCat.of (Localization.AtPrime p) :=
      asIso (hUl_aff.fromSpec.stalkMap pt_p) ≪≫ Spec.stalkIso Γ(Y_Ω, U_l) pt_p
    let pt_V : PrimeSpectrum Γ(Y_Ω, V_Ω) := (hVΩ_aff y₀).primeIdealOf ⟨z, hz_V⟩
    have hV_q : (hVΩ_aff y₀).fromSpec pt_V = z := by
      change ((hVΩ_aff y₀).isoSpec.hom ≫ (hVΩ_aff y₀).fromSpec) ⟨z, hz_V⟩ = V_Ω.ι ⟨z, hz_V⟩
      rw [(hVΩ_aff y₀).isoSpec_hom_fromSpec]
    have _ : IsIso ((hVΩ_aff y₀).fromSpec.stalkMap pt_V) :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := (hVΩ_aff y₀).fromSpec)).mp inferInstance).2 pt_V
    let eStalkV : Y_Ω.presheaf.stalk z ≅ CommRingCat.of (Localization.AtPrime pt_V.asIdeal) :=
      eqToIso (congrArg Y_Ω.presheaf.stalk hV_q.symm) ≪≫
        asIso ((hVΩ_aff y₀).fromSpec.stalkMap pt_V) ≪≫ Spec.stalkIso Γ(Y_Ω, V_Ω) pt_V
    let eUV := (eStalkU.symm ≪≫ eStalkV).commRingCatIsoToRingEquiv
    have _ : IsRegularLocalRing (Localization.AtPrime p) :=
      IsRegularLocalRing.of_ringEquiv eStalkU.commRingCatIsoToRingEquiv
    have _ : IsDomain (Localization.AtPrime p) := TauCeti.IsRegularLocalRing.isDomain
    have hbot_p : IsLocalRing.maximalIdeal (Localization.AtPrime p) = ⊥ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p), eq_bot_iff,
        Ideal.map_le_iff_le_comap]
      exact hp.2 ⟨Ideal.IsPrime.comap _, bot_le⟩ fun a ha ↦ by
        obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ _).mp (Ideal.mem_bot.mp ha)
        exact (‹p.IsPrime›.mem_or_mem (hs.symm ▸ p.zero_mem)).resolve_left s.2
    have hbot_V : IsLocalRing.maximalIdeal (Localization.AtPrime pt_V.asIdeal) = ⊥ := by
      ext x; rw [Ideal.mem_bot]
      refine ⟨fun hx ↦ eUV.symm.injective ?_, fun hx ↦ hx ▸ Ideal.zero_mem _⟩
      rw [map_zero, ← Ideal.mem_bot, ← hbot_p]; exact ringEquiv_mem_maximalIdeal eUV.symm hx
    have hfV_zero : algebraMap Γ(Y_Ω, V_Ω) (Localization.AtPrime pt_V.asIdeal)
        (chartCoordAlgHom i_Ω l₀ V_Ω (hVΩ_le y₀) (TauCeti.dehomogenize l₀ Q)) = 0 := by
      rw [← Ideal.mem_bot, ← hbot_V, IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime pt_V.asIdeal) pt_V.asIdeal]; exact hfV_mem
    exact hnot_sq (hfV_zero.symm ▸ Ideal.zero_mem _)
end ExtensionFieldBertini
end PaperLib.AlgebraicGeometry.Cohomology.Etale
