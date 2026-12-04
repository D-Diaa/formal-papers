/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BertiniHypersurfaceBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerBaseLift
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerSpreadSmooth
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRelCohom

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Smooth.Fiber
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.Flat.Fiber.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.Smooth.Fiber.Basic

/-!
# Bertini Hyperplane Lifting and Smooth Hypersurface Pairs over Finite Residue Extensions

Scheme-level Bertini hyperplane-section existence (`exists_smooth_hyperplane_section`) discharging
input (i) for Katz–Bertini Lefschetz pencils under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Main theorem `exists_smooth_hyperplane_section`**: given a smooth projective scheme
   `Y : Over (Spec R)` of relative dimension `d ≥ 1` over a Noetherian ring `R ⊂ A ⊂ Ω` with
   Frobenius `IsFrob A q s⁻¹` (`q ≥ 2`), produces `r ≥ 1`, a Teichmüller-localized ring
   `R' = R[ζ][1/g] ⊂ A` (`A(g) = 1`), `IsFrob A (q ^ r) s'⁻¹`, a bundled
   `P : SmoothHypersurfacePair R'` (`P.ambient = baseChangeOver f Y`, `P.closedDim = d - 1`) with
   `IsSmoothHypersurfacePair P`, `HasProjEmbedding`, `IsCharted` over both `R'` and `Ω`,
   `IsAffine P.openCompl.left`, and the equivariant `ellAdicCohom` base-change isomorphism
   intertwining `F_Y ^ r` and `F_{Y'}`.
2. **Ground realizations and drop-one sharpness**: `0`-binder witnesses on `ℙ²_ℤ`
   (`projPlaneIntHyperplanePair`, `projPlaneInt_hyperplanePair_realization`,
   `dyadicProjPlane_smoothHyperplaneSection_realization`) and formal sharpness when dropping
   `1 ≤ d`, `2 ≤ q`, or Bertini smoothness (`Q = X₀ X₁` on `ℙ²_ℚ`).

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Opposite TopologicalSpace
open PaperLib TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TensorProduct BigOperators NumberField
attribute [local instance] MvPolynomial.gradedAlgebra
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Main Scheme-Level Bertini Hyperplane Lifting Theorem -/
section MainBertiniLift
private lemma isSMulRegular_of_baseChange_field {k L M : Type*} [Field k] [Field L] [CommRing M]
    [Algebra k L] [Algebra k M] {m : M}
    (hreg : IsSMulRegular (L ⊗[k] M) ((1 : L) ⊗ₜ[k] m)) : IsSMulRegular M m := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k L).injective)
  have hπ1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ (1 : k)
  let ρ : L ⊗[k] M →ₗ[k] M := (TensorProduct.lid k M).toLinearMap.comp (LinearMap.rTensor M π)
  have hρ (a : M) : ρ ((1 : L) ⊗ₜ[k] a) = a := by simp [ρ, hπ1]
  intro a b hab
  have heq : (1 : L) ⊗ₜ[k] a = (1 : L) ⊗ₜ[k] b := hreg <| by
    simp only [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg ((1 : L) ⊗ₜ[k] ·) hab
  have := congrArg ρ heq; rwa [hρ a, hρ b] at this
private def baseChange_pullback_comp_iso {R S T : CommRingCat.{0}} (f : R ⟶ S) (g : S ⟶ T)
    (Y : Over (Spec R)) :
    pullback (pullback.snd Y.hom (Spec.map f)) (Spec.map g) ≅
      pullback Y.hom (Spec.map (f ≫ g)) := by
  have hpb : IsPullback (pullback.fst (pullback.snd Y.hom (Spec.map f)) (Spec.map g) ≫
        pullback.fst Y.hom (Spec.map f))
      (pullback.snd (pullback.snd Y.hom (Spec.map f)) (Spec.map g))
      Y.hom (Spec.map (f ≫ g)) := by
    rw [Spec.map_comp]
    exact (IsPullback.of_hasPullback (pullback.snd Y.hom (Spec.map f)) (Spec.map g)).paste_horiz
      (IsPullback.of_hasPullback Y.hom (Spec.map f))
  exact hpb.isoPullback
private lemma smoothOfRelativeDimension_of_iso_over {X Y S : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S}
    (e : X ≅ Y) (he : e.hom ≫ g = f) (d : ℕ) [SmoothOfRelativeDimension d g] :
    SmoothOfRelativeDimension d f := by
  rw [← he]
  simpa [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d) (e.hom ≫ g))
private lemma isClosedImmersion_baseChange_projSpace {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {N : ℕ} {Y : Scheme.{0}} {pY : Y ⟶ Spec (.of R)}
    (i_Y : Y ⟶ projSpace R N) [IsClosedImmersion i_Y]
    (hi_over : i_Y ≫ (projSpace R N ↘ Spec (.of R)) = pY) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
    IsClosedImmersion (pullback.map pY g (projSpace R N ↘ Spec (.of R)) g i_Y (𝟙 _) (𝟙 _)
      (by simp [hi_over]) (by simp) ≫ (projSpaceBaseChangeIso R S N).inv) := by
  intro g
  have hpb : IsPullback (pullback.map pY g (projSpace R N ↘ Spec (.of R)) g i_Y (𝟙 _) (𝟙 _)
      (by simp [hi_over]) (by simp))
      (pullback.fst pY g) (pullback.fst (projSpace R N ↘ Spec (.of R)) g) i_Y := by
    have houter : IsPullback (pullback.fst pY g) (pullback.snd pY g)
        (i_Y ≫ (projSpace R N ↘ Spec (.of R))) g := by
      rw [hi_over]; exact IsPullback.of_hasPullback ..
    have houter' : IsPullback (pullback.map pY g (projSpace R N ↘ Spec (.of R)) g i_Y (𝟙 _) (𝟙 _)
        (by simp [hi_over]) (by simp) ≫ pullback.snd (projSpace R N ↘ Spec (.of R)) g)
        (pullback.fst pY g) g (i_Y ≫ (projSpace R N ↘ Spec (.of R))) := by
      rw [pullback.lift_snd, Category.comp_id]; exact houter.flip
    exact IsPullback.of_right houter' (by simp) (IsPullback.of_hasPullback ..).flip
  have _ : IsClosedImmersion (pullback.map pY g (projSpace R N ↘ Spec (.of R)) g i_Y (𝟙 _) (𝟙 _)
      (by simp [hi_over]) (by simp)) := MorphismProperty.of_isPullback hpb.flip inferInstance
  exact inferInstance
private lemma projSpace_baseChange_comp_iso {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] {N : ℕ}
    (Y : Over (Spec (.of R))) (i_Y : Y.left ⟶ projSpace R N)
    (hi_over : i_Y ≫ (projSpace R N ↘ Spec (.of R)) = Y.hom) :
    let g_S : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let g_ST : Spec (.of T) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S T))
    let g_T : Spec (.of T) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R T))
    let i_S : pullback Y.hom g_S ⟶ projSpace S N :=
      pullback.map Y.hom g_S (projSpace R N ↘ Spec (.of R)) g_S i_Y (𝟙 _) (𝟙 _)
        (by simp [hi_over]) (by simp) ≫ (projSpaceBaseChangeIso R S N).inv
    let hi_S : i_S ≫ (projSpace S N ↘ Spec (.of S)) = pullback.snd Y.hom g_S := by
      dsimp only [i_S]
      rw [Category.assoc, projSpaceBaseChangeIso_inv_over, pullback.lift_snd, Category.comp_id]
    let i_ST : pullback (pullback.snd Y.hom g_S) g_ST ⟶ projSpace T N :=
      pullback.map (pullback.snd Y.hom g_S) g_ST (projSpace S N ↘ Spec (.of S)) g_ST i_S
        (𝟙 _) (𝟙 _) (by simp [hi_S]) (by simp) ≫ (projSpaceBaseChangeIso S T N).inv
    let i_T : pullback Y.hom g_T ⟶ projSpace T N :=
      pullback.map Y.hom g_T (projSpace R N ↘ Spec (.of R)) g_T i_Y (𝟙 _) (𝟙 _)
        (by simp [hi_over]) (by simp) ≫ (projSpaceBaseChangeIso R T N).inv
    ∃ e : pullback (pullback.snd Y.hom g_S) g_ST ≅ pullback Y.hom g_T,
      e.hom ≫ pullback.snd Y.hom g_T = pullback.snd (pullback.snd Y.hom g_S) g_ST ∧
      e.hom ≫ i_T = i_ST := by
  intro g_S g_ST g_T i_S hi_S i_ST i_T
  let f_S : CommRingCat.of R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  let f_ST : CommRingCat.of S ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap S T)
  let f_T : CommRingCat.of R ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap R T)
  have hf_eq : f_S ≫ f_ST = f_T := CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R S T).symm
  let e : pullback (pullback.snd Y.hom g_S) g_ST ≅ pullback Y.hom g_T :=
    baseChange_pullback_comp_iso f_S f_ST Y ≪≫
      eqToIso (congrArg (fun h : CommRingCat.of R ⟶ CommRingCat.of T ↦
        pullback Y.hom (Spec.map h)) hf_eq)
  have he_snd : e.hom ≫ pullback.snd Y.hom g_T = pullback.snd (pullback.snd Y.hom g_S) g_ST := by
    have h1 : ∀ {h₁ h₂ : CommRingCat.of R ⟶ CommRingCat.of T} (eq : h₁ = h₂),
        (eqToIso (congrArg (fun h ↦ pullback Y.hom (Spec.map h)) eq)).hom ≫
          pullback.snd Y.hom (Spec.map h₂) = pullback.snd Y.hom (Spec.map h₁) := by
      rintro _ _ rfl; simp
    exact (Category.assoc _ _ _).trans <| by rw [h1 hf_eq]; exact IsPullback.isoPullback_hom_snd _
  have he_fst : e.hom ≫ pullback.fst Y.hom g_T =
      pullback.fst (pullback.snd Y.hom g_S) g_ST ≫ pullback.fst Y.hom g_S := by
    have h1 : ∀ {h₁ h₂ : CommRingCat.of R ⟶ CommRingCat.of T} (eq : h₁ = h₂),
        (eqToIso (congrArg (fun h ↦ pullback Y.hom (Spec.map h)) eq)).hom ≫
          pullback.fst Y.hom (Spec.map h₂) = pullback.fst Y.hom (Spec.map h₁) := by
      rintro _ _ rfl; simp
    exact (Category.assoc _ _ _).trans <| by rw [h1 hf_eq]; exact IsPullback.isoPullback_hom_fst _
  have hpb_T : IsPullback ((projSpaceBaseChangeIso R T N).hom ≫
      pullback.fst (projSpace R N ↘ Spec (.of R)) g_T)
      (projSpace T N ↘ Spec (.of T)) (projSpace R N ↘ Spec (.of R)) g_T :=
    (IsPullback.of_hasPullback _ _).of_iso (projSpaceBaseChangeIso R T N).symm (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by simp [g_T]) (by simp) (by simp) (by simp [g_T])
  have heq_p : (projSpaceBaseChangeIso R T N).hom ≫
      pullback.fst (projSpace R N ↘ Spec (.of R)) g_T =
      (projSpaceBaseChangeIso S T N).hom ≫ pullback.fst (projSpace S N ↘ Spec (.of S)) g_ST ≫
      (projSpaceBaseChangeIso R S N).hom ≫ pullback.fst (projSpace R N ↘ Spec (.of R)) g_S := by
    obtain ⟨_, hf1⟩ := projSpaceBaseChangeIso_hom_fst_eq_map R T N
    obtain ⟨_, hf2⟩ := projSpaceBaseChangeIso_hom_fst_eq_map S T N
    obtain ⟨_, hf3⟩ := projSpaceBaseChangeIso_hom_fst_eq_map R S N
    dsimp only [g_T, g_ST, g_S]; rw [hf1, ← Category.assoc, hf2, hf3, ← Proj.map_comp]
    congr 1; apply GradedRingHom.ext; intro p
    change MvPolynomial.map (algebraMap R T) p =
      MvPolynomial.map (algebraMap S T) (MvPolynomial.map (algebraMap R S) p)
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R S T]
  refine ⟨e, he_snd, hpb_T.hom_ext ?_ ?_⟩
  · rw [Category.assoc]
    have hL : i_T ≫ (projSpaceBaseChangeIso R T N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R)) g_T = pullback.fst Y.hom g_T ≫ i_Y := by
      dsimp only [i_T, g_T]; rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    have hR : i_ST ≫ (projSpaceBaseChangeIso R T N).hom ≫
        pullback.fst (projSpace R N ↘ Spec (.of R)) g_T =
        pullback.fst (pullback.snd Y.hom g_S) g_ST ≫ pullback.fst Y.hom g_S ≫ i_Y := by
      rw [heq_p]; simp only [i_ST, i_S, g_ST, g_S, Category.assoc, Iso.inv_hom_id_assoc,
        pullback.lift_fst_assoc, pullback.lift_fst]
    rw [hL, hR, ← Category.assoc, ← Category.assoc, he_fst]
  · rw [Category.assoc]
    have h1 : i_T ≫ (projSpace T N ↘ Spec (.of T)) = pullback.snd Y.hom g_T := by
      dsimp only [i_T, g_T]
      rw [Category.assoc, projSpaceBaseChangeIso_inv_over, pullback.lift_snd, Category.comp_id]
    have h2 : i_ST ≫ (projSpace T N ↘ Spec (.of T)) =
        pullback.snd (pullback.snd Y.hom g_S) g_ST := by
      dsimp only [i_ST, g_ST]
      rw [Category.assoc, projSpaceBaseChangeIso_inv_over, pullback.lift_snd, Category.comp_id]
    rw [h1, h2, he_snd]
private lemma dehomogenize_map_eq' {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (l : Fin (N + 1)) (Q : MvPolynomial (Fin (N + 1)) R) :
    TauCeti.dehomogenize l (MvPolynomial.map φ Q) =
      MvPolynomial.map φ (TauCeti.dehomogenize l Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.map_X, TauCeti.dehomogenize_X, hp]; congr 1
    refine Fin.succAboveCases l (by simp) (fun k ↦ by simp) j
private lemma isSMulRegular_fiber_of_iso_baseChange {Rr kA : Type} [CommRing Rr] [Field kA]
    [Algebra Rr kA] {N : ℕ} {Y_Rr Y_kA : Scheme.{0}} [Y_Rr.Over (Spec (.of Rr))]
    (i_Rr : Y_Rr ⟶ projSpace Rr N) [IsClosedImmersion i_Rr] [i_Rr.IsOver (Spec (.of Rr))]
    (i_kA : Y_kA ⟶ projSpace kA N) [IsClosedImmersion i_kA]
    (Q_Rr : MvPolynomial (Fin (N + 1)) Rr)
    (eY : pullback (Y_Rr ↘ Spec (.of Rr)) (Spec.map (CommRingCat.ofHom (algebraMap Rr kA))) ≅ Y_kA)
    (heY_i : eY.hom ≫ i_kA =
      pullback.map (Y_Rr ↘ Spec (.of Rr)) (Spec.map (CommRingCat.ofHom (algebraMap Rr kA)))
        (projSpace Rr N ↘ Spec (.of Rr)) (Spec.map (CommRingCat.ofHom (algebraMap Rr kA)))
        i_Rr (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ (projSpaceBaseChangeIso Rr kA N).inv)
    (l : Fin (N + 1))
    (hreg_kA : IsSMulRegular
      Γ(Y_kA, i_kA ⁻¹ᵁ Proj.basicOpen (projSpaceGraded kA N) (X l))
      (chartCoordRingHom i_kA l (i_kA ⁻¹ᵁ Proj.basicOpen (projSpaceGraded kA N) (X l)) le_rfl
        (TauCeti.dehomogenize l (MvPolynomial.map (algebraMap Rr kA) Q_Rr)))) :
    let p₀ := RingHom.ker (algebraMap Rr kA)
    have _ : p₀.IsPrime := RingHom.ker_isPrime _
    let U_l : Y_Rr.Opens := i_Rr ⁻¹ᵁ Proj.basicOpen (projSpaceGraded Rr N) (X l)
    let _ : Algebra Rr Γ(Y_Rr, U_l) :=
      ((Scheme.ΓSpecIso (.of Rr)).inv ≫ (Y_Rr ↘ Spec (.of Rr)).appLE ⊤ U_l le_top).hom.toAlgebra
    IsSMulRegular (p₀.Fiber Γ(Y_Rr, U_l))
      ((1 : p₀.ResidueField) ⊗ₜ[Rr]
        chartCoordRingHom i_Rr l U_l le_rfl (TauCeti.dehomogenize l Q_Rr)) := by
  intro p₀ _ U_l _
  let g : Spec (.of kA) ⟶ Spec (.of Rr) := Spec.map (CommRingCat.ofHom (algebraMap Rr kA))
  let i_Rr_kA : pullback (Y_Rr ↘ Spec (.of Rr)) g ⟶ projSpace kA N :=
    pullback.map (Y_Rr ↘ Spec (.of Rr)) g (projSpace Rr N ↘ Spec (.of Rr)) g i_Rr (𝟙 _) (𝟙 _)
      (by simp) (by simp) ≫ (projSpaceBaseChangeIso Rr kA N).inv
  have hUl : IsAffineOpen U_l := (Proj.isAffineOpen_basicOpen (projSpaceGraded Rr N) (X l)
    (X_mem_projSpaceGraded Rr N l) one_pos).preimage i_Rr
  let b : Γ(Y_Rr, U_l) := chartCoordRingHom i_Rr l U_l le_rfl (TauCeti.dehomogenize l Q_Rr)
  let U_Rr_kA := pullback.fst (Y_Rr ↘ Spec (.of Rr)) g ⁻¹ᵁ U_l
  let U_kA := i_kA ⁻¹ᵁ Proj.basicOpen (projSpaceGraded kA N) (X l)
  have hU_Rr_eq : U_Rr_kA = i_Rr_kA ⁻¹ᵁ Proj.basicOpen (projSpaceGraded kA N) (X l) := by
    ext x
    change i_Rr (pullback.fst (Y_Rr ↘ Spec (.of Rr)) g x) ∈
      Proj.basicOpen (projSpaceGraded Rr N) (X l) ↔
      i_Rr_kA x ∈ Proj.basicOpen (projSpaceGraded kA N) (X l)
    rw [← projSpaceBaseChangeIso_preimage_basicOpen Rr kA N l, Scheme.Hom.mem_preimage]
    have hfst : i_Rr_kA ≫ (projSpaceBaseChangeIso Rr kA N).hom ≫
        pullback.fst (projSpace Rr N ↘ Spec (.of Rr)) g =
        pullback.fst (Y_Rr ↘ Spec (.of Rr)) g ≫ i_Rr := by
      dsimp only [i_Rr_kA, g]; rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    change _ ↔ (i_Rr_kA ≫ (projSpaceBaseChangeIso Rr kA N).hom ≫
      pullback.fst (projSpace Rr N ↘ Spec (.of Rr)) g) x ∈ _
    rw [hfst, Scheme.Hom.comp_apply]
  have hU_pre : eY.hom ⁻¹ᵁ U_kA = U_Rr_kA := by
    rw [hU_Rr_eq]; ext x
    change i_kA (eY.hom x) ∈ Proj.basicOpen (projSpaceGraded kA N) (X l) ↔
      i_Rr_kA x ∈ Proj.basicOpen (projSpaceGraded kA N) (X l)
    rw [← Scheme.Hom.comp_apply, heY_i]
  have hU_pre_inv : eY.inv ⁻¹ᵁ U_Rr_kA = U_kA := by
    rw [← hU_pre]; ext x; change eY.hom (eY.inv x) ∈ U_kA ↔ x ∈ U_kA
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  have hcomp_id : ∀ {X : Scheme.{0}} (V : X.Opens) (φ : X ⟶ X) (_ : φ = 𝟙 X) (he : V ≤ φ ⁻¹ᵁ V),
      φ.appLE V V he = 𝟙 Γ(X, V) := by
    rintro X V _ rfl he; simp only [Scheme.Hom.appLE]
    rw [show (homOfLE he).op = 𝟙 (op V) from rfl]
    exact (Category.id_comp _).trans (X.presheaf.map_id (op V))
  let eΓ_iso : Γ(Y_kA, U_kA) ≅ Γ(pullback (Y_Rr ↘ Spec (.of Rr)) g, U_Rr_kA) :=
    { hom := eY.hom.appLE U_kA U_Rr_kA hU_pre.ge
      inv := eY.inv.appLE U_Rr_kA U_kA hU_pre_inv.ge
      hom_inv_id := (Scheme.Hom.appLE_comp_appLE ..).trans (hcomp_id U_kA _ eY.inv_hom_id _)
      inv_hom_id := (Scheme.Hom.appLE_comp_appLE ..).trans (hcomp_id U_Rr_kA _ eY.hom_inv_id _) }
  let eΓ : Γ(Y_kA, U_kA) ≃+* Γ(pullback (Y_Rr ↘ Spec (.of Rr)) g, U_Rr_kA) :=
    eΓ_iso.commRingCatIsoToRingEquiv
  have hreg_iso : IsSMulRegular Γ(pullback (Y_Rr ↘ Spec (.of Rr)) g, U_Rr_kA)
      (eΓ (chartCoordRingHom i_kA l U_kA le_rfl
        (TauCeti.dehomogenize l (MvPolynomial.map (algebraMap Rr kA) Q_Rr)))) := by
    intro x y hxy; simp only [smul_eq_mul] at hxy
    apply eΓ.symm.injective; apply hreg_kA; apply eΓ.injective
    simp only [smul_eq_mul, map_mul, eΓ.apply_symm_apply]; exact hxy
  have hUK₁ : IsAffineOpen U_kA := (Proj.isAffineOpen_basicOpen (projSpaceGraded kA N) (X l)
    (X_mem_projSpaceGraded kA N l) one_pos).preimage i_kA
  have _ : IsAffineHom g := isAffineHom_of_isAffine g
  have _ : IsAffineHom (pullback.fst (Y_Rr ↘ Spec (.of Rr)) g) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have hURr : IsAffineOpen U_Rr_kA := hUl.preimage (pullback.fst (Y_Rr ↘ Spec (.of Rr)) g)
  have hring : CommRingCat.ofHom (chartCoordRingHom i_Rr_kA l U_Rr_kA hU_Rr_eq.le) =
      CommRingCat.ofHom (chartCoordRingHom i_kA l U_kA le_rfl) ≫
        eY.hom.appLE U_kA U_Rr_kA hU_pre.ge :=
    Spec.map_injective <| by
      rw [Spec.map_comp, ← cancel_epi hURr.isoSpec.hom,
        SpecMap_chartCoordRingHom i_Rr_kA l U_Rr_kA hURr hU_Rr_eq.le, ← Category.assoc]
      have hmap : hURr.isoSpec.hom ≫ Spec.map (eY.hom.appLE U_kA U_Rr_kA hU_pre.ge) =
          eY.hom.resLE U_kA U_Rr_kA hU_pre.ge ≫ hUK₁.isoSpec.hom := by
        rw [← cancel_mono hUK₁.fromSpec, Category.assoc, Category.assoc, hUK₁.isoSpec_hom_fromSpec,
          Scheme.Hom.resLE_comp_ι, ← hURr.isoSpec_hom_fromSpec, Category.assoc,
          IsAffineOpen.SpecMap_appLE_fromSpec eY.hom hUK₁ hURr hU_pre.ge]
      rw [hmap, Category.assoc, SpecMap_chartCoordRingHom i_kA l U_kA hUK₁ le_rfl, ← Category.assoc]
      congr 1; rw [← cancel_mono (Proj.basicOpen (projSpaceGraded kA N) (X l)).ι, Category.assoc,
        Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc, heY_i]
  have hmap_eq : eΓ (chartCoordRingHom i_kA l U_kA le_rfl
        (TauCeti.dehomogenize l (MvPolynomial.map (algebraMap Rr kA) Q_Rr))) =
      ((pullback.fst (Y_Rr ↘ Spec (.of Rr)) g).appLE U_l U_Rr_kA le_rfl).hom b := by
    have hnat : eΓ (chartCoordRingHom i_kA l U_kA le_rfl
          (TauCeti.dehomogenize l (MvPolynomial.map (algebraMap Rr kA) Q_Rr))) =
        chartCoordRingHom i_Rr_kA l U_Rr_kA hU_Rr_eq.le
          (TauCeti.dehomogenize l (MvPolynomial.map (algebraMap Rr kA) Q_Rr)) := by
      change (eY.hom.appLE U_kA U_Rr_kA hU_pre.ge).hom _ = _
      simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using
        (congrArg (fun f ↦ f.hom (TauCeti.dehomogenize l
          (MvPolynomial.map (algebraMap Rr kA) Q_Rr))) hring).symm
    rw [hnat, dehomogenize_map_eq']
    exact chartCoordRingHom_baseChange (S := kA) i_Rr l U_l hUl le_rfl (TauCeti.dehomogenize l Q_Rr)
  have hreg_Rr_l : IsSMulRegular Γ(pullback (Y_Rr ↘ Spec (.of Rr)) g, U_Rr_kA)
      (((pullback.fst (Y_Rr ↘ Spec (.of Rr)) g).appLE U_l U_Rr_kA le_rfl).hom b) := by
    rwa [← hmap_eq]
  have hAlg_eq : ((Scheme.ΓSpecIso (.of Rr)).inv ≫
        (Y_Rr ↘ Spec (.of Rr)).appLE ⊤ U_l le_top).hom.toAlgebra =
      ((Y_Rr.baseRingToStructurePresheaf Rr).app (op U_l)).hom.toAlgebra :=
    Algebra.algebra_ext _ _ fun c ↦ by
      change ((Scheme.ΓSpecIso (.of Rr)).inv ≫ (Y_Rr ↘ Spec (.of Rr)).appLE ⊤ U_l le_top).hom c = _
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE Rr Y_Rr U_l]; rfl
  let _ : Algebra p₀.ResidueField kA :=
    (Ideal.ResidueField.lift p₀ (algebraMap Rr kA) (fun _ h ↦ h)
      (fun x hx ↦ IsUnit.mk0 _ (fun h0 ↦ hx h0))).toAlgebra
  have _ : IsScalarTower Rr p₀.ResidueField kA := IsScalarTower.of_algebraMap_eq fun x ↦
    (Ideal.ResidueField.lift_algebraMap p₀ (algebraMap Rr kA) (fun _ h ↦ h)
      (fun a ha ↦ IsUnit.mk0 _ (fun h0 ↦ ha h0)) x).symm
  obtain ⟨eOpen, heOpen⟩ := openPullback_tensorAlgEquiv (R := Rr) (S := kA) (Y := Y_Rr) U_l hUl
  have hdesc : ∀ (instA : Algebra Rr Γ(Y_Rr, U_l)),
      instA = ((Y_Rr.baseRingToStructurePresheaf Rr).app (op U_l)).hom.toAlgebra →
      let _ := instA
      IsSMulRegular (p₀.Fiber Γ(Y_Rr, U_l)) ((1 : p₀.ResidueField) ⊗ₜ[Rr] b) := by
    rintro instA rfl
    let _ : Algebra Rr Γ(Y_Rr, U_l) :=
      ((Y_Rr.baseRingToStructurePresheaf Rr).app (op U_l)).hom.toAlgebra
    let _ : (pullback (Y_Rr ↘ Spec (.of Rr)) g).Over (Spec (.of kA)) :=
      ⟨pullback.snd (Y_Rr ↘ Spec (.of Rr)) g⟩
    let _ : Algebra kA Γ(pullback (Y_Rr ↘ Spec (.of Rr)) g, U_Rr_kA) :=
      (((pullback (Y_Rr ↘ Spec (.of Rr)) g).baseRingToStructurePresheaf kA).app
        (op U_Rr_kA)).hom.toAlgebra
    let eTen : kA ⊗[p₀.ResidueField] (p₀.ResidueField ⊗[Rr] Γ(Y_Rr, U_l)) ≃ₐ[kA]
        kA ⊗[Rr] Γ(Y_Rr, U_l) :=
      Algebra.TensorProduct.cancelBaseChange Rr p₀.ResidueField kA kA Γ(Y_Rr, U_l)
    let eAll : kA ⊗[p₀.ResidueField] (p₀.Fiber Γ(Y_Rr, U_l)) ≃+*
        Γ(pullback (Y_Rr ↘ Spec (.of Rr)) g, U_Rr_kA) :=
      eTen.toRingEquiv.trans eOpen.toRingEquiv
    have hval : eAll ((1 : kA) ⊗ₜ[p₀.ResidueField] ((1 : p₀.ResidueField) ⊗ₜ[Rr] b)) =
        ((pullback.fst (Y_Rr ↘ Spec (.of Rr)) g).appLE U_l U_Rr_kA le_rfl).hom b := by
      have h1 : eTen ((1 : kA) ⊗ₜ[p₀.ResidueField] ((1 : p₀.ResidueField) ⊗ₜ[Rr] b)) =
          (1 : kA) ⊗ₜ[Rr] b := by simp [eTen, Algebra.TensorProduct.cancelBaseChange]
      change eOpen (eTen _) = _; rw [h1]; simpa using heOpen 1 b
    refine isSMulRegular_of_baseChange_field (k := p₀.ResidueField) (L := kA)
      (M := p₀.Fiber Γ(Y_Rr, U_l)) fun x y hxy ↦ ?_
    simp only [smul_eq_mul] at hxy
    apply eAll.injective; apply hreg_Rr_l
    simp only [smul_eq_mul]; rw [← hval, ← map_mul, ← map_mul, hxy]
  exact hdesc _ hAlg_eq
private lemma flat_atPrime_of_flat_base {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (p : Ideal A) [p.IsPrime]
    [Algebra (Localization.AtPrime p) S] [IsScalarTower A (Localization.AtPrime p) S]
    [Module.Flat A S] : Module.Flat (Localization.AtPrime p) S := by
  let Ap := Localization.AtPrime p
  have hcancel (s t : p.primeCompl) (b : S) :
      IsLocalization.mk' Ap 1 (s * t) ⊗ₜ[A] (algebraMap A S t.1 * b) =
        IsLocalization.mk' Ap 1 s ⊗ₜ[A] b := by
    rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, ← IsLocalization.mk'_eq_mul_mk'_one]
    congr 1; rw [IsLocalization.mk'_eq_iff_eq]; simp
  let e : Ap ⊗[A] S ≃ₐ[Ap] S :=
    AlgEquiv.ofBijective (Algebra.TensorProduct.lift (Algebra.ofId Ap S)
      (IsScalarTower.toAlgHom A S S) fun _ _ ↦ .all _ _) ⟨?_, fun s ↦ ⟨1 ⊗ₜ[A] s, by simp⟩⟩
  · exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  · have hmul : ∀ z : Ap ⊗[A] S, ∃ (s : p.primeCompl) (b : S),
        z = IsLocalization.mk' Ap 1 s ⊗ₜ[A] b := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl a
        exact ⟨s, algebraMap A S r * b, by
          rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            Algebra.smul_def, ← IsLocalization.mk'_eq_mul_mk'_one]⟩
      | add _ _ h₁ h₂ =>
        obtain ⟨s₁, b₁, rfl⟩ := h₁; obtain ⟨s₂, b₂, rfl⟩ := h₂
        exact ⟨s₁ * s₂, algebraMap A S s₂.1 * b₁ + algebraMap A S s₁.1 * b₂, by
          rw [TensorProduct.tmul_add, hcancel s₁ s₂ b₁, mul_comm s₁ s₂, hcancel s₂ s₁ b₂]⟩
    intro x y hxy
    obtain ⟨s₁, b₁, rfl⟩ := hmul x; obtain ⟨s₂, b₂, rfl⟩ := hmul y
    simp only [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, IsScalarTower.coe_toAlgHom',
      Algebra.algebraMap_self, RingHom.id_apply] at hxy
    have hc (s t : p.primeCompl) :
        algebraMap A S (s * t).1 * algebraMap Ap S (IsLocalization.mk' Ap 1 s) =
          algebraMap A S t.1 := by
      rw [IsScalarTower.algebraMap_apply A Ap S, ← map_mul, IsScalarTower.algebraMap_apply A Ap S]
      congr 1; rw [Submonoid.coe_mul, map_mul, mul_assoc, mul_comm (algebraMap A Ap t.1),
        ← mul_assoc, IsLocalization.mk'_spec', map_one, one_mul]
    have h1 := congrArg (algebraMap A S (s₁ * s₂).1 * ·) hxy
    rw [← mul_assoc, hc s₁ s₂] at h1; rw [← mul_assoc, mul_comm s₁ s₂, hc s₂ s₁] at h1
    rw [← hcancel s₁ s₂ b₁, h1, mul_comm s₁ s₂, hcancel s₂ s₁ b₂]
private lemma formallySmooth_residueField_tensor_of_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    [Algebra.FormallySmooth p.ResidueField (p.Fiber S)] :
    let _ := Localization.AtPrime.algebraOfLiesOver p q
    Algebra.FormallySmooth (IsLocalRing.ResidueField (Localization.AtPrime p))
      (IsLocalRing.ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p]
        Localization.AtPrime q) := by
  let Rp := Localization.AtPrime p; let Sq := Localization.AtPrime q
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  let _ : Algebra S (IsLocalRing.ResidueField Rp ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  have _ : Algebra.FormallySmooth (IsLocalRing.ResidueField Rp)
      ((IsLocalRing.ResidueField Rp ⊗[R] S) ⊗[S] Sq) :=
    Algebra.FormallySmooth.comp _ (IsLocalRing.ResidueField Rp ⊗[R] S) _
  let e : IsLocalRing.ResidueField Rp ⊗[R] S ≃ₐ[S] S ⊗[R] IsLocalRing.ResidueField Rp :=
    { __ := Algebra.TensorProduct.comm _ _ _, commutes' _ := rfl }
  let e' : (IsLocalRing.ResidueField Rp ⊗[R] S) ⊗[S] Sq ≃ₐ[R]
      IsLocalRing.ResidueField Rp ⊗[Rp] Sq :=
    ((Algebra.TensorProduct.comm _ _ _).restrictScalars R).trans <|
    ((Algebra.TensorProduct.congr (.refl (R := S)) e).restrictScalars R).trans <|
    ((Algebra.TensorProduct.cancelBaseChange _ _ S _ _).restrictScalars R).trans <|
    (Algebra.TensorProduct.comm _ _ _).trans (Algebra.TensorProduct.equivOfCompatibleSMul ..)
  have hcomm : e'.toAlgHom.comp (IsScalarTower.toAlgHom R p.ResidueField _) =
      IsScalarTower.toAlgHom _ _ _ := by ext
  exact Algebra.FormallySmooth.of_equiv
    { __ := e', commutes' r := congr($hcomm r) :
      (IsLocalRing.ResidueField Rp ⊗[R] S) ⊗[S] Sq ≃ₐ[IsLocalRing.ResidueField Rp]
        IsLocalRing.ResidueField Rp ⊗[Rp] Sq }
private lemma exists_away_smoothOfRelativeDimension_of_hypersurface_fiber
    {R₀ L : Type} [CommRing R₀] [IsNoetherianRing R₀] [Field L] [Algebra R₀ L]
    (Y W : Over (Spec (.of R₀))) (j : W ⟶ Y) [IsClosedImmersion j.left]
    [IsProper W.hom] [LocallyOfFinitePresentation W.hom] [Flat Y.hom] [LocallyOfFiniteType Y.hom]
    (hcover :
      let p₀ := RingHom.ker (algebraMap R₀ L)
      have _ : p₀.IsPrime := RingHom.ker_isPrime _
      ∀ w : W.left,
        W.hom w = PrimeSpectrum.comap (algebraMap R₀ L) (IsLocalRing.closedPoint L) →
        ∃ (U : Y.left.affineOpens) (_ : j.left w ∈ U.1),
          let _ : Algebra R₀ Γ(Y.left, U.1) :=
            ((Scheme.ΓSpecIso (.of R₀)).inv ≫ Y.hom.appLE ⊤ U.1 le_top).hom.toAlgebra
          ∃ (b : Γ(Y.left, U.1))
            (e : (j.left ⁻¹ᵁ U.1 : Scheme.{0}) ≅ Spec (.of (Γ(Y.left, U.1) ⧸ Ideal.span {b}))),
            e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))) =
              (j.left ∣_ U.1) ≫ U.2.isoSpec.hom ∧
            IsSMulRegular (p₀.Fiber Γ(Y.left, U.1)) ((1 : p₀.ResidueField) ⊗ₜ[R₀] b))
    (d : ℕ)
    [SmoothOfRelativeDimension d
      (pullback.snd W.hom (Spec.map (CommRingCat.ofHom (algebraMap R₀ L))))] :
    ∃ g : R₀, algebraMap R₀ L g ≠ 0 ∧
      SmoothOfRelativeDimension d
        (pullback.snd W.hom
          (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away g))))) := by
  let p₀ : Ideal R₀ := RingHom.ker (algebraMap R₀ L)
  have _ : p₀.IsPrime := RingHom.ker_isPrime _
  let pt₀ : PrimeSpectrum R₀ := ⟨p₀, RingHom.ker_isPrime _⟩
  let g_L : Spec (.of L) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ L))
  let g_res : Spec (.of p₀.ResidueField) ⟶ Spec (.of R₀) :=
    Spec.map (CommRingCat.ofHom (algebraMap R₀ p₀.ResidueField))
  have hpt₀_eq : pt₀ = g_L (IsLocalRing.closedPoint L) := by
    apply PrimeSpectrum.ext
    have hbot : (IsLocalRing.closedPoint L).asIdeal = ⊥ :=
      congrArg PrimeSpectrum.asIdeal (Subsingleton.elim _ ⟨⊥, Ideal.isPrime_bot⟩)
    change p₀ = (IsLocalRing.closedPoint L).asIdeal.comap (algebraMap R₀ L)
    rw [hbot, ← RingHom.ker_eq_comap_bot]
  let ψ₀ : p₀.ResidueField →+* L :=
    Ideal.ResidueField.lift p₀ (algebraMap R₀ L) le_rfl (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx)
  have hfac_spec : g_L = Spec.map (CommRingCat.ofHom ψ₀) ≫ g_res := by
    dsimp only [g_L, g_res]; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext r
    exact (Ideal.ResidueField.lift_algebraMap p₀ (algebraMap R₀ L) le_rfl
      (fun _ hx ↦ isUnit_iff_ne_zero.mpr hx) r).symm
  have hsm_res : SmoothOfRelativeDimension d (pullback.snd W.hom g_res) := by
    have hpb : IsPullback
        (pullback.fst (pullback.snd W.hom g_res) (Spec.map (CommRingCat.ofHom ψ₀)) ≫
          pullback.fst W.hom g_res)
        (pullback.snd (pullback.snd W.hom g_res) (Spec.map (CommRingCat.ofHom ψ₀)))
        W.hom g_L :=
      hfac_spec.symm ▸ (IsPullback.of_hasPullback (pullback.snd W.hom g_res)
        (Spec.map (CommRingCat.ofHom ψ₀))).paste_horiz (IsPullback.of_hasPullback W.hom g_res)
    have _ : SmoothOfRelativeDimension d
        (pullback.snd (pullback.snd W.hom g_res) (Spec.map (CommRingCat.ofHom ψ₀))) :=
      smoothOfRelativeDimension_of_iso_over hpb.isoPullback hpb.isoPullback_hom_snd d
    exact smoothOfRelativeDimension_of_baseChange_field ψ₀ (pullback.snd W.hom g_res) d
  have _ : Smooth (pullback.snd W.hom g_res) := SmoothOfRelativeDimension.smooth d _
  have hfiber_sm : ∀ w : W.left, W.hom w = pt₀ → w ∈ W.hom.smoothLocus := fun w hw ↦ by
    obtain ⟨U, hju, b, e, he, hreg⟩ := hcover w (hw.trans hpt₀_eq)
    have hUaff : IsAffineOpen U.1 := U.2
    let V : W.left.Opens := j.left ⁻¹ᵁ U.1
    have hVaff : IsAffineOpen V := hUaff.preimage j.left
    have hwV : w ∈ V := hju
    rw [W.hom.mem_smoothLocus_iff_isSmoothAt (U := ⟨V, hVaff⟩) hwV]
    let B := Γ(Y.left, U.1); let S := Γ(W.left, V); let Q := B ⧸ Ideal.span {b}
    let _ : Algebra R₀ B :=
      ((Scheme.ΓSpecIso (.of R₀)).inv ≫ Y.hom.appLE ⊤ U.1 le_top).hom.toAlgebra
    let _ : Algebra R₀ S :=
      ((Scheme.ΓSpecIso (.of R₀)).inv ≫ W.hom.appLE ⊤ V le_top).hom.toAlgebra
    have hU_spec : hUaff.fromSpec ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) :=
      IsAffineOpen.fromSpec_comp_eq_SpecMap Y.hom hUaff
    have hV_spec : hVaff.fromSpec ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap R₀ S)) :=
      IsAffineOpen.fromSpec_comp_eq_SpecMap W.hom hVaff
    have _ : IsOpenImmersion hUaff.fromSpec := hUaff.isOpenImmersion_fromSpec
    have _ : IsOpenImmersion hVaff.fromSpec := hVaff.isOpenImmersion_fromSpec
    have _ : Algebra.FiniteType R₀ B := RingHom.finiteType_algebraMap.mp <| by
      have h1 : LocallyOfFiniteType (hUaff.fromSpec ≫ Y.hom) := inferInstance
      rwa [hU_spec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
    have _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R₀ B
    have _ : Module.Flat R₀ B := RingHom.flat_algebraMap_iff.mp <| by
      have h1 : Flat (hUaff.fromSpec ≫ Y.hom) := inferInstance
      rwa [hU_spec, HasRingHomProperty.Spec_iff (P := @Flat)] at h1
    have _ : Algebra.FinitePresentation R₀ S := RingHom.finitePresentation_algebraMap.mp <| by
      have h1 : LocallyOfFinitePresentation (hVaff.fromSpec ≫ W.hom) := inferInstance
      rwa [hV_spec, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at h1
    let xV : (V : Scheme.{0}) := ⟨w, hwV⟩
    let qV : Spec S := hVaff.primeIdealOf xV
    have hfrom_pt {X : Scheme.{0}} (f : X ⟶ Spec (.of R₀)) {U' : X.Opens} (hU' : IsAffineOpen U')
        (x : (U' : Scheme.{0})) : (hU'.fromSpec ≫ f) (hU'.primeIdealOf x) = f x.1 := by
      change f (hU'.fromSpec (hU'.isoSpec.hom x)) = f (U'.ι x)
      rw [← Scheme.Hom.comp_apply hU'.isoSpec.hom hU'.fromSpec, hU'.isoSpec_hom_fromSpec]
    have _ : qV.asIdeal.LiesOver p₀ := ⟨by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap R₀ S)) qV = pt₀ := by
        rw [← hV_spec]; exact (hfrom_pt W.hom hVaff xV).trans hw
      exact (congrArg PrimeSpectrum.asIdeal h1).symm⟩
    let eSQ_spec : Spec S ≅ Spec (.of Q) := hVaff.isoSpec.symm ≪≫ e
    let eSQ_cat : CommRingCat.of Q ≅ S := (Scheme.Spec.preimageIso eSQ_spec).unop
    have heSQ_map : Spec.map eSQ_cat.hom = eSQ_spec.hom := Scheme.Spec.map_preimage eSQ_spec.hom
    have heSQ_R₀ : CommRingCat.ofHom (algebraMap R₀ Q) ≫ eSQ_cat.hom =
        CommRingCat.ofHom (algebraMap R₀ S) :=
      Spec.map_injective <| by
        rw [Spec.map_comp, heSQ_map, ← hV_spec]
        dsimp only [eSQ_spec]; rw [Iso.trans_hom, Category.assoc]
        have hcomp_Q : Spec.map (CommRingCat.ofHom (algebraMap R₀ Q)) =
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) := by rw [← Spec.map_comp]; rfl
        rw [hcomp_Q, ← Category.assoc e.hom, he, Category.assoc, ← hU_spec,
          hUaff.isoSpec_hom_fromSpec_assoc, morphismRestrict_ι_assoc, j.w]
        exact hVaff.isoSpec_inv_ι_assoc W.hom
    let eQS : Q ≃ₐ[R₀] S :=
      { eSQ_cat.commRingCatIsoToRingEquiv with
        commutes' := fun r ↦ ConcreteCategory.congr_hom heSQ_R₀ r }
    let qQ : Spec (.of Q) := e.hom xV
    have _ : qV.asIdeal.IsPrime := qV.isPrime
    have _ : qQ.asIdeal.IsPrime := qQ.isPrime
    have hqQ_eq : Spec.map eSQ_cat.hom qV = qQ := by
      rw [heSQ_map]; dsimp only [eSQ_spec]
      change e.hom (hVaff.isoSpec.inv (hVaff.isoSpec.hom xV)) = e.hom xV
      rw [← Scheme.Hom.comp_apply hVaff.isoSpec.hom hVaff.isoSpec.inv, Iso.hom_inv_id]; rfl
    let rB : Spec B := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b}))) qQ
    have _ : rB.asIdeal.IsPrime := rB.isPrime
    have hrB_eq : rB = hUaff.primeIdealOf ⟨j.left w, hju⟩ := by
      have hres : (j.left ∣_ U.1) xV = ⟨j.left w, hju⟩ := Subtype.ext <| by
        change U.1.ι ((j.left ∣_ U.1) xV) = j.left w
        rw [← Scheme.Hom.comp_apply (j.left ∣_ U.1) U.1.ι, morphismRestrict_ι]; rfl
      change (e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {b})))) xV =
        hUaff.isoSpec.hom ⟨j.left w, hju⟩
      rw [he]; exact congrArg hUaff.isoSpec.hom hres
    have hrB_comap : rB.asIdeal.comap (algebraMap R₀ B) = p₀ := by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) rB = pt₀ := by
        rw [hrB_eq, ← hU_spec, hfrom_pt Y.hom hUaff ⟨j.left w, hju⟩]
        change (j.left ≫ Y.hom) w = pt₀; rw [j.w]; exact hw
      exact congrArg PrimeSpectrum.asIdeal h1
    have _ : Module.Flat R₀ (Localization.AtPrime rB.asIdeal ⧸
        Ideal.span {algebraMap B (Localization.AtPrime rB.asIdeal) b}) :=
      (Module.Flat.isSMulRegular_localization_of_isSMulRegular_fiber p₀ hreg rB.asIdeal
        hrB_comap).2
    have hspan : (Ideal.span {b}).map (algebraMap B (Localization.AtPrime rB.asIdeal)) =
        Ideal.span {algebraMap B (Localization.AtPrime rB.asIdeal) b} := by
      rw [Ideal.map_span, Set.image_singleton]
    have hsub : Algebra.algebraMapSubmonoid Q rB.asIdeal.primeCompl = qQ.asIdeal.primeCompl := by
      ext a; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨fun ⟨c, hc, hca⟩ ↦ hca ▸ hc, fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hloc_sub : IsLocalization (Algebra.algebraMapSubmonoid Q rB.asIdeal.primeCompl)
        (Localization.AtPrime rB.asIdeal ⧸
          (Ideal.span {b}).map (algebraMap B (Localization.AtPrime rB.asIdeal))) := inferInstance
    have _ : IsLocalization qQ.asIdeal.primeCompl
        (Localization.AtPrime rB.asIdeal ⧸
          (Ideal.span {b}).map (algebraMap B (Localization.AtPrime rB.asIdeal))) := by
      rwa [hsub] at hloc_sub
    let eLocQ : Localization.AtPrime qQ.asIdeal ≃ₐ[R₀]
        Localization.AtPrime rB.asIdeal ⧸
          Ideal.span {algebraMap B (Localization.AtPrime rB.asIdeal) b} :=
      AlgEquiv.ofRingEquiv
        (f := (IsLocalization.algEquiv qQ.asIdeal.primeCompl (Localization.AtPrime qQ.asIdeal)
          _).toRingEquiv.trans (Ideal.quotientEquivAlgOfEq B hspan).toRingEquiv) fun r ↦ by
        change Ideal.quotientEquivAlgOfEq B hspan
          ((IsLocalization.algEquiv qQ.asIdeal.primeCompl (Localization.AtPrime qQ.asIdeal) _)
            (algebraMap Q (Localization.AtPrime qQ.asIdeal) (algebraMap R₀ Q r))) = _
        rw [AlgEquiv.commutes]
        exact (Ideal.quotientEquivAlgOfEq B hspan).commutes (algebraMap R₀ B r)
    have hmem_map : Submonoid.map eQS.toRingHom qQ.asIdeal.primeCompl = qV.asIdeal.primeCompl := by
      ext s; constructor
      · rintro ⟨a, ha, rfl⟩ hmem; apply ha; rw [← hqQ_eq]; exact hmem
      · intro hs; refine ⟨eQS.symm s, fun hmem ↦ hs ?_, eQS.apply_symm_apply s⟩
        have : eQS (eQS.symm s) ∈ qV.asIdeal := by rw [← hqQ_eq] at hmem; exact hmem
        rwa [eQS.apply_symm_apply] at this
    let eLocQS : Localization.AtPrime qQ.asIdeal ≃ₐ[R₀] Localization.AtPrime qV.asIdeal :=
      AlgEquiv.ofRingEquiv
        (f := IsLocalization.ringEquivOfRingEquiv (M := qQ.asIdeal.primeCompl)
          (T := qV.asIdeal.primeCompl) _ _ eQS.toRingEquiv hmem_map) fun r ↦ by
        change IsLocalization.ringEquivOfRingEquiv _ _ eQS.toRingEquiv hmem_map
          (algebraMap Q _ (algebraMap R₀ Q r)) = algebraMap S _ (algebraMap R₀ S r)
        simp [IsLocalization.ringEquivOfRingEquiv, IsLocalization.map_eq]
    have _ : Module.Flat R₀ (Localization.AtPrime qQ.asIdeal) :=
      Module.Flat.of_linearEquiv eLocQ.toLinearEquiv
    have _ : Module.Flat R₀ (Localization.AtPrime qV.asIdeal) :=
      Module.Flat.of_linearEquiv eLocQS.symm.toLinearEquiv
    let _ := Localization.AtPrime.algebraOfLiesOver p₀ qV.asIdeal
    have _ : Module.Flat (Localization.AtPrime p₀) (Localization.AtPrime qV.asIdeal) :=
      flat_atPrime_of_flat_base (A := R₀) (S := Localization.AtPrime qV.asIdeal) p₀
    have _ : Algebra.FormallySmooth p₀.ResidueField (p₀.Fiber S) := by
      let V_res : (pullback W.hom g_res).Opens := pullback.fst W.hom g_res ⁻¹ᵁ V
      have hpb_S : IsPullback ((pullback.fst W.hom g_res ∣_ V) ≫ hVaff.isoSpec.hom)
          (V_res.ι ≫ pullback.snd W.hom g_res)
          (Spec.map (CommRingCat.ofHom (algebraMap R₀ S))) g_res :=
        ((isPullback_morphismRestrict (pullback.fst W.hom g_res) V).paste_vert
          (IsPullback.of_hasPullback W.hom g_res)).of_iso (Iso.refl _) hVaff.isoSpec (Iso.refl _)
          (Iso.refl _) (by simp) rfl (by rw [← hV_spec, Iso.refl_hom, Category.comp_id,
            ← hVaff.isoSpec_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]) (by simp)
      let e_pb : (V_res : Scheme.{0}) ≅ Spec (.of (p₀.Fiber S)) :=
        hpb_S.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso R₀ p₀.ResidueField S
      have he_snd : e_pb.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap p₀.ResidueField
          (p₀.Fiber S))) = V_res.ι ≫ pullback.snd W.hom g_res := by
        simp only [e_pb, Iso.trans_hom, Category.assoc]
        rw [pullbackSpecIso_hom_fst R₀ p₀.ResidueField S, pullbackSymmetry_hom_comp_fst,
          hpb_S.isoPullback_hom_snd]
      have _ : Smooth (V_res.ι ≫ pullback.snd W.hom g_res) := inferInstance
      have hsm_spec : Smooth (Spec.map (CommRingCat.ofHom (algebraMap p₀.ResidueField
          (p₀.Fiber S)))) := by
        rw [show Spec.map (CommRingCat.ofHom (algebraMap p₀.ResidueField (p₀.Fiber S))) =
          e_pb.inv ≫ (V_res.ι ≫ pullback.snd W.hom g_res) by rw [← he_snd, Iso.inv_hom_id_assoc]]
        infer_instance
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm_spec
      have _ : Algebra.Smooth p₀.ResidueField (p₀.Fiber S) :=
        (RingHom.smooth_algebraMap (R := p₀.ResidueField) (S := p₀.Fiber S)).mp hsm_spec
      infer_instance
    have _ := formallySmooth_residueField_tensor_of_fiber p₀ qV.asIdeal
    exact Algebra.IsSmoothAt.of_flat_of_formallySmooth_residueField_tensor p₀ qV.asIdeal
  obtain ⟨g, hgp, hsm_g⟩ := exists_away_smoothOfRelativeDimension_of_open_cover W.hom pt₀ d
    fun w hw ↦ by
      have hw_sm : w ∈ W.hom.smoothLocus := hfiber_sm w hw
      have _ : Smooth (W.hom.smoothLocus.ι ≫ W.hom) := W.hom.smooth_smoothLocus_ι_comp
      obtain ⟨U, hU, V', hV', hwV', e', hst⟩ :=
        (Smooth.iff_forall_exists_isStandardSmooth (W.hom.smoothLocus.ι ≫ W.hom)).mp
          inferInstance ⟨w, hw_sm⟩
      let V : W.left.Opens := W.hom.smoothLocus.ι ''ᵁ V'
      have hV : IsAffineOpen V := hV'.image_of_isOpenImmersion W.hom.smoothLocus.ι
      have hwV : w ∈ V := ⟨⟨w, hw_sm⟩, hwV', rfl⟩
      have e : V ≤ W.hom ⁻¹ᵁ U := by rintro _ ⟨z, hz, rfl⟩; exact e' hz
      have hst_V : (W.hom.appLE U V e).hom.IsStandardSmooth := by
        rw [show (W.hom.smoothLocus.ι ≫ W.hom).appLE U V' e' =
          W.hom.appLE U V e ≫ (W.hom.smoothLocus.ι.appIso V').hom by
          rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]] at hst
        exact (RingHom.isStandardSmooth_respectsIso).cancel_right_isIso _ _ |>.mp hst
      let _ : Algebra Γ(Spec (.of R₀), U) Γ(W.left, V) := (W.hom.appLE U V e).hom.toAlgebra
      obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hst_V
      have hm : (W.hom.appLE U V e).hom.IsStandardSmoothOfRelativeDimension P.dimension :=
        ⟨_, _, _, ‹_›, P, rfl⟩
      have hsm_V : SmoothOfRelativeDimension P.dimension (V.ι ≫ W.hom) := by
        have _ : SmoothOfRelativeDimension P.dimension (Spec.map (W.hom.appLE U V e)) := by
          rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension P.dimension)]
          exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hm
        have _ : SmoothOfRelativeDimension P.dimension (hV.fromSpec ≫ W.hom) := by
          rw [← IsAffineOpen.SpecMap_appLE_fromSpec W.hom hU hV e]
          simpa using smoothOfRelativeDimension_comp P.dimension 0
            (Spec.map (W.hom.appLE U V e)) hU.fromSpec
        exact smoothOfRelativeDimension_of_iso_over hV.isoSpec (by
          rw [hV.isoSpec_hom_fromSpec_assoc]) P.dimension
      let V_L : (pullback W.hom g_L).Opens := pullback.fst W.hom g_L ⁻¹ᵁ V
      have hVL_P : SmoothOfRelativeDimension P.dimension (V_L.ι ≫ pullback.snd W.hom g_L) :=
        MorphismProperty.of_isPullback ((isPullback_morphismRestrict (pullback.fst W.hom g_L)
          V).paste_vert (IsPullback.of_hasPullback W.hom g_L)) hsm_V
      have hVL_d : SmoothOfRelativeDimension d (V_L.ι ≫ pullback.snd W.hom g_L) := by
        simpa [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d)
          (V_L.ι ≫ pullback.snd W.hom g_L))
      have hVL_ne : Nonempty (V_L : Scheme.{0}) := by
        obtain ⟨x, hx1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := g_L) w
          (IsLocalRing.closedPoint L) (hw.trans hpt₀_eq)
        exact ⟨⟨x, show pullback.fst W.hom g_L x ∈ V from hx1.symm ▸ hwV⟩⟩
      have hmd : P.dimension = d := by
        have h1 := @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          L inferInstance (V_L : Scheme.{0}) (V_L.ι ≫ pullback.snd W.hom g_L) hVL_ne
          P.dimension hVL_P
        have h2 := @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          L inferInstance (V_L : Scheme.{0}) (V_L.ι ≫ pullback.snd W.hom g_L) hVL_ne d hVL_d
        exact_mod_cast h1.symm.trans h2
      exact ⟨U, hU, V, hV, hwV, e, hmd ▸ hm⟩
  exact ⟨g, fun h0 ↦ hgp (RingHom.mem_ker.mpr h0), hsm_g⟩


end MainBertiniLift

/-! ### Section 2: Ground Realizations (`ℙ²_ℤ`) and Drop-One Sharpness -/
section GroundWitnessesAndSharpness

/-- Concrete `0`-binder smooth hypersurface pair on `ℙ²_ℤ` cut by the coordinate hyperplane
`X₀ = 0`, with closed subscheme `ℙ¹_ℤ` and affine open complement `D₊(X₀) ≅ 𝔸²_ℤ`. -/
@[expose] def projPlaneIntHyperplanePair : SmoothHypersurfacePair (.of ℤ) :=
  coordHyperplanePair (.of ℤ) 1


/-- **Drop-one sharpness (`d = 0`)**: dropping `hd : 1 ≤ d` fails — `Spec ℚ` over `Spec ℚ` is
smooth projective of relative dimension `0`, yet admits no `SmoothHypersurfacePair` (since any
pair requires `SmoothOfRelativeDimension (closedDim + 1)` with `closedDim + 1 ≥ 1`). -/
theorem dropOne_dimZero_no_smoothHypersurfacePair :
    ∀ P : SmoothHypersurfacePair (.of ℚ), P.ambient = Over.mk (𝟙 (Spec (.of ℚ))) →
      ¬ IsSmoothHypersurfacePair P := by
  intro P hP hsm
  have h1 : SmoothOfRelativeDimension (P.closedDim + 1) (𝟙 (Spec (.of ℚ))) := by
    have := hsm.2.2.2.1; rw [hP] at this; exact this
  have hdim := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
    (𝟙 (Spec (.of ℚ))) (P.closedDim + 1)).mp h1).2 (IsLocalRing.closedPoint ℚ) isClosed_singleton
  have hstalk : ringKrullDim ((Spec (.of ℚ)).presheaf.stalk (IsLocalRing.closedPoint ℚ)) = 0 := by
    let e := (Spec.stalkIso (.of ℚ) (IsLocalRing.closedPoint ℚ)).commRingCatIsoToRingEquiv
    let eLoc : ℚ ≃ₐ[ℚ] Localization.AtPrime (IsLocalRing.closedPoint ℚ).asIdeal :=
      IsLocalization.atUnits ℚ (IsLocalRing.closedPoint ℚ).asIdeal.primeCompl
        fun x hx ↦ IsUnit.mk0 x (fun h0 ↦ hx (h0.symm ▸ Ideal.zero_mem _))
    rw [ringKrullDim_eq_of_ringEquiv (e.trans eLoc.toRingEquiv.symm),
      ringKrullDim_eq_zero_of_field ℚ]
  rw [hstalk] at hdim
  have : (0 : ℕ) = P.closedDim + 1 := by exact_mod_cast hdim
  omega


/-- **Drop-one sharpness (singular quadric `Q = X₀ X₁` on `ℙ²_ℚ`)**: dropping the Bertini
smoothness condition fails — the reducible quadric `X₀ X₁` cuts out a closed subscheme of `ℙ²_ℚ`
that is NOT `SmoothOfRelativeDimension 1` over `Spec ℚ` (its stalk at `[0 : 0 : 1]` is not a domain,
hence not a regular local ring). -/
theorem dropOne_singularQuadric_not_smooth :
    let Q : MvPolynomial (Fin 3) ℚ := X 0 * X 1
    let hQ : Q.IsHomogeneous 2 := (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
    ¬ SmoothOfRelativeDimension 1
      (projHypersurfaceSectionProj (𝟙 (projSpace ℚ 2)) Q hQ ≫ (projSpace ℚ 2 ↘ Spec (.of ℚ))) := by
  intro Q hQ hsm
  let j := projHypersurfaceSectionProj (𝟙 (projSpace ℚ 2)) Q hQ
  let U : (projSpace ℚ 2).Opens := Proj.basicOpen (projSpaceGraded ℚ 2) (X 2)
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen (projSpaceGraded ℚ 2) (X 2)
    (X_mem_projSpaceGraded ℚ 2 2) one_pos
  obtain ⟨e_sl, he_sl⟩ := hypersurfaceSection_chart_iso (𝟙 (projSpace ℚ 2)) Q hQ 2 U hU le_rfl
  let f : Γ(projSpace ℚ 2, U) := chartCoordRingHom (𝟙 (projSpace ℚ 2)) 2 U le_rfl
    (TauCeti.dehomogenize 2 Q)
  let ePoly : CommRingCat.of (MvPolynomial (Fin 2) ℚ) ≅ Γ(projSpace ℚ 2, U) :=
    (Scheme.Spec.preimageIso (hU.isoSpec.symm ≪≫ projSpaceChartIso ℚ 2 2)).unop
  have hePoly_map : Spec.map ePoly.hom = hU.isoSpec.inv ≫ (projSpaceChartIso ℚ 2 2).hom := by
    simpa [ePoly] using Scheme.Spec.map_preimage (hU.isoSpec.symm ≪≫ projSpaceChartIso ℚ 2 2).hom
  have hePoly_eq : ePoly.hom =
      CommRingCat.ofHom (chartCoordRingHom (𝟙 (projSpace ℚ 2)) 2 U le_rfl) :=
    Spec.map_injective <| by
      rw [hePoly_map, ← cancel_epi hU.isoSpec.hom, Iso.hom_inv_id_assoc,
        SpecMap_chartCoordRingHom (𝟙 (projSpace ℚ 2)) 2 U hU le_rfl,
        ← Category.id_comp (projSpaceChartIso ℚ 2 2).hom]
      congr 1; apply (cancel_mono U.ι).mp
      exact (Category.id_comp U.ι).trans ((Category.comp_id U.ι).symm.trans
        (Scheme.Hom.resLE_comp_ι (𝟙 (projSpace ℚ 2)) (U := U) (V := U) le_rfl).symm)
  let eR : MvPolynomial (Fin 2) ℚ ≃+* Γ(projSpace ℚ 2, U) := ePoly.commRingCatIsoToRingEquiv
  have hf_eq : f = eR (X 0 * X 1) := by
    have hdehom : TauCeti.dehomogenize (2 : Fin 3) Q = X 0 * X 1 := by
      simp [Q, map_mul, TauCeti.dehomogenize_X]; rfl
    dsimp only [f]; rw [hdehom]
    exact (congrArg (fun φ ↦ φ.hom (X 0 * X 1)) hePoly_eq).symm
  let A := MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) ℚ)}
  have hmap_span : Ideal.span {f} =
      Ideal.map eR.toRingHom (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) ℚ)}) := by
    rw [Ideal.map_span, Set.image_singleton]; exact congrArg (fun t ↦ Ideal.span {t}) hf_eq
  let eA : A ≃+* (Γ(projSpace ℚ 2, U) ⧸ Ideal.span {f}) :=
    Ideal.quotientEquiv (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) ℚ)}) (Ideal.span {f}) eR
      hmap_span
  let ev0 : A →+* ℚ := Ideal.Quotient.lift _ (MvPolynomial.eval (fun _ ↦ (0 : ℚ))) fun p hp ↦ by
    rw [Ideal.mem_span_singleton] at hp; obtain ⟨q, rfl⟩ := hp; simp
  let m0 : Ideal A := RingHom.ker ev0
  have hm0_max : m0.IsMaximal := RingHom.ker_isMaximal_of_surjective ev0 fun c ↦
    ⟨Ideal.Quotient.mk _ (C c), by
      change MvPolynomial.eval (fun _ ↦ (0 : ℚ)) (C c) = c; exact MvPolynomial.eval_C c⟩
  let ptA : PrimeSpectrum A := ⟨m0, hm0_max.isPrime⟩
  let ptQ : Spec (.of (Γ(projSpace ℚ 2, U) ⧸ Ideal.span {f})) :=
    Spec.map (CommRingCat.ofHom eA.symm.toRingHom) ptA
  have _ : ptQ.asIdeal.IsPrime := ptQ.isPrime
  let x : projHypersurfaceSection (𝟙 (projSpace ℚ 2)) Q hQ := (j ⁻¹ᵁ U).ι (e_sl.inv ptQ)
  have _ : IsRegularLocalRing
      ((projHypersurfaceSection (𝟙 (projSpace ℚ 2)) Q hQ).presheaf.stalk x) := by
    have _ : Smooth (j ≫ (projSpace ℚ 2 ↘ Spec (.of ℚ))) := SmoothOfRelativeDimension.smooth 1 _
    exact isRegularLocalRing_stalk_of_smooth (j ≫ (projSpace ℚ 2 ↘ Spec (.of ℚ))) x
  have hopen_iso : IsIso ((e_sl.inv ≫ (j ⁻¹ᵁ U).ι).stalkMap ptQ) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := e_sl.inv ≫ (j ⁻¹ᵁ U).ι)).mp inferInstance).2 ptQ
  let eStalk : (projHypersurfaceSection (𝟙 (projSpace ℚ 2)) Q hQ).presheaf.stalk x ≅
      CommRingCat.of (Localization.AtPrime m0) :=
    @asIso _ _ _ _ ((e_sl.inv ≫ (j ⁻¹ᵁ U).ι).stalkMap ptQ) hopen_iso ≪≫
      Spec.stalkIso (.of (Γ(projSpace ℚ 2, U) ⧸ Ideal.span {f})) ptQ ≪≫
      (IsLocalization.ringEquivOfRingEquiv (M := ptQ.asIdeal.primeCompl) (T := m0.primeCompl)
        (Localization.AtPrime ptQ.asIdeal) (Localization.AtPrime m0) eA.symm (by
          ext a; constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro ha; exact ⟨eA a, by change eA.symm (eA a) ∉ m0; simpa using ha,
              eA.symm_apply_apply a⟩)).toCommRingCatIso
  have _ : IsRegularLocalRing (Localization.AtPrime m0) :=
    IsRegularLocalRing.of_ringEquiv eStalk.commRingCatIsoToRingEquiv
  have hdom : IsDomain (Localization.AtPrime m0) := TauCeti.IsRegularLocalRing.isDomain
  have hmul0 : algebraMap A (Localization.AtPrime m0) (Ideal.Quotient.mk _ (X 0)) *
      algebraMap A (Localization.AtPrime m0) (Ideal.Quotient.mk _ (X 1)) = 0 := by
    rw [← map_mul, show (Ideal.Quotient.mk _ (X 0) : A) * Ideal.Quotient.mk _ (X 1) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  have hne : ∀ k : Fin 2,
      algebraMap A (Localization.AtPrime m0) (Ideal.Quotient.mk _ (X k)) ≠ 0 := by
    intro k h0
    obtain ⟨⟨s, hs⟩, hsk⟩ := (IsLocalization.map_eq_zero_iff m0.primeCompl _ _).mp h0
    obtain ⟨S, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hS0 : MvPolynomial.eval (fun _ ↦ (0 : ℚ)) S ≠ 0 := hs
    obtain ⟨T, hT⟩ : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ∣ S * X k := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa [map_mul] using hsk
    have hzero (j : Fin 2) (hT' : S * X k = X k * X j * T) : False := by
      have hXk := congrArg (fun P : MvPolynomial (Fin 2) ℚ ↦ P.coeff (Finsupp.single k 1)) hT'
      have hLHS : (S * X k).coeff (Finsupp.single k 1) = S.coeff 0 := by
        rw [mul_comm, MvPolynomial.coeff_X_mul']; simp
      have hRHS : ((X k * X j) * T).coeff (Finsupp.single k 1) = 0 := by
        rw [mul_assoc, MvPolynomial.coeff_X_mul']
        simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
          not_false_eq_true, ↓reduceIte]
        rw [tsub_self, MvPolynomial.coeff_X_mul']; simp
      rw [hLHS, hRHS] at hXk
      exact hS0 (by change MvPolynomial.eval 0 S = 0; rw [MvPolynomial.eval_zero]; exact hXk)
    fin_cases k
    · exact hzero 1 hT
    · exact hzero 0 (by rw [mul_comm (X 0) (X 1)] at hT; exact hT)
  exact (mul_eq_zero.mp hmul0).elim (hne 0) (hne 1)

end GroundWitnessesAndSharpness
end PaperLib.AlgebraicGeometry.Cohomology.Etale
