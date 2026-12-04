module

public import PaperLib.AlgebraicGeometry.Differential.JacobiZariski
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree

import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.KilledByRank
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Iterated Frobenius Kernels and Relative Frobenius Isogenies

For a prime `p` and a scheme `S` with `(p : Γ(S, ⊤)) = 0`, we develop `G[F^n]` and `G[F]` for
`G : Grp (Over S)`, functoriality, fiber squares, `Z`-points, closed-subgroup packaging, universal
homeomorphisms, filtration, base change, smooth isogeny degrees `p ^ (n * d)`, Deligne annihilation
`x ^ (p ^ (n * d)) = 1`, vanishing of differential pullback along `F_{X/S}`, the 4-way étale `TFAE`,
and nontrivial witnesses over `Spec (ZMod p)`.

## Main definitions

* `PaperLib.GroupScheme.iterateFrobeniusKernel`, `PaperLib.GroupScheme.iterateFrobeniusKernelι`,
  `PaperLib.GroupScheme.frobeniusKernel`, `PaperLib.GroupScheme.frobeniusKernelι`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelOneIso`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelMap`,
  `PaperLib.GroupScheme.frobeniusKernelMap`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelLift`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelPointsMulEquiv`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelClosedSubgroup`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelInclusion`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelBaseChangeIso`,
  `PaperLib.GroupScheme.finiteFlatFrobeniusKernel`.

## Main results

* `PaperLib.AlgebraicGeometry.Scheme.Hom.differentialsPullback_relativeFrobenius`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.isZero_differentials_of_isIso_relativeFrobenius`:
  vanishing of differential pullback along relative Frobenius.
* `PaperLib.GroupScheme.isPullback_iterateFrobeniusKernelι`,
  `PaperLib.GroupScheme.exists_comp_iterateFrobeniusKernelι_iff`,
  `PaperLib.GroupScheme.isHomeomorph_unit_iterateFrobeniusKernel`,
  `PaperLib.GroupScheme.range_iterateFrobeniusKernelι_left`,
  `PaperLib.GroupScheme.subsingleton_iterateFrobeniusKernel_of_field`: fiber squares, `Z`-points,
  universal homeomorphism, and filtration/base-change compatibility.
* `PaperLib.GroupScheme.isIsogeny_iterateRelativeFrobeniusGrpHom`,
  `PaperLib.GroupScheme.isogenyOfDegree_iterateRelativeFrobeniusGrpHom`,
  `PaperLib.GroupScheme.finrank_iterateFrobeniusKernel_hom`,
  `PaperLib.GroupScheme.finiteFlatFrobeniusKernel_pow_eq_one`,
  `PaperLib.GroupScheme.iterateFrobeniusKernelι_pow_eq_one`,
  `PaperLib.GroupScheme.etale_groupScheme_frobeniusKernel_tfae`,
  `PaperLib.GroupScheme.etale_iff_isIso_frobeniusKernel_hom`,
  `PaperLib.GroupScheme.etale_iff_smooth_and_isIso_frobeniusKernel_hom`: smooth isogeny degrees,
  Deligne annihilation, and the étale `TFAE` characterization.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., AMS, 2007.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017.
* F. Oort, *Commutative Group Schemes*, Lecture Notes in Math. 15, Springer, 1966.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Springer, 1979.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace PaperLib

namespace AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme.Hom

private lemma universalDerivation_d_pow {X S : Scheme.{u}} (π : X ⟶ S) {U : X.Opens}
    (a : Γ(X, U)) {n : ℕ} (hn : n ≠ 0) :
    π.universalDerivation.d (a ^ n) = (n : Γ(X, U)) • a ^ (n - 1) • π.universalDerivation.d a := by
  induction n with
  | zero => exact absurd rfl hn
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ', π.universalDerivation.d_mul, ih (Nat.succ_ne_zero k), Nat.add_sub_cancel,
        smul_comm a ((k + 1 : ℕ) : Γ(X, U)), smul_smul a (a ^ k), ← pow_succ']
      conv_lhs => rhs; rw [← one_smul Γ(X, U) (a ^ (k + 1) • π.universalDerivation.d a)]
      rw [← add_smul]; push_cast; rfl

/-- For any `π : X ⟶ S` with `(p : Γ(S, ⊤)) = 0`, differential pullback along `F_{X/S}` is `0`. -/
@[simp] theorem differentialsPullback_relativeFrobenius {X S : Scheme.{u}} (π : X ⟶ S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) :
    differentialsPullback (π.relativeFrobenius p hS) (pullback.snd π (S.frobenius p hS)) = 0 := by
  let F := π.relativeFrobenius p hS
  let fstT := pullback.fst π (S.frobenius p hS); let sndT := pullback.snd π (S.frobenius p hS)
  have hpb : IsPullback fstT sndT π (S.frobenius p hS) := IsPullback.of_hasPullback _ _
  have hsq₁ : F ≫ sndT = (F ≫ sndT) ≫ 𝟙 S := (Category.comp_id _).symm
  have hsq : (F ≫ fstT) ≫ π = (F ≫ sndT) ≫ (𝟙 S ≫ S.frobenius p hS) := by
    rw [Category.id_comp, Category.assoc, hpb.w, ← Category.assoc]
  have hp := differentialsBaseChange_paste_horiz hpb.w hsq₁ hsq
  have _ : IsIso (differentialsBaseChange hpb.w) := isIso_differentialsBaseChange hpb
  have _ : IsIso ((Scheme.Modules.pullback F).map (differentialsBaseChange hpb.w)) := inferInstance
  rw [← differentialsPullback_def] at hp
  rw [← cancel_epi ((Scheme.Modules.pullback F).map (differentialsBaseChange hpb.w)),
    Limits.comp_zero, ← hp]
  apply (cancel_epi ((Scheme.Modules.pullbackComp F fstT).inv.app π.differentials)).mp
  rw [Iso.inv_hom_id_app_assoc, Limits.comp_zero]
  have hF := π.relativeFrobenius_fst p hS
  have hsq' : X.frobenius p (Scheme.natCast_eq_zero_of_hom π hS) ≫ π =
      (F ≫ sndT) ≫ (𝟙 S ≫ S.frobenius p hS) := by rw [← hF]; exact hsq
  rw [← differentialsBaseChange_congr_top hF hsq hsq']
  apply (cancel_epi ((Scheme.Modules.pullbackCongr hF).inv.app π.differentials)).mp
  rw [Iso.inv_hom_id_app_assoc, Limits.comp_zero]
  apply pullback_differentials_hom_ext; intro U a
  rw [differentialsBaseChange_app_pullbackSections_d, Scheme.Modules.Hom.zero_app]
  change (F ≫ sndT).universalDerivation.d ((X.frobenius p _).app U a) = 0
  rw [Scheme.Hom.app_eq_appLE, Scheme.frobenius_appLE_apply,
    universalDerivation_d_pow (F ≫ sndT) _ (Fact.out : p.Prime).ne_zero,
    Scheme.natCast_app_eq_zero (Scheme.natCast_eq_zero_of_hom (F ≫ sndT) hS) _, zero_smul]

/-- If `π.relativeFrobenius p hS` is an isomorphism, then `π.differentials` (`Ω_{X/S}`) is zero. -/
theorem isZero_differentials_of_isIso_relativeFrobenius {X S : Scheme.{u}} (π : X ⟶ S)
    (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) [IsIso (π.relativeFrobenius p hS)] :
    IsZero π.differentials := by
  let F := π.relativeFrobenius p hS; let sndT := pullback.snd π (S.frobenius p hS)
  have _ : Etale F := inferInstance; have _ : IsIso (differentialsPullback F sndT) := inferInstance
  have hz : IsZero (F ≫ sndT).differentials := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (differentialsPullback F sndT), Category.comp_id,
      differentialsPullback_relativeFrobenius π p hS, Limits.comp_zero]
  exact hz.of_iso (differentialsCongr (π.relativeFrobenius_snd p hS)).symm

end AlgebraicGeometry.Scheme.Hom

namespace GroupScheme

open TauCeti.GroupScheme

section Helpers

private lemma grp_over_hom_ext {S : Scheme.{u}} {G H : Grp (Over S)} {f g : G ⟶ H}
    (h : f.hom.hom.left = g.hom.hom.left) : f = g := Grp.hom_ext f g (Over.OverMorphism.ext h)

private lemma isIso_grp_iff_isIso_left {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H) :
    IsIso f ↔ IsIso f.hom.hom.left :=
  (isIso_iff_of_reflects_iso f
    (Grp.forget₂Mon (Over S) ⋙ Mon.forget (Over S) ⋙ Over.forget S)).symm

private noncomputable def kernelIsoOfLift {S : Scheme.{u}} {G₁ H₁ G₂ H₂ : Grp (Over S)}
    (f₁ : G₁ ⟶ H₁) (f₂ : G₂ ⟶ H₂) (i₁ : kernel f₁ ⟶ G₂) (i₂ : kernel f₂ ⟶ G₁)
    (w₁ : i₁ ≫ f₂ = 0) (w₂ : i₂ ≫ f₁ = 0)
    (h₁ : kernel.lift f₂ i₁ w₁ ≫ i₂ = kernel.ι f₁)
    (h₂ : kernel.lift f₁ i₂ w₂ ≫ i₁ = kernel.ι f₂) : kernel f₁ ≅ kernel f₂ where
  hom := kernel.lift f₂ i₁ w₁
  inv := kernel.lift f₁ i₂ w₂
  hom_inv_id := (cancel_mono (kernel.ι f₁)).mp (by
    rw [Category.assoc, kernel.lift_ι, h₁, Category.id_comp])
  inv_hom_id := (cancel_mono (kernel.ι f₂)).mp (by
    rw [Category.assoc, kernel.lift_ι, h₂, Category.id_comp])

private noncomputable def overPullbackCongr {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) :
    Over.pullback f₁ ≅ Over.pullback f₂ :=
  NatIso.ofComponents (fun A ↦ Over.isoMk (pullback.congrHom rfl h) (by simp))
    (fun _ ↦ Over.OverMorphism.ext (by apply pullback.hom_ext <;> simp))

private noncomputable def overPullbackCompSymm {X Y Z : Scheme.{u}} (f : Y ⟶ Z) (g : X ⟶ Y) :
    Over.pullback f ⋙ Over.pullback g ≅ Over.pullback (g ≫ f) :=
  NatIso.ofComponents (fun A ↦ Over.isoMk (pullbackLeftPullbackSndIso A.hom f g) (by simp))
    (fun _ ↦ Over.OverMorphism.ext (by apply pullback.hom_ext <;> simp))

private noncomputable def iterateFrobeniusTwistOneGrpIso (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (G : Grp (Over S)) :
    (Over.pullback (S.iterateFrobenius p hS 1)).mapGrp.obj G ≅
      (Over.pullback (S.frobenius p hS)).mapGrp.obj G :=
  (Functor.mapGrpNatIso (overPullbackCongr (S.iterateFrobenius_one hS))).app G

private lemma iterateRelativeFrobeniusGrpHom_one_comp (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (G : Grp (Over S)) :
    Scheme.iterateRelativeFrobeniusGrpHom S p hS 1 G ≫
      (iterateFrobeniusTwistOneGrpIso S p hS G).hom = Scheme.relativeFrobeniusGrpHom S p hS G := by
  apply grp_over_hom_ext; simp only [Grp.comp_hom_hom, Over.comp_left,
    Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left, Scheme.relativeFrobeniusGrpHom_hom_hom_left]
  exact G.X.hom.iterateRelativeFrobenius_one p hS

private noncomputable def iterateFrobeniusTwistAddGrpIso (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (m n : ℕ) (G : Grp (Over S)) :
    (Over.pullback (S.iterateFrobenius p hS n)).mapGrp.obj
        ((Over.pullback (S.iterateFrobenius p hS m)).mapGrp.obj G) ≅
      (Over.pullback (S.iterateFrobenius p hS (m + n))).mapGrp.obj G :=
  (Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (overPullbackCompSymm
    (S.iterateFrobenius p hS m) (S.iterateFrobenius p hS n) ≪≫
      overPullbackCongr ((S.iterateFrobenius_add hS n m).symm.trans (by rw [add_comm])))).app G

private lemma iterateFrobeniusTwistAddGrpIso_hom_left (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (m n : ℕ) (G : Grp (Over S)) :
    (iterateFrobeniusTwistAddGrpIso S p hS m n G).hom.hom.hom.left =
      (G.X.hom.iterateFrobeniusTwistAddIso p hS m n).hom := by
  have h1 : (iterateFrobeniusTwistAddGrpIso S p hS m n G).hom.hom.hom =
      ((overPullbackCompSymm (S.iterateFrobenius p hS m) (S.iterateFrobenius p hS n)).hom.app G.X) ≫
        ((overPullbackCongr ((S.iterateFrobenius_add hS n m).symm.trans
          (by rw [add_comm]))).hom.app G.X) := by
    unfold iterateFrobeniusTwistAddGrpIso
    simp only [NatIso.trans_app, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Grp.comp_hom_hom,
      Functor.mapGrpCompIso_inv_app_hom_hom, Functor.mapGrpNatIso_hom_app_hom_hom,
      NatTrans.comp_app]
    exact Category.id_comp _
  have h2 : (iterateFrobeniusTwistAddGrpIso S p hS m n G).hom.hom.hom.left =
      (pullbackLeftPullbackSndIso G.X.hom (S.iterateFrobenius p hS m)
        (S.iterateFrobenius p hS n)).hom ≫
        (pullback.congrHom rfl
          ((S.iterateFrobenius_add hS n m).symm.trans (by rw [add_comm]))).hom :=
    (congrArg Over.Hom.left h1).trans rfl
  rw [h2]; apply pullback.hom_ext <;> simp

private lemma iterateRelativeFrobeniusGrpHom_add (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (m n : ℕ) (G : Grp (Over S)) :
    Scheme.iterateRelativeFrobeniusGrpHom S p hS (m + n) G =
      Scheme.iterateRelativeFrobeniusGrpHom S p hS m G ≫
        Scheme.iterateRelativeFrobeniusGrpHom S p hS n
          ((Over.pullback (S.iterateFrobenius p hS m)).mapGrp.obj G) ≫
          (iterateFrobeniusTwistAddGrpIso S p hS m n G).hom := by
  apply grp_over_hom_ext; simp only [Grp.comp_hom_hom, Over.comp_left,
    Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left, iterateFrobeniusTwistAddGrpIso_hom_left]
  exact G.X.hom.iterateRelativeFrobenius_add p hS m n

private lemma iterateRelativeFrobeniusGrpHom_naturality (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) {G H : Grp (Over S)} (φ : G ⟶ H) :
    Scheme.iterateRelativeFrobeniusGrpHom S p hS n G ≫
        (Over.pullback (S.iterateFrobenius p hS n)).mapGrp.map φ =
      φ ≫ Scheme.iterateRelativeFrobeniusGrpHom S p hS n H := by
  apply grp_over_hom_ext
  have hL : (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G ≫
      (Over.pullback (S.iterateFrobenius p hS n)).mapGrp.map φ).hom.hom.left =
      G.X.hom.iterateRelativeFrobenius p hS n ≫
        ((Over.pullback (S.iterateFrobenius p hS n)).map φ.hom.hom).left := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    exact congrArg₂ _ (Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left S p hS n G) rfl
  have hR : (φ ≫ Scheme.iterateRelativeFrobeniusGrpHom S p hS n H).hom.hom.left =
      φ.hom.hom.left ≫ H.X.hom.iterateRelativeFrobenius p hS n := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    exact congrArg _ (Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left S p hS n H)
  refine hL.trans (Eq.trans ?_ hR.symm); apply pullback.hom_ext
  · simp [Scheme.iterateFrobenius_naturality _ (Scheme.natCast_eq_zero_of_hom H.X.hom hS)
      φ.hom.hom.left n]
  · simp [Over.w φ.hom.hom]

private lemma relativeFrobeniusGrpHom_naturality (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) {G H : Grp (Over S)} (φ : G ⟶ H) :
    Scheme.relativeFrobeniusGrpHom S p hS G ≫ (Over.pullback (S.frobenius p hS)).mapGrp.map φ =
      φ ≫ Scheme.relativeFrobeniusGrpHom S p hS H := by
  have hcomm : (iterateFrobeniusTwistOneGrpIso S p hS G).hom ≫
      (Over.pullback (S.frobenius p hS)).mapGrp.map φ =
      (Over.pullback (S.iterateFrobenius p hS 1)).mapGrp.map φ ≫
        (iterateFrobeniusTwistOneGrpIso S p hS H).hom :=
    ((Functor.mapGrpNatIso (overPullbackCongr (S.iterateFrobenius_one hS))).hom.naturality φ).symm
  rw [← iterateRelativeFrobeniusGrpHom_one_comp S p hS G,
    ← iterateRelativeFrobeniusGrpHom_one_comp S p hS H, Category.assoc, hcomm, ← Category.assoc,
    iterateRelativeFrobeniusGrpHom_naturality, Category.assoc]

private noncomputable def iterateFrobeniusTwistBaseChangeGrpIso {S T : Scheme.{u}} (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (f : T ⟶ S) (n : ℕ) (G : Grp (Over S)) :
    (Over.pullback f).mapGrp.obj ((Over.pullback (S.iterateFrobenius p hS n)).mapGrp.obj G) ≅
      (Over.pullback (T.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom f hS) n)).mapGrp.obj
        ((Over.pullback f).mapGrp.obj G) :=
  (Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (overPullbackCompSymm
    (S.iterateFrobenius p hS n) f ≪≫ overPullbackCongr
      (Scheme.iterateFrobenius_naturality _ hS f n).symm ≪≫ (overPullbackCompSymm f
        (T.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom f hS) n)).symm) ≪≫
    Functor.mapGrpCompIso).app G

private lemma pullback_mapGrp_iterateRelativeFrobeniusGrpHom_comp {S T : Scheme.{u}} (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0) (f : T ⟶ S) (n : ℕ) (G : Grp (Over S)) :
    (Over.pullback f).mapGrp.map (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) ≫
        (iterateFrobeniusTwistBaseChangeGrpIso p hS f n G).hom =
      Scheme.iterateRelativeFrobeniusGrpHom T p (Scheme.natCast_eq_zero_of_hom f hS) n
        ((Over.pullback f).mapGrp.obj G) := by
  apply grp_over_hom_ext
  have h1 : (iterateFrobeniusTwistBaseChangeGrpIso p hS f n G).hom.hom.hom =
      ((overPullbackCompSymm (S.iterateFrobenius p hS n) f).hom.app G.X) ≫
        ((overPullbackCongr (Scheme.iterateFrobenius_naturality _ hS f n).symm).hom.app G.X) ≫
        ((overPullbackCompSymm f
          (T.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom f hS) n)).inv.app G.X) := by
    unfold iterateFrobeniusTwistBaseChangeGrpIso
    simp only [NatIso.trans_app, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Grp.comp_hom_hom,
      Functor.mapGrpCompIso_inv_app_hom_hom, Functor.mapGrpCompIso_hom_app_hom_hom,
      Functor.mapGrpNatIso_hom_app_hom_hom, NatTrans.comp_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hmap_left : ((Over.pullback f).mapGrp.map
      (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G)).hom.hom.left =
      ((Over.pullback f).map (Over.homMk (G.X.hom.iterateRelativeFrobenius p hS n)
        (G.X.hom.iterateRelativeFrobenius_snd p hS n) :
          G.X ⟶ Over.mk (pullback.snd G.X.hom (S.iterateFrobenius p hS n)))).left :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans ((congrArg (pullback.fst G.X.hom f ≫ ·)
      (Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left S p hS n G)).trans
        (pullback.lift_fst _ _ _).symm))
      ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)
  have hL : ((Over.pullback f).mapGrp.map (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) ≫
      (iterateFrobeniusTwistBaseChangeGrpIso p hS f n G).hom).hom.hom.left =
      ((Over.pullback f).map (Over.homMk (G.X.hom.iterateRelativeFrobenius p hS n)
        (G.X.hom.iterateRelativeFrobenius_snd p hS n) :
          G.X ⟶ Over.mk (pullback.snd G.X.hom (S.iterateFrobenius p hS n)))).left ≫
        (pullbackLeftPullbackSndIso G.X.hom (S.iterateFrobenius p hS n) f).hom ≫
        (pullback.congrHom rfl (Scheme.iterateFrobenius_naturality _ hS f n).symm).hom ≫
        (pullbackLeftPullbackSndIso G.X.hom f
          (T.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom f hS) n)).inv := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    exact congrArg₂ CategoryStruct.comp hmap_left ((congrArg Over.Hom.left h1).trans rfl)
  have hR : (Scheme.iterateRelativeFrobeniusGrpHom T p (Scheme.natCast_eq_zero_of_hom f hS) n
      ((Over.pullback f).mapGrp.obj G)).hom.hom.left =
      (pullback.snd G.X.hom f).iterateRelativeFrobenius p
        (Scheme.natCast_eq_zero_of_hom f hS) n :=
    Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left T p _ n _
  refine hL.trans (Eq.trans ?_ hR.symm); apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [Scheme.iterateFrobenius_naturality _ (Scheme.natCast_eq_zero_of_hom G.X.hom hS)
        (pullback.fst G.X.hom f) n]
    · simp [pullback.condition, Scheme.iterateFrobenius_naturality _
        (Scheme.natCast_eq_zero_of_hom f hS) (pullback.snd G.X.hom f) n]
  · simp

end Helpers

/-! ### Part 1: Iterated Frobenius kernels and first Frobenius kernel -/

section Defs

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The `n`-th Frobenius kernel `G[F^n] := ker(F^n_{G/S} : G ⟶ G^{(p^n)})` in `Grp (Over S)`. -/
@[expose] noncomputable def iterateFrobeniusKernel (n : ℕ) (G : Grp (Over S)) : Grp (Over S) :=
  kernel (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G)

/-- Unfolding equation identifying `iterateFrobeniusKernel` with the kernel of
`Scheme.iterateRelativeFrobeniusGrpHom`. -/
theorem iterateFrobeniusKernel_def (n : ℕ) (G : Grp (Over S)) :
    iterateFrobeniusKernel S p hS n G =
      kernel (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) := rfl

/-- The canonical subgroup-scheme inclusion `j_{G, n} : G[F^n] ⟶ G` in `Grp (Over S)`. -/
@[expose] noncomputable def iterateFrobeniusKernelι (n : ℕ) (G : Grp (Over S)) :
    iterateFrobeniusKernel S p hS n G ⟶ G := kernel.ι _

/-- Unfolding equation identifying `iterateFrobeniusKernelι` with `kernel.ι` of
`Scheme.iterateRelativeFrobeniusGrpHom`. -/
theorem iterateFrobeniusKernelι_def (n : ℕ) (G : Grp (Over S)) :
    iterateFrobeniusKernelι S p hS n G =
      kernel.ι (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) := rfl

/-- `iterateFrobeniusKernelι` is a monomorphism in `Grp (Over S)`. -/
instance instMonoIterateFrobeniusKernelι (n : ℕ) (G : Grp (Over S)) :
    Mono (iterateFrobeniusKernelι S p hS n G) := inferInstanceAs (Mono (kernel.ι _))

/-- `(iterateFrobeniusKernelι S p hS n G).hom.hom` is a monomorphism in `Over S`. -/
instance instMonoIterateFrobeniusKernelιHom (n : ℕ) (G : Grp (Over S)) :
    Mono (iterateFrobeniusKernelι S p hS n G).hom.hom := mono_kernel_ι_hom _

/-- Composing `iterateFrobeniusKernelι` with `Scheme.iterateRelativeFrobeniusGrpHom` is zero in
`Grp (Over S)`. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelι_comp_grpHom (n : ℕ) (G : Grp (Over S)) :
    iterateFrobeniusKernelι S p hS n G ≫
      Scheme.iterateRelativeFrobeniusGrpHom S p hS n G = 0 := kernel.condition _

/-- Composing `(iterateFrobeniusKernelι).hom.hom` with `(iterateRelativeFrobeniusGrpHom).hom.hom`
is the trivial morphism `1` in `Over S`. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelι_comp_hom (n : ℕ) (G : Grp (Over S)) :
    (iterateFrobeniusKernelι S p hS n G).hom.hom ≫
      (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom = 1 := kernel_ι_comp_hom _

/-- The first Frobenius kernel `G[F] := ker(F_{G/S} : G ⟶ G^{(p)})` in `Grp (Over S)`. -/
@[expose] noncomputable def frobeniusKernel (G : Grp (Over S)) : Grp (Over S) :=
  kernel (Scheme.relativeFrobeniusGrpHom S p hS G)

/-- Unfolding equation identifying `frobeniusKernel` with the kernel of
`Scheme.relativeFrobeniusGrpHom`. -/
theorem frobeniusKernel_def (G : Grp (Over S)) :
    frobeniusKernel S p hS G = kernel (Scheme.relativeFrobeniusGrpHom S p hS G) := rfl

/-- The canonical subgroup-scheme inclusion `G[F] ⟶ G` in `Grp (Over S)`. -/
@[expose] noncomputable def frobeniusKernelι (G : Grp (Over S)) : frobeniusKernel S p hS G ⟶ G :=
  kernel.ι _

/-- Unfolding equation identifying `frobeniusKernelι` with `kernel.ι` of
`Scheme.relativeFrobeniusGrpHom`. -/
theorem frobeniusKernelι_def (G : Grp (Over S)) :
    frobeniusKernelι S p hS G = kernel.ι (Scheme.relativeFrobeniusGrpHom S p hS G) := rfl

/-- `frobeniusKernelι` is a monomorphism in `Grp (Over S)`. -/
instance instMonoFrobeniusKernelι (G : Grp (Over S)) : Mono (frobeniusKernelι S p hS G) :=
  inferInstanceAs (Mono (kernel.ι (Scheme.relativeFrobeniusGrpHom S p hS G)))

/-- `(frobeniusKernelι S p hS G).hom.hom` is a monomorphism in `Over S`. -/
instance instMonoFrobeniusKernelιHom (G : Grp (Over S)) :
    Mono (frobeniusKernelι S p hS G).hom.hom := mono_kernel_ι_hom _

/-- Composing `frobeniusKernelι` with `Scheme.relativeFrobeniusGrpHom` is zero in
`Grp (Over S)`. -/
@[reassoc (attr := simp)] theorem frobeniusKernelι_comp_grpHom (G : Grp (Over S)) :
    frobeniusKernelι S p hS G ≫ Scheme.relativeFrobeniusGrpHom S p hS G = 0 := kernel.condition _

/-- Composing `(frobeniusKernelι).hom.hom` with `(relativeFrobeniusGrpHom).hom.hom` is the trivial
morphism `1` in `Over S`. -/
@[reassoc (attr := simp)] theorem frobeniusKernelι_comp_hom (G : Grp (Over S)) :
    (frobeniusKernelι S p hS G).hom.hom ≫
      (Scheme.relativeFrobeniusGrpHom S p hS G).hom.hom = 1 := kernel_ι_comp_hom _

/-- Canonical isomorphism `G[F^1] ≅ G[F]` over `G`. -/
noncomputable def iterateFrobeniusKernelOneIso (G : Grp (Over S)) :
    iterateFrobeniusKernel S p hS 1 G ≅ frobeniusKernel S p hS G :=
  kernelIsoOfLift (Scheme.iterateRelativeFrobeniusGrpHom S p hS 1 G)
    (Scheme.relativeFrobeniusGrpHom S p hS G) (kernel.ι _) (kernel.ι _)
    (by rw [← iterateRelativeFrobeniusGrpHom_one_comp S p hS G, kernel.condition_assoc,
      Limits.zero_comp])
    (by rw [← cancel_mono (iterateFrobeniusTwistOneGrpIso S p hS G).hom, Category.assoc,
      Limits.zero_comp, iterateRelativeFrobeniusGrpHom_one_comp, kernel.condition])
    (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _)

/-- Forward morphism of `iterateFrobeniusKernelOneIso` commutes with the inclusions into `G`. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelOneIso_hom_comp_ι (G : Grp (Over S)) :
    (iterateFrobeniusKernelOneIso S p hS G).hom ≫ frobeniusKernelι S p hS G =
      iterateFrobeniusKernelι S p hS 1 G := kernel.lift_ι _ _ _

/-- Inverse morphism of `iterateFrobeniusKernelOneIso` commutes with the inclusions into `G`. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelOneIso_inv_comp_ι (G : Grp (Over S)) :
    (iterateFrobeniusKernelOneIso S p hS G).inv ≫ iterateFrobeniusKernelι S p hS 1 G =
      frobeniusKernelι S p hS G := kernel.lift_ι _ _ _

/-- Functorial restriction `φ[F^n] : G[F^n] ⟶ H[F^n]` of `φ : G ⟶ H` in `Grp (Over S)`. -/
noncomputable def iterateFrobeniusKernelMap (n : ℕ) {G H : Grp (Over S)} (φ : G ⟶ H) :
    iterateFrobeniusKernel S p hS n G ⟶ iterateFrobeniusKernel S p hS n H :=
  kernel.map _ _ φ ((Over.pullback (S.iterateFrobenius p hS n)).mapGrp.map φ)
    (iterateRelativeFrobeniusGrpHom_naturality S p hS n φ)

/-- `iterateFrobeniusKernelMap` intertwines the canonical Frobenius-kernel inclusions. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelMap_ι (n : ℕ) {G H : Grp (Over S)}
    (φ : G ⟶ H) : iterateFrobeniusKernelMap S p hS n φ ≫ iterateFrobeniusKernelι S p hS n H =
      iterateFrobeniusKernelι S p hS n G ≫ φ := kernel.lift_ι _ _ _

/-- `iterateFrobeniusKernelMap` preserves identity homomorphisms. -/
@[simp] theorem iterateFrobeniusKernelMap_id (n : ℕ) (G : Grp (Over S)) :
    iterateFrobeniusKernelMap S p hS n (𝟙 G) = 𝟙 (iterateFrobeniusKernel S p hS n G) :=
  (cancel_mono (iterateFrobeniusKernelι S p hS n G)).mp (by simp)

/-- `iterateFrobeniusKernelMap` preserves composition of group-scheme homomorphisms. -/
@[simp] theorem iterateFrobeniusKernelMap_comp (n : ℕ) {G H K : Grp (Over S)} (φ : G ⟶ H)
    (ψ : H ⟶ K) : iterateFrobeniusKernelMap S p hS n (φ ≫ ψ) =
      iterateFrobeniusKernelMap S p hS n φ ≫ iterateFrobeniusKernelMap S p hS n ψ :=
  (cancel_mono (iterateFrobeniusKernelι S p hS n K)).mp (by simp)

/-- Functorial restriction `φ[F] : G[F] ⟶ H[F]` of `φ : G ⟶ H` in `Grp (Over S)`. -/
noncomputable def frobeniusKernelMap {G H : Grp (Over S)} (φ : G ⟶ H) :
    frobeniusKernel S p hS G ⟶ frobeniusKernel S p hS H :=
  kernel.map _ _ φ ((Over.pullback (S.frobenius p hS)).mapGrp.map φ)
    (relativeFrobeniusGrpHom_naturality S p hS φ)

/-- `frobeniusKernelMap` intertwines the first Frobenius-kernel inclusions. -/
@[reassoc (attr := simp)] theorem frobeniusKernelMap_ι {G H : Grp (Over S)} (φ : G ⟶ H) :
    frobeniusKernelMap S p hS φ ≫ frobeniusKernelι S p hS H =
      frobeniusKernelι S p hS G ≫ φ := kernel.lift_ι _ _ _

/-- `frobeniusKernelMap` preserves identity homomorphisms. -/
@[simp] theorem frobeniusKernelMap_id (G : Grp (Over S)) :
    frobeniusKernelMap S p hS (𝟙 G) = 𝟙 (frobeniusKernel S p hS G) :=
  (cancel_mono (frobeniusKernelι S p hS G)).mp (by simp)

/-- `frobeniusKernelMap` preserves composition of group-scheme homomorphisms. -/
@[simp] theorem frobeniusKernelMap_comp {G H K : Grp (Over S)} (φ : G ⟶ H) (ψ : H ⟶ K) :
    frobeniusKernelMap S p hS (φ ≫ ψ) = frobeniusKernelMap S p hS φ ≫ frobeniusKernelMap S p hS ψ :=
  (cancel_mono (frobeniusKernelι S p hS K)).mp (by simp)

end Defs

/-! ### Part 2: Fiber square, points, closedness, topology, filtration, and base change -/

section Properties

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- In `Over S`, `G[F^n]` is the fiber of `F^n_{G/S} : G ⟶ G^{(p^n)}` over `η[G^{(p^n)}.X]`. -/
theorem isPullback_iterateFrobeniusKernelι (n : ℕ) (G : Grp (Over S)) :
    IsPullback (iterateFrobeniusKernelι S p hS n G).hom.hom
      (toUnit (iterateFrobeniusKernel S p hS n G).X)
      (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom
      η[((Over.pullback (S.iterateFrobenius p hS n)).mapGrp.obj G).X] := isPullback_kernel_hom _

/-- `(G[F^n], π_{G[F^n]})` is the pullback of `F^n_{G/S}` along `η[G^{(p^n)}.X].left`. -/
theorem isPullback_iterateFrobeniusKernelι_left (n : ℕ) (G : Grp (Over S)) :
    IsPullback (iterateFrobeniusKernelι S p hS n G).hom.hom.left
      (iterateFrobeniusKernel S p hS n G).X.hom (G.X.hom.iterateRelativeFrobenius p hS n)
      η[((Over.pullback (S.iterateFrobenius p hS n)).mapGrp.obj G).X].left := by
  rw [← Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left]
  exact isPullback_kernel_left _

/-- Two `Z`-valued points of `G[F^n]` agree as soon as their images in `G` agree. -/
theorem iterateFrobeniusKernel_hom_ext {n : ℕ} {G : Grp (Over S)} {Z : Over S}
    {y₁ y₂ : Z ⟶ (iterateFrobeniusKernel S p hS n G).X}
    (h : y₁ ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom =
      y₂ ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom) : y₁ = y₂ := (cancel_mono _).mp h

/-- Lift a `Z`-valued point `x : Z ⟶ G.X` killed by `F^n_{G/S}` to `(G[F^n]).X`. -/
@[expose] noncomputable def iterateFrobeniusKernelLift {n : ℕ} {G : Grp (Over S)} {Z : Over S}
    (x : Z ⟶ G.X) (hx : x ≫ (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom = 1) :
    Z ⟶ (iterateFrobeniusKernel S p hS n G).X := kernelLift x hx

/-- Unfolding equation identifying `iterateFrobeniusKernelLift` with `kernelLift`. -/
theorem iterateFrobeniusKernelLift_def {n : ℕ} {G : Grp (Over S)} {Z : Over S} (x : Z ⟶ G.X)
    (hx : x ≫ (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom = 1) :
    iterateFrobeniusKernelLift S p hS x hx = kernelLift x hx := rfl

/-- Postcomposing `iterateFrobeniusKernelLift` with the kernel inclusion recovers `x`. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelLift_ι {n : ℕ} {G : Grp (Over S)}
    {Z : Over S} (x : Z ⟶ G.X)
    (hx : x ≫ (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom = 1) :
    iterateFrobeniusKernelLift S p hS x hx ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom = x :=
  kernelLift_ι x hx

/-- `x : Z ⟶ G.X` factors through `G[F^n]` iff `F^n_{G/S}` kills `x`. -/
theorem exists_comp_iterateFrobeniusKernelι_iff {n : ℕ} {G : Grp (Over S)} {Z : Over S}
    (x : Z ⟶ G.X) : (∃ y : Z ⟶ (iterateFrobeniusKernel S p hS n G).X,
        y ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom = x) ↔
      x ≫ (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom = 1 :=
  ⟨by rintro ⟨y, rfl⟩; rw [Category.assoc, iterateFrobeniusKernelι_comp_hom, MonObj.comp_one],
    fun hx ↦ ⟨iterateFrobeniusKernelLift S p hS x hx, iterateFrobeniusKernelLift_ι S p hS x hx⟩⟩

/-- Group isomorphism identifying `Z`-valued points of `G[F^n]` with `ker(F^n_{G/S}(Z))`. -/
@[expose] noncomputable def iterateFrobeniusKernelPointsMulEquiv (n : ℕ) (G : Grp (Over S))
    (Z : Over S) : (Z ⟶ (iterateFrobeniusKernel S p hS n G).X) ≃*
      (IsMonHom.monoidHom (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom Z).ker :=
  kernelPointsMulEquiv (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) Z

/-- Unfolding equation identifying `iterateFrobeniusKernelPointsMulEquiv` with
`kernelPointsMulEquiv`. -/
theorem iterateFrobeniusKernelPointsMulEquiv_def (n : ℕ) (G : Grp (Over S)) (Z : Over S) :
    iterateFrobeniusKernelPointsMulEquiv S p hS n G Z =
      kernelPointsMulEquiv (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) Z := rfl

/-- Underlying `Z`-point of `iterateFrobeniusKernelPointsMulEquiv S p hS n G Z y` is
`y ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom`. -/
@[simp] theorem coe_iterateFrobeniusKernelPointsMulEquiv_apply (n : ℕ) (G : Grp (Over S))
    (Z : Over S) (y : Z ⟶ (iterateFrobeniusKernel S p hS n G).X) :
    (iterateFrobeniusKernelPointsMulEquiv S p hS n G Z y : Z ⟶ G.X) =
      y ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom := coe_kernelPointsMulEquiv_apply _ Z y

/-- Postcomposing `(iterateFrobeniusKernelPointsMulEquiv S p hS n G Z).symm x` with the kernel
inclusion recovers `x.1`. -/
@[simp] theorem iterateFrobeniusKernelPointsMulEquiv_symm_apply_ι (n : ℕ) (G : Grp (Over S))
    (Z : Over S)
    (x : (IsMonHom.monoidHom (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom Z).ker) :
    (iterateFrobeniusKernelPointsMulEquiv S p hS n G Z).symm x ≫
      (iterateFrobeniusKernelι S p hS n G).hom.hom = x.1 := kernelPointsMulEquiv_symm_apply_ι _ Z x

/-- On `Z`-valued points (`Z : Over S`), the subgroup of `G(Z)` cut out by `G[F^n](Z)` is normal. -/
scoped instance normal_ker_iterateRelativeFrobeniusGrpHom (n : ℕ) (G : Grp (Over S))
    (Z : Over S) :
    (IsMonHom.monoidHom (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom Z).ker.Normal :=
  MonoidHom.normal_ker _

/-- When `G` is commutative (`[IsCommMonObj G.X]`), `G[F^n]` is commutative. -/
instance instIsCommMonObjIterateFrobeniusKernel (n : ℕ) (G : Grp (Over S)) [IsCommMonObj G.X] :
    IsCommMonObj (iterateFrobeniusKernel S p hS n G).X := isCommMonObj_kernel _

/-- When `G` is commutative (`[IsCommMonObj G.X]`), `G[F]` is commutative. -/
instance instIsCommMonObjFrobeniusKernel (G : Grp (Over S)) [IsCommMonObj G.X] :
    IsCommMonObj (frobeniusKernel S p hS G).X := isCommMonObj_kernel _

/-- When `G ⟶ S` is separated, `j_{G, n} : G[F^n] ↪ G` is a closed immersion of schemes. -/
instance instIsClosedImmersionIterateFrobeniusKernelι (n : ℕ) (G : Grp (Over S))
    [IsSeparated G.X.hom] :
    IsClosedImmersion (iterateFrobeniusKernelι S p hS n G).hom.hom.left := by
  let H := (Over.pullback (S.iterateFrobenius p hS n)).mapGrp.obj G
  have _ : IsSeparated H.X.hom :=
    inferInstanceAs (IsSeparated (pullback.snd G.X.hom (S.iterateFrobenius p hS n)))
  exact MorphismProperty.of_isPullback (isPullback_iterateFrobeniusKernelι_left S p hS n G).flip
    (η[H.X].left.isClosedImmersion_of_comp_eq_id (Over.w η[H.X]))

/-- When `G ⟶ S` is separated, `G[F] ↪ G` is a closed immersion of schemes. -/
instance instIsClosedImmersionFrobeniusKernelι (G : Grp (Over S)) [IsSeparated G.X.hom] :
    IsClosedImmersion (frobeniusKernelι S p hS G).hom.hom.left := by
  let H := (Over.pullback (S.frobenius p hS)).mapGrp.obj G
  have _ : IsSeparated H.X.hom :=
    inferInstanceAs (IsSeparated (pullback.snd G.X.hom (S.frobenius p hS)))
  exact MorphismProperty.of_isPullback
    (isPullback_kernel_left (Scheme.relativeFrobeniusGrpHom S p hS G)).flip
    (η[H.X].left.isClosedImmersion_of_comp_eq_id (Over.w η[H.X]))

/-- Packaging of `G[F^n]` as a `TauCeti.ClosedSubgroupScheme G` when `G ⟶ S` is separated. -/
@[expose] noncomputable def iterateFrobeniusKernelClosedSubgroup (n : ℕ) (G : Grp (Over S))
    [IsSeparated G.X.hom] : TauCeti.ClosedSubgroupScheme G :=
  TauCeti.ClosedSubgroupScheme.mk (iterateFrobeniusKernelι S p hS n G)

/-- Unfolding equation identifying `iterateFrobeniusKernelClosedSubgroup` with
`TauCeti.ClosedSubgroupScheme.mk (iterateFrobeniusKernelι S p hS n G)`. -/
theorem iterateFrobeniusKernelClosedSubgroup_def (n : ℕ) (G : Grp (Over S)) [IsSeparated G.X.hom] :
    iterateFrobeniusKernelClosedSubgroup S p hS n G =
      TauCeti.ClosedSubgroupScheme.mk (iterateFrobeniusKernelι S p hS n G) := rfl

/-- Underlying subobject of `iterateFrobeniusKernelClosedSubgroup` is `Subobject.mk` of
`iterateFrobeniusKernelι`. -/
@[simp] theorem coe_iterateFrobeniusKernelClosedSubgroup (n : ℕ) (G : Grp (Over S))
    [IsSeparated G.X.hom] : (iterateFrobeniusKernelClosedSubgroup S p hS n G).1 =
      Subobject.mk (iterateFrobeniusKernelι S p hS n G) := TauCeti.ClosedSubgroupScheme.coe_mk _

/-- Unconditionally, `(G[F^n]).X.hom : (G[F^n]).X.left ⟶ S` is a universal homeomorphism. -/
instance instIsUniversalHomeomorphismIterateFrobeniusKernelHom (n : ℕ) (G : Grp (Over S)) :
    IsUniversalHomeomorphism (iterateFrobeniusKernel S p hS n G).X.hom :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsUniversalHomeomorphism.{u})
    (isPullback_iterateFrobeniusKernelι_left S p hS n G)
    (Scheme.Hom.isUniversalHomeomorphism_iterateRelativeFrobenius G.X.hom p hS n)

/-- Unconditionally, `(G[F]).X.hom : (G[F]).X.left ⟶ S` is a universal homeomorphism. -/
instance instIsUniversalHomeomorphismFrobeniusKernelHom (G : Grp (Over S)) :
    IsUniversalHomeomorphism (frobeniusKernel S p hS G).X.hom := by
  have hpb := isPullback_kernel_left (Scheme.relativeFrobeniusGrpHom S p hS G)
  rw [Scheme.relativeFrobeniusGrpHom_hom_hom_left] at hpb
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsUniversalHomeomorphism.{u})
    hpb (Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius G.X.hom p hS)

/-- The unit section `η[(G[F^n]).X].left : S ⟶ (G[F^n]).X.left` is a topological homeomorphism. -/
theorem isHomeomorph_unit_iterateFrobeniusKernel (n : ℕ) (G : Grp (Over S)) :
    IsHomeomorph η[(iterateFrobeniusKernel S p hS n G).X].left := by
  let K := iterateFrobeniusKernel S p hS n G
  have hUH : IsHomeomorph K.X.hom := IsUniversalHomeomorphism.isHomeomorph K.X.hom
  refine isHomeomorph_iff_exists_inverse.mpr ⟨η[K.X].left.continuous, K.X.hom,
    fun _ ↦ by rw [← Scheme.Hom.comp_apply, Over.w η[K.X]]; rfl,
    fun _ ↦ hUH.injective (by rw [← Scheme.Hom.comp_apply η[K.X].left K.X.hom, Over.w η[K.X]]; rfl),
    K.X.hom.continuous⟩

/-- Topological support over the identity: `Set.range j_{G, n} = Set.range η[G.X].left`. -/
theorem range_iterateFrobeniusKernelι_left (n : ℕ) (G : Grp (Over S)) :
    Set.range (iterateFrobeniusKernelι S p hS n G).hom.hom.left = Set.range η[G.X].left := by
  let K := iterateFrobeniusKernel S p hS n G
  have hj_one : η[K.X].left ≫ (iterateFrobeniusKernelι S p hS n G).hom.hom.left = η[G.X].left := by
    rw [← Over.comp_left, IsMonHom.one_hom]
  have hUH : IsHomeomorph K.X.hom := IsUniversalHomeomorphism.isHomeomorph K.X.hom
  ext x; refine ⟨?_, fun ⟨s, hs⟩ ↦ ⟨η[K.X].left s, by rw [← hs, ← Scheme.Hom.comp_apply, hj_one]⟩⟩
  rintro ⟨y, rfl⟩; refine ⟨K.X.hom y, ?_⟩; rw [← hj_one, Scheme.Hom.comp_apply]
  exact congrArg _ (hUH.injective
    (by rw [← Scheme.Hom.comp_apply η[K.X].left K.X.hom, Over.w η[K.X]]; rfl))

/-- At `n = 0`, `iterateRelativeFrobeniusGrpHom S p hS 0 G` is an isomorphism in `Grp (Over S)`. -/
scoped instance isIso_iterateRelativeFrobeniusGrpHom_zero (G : Grp (Over S)) :
    IsIso (Scheme.iterateRelativeFrobeniusGrpHom S p hS 0 G) := by
  exact (isIso_grp_iff_isIso_left _).mpr (by
    rw [Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left]
    have hiso : IsIso (G.X.hom.iterateRelativeFrobenius p hS 0 ≫
        (G.X.hom.iterateFrobeniusTwistZeroIso p hS).hom) := by
      rw [G.X.hom.iterateRelativeFrobenius_zero p hS]; infer_instance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (G.X.hom.iterateRelativeFrobenius p hS 0)
      (G.X.hom.iterateFrobeniusTwistZeroIso p hS).hom
      (G.X.hom.iterateFrobeniusTwistZeroIso p hS).isIso_hom hiso)

/-- At `n = 0`, `(G[F^0]).X.hom : (G[F^0]).X.left ⟶ S` is an isomorphism of schemes. -/
instance isIso_iterateFrobeniusKernel_zero_hom (G : Grp (Over S)) :
    IsIso (iterateFrobeniusKernel S p hS 0 G).X.hom := by
  have hIso : IsIso (Scheme.iterateRelativeFrobeniusGrpHom S p hS 0 G).hom.hom.left :=
    (isIso_grp_iff_isIso_left _).mp inferInstance
  rw [Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left] at hIso
  exact MorphismProperty.of_isPullback (isPullback_iterateFrobeniusKernelι_left S p hS 0 G) hIso

/-- Canonical monomorphic transition homomorphism `G[F^m] ⟶ G[F^{m+n}]` over `G`. -/
noncomputable def iterateFrobeniusKernelInclusion (m n : ℕ) (G : Grp (Over S)) :
    iterateFrobeniusKernel S p hS m G ⟶ iterateFrobeniusKernel S p hS (m + n) G :=
  kernel.lift _ (iterateFrobeniusKernelι S p hS m G) (by
    rw [iterateRelativeFrobeniusGrpHom_add S p hS m n G,
      iterateFrobeniusKernelι_comp_grpHom_assoc, Limits.zero_comp])

/-- Composing `iterateFrobeniusKernelInclusion` with the `(m + n)`-th kernel inclusion recovers the
`m`-th kernel inclusion. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelInclusion_comp_ι (m n : ℕ)
    (G : Grp (Over S)) :
    iterateFrobeniusKernelInclusion S p hS m n G ≫ iterateFrobeniusKernelι S p hS (m + n) G =
      iterateFrobeniusKernelι S p hS m G := kernel.lift_ι _ _ _

/-- Every transition homomorphism `iterateFrobeniusKernelInclusion` is a monomorphism. -/
instance instMonoIterateFrobeniusKernelInclusion (m n : ℕ) (G : Grp (Over S)) :
    Mono (iterateFrobeniusKernelInclusion S p hS m n G) :=
  mono_of_mono_fac (iterateFrobeniusKernelInclusion_comp_ι S p hS m n G)

/-- Transition homomorphisms `G[F^m] ⟶ G[F^{m+n}]` are natural in `G : Grp (Over S)`. -/
@[reassoc] theorem iterateFrobeniusKernelInclusion_naturality (m n : ℕ) {G H : Grp (Over S)}
    (φ : G ⟶ H) :
    iterateFrobeniusKernelInclusion S p hS m n G ≫ iterateFrobeniusKernelMap S p hS (m + n) φ =
      iterateFrobeniusKernelMap S p hS m φ ≫ iterateFrobeniusKernelInclusion S p hS m n H :=
  (cancel_mono (iterateFrobeniusKernelι S p hS (m + n) H)).mp (by simp)

/-- Base-change isomorphism `f^*(G[F^n]) ≅ (f^* G)[F^n]` along `f : T ⟶ S`. -/
noncomputable def iterateFrobeniusKernelBaseChangeIso {T : Scheme.{u}} (f : T ⟶ S) (n : ℕ)
    (G : Grp (Over S)) :
    (Over.pullback f).mapGrp.obj (iterateFrobeniusKernel S p hS n G) ≅
      iterateFrobeniusKernel T p (Scheme.natCast_eq_zero_of_hom f hS) n
        ((Over.pullback f).mapGrp.obj G) :=
  kernelBaseChangeIso f (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) ≪≫
    kernelIsoOfLift
      ((Over.pullback f).mapGrp.map (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G))
      (Scheme.iterateRelativeFrobeniusGrpHom T p (Scheme.natCast_eq_zero_of_hom f hS) n
        ((Over.pullback f).mapGrp.obj G))
      (kernel.ι _) (kernel.ι _)
      (by rw [← pullback_mapGrp_iterateRelativeFrobeniusGrpHom_comp p hS f n G,
        kernel.condition_assoc, Limits.zero_comp])
      (by rw [← cancel_mono (iterateFrobeniusTwistBaseChangeGrpIso p hS f n G).hom, Category.assoc,
        Limits.zero_comp, pullback_mapGrp_iterateRelativeFrobeniusGrpHom_comp, kernel.condition])
      (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _)

/-- Forward morphism of `iterateFrobeniusKernelBaseChangeIso` commutes with kernel inclusions. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelBaseChangeIso_hom_comp_ι {T : Scheme.{u}}
    (f : T ⟶ S) (n : ℕ) (G : Grp (Over S)) :
    (iterateFrobeniusKernelBaseChangeIso S p hS f n G).hom ≫
      iterateFrobeniusKernelι T p (Scheme.natCast_eq_zero_of_hom f hS) n
        ((Over.pullback f).mapGrp.obj G) =
      (Over.pullback f).mapGrp.map (iterateFrobeniusKernelι S p hS n G) :=
  (Category.assoc _ _ _).trans ((congrArg _ (kernel.lift_ι _ _ _)).trans
    (kernelBaseChangeIso_hom_comp_ι f _))

/-- Inverse morphism of `iterateFrobeniusKernelBaseChangeIso` commutes with kernel inclusions. -/
@[reassoc (attr := simp)] theorem iterateFrobeniusKernelBaseChangeIso_inv_comp_ι {T : Scheme.{u}}
    (f : T ⟶ S) (n : ℕ) (G : Grp (Over S)) :
    (iterateFrobeniusKernelBaseChangeIso S p hS f n G).inv ≫
      (Over.pullback f).mapGrp.map (iterateFrobeniusKernelι S p hS n G) =
      iterateFrobeniusKernelι T p (Scheme.natCast_eq_zero_of_hom f hS) n
        ((Over.pullback f).mapGrp.obj G) := by
  rw [Iso.inv_comp_eq, iterateFrobeniusKernelBaseChangeIso_hom_comp_ι]

/-- Base-change compatibility of the filtration inclusions `G[F^m] ⟶ G[F^{m+n}]`. -/
@[reassoc] theorem iterateFrobeniusKernelBaseChangeIso_inclusion {T : Scheme.{u}} (f : T ⟶ S)
    (m n : ℕ) (G : Grp (Over S)) :
    (Over.pullback f).mapGrp.map (iterateFrobeniusKernelInclusion S p hS m n G) ≫
      (iterateFrobeniusKernelBaseChangeIso S p hS f (m + n) G).hom =
      (iterateFrobeniusKernelBaseChangeIso S p hS f m G).hom ≫
        iterateFrobeniusKernelInclusion T p (Scheme.natCast_eq_zero_of_hom f hS) m n
          ((Over.pullback f).mapGrp.obj G) :=
  (cancel_mono (iterateFrobeniusKernelι T p (Scheme.natCast_eq_zero_of_hom f hS) (m + n)
    ((Over.pullback f).mapGrp.obj G))).mp (by
      rw [Category.assoc, iterateFrobeniusKernelBaseChangeIso_hom_comp_ι, ← Functor.map_comp,
        iterateFrobeniusKernelInclusion_comp_ι, Category.assoc,
        iterateFrobeniusKernelInclusion_comp_ι, iterateFrobeniusKernelBaseChangeIso_hom_comp_ι])

end Properties

/-- Over any field `K` of characteristic `p`, `(G[F^n]).X.left` is a subsingleton. -/
theorem subsingleton_iterateFrobeniusKernel_of_field (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    (hK : (p : Γ(Spec (.of K), ⊤)) = 0) (n : ℕ) (G : Grp (Over (Spec (.of K)))) :
    Subsingleton (iterateFrobeniusKernel (Spec (.of K)) p hK n G).X.left :=
  (IsUniversalHomeomorphism.isHomeomorph
    (iterateFrobeniusKernel (Spec (.of K)) p hK n G).X.hom).injective.subsingleton

/-! ### Part 3: Smooth relative Frobenius isogenies, degree `p ^ (n * d)`, and étale `TFAE` -/

section SmoothAndEtale

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- When `G ⟶ S` is smooth, `relativeFrobeniusGrpHom S p hS G` is locally of finite presentation. -/
scoped instance locallyOfFinitePresentation_relativeFrobeniusGrpHom (G : Grp (Over S))
    [Smooth G.X.hom] :
    LocallyOfFinitePresentation (Scheme.relativeFrobeniusGrpHom S p hS G).hom.hom.left := by
  rw [Scheme.relativeFrobeniusGrpHom_hom_hom_left]
  exact Scheme.Hom.locallyOfFinitePresentation_relativeFrobenius_of_smooth G.X.hom hS

/-- When `G ⟶ S` is smooth, `relativeFrobeniusGrpHom S p hS G` is an isogeny over `S`. -/
theorem isIsogeny_relativeFrobeniusGrpHom (G : Grp (Over S)) [Smooth G.X.hom] :
    IsIsogeny (Scheme.relativeFrobeniusGrpHom S p hS G) := by
  rw [isIsogeny_iff, Scheme.relativeFrobeniusGrpHom_hom_hom_left]
  exact ⟨Scheme.Hom.isFinite_relativeFrobenius_of_smooth G.X.hom hS,
    Scheme.Hom.flat_relativeFrobenius_of_smooth G.X.hom hS,
    (Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius G.X.hom p hS).surjective⟩

/-- For smooth `G ⟶ S`, `F^n_{G/S}` is locally of finite presentation for all `n : ℕ`. -/
scoped instance locallyOfFinitePresentation_iterateRelativeFrobeniusGrpHom (n : ℕ)
    (G : Grp (Over S)) [Smooth G.X.hom] :
    LocallyOfFinitePresentation
      (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G).hom.hom.left := by
  rw [Scheme.iterateRelativeFrobeniusGrpHom_hom_hom_left]
  have _ : LocallyOfFinitePresentation (G.X.hom.iterateRelativeFrobenius p hS n ≫
      pullback.snd G.X.hom (S.iterateFrobenius p hS n)) := by
    rw [Scheme.Hom.iterateRelativeFrobenius_snd]; infer_instance
  exact locallyOfFinitePresentation_of_comp (G.X.hom.iterateRelativeFrobenius p hS n)
    (pullback.snd G.X.hom (S.iterateFrobenius p hS n))

/-- When `G ⟶ S` is smooth, `iterateRelativeFrobeniusGrpHom S p hS n G` is an isogeny. -/
theorem isIsogeny_iterateRelativeFrobeniusGrpHom (n : ℕ) (G : Grp (Over S)) [Smooth G.X.hom] :
    IsIsogeny (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) := by
  induction n with
  | zero => exact isIsogeny_of_isIso _
  | succ n ih =>
    rw [iterateRelativeFrobeniusGrpHom_add S p hS n 1 G]
    let Gn := (Over.pullback (S.iterateFrobenius p hS n)).mapGrp.obj G
    have _ : Smooth Gn.X.hom :=
      inferInstanceAs (Smooth (pullback.snd G.X.hom (S.iterateFrobenius p hS n)))
    have h1 : IsIsogeny (Scheme.iterateRelativeFrobeniusGrpHom S p hS 1 Gn) := by
      rw [(Iso.eq_comp_inv _).mpr (iterateRelativeFrobeniusGrpHom_one_comp S p hS Gn)]
      exact (isIsogeny_relativeFrobeniusGrpHom S p hS Gn).comp (isIsogeny_of_isIso _)
    exact ih.comp (h1.comp (isIsogeny_of_isIso _))

/-- When `G ⟶ S` is smooth, `(G[F^n]).X.hom` is finite over `S` for all `n : ℕ`. -/
instance instIsFiniteIterateFrobeniusKernelHom (n : ℕ) (G : Grp (Over S)) [Smooth G.X.hom] :
    IsFinite (iterateFrobeniusKernel S p hS n G).X.hom :=
  have _ := (isIsogeny_iterateRelativeFrobeniusGrpHom S p hS n G).isFinite; isFinite_kernel_hom _

/-- When `G ⟶ S` is smooth, `(G[F^n]).X.hom` is flat over `S` for all `n : ℕ`. -/
instance instFlatIterateFrobeniusKernelHom (n : ℕ) (G : Grp (Over S)) [Smooth G.X.hom] :
    Flat (iterateFrobeniusKernel S p hS n G).X.hom :=
  have _ := (isIsogeny_iterateRelativeFrobeniusGrpHom S p hS n G).flat; flat_kernel_hom _

/-- When `G ⟶ S` is smooth, `(G[F^n]).X.hom` is locally of finite presentation over `S`. -/
instance instLocallyOfFinitePresentationIterateFrobeniusKernelHom (n : ℕ) (G : Grp (Over S))
    [Smooth G.X.hom] : LocallyOfFinitePresentation (iterateFrobeniusKernel S p hS n G).X.hom :=
  locallyOfFinitePresentation_kernel_hom _

/-- For `G` smooth of relative dimension `d`, `F_{G/S}` has constant degree `p ^ d`. -/
theorem isogenyOfDegree_relativeFrobeniusGrpHom (d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] :
    IsogenyOfDegree (Scheme.relativeFrobeniusGrpHom S p hS G) (p ^ d) := by
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  have hisog := isIsogeny_relativeFrobeniusGrpHom S p hS G
  have _ := hisog.isFinite; have _ := hisog.flat
  refine ⟨hisog, fun s ↦ ?_⟩
  rw [degree_eq_finrank, Scheme.relativeFrobeniusGrpHom_hom_hom_left]
  exact congrFun (G.X.hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension hS d) _

/-- For `G` smooth of relative dimension `d`, `F^n_{G/S}` has constant degree `p ^ (n * d)`. -/
theorem isogenyOfDegree_iterateRelativeFrobeniusGrpHom (n d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] :
    IsogenyOfDegree (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G) (p ^ (n * d)) := by
  induction n with
  | zero => rw [Nat.zero_mul, pow_zero]; exact isogenyOfDegree_one_of_isIso
  | succ n ih =>
    rw [iterateRelativeFrobeniusGrpHom_add S p hS n 1 G, Nat.succ_mul, pow_add]
    let Gn := (Over.pullback (S.iterateFrobenius p hS n)).mapGrp.obj G
    have _ : SmoothOfRelativeDimension d Gn.X.hom := inferInstanceAs
      (SmoothOfRelativeDimension d (pullback.snd G.X.hom (S.iterateFrobenius p hS n)))
    have h1 : IsogenyOfDegree (Scheme.iterateRelativeFrobeniusGrpHom S p hS 1 Gn) (p ^ d) := by
      rw [(Iso.eq_comp_inv _).mpr (iterateRelativeFrobeniusGrpHom_one_comp S p hS Gn),
        ← mul_one (p ^ d)]
      exact (isogenyOfDegree_relativeFrobeniusGrpHom S p hS d Gn).comp isogenyOfDegree_one_of_isIso
    have hstep : IsogenyOfDegree (Scheme.iterateRelativeFrobeniusGrpHom S p hS 1 Gn ≫
        (iterateFrobeniusTwistAddGrpIso S p hS n 1 G).hom) (p ^ d) := by
      rw [← mul_one (p ^ d)]; exact h1.comp isogenyOfDegree_one_of_isIso
    exact ih.comp hstep

/-- For `G` smooth of relative dimension `d`, `(G[F^n]).X.hom` has constant rank `p ^ (n * d)`. -/
theorem finrank_iterateFrobeniusKernel_hom (n d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] :
    (iterateFrobeniusKernel S p hS n G).X.hom.finrank = fun _ ↦ p ^ (n * d) :=
  funext fun s ↦ ((degree_apply _ s).symm.trans
    ((isogenyOfDegree_iterateRelativeFrobeniusGrpHom S p hS n d G).degree_eq s))

/-- When `G ⟶ S` is smooth of relative dimension `d`, `(G[F]).X.hom` has constant rank `p ^ d`. -/
theorem finrank_frobeniusKernel_hom (d : ℕ) (G : Grp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] :
    (frobeniusKernel S p hS G).X.hom.finrank = fun _ ↦ p ^ d :=
  funext fun s ↦ ((degree_apply _ s).symm.trans
    ((isogenyOfDegree_relativeFrobeniusGrpHom S p hS d G).degree_eq s))

/-- `G[F^n]` packaged as a `FiniteFlatCommGroupScheme S` for smooth commutative `G`. -/
noncomputable def finiteFlatFrobeniusKernel (n d : ℕ) (G : CommGrp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] : FiniteFlatCommGroupScheme S :=
  let G₀ : Grp (Over S) := G.toGrp
  have _ : Smooth G₀.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  have hisog := isIsogeny_iterateRelativeFrobeniusGrpHom S p hS n G₀
  have _ := hisog.isFinite; have _ := hisog.flat; have _ : IsCommMonObj G₀.X := G.comm
  FiniteFlatCommGroupScheme.ofKernel (Scheme.iterateRelativeFrobeniusGrpHom S p hS n G₀)

/-- Recovering the group-scheme object of `finiteFlatFrobeniusKernel` yields
`iterateFrobeniusKernel`. -/
@[simp] theorem grpMk_finiteFlatFrobeniusKernel (n d : ℕ) (G : CommGrp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] :
    Grp.mk (finiteFlatFrobeniusKernel S p hS n d G).toOver =
      iterateFrobeniusKernel S p hS n G.toGrp := by
  unfold finiteFlatFrobeniusKernel; dsimp only; let G₀ : Grp (Over S) := G.toGrp
  have _ : Smooth G₀.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  have hisog := isIsogeny_iterateRelativeFrobeniusGrpHom S p hS n G₀
  have _ := hisog.isFinite; have _ := hisog.flat; have _ : IsCommMonObj G₀.X := G.comm
  exact FiniteFlatCommGroupScheme.grpMk_ofKernel _

/-- The finite locally free rank of `(finiteFlatFrobeniusKernel S p hS n d G).structureMap` is
constantly `p ^ (n * d)`. -/
@[simp] theorem finrank_finiteFlatFrobeniusKernel_structureMap (n d : ℕ) (G : CommGrp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] :
    (finiteFlatFrobeniusKernel S p hS n d G).structureMap.finrank = fun _ ↦ p ^ (n * d) :=
  (congrArg (fun X : Over S ↦ X.hom.finrank)
    (congrArg Grp.X (grpMk_finiteFlatFrobeniusKernel S p hS n d G))).trans
      (finrank_iterateFrobeniusKernel_hom S p hS n d G.toGrp)

/-- Deligne annihilation for `G[F^n]`: every `T`-point `x` satisfies `x ^ (p ^ (n * d)) = 1`. -/
theorem finiteFlatFrobeniusKernel_pow_eq_one (n d : ℕ) (G : CommGrp (Over S))
    [SmoothOfRelativeDimension d G.X.hom] {T : Over S}
    (x : T ⟶ (finiteFlatFrobeniusKernel S p hS n d G).toOver) : x ^ (p ^ (n * d)) = 1 :=
  FiniteFlatCommGroupScheme.pow_eq_one_of_finrank (finiteFlatFrobeniusKernel S p hS n d G)
    (congrFun (finrank_finiteFlatFrobeniusKernel_structureMap S p hS n d G)) x

/-- For commutative smooth `G` of relative dimension `d`, `j_{G, n} ^ (p ^ (n * d)) = 1`. -/
theorem iterateFrobeniusKernelι_pow_eq_one (n d : ℕ) (G : Grp (Over S)) [IsCommMonObj G.X]
    [SmoothOfRelativeDimension d G.X.hom] :
    (iterateFrobeniusKernelι S p hS n G).hom.hom ^ (p ^ (n * d)) = 1 := by
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth d G.X.hom
  exact (isogenyOfDegree_iterateRelativeFrobeniusGrpHom S p hS n d G).kernel_ι_pow_eq_one

private lemma etale_imp_isIso_relFrob (G : Grp (Over S)) (hEt : Etale G.X.hom) :
    IsIso (Scheme.relativeFrobeniusGrpHom S p hS G) := by
  have _ : Etale G.X.hom := hEt
  rw [isIso_grp_iff_isIso_left, Scheme.relativeFrobeniusGrpHom_hom_hom_left]
  exact Scheme.Hom.isIso_relativeFrobenius G.X.hom p hS

private lemma isIso_relFrob_imp_isIso_ker (G : Grp (Over S))
    (hIso : IsIso (Scheme.relativeFrobeniusGrpHom S p hS G)) :
    IsIso (frobeniusKernel S p hS G).X.hom := by
  have _ : IsIso (Scheme.relativeFrobeniusGrpHom S p hS G).hom.hom.left :=
    (isIso_grp_iff_isIso_left _).mp hIso
  exact MorphismProperty.of_isPullback
    (isPullback_kernel_left (Scheme.relativeFrobeniusGrpHom S p hS G)) inferInstance

private lemma etale_ker_imp_etale (G : Grp (Over S)) [Smooth G.X.hom]
    (hEtK : Etale (frobeniusKernel S p hS G).X.hom) : Etale G.X.hom := by
  let FG := Scheme.relativeFrobeniusGrpHom S p hS G
  have hisog := isIsogeny_relativeFrobeniusGrpHom S p hS G
  have _ := hisog.isFinite; have _ := hisog.flat; have _ := hisog.surjective
  have hEtF : Etale FG.hom.hom.left := (CategoryTheory.Grp.etale_iff_etale_kernel FG).mpr hEtK
  rw [Scheme.relativeFrobeniusGrpHom_hom_hom_left] at hEtF
  have hUH := Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius G.X.hom p hS
  have _ : IsIso (G.X.hom.relativeFrobenius p hS) :=
    @AlgebraicGeometry.isIso_of_etale_of_universallyInjective_of_surjective _ _
      (G.X.hom.relativeFrobenius p hS) hEtF hUH.universallyInjective hUH.surjective
  exact G.X.hom.etale_iff_smooth_and_isZero_differentials.mpr ⟨inferInstance,
    PaperLib.AlgebraicGeometry.Scheme.Hom.isZero_differentials_of_isIso_relativeFrobenius
      G.X.hom p hS⟩

/-- Four-way `TFAE`: `Etale G.X.hom`, `IsIso F_{G/S}`, `IsIso (G[F] ⟶ S)`, `Etale (G[F] ⟶ S)`. -/
theorem etale_groupScheme_frobeniusKernel_tfae (G : Grp (Over S)) [Smooth G.X.hom] :
    List.TFAE [Etale G.X.hom, IsIso (Scheme.relativeFrobeniusGrpHom S p hS G),
      IsIso (frobeniusKernel S p hS G).X.hom, Etale (frobeniusKernel S p hS G).X.hom] := by
  tfae_have 1 → 2 := etale_imp_isIso_relFrob S p hS G
  tfae_have 2 → 3 := isIso_relFrob_imp_isIso_ker S p hS G
  tfae_have 3 → 4 := fun hIsoK ↦ by
    have _ : IsIso (frobeniusKernel S p hS G).X.hom := hIsoK; infer_instance
  tfae_have 4 → 1 := etale_ker_imp_etale S p hS G
  tfae_finish

/-- For smooth `G : Grp (Over S)`, `Etale G.X.hom ↔ IsIso (frobeniusKernel S p hS G).X.hom`. -/
theorem etale_iff_isIso_frobeniusKernel_hom (G : Grp (Over S)) [Smooth G.X.hom] :
    Etale G.X.hom ↔ IsIso (frobeniusKernel S p hS G).X.hom :=
  ⟨fun h ↦ isIso_relFrob_imp_isIso_ker S p hS G (etale_imp_isIso_relFrob S p hS G h),
    fun h ↦ etale_ker_imp_etale S p hS G (by have _ := h; infer_instance)⟩

/-- `G : Grp (Over S)` is étale over `S` iff `G ⟶ S` is smooth and `G[F] ⟶ S` is an isomorphism. -/
theorem etale_iff_smooth_and_isIso_frobeniusKernel_hom (G : Grp (Over S)) :
    Etale G.X.hom ↔ Smooth G.X.hom ∧ IsIso (frobeniusKernel S p hS G).X.hom :=
  ⟨fun _ ↦ ⟨inferInstance, (etale_iff_isIso_frobeniusKernel_hom S p hS G).mp inferInstance⟩,
    fun ⟨_, hK⟩ ↦ (etale_iff_isIso_frobeniusKernel_hom S p hS G).mpr hK⟩

end SmoothAndEtale

/-! ### Part 4: Nontrivial positive and negative witnesses over `Spec (ZMod p)` -/

section Witnesses

private theorem smoothOfRelativeDimension_one_additiveGroup (p : ℕ) :
    SmoothOfRelativeDimension 1 (TauCeti.AdditiveGroup.groupScheme (ZMod p)).X.hom := by
  rw [← (TauCeti.AdditiveGroup.groupSchemeAffineSpaceIso (ZMod p)).hom.w]
  have _ : SmoothOfRelativeDimension 0
      (TauCeti.AdditiveGroup.groupSchemeAffineSpaceIso (ZMod p)).hom.left := inferInstance
  have _ : SmoothOfRelativeDimension 1 ((𝔸(TauCeti.AdditiveGroup.CoordinateIndex.{0};
      Spec (.of (ZMod p)))).asOver (Spec (.of (ZMod p)))).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1
      (𝔸(ULift.{0} (Fin 1); Spec (.of (ZMod p))) ↘ Spec (.of (ZMod p))))
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)

private lemma nontrivial_spec_of_hom_pair {R k : CommRingCat.{0}} (φ₀ φ₁ : R ⟶ k) (pt : Spec k)
    (r : R) (h0 : φ₀ r = 0) (h1 : φ₁ r = 1) : Nontrivial (Spec R) := by
  refine ⟨⟨Spec.map φ₀ pt, Spec.map φ₁ pt, fun h ↦ ?_⟩⟩
  have hmem : r ∈ (Spec.map φ₀ pt).asIdeal := by
    rw [Spec.map_apply]; change φ₀ r ∈ pt.asIdeal; rw [h0]; exact Ideal.zero_mem _
  rw [h, Spec.map_apply] at hmem; change φ₁ r ∈ pt.asIdeal at hmem; rw [h1] at hmem
  exact pt.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)

private theorem nontrivial_additiveGroup_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (TauCeti.AdditiveGroup.groupScheme (ZMod p)).X.left := by
  rw [TauCeti.AdditiveGroup.groupScheme_X_left]
  exact nontrivial_spec_of_hom_pair
    (CommRingCat.ofHom (SymmetricAlgebra.lift (0 : ZMod p →ₗ[ZMod p] ZMod p)).toRingHom)
    (CommRingCat.ofHom (SymmetricAlgebra.lift (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)).toRingHom)
    default (SymmetricAlgebra.ι (ZMod p) (ZMod p) 1)
    (by change (SymmetricAlgebra.lift (0 : ZMod p →ₗ[ZMod p] ZMod p)) _ = 0; simp)
    (by change (SymmetricAlgebra.lift (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p)) _ = 1; simp)

private theorem nontrivial_constantGroup_zmod_two (p : ℕ) [Fact p.Prime] :
    Nontrivial (TauCeti.ConstantGroup.groupScheme (ZMod p) (Multiplicative (ZMod 2))).X.left := by
  rw [TauCeti.ConstantGroup.groupScheme_X_left]
  let G₂ := Multiplicative (ZMod 2)
  have h01 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  exact nontrivial_spec_of_hom_pair
    (CommRingCat.ofHom (TauCeti.ConstantGroup.eval (ZMod p) G₂ (Multiplicative.ofAdd 0)).toRingHom)
    (CommRingCat.ofHom (TauCeti.ConstantGroup.eval (ZMod p) G₂ (Multiplicative.ofAdd 1)).toRingHom)
    default (TauCeti.ConstantGroup.delta (ZMod p) G₂ (Multiplicative.ofAdd 1))
    (by change TauCeti.ConstantGroup.eval (ZMod p) G₂ _ _ = 0; simp [h01])
    (by change TauCeti.ConstantGroup.eval (ZMod p) G₂ _ _ = 1; simp)

/-- Positive witness over `Spec (ZMod p)`: `Const_{𝔽_p}(Multiplicative (ZMod 2))` is nontrivial and
étale with invertible `F_{G/S}` and trivial `G[F]`. -/
private theorem constantGroup_etale_frobeniusKernel_witness (p : ℕ) [Fact p.Prime] :
    let hFp := Scheme.natCast_spec_eq_zero (p := p) (.of (ZMod p))
    let G := TauCeti.ConstantGroup.groupScheme (ZMod p) (Multiplicative (ZMod 2))
    Nontrivial G.X.left ∧ Etale G.X.hom ∧
      IsIso (Scheme.relativeFrobeniusGrpHom (Spec (.of (ZMod p))) p hFp G) ∧
      IsIso (frobeniusKernel (Spec (.of (ZMod p))) p hFp G).X.hom := by
  intro hFp G; have hEt : Etale G.X.hom := inferInstance
  have hIso := etale_imp_isIso_relFrob (Spec (.of (ZMod p))) p hFp G hEt
  exact ⟨nontrivial_constantGroup_zmod_two p, hEt, hIso,
    isIso_relFrob_imp_isIso_ker (Spec (.of (ZMod p))) p hFp G hIso⟩

/-- Negative witness over `Spec (ZMod p)`: `𝔾_{a, 𝔽_p}` is smooth of dimension `1` with degree-`p`
`F_{G/S}` and non-étale single-point kernel `α_p`. -/
private theorem additiveGroup_not_etale_frobeniusKernel_witness (p : ℕ) [Fact p.Prime] :
    let hFp := Scheme.natCast_spec_eq_zero (p := p) (.of (ZMod p))
    let G := TauCeti.AdditiveGroup.groupScheme (ZMod p)
    Nontrivial G.X.left ∧ SmoothOfRelativeDimension 1 G.X.hom ∧
      IsogenyOfDegree (Scheme.relativeFrobeniusGrpHom (Spec (.of (ZMod p))) p hFp G) p ∧
      (frobeniusKernel (Spec (.of (ZMod p))) p hFp G).X.hom.finrank = (fun _ ↦ p) ∧
      Subsingleton (frobeniusKernel (Spec (.of (ZMod p))) p hFp G).X.left ∧
      ¬ Etale G.X.hom ∧
      ¬ IsIso (Scheme.relativeFrobeniusGrpHom (Spec (.of (ZMod p))) p hFp G) ∧
      ¬ Etale (frobeniusKernel (Spec (.of (ZMod p))) p hFp G).X.hom := by
  intro hFp G
  have hDim : SmoothOfRelativeDimension 1 G.X.hom := smoothOfRelativeDimension_one_additiveGroup p
  have _ : Smooth G.X.hom := SmoothOfRelativeDimension.smooth 1 G.X.hom
  have hDeg : IsogenyOfDegree (Scheme.relativeFrobeniusGrpHom (Spec (.of (ZMod p))) p hFp G) p := by
    simpa only [pow_one] using isogenyOfDegree_relativeFrobeniusGrpHom _ p hFp 1 G
  have hRank : (frobeniusKernel (Spec (.of (ZMod p))) p hFp G).X.hom.finrank = fun _ ↦ p := by
    simpa only [pow_one] using finrank_frobeniusKernel_hom _ p hFp 1 G
  have hSub : Subsingleton (frobeniusKernel (Spec (.of (ZMod p))) p hFp G).X.left :=
    (IsUniversalHomeomorphism.isHomeomorph
      (frobeniusKernel (Spec (.of (ZMod p))) p hFp G).X.hom).injective.subsingleton
  have hNotIso : ¬ IsIso (Scheme.relativeFrobeniusGrpHom (Spec (.of (ZMod p))) p hFp G) :=
    fun hIso ↦ (Fact.out : p.Prime).ne_one ((hDeg.degree_eq default).symm.trans
      (congrFun (degree_eq_one_of_isIso _) default))
  exact ⟨nontrivial_additiveGroup_zmod p, hDim, hDeg, hRank, hSub,
    fun hEt ↦ hNotIso (etale_imp_isIso_relFrob _ p hFp G hEt), hNotIso,
    fun hEtK ↦ hNotIso (etale_imp_isIso_relFrob _ p hFp G (etale_ker_imp_etale _ p hFp G hEtK))⟩

end Witnesses

end GroupScheme

end PaperLib
