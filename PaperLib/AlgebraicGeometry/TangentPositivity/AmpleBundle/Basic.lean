module

public import PaperLib.AlgebraicGeometry.VectorBundle.EtaleVectorBundleDescent.FixedRankBundle
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Basic
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.ProjectiveBundle
public import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Trivialization

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.StratifiedLefschetz

/-!
# Ample Vector Bundles, Line-Bundle Sums, and Projective Triviality

This module defines Hartshorne ampleness for finite locally free sheaves, line-bundle direct sums
$\mathcal{L}^{\oplus r}$, and projective-bundle triviality on top of `Mathlib`, `TauCeti`, and
existing `PaperLib` infrastructure:

1. **Hartshorne ampleness** (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsAmple`): a finite
   locally free sheaf $\mathcal{E}$ on a scheme $X$ is ample when the tautological twisting class
   $[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(1)]$ is ample on the Grothendieck projective bundle
   $\mathbb{P}_X(\mathcal{E})$. For an invertible sheaf $\mathcal{L}$, this coincides
   unconditionally with `InvertibleSheaf.IsAmple` via the collapse isomorphism
   $\mathbb{P}_X(\mathcal{L}) \cong X$.
2. **Line-bundle direct sums and projective triviality**
   (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSum`,
   `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsProjectivelyTrivial`): the
   constant-rank-$r$ sheaf $\mathcal{L}^{\oplus r} := \mathcal{O}_X^{\oplus r} \otimes \mathcal{L}$
   together with its rank-$1$ identification, pullback compatibility, and projective triviality
   invariance (including automatic projective triviality for all invertible sheaves).

## Main declarations

- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.IsAmple`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isAmple_def`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isAmple_iff`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_iff`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isAmple_of_iso_invertible`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.not_isAmple_of_iso_invertible`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isAmple_toFiniteLocallyFree_of_isAffine`,
  `FiniteLocallyFreeSheaf.not_isAmple_toFiniteLocallyFree_trivial_projectiveLine`.
- `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSum`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSum_def`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSum_obj_obj`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSumOneIso`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isAmple_lineSum_one_iff`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.lineSumPullbackIso`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsProjectivelyTrivial`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_def`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_iff`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_free`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_of_iso`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_iff_of_iso`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_of_rank_one`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_lineSum_one`,
  `FiniteLocallyFreeSheaf.FixedRank.isProjectivelyTrivial_pullback_lineSum_iff`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

section Ampleness

variable {X : Scheme.{u}}

/-- **Hartshorne ampleness for finite locally free sheaves.** A finite locally free sheaf
$\mathcal{E}$ on a scheme $X$ is **ample** if the tautological twisting class
$[\mathcal{O}_{\mathbb{P}_X(\mathcal{E})}(1)]$ is ample on the Grothendieck projective bundle
$\mathbb{P}_X(\mathcal{E})$. -/
def IsAmple (E : FiniteLocallyFreeSheaf X) : Prop :=
  (X.projectiveBundleTwistingClass ((toQuasicoherent X).obj E) 1).IsAmple

/-- Definitional equality unfolding `FiniteLocallyFreeSheaf.IsAmple`. -/
theorem isAmple_def (E : FiniteLocallyFreeSheaf X) :
    E.IsAmple = (X.projectiveBundleTwistingClass ((toQuasicoherent X).obj E) 1).IsAmple := rfl

/-- Characterization of `FiniteLocallyFreeSheaf.IsAmple` via ampleness of the tautological
twisting class on $\mathbb{P}_X(\mathcal{E})$. -/
@[grind =]
theorem isAmple_iff {E : FiniteLocallyFreeSheaf X} :
    E.IsAmple ↔ (X.projectiveBundleTwistingClass ((toQuasicoherent X).obj E) 1).IsAmple := Iff.rfl

/-- An invertible sheaf viewed as a finite locally free sheaf of rank $1$ is ample in Hartshorne's
projective-bundle sense if and only if it is ample as an invertible sheaf. -/
@[simp, grind =]
theorem isAmple_toFiniteLocallyFree_iff (L : InvertibleSheaf X) :
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).IsAmple ↔ L.IsAmple := by
  have hq : (toQuasicoherent X).obj ((InvertibleSheaf.toFiniteLocallyFree X).obj L) =
      L.toQuasicoherent := rfl
  rw [isAmple_iff, hq, InvertibleSheaf.isAmple_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpb := h.pullback_of_isAffineHom (X.projectiveBundleInvertibleIso L).inv
    rwa [X.pullback_projectiveBundleInvertibleIso_inv_twistingClass_one L] at hpb
  · have hpb := h.pullback_of_isAffineHom (X.projectiveBundleToBase L.toQuasicoherent)
    rwa [X.pullback_projectiveBundleToBase_mk L] at hpb

/-- Ampleness of a rank-$1$ locally free sheaf is invariant under isomorphism of underlying
$\mathcal{O}_X$-modules. -/
theorem isAmple_of_iso_invertible {E : FiniteLocallyFreeSheaf X} {L : InvertibleSheaf X}
    (e : E.obj ≅ L.obj) (hL : L.IsAmple) : E.IsAmple := by
  have hEinv : SheafOfModules.isInvertible X E.obj :=
    (SheafOfModules.isInvertible X).prop_of_iso e.symm L.property
  let L' : InvertibleSheaf X := ⟨E.obj, hEinv⟩
  have hEq : E = (InvertibleSheaf.toFiniteLocallyFree X).obj L' := rfl
  rw [hEq, isAmple_toFiniteLocallyFree_iff]
  exact (InvertibleSheaf.isAmple_iff_of_iso e).mpr hL

/-- Non-ampleness of a rank-$1$ locally free sheaf is invariant under isomorphism of underlying
$\mathcal{O}_X$-modules. -/
theorem not_isAmple_of_iso_invertible {E : FiniteLocallyFreeSheaf X} {L : InvertibleSheaf X}
    (e : E.obj ≅ L.obj) (hL : ¬ L.IsAmple) : ¬ E.IsAmple := by
  intro hE
  have hEinv : SheafOfModules.isInvertible X E.obj :=
    (SheafOfModules.isInvertible X).prop_of_iso e.symm L.property
  let L' : InvertibleSheaf X := ⟨E.obj, hEinv⟩
  have hEq : E = (InvertibleSheaf.toFiniteLocallyFree X).obj L' := rfl
  rw [hEq, isAmple_toFiniteLocallyFree_iff] at hE
  exact hL ((InvertibleSheaf.isAmple_iff_of_iso e).mp hE)

/-- On an affine scheme $X$, every invertible sheaf viewed as a finite locally free sheaf is
ample. -/
theorem isAmple_toFiniteLocallyFree_of_isAffine [IsAffine X] (L : InvertibleSheaf X) :
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L).IsAmple := by
  rw [isAmple_toFiniteLocallyFree_iff, InvertibleSheaf.isAmple_iff]
  exact LineBundleClass.isAmple_of_isAffine _

/-- Negative witness for `FiniteLocallyFreeSheaf.IsAmple`: on $\mathbb{P}^1_K$, the trivial
invertible sheaf $\mathcal{O}_{\mathbb{P}^1_K}$ viewed as a rank-$1$ finite locally free sheaf
is not ample. -/
theorem not_isAmple_toFiniteLocallyFree_trivial_projectiveLine (K : Type u) [Field K] :
    ¬ ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine K)).obj
        (InvertibleSheaf.trivial (projectiveLine K))).IsAmple := by
  rw [isAmple_toFiniteLocallyFree_iff, InvertibleSheaf.isAmple_iff]
  exact projectiveLine.not_isAmple_one K

end Ampleness

namespace FixedRank

variable {X : Scheme.{u}}

/-- The $r$-fold direct sum $\mathcal{L}^{\oplus r} := \mathcal{O}_X^{\oplus r} \otimes
\mathcal{L}$ of an invertible sheaf $\mathcal{L}$ on $X$, bundled as a finite locally free sheaf
of constant rank $r$. -/
noncomputable def lineSum (L : InvertibleSheaf X) (r : ℕ) : FixedRank X r :=
  (free X r).twist L

/-- Definitional equality unfolding `FixedRank.lineSum` as a twist of the free rank-$r$ bundle. -/
theorem lineSum_def (L : InvertibleSheaf X) (r : ℕ) :
    lineSum L r = (free X r).twist L := rfl

/-- Underlying $\mathcal{O}_X$-module of `FixedRank.lineSum L r`. -/
@[simp, grind =]
theorem lineSum_obj_obj (L : InvertibleSheaf X) (r : ℕ) :
    (lineSum L r).obj.obj = (free X r).obj.obj ⊗ L.obj :=
  twist_obj_obj (free X r) L

/-- Canonical isomorphism $\mathcal{L}^{\oplus 1} \cong \mathcal{L}$ in `FixedRank X 1`,
built from the rank-$1$ free trivialization $\mathcal{O}_X^{\oplus 1} \cong \mathcal{O}_X$ and
the left unitor $\mathcal{O}_X \otimes \mathcal{L} \cong \mathcal{L}$. -/
noncomputable def lineSumOneIso (L : InvertibleSheaf X) :
    lineSum L 1 ≅ (InvertibleSheaf.toFixedRankOne X).obj L := by
  have hfreeObj : (free X 1).obj.obj ≅ 𝟙_ X.Modules :=
    eqToIso (congrArg ObjectProperty.FullSubcategory.obj (free_obj X 1)) ≪≫
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeEquivIso X
          (Equiv.ofUnique (ULift.{u} (Fin 1)) PUnit))) ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf
  refine ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ?_)
  exact eqToIso (lineSum_obj_obj L 1) ≪≫ (whiskerRightIso hfreeObj L.obj) ≪≫ λ_ L.obj ≪≫
    eqToIso (by rw [InvertibleSheaf.toFixedRankOne_obj_obj]; rfl)

/-- A rank-$1$ line-bundle sum $\mathcal{L}^{\oplus 1}$ is Hartshorne-ample if and only if
$\mathcal{L}$ is ample as an invertible sheaf. -/
@[simp, grind =]
theorem isAmple_lineSum_one_iff (L : InvertibleSheaf X) :
    (lineSum L 1).obj.IsAmple ↔ L.IsAmple := by
  have e : (lineSum L 1).obj.obj ≅ L.obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((toFiniteLocallyFree X 1).mapIso (lineSumOneIso L) ≪≫
        eqToIso (InvertibleSheaf.toFixedRankOne_obj_obj X L))
  exact ⟨fun h ↦ by_contra fun hL ↦ not_isAmple_of_iso_invertible e hL h,
    isAmple_of_iso_invertible e⟩

/-- Compatibility of `FixedRank.lineSum` with pullback along any scheme morphism $f : Y \to X$,
induced by the monoidal oplaxity isomorphism $f^*(\mathcal{O}_X^{\oplus r} \otimes \mathcal{L})
\cong f^*\mathcal{O}_X^{\oplus r} \otimes f^*\mathcal{L}$ and `pullbackFreeIso`. -/
noncomputable def lineSumPullbackIso {Y : Scheme.{u}} (f : Y ⟶ X) (L : InvertibleSheaf X) (r : ℕ) :
    (pullback f).obj (lineSum L r) ≅ lineSum ((InvertibleSheaf.pullback f).obj L) r := by
  refine ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ?_)
  have hfree : (Scheme.Modules.pullback f).obj (free X r).obj.obj ≅ (free Y r).obj.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (free X r).obj).symm ≪≫
      eqToIso (congrArg ObjectProperty.FullSubcategory.obj (pullback_obj_obj f (free X r))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
        ((toFiniteLocallyFree Y r).mapIso
          (PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullbackFreeIso f r))
  exact eqToIso (by
      rw [pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj, lineSum_obj_obj]) ≪≫
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (free X r).obj.obj L.obj) ≪≫
    tensorIso hfree (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm) ≪≫
    eqToIso (lineSum_obj_obj ((InvertibleSheaf.pullback f).obj L) r).symm

/-- A finite locally free sheaf $\mathcal{E}$ of constant rank $r$ on $X$ is **projectively
trivial** if $\mathbb{P}_X(\mathcal{E}) \cong \mathbb{P}_X(\mathcal{O}_X^{\oplus r})$ as
schemes over $X$. -/
def IsProjectivelyTrivial {r : ℕ} (E : FixedRank X r) : Prop :=
  Nonempty (Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj E.obj)) ≅
    Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj (free X r).obj)))

/-- Definitional equality unfolding `FixedRank.IsProjectivelyTrivial`. -/
theorem isProjectivelyTrivial_def {r : ℕ} (E : FixedRank X r) :
    E.IsProjectivelyTrivial =
      Nonempty (Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj E.obj)) ≅
        Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj (free X r).obj))) := rfl

/-- Characterization of `FixedRank.IsProjectivelyTrivial` by an $X$-scheme isomorphism between
projective bundles. -/
@[grind =]
theorem isProjectivelyTrivial_iff {r : ℕ} {E : FixedRank X r} :
    E.IsProjectivelyTrivial ↔
      Nonempty (Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj E.obj)) ≅
        Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj (free X r).obj))) := Iff.rfl

/-- The standard free sheaf $\mathcal{O}_X^{\oplus r}$ is projectively trivial. -/
@[simp]
theorem isProjectivelyTrivial_free (X : Scheme.{u}) (r : ℕ) :
    (free X r).IsProjectivelyTrivial :=
  ⟨Iso.refl _⟩

/-- Projective triviality is invariant under isomorphisms in `FixedRank X r`. -/
theorem isProjectivelyTrivial_of_iso {r : ℕ} {E F : FixedRank X r} (e : E ≅ F)
    (hE : E.IsProjectivelyTrivial) : F.IsProjectivelyTrivial := by
  obtain ⟨α⟩ := hE
  let qIso : (toQuasicoherent X).obj E.obj ≅ (toQuasicoherent X).obj F.obj :=
    (toQuasicoherent X).mapIso ((toFiniteLocallyFree X r).mapIso e)
  let β : Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj F.obj)) ≅
      Over.mk (X.projectiveBundleToBase ((toQuasicoherent X).obj E.obj)) :=
    Over.isoMk (X.projectiveBundleCongr qIso) (X.projectiveBundleCongr_hom_toBase qIso)
  exact ⟨β ≪≫ α⟩

/-- Projective triviality is an isomorphism invariant of fixed-rank vector bundles. -/
theorem isProjectivelyTrivial_iff_of_iso {r : ℕ} {E F : FixedRank X r} (e : E ≅ F) :
    E.IsProjectivelyTrivial ↔ F.IsProjectivelyTrivial :=
  ⟨isProjectivelyTrivial_of_iso e, isProjectivelyTrivial_of_iso e.symm⟩

/-- Every invertible sheaf (fixed rank $1$) is projectively trivial, since both
$\mathbb{P}_X(\mathcal{L})$ and $\mathbb{P}_X(\mathcal{O}_X)$ collapse canonically to $X$. -/
@[simp]
theorem isProjectivelyTrivial_of_rank_one (L : InvertibleSheaf X) :
    ((InvertibleSheaf.toFixedRankOne X).obj L).IsProjectivelyTrivial := by
  have hEq : ∀ M : InvertibleSheaf X,
      (toQuasicoherent X).obj ((InvertibleSheaf.toFixedRankOne X).obj M).obj =
        M.toQuasicoherent := fun M ↦ by
    rw [InvertibleSheaf.toFixedRankOne_obj_obj]; rfl
  let α : Over.mk (X.projectiveBundleToBase L.toQuasicoherent) ≅ Over.mk (𝟙 X) :=
    Over.isoMk (X.projectiveBundleInvertibleIso L)
      (by simp [Scheme.projectiveBundleInvertibleIso_hom])
  let β : Over.mk (X.projectiveBundleToBase (InvertibleSheaf.trivial X).toQuasicoherent) ≅
      Over.mk (𝟙 X) :=
    Over.isoMk (X.projectiveBundleInvertibleIso (InvertibleSheaf.trivial X))
      (by simp [Scheme.projectiveBundleInvertibleIso_hom])
  have htriv :
      ((InvertibleSheaf.toFixedRankOne X).obj
        (InvertibleSheaf.trivial X)).IsProjectivelyTrivial := by
    have he : lineSum (InvertibleSheaf.trivial X) 1 ≅ free X 1 :=
      twistTrivialIso (free X 1)
    exact (isProjectivelyTrivial_iff_of_iso
      ((lineSumOneIso (InvertibleSheaf.trivial X)).symm ≪≫ he)).mpr
      (isProjectivelyTrivial_free X 1)
  rw [isProjectivelyTrivial_iff, hEq L]
  rw [isProjectivelyTrivial_iff, hEq (InvertibleSheaf.trivial X)] at htriv
  obtain ⟨γ⟩ := htriv
  exact ⟨α ≪≫ β.symm ≪≫ γ⟩

/-- Every rank-$1$ line-bundle sum $\mathcal{L}^{\oplus 1}$ is projectively trivial. -/
@[simp]
theorem isProjectivelyTrivial_lineSum_one (L : InvertibleSheaf X) :
    (lineSum L 1).IsProjectivelyTrivial :=
  (isProjectivelyTrivial_iff_of_iso (lineSumOneIso L)).mpr (isProjectivelyTrivial_of_rank_one L)

/-- Projective triviality of the pullback $f^*(\mathcal{L}^{\oplus r})$ is equivalent to
projective triviality of $(f^* \mathcal{L})^{\oplus r}$. -/
@[simp, grind =]
theorem isProjectivelyTrivial_pullback_lineSum_iff {Y : Scheme.{u}} (f : Y ⟶ X)
    (L : InvertibleSheaf X) (r : ℕ) :
    ((pullback f).obj (lineSum L r)).IsProjectivelyTrivial ↔
      (lineSum ((InvertibleSheaf.pullback f).obj L) r).IsProjectivelyTrivial :=
  isProjectivelyTrivial_iff_of_iso (lineSumPullbackIso f L r)

end FixedRank

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
