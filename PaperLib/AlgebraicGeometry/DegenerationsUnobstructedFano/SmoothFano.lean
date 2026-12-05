module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.AlgebraicGeometry.Variety.AffineProper
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

/-!
# Canonical and Anticanonical Polarizations, Fano Index, and Smooth Fano Curves

For a scheme $X$ smooth over $\mathrm{Spec}(R)$, the locally-constant-rank determinant of
$\Omega^1_{X/R}$ defines the canonical sheaf $\omega_{X/R}$, its dual $\omega_{X/R}^\vee$, their
Picard classes $\kappa_{X/R}, \alpha_{X/R} \in \mathrm{Pic}(X)$, and the relative tangent
bundle $\mathcal{T}_{X/R} := (\Omega^1_{X/R})^\vee$. Over a field $k$, `Scheme.IsSmoothFanoOver`
characterizes nonempty proper smooth $k$-schemes with ample $\alpha_{X/k}$, and
`Scheme.HasAmpleFanoRoot` characterizes $r$-th ample Fano roots ($\alpha_{X/k} = h^r$, $r \ge 1$).
We prove Picard duality, constant-rank and open-immersion identifications, $k$-isomorphism
invariance, affine-space triviality and non-Fano separation, Fano root divisibility, the curve
genus dichotomy ($\deg_k(\alpha_{C/k}) = 2 - 2 g$, Fano $\Rightarrow g = 0$), the index-$2$ Fano
polarization and tangent cohomology ($\dim_k H^0 = 3$, $H^1 = H^2 = 0$) of $\mathbb{P}^1_k$,
elliptic Weierstrass non-Fano contrast, and `[Nontrivial]` witnesses over $\mathbb{Q}$.

## Main declarations

* `canonicalSheaf`, `anticanonicalSheaf`, `canonicalClass`, `anticanonicalClass`,
  `relativeTangentSheaf`, `Scheme.IsSmoothFanoOver`, `Scheme.HasAmpleFanoRoot`.
* `anticanonicalClass_eq_inv_canonicalClass`, `canonicalSheafIsoDeterminant`,
  `canonicalSheafIsoRelativeDifferentials`, `pullbackCanonicalSheafIso`,
  `pullback_canonicalClass_of_isOpenImmersion`, `pullback_anticanonicalClass_of_isOpenImmersion`,
  `Scheme.isSmoothFanoOver_congr`, `not_isSmoothFanoOver_mvPolynomial`.
* `Scheme.HasAmpleFanoRoot.isSmoothFanoOver`, `Scheme.HasAmpleFanoRoot.of_dvd`,
  `eulerDegree_anticanonicalClass_curve`, `genus_eq_zero_of_isSmoothFanoOver`,
  `not_isSmoothFanoOver_of_one_le_genus`, `subsingleton_cohomology_zero_npow_anticanonicalSheaf`,
  `canonicalClass_projectiveLine`, `anticanonicalClass_projectiveLine`,
  `instIsSmoothFanoOverProjectiveLine`, `hasAmpleFanoRoot_two_projectiveLine`,
  `not_exists_pow_eq_anticanonicalClass_projectiveLine`,
  `finrank_cohomology_zero_tangent_projectiveLine`,
  `subsingleton_cohomology_one_tangent_projectiveLine`,
  `subsingleton_cohomology_two_tangent_projectiveLine`, `not_isSmoothFanoOver_projModel`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed
open Module (finrank)
universe u

namespace AlgebraicGeometry

/-! ### 1. Canonical and Anticanonical Polarizations, Smooth Fano Schemes, and Fano Index -/

section Definitions

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [Smooth (X ↘ Spec (.of R))]

/-- Canonical invertible sheaf $\omega_{X/R} := \det(\Omega^1_{X/R})$ of $X$ smooth over $R$. -/
noncomputable def canonicalSheaf : InvertibleSheaf X :=
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials R X)

/-- Definitional equation for `canonicalSheaf` as $\det(\Omega^1_{X/R})$. -/
theorem canonicalSheaf_def : canonicalSheaf R X =
    FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials R X) := rfl

/-- Underlying $\mathcal{O}_X$-module of `canonicalSheaf` as the top exterior power of
$\Omega^1_{X/R}$. -/
@[simp, grind =]
theorem canonicalSheaf_obj : (canonicalSheaf R X).obj =
    (locallyConstantExteriorPower (FiniteLocallyFreeSheaf.relativeDifferentials R X).rank).obj
      (X.relativeDifferentials R) := by
  rw [canonicalSheaf_def, FiniteLocallyFreeSheaf.det_obj,
    FiniteLocallyFreeSheaf.relativeDifferentials_obj]

/-- Anticanonical invertible sheaf $\omega_{X/R}^\vee := \omega_{X/R}^*$. -/
noncomputable def anticanonicalSheaf : InvertibleSheaf X :=
  InvertibleSheaf.dual (canonicalSheaf R X)

/-- Definitional equation for `anticanonicalSheaf` as the dual of `canonicalSheaf`. -/
theorem anticanonicalSheaf_def :
    anticanonicalSheaf R X = InvertibleSheaf.dual (canonicalSheaf R X) := rfl

/-- Underlying $\mathcal{O}_X$-module of `anticanonicalSheaf` as the dual of $\omega_{X/R}$. -/
@[simp, grind =]
theorem anticanonicalSheaf_obj :
    (anticanonicalSheaf R X).obj = (canonicalSheaf R X).obj.dual := by
  rw [anticanonicalSheaf_def, InvertibleSheaf.dual_obj]

/-- The canonical Picard class $\kappa_{X/R} := [\omega_{X/R}] \in \mathrm{Pic}(X)$. -/
noncomputable def canonicalClass : LineBundleClass X := LineBundleClass.mk (canonicalSheaf R X)

/-- Definitional equation for `canonicalClass` as the Picard class of `canonicalSheaf`. -/
theorem canonicalClass_def : canonicalClass R X = LineBundleClass.mk (canonicalSheaf R X) := rfl

/-- The Picard class of `canonicalSheaf` is `canonicalClass`. -/
@[simp, grind =]
theorem mk_canonicalSheaf : LineBundleClass.mk (canonicalSheaf R X) = canonicalClass R X := rfl

/-- The anticanonical Picard class $\alpha_{X/R} := [\omega_{X/R}^\vee] \in \mathrm{Pic}(X)$. -/
noncomputable def anticanonicalClass : LineBundleClass X := .mk (anticanonicalSheaf R X)

/-- Definitional equation for `anticanonicalClass` as the class of `anticanonicalSheaf`. -/
theorem anticanonicalClass_def : anticanonicalClass R X = .mk (anticanonicalSheaf R X) := rfl

/-- The Picard class of `anticanonicalSheaf` is `anticanonicalClass`. -/
@[simp, grind =]
theorem mk_anticanonicalSheaf : .mk (anticanonicalSheaf R X) = anticanonicalClass R X := rfl

/-- Relative tangent bundle $\mathcal{T}_{X/R} := (\Omega^1_{X/R})^\vee$ of $X$ smooth over $R$. -/
noncomputable def relativeTangentSheaf : FiniteLocallyFreeSheaf X :=
  FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.relativeDifferentials R X)

/-- Definitional equation for `relativeTangentSheaf` as the dual of $\Omega^1_{X/R}$. -/
theorem relativeTangentSheaf_def : relativeTangentSheaf R X =
    FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.relativeDifferentials R X) := rfl

/-- Underlying $\mathcal{O}_X$-module of `relativeTangentSheaf` as the internal Hom from
$\Omega^1_{X/R}$ to $\mathcal{O}_X$. -/
@[simp, grind =]
theorem relativeTangentSheaf_obj :
    (relativeTangentSheaf R X).obj = (ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules) := by
  rw [relativeTangentSheaf_def, FiniteLocallyFreeSheaf.dual_obj,
    FiniteLocallyFreeSheaf.relativeDifferentials_obj]

end Definitions

namespace Scheme

/-- A scheme $X$ over $\mathrm{Spec}(k)$ is **smooth Fano** over $k$ if $X$ is nonempty, smooth,
and proper over $k$, with ample anticanonical class $\alpha_{X/k} \in \mathrm{Pic}(X)$. -/
class IsSmoothFanoOver (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop where
  /-- Nonemptiness of $X$. -/ nonempty : Nonempty X
  /-- Smoothness of $X \to \mathrm{Spec}(k)$. -/ smooth : Smooth (X ↘ Spec (.of k))
  /-- Properness of $X \to \mathrm{Spec}(k)$. -/ isProper : IsProper (X ↘ Spec (.of k))
  /-- Ampleness of $\alpha_{X/k}$. -/
  isAmple_anticanonicalClass : (@anticanonicalClass k _ X _ smooth).IsAmple

/-- Characterization of `Scheme.IsSmoothFanoOver` without a pre-synthesized smoothness instance. -/
theorem isSmoothFanoOver_iff (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] :
    X.IsSmoothFanoOver k ↔ Nonempty X ∧ IsProper (X ↘ Spec (.of k)) ∧
      ∃ hs : Smooth (X ↘ Spec (.of k)), (@anticanonicalClass k _ X _ hs).IsAmple :=
  ⟨fun h ↦ ⟨h.nonempty, h.isProper, h.smooth, h.isAmple_anticanonicalClass⟩,
    fun ⟨hne, hp, hs, ha⟩ ↦ ⟨hne, hs, hp, ha⟩⟩

/-- Characterization of `Scheme.IsSmoothFanoOver` when smoothness is already synthesized. -/
@[grind =]
theorem isSmoothFanoOver_iff_of_smooth (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [hs : Smooth (X ↘ Spec (.of k))] :
    X.IsSmoothFanoOver k ↔
      Nonempty X ∧ IsProper (X ↘ Spec (.of k)) ∧ (anticanonicalClass k X).IsAmple :=
  ⟨fun h ↦ ⟨h.nonempty, h.isProper, h.isAmple_anticanonicalClass⟩,
    fun ⟨hne, hp, ha⟩ ↦ ⟨hne, hs, hp, ha⟩⟩

/-- Smooth $X / k$ **admits an $r$-th ample Fano root** if $r \ge 1$ and $\alpha_{X/k} = h^r$ for
ample $h \in \mathrm{Pic}(X)$. -/
def HasAmpleFanoRoot (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (r : ℕ) : Prop :=
  1 ≤ r ∧ ∃ h : LineBundleClass X, h.IsAmple ∧ anticanonicalClass k X = h ^ r

/-- Definitional equation for `AlgebraicGeometry.Scheme.HasAmpleFanoRoot`. -/
theorem hasAmpleFanoRoot_def (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (r : ℕ) : X.HasAmpleFanoRoot k r =
      (1 ≤ r ∧ ∃ h : LineBundleClass X, h.IsAmple ∧ anticanonicalClass k X = h ^ r) := rfl

/-- Characterization of `AlgebraicGeometry.Scheme.HasAmpleFanoRoot`. -/
@[grind =]
theorem hasAmpleFanoRoot_iff (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] {r : ℕ} : X.HasAmpleFanoRoot k r ↔
      1 ≤ r ∧ ∃ h : LineBundleClass X, h.IsAmple ∧ anticanonicalClass k X = h ^ r := Iff.rfl

end Scheme

/-! ### 2. Multiplicative Duality, Constant-Rank Identification, Restriction, and Affine Space -/

section Duality

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [Smooth (X ↘ Spec (.of R))]

/-- Tensor evaluation $\omega_{X/R} \otimes \omega_{X/R}^\vee \cong \mathcal{O}_X$. -/
noncomputable def canonicalTensorAnticanonicalIsoTrivial :
    InvertibleSheaf.tensorProduct (canonicalSheaf R X) (anticanonicalSheaf R X) ≅
      InvertibleSheaf.trivial X := InvertibleSheaf.tensorDualIso (canonicalSheaf R X)

/-- In $\mathrm{Pic}(X)$, $\alpha_{X/R} = \kappa_{X/R}^{-1}$. -/
theorem anticanonicalClass_eq_inv_canonicalClass :
    anticanonicalClass R X = (canonicalClass R X)⁻¹ := (LineBundleClass.inv_mk _).symm

/-- In $\mathrm{Pic}(X)$, $\kappa_{X/R} \cdot \alpha_{X/R} = 1$. -/
@[simp, grind =]
theorem canonicalClass_mul_anticanonicalClass :
    canonicalClass R X * anticanonicalClass R X = 1 := by
  rw [anticanonicalClass_eq_inv_canonicalClass, mul_inv_cancel]

/-- In $\mathrm{Pic}(X)$, $\alpha_{X/R} \cdot \kappa_{X/R} = 1$. -/
@[simp, grind =]
theorem anticanonicalClass_mul_canonicalClass :
    anticanonicalClass R X * canonicalClass R X = 1 := by
  rw [anticanonicalClass_eq_inv_canonicalClass, inv_mul_cancel]

end Duality

section ConstantRank

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- $\Omega^1_{X/R}$ bundled at constant rank $n$ when $X / R$ has relative dimension $n$. -/
noncomputable def fixedRankRelativeDifferentials (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] : FiniteLocallyFreeSheaf.FixedRank X n :=
  let _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  ⟨FiniteLocallyFreeSheaf.relativeDifferentials R X,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ n).mpr
      (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R n)⟩

/-- Underlying finite locally free sheaf of `fixedRankRelativeDifferentials`. -/
@[simp, grind =]
theorem fixedRankRelativeDifferentials_obj (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    (fixedRankRelativeDifferentials R X n).obj =
      FiniteLocallyFreeSheaf.relativeDifferentials R X := rfl

/-- In constant relative dimension $n$, $\omega_{X/R} \cong \bigwedge^n \Omega^1_{X/R}$. -/
noncomputable def canonicalSheafIsoDeterminant (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    canonicalSheaf R X ≅
      (FiniteLocallyFreeSheaf.determinant X n).obj (fixedRankRelativeDifferentials R X n) :=
  let _ := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  FiniteLocallyFreeSheaf.detIsoDeterminant (fixedRankRelativeDifferentials R X n)

/-- In relative dimension $0$ ($X$ étale over $R$), $\omega_{X/R} \cong \mathcal{O}_X$. -/
noncomputable def canonicalSheafIsoTrivialOfEtale
    [SmoothOfRelativeDimension 0 (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth 0 (X ↘ Spec (.of R))
    canonicalSheaf R X ≅ InvertibleSheaf.trivial X :=
  canonicalSheafIsoDeterminant R X 0 ≪≫
    (FiniteLocallyFreeSheaf.determinantZeroIso X).app (fixedRankRelativeDifferentials R X 0)

/-- For $X$ smooth of relative dimension $0$ over $\mathrm{Spec}(R)$, $\kappa_{X/R} = 1$. -/
theorem canonicalClass_eq_one_of_smoothOfRelativeDimension_zero
    [SmoothOfRelativeDimension 0 (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth 0 (X ↘ Spec (.of R))
    canonicalClass R X = 1 := by
  let _ := SmoothOfRelativeDimension.smooth 0 (X ↘ Spec (.of R))
  rw [canonicalClass_def, ← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (canonicalSheafIsoTrivialOfEtale R X)⟩

/-- For $X$ smooth of relative dimension $0$ over $\mathrm{Spec}(R)$, $\alpha_{X/R} = 1$. -/
theorem anticanonicalClass_eq_one_of_smoothOfRelativeDimension_zero
    [SmoothOfRelativeDimension 0 (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth 0 (X ↘ Spec (.of R))
    anticanonicalClass R X = 1 := by
  let _ := SmoothOfRelativeDimension.smooth 0 (X ↘ Spec (.of R))
  rw [anticanonicalClass_eq_inv_canonicalClass,
    canonicalClass_eq_one_of_smoothOfRelativeDimension_zero R X, inv_one]

/-- In relative dimension $1$, $\omega_{X/R} \cong \Omega^1_{X/R}$ as invertible sheaves. -/
noncomputable def canonicalSheafIsoRelativeDifferentials
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
    canonicalSheaf R X ≅ InvertibleSheaf.relativeDifferentials R X := by
  let _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  refine ObjectProperty.isoMk (SheafOfModules.isInvertible X)
    (((SheafOfModules.isInvertible X).ι.mapIso (canonicalSheafIsoDeterminant R X 1)) ≪≫
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.determinantOneIso X).app
          (fixedRankRelativeDifferentials R X 1))) ≪≫ eqToIso ?_)
  change (FiniteLocallyFreeSheaf.relativeDifferentials R X).obj =
    (InvertibleSheaf.relativeDifferentials R X).obj
  rw [FiniteLocallyFreeSheaf.relativeDifferentials_obj, InvertibleSheaf.relativeDifferentials_obj]

/-- In relative dimension $1$, $\kappa_{X/R} = [\Omega^1_{X/R}] \in \mathrm{Pic}(X)$. -/
theorem canonicalClass_eq_mk_relativeDifferentials
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
    canonicalClass R X = LineBundleClass.mk (InvertibleSheaf.relativeDifferentials R X) :=
  LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(SheafOfModules.isInvertible X).ι.mapIso (canonicalSheafIsoRelativeDifferentials R X)⟩

/-- In relative dimension $1$, $\mathcal{T}_{X/R} \cong \omega_{X/R}^\vee$. -/
noncomputable def relativeTangentSheafIsoAnticanonicalSheaf
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
    (relativeTangentSheaf R X).obj ≅ (anticanonicalSheaf R X).obj :=
  let _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  have h1 : (relativeTangentSheaf R X).obj = (SheafOfModules.isInvertible X).ι.obj
      (InvertibleSheaf.dual (InvertibleSheaf.relativeDifferentials R X)) := by
    change _ = (InvertibleSheaf.dual (InvertibleSheaf.relativeDifferentials R X)).obj
    rw [relativeTangentSheaf_obj, InvertibleSheaf.dual_obj,
      InvertibleSheaf.relativeDifferentials_obj]; rfl
  eqToIso h1 ≪≫ (SheafOfModules.isInvertible X).ι.mapIso
    (InvertibleSheaf.dualCongr (canonicalSheafIsoRelativeDifferentials R X).symm)

end ConstantRank

section OpenImmersionOverRing

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]

/-- Any open subscheme $j : Y \hookrightarrow X$ over $\mathrm{Spec}(R)$ inherits smoothness. -/
theorem smooth_of_isOpenImmersion (j : Y ⟶ X) [IsOpenImmersion j] [j.IsOver (Spec (.of R))] :
    Smooth (Y ↘ Spec (.of R)) := by rw [← comp_over j (Spec (.of R))]; infer_instance

/-- Restriction isomorphism $j^* \Omega^1_{X/R} \cong \Omega^1_{Y/R}$ along an open immersion. -/
noncomputable def pullbackRelativeDifferentialsIso (j : Y ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of R))] :
    let _ := smooth_of_isOpenImmersion R j
    (FiniteLocallyFreeSheaf.pullback j).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X) ≅
      FiniteLocallyFreeSheaf.relativeDifferentials R Y :=
  let _ := smooth_of_isOpenImmersion R j
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree Y)
    (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj j _).trans
        (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X))) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback j).app (X.relativeDifferentials R)).symm ≪≫
      relativeDifferentialsRestrictIso R j ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R Y).symm)

/-- Restriction isomorphism $j^* \omega_{X/R} \cong \omega_{Y/R}$ along an open immersion. -/
noncomputable def pullbackCanonicalSheafIso (j : Y ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of R))] :
    let _ := smooth_of_isOpenImmersion R j
    (InvertibleSheaf.pullback j).obj (canonicalSheaf R X) ≅ canonicalSheaf R Y :=
  let _ := smooth_of_isOpenImmersion R j
  FiniteLocallyFreeSheaf.pullbackDetIso j (FiniteLocallyFreeSheaf.relativeDifferentials R X) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
    (FiniteLocallyFreeSheaf.determinantCore Y).mapIso
      (Core.isoMk (pullbackRelativeDifferentialsIso R j)) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)

/-- Open-immersion isomorphism $j^* \omega_{X/R}^\vee \cong \omega_{Y/R}^\vee$. -/
noncomputable def pullbackAnticanonicalSheafIso (j : Y ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of R))] :
    let _ := smooth_of_isOpenImmersion R j
    (InvertibleSheaf.pullback j).obj (anticanonicalSheaf R X) ≅ anticanonicalSheaf R Y :=
  let _ := smooth_of_isOpenImmersion R j
  let L := canonicalSheaf R X
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have hL1 : (SheafOfModules.isInvertible Y).ι.obj
      ((InvertibleSheaf.pullback j).obj (InvertibleSheaf.dual L)) =
      (Scheme.Modules.isFiniteLocallyFree Y).ι.obj
        ((FiniteLocallyFreeSheaf.pullback j).obj (FiniteLocallyFreeSheaf.dual E)) := by
    change ((InvertibleSheaf.pullback j).obj (InvertibleSheaf.dual L)).obj =
      ((FiniteLocallyFreeSheaf.pullback j).obj (FiniteLocallyFreeSheaf.dual E)).obj
    rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.dual_obj,
      FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.dual_obj,
      ObjectProperty.ιOfLE_obj_obj]; rfl
  have hL2 : (Scheme.Modules.isFiniteLocallyFree Y).ι.obj
      (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback j).obj E)) =
      (SheafOfModules.isInvertible Y).ι.obj
        (InvertibleSheaf.dual ((InvertibleSheaf.pullback j).obj L)) := by
    change (FiniteLocallyFreeSheaf.dual ((FiniteLocallyFreeSheaf.pullback j).obj E)).obj =
      (InvertibleSheaf.dual ((InvertibleSheaf.pullback j).obj L)).obj
    rw [FiniteLocallyFreeSheaf.dual_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
      ObjectProperty.ιOfLE_obj_obj, InvertibleSheaf.dual_obj, InvertibleSheaf.pullback_obj_obj]; rfl
  ObjectProperty.isoMk (SheafOfModules.isInvertible Y) (eqToIso hL1 ≪≫
    (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso j E) ≪≫
      eqToIso hL2) ≪≫ InvertibleSheaf.dualCongr (pullbackCanonicalSheafIso R j)

/-- Open-immersion pullback satisfies $j^* \kappa_{X/R} = \kappa_{Y/R}$ in $\mathrm{Pic}(Y)$. -/
theorem pullback_canonicalClass_of_isOpenImmersion (j : Y ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of R))] :
    let _ := smooth_of_isOpenImmersion R j
    LineBundleClass.pullback j (canonicalClass R X) = canonicalClass R Y := by
  let _ := smooth_of_isOpenImmersion R j
  change LineBundleClass.pullback j (canonicalClass R X) = canonicalClass R Y
  rw [canonicalClass_def R X, LineBundleClass.pullback_mk, canonicalClass_def R Y,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y).ι.mapIso (pullbackCanonicalSheafIso R j)⟩

/-- Open-immersion pullback satisfies $j^* \alpha_{X/R} = \alpha_{Y/R}$ in $\mathrm{Pic}(Y)$. -/
theorem pullback_anticanonicalClass_of_isOpenImmersion (j : Y ⟶ X) [IsOpenImmersion j]
    [j.IsOver (Spec (.of R))] :
    let _ := smooth_of_isOpenImmersion R j
    LineBundleClass.pullback j (anticanonicalClass R X) = anticanonicalClass R Y := by
  let _ := smooth_of_isOpenImmersion R j
  change LineBundleClass.pullback j (anticanonicalClass R X) = anticanonicalClass R Y
  rw [anticanonicalClass_def R X, LineBundleClass.pullback_mk, anticanonicalClass_def R Y,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y).ι.mapIso (pullbackAnticanonicalSheafIso R j)⟩

/-- Isomorphism pullback satisfies $e^* \kappa_{X/R} = \kappa_{Y/R}$ in $\mathrm{Pic}(Y)$. -/
theorem pullback_canonicalClass_of_iso (e : Y ≅ X) [e.hom.IsOver (Spec (.of R))] :
    let _ := smooth_of_isOpenImmersion R e.hom
    LineBundleClass.pullback e.hom (canonicalClass R X) = canonicalClass R Y :=
  pullback_canonicalClass_of_isOpenImmersion R e.hom

/-- Isomorphism pullback satisfies $e^* \alpha_{X/R} = \alpha_{Y/R}$ in $\mathrm{Pic}(Y)$. -/
theorem pullback_anticanonicalClass_of_iso (e : Y ≅ X) [e.hom.IsOver (Spec (.of R))] :
    let _ := smooth_of_isOpenImmersion R e.hom
    LineBundleClass.pullback e.hom (anticanonicalClass R X) = anticanonicalClass R Y :=
  pullback_anticanonicalClass_of_isOpenImmersion R e.hom

end OpenImmersionOverRing

section IsoInvarianceOverField

private theorem isSmoothFanoOver_of_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] (f : X ⟶ Y) [IsIso f]
    [f.IsOver (Spec (.of k))] (hY : Y.IsSmoothFanoOver k) : X.IsSmoothFanoOver k := by
  have _ : Smooth (Y ↘ Spec (.of k)) := hY.smooth
  have hsX : Smooth (X ↘ Spec (.of k)) := smooth_of_isOpenImmersion k f
  have _ : Smooth (X ↘ Spec (.of k)) := hsX
  have hpX : IsProper (X ↘ Spec (.of k)) := by
    have _ : IsProper (Y ↘ Spec (.of k)) := hY.isProper
    rwa [← comp_over f (Spec (.of k)), MorphismProperty.cancel_left_of_respectsIso @IsProper]
  have hα : LineBundleClass.pullback f (anticanonicalClass k Y) = anticanonicalClass k X :=
    pullback_anticanonicalClass_of_isOpenImmersion k f
  exact ⟨hY.nonempty.map (inv f).base, hsX, hpX,
    hα ▸ hY.isAmple_anticanonicalClass.pullback_of_isAffineHom f⟩

/-- `IsSmoothFanoOver k` is invariant under isomorphism of schemes over $\mathrm{Spec}(k)$. -/
theorem Scheme.isSmoothFanoOver_congr {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] (e : Y ≅ X)
    [e.hom.IsOver (Spec (.of k))] : Y.IsSmoothFanoOver k ↔ X.IsSmoothFanoOver k := by
  have _ : e.inv.IsOver (Spec (.of k)) := ⟨by rw [Iso.inv_comp_eq, comp_over e.hom (Spec (.of k))]⟩
  exact ⟨isSmoothFanoOver_of_iso e.inv, isSmoothFanoOver_of_iso e.hom⟩

private theorem hasAmpleFanoRoot_of_openImmersion_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [Smooth (Y ↘ Spec (.of k))] (f : X ⟶ Y) [IsIso f]
    [f.IsOver (Spec (.of k))] {r : ℕ} (hY : Y.HasAmpleFanoRoot k r) : X.HasAmpleFanoRoot k r := by
  obtain ⟨hr, h, hamp, hpow⟩ := hY
  have hα : LineBundleClass.pullback f (anticanonicalClass k Y) = anticanonicalClass k X :=
    pullback_anticanonicalClass_of_isOpenImmersion k f
  refine ⟨hr, LineBundleClass.pullback f h, hamp.pullback_of_isAffineHom f, ?_⟩
  rw [← hα, hpow, ← LineBundleClass.pullbackHom_apply, map_pow, LineBundleClass.pullbackHom_apply]

/-- `HasAmpleFanoRoot k r` is invariant under $k$-isomorphism of smooth schemes. -/
theorem Scheme.hasAmpleFanoRoot_congr {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [Smooth (Y ↘ Spec (.of k))]
    (e : Y ≅ X) [e.hom.IsOver (Spec (.of k))] {r : ℕ} :
    Y.HasAmpleFanoRoot k r ↔ X.HasAmpleFanoRoot k r := by
  have _ : e.inv.IsOver (Spec (.of k)) := ⟨by rw [Iso.inv_comp_eq, comp_over e.hom (Spec (.of k))]⟩
  exact ⟨hasAmpleFanoRoot_of_openImmersion_iso e.inv, hasAmpleFanoRoot_of_openImmersion_iso e.hom⟩

end IsoInvarianceOverField

section AffineSpaceTriviality

/-- $\mathbb{A}^n_R$ is smooth of relative dimension $n$ over $\mathrm{Spec}(R)$. -/
instance instSmoothOfRelativeDimensionMvPolynomialRing (R : Type u) [CommRing R] (n : ℕ) :
    SmoothOfRelativeDimension n (Spec (.of (MvPolynomial (Fin n) R)) ↘ Spec (.of R)) := by
  rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin n)
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr hstd)

/-- $\mathrm{Spec}(R[T_1, \dots, T_n])$ is smooth over $\mathrm{Spec}(R)$. -/
instance instSmoothMvPolynomialRing (R : Type u) [CommRing R] (n : ℕ) :
    Smooth (Spec (.of (MvPolynomial (Fin n) R)) ↘ Spec (.of R)) :=
  SmoothOfRelativeDimension.smooth n _

/-- $\Omega^1_{\mathbb{A}^n_R / R}$ is free of rank $n$ on $\mathrm{d}T_1, \dots, \mathrm{d}T_n$. -/
noncomputable def relativeDifferentialsMvPolynomialIsoFree (R : Type u) [CommRing R] (n : ℕ) :
    FiniteLocallyFreeSheaf.relativeDifferentials R (Spec (.of (MvPolynomial (Fin n) R))) ≅
      FiniteLocallyFreeSheaf.free (Spec (.of (MvPolynomial (Fin n) R))) (ULift.{u} (Fin n)) :=
  let b := (KaehlerDifferential.mvPolynomialBasis R (Fin n)).reindex (Equiv.ulift (α := Fin n)).symm
  ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree _)
    (eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R _) ≪≫
      relativeDifferentialsSpecIso R (.of (MvPolynomial (Fin n) R)) ≪≫
      (tilde.functor (.of (MvPolynomial (Fin n) R))).mapIso b.repr.toModuleIso ≪≫
      tildeFinsupp (ULift.{u} (Fin n)) ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj _ _).symm)

/-- On $\mathbb{A}^n_R$, $\omega_{\mathbb{A}^n_R / R} \cong \mathcal{O}_{\mathbb{A}^n_R}$. -/
noncomputable def canonicalSheafMvPolynomialIsoTrivial (R : Type u) [CommRing R] (n : ℕ) :
    canonicalSheaf R (Spec (.of (MvPolynomial (Fin n) R))) ≅
      InvertibleSheaf.trivial (Spec (.of (MvPolynomial (Fin n) R))) :=
  let A := Spec (.of (MvPolynomial (Fin n) R))
  have h1 : canonicalSheaf R A = (FiniteLocallyFreeSheaf.determinantCore A).obj
      ⟨FiniteLocallyFreeSheaf.relativeDifferentials R A⟩ :=
    (FiniteLocallyFreeSheaf.determinantCore_obj _).symm
  have h2 : (FiniteLocallyFreeSheaf.determinantCore A).obj
        ⟨FiniteLocallyFreeSheaf.free A (ULift.{u} (Fin n))⟩ =
      FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.FixedRank.free A n).obj := by
    rw [FiniteLocallyFreeSheaf.determinantCore_obj, FiniteLocallyFreeSheaf.FixedRank.free_obj]
  eqToIso h1 ≪≫ (FiniteLocallyFreeSheaf.determinantCore A).mapIso
      (Core.isoMk (relativeDifferentialsMvPolynomialIsoFree R n)) ≪≫ eqToIso h2 ≪≫
    FiniteLocallyFreeSheaf.detIsoDeterminant (FiniteLocallyFreeSheaf.FixedRank.free A n) ≪≫
    FiniteLocallyFreeSheaf.determinantFreeIso A n

/-- On $\mathbb{A}^n_R = \mathrm{Spec}(R[T_1, \dots, T_n])$, $\kappa_{\mathbb{A}^n_R / R} = 1$. -/
@[simp, grind =]
theorem canonicalClass_mvPolynomial (R : Type u) [CommRing R] (n : ℕ) :
    canonicalClass R (Spec (.of (MvPolynomial (Fin n) R))) = 1 := by
  rw [canonicalClass_def, ← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible _).ι.mapIso (canonicalSheafMvPolynomialIsoTrivial R n)⟩

/-- On $\mathbb{A}^n_R = \mathrm{Spec}(R[T_1, \dots, T_n])$, $\alpha_{\mathbb{A}^n_R / R} = 1$. -/
@[simp, grind =]
theorem anticanonicalClass_mvPolynomial (R : Type u) [CommRing R] (n : ℕ) :
    anticanonicalClass R (Spec (.of (MvPolynomial (Fin n) R))) = 1 := by
  rw [anticanonicalClass_eq_inv_canonicalClass, canonicalClass_mvPolynomial, inv_one]

/-- Over any field $k$, relative affine $n$-space over $\mathrm{Spec}(k)$ is smooth. -/
instance instSmoothAffineSpaceFin (k : Type u) [Field k] (n : ℕ) :
    Smooth (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) := by
  have _ : (Spec.mvPolynomialIsoAffineSpace k n).inv.IsOver (Spec (.of k)) :=
    ⟨Spec.mvPolynomialIsoAffineSpace_inv_over k n⟩
  exact smooth_of_isOpenImmersion k (Spec.mvPolynomialIsoAffineSpace k n).inv

/-- On relative affine $n$-space over a field $k$, $\kappa_{\mathbb{A}^n_k / k} = 1$. -/
@[simp, grind =]
theorem canonicalClass_affineSpace (k : Type u) [Field k] (n : ℕ) :
    canonicalClass k 𝔸(ULift.{u} (Fin n); Spec (.of k)) = 1 := by
  have _ : (Spec.mvPolynomialIsoAffineSpace k n).inv.IsOver (Spec (.of k)) :=
    ⟨Spec.mvPolynomialIsoAffineSpace_inv_over k n⟩
  have hκ : LineBundleClass.pullback (Spec.mvPolynomialIsoAffineSpace k n).inv
      (canonicalClass k (Spec (.of (MvPolynomial (Fin n) k)))) =
      canonicalClass k 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
    pullback_canonicalClass_of_isOpenImmersion k (Spec.mvPolynomialIsoAffineSpace k n).inv
  rw [← hκ, canonicalClass_mvPolynomial, LineBundleClass.pullback_one]

/-- On relative affine $n$-space over a field $k$, $\alpha_{\mathbb{A}^n_k / k} = 1$. -/
@[simp, grind =]
theorem anticanonicalClass_affineSpace (k : Type u) [Field k] (n : ℕ) :
    anticanonicalClass k 𝔸(ULift.{u} (Fin n); Spec (.of k)) = 1 := by
  rw [anticanonicalClass_eq_inv_canonicalClass, canonicalClass_affineSpace, inv_one]

/-- Over any field $k$ and $n \in \mathbb{N}$, $\mathrm{Spec}(k[T_1, \dots, T_n])$ is nonempty. -/
theorem nonempty_mvPolynomial_field (k : Type u) [Field k] (n : ℕ) :
    Nonempty (Spec (.of (MvPolynomial (Fin n) k))) := inferInstance

/-- On $\mathrm{Spec}(R[T_1, \dots, T_n])$, $\alpha_{\mathbb{A}^n_R / R} = 1$ is ample. -/
theorem isAmple_anticanonicalClass_mvPolynomial (R : Type u) [CommRing R] (n : ℕ) :
    (anticanonicalClass R (Spec (.of (MvPolynomial (Fin n) R)))).IsAmple := by
  rw [anticanonicalClass_mvPolynomial, LineBundleClass.isAmple_one_iff]; infer_instance

/-- For $n \ge 1$ over a field $k$, $\mathrm{Spec}(k[T_1, \dots, T_n])$ is not proper over $k$. -/
theorem not_isProper_mvPolynomial_of_one_le (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsProper (Spec (.of (MvPolynomial (Fin n) k)) ↘ Spec (.of k)) := by
  rw [Spec.isProper_mvPolynomial_iff]; omega

/-- For $n \ge 1$, $\mathbb{A}^n_k$ is not smooth Fano over $k$ (failing properness). -/
theorem not_isSmoothFanoOver_mvPolynomial (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    ¬ (Spec (.of (MvPolynomial (Fin n) k))).IsSmoothFanoOver k := fun hF ↦
  not_isProper_mvPolynomial_of_one_le k hn hF.isProper

/-- For $n \ge 1$, relative affine $n$-space over $k$ is **not** smooth Fano over $k$. -/
theorem not_isSmoothFanoOver_affineSpace (k : Type u) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    ¬ 𝔸(ULift.{u} (Fin n); Spec (.of k)).IsSmoothFanoOver k := by
  have _ : (Spec.mvPolynomialIsoAffineSpace k n).hom.IsOver (Spec (.of k)) :=
    ⟨Spec.mvPolynomialIsoAffineSpace_hom_over k n⟩
  rw [← Scheme.isSmoothFanoOver_congr (Spec.mvPolynomialIsoAffineSpace k n)]
  exact not_isSmoothFanoOver_mvPolynomial k hn

end AffineSpaceTriviality

/-! ### 3. Fano Root Propagation, Curve Classification, $\mathbb{P}^1_k$, and Elliptic Curves -/

section FanoRootPropagation

/-- Admitting an $r$-th ample Fano root implies that $\alpha_{X/k}$ is ample. -/
theorem Scheme.HasAmpleFanoRoot.isAmple_anticanonicalClass {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] {r : ℕ}
    (hr : X.HasAmpleFanoRoot k r) : (anticanonicalClass k X).IsAmple := by
  obtain ⟨hr1, h, hamp, hpow⟩ := hr; exact hpow ▸ hamp.pow hr1

/-- A nonempty proper smooth $k$-scheme with an $r$-th ample Fano root is smooth Fano over $k$. -/
theorem Scheme.HasAmpleFanoRoot.isSmoothFanoOver {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [Nonempty X] [IsProper (X ↘ Spec (.of k))]
    [hs : Smooth (X ↘ Spec (.of k))] {r : ℕ} (hr : X.HasAmpleFanoRoot k r) :
    X.IsSmoothFanoOver k := ⟨inferInstance, hs, inferInstance, hr.isAmple_anticanonicalClass⟩

/-- If $r_1 \mid r_2$ ($r_1 \ge 1$), an $r_2$-th ample Fano root induces an $r_1$-th root. -/
theorem Scheme.HasAmpleFanoRoot.of_dvd {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] {r₁ r₂ : ℕ}
    (hdvd : r₁ ∣ r₂) (hr₁ : 1 ≤ r₁) (h₂ : X.HasAmpleFanoRoot k r₂) :
    X.HasAmpleFanoRoot k r₁ := by
  obtain ⟨hr₂, h, hamp, hpow⟩ := h₂
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 0 < m := by by_contra hm0; simp only [not_lt, Nat.le_zero] at hm0; subst hm0; omega
  exact ⟨hr₁, h ^ m, hamp.pow hm, by rw [hpow, mul_comm, pow_mul]⟩

end FanoRootPropagation

section SmoothProperCurveDichotomy

variable (k : Type u) [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))]
  [IsIntegral C] [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]

/-- $H^1(C, \mathcal{O}_C)$ is finite-dimensional on a smooth proper integral curve $C / k$. -/
instance instFiniteDimensionalCohomologyOneSmoothCurve :
    FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
  finiteDimensional_cohomology_one_trivial_of_smooth k C

private theorem finiteDimensional_cohomology_zero_trivial_curve :
    FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 0) := by
  have _ : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := C) k
  have _ : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have hdim1 : topologicalKrullDim C = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k
  have _ : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim1.le)
  exact InvertibleSheaf.finiteDimensional_cohomology_zero k
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) (C ↘ Spec (.of k)))
    (InvertibleSheaf.trivial C)

/-- Every ample $a \in \mathrm{Pic}(C)$ on a smooth proper curve $C / k$ has $\deg_k(a) > 0$. -/
theorem eulerDegree_pos_of_isAmple_curve {a : LineBundleClass C} (ha : a.IsAmple) :
    0 < LineBundleClass.eulerDegree k a := by
  have _ : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have _ : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := C) k
  have _ : Fact (∀ y : C, Order.coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  have _ := finiteDimensional_cohomology_zero_trivial_curve k C
  obtain ⟨x⟩ : Nonempty C := inferInstance
  obtain ⟨n, hn, L, hL, s, hxs, -⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  have hs : s ≠ 0 := fun hs0 ↦ by rw [hs0, Scheme.Modules.nonvanishingLocus_zero] at hxs; exact hxs
  have hne0 : L.eulerDegree k ≠ 0 := fun hdeg0 ↦ by
    have hL1 : LineBundleClass.mk L = 1 := (L.eulerDegree_eq_zero_iff_of_ne_zero k s hs).mp hdeg0
    have ha1 : (1 : LineBundleClass C).IsAmple := hL1 ▸ hL ▸ ha.pow hn
    exact Scheme.not_isQuasiAffine_of_isProper_of_topologicalKrullDim_pos (K := k)
      (by rw [Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k]; decide) inferInstance
      (LineBundleClass.isAmple_one_iff.mp ha1)
  have hposL := lt_of_le_of_ne (L.eulerDegree_nonneg_of_ne_zero k s hs) hne0.symm
  rw [← LineBundleClass.eulerDegree_mk, hL, ← zpow_natCast, LineBundleClass.eulerDegree_zpow]
    at hposL
  exact pos_of_mul_pos_right hposL (Int.natCast_nonneg n)

/-- On a smooth proper curve $C / k$ with exact constant field, $\deg_k(\kappa_{C/k}) = 2 g - 2$. -/
theorem eulerDegree_canonicalClass_curve
    (hk : let _ := Scheme.functionFieldBaseAlgebra k C; IsIntegrallyClosedIn k C.functionField) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
    LineBundleClass.eulerDegree k (canonicalClass k C) = 2 * (C.genus k : ℤ) - 2 := by
  let _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  let _ := Scheme.functionFieldBaseAlgebra k C
  have _ : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have _ : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  have _ : C.IsSeparated := Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of k))
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := C) k
  have _ : SheafOfModules.isInvertible C (C.relativeDifferentials k) :=
    isInvertible_relativeDifferentials k
  have hmk : canonicalClass k C =
      LineBundleClass.mk (⟨C.relativeDifferentials k, inferInstance⟩ : InvertibleSheaf C) :=
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible C).ι.mapIso (canonicalSheafIsoRelativeDifferentials k C) ≪≫
        eqToIso (InvertibleSheaf.relativeDifferentials_obj k C)⟩
  rw [hmk, LineBundleClass.eulerDegree_mk]
  exact eulerDegree_relativeDifferentials (Scheme.IsCurveOver.isFunctionField (k := k)) hk
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.IsCurveOver.valuativeCriterion_existence k C)

/-- On a smooth proper curve $C / k$ with exact constant field, $\deg_k(\alpha_{C/k}) = 2 - 2 g$. -/
theorem eulerDegree_anticanonicalClass_curve
    (hk : let _ := Scheme.functionFieldBaseAlgebra k C; IsIntegrallyClosedIn k C.functionField) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
    LineBundleClass.eulerDegree k (anticanonicalClass k C) = 2 - 2 * (C.genus k : ℤ) := by
  let _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have _ : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := C) k
  rw [anticanonicalClass_eq_inv_canonicalClass,
    LineBundleClass.eulerDegree_inv k (Scheme.IsCurveOver.coheight_le_one (k := k)),
    eulerDegree_canonicalClass_curve k C hk]; ring

/-- Smooth Fano curves $C / k$ satisfy $\deg_k(\alpha_{C/k}) > 0$. -/
theorem eulerDegree_anticanonicalClass_pos_of_isSmoothFanoOver (hF : C.IsSmoothFanoOver k) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
    0 < LineBundleClass.eulerDegree k (anticanonicalClass k C) :=
  eulerDegree_pos_of_isAmple_curve k C hF.isAmple_anticanonicalClass

/-- Smooth Fano curves $C / k$ with exact constant field have genus $g = 0$. -/
theorem genus_eq_zero_of_isSmoothFanoOver
    (hk : let _ := Scheme.functionFieldBaseAlgebra k C; IsIntegrallyClosedIn k C.functionField)
    (hF : C.IsSmoothFanoOver k) : C.genus k = 0 := by
  have hpos := eulerDegree_anticanonicalClass_pos_of_isSmoothFanoOver k C hF
  rw [eulerDegree_anticanonicalClass_curve k C hk] at hpos; omega

/-- Curves $C / k$ with exact constant field and $g \ge 1$ satisfy $\deg_k(\alpha_{C/k}) \le 0$. -/
theorem eulerDegree_anticanonicalClass_nonpos_of_one_le_genus
    (hk : let _ := Scheme.functionFieldBaseAlgebra k C; IsIntegrallyClosedIn k C.functionField)
    (hg : 1 ≤ C.genus k) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
    LineBundleClass.eulerDegree k (anticanonicalClass k C) ≤ 0 := by
  let _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  rw [eulerDegree_anticanonicalClass_curve k C hk]; omega

/-- Smooth proper curves $C / k$ with exact constant field and $g \ge 1$ are not smooth Fano. -/
theorem not_isSmoothFanoOver_of_one_le_genus
    (hk : let _ := Scheme.functionFieldBaseAlgebra k C; IsIntegrallyClosedIn k C.functionField)
    (hg : 1 ≤ C.genus k) : ¬ C.IsSmoothFanoOver k := fun hF ↦ by
  have hg0 := genus_eq_zero_of_isSmoothFanoOver k C hk hF; omega

/-- For $g \ge 2$ and $m \ge 1$, $\Gamma(C, (\omega_{C/k}^\vee)^{\otimes m}) = 0$. -/
theorem subsingleton_globalSections_npow_anticanonicalSheaf
    (hk : let _ := Scheme.functionFieldBaseAlgebra k C; IsIntegrallyClosedIn k C.functionField)
    (hg : 2 ≤ C.genus k) {m : ℕ} (hm : 1 ≤ m) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
    Subsingleton Γ((InvertibleSheaf.npow (anticanonicalSheaf k C) m).obj, ⊤) := by
  let _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have _ : C.IsCurveOver k := Scheme.IsCurveOver.of_smooth k C
  have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := C) k
  have _ : Fact (∀ y : C, Order.coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  have _ := finiteDimensional_cohomology_zero_trivial_curve k C
  refine (subsingleton_iff_forall_eq 0).mpr fun s ↦ ?_
  by_contra hs
  have hnonneg :=
    (InvertibleSheaf.npow (anticanonicalSheaf k C) m).eulerDegree_nonneg_of_ne_zero k s hs
  rw [← LineBundleClass.eulerDegree_mk, InvertibleSheaf.mk_npow, mk_anticanonicalSheaf,
    ← zpow_natCast, LineBundleClass.eulerDegree_zpow, eulerDegree_anticanonicalClass_curve k C hk]
    at hnonneg
  have hneg : (m : ℤ) * (2 - 2 * (C.genus k : ℤ)) < 0 :=
    mul_neg_of_pos_of_neg (by omega) (by omega)
  omega

/-- For $g \ge 2$ and $m \ge 1$, $H^0(C, (\omega_{C/k}^\vee)^{\otimes m}) = 0$. -/
theorem subsingleton_cohomology_zero_npow_anticanonicalSheaf
    (hk : let _ := Scheme.functionFieldBaseAlgebra k C; IsIntegrallyClosedIn k C.functionField)
    (hg : 2 ≤ C.genus k) {m : ℕ} (hm : 1 ≤ m) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
    Subsingleton
      (Scheme.Modules.Cohomology (InvertibleSheaf.npow (anticanonicalSheaf k C) m).obj 0) :=
  let _ := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have _ := subsingleton_globalSections_npow_anticanonicalSheaf k C hk hg hm
  (Scheme.Modules.cohomologyZeroBaseLinearEquiv k C
    (InvertibleSheaf.npow (anticanonicalSheaf k C) m).obj).toEquiv.subsingleton

end SmoothProperCurveDichotomy

section ProjectiveLineAndEllipticCurve

/-- Over any commutative ring $R$, $\mathbb{P}^1_R$ is smooth over $\mathrm{Spec}(R)$. -/
instance instSmoothProjectiveLine (R : Type u) [CommRing R] :
    Smooth (projectiveLine R ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth 1 _

/-- The projective model of an elliptic Weierstrass curve $W / R$ is smooth over $R$. -/
instance instSmoothOverProjModel {R : Type u} [CommRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] : Smooth (W.projModel ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth 1 _

variable (k : Type u) [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)

/-- On $\mathbb{P}^1_k$, $\kappa_{\mathbb{P}^1_k / k} = [\mathcal{O}_{\mathbb{P}^1_k}(-2)]$. -/
theorem canonicalClass_projectiveLine :
    canonicalClass k (projectiveLine k) = LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 (-2), inferInstance⟩ : InvertibleSheaf (projectiveLine k)) := by
  have hk : let _ := Scheme.functionFieldBaseAlgebra k (projectiveLine k)
      IsIntegrallyClosedIn k (projectiveLine k).functionField := by
    let _ := Scheme.functionFieldBaseAlgebra k (projectiveLine k)
    exact (projectiveLine.functionFieldEquiv k).isIntegrallyClosedIn.mpr
      TauCeti.isIntegrallyClosedIn_ratFunc
  have hdeg := eulerDegree_canonicalClass_curve k (projectiveLine k) hk
  rw [projectiveLine.genus_eq_zero] at hdeg
  apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
  simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, hdeg,
    LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf]; norm_num

/-- On $\mathbb{P}^1_k$, $\alpha_{\mathbb{P}^1_k / k} = [\mathcal{O}_{\mathbb{P}^1_k}(2)]$. -/
theorem anticanonicalClass_projectiveLine :
    anticanonicalClass k (projectiveLine k) = LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 2, inferInstance⟩ : InvertibleSheaf (projectiveLine k)) := by
  rw [anticanonicalClass_eq_inv_canonicalClass, canonicalClass_projectiveLine k]
  apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
  simp only [Function.comp_apply, ofMul_inv, map_neg, projectiveLine.picardDegreeEquiv_apply,
    toMul_ofMul, LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf]; norm_num

/-- On $\mathbb{P}^1_k$, $\alpha_{\mathbb{P}^1_k / k} = [\mathcal{O}_{\mathbb{P}^1_k}(1)]^2$. -/
theorem anticanonicalClass_projectiveLine_eq_sq :
    anticanonicalClass k (projectiveLine k) = LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine k)) ^ 2 := by
  rw [anticanonicalClass_projectiveLine k]
  apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
  have _ : ∀ y : CodimensionOnePoint (projectiveLine k),
      IsDiscreteValuationRing ((projectiveLine k).presheaf.stalk (y : projectiveLine k)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine k) k
  have _ : Fact (∀ y : projectiveLine k, Order.coheight y ≤ 1) :=
    ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
    LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf, ← zpow_natCast,
    LineBundleClass.eulerDegree_zpow]; norm_num

/-- $\mathbb{P}^1_k$ admits a $2$-nd ample Fano root witnessed by $[\mathcal{O}(1)]$. -/
theorem hasAmpleFanoRoot_two_projectiveLine : (projectiveLine k).HasAmpleFanoRoot k 2 :=
  ⟨by decide, LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩,
    projectiveLine.isAmple_twistingSheaf_one k, anticanonicalClass_projectiveLine_eq_sq k⟩

/-- The projective line $\mathbb{P}^1_k$ over any field $k$ is a smooth Fano scheme over $k$. -/
instance instIsSmoothFanoOverProjectiveLine : (projectiveLine k).IsSmoothFanoOver k :=
  (hasAmpleFanoRoot_two_projectiveLine k).isSmoothFanoOver

/-- For $r \ge 3$, no $h \in \mathrm{Pic}(\mathbb{P}^1_k)$ has $h^r = \alpha_{\mathbb{P}^1_k/k}$. -/
theorem not_exists_pow_eq_anticanonicalClass_projectiveLine {r : ℕ} (hr : 3 ≤ r) :
    ¬ ∃ h : LineBundleClass (projectiveLine k),
      h ^ r = anticanonicalClass k (projectiveLine k) := by
  rintro ⟨h, hpow⟩
  have _ : ∀ y : CodimensionOnePoint (projectiveLine k),
      IsDiscreteValuationRing ((projectiveLine k).presheaf.stalk (y : projectiveLine k)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine k) k
  have _ : Fact (∀ y : projectiveLine k, Order.coheight y ≤ 1) :=
    ⟨Scheme.IsCurveOver.coheight_le_one (k := k)⟩
  have hdeg := congrArg (LineBundleClass.eulerDegree k) hpow
  rw [← zpow_natCast, LineBundleClass.eulerDegree_zpow, anticanonicalClass_projectiveLine k,
    LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf] at hdeg
  rcases le_or_gt (LineBundleClass.eulerDegree k h) 0 with hd | hd
  · have hle := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg r) hd; omega
  · nlinarith

/-- For every $r \ge 3$, $\mathbb{P}^1_k$ does **not** admit an $r$-th ample Fano root. -/
theorem not_hasAmpleFanoRoot_projectiveLine_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ¬ (projectiveLine k).HasAmpleFanoRoot k r := fun ⟨_, h, _, hpow⟩ ↦
  not_exists_pow_eq_anticanonicalClass_projectiveLine k hr ⟨h, hpow.symm⟩

/-- On $\mathbb{P}^1_k$, $\mathcal{T}_{\mathbb{P}^1_k / k}$ is isomorphic to $\mathcal{O}(2)$. -/
theorem nonempty_relativeTangentSheaf_projectiveLine_iso :
    Nonempty ((relativeTangentSheaf k (projectiveLine k)).obj ≅ Proj.twistingSheaf 𝒜 2) := by
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp (anticanonicalClass_projectiveLine k)
  exact ⟨relativeTangentSheafIsoAnticanonicalSheaf k (projectiveLine k) ≪≫ e⟩

/-- Isomorphism $\mathcal{T}_{\mathbb{P}^1_k / k} \cong \mathcal{O}(2)$ on $\mathbb{P}^1_k$. -/
noncomputable def relativeTangentSheafProjectiveLineIso :
    (relativeTangentSheaf k (projectiveLine k)).obj ≅ Proj.twistingSheaf 𝒜 2 :=
  (nonempty_relativeTangentSheaf_projectiveLine_iso k).some

/-- $H^0(\mathbb{P}^1_k, \mathcal{T}_{\mathbb{P}^1_k / k})$ is finite-dimensional over $k$. -/
instance instFiniteDimensionalCohomologyZeroTangentProjectiveLine :
    FiniteDimensional k
      (Scheme.Modules.Cohomology (relativeTangentSheaf k (projectiveLine k)).obj 0) :=
  Module.Finite.equiv (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
    (relativeTangentSheafProjectiveLineIso k) 0).symm

/-- On $\mathbb{P}^1_k$, $\dim_k H^0(\mathbb{P}^1_k, \mathcal{T}_{\mathbb{P}^1_k / k}) = 3$. -/
theorem finrank_cohomology_zero_tangent_projectiveLine :
    finrank k
      (Scheme.Modules.Cohomology (relativeTangentSheaf k (projectiveLine k)).obj 0) = 3 := by
  rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso k
    (relativeTangentSheafProjectiveLineIso k) 0).finrank_eq,
    projectiveLine.finrank_cohomology_zero_twistingSheaf]; norm_num

/-- Infinitesimal rigidity: $H^1(\mathbb{P}^1_k, \mathcal{T}_{\mathbb{P}^1_k / k}) = 0$. -/
theorem subsingleton_cohomology_one_tangent_projectiveLine :
    Subsingleton (Scheme.Modules.Cohomology (relativeTangentSheaf k (projectiveLine k)).obj 1) := by
  have _ : Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 2) 1) :=
    (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by norm_num) (by decide)
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
    (relativeTangentSheafProjectiveLineIso k) 1).toEquiv.subsingleton

/-- For $q \ge 2$, $H^q(\mathbb{P}^1_k, \mathcal{T}_{\mathbb{P}^1_k / k}) = 0$. -/
theorem subsingleton_cohomology_of_two_le_tangent_projectiveLine {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (Scheme.Modules.Cohomology (relativeTangentSheaf k (projectiveLine k)).obj q) := by
  have _ : Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒜 2) q) :=
    (Pi.basisFun k (Fin 2)).subsingleton_cohomology_proj_of_card_le _ q (by simpa using hq)
  exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
    (relativeTangentSheafProjectiveLineIso k) q).toEquiv.subsingleton

/-- Obstruction-space vanishing: $H^2(\mathbb{P}^1_k, \mathcal{T}_{\mathbb{P}^1_k / k}) = 0$. -/
theorem subsingleton_cohomology_two_tangent_projectiveLine :
    Subsingleton (Scheme.Modules.Cohomology (relativeTangentSheaf k (projectiveLine k)).obj 2) :=
  subsingleton_cohomology_of_two_le_tangent_projectiveLine k le_rfl

/-- The base field $k$ is integrally closed in $k(W.\mathrm{projModel})$. -/
theorem isIntegrallyClosedIn_functionField_projModel (W : WeierstrassCurve k) :
    let _ := Scheme.functionFieldBaseAlgebra k W.projModel
    IsIntegrallyClosedIn k W.projModel.functionField := by
  let _ := Scheme.functionFieldBaseAlgebra k W.projModel
  have _ : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) := by
    rw [WeierstrassCurve.over_projModel]; infer_instance
  exact isIntegrallyClosedIn_functionField_of_geometricallyIntegral

private theorem genus_projModel_eq_one (W : WeierstrassCurve k) [W.IsElliptic] :
    W.projModel.genus k = 1 := by
  let _ := Scheme.functionFieldBaseAlgebra k W.projModel
  have _ : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) := by
    rw [WeierstrassCurve.over_projModel]; infer_instance
  have hsm := Scheme.genus_eq_genus_functionField_of_smooth (k := k) W.projModel
  exact hsm.trans ((TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k)
    W.projModelFunctionFieldBaseAlgEquiv.symm.toRingEquiv
    W.projModelFunctionFieldBaseAlgEquiv.symm.commutes).trans W.toAffine.genus_functionField)

/-- For an elliptic Weierstrass curve $W / k$, $\deg_k(\alpha_{W.\mathrm{projModel}/k}) = 0$. -/
theorem eulerDegree_anticanonicalClass_projModel (W : WeierstrassCurve k) [W.IsElliptic] :
    LineBundleClass.eulerDegree k (anticanonicalClass k W.projModel) = 0 := by
  rw [eulerDegree_anticanonicalClass_curve k W.projModel
    (isIntegrallyClosedIn_functionField_projModel k W), genus_projModel_eq_one k W]; norm_num

/-- The projective model of an elliptic Weierstrass curve $W / k$ is **not** smooth Fano. -/
theorem not_isSmoothFanoOver_projModel (W : WeierstrassCurve k) [W.IsElliptic] :
    ¬ W.projModel.IsSmoothFanoOver k :=
  not_isSmoothFanoOver_of_one_le_genus k W.projModel
    (isIntegrallyClosedIn_functionField_projModel k W) (by rw [genus_projModel_eq_one k W])

end ProjectiveLineAndEllipticCurve

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses over $\mathbb{Q}$ -/

section Witnesses

private def ratEllipticWitness : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

private instance instIsEllipticRatEllipticWitness : ratEllipticWitness.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [ratEllipticWitness, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem nontrivial_of_topologicalKrullDim_eq_one {X : Scheme.{0}}
    (hdim : topologicalKrullDim X = 1) : Nontrivial X := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have hle : topologicalKrullDim X ≤ 0 := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun x ↦ by rw [Order.coheight_eq_zero.mpr fun y _ ↦ (hsub.elim y x).le]; rfl
  exact absurd (hdim ▸ hle : (1 : WithBot ℕ∞) ≤ 0) (by decide)

/-- Positive `[Nontrivial]` witness: $\mathbb{P}^1_{\mathbb{Q}}$ is smooth Fano of index $2$. -/
theorem exists_nontrivial_isSmoothFanoOver_rat :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))) (_ : Smooth (X ↘ Spec (.of ℚ))),
      Nontrivial X ∧ X.IsSmoothFanoOver ℚ ∧ X.HasAmpleFanoRoot ℚ 2 ∧ ¬ X.HasAmpleFanoRoot ℚ 3 :=
  ⟨projectiveLine ℚ, inferInstance, inferInstance, nontrivial_of_topologicalKrullDim_eq_one
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine ℚ) ℚ), inferInstance,
    hasAmpleFanoRoot_two_projectiveLine ℚ, not_hasAmpleFanoRoot_projectiveLine_of_three_le ℚ le_rfl⟩

/-- Negative `[Nontrivial]` proper witness: $Y^2 = X^3 + 1$ over $\mathbb{Q}$ is not smooth Fano. -/
theorem exists_nontrivial_not_isSmoothFanoOver_proper_rat :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))),
      Nontrivial X ∧ IsIntegral X ∧ Smooth (X ↘ Spec (.of ℚ)) ∧
        IsProper (X ↘ Spec (.of ℚ)) ∧ ¬ X.IsSmoothFanoOver ℚ :=
  ⟨ratEllipticWitness.projModel, inferInstance,
    nontrivial_of_topologicalKrullDim_eq_one ratEllipticWitness.topologicalKrullDim_projModel,
    inferInstance, inferInstance, inferInstance,
    not_isSmoothFanoOver_projModel ℚ ratEllipticWitness⟩

/-- Negative `[Nontrivial]` affine witness: $\mathbb{A}^1_{\mathbb{Q}}$ is not smooth Fano. -/
theorem exists_nontrivial_not_isSmoothFanoOver_affine_rat :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))) (_ : Smooth (X ↘ Spec (.of ℚ))),
      Nontrivial X ∧ (anticanonicalClass ℚ X).IsAmple ∧ ¬ X.IsSmoothFanoOver ℚ :=
  ⟨Spec (.of (MvPolynomial (Fin 1) ℚ)), inferInstance, inferInstance,
    nontrivial_of_topologicalKrullDim_eq_one (by simp), isAmple_anticanonicalClass_mvPolynomial ℚ 1,
    not_isSmoothFanoOver_mvPolynomial ℚ le_rfl⟩

end Witnesses
end AlgebraicGeometry
end
