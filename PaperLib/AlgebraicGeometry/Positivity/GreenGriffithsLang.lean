module

public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.Positivity.AmpleModulo

import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Logarithmic General Type, Entire Curves, and the Green--Griffiths--Lang Conjecture

This module develops three related topics in algebraic positivity and complex hyperbolicity, all
proved under standard Lean axioms:

1. **Logarithmic canonical classes and varieties of log general type
   (`Scheme.logCanonicalClass`, `Scheme.IsLogGeneralType`)**:
   - For a smooth scheme $X$ over a ring $R$ and an effective Cartier boundary divisor $D$ cut out
     by $I \subseteq \mathcal{O}_X$, `Scheme.logCanonicalClass R X hD` is the Picard class
     $[\omega_{X/R} \otimes \mathcal{O}_X(D)] \in \mathrm{Pic}(X)$, specializing to the canonical
     class when $I = \top$ ($D = 0$).
   - Over a field $k$, `Scheme.IsLogGeneralType k X d hD` asserts that `X.logCanonicalClass k hD` is
     big of dimension $d$ over $k$, specializing to `Scheme.IsOfGeneralType k X d` at the trivial
     boundary $I = \top$.
   - Bridge to `LineBundleClass.IsAmpleModulo`: if $(K_X + D)^m = A + E$ ($m \ge 1$) with $A$
     ample and $E$ an effective Cartier divisor supported in $Z$, then `logCanonicalClass` is ample
     modulo $Z$; on an integral $k$-scheme with an ample big class and $Z \ne X$, ampleness modulo
     $Z$ implies log general type; and for any closed immersion $\iota : V \hookrightarrow X$ of an
     integral $k$-scheme not landing inside $Z$, $\iota^*(K_X + D)$ is big on $V$.
2. **Holomorphic entire curves, exceptional locus, and Brody hyperbolicity**:
   - `EntireCurve X`: morphisms $\gamma : \mathbb{C}^{\mathrm{an}} \to X$ in `LocallyRingedSpace`
     commuting with the structure morphisms to $\mathrm{Spec}\,\mathbb{C}$, with extensionality and
     covariant pushforward `EntireCurve.comp` along $\mathbb{C}$-morphisms.
   - `EntireCurve.IsNonconstant`, `entireCurveUnion`, the Zariski-closed exceptional locus
     `entireCurveLocus X := closure (entireCurveUnion X)`, and `IsBrodyHyperbolic X` (absence of
     non-constant entire curves, equivalently `entireCurveLocus X = \emptyset`), together with
     functoriality along $\mathbb{C}$-morphisms injective on underlying points.
3. **Canonical open Green--Griffiths--Lang Conjecture (`Prop`) and unconditional witnesses**:
   - `GreenGriffithsLangFor X d` ($X$ is of general type of dimension $d$ iff
     `entireCurveLocus X ≠ Set.univ`), directional predicates `StrongGreenGriffithsFor` and
     `ConverseGreenGriffithsLangFor`, and the global `GreenGriffithsLangConjecture : Prop` over all
     smooth proper geometrically integral complex varieties of dimension $d \ge 1$, together with
     (under standard Lean axioms) conditional corollaries.
   - Unconditional `[Nontrivial]` witnesses: `Spec ℂ` is Brody hyperbolic with empty
     `entireCurveLocus`, whereas an explicit non-constant entire curve
     $\mathbb{C} \to \mathbb{P}^1_{\mathbb{C}}$ built from `complexAffineSpaceComparison 1` and the
     standard affine chart hits infinitely many points, showing
     $\neg \mathrm{IsBrodyHyperbolic}(\mathbb{P}^1_{\mathbb{C}})$,
     `entireCurveLocus (projectiveLine ℂ) = Set.univ`, and unconditionally
     `GreenGriffithsLangFor (projectiveLine ℂ) 1`.

## Main declarations

* `AlgebraicGeometry.Scheme.logCanonicalClass`,
  `AlgebraicGeometry.Scheme.logCanonicalClass_top`,
  `AlgebraicGeometry.Scheme.IsLogGeneralType`,
  `AlgebraicGeometry.Scheme.isLogGeneralType_top_iff`.
* `AlgebraicGeometry.Scheme.isAmpleModulo_logCanonicalClass_of_pow_eq_mul`,
  `AlgebraicGeometry.Scheme.isLogGeneralType_of_isAmpleModulo`,
  `AlgebraicGeometry.Scheme.isBig_pullback_logCanonicalClass_of_isClosedImmersion`.
* `AlgebraicGeometry.EntireCurve`, `AlgebraicGeometry.EntireCurve.comp`,
  `AlgebraicGeometry.EntireCurve.IsNonconstant`, `AlgebraicGeometry.entireCurveUnion`,
  `AlgebraicGeometry.entireCurveLocus`, `AlgebraicGeometry.IsBrodyHyperbolic`,
  `AlgebraicGeometry.image_entireCurveLocus_subset`.
* `AlgebraicGeometry.GreenGriffithsLangFor`, `AlgebraicGeometry.StrongGreenGriffithsFor`,
  `AlgebraicGeometry.ConverseGreenGriffithsLangFor`,
  `AlgebraicGeometry.GreenGriffithsLangConjecture`,
  `AlgebraicGeometry.GreenGriffithsLangConjecture.entireCurveLocus_ne_univ_of_isOfGeneralType`,
  `AlgebraicGeometry.GreenGriffithsLangConjecture.isOfGeneralType_of_isBrodyHyperbolic`.
* `AlgebraicGeometry.isBrodyHyperbolic_spec_complex`,
  `AlgebraicGeometry.entireCurveLocus_spec_complex`,
  `AlgebraicGeometry.projectiveLineEntireCurve`,
  `AlgebraicGeometry.not_isBrodyHyperbolic_projectiveLine_complex`,
  `AlgebraicGeometry.entireCurveLocus_projectiveLine_complex`,
  `AlgebraicGeometry.greenGriffithsLangFor_projectiveLine_complex`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct ContDiff Manifold

universe u

namespace AlgebraicGeometry

namespace LineBundleClass

open _root_.TauCeti.AlgebraicGeometry
open _root_.TauCeti.AlgebraicGeometry.LineBundleClass

section EffectiveAmpleModulo

variable {X : Scheme.{u}}

/-- The base locus of the divisor line bundle class $[\mathcal{O}_X(D)]$ of an effective Cartier
divisor $D$ cut out by $J$ is contained in the support of $J$. -/
theorem baseLocus_mk_divisorLineBundle_subset {J : X.IdealSheafData}
    (hJ : J.IsEffectiveCartier) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk hJ.divisorLineBundle).baseLocus ⊆
      (J.support : Set X) := by
  intro x hx
  by_contra hxJ
  have hmem : x ∈ hJ.divisorLineBundle.obj.nonvanishingLocus hJ.canonicalSection := by
    rw [hJ.nonvanishingLocus_canonicalSection]
    exact hxJ
  rw [baseLocus_mk] at hx
  exact InvertibleSheaf.mem_baseLocus_iff.mp hx hJ.canonicalSection hmem

/-- If a positive tensor power $a^m$ ($m \ge 1$) of a line-bundle class $a \in \mathrm{Pic}(X)$
splits as $A \cdot e$ with $A$ ample and $\mathbf{B}(e) \subseteq Z$, then $1 \otimes a$ is
ample modulo $Z$. -/
theorem isAmpleModulo_of_pow_eq_mul_of_stableBaseLocus_subset
    {a A e : TauCeti.AlgebraicGeometry.LineBundleClass X}
    {m : ℕ} (hm : 0 < m) (hA : A.IsAmple) {Z : Set X} (he : e.stableBaseLocus ⊆ Z)
    (hpow : a ^ m = A * e) :
    PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) Z := by
  rw [PaperLib.AlgebraicGeometry.LineBundleClass.isAmpleModulo_iff]
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hscale : (m : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (a ^ m) := by
    rw [Nat.cast_smul_eq_nsmul, ofMul_pow, TensorProduct.tmul_smul]
  rw [← augmentedBaseLocus_smul_of_pos hm_pos, hscale, hpow,
    augmentedBaseLocus_eq_augmentedBaseLocusWith hA]
  intro x hx
  have hxHalf := mem_augmentedBaseLocusWith_iff.mp hx (1 / 2 : ℚ) (by norm_num)
  have hsplit : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A * e) -
      (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
      (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) +
        ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul e) := by
    rw [ofMul_mul, TensorProduct.tmul_add]
    have hsub : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A -
        (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
        (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by
      have h1 : (1 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
          (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A := one_smul _ _
      calc (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A - (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)
          = (1 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) -
              (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by rw [h1]
        _ = ((1 : ℚ) - 1 / 2) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := (sub_smul _ _ _).symm
        _ = (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by norm_num
    rw [add_sub_right_comm, hsub]
  rw [hsplit] at hxHalf
  rcases qStableBaseLocus_add_subset _ _ hxHalf with hxA | hxe
  · rw [qStableBaseLocus_smul_of_pos (by norm_num),
      hA.isSemiample.qStableBaseLocus_tmul_eq_empty] at hxA
    exact False.elim hxA
  · rw [qStableBaseLocus_tmul_one] at hxe
    exact he hxe

/-- Specialization of `isAmpleModulo_of_pow_eq_mul_of_stableBaseLocus_subset` using
`e.baseLocus ⊆ Z`. -/
theorem isAmpleModulo_of_pow_eq_mul_of_baseLocus_subset
    {a A e : TauCeti.AlgebraicGeometry.LineBundleClass X}
    {m : ℕ} (hm : 0 < m) (hA : A.IsAmple) {Z : Set X} (he : e.baseLocus ⊆ Z)
    (hpow : a ^ m = A * e) :
    PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) Z :=
  isAmpleModulo_of_pow_eq_mul_of_stableBaseLocus_subset hm hA
    ((stableBaseLocus_subset_baseLocus e).trans he) hpow

end EffectiveAmpleModulo

end LineBundleClass

open TauCeti.AlgebraicGeometry

/-! ### Part 1: Logarithmic Canonical Class and Varieties of Log General Type -/

section LogGeneralType

/-- The **logarithmic canonical class**
$[\omega_{X/R} \otimes \mathcal{O}_X(D)] \in \mathrm{Pic}(X)$ of a smooth scheme $X$ over a
commutative ring $R$ together with an effective Cartier boundary divisor $D$ cut out by
$I \subseteq \mathcal{O}_X$. -/
noncomputable def Scheme.logCanonicalClass (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) :
    TauCeti.AlgebraicGeometry.LineBundleClass X :=
  canonicalClass R X * TauCeti.AlgebraicGeometry.LineBundleClass.mk hD.divisorLineBundle

/-- Unfolded equality for `Scheme.logCanonicalClass`. -/
theorem Scheme.logCanonicalClass_def (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) :
    X.logCanonicalClass R hD =
      canonicalClass R X * TauCeti.AlgebraicGeometry.LineBundleClass.mk hD.divisorLineBundle :=
  rfl

/-- Expresses `X.logCanonicalClass R hD` via the inverse ideal sheaf class
`[hD.toInvertibleSheaf]⁻¹`. -/
theorem Scheme.logCanonicalClass_eq_canonicalClass_mul_inv (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) :
    X.logCanonicalClass R hD =
      canonicalClass R X *
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ := by
  rw [Scheme.logCanonicalClass_def, Scheme.IdealSheafData.IsEffectiveCartier.mk_divisorLineBundle]

/-- For the trivial boundary $I = \top$ ($D = 0$), the logarithmic canonical class agrees with the
canonical class `canonicalClass R X`. -/
@[simp, grind =]
theorem Scheme.logCanonicalClass_top (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] :
    X.logCanonicalClass R (Scheme.IdealSheafData.isEffectiveCartier_top X) =
      canonicalClass R X := by
  rw [Scheme.logCanonicalClass_eq_canonicalClass_mul_inv,
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_toInvertibleSheaf_top, inv_one, mul_one]

/-- If an effective Cartier ideal sheaf satisfies $I = \top$, its logarithmic canonical class
equals `canonicalClass R X`. -/
theorem Scheme.logCanonicalClass_eq_canonicalClass_of_eq_top (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) (hI : I = ⊤) :
    X.logCanonicalClass R hD = canonicalClass R X := by
  subst hI
  exact Scheme.logCanonicalClass_top R X

/-- A smooth scheme $X$ over a field $k$ together with an effective Cartier boundary divisor $D$ cut
out by $I$ is **of log general type of dimension $d$** if its logarithmic canonical class
$[\omega_{X/k} \otimes \mathcal{O}_X(D)] \in \mathrm{Pic}(X)$ is big of dimension $d$ over $k$. -/
def Scheme.IsLogGeneralType (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (d : ℕ) [Smooth (X ↘ Spec (.of k))] {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) :
    Prop :=
  PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k d (X.logCanonicalClass k hD)

/-- Unfolded equality for `Scheme.IsLogGeneralType`. -/
theorem Scheme.isLogGeneralType_def (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (d : ℕ) [Smooth (X ↘ Spec (.of k))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) :
    X.IsLogGeneralType k d hD =
      PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k d (X.logCanonicalClass k hD) :=
  rfl

/-- Unfolding characterization of `Scheme.IsLogGeneralType`. -/
@[grind =]
theorem Scheme.isLogGeneralType_iff (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (d : ℕ) [Smooth (X ↘ Spec (.of k))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) :
    X.IsLogGeneralType k d hD ↔
      PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k d (X.logCanonicalClass k hD) :=
  Iff.rfl

/-- For the trivial boundary $I = \top$ ($D = 0$), `X.IsLogGeneralType k d` is equivalent to
`X.IsOfGeneralType k d`. -/
@[simp, grind =]
theorem Scheme.isLogGeneralType_top_iff (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (d : ℕ) [Smooth (X ↘ Spec (.of k))] :
    X.IsLogGeneralType k d (Scheme.IdealSheafData.isEffectiveCartier_top X) ↔
      PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType k X d := by
  rw [Scheme.isLogGeneralType_iff, Scheme.logCanonicalClass_top,
    PaperLib.AlgebraicGeometry.Scheme.isOfGeneralType_iff_canonicalClass_isBig]

/-- If $I = \top$, then `X.IsLogGeneralType k d hD` is equivalent to `X.IsOfGeneralType k d`. -/
theorem Scheme.isLogGeneralType_iff_isOfGeneralType_of_eq_top (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ) [Smooth (X ↘ Spec (.of k))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier) (hI : I = ⊤) :
    X.IsLogGeneralType k d hD ↔ PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType k X d := by
  subst hI
  exact Scheme.isLogGeneralType_top_iff k X d

/-- If a positive tensor power of `X.logCanonicalClass R hD` splits as
$A \cdot [\mathcal{O}_X(E)]$ with $A$ ample and $E$ an effective Cartier divisor supported in $Z$,
then `X.logCanonicalClass R hD` is ample modulo $Z$. -/
theorem Scheme.isAmpleModulo_logCanonicalClass_of_pow_eq_mul (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
    {I J : X.IdealSheafData} (hD : I.IsEffectiveCartier) (hE : J.IsEffectiveCartier)
    {A : TauCeti.AlgebraicGeometry.LineBundleClass X} (hA : A.IsAmple) {Z : Set X}
    (hJZ : (J.support : Set X) ⊆ Z) {m : ℕ} (hm : 0 < m)
    (hpow : (X.logCanonicalClass R hD) ^ m =
      A * TauCeti.AlgebraicGeometry.LineBundleClass.mk hE.divisorLineBundle) :
    PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (X.logCanonicalClass R hD)) Z :=
  AlgebraicGeometry.LineBundleClass.isAmpleModulo_of_pow_eq_mul_of_baseLocus_subset hm hA
    ((AlgebraicGeometry.LineBundleClass.baseLocus_mk_divisorLineBundle_subset hE).trans hJZ) hpow

/-- On an integral $k$-scheme $X$ carrying an ample big line-bundle class $A$ of dimension $d$,
if `X.logCanonicalClass k hD` is ample modulo a proper subset $Z \subsetneq X$, then $(X, D)$ is
of log general type of dimension $d$. -/
theorem Scheme.isLogGeneralType_of_isAmpleModulo (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsIntegral X] (d : ℕ) [Smooth (X ↘ Spec (.of k))]
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {A : TauCeti.AlgebraicGeometry.LineBundleClass X} (hA : A.IsAmple)
    (hABig : PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k d A) {Z : Set X}
    (hmod : PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (X.logCanonicalClass k hD)) Z)
    (hZ : Z ≠ Set.univ) :
    X.IsLogGeneralType k d hD := by
  have hnot : ∃ x : X, (𝟙 X) x ∉ Z := by
    by_contra! hall
    exact hZ (Set.eq_univ_of_forall hall)
  have hAf : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (𝟙 X) A).IsAmple := by
    simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id] using hA
  have hAfBig :
      PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k d
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (𝟙 X) A) := by
    simpa only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id] using hABig
  simpa only [Scheme.isLogGeneralType_iff,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id] using
    hmod.isBig_pullback (𝟙 X) hA hAf hAfBig hnot

/-- Restriction of a log canonical class ample modulo $Z$ along a closed immersion
$\iota : V \hookrightarrow X$ from an integral $k$-scheme not landing inside $Z$ is big on $V$. -/
theorem Scheme.isBig_pullback_logCanonicalClass_of_isClosedImmersion (k : Type u) [Field k]
    {X V : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]
    [Scheme.Over V (Spec (.of k))] [IsIntegral V] (ι : V ⟶ X) [IsClosedImmersion ι] {dV : ℕ}
    {I : X.IdealSheafData} (hD : I.IsEffectiveCartier)
    {A : TauCeti.AlgebraicGeometry.LineBundleClass X} (hA : A.IsAmple)
    (hAιBig :
      PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k dV
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback ι A)) {Z : Set X}
    (hmod : PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (X.logCanonicalClass k hD)) Z)
    (hnot : ∃ v : V, ι v ∉ Z) :
    PaperLib.AlgebraicGeometry.LineBundleClass.IsBig k dV
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback ι (X.logCanonicalClass k hD)) :=
  hmod.isBig_pullback_closedImmersion ι hA hAιBig hnot

end LogGeneralType

/-! ### Part 2: Holomorphic Entire Curves, Exceptional Locus, and Brody Hyperbolicity -/

section EntireCurves

/-- An **entire curve** $\gamma : \mathbb{C} \to X^{\mathrm{an}}$ in a complex scheme $X$ over
$\mathrm{Spec}\,\mathbb{C}$, modeled as a morphism of locally ringed spaces
`holomorphicLocallyRingedSpace ℂ ℂ ⟶ X.toLocallyRingedSpace` over `Spec ℂ`. -/
@[ext]
structure EntireCurve (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] where
  /-- The underlying morphism of locally ringed spaces from $\mathbb{C}^{\mathrm{an}}$ to $X$. -/
  hom : holomorphicLocallyRingedSpace ℂ ℂ ⟶ X.toLocallyRingedSpace
  /-- Compatibility with the structure morphisms to $\mathrm{Spec}\,\mathbb{C}$. -/
  over : hom ≫ (X ↘ Spec (.of ℂ)).toLRSHom = holomorphicToSpecComplex ℂ ℂ

attribute [reassoc (attr := simp)] EntireCurve.over

/-- Pushforward of an entire curve along a morphism $f : X \to Y$ of $\mathbb{C}$-schemes. -/
noncomputable def EntireCurve.comp {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (γ : EntireCurve X) : EntireCurve Y where
  hom := γ.hom ≫ f.toLRSHom
  over := by
    rw [Category.assoc, ← Scheme.Hom.comp_toLRSHom, CategoryTheory.HomIsOver.comp_over, γ.over]

/-- Underlying locally ringed space morphism of a pushed-forward entire curve `γ.comp f`. -/
@[simp, grind =]
theorem EntireCurve.comp_hom {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (γ : EntireCurve X) :
    (γ.comp f).hom = γ.hom ≫ f.toLRSHom :=
  rfl

/-- Pushing forward an entire curve along the identity morphism leaves it unchanged. -/
@[simp, grind =]
theorem EntireCurve.comp_id {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] (γ : EntireCurve X) :
    γ.comp (𝟙 X) = γ := by
  ext1
  exact Category.comp_id γ.hom

/-- Associativity of pushing forward entire curves along composable $\mathbb{C}$-morphisms. -/
@[simp, grind =]
theorem EntireCurve.comp_comp {X Y Z : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] [Scheme.Over Z (Spec (.of ℂ))] (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of ℂ))] [Scheme.Hom.IsOver g (Spec (.of ℂ))]
    (γ : EntireCurve X) :
    (γ.comp f).comp g = γ.comp (f ≫ g) := by
  ext1
  change (γ.hom ≫ f.toLRSHom) ≫ g.toLRSHom = γ.hom ≫ (f ≫ g).toLRSHom
  rw [Category.assoc, ← Scheme.Hom.comp_toLRSHom]

/-- An entire curve $\gamma : \mathbb{C} \to X^{\mathrm{an}}$ is **non-constant** if its
underlying set-theoretic map $\mathbb{C} \to X$ attains at least two distinct values. -/
def EntireCurve.IsNonconstant {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] (γ : EntireCurve X) : Prop :=
  ∃ z₁ z₂ : ℂ, γ.hom.base z₁ ≠ γ.hom.base z₂

/-- Unfolded equality for `EntireCurve.IsNonconstant`. -/
theorem EntireCurve.isNonconstant_def {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (γ : EntireCurve X) :
    γ.IsNonconstant = (∃ z₁ z₂ : ℂ, γ.hom.base z₁ ≠ γ.hom.base z₂) :=
  rfl

/-- Unfolding characterization of `EntireCurve.IsNonconstant`. -/
@[grind =]
theorem EntireCurve.isNonconstant_iff {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    (γ : EntireCurve X) :
    γ.IsNonconstant ↔ ∃ z₁ z₂ : ℂ, γ.hom.base z₁ ≠ γ.hom.base z₂ :=
  Iff.rfl

/-- If the pushforward `γ.comp f` is non-constant, then `γ` is already non-constant. -/
theorem EntireCurve.IsNonconstant.of_comp {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] {f : X ⟶ Y} [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    {γ : EntireCurve X} (h : (γ.comp f).IsNonconstant) : γ.IsNonconstant := by
  obtain ⟨z₁, z₂, hne⟩ := h
  exact ⟨z₁, z₂, fun heq ↦ hne (congrArg f.base heq)⟩

/-- Pushing forward a non-constant entire curve along a $\mathbb{C}$-morphism injective on
underlying points preserves non-constancy. -/
theorem EntireCurve.IsNonconstant.comp {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (hf : Function.Injective f.base) {γ : EntireCurve X} (h : γ.IsNonconstant) :
    (γ.comp f).IsNonconstant := by
  obtain ⟨z₁, z₂, hne⟩ := h
  exact ⟨z₁, z₂, fun heq ↦ hne (hf heq)⟩

/-- The union of the images of all non-constant entire curves $\mathbb{C} \to X^{\mathrm{an}}$ in
the underlying topological space of $X$. -/
noncomputable def entireCurveUnion (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Set X :=
  ⋃ (γ : EntireCurve X) (_ : γ.IsNonconstant), Set.range γ.hom.base

/-- Unfolded equality for `entireCurveUnion`. -/
theorem entireCurveUnion_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    entireCurveUnion X = ⋃ (γ : EntireCurve X) (_ : γ.IsNonconstant), Set.range γ.hom.base :=
  rfl

/-- A point $x \in X$ lies in `entireCurveUnion X` iff it lies in the image of some non-constant
entire curve $\gamma : \mathbb{C} \to X^{\mathrm{an}}$. -/
@[grind =]
theorem mem_entireCurveUnion_iff {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] {x : X} :
    x ∈ entireCurveUnion X ↔ ∃ γ : EntireCurve X, γ.IsNonconstant ∧ x ∈ Set.range γ.hom.base := by
  simp [entireCurveUnion_def]

/-- The image of every non-constant entire curve is contained in `entireCurveUnion X`. -/
theorem range_subset_entireCurveUnion {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {γ : EntireCurve X} (hγ : γ.IsNonconstant) :
    Set.range γ.hom.base ⊆ entireCurveUnion X :=
  Set.subset_iUnion₂_of_subset γ hγ (Set.Subset.rfl)

/-- Functoriality of `entireCurveUnion` along $\mathbb{C}$-morphisms injective on underlying
points. -/
theorem image_entireCurveUnion_subset {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (hf : Function.Injective f.base) :
    f.base '' entireCurveUnion X ⊆ entireCurveUnion Y := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨γ, hγ, z, rfl⟩ := mem_entireCurveUnion_iff.mp hx
  exact mem_entireCurveUnion_iff.mpr ⟨γ.comp f, hγ.comp f hf, z, rfl⟩

/-- The **exceptional / entire-curve locus** $\mathrm{Exc}(X) \subseteq X$, defined as the Zariski
closure of the union of images of all non-constant entire curves
$\mathbb{C} \to X^{\mathrm{an}}$. -/
noncomputable def entireCurveLocus (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Set X :=
  closure (entireCurveUnion X)

/-- Unfolded equality for `entireCurveLocus`. -/
theorem entireCurveLocus_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    entireCurveLocus X = closure (entireCurveUnion X) :=
  rfl

/-- The exceptional locus `entireCurveLocus X` is Zariski closed in $X$. -/
theorem isClosed_entireCurveLocus (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    IsClosed (entireCurveLocus X) :=
  isClosed_closure

/-- `entireCurveUnion X` is contained in its Zariski closure `entireCurveLocus X`. -/
theorem entireCurveUnion_subset_entireCurveLocus (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    entireCurveUnion X ⊆ entireCurveLocus X :=
  subset_closure

/-- The image of every non-constant entire curve is contained in `entireCurveLocus X`. -/
theorem range_subset_entireCurveLocus {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {γ : EntireCurve X} (hγ : γ.IsNonconstant) :
    Set.range γ.hom.base ⊆ entireCurveLocus X :=
  (range_subset_entireCurveUnion hγ).trans (entireCurveUnion_subset_entireCurveLocus X)

/-- Functoriality of `entireCurveLocus` along $\mathbb{C}$-morphisms injective on underlying
points. -/
theorem image_entireCurveLocus_subset {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (hf : Function.Injective f.base) :
    f.base '' entireCurveLocus X ⊆ entireCurveLocus Y :=
  (image_closure_subset_closure_image f.continuous).trans
    (closure_mono (image_entireCurveUnion_subset f hf))

/-- A complex scheme $X$ over $\mathrm{Spec}\,\mathbb{C}$ is **Brody hyperbolic** if it admits no
non-constant entire curves $\mathbb{C} \to X^{\mathrm{an}}$. -/
def IsBrodyHyperbolic (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] : Prop :=
  ∀ γ : EntireCurve X, ¬ γ.IsNonconstant

/-- Unfolded equality for `IsBrodyHyperbolic`. -/
theorem isBrodyHyperbolic_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    IsBrodyHyperbolic X = (∀ γ : EntireCurve X, ¬ γ.IsNonconstant) :=
  rfl

/-- Unfolding characterization of `IsBrodyHyperbolic`. -/
@[grind =]
theorem isBrodyHyperbolic_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] :
    IsBrodyHyperbolic X ↔ ∀ γ : EntireCurve X, ¬ γ.IsNonconstant :=
  Iff.rfl

/-- `IsBrodyHyperbolic X` holds iff `entireCurveUnion X = ∅`. -/
theorem isBrodyHyperbolic_iff_entireCurveUnion_eq_empty (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] :
    IsBrodyHyperbolic X ↔ entireCurveUnion X = ∅ := by
  constructor
  · intro h
    ext x
    simp only [mem_entireCurveUnion_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨γ, hγ, _⟩
    exact h γ hγ
  · intro h γ hγ
    have hmem : γ.hom.base (0 : ℂ) ∈ entireCurveUnion X :=
      mem_entireCurveUnion_iff.mpr ⟨γ, hγ, (0 : ℂ), rfl⟩
    rw [h] at hmem
    exact hmem

/-- `IsBrodyHyperbolic X` holds iff `entireCurveLocus X = ∅`. -/
theorem isBrodyHyperbolic_iff_entireCurveLocus_eq_empty (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] :
    IsBrodyHyperbolic X ↔ entireCurveLocus X = ∅ := by
  rw [isBrodyHyperbolic_iff_entireCurveUnion_eq_empty, entireCurveLocus_def]
  exact ⟨fun h ↦ by rw [h, closure_empty], fun h ↦ Set.subset_empty_iff.mp (h ▸ subset_closure)⟩

/-- Brody hyperbolicity inherits downwards along $\mathbb{C}$-morphisms injective on underlying
points (for instance closed or open immersions). -/
theorem IsBrodyHyperbolic.of_injective {X Y : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))]
    [Scheme.Over Y (Spec (.of ℂ))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of ℂ))]
    (hf : Function.Injective f.base) (hY : IsBrodyHyperbolic Y) :
    IsBrodyHyperbolic X :=
  fun γ hγ ↦ hY (γ.comp f) (hγ.comp f hf)

end EntireCurves

/-! ### Part 3: Canonical Open Green--Griffiths--Lang Conjecture and Witnesses -/

section GreenGriffithsLang

/-- Object-wise **Green--Griffiths--Lang property** for a smooth complex scheme $X$ of dimension
$d$: $X$ is of general type of dimension $d$ iff its entire-curve exceptional locus
$\mathrm{Exc}(X)$ is a proper subset of $X$. -/
def GreenGriffithsLangFor (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] : Prop :=
  PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d ↔ entireCurveLocus X ≠ Set.univ

/-- Unfolded equality for `GreenGriffithsLangFor`. -/
theorem greenGriffithsLangFor_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] :
    GreenGriffithsLangFor X d =
      (PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d ↔ entireCurveLocus X ≠ Set.univ) :=
  rfl

/-- Unfolding characterization of `GreenGriffithsLangFor`. -/
@[grind =]
theorem greenGriffithsLangFor_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] :
    GreenGriffithsLangFor X d ↔
      (PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d ↔ entireCurveLocus X ≠ Set.univ) :=
  Iff.rfl

/-- Forward direction of Green--Griffiths--Lang (**Strong Green--Griffiths conjecture**): if $X$ is
of general type of dimension $d$, then `entireCurveLocus X ≠ Set.univ`. -/
def StrongGreenGriffithsFor (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] : Prop :=
  PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d → entireCurveLocus X ≠ Set.univ

/-- Unfolded equality for `StrongGreenGriffithsFor`. -/
theorem strongGreenGriffithsFor_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] :
    StrongGreenGriffithsFor X d =
      (PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d → entireCurveLocus X ≠ Set.univ) :=
  rfl

/-- Unfolding characterization of `StrongGreenGriffithsFor`. -/
@[grind =]
theorem strongGreenGriffithsFor_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] :
    StrongGreenGriffithsFor X d ↔
      (PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d → entireCurveLocus X ≠ Set.univ) :=
  Iff.rfl

/-- Converse direction of Green--Griffiths--Lang: if `entireCurveLocus X ≠ Set.univ`, then $X$ is
of general type of dimension $d$. -/
def ConverseGreenGriffithsLangFor (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] : Prop :=
  entireCurveLocus X ≠ Set.univ → PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d

/-- Unfolded equality for `ConverseGreenGriffithsLangFor`. -/
theorem converseGreenGriffithsLangFor_def (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] :
    ConverseGreenGriffithsLangFor X d =
      (entireCurveLocus X ≠ Set.univ → PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d) :=
  rfl

/-- Unfolding characterization of `ConverseGreenGriffithsLangFor`. -/
@[grind =]
theorem converseGreenGriffithsLangFor_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (d : ℕ)
    [Smooth (X ↘ Spec (.of ℂ))] :
    ConverseGreenGriffithsLangFor X d ↔
      (entireCurveLocus X ≠ Set.univ → PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ X d) :=
  Iff.rfl

/-- Decomposition of `GreenGriffithsLangFor` into its forward (`StrongGreenGriffithsFor`) and
converse (`ConverseGreenGriffithsLangFor`) implications. -/
theorem greenGriffithsLangFor_iff_strong_and_converse (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (d : ℕ) [Smooth (X ↘ Spec (.of ℂ))] :
    GreenGriffithsLangFor X d ↔
      StrongGreenGriffithsFor X d ∧ ConverseGreenGriffithsLangFor X d :=
  iff_iff_implies_and_implies

/-- **Green--Griffiths--Lang Conjecture** (open for $d \ge 2$): every proper, smooth of relative
dimension $d \ge 1$, geometrically integral complex variety $X$ over $\mathrm{Spec}\,\mathbb{C}$
is of general type of dimension $d$ if and only if $\mathrm{Exc}(X) \ne X$. -/
def GreenGriffithsLangConjecture : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∀ (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
      [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
      [GeometricallyIntegral (X ↘ Spec (.of ℂ))],
      @GreenGriffithsLangFor X _ d (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ)))

/-- Unfolded equality for `GreenGriffithsLangConjecture`. -/
theorem greenGriffithsLangConjecture_def :
    GreenGriffithsLangConjecture =
      (∀ (d : ℕ), 1 ≤ d →
        ∀ (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
          [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
          [GeometricallyIntegral (X ↘ Spec (.of ℂ))],
          @GreenGriffithsLangFor X _ d (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ)))) :=
  rfl

/-- Unfolding characterization of `GreenGriffithsLangConjecture`. -/
@[grind =]
theorem greenGriffithsLangConjecture_iff :
    GreenGriffithsLangConjecture ↔
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
          [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
          [GeometricallyIntegral (X ↘ Spec (.of ℂ))],
          @GreenGriffithsLangFor X _ d (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))) :=
  Iff.rfl

/-- Instantiating `GreenGriffithsLangConjecture` on a proper, smooth of relative dimension
$d \ge 1$, geometrically integral complex variety. -/
theorem GreenGriffithsLangConjecture.greenGriffithsLangFor
    (h : GreenGriffithsLangConjecture) {d : ℕ} (hd : 1 ≤ d) (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    [GeometricallyIntegral (X ↘ Spec (.of ℂ))] :
    @GreenGriffithsLangFor X _ d (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))) :=
  h d hd X

/-- Projective specialization of `GreenGriffithsLangConjecture`: applies to any projective smooth
geometrically integral complex variety of dimension $d \ge 1$. -/
theorem GreenGriffithsLangConjecture.greenGriffithsLangFor_of_isProjectiveOver
    (h : GreenGriffithsLangConjecture) {d : ℕ} (hd : 1 ≤ d) (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    [GeometricallyIntegral (X ↘ Spec (.of ℂ))] :
    @GreenGriffithsLangFor X _ d (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))) :=
  h d hd X

/-- Conditional consequence of `GreenGriffithsLangConjecture`: if $X$ is of general type of
dimension $d \ge 1$, then `entireCurveLocus X` is a proper Zariski-closed subset of $X$. -/
theorem GreenGriffithsLangConjecture.entireCurveLocus_ne_univ_of_isOfGeneralType
    (h : GreenGriffithsLangConjecture) {d : ℕ} (hd : 1 ≤ d) {X : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    [GeometricallyIntegral (X ↘ Spec (.of ℂ))]
    (hGT : @PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ _ X _ d
      (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ)))) :
    IsClosed (entireCurveLocus X) ∧ entireCurveLocus X ≠ Set.univ :=
  ⟨isClosed_entireCurveLocus X, (h d hd X).mp hGT⟩

/-- Conditional consequence of `GreenGriffithsLangConjecture`: every nonempty Brody-hyperbolic
proper smooth geometrically integral complex variety of dimension $d \ge 1$ is of general type. -/
theorem GreenGriffithsLangConjecture.isOfGeneralType_of_isBrodyHyperbolic
    (h : GreenGriffithsLangConjecture) {d : ℕ} (hd : 1 ≤ d) {X : Scheme.{0}}
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))]
    [GeometricallyIntegral (X ↘ Spec (.of ℂ))] [Nonempty X]
    (hBH : IsBrodyHyperbolic X) :
    @PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType ℂ _ X _ d
      (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))) := by
  have hempty : entireCurveLocus X = ∅ :=
    (isBrodyHyperbolic_iff_entireCurveLocus_eq_empty X).mp hBH
  have hne : entireCurveLocus X ≠ Set.univ := by
    rw [hempty]
    exact Set.empty_ne_univ
  exact (h d hd X).mpr hne

end GreenGriffithsLang

/-! ### Part 4: Unconditional Witnesses on $\mathrm{Spec}\,\mathbb{C}$ and
$\mathbb{P}^1_{\mathbb{C}}$ -/

section Witnesses

/-- Positive Brody-hyperbolicity witness: $\mathrm{Spec}\,\mathbb{C}$ has only constant entire
curves. -/
theorem isBrodyHyperbolic_spec_complex : IsBrodyHyperbolic (Spec (.of ℂ)) := by
  intro γ ⟨z₁, z₂, hne⟩
  exact hne (Subsingleton.elim _ _)

/-- On $\mathrm{Spec}\,\mathbb{C}$, the exceptional locus `entireCurveLocus (Spec (.of ℂ))` is
empty. -/
theorem entireCurveLocus_spec_complex : entireCurveLocus (Spec (.of ℂ)) = ∅ :=
  (isBrodyHyperbolic_iff_entireCurveLocus_eq_empty (Spec (.of ℂ))).mp
    isBrodyHyperbolic_spec_complex

/-- Explicit non-constant entire curve $\mathbb{C} \to \mathbb{P}^1_{\mathbb{C}}$ built by
composing `complexAffineSpaceComparison 1` with the standard polynomial chart
`projectiveLine.polynomialChartι ℂ 0`. -/
noncomputable def projectiveLineEntireCurve : EntireCurve (projectiveLine ℂ) where
  hom :=
    ChartedSpace.locallyRingedSpaceMap
        ⇑(ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ))
        ((ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ)).contDiff.contMDiff) ≫
      complexAffineSpaceComparison 1 ≫
        (Spec.map (CommRingCat.ofHom
          (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm.toRingHom)).toLRSHom ≫
          (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0).toLRSHom
  over := by
    let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
    rw [Category.assoc, Category.assoc, Category.assoc, ← Scheme.Hom.comp_toLRSHom,
      ← Scheme.Hom.comp_toLRSHom, TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over,
      ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)) ≫
        CommRingCat.ofHom e.symm.toRingHom =
        CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin 1)) := by
      apply CommRingCat.hom_ext
      ext c : 1
      change e.symm (algebraMap ℂ (Polynomial ℂ) c) = MvPolynomial.C c
      exact (e.symm.commutes c).trans rfl
    change ChartedSpace.locallyRingedSpaceMap
          ⇑(ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ))
          ((ContinuousLinearMap.pi
            (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ)).contDiff.contMDiff) ≫
        complexAffineSpaceComparison 1 ≫
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)) ≫
          CommRingCat.ofHom e.symm.toRingHom)).toLRSHom = _
    rw [hcomp, complexAffineSpaceComparison_comp_spec_C,
      locallyRingedSpaceMap_comp_holomorphicToSpecComplex]

/-- The explicit entire curve `projectiveLineEntireCurve` is injective on $\mathbb{C}$. -/
theorem injective_projectiveLineEntireCurve_base :
    Function.Injective (fun z : ℂ ↦ projectiveLineEntireCurve.hom.base z) := by
  intro z₁ z₂ h
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let p₁ := (complexAffineSpaceComparison 1).base (fun _ : Fin 1 ↦ z₁)
  let p₂ := (complexAffineSpaceComparison 1).base (fun _ : Fin 1 ↦ z₂)
  let q₁ := (Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base p₁
  let q₂ := (Spec.map (CommRingCat.ofHom e.symm.toRingHom)).base p₂
  have hq : q₁ = q₂ := by
    apply (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0).isOpenEmbedding.injective
    exact h
  let f : Polynomial ℂ := Polynomial.X - Polynomial.C z₁
  have hmem₁ : f ∈ q₁.asIdeal := by
    change e.symm f ∈ p₁.asIdeal
    rw [mem_asIdeal_complexAffineSpaceComparison_base]
    have hev : MvPolynomial.eval (fun _ : Fin 1 ↦ z₁) (e.symm f) = Polynomial.eval z₁ f := by
      rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_const_uniqueAlgEquiv_symm, Polynomial.eval₂_id]
    rw [hev]
    simp [f]
  have hmem₂ : f ∈ q₂.asIdeal := hq ▸ hmem₁
  change e.symm f ∈ p₂.asIdeal at hmem₂
  rw [mem_asIdeal_complexAffineSpaceComparison_base] at hmem₂
  have hev₂ : MvPolynomial.eval (fun _ : Fin 1 ↦ z₂) (e.symm f) = Polynomial.eval z₂ f := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_const_uniqueAlgEquiv_symm, Polynomial.eval₂_id]
  rw [hev₂] at hmem₂
  simp only [f, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hmem₂
  exact hmem₂.symm

/-- `projectiveLineEntireCurve` is a non-constant entire curve in $\mathbb{P}^1_{\mathbb{C}}$. -/
theorem isNonconstant_projectiveLineEntireCurve :
    projectiveLineEntireCurve.IsNonconstant :=
  ⟨(0 : ℂ), (1 : ℂ), fun h ↦ zero_ne_one (injective_projectiveLineEntireCurve_base h)⟩

/-- The image of `projectiveLineEntireCurve` in $\mathbb{P}^1_{\mathbb{C}}$ is infinite. -/
theorem infinite_range_projectiveLineEntireCurve :
    (Set.range (fun z : ℂ ↦ projectiveLineEntireCurve.hom.base z)).Infinite :=
  Set.infinite_range_of_injective injective_projectiveLineEntireCurve_base

/-- The complex projective line $\mathbb{P}^1_{\mathbb{C}}$ is **not** Brody hyperbolic. -/
theorem not_isBrodyHyperbolic_projectiveLine_complex :
    ¬ IsBrodyHyperbolic (projectiveLine ℂ) :=
  fun h ↦ h projectiveLineEntireCurve isNonconstant_projectiveLineEntireCurve

/-- The exceptional locus `entireCurveLocus (projectiveLine ℂ)` equals the whole space
$\mathbb{P}^1_{\mathbb{C}}$. -/
theorem entireCurveLocus_projectiveLine_complex :
    entireCurveLocus (projectiveLine ℂ) = Set.univ := by
  by_contra hne
  have hnoeth : IsNoetherian (projectiveLine ℂ) :=
    Scheme.IsCurveOver.isNoetherian ℂ (projectiveLine ℂ)
  have hdim : topologicalKrullDim (projectiveLine ℂ) ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine ℂ) ℂ).le
  have hfin : (entireCurveLocus (projectiveLine ℂ)).Finite :=
    PaperLib.AlgebraicGeometry.Scheme.finite_of_isClosed_ne_univ_of_topologicalKrullDim_le_one
      hdim (isClosed_entireCurveLocus (projectiveLine ℂ)) hne
  exact infinite_range_projectiveLineEntireCurve
    (hfin.subset (range_subset_entireCurveLocus isNonconstant_projectiveLineEntireCurve))

/-- Unconditional verification of `GreenGriffithsLangFor` on $\mathbb{P}^1_{\mathbb{C}}$:
neither side of the equivalence holds ($\mathbb{P}^1_{\mathbb{C}}$ is not of general type, and
$\mathrm{Exc}(\mathbb{P}^1_{\mathbb{C}}) = \mathbb{P}^1_{\mathbb{C}}$). -/
theorem greenGriffithsLangFor_projectiveLine_complex :
    GreenGriffithsLangFor (projectiveLine ℂ) 1 := by
  rw [greenGriffithsLangFor_iff, entireCurveLocus_projectiveLine_complex]
  exact ⟨fun h ↦ absurd h (PaperLib.AlgebraicGeometry.not_isOfGeneralType_projectiveLine ℂ),
    fun h ↦ absurd rfl h⟩

/-- Over any field $K$, the projective line $\mathbb{P}^1_K$ is geometrically integral over
$\mathrm{Spec}\,K$. -/
theorem geometricallyIntegral_projectiveLine (K : Type u) [Field K] :
    GeometricallyIntegral (projectiveLine K ↘ Spec (.of K)) := by
  rw [geometricallyIntegral_iff]
  intro L _ y Z fst snd h
  let φ : K →+* L := (Spec.preimage y).hom
  let : Algebra K L := φ.toAlgebra
  have hy : y = Spec.map (CommRingCat.ofHom (algebraMap K L)) := (Spec.map_preimage y).symm
  rw [hy] at h
  have hpb := TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection K L
  let e : Z ≅ projectiveLine L := h.isoIsPullback _ _ hpb
  exact IsIntegral.of_isIso e.inv

/-- Combined `[Nontrivial]` witnesses for Brody hyperbolicity and Green--Griffiths--Lang on
$\mathrm{Spec}\,\mathbb{C}$ and $\mathbb{P}^1_{\mathbb{C}}$. -/
theorem exists_brodyHyperbolic_and_non_brodyHyperbolic_complex :
    Nontrivial (projectiveLine ℂ) ∧
      IsBrodyHyperbolic (Spec (.of ℂ)) ∧
      ¬ IsBrodyHyperbolic (projectiveLine ℂ) ∧
      GreenGriffithsLangFor (projectiveLine ℂ) 1 := by
  have hnt : Nontrivial (projectiveLine ℂ) :=
    ⟨⟨TauCeti.AlgebraicGeometry.projectiveLine.infinity ℂ,
      (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι ℂ 0).base
        ⟨⊥, Ideal.isPrime_bot⟩,
      fun h ↦ TauCeti.AlgebraicGeometry.projectiveLine.infinity_notMem_range_polynomialChartι ℂ
        ⟨⟨⊥, Ideal.isPrime_bot⟩, h.symm⟩⟩⟩
  exact ⟨hnt, isBrodyHyperbolic_spec_complex, not_isBrodyHyperbolic_projectiveLine_complex,
    greenGriffithsLangFor_projectiveLine_complex⟩

end Witnesses

end AlgebraicGeometry
