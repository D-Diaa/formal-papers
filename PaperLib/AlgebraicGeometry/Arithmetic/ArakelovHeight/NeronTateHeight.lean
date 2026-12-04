/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.IntegralNeronModels
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import PaperLib.AlgebraicGeometry.AbelianVariety.MordellWeil
public import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Compactness
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.NumberTheory.EllipticCurve.FaltingsMordell.MordellLang
public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import PaperLib.NumberTheory.Height.ProjectiveMorphism
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.NumberTheory.Height.Northcott
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Weil Height Machine, Néron–Tate & Faltings Heights, and Unlikely-Intersection Carriers

This module develops absolute logarithmic Weil heights on projective spaces, local archimedean and
nonarchimedean height decompositions, Weil's functorial height machine modulo bounded `O(1)`
functions on schemes equipped with generating section families of invertible sheaves, Northcott
finiteness for point-separating morphisms, the Néron–Tate canonical height, regulator, and discrete
height gap on abelian varieties, normalized Arakelov/Faltings and Philippon polynomial heights,
Zhang's essential minimum, unconditional Bogomolov base cases and sharpness witnesses, and Pink's
unlikely-intersection carriers on abelian varieties.

## Main declarations

- **Absolute logarithmic Weil height and local decomposition on projective space (under standard
  Lean axioms)**:
  `PaperLib.Projectivization.absMulWeilHeight`, `PaperLib.Projectivization.absLogWeilHeight`,
  `PaperLib.Projectivization.absLogWeilHeight_map_ringHom`,
  `PaperLib.Projectivization.absLogWeilHeight_eq_div_finrank`,
  `PaperLib.Projectivization.absLogWeilHeight_segre`,
  `PaperLib.Projectivization.absLogWeilHeight_veronese`,
  `PaperLib.Projectivization.instNorthcottAbsLogWeilHeight`,
  `PaperLib.MvPolynomial.archLocalLogHeight`, `PaperLib.MvPolynomial.nonarchLocalLogHeight`,
  `PaperLib.MvPolynomial.logHeight_eq_sum_localLogHeight`, `PaperLib.MvPolynomial.absLogHeight`.
- **Weil's functorial height machine on schemes (under standard Lean axioms)**:
  `PaperLib.Height.boundedHeightSubmodule`, `PaperLib.Height.HeightModBounded`,
  `PaperLib.Height.toHeightModBounded`,
  `PaperLib.AlgebraicGeometry.InvertibleSheaf.weilProjPoint`,
  `PaperLib.AlgebraicGeometry.InvertibleSheaf.relLogWeilHeight`,
  `PaperLib.AlgebraicGeometry.InvertibleSheaf.absLogWeilHeight`,
  `PaperLib.AlgebraicGeometry.InvertibleSheaf.relLogWeilHeight_pullback`,
  `PaperLib.AlgebraicGeometry.InvertibleSheaf.absLogWeilHeight_pullback`,
  `PaperLib.AlgebraicGeometry.InvertibleSheaf.northcott_relLogWeilHeight_of_injective`.
- **Néron–Tate canonical height, regulator, discrete gap, and local heights (under standard Lean
  axioms)**:
  `PaperLib.Height.isApproxParallelogramHeight_of_sub_mem_bounded`,
  `PaperLib.Height.abelianCanonicalHeight_eq_of_sub_mem_bounded`,
  `PaperLib.Height.exists_pos_gap_abelianCanonicalHeight_of_northcott`,
  `PaperLib.Height.abelianNeronTateGramMatrix_det_eq`, `PaperLib.Height.neronTateRegulator`,
  `PaperLib.Height.neronTateRegulator_pos`, `PaperLib.Height.IsNeronLocalHeightSystem`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.ellipticNaiveHeight`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.ellipticNeronTateHeight`.
- **Faltings Arakelov heights (under standard Lean axioms)**:
  `PaperLib.NumberField.ArakelovDivisor.normalizedArakelovHeight`,
  `PaperLib.NumberField.ArakelovClassGroup.normalizedArakelovHeight`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.faltingsArakelovHeight`.
- **Essential minimum, Bogomolov base cases, and Zilber–Pink carriers (under standard Lean
  axioms)**:
  `PaperLib.Height.genericThresholds`, `PaperLib.Height.essentialMinimum`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.torsionCosetLocus`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.absBaseChangeWeilHeight`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.absBaseChangeNeronTateHeight`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.bogomolov_bot`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.bogomolov_top`,
  `AbelianVariety.exists_algClosed_proper_subscheme_infinite_zero_height_torsion`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.unlikelyTorsionIntersectionLocus`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.ZilberPinkAbelianConjecture`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Limits TopologicalSpace AlgebraicGeometry
  TauCeti.AlgebraicGeometry
open scoped LinearAlgebra.Projectivization Matrix NumberField

universe u

namespace PaperLib

/-! ### 1. Absolute logarithmic Weil height and local decomposition on projective space -/

namespace Projectivization

open _root_.Projectivization

section AbsWeilHeight

variable {F F' : Type*} [Field F] [CharZero F] [Field F'] [CharZero F']
variable {ι ι' : Type*} [Finite ι] [Finite ι']

/-- The **absolute multiplicative Weil height** `H(p) ≥ 1` of a point `p ∈ ℙ F (ι → F)` over an
algebraic extension `F / ℚ` (including all number fields and `ℚ̄`), defined via
`TauCeti.absoluteProjectiveTupleHeight` on any nonzero coordinate representative. -/
@[expose]
def absMulWeilHeight (p : ℙ F (ι → F)) : ℝ :=
  TauCeti.absoluteProjectiveTupleHeight p.rep

/-- Unfolding formula for `PaperLib.Projectivization.absMulWeilHeight`. -/
theorem absMulWeilHeight_def (p : ℙ F (ι → F)) :
    absMulWeilHeight p = TauCeti.absoluteProjectiveTupleHeight p.rep := by
  rfl

/-- `PaperLib.Projectivization.absMulWeilHeight` is independent of the chosen homogeneous
representative. -/
@[simp]
theorem absMulWeilHeight_mk [Algebra.IsAlgebraic ℚ F] {x : ι → F} (hx : x ≠ 0) :
    absMulWeilHeight (mk F x hx) = TauCeti.absoluteProjectiveTupleHeight x := by
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep F x hx
  rw [absMulWeilHeight_def, ← hu, Units.smul_def]
  exact TauCeti.absoluteProjectiveTupleHeight_smul x u.ne_zero
    (Algebra.IsAlgebraic.isAlgebraic (u : F))

/-- Every projective point has absolute multiplicative Weil height at least `1`. -/
theorem one_le_absMulWeilHeight (p : ℙ F (ι → F)) : 1 ≤ absMulWeilHeight p :=
  TauCeti.one_le_absoluteProjectiveTupleHeight p.rep

/-- Strict positivity of `PaperLib.Projectivization.absMulWeilHeight`. -/
theorem absMulWeilHeight_pos (p : ℙ F (ι → F)) : 0 < absMulWeilHeight p :=
  TauCeti.absoluteProjectiveTupleHeight_pos p.rep

/-- The **absolute logarithmic Weil height** `h(p) = log H(p) ≥ 0` on `ℙ F (ι → F)`. -/
@[expose]
def absLogWeilHeight (p : ℙ F (ι → F)) : ℝ :=
  Real.log (absMulWeilHeight p)

/-- Unfolding formula for `PaperLib.Projectivization.absLogWeilHeight`. -/
theorem absLogWeilHeight_def (p : ℙ F (ι → F)) :
    absLogWeilHeight p = Real.log (absMulWeilHeight p) := by
  rfl

@[simp]
theorem absLogWeilHeight_mk [Algebra.IsAlgebraic ℚ F] {x : ι → F} (hx : x ≠ 0) :
    absLogWeilHeight (mk F x hx) = Real.log (TauCeti.absoluteProjectiveTupleHeight x) := by
  rw [absLogWeilHeight_def, absMulWeilHeight_mk]

/-- Nonnegativity of the absolute logarithmic Weil height on projective space. -/
theorem absLogWeilHeight_nonneg (p : ℙ F (ι → F)) : 0 ≤ absLogWeilHeight p :=
  Real.log_nonneg (one_le_absMulWeilHeight p)

/-- **Field-extension invariance** of `absMulWeilHeight` along any ring homomorphism `f : F →+* F'`
between algebraic extensions of `ℚ`. -/
theorem absMulWeilHeight_map_ringHom [Algebra.IsAlgebraic ℚ F] [Algebra.IsAlgebraic ℚ F']
    (f : F →+* F') {x : ι → F} (hx : x ≠ 0) :
    absMulWeilHeight (mk F' (f ∘ x) (fun h ↦ hx (funext fun i ↦ f.injective (by
      simpa using congrFun h i)))) = absMulWeilHeight (mk F x hx) := by
  rw [absMulWeilHeight_mk, absMulWeilHeight_mk, TauCeti.absoluteProjectiveTupleHeight_comp]

/-- **Field-extension invariance** of `absLogWeilHeight` along any ring homomorphism `f : F →+* F'`.
-/
theorem absLogWeilHeight_map_ringHom [Algebra.IsAlgebraic ℚ F] [Algebra.IsAlgebraic ℚ F']
    (f : F →+* F') {x : ι → F} (hx : x ≠ 0) :
    absLogWeilHeight (mk F' (f ∘ x) (fun h ↦ hx (funext fun i ↦ f.injective (by
      simpa using congrFun h i)))) = absLogWeilHeight (mk F x hx) := by
  rw [absLogWeilHeight_def, absLogWeilHeight_def, absMulWeilHeight_map_ringHom]

/-- Over a number field `K`, `absMulWeilHeight p` equals `p.mulHeight ^ ([K : ℚ]⁻¹)`. -/
theorem absMulWeilHeight_eq_rpow {K : Type*} [Field K] [NumberField K] (p : ℙ K (ι → K)) :
    absMulWeilHeight p = p.mulHeight ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  have hp : p.mulHeight = _root_.Height.mulHeight p.rep := by
    conv_lhs => rw [← p.mk_rep, mulHeight_mk]
  rw [absMulWeilHeight_def, TauCeti.absoluteProjectiveTupleHeight_eq, hp]

/-- Over a number field `K`, `absLogWeilHeight p = p.logHeight / [K : ℚ]`. -/
theorem absLogWeilHeight_eq_div_finrank {K : Type*} [Field K] [NumberField K]
    (p : ℙ K (ι → K)) :
    absLogWeilHeight p = p.logHeight / (Module.finrank ℚ K : ℝ) := by
  rw [absLogWeilHeight_def, absMulWeilHeight_eq_rpow, Real.log_rpow p.mulHeight_pos,
    ← p.logHeight_eq_log_mulHeight, div_eq_mul_inv, mul_comm]

/-- **Segre additivity** of the absolute logarithmic Weil height. -/
theorem absLogWeilHeight_segre [Algebra.IsAlgebraic ℚ F]
    (p : ℙ F (ι → F)) (q : ℙ F (ι' → F)) :
    absLogWeilHeight (segre F (p, q)) = absLogWeilHeight p + absLogWeilHeight q := by
  induction p using _root_.Projectivization.ind with | h x hx => ?_
  induction q using _root_.Projectivization.ind with | h y hy => ?_
  rw [segre_mk, absLogWeilHeight_mk, absLogWeilHeight_mk, absLogWeilHeight_mk, segreVec_def,
    TauCeti.absoluteProjectiveTupleHeight_fun_mul_eq hx hy
      (fun i ↦ Algebra.IsAlgebraic.isAlgebraic (x i))
      (fun j ↦ Algebra.IsAlgebraic.isAlgebraic (y j)),
    Real.log_mul (TauCeti.absoluteProjectiveTupleHeight_pos x).ne'
      (TauCeti.absoluteProjectiveTupleHeight_pos y).ne']

/-- **Veronese degree scaling** of the absolute logarithmic Weil height over a number field `K`. -/
theorem absLogWeilHeight_veronese {K : Type*} [Field K] [NumberField K] {N : ℕ} [NeZero N]
    (d : ℕ) (p : ℙ K (Fin N → K)) :
    absLogWeilHeight (veronese K d p) = d * absLogWeilHeight p := by
  rw [absLogWeilHeight_eq_div_finrank, absLogWeilHeight_eq_div_finrank, logHeight_veronese,
    mul_div_assoc]

/-- **Northcott's finiteness theorem** for the absolute logarithmic Weil height over any number
field `K`. -/
instance instNorthcottAbsLogWeilHeight {K : Type*} [Field K] [NumberField K] :
    Northcott (absLogWeilHeight (F := K) (ι := ι)) where
  finite_le B := by
    have hdeg : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    refine (Northcott.finite_le (h := logHeight (K := K) (ι := ι))
      (B * (Module.finrank ℚ K : ℝ))).subset fun p hp ↦ ?_
    change absLogWeilHeight p ≤ B at hp
    rw [absLogWeilHeight_eq_div_finrank, div_le_iff₀ hdeg] at hp
    exact hp

end AbsWeilHeight

end Projectivization

namespace MvPolynomial

open _root_.MvPolynomial

/-- Local archimedean logarithmic height contribution of a multivariate polynomial `p` at an
infinite place `w` of a field `K`. -/
@[expose]
def archLocalLogHeight {K σ : Type*} [Field K] (w : NumberField.InfinitePlace K)
    (p : _root_.MvPolynomial σ K) : ℝ :=
  w.mult * Real.log (⨆ d, w (p.coeff d))

/-- Local nonarchimedean logarithmic height contribution of a multivariate polynomial `p` at a
finite place `v` of a number field `K`. -/
@[expose]
def nonarchLocalLogHeight {K σ : Type*} [Field K] [NumberField K] (v : NumberField.FinitePlace K)
    (p : _root_.MvPolynomial σ K) : ℝ :=
  Real.log (⨆ d, v (p.coeff d))

/-- **Local-to-global Weil height decomposition** for multivariate polynomials over a number field
`K`. -/
theorem logHeight_eq_sum_localLogHeight {K σ : Type*} [Field K] [NumberField K]
    (p : _root_.MvPolynomial σ K) :
    p.logHeight =
      (∑ w : NumberField.InfinitePlace K, archLocalLogHeight w p) +
        ∑ᶠ v : NumberField.FinitePlace K, nonarchLocalLogHeight v p :=
  p.logHeight_eq_of_numberField

/-- Normalized **absolute logarithmic Philippon/projective coefficient height** of a multivariate
polynomial `p` over a number field `K` (`h(p) = logHeight(p) / [K : ℚ]`). -/
@[expose]
def absLogHeight {K σ : Type*} [Field K] [NumberField K] (p : _root_.MvPolynomial σ K) : ℝ :=
  p.logHeight / (Module.finrank ℚ K : ℝ)

/-- Unfolding formula for `PaperLib.MvPolynomial.absLogHeight`. -/
theorem absLogHeight_def {K σ : Type*} [Field K] [NumberField K]
    (p : _root_.MvPolynomial σ K) :
    absLogHeight p = p.logHeight / (Module.finrank ℚ K : ℝ) := by
  rfl

/-- Nonnegativity of `PaperLib.MvPolynomial.absLogHeight`. -/
theorem absLogHeight_nonneg {K σ : Type*} [Field K] [NumberField K]
    (p : _root_.MvPolynomial σ K) :
    0 ≤ absLogHeight p :=
  div_nonneg p.logHeight_nonneg (Nat.cast_nonneg _)

/-- Projective scalar invariance of `PaperLib.MvPolynomial.absLogHeight`: scaling a form `p` by
`c ∈ Kˣ` leaves its height unchanged, making it an invariant of the projective hypersurface
`V(p)`. -/
@[simp]
theorem absLogHeight_smul {K σ : Type*} [Field K] [NumberField K] (p : _root_.MvPolynomial σ K)
    {c : K} (hc : c ≠ 0) : absLogHeight (c • p) = absLogHeight p := by
  rw [absLogHeight_def, absLogHeight_def, p.logHeight_smul hc]

/-- Exact additivity of `PaperLib.MvPolynomial.absLogHeight` on variable-disjoint nonzero
polynomials. -/
theorem absLogHeight_mul_of_disjoint_vars {K σ : Type*} [Field K] [NumberField K]
    {P Q : _root_.MvPolynomial σ K} (h : Disjoint P.vars Q.vars) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    absLogHeight (P * Q) = absLogHeight P + absLogHeight Q := by
  rw [absLogHeight_def, absLogHeight_def, absLogHeight_def,
    logHeight_mul_of_disjoint_vars h hP hQ, add_div]

end MvPolynomial

/-! ### 2. Weil's functorial height machine modulo `O(1)` on schemes -/

namespace Height

/-- The `ℝ`-submodule of bounded real-valued functions `O(1) ⊆ (α → ℝ)`, serving as the ambiguity
group in Weil's functorial height machine. -/
@[expose]
def boundedHeightSubmodule (α : Type*) : Submodule ℝ (α → ℝ) where
  carrier := {f : α → ℝ | ∃ C : ℝ, ∀ x : α, |f x| ≤ C}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := fun {f g} ⟨Cf, hCf⟩ ⟨Cg, hCg⟩ ↦
    ⟨Cf + Cg, fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))⟩
  smul_mem' := fun r {f} ⟨Cf, hCf⟩ ↦
    ⟨|r| * max Cf 0, fun x ↦ by
      calc
        |r * f x| = |r| * |f x| := abs_mul r (f x)
        _ ≤ |r| * max Cf 0 :=
          mul_le_mul_of_nonneg_left ((hCf x).trans (le_max_left Cf 0)) (abs_nonneg r)⟩

@[grind =]
theorem mem_boundedHeightSubmodule_iff {α : Type*} {f : α → ℝ} :
    f ∈ boundedHeightSubmodule α ↔ ∃ C : ℝ, ∀ x : α, |f x| ≤ C :=
  Iff.rfl

/-- The quotient `ℝ`-vector space `HeightModBounded α := (α → ℝ) / O(1)` of real-valued height
functions on `α` modulo bounded functions. -/
abbrev HeightModBounded (α : Type*) : Type _ :=
  (α → ℝ) ⧸ boundedHeightSubmodule α

/-- Canonical `ℝ`-linear quotient projection `(α → ℝ) →ₗ[ℝ] HeightModBounded α`. -/
@[expose]
def toHeightModBounded (α : Type*) : (α → ℝ) →ₗ[ℝ] HeightModBounded α :=
  (boundedHeightSubmodule α).mkQ

/-- Two functions represent the same `O(1)` height class if and only if their difference is
uniformly bounded on `α`. -/
theorem toHeightModBounded_eq_iff {α : Type*} {f g : α → ℝ} :
    toHeightModBounded α f = toHeightModBounded α g ↔ ∃ C : ℝ, ∀ x : α, |f x - g x| ≤ C := by
  rw [toHeightModBounded, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_boundedHeightSubmodule_iff]
  rfl

end Height

namespace AlgebraicGeometry.InvertibleSheaf

section WeilProjPoint

variable {K : Type u} [Field K]

private lemma open_eq_top_of_mem_closedPoint_nth (W : (Spec (.of K)).Opens)
    (h : IsLocalRing.closedPoint K ∈ W) : W = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ (Subsingleton.elim x (IsLocalRing.closedPoint K)).symm ▸ h

private def specTrivIsoNth {X : Scheme.{u}} (P : Spec (.of K) ⟶ X)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj L).obj ≅
      𝟙_ (Spec (.of K)).Modules :=
  Classical.choice <| by
    let Y := Spec (.of K)
    let M := ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj L).obj
    obtain ⟨V, t, hV⟩ := Scheme.Modules.exists_mem_trivialization M (IsLocalRing.closedPoint K)
    obtain rfl : V = ⊤ := open_eq_top_of_mem_closedPoint_nth V hV
    obtain ⟨V', t', hV'⟩ :=
      Scheme.Modules.exists_mem_trivialization (𝟙_ Y.Modules) (IsLocalRing.closedPoint K)
    obtain rfl : V' = ⊤ := open_eq_top_of_mem_closedPoint_nth V' hV'
    have : IsOpenImmersion Y.topIso.inv := IsOpenImmersion.of_isIso _
    let natIso :
        Scheme.Modules.restrictFunctor (⊤ : Y.Opens).ι ⋙
            Scheme.Modules.restrictFunctor Y.topIso.inv ≅
          𝟭 Y.Modules :=
      (Scheme.Modules.restrictFunctorComp Y.topIso.inv (⊤ : Y.Opens).ι).symm ≪≫
        Scheme.Modules.restrictFunctorCongr Y.topIso.inv_hom_id ≪≫
        Scheme.Modules.restrictFunctorId
    exact ⟨natIso.symm.app M ≪≫
      (Scheme.Modules.restrictFunctor Y.topIso.inv).mapIso
        ((TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t).symm ≪≫
          TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t') ≪≫
      natIso.app (𝟙_ Y.Modules)⟩

private def evalSectionAtNth {X : Scheme.{u}} (P : Spec (.of K) ⟶ X)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (e : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj L).obj ≅
      𝟙_ (Spec (.of K)).Modules)
    (s : Γ(L.obj, ⊤)) : K :=
  (Scheme.ΓSpecIso (.of K)).hom
    (e.hom.app ⊤ (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L s))

private lemma evalSectionAtNth_ne_zero_iff {X : Scheme.{u}} (P : Spec (.of K) ⟶ X)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (e : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj L).obj ≅
      𝟙_ (Spec (.of K)).Modules)
    (s : Γ(L.obj, ⊤)) :
    evalSectionAtNth P L e s ≠ 0 ↔ P (IsLocalRing.closedPoint K) ∈ L.obj.nonvanishingLocus s := by
  set r : Γ(Spec (.of K), ⊤) :=
    e.hom.app ⊤ (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L s)
  have hloc : (Spec (.of K)).basicOpen r = P ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    calc (Spec (.of K)).basicOpen r
        = (𝟙_ (Spec (.of K)).Modules).nonvanishingLocus r :=
          (Scheme.Modules.nonvanishingLocus_unit (X := Spec (.of K)) r).symm
      _ = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj L).obj.nonvanishingLocus
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L s) :=
          Scheme.Modules.nonvanishingLocus_hom_app e
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L s)
      _ = P ⁻¹ᵁ L.obj.nonvanishingLocus s :=
          TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_pullbackGlobalSection P L s
  have hunit_iff : evalSectionAtNth P L e s ≠ 0 ↔ IsUnit r := by
    rw [← isUnit_iff_ne_zero]
    let eqv := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    have hval : evalSectionAtNth P L e s = eqv r := rfl
    rw [hval]
    exact ⟨fun hu ↦ by simpa [eqv] using hu.map eqv.symm.toRingHom,
      fun hu ↦ hu.map eqv.toRingHom⟩
  rw [hunit_iff]
  refine ⟨fun hu ↦ ?_, fun hmem ↦ ?_⟩
  · have htop : (Spec (.of K)).basicOpen r = ⊤ := (Spec (.of K)).basicOpen_of_isUnit hu
    rw [hloc] at htop
    have : IsLocalRing.closedPoint K ∈ P ⁻¹ᵁ L.obj.nonvanishingLocus s := by
      rw [htop]; exact Opens.mem_top _
    exact this
  · have htop : (Spec (.of K)).basicOpen r = ⊤ :=
      open_eq_top_of_mem_closedPoint_nth _ (hloc.symm ▸ hmem)
    have hmem_basic : IsLocalRing.closedPoint K ∈ (Spec (.of K)).basicOpen r := by
      rw [htop]; exact Opens.mem_top _
    refine hunit_iff.mp fun h0 ↦ ?_
    have hr0 : r = 0 := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective <| by
      change evalSectionAtNth P L e s = (Scheme.ΓSpecIso (.of K)).hom 0; rw [h0, map_zero]
    rw [hr0, (Spec (.of K)).basicOpen_zero] at hmem_basic
    exact hmem_basic

private lemma evalSectionAtNth_tuple_ne_zero {X : Scheme.{u}} {α : Type*} (P : Spec (.of K) ⟶ X)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (e : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj L).obj ≅
      𝟙_ (Spec (.of K)).Modules)
    {s : α → Γ(L.obj, ⊤)} (hs : L.IsGeneratingSectionFamily s) :
    (fun i ↦ evalSectionAtNth P L e (s i)) ≠ 0 := by
  obtain ⟨i, hi⟩ :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.isGeneratingSectionFamily_iff_forall L s).mp hs
      (P (IsLocalRing.closedPoint K))
  exact Function.ne_iff.mpr ⟨i, (evalSectionAtNth_ne_zero_iff P L e (s i)).mpr hi⟩

private lemma unit_auto_app_top_nth (φ : 𝟙_ (Spec (.of K)).Modules ≅ 𝟙_ (Spec (.of K)).Modules) :
    ∃ u : Kˣ, ∀ r : Γ(Spec (.of K), ⊤),
      (Scheme.ΓSpecIso (.of K)).hom (φ.hom.app ⊤ r) =
        (u : K) * (Scheme.ΓSpecIso (.of K)).hom r := by
  let one : Γ(𝟙_ (Spec (.of K)).Modules, ⊤) := (1 : Γ(Spec (.of K), ⊤))
  let a : Γ(Spec (.of K), ⊤) := φ.hom.app ⊤ one
  let b : Γ(Spec (.of K), ⊤) := φ.inv.app ⊤ one
  have hhom (r : Γ(Spec (.of K), ⊤)) : (φ.hom.app ⊤ r : Γ(Spec (.of K), ⊤)) = r * a :=
    (congrArg (fun x : Γ(Spec (.of K), ⊤) ↦ (φ.hom.app ⊤ x : Γ(Spec (.of K), ⊤)))
      (mul_one r).symm).trans (φ.hom.app_smul (U := ⊤) r one)
  have hinv (r : Γ(Spec (.of K), ⊤)) : (φ.inv.app ⊤ r : Γ(Spec (.of K), ⊤)) = r * b :=
    (congrArg (fun x : Γ(Spec (.of K), ⊤) ↦ (φ.inv.app ⊤ x : Γ(Spec (.of K), ⊤)))
      (mul_one r).symm).trans (φ.inv.app_smul (U := ⊤) r one)
  have hab : a * b = 1 := by
    have h1 := congr($(φ.hom_inv_id).app ⊤ one)
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h1
    exact (hinv a).symm.trans h1
  let ua : K := (Scheme.ΓSpecIso (.of K)).hom a
  let ub : K := (Scheme.ΓSpecIso (.of K)).hom b
  have huab : ua * ub = 1 := by
    change (Scheme.ΓSpecIso (.of K)).hom a * (Scheme.ΓSpecIso (.of K)).hom b = 1
    rw [← map_mul, hab, map_one]
  refine ⟨Units.mkOfMulEqOne ua ub huab, fun r ↦ ?_⟩
  rw [hhom r, map_mul, mul_comm]; rfl

/-- The **projective coordinate point** `weilProjPoint L s hs P ∈ ℙ K (α → K)` attached to an
invertible sheaf `L` on `X`, a generating family of global sections `s : α → Γ(L, ⊤)`, and a
`K`-valued point `P : Spec K ⟶ X` (independent of local trivialization of `P^* L`). -/
def weilProjPoint {X : Scheme.{u}} {α : Type*} (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X) :
    ℙ K (α → K) :=
  _root_.Projectivization.mk K (fun i ↦ evalSectionAtNth P L (specTrivIsoNth P L) (s i))
    (evalSectionAtNth_tuple_ne_zero P L (specTrivIsoNth P L) hs)

private lemma weilProjPoint_eq_mk_of_triv {X : Scheme.{u}} {α : Type*}
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X)
    (e : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj L).obj ≅
      𝟙_ (Spec (.of K)).Modules) :
    weilProjPoint L s hs P =
      _root_.Projectivization.mk K (fun i ↦ evalSectionAtNth P L e (s i))
        (evalSectionAtNth_tuple_ne_zero P L e hs) := by
  rw [weilProjPoint, _root_.Projectivization.mk_eq_mk_iff]
  obtain ⟨u, hu⟩ := unit_auto_app_top_nth (e.symm ≪≫ specTrivIsoNth P L)
  refine ⟨u, funext fun i ↦ ?_⟩
  let r : Γ(Spec (.of K), ⊤) :=
    e.hom.app ⊤ (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L (s i))
  change (u : K) * (Scheme.ΓSpecIso (.of K)).hom r =
    evalSectionAtNth P L (specTrivIsoNth P L) (s i)
  refine (hu r).symm.trans ?_
  dsimp only [evalSectionAtNth]
  congr 1
  have h1 :
      e.inv.app ⊤
          (e.hom.app ⊤
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L (s i))) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L (s i) := by
    change ((e.hom ≫ e.inv).app ⊤)
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection P L (s i)) = _
    rw [e.hom_inv_id]; rfl
  exact congrArg ((specTrivIsoNth P L).hom.app ⊤) h1

/-- **Functoriality of `weilProjPoint` under scheme morphisms**: pulling back `(L, s, hs)` along
`f : Y ⟶ X` evaluates at `P : Spec K ⟶ Y` identically to `(L, s, hs)` at `P ≫ f`. -/
theorem weilProjPoint_pullback {X Y : Scheme.{u}} {α : Type*} (f : Y ⟶ X)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : α → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ Y) :
    weilProjPoint ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L)
        (fun i ↦ TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection f L (s i))
        (hs.pullback f) P =
      weilProjPoint L s hs (P ≫ f) := by
  let e :
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback P).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L)).obj ≅
        𝟙_ (Spec (.of K)).Modules :=
    (Scheme.Modules.pullbackComp P f).app L.obj ≪≫ specTrivIsoNth (P ≫ f) L
  rw [weilProjPoint_eq_mk_of_triv _ _ _ P e, weilProjPoint]
  congr 1; ext i
  change (Scheme.ΓSpecIso (.of K)).hom ((specTrivIsoNth (P ≫ f) L).hom.app ⊤
      (((Scheme.Modules.pullbackComp P f).hom.app L.obj).app ⊤
        (P.pullbackSectionsLE
          ((Scheme.Modules.pullback f).obj L.obj) ⊤ ⊤ P.preimage_top.ge
          (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s i))))) = _
  rw [f.pullbackSectionsLE_comp_hom L.obj ⊤ P ⊤ f.preimage_top.ge P.preimage_top.ge (s i)]
  rfl

/-- The **relative logarithmic Weil height** `h_{K, L, s}(P) ≥ 0` of a `K`-point `P : Spec K ⟶ X`
with respect to an invertible sheaf `L` and finite generating section family `s`. -/
@[expose]
def relLogWeilHeight [_root_.Height.AdmissibleAbsValues K] {X : Scheme.{u}} {α : Type*}
    [Finite α] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : α → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X) : ℝ :=
  (weilProjPoint L s hs P).logHeight

/-- Nonnegativity of `relLogWeilHeight` for base-point-free generating section families. -/
theorem relLogWeilHeight_nonneg [_root_.Height.AdmissibleAbsValues K] {X : Scheme.{u}}
    {α : Type*} [Finite α] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X) :
    0 ≤ relLogWeilHeight L s hs P :=
  _root_.Projectivization.logHeight_nonneg _

/-- **Functoriality** of `relLogWeilHeight` under morphisms `f : Y ⟶ X`. -/
theorem relLogWeilHeight_pullback [_root_.Height.AdmissibleAbsValues K] {X Y : Scheme.{u}}
    {α : Type*} [Finite α] (f : Y ⟶ X) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ Y) :
    relLogWeilHeight ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L)
        (fun i ↦ TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection f L (s i))
        (hs.pullback f) P =
      relLogWeilHeight L s hs (P ≫ f) := by
  rw [relLogWeilHeight, relLogWeilHeight, weilProjPoint_pullback]

/-- The **absolute logarithmic Weil height** `h_{L, s}(P) ≥ 0` of a `K`-point `P : Spec K ⟶ X`
over any characteristic-zero field `K` (in particular any algebraic extension `K / ℚ` or `ℚ̄`). -/
@[expose]
def absLogWeilHeight [CharZero K] {X : Scheme.{u}}
    {α : Type*} [Finite α] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X) : ℝ :=
  PaperLib.Projectivization.absLogWeilHeight (weilProjPoint L s hs P)

/-- Nonnegativity of `absLogWeilHeight` for base-point-free generating section families. -/
theorem absLogWeilHeight_nonneg [CharZero K]
    {X : Scheme.{u}} {α : Type*} [Finite α] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : α → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ X) :
    0 ≤ absLogWeilHeight L s hs P :=
  PaperLib.Projectivization.absLogWeilHeight_nonneg _

/-- **Functoriality** of `absLogWeilHeight` under morphisms `f : Y ⟶ X`. -/
theorem absLogWeilHeight_pullback [CharZero K]
    {X Y : Scheme.{u}} {α : Type*} [Finite α] (f : Y ⟶ X)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (s : α → Γ(L.obj, ⊤))
    (hs : L.IsGeneratingSectionFamily s) (P : Spec (.of K) ⟶ Y) :
    absLogWeilHeight ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj L)
        (fun i ↦ TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection f L (s i))
        (hs.pullback f) P =
      absLogWeilHeight L s hs (P ≫ f) := by
  rw [absLogWeilHeight, absLogWeilHeight, weilProjPoint_pullback]

/-- **Northcott finiteness** on `X(K)` for any presentation `(L, s, hs)` whose projective morphism
separates `K`-points (in particular any closed immersion / very ample presentation over a number
field). -/
theorem northcott_relLogWeilHeight_of_injective [_root_.Height.AdmissibleAbsValues K] {n : ℕ}
    [Northcott (_root_.Projectivization.mulHeight (K := K) (ι := Fin (n + 1)))] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s)
    (hinj : Function.Injective (fun P : {P : Spec (.of K) ⟶ X // P ≫ (X ↘ Spec (.of K)) = 𝟙 _} ↦
      weilProjPoint L s hs P.1)) :
    Northcott (fun P : {P : Spec (.of K) ⟶ X // P ≫ (X ↘ Spec (.of K)) = 𝟙 _} ↦
      relLogWeilHeight L s hs P.1) where
  finite_le B :=
    (Northcott.finite_le
      (h := _root_.Projectivization.logHeight (K := K) (ι := Fin (n + 1))) B).preimage
      hinj.injOn

end WeilProjPoint

end AlgebraicGeometry.InvertibleSheaf

/-! ### 3. Néron–Tate canonical height, discrete gap, regulator, and local decomposition -/

namespace Height

open _root_.Height

section NeronTateGeneral

variable {G : Type*} [AddCommGroup G]

/-- Approximate parallelogram heights are stable under `O(1)` bounded perturbations. -/
theorem isApproxParallelogramHeight_of_sub_mem_bounded {h₁ h₂ : G → ℝ}
    (hh₁ : IsApproxParallelogramHeight h₁) (hbdd : h₁ - h₂ ∈ boundedHeightSubmodule G) :
    IsApproxParallelogramHeight h₂ := by
  rw [isApproxParallelogramHeight_iff] at hh₁ ⊢
  obtain ⟨C₁, hC₁⟩ := hh₁
  obtain ⟨B, hB⟩ := mem_boundedHeightSubmodule_iff.mp hbdd
  refine ⟨C₁ + 6 * |B|, fun x y ↦ ?_⟩
  have hx := hB x
  have hy := hB y
  have hxy := hB (x + y)
  have hxmy := hB (x - y)
  have h1 := hC₁ x y
  simp only [Pi.sub_apply] at hx hy hxy hxmy
  have hle_B : B ≤ |B| := le_abs_self B
  rw [abs_le] at hx hy hxy hxmy h1 ⊢
  constructor <;> linarith

/-- **Exact `O(1)`-independence of the Néron–Tate canonical height**: two height functions on `G`
differing by a bounded `O(1)` function have the **exact same** Néron–Tate canonical height. -/
theorem abelianCanonicalHeight_eq_of_sub_mem_bounded {h₁ h₂ : G → ℝ}
    (hh₁ : IsApproxParallelogramHeight h₁) (hbdd : h₁ - h₂ ∈ boundedHeightSubmodule G) :
    abelianCanonicalHeight h₁ = abelianCanonicalHeight h₂ := by
  have hh₂ : IsApproxParallelogramHeight h₂ :=
    isApproxParallelogramHeight_of_sub_mem_bounded hh₁ hbdd
  obtain ⟨M₁, _, hM₁⟩ := exists_abs_abelianCanonicalHeight_sub_le hh₁
  obtain ⟨B, hB⟩ := mem_boundedHeightSubmodule_iff.mp hbdd
  rw [funext (abelianCanonicalHeight_def h₂)]
  refine eq_dynamicalHeight_of_map_eq_and_bdd hh₂.isQuasiScalingHeight_two_nsmul
    (fun x ↦ by
      have := abelianCanonicalHeight_nsmul hh₁ 2 x
      norm_num at this
      exact this)
    ⟨M₁ + |B|, fun x ↦ ?_⟩
  have hx1 := hM₁ x
  have hxB := hB x
  simp only [Pi.sub_apply] at hxB
  have hle_B : B ≤ |B| := le_abs_self B
  rw [abs_le] at hx1 hxB ⊢
  constructor <;> linarith

/-- **Discrete Bogomolov height gap over Northcott bases** (proved unconditionally under standard
Lean axioms): if `h : G → ℝ` satisfies `IsApproxParallelogramHeight h` and `[Northcott h]`, then
there exists `ε > 0` such that every `x ∈ G` with `abelianCanonicalHeight h x < ε` is torsion. -/
theorem exists_pos_gap_abelianCanonicalHeight_of_northcott {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] :
    ∃ ε > 0, ∀ x : G, abelianCanonicalHeight h x < ε → x ∈ Submodule.torsion ℤ G := by
  classical
  have : Northcott (abelianCanonicalHeight h) := (northcott_abelianCanonicalHeight_iff hh).mpr ‹_›
  have hfinS : {x : G | abelianCanonicalHeight h x ≤ 1}.Finite :=
    Northcott.finite_le (h := abelianCanonicalHeight h) 1
  let F : Finset ℝ := (hfinS.image (abelianCanonicalHeight h)).toFinset.erase 0
  by_cases hF : F.Nonempty
  · let m := F.min' hF
    have hm_mem : m ∈ (hfinS.image (abelianCanonicalHeight h)).toFinset.erase 0 :=
      Finset.min'_mem F hF
    have hm_ne : m ≠ 0 := Finset.ne_of_mem_erase hm_mem
    obtain ⟨x₀, _, hx₀⟩ :=
      ((hfinS.image (abelianCanonicalHeight h)).mem_toFinset).mp (Finset.mem_of_mem_erase hm_mem)
    have hm_pos : 0 < m :=
      lt_of_le_of_ne (hx₀ ▸ abelianCanonicalHeight_nonneg_of_northcott hh x₀) hm_ne.symm
    refine ⟨min 1 m, lt_min zero_lt_one hm_pos, fun x hx ↦ ?_⟩
    have hx1 : abelianCanonicalHeight h x ≤ 1 := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
    have hxm : abelianCanonicalHeight h x < m := lt_of_lt_of_le hx (min_le_right _ _)
    have hx0 : abelianCanonicalHeight h x = 0 := by
      by_contra hne
      have hmemF : abelianCanonicalHeight h x ∈ F :=
        Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset _).mpr ⟨x, hx1, rfl⟩⟩
      exact not_le_of_gt hxm (Finset.min'_le F _ hmemF)
    exact (abelianCanonicalHeight_eq_zero_iff_mem_torsion hh x).mp hx0
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hx1 : abelianCanonicalHeight h x ≤ 1 := le_of_lt hx
    have hx0 : abelianCanonicalHeight h x = 0 := by
      by_contra hne
      have hmemF : abelianCanonicalHeight h x ∈ F :=
        Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset _).mpr ⟨x, hx1, rfl⟩⟩
      rw [hF] at hmemF
      exact Finset.notMem_empty _ hmemF
    exact (abelianCanonicalHeight_eq_zero_iff_mem_torsion hh x).mp hx0

/-- **Basis-independence of the Néron–Tate regulator determinant**: for any two finite `ℤ`-bases
`b₁, b₂` of `G / torsion`, the determinants of their Néron–Tate Gram matrices are equal. -/
theorem abelianNeronTateGramMatrix_det_eq {h : G → ℝ} (hh : IsApproxParallelogramHeight h)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (b₁ : Module.Basis ι₁ ℤ (G ⧸ Submodule.torsion ℤ G))
    (b₂ : Module.Basis ι₂ ℤ (G ⧸ Submodule.torsion ℤ G)) :
    (abelianNeronTateGramMatrix hh b₁).det = (abelianNeronTateGramMatrix hh b₂).det := by
  have heq_card : Fintype.card ι₁ = Fintype.card ι₂ := by
    have := Module.finrank_eq_card_basis b₁
    have := Module.finrank_eq_card_basis b₂
    omega
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq heq_card
  let b₂' : Module.Basis ι₁ ℤ (G ⧸ Submodule.torsion ℤ G) := b₂.reindex e.symm
  have hreindex : (abelianNeronTateGramMatrix hh b₂').det =
      (abelianNeronTateGramMatrix hh b₂).det := by
    have hmat : abelianNeronTateGramMatrix hh b₂' =
        Matrix.reindex e.symm e.symm (abelianNeronTateGramMatrix hh b₂) := by
      ext i j
      simp [abelianNeronTateGramMatrix_apply, b₂']
    rw [hmat, Matrix.det_reindex_self]
  rw [← hreindex]
  let P : Matrix ι₁ ι₁ ℤ := b₂'.toMatrix b₁
  let Q : Matrix ι₁ ι₁ ℤ := b₁.toMatrix b₂'
  let Uℝ : Matrix ι₁ ι₁ ℝ := P.map (Int.castRingHom ℝ)
  have hrel : abelianNeronTateGramMatrix hh b₁ =
      Uℝᵀ * abelianNeronTateGramMatrix hh b₂' * Uℝ := by
    ext i j
    have hb₁ (k : ι₁) : b₁ k = ∑ a : ι₁, P a k • b₂' a :=
      (b₂'.sum_toMatrix_smul_self b₁ k).symm
    rw [abelianNeronTateGramMatrix_apply, hb₁ i, hb₁ j]
    simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Uℝ, Matrix.map_apply, eq_intCast,
      abelianNeronTateGramMatrix_apply]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hdetU_unit : IsUnit P.det := by
    refine IsUnit.of_mul_eq_one Q.det ?_
    rw [← Matrix.det_mul, b₂'.toMatrix_mul_toMatrix_flip b₁, Matrix.det_one]
  have hdetU_sq : (P.det : ℝ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hdetU_unit with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hdetUℝ : Uℝ.det = (P.det : ℝ) := by
    simpa [Uℝ] using (RingHom.map_det (Int.castRingHom ℝ) P).symm
  rw [hrel, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetUℝ]
  calc
    (P.det : ℝ) * (abelianNeronTateGramMatrix hh b₂').det * (P.det : ℝ)
      = ((P.det : ℝ) ^ 2) * (abelianNeronTateGramMatrix hh b₂').det := by ring
    _ = (abelianNeronTateGramMatrix hh b₂').det := by rw [hdetU_sq, one_mul]

/-- The **Néron–Tate regulator** `Reg(G, h) > 0` of a finitely generated abelian group `G` equipped
with an approximate parallelogram height `h` (canonically `G = A(K)` for an abelian variety `A`
over a number field `K`), independent of the chosen `ℤ`-basis of `G / G_tors`. -/
def neronTateRegulator [AddGroup.FG G] {h : G → ℝ} (hh : IsApproxParallelogramHeight h) : ℝ :=
  have : Module.Finite ℤ (G ⧸ Submodule.torsion ℤ G) := finite_quotient_torsion G
  have : Module.Free ℤ (G ⧸ Submodule.torsion ℤ G) := free_quotient_torsion G
  let b := Module.Free.chooseBasis ℤ (G ⧸ Submodule.torsion ℤ G)
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ (G ⧸ Submodule.torsion ℤ G)) :=
    Module.Free.ChooseBasisIndex.fintype ℤ (G ⧸ Submodule.torsion ℤ G)
  (abelianNeronTateGramMatrix hh b).det

/-- For any finite `ℤ`-basis `b` of `G / G_tors`, `neronTateRegulator hh` equals the determinant of
`abelianNeronTateGramMatrix hh b`. -/
theorem neronTateRegulator_eq_det [AddGroup.FG G] {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ (G ⧸ Submodule.torsion ℤ G)) :
    neronTateRegulator hh = (abelianNeronTateGramMatrix hh b).det := by
  classical
  unfold neronTateRegulator
  exact abelianNeronTateGramMatrix_det_eq hh _ b

/-- Strict positivity of the Néron–Tate regulator under `[Northcott h]`. -/
theorem neronTateRegulator_pos [AddGroup.FG G] {h : G → ℝ} (hh : IsApproxParallelogramHeight h)
    [Northcott h] : 0 < neronTateRegulator hh := by
  classical
  have : Module.Finite ℤ (G ⧸ Submodule.torsion ℤ G) := finite_quotient_torsion G
  have : Module.Free ℤ (G ⧸ Submodule.torsion ℤ G) := free_quotient_torsion G
  let b := Module.Free.chooseBasis ℤ (G ⧸ Submodule.torsion ℤ G)
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ (G ⧸ Submodule.torsion ℤ G)) :=
    Module.Free.ChooseBasisIndex.fintype ℤ (G ⧸ Submodule.torsion ℤ G)
  rw [neronTateRegulator_eq_det hh b]
  exact det_abelianNeronTateGramMatrix_pos hh b

/-- A **Néron local height decomposition** of a global approximate-parallelogram height `h : G → ℝ`
over an index type `Ω` of places (e.g. `InfinitePlace K ⊕ FinitePlace K`) consists of local height
functions `λ_v : U → ℝ` on a domain `U ⊆ G` (such as points off the support of a symmetric divisor)
with finite support at every `x ∈ U` whose sum equals `h x` up to `O(1)`. -/
@[expose]
def IsNeronLocalHeightSystem {Ω : Type*} (U : Set G) (loc : Ω → G → ℝ) (h : G → ℝ) : Prop :=
  IsApproxParallelogramHeight h ∧
    (∀ x ∈ U, (Function.support fun v ↦ loc v x).Finite) ∧
    ∃ C : ℝ, ∀ x ∈ U, |(∑ᶠ v : Ω, loc v x) - h x| ≤ C

/-- Logical characterization of `PaperLib.Height.IsNeronLocalHeightSystem`. -/
@[grind =]
theorem isNeronLocalHeightSystem_iff {Ω : Type*} {U : Set G} {loc : Ω → G → ℝ} {h : G → ℝ} :
    IsNeronLocalHeightSystem U loc h ↔
      IsApproxParallelogramHeight h ∧
        (∀ x ∈ U, (Function.support fun v ↦ loc v x).Finite) ∧
        ∃ C : ℝ, ∀ x ∈ U, |(∑ᶠ v : Ω, loc v x) - h x| ≤ C :=
  Iff.rfl

end NeronTateGeneral

end Height

namespace AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry (AbelianVariety)
open TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety

section EllipticHeightBridge

/-- Geometric naive Weil height on the `K`-rational points of the abelian variety
`W.toAbelianVariety` attached to an elliptic Weierstrass curve `W` over `K`. -/
@[expose]
def ellipticNaiveHeight {K : Type u} [Field K] [DecidableEq K] [_root_.Height.AdmissibleAbsValues K]
    (W : WeierstrassCurve K) [W.IsElliptic] (x : RationalPoints W.toAbelianVariety) : ℝ :=
  (toAbelianVarietyRationalPointsAddEquiv W x).naiveHeight

/-- Néron–Tate canonical height on `RationalPoints W.toAbelianVariety`. -/
@[expose]
def ellipticNeronTateHeight {K : Type u} [Field K] [DecidableEq K]
    [_root_.Height.AdmissibleAbsValues K] (W : WeierstrassCurve K) [W.IsElliptic]
    (x : RationalPoints W.toAbelianVariety) : ℝ :=
  _root_.Height.abelianCanonicalHeight (ellipticNaiveHeight W) x

/-- `ellipticNaiveHeight W` satisfies the approximate parallelogram law on `W.toAbelianVariety(K)`.
-/
theorem isApproxParallelogramHeight_ellipticNaiveHeight {K : Type u} [Field K] [DecidableEq K]
    [_root_.Height.AdmissibleAbsValues K] (W : WeierstrassCurve K) [W.IsElliptic] :
    _root_.Height.IsApproxParallelogramHeight (ellipticNaiveHeight W) := by
  obtain ⟨C, hC⟩ :=
    (_root_.Height.isApproxParallelogramHeight_iff _).mp
      (_root_.Height.isApproxParallelogramHeight_naiveHeight (W := W))
  refine (_root_.Height.isApproxParallelogramHeight_iff _).mpr ⟨C, fun x y ↦ ?_⟩
  simpa [ellipticNaiveHeight, map_add, map_sub] using
    hC (toAbelianVarietyRationalPointsAddEquiv W x) (toAbelianVarietyRationalPointsAddEquiv W y)

/-- Over any number field `K`, `ellipticNaiveHeight W` satisfies Northcott finiteness and induces a
strictly positive Néron–Tate regulator and discrete torsion height gap on `W.toAbelianVariety(K)`.
-/
theorem ellipticNeronTateHeight_regulator_and_gap {K : Type u} [Field K] [NumberField K]
    [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] :
    have : AddGroup.FG (RationalPoints W.toAbelianVariety) := mordellWeil_fg W.toAbelianVariety
    0 < PaperLib.Height.neronTateRegulator (isApproxParallelogramHeight_ellipticNaiveHeight W) ∧
      ∃ ε > 0, ∀ x : RationalPoints W.toAbelianVariety,
        ellipticNeronTateHeight W x < ε →
          x ∈ Submodule.torsion ℤ (RationalPoints W.toAbelianVariety) := by
  have : AddGroup.FG (RationalPoints W.toAbelianVariety) := mordellWeil_fg W.toAbelianVariety
  have : Northcott (ellipticNaiveHeight W) :=
    { finite_le := fun B ↦
        (Northcott.finite_le (h := WeierstrassCurve.Affine.Point.naiveHeight (W := W)) B).preimage
          (toAbelianVarietyRationalPointsAddEquiv W).injective.injOn }
  exact ⟨PaperLib.Height.neronTateRegulator_pos (isApproxParallelogramHeight_ellipticNaiveHeight W),
    PaperLib.Height.exists_pos_gap_abelianCanonicalHeight_of_northcott
      (isApproxParallelogramHeight_ellipticNaiveHeight W)⟩

end EllipticHeightBridge

end AlgebraicGeometry.AbelianVariety

/-! ### 4. Normalized Arakelov / Faltings heights -/

namespace NumberField.ArakelovDivisor

open _root_.NumberField.ArakelovDivisor

/-- Normalized **Arakelov height (degree)** `deg(D) / [K : ℚ]` of an Arakelov divisor `D` on
`Spec 𝓞_K`, invariant under principal Arakelov divisors. -/
@[expose]
def normalizedArakelovHeight {K : Type*} [Field K] [NumberField K] :
    _root_.NumberField.ArakelovDivisor K →+ ℝ where
  toFun D := D.degree / (Module.finrank ℚ K : ℝ)
  map_zero' := by simp
  map_add' D E := by rw [map_add, add_div]

@[simp]
theorem normalizedArakelovHeight_apply {K : Type*} [Field K] [NumberField K]
    (D : _root_.NumberField.ArakelovDivisor K) :
    normalizedArakelovHeight D = D.degree / (Module.finrank ℚ K : ℝ) := by
  rfl

theorem normalizedArakelovHeight_principalDivisor {K : Type*} [Field K] [NumberField K] (f : Kˣ) :
    normalizedArakelovHeight (principalDivisor f) = 0 := by
  rw [normalizedArakelovHeight_apply, degree_principalDivisor, zero_div]

end NumberField.ArakelovDivisor

namespace NumberField.ArakelovClassGroup

open _root_.NumberField.ArakelovClassGroup

/-- Normalized Arakelov height on the Arakelov Picard / class group `Piĉ(Spec 𝓞_K)`. -/
@[expose]
def normalizedArakelovHeight {K : Type*} [Field K] [NumberField K]
    (x : _root_.NumberField.ArakelovClassGroup K) : ℝ :=
  _root_.NumberField.ArakelovClassGroup.degree x / (Module.finrank ℚ K : ℝ)

@[simp]
theorem normalizedArakelovHeight_mk {K : Type*} [Field K] [NumberField K]
    (D : _root_.NumberField.ArakelovDivisor K) :
    normalizedArakelovHeight (mk D) =
      PaperLib.NumberField.ArakelovDivisor.normalizedArakelovHeight D := by
  rw [normalizedArakelovHeight, _root_.NumberField.ArakelovClassGroup.degree_mk,
    PaperLib.NumberField.ArakelovDivisor.normalizedArakelovHeight_apply]

end NumberField.ArakelovClassGroup

namespace AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry (AbelianVariety)
open TauCeti.AlgebraicGeometry.AbelianVariety

/-- The **Faltings Arakelov height** associated to a Néron model `𝓝` of an abelian variety `A` over
`Spec 𝓞_K` together with an Arakelov metrized class `ωHat ∈ Piĉ(Spec 𝓞_K)` refining
`PaperLib.GroupScheme.hodgeBundle 𝓝`. -/
@[expose]
def faltingsArakelovHeight {K : Type u} [Field K] [NumberField K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
    {𝓝 : Grp (Over (Spec (.of (𝓞 K))))}
    (_h𝓝 : IsNeronModel (𝓞 K) K A 𝓝)
    (ωHat : _root_.NumberField.ArakelovClassGroup K) : ℝ :=
  PaperLib.NumberField.ArakelovClassGroup.normalizedArakelovHeight ωHat

@[simp]
theorem faltingsArakelovHeight_zero {K : Type u} [Field K] [NumberField K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
    {𝓝 : Grp (Over (Spec (.of (𝓞 K))))}
    (h𝓝 : IsNeronModel (𝓞 K) K A 𝓝) :
    faltingsArakelovHeight h𝓝 0 = 0 := by
  simp [faltingsArakelovHeight, PaperLib.NumberField.ArakelovClassGroup.normalizedArakelovHeight]

end AlgebraicGeometry.AbelianVariety

/-! ### 5. Essential minimum, Bogomolov base cases, and Zilber–Pink carriers -/

namespace Height

/-- Set of **Zariski-generic height thresholds** for a subset `S ⊆ P` mapped into a topological
space `X` via `ι : P → X`: `θ ∈ genericThresholds ι h S` means `{x ∈ S | h x ≤ θ}` meets every open
set of `X` that meets `S` (i.e. has the same closure in `X` as `S`). -/
@[expose]
def genericThresholds {P X : Type*} [TopologicalSpace X] (ι : P → X) (h : P → ℝ)
    (S : Set P) : Set ℝ :=
  {θ : ℝ | ∀ U : Set X, IsOpen U → (U ∩ (ι '' S)).Nonempty →
    (U ∩ (ι '' {x ∈ S | h x ≤ θ})).Nonempty}

/-- Upward closure of `PaperLib.Height.genericThresholds`. -/
theorem genericThresholds_mem_of_le {P X : Type*} [TopologicalSpace X] {ι : P → X} {h : P → ℝ}
    {S : Set P} {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ genericThresholds ι h S) (hle : θ₁ ≤ θ₂) :
    θ₂ ∈ genericThresholds ι h S := fun U hU hne ↦ by
  obtain ⟨_, hyU, x, ⟨hxS, hx1⟩, rfl⟩ := h₁ U hU hne
  exact ⟨ι x, hyU, x, ⟨hxS, hx1.trans hle⟩, rfl⟩

/-- **Zhang's essential minimum** `μ^ess(S, h)` (S.-W. Zhang 1995, J. Algebraic Geom. 4, 281–300),
defined as the infimum of all Zariski-generic height thresholds of `S`. -/
@[expose]
def essentialMinimum {P X : Type*} [TopologicalSpace X] (ι : P → X) (h : P → ℝ)
    (S : Set P) : ℝ :=
  sInf (genericThresholds ι h S)

/-- Unfolding formula for `PaperLib.Height.essentialMinimum`. -/
theorem essentialMinimum_def {P X : Type*} [TopologicalSpace X] (ι : P → X) (h : P → ℝ)
    (S : Set P) :
    essentialMinimum ι h S = sInf (genericThresholds ι h S) := by
  rfl

/-- Nonnegativity of `essentialMinimum` whenever `h ≥ 0` on `S`, `S` is nonempty, and at least one
generic threshold exists. -/
theorem essentialMinimum_nonneg {P X : Type*} [TopologicalSpace X] {ι : P → X} {h : P → ℝ}
    {S : Set P} (hnonneg : ∀ x ∈ S, 0 ≤ h x) (hS : S.Nonempty)
    (hgen : (genericThresholds ι h S).Nonempty) :
    0 ≤ essentialMinimum ι h S := by
  refine le_csInf hgen fun θ hθ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨_, _, x, ⟨hxS, hxθ⟩, _⟩ :=
    hθ Set.univ isOpen_univ ⟨ι x₀, Set.mem_univ _, x₀, hx₀, rfl⟩
  exact (hnonneg x hxS).trans hxθ

end Height

namespace AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry (AbelianVariety)
open TauCeti.AlgebraicGeometry.AbelianVariety

/-- The **torsion-coset locus** inside `RationalPointsIn A X`: points of `X` contained in some
torsion coset `C = t + B` (`t ∈ A_tors`, `B` an abelian subvariety, including `B = 0`) lying inside
the closed subscheme `X` (`X ≤ C` in reverse ideal-sheaf order). -/
@[expose]
def torsionCosetLocus {K : Type u} [Field K] (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (X : A.toScheme.IdealSheafData) : Set (RationalPoints A) :=
  {x ∈ RationalPointsIn A X |
    ∃ C : A.toScheme.IdealSheafData, IsTorsionCoset A C ∧ X ≤ C ∧ x ∈ RationalPointsIn A C}

@[grind =]
theorem mem_torsionCosetLocus_iff {K : Type u} [Field K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
    {X : A.toScheme.IdealSheafData} {x : (RationalPoints A)} :
    x ∈ torsionCosetLocus A X ↔
      x ∈ RationalPointsIn A X ∧
        ∃ C : A.toScheme.IdealSheafData, IsTorsionCoset A C ∧ X ≤ C ∧ x ∈ RationalPointsIn A C :=
  Iff.rfl

theorem torsionCosetLocus_subset_rationalPointsIn {K : Type u} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    torsionCosetLocus A X ⊆ RationalPointsIn A X := fun _ hx ↦ hx.1

@[simp]
theorem torsionCosetLocus_top {K : Type u} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    torsionCosetLocus A ⊤ = ∅ := by
  ext x
  simp [torsionCosetLocus, rationalPointsIn_top]

@[simp]
theorem torsionCosetLocus_bot {K : Type u} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    torsionCosetLocus A ⊥ = Set.univ := by
  ext x
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨by simp [rationalPointsIn_bot], ⊥, ?_, bot_le,
    by simp [rationalPointsIn_bot]⟩⟩
  rw [isTorsionCoset_iff]
  exact ⟨0, ⊥, zero_mem _, isAbelianSubvariety_bot A, (translateSubscheme_bot A 0).symm⟩

/-- Every torsion point lying in `X` belongs to `torsionCosetLocus A X` (via the `0`-dimensional
torsion coset `{t}`). -/
theorem torsion_mem_torsionCosetLocus {K : Type u} [Field K]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
    {X : A.toScheme.IdealSheafData} {t : (RationalPoints A)} (htX : t ∈ RationalPointsIn A X)
    (ht : t ∈ AddCommGroup.torsion (RationalPoints A)) :
    t ∈ torsionCosetLocus A X := by
  refine ⟨htX, translateSubscheme A t (zeroSubscheme A), ?_, ?_, ?_⟩
  · exact (isTorsionCoset_iff A _).mpr
      ⟨t, zeroSubscheme A, ht, isAbelianSubvariety_zeroSubscheme A, rfl⟩
  · rw [translateSubscheme_zeroSubscheme]
    exact mem_rationalPointsIn_iff.mp htX
  · simp [rationalPointsIn_translateSubscheme_zeroSubscheme]

/-- Absolute logarithmic Weil height on (RationalPoints `(A.baseChange (AlgebraicClosure K)))`
induced by a generating section family `(L, s, hs)` on `A` over a number field `K`. -/
@[expose]
def absBaseChangeWeilHeight {K : Type u} [Field K] [NumberField K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    {n : ℕ} (L : TauCeti.AlgebraicGeometry.InvertibleSheaf A.toScheme)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s)
    (x : (RationalPoints (A.baseChange (AlgebraicClosure K)))) : ℝ :=
  have : CharZero (AlgebraicClosure K) :=
    (RingHom.charZero_iff (algebraMap K (AlgebraicClosure K)).injective).mp inferInstance
  let π : (A.baseChange (AlgebraicClosure K)).toScheme ⟶ A.toScheme :=
    baseChangeProj (AlgebraicClosure K) A
  PaperLib.AlgebraicGeometry.InvertibleSheaf.absLogWeilHeight
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback π).obj L)
    (fun i ↦ TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackGlobalSection π L (s i))
    (hs.pullback π) (PointGroup.toPoint x).left

/-- Absolute **Néron–Tate canonical height** on (RationalPoints `(A.baseChange (AlgebraicClosure
  K)))`
attached to a symmetric invertible sheaf `(L, s, hs)` on `A`. -/
@[expose]
def absBaseChangeNeronTateHeight {K : Type u} [Field K] [NumberField K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    {n : ℕ} (L : TauCeti.AlgebraicGeometry.InvertibleSheaf A.toScheme)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s)
    (x : (RationalPoints (A.baseChange (AlgebraicClosure K)))) : ℝ :=
  _root_.Height.abelianCanonicalHeight (absBaseChangeWeilHeight A L s hs) x

/-- **Unconditional ambient base case** (`X = ⊥`, proved under standard Lean axioms): the whole
abelian variety `A_{K̄}` is itself a single torsion coset `0 + A_{K̄}` covering all small points
for `ε = 1`. -/
theorem bogomolov_bot (K : Type u) [Field K] [NumberField K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    {n : ℕ} (L : TauCeti.AlgebraicGeometry.InvertibleSheaf A.toScheme)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) :
    let Abar := A.baseChange (AlgebraicClosure K)
    ∃ (ε : ℝ) (m : ℕ) (C : Fin m → Abar.toScheme.IdealSheafData),
      0 < ε ∧ (∀ i, IsTorsionCoset Abar (C i) ∧ (⊥ : Abar.toScheme.IdealSheafData) ≤ C i) ∧
        ∀ x ∈ RationalPointsIn Abar ⊥, absBaseChangeNeronTateHeight A L s hs x < ε →
          ∃ i : Fin m, x ∈ RationalPointsIn Abar (C i) := by
  let Abar := A.baseChange (AlgebraicClosure K)
  refine ⟨1, 1, fun _ ↦ ⊥, zero_lt_one, fun _ ↦ ⟨?_, bot_le⟩, fun _ _ _ ↦ ⟨0, ?_⟩⟩
  · exact (isTorsionCoset_iff Abar ⊥).mpr
      ⟨0, ⊥, zero_mem _, isAbelianSubvariety_bot Abar, (translateSubscheme_bot Abar 0).symm⟩
  · simp [rationalPointsIn_bot]

/-- **Unconditional empty base case** (`X = ⊤`, proved under standard Lean axioms). -/
theorem bogomolov_top (K : Type u) [Field K] [NumberField K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K)
    {n : ℕ} (L : TauCeti.AlgebraicGeometry.InvertibleSheaf A.toScheme)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) :
    let Abar := A.baseChange (AlgebraicClosure K)
    ∃ (ε : ℝ) (m : ℕ) (C : Fin m → Abar.toScheme.IdealSheafData),
      0 < ε ∧ (∀ i, IsTorsionCoset Abar (C i) ∧ (⊤ : Abar.toScheme.IdealSheafData) ≤ C i) ∧
        ∀ x ∈ RationalPointsIn Abar ⊤, absBaseChangeNeronTateHeight A L s hs x < ε →
          ∃ i : Fin m, x ∈ RationalPointsIn Abar (C i) := by
  refine ⟨1, 0, Fin.elim0, zero_lt_one, fun i ↦ i.elim0, fun _ hx _ ↦ ?_⟩
  rw [rationalPointsIn_top] at hx
  exact False.elim hx

/-- **Hypothesis-sharpness witness for torsion-coset exclusion** (proved under standard Lean
axioms): over `ℚ̄`, there exist an elliptic curve `E` and a proper closed subscheme `X` of `E × E`
containing infinitely many torsion points, showing that positive-dimensional torsion cosets cannot
be omitted in Bogomolov-type small-point results. -/
theorem exists_algClosed_proper_subscheme_infinite_zero_height_torsion :
    ∃ (E : TauCeti.AlgebraicGeometry.AbelianVariety (AlgebraicClosure ℚ))
      (X : (E.prod E).toScheme.IdealSheafData),
      E.dim = 1 ∧ X ≠ ⊥ ∧ ¬ IsCosetFree (E.prod E) X ∧
        (RationalPointsIn (E.prod E) X ∩
          (AddCommGroup.torsion (RationalPoints (E.prod E)) :
            Set (RationalPoints (E.prod E)))).Infinite := by
  obtain ⟨E, X, hdim, _, hne, hncf, hinf⟩ := exists_algClosed_proper_subscheme_infinite_torsion
  exact ⟨E, X, hdim, hne, hncf, hinf⟩

/-- **Pink's unlikely-torsion-intersection locus** on an abelian variety `A` over a field `Ω`
(R. Pink 2005, Progress in Math. 243, 251–282): the set of `Ω`-points `x ∈ X(Ω)` lying in some
torsion coset `t + B'` (`t ∈ A(Ω)_tors`, `j : B' ↪ A` a closed immersion of abelian varieties) of
strictly complementary dimension `dim X + dim B' < dim A`. -/
@[expose]
def unlikelyTorsionIntersectionLocus {Ω : Type u} [Field Ω]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety Ω)
    (X : A.toScheme.IdealSheafData) : Set (RationalPoints A) :=
  {x ∈ RationalPointsIn A X |
    ∃ (t : (RationalPoints A)) (B' : TauCeti.AlgebraicGeometry.AbelianVariety Ω) (j : B' ⟶ A),
      t ∈ AddCommGroup.torsion (RationalPoints A) ∧ IsClosedImmersion (Hom.toSchemeHom j) ∧
        topologicalKrullDim X.subscheme + B'.dim < A.dim ∧
        x ∈ RationalPointsIn A (translateSubscheme A t (Hom.toSchemeHom j).ker)}

/-- Logical characterization of `unlikelyTorsionIntersectionLocus`. -/
@[grind =]
theorem mem_unlikelyTorsionIntersectionLocus_iff {Ω : Type u} [Field Ω]
    {A : TauCeti.AlgebraicGeometry.AbelianVariety Ω}
    {X : A.toScheme.IdealSheafData} {x : (RationalPoints A)} :
    x ∈ unlikelyTorsionIntersectionLocus A X ↔
      x ∈ RationalPointsIn A X ∧
        ∃ (t : (RationalPoints A)) (B' : TauCeti.AlgebraicGeometry.AbelianVariety Ω) (j : B' ⟶ A),
          t ∈ AddCommGroup.torsion (RationalPoints A) ∧ IsClosedImmersion (Hom.toSchemeHom j) ∧
            topologicalKrullDim X.subscheme + B'.dim < A.dim ∧
            x ∈ RationalPointsIn A (translateSubscheme A t (Hom.toSchemeHom j).ker) :=
  Iff.rfl

@[simp]
theorem unlikelyTorsionIntersectionLocus_top {Ω : Type u} [Field Ω]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety Ω) :
    unlikelyTorsionIntersectionLocus A ⊤ = ∅ := by
  ext x
  simp [unlikelyTorsionIntersectionLocus, rationalPointsIn_top]

@[simp]
theorem unlikelyTorsionIntersectionLocus_trivial {Ω : Type u} [Field Ω]
    (X : (trivial Ω).toScheme.IdealSheafData) :
    unlikelyTorsionIntersectionLocus (trivial Ω) X = ∅ := by
  ext x
  simp only [mem_unlikelyTorsionIntersectionLocus_iff, Set.mem_empty_iff_false, iff_false,
    not_and, not_exists]
  intro hx _ B' _ _ _ hlt _
  rw [dim_trivial] at hlt
  obtain ⟨g, _⟩ := mem_rationalPointsIn_iff_exists_factor.mp hx
  have hX0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X.subscheme :=
    Order.krullDim_nonneg_iff.mpr
      ⟨⟨closure {g (IsLocalRing.closedPoint Ω)}, isIrreducible_singleton.closure,
        isClosed_closure⟩⟩
  have hB0 : (0 : WithBot ℕ∞) ≤ B'.dim := by
    rw [← finrank_tangentSpace_eq_dim B']
    exact Nat.cast_nonneg _
  exact not_lt_of_ge (add_nonneg hX0 hB0) hlt

/-- **Zilber–Pink conjecture for abelian varieties** (B. Zilber 2002; R. Pink 2005, *A combination
of the conjectures of Mordell–Lang and André–Oort*, Progress in Math. 243, Birkhäuser, 251–282,
Conjecture 6.1): for every algebraically closed field `Ω` of characteristic zero, every abelian
variety `A / Ω`, and every closed subscheme `X ⊆ A` with irreducible non-empty underlying locus not
contained in any proper torsion coset of `A`, the unlikely-torsion-intersection locus of `X` is not
Zariski-dense in `X`. -/
@[expose]
def ZilberPinkAbelianConjecture : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety Ω) (X : A.toScheme.IdealSheafData),
    IsIrreducible (X.support : Set A.toScheme) →
    (∀ C : A.toScheme.IdealSheafData, IsTorsionCoset A C → C ≠ ⊥ → ¬ (X ≤ C)) →
    zariskiClosure A (unlikelyTorsionIntersectionLocus A X) ≠ (X.support : Set A.toScheme)

/-- Unfolding formula for `ZilberPinkAbelianConjecture`. -/
theorem zilberPinkAbelianConjecture_def :
    ZilberPinkAbelianConjecture.{u} =
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
        (A : TauCeti.AlgebraicGeometry.AbelianVariety Ω) (X : A.toScheme.IdealSheafData),
        IsIrreducible (X.support : Set A.toScheme) →
        (∀ C : A.toScheme.IdealSheafData, IsTorsionCoset A C → C ≠ ⊥ → ¬ (X ≤ C)) →
        zariskiClosure A (unlikelyTorsionIntersectionLocus A X) ≠ (X.support : Set A.toScheme) := by
  rfl

/-- Logical characterization of `ZilberPinkAbelianConjecture`. -/
@[grind =]
theorem zilberPinkAbelianConjecture_iff :
    ZilberPinkAbelianConjecture.{u} ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
        (A : TauCeti.AlgebraicGeometry.AbelianVariety Ω) (X : A.toScheme.IdealSheafData),
        IsIrreducible (X.support : Set A.toScheme) →
        (∀ C : A.toScheme.IdealSheafData, IsTorsionCoset A C → C ≠ ⊥ → ¬ (X ≤ C)) →
        zariskiClosure A (unlikelyTorsionIntersectionLocus A X) ≠ (X.support : Set A.toScheme) :=
  Iff.rfl

end AlgebraicGeometry.AbelianVariety

end PaperLib
