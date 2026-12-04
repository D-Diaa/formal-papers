module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm

import Mathlib.Analysis.Complex.Liouville
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.CoordinateRingIntegral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.IsTrivialOn

/-!
# Analytic Vélu Quotients and Cusp-Meromorphy for Integral Functions

This module provides two analytic-algebraic bridges for the comparison of modular curves:

1. **Affine point evaluation of Vélu isogenies and changes of variables**
   (`veluIsogeny_toPointHom_some`, `variableChangeIsogeny_toPointHom`, `toPointHom_comp`):
   Over a separably closed field, the class-group point map `Isogeny.toPointHom` of
   `veluIsogeny W Φ` agrees off the kernel with the explicit Vélu coordinate sums
   $$X_\Phi(P) = \sum_{Q \in \Phi} \bigl(x(P + Q) - x(Q)\bigr), \qquad
     Y_\Phi(P) = \sum_{Q \in \Phi} \bigl(y(P + Q) - y(Q)\bigr),$$
   and `toPointHom` is compatible with admissible changes of variables and composition of separable
   isogenies.
2. **Analytic Vélu quotient on complex tori** (`veluCurve_periodPair_eq`,
   `tateNormalFormCoeffs_veluQuotient`):
   For $z \in \mathbb{H}$ and $\ell \ge 1$, the Weierstrass $\wp$-function of the lattice
   $\Lambda' = \mathbb{Z}(z/\ell) + \mathbb{Z}$ satisfies the Vélu sum identity over the cyclic
   subgroup $\Phi_z = \langle z/\ell \rangle \le E_z(\mathbb{C})$. Consequently
   `veluCurve (E_z.toAffine) Φ_z = E_{z/\ell}`, the Vélu isogeny sends the point of $1/L$ on $E_z$
   to the point of $1/L$ on $E_{z/\ell}$, and the Tate normal form coefficients of the quotient of
   any isomorphic curve agree with those of $(E_{z/\ell}, 1/L)$.
3. **Cusp-meromorphy for integral holomorphic functions** (`meromorphicFunction_of_integral_uhp`):
   Any $\Gamma$-invariant holomorphic function on $\mathbb{H}$ satisfying a monic polynomial
   relation with coefficients in $\mathcal{M}(X(\Gamma))$ extends to a meromorphic function on the
   compactified quotient $X(\Gamma)$.

All results are proved under standard Lean axioms.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, Chapters III, VI.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005, §§1.5, 2.4.
-/

public noncomputable section

open Asymptotics Complex Filter Function IsDedekindDomain MulAction OnePoint PeriodPair
  Polynomial Set Subgroup Subgroup.CompactifiedQuotient TauCeti UpperHalfPlane WeierstrassCurve
open scoped Manifold MatrixGroups Topology WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu

open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke

/-! ### Section 1: Affine Point Evaluation of Vélu Isogenies and Variable Changes -/

section PointEval

variable {F : Type*} [Field F]

private lemma valuation_finset_sum_lt_one {K Γ₀ : Type*} [Ring K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {ι : Type*}
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, v (f i) < 1) :
    v (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add v _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma mul_lt_one_of_lt_of_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b : Γ₀} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_mul' le_rfl hb).trans_lt (by rwa [mul_one])

private lemma mul_lt_one_of_le_of_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b : Γ₀} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  (mul_le_mul' ha le_rfl).trans_lt (by rwa [one_mul])

private lemma pointPlace_valuation_genericX_sub_lt_one (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {x y : F} (h : W.Nonsingular x y) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.genericX W - algebraMap F W.FunctionField x) < 1 := by
  rw [← Affine.algebraMap_XClass W x, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem, Affine.CoordinateRing.pointPlace_asIdeal,
    Affine.CoordinateRing.XYIdeal]
  exact Ideal.subset_span (by simp)

private lemma pointPlace_valuation_genericY_sub_lt_one (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {x y : F} (h : W.Nonsingular x y) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.genericY W - algebraMap F W.FunctionField y) < 1 := by
  rw [← Affine.algebraMap_YClass W y, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem, Affine.CoordinateRing.pointPlace_asIdeal,
    Affine.CoordinateRing.XYIdeal]
  exact Ideal.subset_span (by simp)

private lemma valuation_algebraMap_le_one_of_pointPlace {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] {x y : F} (h : W.Equation x y) (c : F) :
    (Affine.CoordinateRing.pointPlace h).valuation W.FunctionField
      (algebraMap F W.FunctionField c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_le_one _ _

private lemma valuation_algebraMap_eq_one_of_ne_zero {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] {x y : F} (h : W.Equation x y) {c : F} (hc : c ≠ 0) :
    (Affine.CoordinateRing.pointPlace h).valuation W.FunctionField
      (algebraMap F W.FunctionField c) = 1 := by
  have h1 := valuation_algebraMap_le_one_of_pointPlace h c
  have h2 := valuation_algebraMap_le_one_of_pointPlace h c⁻¹
  rw [map_inv₀, map_inv₀] at h2
  have hne : (Affine.CoordinateRing.pointPlace h).valuation W.FunctionField
      (algebraMap F W.FunctionField c) ≠ 0 := by
    rw [Valuation.ne_zero_iff, Ne, ← map_zero (algebraMap F W.FunctionField)]
    exact (algebraMap F W.FunctionField).injective.ne hc
  exact le_antisymm h1 (by simpa [hne] using (inv_le_one₀ (zero_lt_iff.mpr hne)).mp h2)

private lemma valuation_equation_diff_lt_one {W : WeierstrassCurve.Affine F} [W.IsElliptic]
    {x y : F} (h : W.Nonsingular x y) (W' : WeierstrassCurve F)
    {X Y : W.FunctionField} {x' y' : F}
    (hX : (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (X - algebraMap F W.FunctionField x') < 1)
    (hY : (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Y - algebraMap F W.FunctionField y') < 1) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      ((Y ^ 2 + algebraMap F _ W'.a₁ * X * Y + algebraMap F _ W'.a₃ * Y -
          (X ^ 3 + algebraMap F _ W'.a₂ * X ^ 2 + algebraMap F _ W'.a₄ * X +
            algebraMap F _ W'.a₆)) -
        algebraMap F W.FunctionField
          (y' ^ 2 + W'.a₁ * x' * y' + W'.a₃ * y' -
            (x' ^ 3 + W'.a₂ * x' ^ 2 + W'.a₄ * x' + W'.a₆))) < 1 := by
  set v := (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
  set ι := algebraMap F W.FunctionField
  have hleF (c : F) : v (ι c) ≤ 1 := valuation_algebraMap_le_one_of_pointPlace h.1 c
  have hXle : v X ≤ 1 := by
    have : X = (X - ι x') + ι x' := by ring
    rw [this]; exact (Valuation.map_add v _ _).trans (max_le hX.le (hleF x'))
  have hYle : v Y ≤ 1 := by
    have : Y = (Y - ι y') + ι y' := by ring
    rw [this]; exact (Valuation.map_add v _ _).trans (max_le hY.le (hleF y'))
  have hid : (Y ^ 2 + ι W'.a₁ * X * Y + ι W'.a₃ * Y -
        (X ^ 3 + ι W'.a₂ * X ^ 2 + ι W'.a₄ * X + ι W'.a₆)) -
      ι (y' ^ 2 + W'.a₁ * x' * y' + W'.a₃ * y' -
        (x' ^ 3 + W'.a₂ * x' ^ 2 + W'.a₄ * x' + W'.a₆)) =
      (Y - ι y') * (Y + ι y' + ι W'.a₁ * X + ι W'.a₃) +
      (X - ι x') * (ι W'.a₁ * ι y' - (X ^ 2 + X * ι x' + ι x' ^ 2) -
        ι W'.a₂ * (X + ι x') - ι W'.a₄) := by
    simp only [map_sub, map_add, map_mul, map_pow]
    ring
  rw [hid]
  have hmul_le {a b : W.FunctionField} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' ha hb
  have hadd_le {a b : W.FunctionField} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a + b) ≤ 1 :=
    (Valuation.map_add v a b).trans (max_le ha hb)
  have hsub_le {a b : W.FunctionField} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a - b) ≤ 1 :=
    (Valuation.map_sub v a b).trans (max_le ha hb)
  have h1 : v (Y + ι y' + ι W'.a₁ * X + ι W'.a₃) ≤ 1 :=
    hadd_le (hadd_le (hadd_le hYle (hleF y')) (hmul_le (hleF W'.a₁) hXle)) (hleF W'.a₃)
  have h2 : v (ι W'.a₁ * ι y' - (X ^ 2 + X * ι x' + ι x' ^ 2) -
      ι W'.a₂ * (X + ι x') - ι W'.a₄) ≤ 1 := by
    refine hsub_le (hsub_le (hsub_le (hmul_le (hleF W'.a₁) (hleF y')) ?_)
      (hmul_le (hleF W'.a₂) (hadd_le hXle (hleF x')))) (hleF W'.a₄)
    exact hadd_le (hadd_le (by rw [map_pow]; exact pow_le_one' hXle 2) (hmul_le hXle (hleF x')))
      (by rw [map_pow]; exact pow_le_one' (hleF x') 2)
  refine (Valuation.map_add v _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hY h1
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hX h2

private lemma isSeparable_of_degree_eq_one {W₁ W₂ : WeierstrassCurve.Affine F}
    (φ : Isogeny W₁ W₂) (hdeg1 : φ.degree = 1) :
    Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  have hfr : Module.finrank φ.fieldPullback.fieldRange W₁.FunctionField = 1 := by
    rwa [← Isogeny.degree_def]
  have hsurj : Function.Surjective
      (algebraMap φ.fieldPullback.fieldRange W₁.FunctionField) := by
    intro w
    have hspan : Submodule.span φ.fieldPullback.fieldRange
        ({(1 : W₁.FunctionField)} : Set _) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfr, finrank_span_singleton one_ne_zero])
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : w ∈ _)
    exact ⟨c, by simp [Algebra.smul_def]⟩
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hsurj w
  rw [IsSeparable, minpoly.eq_X_sub_C]
  exact Polynomial.separable_X_sub_C

variable [DecidableEq F]

/-- The affine $x$-coordinate predicted by Vélu's formula at a point $P \in W(F)$ for the quotient
by a finite subgroup $\Phi \le W(F)$. -/
def veluImageX (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) : F :=
  ∑ Q : Φ, (Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
    Affine.Point.xCoord Q.1)

/-- The affine $y$-coordinate predicted by Vélu's formula at a point $P \in W(F)$ for the quotient
by a finite subgroup $\Phi \le W(F)$. -/
def veluImageY (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) : F :=
  ∑ Q : Φ, (Affine.Point.yCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
    Affine.Point.yCoord Q.1)

theorem veluImageX_eq_sum (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) :
    veluImageX W Φ P = ∑ Q : Φ, (Affine.Point.xCoord
      (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) - Affine.Point.xCoord Q.1) := by rfl

theorem veluImageY_eq_sum (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) :
    veluImageY W Φ P = ∑ Q : Φ, (Affine.Point.yCoord
      (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) - Affine.Point.yCoord Q.1) := by rfl

@[simp]
theorem veluImageX_zero (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] : veluImageX W Φ 0 = 0 := by
  refine Finset.sum_eq_zero fun Q _ ↦ ?_
  rw [zero_add, sub_eq_zero]
  rcases (Affine.Point.equivBaseChangeSelf W).surjective Q.1 with ⟨R, hR⟩
  rw [← hR, AddEquiv.symm_apply_apply]; cases R <;> simp

@[simp]
theorem veluImageY_zero (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] : veluImageY W Φ 0 = 0 := by
  refine Finset.sum_eq_zero fun Q _ ↦ ?_
  rw [zero_add, sub_eq_zero]
  rcases (Affine.Point.equivBaseChangeSelf W).surjective Q.1 with ⟨R, hR⟩
  rw [← hR, AddEquiv.symm_apply_apply]; cases R <;> simp

private lemma veluX_sub_veluImageX_lt_one (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F} (h : W.Nonsingular x y)
    (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.veluX W Φ - algebraMap F W.FunctionField (veluImageX W Φ (.some x y h))) < 1 := by
  have hsum : Affine.veluX W Φ - algebraMap F W.FunctionField (veluImageX W Φ (.some x y h)) =
      ∑ Q : Φ, (Affine.translation W Q.1 (Affine.genericX W) -
        algebraMap F W.FunctionField
          (Affine.Point.xCoord (.some x y h + (Affine.Point.equivBaseChangeSelf W).symm Q.1))) := by
    rw [Affine.veluX_def, veluImageX]
    have hft : Fintype.ofFinite Φ = ‹Fintype Φ› := Subsingleton.elim _ _
    simp only [Finset.sum_sub_distrib, map_sub, map_sum]
    have h1 : @Finset.univ Φ (Fintype.ofFinite Φ) = @Finset.univ Φ ‹Fintype Φ› :=
      congrArg (@Finset.univ Φ) hft
    rw [h1]
    ring
  rw [hsum]
  refine valuation_finset_sum_lt_one _ Finset.univ _ fun Q _ ↦ ?_
  set Q₀ := (Affine.Point.equivBaseChangeSelf W).symm Q.1
  have hne : (Affine.Point.some x y h : W.Point) + Q₀ ≠ 0 := by
    intro h0
    have hneg : Affine.Point.some x y h = -Q₀ := eq_neg_of_add_eq_zero_left h0
    apply hnot
    rw [hneg, map_neg, AddEquiv.apply_symm_apply]
    exact Φ.neg_mem Q.2
  obtain ⟨xQ, yQ, hQ, hPQ⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  rw [hPQ, Affine.Point.xCoord_some]
  have hsmul : Affine.translation W Q.1 •
      (Affine.pointEquivDegreeOnePlace W (.some xQ yQ hQ)).1 =
      (Affine.pointEquivDegreeOnePlace W (.some x y h)).1 := by
    have hQeq : Q.1 = Affine.Point.equivBaseChangeSelf W Q₀ :=
      ((Affine.Point.equivBaseChangeSelf W).apply_symm_apply Q.1).symm
    rw [hQeq, Affine.translation_smul_pointEquivDegreeOnePlace, ← hPQ, add_sub_cancel_right]
  have hval : ((Affine.pointEquivDegreeOnePlace W (.some x y h)).1).valuation
      (Affine.translation W Q.1 (Affine.genericX W) - algebraMap F W.FunctionField xQ) < 1 := by
    rw [← (Affine.translation W Q.1).commutes xQ, ← map_sub, ← hsmul, Place.valuation_smul_apply,
      Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime]
    exact pointPlace_valuation_genericX_sub_lt_one W hQ
  simpa [Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime] using hval

private lemma veluY_sub_veluImageY_lt_one (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F} (h : W.Nonsingular x y)
    (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
      (Affine.veluY W Φ - algebraMap F W.FunctionField (veluImageY W Φ (.some x y h))) < 1 := by
  have hsum : Affine.veluY W Φ - algebraMap F W.FunctionField (veluImageY W Φ (.some x y h)) =
      ∑ Q : Φ, (Affine.translation W Q.1 (Affine.genericY W) -
        algebraMap F W.FunctionField
          (Affine.Point.yCoord (.some x y h + (Affine.Point.equivBaseChangeSelf W).symm Q.1))) := by
    rw [Affine.veluY_def, veluImageY]
    have hft : Fintype.ofFinite Φ = ‹Fintype Φ› := Subsingleton.elim _ _
    simp only [Finset.sum_sub_distrib, map_sub, map_sum]
    have h1 : @Finset.univ Φ (Fintype.ofFinite Φ) = @Finset.univ Φ ‹Fintype Φ› :=
      congrArg (@Finset.univ Φ) hft
    rw [h1]
    ring
  rw [hsum]
  refine valuation_finset_sum_lt_one _ Finset.univ _ fun Q _ ↦ ?_
  set Q₀ := (Affine.Point.equivBaseChangeSelf W).symm Q.1
  have hne : (Affine.Point.some x y h : W.Point) + Q₀ ≠ 0 := by
    intro h0
    have hneg : Affine.Point.some x y h = -Q₀ := eq_neg_of_add_eq_zero_left h0
    apply hnot
    rw [hneg, map_neg, AddEquiv.apply_symm_apply]
    exact Φ.neg_mem Q.2
  obtain ⟨xQ, yQ, hQ, hPQ⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  rw [hPQ, Affine.Point.yCoord_some]
  have hsmul : Affine.translation W Q.1 •
      (Affine.pointEquivDegreeOnePlace W (.some xQ yQ hQ)).1 =
      (Affine.pointEquivDegreeOnePlace W (.some x y h)).1 := by
    have hQeq : Q.1 = Affine.Point.equivBaseChangeSelf W Q₀ :=
      ((Affine.Point.equivBaseChangeSelf W).apply_symm_apply Q.1).symm
    rw [hQeq, Affine.translation_smul_pointEquivDegreeOnePlace, ← hPQ, add_sub_cancel_right]
  have hval : ((Affine.pointEquivDegreeOnePlace W (.some x y h)).1).valuation
      (Affine.translation W Q.1 (Affine.genericY W) - algebraMap F W.FunctionField yQ) < 1 := by
    rw [← (Affine.translation W Q.1).commutes yQ, ← map_sub, ← hsmul, Place.valuation_smul_apply,
      Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime]
    exact pointPlace_valuation_genericY_sub_lt_one W hQ
  simpa [Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime] using hval

/-- Off the kernel $\Phi$, Vélu's coordinate sums `(veluImageX, veluImageY)` define a nonsingular
point of `veluCurve W Φ`. -/
theorem nonsingular_veluImage (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F} (h : W.Nonsingular x y)
    (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.veluCurve W Φ).toAffine.Nonsingular
      (veluImageX W Φ (.some x y h)) (veluImageY W Φ (.some x y h)) := by
  have heq := Affine.equation_veluX_veluY W Φ
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  have hsub : (Affine.veluY W Φ) ^ 2 +
      algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₁ * Affine.veluX W Φ * Affine.veluY W Φ +
      algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₃ * Affine.veluY W Φ -
      ((Affine.veluX W Φ) ^ 3 +
        algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₂ * (Affine.veluX W Φ) ^ 2 +
        algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₄ * Affine.veluX W Φ +
        algebraMap F W.FunctionField (Affine.veluCurve W Φ).a₆) = 0 := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using
      sub_eq_zero.mpr heq
  have hlt := valuation_equation_diff_lt_one h (Affine.veluCurve W Φ)
    (veluX_sub_veluImageX_lt_one W Φ h hnot) (veluY_sub_veluImageY_lt_one W Φ h hnot)
  rw [hsub, zero_sub, Valuation.map_neg] at hlt
  have hzero : veluImageY W Φ (.some x y h) ^ 2 +
      (Affine.veluCurve W Φ).a₁ * veluImageX W Φ (.some x y h) * veluImageY W Φ (.some x y h) +
      (Affine.veluCurve W Φ).a₃ * veluImageY W Φ (.some x y h) -
      (veluImageX W Φ (.some x y h) ^ 3 +
        (Affine.veluCurve W Φ).a₂ * veluImageX W Φ (.some x y h) ^ 2 +
        (Affine.veluCurve W Φ).a₄ * veluImageX W Φ (.some x y h) +
        (Affine.veluCurve W Φ).a₆) = 0 := by
    by_contra hc
    rw [valuation_algebraMap_eq_one_of_ne_zero h.1 hc] at hlt
    exact lt_irrefl 1 hlt
  refine ((Affine.veluCurve W Φ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
    (Affine.veluCurve W Φ).isUnit_Δ.ne_zero).mp ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  exact sub_eq_zero.mp hzero

/-- **Affine point evaluation of the Vélu isogeny.** Over a separably closed field, the class-group
point map of `veluIsogeny W Φ` sends any affine point $P \notin \Phi$ to the affine point with
Vélu coordinates `(veluImageX W Φ P, veluImageY W Φ P)`. -/
theorem veluIsogeny_toPointHom_some [IsSepClosed F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F} (h : W.Nonsingular x y)
    (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ) :
    (Affine.veluIsogeny W Φ).toPointHom (.some x y h) =
      .some (veluImageX W Φ (.some x y h)) (veluImageY W Φ (.some x y h))
        (nonsingular_veluImage W Φ h hnot) := by
  set x' := veluImageX W Φ (.some x y h)
  set y' := veluImageY W Φ (.some x y h)
  set h' := nonsingular_veluImage W Φ h hnot
  let v := (Affine.CoordinateRing.pointPlace h.1).valuation W.FunctionField
  set u := v.comap (Affine.veluIsogeny W Φ).fieldPullback.toRingHom with hudef
  have hXlt : v (Affine.veluX W Φ - algebraMap F W.FunctionField x') < 1 :=
    veluX_sub_veluImageX_lt_one W Φ h hnot
  have hYlt : v (Affine.veluY W Φ - algebraMap F W.FunctionField y') < 1 :=
    veluY_sub_veluImageY_lt_one W Φ h hnot
  have hle : ∀ r : (Affine.veluCurve W Φ).toAffine.CoordinateRing,
      u (algebraMap (Affine.veluCurve W Φ).toAffine.CoordinateRing
        (Affine.veluCurve W Φ).toAffine.FunctionField r) ≤ 1 := by
    refine Valuation.algebraMap_coordinateRing_le_one u ?_
    rw [hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← Affine.genericX_eq_algebraMap, Affine.fieldPullback_veluIsogeny_genericX]
    have : Affine.veluX W Φ = (Affine.veluX W Φ - algebraMap F _ x') + algebraMap F _ x' := by ring
    rw [this]
    exact (Valuation.map_add v _ _).trans
      (max_le hXlt.le (valuation_algebraMap_le_one_of_pointPlace h.1 x'))
  set z := algebraMap (Affine.veluCurve W Φ).toAffine.CoordinateRing
    (Affine.veluCurve W Φ).toAffine.FunctionField
    (Affine.CoordinateRing.XClass (Affine.veluCurve W Φ).toAffine x')
  have huz : u z = v (Affine.veluX W Φ - algebraMap F W.FunctionField x') := by
    rw [hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [z, Affine.algebraMap_XClass, map_sub, Affine.fieldPullback_veluIsogeny_genericX,
      AlgHom.commutes]
  have hz0 : u z ≠ 0 := by
    rw [huz, Valuation.ne_zero_iff]
    intro h0
    have htr := Affine.transcendental_veluX W Φ
    rw [sub_eq_zero.mp h0] at htr
    exact htr (isAlgebraic_algebraMap x')
  have : u.IsNontrivial := ⟨z, hz0, (huz ▸ hXlt).ne⟩
  obtain ⟨Q, hQu, hQmem⟩ := Valuation.exists_heightOneSpectrum_isEquiv_of_le_one
    (Affine.veluCurve W Φ).toAffine.CoordinateRing u hle
  have hmemX : Affine.CoordinateRing.XClass (Affine.veluCurve W Φ).toAffine x' ∈ Q.asIdeal := by
    rw [hQmem]; exact huz ▸ hXlt
  have hmemY : Affine.CoordinateRing.YClass (Affine.veluCurve W Φ).toAffine (C y') ∈ Q.asIdeal := by
    rw [hQmem, hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [Affine.algebraMap_YClass, map_sub, Affine.fieldPullback_veluIsogeny_genericY,
      AlgHom.commutes]
    exact hYlt
  have hQeq : Q = Affine.CoordinateRing.pointPlace h'.1 :=
    Affine.CoordinateRing.eq_pointPlace_of_mem_asIdeal h'.1 hmemX hmemY
  exact (Affine.veluIsogeny W Φ).toPointHom_some_eq_some_of_isEquiv_comap_pointPlace h h'
    (hQeq ▸ hQu.symm)

private lemma variableChangeIsogeny_toPointHom_some [IsSepClosed F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (V : VariableChange F) (h : V • W₁ = W₂) {x y : F} (hP : W₁.toAffine.Nonsingular x y) :
    (Isogeny.variableChangeIsogeny V (congrArg WeierstrassCurve.toAffine h)).toPointHom
      (.some x y hP) =
      Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h)
        ((Affine.Point.equivVariableChange W₁ V).symm (.some x y hP)) := by
  subst h
  let φ := Isogeny.variableChangeIsogeny (W₁ := W₁.toAffine) (W₂ := (V • W₁).toAffine) V rfl
  have hsep : Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
    isSeparable_of_degree_eq_one φ (Isogeny.degree_variableChangeIsogeny V rfl)
  set x' := (V⁻¹.u : F) ^ 2 * x + V⁻¹.r
  set y' := (V⁻¹.u : F) ^ 3 * y + (V⁻¹.u : F) ^ 2 * V⁻¹.s * x + V⁻¹.t
  have hsymm : (Affine.Point.equivVariableChange W₁ V).symm (.some x y hP) =
      .some x' y' ((WeierstrassCurve.Affine.variableChange_nonsingular (V • W₁) V⁻¹ x y).mpr
        ((inv_smul_smul V W₁).symm ▸ hP)) :=
    Affine.Point.equivVariableChange_symm_some W₁ V hP
  rw [Equiv.cast_refl, Equiv.refl_apply, hsymm]
  set h' := (WeierstrassCurve.Affine.variableChange_nonsingular (V • W₁) V⁻¹ x y).mpr
    ((inv_smul_smul V W₁).symm ▸ hP)
  let v := (Affine.CoordinateRing.pointPlace hP.1).valuation W₁.toAffine.FunctionField
  set u := v.comap φ.fieldPullback.toRingHom with hudef
  have hfpX : φ.fieldPullback (Affine.genericX (V • W₁).toAffine) =
      algebraMap F W₁.toAffine.FunctionField (V⁻¹.u : F) ^ 2 * Affine.genericX W₁.toAffine +
        algebraMap F W₁.toAffine.FunctionField V⁻¹.r := by
    rw [Affine.genericX_def, Isogeny.fieldPullback_algebraMap,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply]
    change algebraMap W₁.toAffine.CoordinateRing W₁.toAffine.FunctionField
        ((Affine.CoordinateRing.variableChangeEquiv V (rfl : V • W₁ = V • W₁)).symm
          (AdjoinRoot.of (V • W₁).toAffine.polynomial Polynomial.X)) = _
    rw [Affine.CoordinateRing.variableChangeEquiv_symm_of_X, map_add, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      Affine.genericX_def]
    rfl
  have hfpY : φ.fieldPullback (Affine.genericY (V • W₁).toAffine) =
      algebraMap F W₁.toAffine.FunctionField (V⁻¹.u : F) ^ 3 * Affine.genericY W₁.toAffine +
        algebraMap F W₁.toAffine.FunctionField (V⁻¹.u : F) ^ 2 *
          algebraMap F W₁.toAffine.FunctionField V⁻¹.s * Affine.genericX W₁.toAffine +
        algebraMap F W₁.toAffine.FunctionField V⁻¹.t := by
    rw [Affine.genericY_def, Isogeny.fieldPullback_algebraMap,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply]
    change algebraMap W₁.toAffine.CoordinateRing W₁.toAffine.FunctionField
        ((Affine.CoordinateRing.variableChangeEquiv V (rfl : V • W₁ = V • W₁)).symm
          (AdjoinRoot.root (V • W₁).toAffine.polynomial)) = _
    rw [Affine.CoordinateRing.variableChangeEquiv_symm_root]
    simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rw [Affine.genericX_def, Affine.genericY_def]
    rfl
  have hXbase := pointPlace_valuation_genericX_sub_lt_one W₁.toAffine hP
  have hYbase := pointPlace_valuation_genericY_sub_lt_one W₁.toAffine hP
  have hleF (c : F) : v (algebraMap F W₁.toAffine.FunctionField c) ≤ 1 :=
    valuation_algebraMap_le_one_of_pointPlace hP.1 c
  have hXlt : v (φ.fieldPullback (Affine.genericX (V • W₁).toAffine) -
      algebraMap F W₁.toAffine.FunctionField x') < 1 := by
    have : φ.fieldPullback (Affine.genericX (V • W₁).toAffine) -
        algebraMap F W₁.toAffine.FunctionField x' =
        algebraMap F W₁.toAffine.FunctionField ((V⁻¹.u : F) ^ 2) *
          (Affine.genericX W₁.toAffine - algebraMap F W₁.toAffine.FunctionField x) := by
      rw [hfpX]; simp only [x', map_add, map_mul, map_pow]; ring
    rw [this, map_mul]
    exact mul_lt_one_of_le_of_lt (hleF _) hXbase
  have hYlt : v (φ.fieldPullback (Affine.genericY (V • W₁).toAffine) -
      algebraMap F W₁.toAffine.FunctionField y') < 1 := by
    have : φ.fieldPullback (Affine.genericY (V • W₁).toAffine) -
        algebraMap F W₁.toAffine.FunctionField y' =
        algebraMap F W₁.toAffine.FunctionField ((V⁻¹.u : F) ^ 3) *
          (Affine.genericY W₁.toAffine - algebraMap F W₁.toAffine.FunctionField y) +
        algebraMap F W₁.toAffine.FunctionField ((V⁻¹.u : F) ^ 2 * V⁻¹.s) *
          (Affine.genericX W₁.toAffine - algebraMap F W₁.toAffine.FunctionField x) := by
      rw [hfpY]; simp only [y', map_add, map_mul, map_pow]; ring
    rw [this]
    refine (Valuation.map_add v _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact mul_lt_one_of_le_of_lt (hleF _) hYbase
    · rw [map_mul]; exact mul_lt_one_of_le_of_lt (hleF _) hXbase
  have hle : ∀ r : (V • W₁).toAffine.CoordinateRing,
      u (algebraMap (V • W₁).toAffine.CoordinateRing (V • W₁).toAffine.FunctionField r) ≤ 1 := by
    refine Valuation.algebraMap_coordinateRing_le_one u ?_
    rw [hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← Affine.genericX_eq_algebraMap]
    have : φ.fieldPullback (Affine.genericX (V • W₁).toAffine) =
        (φ.fieldPullback (Affine.genericX (V • W₁).toAffine) - algebraMap F _ x') +
          algebraMap F _ x' := by ring
    rw [this]
    exact (Valuation.map_add v _ _).trans (max_le hXlt.le (hleF x'))
  set z := algebraMap (V • W₁).toAffine.CoordinateRing (V • W₁).toAffine.FunctionField
    (Affine.CoordinateRing.XClass (V • W₁).toAffine x')
  have huz : u z = v (φ.fieldPullback (Affine.genericX (V • W₁).toAffine) -
      algebraMap F W₁.toAffine.FunctionField x') := by
    rw [hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [z, Affine.algebraMap_XClass, map_sub, AlgHom.commutes]
  have hz0 : u z ≠ 0 := by
    rw [huz, Valuation.ne_zero_iff]
    intro h0
    have htr := Affine.transcendental_genericX W₁.toAffine
    have hlin : algebraMap F W₁.toAffine.FunctionField (V⁻¹.u : F) ^ 2 *
        Affine.genericX W₁.toAffine =
        algebraMap F W₁.toAffine.FunctionField (x' - V⁻¹.r) := by
      rw [map_sub]; linear_combination h0 - hfpX
    have hu2 : (V⁻¹.u : F) ^ 2 ≠ 0 := pow_ne_zero 2 V⁻¹.u.ne_zero
    have hne : algebraMap F W₁.toAffine.FunctionField (V⁻¹.u : F) ^ 2 ≠ 0 := by
      rw [← map_pow, Ne, ← map_zero (algebraMap F W₁.toAffine.FunctionField)]
      exact (algebraMap F _).injective.ne hu2
    have hgx : Affine.genericX W₁.toAffine =
        algebraMap F W₁.toAffine.FunctionField (((V⁻¹.u : F) ^ 2)⁻¹ * (x' - V⁻¹.r)) := by
      rw [map_mul, map_inv₀, map_pow]
      exact ((inv_mul_eq_iff_eq_mul₀ hne).mpr hlin.symm).symm
    rw [hgx] at htr
    exact htr (isAlgebraic_algebraMap _)
  have : u.IsNontrivial := ⟨z, hz0, (huz ▸ hXlt).ne⟩
  obtain ⟨Q, hQu, hQmem⟩ := Valuation.exists_heightOneSpectrum_isEquiv_of_le_one
    (V • W₁).toAffine.CoordinateRing u hle
  have hmemX : Affine.CoordinateRing.XClass (V • W₁).toAffine x' ∈ Q.asIdeal := by
    rw [hQmem]; exact huz ▸ hXlt
  have hmemY : Affine.CoordinateRing.YClass (V • W₁).toAffine (C y') ∈ Q.asIdeal := by
    rw [hQmem, hudef, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [Affine.algebraMap_YClass, map_sub, AlgHom.commutes]
    exact hYlt
  have hQeq : Q = Affine.CoordinateRing.pointPlace h'.1 :=
    Affine.CoordinateRing.eq_pointPlace_of_mem_asIdeal h'.1 hmemX hmemY
  exact φ.toPointHom_some_eq_some_of_isEquiv_comap_pointPlace hP h' (hQeq ▸ hQu.symm)

/-- Over a separably closed field, the class-group point map of a variable-change isogeny agrees
with the inverse point equivalence `equivVariableChange.symm`. -/
theorem variableChangeIsogeny_toPointHom [IsSepClosed F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (V : VariableChange F) (h : V • W₁ = W₂) (P : W₁.toAffine.Point) :
    (Isogeny.variableChangeIsogeny V (congrArg WeierstrassCurve.toAffine h)).toPointHom P =
      Equiv.cast (congrArg (fun E : WeierstrassCurve F ↦ E.toAffine.Point) h)
        ((Affine.Point.equivVariableChange W₁ V).symm P) := by
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, map_zero, Affine.Point.equivVariableChange_symm_zero]
    subst h; rfl
  | some x y hP =>
    exact variableChangeIsogeny_toPointHom_some V h hP

private lemma isEquiv_comap_toPointHom [IsSepClosed F]
    {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁ W₂) [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
    (P : W₁.Point) :
    (((Affine.pointEquivDegreeOnePlace W₁ P).1.valuation).comap
      (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).IsEquiv
      (Affine.pointEquivDegreeOnePlace W₂ (φ.toPointHom P)).1.valuation := by
  let _ : Algebra W₂.FunctionField W₁.FunctionField := φ.fieldPullback.toRingHom.toAlgebra
  have h1 := φ.isScalarTower_of_algebraMap_eq_fieldPullback fun _ ↦ rfl
  have h2 := φ.finiteDimensional_functionField fun _ ↦ rfl
  have hr : (Affine.pointEquivDegreeOnePlace W₂ (φ.toPointHom P)).1 =
      (Affine.pointEquivDegreeOnePlace W₁ P).1.restrict F W₂.FunctionField :=
    φ.coe_pointEquivDegreeOnePlace_toPointHom (fun _ ↦ rfl) P
  exact (Place.restrict_eq_iff_isEquiv_comap F W₂.FunctionField
    (Affine.pointEquivDegreeOnePlace W₁ P).1
    (Affine.pointEquivDegreeOnePlace W₂ (φ.toPointHom P)).1).mp hr.symm

/-- Over a separably closed field, `Isogeny.toPointHom` is functorial under composition of
separable isogenies. -/
theorem toPointHom_comp [IsSepClosed F]
    {W₁ W₂ W₃ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (φ : Isogeny W₁ W₂) (ψ : Isogeny W₂ W₃)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField]
    [Algebra.IsSeparable ψ.fieldPullback.fieldRange W₂.FunctionField]
    [Algebra.IsSeparable (ψ.comp φ).fieldPullback.fieldRange W₁.FunctionField]
    (P : W₁.Point) :
    (ψ.comp φ).toPointHom P = ψ.toPointHom (φ.toPointHom P) := by
  have he1 := isEquiv_comap_toPointHom φ P
  have he2 := isEquiv_comap_toPointHom ψ (φ.toPointHom P)
  have hecomp : (((Affine.pointEquivDegreeOnePlace W₁ P).1.valuation).comap
      ((ψ.comp φ).fieldPullback : W₃.FunctionField →+* W₁.FunctionField)).IsEquiv
      (Affine.pointEquivDegreeOnePlace W₃ (ψ.toPointHom (φ.toPointHom P))).1.valuation := by
    have hfp : ((ψ.comp φ).fieldPullback : W₃.FunctionField →+* W₁.FunctionField) =
        (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField).comp
          (ψ.fieldPullback : W₃.FunctionField →+* W₂.FunctionField) := by
      ext z; simp [Isogeny.comp_fieldPullback]
    have hcomp : (((Affine.pointEquivDegreeOnePlace W₁ P).1.valuation).comap
        ((ψ.comp φ).fieldPullback : W₃.FunctionField →+* W₁.FunctionField)).IsEquiv
        ((((Affine.pointEquivDegreeOnePlace W₁ P).1.valuation).comap
          (φ.fieldPullback : W₂.FunctionField →+* W₁.FunctionField)).comap
          (ψ.fieldPullback : W₃.FunctionField →+* W₂.FunctionField)) := by
      intro x y
      simp only [Valuation.comap_apply, hfp, RingHom.comp_apply]
    exact hcomp.trans ((Valuation.IsEquiv.comap
      (ψ.fieldPullback : W₃.FunctionField →+* W₂.FunctionField) he1).trans he2)
  cases P with
  | zero => rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero]
  | some x y hP =>
    cases hQ : ψ.toPointHom (φ.toPointHom (.some x y hP)) with
    | zero =>
      rw [hQ, Affine.coe_pointEquivDegreeOnePlace_some, Affine.coe_pointEquivDegreeOnePlace_zero,
        Place.valuation_ofPrime, Place.valuation_infinity] at hecomp
      exact (ψ.comp φ).toPointHom_some_eq_zero_of_isEquiv_comap_infinityPlace hP hecomp
    | some x' y' hQ' =>
      rw [hQ, Affine.coe_pointEquivDegreeOnePlace_some, Affine.coe_pointEquivDegreeOnePlace_some,
        Place.valuation_ofPrime, Place.valuation_ofPrime] at hecomp
      exact (ψ.comp φ).toPointHom_some_eq_some_of_isEquiv_comap_pointPlace hP hQ' hecomp

end PointEval

/-! ### Section 2: Analytic Vélu Quotient of $(E_z, 1/L)$ by $\langle z/\ell \rangle$ -/

section AnalyticVelu

private lemma coe_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    ((heckeDivEll ℓ z : ℍ) : ℂ) = (z : ℂ) / (ℓ : ℂ) := rfl

private lemma mem_lattice_periodPair_iff (z : ℍ) (w : ℂ) :
    w ∈ z.periodPair.lattice ↔ ∃ m n : ℤ, w = m * (z : ℂ) + n := by
  rw [PeriodPair.mem_lattice]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, eq_comm]

private lemma mem_lattice_heckeDivEll_iff (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (w : ℂ) :
    w ∈ (heckeDivEll ℓ z).periodPair.lattice ↔
      ∃ k : Fin ℓ, w - (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∈ z.periodPair.lattice := by
  have hℓpos : (0 : ℤ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [mem_lattice_periodPair_iff, coe_heckeDivEll]
  constructor
  · rintro ⟨m, n, rfl⟩
    have hrem_nn : 0 ≤ m % (ℓ : ℤ) := Int.emod_nonneg m hℓpos.ne'
    have hrem_lt : m % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos m hℓpos
    let k : Fin ℓ := ⟨(m % (ℓ : ℤ)).toNat, by omega⟩
    refine ⟨k, (mem_lattice_periodPair_iff z _).mpr ⟨m / (ℓ : ℤ), n, ?_⟩⟩
    have hk : ((k : ℕ) : ℂ) = ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg hrem_nn
    have hdiv : (m : ℂ) = ((m / (ℓ : ℤ) : ℤ) : ℂ) * (ℓ : ℂ) + ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
      have h' : (m : ℂ) = ((ℓ : ℤ) : ℂ) * ((m / (ℓ : ℤ) : ℤ) : ℂ) +
          ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast (Int.mul_ediv_add_emod m (ℓ : ℤ)).symm
      linear_combination h'
    rw [hk, hdiv]
    field_simp [hℓC]
    ring
  · rintro ⟨k, hk⟩
    obtain ⟨q, n, hqn⟩ := (mem_lattice_periodPair_iff z _).mp hk
    refine ⟨q * (ℓ : ℤ) + (k : ℕ), n, ?_⟩
    push_cast
    have hw : w = (q : ℂ) * (z : ℂ) + (n : ℂ) + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) :=
      eq_add_of_sub_eq hqn
    rw [hw]
    field_simp [hℓC]
    ring

private lemma periodPair_lattice_le_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    z.periodPair.lattice ≤ (heckeDivEll ℓ z).periodPair.lattice := fun w hw ↦
  (mem_lattice_heckeDivEll_iff ℓ z w).mpr ⟨⟨0, NeZero.pos ℓ⟩, by simpa using hw⟩

private lemma mul_div_ell_sub_mem_lattice_iff (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (k₁ k₂ : Fin ℓ) :
    (k₁ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) - (k₂ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∈ z.periodPair.lattice ↔
      k₁ = k₂ := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := (mem_lattice_periodPair_iff z _).mp h
    have hlin : (((k₁ : ℤ) - (k₂ : ℤ) - m * (ℓ : ℤ)) : ℤ) * (z : ℂ) +
        ((-n * (ℓ : ℤ)) : ℤ) = 0 := by
      push_cast
      have hmul := congrArg (· * (ℓ : ℂ)) hmn
      field_simp [hℓC] at hmul
      linear_combination hmul
    have hz1 : (k₁ : ℤ) - (k₂ : ℤ) - m * (ℓ : ℤ) = 0 :=
      (UpperHalfPlane.intCast_mul_add_intCast_eq_zero_iff.mp hlin).1
    have hk : (k₁ : ℤ) - (k₂ : ℤ) = m * (ℓ : ℤ) := by omega
    have hlt1 : (k₁ : ℤ) < ℓ := Int.ofNat_lt.mpr k₁.isLt
    have hlt2 : (k₂ : ℤ) < ℓ := Int.ofNat_lt.mpr k₂.isLt
    have h01 : (0 : ℤ) ≤ (k₁ : ℤ) := Int.natCast_nonneg _
    have h02 : (0 : ℤ) ≤ (k₂ : ℤ) := Int.natCast_nonneg _
    have hm0 : m = 0 := by nlinarith
    rw [hm0, zero_mul, sub_eq_zero] at hk
    exact Fin.ext (Int.ofNat.inj hk)
  · rintro rfl; simp

private lemma add_mul_div_ell_notMem_lattice (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) (k : Fin ℓ) :
    w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∉ z.periodPair.lattice := by
  have hz_mem : (z : ℂ) ∈ z.periodPair.lattice := by
    simpa [UpperHalfPlane.periodPair_ω₁] using z.periodPair.ω₁_mem_lattice
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  intro hmem
  apply hw
  refine (mem_lattice_heckeDivEll_iff ℓ z w).mpr ?_
  by_cases hk0 : k.1 = 0
  · exact ⟨⟨0, NeZero.pos ℓ⟩, by simpa [hk0] using hmem⟩
  · refine ⟨⟨ℓ - k.1, by omega⟩, ?_⟩
    have hk_le : (k : ℕ) ≤ ℓ := k.isLt.le
    have hsub : w - ((ℓ - k.1 : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) =
        (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) - (z : ℂ) := by
      rw [Nat.cast_sub hk_le]; field_simp [hℓC]; ring
    rw [hsub]; exact sub_mem hmem hz_mem

/-- **Analytic Vélu sum identity for $\wp$**: for $z \in \mathbb{H}$, $\ell \ge 1$, and
$w \notin \mathbb{Z}(z/\ell) + \mathbb{Z}$,
$$\wp(w; \mathbb{Z}(z/\ell) + \mathbb{Z}) =
  \sum_{k=0}^{\ell-1} \bigl(\wp(w + kz/\ell; \mathbb{Z}z + \mathbb{Z}) -
    \wp(kz/\ell; \mathbb{Z}z + \mathbb{Z})\bigr).$$ -/
theorem weierstrassP_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) :
    ℘[(heckeDivEll ℓ z).periodPair] w =
      ∑ k : Fin ℓ, (℘[z.periodPair] (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) -
        ℘[z.periodPair] ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))) := by
  classical
  set Λ := z.periodPair
  set Λ' := (heckeDivEll ℓ z).periodPair
  set α : ℂ := (z : ℂ) / (ℓ : ℂ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hz_mem : (z : ℂ) ∈ Λ.lattice := by
    simpa [Λ, UpperHalfPlane.periodPair_ω₁] using Λ.ω₁_mem_lattice
  have h1_mem : (1 : ℂ) ∈ Λ.lattice := by
    simpa [Λ, UpperHalfPlane.periodPair_ω₂] using Λ.ω₂_mem_lattice
  have h1'_mem : (1 : ℂ) ∈ Λ'.lattice := by
    simpa [Λ', UpperHalfPlane.periodPair_ω₂] using Λ'.ω₂_mem_lattice
  have hα_mem : α ∈ Λ'.lattice :=
    (mem_lattice_periodPair_iff (heckeDivEll ℓ z) α).mpr ⟨1, 0, by simp [α, coe_heckeDivEll]⟩
  let g : ℂ → ℂ := fun u ↦
    if u ∈ Λ'.lattice then 0
    else (∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))) - ℘[Λ'] u
  have hshift : ∀ u : ℂ,
      (∑ k : Fin ℓ, ℘[Λ] (u + α + (k : ℕ) * α)) = ∑ k : Fin ℓ, ℘[Λ] (u + (k : ℕ) * α) := by
    intro u
    let e : Fin ℓ ≃ Fin ℓ :=
      { toFun := fun k ↦ ⟨(k.1 + 1) % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩
        invFun := fun k ↦ ⟨(k.1 + (ℓ - 1)) % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩
        left_inv := fun k ↦ Fin.ext <| by
          change ((k.1 + 1) % ℓ + (ℓ - 1)) % ℓ = k.1
          have hk := k.2; have hℓ := NeZero.pos ℓ
          by_cases h1 : k.1 + 1 < ℓ
          · rw [Nat.mod_eq_of_lt h1]
            have : k.1 + 1 + (ℓ - 1) = k.1 + ℓ := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · have hk' : k.1 = ℓ - 1 := by omega
            rw [hk']
            have : ℓ - 1 + 1 = ℓ := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        right_inv := fun k ↦ Fin.ext <| by
          change ((k.1 + (ℓ - 1)) % ℓ + 1) % ℓ = k.1
          have hk := k.2; have hℓ := NeZero.pos ℓ
          by_cases h0 : k.1 = 0
          · rw [h0, zero_add]
            have hlt : ℓ - 1 < ℓ := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have hsum : ℓ - 1 + 1 = ℓ := by omega
            rw [hsum, Nat.mod_self]
          · have hsum1 : k.1 + (ℓ - 1) = (k.1 - 1) + ℓ := by omega
            have hlt : k.1 - 1 < ℓ := by omega
            rw [hsum1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            have hsum2 : k.1 - 1 + 1 = k.1 := by omega
            rw [hsum2, Nat.mod_eq_of_lt hk] }
    refine Fintype.sum_equiv e _ _ fun k ↦ ?_
    by_cases h1 : k.1 + 1 < ℓ
    · have he : (e k : ℕ) = k.1 + 1 := Nat.mod_eq_of_lt h1
      rw [he]; congr 1; push_cast; ring
    · have hk : k.1 + 1 = ℓ := by omega
      have he : (e k : ℕ) = 0 := by simp [e, hk]
      rw [he, Nat.cast_zero, zero_mul, add_zero]
      have harg : u + α + (k : ℕ) * α = u + (z : ℂ) := by
        have hkc : ((k : ℕ) : ℂ) + 1 = (ℓ : ℂ) := by exact_mod_cast hk
        calc u + α + (k : ℕ) * α = u + (((k : ℕ) : ℂ) + 1) * α := by ring
          _ = u + (ℓ : ℂ) * ((z : ℂ) / (ℓ : ℂ)) := by rw [hkc]
          _ = u + (z : ℂ) := by rw [mul_div_cancel₀ _ hℓC]
      rw [harg]
      exact Λ.weierstrassP_add_coe u ⟨(z : ℂ), hz_mem⟩
  have hper_α : ∀ u : ℂ, g (u + α) = g u := by
    intro u
    simp only [g, Λ'.lattice.add_mem_iff_left hα_mem]
    split_ifs with hu
    · rfl
    · simp only [Finset.sum_sub_distrib]
      rw [hshift u, Λ'.weierstrassP_add_coe u ⟨α, hα_mem⟩]
  have hper_one : ∀ u : ℂ, g (u + 1) = g u := by
    intro u
    simp only [g, Λ'.lattice.add_mem_iff_left h1'_mem]
    split_ifs with hu
    · rfl
    · rw [Λ'.weierstrassP_add_coe u ⟨1, h1'_mem⟩]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have : u + 1 + (k : ℕ) * α = (u + (k : ℕ) * α) + 1 := by ring
      rw [this, Λ.weierstrassP_add_coe _ ⟨1, h1_mem⟩]
  have hper : ∀ u v, v ∈ Λ'.lattice → g (u + v) = g u := by
    intro u v hv
    obtain ⟨m, n, rfl⟩ := (mem_lattice_periodPair_iff (heckeDivEll ℓ z) v).mp hv
    rw [coe_heckeDivEll]
    have hstep_α : ∀ (a : ℤ) (x : ℂ), g (x + (a : ℂ) * α) = g x := by
      intro a
      induction a using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have : x + (((k : ℤ) + 1 : ℤ) : ℂ) * α = (x + ((k : ℤ) : ℂ) * α) + α := by push_cast; ring
        rw [this, hper_α, ih]
      | pred k ih =>
        intro x
        have : x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * α + α = x + ((-(k : ℤ) : ℤ) : ℂ) * α := by
          push_cast; ring
        rw [← hper_α, this, ih]
    have hstep_1 : ∀ (b : ℤ) (x : ℂ), g (x + (b : ℂ)) = g x := by
      intro b
      induction b using Int.induction_on with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have : x + (((k : ℤ) + 1 : ℤ) : ℂ) = (x + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
        rw [this, hper_one, ih]
      | pred k ih =>
        intro x
        have : x + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = x + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
        rw [← hper_one, this, ih]
    have : u + ((m : ℂ) * α + (n : ℂ)) = (u + (m : ℂ) * α) + (n : ℂ) := by ring
    rw [this, hstep_1, hstep_α]
  have hdiff0 : DifferentiableAt ℂ g 0 := by
    let s0 : Finset (Fin ℓ) := Finset.univ.erase ⟨0, NeZero.pos ℓ⟩
    let hloc : ℂ → ℂ := fun u ↦
      (Λ.weierstrassPExcept 0 u - Λ'.weierstrassPExcept 0 u) +
        ∑ k ∈ s0, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))
    have hloc_an : AnalyticAt ℂ hloc 0 := by
      refine AnalyticAt.add (AnalyticAt.sub (Λ.analyticAt_weierstrassPExcept 0)
        (Λ'.analyticAt_weierstrassPExcept 0)) ?_
      refine Finset.analyticAt_fun_sum s0 fun k hk ↦ ?_
      have hk0 : k ≠ ⟨0, NeZero.pos ℓ⟩ := (Finset.mem_erase.mp hk).1
      have hnot : (0 : ℂ) + (k : ℕ) * α ∉ Λ.lattice := by
        rw [zero_add]
        intro hmem
        have := (mul_div_ell_sub_mem_lattice_iff ℓ z k ⟨0, NeZero.pos ℓ⟩).mp (by simpa using hmem)
        exact hk0 this
      have hadd : AnalyticAt ℂ (fun u : ℂ ↦ u + (k : ℕ) * α) 0 :=
        analyticAt_id.fun_add analyticAt_const
      exact ((Λ.analyticOnNhd_weierstrassP _ hnot).comp_of_eq hadd rfl).sub analyticAt_const
    refine hloc_an.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Λ'.compl_lattice_sdiff_singleton_mem_nhds 0] with u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [g, hloc, zero_mem]
    · have huL' : u ∉ Λ'.lattice := fun h ↦ hu ⟨h, hu0⟩
      simp only [g, huL', ↓reduceIte, hloc]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, NeZero.pos ℓ⟩ : Fin ℓ))]
      have h0 : ℘[Λ] (u + ((⟨0, NeZero.pos ℓ⟩ : Fin ℓ) : ℕ) * α) -
          ℘[Λ] (((⟨0, NeZero.pos ℓ⟩ : Fin ℓ) : ℕ) * α) - ℘[Λ'] u =
          Λ.weierstrassPExcept 0 u - Λ'.weierstrassPExcept 0 u := by
        rw [Λ.weierstrassPExcept_def ⟨0, zero_mem _⟩, Λ'.weierstrassPExcept_def ⟨0, zero_mem _⟩]
        simp [Λ.weierstrassP_zero]
      linear_combination h0
  have hdiff : Differentiable ℂ g := by
    intro u₀
    by_cases hu₀ : u₀ ∈ Λ'.lattice
    · have hcongr : g = fun u ↦ g (u - u₀) := funext fun u ↦ by
        have := hper (u - u₀) u₀ hu₀
        simpa only [sub_add_cancel] using this
      rw [hcongr]
      have hdiff0' : DifferentiableAt ℂ g (u₀ - u₀) := by simpa only [sub_self] using hdiff0
      have hsub : DifferentiableAt ℂ (fun u : ℂ ↦ u - u₀) u₀ :=
        (differentiableAt_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) u₀).sub_const u₀
      exact DifferentiableAt.comp (g := g) (f := fun u : ℂ ↦ u - u₀) u₀ hdiff0' hsub
    · have hloc_an : AnalyticAt ℂ (fun u ↦
          (∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))) - ℘[Λ'] u) u₀ := by
        refine AnalyticAt.sub (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ ?_)
          (Λ'.analyticOnNhd_weierstrassP u₀ hu₀)
        have hnot : u₀ + (k : ℕ) * α ∉ Λ.lattice := add_mul_div_ell_notMem_lattice ℓ z hu₀ k
        have hadd : AnalyticAt ℂ (fun u : ℂ ↦ u + (k : ℕ) * α) u₀ :=
          analyticAt_id.fun_add analyticAt_const
        exact ((Λ.analyticOnNhd_weierstrassP _ hnot).comp_of_eq hadd rfl).sub analyticAt_const
      refine hloc_an.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [Λ'.isClosed_lattice.isOpen_compl.mem_nhds hu₀] with u hu
      simp [g, show u ∉ Λ'.lattice from hu]
  have hg0 := hdiff.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic Λ'.lattice g hdiff.continuous hper).isBounded w 0
  simp only [g, hw, zero_mem, ↓reduceIte] at hg0
  exact (sub_eq_zero.mp hg0).symm

/-- **Analytic Vélu sum identity for $\wp' / 2$**: differentiating `weierstrassP_heckeDivEll` and
using oddness of $\wp'$ gives the exact Vélu $y$-coordinate sum. -/
theorem derivWeierstrassP_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) :
    ℘'[(heckeDivEll ℓ z).periodPair] w / 2 =
      ∑ k : Fin ℓ, (℘'[z.periodPair] (w + (k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) / 2 -
        ℘'[z.periodPair] ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) / 2) := by
  set Λ := z.periodPair
  set Λ' := (heckeDivEll ℓ z).periodPair
  set α : ℂ := (z : ℂ) / (ℓ : ℂ)
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hz_mem : (z : ℂ) ∈ Λ.lattice := by
    simpa [Λ, UpperHalfPlane.periodPair_ω₁] using Λ.ω₁_mem_lattice
  have hderiv : ℘'[Λ'] w = ∑ k : Fin ℓ, ℘'[Λ] (w + (k : ℕ) * α) := by
    have hd1 : HasDerivAt ℘[Λ'] (℘'[Λ'] w) w := Λ'.hasDerivAt_weierstrassP hw
    have hd2 : HasDerivAt
        (fun u ↦ ∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α)))
        (∑ k : Fin ℓ, ℘'[Λ] (w + (k : ℕ) * α)) w := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin ℓ)),
          HasDerivAt (fun u ↦ ℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α))
            (℘'[Λ] (w + (k : ℕ) * α)) w := fun k _ ↦ by
        have hnot : w + (k : ℕ) * α ∉ Λ.lattice := add_mul_div_ell_notMem_lattice ℓ z hw k
        have hc := (Λ.hasDerivAt_weierstrassP hnot).comp w
          ((hasDerivAt_id w).add_const ((k : ℕ) * α))
        simpa using hc.sub_const (℘[Λ] ((k : ℕ) * α))
      simpa using HasDerivAt.fun_sum hterm
    have hev : ℘[Λ'] =ᶠ[𝓝 w]
        fun u ↦ ∑ k : Fin ℓ, (℘[Λ] (u + (k : ℕ) * α) - ℘[Λ] ((k : ℕ) * α)) := by
      filter_upwards [Λ'.isClosed_lattice.isOpen_compl.mem_nhds hw] with u hu
      exact weierstrassP_heckeDivEll ℓ z hu
    exact hd1.unique (hd2.congr_of_eventuallyEq hev)
  have hconst : ∑ k : Fin ℓ, ℘'[Λ] ((k : ℕ) * α) = 0 := by
    have hk0 : ∀ k : Fin ℓ, k ≠ 0 → k.1 ≠ 0 := fun k h0 ↦ by simpa using Fin.val_ne_of_ne h0
    let invFun : Fin ℓ → Fin ℓ := fun k ↦
      if h0 : k = 0 then 0 else ⟨ℓ - k.1, by have := k.2; have := hk0 k h0; omega⟩
    have hinv_zero : invFun 0 = 0 := by simp [invFun]
    have hinv_ne (k : Fin ℓ) (h0 : k ≠ 0) :
        invFun k = ⟨ℓ - k.1, by have := k.2; have := hk0 k h0; omega⟩ := by simp [invFun, h0]
    have hinv_invol : ∀ k : Fin ℓ, invFun (invFun k) = k := fun k ↦ by
      by_cases h0 : k = 0
      · subst h0; rw [hinv_zero, hinv_zero]
      · rw [hinv_ne k h0]
        have h1 : (⟨ℓ - k.1, by have := k.2; have := hk0 k h0; omega⟩ : Fin ℓ) ≠ 0 := by
          intro heq
          have hv := congrArg Fin.val heq
          have := k.2; simp only [Fin.val_zero] at hv; omega
        rw [hinv_ne _ h1]
        ext; dsimp only; have := k.2; have := hk0 k h0; omega
    let inv : Fin ℓ ≃ Fin ℓ :=
      { toFun := invFun, invFun := invFun, left_inv := hinv_invol, right_inv := hinv_invol }
    have hneg : ∑ k : Fin ℓ, ℘'[Λ] ((k : ℕ) * α) = -∑ k : Fin ℓ, ℘'[Λ] ((k : ℕ) * α) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv inv _ _ fun k ↦ ?_
      by_cases h0 : k = 0
      · subst h0
        have hinv0 : inv 0 = 0 := hinv_zero
        rw [hinv0, Fin.val_zero, Nat.cast_zero, zero_mul, Λ.derivWeierstrassP_zero, neg_zero]
      · have hinv : (inv k : ℕ) = ℓ - k.1 := congrArg Fin.val (hinv_ne k h0)
        rw [hinv]
        have hk_le : (k : ℕ) ≤ ℓ := k.isLt.le
        have harg : ((ℓ - k.1 : ℕ) : ℂ) * α = -((k : ℕ) * α) + (z : ℂ) := by
          rw [Nat.cast_sub hk_le]; dsimp only [α]; field_simp [hℓC]; ring
        rw [harg, Λ.derivWeierstrassP_add_coe _ ⟨(z : ℂ), hz_mem⟩, Λ.derivWeierstrassP_neg, neg_neg]
    linear_combination hneg / 2
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hconst, zero_div, sub_zero, hderiv]

/-- The cyclic $\ell$-torsion subgroup $\langle z/\ell \rangle \le E_z(\mathbb{C})$ viewed on the
self-base-changed Weierstrass curve `(z.periodPair.weierstrassCurve ⁄ ℂ)`. -/
def heckeKernelSubgroup (ℓ : ℕ) (z : ℍ) :
    AddSubgroup (z.periodPair.weierstrassCurve.toAffine⁄ℂ).toAffine.Point :=
  AddSubgroup.zmultiples
    (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
      (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ))))

theorem heckeKernelSubgroup_eq (ℓ : ℕ) (z : ℍ) :
    heckeKernelSubgroup ℓ z = AddSubgroup.zmultiples
      (Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))) := by rfl

/-- Explicit bijection `Fin ℓ ≃ heckeKernelSubgroup ℓ z` sending $k$ to $k \cdot (z/\ell)$. -/
def heckeKernelEquiv (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    Fin ℓ ≃ heckeKernelSubgroup ℓ z := by
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  set Λ := z.periodPair
  set P₀ := Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
    (Λ.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))
  have hmem (k : ℕ) : Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
      (Λ.weierstrassPoint (k * ((z : ℂ) / (ℓ : ℂ)))) ∈ heckeKernelSubgroup ℓ z := by
    have hns : Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ))) =
        k • Λ.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)) := by
      have h := map_nsmul Λ.weierstrassPointHom k ((z : ℂ) / (ℓ : ℂ))
      simpa [nsmul_eq_mul] using h
    rw [hns, map_nsmul, ← natCast_zsmul]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ), rfl⟩
  refine Equiv.ofBijective (fun k : Fin ℓ ↦ ⟨Affine.Point.equivBaseChangeSelf
      Λ.weierstrassCurve.toAffine (Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))),
      hmem k.1⟩) ⟨?_, ?_⟩
  · intro k₁ k₂ h
    have hpt : Λ.weierstrassPoint ((k₁ : ℕ) * ((z : ℂ) / (ℓ : ℂ))) =
        Λ.weierstrassPoint ((k₂ : ℕ) * ((z : ℂ) / (ℓ : ℂ))) :=
      (Affine.Point.equivBaseChangeSelf _).injective (congrArg Subtype.val h)
    have hsub : Λ.weierstrassPointHom
        ((k₁ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) - (k₂ : ℕ) * ((z : ℂ) / (ℓ : ℂ))) = 0 := by
      rw [map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply]
      exact sub_eq_zero.mpr hpt
    have hlat : (k₁ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) - (k₂ : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∈ Λ.lattice := by
      rw [← Submodule.mem_toAddSubgroup, ← Λ.ker_weierstrassPointHom, AddMonoidHom.mem_ker]
      exact hsub
    exact (mul_div_ell_sub_mem_lattice_iff ℓ z k₁ k₂).mp hlat
  · rintro ⟨Q, hQ⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    have hℓpos : (0 : ℤ) < ℓ := Nat.cast_pos.mpr (NeZero.pos ℓ)
    have hrem_nn : 0 ≤ m % (ℓ : ℤ) := Int.emod_nonneg m hℓpos.ne'
    have hrem_lt : m % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos m hℓpos
    let k : Fin ℓ := ⟨(m % (ℓ : ℤ)).toNat, by omega⟩
    refine ⟨k, Subtype.ext ?_⟩
    have hm : m • P₀ = Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
        (Λ.weierstrassPoint (m * ((z : ℂ) / (ℓ : ℂ)))) := by
      rw [← map_zsmul]
      congr 1
      have h := map_zsmul Λ.weierstrassPointHom m ((z : ℂ) / (ℓ : ℂ))
      simpa [zsmul_eq_mul] using h.symm
    change Affine.Point.equivBaseChangeSelf Λ.weierstrassCurve.toAffine
      (Λ.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))) = m • P₀
    rw [hm]
    congr 1
    have hdiv : ((k : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) - (m : ℂ) * ((z : ℂ) / (ℓ : ℂ)) ∈
        Λ.lattice := by
      have hk : ((k : ℕ) : ℂ) = ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hrem_nn
      have hmod : (m : ℂ) = ((m / (ℓ : ℤ) : ℤ) : ℂ) * (ℓ : ℂ) + ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
        have h' : (m : ℂ) = ((ℓ : ℤ) : ℂ) * ((m / (ℓ : ℤ) : ℤ) : ℂ) +
            ((m % (ℓ : ℤ) : ℤ) : ℂ) := by
          exact_mod_cast (Int.mul_ediv_add_emod m (ℓ : ℤ)).symm
        linear_combination h'
      refine (mem_lattice_periodPair_iff z _).mpr ⟨-(m / (ℓ : ℤ)), 0, ?_⟩
      rw [hk, hmod]; push_cast; field_simp [hℓC]; ring
    have hsub0 : Λ.weierstrassPointHom
        (((k : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) - (m : ℂ) * ((z : ℂ) / (ℓ : ℂ))) = 0 := by
      rw [← AddMonoidHom.mem_ker, Λ.ker_weierstrassPointHom, Submodule.mem_toAddSubgroup]
      exact hdiv
    rw [map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply] at hsub0
    exact sub_eq_zero.mp hsub0

theorem heckeKernelEquiv_apply (ℓ : ℕ) [NeZero ℓ] (z : ℍ) (k : Fin ℓ) :
    (heckeKernelEquiv ℓ z k).1 =
      Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine
        (z.periodPair.weierstrassPoint ((k : ℕ) * ((z : ℂ) / (ℓ : ℂ)))) := by
  unfold heckeKernelEquiv
  rfl

instance instFintypeHeckeKernelSubgroup (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    Fintype (heckeKernelSubgroup ℓ z) :=
  Fintype.ofEquiv (Fin ℓ) (heckeKernelEquiv ℓ z)

private lemma veluImageX_heckeKernel (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) :
    veluImageX z.periodPair.weierstrassCurve.toAffine (heckeKernelSubgroup ℓ z)
      (z.periodPair.weierstrassPoint w) = ℘[(heckeDivEll ℓ z).periodPair] w := by
  rw [veluImageX, weierstrassP_heckeDivEll ℓ z hw]
  refine (Fintype.sum_equiv (heckeKernelEquiv ℓ z) _ _ fun k ↦ ?_).symm
  rw [heckeKernelEquiv_apply, AddEquiv.symm_apply_apply, ← z.periodPair.weierstrassPoint_add]
  have h1 := add_mul_div_ell_notMem_lattice ℓ z hw k
  rw [z.periodPair.weierstrassPoint_of_notMem h1, Affine.Point.xCoord_some,
    Affine.Point.xCoord_equivBaseChangeSelf]
  congr 1
  by_cases hk0 : k.1 = 0
  · simp [hk0, z.periodPair.weierstrassP_zero]
  · have h2 : (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∉ z.periodPair.lattice := by
      intro hmem
      have := (mul_div_ell_sub_mem_lattice_iff ℓ z k ⟨0, NeZero.pos ℓ⟩).mp (by simpa using hmem)
      exact hk0 (congrArg Fin.val this)
    rw [z.periodPair.weierstrassPoint_of_notMem h2, Affine.Point.xCoord_some]

private lemma veluImageY_heckeKernel (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {w : ℂ}
    (hw : w ∉ (heckeDivEll ℓ z).periodPair.lattice) :
    veluImageY z.periodPair.weierstrassCurve.toAffine (heckeKernelSubgroup ℓ z)
      (z.periodPair.weierstrassPoint w) = ℘'[(heckeDivEll ℓ z).periodPair] w / 2 := by
  rw [veluImageY, derivWeierstrassP_heckeDivEll ℓ z hw]
  refine (Fintype.sum_equiv (heckeKernelEquiv ℓ z) _ _ fun k ↦ ?_).symm
  rw [heckeKernelEquiv_apply, AddEquiv.symm_apply_apply, ← z.periodPair.weierstrassPoint_add]
  have h1 := add_mul_div_ell_notMem_lattice ℓ z hw k
  rw [z.periodPair.weierstrassPoint_of_notMem h1, Affine.Point.yCoord_some,
    Affine.Point.yCoord_equivBaseChangeSelf]
  congr 1
  by_cases hk0 : k.1 = 0
  · simp [hk0, z.periodPair.derivWeierstrassP_zero]
  · have h2 : (k : ℕ) * ((z : ℂ) / (ℓ : ℂ)) ∉ z.periodPair.lattice := by
      intro hmem
      have := (mul_div_ell_sub_mem_lattice_iff ℓ z k ⟨0, NeZero.pos ℓ⟩).mp (by simpa using hmem)
      exact hk0 (congrArg Fin.val this)
    rw [z.periodPair.weierstrassPoint_of_notMem h2, Affine.Point.yCoord_some]

private lemma real_notMem_lattice_heckeDivEll (ℓ : ℕ) [NeZero ℓ] (z : ℍ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) ∉ (heckeDivEll ℓ z).periodPair.lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := (mem_lattice_periodPair_iff (heckeDivEll ℓ z) (r : ℂ)).mp hmem
  have him := congrArg Complex.im hmn
  simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, add_zero] at him
  have hm0 : m = 0 := by
    rcases mul_eq_zero.mp him.symm with hm | hz
    · exact Int.cast_eq_zero.mp hm
    · exact absurd hz (heckeDivEll ℓ z).im_pos.ne'
  rw [hm0, Int.cast_zero, zero_mul, zero_add] at hmn
  have hrn : r = (n : ℝ) := by exact_mod_cast hmn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (hrn ▸ hr0)
  have hn1 : n < (1 : ℤ) := by exact_mod_cast (hrn ▸ hr1)
  omega

/-- **The Vélu quotient of $E_z$ by $\langle z/\ell \rangle$ is $E_{z/\ell}$.** -/
theorem veluCurve_periodPair_eq (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    Affine.veluCurve z.periodPair.weierstrassCurve.toAffine (heckeKernelSubgroup ℓ z) =
      (heckeDivEll ℓ z).periodPair.weierstrassCurve := by
  set Λ := z.periodPair
  set Λ' := (heckeDivEll ℓ z).periodPair
  set W := Λ.weierstrassCurve.toAffine
  set W' := Λ'.weierstrassCurve
  set Φ := heckeKernelSubgroup ℓ z
  symm
  refine Affine.eq_veluCurve_of_equation W Φ ?_
  rw [WeierstrassCurve.Affine.equation_iff]
  set X := Affine.veluX W Φ
  set Y := Affine.veluY W Φ
  set f : W.FunctionField :=
    Y ^ 2 + algebraMap ℂ _ W'.a₁ * X * Y + algebraMap ℂ _ W'.a₃ * Y -
      (X ^ 3 + algebraMap ℂ _ W'.a₂ * X ^ 2 + algebraMap ℂ _ W'.a₄ * X + algebraMap ℂ _ W'.a₆)
  suffices hf : f = 0 by
    simpa [f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using
      sub_eq_zero.mp hf
  by_contra hf0
  have hfin := Place.finite_setOf_ord_pos W.isFunctionField f
  let pts : ℕ → Place ℂ W.FunctionField := fun n ↦
    (Affine.pointEquivDegreeOnePlace W (Λ.weierstrassPoint (((1 / (n + 2 : ℝ) : ℝ) : ℂ)))).1
  have hinj : Function.Injective pts := fun n m hnm ↦ by
    have hpt := (Affine.pointEquivDegreeOnePlace W).injective (Subtype.ext hnm)
    have hsub0 : Λ.weierstrassPointHom
        (((1 / (n + 2 : ℝ) : ℝ) : ℂ) - ((1 / (m + 2 : ℝ) : ℝ) : ℂ)) = 0 := by
      rw [map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply]
      exact sub_eq_zero.mpr hpt
    have hmem : ((1 / (n + 2 : ℝ) - 1 / (m + 2 : ℝ) : ℝ) : ℂ) ∈ Λ.lattice := by
      rw [Complex.ofReal_sub, ← Submodule.mem_toAddSubgroup, ← Λ.ker_weierstrassPointHom,
        AddMonoidHom.mem_ker]
      exact hsub0
    obtain ⟨a, b, hab⟩ := (mem_lattice_periodPair_iff z _).mp hmem
    have him := congrArg Complex.im hab
    simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero] at him
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp him.symm with ha | hz
      · exact Int.cast_eq_zero.mp ha
      · exact absurd hz z.im_pos.ne'
    rw [ha0, Int.cast_zero, zero_mul, zero_add] at hab
    have hrb : 1 / (n + 2 : ℝ) - 1 / (m + 2 : ℝ) = (b : ℝ) := by exact_mod_cast hab
    have hn1 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have hm1 : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
    have hn2 : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hm2 : 1 / (m + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hb0 : b = 0 := by
      have hgt : (-1 : ℝ) < (b : ℝ) := by linarith
      have hlt : (b : ℝ) < 1 := by linarith
      have hgt' : (-1 : ℤ) < b := by exact_mod_cast hgt
      have hlt' : b < (1 : ℤ) := by exact_mod_cast hlt
      omega
    rw [hb0, Int.cast_zero, sub_eq_zero, one_div, one_div, inv_inj] at hrb
    exact_mod_cast (by linarith : (n : ℝ) = (m : ℝ))
  have hmem : Set.range pts ⊆ {P : Place ℂ W.FunctionField | 0 < P.ord f} := by
    rintro _ ⟨n, rfl⟩
    have hr0 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have hr1 : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hnot' : ((1 / (n + 2 : ℝ) : ℝ) : ℂ) ∉ Λ'.lattice :=
      real_notMem_lattice_heckeDivEll ℓ z hr0 hr1
    have hnotL : ((1 / (n + 2 : ℝ) : ℝ) : ℂ) ∉ Λ.lattice :=
      fun h ↦ hnot' (periodPair_lattice_le_heckeDivEll ℓ z h)
    have hnotΦ : Affine.Point.equivBaseChangeSelf W
        (Λ.weierstrassPoint (((1 / (n + 2 : ℝ) : ℝ) : ℂ))) ∉ Φ := by
      intro hmem
      obtain ⟨k, hk⟩ := (heckeKernelEquiv ℓ z).surjective ⟨_, hmem⟩
      have hpt := (Affine.Point.equivBaseChangeSelf W).injective (congrArg Subtype.val hk)
      have hsub : ((k : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) - ((1 / (n + 2 : ℝ) : ℝ) : ℂ) ∈
          Λ.lattice := by
        rw [← Submodule.mem_toAddSubgroup, ← Λ.ker_weierstrassPointHom, AddMonoidHom.mem_ker,
          map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply]
        exact sub_eq_zero.mpr hpt
      exact hnot' ((mem_lattice_heckeDivEll_iff ℓ z _).mpr
        ⟨k, neg_mem_iff.mp (by simpa using hsub)⟩)
    set w : ℂ := ((1 / (n + 2 : ℝ) : ℝ) : ℂ)
    have hPw := Λ.weierstrassPoint_of_notMem hnotL
    have hns : W.Nonsingular (℘[Λ] w) (℘'[Λ] w / 2) := Λ.nonsingular_weierstrassP hnotL
    have hnotΦ' : Affine.Point.equivBaseChangeSelf W (.some (℘[Λ] w) (℘'[Λ] w / 2) hns) ∉ Φ := by
      rwa [← hPw]
    have hXlt := veluX_sub_veluImageX_lt_one W Φ hns hnotΦ'
    have hYlt := veluY_sub_veluImageY_lt_one W Φ hns hnotΦ'
    rw [← hPw] at hXlt hYlt
    have hx := veluImageX_heckeKernel ℓ z hnot'
    have hy := veluImageY_heckeKernel ℓ z hnot'
    rw [hx] at hXlt
    rw [hy] at hYlt
    have hdiff := valuation_equation_diff_lt_one hns W' hXlt hYlt
    have heqw := (WeierstrassCurve.Affine.equation_iff ..).mp (Λ'.equation_weierstrassP hnot')
    have hzero : (℘'[Λ'] w / 2) ^ 2 + W'.a₁ * ℘[Λ'] w * (℘'[Λ'] w / 2) +
        W'.a₃ * (℘'[Λ'] w / 2) -
        (℘[Λ'] w ^ 3 + W'.a₂ * ℘[Λ'] w ^ 2 + W'.a₄ * ℘[Λ'] w + W'.a₆) = 0 :=
      sub_eq_zero.mpr heqw
    rw [hzero, map_zero, sub_zero] at hdiff
    refine (Place.valuation_lt_one_iff_ord_pos (pts n) hf0).mp ?_
    have hpts : (pts n).valuation =
        (Affine.CoordinateRing.pointPlace hns.1).valuation W.FunctionField := by
      dsimp only [pts]
      rw [hPw, Affine.coe_pointEquivDegreeOnePlace_some, Place.valuation_ofPrime]
    rw [hpts]
    exact hdiff
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hmem)

/-- **The Tate normal form coefficients of any isomorphic Vélu quotient.** If $V \cdot E_z = W_1$
carries $1/L$ to $P_1$ and $\langle z/\ell \rangle$ to $\Phi_1$, then the Vélu quotient
$(W_1 / \Phi_1, \phi_{\Phi_1}(P_1))$ has the same Tate normal form coefficients as
$(E_{z/\ell}, 1/L)$. -/
theorem tateNormalFormCoeffs_veluQuotient {L ℓ : ℕ} (hL : 4 ≤ L) [NeZero ℓ] (z : ℍ)
    {W₁ : WeierstrassCurve ℂ} [W₁.IsElliptic] (V : VariableChange ℂ)
    (hV : V • z.periodPair.weierstrassCurve = W₁)
    (P₁ : W₁.toAffine.Point)
    (hP₁ : P₁ = Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hV)
      ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve V).symm
        (z.periodPair.weierstrassPoint (1 / (L : ℂ)))))
    (Φ₁ : AddSubgroup (W₁.toAffine⁄ℂ).toAffine.Point) [Finite Φ₁]
    (hΦ₁ : ∀ Q : z.periodPair.weierstrassCurve.toAffine.Point,
      Affine.Point.equivBaseChangeSelf W₁.toAffine
        (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hV)
          ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve V).symm Q)) ∈ Φ₁ ↔
        Affine.Point.equivBaseChangeSelf z.periodPair.weierstrassCurve.toAffine Q ∈
          heckeKernelSubgroup ℓ z) :
    (⟨Affine.veluCurve W₁.toAffine Φ₁,
      (Affine.veluIsogeny W₁.toAffine Φ₁).toPointHom P₁⟩ :
        PointedWeierstrassCurve ℂ).tateNormalFormCoeffs =
      ((heckeDivEll ℓ z).pointedWeierstrassCurve L).tateNormalFormCoeffs := by
  set Λ := z.periodPair
  set Λ' := (heckeDivEll ℓ z).periodPair
  set W := Λ.weierstrassCurve
  set W' := Λ'.weierstrassCurve
  set Φ := heckeKernelSubgroup ℓ z
  set φ₁ := Affine.veluIsogeny W.toAffine Φ
  set ιV := Isogeny.variableChangeIsogeny V (congrArg WeierstrassCurve.toAffine hV)
  set φ₂ := (Affine.veluIsogeny W₁.toAffine Φ₁).comp ιV
  have hsepV : Algebra.IsSeparable ιV.fieldPullback.fieldRange W.toAffine.FunctionField :=
    isSeparable_of_degree_eq_one ιV (Isogeny.degree_variableChangeIsogeny V _)
  have hsep2 : Algebra.IsSeparable φ₂.fieldPullback.fieldRange W.toAffine.FunctionField :=
    Isogeny.isSeparable_comp (Affine.veluIsogeny W₁.toAffine Φ₁) ιV
  have hker2 : φ₂.ker = Φ := by
    ext Q
    set Q₀ := (Affine.Point.equivBaseChangeSelf W.toAffine).symm Q
    have hQeq : Q = Affine.Point.equivBaseChangeSelf W.toAffine Q₀ :=
      ((Affine.Point.equivBaseChangeSelf W.toAffine).apply_symm_apply Q).symm
    rw [hQeq, Isogeny.mem_ker_iff_toPointHom_eq_zero, toPointHom_comp,
      variableChangeIsogeny_toPointHom V hV Q₀, ← Isogeny.mem_ker_iff_toPointHom_eq_zero,
      Affine.ker_veluIsogeny, hΦ₁ Q₀]
  have hker_eq : φ₁.ker = φ₂.ker := by rw [Affine.ker_veluIsogeny, hker2]
  have hcard1 : Nat.card φ₁.ker = φ₁.degree := φ₁.card_ker_eq_degree
  have hcard2 : Nat.card φ₂.ker = φ₂.degree := φ₂.card_ker_eq_degree
  obtain ⟨D, ⟨hD, hDcomp⟩, -⟩ :=
    Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq hcard1 hcard2 hker_eq
  have hDcurve : D • (Affine.veluCurve W.toAffine Φ) = Affine.veluCurve W₁.toAffine Φ₁ := hD
  have hDsep : Algebra.IsSeparable
      (Isogeny.variableChangeIsogeny D hD).fieldPullback.fieldRange
      (Affine.veluCurve W.toAffine Φ).toAffine.FunctionField :=
    isSeparable_of_degree_eq_one _ (Isogeny.degree_variableChangeIsogeny D hD)
  set wL : ℂ := 1 / (L : ℂ)
  have hpt_eq : (Affine.veluIsogeny W₁.toAffine Φ₁).toPointHom P₁ =
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hDcurve)
        ((Affine.Point.equivVariableChange (Affine.veluCurve W.toAffine Φ) D).symm
          (φ₁.toPointHom (Λ.weierstrassPoint wL))) := by
    have hev := congrArg (fun ψ ↦ ψ.toPointHom (Λ.weierstrassPoint wL)) hDcomp
    change ((Isogeny.variableChangeIsogeny D hD).comp φ₁).toPointHom (Λ.weierstrassPoint wL) =
      φ₂.toPointHom (Λ.weierstrassPoint wL) at hev
    rw [toPointHom_comp, variableChangeIsogeny_toPointHom D hDcurve, toPointHom_comp,
      variableChangeIsogeny_toPointHom V hV, ← hP₁] at hev
    exact hev.symm
  have hpt1 : φ₁.toPointHom (Λ.weierstrassPoint wL) =
      Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
        (veluCurve_periodPair_eq ℓ z).symm) (Λ'.weierstrassPoint wL) := by
    have hr0 : (0 : ℝ) < 1 / (L : ℝ) := by positivity
    have hr1 : 1 / (L : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < L)
    have hnot' : wL ∉ Λ'.lattice := by
      simpa [wL] using real_notMem_lattice_heckeDivEll ℓ z hr0 hr1
    have hnotL : wL ∉ Λ.lattice := fun h ↦ hnot' (periodPair_lattice_le_heckeDivEll ℓ z h)
    have hnotΦ : Affine.Point.equivBaseChangeSelf W.toAffine (Λ.weierstrassPoint wL) ∉ Φ := by
      intro hmem
      obtain ⟨k, hk⟩ := (heckeKernelEquiv ℓ z).surjective ⟨_, hmem⟩
      have hpt := (Affine.Point.equivBaseChangeSelf W.toAffine).injective (congrArg Subtype.val hk)
      have hsub : ((k : ℕ) : ℂ) * ((z : ℂ) / (ℓ : ℂ)) - wL ∈ Λ.lattice := by
        rw [← Submodule.mem_toAddSubgroup, ← Λ.ker_weierstrassPointHom, AddMonoidHom.mem_ker,
          map_sub, Λ.weierstrassPointHom_apply, Λ.weierstrassPointHom_apply]
        exact sub_eq_zero.mpr hpt
      exact hnot' ((mem_lattice_heckeDivEll_iff ℓ z wL).mpr
        ⟨k, neg_mem_iff.mp (by simpa using hsub)⟩)
    have hPw := Λ.weierstrassPoint_of_notMem hnotL
    have hns := Λ.nonsingular_weierstrassP hnotL
    have hnotΦ' : Affine.Point.equivBaseChangeSelf W.toAffine
        (.some (℘[Λ] wL) (℘'[Λ] wL / 2) hns) ∉ Φ := by rwa [← hPw]
    rw [hPw, veluIsogeny_toPointHom_some W.toAffine Φ hns hnotΦ']
    have hx := veluImageX_heckeKernel ℓ z hnot'
    have hy := veluImageY_heckeKernel ℓ z hnot'
    rw [hPw] at hx hy
    rw [Λ'.weierstrassPoint_of_notMem hnot', Equiv.cast_apply,
      Affine.Point.cast_some (veluCurve_periodPair_eq ℓ z).symm]
    simp only [Affine.Point.some.injEq]
    exact ⟨hx, hy⟩
  have hXeq : (⟨Affine.veluCurve W₁.toAffine Φ₁,
      (Affine.veluIsogeny W₁.toAffine Φ₁).toPointHom P₁⟩ : PointedWeierstrassCurve ℂ) =
      D • (⟨Affine.veluCurve W.toAffine Φ, φ₁.toPointHom (Λ.weierstrassPoint wL)⟩ :
        PointedWeierstrassCurve ℂ) := by
    refine PointedWeierstrassCurve.ext_cast hDcurve.symm ?_
    rw [hpt_eq, PointedWeierstrassCurve.smul_point]
    simp
  have hYeq : (⟨Affine.veluCurve W.toAffine Φ, φ₁.toPointHom (Λ.weierstrassPoint wL)⟩ :
      PointedWeierstrassCurve ℂ) = (heckeDivEll ℓ z).pointedWeierstrassCurve L := by
    rw [UpperHalfPlane.pointedWeierstrassCurve_def]
    refine PointedWeierstrassCurve.ext_cast (veluCurve_periodPair_eq ℓ z) ?_
    rw [hpt1]
    simp only [Equiv.cast_apply, cast_cast, cast_eq, wL]
    rfl
  rw [hXeq, PointedWeierstrassCurve.tateNormalFormCoeffs_smul, hYeq]

end AnalyticVelu

/-! ### Section 3: Cusp-Meromorphy for Integral Holomorphic Functions -/

section CuspMeromorphy

private lemma cauchy_root_bound {d : ℕ} (hd : 0 < d) {a : Fin d → ℂ} {w : ℂ}
    (h : w ^ d + ∑ i : Fin d, a i * w ^ (i : ℕ) = 0) :
    ‖w‖ ≤ 1 + ∑ i : Fin d, ‖a i‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ ↦ norm_nonneg (a i)]
  · push Not at hw
    have hpow : ‖w‖ ^ d ≤ (∑ i : Fin d, ‖a i‖) * ‖w‖ ^ (d - 1) := by
      calc ‖w‖ ^ d = ‖w ^ d‖ := (norm_pow w d).symm
        _ = ‖∑ i : Fin d, a i * w ^ (i : ℕ)‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
        _ ≤ ∑ i : Fin d, ‖a i * w ^ (i : ℕ)‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, ‖a i‖ * ‖w‖ ^ (i : ℕ) := by simp [norm_pow]
        _ ≤ ∑ i : Fin d, ‖a i‖ * ‖w‖ ^ (d - 1) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw.le (Nat.le_sub_one_of_lt i.isLt))
              (norm_nonneg _)
        _ = (∑ i : Fin d, ‖a i‖) * ‖w‖ ^ (d - 1) := (Finset.sum_mul ..).symm
    have hsplit : ‖w‖ ^ d = ‖w‖ * ‖w‖ ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    rw [hsplit] at hpow
    linarith [le_of_mul_le_mul_right hpow (pow_pos (by linarith : 0 < ‖w‖) (d - 1))]

/-- **Cusp-meromorphy for integral holomorphic functions.** Let
$\Gamma \le \mathrm{PSL}_2(\mathbb{R})$ be a discrete Fuchsian group, and let
$h : \mathbb{H} \to \mathbb{C}$ be a $\Gamma$-invariant holomorphic function that satisfies a monic
polynomial equation over $\mathcal{M}(X(\Gamma))$. Then $h$ descends to a meromorphic function on
$X(\Gamma)$. -/
theorem meromorphicFunction_of_integral_uhp {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    (h : ℍ → ℂ) (hinv : ∀ (g : Γ) (z : ℍ), h (g • z) = h z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) {d : ℕ} (hd : 0 < d)
    (c : Fin d → RiemannSurface.MeromorphicFunction Γ.CompactifiedQuotient)
    (heval : ∀ z : ℍ, (∀ i, c i (.ofQuotient (Quotient.mk'' z)) ≠ ∞) →
      h z ^ d + ∑ i : Fin d, (c i).finitePart (.ofQuotient (Quotient.mk'' z)) * h z ^ (i : ℕ) = 0) :
    ∃ F : RiemannSurface.MeromorphicFunction Γ.CompactifiedQuotient,
      ∀ z : ℍ, F (.ofQuotient (Quotient.mk'' z)) = (h z : OnePoint ℂ) := by
  have : Nonempty Γ.CompactifiedQuotient := ⟨.ofQuotient (Quotient.mk'' UpperHalfPlane.I)⟩
  let fQ : orbitRel.Quotient Γ ℍ → ℂ := Quotient.lift h fun z₁ z₂ hr ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr); exact hinv g z₂
  let F₀ : Γ.CompactifiedQuotient → ℂ
    | .ofQuotient p => fQ p
    | .ofCusp _ => 0
  have hF₀ : ∀ z : ℍ, F₀ (.ofQuotient (Quotient.mk'' z)) = h z := fun _ ↦ rfl
  have hmero : ∀ x : Γ.CompactifiedQuotient, RiemannSurface.MeromorphicAt F₀ x := fun x ↦ by
    cases x with
    | ofQuotient p =>
      refine Quotient.inductionOn p fun z ↦ ?_
      rw [Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff]
      exact RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt
        (Filter.Eventually.of_forall hhol)
    | ofCusp C =>
      obtain ⟨D, rfl⟩ := Subgroup.CuspDatum.cuspOrbit_surjective C
      have hcb : ∀ i : Fin d, ∃ k : ℤ,
          (fun z : ℍ ↦ (c i).finitePart (.ofQuotient (Quotient.mk'' (D.scaling⁻¹ • z))))
            =O[atImInfty] fun z ↦ Real.exp (2 * Real.pi * (k : ℝ) * z.im / D.width) := fun i ↦ by
        have hm := (Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D
          (F := (c i).finitePart) (f := fun w ↦ (c i).finitePart (.ofQuotient (Quotient.mk'' w)))
          (fun _ ↦ rfl)).mp ((c i).meromorphicAt_finitePart (.ofCusp D.cuspOrbit))
        have hinv_i (g : stabilizer Γ D.cusp) (z : ℍ) :
            (c i).finitePart (.ofQuotient (Quotient.mk'' (g • z))) =
              (c i).finitePart (.ofQuotient (Quotient.mk'' z)) := by
          congr 1; exact congrArg Subgroup.CompactifiedQuotient.ofQuotient
            (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g.1, rfl⟩))
        exact ((TauCeti.Subgroup.CuspDatum.meromorphicAt_cuspExtension_zero_iff D _ hinv_i).mp hm).2
      choose k hk using hcb
      let K : ℕ := Finset.univ.sup fun i : Fin d ↦ (k i).toNat
      have hk_le (i : Fin d) : (k i : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (Int.self_le_toNat (k i)).trans
          (Int.ofNat_le.mpr (Finset.le_sup (f := fun j : Fin d ↦ (k j).toNat) (Finset.mem_univ i)))
      have hfin_ev (i : Fin d) :
          ∀ᶠ z in atImInfty, c i (.ofQuotient (Quotient.mk'' (D.scaling⁻¹ • z))) ≠ ∞ := by
        obtain ⟨U, hU, hUeq⟩ := Filter.eventually_iff_exists_mem.mp
          (RiemannSurface.eventually_sphereMap_eq
            ((c i).meromorphicAt_finitePart (.ofCusp D.cuspOrbit)))
        obtain ⟨V, hVopen, hVmem, hVU⟩ := mem_nhdsWithin.mp hU
        obtain ⟨A, -, hAV⟩ := (Subgroup.CompactifiedQuotient.nhds_basis_cuspNhd D 0).mem_iff.mp
          (hVopen.mem_nhds hVmem)
        rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
        refine ⟨A + 1, fun z hz ↦ ?_⟩
        have hmem_hd : D.scaling⁻¹ • z ∈ TauCeti.Subgroup.CuspDatum.horodisc D A := by
          rw [TauCeti.Subgroup.CuspDatum.mem_horodisc, smul_inv_smul]; linarith
        have hptV : Subgroup.CompactifiedQuotient.ofQuotient
            (Quotient.mk'' (D.scaling⁻¹ • z)) ∈ V :=
          hAV ((Subgroup.CompactifiedQuotient.ofQuotient_mem_cuspNhd_iff D A).mpr
            ⟨D.scaling⁻¹ • z, hmem_hd, rfl⟩)
        have hval := hUeq _ (hVU ⟨hptV, by rintro ⟨⟩⟩)
        change (c i) (.ofQuotient (Quotient.mk'' (D.scaling⁻¹ • z))) ≠ ∞
        rw [← RiemannSurface.MeromorphicFunction.ofMeromorphic_finitePart (c i),
          RiemannSurface.MeromorphicFunction.coe_ofMeromorphic, hval]
        exact OnePoint.coe_ne_infty _
      have hall_ne : ∀ᶠ z in atImInfty,
          ∀ i : Fin d, c i (.ofQuotient (Quotient.mk'' (D.scaling⁻¹ • z))) ≠ ∞ :=
        Filter.eventually_all.mpr hfin_ev
      have hbi (i : Fin d) :
          (fun z : ℍ ↦ (c i).finitePart (.ofQuotient (Quotient.mk'' (D.scaling⁻¹ • z))))
            =O[atImInfty] fun z ↦ Real.exp (2 * Real.pi * ((K : ℤ) : ℝ) * z.im / D.width) := by
        refine (hk i).trans (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z ↦ ?_))
        rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        refine div_le_div_of_nonneg_right ?_ D.width_pos.le
        simpa [Int.cast_natCast] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hk_le i) (by positivity))
            z.im_pos.le
      have hsumO : (fun z : ℍ ↦ 1 + ∑ i : Fin d,
          ‖(c i).finitePart (.ofQuotient (Quotient.mk'' (D.scaling⁻¹ • z)))‖)
          =O[atImInfty] fun z ↦ Real.exp (2 * Real.pi * ((K : ℤ) : ℝ) * z.im / D.width) := by
        have h1O : (fun _ : ℍ ↦ (1 : ℝ)) =O[atImInfty]
            fun z ↦ Real.exp (2 * Real.pi * ((K : ℤ) : ℝ) * z.im / D.width) :=
          IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z ↦ by
            rw [one_mul, norm_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.one_le_exp_iff]
            exact div_nonneg (by positivity) D.width_pos.le)
        exact h1O.add ((IsBigO.sum fun i (_ : i ∈ Finset.univ) ↦ (hbi i).norm_left).congr_left
          fun z ↦ Finset.sum_apply z Finset.univ _)
      have hhO : (fun z : ℍ ↦ h (D.scaling⁻¹ • z)) =O[atImInfty]
          fun z ↦ Real.exp (2 * Real.pi * ((K : ℤ) : ℝ) * z.im / D.width) := by
        refine (IsBigO.of_bound 1 ?_).trans hsumO
        filter_upwards [hall_ne] with z hz
        rw [one_mul, Real.norm_of_nonneg
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
        exact cauchy_root_bound hd (heval (D.scaling⁻¹ • z) hz)
      exact Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_of_isBigO hF₀ D (K : ℤ)
        (Filter.Eventually.of_forall fun z ↦ hhol (D.scaling⁻¹ • z)) hhO
  refine ⟨RiemannSurface.MeromorphicFunction.ofMeromorphic hmero, fun z ↦ ?_⟩
  have hcont : ContinuousAt F₀ (.ofQuotient (Quotient.mk'' z)) :=
    ((Subgroup.CompactifiedQuotient.isOpenEmbedding_ofQuotient (Γ := Γ)).continuousAt_iff
      (x := Quotient.mk'' z)).mp (continuous_quot_lift _ hhol.continuous).continuousAt
  exact RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt hmero hcont

end CuspMeromorphy

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
