module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation

import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveVelu

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place

/-!
# Algebraic Vélu Coefficient Identities and Quotient Identification on `X1Upper1`

This module establishes the algebraic Weierstrass coefficient identities for Vélu's quotient curve
`WeierstrassCurve.Affine.veluCurve W Φ` over an arbitrary field $F$ (`veluCurve_a₁`,
`veluCurve_a₂`, `veluCurve_a₃`, `veluCurve_a₄_eq`, `veluCurve_a₆_eq`), and applies them to prove
that the algebraic Vélu quotient of `tateCurveUpper1 L ℓ` by the meromorphic $\ell$-torsion
subgroup $\langle Q \rangle$ has Tate normal form coefficients equal to
`comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateA L))` and
`comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateB L))`.

All results are proved under standard Lean axioms.

## References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris Sér. A 273 (1971),
  238–241.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005, §§5.2, 7.7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, Chapter III.
-/

public noncomputable section

open Complex CongruenceSubgroup Function IsDedekindDomain OnePoint PeriodPair Set Subgroup
  Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry UpperHalfPlane WeierstrassCurve
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveVelu
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveIsogeny
open scoped MatrixGroups WithZero
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularCurveSpan

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCurveQuotient

/-! ### Section 1: Algebraic Vélu Coefficient Identities over an Arbitrary Field -/

section VeluCoefficients

variable {F : Type*} [Field F] [DecidableEq F]

private lemma le_exp_neg_one_of_lt_one {v : ℤᵐ⁰} (h : v < 1) : v ≤ WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact zero_le
  · obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hv
    have hlt : Multiplicative.toAdd n < 0 := by
      change WithZero.exp (Multiplicative.toAdd n) < WithZero.exp 0 at h
      exact WithZero.exp_lt_exp.mp h
    change WithZero.exp (Multiplicative.toAdd n) ≤ WithZero.exp (-1)
    exact WithZero.exp_le_exp.mpr (by omega)

omit [DecidableEq F] in
private lemma infinityPlace_algebraMap_eq_one (W : WeierstrassCurve.Affine F)
    {c : F} (hc : c ≠ 0) :
    W.infinityPlace (algebraMap F W.FunctionField c) = 1 := by
  have hle (x : F) : W.infinityPlace (algebraMap F W.FunctionField x) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  refine le_antisymm (hle c) ?_
  have hmul : W.infinityPlace (algebraMap F W.FunctionField c) *
      W.infinityPlace (algebraMap F W.FunctionField c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  calc (1 : ℤᵐ⁰) = W.infinityPlace (algebraMap F W.FunctionField c) *
        W.infinityPlace (algebraMap F W.FunctionField c⁻¹) := hmul.symm
    _ ≤ W.infinityPlace (algebraMap F W.FunctionField c) * 1 :=
        mul_le_mul_of_nonneg_left (hle c⁻¹) zero_le
    _ = W.infinityPlace (algebraMap F W.FunctionField c) := mul_one _

omit [DecidableEq F] in
private lemma infinityPlace_finset_sum_lt_one {ι : Type*} {W : WeierstrassCurve.Affine F}
    (s : Finset ι) (f : ι → W.FunctionField)
    (hf : ∀ i ∈ s, W.infinityPlace (f i) < 1) :
    W.infinityPlace (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (W.infinityPlace.map_add _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma infinityPlace_translation_genericX_sub_lt_one (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {P : (W⁄F).toAffine.Point} (hP : P ≠ 0) :
    W.infinityPlace (Affine.translation W P (Affine.genericX W) -
      algebraMap F W.FunctionField (Affine.Point.xCoord P)) < 1 := by
  set Q := (Affine.Point.equivBaseChangeSelf W).symm P
  have hQ0 : Q ≠ 0 := fun h ↦ hP (by
    have := congrArg (Affine.Point.equivBaseChangeSelf W) h
    simpa [Q] using this)
  obtain ⟨x₀, y₀, hQ, hQeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ0
  have hPeq : P = Affine.Point.equivBaseChangeSelf W (.some x₀ y₀ hQ) := by
    rw [← hQeq, AddEquiv.apply_symm_apply]
  have hxP : Affine.Point.xCoord P = x₀ := by
    rw [hPeq, Affine.Point.equivBaseChangeSelf_some, Affine.Point.xCoord_some]
  rw [hxP, ← (Affine.translation W P).commutes x₀, ← map_sub]
  have hsmul : (Affine.translation W P)⁻¹ • Place.infinity W =
      Place.ofPrime F W.FunctionField (Affine.CoordinateRing.pointPlace hQ.1) := by
    rw [← Affine.translation_neg, hPeq, ← map_neg, ← Affine.coe_pointEquivDegreeOnePlace_zero,
      ← Affine.Point.zero_def, Affine.translation_smul_pointEquivDegreeOnePlace, zero_sub, neg_neg,
      Affine.coe_pointEquivDegreeOnePlace_some]
  have hval : W.infinityPlace
      (Affine.translation W P (Affine.genericX W - algebraMap F W.FunctionField x₀)) =
      (Affine.CoordinateRing.pointPlace hQ.1).valuation W.FunctionField
        (Affine.genericX W - algebraMap F W.FunctionField x₀) := by
    rw [← Place.valuation_ofPrime (k := F), ← hsmul, Place.valuation_smul, AlgEquiv.aut_inv,
      AlgEquiv.symm_symm, Place.valuation_infinity]
  rw [hval, ← Affine.algebraMap_XClass W x₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem, Affine.CoordinateRing.pointPlace_asIdeal,
    Affine.CoordinateRing.XYIdeal]
  exact Ideal.subset_span (by simp)

private lemma infinityPlace_translation_genericY_sub_lt_one (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {P : (W⁄F).toAffine.Point} (hP : P ≠ 0) :
    W.infinityPlace (Affine.translation W P (Affine.genericY W) -
      algebraMap F W.FunctionField (Affine.Point.yCoord P)) < 1 := by
  set Q := (Affine.Point.equivBaseChangeSelf W).symm P
  have hQ0 : Q ≠ 0 := fun h ↦ hP (by
    have := congrArg (Affine.Point.equivBaseChangeSelf W) h
    simpa [Q] using this)
  obtain ⟨x₀, y₀, hQ, hQeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ0
  have hPeq : P = Affine.Point.equivBaseChangeSelf W (.some x₀ y₀ hQ) := by
    rw [← hQeq, AddEquiv.apply_symm_apply]
  have hyP : Affine.Point.yCoord P = y₀ := by
    rw [hPeq, Affine.Point.equivBaseChangeSelf_some, Affine.Point.yCoord_some]
  rw [hyP, ← (Affine.translation W P).commutes y₀, ← map_sub]
  have hsmul : (Affine.translation W P)⁻¹ • Place.infinity W =
      Place.ofPrime F W.FunctionField (Affine.CoordinateRing.pointPlace hQ.1) := by
    rw [← Affine.translation_neg, hPeq, ← map_neg, ← Affine.coe_pointEquivDegreeOnePlace_zero,
      ← Affine.Point.zero_def, Affine.translation_smul_pointEquivDegreeOnePlace, zero_sub, neg_neg,
      Affine.coe_pointEquivDegreeOnePlace_some]
  have hval : W.infinityPlace
      (Affine.translation W P (Affine.genericY W - algebraMap F W.FunctionField y₀)) =
      (Affine.CoordinateRing.pointPlace hQ.1).valuation W.FunctionField
        (Affine.genericY W - algebraMap F W.FunctionField y₀) := by
    rw [← Place.valuation_ofPrime (k := F), ← hsmul, Place.valuation_smul, AlgEquiv.aut_inv,
      AlgEquiv.symm_symm, Place.valuation_infinity]
  rw [hval, ← Affine.algebraMap_YClass W y₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_lt_one_iff_mem, Affine.CoordinateRing.pointPlace_asIdeal,
    Affine.CoordinateRing.XYIdeal]
  exact Ideal.subset_span (by simp)

private lemma infinityPlace_veluX_sub_genericX_le (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    W.infinityPlace (Affine.veluX W Φ - Affine.genericX W) ≤ WithZero.exp (-1) := by
  let _ : Fintype Φ := Fintype.ofFinite Φ
  refine le_exp_neg_one_of_lt_one ?_
  have hsum : Affine.veluX W Φ - Affine.genericX W =
      ∑ Q ∈ Finset.univ.erase (0 : Φ),
        (Affine.translation W Q (Affine.genericX W) -
          algebraMap F W.FunctionField (Affine.Point.xCoord Q.1)) := by
    rw [Affine.veluX_def, map_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Φ))]
    simp only [AddSubgroup.coe_zero, Affine.translation_zero, AlgEquiv.one_apply,
      Affine.Point.xCoord_zero, map_zero, sub_zero, add_sub_cancel_left]
  rw [hsum]
  exact infinityPlace_finset_sum_lt_one _ _ fun Q hQ ↦
    infinityPlace_translation_genericX_sub_lt_one W
      (fun h ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext h))

private lemma infinityPlace_veluY_sub_genericY_le (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    W.infinityPlace (Affine.veluY W Φ - Affine.genericY W) ≤ WithZero.exp (-1) := by
  let _ : Fintype Φ := Fintype.ofFinite Φ
  refine le_exp_neg_one_of_lt_one ?_
  have hsum : Affine.veluY W Φ - Affine.genericY W =
      ∑ Q ∈ Finset.univ.erase (0 : Φ),
        (Affine.translation W Q (Affine.genericY W) -
          algebraMap F W.FunctionField (Affine.Point.yCoord Q.1)) := by
    rw [Affine.veluY_def, map_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Φ))]
    simp only [AddSubgroup.coe_zero, Affine.translation_zero, AlgEquiv.one_apply,
      Affine.Point.yCoord_zero, map_zero, sub_zero, add_sub_cancel_left]
  rw [hsum]
  exact infinityPlace_finset_sum_lt_one _ _ fun Q hQ ↦
    infinityPlace_translation_genericY_sub_lt_one W
      (fun h ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext h))

private lemma velu_sub_bound (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    let X := Affine.veluX W Φ
    let Y := Affine.veluY W Φ
    let x := Affine.genericX W
    let y := Affine.genericY W
    W.infinityPlace ((Y - y) * (Y + y) - (X - x) * (X ^ 2 + X * x + x ^ 2) +
      algebraMap F W.FunctionField W.a₁ * ((X - x) * Y + x * (Y - y))) ≤ WithZero.exp 3 := by
  intro X Y x y
  set v := W.infinityPlace
  have hXx := infinityPlace_veluX_sub_genericX_le W Φ
  have hYy := infinityPlace_veluY_sub_genericY_le W Φ
  have hX := Affine.infinityPlace_veluX W Φ
  have hY := Affine.infinityPlace_veluY W Φ
  have hx := Affine.infinityPlace_genericX W
  have hy := Affine.infinityPlace_genericY W
  have hc (c : F) : v (algebraMap F W.FunctionField c) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  have h1 : v ((Y - y) * (Y + y)) ≤ WithZero.exp 3 := by
    rw [map_mul]
    have hsum : v (Y + y) ≤ WithZero.exp 3 := v.map_add_le (by rw [hY]) (by rw [hy])
    exact (mul_le_mul' hYy hsum).trans (by
      rw [← WithZero.exp_add, WithZero.exp_le_exp]; norm_num)
  have h2 : v ((X - x) * (X ^ 2 + X * x + x ^ 2)) ≤ WithZero.exp 3 := by
    rw [map_mul]
    have hsum : v (X ^ 2 + X * x + x ^ 2) ≤ WithZero.exp 4 :=
      v.map_add_le (v.map_add_le (by rw [map_pow, hX, ← WithZero.exp_nsmul]; rfl)
        (by rw [map_mul, hX, hx, ← WithZero.exp_add]; rfl))
        (by rw [map_pow, hx, ← WithZero.exp_nsmul]; rfl)
    exact (mul_le_mul' hXx hsum).trans (by
      rw [← WithZero.exp_add, WithZero.exp_le_exp]; norm_num)
  have h3 : v (algebraMap F W.FunctionField W.a₁ * ((X - x) * Y + x * (Y - y))) ≤
      WithZero.exp 3 := by
    rw [map_mul]
    refine (mul_le_of_le_one_left' (hc W.a₁)).trans (v.map_add_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hXx (by rw [hY])).trans (by
        rw [← WithZero.exp_add, WithZero.exp_le_exp]; norm_num)
    · rw [map_mul]
      exact (mul_le_mul' (by rw [hx]) hYy).trans (by
        rw [← WithZero.exp_add, WithZero.exp_le_exp]; norm_num)
  exact v.map_add_le (v.map_sub_le h1 h2) h3

/-- Vélu's quotient curve `veluCurve W Φ` has the same `a₁` coefficient as `W`. -/
theorem veluCurve_a₁ (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    (Affine.veluCurve W Φ).a₁ = W.a₁ := by
  by_contra hne
  let V := Affine.veluCurve W Φ
  let X := Affine.veluX W Φ
  let Y := Affine.veluY W Φ
  let x := Affine.genericX W
  let y := Affine.genericY W
  let v := W.infinityPlace
  have hV : Y ^ 2 + algebraMap F W.FunctionField V.a₁ * X * Y +
      algebraMap F W.FunctionField V.a₃ * Y =
      X ^ 3 + algebraMap F W.FunctionField V.a₂ * X ^ 2 +
      algebraMap F W.FunctionField V.a₄ * X + algebraMap F W.FunctionField V.a₆ :=
    (Affine.equation_baseChange_iff _ _ _).mp (Affine.equation_veluX_veluY W Φ)
  have hW : y ^ 2 + algebraMap F W.FunctionField W.a₁ * x * y +
      algebraMap F W.FunctionField W.a₃ * y =
      x ^ 3 + algebraMap F W.FunctionField W.a₂ * x ^ 2 +
      algebraMap F W.FunctionField W.a₄ * x + algebraMap F W.FunctionField W.a₆ :=
    (Affine.equation_baseChange_iff _ _ _).mp (Affine.equation_genericX_genericY W)
  have hid : algebraMap F W.FunctionField (V.a₁ - W.a₁) * X * Y =
      -((Y - y) * (Y + y) - (X - x) * (X ^ 2 + X * x + x ^ 2) +
        algebraMap F W.FunctionField W.a₁ * ((X - x) * Y + x * (Y - y))) +
      (algebraMap F W.FunctionField V.a₂ * X ^ 2 - algebraMap F W.FunctionField W.a₂ * x ^ 2) +
      (algebraMap F W.FunctionField V.a₄ * X - algebraMap F W.FunctionField W.a₄ * x) +
      (algebraMap F W.FunctionField V.a₆ - algebraMap F W.FunctionField W.a₆) -
      (algebraMap F W.FunctionField V.a₃ * Y - algebraMap F W.FunctionField W.a₃ * y) := by
    rw [map_sub]; linear_combination hV - hW
  have hc (c : F) : v (algebraMap F W.FunctionField c) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  have hX := Affine.infinityPlace_veluX W Φ
  have hY := Affine.infinityPlace_veluY W Φ
  have hx := Affine.infinityPlace_genericX W
  have hy := Affine.infinityPlace_genericY W
  have hle : v (algebraMap F W.FunctionField (V.a₁ - W.a₁) * X * Y) ≤ WithZero.exp 4 := by
    rw [hid]
    refine v.map_sub_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_
    · rw [Valuation.map_neg]
      exact (velu_sub_bound W Φ).trans (WithZero.exp_le_exp.mpr (by norm_num))
    · refine v.map_sub_le ?_ ?_
      · rw [map_mul, map_pow, hX, ← WithZero.exp_nsmul]; exact mul_le_of_le_one_left' (hc _)
      · rw [map_mul, map_pow, hx, ← WithZero.exp_nsmul]; exact mul_le_of_le_one_left' (hc _)
    · refine v.map_sub_le ?_ ?_
      · rw [map_mul, hX]
        exact (mul_le_of_le_one_left' (hc _)).trans (WithZero.exp_le_exp.mpr (by norm_num))
      · rw [map_mul, hx]
        exact (mul_le_of_le_one_left' (hc _)).trans (WithZero.exp_le_exp.mpr (by norm_num))
    · refine v.map_sub_le ?_ ?_ <;>
        exact (hc _).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    · refine v.map_sub_le ?_ ?_
      · rw [map_mul, hY]
        exact (mul_le_of_le_one_left' (hc _)).trans (WithZero.exp_le_exp.mpr (by norm_num))
      · rw [map_mul, hy]
        exact (mul_le_of_le_one_left' (hc _)).trans (WithZero.exp_le_exp.mpr (by norm_num))
  have hlhs : v (algebraMap F W.FunctionField (V.a₁ - W.a₁) * X * Y) = WithZero.exp 5 := by
    rw [map_mul, map_mul, infinityPlace_algebraMap_eq_one W (sub_ne_zero.mpr hne),
      one_mul, hX, hY, ← WithZero.exp_add]; rfl
  rw [hlhs, WithZero.exp_le_exp] at hle; norm_num at hle

/-- Vélu's quotient curve `veluCurve W Φ` has the same `a₂` coefficient as `W`. -/
theorem veluCurve_a₂ (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ] :
    (Affine.veluCurve W Φ).a₂ = W.a₂ := by
  by_contra hne
  let V := Affine.veluCurve W Φ
  let X := Affine.veluX W Φ
  let Y := Affine.veluY W Φ
  let x := Affine.genericX W
  let y := Affine.genericY W
  let v := W.infinityPlace
  have hV : Y ^ 2 + algebraMap F W.FunctionField V.a₁ * X * Y +
      algebraMap F W.FunctionField V.a₃ * Y =
      X ^ 3 + algebraMap F W.FunctionField V.a₂ * X ^ 2 +
      algebraMap F W.FunctionField V.a₄ * X + algebraMap F W.FunctionField V.a₆ :=
    (Affine.equation_baseChange_iff _ _ _).mp (Affine.equation_veluX_veluY W Φ)
  have hW : y ^ 2 + algebraMap F W.FunctionField W.a₁ * x * y +
      algebraMap F W.FunctionField W.a₃ * y =
      x ^ 3 + algebraMap F W.FunctionField W.a₂ * x ^ 2 +
      algebraMap F W.FunctionField W.a₄ * x + algebraMap F W.FunctionField W.a₆ :=
    (Affine.equation_baseChange_iff _ _ _).mp (Affine.equation_genericX_genericY W)
  have ha₁ : V.a₁ = W.a₁ := veluCurve_a₁ W Φ
  have hid : algebraMap F W.FunctionField (V.a₂ - W.a₂) * X ^ 2 =
      ((Y - y) * (Y + y) - (X - x) * (X ^ 2 + X * x + x ^ 2) +
        algebraMap F W.FunctionField W.a₁ * ((X - x) * Y + x * (Y - y))) -
      algebraMap F W.FunctionField W.a₂ * (X - x) * (X + x) +
      (algebraMap F W.FunctionField V.a₃ * Y - algebraMap F W.FunctionField W.a₃ * y) -
      (algebraMap F W.FunctionField V.a₄ * X - algebraMap F W.FunctionField W.a₄ * x) -
      (algebraMap F W.FunctionField V.a₆ - algebraMap F W.FunctionField W.a₆) := by
    rw [ha₁] at hV; rw [map_sub]; linear_combination hW - hV
  have hc (c : F) : v (algebraMap F W.FunctionField c) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  have hX := Affine.infinityPlace_veluX W Φ
  have hY := Affine.infinityPlace_veluY W Φ
  have hx := Affine.infinityPlace_genericX W
  have hy := Affine.infinityPlace_genericY W
  have hle : v (algebraMap F W.FunctionField (V.a₂ - W.a₂) * X ^ 2) ≤ WithZero.exp 3 := by
    rw [hid]
    refine v.map_sub_le
      (v.map_sub_le (v.map_add_le (v.map_sub_le (velu_sub_bound W Φ) ?_) ?_) ?_) ?_
    · rw [mul_assoc, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (hc W.a₂)).trans ?_
      have hXx := infinityPlace_veluX_sub_genericX_le W Φ
      have hsum : v (X + x) ≤ WithZero.exp 2 := v.map_add_le (by rw [hX]) (by rw [hx])
      exact (mul_le_mul' hXx hsum).trans (by
        rw [← WithZero.exp_add, WithZero.exp_le_exp]; norm_num)
    · refine v.map_sub_le ?_ ?_
      · rw [map_mul, hY]; exact mul_le_of_le_one_left' (hc _)
      · rw [map_mul, hy]; exact mul_le_of_le_one_left' (hc _)
    · refine v.map_sub_le ?_ ?_
      · rw [map_mul, hX]
        exact (mul_le_of_le_one_left' (hc _)).trans (WithZero.exp_le_exp.mpr (by norm_num))
      · rw [map_mul, hx]
        exact (mul_le_of_le_one_left' (hc _)).trans (WithZero.exp_le_exp.mpr (by norm_num))
    · refine v.map_sub_le ?_ ?_ <;>
        exact (hc _).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
  have hlhs : v (algebraMap F W.FunctionField (V.a₂ - W.a₂) * X ^ 2) = WithZero.exp 4 := by
    rw [map_mul, map_pow, infinityPlace_algebraMap_eq_one W (sub_ne_zero.mpr hne),
      one_mul, hX, ← WithZero.exp_nsmul]; rfl
  rw [hlhs, WithZero.exp_le_exp] at hle; norm_num at hle

omit [DecidableEq F] in
private lemma xCoord_neg_eq (W : WeierstrassCurve.Affine F) (P : W.Point) :
    Affine.Point.xCoord (-P) = Affine.Point.xCoord P := by
  cases P with
  | zero => simp
  | some x y h => rw [Affine.Point.neg_some, Affine.Point.xCoord_some, Affine.Point.xCoord_some]

omit [DecidableEq F] in
private lemma yCoord_neg_of_ne_zero (W : WeierstrassCurve.Affine F) {P : W.Point} (hP : P ≠ 0) :
    Affine.Point.yCoord (-P) =
      -Affine.Point.yCoord P - W.a₁ * Affine.Point.xCoord P - W.a₃ := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    rw [Affine.Point.neg_some, Affine.Point.yCoord_some, Affine.Point.yCoord_some,
      Affine.Point.xCoord_some, WeierstrassCurve.Affine.negY]

theorem veluImageX_neg (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] (P : W.Point) :
    veluImageX W Φ (-P) = veluImageX W Φ P := by
  simp only [veluImageX_eq_sum]
  refine Fintype.sum_equiv (Equiv.neg Φ) _ _ fun Q ↦ ?_
  change Affine.Point.xCoord (-P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
      Affine.Point.xCoord Q.1 =
    Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W).symm (-Q : Φ).1) -
      Affine.Point.xCoord (-Q : Φ).1
  have h1 : P + (Affine.Point.equivBaseChangeSelf W).symm (-Q : Φ).1 =
      -(-P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) := by
    rw [AddSubgroup.coe_neg, map_neg]; abel
  rw [h1, xCoord_neg_eq, AddSubgroup.coe_neg, xCoord_neg_eq]

theorem veluImageY_neg (W : WeierstrassCurve.Affine F)
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {P : W.Point}
    (hnot : Affine.Point.equivBaseChangeSelf W P ∉ Φ) :
    veluImageY W Φ (-P) =
      -veluImageY W Φ P - W.a₁ * veluImageX W Φ P - W.a₃ := by
  simp only [veluImageY_eq_sum, veluImageX_eq_sum]
  have hsum : ∑ Q : Φ, (Affine.Point.yCoord (-P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
      Affine.Point.yCoord Q.1) =
      ∑ Q : Φ, (Affine.Point.yCoord (-(P + (Affine.Point.equivBaseChangeSelf W).symm Q.1)) -
        Affine.Point.yCoord (-Q.1)) := by
    refine Fintype.sum_equiv (Equiv.neg Φ) _ _ fun Q ↦ ?_
    change Affine.Point.yCoord (-P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
        Affine.Point.yCoord Q.1 =
      Affine.Point.yCoord (-(P + (Affine.Point.equivBaseChangeSelf W).symm (-Q : Φ).1)) -
        Affine.Point.yCoord (-(-Q : Φ).1)
    have h1 : -(P + (Affine.Point.equivBaseChangeSelf W).symm (-Q : Φ).1) =
        -P + (Affine.Point.equivBaseChangeSelf W).symm Q.1 := by
      rw [AddSubgroup.coe_neg, map_neg]; abel
    rw [h1, AddSubgroup.coe_neg, neg_neg]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Φ)),
    ← Finset.add_sum_erase Finset.univ
      (fun Q : Φ ↦ Affine.Point.yCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
        Affine.Point.yCoord Q.1) (Finset.mem_univ (0 : Φ)),
    ← Finset.add_sum_erase Finset.univ
      (fun Q : Φ ↦ Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
        Affine.Point.xCoord Q.1) (Finset.mem_univ (0 : Φ))]
  have hP0 : P ≠ 0 := fun h ↦ hnot (by rw [h, map_zero]; exact Φ.zero_mem)
  have h0term : Affine.Point.yCoord (-(P + (Affine.Point.equivBaseChangeSelf W).symm (0 : Φ).1)) -
      Affine.Point.yCoord (-(0 : Φ).1) =
      -(Affine.Point.yCoord (P + (Affine.Point.equivBaseChangeSelf W).symm (0 : Φ).1) -
        Affine.Point.yCoord (0 : Φ).1) -
      W.a₁ * (Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W).symm (0 : Φ).1) -
        Affine.Point.xCoord (0 : Φ).1) - W.a₃ := by
    simp only [AddSubgroup.coe_zero, map_zero, add_zero, neg_zero, Affine.Point.yCoord_zero,
      Affine.Point.xCoord_zero, sub_zero, yCoord_neg_of_ne_zero W hP0]
  have hrest : ∑ Q ∈ Finset.univ.erase (0 : Φ),
      (Affine.Point.yCoord (-(P + (Affine.Point.equivBaseChangeSelf W).symm Q.1)) -
        Affine.Point.yCoord (-Q.1)) =
      ∑ Q ∈ Finset.univ.erase (0 : Φ),
        (-(Affine.Point.yCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
            Affine.Point.yCoord Q.1) -
          W.a₁ * (Affine.Point.xCoord (P + (Affine.Point.equivBaseChangeSelf W).symm Q.1) -
            Affine.Point.xCoord Q.1)) := by
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hQne : Q.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hQ).1 (Subtype.ext h)
    have hPQne : P + (Affine.Point.equivBaseChangeSelf W).symm Q.1 ≠ 0 := fun h0 ↦ hnot (by
      have hneg : P = -(Affine.Point.equivBaseChangeSelf W).symm Q.1 :=
        eq_neg_of_add_eq_zero_left h0
      rw [hneg, map_neg, AddEquiv.apply_symm_apply]; exact Φ.neg_mem Q.2)
    have hQa₁ : (W⁄F).toAffine.a₁ = W.a₁ := by simp [WeierstrassCurve.baseChange]
    have hQa₃ : (W⁄F).toAffine.a₃ = W.a₃ := by simp [WeierstrassCurve.baseChange]
    rw [yCoord_neg_of_ne_zero W hPQne, yCoord_neg_of_ne_zero (W⁄F).toAffine hQne, hQa₁, hQa₃]
    ring
  rw [h0term, hrest, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- If there is a point `P ∉ Φ` whose Vélu image is not $2$-torsion, then `veluCurve W Φ` has the
same `a₃` coefficient as `W`. -/
theorem veluCurve_a₃ (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x y : F} (h : W.Nonsingular x y)
    (hnot : Affine.Point.equivBaseChangeSelf W (.some x y h) ∉ Φ)
    (hyne : veluImageY W Φ (-(Affine.Point.some x y h)) ≠ veluImageY W Φ (.some x y h)) :
    (Affine.veluCurve W Φ).a₃ = W.a₃ := by
  have h1 := (Affine.equation_iff _ _).mp (nonsingular_veluImage W Φ h hnot).1
  have hneg_ns : W.Nonsingular x (W.negY x y) := (W.nonsingular_neg x y).mpr h
  have hnot_neg : Affine.Point.equivBaseChangeSelf W (.some x (W.negY x y) hneg_ns) ∉ Φ := by
    rw [← Affine.Point.neg_some (h := h), map_neg]
    exact fun hm ↦ hnot (neg_neg (Affine.Point.equivBaseChangeSelf W (.some x y h)) ▸ Φ.neg_mem hm)
  have h2 := (Affine.equation_iff _ _).mp (nonsingular_veluImage W Φ hneg_ns hnot_neg).1
  rw [← Affine.Point.neg_some (h := h), veluImageX_neg, veluImageY_neg W Φ hnot] at h2
  rw [veluCurve_a₁ W Φ, veluCurve_a₂ W Φ] at h1 h2
  have hprod : (veluImageY W Φ (-(Affine.Point.some x y h)) - veluImageY W Φ (.some x y h)) *
      ((Affine.veluCurve W Φ).a₃ - W.a₃) = 0 := by
    rw [veluImageY_neg W Φ hnot]; linear_combination h2 - h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hyne))

/-- Closed-form expression for `(veluCurve W Φ).a₄` from any two points `P₁, P₂ ∉ Φ` with distinct
Vélu $x$-coordinates. -/
theorem veluCurve_a₄_eq (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂)
    (hnot₁ : Affine.Point.equivBaseChangeSelf W (.some x₁ y₁ h₁) ∉ Φ)
    (hnot₂ : Affine.Point.equivBaseChangeSelf W (.some x₂ y₂ h₂) ∉ Φ)
    (ha₃ : (Affine.veluCurve W Φ).a₃ = W.a₃)
    (hxne : veluImageX W Φ (.some x₁ y₁ h₁) ≠ veluImageX W Φ (.some x₂ y₂ h₂)) :
    let X₁ := veluImageX W Φ (.some x₁ y₁ h₁)
    let Y₁ := veluImageY W Φ (.some x₁ y₁ h₁)
    let X₂ := veluImageX W Φ (.some x₂ y₂ h₂)
    let Y₂ := veluImageY W Φ (.some x₂ y₂ h₂)
    (Affine.veluCurve W Φ).a₄ =
      ((Y₁ ^ 2 + W.a₁ * X₁ * Y₁ + W.a₃ * Y₁ - X₁ ^ 3 - W.a₂ * X₁ ^ 2) -
        (Y₂ ^ 2 + W.a₁ * X₂ * Y₂ + W.a₃ * Y₂ - X₂ ^ 3 - W.a₂ * X₂ ^ 2)) / (X₁ - X₂) := by
  intro X₁ Y₁ X₂ Y₂
  have heq₁ := (Affine.equation_iff _ _).mp (nonsingular_veluImage W Φ h₁ hnot₁).1
  have heq₂ := (Affine.equation_iff _ _).mp (nonsingular_veluImage W Φ h₂ hnot₂).1
  rw [veluCurve_a₁ W Φ, veluCurve_a₂ W Φ, ha₃] at heq₁ heq₂
  refine (eq_div_iff (sub_ne_zero.mpr hxne)).mpr ?_
  dsimp only [X₁, Y₁, X₂, Y₂]
  linear_combination heq₂ - heq₁

/-- Closed-form expression for `(veluCurve W Φ).a₆` from `(veluCurve W Φ).a₄` and any point
`P₁ ∉ Φ`. -/
theorem veluCurve_a₆_eq (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (Φ : AddSubgroup (W⁄F).toAffine.Point) [Fintype Φ] {x₁ y₁ : F}
    (h₁ : W.Nonsingular x₁ y₁)
    (hnot₁ : Affine.Point.equivBaseChangeSelf W (.some x₁ y₁ h₁) ∉ Φ)
    (ha₃ : (Affine.veluCurve W Φ).a₃ = W.a₃) :
    let X₁ := veluImageX W Φ (.some x₁ y₁ h₁)
    let Y₁ := veluImageY W Φ (.some x₁ y₁ h₁)
    (Affine.veluCurve W Φ).a₆ =
      (Y₁ ^ 2 + W.a₁ * X₁ * Y₁ + W.a₃ * Y₁ - X₁ ^ 3 - W.a₂ * X₁ ^ 2) -
        (Affine.veluCurve W Φ).a₄ * X₁ := by
  intro X₁ Y₁
  have heq₁ := (Affine.equation_iff _ _).mp (nonsingular_veluImage W Φ h₁ hnot₁).1
  rw [veluCurve_a₁ W Φ, veluCurve_a₂ W Φ, ha₃] at heq₁
  dsimp only [X₁, Y₁]
  linear_combination -heq₁

end VeluCoefficients

/-! ### Section 2: Algebraic-Analytic Identification of the Vélu Quotient on `X1Upper1` -/

section Upper1VeluQuotient

private def zmultiplesEquivFin {G : Type*} [AddCommGroup G] {Q : G} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hord : addOrderOf Q = ℓ) : Fin ℓ ≃ AddSubgroup.zmultiples Q := by
  refine Equiv.ofBijective (fun k : Fin ℓ ↦ ⟨(k : ℕ) • Q, by
    rw [← natCast_zsmul]; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ), rfl⟩⟩) ⟨?_, ?_⟩
  · intro i j hij
    have heq : (i : ℕ) • Q = (j : ℕ) • Q := congrArg Subtype.val hij
    have hstep : ∀ {a b : ℕ}, a ≤ b → b < ℓ → a • Q = b • Q → a = b := fun {a b} hab hb h ↦ by
      have h0 : (b - a) • Q = 0 := by
        have h1 : (b - a + a) • Q = a • Q := by rw [Nat.sub_add_cancel hab]; exact h.symm
        rw [add_nsmul] at h1; exact add_right_cancel (b := a • Q) (by simpa using h1)
      have hdvd : ℓ ∣ b - a := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
      obtain ⟨c, hc⟩ := hdvd
      rcases eq_or_ne c 0 with rfl | hc0
      · omega
      · have : ℓ ≤ b - a := by nlinarith [Nat.pos_of_ne_zero hc0]
        omega
    rcases le_total i.1 j.1 with hle | hle
    · exact Fin.ext (hstep hle j.2 heq)
    · exact Fin.ext (hstep hle i.2 heq.symm).symm
  · rintro ⟨R, hR⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hR
    have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by omega
    have hnn := Int.emod_nonneg m hℓpos.ne'
    refine ⟨⟨(m % (ℓ : ℤ)).toNat, by have := Int.emod_lt_of_pos m hℓpos; omega⟩,
      Subtype.ext ?_⟩
    have hdiv : m = (m / (ℓ : ℤ)) * (ℓ : ℤ) + m % (ℓ : ℤ) := by
      have h := Int.mul_ediv_add_emod m (ℓ : ℤ); linarith
    have hℓQ : (ℓ : ℤ) • Q = 0 := by
      have h := addOrderOf_nsmul_eq_zero Q
      rw [hord] at h; simpa [natCast_zsmul] using h
    change ((m % (ℓ : ℤ)).toNat : ℕ) • Q = m • Q
    rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
    conv_rhs => rw [hdiv, add_zsmul, mul_zsmul, hℓQ, zsmul_zero, zero_add]

/-- The meromorphic cyclic $\ell$-torsion subgroup $\Phi_1 = \langle Q \rangle$ on
`tateCurveUpper1 L ℓ`. -/
def upper1KernelSubgroup {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))] :
    AddSubgroup ((tateCurveUpper1 L ℓ).toAffine⁄
      (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))).toAffine.Point :=
  AddSubgroup.zmultiples
    (Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine (meromorphicPointQ hL hℓ))

theorem upper1KernelSubgroup_eq {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))] :
    upper1KernelSubgroup (L := L) (ℓ := ℓ) hL hℓ = AddSubgroup.zmultiples
      (Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
        (meromorphicPointQ hL hℓ)) := by rfl

/-- Enumeration `Fin ℓ ≃ upper1KernelSubgroup hL hℓ` sending `k ↦ k • Q`. -/
def upper1KernelEquiv {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))] :
    Fin ℓ ≃ upper1KernelSubgroup (L := L) (ℓ := ℓ) hL hℓ :=
  zmultiplesEquivFin (by omega)
    (by rw [AddEquiv.addOrderOf_eq, addOrderOf_meromorphicPointQ hL hℓ])

instance instFintypeUpper1KernelSubgroup {L ℓ : ℕ} (hL : 4 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L] [NeZero ℓ]
    [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))] :
    Fintype (upper1KernelSubgroup (L := L) (ℓ := ℓ) hL hℓ) :=
  Fintype.ofEquiv (Fin ℓ) (upper1KernelEquiv hL hℓ)

private lemma upper1Kernel_tate_specialization {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ) [NeZero L]
    [NeZero ℓ] [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))]
    (hcop : Nat.Coprime ℓ L) (z : ℍ) :
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wz := tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
    let _ : Wz.IsElliptic := by
      obtain ⟨_, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
          (by omega) z)
      simpa [Wz, PointedWeierstrassCurve.tateNormalForm_def] using
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1
    let Φ₁ := upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ
    let Φz : AddSubgroup (Wz.toAffine⁄ℂ).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf Wz.toAffine
        (tatePointQ (L := L) (ℓ := ℓ) (by omega) z))
    let _ : Fintype Φz := Fintype.ofEquiv (Fin ℓ)
      (zmultiplesEquivFin (by omega)
        (by rw [AddEquiv.addOrderOf_eq, addOrderOf_tatePointQ (by omega) hℓ z]))
    ∀ {r : ℕ}, 0 < r → r < L →
      ∃ (hx : veluImageX (tateCurveUpper1 L ℓ).toAffine Φ₁
          (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega)) ∈ RegAt pt)
        (hy : veluImageY (tateCurveUpper1 L ℓ).toAffine Φ₁
          (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega)) ∈ RegAt pt)
        (hb : (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 ≠ 0),
        evalRegAt pt ⟨_, hx⟩ =
          veluImageX Wz.toAffine Φz
            (r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero
              (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb) : Wz.toAffine.Point)) ∧
        evalRegAt pt ⟨_, hy⟩ =
          veluImageY Wz.toAffine Φz
            (r • (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero
              (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb) : Wz.toAffine.Point)) := by
  intro pt Wz _ _ Φ₁ Φz _ r hr0 hrL
  let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) (by omega) z
  obtain ⟨hb, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
    (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
      (by omega) z)
  have hordP_z : addOrderOf (Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1 hb) : Wz.toAffine.Point) = L :=
    (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
      (PointedWeierstrassCurve.tateNormalForm_def _ hb)).symm.trans
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
  have hordQ_z : addOrderOf (tatePointQ (L := L) (ℓ := ℓ) (by omega) z) = ℓ :=
    addOrderOf_tatePointQ (by omega) hℓ z
  have hWval := map_val_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) (by omega) z
  have hWev0 := map_evalRegAt_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) (by omega) z
  have hWev : Wreg.map (evalRegAt pt).toRingHom = Wz := hWev0
  -- Specialize `r • P` and `k • Q` (`1 ≤ k < ℓ`) via `evalRegAt_point_nsmul`
  have h0_mem : (0 : RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)) ∈ RegAt pt :=
    (RegAt pt).zero_mem
  have hP1_val : (Wreg.map (RegAt pt).val.toRingHom).toAffine.Nonsingular 0 0 := by
    rw [hWval]; exact nonsingular_zero_tateCurveUpper1 (by omega)
  have hP1_ev : (Wreg.map (evalRegAt pt).toRingHom).toAffine.Nonsingular
      (evalRegAt pt ⟨0, h0_mem⟩) (evalRegAt pt ⟨0, h0_mem⟩) := by
    rw [hWev, show (⟨0, h0_mem⟩ : RegAt pt) = 0 from rfl, map_zero]
    exact nonsingular_tateNormalForm_zero _ hb
  have hordP_ev : addOrderOf (Affine.Point.some (evalRegAt pt ⟨0, h0_mem⟩)
      (evalRegAt pt ⟨0, h0_mem⟩) hP1_ev) = L := by
    have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (_h : E₁ = E₂) {x₁ y₁ : ℂ}
        (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular 0 0),
        x₁ = 0 → y₁ = 0 →
        addOrderOf (Affine.Point.some x₁ y₁ ha) = addOrderOf (Affine.Point.some 0 0 hb') := by
      rintro E _ rfl _ _ _ _ rfl rfl; rfl
    rw [htr hWev hP1_ev (nonsingular_tateNormalForm_zero _ hb)
      (by simp [show (⟨0, h0_mem⟩ : RegAt pt) = 0 from rfl])
      (by simp [show (⟨0, h0_mem⟩ : RegAt pt) = 0 from rfl])]
    exact hordP_z
  obtain ⟨xr, yr, hxr, hyr, hns_r, hns_rc, hrP_eq, hrPc_eq⟩ :=
    evalRegAt_point_nsmul Wreg h0_mem h0_mem hP1_val hP1_ev hordP_ev hr0 hrL
  have hxQ : xQFunc (L := L) (ℓ := ℓ) (by omega) hℓ ∈ RegAt pt := by
    rw [mem_RegAt, xQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
  have hyQ : yQFunc (L := L) (ℓ := ℓ) (by omega) hℓ ∈ RegAt pt := by
    rw [mem_RegAt, yQFunc_ofQuotient_mk]; exact OnePoint.coe_ne_infty _
  have hevxQ : evalRegAt pt ⟨xQFunc (by omega) hℓ, hxQ⟩ = xQUhp L ℓ (by omega) z := by
    rw [evalRegAt_apply]
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (xQFunc_ofQuotient_mk (L := L) (ℓ := ℓ) (by omega) hℓ z)
  have hevyQ : evalRegAt pt ⟨yQFunc (by omega) hℓ, hyQ⟩ = yQUhp L ℓ (by omega) z := by
    rw [evalRegAt_apply]
    exact RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (yQFunc_ofQuotient_mk (L := L) (ℓ := ℓ) (by omega) hℓ z)
  obtain ⟨hQns_z, hQz_some⟩ := tatePointQ_eq_some (L := L) (ℓ := ℓ) (by omega) hℓ z
  have hQ1_val : (Wreg.map (RegAt pt).val.toRingHom).toAffine.Nonsingular
      (xQFunc (by omega) hℓ) (yQFunc (by omega) hℓ) := by
    rw [hWval]; exact nonsingular_xQFunc_yQFunc (by omega) hℓ
  have hQ1_ev : (Wreg.map (evalRegAt pt).toRingHom).toAffine.Nonsingular
      (evalRegAt pt ⟨xQFunc (by omega) hℓ, hxQ⟩) (evalRegAt pt ⟨yQFunc (by omega) hℓ, hyQ⟩) := by
    rw [hWev, hevxQ, hevyQ]; exact hQns_z
  have hordQ_ev : addOrderOf (Affine.Point.some (evalRegAt pt ⟨xQFunc (by omega) hℓ, hxQ⟩)
      (evalRegAt pt ⟨yQFunc (by omega) hℓ, hyQ⟩) hQ1_ev) = ℓ := by
    have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (_h : E₁ = E₂) {x₁ y₁ x₂ y₂ : ℂ}
        (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular x₂ y₂),
        x₁ = x₂ → y₁ = y₂ →
        addOrderOf (Affine.Point.some x₁ y₁ ha) = addOrderOf (Affine.Point.some x₂ y₂ hb') := by
      rintro E _ rfl _ _ _ _ _ _ rfl rfl; rfl
    rw [htr hWev hQ1_ev hQns_z hevxQ hevyQ, ← hQz_some]
    exact hordQ_z
  -- Transport `r • P` and `k • Q` coordinates back to `tateCurveUpper1` and `Wz`
  let K₁ := RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ)
  have hrP_tate : r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega) =
      Affine.Point.some xr yr (hWval ▸ hns_r) := by
    have htr : ∀ {E₁ E₂ : WeierstrassCurve K₁} (h : E₁ = E₂) {x₁ y₁ x₂ y₂ : K₁}
        (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular x₁ y₁)
        (hc : E₁.toAffine.Nonsingular x₂ y₂),
        r • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₂ y₂ hc →
        r • Affine.Point.some x₁ y₁ hb' = Affine.Point.some x₂ y₂ (h ▸ hc) := by
      rintro E _ rfl _ _ _ _ _ _ _ hA; exact hA
    exact htr hWval hP1_val (nonsingular_zero_tateCurveUpper1 (by omega)) hns_r hrP_eq
  let Pz0 : Wz.toAffine.Point :=
    Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero _ hb)
  have hrPz_tate : r • Pz0 =
      Affine.Point.some (evalRegAt pt ⟨xr, hxr⟩) (evalRegAt pt ⟨yr, hyr⟩) (hWev ▸ hns_rc) := by
    have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) {x₁ y₁ x₃ y₃ : ℂ}
        (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular 0 0)
        (hc : E₁.toAffine.Nonsingular x₃ y₃),
        x₁ = 0 → y₁ = 0 →
        r • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₃ y₃ hc →
        r • Affine.Point.some 0 0 hb' = Affine.Point.some x₃ y₃ (h ▸ hc) := by
      rintro E _ rfl _ _ _ _ _ _ _ rfl rfl hA; exact hA
    exact htr hWev hP1_ev (nonsingular_tateNormalForm_zero _ hb) hns_rc
      (by simp [show (⟨0, h0_mem⟩ : RegAt pt) = 0 from rfl])
      (by simp [show (⟨0, h0_mem⟩ : RegAt pt) = 0 from rfl]) hrPc_eq
  -- Per-`k : Fin ℓ` specialization of the summand in `veluImageX` and `veluImageY`
  have hterm : ∀ k : Fin ℓ,
      let R₁ := (k : ℕ) • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ
      let Rz := (k : ℕ) • tatePointQ (L := L) (ℓ := ℓ) (by omega) z
      ∃ (hxk : Affine.Point.xCoord (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega) + R₁) -
            Affine.Point.xCoord R₁ ∈ RegAt pt)
        (hyk : Affine.Point.yCoord (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega) + R₁) -
            Affine.Point.yCoord R₁ ∈ RegAt pt),
        evalRegAt pt ⟨_, hxk⟩ =
          Affine.Point.xCoord (r • Pz0 + Rz) - Affine.Point.xCoord Rz ∧
        evalRegAt pt ⟨_, hyk⟩ =
          Affine.Point.yCoord (r • Pz0 + Rz) - Affine.Point.yCoord Rz := by
    intro k R₁ Rz
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · have hR1 : R₁ = 0 := by simp [R₁, hk0]
      have hRz : Rz = 0 := by simp [Rz, hk0]
      simp only [hR1, hRz, add_zero, Affine.Point.xCoord_zero, Affine.Point.yCoord_zero, sub_zero,
        hrP_tate, hrPz_tate, Affine.Point.xCoord_some, Affine.Point.yCoord_some]
      exact ⟨hxr, hyr, trivial, trivial⟩
    · obtain ⟨xk, yk, hxk, hyk, hns_k, hns_kc, hkQ_eq, hkQc_eq⟩ :=
        evalRegAt_point_nsmul Wreg hxQ hyQ hQ1_val hQ1_ev hordQ_ev (Nat.pos_of_ne_zero hk0) k.2
      -- Distinct x-coordinates: `r • P_z ≠ ±(k • Q_z)` since `gcd(ℓ, L) = 1`!
      have hxne : evalRegAt pt ⟨xr, hxr⟩ ≠ evalRegAt pt ⟨xk, hxk⟩ := by
        intro heq
        rcases (Affine.Point.X_eq_iff (h₁ := hns_rc) (h₂ := hns_kc)).mp heq with hEq | hNeg
        · have h1 : r • Pz0 = Rz := by
            rw [hrPz_tate]
            have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ}
                (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular x₂ y₂)
                (hc : E₁.toAffine.Nonsingular x₃ y₃),
                x₁ = x₂ → y₁ = y₂ →
                k.1 • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₃ y₃ hc →
                k.1 • Affine.Point.some x₂ y₂ hb' = Affine.Point.some x₃ y₃ (h ▸ hc) := by
              rintro E _ rfl _ _ _ _ _ _ _ _ _ rfl rfl hA; exact hA
            have hRz_s : Rz = Affine.Point.some (evalRegAt pt ⟨xk, hxk⟩) (evalRegAt pt ⟨yk, hyk⟩)
                (hWev0 ▸ hns_kc) := by
              dsimp only [Rz]; rw [hQz_some]
              exact htr hWev0 hQ1_ev hQns_z hns_kc hevxQ hevyQ hkQc_eq
            rw [hRz_s, Affine.Point.some.injEq]
            injection hEq with hx hy
            exact ⟨hx, hy⟩
          have hL0 : L • Rz = 0 := by
            rw [← h1, ← mul_nsmul', mul_comm, mul_nsmul']
            have h := addOrderOf_nsmul_eq_zero Pz0; rw [hordP_z] at h; rw [h, nsmul_zero]
          have hℓ0 : ℓ • Rz = 0 := by
            dsimp only [Rz]
            rw [← mul_nsmul', mul_comm, mul_nsmul']
            have h := addOrderOf_nsmul_eq_zero (tatePointQ (L := L) (ℓ := ℓ) (by omega) z)
            rw [hordQ_z] at h; rw [h, nsmul_zero]
          have hdvd : addOrderOf Rz ∣ Nat.gcd ℓ L :=
            Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hℓ0) (addOrderOf_dvd_of_nsmul_eq_zero hL0)
          rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
          have hRz0 : Rz = 0 := by simpa [hdvd] using addOrderOf_nsmul_eq_zero Rz
          exact nsmul_ne_zero_of_lt_addOrderOf hk0 (by rw [hordQ_z]; exact k.2) hRz0
        · have h1 : r • Pz0 = -Rz := by
            rw [hrPz_tate]
            have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ}
                (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular x₂ y₂)
                (hc : E₁.toAffine.Nonsingular x₃ y₃),
                x₁ = x₂ → y₁ = y₂ →
                k.1 • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₃ y₃ hc →
                k.1 • Affine.Point.some x₂ y₂ hb' = Affine.Point.some x₃ y₃ (h ▸ hc) := by
              rintro E _ rfl _ _ _ _ _ _ _ _ _ rfl rfl hA; exact hA
            have hRz_s : Rz = Affine.Point.some (evalRegAt pt ⟨xk, hxk⟩) (evalRegAt pt ⟨yk, hyk⟩)
                (hWev0 ▸ hns_kc) := by
              dsimp only [Rz]; rw [hQz_some]
              exact htr hWev0 hQ1_ev hQns_z hns_kc hevxQ hevyQ hkQc_eq
            rw [hRz_s, Affine.Point.neg_some, Affine.Point.some.injEq]
            rw [Affine.Point.neg_some] at hNeg
            injection hNeg with hx hy
            exact ⟨hx, by rw [hy, hWev]⟩
          have hL0 : L • Rz = 0 := by
            have : L • (-Rz) = 0 := by
              rw [← h1, ← mul_nsmul', mul_comm, mul_nsmul']
              have h := addOrderOf_nsmul_eq_zero Pz0; rw [hordP_z] at h; rw [h, nsmul_zero]
            have hneg : L • Rz + L • (-Rz) = 0 := by rw [← nsmul_add, add_neg_cancel, nsmul_zero]
            simpa [this] using hneg
          have hℓ0 : ℓ • Rz = 0 := by
            dsimp only [Rz]
            rw [← mul_nsmul', mul_comm, mul_nsmul']
            have h := addOrderOf_nsmul_eq_zero (tatePointQ (L := L) (ℓ := ℓ) (by omega) z)
            rw [hordQ_z] at h; rw [h, nsmul_zero]
          have hdvd : addOrderOf Rz ∣ Nat.gcd ℓ L :=
            Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hℓ0) (addOrderOf_dvd_of_nsmul_eq_zero hL0)
          rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
          have hRz0 : Rz = 0 := by simpa [hdvd] using addOrderOf_nsmul_eq_zero Rz
          exact nsmul_ne_zero_of_lt_addOrderOf hk0 (by rw [hordQ_z]; exact k.2) hRz0
      obtain ⟨xs, ys, hxs, hys, hns_s, hns_sc, hadd_eq, hadd_c⟩ :=
        evalRegAt_point_add_of_x_ne Wreg hxr hyr hxk hyk hns_r hns_k hns_rc hns_kc hxne
      have hR1_s : R₁ = Affine.Point.some xk yk (hWval ▸ hns_k) := by
        have htr : ∀ {E₁ E₂ : WeierstrassCurve K₁} (h : E₁ = E₂) {x₁ y₁ x₂ y₂ : K₁}
            (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular x₁ y₁)
            (hc : E₁.toAffine.Nonsingular x₂ y₂),
            k.1 • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₂ y₂ hc →
            k.1 • Affine.Point.some x₁ y₁ hb' = Affine.Point.some x₂ y₂ (h ▸ hc) := by
          rintro E _ rfl _ _ _ _ _ _ _ hA; exact hA
        exact htr hWval hQ1_val (nonsingular_xQFunc_yQFunc (by omega) hℓ) hns_k hkQ_eq
      have hRz_s : Rz = Affine.Point.some (evalRegAt pt ⟨xk, hxk⟩) (evalRegAt pt ⟨yk, hyk⟩)
          (hWev0 ▸ hns_kc) := by
        have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ}
            (ha : E₁.toAffine.Nonsingular x₁ y₁) (hb' : E₂.toAffine.Nonsingular x₂ y₂)
            (hc : E₁.toAffine.Nonsingular x₃ y₃),
            x₁ = x₂ → y₁ = y₂ →
            k.1 • Affine.Point.some x₁ y₁ ha = Affine.Point.some x₃ y₃ hc →
            k.1 • Affine.Point.some x₂ y₂ hb' = Affine.Point.some x₃ y₃ (h ▸ hc) := by
          rintro E _ rfl _ _ _ _ _ _ _ _ _ rfl rfl hA; exact hA
        dsimp only [Rz]; rw [hQz_some]; exact htr hWev0 hQ1_ev hQns_z hns_kc hevxQ hevyQ hkQc_eq
      have hsum1 : r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega) + R₁ =
          Affine.Point.some xs ys (hWval ▸ hns_s) := by
        rw [hrP_tate, hR1_s]
        have htr : ∀ {E₁ E₂ : WeierstrassCurve K₁} (h : E₁ = E₂) {a b c d e f : K₁}
            (h1 : E₁.toAffine.Nonsingular a b) (h2 : E₁.toAffine.Nonsingular c d)
            (h3 : E₁.toAffine.Nonsingular e f),
            Affine.Point.some a b h1 + Affine.Point.some c d h2 = Affine.Point.some e f h3 →
            Affine.Point.some a b (h ▸ h1) + Affine.Point.some c d (h ▸ h2) =
              Affine.Point.some e f (h ▸ h3) := by
          rintro E _ rfl _ _ _ _ _ _ _ _ _ hA; exact hA
        exact htr hWval hns_r hns_k hns_s hadd_eq
      have hsumz : r • Pz0 + Rz =
          Affine.Point.some (evalRegAt pt ⟨xs, hxs⟩) (evalRegAt pt ⟨ys, hys⟩) (hWev ▸ hns_sc) := by
        rw [hrPz_tate, hRz_s]
        have htr : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) {a b c d e f : ℂ}
            (h1 : E₁.toAffine.Nonsingular a b) (h2 : E₁.toAffine.Nonsingular c d)
            (h3 : E₁.toAffine.Nonsingular e f),
            Affine.Point.some a b h1 + Affine.Point.some c d h2 = Affine.Point.some e f h3 →
            Affine.Point.some a b (h ▸ h1) + Affine.Point.some c d (h ▸ h2) =
              Affine.Point.some e f (h ▸ h3) := by
          rintro E _ rfl _ _ _ _ _ _ _ _ _ hA; exact hA
        exact htr hWev hns_rc hns_kc hns_sc hadd_c
      rw [hsum1, hR1_s, hsumz, hRz_s]
      simp only [Affine.Point.xCoord_some, Affine.Point.yCoord_some]
      refine ⟨(RegAt pt).sub_mem hxs hxk, (RegAt pt).sub_mem hys hyk, ?_, ?_⟩
      · exact map_sub (evalRegAt pt) ⟨xs, hxs⟩ ⟨xk, hxk⟩
      · exact map_sub (evalRegAt pt) ⟨ys, hys⟩ ⟨yk, hyk⟩
  choose hxk hyk hevxk hevyk using hterm
  -- Reindex `veluImageX/Y` over `Fin ℓ` on both sides
  have hsumX1 : veluImageX (tateCurveUpper1 L ℓ).toAffine Φ₁
      (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega)) =
      ∑ k : Fin ℓ, (Affine.Point.xCoord
          (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega) +
            (k : ℕ) • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ) -
        Affine.Point.xCoord ((k : ℕ) • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ)) := by
    rw [veluImageX_eq_sum]
    refine (Fintype.sum_equiv (upper1KernelEquiv (by omega) hℓ) _ _ fun k ↦ ?_).symm
    have heq : (upper1KernelEquiv (L := L) (ℓ := ℓ) (by omega) hℓ k).1 =
        Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
          ((k : ℕ) • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ) := by
      change (k : ℕ) • Affine.Point.equivBaseChangeSelf _ _ = _
      exact (map_nsmul _ _ _).symm
    rw [heq, AddEquiv.symm_apply_apply]
    have hxc : ∀ P : (tateCurveUpper1 L ℓ).toAffine.Point,
        Affine.Point.xCoord (Affine.Point.equivBaseChangeSelf _ P) = Affine.Point.xCoord P := by
      intro P; cases P <;> simp
    rw [hxc]
  have hsumY1 : veluImageY (tateCurveUpper1 L ℓ).toAffine Φ₁
      (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega)) =
      ∑ k : Fin ℓ, (Affine.Point.yCoord
          (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega) +
            (k : ℕ) • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ) -
        Affine.Point.yCoord ((k : ℕ) • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ)) := by
    rw [veluImageY_eq_sum]
    refine (Fintype.sum_equiv (upper1KernelEquiv (by omega) hℓ) _ _ fun k ↦ ?_).symm
    have heq : (upper1KernelEquiv (L := L) (ℓ := ℓ) (by omega) hℓ k).1 =
        Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
          ((k : ℕ) • meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ) := by
      change (k : ℕ) • Affine.Point.equivBaseChangeSelf _ _ = _
      exact (map_nsmul _ _ _).symm
    rw [heq, AddEquiv.symm_apply_apply]
    have hyc : ∀ P : (tateCurveUpper1 L ℓ).toAffine.Point,
        Affine.Point.yCoord (Affine.Point.equivBaseChangeSelf _ P) = Affine.Point.yCoord P := by
      intro P; cases P <;> simp
    rw [hyc]
  let eZ : Fin ℓ ≃ Φz := zmultiplesEquivFin (by omega)
    (by rw [AddEquiv.addOrderOf_eq, addOrderOf_tatePointQ (by omega) hℓ z])
  have hsumXz : veluImageX Wz.toAffine Φz (r • Pz0) =
      ∑ k : Fin ℓ, (Affine.Point.xCoord
          (r • Pz0 + (k : ℕ) • tatePointQ (L := L) (ℓ := ℓ) (by omega) z) -
        Affine.Point.xCoord ((k : ℕ) • tatePointQ (L := L) (ℓ := ℓ) (by omega) z)) := by
    rw [veluImageX_eq_sum]
    refine (Fintype.sum_equiv eZ _ _ fun k ↦ ?_).symm
    have heq : (eZ k).1 = Affine.Point.equivBaseChangeSelf Wz.toAffine
        ((k : ℕ) • tatePointQ (L := L) (ℓ := ℓ) (by omega) z) := (map_nsmul _ _ _).symm
    rw [heq, AddEquiv.symm_apply_apply]
    have hxc : ∀ P : Wz.toAffine.Point,
        Affine.Point.xCoord (Affine.Point.equivBaseChangeSelf _ P) = Affine.Point.xCoord P := by
      intro P; cases P <;> simp
    rw [hxc]
  have hsumYz : veluImageY Wz.toAffine Φz (r • Pz0) =
      ∑ k : Fin ℓ, (Affine.Point.yCoord
          (r • Pz0 + (k : ℕ) • tatePointQ (L := L) (ℓ := ℓ) (by omega) z) -
        Affine.Point.yCoord ((k : ℕ) • tatePointQ (L := L) (ℓ := ℓ) (by omega) z)) := by
    rw [veluImageY_eq_sum]
    refine (Fintype.sum_equiv eZ _ _ fun k ↦ ?_).symm
    have heq : (eZ k).1 = Affine.Point.equivBaseChangeSelf Wz.toAffine
        ((k : ℕ) • tatePointQ (L := L) (ℓ := ℓ) (by omega) z) := (map_nsmul _ _ _).symm
    rw [heq, AddEquiv.symm_apply_apply]
    have hyc : ∀ P : Wz.toAffine.Point,
        Affine.Point.yCoord (Affine.Point.equivBaseChangeSelf _ P) = Affine.Point.yCoord P := by
      intro P; cases P <;> simp
    rw [hyc]
  have hx_mem : veluImageX (tateCurveUpper1 L ℓ).toAffine Φ₁
      (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega)) ∈ RegAt pt := by
    rw [hsumX1]; exact (RegAt pt).sum_mem fun k _ ↦ hxk k
  have hy_mem : veluImageY (tateCurveUpper1 L ℓ).toAffine Φ₁
      (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega)) ∈ RegAt pt := by
    rw [hsumY1]; exact (RegAt pt).sum_mem fun k _ ↦ hyk k
  refine ⟨hx_mem, hy_mem, hb, ?_, ?_⟩
  · have hsub : (⟨_, hx_mem⟩ : RegAt pt) = ∑ k : Fin ℓ, ⟨_, hxk k⟩ :=
      Subtype.ext (hsumX1.trans (by change _ = (RegAt pt).val _; rw [map_sum]; rfl))
    rw [hsub, map_sum, hsumXz]
    exact Finset.sum_congr rfl fun k _ ↦ hevxk k
  · have hsub : (⟨_, hy_mem⟩ : RegAt pt) = ∑ k : Fin ℓ, ⟨_, hyk k⟩ :=
      Subtype.ext (hsumY1.trans (by change _ = (RegAt pt).val _; rw [map_sum]; rfl))
    rw [hsub, map_sum, hsumYz]
    exact Finset.sum_congr rfl fun k _ ↦ hevyk k

/-- For $L \ge 5$, $\ell \ge 2$, $\gcd(\ell, L) = 1$, every multiple $r \cdot P$ ($0 < r < L$)
of `meromorphicPointP` lies outside `upper1KernelSubgroup`. -/
theorem nsmul_meromorphicPointP_notMem_upper1Kernel {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))]
    (hcop : Nat.Coprime ℓ L) {r : ℕ} (hr0 : 0 < r) (hrL : r < L) :
    Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
      (r • meromorphicPointP (L := L) (ℓ := ℓ) (by omega)) ∉
      upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ := by
  intro hmem
  have : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  let W₁ := tateCurveUpper1 L ℓ
  let P₁ := meromorphicPointP (L := L) (ℓ := ℓ) (by omega)
  have hL0 : L • (r • P₁) = 0 := by
    rw [← mul_nsmul', mul_comm, mul_nsmul']
    have h := addOrderOf_nsmul_eq_zero P₁
    rw [addOrderOf_meromorphicPointP (L := L) (ℓ := ℓ) (by omega)] at h
    rw [h, nsmul_zero]
  have hℓ0 : ℓ • (r • P₁) = 0 := by
    obtain ⟨k, hk⟩ := (upper1KernelEquiv (by omega) hℓ).surjective ⟨_, hmem⟩
    have h1 : Affine.Point.equivBaseChangeSelf W₁.toAffine (r • P₁) =
        (k : ℕ) • Affine.Point.equivBaseChangeSelf W₁.toAffine
          (meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ) :=
      (congrArg Subtype.val hk).symm
    apply (Affine.Point.equivBaseChangeSelf W₁.toAffine).injective
    rw [map_nsmul, map_zero, h1, ← mul_nsmul', mul_comm, mul_nsmul', ← map_nsmul]
    have h := addOrderOf_nsmul_eq_zero (meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ)
    rw [addOrderOf_meromorphicPointQ (L := L) (ℓ := ℓ) (by omega) hℓ] at h
    rw [h, map_zero, nsmul_zero]
  have hdvd : addOrderOf (r • P₁) ∣ Nat.gcd ℓ L :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hℓ0) (addOrderOf_dvd_of_nsmul_eq_zero hL0)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  have h0 : r • P₁ = 0 := by simpa [hdvd] using addOrderOf_nsmul_eq_zero (r • P₁)
  exact nsmul_ne_zero_of_lt_addOrderOf hr0.ne'
    (by rw [addOrderOf_meromorphicPointP (L := L) (ℓ := ℓ) (by omega)]; exact hrL) h0

/-- For $L \ge 5$, $\ell \ge 2$, $\gcd(\ell, L) = 1$, the point $(0, 0)$ lies outside
`upper1KernelSubgroup`. -/
theorem meromorphicPointP_notMem_upper1Kernel {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : 2 ≤ ℓ)
    [NeZero L] [NeZero ℓ] [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))]
    (hcop : Nat.Coprime ℓ L) :
    Affine.Point.equivBaseChangeSelf (tateCurveUpper1 L ℓ).toAffine
      (.some 0 0 (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))) ∉
      upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ := by
  simpa [meromorphicPointP_eq] using
    nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ hcop (r := 1) (by omega) (by omega)

private theorem map_tateCoeffA {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a₁ a₂ a₄ x y Ψ₃ ψ2inv : R) :
    f (Ψ₃ * ψ2inv ^ 3 * (a₁ + 2 * ((a₄ + 2 * x * a₂ - y * a₁ + 3 * x ^ 2) * ψ2inv))) =
      f Ψ₃ * f ψ2inv ^ 3 *
        (f a₁ + 2 * ((f a₄ + 2 * f x * f a₂ - f y * f a₁ + 3 * f x ^ 2) * f ψ2inv)) := by
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]

private theorem map_tateCoeffB {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Ψ₃ ψ2inv : R) : f (Ψ₃ ^ 3 * ψ2inv ^ 8) = f Ψ₃ ^ 3 * f ψ2inv ^ 8 := by
  simp only [map_mul, map_pow]

private theorem tateNormalFormCoeffs_at_pt_of_regModel {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] [ConnectedSpace X]
    (pt : X)
    (V₁ : WeierstrassCurve (RiemannSurface.MeromorphicFunction X))
    (Vz : WeierstrassCurve ℂ) (Vreg : WeierstrassCurve (RegAt pt)) (X₁r Y₁r : RegAt pt)
    (hns₁ : V₁.toAffine.Nonsingular X₁r.1 Y₁r.1)
    (hnsz : Vz.toAffine.Nonsingular (evalRegAt pt X₁r) (evalRegAt pt Y₁r))
    (hVval : Vreg.map (RegAt pt).val.toRingHom = V₁)
    (hVev : Vreg.map (evalRegAt pt).toRingHom = Vz)
    (hψ2_ne : Vz.ψ₂.evalEval (evalRegAt pt X₁r) (evalRegAt pt Y₁r) ≠ 0) :
    (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨V₁, .some X₁r.1 Y₁r.1 hns₁⟩).1 pt =
      ((PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Vz, .some (evalRegAt pt X₁r) (evalRegAt pt Y₁r) hnsz⟩).1 : OnePoint ℂ) ∧
    (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨V₁, .some X₁r.1 Y₁r.1 hns₁⟩).2 pt =
      ((PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Vz, .some (evalRegAt pt X₁r) (evalRegAt pt Y₁r) hnsz⟩).2 : OnePoint ℂ) := by
  let ψ2r : RegAt pt := Vreg.ψ₂.evalEval X₁r Y₁r
  let Ψ3r : RegAt pt := Vreg.Ψ₃.eval X₁r
  let fv : RegAt pt →+* RiemannSurface.MeromorphicFunction X := (RegAt pt).val.toRingHom
  let fe : RegAt pt →+* ℂ := (evalRegAt pt).toRingHom
  have hψ2_val : fv ψ2r = V₁.ψ₂.evalEval X₁r.1 Y₁r.1 := by
    have h := Polynomial.map_mapRingHom_evalEval fv Vreg.ψ₂ X₁r Y₁r
    rw [← WeierstrassCurve.map_ψ₂, hVval] at h
    exact h.symm
  have hψ2_ev : fe ψ2r = Vz.ψ₂.evalEval (fe X₁r) (fe Y₁r) := by
    have h := Polynomial.map_mapRingHom_evalEval fe Vreg.ψ₂ X₁r Y₁r
    rw [← WeierstrassCurve.map_ψ₂, hVev] at h
    exact h.symm
  have hΨ3_val : fv Ψ3r = V₁.Ψ₃.eval X₁r.1 := by
    have h := Polynomial.eval_map_apply (f := fv) (x := X₁r) (p := Vreg.Ψ₃)
    rw [← WeierstrassCurve.map_Ψ₃, hVval] at h
    exact h.symm
  have hΨ3_ev : fe Ψ3r = Vz.Ψ₃.eval (fe X₁r) := by
    have h := Polynomial.eval_map_apply (f := fe) (x := X₁r) (p := Vreg.Ψ₃)
    rw [← WeierstrassCurve.map_Ψ₃, hVev] at h
    exact h.symm
  obtain ⟨uψ2, huψ2⟩ := (isUnit_RegAt_iff pt ψ2r).mpr (by change fe ψ2r ≠ 0; rwa [hψ2_ev])
  let ψ2inv : RegAt pt := (uψ2⁻¹ : (RegAt pt)ˣ)
  have hψ2_mul : ψ2r * ψ2inv = 1 := by
    change ψ2r * (uψ2⁻¹ : (RegAt pt)ˣ) = 1
    rw [← huψ2]; exact Units.mul_inv uψ2
  have hψ2inv_val : fv ψ2inv = (fv ψ2r)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, hψ2_mul, map_one])
  have hψ2inv_ev : fe ψ2inv = (fe ψ2r)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, hψ2_mul, map_one])
  let aReg : RegAt pt := Ψ3r * ψ2inv ^ 3 *
    (Vreg.a₁ + 2 * ((Vreg.a₄ + 2 * X₁r * Vreg.a₂ - Y₁r * Vreg.a₁ + 3 * X₁r ^ 2) * ψ2inv))
  let bReg : RegAt pt := Ψ3r ^ 3 * ψ2inv ^ 8
  have h1v : fv Vreg.a₁ = V₁.a₁ := congrArg WeierstrassCurve.a₁ hVval
  have h2v : fv Vreg.a₂ = V₁.a₂ := congrArg WeierstrassCurve.a₂ hVval
  have h4v : fv Vreg.a₄ = V₁.a₄ := congrArg WeierstrassCurve.a₄ hVval
  have h1e : fe Vreg.a₁ = Vz.a₁ := congrArg WeierstrassCurve.a₁ hVev
  have h2e : fe Vreg.a₂ = Vz.a₂ := congrArg WeierstrassCurve.a₂ hVev
  have h4e : fe Vreg.a₄ = Vz.a₄ := congrArg WeierstrassCurve.a₄ hVev
  have hX1v : fv X₁r = X₁r.1 := rfl
  have hY1v : fv Y₁r = Y₁r.1 := rfl
  have hX1e : fe X₁r = evalRegAt pt X₁r := rfl
  have hY1e : fe Y₁r = evalRegAt pt Y₁r := rfl
  have haReg_val : aReg.1 =
      (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨V₁, .some X₁r.1 Y₁r.1 hns₁⟩).1 := by
    rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    change fv (Ψ3r * ψ2inv ^ 3 *
      (Vreg.a₁ + 2 * ((Vreg.a₄ + 2 * X₁r * Vreg.a₂ - Y₁r * Vreg.a₁ + 3 * X₁r ^ 2) * ψ2inv))) = _
    rw [map_tateCoeffA fv, h1v, h2v, h4v, hΨ3_val, hψ2inv_val, hψ2_val, hX1v, hY1v]
  have hbReg_val : bReg.1 =
      (PointedWeierstrassCurve.tateNormalFormCoeffs ⟨V₁, .some X₁r.1 Y₁r.1 hns₁⟩).2 := by
    rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    change fv (Ψ3r ^ 3 * ψ2inv ^ 8) = _
    rw [map_tateCoeffB fv, hΨ3_val, hψ2inv_val, hψ2_val]
  have haReg_ev : evalRegAt pt aReg = (PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Vz, .some (evalRegAt pt X₁r) (evalRegAt pt Y₁r) hnsz⟩).1 := by
    rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    change fe (Ψ3r * ψ2inv ^ 3 *
      (Vreg.a₁ + 2 * ((Vreg.a₄ + 2 * X₁r * Vreg.a₂ - Y₁r * Vreg.a₁ + 3 * X₁r ^ 2) * ψ2inv))) = _
    rw [map_tateCoeffA fe, h1e, h2e, h4e, hΨ3_ev, hψ2inv_ev, hψ2_ev, hX1e, hY1e]
  have hbReg_ev : evalRegAt pt bReg = (PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Vz, .some (evalRegAt pt X₁r) (evalRegAt pt Y₁r) hnsz⟩).2 := by
    rw [PointedWeierstrassCurve.tateNormalFormCoeffs_mk_some]
    change fe (Ψ3r ^ 3 * ψ2inv ^ 8) = _
    rw [map_tateCoeffB fe, hΨ3_ev, hψ2inv_ev, hψ2_ev, hX1e, hY1e]
  exact ⟨(congrArg (fun f : RiemannSurface.MeromorphicFunction X ↦ f pt) haReg_val).symm.trans
      ((coe_evalRegAt pt aReg).symm.trans (congrArg (fun c : ℂ ↦ (c : OnePoint ℂ)) haReg_ev)),
    (congrArg (fun f : RiemannSurface.MeromorphicFunction X ↦ f pt) hbReg_val).symm.trans
      ((coe_evalRegAt pt bReg).symm.trans (congrArg (fun c : ℂ ↦ (c : OnePoint ℂ)) hbReg_ev))⟩

private theorem tateModel_veluQuotient_at {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero ℓ] (hcop : Nat.Coprime ℓ L) (z : ℍ)
    (hb : (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2 ≠ 0)
    [Fintype (AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf
      (tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
        (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2).toAffine
      (tatePointQ (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) z)))] :
    let Wz := tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
    let Φz : AddSubgroup (Wz.toAffine⁄ℂ).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf Wz.toAffine
        (tatePointQ (L := L) (ℓ := ℓ) (Nat.le_of_succ_le hL) z))
    let Pz : Wz.toAffine.Point :=
      Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero _ hb)
    have hWz_ell : Wz.IsElliptic := by
      obtain ⟨_, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
          (Nat.le_of_succ_le hL) z)
      simpa [Wz, PointedWeierstrassCurve.tateNormalForm_def] using
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1
    ∃ (hPz_not1 : Affine.Point.equivBaseChangeSelf Wz.toAffine Pz ∉ Φz)
      (_ : Affine.Point.equivBaseChangeSelf Wz.toAffine (2 • Pz) ∉ Φz)
      (x2z y2z : ℂ) (hns2z : Wz.toAffine.Nonsingular x2z y2z)
      (_ : 2 • Pz = .some x2z y2z hns2z),
      veluImageY Wz.toAffine Φz (-Pz) ≠ veluImageY Wz.toAffine Φz Pz ∧
      veluImageX Wz.toAffine Φz Pz ≠ veluImageX Wz.toAffine Φz (2 • Pz) ∧
      (Affine.veluCurve Wz.toAffine Φz).a₃ = Wz.a₃ ∧
      (Affine.veluCurve Wz.toAffine Φz).ψ₂.evalEval
        (veluImageX Wz.toAffine Φz Pz) (veluImageY Wz.toAffine Φz Pz) ≠ 0 ∧
      PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve Wz.toAffine Φz,
          .some (veluImageX Wz.toAffine Φz Pz) (veluImageY Wz.toAffine Φz Pz)
            (nonsingular_veluImage Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb)
              hPz_not1)⟩ =
        ((heckeDivEll ℓ z).pointedWeierstrassCurve L).tateNormalFormCoeffs := by
  intro Wz Φz Pz hWz_ell
  let eΦz : Fin ℓ ≃ Φz := zmultiplesEquivFin hℓ.pos
    (by rw [AddEquiv.addOrderOf_eq, addOrderOf_tatePointQ (by omega) hℓ.two_le z])
  have hordPz : addOrderOf Pz = L := by
    obtain ⟨_, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
      (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
        (by omega) z)
    exact (congrArg (fun X : PointedWeierstrassCurve ℂ ↦ addOrderOf X.point)
      (PointedWeierstrassCurve.tateNormalForm_def _ hb)).symm.trans
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).2
  have hPz_not (r : ℕ) (hr0 : 0 < r) (hrL : r < L) :
      Affine.Point.equivBaseChangeSelf Wz.toAffine (r • Pz) ∉ Φz := by
    intro hmem
    have hL0 : L • (r • Pz) = 0 := by
      rw [← mul_nsmul', mul_comm, mul_nsmul']
      have h := addOrderOf_nsmul_eq_zero Pz; rw [hordPz] at h; rw [h, nsmul_zero]
    have hℓ0 : ℓ • (r • Pz) = 0 := by
      obtain ⟨k, hk⟩ := eΦz.surjective ⟨_, hmem⟩
      have h1 : Affine.Point.equivBaseChangeSelf Wz.toAffine (r • Pz) =
          (k : ℕ) • Affine.Point.equivBaseChangeSelf Wz.toAffine
            (tatePointQ (L := L) (ℓ := ℓ) (by omega) z) := (congrArg Subtype.val hk).symm
      apply (Affine.Point.equivBaseChangeSelf Wz.toAffine).injective
      rw [map_nsmul, map_zero, h1, ← mul_nsmul', mul_comm, mul_nsmul', ← map_nsmul]
      have h := addOrderOf_nsmul_eq_zero (tatePointQ (L := L) (ℓ := ℓ) (by omega) z)
      rw [addOrderOf_tatePointQ (by omega) hℓ.two_le z] at h
      rw [h, map_zero, nsmul_zero]
    have hdvd : addOrderOf (r • Pz) ∣ Nat.gcd ℓ L :=
      Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hℓ0) (addOrderOf_dvd_of_nsmul_eq_zero hL0)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
    have h0 : r • Pz = 0 := by simpa [hdvd] using addOrderOf_nsmul_eq_zero (r • Pz)
    exact nsmul_ne_zero_of_lt_addOrderOf hr0.ne' (by rw [hordPz]; exact hrL) h0
  have hPz_not1 : Affine.Point.equivBaseChangeSelf Wz.toAffine Pz ∉ Φz := by
    simpa using hPz_not 1 (by omega) (by omega)
  have hPz_not2 : Affine.Point.equivBaseChangeSelf Wz.toAffine (2 • Pz) ∉ Φz :=
    hPz_not 2 (by omega) (by omega)
  have h2Pz_ne : (2 : ℕ) • Pz ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega)
    (by rw [hordPz]; omega)
  obtain ⟨x2z, y2z, hns2z, h2Pz_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2Pz_ne
  set φz := Affine.veluIsogeny Wz.toAffine Φz
  have hφz_ne (r : ℕ) (hr0 : 0 < r) (hrL : r < L) : r • φz.toPointHom Pz ≠ 0 := by
    rw [← map_nsmul, ne_eq, ← Isogeny.mem_ker_iff_toPointHom_eq_zero, Affine.ker_veluIsogeny]
    exact hPz_not r hr0 hrL
  have hφz_some1 : φz.toPointHom Pz =
      .some (veluImageX Wz.toAffine Φz Pz) (veluImageY Wz.toAffine Φz Pz)
        (nonsingular_veluImage Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb) hPz_not1) :=
    veluIsogeny_toPointHom_some Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb) hPz_not1
  have hφz_some2 : 2 • φz.toPointHom Pz =
      .some (veluImageX Wz.toAffine Φz (2 • Pz)) (veluImageY Wz.toAffine Φz (2 • Pz))
        (h2Pz_eq ▸ nonsingular_veluImage Wz.toAffine Φz hns2z (h2Pz_eq ▸ hPz_not2)) := by
    have htr : ∀ {Q : Wz.toAffine.Point} (hQ : Q = .some x2z y2z hns2z)
        (hnot : Affine.Point.equivBaseChangeSelf Wz.toAffine Q ∉ Φz),
        φz.toPointHom Q = .some (veluImageX Wz.toAffine Φz Q) (veluImageY Wz.toAffine Φz Q)
          (hQ ▸ nonsingular_veluImage Wz.toAffine Φz hns2z (hQ ▸ hnot)) := by
      rintro _ rfl hnot; exact veluIsogeny_toPointHom_some Wz.toAffine Φz hns2z hnot
    rw [← map_nsmul]; exact htr h2Pz_eq hPz_not2
  have hneg_ns : Wz.toAffine.Nonsingular 0 (Wz.toAffine.negY 0 0) :=
    (Wz.toAffine.nonsingular_neg 0 0).mpr (nonsingular_tateNormalForm_zero _ hb)
  have hneg_eq_pt : -Pz = Affine.Point.some 0 (Wz.toAffine.negY 0 0) hneg_ns :=
    Affine.Point.neg_some (nonsingular_tateNormalForm_zero _ hb)
  have hnot_neg : Affine.Point.equivBaseChangeSelf Wz.toAffine
      (.some 0 (Wz.toAffine.negY 0 0) hneg_ns) ∉ Φz := by
    rw [← hneg_eq_pt, map_neg]
    exact fun hm ↦ hPz_not1
      (neg_neg (Affine.Point.equivBaseChangeSelf Wz.toAffine Pz) ▸ Φz.neg_mem hm)
  have hφz_neg : -(φz.toPointHom Pz) =
      .some (veluImageX Wz.toAffine Φz (-Pz)) (veluImageY Wz.toAffine Φz (-Pz))
        (hneg_eq_pt ▸ nonsingular_veluImage Wz.toAffine Φz hneg_ns hnot_neg) := by
    rw [← map_neg]
    calc φz.toPointHom (-Pz)
        = φz.toPointHom (.some 0 (Wz.toAffine.negY 0 0) hneg_ns) := congrArg _ hneg_eq_pt
      _ = .some (veluImageX Wz.toAffine Φz (.some 0 (Wz.toAffine.negY 0 0) hneg_ns))
            (veluImageY Wz.toAffine Φz (.some 0 (Wz.toAffine.negY 0 0) hneg_ns))
            (nonsingular_veluImage Wz.toAffine Φz hneg_ns hnot_neg) :=
          veluIsogeny_toPointHom_some Wz.toAffine Φz hneg_ns hnot_neg
      _ = _ := by
          rw [Affine.Point.some.injEq]
          exact ⟨congrArg (veluImageX Wz.toAffine Φz) hneg_eq_pt.symm,
            congrArg (veluImageY Wz.toAffine Φz) hneg_eq_pt.symm⟩
  have hYz_ne : veluImageY Wz.toAffine Φz (-Pz) ≠ veluImageY Wz.toAffine Φz Pz := by
    intro heq
    have hneg_eq : -(φz.toPointHom Pz) = φz.toPointHom Pz := by
      rw [hφz_neg, hφz_some1, Affine.Point.some.injEq]
      exact ⟨veluImageX_neg Wz.toAffine Φz Pz, heq⟩
    have h20 : 2 • φz.toPointHom Pz = 0 := by
      rw [two_nsmul]; calc φz.toPointHom Pz + φz.toPointHom Pz
          = -(φz.toPointHom Pz) + φz.toPointHom Pz := by rw [hneg_eq]
        _ = 0 := neg_add_cancel _
    exact hφz_ne 2 (by omega) (by omega) h20
  have hXz_ne : veluImageX Wz.toAffine Φz Pz ≠ veluImageX Wz.toAffine Φz (2 • Pz) := by
    intro heq
    have hns1 := nonsingular_veluImage Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb)
      hPz_not1
    have hns2 := h2Pz_eq ▸ nonsingular_veluImage Wz.toAffine Φz hns2z (h2Pz_eq ▸ hPz_not2)
    rcases (Affine.Point.X_eq_iff (h₁ := hns1) (h₂ := hns2)).mp heq with hEq | hNeg
    · rw [← hφz_some1, ← hφz_some2] at hEq
      have h10 : 1 • φz.toPointHom Pz = 0 := by
        rw [one_nsmul]; apply add_right_cancel (b := φz.toPointHom Pz)
        rw [zero_add, ← two_nsmul]; exact hEq.symm
      exact hφz_ne 1 (by omega) (by omega) h10
    · rw [← hφz_some1, ← hφz_some2] at hNeg
      have h30 : 3 • φz.toPointHom Pz = 0 := by
        conv_lhs => rw [show (3 : ℕ) = 1 + 2 by norm_num, add_nsmul, one_nsmul]; lhs; rw [hNeg]
        exact neg_add_cancel _
      exact hφz_ne 3 (by omega) (by omega) h30
  have ha3_z : (Affine.veluCurve Wz.toAffine Φz).a₃ = Wz.a₃ :=
    veluCurve_a₃ Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb) hPz_not1 hYz_ne
  have hψ2_ne : (Affine.veluCurve Wz.toAffine Φz).ψ₂.evalEval
      (veluImageX Wz.toAffine Φz Pz) (veluImageY Wz.toAffine Φz Pz) ≠ 0 :=
    (WeierstrassCurve.evalEval_ψ₂_eq_zero_iff_nsmul_eq_zero _
      (nonsingular_veluImage Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb)
        hPz_not1)).not.mpr (by rw [← hφz_some1]; exact hφz_ne 2 (by omega) (by omega))
  have hcoeff_z : PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Affine.veluCurve Wz.toAffine Φz, φz.toPointHom Pz⟩ =
      ((heckeDivEll ℓ z).pointedWeierstrassCurve L).tateNormalFormCoeffs := by
    have hV := tateVarChange_smul_curve (L := L) (by omega) z
    have hP1 : Pz = Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hV)
        ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve
          (tateVarChange (by omega) z)).symm
            (z.periodPair.weierstrassPoint (1 / (L : ℂ)))) := by
      obtain ⟨hb0, hsm⟩ := tateVarChange_smul_pointed (L := L) (by omega) z
      conv_lhs at hsm => rw [UpperHalfPlane.pointedWeierstrassCurve_def]
      rw [PointedWeierstrassCurve.tateNormalForm_def] at hsm
      have hpt_of_eq : ∀ {X Y : PointedWeierstrassCurve ℂ} (h : X = Y),
          Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point)
            (congrArg PointedWeierstrassCurve.curve h)) X.point = Y.point := by
        rintro X _ rfl; rfl
      exact (hpt_of_eq hsm).symm
    refine tateNormalFormCoeffs_veluQuotient (by omega) z (tateVarChange (by omega) z) hV Pz
      hP1 Φz fun Q ↦ ?_
    have htr : ∀ (m : ℤ), Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hV)
        ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve
          (tateVarChange (by omega) z)).symm
            (m • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)))) =
        m • tatePointQ (L := L) (ℓ := ℓ) (by omega) z := fun m ↦ by
      rw [tatePointQ_eq, ← Affine.Point.coe_addEquivVariableChange_symm, map_zsmul]
      have hc : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (h : E₁ = E₂) (R : E₁.toAffine.Point),
          Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) (m • R) =
            m • Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) h) R := by
        rintro E _ rfl R; rfl
      exact hc hV _
    have hinj : Function.Injective (fun R : z.periodPair.weierstrassCurve.toAffine.Point ↦
        Affine.Point.equivBaseChangeSelf Wz.toAffine
          (Equiv.cast (congrArg (fun E : WeierstrassCurve ℂ ↦ E.toAffine.Point) hV)
            ((Affine.Point.equivVariableChange z.periodPair.weierstrassCurve
              (tateVarChange (by omega) z)).symm R))) :=
      (Affine.Point.equivBaseChangeSelf Wz.toAffine).injective.comp
        ((Equiv.cast _).injective.comp (Affine.Point.equivVariableChange _ _).symm.injective)
    simp only [Φz, AddSubgroup.mem_zmultiples_iff, heckeKernelSubgroup_eq]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hEq : m • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)) = Q := hinj (by
        dsimp only; rw [htr m, map_zsmul, hm])
      rw [← map_zsmul, hEq]
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hEq : m • z.periodPair.weierstrassPoint ((z : ℂ) / (ℓ : ℂ)) = Q :=
        (Affine.Point.equivBaseChangeSelf _).injective (by rw [map_zsmul]; exact hm)
      rw [← hEq, htr m, map_zsmul]
  exact ⟨hPz_not1, hPz_not2, x2z, y2z, hns2z, h2Pz_eq, hYz_ne, hXz_ne, ha3_z, hψ2_ne,
    by rwa [← hφz_some1]⟩

/-- **Algebraic-analytic Vélu quotient identification on `X1Upper1 L ℓ`**: the Tate normal form
coefficients of the algebraic Vélu quotient of `tateCurveUpper1 L ℓ` by `upper1KernelSubgroup`
at the Vélu image of $(0, 0)$ equal `comapUpper1ToUpper0 (heckeComap₂ (tateA L))` and
`comapUpper1ToUpper0 (heckeComap₂ (tateB L))`. -/
theorem tateNormalFormCoeffs_veluQuotient_upper1 {L ℓ : ℕ} (hL : 5 ≤ L) (hℓ : Nat.Prime ℓ)
    [NeZero L] [NeZero ℓ] [DecidableEq (RiemannSurface.MeromorphicFunction (X1Upper1 L ℓ))]
    (hcop : Nat.Coprime ℓ L) :
    let _ : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
    let Φ₁ := upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ.two_le
    let P₀ : (tateCurveUpper1 L ℓ).toAffine.Point :=
      .some 0 0 (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
    PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨Affine.veluCurve (tateCurveUpper1 L ℓ).toAffine Φ₁,
        .some (veluImageX (tateCurveUpper1 L ℓ).toAffine Φ₁ P₀)
          (veluImageY (tateCurveUpper1 L ℓ).toAffine Φ₁ P₀)
          (nonsingular_veluImage (tateCurveUpper1 L ℓ).toAffine Φ₁
            (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
            (meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop))⟩ =
    (comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateA L)),
      comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateB L))) := by
  have : (tateCurveUpper1 L ℓ).IsElliptic := isElliptic_tateCurveUpper1 (by omega)
  let W₁ := tateCurveUpper1 L ℓ
  let Φ₁ := upper1KernelSubgroup (L := L) (ℓ := ℓ) (by omega) hℓ.two_le
  let P₁ : W₁.toAffine.Point :=
    .some 0 0 (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
  have hP₁_eq : P₁ = meromorphicPointP (L := L) (ℓ := ℓ) (by omega) := rfl
  let P₂ := 2 • P₁
  have hnot₁ : Affine.Point.equivBaseChangeSelf W₁.toAffine P₁ ∉ Φ₁ :=
    meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop
  have hnot₂ : Affine.Point.equivBaseChangeSelf W₁.toAffine P₂ ∉ Φ₁ :=
    nsmul_meromorphicPointP_notMem_upper1Kernel hL hℓ.two_le hcop (r := 2) (by omega) (by omega)
  have hP₂_ne0 : P₂ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega)
    (by rw [hP₁_eq, addOrderOf_meromorphicPointP (by omega)]; omega)
  obtain ⟨x₂, y₂, hns₂, hP₂_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hP₂_ne0
  let Qpt₁ : (Affine.veluCurve W₁.toAffine Φ₁).toAffine.Point :=
    .some (veluImageX W₁.toAffine Φ₁ P₁) (veluImageY W₁.toAffine Φ₁ P₁)
      (nonsingular_veluImage W₁.toAffine Φ₁
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)) hnot₁)
  -- Pointwise check at every `z : ℍ`
  have hpt : ∀ z : ℍ,
      (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W₁.toAffine Φ₁, Qpt₁⟩).1
          (.ofQuotient (Quotient.mk'' z)) =
        comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateA L)) (.ofQuotient (Quotient.mk'' z)) ∧
      (PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve W₁.toAffine Φ₁, Qpt₁⟩).2
          (.ofQuotient (Quotient.mk'' z)) =
        comapUpper1ToUpper0 L ℓ (heckeComap₂ hcop (tateB L)) (.ofQuotient (Quotient.mk'' z)) := by
    intro z
    let pt : X1Upper1 L ℓ := .ofQuotient (Quotient.mk'' z)
    let Wz := tateNormalForm (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.1
      (z.pointedWeierstrassCurve L).tateNormalFormCoeffs.2
    let Φz : AddSubgroup (Wz.toAffine⁄ℂ).toAffine.Point :=
      AddSubgroup.zmultiples (Affine.Point.equivBaseChangeSelf Wz.toAffine
        (tatePointQ (L := L) (ℓ := ℓ) (by omega) z))
    have hWz_ell : Wz.IsElliptic := by
      obtain ⟨_, hmem⟩ := (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff).mp
        (tateNormalFormCoeffs_pointedWeierstrassCurve_mem_tateNormalFormExactOrder (N := L)
          (by omega) z)
      simpa [Wz, PointedWeierstrassCurve.tateNormalForm_def] using
        ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hmem).1
    obtain ⟨hx1_mem, hy1_mem, hb, hevX1, hevY1⟩ :=
      upper1Kernel_tate_specialization hL hℓ.two_le hcop z (r := 1) (by omega) (by omega)
    obtain ⟨hx2_mem, hy2_mem, _, hevX2, hevY2⟩ :=
      upper1Kernel_tate_specialization hL hℓ.two_le hcop z (r := 2) (by omega) (by omega)
    let _ : Fintype Φz := Fintype.ofEquiv (Fin ℓ) (zmultiplesEquivFin hℓ.pos
      (by rw [AddEquiv.addOrderOf_eq, addOrderOf_tatePointQ (by omega) hℓ.two_le z]))
    let Pz : Wz.toAffine.Point :=
      Affine.Point.some 0 0 (nonsingular_tateNormalForm_zero _ hb)
    have hx1_mem' : veluImageX W₁.toAffine Φ₁ P₁ ∈ RegAt pt := by
      simpa only [one_nsmul, hP₁_eq] using hx1_mem
    have hy1_mem' : veluImageY W₁.toAffine Φ₁ P₁ ∈ RegAt pt := by
      simpa only [one_nsmul, hP₁_eq] using hy1_mem
    have hx2_mem' : veluImageX W₁.toAffine Φ₁ P₂ ∈ RegAt pt := hx2_mem
    have hy2_mem' : veluImageY W₁.toAffine Φ₁ P₂ ∈ RegAt pt := hy2_mem
    let X₁r : RegAt pt := ⟨_, hx1_mem'⟩
    let Y₁r : RegAt pt := ⟨_, hy1_mem'⟩
    let X₂r : RegAt pt := ⟨_, hx2_mem'⟩
    let Y₂r : RegAt pt := ⟨_, hy2_mem'⟩
    have hevX1' : evalRegAt pt X₁r = veluImageX Wz.toAffine Φz Pz := by
      simpa only [one_nsmul, X₁r, Pz, hP₁_eq] using hevX1
    have hevY1' : evalRegAt pt Y₁r = veluImageY Wz.toAffine Φz Pz := by
      simpa only [one_nsmul, Y₁r, Pz, hP₁_eq] using hevY1
    have hevX2' : evalRegAt pt X₂r = veluImageX Wz.toAffine Φz (2 • Pz) := hevX2
    have hevY2' : evalRegAt pt Y₂r = veluImageY Wz.toAffine Φz (2 • Pz) := hevY2
    obtain ⟨hPz_not1, hPz_not2, x2z, y2z, hns2z, h2Pz_eq, hYz_ne, hXz_ne, ha3_z, hψ2_ne,
      hcoeff_z⟩ := tateModel_veluQuotient_at hL hℓ hcop z hb
    let Wreg := tateCurveUpper1RegAt (L := L) (ℓ := ℓ) (by omega) z
    have hWval := map_val_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) (by omega) z
    have hWev := map_evalRegAt_tateCurveUpper1RegAt (L := L) (ℓ := ℓ) (by omega) z
    have hwa1_val : Wreg.a₁.1 = W₁.a₁ := congrArg WeierstrassCurve.a₁ hWval
    have hwa2_val : Wreg.a₂.1 = W₁.a₂ := congrArg WeierstrassCurve.a₂ hWval
    have hwa3_val : Wreg.a₃.1 = W₁.a₃ := congrArg WeierstrassCurve.a₃ hWval
    have hwa1_ev : evalRegAt pt Wreg.a₁ = Wz.a₁ := congrArg WeierstrassCurve.a₁ hWev
    have hwa2_ev : evalRegAt pt Wreg.a₂ = Wz.a₂ := congrArg WeierstrassCurve.a₂ hWev
    have hwa3_ev : evalRegAt pt Wreg.a₃ = Wz.a₃ := congrArg WeierstrassCurve.a₃ hWev
    have hY1_ne : veluImageY W₁.toAffine Φ₁ (-P₁) ≠ veluImageY W₁.toAffine Φ₁ P₁ := by
      intro heq
      have hneg1 := veluImageY_neg W₁.toAffine Φ₁ hnot₁
      have hnegz := veluImageY_neg Wz.toAffine Φz hPz_not1
      have hev_neg : evalRegAt pt (-Y₁r - Wreg.a₁ * X₁r - Wreg.a₃) = evalRegAt pt Y₁r := by
        congr 1; apply Subtype.ext
        simp only [Subalgebra.coe_sub, Subalgebra.coe_neg, Subalgebra.coe_mul, hwa1_val, hwa3_val,
          X₁r, Y₁r]
        rw [← hneg1, heq]
      simp only [map_sub, map_neg, map_mul, hwa1_ev, hwa3_ev, hevX1', hevY1'] at hev_neg
      exact hYz_ne (hnegz.trans hev_neg)
    have ha3_1 : (Affine.veluCurve W₁.toAffine Φ₁).a₃ = W₁.a₃ :=
      veluCurve_a₃ W₁.toAffine Φ₁ (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
        hnot₁ hY1_ne
    have hX12_ev_ne : evalRegAt pt (X₁r - X₂r) ≠ 0 := by
      rw [map_sub, hevX1', hevX2']; exact sub_ne_zero.mpr hXz_ne
    have hX1_ne : veluImageX W₁.toAffine Φ₁ P₁ ≠ veluImageX W₁.toAffine Φ₁ P₂ := fun heq ↦
      hX12_ev_ne (by rw [show X₁r - X₂r = 0 from Subtype.ext (sub_eq_zero.mpr heq), map_zero])
    let R₁r : RegAt pt :=
      Y₁r ^ 2 + Wreg.a₁ * X₁r * Y₁r + Wreg.a₃ * Y₁r - X₁r ^ 3 - Wreg.a₂ * X₁r ^ 2
    let R₂r : RegAt pt :=
      Y₂r ^ 2 + Wreg.a₁ * X₂r * Y₂r + Wreg.a₃ * Y₂r - X₂r ^ 3 - Wreg.a₂ * X₂r ^ 2
    let a₄r : RegAt pt := ⟨(R₁r.1 - R₂r.1) / (X₁r.1 - X₂r.1),
      div_mem_RegAt ((RegAt pt).sub_mem R₁r.2 R₂r.2) ((RegAt pt).sub_mem X₁r.2 X₂r.2) hX12_ev_ne⟩
    let a₆r : RegAt pt := R₁r - a₄r * X₁r
    let Vreg : WeierstrassCurve (RegAt pt) := ⟨Wreg.a₁, Wreg.a₂, Wreg.a₃, a₄r, a₆r⟩
    have hVreg_val : Vreg.map (RegAt pt).val.toRingHom = Affine.veluCurve W₁.toAffine Φ₁ := by
      have ha4 := veluCurve_a₄_eq W₁.toAffine Φ₁
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega))
        hns₂ hnot₁ (hP₂_eq ▸ hnot₂) ha3_1 (by simpa [P₁, hP₂_eq] using hX1_ne)
      have ha6 := veluCurve_a₆_eq W₁.toAffine Φ₁
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)) hnot₁ ha3_1
      have ha4_eq : a₄r.1 = (Affine.veluCurve W₁.toAffine Φ₁).a₄ := by
        rw [ha4]; dsimp only [a₄r, R₁r, R₂r, X₁r, Y₁r, X₂r, Y₂r]
        simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
          hwa1_val, hwa2_val, hwa3_val, hP₂_eq, P₁]
      have ha6_eq : a₆r.1 = (Affine.veluCurve W₁.toAffine Φ₁).a₆ := by
        rw [ha6]; dsimp only [a₆r, R₁r, X₁r, Y₁r]
        simp only [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow,
          hwa1_val, hwa2_val, hwa3_val, ha4_eq, P₁]
      ext <;> simp [Vreg, veluCurve_a₁, veluCurve_a₂, ha3_1, hwa1_val, hwa2_val, hwa3_val, ha4_eq,
        ha6_eq]
    have hVreg_ev : Vreg.map (evalRegAt pt).toRingHom = Affine.veluCurve Wz.toAffine Φz := by
      have ha4 := veluCurve_a₄_eq Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb) hns2z
        hPz_not1 (h2Pz_eq ▸ hPz_not2) ha3_z (by simpa [Pz, h2Pz_eq] using hXz_ne)
      have ha6 := veluCurve_a₆_eq Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb) hPz_not1
        ha3_z
      have ha4_ev : evalRegAt pt a₄r = (Affine.veluCurve Wz.toAffine Φz).a₄ := by
        rw [ha4, evalRegAt_div ((RegAt pt).sub_mem R₁r.2 R₂r.2) ((RegAt pt).sub_mem X₁r.2 X₂r.2)
          hX12_ev_ne]
        change (evalRegAt pt (R₁r - R₂r)) / (evalRegAt pt (X₁r - X₂r)) = _
        simp only [R₁r, R₂r, map_sub, map_add, map_mul, map_pow, hwa1_ev, hwa2_ev, hwa3_ev,
          hevX1', hevY1', hevX2', hevY2', h2Pz_eq, Pz]
      have ha6_ev : evalRegAt pt a₆r = (Affine.veluCurve Wz.toAffine Φz).a₆ := by
        rw [ha6]
        simp only [a₆r, R₁r, map_sub, map_add, map_mul, map_pow, hwa1_ev, hwa2_ev, hwa3_ev, ha4_ev,
          hevX1', hevY1', Pz]
      ext
      · simpa [Vreg, veluCurve_a₁] using hwa1_ev
      · simpa [Vreg, veluCurve_a₂] using hwa2_ev
      · exact hwa3_ev.trans ha3_z.symm
      · exact ha4_ev
      · exact ha6_ev
    have hnsz : (Affine.veluCurve Wz.toAffine Φz).toAffine.Nonsingular
        (evalRegAt pt X₁r) (evalRegAt pt Y₁r) := by
      rw [hevX1', hevY1']
      exact nonsingular_veluImage Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb) hPz_not1
    have hspec := tateNormalFormCoeffs_at_pt_of_regModel pt (Affine.veluCurve W₁.toAffine Φ₁)
      (Affine.veluCurve Wz.toAffine Φz) Vreg X₁r Y₁r
      (nonsingular_veluImage W₁.toAffine Φ₁
        (nonsingular_zero_tateCurveUpper1 (L := L) (ℓ := ℓ) (by omega)) hnot₁)
      hnsz hVreg_val hVreg_ev (by rwa [hevX1', hevY1'])
    have hpt_eq : (⟨Affine.veluCurve Wz.toAffine Φz,
        .some (evalRegAt pt X₁r) (evalRegAt pt Y₁r) hnsz⟩ : PointedWeierstrassCurve ℂ) =
      ⟨Affine.veluCurve Wz.toAffine Φz,
        .some (veluImageX Wz.toAffine Φz Pz) (veluImageY Wz.toAffine Φz Pz)
          (nonsingular_veluImage Wz.toAffine Φz (nonsingular_tateNormalForm_zero _ hb)
            hPz_not1)⟩ := by
      congr 1; rw [Affine.Point.some.injEq]; exact ⟨hevX1', hevY1'⟩
    have hcoeff_ev : PointedWeierstrassCurve.tateNormalFormCoeffs
        ⟨Affine.veluCurve Wz.toAffine Φz, .some (evalRegAt pt X₁r) (evalRegAt pt Y₁r) hnsz⟩ =
        ((heckeDivEll ℓ z).pointedWeierstrassCurve L).tateNormalFormCoeffs := by
      rw [hpt_eq]; exact hcoeff_z
    exact ⟨by
        rw [show Qpt₁ = .some X₁r.1 Y₁r.1 _ from rfl, hspec.1, congrArg Prod.fst hcoeff_ev,
          comapUpper1ToUpper0_apply_ofQuotient_mk, heckeComap₂_apply_ofQuotient_mk,
          tateA_ofQuotient_mk (by omega)],
      by
        rw [show Qpt₁ = .some X₁r.1 Y₁r.1 _ from rfl, hspec.2, congrArg Prod.snd hcoeff_ev,
          comapUpper1ToUpper0_apply_ofQuotient_mk, heckeComap₂_apply_ofQuotient_mk,
          tateB_ofQuotient_mk (by omega)]⟩
  exact Prod.ext
    (Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ (hpt z).1)
    (Subgroup.CompactifiedQuotient.meromorphicFunction_ext
      (Γ := (Gamma1Upper1 L ℓ).map sl2zToPSL2R) fun z ↦ (hpt z).2)

end Upper1VeluQuotient

end PaperLib.GaloisRepresentation.ModularNewform.ModularCurveQuotient
