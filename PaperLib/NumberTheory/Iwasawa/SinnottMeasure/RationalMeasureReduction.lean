module

public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Integral Rational Power Series, DVR Residue Reduction, and Dilated Laurent Series Identities

This module develops the algebraic reduction machinery connecting $O$-integral rational functions
$R(Z) = P(Z) / Q(Z)$ regular at $Z = 1$ to formal power series in $O\llbracket X \rrbracket$
($Z = 1 + X$), their $\mu$-invariants over discrete valuation rings, and their characteristic-$p$
dilated evaluations in formal Laurent series, following W. Sinnott (1984), *Invent. Math.* 75,
273–282, §1 & §3 and S. Lang (1990), *Cyclotomic Fields I and II*, GTM 121, Ch. 4 §3 & Ch. 16 §2–§3:

1. **Carrier `IntegralRationalPair O`**: pairs `(num, den)` over `O` with `IsUnit (den.eval 1)`,
   unconditional constructors (`ofPoly`, `twoSubVarInv`, `unitShiftInv`), Taylor shifts
   `shiftedNum` and `shiftedDen`, formal expansion `toSeries`, clearing/uniqueness laws, and
   operations (`add`, `neg`, `sub`, `mul`, `smul`, `mapRingHom`, `powComp`) compatible with
   `toSeries`.
2. **DVR residue reduction for $\mu = 0$ and exact $\mu$-valuation**: characterizes `F ≠ 0` and
   `seriesMu O F = 0` via `PowerSeries.map (residue O) F ≠ 0`, proves uniformizer-power
   divisibility `(C ϖ) ^ k ∣ ∑ i ∈ s, c i • G i ↔ ∀ i ∈ s, ϖ ^ k ∣ c i` and exact valuation
   `(seriesMu O (∑ i ∈ s, c i • G i) : ℕ∞) = s.inf (addVal O ∘ c)` under residue linear
   independence, and specializes $\mu = 0$ to `R.toSeries`.
3. **Characteristic-$p$ residue factoring and dilated `LaurentSeries` reduction**: proves
   uniqueness of `ℤ_[p] →+* k` for `CharP k p`, factors `(residue O).comp (algebraMap ℤ_[p] O)`
   through `PadicInt.toZMod`, and identifies `R.toSeries.subst (binomialSeries O α - 1)` modulo
   $\mathfrak{m}_O$ in `LaurentSeries (ResidueField O)` with $P_k(t_\alpha) / Q_k(t_\alpha)$.
4. **Concrete witnesses and sharpness**: verifies $\mu = 0$ and $\mu = 1$ witnesses over `ℤ_[p]`
   (and at `p = 2, 3`), and shows `Q(Z) = Z - 1` admits no formal inverse in `ℤ_[p]⟦X⟧`.

## Main declarations

- `Iwasawa.RationalReduction.IntegralRationalPair`, `IntegralRationalPair.ofPoly`,
  `IntegralRationalPair.twoSubVarInv`, `IntegralRationalPair.unitShiftInv`,
  `IntegralRationalPair.toSeries`, `shiftedDen_mul_toSeries`, `eq_toSeries_of_shiftedDen_mul_eq`,
  `den_eval_one_mul_constantCoeff_toSeries`, `toSeries_powComp`.
- `Iwasawa.RationalReduction.ne_zero_and_seriesMu_eq_zero_iff_map_residue_ne_zero`,
  `C_pow_dvd_sum_smul_iff_forall_pow_dvd`, `seriesMu_sum_smul_eq_zero_of_exists_isUnit`,
  `coe_seriesMu_sum_smul_eq_inf_addVal`,
  `ne_zero_and_seriesMu_toSeries_eq_zero_iff_num_map_residue_ne_zero`.
- `Iwasawa.RationalReduction.ringHom_padicInt_charP_unique`, `residue_comp_algebraMap_padicInt`,
  `aeval_den_mul_map_residue_subst_binomialSeries`,
  `coe_laurentSeries_map_residue_subst_binomialSeries`, `IntegralRationalPair.toResidueRatFunc`.
- `Iwasawa.RationalReduction.padic_two_and_three_rational_witness`,
  `linear_comb_seriesMu_padic_witness`, `not_exists_shifted_mul_eq_one_sub_one_padic`.
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Iwasawa.RationalReduction

/-! ### 1. Carrier `IntegralRationalPair O` of integral rational power series in $Z = 1 + X$ -/

/-- An $O$-integral rational pair $(P, Q)$ representing $R(Z) = P(Z) / Q(Z)$ regular at $Z = 1$. -/
structure IntegralRationalPair (O : Type*) [CommRing O] where
  /-- Numerator polynomial $P(Z) \in O[Z]$. -/
  num : O[X]
  /-- Denominator polynomial $Q(Z) \in O[Z]$. -/
  den : O[X]
  /-- Unit regularity condition $Q(1) \in O^\times$ at $Z = 1$. -/
  isUnit_eval_one : IsUnit (den.eval 1)

/-- Canonical embedding of $P(Z) \in O[Z]$ as the integral rational pair $(P, 1)$. -/
noncomputable def IntegralRationalPair.ofPoly (O : Type*) [CommRing O] (P : O[X]) :
    IntegralRationalPair O where
  num := P
  den := 1
  isUnit_eval_one := by simp

/-- The canonical non-polynomial integral rational pair $1 / (2 - Z)$ over $O$. -/
noncomputable def IntegralRationalPair.twoSubVarInv (O : Type*) [CommRing O] :
    IntegralRationalPair O where
  num := 1
  den := 2 - Polynomial.X
  isUnit_eval_one := by
    have heval : (2 - Polynomial.X : O[X]).eval 1 = 1 := by
      rw [Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring
    rw [heval]
    exact isUnit_one

/-- For $u \in O^\times$, the integral rational pair $1 / (Z + (u - 1))$ regular at $Z = 1$. -/
noncomputable def IntegralRationalPair.unitShiftInv (O : Type*) [CommRing O] (u : Oˣ) :
    IntegralRationalPair O where
  num := 1
  den := Polynomial.X + Polynomial.C ((u : O) - 1)
  isUnit_eval_one := by
    have heval : (Polynomial.X + Polynomial.C ((u : O) - 1)).eval 1 = (u : O) := by
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [heval]
    exact u.isUnit

section CarrierAndSeries

variable {O : Type*} [CommRing O]

@[ext]
theorem IntegralRationalPair.ext {R₁ R₂ : IntegralRationalPair O}
    (hnum : R₁.num = R₂.num) (hden : R₁.den = R₂.den) : R₁ = R₂ := by
  rcases R₁ with ⟨n₁, d₁, _⟩
  rcases R₂ with ⟨n₂, d₂, _⟩
  subst hnum hden
  rfl

@[simp]
theorem IntegralRationalPair.ofPoly_num (P : O[X]) : (IntegralRationalPair.ofPoly O P).num = P :=
  rfl

@[simp]
theorem IntegralRationalPair.ofPoly_den (P : O[X]) : (IntegralRationalPair.ofPoly O P).den = 1 :=
  rfl

@[simp]
theorem IntegralRationalPair.twoSubVarInv_num : (IntegralRationalPair.twoSubVarInv O).num = 1 :=
  rfl

@[simp]
theorem IntegralRationalPair.twoSubVarInv_den :
    (IntegralRationalPair.twoSubVarInv O).den = 2 - Polynomial.X := rfl

@[simp]
theorem IntegralRationalPair.unitShiftInv_num (u : Oˣ) :
    (IntegralRationalPair.unitShiftInv O u).num = 1 := rfl

@[simp]
theorem IntegralRationalPair.unitShiftInv_den (u : Oˣ) :
    (IntegralRationalPair.unitShiftInv O u).den = Polynomial.X + Polynomial.C ((u : O) - 1) := rfl

/-- The Taylor-shifted numerator polynomial $P(X + 1) \in O[X]$ in $X = Z - 1$. -/
noncomputable def IntegralRationalPair.shiftedNum (R : IntegralRationalPair O) : O[X] :=
  R.num.comp (Polynomial.X + 1)

/-- The Taylor-shifted denominator polynomial $Q(X + 1) \in O[X]$ in $X = Z - 1$. -/
noncomputable def IntegralRationalPair.shiftedDen (R : IntegralRationalPair O) : O[X] :=
  R.den.comp (Polynomial.X + 1)

@[simp]
theorem coeff_zero_shiftedNum (R : IntegralRationalPair O) :
    R.shiftedNum.coeff 0 = R.num.eval 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, IntegralRationalPair.shiftedNum, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add]

@[simp]
theorem coeff_zero_shiftedDen (R : IntegralRationalPair O) :
    R.shiftedDen.coeff 0 = R.den.eval 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, IntegralRationalPair.shiftedDen, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add]

theorem constantCoeff_shiftedNum_series (R : IntegralRationalPair O) :
    ((R.shiftedNum : O[X]) : O⟦X⟧).constantCoeff = R.num.eval 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_shiftedNum]

theorem constantCoeff_shiftedDen_series (R : IntegralRationalPair O) :
    ((R.shiftedDen : O[X]) : O⟦X⟧).constantCoeff = R.den.eval 1 := by
  rw [Polynomial.constantCoeff_coe, coeff_zero_shiftedDen]

/-- Because $Q(1) \in O^\times$, $Q(1 + X)$ is a unit in $O\llbracket X \rrbracket$. -/
theorem IntegralRationalPair.isUnit_shiftedDen_series (R : IntegralRationalPair O) :
    IsUnit ((R.shiftedDen : O[X]) : O⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_shiftedDen_series]
  exact R.isUnit_eval_one

/-- Formal power series expansion $F_R(X) = P(1 + X) \cdot Q(1 + X)^{-1} \in O\llbracket X
\rrbracket$. -/
noncomputable def IntegralRationalPair.toSeries (R : IntegralRationalPair O) : O⟦X⟧ :=
  ((R.shiftedNum : O[X]) : O⟦X⟧) * ↑(R.isUnit_shiftedDen_series.unit⁻¹)

/-- Denominator-clearing identity $Q(1 + X) \cdot F_R(X) = P(1 + X)$ in
$O\llbracket X \rrbracket$. -/
@[simp]
theorem shiftedDen_mul_toSeries (R : IntegralRationalPair O) :
    ((R.shiftedDen : O[X]) : O⟦X⟧) * R.toSeries = ((R.shiftedNum : O[X]) : O⟦X⟧) := by
  let u : O⟦X⟧ˣ := R.isUnit_shiftedDen_series.unit
  have hu : (u : O⟦X⟧) = ((R.shiftedDen : O[X]) : O⟦X⟧) := IsUnit.unit_spec _
  calc ((R.shiftedDen : O[X]) : O⟦X⟧) * R.toSeries
    _ = (u : O⟦X⟧) * (((R.shiftedNum : O[X]) : O⟦X⟧) * ↑u⁻¹) := by
        rw [hu, IntegralRationalPair.toSeries]
    _ = ((R.shiftedNum : O[X]) : O⟦X⟧) * ((u : O⟦X⟧) * ↑u⁻¹) := by ring
    _ = ((R.shiftedNum : O[X]) : O⟦X⟧) := by rw [Units.mul_inv, mul_one]

/-- Uniqueness of `R.toSeries`: any $F$ satisfying $Q(1 + X) \cdot F = P(1 + X)$ equals
`R.toSeries`. -/
theorem eq_toSeries_of_shiftedDen_mul_eq (R : IntegralRationalPair O) {F : O⟦X⟧}
    (hF : ((R.shiftedDen : O[X]) : O⟦X⟧) * F = ((R.shiftedNum : O[X]) : O⟦X⟧)) :
    F = R.toSeries :=
  R.isUnit_shiftedDen_series.mul_left_cancel (hF.trans (shiftedDen_mul_toSeries R).symm)

/-- Evaluating $Q(1 + X) F_R(X) = P(1 + X)$ at $X = 0$ yields $Q(1) F_R(0) = P(1)$. -/
theorem den_eval_one_mul_constantCoeff_toSeries (R : IntegralRationalPair O) :
    R.den.eval 1 * R.toSeries.constantCoeff = R.num.eval 1 := by
  have h := congrArg PowerSeries.constantCoeff (shiftedDen_mul_toSeries R)
  rwa [map_mul, constantCoeff_shiftedDen_series, constantCoeff_shiftedNum_series] at h

@[simp]
theorem toSeries_eq_zero_iff (R : IntegralRationalPair O) : R.toSeries = 0 ↔ R.num = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hnum ↦ ?_⟩
  · have hshift : ((R.shiftedNum : O[X]) : O⟦X⟧) = 0 := by
      rw [← shiftedDen_mul_toSeries R, h0, mul_zero]
    have hcomp : R.num.comp (Polynomial.X + 1) = 0 := Polynomial.coe_eq_zero_iff.mp hshift
    have h1 : R.num.comp (Polynomial.X + Polynomial.C (1 : O)) = 0 := by
      simpa only [map_one] using hcomp
    exact Polynomial.comp_X_add_C_eq_zero_iff.mp h1
  · refine (eq_toSeries_of_shiftedDen_mul_eq R ?_).symm
    simp [IntegralRationalPair.shiftedNum, hnum]

@[simp]
theorem toSeries_ofPoly (P : O[X]) :
    (IntegralRationalPair.ofPoly O P).toSeries = ↑(P.comp (Polynomial.X + 1)) := by
  refine (eq_toSeries_of_shiftedDen_mul_eq (IntegralRationalPair.ofPoly O P) ?_).symm
  simp [IntegralRationalPair.shiftedDen, IntegralRationalPair.shiftedNum]

/-- Every coefficient of `(twoSubVarInv O).toSeries` equals $1$. -/
theorem coeff_toSeries_twoSubVarInv (n : ℕ) :
    PowerSeries.coeff n (IntegralRationalPair.twoSubVarInv O).toSeries = 1 := by
  let G : O⟦X⟧ := PowerSeries.mk fun _ ↦ 1
  have hG : G = (IntegralRationalPair.twoSubVarInv O).toSeries := by
    refine eq_toSeries_of_shiftedDen_mul_eq (IntegralRationalPair.twoSubVarInv O) ?_
    have hden : (IntegralRationalPair.twoSubVarInv O).shiftedDen = 1 - Polynomial.X := by
      rw [IntegralRationalPair.shiftedDen, IntegralRationalPair.twoSubVarInv_den,
        Polynomial.sub_comp, Polynomial.ofNat_comp, Polynomial.X_comp]
      ring
    rw [hden]
    simp only [IntegralRationalPair.shiftedNum, IntegralRationalPair.twoSubVarInv_num,
      Polynomial.one_comp, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    ext k
    rcases k with _ | k
    · simp [G, sub_mul]
    · simp [G, sub_mul, PowerSeries.coeff_succ_X_mul]
  rw [← hG, PowerSeries.coeff_mk]

/-- The constant coefficient of `(unitShiftInv O u).toSeries` is $u^{-1} \in O$. -/
theorem constantCoeff_toSeries_unitShiftInv (u : Oˣ) :
    (IntegralRationalPair.unitShiftInv O u).toSeries.constantCoeff = ↑u⁻¹ := by
  have h := den_eval_one_mul_constantCoeff_toSeries (IntegralRationalPair.unitShiftInv O u)
  have heval : (IntegralRationalPair.unitShiftInv O u).den.eval 1 = (u : O) := by
    simp only [IntegralRationalPair.unitShiftInv_den, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  rw [heval, IntegralRationalPair.unitShiftInv_num, Polynomial.eval_one] at h
  exact Units.eq_inv_of_mul_eq_one_right ((mul_comm _ _).trans h)

/-! ### Algebraic operations and power-composition on `IntegralRationalPair` -/

/-- Formal sum $(P_1 Q_2 + P_2 Q_1, Q_1 Q_2)$ of two integral rational pairs. -/
noncomputable def IntegralRationalPair.add (R₁ R₂ : IntegralRationalPair O) :
    IntegralRationalPair O where
  num := R₁.num * R₂.den + R₂.num * R₁.den
  den := R₁.den * R₂.den
  isUnit_eval_one := by
    rw [Polynomial.eval_mul]
    exact R₁.isUnit_eval_one.mul R₂.isUnit_eval_one

/-- Formal negation $(-P, Q)$ of an integral rational pair. -/
noncomputable def IntegralRationalPair.neg (R : IntegralRationalPair O) :
    IntegralRationalPair O where
  num := -R.num
  den := R.den
  isUnit_eval_one := R.isUnit_eval_one

/-- Formal difference $(P_1 Q_2 - P_2 Q_1, Q_1 Q_2)$ of two integral rational pairs. -/
noncomputable def IntegralRationalPair.sub (R₁ R₂ : IntegralRationalPair O) :
    IntegralRationalPair O where
  num := R₁.num * R₂.den - R₂.num * R₁.den
  den := R₁.den * R₂.den
  isUnit_eval_one := by
    rw [Polynomial.eval_mul]
    exact R₁.isUnit_eval_one.mul R₂.isUnit_eval_one

/-- Formal product $(P_1 P_2, Q_1 Q_2)$ of two integral rational pairs. -/
noncomputable def IntegralRationalPair.mul (R₁ R₂ : IntegralRationalPair O) :
    IntegralRationalPair O where
  num := R₁.num * R₂.num
  den := R₁.den * R₂.den
  isUnit_eval_one := by
    rw [Polynomial.eval_mul]
    exact R₁.isUnit_eval_one.mul R₂.isUnit_eval_one

/-- Scalar multiple $(c \cdot P, Q)$ of an integral rational pair by $c \in O$. -/
noncomputable def IntegralRationalPair.smul (c : O) (R : IntegralRationalPair O) :
    IntegralRationalPair O where
  num := c • R.num
  den := R.den
  isUnit_eval_one := R.isUnit_eval_one

/-- Base change of an integral rational pair along $\varphi : O \to+* O'$. -/
noncomputable def IntegralRationalPair.mapRingHom {O' : Type*} [CommRing O'] (φ : O →+* O')
    (R : IntegralRationalPair O) : IntegralRationalPair O' where
  num := R.num.map φ
  den := R.den.map φ
  isUnit_eval_one := by
    rw [← map_one φ, Polynomial.eval_map_apply]
    exact R.isUnit_eval_one.map φ

/-- Multiplicative power substitution $Z \mapsto Z^m$, sending $(P(Z), Q(Z))$ to
$(P(Z^m), Q(Z^m))$. -/
noncomputable def IntegralRationalPair.powComp (R : IntegralRationalPair O) (m : ℕ) :
    IntegralRationalPair O where
  num := R.num.comp (Polynomial.X ^ m)
  den := R.den.comp (Polynomial.X ^ m)
  isUnit_eval_one := by
    rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    exact R.isUnit_eval_one

theorem toSeries_add (R₁ R₂ : IntegralRationalPair O) :
    (R₁.add R₂).toSeries = R₁.toSeries + R₂.toSeries := by
  refine (eq_toSeries_of_shiftedDen_mul_eq (R₁.add R₂) ?_).symm
  have hden : ((R₁.add R₂).shiftedDen : O⟦X⟧) =
      (R₁.shiftedDen : O⟦X⟧) * (R₂.shiftedDen : O⟦X⟧) := by
    simp [IntegralRationalPair.shiftedDen, IntegralRationalPair.add, Polynomial.mul_comp]
  have hnum : ((R₁.add R₂).shiftedNum : O⟦X⟧) =
      (R₁.shiftedNum : O⟦X⟧) * (R₂.shiftedDen : O⟦X⟧) +
        (R₂.shiftedNum : O⟦X⟧) * (R₁.shiftedDen : O⟦X⟧) := by
    simp [IntegralRationalPair.shiftedNum, IntegralRationalPair.shiftedDen,
      IntegralRationalPair.add, Polynomial.add_comp, Polynomial.mul_comp]
  rw [hden, hnum]
  calc (R₁.shiftedDen : O⟦X⟧) * (R₂.shiftedDen : O⟦X⟧) * (R₁.toSeries + R₂.toSeries)
    _ = ((R₁.shiftedDen : O⟦X⟧) * R₁.toSeries) * (R₂.shiftedDen : O⟦X⟧) +
          ((R₂.shiftedDen : O⟦X⟧) * R₂.toSeries) * (R₁.shiftedDen : O⟦X⟧) := by ring
    _ = (R₁.shiftedNum : O⟦X⟧) * (R₂.shiftedDen : O⟦X⟧) +
          (R₂.shiftedNum : O⟦X⟧) * (R₁.shiftedDen : O⟦X⟧) := by
        rw [shiftedDen_mul_toSeries, shiftedDen_mul_toSeries]

theorem toSeries_neg (R : IntegralRationalPair O) : R.neg.toSeries = -R.toSeries := by
  refine (eq_toSeries_of_shiftedDen_mul_eq R.neg ?_).symm
  have hnum : (R.neg.shiftedNum : O⟦X⟧) = -(R.shiftedNum : O⟦X⟧) := by
    simp [IntegralRationalPair.shiftedNum, IntegralRationalPair.neg, Polynomial.neg_comp]
  change (R.shiftedDen : O⟦X⟧) * -R.toSeries = _
  rw [hnum, mul_neg, shiftedDen_mul_toSeries]

theorem toSeries_sub (R₁ R₂ : IntegralRationalPair O) :
    (R₁.sub R₂).toSeries = R₁.toSeries - R₂.toSeries := by
  have hsub : R₁.sub R₂ = R₁.add R₂.neg := by
    ext
    · simp [IntegralRationalPair.sub, IntegralRationalPair.add, IntegralRationalPair.neg,
        sub_eq_add_neg]
    · rfl
  rw [hsub, toSeries_add, toSeries_neg, sub_eq_add_neg]

theorem toSeries_mul (R₁ R₂ : IntegralRationalPair O) :
    (R₁.mul R₂).toSeries = R₁.toSeries * R₂.toSeries := by
  refine (eq_toSeries_of_shiftedDen_mul_eq (R₁.mul R₂) ?_).symm
  have hden : ((R₁.mul R₂).shiftedDen : O⟦X⟧) =
      (R₁.shiftedDen : O⟦X⟧) * (R₂.shiftedDen : O⟦X⟧) := by
    simp [IntegralRationalPair.shiftedDen, IntegralRationalPair.mul, Polynomial.mul_comp]
  have hnum : ((R₁.mul R₂).shiftedNum : O⟦X⟧) =
      (R₁.shiftedNum : O⟦X⟧) * (R₂.shiftedNum : O⟦X⟧) := by
    simp [IntegralRationalPair.shiftedNum, IntegralRationalPair.mul, Polynomial.mul_comp]
  rw [hden, hnum]
  calc (R₁.shiftedDen : O⟦X⟧) * (R₂.shiftedDen : O⟦X⟧) * (R₁.toSeries * R₂.toSeries)
    _ = ((R₁.shiftedDen : O⟦X⟧) * R₁.toSeries) * ((R₂.shiftedDen : O⟦X⟧) * R₂.toSeries) := by ring
    _ = (R₁.shiftedNum : O⟦X⟧) * (R₂.shiftedNum : O⟦X⟧) := by
        rw [shiftedDen_mul_toSeries, shiftedDen_mul_toSeries]

theorem toSeries_smul (c : O) (R : IntegralRationalPair O) :
    (R.smul c).toSeries = c • R.toSeries := by
  refine (eq_toSeries_of_shiftedDen_mul_eq (R.smul c) ?_).symm
  have hnum : ((R.smul c).shiftedNum : O⟦X⟧) = c • (R.shiftedNum : O⟦X⟧) := by
    simp [IntegralRationalPair.shiftedNum, IntegralRationalPair.smul, Polynomial.smul_comp]
  change (R.shiftedDen : O⟦X⟧) * (c • R.toSeries) = _
  rw [hnum, mul_smul_comm, shiftedDen_mul_toSeries]

private lemma coe_map_poly_eq_map_coe {O' : Type*} [CommRing O'] (φ : O →+* O') (P : O[X]) :
    ((P.map φ : O'[X]) : O'⟦X⟧) = PowerSeries.map φ (P : O⟦X⟧) := by
  ext n
  simp

theorem toSeries_mapRingHom {O' : Type*} [CommRing O'] (φ : O →+* O')
    (R : IntegralRationalPair O) :
    (R.mapRingHom φ).toSeries = PowerSeries.map φ R.toSeries := by
  refine (eq_toSeries_of_shiftedDen_mul_eq (R.mapRingHom φ) ?_).symm
  have hshift_map (P : O[X]) :
      (P.map φ).comp (Polynomial.X + 1) = (P.comp (Polynomial.X + 1)).map φ := by
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  rw [IntegralRationalPair.shiftedDen, IntegralRationalPair.shiftedNum,
    IntegralRationalPair.mapRingHom, hshift_map, hshift_map, coe_map_poly_eq_map_coe,
    coe_map_poly_eq_map_coe, ← map_mul, ← IntegralRationalPair.shiftedDen,
    ← IntegralRationalPair.shiftedNum, shiftedDen_mul_toSeries]

private lemma coe_poly_eq_aeval_X (P : O[X]) :
    (P : O⟦X⟧) = Polynomial.aeval (PowerSeries.X : O⟦X⟧) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq]
  | monomial n a =>
      rw [Polynomial.coe_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, PowerSeries.monomial_eq_C_mul_X_pow]
      ext k
      simp

/-- Substituting $Z \mapsto Z^m$ in $R(Z)$ substitutes $(1 + X)^m - 1$ for $X$ in `R.toSeries`. -/
theorem toSeries_powComp (R : IntegralRationalPair O) (m : ℕ) :
    (R.powComp m).toSeries = R.toSeries.subst ((1 + PowerSeries.X : O⟦X⟧) ^ m - 1) := by
  let a : O⟦X⟧ := (1 + PowerSeries.X : O⟦X⟧) ^ m - 1
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [a])
  have hx : ((PowerSeries.X : O⟦X⟧) + 1) ^ m = a + 1 := by
    dsimp [a]
    ring
  have hpoly (P : O[X]) :
      (((P.comp (Polynomial.X ^ m)).comp (Polynomial.X + 1) : O[X]) : O⟦X⟧) =
        ((P.comp (Polynomial.X + 1) : O[X]) : O⟦X⟧).subst a := by
    rw [PowerSeries.subst_coe ha, coe_poly_eq_aeval_X, Polynomial.aeval_comp,
      Polynomial.aeval_comp, Polynomial.aeval_comp]
    simp only [map_add, map_pow, map_one, Polynomial.aeval_X, hx]
  refine (eq_toSeries_of_shiftedDen_mul_eq (R.powComp m) ?_).symm
  rw [IntegralRationalPair.shiftedDen, IntegralRationalPair.shiftedNum,
    IntegralRationalPair.powComp, hpoly R.den, hpoly R.num, ← PowerSeries.subst_mul ha,
    ← IntegralRationalPair.shiftedDen, ← IntegralRationalPair.shiftedNum, shiftedDen_mul_toSeries]

end CarrierAndSeries

/-! ### 2. DVR residue reduction criterion for $\mu = 0$ and exact $\mu$-valuation formula -/

section DVRResidueCriterion

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem map_residue_eq_zero_iff_C_dvd {ϖ : O} (hϖ : Irreducible ϖ) (F : O⟦X⟧) :
    PowerSeries.map (IsLocalRing.residue O) F = 0 ↔ PowerSeries.C ϖ ∣ F := by
  rw [← RingHom.mem_ker, PowerSeries.ker_map_of_fg _ (IsNoetherian.noetherian _),
    IsLocalRing.ker_residue, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]

/-- **DVR residue reduction criterion for $\mu = 0$**: `F ≠ 0 ∧ seriesMu O F = 0` iff the
reduction of `F` in `(ResidueField O)⟦X⟧` is nonzero. -/
theorem ne_zero_and_seriesMu_eq_zero_iff_map_residue_ne_zero (F : O⟦X⟧) :
    (F ≠ 0 ∧ TauCeti.Iwasawa.seriesMu O F = 0) ↔
      PowerSeries.map (IsLocalRing.residue O) F ≠ 0 := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    rw [and_iff_right hF, ne_eq, map_residue_eq_zero_iff_C_dvd hϖ]
    have hdvd := TauCeti.Iwasawa.C_pow_dvd_iff_le_seriesMu hϖ hF (k := 1)
    rw [pow_one] at hdvd
    rw [hdvd]
    omega

/-- **Exact DVR $\mu$-factorization**: `F ≠ 0 ∧ seriesMu O F = m` iff $F = C(\varpi)^m G$ for some
$G$ with nonzero residue reduction. -/
theorem ne_zero_and_seriesMu_eq_iff_exists_eq_C_pow_mul {ϖ : O} (hϖ : Irreducible ϖ)
    (F : O⟦X⟧) (m : ℕ) :
    (F ≠ 0 ∧ TauCeti.Iwasawa.seriesMu O F = m) ↔
      ∃ G : O⟦X⟧, F = (PowerSeries.C ϖ : O⟦X⟧) ^ m * G ∧
        PowerSeries.map (IsLocalRing.residue O) G ≠ 0 := by
  have hpow : (PowerSeries.C ϖ : O⟦X⟧) ^ m ≠ 0 :=
    pow_ne_zero m ((map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hϖ.ne_zero)
  refine ⟨fun ⟨hF, hμ⟩ ↦ ?_, fun ⟨G, hFG, hGres⟩ ↦ ?_⟩
  · obtain ⟨G, rfl⟩ :=
      (TauCeti.Iwasawa.C_pow_dvd_iff_le_seriesMu hϖ hF (k := m)).mpr (le_of_eq hμ.symm)
    have hG : G ≠ 0 := right_ne_zero_of_mul hF
    have hGμ : TauCeti.Iwasawa.seriesMu O G = 0 := by
      have hmul := TauCeti.Iwasawa.seriesMu_mul hpow hG
      rw [TauCeti.Iwasawa.seriesMu_C_pow hϖ m, hμ] at hmul
      omega
    exact ⟨G, rfl, (ne_zero_and_seriesMu_eq_zero_iff_map_residue_ne_zero G).mp ⟨hG, hGμ⟩⟩
  · obtain ⟨hG, hGμ⟩ := (ne_zero_and_seriesMu_eq_zero_iff_map_residue_ne_zero G).mpr hGres
    rw [hFG]
    refine ⟨mul_ne_zero hpow hG, ?_⟩
    rw [TauCeti.Iwasawa.seriesMu_mul hpow hG, TauCeti.Iwasawa.seriesMu_C_pow hϖ m, hGμ, add_zero]

/-- **Sinnott linear-combination uniformizer-power divisibility reduction**: under residue linear
independence of $\{G_i\}_{i \in s}$, $C(\varpi)^k \mid \sum_{i \in s} c_i G_i$ iff $\varpi^k \mid
c_i$ for all $i \in s$. -/
theorem C_pow_dvd_sum_smul_iff_forall_pow_dvd {ι : Type*} (s : Finset ι) {G : ι → O⟦X⟧}
    (hlin : ∀ b : ι → IsLocalRing.ResidueField O,
      ∑ i ∈ s, b i • PowerSeries.map (IsLocalRing.residue O) (G i) = 0 → ∀ i ∈ s, b i = 0)
    {ϖ : O} (hϖ : Irreducible ϖ) (c : ι → O) (k : ℕ) :
    (PowerSeries.C ϖ : O⟦X⟧) ^ k ∣ ∑ i ∈ s, c i • G i ↔ ∀ i ∈ s, ϖ ^ k ∣ c i := by
  refine ⟨?_, fun hdvd ↦ ?_⟩
  · induction k generalizing c with
    | zero =>
        intro _ i _
        rw [pow_zero]
        exact one_dvd (c i)
    | succ k ih =>
        intro hdvd
        have hCϖ_ne : (PowerSeries.C ϖ : O⟦X⟧) ≠ 0 :=
          (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hϖ.ne_zero
        have hdvd1 : PowerSeries.C ϖ ∣ ∑ i ∈ s, c i • G i :=
          dvd_trans ⟨(PowerSeries.C ϖ : O⟦X⟧) ^ k, pow_succ' (PowerSeries.C ϖ : O⟦X⟧) k⟩ hdvd
        have hres0 : PowerSeries.map (IsLocalRing.residue O) (∑ i ∈ s, c i • G i) = 0 :=
          (map_residue_eq_zero_iff_C_dvd hϖ _).mpr hdvd1
        have hsum_res :
            ∑ i ∈ s, IsLocalRing.residue O (c i) •
              PowerSeries.map (IsLocalRing.residue O) (G i) = 0 := by
          rw [map_sum] at hres0
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hres0
          ext m
          simp
        have hcdvd1 : ∀ i ∈ s, ϖ ∣ c i := by
          intro i hi
          have hbi := hlin (fun j ↦ IsLocalRing.residue O (c j)) hsum_res i hi
          rwa [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq,
            Ideal.mem_span_singleton] at hbi
        classical
        let c' : ι → O := fun i ↦ if hi : i ∈ s then (hcdvd1 i hi).choose else 0
        have hc_eq : ∀ i ∈ s, c i = ϖ * c' i := fun i hi ↦ by
          simp only [c', hi, ↓reduceDIte]
          exact (hcdvd1 i hi).choose_spec
        have hsum_eq : ∑ i ∈ s, c i • G i = PowerSeries.C ϖ * ∑ i ∈ s, c' i • G i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hc_eq i hi, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
          rfl
        rw [hsum_eq, pow_succ'] at hdvd
        intro i hi
        obtain ⟨d, hd⟩ := ih c' ((mul_dvd_mul_iff_left hCϖ_ne).mp hdvd) i hi
        exact ⟨d, by rw [hc_eq i hi, hd, pow_succ', mul_assoc]⟩
  · refine Finset.dvd_sum fun i hi ↦ ?_
    obtain ⟨d, hd⟩ := hdvd i hi
    refine ⟨d • G i, ?_⟩
    rw [hd, Algebra.smul_def, Algebra.smul_def]
    change PowerSeries.C (ϖ ^ k * d) * G i = (PowerSeries.C ϖ) ^ k * (PowerSeries.C d * G i)
    rw [map_mul, map_pow, mul_assoc]

theorem sum_smul_ne_zero_of_residue_linearIndependent {ι : Type*} (s : Finset ι) {G : ι → O⟦X⟧}
    (hlin : ∀ b : ι → IsLocalRing.ResidueField O,
      ∑ i ∈ s, b i • PowerSeries.map (IsLocalRing.residue O) (G i) = 0 → ∀ i ∈ s, b i = 0)
    {c : ι → O} (hc : ∃ i ∈ s, c i ≠ 0) :
    ∑ i ∈ s, c i • G i ≠ 0 := by
  obtain ⟨i₀, hi₀, hci₀⟩ := hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hci₀ hϖ
  intro hzero
  have hdvd0 : (PowerSeries.C ϖ : O⟦X⟧) ^ (n + 1) ∣ ∑ i ∈ s, c i • G i := hzero ▸ dvd_zero _
  have hpow := (C_pow_dvd_sum_smul_iff_forall_pow_dvd s hlin hϖ c (n + 1)).mp hdvd0 i₀ hi₀
  have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hpow
  rw [hϖ.addVal_pow (n + 1), IsDiscreteValuationRing.addVal_def (c i₀) u hϖ n hu,
    Nat.cast_le] at hval
  omega

/-- **Sinnott linear-combination $\mu = 0$ criterion**: if some $c_{i_0} \in O^\times$
($i_0 \in s$), then $\sum_{i \in s} c_i G_i$ has $\mu$-invariant $0$. -/
theorem seriesMu_sum_smul_eq_zero_of_exists_isUnit {ι : Type*} (s : Finset ι) {G : ι → O⟦X⟧}
    (hlin : ∀ b : ι → IsLocalRing.ResidueField O,
      ∑ i ∈ s, b i • PowerSeries.map (IsLocalRing.residue O) (G i) = 0 → ∀ i ∈ s, b i = 0)
    {c : ι → O} (hu : ∃ i ∈ s, IsUnit (c i)) :
    TauCeti.Iwasawa.seriesMu O (∑ i ∈ s, c i • G i) = 0 := by
  obtain ⟨i₀, hi₀, hui₀⟩ := hu
  suffices hres : PowerSeries.map (IsLocalRing.residue O) (∑ i ∈ s, c i • G i) ≠ 0 from
    ((ne_zero_and_seriesMu_eq_zero_iff_map_residue_ne_zero _).mpr hres).2
  intro hres0
  have hsum_res :
      ∑ i ∈ s, IsLocalRing.residue O (c i) •
        PowerSeries.map (IsLocalRing.residue O) (G i) = 0 := by
    rw [map_sum] at hres0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hres0
    ext m
    simp
  exact (IsLocalRing.residue_ne_zero_iff_isUnit (c i₀)).mpr hui₀
    (hlin (fun j ↦ IsLocalRing.residue O (c j)) hsum_res i₀ hi₀)

/-- **Exact DVR $\mu$-valuation formula**: `(seriesMu O (∑ i ∈ s, c i • G i) : ℕ∞)` equals
$\min_{i \in s} v_O(c_i)$ whenever some $c_i \neq 0$ ($i \in s$). -/
theorem coe_seriesMu_sum_smul_eq_inf_addVal {ι : Type*} (s : Finset ι) {G : ι → O⟦X⟧}
    (hlin : ∀ b : ι → IsLocalRing.ResidueField O,
      ∑ i ∈ s, b i • PowerSeries.map (IsLocalRing.residue O) (G i) = 0 → ∀ i ∈ s, b i = 0)
    {c : ι → O} (hc : ∃ i ∈ s, c i ≠ 0) :
    (TauCeti.Iwasawa.seriesMu O (∑ i ∈ s, c i • G i) : ℕ∞) =
      s.inf (fun i ↦ IsDiscreteValuationRing.addVal O (c i)) := by
  have hS : ∑ i ∈ s, c i • G i ≠ 0 := sum_smul_ne_zero_of_residue_linearIndependent s hlin hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨i₀, hi₀, hci₀⟩ := hc
  have hinf_ne_top : s.inf (fun i ↦ IsDiscreteValuationRing.addVal O (c i)) ≠ ⊤ := fun htop ↦ by
    have hle := Finset.inf_le (f := fun i ↦ IsDiscreteValuationRing.addVal O (c i)) hi₀
    rw [htop, top_le_iff, IsDiscreteValuationRing.addVal_eq_top_iff] at hle
    exact hci₀ hle
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hinf_ne_top
  rw [← hm]
  have hiff (k : ℕ) : k ≤ TauCeti.Iwasawa.seriesMu O (∑ i ∈ s, c i • G i) ↔ k ≤ m := by
    rw [← TauCeti.Iwasawa.C_pow_dvd_iff_le_seriesMu hϖ hS,
      C_pow_dvd_sum_smul_iff_forall_pow_dvd s hlin hϖ c k]
    have hval : (∀ i ∈ s, ϖ ^ k ∣ c i) ↔
        (k : ℕ∞) ≤ s.inf (fun i ↦ IsDiscreteValuationRing.addVal O (c i)) := by
      rw [Finset.le_inf_iff]
      refine forall₂_congr fun i _ ↦ ?_
      rw [← hϖ.addVal_pow k, IsDiscreteValuationRing.addVal_le_iff_dvd]
    rw [hval, ← hm, Nat.cast_le]
  exact congrArg Nat.cast (le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl))

theorem seriesMu_toSeries_eq_seriesMu_shiftedNum (R : IntegralRationalPair O) :
    TauCeti.Iwasawa.seriesMu O R.toSeries =
      TauCeti.Iwasawa.seriesMu O ((R.shiftedNum : O[X]) : O⟦X⟧) := by
  refine TauCeti.Iwasawa.seriesMu_associated ⟨R.isUnit_shiftedDen_series.unit, ?_⟩
  have hu : (R.isUnit_shiftedDen_series.unit : O⟦X⟧) = ((R.shiftedDen : O[X]) : O⟦X⟧) :=
    IsUnit.unit_spec _
  rw [mul_comm, hu, shiftedDen_mul_toSeries]

/-- **DVR $\mu = 0$ criterion for integral rational pairs**: `R.toSeries ≠ 0` and
`seriesMu O R.toSeries = 0` iff `R.num.map (IsLocalRing.residue O) ≠ 0`. -/
theorem ne_zero_and_seriesMu_toSeries_eq_zero_iff_num_map_residue_ne_zero
    (R : IntegralRationalPair O) :
    (R.toSeries ≠ 0 ∧ TauCeti.Iwasawa.seriesMu O R.toSeries = 0) ↔
      R.num.map (IsLocalRing.residue O) ≠ 0 := by
  rw [ne_zero_and_seriesMu_eq_zero_iff_map_residue_ne_zero, ← toSeries_mapRingHom,
    ne_eq, toSeries_eq_zero_iff, IntegralRationalPair.mapRingHom]

end DVRResidueCriterion

/-! ### 3. Unique characteristic-$p$ residue factoring and dilated `LaurentSeries` reduction -/

section DilatedLaurentReduction

/-- Every characteristic-$p$ commutative ring $k$ admits a unique ring homomorphism
$\mathbb{Z}_p \to+* k$. -/
theorem ringHom_padicInt_charP_unique {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    (f g : ℤ_[p] →+* k) : f = g := by
  have heval (φ : ℤ_[p] →+* k) (x : ℤ_[p]) : φ x = (x.zmodRepr : k) := by
    have hmem : x - (x.zmodRepr : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      PadicInt.sub_zmodRepr_mem x
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    have hx : x = (x.zmodRepr : ℤ_[p]) + (p : ℤ_[p]) * y := by linear_combination hy
    conv_lhs => rw [hx]
    rw [map_add, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero k p, zero_mul, add_zero]
  ext x
  rw [heval f x, heval g x]

theorem eq_castHom_comp_toZMod_of_charP {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] (f : ℤ_[p] →+* k) :
    f = (ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod :=
  ringHom_padicInt_charP_unique f ((ZMod.castHom (dvd_refl p) k).comp PadicInt.toZMod)

theorem residue_comp_algebraMap_padicInt (O : Type*) [CommRing O] [IsLocalRing O]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p] :
    (IsLocalRing.residue O).comp (algebraMap ℤ_[p] O) =
      (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O)).comp PadicInt.toZMod :=
  eq_castHom_comp_toZMod_of_charP ((IsLocalRing.residue O).comp (algebraMap ℤ_[p] O))

/-- The residue-field binomial series $t_\alpha(X) = (1 + X)^\alpha \bmod p \in k\llbracket X
\rrbracket$. -/
noncomputable abbrev residueBinomialSeries (O : Type*) [CommRing O] [IsLocalRing O]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p] (α : ℤ_[p]) :
    (IsLocalRing.ResidueField O)⟦X⟧ :=
  (PowerSeries.binomialSeries ℤ_[p] α).map
    ((ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField O)).comp PadicInt.toZMod)

theorem map_residue_binomialSeries {O : Type*} [CommRing O] [IsLocalRing O]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p]
    (α : ℤ_[p]) :
    PowerSeries.map (IsLocalRing.residue O) (PowerSeries.binomialSeries O α) =
      residueBinomialSeries O α := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Algebra.smul_def, mul_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  change ((IsLocalRing.residue O).comp (algebraMap ℤ_[p] O)) (Ring.choose α n) = _
  rw [residue_comp_algebraMap_padicInt O]

theorem den_map_residue_ne_zero {O : Type*} [CommRing O] [IsLocalRing O]
    (R : IntegralRationalPair O) :
    R.den.map (IsLocalRing.residue O) ≠ 0 := by
  intro h0
  have heval : (R.den.map (IsLocalRing.residue O)).eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
  rw [← map_one (IsLocalRing.residue O), Polynomial.eval_map_apply] at heval
  exact (IsLocalRing.residue_ne_zero_iff_isUnit (R.den.eval 1)).mpr R.isUnit_eval_one heval

/-- **Dilated clearing identity over $k = \mathrm{ResidueField}(O)$**:
$Q_k(t_\alpha) \cdot \overline{F_R((1 + X)^\alpha - 1)} = P_k(t_\alpha)$ in $k\llbracket X
\rrbracket$. -/
theorem aeval_den_mul_map_residue_subst_binomialSeries {O : Type*} [CommRing O] [IsLocalRing O]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p]
    (R : IntegralRationalPair O) (α : ℤ_[p]) :
    Polynomial.aeval (residueBinomialSeries O α) (R.den.map (IsLocalRing.residue O)) *
        PowerSeries.map (IsLocalRing.residue O)
          (R.toSeries.subst (PowerSeries.binomialSeries O α - 1)) =
      Polynomial.aeval (residueBinomialSeries O α) (R.num.map (IsLocalRing.residue O)) := by
  let b : O⟦X⟧ := PowerSeries.binomialSeries O α - 1
  have hb : PowerSeries.HasSubst b := TauCeti.hasSubst_binomialSeries_sub_one α
  have hpoly (P : O[X]) :
      PowerSeries.map (IsLocalRing.residue O)
          (((P.comp (Polynomial.X + 1) : O[X]) : O⟦X⟧).subst b) =
        Polynomial.aeval (residueBinomialSeries O α) (P.map (IsLocalRing.residue O)) := by
    rw [PowerSeries.subst_coe hb, Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_one,
      sub_add_cancel]
    have hcomm :
        (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)⟦X⟧).comp
          (IsLocalRing.residue O) =
          (PowerSeries.map (IsLocalRing.residue O)).comp (algebraMap O O⟦X⟧) := by
      ext r
      simp
    rw [Polynomial.map_aeval_eq_aeval_map hcomm P (PowerSeries.binomialSeries O α),
      map_residue_binomialSeries]
  have hmul := congrArg (PowerSeries.map (IsLocalRing.residue O))
    (congrArg (PowerSeries.subst b) (shiftedDen_mul_toSeries R))
  rw [PowerSeries.subst_mul hb, map_mul, IntegralRationalPair.shiftedDen,
    IntegralRationalPair.shiftedNum, hpoly R.den, hpoly R.num] at hmul
  exact hmul

private lemma coe_laurentSeries_aeval {K : Type*} [Field K] (Q : K[X]) (t : K⟦X⟧) :
    ((Polynomial.aeval t Q : K⟦X⟧) : LaurentSeries K) =
      Polynomial.aeval (↑t : LaurentSeries K) Q := by
  have hcomm : (algebraMap K (LaurentSeries K)).comp (RingHom.id K) =
      (HahnSeries.ofPowerSeries ℤ K).comp (algebraMap K K⟦X⟧) :=
    RingHom.ext fun _ ↦ rfl
  simpa only [Polynomial.map_id] using Polynomial.map_aeval_eq_aeval_map hcomm Q t

/-- **Dilated rational reduction in `LaurentSeries`**: whenever $Q_k(t_\alpha) \neq 0$, the reduced
dilated series equals $P_k(t_\alpha) / Q_k(t_\alpha)$ in `LaurentSeries (ResidueField O)`. -/
theorem coe_laurentSeries_map_residue_subst_binomialSeries {O : Type*} [CommRing O] [IsLocalRing O]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] O] [CharP (IsLocalRing.ResidueField O) p]
    (R : IntegralRationalPair O) (α : ℤ_[p])
    (hden : Polynomial.aeval (↑(residueBinomialSeries O α) :
        LaurentSeries (IsLocalRing.ResidueField O)) (R.den.map (IsLocalRing.residue O)) ≠ 0) :
    ((PowerSeries.map (IsLocalRing.residue O)
        (R.toSeries.subst (PowerSeries.binomialSeries O α - 1)) :
          (IsLocalRing.ResidueField O)⟦X⟧) : LaurentSeries (IsLocalRing.ResidueField O)) =
      Polynomial.aeval (↑(residueBinomialSeries O α) :
          LaurentSeries (IsLocalRing.ResidueField O)) (R.num.map (IsLocalRing.residue O)) /
        Polynomial.aeval (↑(residueBinomialSeries O α) :
          LaurentSeries (IsLocalRing.ResidueField O)) (R.den.map (IsLocalRing.residue O)) := by
  have hclear := congrArg (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O))
    (aeval_den_mul_map_residue_subst_binomialSeries R α)
  change (((Polynomial.aeval (residueBinomialSeries O α) (R.den.map (IsLocalRing.residue O)) *
      PowerSeries.map (IsLocalRing.residue O)
        (R.toSeries.subst (PowerSeries.binomialSeries O α - 1)) :
          (IsLocalRing.ResidueField O)⟦X⟧) : LaurentSeries (IsLocalRing.ResidueField O))) =
    ((Polynomial.aeval (residueBinomialSeries O α) (R.num.map (IsLocalRing.residue O)) :
      (IsLocalRing.ResidueField O)⟦X⟧) : LaurentSeries (IsLocalRing.ResidueField O)) at hclear
  rw [PowerSeries.coe_mul, coe_laurentSeries_aeval, coe_laurentSeries_aeval] at hclear
  rw [eq_div_iff hden, mul_comm]
  exact hclear

/-- Reduction of $R = (P, Q)$ to $\overline{P}(Z) / \overline{Q}(Z)$ in
`RatFunc (IsLocalRing.ResidueField O)`. -/
noncomputable def IntegralRationalPair.toResidueRatFunc {O : Type*} [CommRing O] [IsLocalRing O]
    (R : IntegralRationalPair O) : RatFunc (IsLocalRing.ResidueField O) :=
  algebraMap _ _ (R.num.map (IsLocalRing.residue O)) /
    algebraMap _ _ (R.den.map (IsLocalRing.residue O))

@[simp]
theorem toResidueRatFunc_eq_zero_iff {O : Type*} [CommRing O] [IsLocalRing O]
    (R : IntegralRationalPair O) :
    R.toResidueRatFunc = 0 ↔ R.num.map (IsLocalRing.residue O) = 0 := by
  have hden : algebraMap (IsLocalRing.ResidueField O)[X] (RatFunc (IsLocalRing.ResidueField O))
      (R.den.map (IsLocalRing.residue O)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (den_map_residue_ne_zero R)
  rw [IntegralRationalPair.toResidueRatFunc, div_eq_zero_iff, or_iff_left hden]
  exact ⟨fun h ↦ RatFunc.algebraMap_injective _ (by simpa using h), fun h ↦ by simp [h]⟩

theorem ne_zero_and_seriesMu_toSeries_eq_zero_iff_toResidueRatFunc_ne_zero
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (R : IntegralRationalPair O) :
    (R.toSeries ≠ 0 ∧ TauCeti.Iwasawa.seriesMu O R.toSeries = 0) ↔
      R.toResidueRatFunc ≠ 0 := by
  rw [ne_zero_and_seriesMu_toSeries_eq_zero_iff_num_map_residue_ne_zero, not_iff_not,
    toResidueRatFunc_eq_zero_iff]

theorem toResidueRatFunc_add {O : Type*} [CommRing O] [IsLocalRing O]
    (R₁ R₂ : IntegralRationalPair O) :
    (R₁.add R₂).toResidueRatFunc = R₁.toResidueRatFunc + R₂.toResidueRatFunc := by
  have hd₁ : algebraMap (IsLocalRing.ResidueField O)[X] (RatFunc (IsLocalRing.ResidueField O))
      (R₁.den.map (IsLocalRing.residue O)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (den_map_residue_ne_zero R₁)
  have hd₂ : algebraMap (IsLocalRing.ResidueField O)[X] (RatFunc (IsLocalRing.ResidueField O))
      (R₂.den.map (IsLocalRing.residue O)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (den_map_residue_ne_zero R₂)
  simp only [IntegralRationalPair.toResidueRatFunc, IntegralRationalPair.add, Polynomial.map_add,
    Polynomial.map_mul, map_add, map_mul]
  rw [div_add_div _ _ hd₁ hd₂]
  ring

theorem toResidueRatFunc_mul {O : Type*} [CommRing O] [IsLocalRing O]
    (R₁ R₂ : IntegralRationalPair O) :
    (R₁.mul R₂).toResidueRatFunc = R₁.toResidueRatFunc * R₂.toResidueRatFunc := by
  simp only [IntegralRationalPair.toResidueRatFunc, IntegralRationalPair.mul, Polynomial.map_mul,
    map_mul, div_mul_div_comm]

end DilatedLaurentReduction

/-! ### 4. Concrete non-vacuity witnesses and sharpness counterexample over $\mathbb{Z}_p$ -/

section WitnessesAndSharpness

theorem charP_residueField_padicInt (p : ℕ) [Fact p.Prime] :
    CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
  ⟨fun n ↦ by
    rw [← PadicInt.residueField.injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (ZMod p) p]⟩

theorem twoSubVarInv_padic_witness (p : ℕ) [Fact p.Prime] :
    let R := IntegralRationalPair.twoSubVarInv ℤ_[p]
    Nontrivial ℤ_[p]⟦X⟧ ∧ R.toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] R.toSeries = 0 ∧ R.toResidueRatFunc ≠ 0 := by
  intro R
  have hnum : R.num.map (IsLocalRing.residue ℤ_[p]) ≠ 0 := by
    rw [IntegralRationalPair.twoSubVarInv_num, Polynomial.map_one]
    exact one_ne_zero
  obtain ⟨hne, hmu⟩ :=
    (ne_zero_and_seriesMu_toSeries_eq_zero_iff_num_map_residue_ne_zero R).mpr hnum
  exact ⟨inferInstance, hne, hmu,
    (ne_zero_and_seriesMu_toSeries_eq_zero_iff_toResidueRatFunc_ne_zero R).mp ⟨hne, hmu⟩⟩

theorem ofPoly_C_p_padic_witness (p : ℕ) [Fact p.Prime] :
    let R := IntegralRationalPair.ofPoly ℤ_[p] (Polynomial.C (p : ℤ_[p]))
    R.toSeries = PowerSeries.C (p : ℤ_[p]) ∧ R.toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] R.toSeries = 1 ∧ R.toResidueRatFunc = 0 := by
  intro R
  have hser : R.toSeries = PowerSeries.C (p : ℤ_[p]) := by
    rw [toSeries_ofPoly, Polynomial.C_comp, Polynomial.coe_C]
  have hCp_ne : (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr PadicInt.irreducible_p.ne_zero
  have hmu : TauCeti.Iwasawa.seriesMu ℤ_[p] R.toSeries = 1 := by
    rw [hser]
    simpa only [pow_one] using TauCeti.Iwasawa.seriesMu_C_pow PadicInt.irreducible_p 1
  have hrat : R.toResidueRatFunc = 0 := by
    rw [toResidueRatFunc_eq_zero_iff, IntegralRationalPair.ofPoly_num, Polynomial.map_C]
    have hres0 : IsLocalRing.residue ℤ_[p] (p : ℤ_[p]) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
    rw [hres0, map_zero]
  exact ⟨hser, hser ▸ hCp_ne, hmu, hrat⟩

theorem padic_two_and_three_rational_witness :
    (IntegralRationalPair.twoSubVarInv ℤ_[2]).toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2] (IntegralRationalPair.twoSubVarInv ℤ_[2]).toSeries = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[2]
        (IntegralRationalPair.ofPoly ℤ_[2] (Polynomial.C (2 : ℤ_[2]))).toSeries = 1 ∧
      (IntegralRationalPair.twoSubVarInv ℤ_[3]).toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3] (IntegralRationalPair.twoSubVarInv ℤ_[3]).toSeries = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[3]
        (IntegralRationalPair.ofPoly ℤ_[3] (Polynomial.C (3 : ℤ_[3]))).toSeries = 1 ∧
      (IntegralRationalPair.unitShiftInv ℤ_[3] (-1 : ℤ_[3]ˣ)).toSeries.constantCoeff = -1 := by
  obtain ⟨-, h2_ne, h2_mu0, -⟩ := twoSubVarInv_padic_witness 2
  obtain ⟨-, -, h2_mu1, -⟩ := ofPoly_C_p_padic_witness 2
  obtain ⟨-, h3_ne, h3_mu0, -⟩ := twoSubVarInv_padic_witness 3
  obtain ⟨-, -, h3_mu1, -⟩ := ofPoly_C_p_padic_witness 3
  have hunit : (IntegralRationalPair.unitShiftInv ℤ_[3] (-1 : ℤ_[3]ˣ)).toSeries.constantCoeff =
      -1 := by
    rw [constantCoeff_toSeries_unitShiftInv]
    simp
  exact ⟨h2_ne, h2_mu0, h2_mu1, h3_ne, h3_mu0, h3_mu1, hunit⟩

theorem linear_comb_seriesMu_padic_witness (p : ℕ) [Fact p.Prime] :
    let G : Bool → ℤ_[p]⟦X⟧ := fun b ↦ if b then PowerSeries.X else 1
    let c₀ : Bool → ℤ_[p] := fun b ↦ if b then (p : ℤ_[p]) else 1
    let c₁ : Bool → ℤ_[p] := fun b ↦ if b then (p : ℤ_[p]) ^ 2 else (p : ℤ_[p])
    ∑ i ∈ (Finset.univ : Finset Bool), c₀ i • G i ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] (∑ i ∈ (Finset.univ : Finset Bool), c₀ i • G i) = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[p] (∑ i ∈ (Finset.univ : Finset Bool), c₁ i • G i) = 1 := by
  intro G c₀ c₁
  have hlin : ∀ b : Bool → IsLocalRing.ResidueField ℤ_[p],
      ∑ i ∈ (Finset.univ : Finset Bool),
        b i • PowerSeries.map (IsLocalRing.residue ℤ_[p]) (G i) = 0 →
      ∀ i ∈ (Finset.univ : Finset Bool), b i = 0 := fun b hb i _ ↦ by
    cases i
    · simpa [G, Fintype.sum_bool] using congrArg (PowerSeries.coeff 0) hb
    · simpa [G, Fintype.sum_bool] using congrArg (PowerSeries.coeff 1) hb
  have hc₀_ne : ∃ i ∈ (Finset.univ : Finset Bool), c₀ i ≠ 0 :=
    ⟨false, Finset.mem_univ _, one_ne_zero⟩
  have hc₀_unit : ∃ i ∈ (Finset.univ : Finset Bool), IsUnit (c₀ i) :=
    ⟨false, Finset.mem_univ _, isUnit_one⟩
  have hc₁_ne : ∃ i ∈ (Finset.univ : Finset Bool), c₁ i ≠ 0 :=
    ⟨false, Finset.mem_univ _, PadicInt.irreducible_p.ne_zero⟩
  have hmu₁_coe := coe_seriesMu_sum_smul_eq_inf_addVal Finset.univ hlin hc₁_ne
  have hinf₁ : (Finset.univ : Finset Bool).inf
      (fun i ↦ IsDiscreteValuationRing.addVal ℤ_[p] (c₁ i)) = 1 := by
    have htrue : IsDiscreteValuationRing.addVal ℤ_[p] (c₁ true) = 2 :=
      PadicInt.irreducible_p.addVal_pow 2
    have hfalse : IsDiscreteValuationRing.addVal ℤ_[p] (c₁ false) = 1 :=
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv, Finset.inf_insert, Finset.inf_singleton, htrue, hfalse]
    exact min_eq_right (by decide)
  rw [hinf₁] at hmu₁_coe
  exact ⟨sum_smul_ne_zero_of_residue_linearIndependent Finset.univ hlin hc₀_ne,
    seriesMu_sum_smul_eq_zero_of_exists_isUnit Finset.univ hlin hc₀_unit,
    Nat.cast_inj (R := ℕ∞) |>.mp hmu₁_coe⟩

/-- **Sharpness of `IsUnit (den.eval 1)`**: for $Q(Z) = Z - 1 \in \mathbb{Z}_p[Z]$, one has
$Q(1) = 0 \notin \mathbb{Z}_p^\times$ and no $F \in \mathbb{Z}_p\llbracket X \rrbracket$ satisfies
$Q(1 + X) \cdot F = 1$. -/
theorem not_exists_shifted_mul_eq_one_sub_one_padic (p : ℕ) [Fact p.Prime] :
    let Q : ℤ_[p][X] := Polynomial.X - 1
    ¬ IsUnit (Q.eval 1) ∧
      ¬ ∃ F : ℤ_[p]⟦X⟧, ((Q.comp (Polynomial.X + 1) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) * F = 1 := by
  intro Q
  refine ⟨?_, ?_⟩
  · have heval : Q.eval 1 = 0 := by simp [Q]
    exact heval ▸ not_isUnit_zero
  · rintro ⟨F, hF⟩
    have hc := congrArg PowerSeries.constantCoeff hF
    have hQshift : Q.comp (Polynomial.X + 1) = Polynomial.X := by
      simp only [Q, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
      ring
    rw [hQshift, Polynomial.coe_X, map_mul, PowerSeries.constantCoeff_X, zero_mul, map_one] at hc
    exact zero_ne_one hc

end WitnessesAndSharpness

end Iwasawa.RationalReduction
