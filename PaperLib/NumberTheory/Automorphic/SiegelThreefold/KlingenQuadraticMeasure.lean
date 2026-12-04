/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Iwasawa.SinnottRationalIndependence
public import PaperLib.NumberTheory.LSeries.DirichletZero
public import TauCeti.NumberTheory.DirichletCharacter.LValues
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation

import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Count

/-!
# Quadratic-Twist $p$-adic Measures, Kummer Congruences, and Sinnott $\mu = 0$ Nonvanishing

Develops the $p$-adic measure, Mahler-derivation, Kummer-congruence, and Sinnott
rational-function independence infrastructure for algebraic special $L$-values
$L^{\mathrm{alg}}(1 - r, \psi \otimes \chi_D) = -B_{r, \psi \chi_D} / r$ (at odd critical
weights $r = 2 m + 1$) of Dirichlet characters $\psi$ twisted by quadratic Kronecker characters
$\chi_D$, following Washington (1978, 1997), Sinnott (1984, 1987), Stevens (1985), and Hsieh
(2012):

1. **Quadratic-twist characters and $\ell$-depleted integral rational pairs**: defines
   `quadTwistChar`, `dirichletDepletedRatPair`, `quadTwistRatPair`, `quadTwistDepletedRatPair`,
   and the $\mathcal{O}$-integral special values `algDirichletLValue`, `algQuadTwistLValue`, and
   their $\ell$-depleted variants via Mahler iterates $\partial = (1 + X)\frac{d}{dX}$.
2. **Exponential generating function and unconditional $\mathcal{O}$-integrality**: proves
   $X \cdot H_\chi(e^X - 1) = \sum_{n \ge 0} (-B_{n, \chi} / n!) X^n$, deducing unconditional
   $\mathcal{O}$-integrality of $-B_{r, \psi \chi_D} / r$ whenever $M |D| \in \mathcal{O}^\times$
   and $\psi \otimes \chi_D \neq 1$, Euler-factor depletion, opposite-parity vanishing, and the
   complex critical $L$-value bridge.
3. **Characteristic-$\ell$ Mahler periodicity and exact Kummer congruences**: proves
   $\partial^\ell = \partial$ in characteristic $\ell$,
   $\partial^{\ell - 1} \bar{H}_\chi = \overline{H_\chi^{[\ell]}}$, higher-weight Kummer
   congruences across $r_1 \equiv r_2 \pmod{\ell - 1}$, and the unit-transfer equivalence
   `IsUnit (L^{alg}(-2m)) ↔ IsUnit (1 - (ψ ⊗ χ_D)(ℓ)) ∧ IsUnit (L^{alg}(0))` for $(\ell-1) \mid 2m$.
4. **Sinnott rational-function independence, $\mu = 0$, and Washington cofinite nonvanishing**:
   proves $R - c R^n \notin k$ for all $c \in k$, residue non-constancy for every $\ell$-depleted
   quadratic-twist pair, exact $\mu = \min v_{\mathcal{O}}(w_i)$ and $\mu = 0$ (including rank-$2$
   `quadIndepPair ℓ`), and Washington's cofinite nonvanishing across infinite twist sets.

## Main declarations

* `quadTwistChar`, `dirichletDepletedRatPair`, `quadTwistRatPair`, `quadTwistDepletedRatPair`,
  `algDirichletLValue`, `algDirichletLValueDepleted`, `algQuadTwistLValue`,
  `algQuadTwistLValueDepleted`, `map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div`,
  `map_algQuadTwistLValueDepleted_eq`, `algQuadTwistLValue_eq_zero_of_opposite_parity`,
  `algQuadTwistLValue_complex_critical_bridge`, `iterate_mahlerDerivation_charP_eq`,
  `iterate_mahlerDerivation_pred_map_dirichletSeries_eq_depleted`,
  `kummer_congruence_algDirichletLValue_higher`, `kummer_congruence_algQuadTwistLValue_to_zero`,
  `isUnit_algQuadTwistLValue_iff_of_dvd_two_mul`, `sub_C_mul_pow_notMem_range_C`,
  `dirichletDepletedRatPair_toResidueRatFunc_notMem_range_C`,
  `sinnott_quadTwist_depleted_residue_linearIndependent`,
  `sinnott_quadTwist_depleted_coe_seriesMu`, `sinnott_quadTwist_depleted_seriesMu_eq_zero`,
  `sinnott_quadTwist_depleted_rankTwo_mu_eq_zero`, `washington_cofinite_rootOfUnity_nonvanishing`.

## References

* M.-L. Hsieh, *Special values of anticyclotomic Rankin--Selberg $L$-functions*, Doc. Math.
  **17** (2012), 147--189.
* S. Lang, *Cyclotomic Fields I and II*, 2nd ed., GTM **121**, Springer, New York, 1990.
* W. Sinnott, *Invent. Math.* **75** (1984), 273--282; **89** (1987), 139--157.
* L. C. Washington, *Invent. Math.* **49** (1978), 87--97; *Introduction to Cyclotomic Fields*,
  2nd ed., GTM **83**, Springer, New York, 1997.
-/

public section

noncomputable section

open Iwasawa Iwasawa.BernoulliRational Iwasawa.RationalReduction
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticMeasure

/-! ### 1. Quadratic-Twist Characters, $\ell$-Depleted Rational Pairs, and Algebraic $L$-Values -/

section QuadTwistAndDepletion

/-- The quadratic-twist Dirichlet character `ψ ⊗ χ_D` modulo `M * D.natAbs` over any commutative
ring `O`, defined by multiplying the pullbacks of `ψ : DirichletCharacter O M` and the Kronecker
character `TauCeti.kroneckerChar O D hD hD₀`. -/
def quadTwistChar {O : Type*} [CommRing O] {M : ℕ} (ψ : DirichletCharacter O M) {D : ℤ}
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) :
    DirichletCharacter O (M * D.natAbs) where
  toFun x :=
    ψ (ZMod.castHom (dvd_mul_right M D.natAbs) (ZMod M) x) *
      TauCeti.kroneckerChar O D hD hD₀
        (ZMod.castHom (dvd_mul_left D.natAbs M) (ZMod D.natAbs) x)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    ring
  map_nonunit' x hx := by
    by_cases hM : IsUnit (ZMod.castHom (dvd_mul_right M D.natAbs) (ZMod M) x)
    · by_cases hK : IsUnit (ZMod.castHom (dvd_mul_left D.natAbs M) (ZMod D.natAbs) x)
      · exfalso
        apply hx
        rcases eq_or_ne M 0 with rfl | hM0
        · let e : ZMod (0 * D.natAbs) ≃+* ZMod 0 := ZMod.ringEquivCongr (zero_mul D.natAbs)
          have he : ZMod.castHom (dvd_mul_right 0 D.natAbs) (ZMod 0) x = e x := by
            obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
            simp [e]
          rw [he] at hM
          simpa using hM.map e.symm.toRingHom
        · have hDnat : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD₀
          have : NeZero M := ⟨hM0⟩
          have : NeZero D.natAbs := ⟨hDnat⟩
          have : NeZero (M * D.natAbs) := ⟨mul_ne_zero hM0 hDnat⟩
          rw [← ZMod.natCast_zmod_val x] at hM hK ⊢
          rw [map_natCast (ZMod.castHom _ _), ZMod.isUnit_iff_coprime] at hM
          rw [map_natCast (ZMod.castHom _ _), ZMod.isUnit_iff_coprime] at hK
          exact (ZMod.isUnit_iff_coprime x.val (M * D.natAbs)).mpr (hM.mul_right hK)
      · rw [(TauCeti.kroneckerChar O D hD hD₀).map_nonunit hK, mul_zero]
    · rw [ψ.map_nonunit hM, zero_mul]

/-- Definitional evaluation formula for `quadTwistChar`. -/
theorem quadTwistChar_apply {O : Type*} [CommRing O] {M : ℕ} (ψ : DirichletCharacter O M) {D : ℤ}
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (x : ZMod (M * D.natAbs)) :
    quadTwistChar ψ hD hD₀ x =
      ψ (ZMod.castHom (dvd_mul_right M D.natAbs) (ZMod M) x) *
        TauCeti.kroneckerChar O D hD hD₀
          (ZMod.castHom (dvd_mul_left D.natAbs M) (ZMod D.natAbs) x) := by
  rw [quadTwistChar]; rfl

/-- Evaluation of `quadTwistChar` at a natural number `n`. -/
@[simp]
theorem quadTwistChar_natCast {O : Type*} [CommRing O] {M : ℕ} (ψ : DirichletCharacter O M) {D : ℤ}
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (n : ℕ) :
    quadTwistChar ψ hD hD₀ (n : ZMod (M * D.natAbs)) =
      ψ n * (TauCeti.kroneckerSym D n : O) := by
  rw [quadTwistChar_apply, map_natCast (ZMod.castHom _ _), map_natCast (ZMod.castHom _ _),
    TauCeti.kroneckerChar_natCast]

/-- Evaluation of `quadTwistChar` at an integer `a`. -/
@[simp]
theorem quadTwistChar_intCast {O : Type*} [CommRing O] {M : ℕ} (ψ : DirichletCharacter O M) {D : ℤ}
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (a : ℤ) :
    quadTwistChar ψ hD hD₀ (a : ZMod (M * D.natAbs)) =
      ψ a * (TauCeti.kroneckerSym D a : O) := by
  rw [quadTwistChar_apply, map_intCast (ZMod.castHom (dvd_mul_right M D.natAbs) (ZMod M)),
    map_intCast (ZMod.castHom (dvd_mul_left D.natAbs M) (ZMod D.natAbs)),
    TauCeti.kroneckerChar_intCast]

/-- Parity of `quadTwistChar`: `(ψ ⊗ χ_D)(-1) = ψ(-1) * sign(D)`. -/
@[simp]
theorem quadTwistChar_neg_one {O : Type*} [CommRing O] {M : ℕ} (ψ : DirichletCharacter O M) {D : ℤ}
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) :
    quadTwistChar ψ hD hD₀ (-1) = ψ (-1) * (D.sign : O) := by
  rw [quadTwistChar_apply, map_neg (ZMod.castHom _ _), map_one (ZMod.castHom _ _),
    map_neg (ZMod.castHom _ _), map_one (ZMod.castHom _ _), TauCeti.kroneckerChar_neg_one]

/-- Base change of `quadTwistChar` along any ring homomorphism `φ : O →+* O'`. -/
@[simp]
theorem quadTwistChar_ringHomComp {O O' : Type*} [CommRing O] [CommRing O'] (φ : O →+* O')
    {M : ℕ} (ψ : DirichletCharacter O M) {D : ℤ} (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4])
    (hD₀ : D ≠ 0) :
    (quadTwistChar ψ hD hD₀).ringHomComp φ = quadTwistChar (ψ.ringHomComp φ) hD hD₀ := by
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  ext x
  simp only [MulChar.ringHomComp_apply, quadTwistChar_apply, map_mul]
  congr 1
  rw [← ZMod.natCast_zmod_val (ZMod.castHom (dvd_mul_left D.natAbs M) (ZMod D.natAbs) x),
    TauCeti.kroneckerChar_natCast, TauCeti.kroneckerChar_natCast, map_intCast]

/-- Any odd quadratic twist (`(ψ ⊗ χ_D)(-1) = -1`) over a ring with `2 ≠ 0` is nontrivial. -/
theorem quadTwistChar_ne_one_of_odd {O : Type*} [CommRing O] [NeZero (2 : O)] {M : ℕ}
    {ψ : DirichletCharacter O M} {D : ℤ} (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
    (hodd : ψ (-1) * (D.sign : O) = -1) :
    quadTwistChar ψ hD hD₀ ≠ 1 := by
  intro h1
  have hval := congrArg (fun χ : DirichletCharacter O (M * D.natAbs) ↦ χ (-1)) h1
  rw [quadTwistChar_neg_one, hodd, MulChar.one_apply isUnit_one.neg] at hval
  exact NeZero.ne (2 : O) (by linear_combination -hval)

/-- Twisting an even character (`ψ(-1) = 1`) by a negative discriminant `D < 0` yields a
nontrivial odd character whenever `(2 : O) ≠ 0`. -/
theorem quadTwistChar_ne_one_of_even_neg {O : Type*} [CommRing O] [NeZero (2 : O)] {M : ℕ}
    {ψ : DirichletCharacter O M} (hψ : ψ (-1) = 1) {D : ℤ}
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hDneg : D < 0) :
    quadTwistChar ψ hD hDneg.ne ≠ 1 := by
  refine quadTwistChar_ne_one_of_odd hD hDneg.ne ?_
  rw [hψ, Int.sign_eq_neg_one_of_neg hDneg, one_mul, Int.cast_neg, Int.cast_one]

/-- The `ℓ`-depleted `O`-integral rational pair representing
`R_χ^{[ℓ]}(Z) = R_χ(Z) - χ(ℓ) R_χ(Z ^ ℓ)` for a Dirichlet character `χ` modulo `f`. -/
def dirichletDepletedRatPair {O : Type*} [CommRing O] {f : ℕ} (hf : IsUnit (algebraMap ℤ O f))
    (χ : DirichletCharacter O f) (ℓ : ℕ) : IntegralRationalPair O :=
  (Iwasawa.dirichletBernoulliPair hf χ).sub
    (((Iwasawa.dirichletBernoulliPair hf χ).powComp ℓ).smul (χ ℓ))

/-- Power-series expansion of `dirichletDepletedRatPair`:
`H_χ^{[ℓ]}(X) = H_χ(X) - χ(ℓ) • H_χ((1 + X) ^ ℓ - 1)`. -/
@[simp]
theorem dirichletDepletedRatPair_toSeries {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) (ℓ : ℕ) :
    (dirichletDepletedRatPair hf χ ℓ).toSeries =
      (Iwasawa.dirichletBernoulliPair hf χ).toSeries -
        χ ℓ • (Iwasawa.dirichletBernoulliPair hf χ).toSeries.subst
          ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1) := by
  rw [dirichletDepletedRatPair, RationalReduction.toSeries_sub, RationalReduction.toSeries_smul,
    RationalReduction.toSeries_powComp]

private lemma map_dirichletCharPoly {O O' : Type*} [CommRing O] [CommRing O'] (φ : O →+* O')
    {f : ℕ} (χ : DirichletCharacter O f) :
    (dirichletCharPoly χ).map φ = dirichletCharPoly (χ.ringHomComp φ) := by
  ext m
  rw [Polynomial.coeff_map, coeff_dirichletCharPoly, coeff_dirichletCharPoly]
  split_ifs <;> simp

/-- Base change of `dirichletBernoulliPair` along any ring homomorphism `φ : O →+* O'`. -/
theorem dirichletBernoulliPair_mapRingHom {O O' : Type*} [CommRing O] [CommRing O'] (φ : O →+* O')
    {f : ℕ} (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) :
    (Iwasawa.dirichletBernoulliPair hf χ).mapRingHom φ =
      Iwasawa.dirichletBernoulliPair (by simpa [map_intCast] using hf.map φ)
        (χ.ringHomComp φ) := by
  apply IntegralRationalPair.ext
  · change (dirichletNumPoly χ).map φ = dirichletNumPoly (χ.ringHomComp φ)
    have hmon : (Polynomial.X - 1 : O'[X]).Monic := Polynomial.monic_X_sub_C 1
    apply hmon.isRegular.left
    dsimp only
    have h1 := congrArg (Polynomial.map φ) (mul_dirichletNumPoly_eq χ)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sub, Polynomial.map_C, map_sum, map_dirichletCharPoly] at h1
    rw [h1, mul_dirichletNumPoly_eq]
    rfl
  · change ((bernoulliGeomPoly f).map (Int.castRingHom O)).map φ =
      (bernoulliGeomPoly f).map (Int.castRingHom O')
    rw [Polynomial.map_map, RingHom.ext_int (φ.comp (Int.castRingHom O)) (Int.castRingHom O')]

/-- Base change of `dirichletDepletedRatPair` along any ring homomorphism `φ : O →+* O'`. -/
theorem dirichletDepletedRatPair_mapRingHom {O O' : Type*} [CommRing O] [CommRing O']
    (φ : O →+* O') {f : ℕ} (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) (ℓ : ℕ) :
    (dirichletDepletedRatPair hf χ ℓ).mapRingHom φ =
      dirichletDepletedRatPair (by simpa [map_intCast] using hf.map φ) (χ.ringHomComp φ) ℓ := by
  have hf' : IsUnit (algebraMap ℤ O' f) := by simpa [map_intCast] using hf.map φ
  have hbase := dirichletBernoulliPair_mapRingHom φ hf χ
  have hnum : (Iwasawa.dirichletBernoulliPair hf χ).num.map φ =
      (Iwasawa.dirichletBernoulliPair hf' (χ.ringHomComp φ)).num :=
    congrArg IntegralRationalPair.num hbase
  have hden : (Iwasawa.dirichletBernoulliPair hf χ).den.map φ =
      (Iwasawa.dirichletBernoulliPair hf' (χ.ringHomComp φ)).den :=
    congrArg IntegralRationalPair.den hbase
  apply IntegralRationalPair.ext
  · change ((Iwasawa.dirichletBernoulliPair hf χ).num *
        ((Iwasawa.dirichletBernoulliPair hf χ).den.comp (Polynomial.X ^ ℓ)) -
      (χ ℓ • ((Iwasawa.dirichletBernoulliPair hf χ).num.comp (Polynomial.X ^ ℓ))) *
        (Iwasawa.dirichletBernoulliPair hf χ).den).map φ = _
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_comp,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hnum, hden]
    change _ = (Iwasawa.dirichletBernoulliPair hf' (χ.ringHomComp φ)).num *
        ((Iwasawa.dirichletBernoulliPair hf' (χ.ringHomComp φ)).den.comp (Polynomial.X ^ ℓ)) -
      ((χ.ringHomComp φ) ℓ • ((Iwasawa.dirichletBernoulliPair hf' (χ.ringHomComp φ)).num.comp
        (Polynomial.X ^ ℓ))) * (Iwasawa.dirichletBernoulliPair hf' (χ.ringHomComp φ)).den
    rw [Polynomial.smul_eq_C_mul, MulChar.ringHomComp_apply]
  · change ((Iwasawa.dirichletBernoulliPair hf χ).den *
        ((Iwasawa.dirichletBernoulliPair hf χ).den.comp (Polynomial.X ^ ℓ))).map φ = _
    rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hden]
    rfl

/-- The `O`-integral rational pair attached to the quadratic twist `ψ ⊗ χ_D`. -/
def quadTwistRatPair {O : Type*} [CommRing O] {M : ℕ} {D : ℤ}
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) : IntegralRationalPair O :=
  Iwasawa.dirichletBernoulliPair hf (quadTwistChar ψ hD hD₀)

/-- The `ℓ`-depleted `O`-integral rational pair attached to `ψ ⊗ χ_D`. -/
def quadTwistDepletedRatPair {O : Type*} [CommRing O] {M : ℕ} {D : ℤ}
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (ℓ : ℕ) : IntegralRationalPair O :=
  dirichletDepletedRatPair hf (quadTwistChar ψ hD hD₀) ℓ

/-- The `O`-integral algebraic special value `L^{alg}(1 - r, χ) = -B_{r, χ} / r` defined via the
`(r - 1)`-th Mahler derivative of `dirichletBernoulliPair hf χ` at `X = 0`. -/
def algDirichletLValue {O : Type*} [CommRing O] {f : ℕ} (hf : IsUnit (algebraMap ℤ O f))
    (χ : DirichletCharacter O f) (r : ℕ) : O :=
  PowerSeries.constantCoeff
    ((PowerSeries.mahlerDerivation O)^[r - 1] (Iwasawa.dirichletBernoulliPair hf χ).toSeries)

/-- The `ℓ`-depleted `O`-integral algebraic special value
`(1 - χ(ℓ) ℓ^{r - 1}) L^{alg}(1 - r, χ)`. -/
def algDirichletLValueDepleted {O : Type*} [CommRing O] {f : ℕ} (hf : IsUnit (algebraMap ℤ O f))
    (χ : DirichletCharacter O f) (ℓ r : ℕ) : O :=
  PowerSeries.constantCoeff
    ((PowerSeries.mahlerDerivation O)^[r - 1] (dirichletDepletedRatPair hf χ ℓ).toSeries)

/-- The `O`-integral algebraic special value `L^{alg}(1 - r, ψ ⊗ χ_D)`. -/
def algQuadTwistLValue {O : Type*} [CommRing O] {M : ℕ} {D : ℤ}
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (r : ℕ) : O :=
  algDirichletLValue hf (quadTwistChar ψ hD hD₀) r

/-- The `ℓ`-depleted `O`-integral algebraic special value
`(1 - (ψ ⊗ χ_D)(ℓ) ℓ^{r - 1}) L^{alg}(1 - r, ψ ⊗ χ_D)`. -/
def algQuadTwistLValueDepleted {O : Type*} [CommRing O] {M : ℕ} {D : ℤ}
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (ℓ r : ℕ) : O :=
  algDirichletLValueDepleted hf (quadTwistChar ψ hD hD₀) ℓ r

/-- At `r = 1`, `algDirichletLValue hf χ 1` is the constant term of `dirichletBernoulliPair`. -/
@[simp] theorem algDirichletLValue_one {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) :
    algDirichletLValue hf χ 1 = (Iwasawa.dirichletBernoulliPair hf χ).toSeries.constantCoeff := by
  rw [algDirichletLValue]; rfl

/-- Constant-term formula for `algDirichletLValue`. -/
theorem algDirichletLValue_eq_constantCoeff {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) (r : ℕ) :
    algDirichletLValue hf χ r =
      PowerSeries.constantCoeff
        ((PowerSeries.mahlerDerivation O)^[r - 1] (Iwasawa.dirichletBernoulliPair hf χ).toSeries) :=
  by rw [algDirichletLValue]

/-- Expansion of `algQuadTwistLValue` via `algDirichletLValue` and `quadTwistChar`. -/
theorem algQuadTwistLValue_eq_algDirichletLValue {O : Type*} [CommRing O] {M : ℕ} {D : ℤ}
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (r : ℕ) :
    algQuadTwistLValue hf ψ hD hD₀ r = algDirichletLValue hf (quadTwistChar ψ hD hD₀) r := by
  rw [algQuadTwistLValue]

/-- At `r = 1`, `algQuadTwistLValue hf ψ hD hD₀ 1` is the constant term of `quadTwistRatPair`. -/
@[simp]
theorem algQuadTwistLValue_one {O : Type*} [CommRing O] {M : ℕ} {D : ℤ}
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) :
    algQuadTwistLValue hf ψ hD hD₀ 1 = (quadTwistRatPair hf ψ hD hD₀).toSeries.constantCoeff := by
  rw [algQuadTwistLValue, algDirichletLValue_one, quadTwistRatPair]

/-- Compatibility of `algDirichletLValue` with any ring homomorphism `φ : O →+* O'`. -/
theorem map_algDirichletLValue {O O' : Type*} [CommRing O] [CommRing O'] (φ : O →+* O')
    {f : ℕ} (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) (r : ℕ) :
    φ (algDirichletLValue hf χ r) =
      algDirichletLValue (by simpa [map_intCast] using hf.map φ) (χ.ringHomComp φ) r := by
  rw [algDirichletLValue, algDirichletLValue, ← PowerSeries.coeff_zero_eq_constantCoeff,
    ← PowerSeries.coeff_map, PowerSeries.map_iterate_mahlerDerivation,
    ← RationalReduction.toSeries_mapRingHom, dirichletBernoulliPair_mapRingHom,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- Compatibility of `algDirichletLValueDepleted` with any ring homomorphism `φ : O →+* O'`. -/
theorem map_algDirichletLValueDepleted {O O' : Type*} [CommRing O] [CommRing O'] (φ : O →+* O')
    {f : ℕ} (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) (ℓ r : ℕ) :
    φ (algDirichletLValueDepleted hf χ ℓ r) =
      algDirichletLValueDepleted (by simpa [map_intCast] using hf.map φ) (χ.ringHomComp φ) ℓ r := by
  rw [algDirichletLValueDepleted, algDirichletLValueDepleted,
    ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_map,
    PowerSeries.map_iterate_mahlerDerivation, ← RationalReduction.toSeries_mapRingHom,
    dirichletDepletedRatPair_mapRingHom, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Compatibility of `algQuadTwistLValue` with any ring homomorphism `φ : O →+* O'`. -/
theorem map_algQuadTwistLValue {O O' : Type*} [CommRing O] [CommRing O'] (φ : O →+* O')
    {M : ℕ} {D : ℤ} (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (r : ℕ) :
    φ (algQuadTwistLValue hf ψ hD hD₀ r) =
      algQuadTwistLValue (by simpa [map_intCast] using hf.map φ) (ψ.ringHomComp φ) hD hD₀ r := by
  rw [algQuadTwistLValue, map_algDirichletLValue, quadTwistChar_ringHomComp, algQuadTwistLValue]

private lemma iterate_mahlerDerivation_linear {R : Type*} [CommRing R] (j : ℕ) :
    (∀ A B : R⟦X⟧, (PowerSeries.mahlerDerivation R)^[j] (A + B) =
      (PowerSeries.mahlerDerivation R)^[j] A + (PowerSeries.mahlerDerivation R)^[j] B) ∧
    (∀ (c : R) (A : R⟦X⟧), (PowerSeries.mahlerDerivation R)^[j] (c • A) =
      c • (PowerSeries.mahlerDerivation R)^[j] A) := by
  induction j with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ j ih =>
    refine ⟨fun A B ↦ ?_, fun c A ↦ ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih.1, map_add]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2, Derivation.map_smul]

private lemma iterate_mahlerDerivation_sub_smul {R : Type*} [CommRing R] (k : ℕ) (c : R)
    (A B : R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[k] (A - c • B) =
      (PowerSeries.mahlerDerivation R)^[k] A - c • (PowerSeries.mahlerDerivation R)^[k] B := by
  rw [sub_eq_add_neg, (iterate_mahlerDerivation_linear k).1, ← neg_smul,
    (iterate_mahlerDerivation_linear k).2, neg_smul, ← sub_eq_add_neg]

private lemma mahlerDerivation_subst_pow {O : Type*} [CommRing O] (ℓ : ℕ) (F : O⟦X⟧) :
    PowerSeries.mahlerDerivation O (F.subst ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1)) =
      (ℓ : O) • (PowerSeries.mahlerDerivation O F).subst ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1) := by
  let a : O⟦X⟧ := (1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [a])
  have h1a : (1 + PowerSeries.X : O⟦X⟧) * PowerSeries.derivative (R := O) a =
      (ℓ : O) • (1 + PowerSeries.X : O⟦X⟧) ^ ℓ := by
    dsimp [a]
    rw [map_sub, PowerSeries.derivative_one, sub_zero, PowerSeries.derivative_pow]
    simp only [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, mul_one]
    rcases ℓ with _ | ℓ
    · simp
    · rw [Nat.add_sub_cancel, PowerSeries.smul_eq_C_mul, map_natCast]
      ring
  have hsubst_1X : PowerSeries.subst a (1 + PowerSeries.X : O⟦X⟧) =
      (1 + PowerSeries.X : O⟦X⟧) ^ ℓ := by
    rw [← PowerSeries.coe_substAlgHom ha, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X ha]
    dsimp [a]
    ring
  rw [PowerSeries.mahlerDerivation_apply, PowerSeries.mahlerDerivation_apply,
    PowerSeries.derivative_subst ha, PowerSeries.subst_mul ha, hsubst_1X, ← mul_assoc,
    mul_comm (1 + PowerSeries.X : O⟦X⟧), mul_assoc, h1a, mul_smul_comm,
    mul_comm ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ)]

private lemma iterate_mahlerDerivation_subst_pow {O : Type*} [CommRing O] (ℓ k : ℕ) (F : O⟦X⟧) :
    (PowerSeries.mahlerDerivation O)^[k] (F.subst ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1)) =
      ((ℓ : O) ^ k) • ((PowerSeries.mahlerDerivation O)^[k] F).subst
        ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mahlerDerivation_subst_pow,
      (iterate_mahlerDerivation_linear k).2, ih, smul_smul, ← pow_succ']

/-- Exact Euler-factor depletion identity in `O` (without assuming `O` is a `ℚ`-algebra):
`algDirichletLValueDepleted hf χ ℓ r = (1 - χ ℓ * ℓ ^ (r - 1)) * algDirichletLValue hf χ r`. -/
theorem algDirichletLValueDepleted_eq_mul {O : Type*} [CommRing O] {f : ℕ}
    (hf : IsUnit (algebraMap ℤ O f)) (χ : DirichletCharacter O f) (ℓ r : ℕ) :
    algDirichletLValueDepleted hf χ ℓ r =
      (1 - χ ℓ * (ℓ : O) ^ (r - 1)) * algDirichletLValue hf χ r := by
  rw [algDirichletLValueDepleted, algDirichletLValue, dirichletDepletedRatPair_toSeries,
    iterate_mahlerDerivation_sub_smul, iterate_mahlerDerivation_subst_pow, map_sub,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, map_mul,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C]
  have ha0 : ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1).constantCoeff = 0 := by simp
  have hcsubst :
      PowerSeries.constantCoeff
          (((PowerSeries.mahlerDerivation O)^[r - 1]
            (Iwasawa.dirichletBernoulliPair hf χ).toSeries).subst
            ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1)) =
        PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation O)^[r - 1]
          (Iwasawa.dirichletBernoulliPair hf χ).toSeries) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst_eq_sum_range _ ha0 0, Finset.sum_range_one, pow_zero]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hcsubst]
  ring

/-- Quadratic-twist specialization of the Euler-factor depletion identity in `O`. -/
theorem algQuadTwistLValueDepleted_eq_mul {O : Type*} [CommRing O] {M : ℕ} {D : ℤ}
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) (ψ : DirichletCharacter O M)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (ℓ r : ℕ) :
    algQuadTwistLValueDepleted hf ψ hD hD₀ ℓ r =
      (1 - quadTwistChar ψ hD hD₀ ℓ * (ℓ : O) ^ (r - 1)) *
        algQuadTwistLValue hf ψ hD hD₀ r :=
  algDirichletLValueDepleted_eq_mul hf (quadTwistChar ψ hD hD₀) ℓ r

end QuadTwistAndDepletion

/-! ### 2. Exponential Generating Function, Unconditional Integrality, and Complex Bridge -/

section ExponentialGeneratingAndIntegrality

private lemma dirichletCharPoly_eq_sum {O : Type*} [CommRing O] {f : ℕ}
    (χ : DirichletCharacter O f) :
    dirichletCharPoly χ = ∑ a ∈ Finset.range f, Polynomial.C (χ a) * Polynomial.X ^ a := by
  ext m
  rw [coeff_dirichletCharPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  by_cases hm : m < f
  · rw [ite_eq_left hm, Finset.sum_eq_single m]
    · simp
    · intro a _ ham; exact ite_eq_right (Ne.symm ham)
    · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
  · rw [ite_eq_right hm, eq_comm]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have haf : a < f := Finset.mem_range.mp ha
    exact ite_eq_right (by omega)

private lemma shifted_dirichletCharPoly_coe {O : Type*} [CommRing O] {f : ℕ}
    (χ : DirichletCharacter O f) :
    (((dirichletCharPoly χ).comp (Polynomial.X + 1) : O[X]) : O⟦X⟧) =
      ∑ a ∈ Finset.range f, PowerSeries.C (χ a) * (1 + PowerSeries.X : O⟦X⟧) ^ a := by
  rw [dirichletCharPoly_eq_sum, Polynomial.sum_comp,
    show ∀ P : O[X], (P : O⟦X⟧) = Polynomial.coeToPowerSeries.ringHom P from fun _ ↦ rfl, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change (((Polynomial.C (χ a) * Polynomial.X ^ a).comp (Polynomial.X + 1) : O[X]) : O⟦X⟧) = _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_add,
    Polynomial.coe_X, Polynomial.coe_one, add_comm (PowerSeries.X : O⟦X⟧) 1]

/-- Fundamental rational-function clearing identity in `O⟦X⟧`:
`(1 - (1 + X) ^ f) * H_χ(X) = ∑_{a < f} χ(a) (1 + X) ^ a` for every nontrivial `χ ≠ 1`. -/
theorem one_sub_one_add_X_pow_mul_dirichletSeries {O : Type*} [CommRing O] [IsDomain O] {f : ℕ}
    [NeZero f] (hf : IsUnit (algebraMap ℤ O f)) {χ : DirichletCharacter O f} (hχ : χ ≠ 1) :
    (1 - (1 + PowerSeries.X : O⟦X⟧) ^ f) * (Iwasawa.dirichletBernoulliPair hf χ).toSeries =
      ∑ a ∈ Finset.range f, PowerSeries.C (χ a) * (1 + PowerSeries.X : O⟦X⟧) ^ a := by
  let R := Iwasawa.dirichletBernoulliPair hf χ
  have hG := RationalReduction.shiftedDen_mul_toSeries R
  have hXG : (Polynomial.X : O[X]) * R.shiftedDen = (Polynomial.X + 1) ^ f - 1 := by
    have hm := congrArg (fun P : O[X] ↦ P.comp (Polynomial.X + 1))
      (mul_map_bernoulliGeomPoly (R := O) f)
    change (Polynomial.X : O[X]) *
        (((bernoulliGeomPoly f).map (Int.castRingHom O)).comp (Polynomial.X + 1)) = _
    simpa [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, add_sub_cancel_right] using hm
  have hXP : (Polynomial.X : O[X]) * R.shiftedNum =
      -(dirichletCharPoly χ).comp (Polynomial.X + 1) := by
    have hm := congrArg (fun P : O[X] ↦ P.comp (Polynomial.X + 1))
      (mul_dirichletNumPoly_of_ne_one hχ)
    change (Polynomial.X : O[X]) * ((dirichletNumPoly χ).comp (Polynomial.X + 1)) = _
    simpa [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      Polynomial.neg_comp, add_sub_cancel_right] using hm
  have hXGs : PowerSeries.X * ((R.shiftedDen : O[X]) : O⟦X⟧) =
      (1 + PowerSeries.X : O⟦X⟧) ^ f - 1 := by
    simpa [add_comm (PowerSeries.X : O⟦X⟧) 1] using
      congrArg (Polynomial.coeToPowerSeries.ringHom (R := O)) hXG
  have hXPs : PowerSeries.X * ((R.shiftedNum : O[X]) : O⟦X⟧) =
      -∑ a ∈ Finset.range f, PowerSeries.C (χ a) * (1 + PowerSeries.X : O⟦X⟧) ^ a := by
    simpa [shifted_dirichletCharPoly_coe] using
      congrArg (Polynomial.coeToPowerSeries.ringHom (R := O)) hXP
  calc
    (1 - (1 + PowerSeries.X : O⟦X⟧) ^ f) * R.toSeries
      = -(((1 + PowerSeries.X : O⟦X⟧) ^ f - 1) * R.toSeries) := by ring
    _ = -(PowerSeries.X * (((R.shiftedDen : O[X]) : O⟦X⟧) * R.toSeries)) := by
      rw [← hXGs]; ring
    _ = -(PowerSeries.X * ((R.shiftedNum : O[X]) : O⟦X⟧)) := by rw [hG]
    _ = ∑ a ∈ Finset.range f, PowerSeries.C (χ a) * (1 + PowerSeries.X : O⟦X⟧) ^ a := by
      rw [hXPs, neg_neg]

private lemma generalizedBernoulli_eq_sum_range_of_ne_one {K : Type*} [CommRing K]
    [Algebra ℚ K] {f : ℕ} [NeZero f] {χ : DirichletCharacter K f} (hχ : χ ≠ 1) (n : ℕ) :
    χ.generalizedBernoulli n =
      algebraMap ℚ K ((f : ℚ) ^ ((n : ℤ) - 1)) *
        ∑ a ∈ Finset.range f,
          χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / f)) := by
  have hf1 : f ≠ 1 := fun hf1 ↦ hχ (χ.level_one' hf1)
  rw [DirichletCharacter.generalizedBernoulli_def]
  congr 1
  rw [← ZMod.sum_val_eq_sum_range
    (fun a ↦ χ a * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((a : ℚ) / f)))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ZMod.natCast_zmod_val]
  by_cases ha : a = 0
  · subst ha; simp [χ.map_zero' hf1]
  · simp [ha]

private lemma rescale_bernoulli_generating_function {K : Type*} [CommRing K] [Algebra ℚ K]
    {f : ℕ} [NeZero f] (a : ℕ) :
    (PowerSeries.mk fun n ↦
        algebraMap ℚ K ((f : ℚ) ^ ((n : ℤ) - 1) * (n.factorial : ℚ)⁻¹ *
          (Polynomial.bernoulli n).eval ((a : ℚ) / f))) *
        ((PowerSeries.exp K) ^ f - 1) =
      PowerSeries.X * (PowerSeries.exp K) ^ a := by
  have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hgen := congrArg (PowerSeries.rescale (f : K))
    (Polynomial.bernoulli_generating_function (A := K) (algebraMap ℚ K ((a : ℚ) / f)))
  rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X,
    ← PowerSeries.exp_pow_eq_rescale_exp] at hgen
  have hres_exp :
      PowerSeries.rescale (f : K)
          (PowerSeries.rescale (algebraMap ℚ K ((a : ℚ) / f)) (PowerSeries.exp K)) =
        (PowerSeries.exp K) ^ a := by
    rw [PowerSeries.exp_pow_eq_rescale_exp]
    ext n
    simp only [PowerSeries.coeff_rescale]
    rw [← mul_assoc, ← mul_pow, ← map_natCast (algebraMap ℚ K) f, ← map_mul,
      mul_div_cancel₀ _ hf0, map_natCast]
  rw [hres_exp] at hgen
  have hfinv : algebraMap ℚ K (f : ℚ)⁻¹ * (f : K) = 1 := by
    rw [← map_natCast (algebraMap ℚ K) f, ← map_mul, inv_mul_cancel₀ hf0, map_one]
  have hmul := congrArg (fun S : K⟦X⟧ ↦ PowerSeries.C (algebraMap ℚ K (f : ℚ)⁻¹) * S) hgen
  have hrhs :
      PowerSeries.C (algebraMap ℚ K (f : ℚ)⁻¹) *
          (PowerSeries.C (f : K) * PowerSeries.X * (PowerSeries.exp K) ^ a) =
        PowerSeries.X * (PowerSeries.exp K) ^ a := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, hfinv, map_one, one_mul]
  rw [hrhs, ← mul_assoc] at hmul
  convert hmul using 2
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, map_smul, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id, Algebra.smul_def, one_div]
  simp only [map_mul, zpow_sub₀ hf0, zpow_natCast, zpow_one, div_eq_mul_inv, map_pow, map_natCast]
  ring

/-- **Exponential generating function for Dirichlet-twisted Bernoulli series**: over any integral
domain `ℚ`-algebra `K` and any nontrivial character `χ ≠ 1` modulo `f`,
`X * H_χ(exp X - 1) = ∑_{n ≥ 0} (-B_{n, χ} / n!) X^n`. -/
theorem X_mul_dirichletSeries_subst_exp_sub_one {K : Type*} [CommRing K] [IsDomain K]
    [Algebra ℚ K] {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ K f))
    {χ : DirichletCharacter K f} (hχ : χ ≠ 1) :
    PowerSeries.X *
        (Iwasawa.dirichletBernoulliPair hf χ).toSeries.subst (PowerSeries.exp K - 1) =
      PowerSeries.mk fun n ↦ -algebraMap ℚ K (n.factorial : ℚ)⁻¹ * χ.generalizedBernoulli n := by
  have hexp : PowerSeries.HasSubst (PowerSeries.exp K - 1) := PowerSeries.HasSubst.exp_sub_one
  have hclear := congrArg (PowerSeries.substAlgHom hexp)
    (one_sub_one_add_X_pow_mul_dirichletSeries hf hχ)
  have hC : ∀ c : K, PowerSeries.substAlgHom hexp (PowerSeries.C c) = PowerSeries.C c := fun c ↦ by
    rw [← PowerSeries.algebraMap_eq, AlgHom.commutes]
  simp only [map_mul, map_sub, map_one, map_pow, map_add, map_sum, hC, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hexp, add_sub_cancel] at hclear
  have hbern_mul :
      (PowerSeries.mk fun n ↦
          -algebraMap ℚ K (n.factorial : ℚ)⁻¹ * χ.generalizedBernoulli n) *
        ((PowerSeries.exp K) ^ f - 1) =
      -(PowerSeries.X * ∑ a ∈ Finset.range f, PowerSeries.C (χ a) * (PowerSeries.exp K) ^ a) := by
    have hsplit :
        (PowerSeries.mk fun n ↦ -algebraMap ℚ K (n.factorial : ℚ)⁻¹ * χ.generalizedBernoulli n) =
          -∑ a ∈ Finset.range f, PowerSeries.C (χ a) * PowerSeries.mk fun n ↦
            algebraMap ℚ K ((f : ℚ) ^ ((n : ℤ) - 1) * (n.factorial : ℚ)⁻¹ *
              (Polynomial.bernoulli n).eval ((a : ℚ) / f)) := by
      ext n
      rw [PowerSeries.coeff_mk, map_neg, map_sum,
        generalizedBernoulli_eq_sum_range_of_ne_one hχ n, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_mul, map_mul]; ring
    rw [hsplit, neg_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_assoc, rescale_bernoulli_generating_function a]; ring
  have hfactor :
      PowerSeries.X * (Iwasawa.dirichletBernoulliPair hf χ).toSeries.subst (PowerSeries.exp K - 1) *
          ((PowerSeries.exp K) ^ f - 1) =
        (PowerSeries.mk fun n ↦ -algebraMap ℚ K (n.factorial : ℚ)⁻¹ * χ.generalizedBernoulli n) *
          ((PowerSeries.exp K) ^ f - 1) := by rw [hbern_mul, ← hclear]; ring
  have hne : (PowerSeries.exp K) ^ f - 1 ≠ 0 := by
    intro h0
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    rw [PowerSeries.exp_pow_eq_rescale_exp, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_one, map_zero] at hc1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one,
      one_ne_zero, ↓reduceIte, sub_zero] at hc1
    exact (by simpa using hf.ne_zero : (f : K) ≠ 0) hc1
  exact mul_right_cancel₀ hne hfactor

/-- Over any integral domain `ℚ`-algebra `K` and any nontrivial character `χ ≠ 1` modulo `f`,
`algDirichletLValue hf χ r = -algebraMap ℚ K (r : ℚ)⁻¹ * B_{r, χ}` for every `r ≥ 1`. -/
theorem algDirichletLValue_eq_neg_inv_mul_generalizedBernoulli {K : Type*} [CommRing K]
    [IsDomain K] [Algebra ℚ K] {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ K f))
    {χ : DirichletCharacter K f} (hχ : χ ≠ 1) {r : ℕ} (hr : 1 ≤ r) :
    algDirichletLValue hf χ r =
      -algebraMap ℚ K (r : ℚ)⁻¹ * χ.generalizedBernoulli r := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  rw [algDirichletLValue, Nat.add_sub_cancel, PowerSeries.constantCoeff_iterate_mahlerDerivation]
  have hcoeff := congrArg (PowerSeries.coeff (k + 1))
    (X_mul_dirichletSeries_subst_exp_sub_one hf hχ)
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff, ← mul_assoc, mul_neg, ← map_natCast (algebraMap ℚ K) k.factorial, ← map_mul]
  have hfac : (k.factorial : ℚ) * ((k + 1).factorial : ℚ)⁻¹ = ((k + 1 : ℕ) : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm ((k + 1 : ℕ) : ℚ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  rw [hfac, neg_mul]

/-- **Unconditional $\mathcal{O}$-integrality of generalized Bernoulli special $L$-values**:
for any commutative ring `O`, characteristic-zero field `K` with injective `ι : O →+* K`,
`f` invertible in `O`, `χ ≠ 1` modulo `f`, and every `r ≥ 1`,
`ι (algDirichletLValue hf χ r) = -B_{r, χ_K} / r`. -/
theorem map_algDirichletLValue_eq_neg_generalizedBernoulli_div {O K : Type*} [CommRing O]
    [Field K] [CharZero K] (ι : O →+* K) (hι : Function.Injective ι) {f : ℕ} [NeZero f]
    (hf : IsUnit (algebraMap ℤ O f)) {χ : DirichletCharacter O f} (hχ : χ ≠ 1)
    {r : ℕ} (hr : 1 ≤ r) :
    ι (algDirichletLValue hf χ r) =
      -DirichletCharacter.generalizedBernoulli (χ.ringHomComp ι) r / (r : K) := by
  have hχK : χ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff hι).mpr hχ
  rw [map_algDirichletLValue, algDirichletLValue_eq_neg_inv_mul_generalizedBernoulli _ hχK hr,
    map_inv₀, map_natCast, neg_mul, inv_mul_eq_div, neg_div]

/-- **Unconditional $\mathcal{O}$-integrality of quadratic-twist special $L$-values**:
whenever `M * D.natAbs` is a unit in `O` and `ψ ⊗ χ_D ≠ 1`, `algQuadTwistLValue hf ψ hD hD₀ r ∈ O`
maps under any injective `ι : O →+* K` to `L^{alg}(1 - r, ψ ⊗ χ_D) = -B_{r, ψ ⊗ χ_D} / r` for
every `r ≥ 1`. -/
theorem map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div {O K : Type*} [CommRing O]
    [Field K] [CharZero K] (ι : O →+* K) (hι : Function.Injective ι) {M : ℕ} {D : ℤ}
    [NeZero (M * D.natAbs)] (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) {ψ : DirichletCharacter O M}
    (hχ : quadTwistChar ψ hD hD₀ ≠ 1) {r : ℕ} (hr : 1 ≤ r) :
    ι (algQuadTwistLValue hf ψ hD hD₀ r) =
      -(quadTwistChar (ψ.ringHomComp ι) hD hD₀).generalizedBernoulli r / (r : K) := by
  rw [algQuadTwistLValue, map_algDirichletLValue_eq_neg_generalizedBernoulli_div ι hι hf hχ hr,
    quadTwistChar_ringHomComp]

/-- Exact Euler-factor interpolation formula for the `ℓ`-depleted quadratic-twist special value
in any characteristic-zero field `K` extending `O`. -/
theorem map_algQuadTwistLValueDepleted_eq {O K : Type*} [CommRing O] [Field K] [CharZero K]
    (ι : O →+* K) (hι : Function.Injective ι) {M : ℕ} {D : ℤ} [NeZero (M * D.natAbs)]
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) {ψ : DirichletCharacter O M}
    (hχ : quadTwistChar ψ hD hD₀ ≠ 1) (ℓ : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ι (algQuadTwistLValueDepleted hf ψ hD hD₀ ℓ r) =
      (1 - quadTwistChar (ψ.ringHomComp ι) hD hD₀ ℓ * (ℓ : K) ^ (r - 1)) *
        (-(quadTwistChar (ψ.ringHomComp ι) hD hD₀).generalizedBernoulli r / (r : K)) := by
  rw [algQuadTwistLValueDepleted_eq_mul, map_mul, map_sub, map_one, map_mul, map_pow,
    map_natCast ι, ← MulChar.ringHomComp_apply, quadTwistChar_ringHomComp,
    map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div ι hι hD hD₀ hf hχ hr]

/-- Opposite-parity vanishing in `O`: if `ψ(-1) * sign(D) = -(-1)^r`, then
`algQuadTwistLValue hf ψ hD hD₀ r = 0`. -/
theorem algQuadTwistLValue_eq_zero_of_opposite_parity {O K : Type*} [CommRing O] [Field K]
    [CharZero K] (ι : O →+* K) (hι : Function.Injective ι) {M : ℕ} {D : ℤ}
    [NeZero (M * D.natAbs)] (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) {ψ : DirichletCharacter O M}
    (hχ : quadTwistChar ψ hD hD₀ ≠ 1) {r : ℕ} (hr : 1 ≤ r)
    (hpar : ψ (-1) * (D.sign : O) = -(-1 : O) ^ r) :
    algQuadTwistLValue hf ψ hD hD₀ r = 0 := by
  apply hι
  rw [map_zero, map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div ι hι hD hD₀ hf hχ hr]
  have hχK : quadTwistChar (ψ.ringHomComp ι) hD hD₀ ≠ 1 := by
    rw [← quadTwistChar_ringHomComp]
    exact (MulChar.ringHomComp_ne_one_iff hι).mpr hχ
  have hN1 : M * D.natAbs ≠ 1 := fun h1 ↦ hχK ((quadTwistChar _ hD hD₀).level_one' h1)
  have hparK : quadTwistChar (ψ.ringHomComp ι) hD hD₀ (-1) = -(-1 : K) ^ r := by
    rw [← quadTwistChar_ringHomComp, MulChar.ringHomComp_apply, quadTwistChar_neg_one, hpar,
      map_neg, map_pow, map_neg, map_one]
  rw [DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (Or.inr hN1) hparK,
    neg_zero, zero_div]

/-- **Complex critical $L$-value bridge**: over `ℂ`, when `θ = ψ ⊗ χ_D` is primitive and odd,
`algQuadTwistLValue` equals `L(0, θ)` at `r = 1`, and for every `m ≥ 1` satisfies the critical
Gauss-sum Dirichlet series identity at `r = 2 * m + 1`. -/
theorem algQuadTwistLValue_complex_critical_bridge {M : ℕ} {D : ℤ} [NeZero (M * D.natAbs)]
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0) (ψ : DirichletCharacter ℂ M)
    (hf : IsUnit (algebraMap ℤ ℂ (M * D.natAbs)))
    (hprim : (quadTwistChar ψ hD hD₀).IsPrimitive)
    (hodd : (quadTwistChar ψ hD hD₀).Odd) :
    algQuadTwistLValue hf ψ hD hD₀ 1 = (quadTwistChar ψ hD hD₀).LFunction 0 ∧
      ∀ m : ℕ, 1 ≤ m →
        gaussSum (quadTwistChar ψ hD hD₀) ZMod.stdAddChar *
            (∑' n : ℤ, (quadTwistChar ψ hD hD₀)⁻¹ (n : ZMod (M * D.natAbs)) *
              (n : ℂ) ^ (-((2 * m + 1 : ℕ) : ℤ))) =
          (2 * Real.pi * Complex.I) ^ (2 * m + 1) /
            (((2 * m).factorial : ℂ) * ((M * D.natAbs : ℕ) : ℂ) ^ (2 * m)) *
              algQuadTwistLValue hf ψ hD hD₀ (2 * m + 1) := by
  have hχ1 : quadTwistChar ψ hD hD₀ ≠ 1 := fun h1 ↦ by
    rw [h1] at hodd
    exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
  have hid : ψ.ringHomComp (RingHom.id ℂ) = ψ := by ext x; rfl
  refine ⟨?_, fun m hm ↦ ?_⟩
  · have h1 := map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℂ)
      Function.injective_id hD hD₀ hf hχ1 le_rfl
    rw [RingHom.id_apply, hid, Nat.cast_one, div_one] at h1
    rw [h1, DirichletCharacter.LFunction_zero_eq_neg_generalizedBernoulli_one hprim hodd]
  · have hr := map_algQuadTwistLValue_eq_neg_generalizedBernoulli_div (RingHom.id ℂ)
      Function.injective_id hD hD₀ hf hχ1 (by omega : 1 ≤ 2 * m + 1)
    rw [RingHom.id_apply, hid] at hr
    rw [DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli _ hprim (by omega), hr]
    have hfac : ((2 * m + 1).factorial : ℂ) = ((2 * m + 1 : ℕ) : ℂ) * ((2 * m).factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ (2 * m)
    rw [Nat.add_sub_cancel, hfac]
    have hne1 : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((M * D.natAbs : ℕ) : ℂ) ^ (2 * m) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _))
    field_simp [hne1, hne2, hne3]

end ExponentialGeneratingAndIntegrality

/-! ### 3. Characteristic-$\ell$ Mahler Periodicity and Exact Kummer Congruences -/

section KummerCongruences

private lemma mahlerDerivation_one_add_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.mahlerDerivation R ((1 + PowerSeries.X : R⟦X⟧) ^ n) =
      (n : R) • (1 + PowerSeries.X : R⟦X⟧) ^ n := by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.mahlerDerivation_apply, PowerSeries.derivative_pow]
    simp only [map_add, PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, mul_one]
    rw [Nat.add_sub_cancel, PowerSeries.smul_eq_C_mul, map_natCast]
    ring

private lemma iterate_mahlerDerivation_one_add_X_pow {R : Type*} [CommRing R] (j n : ℕ) :
    (PowerSeries.mahlerDerivation R)^[j] ((1 + PowerSeries.X : R⟦X⟧) ^ n) =
      ((n : R) ^ j) • (1 + PowerSeries.X : R⟦X⟧) ^ n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, mahlerDerivation_one_add_X_pow,
      smul_smul, pow_succ]

private lemma iterate_mahlerDerivation_sum {R ι : Type*} [CommRing R] (j : ℕ) (s : Finset ι)
    (f : ι → R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[j] (∑ i ∈ s, f i) =
      ∑ i ∈ s, (PowerSeries.mahlerDerivation R)^[j] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (PowerSeries.mahlerDerivation R)^[j] (0 : R⟦X⟧) = 0 := by
      have h := (iterate_mahlerDerivation_linear (R := R) j).2 0 0
      rwa [zero_smul, zero_smul] at h
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, (iterate_mahlerDerivation_linear j).1, ih, Finset.sum_insert ha]

private lemma coeff_iterate_mahlerDerivation_eq_of_coeff_eq {R : Type*} [CommRing R] {F G : R⟦X⟧}
    (j : ℕ) :
    ∀ m : ℕ, (∀ i ≤ m + j, PowerSeries.coeff i F = PowerSeries.coeff i G) →
      PowerSeries.coeff m ((PowerSeries.mahlerDerivation R)^[j] F) =
        PowerSeries.coeff m ((PowerSeries.mahlerDerivation R)^[j] G) := by
  induction j with
  | zero => intro m h; exact h m (by omega)
  | succ j ih =>
    intro m h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      PowerSeries.coeff_mahlerDerivation, PowerSeries.coeff_mahlerDerivation,
      ih (m + 1) (fun i hi ↦ h i (by omega)), ih m (fun i hi ↦ h i (by omega))]

private lemma poly_coe_eq_sum_one_add_X {R : Type*} [CommRing R] (P : R[X]) :
    (P : R⟦X⟧) = ∑ n ∈ Finset.range ((P.comp (Polynomial.X - 1)).natDegree + 1),
      ((P.comp (Polynomial.X - 1)).coeff n) • (1 + PowerSeries.X : R⟦X⟧) ^ n := by
  let Q : R[X] := P.comp (Polynomial.X - 1)
  have hQP : P = Q.comp (Polynomial.X + 1) := by
    dsimp [Q]
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      add_sub_cancel_right, Polynomial.comp_X]
  conv_lhs => rw [hQP, Polynomial.as_sum_range Q]
  rw [Polynomial.sum_comp,
    show ∀ A : R[X], (A : R⟦X⟧) = Polynomial.coeToPowerSeries.ringHom A from fun _ ↦ rfl, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (((Polynomial.monomial n (Q.coeff n)).comp (Polynomial.X + 1) : R[X]) : R⟦X⟧) = _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_one,
    add_comm (PowerSeries.X : R⟦X⟧) 1, PowerSeries.smul_eq_C_mul]

/-- **Characteristic-$\ell$ Mahler periodicity**: over any commutative ring `R` of prime
characteristic `ℓ`, the Mahler derivation satisfies `∂^ℓ = ∂` on all of `R⟦X⟧`. -/
theorem iterate_mahlerDerivation_charP_eq {R : Type*} [CommRing R] {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP R ℓ] (F : R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[ℓ] F = PowerSeries.mahlerDerivation R F := by
  have hpoly : ∀ P : R[X],
      (PowerSeries.mahlerDerivation R)^[ℓ] (P : R⟦X⟧) =
        PowerSeries.mahlerDerivation R (P : R⟦X⟧) := by
    intro P
    rw [poly_coe_eq_sum_one_add_X P, iterate_mahlerDerivation_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(iterate_mahlerDerivation_linear ℓ).2, iterate_mahlerDerivation_one_add_X_pow,
      Derivation.map_smul, mahlerDerivation_one_add_X_pow]
    have hfermat : (n : R) ^ ℓ = (n : R) := by
      have hcast := congrArg (ZMod.castHom dvd_rfl R) (ZMod.pow_card (n : ZMod ℓ))
      simpa only [map_pow, map_natCast] using hcast
    rw [hfermat]
  ext m
  let P : R[X] := F.trunc (m + ℓ + 1)
  have hmatch : ∀ i ≤ m + ℓ, PowerSeries.coeff i F = PowerSeries.coeff i (P : R⟦X⟧) := by
    intro i hi
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left (by omega)]
  have hmatch1 : ∀ i ≤ m + 1, PowerSeries.coeff i F = PowerSeries.coeff i (P : R⟦X⟧) :=
    fun i hi ↦ hmatch i (by have := (Fact.out : ℓ.Prime).two_le; omega)
  rw [coeff_iterate_mahlerDerivation_eq_of_coeff_eq ℓ m hmatch, hpoly P,
    ← Function.iterate_one (PowerSeries.mahlerDerivation R),
    ← coeff_iterate_mahlerDerivation_eq_of_coeff_eq 1 m hmatch1, Function.iterate_one]

/-- Iterated characteristic-$\ell$ Mahler periodicity: if `1 ≤ a`, `1 ≤ b`, and
`a ≡ b [MOD ℓ - 1]`, then `∂^a F = ∂^b F` in `R⟦X⟧`. -/
theorem iterate_mahlerDerivation_charP_modEq {R : Type*} [CommRing R] {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP R ℓ] (F : R⟦X⟧) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≡ b [MOD ℓ - 1]) :
    (PowerSeries.mahlerDerivation R)^[a] F = (PowerSeries.mahlerDerivation R)^[b] F := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (PowerSeries.mahlerDerivation R)^[k + (ℓ - 1)] F =
        (PowerSeries.mahlerDerivation R)^[k] F := by
    intro k hk
    have hk' : k + (ℓ - 1) = (k - 1) + ℓ := by have := (Fact.out : ℓ.Prime).two_le; omega
    rw [hk', Function.iterate_add_apply, iterate_mahlerDerivation_charP_eq (ℓ := ℓ),
      ← Function.iterate_succ_apply (PowerSeries.mahlerDerivation R), Nat.succ_eq_add_one,
      Nat.sub_add_cancel hk]
  have hmul : ∀ (k t : ℕ), 1 ≤ k →
      (PowerSeries.mahlerDerivation R)^[k + t * (ℓ - 1)] F =
        (PowerSeries.mahlerDerivation R)^[k] F := by
    intro k t hk
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, ← add_assoc, hstep _ (by omega), ih]
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha hab.symm (by omega)).symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hab
  have hb_eq : b = a + t * (ℓ - 1) := by rw [mul_comm] at ht; omega
  rw [hb_eq, hmul a t ha]

/-- Multiplying by a `∂`-constant commutes with all iterates of `mahlerDerivation`. -/
theorem iterate_mahlerDerivation_const_mul {R : Type*} [CommRing R] {A : R⟦X⟧}
    (hA : PowerSeries.mahlerDerivation R A = 0) (k : ℕ) (B : R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[k] (A * B) =
      A * (PowerSeries.mahlerDerivation R)^[k] B := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hA,
      smul_zero, add_zero, smul_eq_mul, ih]

private lemma sum_range_mul_char {R : Type*} [CommRing R] {f : ℕ} (χ : DirichletCharacter R f)
    (m : ℕ) (Z : R⟦X⟧) :
    (∑ j ∈ Finset.range m, Z ^ (j * f)) *
        (∑ a ∈ Finset.range f, PowerSeries.C (χ a) * Z ^ a) =
      ∑ n ∈ Finset.range (m * f), PowerSeries.C (χ n) * Z ^ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hχper : χ ((m * f + a : ℕ) : ZMod f) = χ a := by simp [Nat.cast_add, Nat.cast_mul]
    rw [hχper, pow_add]
    ring

/-- Multi-period clearing identity `(1 - (1 + X)^{m f}) H̄_χ = ∑_{n < m f} χ̄(n) (1 + X)^n`. -/
theorem mul_clear_dirichlet_pow_sum {O R : Type*} [CommRing O] [IsDomain O] [CommRing R]
    (φ : O →+* R) {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) (m : ℕ) :
    (1 - (1 + PowerSeries.X : R⟦X⟧) ^ (m * f)) *
        PowerSeries.map φ (Iwasawa.dirichletBernoulliPair hf χ).toSeries =
      ∑ n ∈ Finset.range (m * f),
        PowerSeries.C ((χ.ringHomComp φ) n) * (1 + PowerSeries.X : R⟦X⟧) ^ n := by
  let Z : R⟦X⟧ := 1 + PowerSeries.X
  have hclear : (1 - Z ^ f) * PowerSeries.map φ (Iwasawa.dirichletBernoulliPair hf χ).toSeries =
      ∑ a ∈ Finset.range f, PowerSeries.C ((χ.ringHomComp φ) a) * Z ^ a := by
    have h := congrArg (PowerSeries.map φ) (one_sub_one_add_X_pow_mul_dirichletSeries hf hχ)
    simp only [map_mul, map_sub, map_one, map_pow, map_add, PowerSeries.map_X, map_sum,
      PowerSeries.map_C] at h
    exact h
  have hgeom : (∑ j ∈ Finset.range m, Z ^ (j * f)) * (1 - Z ^ f) = 1 - Z ^ (m * f) := by
    have h1 := geom_sum_mul (Z ^ f) m
    have h2 : (∑ j ∈ Finset.range m, (Z ^ f) ^ j) = ∑ j ∈ Finset.range m, Z ^ (j * f) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
    rw [← h2, ← mul_comm f m, pow_mul]
    linear_combination -h1
  rw [← hgeom, mul_assoc, hclear, sum_range_mul_char]

/-- Substituted multi-period clearing identity for `H̄_χ((1 + X)^d - 1)`. -/
theorem mul_clear_dirichlet_subst_pow {O R : Type*} [CommRing O] [IsDomain O] [CommRing R]
    (φ : O →+* R) {f : ℕ} [NeZero f] (hf : IsUnit (algebraMap ℤ O f))
    {χ : DirichletCharacter O f} (hχ : χ ≠ 1) (d m : ℕ) :
    (1 - (1 + PowerSeries.X : R⟦X⟧) ^ (d * (m * f))) *
        (PowerSeries.map φ (Iwasawa.dirichletBernoulliPair hf χ).toSeries).subst
          ((1 + PowerSeries.X : R⟦X⟧) ^ d - 1) =
      ∑ k ∈ Finset.range (m * f),
        PowerSeries.C ((χ.ringHomComp φ) k) * (1 + PowerSeries.X : R⟦X⟧) ^ (d * k) := by
  let Z : R⟦X⟧ := 1 + PowerSeries.X
  have ha : PowerSeries.HasSubst (Z ^ d - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [Z])
  have hC : ∀ c : R, PowerSeries.substAlgHom ha (PowerSeries.C c) = PowerSeries.C c := fun c ↦ by
    rw [← PowerSeries.algebraMap_eq, AlgHom.commutes]
  have hs := congrArg (PowerSeries.substAlgHom ha) (mul_clear_dirichlet_pow_sum φ hf hχ m)
  simp only [map_mul, map_sub, map_one, map_pow, map_add, map_sum, hC, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X ha, add_sub_cancel, ← pow_mul] at hs
  exact hs

/-- Splitting a character power sum by divisibility by `d > 0`. -/
theorem split_char_sum_by_dvd {R : Type*} [CommRing R] {f : ℕ} (χ : DirichletCharacter R f)
    {d : ℕ} (hd : 0 < d) (q : ℕ) (Z : R⟦X⟧) :
    (∑ n ∈ Finset.range (d * q), if d ∣ n then (0 : R⟦X⟧) else PowerSeries.C (χ n) * Z ^ n) =
      (∑ n ∈ Finset.range (d * q), PowerSeries.C (χ n) * Z ^ n) -
        χ d • ∑ k ∈ Finset.range q, PowerSeries.C (χ k) * Z ^ (d * k) := by
  have hmul :
      χ d • ∑ k ∈ Finset.range q, PowerSeries.C (χ k) * Z ^ (d * k) =
        ∑ k ∈ Finset.range q, PowerSeries.C (χ ((d * k : ℕ) : ZMod f)) * Z ^ (d * k) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, ← map_mul, Nat.cast_mul]
  have hbi :
      ∑ k ∈ Finset.range q, PowerSeries.C (χ ((d * k : ℕ) : ZMod f)) * Z ^ (d * k) =
        ∑ n ∈ (Finset.range (d * q)).filter (fun n ↦ d ∣ n), PowerSeries.C (χ n) * Z ^ n := by
    refine Finset.sum_nbij (fun k ↦ d * k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hd),
          dvd_mul_right d k⟩
    · intro k₁ _ k₂ _ h; exact mul_left_cancel₀ hd.ne' h
    · intro n hn
      obtain ⟨hnlt, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hn
      exact ⟨k, Finset.mem_range.mpr (lt_of_mul_lt_mul_left (Finset.mem_range.mp hnlt)
        (Nat.zero_le d)), rfl⟩
  have hnot :
      (∑ n ∈ Finset.range (d * q), if d ∣ n then (0 : R⟦X⟧) else PowerSeries.C (χ n) * Z ^ n) =
        ∑ n ∈ (Finset.range (d * q)).filter (fun n ↦ ¬ d ∣ n), PowerSeries.C (χ n) * Z ^ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ by by_cases h : d ∣ n <;> simp [h]
  rw [hmul, eq_sub_iff_add_eq, hbi, hnot,
    Finset.sum_filter_not_add_sum_filter (Finset.range (d * q)) (fun n ↦ d ∣ n)]

/-- **Exact characteristic-$\ell$ Mahler depletion identity**: for any prime `ℓ`, field `k` of
characteristic `ℓ`, `φ : O →+* k`, `f` invertible in `O`, and `χ ≠ 1`,
`∂^{ℓ - 1} (map φ H_χ) = map φ (H_χ^{[ℓ]})` in `k⟦X⟧`. -/
theorem iterate_mahlerDerivation_pred_map_dirichletSeries_eq_depleted {O k : Type*} [CommRing O]
    [IsDomain O] [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (φ : O →+* k) {f : ℕ} [NeZero f]
    (hf : IsUnit (algebraMap ℤ O f)) {χ : DirichletCharacter O f} (hχ : χ ≠ 1) :
    (PowerSeries.mahlerDerivation k)^[ℓ - 1]
        (PowerSeries.map φ (Iwasawa.dirichletBernoulliPair hf χ).toSeries) =
      PowerSeries.map φ (dirichletDepletedRatPair hf χ ℓ).toSeries := by
  have hℓ : ℓ.Prime := Fact.out
  have : CharP k⟦X⟧ ℓ := charP_of_injective_ringHom PowerSeries.C_injective ℓ
  let Z : k⟦X⟧ := 1 + PowerSeries.X
  let Hbar : k⟦X⟧ := PowerSeries.map φ (Iwasawa.dirichletBernoulliPair hf χ).toSeries
  let χbar : DirichletCharacter k f := χ.ringHomComp φ
  have hclear_lf := mul_clear_dirichlet_pow_sum φ hf hχ ℓ
  have hsubst_lf : (1 - Z ^ (ℓ * f)) * Hbar.subst (Z ^ ℓ - 1) =
      ∑ m ∈ Finset.range f, PowerSeries.C (χbar m) * Z ^ (ℓ * m) := by
    have hs := mul_clear_dirichlet_subst_pow φ hf hχ ℓ 1
    rw [one_mul] at hs
    exact hs
  have hd_zero : PowerSeries.mahlerDerivation k (1 - Z ^ (ℓ * f)) = 0 := by
    rw [map_sub, show (1 : k⟦X⟧) = PowerSeries.C 1 from rfl, PowerSeries.mahlerDerivation_C,
      zero_sub, mahlerDerivation_one_add_X_pow, Nat.cast_mul, CharP.cast_eq_zero k ℓ, zero_mul,
      zero_smul, neg_zero]
  have hderiv :
      (1 - Z ^ (ℓ * f)) * (PowerSeries.mahlerDerivation k)^[ℓ - 1] Hbar =
        (1 - Z ^ (ℓ * f)) * (Hbar - χbar ℓ • Hbar.subst (Z ^ ℓ - 1)) := by
    rw [← iterate_mahlerDerivation_const_mul hd_zero, hclear_lf, iterate_mahlerDerivation_sum,
      mul_sub, hclear_lf, mul_smul_comm, hsubst_lf, ← split_char_sum_by_dvd χbar hℓ.pos f Z]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← PowerSeries.smul_eq_C_mul, (iterate_mahlerDerivation_linear (ℓ - 1)).2,
      iterate_mahlerDerivation_one_add_X_pow]
    by_cases hd : ℓ ∣ n
    · rw [ite_eq_left hd]
      obtain ⟨m, rfl⟩ := hd
      have h0 : ((ℓ * m : ℕ) : k) = 0 := by
        rw [Nat.cast_mul, CharP.cast_eq_zero k ℓ, zero_mul]
      rw [h0, zero_pow (by have := hℓ.two_le; omega), zero_smul, smul_zero]
    · rw [ite_eq_right hd]
      have hn0 : (n : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      have hcast := congrArg (ZMod.castHom dvd_rfl k) (ZMod.pow_card_sub_one_eq_one hn0)
      simp only [map_pow, map_natCast, map_one] at hcast
      rw [hcast, one_smul, PowerSeries.smul_eq_C_mul]
  have hfactor_ne : 1 - Z ^ (ℓ * f) ≠ 0 := by
    have hpow : 1 - Z ^ (ℓ * f) = (1 - Z ^ f) ^ ℓ := by
      rw [mul_comm, pow_mul, sub_pow_char, one_pow]
    rw [hpow]
    refine pow_ne_zero ℓ fun h0 ↦ ?_
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    have hZpow : Z ^ f = (((Polynomial.X + 1 : k[X]) ^ f : k[X]) : k⟦X⟧) := by
      simp [Z, add_comm]
    rw [hZpow, map_sub, PowerSeries.coeff_one, Polynomial.coeff_coe, map_zero] at hc1
    simp only [one_ne_zero, ↓reduceIte, zero_sub, neg_eq_zero] at hc1
    have hcoeff1 : ((Polynomial.X + 1 : k[X]) ^ f).coeff 1 = (f : k) := by
      rw [add_pow]
      simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i _ hi1; simp [hi1.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by have := NeZero.pos f; omega)) hnot
    rw [hcoeff1] at hc1
    exact (by simpa [map_intCast] using hf.map φ : IsUnit (f : k)).ne_zero hc1
  have hfinal := mul_left_cancel₀ hfactor_ne hderiv
  rw [hfinal, dirichletDepletedRatPair_toSeries, map_sub]
  congr 1
  have hmap_subst :
      PowerSeries.map φ ((Iwasawa.dirichletBernoulliPair hf χ).toSeries.subst
          ((1 + PowerSeries.X : O⟦X⟧) ^ ℓ - 1)) =
        Hbar.subst (Z ^ ℓ - 1) := by
    rw [← RationalReduction.toSeries_powComp, ← RationalReduction.toSeries_mapRingHom]
    have hpc : ((Iwasawa.dirichletBernoulliPair hf χ).powComp ℓ).mapRingHom φ =
        ((Iwasawa.dirichletBernoulliPair hf χ).mapRingHom φ).powComp ℓ := by
      apply IntegralRationalPair.ext
      · change ((Iwasawa.dirichletBernoulliPair hf χ).num.comp (Polynomial.X ^ ℓ)).map φ =
          ((Iwasawa.dirichletBernoulliPair hf χ).num.map φ).comp (Polynomial.X ^ ℓ)
        rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
      · change ((Iwasawa.dirichletBernoulliPair hf χ).den.comp (Polynomial.X ^ ℓ)).map φ =
          ((Iwasawa.dirichletBernoulliPair hf χ).den.map φ).comp (Polynomial.X ^ ℓ)
        rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [hpc, RationalReduction.toSeries_powComp, RationalReduction.toSeries_mapRingHom]
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C, hmap_subst]
  rfl

/-- **Higher-weight Kummer congruence**: for any prime `ℓ`, field `k` of characteristic `ℓ`,
`φ : O →+* k`, `IsUnit (f : O)`, and `r₁, r₂ ≥ 2` with `r₁ ≡ r₂ [MOD ℓ - 1]`,
`φ (L^{alg}(1 - r₁, χ)) = φ (L^{alg}(1 - r₂, χ))`. -/
theorem kummer_congruence_algDirichletLValue_higher {O k : Type*} [CommRing O] [Field k] {ℓ : ℕ}
    [Fact ℓ.Prime] [CharP k ℓ] (φ : O →+* k) {f : ℕ} (hf : IsUnit (algebraMap ℤ O f))
    (χ : DirichletCharacter O f) {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    (hmod : r₁ ≡ r₂ [MOD ℓ - 1]) :
    φ (algDirichletLValue hf χ r₁) = φ (algDirichletLValue hf χ r₂) := by
  have hmod' : r₁ - 1 ≡ r₂ - 1 [MOD ℓ - 1] := by
    have h1 : (r₁ - 1) + 1 ≡ (r₂ - 1) + 1 [MOD ℓ - 1] := by
      rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact Nat.ModEq.add_right_cancel' 1 h1
  rw [algDirichletLValue, algDirichletLValue, ← PowerSeries.coeff_zero_eq_constantCoeff,
    ← PowerSeries.coeff_map, ← PowerSeries.coeff_map, PowerSeries.map_iterate_mahlerDerivation,
    PowerSeries.map_iterate_mahlerDerivation,
    iterate_mahlerDerivation_charP_modEq _ (by omega) (by omega) hmod']

/-- **Kummer congruence down to $s = 0$**: for any prime `ℓ`, field `k` of characteristic `ℓ`,
`φ : O →+* k`, `IsUnit (f : O)`, `χ ≠ 1`, and every `r ≥ 2` with `(ℓ - 1) ∣ (r - 1)`,
`φ (L^{alg}(1 - r, χ)) = φ ((1 - χ(ℓ)) * L^{alg}(0, χ))`. -/
theorem kummer_congruence_algDirichletLValue_to_zero {O k : Type*} [CommRing O] [IsDomain O]
    [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (φ : O →+* k) {f : ℕ} [NeZero f]
    (hf : IsUnit (algebraMap ℤ O f)) {χ : DirichletCharacter O f} (hχ : χ ≠ 1) {r : ℕ}
    (hr : 2 ≤ r) (hdvd : (ℓ - 1) ∣ (r - 1)) :
    φ (algDirichletLValue hf χ r) = φ ((1 - χ ℓ) * algDirichletLValue hf χ 1) := by
  have hℓ : ℓ.Prime := Fact.out
  have hmod : r - 1 ≡ ℓ - 1 [MOD ℓ - 1] := by
    rw [Nat.modEq_iff_dvd]
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(1 : ℤ) - t, ?_⟩
    push_cast [ht]
    ring
  have hdep := congrArg PowerSeries.constantCoeff
    (iterate_mahlerDerivation_pred_map_dirichletSeries_eq_depleted (ℓ := ℓ) φ hf hχ)
  rw [algDirichletLValue, ← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_map,
    PowerSeries.map_iterate_mahlerDerivation,
    iterate_mahlerDerivation_charP_modEq _ (by omega) (by have := hℓ.two_le; omega) hmod,
    PowerSeries.coeff_zero_eq_constantCoeff, hdep, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
  have h1 := algDirichletLValueDepleted_eq_mul hf χ ℓ 1
  simp only [Nat.sub_self, pow_zero, mul_one] at h1
  exact congrArg φ h1

/-- Quadratic-twist Kummer congruence down to `s = 0` for odd critical weights `r = 2 * m + 1`
with `(ℓ - 1) ∣ 2 * m` (`m ≥ 1`). -/
theorem kummer_congruence_algQuadTwistLValue_to_zero {O k : Type*} [CommRing O] [IsDomain O]
    [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (φ : O →+* k) {M : ℕ} [NeZero M] {D : ℤ}
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) {ψ : DirichletCharacter O M}
    (hχ : quadTwistChar ψ hD hD₀ ≠ 1) {m : ℕ} (hm : 1 ≤ m) (hdvd : (ℓ - 1) ∣ 2 * m) :
    φ (algQuadTwistLValue hf ψ hD hD₀ (2 * m + 1)) =
      φ ((1 - quadTwistChar ψ hD hD₀ ℓ) * algQuadTwistLValue hf ψ hD hD₀ 1) := by
  have : NeZero (M * D.natAbs) := ⟨mul_ne_zero (NeZero.ne M) (Int.natAbs_ne_zero.mpr hD₀)⟩
  exact kummer_congruence_algDirichletLValue_to_zero (ℓ := ℓ) φ hf hχ (by omega)
    (by simpa using hdvd)

/-- **Unit-transfer equivalence via Kummer congruence**: over any local integral domain `O` with
residue characteristic `ℓ`, for any `m ≥ 1` with `(ℓ - 1) ∣ 2 * m`, `L^{alg}(-2m, ψ ⊗ χ_D)` is
an `Oˣ`-unit if and only if BOTH `1 - (ψ ⊗ χ_D)(ℓ)` and `L^{alg}(0, ψ ⊗ χ_D)` are `Oˣ`-units. -/
theorem isUnit_algQuadTwistLValue_iff_of_dvd_two_mul {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] {ℓ : ℕ} [Fact ℓ.Prime] [CharP (IsLocalRing.ResidueField O) ℓ]
    {M : ℕ} [NeZero M] {D : ℤ} (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
    (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) {ψ : DirichletCharacter O M}
    (hχ : quadTwistChar ψ hD hD₀ ≠ 1) {m : ℕ} (hm : 1 ≤ m) (hdvd : (ℓ - 1) ∣ 2 * m) :
    IsUnit (algQuadTwistLValue hf ψ hD hD₀ (2 * m + 1)) ↔
      IsUnit (1 - quadTwistChar ψ hD hD₀ ℓ) ∧ IsUnit (algQuadTwistLValue hf ψ hD hD₀ 1) := by
  have hres := kummer_congruence_algQuadTwistLValue_to_zero (ℓ := ℓ) (IsLocalRing.residue O)
    hD hD₀ hf hχ hm hdvd
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hres, map_mul, mul_ne_zero_iff,
    IsLocalRing.residue_ne_zero_iff_isUnit, IsLocalRing.residue_ne_zero_iff_isUnit]

end KummerCongruences

/-! ### 4. Sinnott Rational-Function Independence, $\mu = 0$, and Cofinite Nonvanishing -/

section SinnottMuZeroAndCofinite

/-- **Scalar-weighted Frobenius-difference non-constancy**: over any field `k`, for every `n ≥ 2`,
every scalar `c : k` (zero or nonzero), and every non-constant rational function
`R ∉ Set.range RatFunc.C`, the difference `R - RatFunc.C c * R ^ n` is also non-constant. -/
theorem sub_C_mul_pow_notMem_range_C {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (c : k)
    {R : RatFunc k} (hR : R ∉ Set.range RatFunc.C) :
    R - RatFunc.C c * R ^ n ∉ Set.range RatFunc.C := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using hR
  rintro ⟨a, ha⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let P : k[X] := R.num
  let Q : k[X] := R.denom
  have hQ_monic : Q.Monic := RatFunc.monic_denom R
  have hQ_ne : Q ≠ 0 := RatFunc.denom_ne_zero R
  have hQ_map : algebraMap k[X] (RatFunc k) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ_ne
  have hQn_map : algebraMap k[X] (RatFunc k) (Q ^ (m + 2)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero (m + 2) hQ_ne)
  have hR_div : R = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q :=
    (RatFunc.num_div_denom R).symm
  have hmul_rat :
      algebraMap k[X] (RatFunc k) (Polynomial.C a * Q ^ (m + 2)) =
        algebraMap k[X] (RatFunc k) (P * Q ^ (m + 1) - Polynomial.C c * P ^ (m + 2)) := by
    rw [map_mul, RatFunc.algebraMap_C, ha, sub_mul]
    conv_lhs => rw [hR_div, div_pow, ← map_pow, ← map_pow]
    have h1 : algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q *
        algebraMap k[X] (RatFunc k) (Q ^ (m + 2)) =
        algebraMap k[X] (RatFunc k) (P * Q ^ (m + 1)) := by
      rw [show Q ^ (m + 2) = Q * Q ^ (m + 1) by ring, map_mul, ← mul_assoc,
        div_mul_cancel₀ _ hQ_map, ← map_mul]
    have h2 : RatFunc.C c * (algebraMap k[X] (RatFunc k) (P ^ (m + 2)) /
        algebraMap k[X] (RatFunc k) (Q ^ (m + 2))) * algebraMap k[X] (RatFunc k) (Q ^ (m + 2)) =
        algebraMap k[X] (RatFunc k) (Polynomial.C c * P ^ (m + 2)) := by
      rw [mul_assoc, div_mul_cancel₀ _ hQn_map, map_mul, RatFunc.algebraMap_C]
    rw [h1, h2, map_sub]
  have hpoly : Polynomial.C a * Q ^ (m + 2) = P * Q ^ (m + 1) - Polynomial.C c * P ^ (m + 2) :=
    RatFunc.algebraMap_injective k hmul_rat
  by_cases hQdeg : Q.natDegree = 0
  · have hQ_one : Q = 1 := hQ_monic.degree_le_zero_iff_eq_one.mp
      (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hQdeg)
    have hP_deg_pos : 0 < P.natDegree := Nat.pos_of_ne_zero fun hPdeg0 ↦ hR <| by
      obtain ⟨b, hb⟩ := Polynomial.natDegree_eq_zero.mp hPdeg0
      exact ⟨b, by rw [hR_div, hQ_one, ← hb, map_one, div_one, RatFunc.algebraMap_C]⟩
    rw [hQ_one, one_pow, one_pow, mul_one, mul_one] at hpoly
    have hdeg_lt : P.natDegree < (Polynomial.C c * P ^ (m + 2)).natDegree := by
      rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_pow]
      exact lt_mul_of_one_lt_left hP_deg_pos (by omega)
    have hdeg_eq := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_C, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hdeg_lt]
      at hdeg_eq
    exact (lt_of_le_of_lt (Nat.zero_le _) hdeg_lt).ne hdeg_eq
  · have hdvd_pow : Q ∣ P ^ (m + 2) := by
      refine ⟨Polynomial.C c⁻¹ * (P * Q ^ m - Polynomial.C a * Q ^ (m + 1)), ?_⟩
      have h1 : Polynomial.C c * P ^ (m + 2) = Q * (P * Q ^ m - Polynomial.C a * Q ^ (m + 1)) := by
        linear_combination hpoly
      calc
        P ^ (m + 2) = Polynomial.C c⁻¹ * (Polynomial.C c * P ^ (m + 2)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
        _ = Q * (Polynomial.C c⁻¹ * (P * Q ^ m - Polynomial.C a * Q ^ (m + 1))) := by
          rw [h1]; ring
    have hdvd_one : Q ∣ 1 :=
      (RatFunc.isCoprime_num_denom R).symm.pow_right.dvd_of_dvd_mul_left (by simpa using hdvd_pow)
    exact hQdeg (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd_one))

private lemma poly_comp_X_pow_eq_pow_charP {k : Type*} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
    [CharP k ℓ] (P : k[X]) (hfix : ∀ i, (P.coeff i) ^ ℓ = P.coeff i) :
    P.comp (Polynomial.X ^ ℓ) = P ^ ℓ := by
  have : CharP k[X] ℓ := inferInstance
  conv_lhs => rw [Polynomial.as_sum_range P]
  conv_rhs => rw [Polynomial.as_sum_range P, ← frobenius_def (R := k[X]) ℓ, map_sum]
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, frobenius_def, mul_pow, ← Polynomial.C_pow, hfix i,
    ← pow_mul, ← pow_mul, mul_comm i ℓ]

/-- **Unconditional non-constancy of the `ℓ`-depleted Dirichlet rational function**:
whenever `χ ≠ 1` takes values whose residues lie in the prime subfield `𝔽_ℓ`,
`(dirichletDepletedRatPair hf χ ℓ).toResidueRatFunc ∉ Set.range RatFunc.C`. -/
theorem dirichletDepletedRatPair_toResidueRatFunc_notMem_range_C {O : Type*} [CommRing O]
    [IsDomain O] [IsLocalRing O] {ℓ f : ℕ} [Fact ℓ.Prime] [CharP (IsLocalRing.ResidueField O) ℓ]
    [NeZero f] (hf : IsUnit (algebraMap ℤ O f)) {χ : DirichletCharacter O f} (hχ : χ ≠ 1)
    (hfix : ∀ a : ZMod f, (IsLocalRing.residue O (χ a)) ^ ℓ = IsLocalRing.residue O (χ a)) :
    (dirichletDepletedRatPair hf χ ℓ).toResidueRatFunc ∉ Set.range RatFunc.C := by
  let k := IsLocalRing.ResidueField O
  let R := Iwasawa.dirichletBernoulliPair hf χ
  have hℓ : ℓ.Prime := Fact.out
  have : CharP k[X] ℓ := inferInstance
  have hR_nonconst : R.toResidueRatFunc ∉ Set.range RatFunc.C :=
    Iwasawa.dirichletBernoulliPair_toResidueRatFunc_notMem_range_C hf hχ
  have hF_pow : ((dirichletCharPoly χ).map (IsLocalRing.residue O)).comp (Polynomial.X ^ ℓ) =
      ((dirichletCharPoly χ).map (IsLocalRing.residue O)) ^ ℓ :=
    poly_comp_X_pow_eq_pow_charP _ fun i ↦ by
      rw [Polynomial.coeff_map, coeff_dirichletCharPoly]
      split_ifs
      · exact hfix i
      · simp [hℓ.ne_zero]
  have hP_pow : (R.num.comp (Polynomial.X ^ ℓ)).map (IsLocalRing.residue O) =
      (R.num.map (IsLocalRing.residue O)) ^ ℓ := by
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    have hrel := congrArg (Polynomial.map (IsLocalRing.residue O))
      (mul_dirichletNumPoly_of_ne_one hχ)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_neg] at hrel
    have hcomp := congrArg (fun p : k[X] ↦ p.comp (Polynomial.X ^ ℓ)) hrel
    rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      Polynomial.neg_comp, hF_pow] at hcomp
    have hpow_rel := congrArg (fun p : k[X] ↦ p ^ ℓ) hrel
    rw [mul_pow, sub_pow_char, one_pow] at hpow_rel
    have hneg_pow : (-((dirichletCharPoly χ).map (IsLocalRing.residue O))) ^ ℓ =
        -(((dirichletCharPoly χ).map (IsLocalRing.residue O)) ^ ℓ) := by
      have hsub := sub_pow_char (0 : k[X]) ((dirichletCharPoly χ).map (IsLocalRing.residue O))
      simpa [zero_pow hℓ.ne_zero] using hsub
    rw [hneg_pow] at hpow_rel
    have hXl_ne : (Polynomial.X ^ ℓ - 1 : k[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : k[X] ↦ p.coeff ℓ) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
        ite_eq_right hℓ.ne_zero, sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    exact mul_left_cancel₀ hXl_ne (hcomp.trans hpow_rel.symm)
  have hQ_pow : (R.den.comp (Polynomial.X ^ ℓ)).map (IsLocalRing.residue O) =
      (R.den.map (IsLocalRing.residue O)) ^ ℓ := by
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    exact poly_comp_X_pow_eq_pow_charP _ fun i ↦ by
      rw [Polynomial.coeff_map, Iwasawa.dirichletBernoulliPair_den, Polynomial.coeff_map,
        coeff_bernoulliGeomPoly]
      split_ifs <;> simp [hℓ.ne_zero]
  have hpow : (R.powComp ℓ).toResidueRatFunc = R.toResidueRatFunc ^ ℓ := by
    change algebraMap k[X] (RatFunc k) ((R.num.comp (Polynomial.X ^ ℓ)).map (IsLocalRing.residue O))
        / algebraMap k[X] (RatFunc k)
          ((R.den.comp (Polynomial.X ^ ℓ)).map (IsLocalRing.residue O)) =
      (algebraMap k[X] (RatFunc k) (R.num.map (IsLocalRing.residue O)) /
        algebraMap k[X] (RatFunc k) (R.den.map (IsLocalRing.residue O))) ^ ℓ
    rw [hP_pow, hQ_pow, map_pow, map_pow, div_pow]
  have hres_eq :
      (dirichletDepletedRatPair hf χ ℓ).toResidueRatFunc =
        R.toResidueRatFunc - RatFunc.C (IsLocalRing.residue O (χ ℓ)) * R.toResidueRatFunc ^ ℓ := by
    have hQ : algebraMap k[X] (RatFunc k) (R.den.map (IsLocalRing.residue O)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RationalReduction.den_map_residue_ne_zero R)
    have hQpow : algebraMap k[X] (RatFunc k) ((R.powComp ℓ).den.map (IsLocalRing.residue O)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RationalReduction.den_map_residue_ne_zero (R.powComp ℓ))
    rw [← hpow]
    change algebraMap k[X] (RatFunc k)
        ((R.num * (R.powComp ℓ).den - (χ ℓ • (R.powComp ℓ).num) * R.den).map
          (IsLocalRing.residue O)) /
      algebraMap k[X] (RatFunc k) ((R.den * (R.powComp ℓ).den).map (IsLocalRing.residue O)) = _
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.smul_eq_C_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, map_sub, map_mul, map_mul,
      map_mul, map_mul, RatFunc.algebraMap_C]
    change _ = (algebraMap k[X] (RatFunc k) (R.num.map (IsLocalRing.residue O)) /
        algebraMap k[X] (RatFunc k) (R.den.map (IsLocalRing.residue O))) -
      RatFunc.C (IsLocalRing.residue O (χ ℓ)) *
        (algebraMap k[X] (RatFunc k) ((R.powComp ℓ).num.map (IsLocalRing.residue O)) /
          algebraMap k[X] (RatFunc k) ((R.powComp ℓ).den.map (IsLocalRing.residue O)))
    field_simp [hQ, hQpow]
  rw [hres_eq]
  exact sub_C_mul_pow_notMem_range_C hℓ.two_le (IsLocalRing.residue O (χ ℓ)) hR_nonconst

section QuadTwistSinnottLocal

variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] {ℓ M : ℕ} [Fact ℓ.Prime]
  [CharP (IsLocalRing.ResidueField O) ℓ] [NeZero M] {D : ℤ}
  (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
  (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) {ψ : DirichletCharacter O M}
  (hχ : quadTwistChar ψ hD hD₀ ≠ 1)
  (hψfix : ∀ a : ZMod M, (IsLocalRing.residue O (ψ a)) ^ ℓ = IsLocalRing.residue O (ψ a))

include hχ hψfix

/-- For any quadratic-twist character `ψ ⊗ χ_D` whose base character `ψ` reduces into `𝔽_ℓ`,
the `ℓ`-depleted rational pair `quadTwistDepletedRatPair` has non-constant residue rational
function. -/
theorem quadTwistDepletedRatPair_toResidueRatFunc_notMem_range_C :
    (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).toResidueRatFunc ∉ Set.range RatFunc.C := by
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  have : NeZero (M * D.natAbs) := ⟨mul_ne_zero (NeZero.ne M) (Int.natAbs_ne_zero.mpr hD₀)⟩
  refine dirichletDepletedRatPair_toResidueRatFunc_notMem_range_C hf hχ fun a ↦ ?_
  rw [quadTwistChar_apply, map_mul, mul_pow, hψfix]
  congr 1
  let m : ℕ := (ZMod.castHom (dvd_mul_left D.natAbs M) (ZMod D.natAbs) a).val
  rw [← ZMod.natCast_zmod_val (ZMod.castHom (dvd_mul_left D.natAbs M) (ZMod D.natAbs) a),
    TauCeti.kroneckerChar_natCast, map_intCast]
  have hcast := congrArg (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField O))
    (ZMod.pow_card ((TauCeti.kroneckerSym D m : ℤ) : ZMod ℓ))
  simpa only [map_pow, map_intCast] using hcast

/-- **Sinnott Residue Linear Independence for `ℓ`-Depleted Quadratic-Twist Measures**. -/
theorem sinnott_quadTwist_depleted_residue_linearIndependent [Algebra ℤ_[ℓ] O]
    {ι : Type*} {α : ι → ℤ_[ℓ]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[ℓ]))) :
    LinearIndependent (IsLocalRing.ResidueField O)
      (fun i : ι ↦ PowerSeries.map (IsLocalRing.residue O)
        (Iwasawa.rationalDilationSeries (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ) (α i))) :=
  Iwasawa.sinnott_residue_linearIndependent_rationalDilationSeries
    (quadTwistDepletedRatPair_toResidueRatFunc_notMem_range_C hD hD₀ hf hχ hψfix) hα

/-- **Washington--Sinnott Cofinite Twist Nonvanishing**: over any field extension `F` of
`k = ResidueField O` (`CharP k ℓ`), the residue numerator polynomial of
`quadTwistDepletedRatPair hf ψ hD hD₀ ℓ` is nonzero, so only finitely many `ζ ∈ F` make it vanish;
across any infinite set `S ⊆ F`, cofinitely many `ζ ∈ S` give nonvanishing (unit) evaluations. -/
theorem washington_cofinite_rootOfUnity_nonvanishing {F : Type*} [Field F]
    [Algebra (IsLocalRing.ResidueField O) F] :
    let Pbar : Polynomial (IsLocalRing.ResidueField O) :=
      (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).num.map (IsLocalRing.residue O)
    Pbar ≠ 0 ∧ {ζ : F | Polynomial.aeval ζ Pbar = 0}.Finite ∧
      ∀ S : Set F, S.Infinite → {ζ ∈ S | Polynomial.aeval ζ Pbar ≠ 0}.Infinite := by
  classical
  let k := IsLocalRing.ResidueField O
  let Pbar : Polynomial k :=
    (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).num.map (IsLocalRing.residue O)
  have hPbar_ne : Pbar ≠ 0 := by
    intro h0
    have hrat : (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).toResidueRatFunc = 0 := by
      change algebraMap k[X] (RatFunc k) Pbar / _ = 0; rw [h0, map_zero, zero_div]
    exact quadTwistDepletedRatPair_toResidueRatFunc_notMem_range_C hD hD₀ hf hχ hψfix
      ⟨0, by rw [map_zero, hrat]⟩
  have hPmap_ne : Pbar.map (algebraMap k F) ≠ 0 := Polynomial.map_ne_zero hPbar_ne
  have hfin : {ζ : F | Polynomial.aeval ζ Pbar = 0}.Finite := by
    refine (Pbar.map (algebraMap k F)).roots.toFinset.finite_toSet.subset fun ζ hζ ↦ ?_
    simp only [Set.mem_ofPred_eq] at hζ
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPmap_ne,
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hζ
  refine ⟨hPbar_ne, hfin, fun S hSinf ↦ ?_⟩
  rw [show {ζ ∈ S | Polynomial.aeval ζ Pbar ≠ 0} = S \ {ζ : F | Polynomial.aeval ζ Pbar = 0} by
    ext ζ; simp]
  exact hSinf.sdiff hfin

end QuadTwistSinnottLocal

section QuadTwistSinnottDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ℓ M : ℕ} [Fact ℓ.Prime]
  [CharP (IsLocalRing.ResidueField O) ℓ] [NeZero M] {D : ℤ}
  (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (hD₀ : D ≠ 0)
  (hf : IsUnit (algebraMap ℤ O (M * D.natAbs))) {ψ : DirichletCharacter O M}
  (hχ : quadTwistChar ψ hD hD₀ ≠ 1)
  (hψfix : ∀ a : ZMod M, (IsLocalRing.residue O (ψ a)) ^ ℓ = IsLocalRing.residue O (ψ a))

include hχ hψfix

/-- **Sinnott Exact $\mu$-Valuation Theorem for `ℓ`-Depleted Quadratic-Twist Measures**. -/
theorem sinnott_quadTwist_depleted_coe_seriesMu [Algebra ℤ_[ℓ] O]
    {ι : Type*} {α : ι → ℤ_[ℓ]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[ℓ])))
    {s : Finset ι} {w : ι → O} (hw : ∃ i ∈ s, w i ≠ 0) :
    ∑ i ∈ s, w i • Iwasawa.rationalDilationSeries (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ) (α i) ≠
        0 ∧
      (TauCeti.Iwasawa.seriesMu O
          (∑ i ∈ s, w i • Iwasawa.rationalDilationSeries
            (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ) (α i)) : ℕ∞) =
        s.inf fun i ↦ IsDiscreteValuationRing.addVal O (w i) :=
  Iwasawa.sinnott_coe_seriesMu_sum_rationalDilationSeries
    (quadTwistDepletedRatPair_toResidueRatFunc_notMem_range_C hD hD₀ hf hχ hψfix) hα hw

/-- **Sinnott $\mu = 0$ Theorem for `ℓ`-Depleted Quadratic-Twist Measures**. -/
theorem sinnott_quadTwist_depleted_seriesMu_eq_zero [Algebra ℤ_[ℓ] O]
    {ι : Type*} {α : ι → ℤ_[ℓ]} (hα : LinearIndependent ℚ (fun i ↦ (α i : ℚ_[ℓ])))
    {s : Finset ι} {w : ι → O} (hw : ∃ i ∈ s, IsUnit (w i)) :
    TauCeti.Iwasawa.seriesMu O
      (∑ i ∈ s, w i • Iwasawa.rationalDilationSeries
        (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ) (α i)) = 0 :=
  Iwasawa.sinnott_seriesMu_eq_zero_of_exists_isUnit
    (quadTwistDepletedRatPair_toResidueRatFunc_notMem_range_C hD hD₀ hf hχ hψfix) hα hw

/-- **Single-character Sinnott $\mu = 0$ Theorem** for `quadTwistDepletedRatPair`. -/
theorem sinnott_quadTwist_depleted_single_seriesMu_eq_zero :
    (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).toSeries ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu O (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).toSeries = 0 := by
  rw [RationalReduction.ne_zero_and_seriesMu_toSeries_eq_zero_iff_toResidueRatFunc_ne_zero]
  intro h0
  exact quadTwistDepletedRatPair_toResidueRatFunc_notMem_range_C hD hD₀ hf hχ hψfix
    ⟨0, by rw [map_zero, h0]⟩

/-- **Unconditional Rank-2 Sinnott $\mu = 0$ Theorem** for `ℓ`-depleted quadratic-twist measures
at the canonical Hensel quadratic pair `quadIndepPair ℓ = ![1, henselQuadUnit ℓ]`. -/
theorem sinnott_quadTwist_depleted_rankTwo_mu_eq_zero [Algebra ℤ_[ℓ] O]
    {w₀ w₁ : O} (hw : IsUnit w₀ ∨ IsUnit w₁) :
    w₀ • (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).toSeries +
        w₁ • Iwasawa.rationalDilationSeries (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ)
          (QuadraticPadic.henselQuadUnit ℓ) ≠ 0 ∧
      TauCeti.Iwasawa.seriesMu O
        (w₀ • (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ).toSeries +
          w₁ • Iwasawa.rationalDilationSeries (quadTwistDepletedRatPair hf ψ hD hD₀ ℓ)
            (QuadraticPadic.henselQuadUnit ℓ)) = 0 := by
  set P := quadTwistDepletedRatPair hf ψ hD hD₀ ℓ
  have hsum : (∑ i : Fin 2, (![w₀, w₁] i) •
      Iwasawa.rationalDilationSeries P (QuadraticPadic.quadIndepPair ℓ i)) =
      w₀ • P.toSeries +
        w₁ • Iwasawa.rationalDilationSeries P (QuadraticPadic.henselQuadUnit ℓ) := by
    rw [Fin.sum_univ_two]
    change w₀ • Iwasawa.rationalDilationSeries P 1 +
      w₁ • Iwasawa.rationalDilationSeries P (QuadraticPadic.henselQuadUnit ℓ) = _
    rw [Iwasawa.rationalDilationSeries_one]
  have hw_u : ∃ i ∈ (Finset.univ : Finset (Fin 2)), IsUnit (![w₀, w₁] i) :=
    hw.elim (fun h0 ↦ ⟨0, Finset.mem_univ 0, h0⟩) (fun h1 ↦ ⟨1, Finset.mem_univ 1, h1⟩)
  have hw_nz : ∃ i ∈ (Finset.univ : Finset (Fin 2)), (![w₀, w₁] i) ≠ 0 := by
    rcases hw_u with ⟨i, hi, hu⟩; exact ⟨i, hi, hu.ne_zero⟩
  rw [← hsum]
  exact ⟨(sinnott_quadTwist_depleted_coe_seriesMu hD hD₀ hf hχ hψfix
      (QuadraticPadic.linearIndependent_rat_quadIndepPair ℓ) hw_nz).1,
    sinnott_quadTwist_depleted_seriesMu_eq_zero hD hD₀ hf hχ hψfix
      (QuadraticPadic.linearIndependent_rat_quadIndepPair ℓ) hw_u⟩

end QuadTwistSinnottDVR

end SinnottMuZeroAndCofinite

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenQuadraticMeasure
