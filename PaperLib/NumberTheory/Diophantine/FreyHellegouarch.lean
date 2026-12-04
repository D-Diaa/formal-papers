/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Minimal Frey–Hellegouarch Elliptic Curves and Level-Lowering Conductors

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the classical minimal Frey–Hellegouarch elliptic curve over $\mathbb{Q}$ attached to a primitive
ternary integer relation $A + B + C = 0$ with $32 \mid B$ and $A \equiv -1 \pmod{4}$:

1. **Minimal Frey–Hellegouarch model (`freyCurveInt`, `freyCurve`)**:
   $y^2 + x y = x^3 + \frac{B - A - 1}{4} x^2 - \frac{A B}{16} x$ over $\mathbb{Z}$ and
   $\mathbb{Q}$, with exact invariants `c₄ = A^2 + A*B + B^2` and
   `Δ = (A * (B / 16) * C)^2` (`freyCurve_c₄`, `freyCurve_Δ`, `freyCurve_isElliptic`).
2. **Global minimality and global semistability (`freyCurve_semistable`)**:
   $\gcd(c_4, \Delta) = 1$ in $\mathbb{Z}$, so `freyCurve A B` is minimal and semistable at every
   height-one prime of $\mathcal{O}_{\mathbb{Q}}$ (`algorithmicOggExponent ≤ 1`).
3. **Full rational $2$-torsion (`freyCurve_fullTwoTorsion`)**:
   the four pairwise distinct rational $2$-torsion points $\mathcal{O}$, $(0, 0)$,
   $(A / 4, -A / 8)$, and $(-B / 4, B / 8)$ give `4 ≤ Nat.card (E(ℚ)[2])`.
4. **Level-lowering conductor ideal (`freyCurve_levelLoweringIdeal_eq_two_or_six`)**:
   for a prime $p \ge 5$ dividing $v_2(B)$ and $v_q(A B C)$ for all primes $q \notin \{2, 3\}$,
   the lowered level ideal `(freyCurve A B).levelLoweringIdeal ℚ p` equals `(2)` or `(6)`.
5. **Primitive ternary Fermat reduction (`exists_primitive_frey_triple_of_ternary_fermat`)**:
   reduces any nonzero integer solution of $x^p + y^p + 3^\alpha z^p = 0$ ($p \ge 5$ prime) to a
   primitive triple $(A, B, C)$ satisfying all hypotheses of the minimal Frey–Hellegouarch model.

## References

- Y. Hellegouarch, *Points d'ordre $2p^h$ sur les courbes elliptiques*,
  Acta Arith. 26 (1975), 253–263.
- G. Frey, *Links between stable elliptic curves and certain Diophantine equations*,
  Ann. Univ. Sarav. Ser. Math. 1 (1986), 1–40.
- J.-P. Serre, *Sur les représentations modulaires de degré $2$ de
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$*, Duke Math. J. 54 (1987), no. 1, 179–230,
  §4.1–4.3. DOI: `10.1215/s0012-7094-87-05413-5`.
- K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. 100 (1990), 431–476. DOI: `10.1007/bf01231195`.
- A. Kraus, *Majorations effectives pour l'équation de Fermat généralisée*,
  Canad. J. Math. 49 (1997), no. 6, 1139–1161. DOI: `10.4153/cjm-1997-056-2`.
-/

public section

open scoped NumberField

namespace PaperLib.NumberTheory

/-! ### 1. Minimal Frey–Hellegouarch Weierstrass Model and Invariants -/

/-- Integral minimal Frey–Hellegouarch Weierstrass model
$y^2 + x y = x^3 + \lfloor (B - A - 1)/4 \rfloor x^2 - A \lfloor B/16 \rfloor x$ over $\mathbb{Z}$.
-/
def freyCurveInt (A B : ℤ) : WeierstrassCurve ℤ :=
  ⟨1, (B - A - 1) / 4, 0, -(A * (B / 16)), 0⟩

/-- Rational Frey–Hellegouarch Weierstrass curve over $\mathbb{Q}$, obtained by base change from
`freyCurveInt A B`. -/
def freyCurve (A B : ℤ) : WeierstrassCurve ℚ :=
  (freyCurveInt A B).baseChange ℚ

private lemma freyCurveInt_div_identities {A B : ℤ} (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    4 * ((B - A - 1) / 4) = B - A - 1 ∧ 16 * (B / 16) = B := by
  have hB16 : (16 : ℤ) ∣ B := dvd_trans (by decide : (16 : ℤ) ∣ 32) hB32
  have hB4 : (4 : ℤ) ∣ B := dvd_trans (by decide : (4 : ℤ) ∣ 32) hB32
  have hA4' : (4 : ℤ) ∣ A + 1 := by
    have h1 := Int.modEq_iff_dvd.mp hA4.symm
    simpa [sub_neg_eq_add] using h1
  have h4div : (4 : ℤ) ∣ B - A - 1 := by
    obtain ⟨kB, rfl⟩ := hB4
    obtain ⟨kA, hkA⟩ := hA4'
    exact ⟨kB - kA, by linarith⟩
  exact ⟨Int.mul_ediv_cancel' h4div, Int.mul_ediv_cancel' hB16⟩

private lemma freyCurveInt_c₄ {A B : ℤ} (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    (freyCurveInt A B).c₄ = A ^ 2 + A * B + B ^ 2 := by
  obtain ⟨h4, h16⟩ := freyCurveInt_div_identities hB32 hA4
  simp only [freyCurveInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  generalize (B - A - 1) / 4 = a2 at h4 ⊢
  generalize B / 16 = b0 at h16 ⊢
  have hB : B = 16 * b0 := h16.symm
  have hA : A = 16 * b0 - 4 * a2 - 1 := by linarith
  rw [hB, hA]
  ring

private lemma freyCurveInt_Δ {A B C : ℤ} (hsum : A + B + C = 0)
    (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    (freyCurveInt A B).Δ = (A * (B / 16) * C) ^ 2 := by
  obtain ⟨h4, h16⟩ := freyCurveInt_div_identities hB32 hA4
  simp only [freyCurveInt, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  generalize (B - A - 1) / 4 = a2 at h4 ⊢
  generalize B / 16 = b0 at h16 ⊢
  have hC : C = -(A + B) := by linarith
  have hB : B = 16 * b0 := h16.symm
  have hA : A = 16 * b0 - 4 * a2 - 1 := by linarith
  rw [hC, hB, hA]
  ring

/-- The discriminant of `freyCurve A B` is $(A (B / 16) C)^2$. -/
theorem freyCurve_Δ {A B C : ℤ} (hsum : A + B + C = 0) (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    (freyCurve A B).Δ = (((A * (B / 16) * C) ^ 2 : ℤ) : ℚ) := by
  rw [freyCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    freyCurveInt_Δ hsum hB32 hA4]
  simp

/-- The $c_4$-invariant of `freyCurve A B` is $A^2 + A B + B^2$. -/
theorem freyCurve_c₄ {A B : ℤ} (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    (freyCurve A B).c₄ = ((A ^ 2 + A * B + B ^ 2 : ℤ) : ℚ) := by
  rw [freyCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄,
    freyCurveInt_c₄ hB32 hA4]
  simp

/-- Smoothness (`IsElliptic`) of `freyCurve A B` when $A B C \ne 0$, $32 \mid B$, and
$A \equiv -1 \pmod{4}$. -/
theorem freyCurve_isElliptic {A B C : ℤ} (hsum : A + B + C = 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    (freyCurve A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, freyCurve_Δ hsum hB32 hA4, isUnit_iff_ne_zero]
  have h16 := (freyCurveInt_div_identities hB32 hA4).2
  have hb0 : B / 16 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h16
    exact hB h16.symm
  have hne : (A * (B / 16) * C) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hA hb0) hC)
  exact_mod_cast hne

/-! ### 2. Global Minimality, Global Semistability, and Local Minimal Discriminant Valuation -/

private lemma coprime_c₄_Δ_int {A B C : ℤ} (hsum : A + B + C = 0) (hcopAB : IsCoprime A B)
    (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) {q : ℕ} (hq : q.Prime)
    (hΔ : (q : ℤ) ∣ (freyCurveInt A B).Δ) : ¬ (q : ℤ) ∣ (freyCurveInt A B).c₄ := by
  rw [freyCurveInt_Δ hsum hB32 hA4] at hΔ
  rw [freyCurveInt_c₄ hB32 hA4]
  intro hc4
  have h16 := (freyCurveInt_div_identities hB32 hA4).2
  have hq_prod : (q : ℤ) ∣ A * (B / 16) * C := Int.Prime.dvd_pow' hq hΔ
  have hcopAC : IsCoprime A C := by
    rcases hcopAB with ⟨u, v, huv⟩
    exact ⟨u - v, -v, by linear_combination huv - v * hsum⟩
  have hcopBC : IsCoprime B C := by
    rcases hcopAB with ⟨u, v, huv⟩
    exact ⟨v - u, -u, by linear_combination huv - u * hsum⟩
  have hnot_both : ∀ {x y : ℤ}, IsCoprime x y → (q : ℤ) ∣ x → ¬ (q : ℤ) ∣ y := by
    intro x y hxy hx hy
    rcases hxy with ⟨u, v, huv⟩
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    have hq1 : (q : ℤ) ∣ 1 := ⟨u * a + v * b, by linarith⟩
    exact absurd (Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp (by simpa using hq1)))
      (Nat.not_le.mpr hq.one_lt)
  rcases Int.Prime.dvd_mul' hq hq_prod with hqAB | hqC
  · rcases Int.Prime.dvd_mul' hq hqAB with hqA | hqB0
    · have hqB2 : (q : ℤ) ∣ B ^ 2 := by
        rcases hqA with ⟨k, rfl⟩
        rcases hc4 with ⟨m, hm⟩
        exact ⟨m - k * ((q : ℤ) * k + B), by linarith⟩
      exact hnot_both hcopAB hqA (Int.Prime.dvd_pow' hq hqB2)
    · have hqB : (q : ℤ) ∣ B := by
        rw [← h16]; exact dvd_mul_of_dvd_right hqB0 16
      have hqA2 : (q : ℤ) ∣ A ^ 2 := by
        rcases hqB with ⟨k, rfl⟩
        rcases hc4 with ⟨m, hm⟩
        exact ⟨m - k * (A + (q : ℤ) * k), by linarith⟩
      exact hnot_both hcopAB.symm hqB (Int.Prime.dvd_pow' hq hqA2)
  · have hqAB : (q : ℤ) ∣ A * B := by
      have hid : A ^ 2 + A * B + B ^ 2 = C ^ 2 - A * B := by linear_combination (A + B - C) * hsum
      rw [hid] at hc4
      rcases hqC with ⟨k, rfl⟩
      rcases hc4 with ⟨m, hm⟩
      exact ⟨(q : ℤ) * k ^ 2 - m, by linarith⟩
    rcases Int.Prime.dvd_mul' hq hqAB with hqA | hqB
    · exact hnot_both hcopAC.symm hqC hqA
    · exact hnot_both hcopBC.symm hqC hqB

private lemma isUnit_atPrime_of_not_dvd_int
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (z : ℤ)
    (hndvd : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ z) :
    IsUnit (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) (z : 𝓞 ℚ)) := by
  have hz_mem : (z : 𝓞 ℚ) ∈ v.asIdeal.primeCompl := by
    change (z : 𝓞 ℚ) ∉ v.asIdeal
    intro hmem
    have hv_span : v.asIdeal = Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 ℚ)} :=
      (Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal).symm
    rw [hv_span, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨x, hx⟩
    have hZ := congrArg Rat.ringOfIntegersEquiv hx
    rw [map_mul, map_intCast, map_natCast] at hZ
    exact hndvd ⟨Rat.ringOfIntegersEquiv x, hZ⟩
  exact IsLocalization.map_units (M := v.asIdeal.primeCompl)
    (Localization.AtPrime v.asIdeal) ⟨(z : 𝓞 ℚ), hz_mem⟩

private lemma not_isUnit_atPrime_of_dvd_int
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (z : ℤ)
    (hdvd : (Ideal.absNorm v.asIdeal : ℤ) ∣ z) :
    ¬ IsUnit (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) (z : 𝓞 ℚ)) := by
  intro hu
  have hmem : (z : 𝓞 ℚ) ∈ v.asIdeal := by
    have hv_span : v.asIdeal = Ideal.span {(Ideal.absNorm v.asIdeal : 𝓞 ℚ)} :=
      (Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal).symm
    rw [hv_span, Ideal.mem_span_singleton]
    rcases hdvd with ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), by push_cast; rfl⟩
  have hmem_max : algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) (z : 𝓞 ℚ) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem_max hu

private lemma freyCurve_local_model (A B : ℤ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let R := Localization.AtPrime v.asIdeal
    let W_R : WeierstrassCurve R :=
      (freyCurveInt A B).map ((algebraMap (𝓞 ℚ) R).comp (Int.castRingHom (𝓞 ℚ)))
    W_R.baseChange ℚ = freyCurve A B := by
  intro R W_R
  dsimp only [W_R, freyCurve]
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext
  simp

private lemma hasGood_or_hasMult_minimal_transfer
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.HasGoodReduction R → (W.minimal R).HasGoodReduction R) ∧
    (W.HasMultiplicativeReduction R → (W.minimal R).HasMultiplicativeReduction R) := by
  have hval_u_one : ∀ [W.IsMinimal R] (C : WeierstrassCurve.VariableChange K),
      C • W = W.minimal R →
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (C.u : K) = 1 := by
    intro hmin C hC
    have hmin' : (C • W).IsMinimal R := hC.symm ▸ inferInstance
    have hW_int : W.IsIntegral R := inferInstance
    have hCW_int : (C • W).IsIntegral R := hC.symm ▸ inferInstance
    have hle1 : WeierstrassCurve.valuation_Δ_aux R (C • W) ≤
        WeierstrassCurve.valuation_Δ_aux R W := by
      refine le_of_not_gt fun hgt ↦ ?_
      have h1 := hmin.val_Δ_maximal.2 hCW_int (by simpa [one_smul] using le_of_lt hgt)
      simp only [one_smul] at h1
      exact not_lt_of_ge h1 hgt
    have hle2 : WeierstrassCurve.valuation_Δ_aux R W ≤
        WeierstrassCurve.valuation_Δ_aux R (C • W) := by
      refine le_of_not_gt fun hgt ↦ ?_
      have h1 := hmin'.val_Δ_maximal.2
        (by simpa [inv_smul_smul] using hW_int : (C⁻¹ • (C • W)).IsIntegral R)
        (by simpa [inv_smul_smul, one_smul] using le_of_lt hgt)
      simp only [inv_smul_smul, one_smul] at h1
      exact not_lt_of_ge h1 hgt
    have heq_aux : WeierstrassCurve.valuation_Δ_aux R (C • W) =
        WeierstrassCurve.valuation_Δ_aux R W := le_antisymm hle1 hle2
    have hval_eq : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ =
        IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
      have h := congrArg Subtype.val heq_aux
      simpa [WeierstrassCurve.valuation_Δ_aux, hCW_int, hW_int] using h
    rw [WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow,
      map_inv₀] at hval_eq
    have hΔ_ne : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) W.Δ ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact ((WeierstrassCurve.isElliptic_iff (W := W)).mp inferInstance).ne_zero
    have hpow1 : (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u : K))⁻¹ ^ 12 = 1 := by
      have hmul := mul_right_cancel₀ hΔ_ne (hval_eq.trans (one_mul _).symm)
      exact hmul
    have hinv1 : (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u : K))⁻¹ = 1 := by
      rcases lt_trichotomy
        (IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) (C.u : K))⁻¹ 1 with hlt | heq | hgt
      · exfalso
        have hlt12 : ((IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal R) (C.u : K))⁻¹) ^ 12 < 1 ^ 12 :=
          pow_lt_pow_left₀ hlt zero_le (by decide)
        rw [hpow1, one_pow] at hlt12
        exact lt_irrefl 1 hlt12
      · exact heq
      · exfalso
        have hgt12 : (1 : WithZero (Multiplicative ℤ)) ^ 12 <
            ((IsDedekindDomain.HeightOneSpectrum.valuation K
              (IsDiscreteValuationRing.maximalIdeal R) (C.u : K))⁻¹) ^ 12 :=
          pow_lt_pow_left₀ hgt zero_le (by decide)
        rw [hpow1, one_pow] at hgt12
        exact lt_irrefl 1 hgt12
    simpa using congrArg Inv.inv hinv1
  constructor
  · intro hgood
    have _ : W.IsMinimal R := hgood.toIsMinimal
    obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
    have hu := hval_u_one C hC
    rw [WeierstrassCurve.hasGoodReduction_minimal_iff, ← hC,
      WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow, map_inv₀,
      hu, inv_one, one_pow, one_mul]
    exact (WeierstrassCurve.hasGoodReduction_iff R W).mp hgood |>.2
  · intro hmult
    have _ : W.IsMinimal R := hmult.toIsMinimal
    obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
    have hu := hval_u_one C hC
    obtain ⟨_, hΔ, hc4⟩ := (WeierstrassCurve.hasMultiplicativeReduction_iff R W).mp hmult
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff]
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [← hC, WeierstrassCurve.variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow,
        map_inv₀, hu, inv_one, one_pow, one_mul]
      exact hΔ
    · rw [← hC, WeierstrassCurve.variableChange_c₄, Units.val_inv_eq_inv_val, map_mul, map_pow,
        map_inv₀, hu, inv_one, one_pow, one_mul]
      exact hc4

private lemma freyCurve_local_reduction {A B C : ℤ} (hsum : A + B + C = 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hcopAB : IsCoprime A B)
    (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4])
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let R := Localization.AtPrime v.asIdeal
    let _ : (freyCurve A B).IsElliptic := freyCurve_isElliptic hsum hA hB hC hB32 hA4
    (freyCurve A B).IsMinimal R ∧
    (¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ (freyCurveInt A B).Δ →
      (freyCurve A B).algorithmicOggExponent R = 0) ∧
    ((Ideal.absNorm v.asIdeal : ℤ) ∣ (freyCurveInt A B).Δ →
      (freyCurve A B).algorithmicOggExponent R = 1) := by
  intro R _
  let φ : ℤ →+* R := (algebraMap (𝓞 ℚ) R).comp (Int.castRingHom (𝓞 ℚ))
  let W_R : WeierstrassCurve R := (freyCurveInt A B).map φ
  have hbc : W_R.baseChange ℚ = freyCurve A B := freyCurve_local_model A B v
  have hInt : (freyCurve A B).IsIntegral R := ⟨W_R, hbc.symm⟩
  have hmod : WeierstrassCurve.integralModel R (freyCurve A B) = W_R := by
    have hbc_im : (WeierstrassCurve.integralModel R (freyCurve A B)).baseChange ℚ =
        W_R.baseChange ℚ := (hInt.integral.choose_spec.symm).trans hbc.symm
    have hinj : Function.Injective (algebraMap R ℚ) := IsFractionRing.injective R ℚ
    cases hW1 : WeierstrassCurve.integralModel R (freyCurve A B)
    cases hW2 : W_R
    rw [hW1, hW2] at hbc_im
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.mk.injEq] at hbc_im
    rcases hbc_im with ⟨h1, h2, h3, h4, h6⟩
    congr 1 <;> exact hinj ‹_›
  have hΔ_eq : (WeierstrassCurve.integralModel R (freyCurve A B)).Δ =
      algebraMap (𝓞 ℚ) R ((freyCurveInt A B).Δ : 𝓞 ℚ) := by
    rw [hmod, WeierstrassCurve.map_Δ]; rfl
  have hc4_eq : (WeierstrassCurve.integralModel R (freyCurve A B)).c₄ =
      algebraMap (𝓞 ℚ) R ((freyCurveInt A B).c₄ : 𝓞 ℚ) := by
    rw [hmod, WeierstrassCurve.map_c₄]; rfl
  have hq : (Ideal.absNorm v.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  have htrans := hasGood_or_hasMult_minimal_transfer (R := R) (freyCurve A B)
  by_cases hdiv : (Ideal.absNorm v.asIdeal : ℤ) ∣ (freyCurveInt A B).Δ
  · have hnotuΔ : ¬ IsUnit (WeierstrassCurve.integralModel R (freyCurve A B)).Δ := by
      rw [hΔ_eq]; exact not_isUnit_atPrime_of_dvd_int v _ hdiv
    have hnotc4 : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ (freyCurveInt A B).c₄ :=
      coprime_c₄_Δ_int hsum hcopAB hB32 hA4 hq hdiv
    have huc4 : IsUnit (WeierstrassCurve.integralModel R (freyCurve A B)).c₄ := by
      rw [hc4_eq]; exact isUnit_atPrime_of_not_dvd_int v _ hnotc4
    have hmult : (freyCurve A B).HasMultiplicativeReduction R :=
      (WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄
        R (freyCurve A B)).mpr ⟨hnotuΔ, huc4⟩
    have hogg : (freyCurve A B).algorithmicOggExponent R = 1 :=
      (WeierstrassCurve.algorithmicOggExponent_eq_one_iff (R := R) (freyCurve A B)).mpr
        (htrans.2 hmult)
    exact ⟨hmult.toIsMinimal, fun hnd ↦ absurd hdiv hnd, fun _ ↦ hogg⟩
  · have huΔ : IsUnit (WeierstrassCurve.integralModel R (freyCurve A B)).Δ := by
      rw [hΔ_eq]; exact isUnit_atPrime_of_not_dvd_int v _ hdiv
    have hgood : (freyCurve A B).HasGoodReduction R :=
      (WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ R (freyCurve A B)).mpr huΔ
    have hogg : (freyCurve A B).algorithmicOggExponent R = 0 :=
      (WeierstrassCurve.algorithmicOggExponent_eq_zero_iff (R := R) (freyCurve A B)).mpr
        (htrans.1 hgood)
    exact ⟨hgood.toIsMinimal, fun _ ↦ hogg, fun hd ↦ absurd hd hdiv⟩

/-- **Global semistability of `freyCurve A B`**: at every height-one prime $v$ of
$\mathcal{O}_\mathbb{Q}$, the local algorithmic conductor exponent is at most $1$. -/
theorem freyCurve_semistable {A B C : ℤ} (hsum : A + B + C = 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hcopAB : IsCoprime A B)
    (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    let _ : (freyCurve A B).IsElliptic := freyCurve_isElliptic hsum hA hB hC hB32 hA4
    ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      (freyCurve A B).algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1 := by
  intro _ v
  have hloc := freyCurve_local_reduction hsum hA hB hC hcopAB hB32 hA4 v
  by_cases hdiv : (Ideal.absNorm v.asIdeal : ℤ) ∣ (freyCurveInt A B).Δ
  · rw [hloc.2.2 hdiv]
  · rw [hloc.2.1 hdiv]; exact Nat.zero_le 1

/-! ### 3. Full Rational $2$-Torsion of `freyCurve A B` -/

private lemma two_smul_eq_zero_of_two_mul_y_add_x_eq_zero {A B : ℤ} {x y : ℚ}
    (hns : (freyCurve A B).toAffine.Nonsingular x y) (h2yx : 2 * y + x = 0) :
    (2 : ℤ) • (WeierstrassCurve.Affine.Point.some x y hns) = 0 := by
  have hneg : -(WeierstrassCurve.Affine.Point.some x y hns) =
      WeierstrassCurve.Affine.Point.some x y hns := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp only [WeierstrassCurve.Affine.negY, freyCurve, freyCurveInt, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
    norm_num
    linarith
  calc
    (2 : ℤ) • WeierstrassCurve.Affine.Point.some x y hns
      = WeierstrassCurve.Affine.Point.some x y hns +
          WeierstrassCurve.Affine.Point.some x y hns := two_zsmul _
    _ = WeierstrassCurve.Affine.Point.some x y hns +
          (-(WeierstrassCurve.Affine.Point.some x y hns)) := by rw [hneg]
    _ = 0 := add_neg_cancel _

/-- **Exact rational $2$-torsion cardinality of `freyCurve A B`**: the rational $2$-torsion
subgroup has cardinality exactly $4$ ($\mathcal{O}$, $(0, 0)$, $(A / 4, -A / 8)$, and
$(-B / 4, B / 8)$). -/
theorem freyCurve_natCard_twoTorsion_eq_four {A B C : ℤ} (hsum : A + B + C = 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    Nat.card (AddSubgroup.torsionBy (freyCurve A B).toAffine.Point (2 : ℤ)) = 4 := by
  obtain ⟨h4, h16⟩ := freyCurveInt_div_identities hB32 hA4
  have ha2_eq : ((freyCurve A B).a₂ : ℚ) = ((B : ℚ) - (A : ℚ) - 1) / 4 := by
    simp only [freyCurve, freyCurveInt, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂,
      eq_intCast]
    have h4q : (4 : ℚ) * (((B - A - 1) / 4 : ℤ) : ℚ) = (B : ℚ) - (A : ℚ) - 1 := by
      exact_mod_cast h4
    linarith
  have ha4_eq : ((freyCurve A B).a₄ : ℚ) = -((A : ℚ) * (B : ℚ) / 16) := by
    simp only [freyCurve, freyCurveInt, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄]
    have h16q : (16 : ℚ) * ((B / 16 : ℤ) : ℚ) = (B : ℚ) := by exact_mod_cast h16
    push_cast
    linear_combination -((A : ℚ) / 16) * h16q
  have ha1 : (freyCurve A B).a₁ = 1 := by
    simp [freyCurve, freyCurveInt, WeierstrassCurve.baseChange]
  have ha3 : (freyCurve A B).a₃ = 0 := by
    simp [freyCurve, freyCurveInt, WeierstrassCurve.baseChange]
  have ha6 : (freyCurve A B).a₆ = 0 := by
    simp [freyCurve, freyCurveInt, WeierstrassCurve.baseChange]
  have hAq : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hABq : (A : ℚ) + (B : ℚ) ≠ 0 := by
    have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast hC
    have hs : (A : ℚ) + (B : ℚ) + (C : ℚ) = 0 := by exact_mod_cast hsum
    intro h0; exact hCq (by linarith)
  have hns1 : (freyCurve A B).toAffine.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨by simp [ha1, ha3, ha6], Or.inl ?_⟩
    change (freyCurve A B).a₁ * 0 ≠ 3 * 0 ^ 2 + 2 * (freyCurve A B).a₂ * 0 + (freyCurve A B).a₄
    rw [ha1, ha4_eq]
    intro h0
    have hAB0 : (A : ℚ) * (B : ℚ) = 0 := by linarith
    exact mul_ne_zero hAq hBq hAB0
  have hns2 : (freyCurve A B).toAffine.Nonsingular ((A : ℚ) / 4) (-((A : ℚ) / 8)) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨?_, Or.inl ?_⟩
    · change (-((A : ℚ) / 8)) ^ 2 + (freyCurve A B).a₁ * ((A : ℚ) / 4) * (-((A : ℚ) / 8)) +
        (freyCurve A B).a₃ * (-((A : ℚ) / 8)) =
        ((A : ℚ) / 4) ^ 3 + (freyCurve A B).a₂ * ((A : ℚ) / 4) ^ 2 +
        (freyCurve A B).a₄ * ((A : ℚ) / 4) + (freyCurve A B).a₆
      rw [ha1, ha2_eq, ha3, ha4_eq, ha6]; ring
    · change (freyCurve A B).a₁ * (-((A : ℚ) / 8)) ≠
        3 * ((A : ℚ) / 4) ^ 2 + 2 * (freyCurve A B).a₂ * ((A : ℚ) / 4) + (freyCurve A B).a₄
      rw [ha1, ha2_eq, ha4_eq]
      intro h0
      have hprod : (A : ℚ) * ((A : ℚ) + (B : ℚ)) = 0 := by linarith
      exact mul_ne_zero hAq hABq hprod
  have hns3 : (freyCurve A B).toAffine.Nonsingular (-((B : ℚ) / 4)) ((B : ℚ) / 8) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨?_, Or.inl ?_⟩
    · change ((B : ℚ) / 8) ^ 2 + (freyCurve A B).a₁ * (-((B : ℚ) / 4)) * ((B : ℚ) / 8) +
        (freyCurve A B).a₃ * ((B : ℚ) / 8) =
        (-((B : ℚ) / 4)) ^ 3 + (freyCurve A B).a₂ * (-((B : ℚ) / 4)) ^ 2 +
        (freyCurve A B).a₄ * (-((B : ℚ) / 4)) + (freyCurve A B).a₆
      rw [ha1, ha2_eq, ha3, ha4_eq, ha6]; ring
    · change (freyCurve A B).a₁ * ((B : ℚ) / 8) ≠
        3 * (-((B : ℚ) / 4)) ^ 2 + 2 * (freyCurve A B).a₂ * (-((B : ℚ) / 4)) + (freyCurve A B).a₄
      rw [ha1, ha2_eq, ha4_eq]
      intro h0
      have hprod : (B : ℚ) * ((A : ℚ) + (B : ℚ)) = 0 := by linarith
      exact mul_ne_zero hBq hABq hprod
  let T := AddSubgroup.torsionBy (freyCurve A B).toAffine.Point (2 : ℤ)
  let P0 : T := ⟨WeierstrassCurve.Affine.Point.zero, by
    change (2 : ℤ) • (0 : (freyCurve A B).toAffine.Point) = 0
    simp⟩
  let P1 : T := ⟨WeierstrassCurve.Affine.Point.some 0 0 hns1,
    two_smul_eq_zero_of_two_mul_y_add_x_eq_zero hns1 (by ring)⟩
  let P2 : T := ⟨WeierstrassCurve.Affine.Point.some ((A : ℚ) / 4) (-((A : ℚ) / 8)) hns2,
    two_smul_eq_zero_of_two_mul_y_add_x_eq_zero hns2 (by ring)⟩
  let P3 : T := ⟨WeierstrassCurve.Affine.Point.some (-((B : ℚ) / 4)) ((B : ℚ) / 8) hns3,
    two_smul_eq_zero_of_two_mul_y_add_x_eq_zero hns3 (by ring)⟩
  let f : Fin 4 → T := fun i ↦ match i with
    | ⟨0, _⟩ => P0
    | ⟨1, _⟩ => P1
    | ⟨2, _⟩ => P2
    | ⟨3, _⟩ => P3
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have hval := congrArg Subtype.val hij
      dsimp only [f, P0, P1, P2, P3] at hval
      first
        | cases hval
        | ( have hx := (WeierstrassCurve.Affine.Point.some.inj hval).1
            first
              | exact hAq (by linarith)
              | exact hBq (by linarith)
              | exact hABq (by linarith))
  have hf_surj : Function.Surjective f := by
    rintro ⟨P, hP⟩
    cases P with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y hns =>
      have h2P : (2 : ℤ) • WeierstrassCurve.Affine.Point.some x y hns = 0 := hP
      have hneg : WeierstrassCurve.Affine.Point.some x y hns =
          -(WeierstrassCurve.Affine.Point.some x y hns) := by
        rw [two_zsmul] at h2P
        exact eq_neg_of_add_eq_zero_left h2P
      rw [WeierstrassCurve.Affine.Point.neg_some] at hneg
      have hy_eq : y = (freyCurve A B).toAffine.negY x y :=
        (WeierstrassCurve.Affine.Point.some.inj hneg).2
      have h2yx : y = -x / 2 := by
        simp only [WeierstrassCurve.Affine.negY] at hy_eq
        change y = -y - (freyCurve A B).a₁ * x - (freyCurve A B).a₃ at hy_eq
        rw [ha1, ha3] at hy_eq
        linarith
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
      change y ^ 2 + (freyCurve A B).a₁ * x * y + (freyCurve A B).a₃ * y =
        x ^ 3 + (freyCurve A B).a₂ * x ^ 2 + (freyCurve A B).a₄ * x + (freyCurve A B).a₆ at heq
      rw [ha1, ha2_eq, ha3, ha4_eq, ha6, h2yx] at heq
      have hfac : x * (x - (A : ℚ) / 4) * (x + (B : ℚ) / 4) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hfac with hx1 | hx3
      · rcases mul_eq_zero.mp hx1 with hx0 | hx2
        · refine ⟨1, Subtype.ext ?_⟩
          change WeierstrassCurve.Affine.Point.some 0 0 hns1 =
            WeierstrassCurve.Affine.Point.some x y hns
          congr 1 <;> linarith
        · refine ⟨2, Subtype.ext ?_⟩
          change WeierstrassCurve.Affine.Point.some ((A : ℚ) / 4) (-((A : ℚ) / 8)) hns2 =
            WeierstrassCurve.Affine.Point.some x y hns
          congr 1 <;> linarith
      · refine ⟨3, Subtype.ext ?_⟩
        change WeierstrassCurve.Affine.Point.some (-((B : ℚ) / 4)) ((B : ℚ) / 8) hns3 =
          WeierstrassCurve.Affine.Point.some x y hns
        congr 1 <;> linarith
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Full rational $2$-torsion of `freyCurve A B`**: the rational $2$-torsion subgroup contains
at least $4$ points ($\mathcal{O}$, $(0, 0)$, $(A / 4, -A / 8)$, and $(-B / 4, B / 8)$). -/
theorem freyCurve_fullTwoTorsion {A B C : ℤ} (hsum : A + B + C = 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4]) :
    4 ≤ Nat.card (AddSubgroup.torsionBy (freyCurve A B).toAffine.Point (2 : ℤ)) :=
  le_of_eq (freyCurve_natCard_twoTorsion_eq_four hsum hA hB hC hB32 hA4).symm

/-! ### 4. Level-Lowering Conductor Ideal of `freyCurve A B` -/

private lemma addVal_atPrime_int_eq_factorization
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) {z : ℤ} (hz : z ≠ 0) :
    IsDiscreteValuationRing.addVal (Localization.AtPrime v.asIdeal)
      (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) (z : 𝓞 ℚ)) =
      (z.natAbs.factorization (Ideal.absNorm v.asIdeal) : ℕ∞) := by
  let R := Localization.AtPrime v.asIdeal
  let q : ℕ := Ideal.absNorm v.asIdeal
  have hq : q.Prime := by
    rw [show q = Ideal.absNorm v.asIdeal from rfl, Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  set k : ℕ := z.natAbs.factorization q
  have hqk_dvd : (q : ℤ) ^ k ∣ z := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.ordProj_dvd z.natAbs q
  obtain ⟨u, hu⟩ := hqk_dvd
  have hq_ndvd_u : ¬ (q : ℤ) ∣ u := by
    intro hqu
    have hqk1 : q ^ (k + 1) ∣ z.natAbs := by
      rw [← Int.natCast_dvd]
      push_cast
      rw [pow_succ, hu]
      exact mul_dvd_mul_left ((q : ℤ) ^ k) hqu
    have hle := (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mp hqk1
    omega
  have hu_unit : IsUnit (algebraMap (𝓞 ℚ) R (u : 𝓞 ℚ)) :=
    isUnit_atPrime_of_not_dvd_int v u hq_ndvd_u
  have hq_irred : Irreducible (algebraMap (𝓞 ℚ) R (q : 𝓞 ℚ)) := by
    have hv_span : v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} :=
      (Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal).symm
    have hmax : IsLocalRing.maximalIdeal R =
        Ideal.span {algebraMap (𝓞 ℚ) R (q : 𝓞 ℚ)} := by
      have h1 : IsLocalRing.maximalIdeal R = Ideal.map (algebraMap (𝓞 ℚ) R) v.asIdeal :=
        (Localization.AtPrime.map_eq_maximalIdeal (I := v.asIdeal)).symm
      have h2 : Ideal.map (algebraMap (𝓞 ℚ) R) v.asIdeal =
          Ideal.map (algebraMap (𝓞 ℚ) R) (Ideal.span {(q : 𝓞 ℚ)}) :=
        congrArg (Ideal.map (algebraMap (𝓞 ℚ) R)) hv_span
      rw [h1, h2, Ideal.map_span, Set.image_singleton]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax
  have hz_eq : (z : 𝓞 ℚ) = (q : 𝓞 ℚ) ^ k * (u : 𝓞 ℚ) := by
    rw [hu]; push_cast; rfl
  change IsDiscreteValuationRing.addVal R (algebraMap (𝓞 ℚ) R (z : 𝓞 ℚ)) = (k : ℕ∞)
  rw [hz_eq, map_mul, map_pow, AddValuation.map_mul, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_uniformizer hq_irred,
    (IsDiscreteValuationRing.addVal_eq_zero_iff (R := R)).mpr hu_unit, add_zero, nsmul_one]

private lemma freyCurve_localMinimalDiscriminantValuation
    {A B C : ℤ} (hsum : A + B + C = 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hcopAB : IsCoprime A B)
    (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4])
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let _ : (freyCurve A B).IsElliptic := freyCurve_isElliptic hsum hA hB hC hB32 hA4
    (freyCurve A B).localMinimalDiscriminantValuation (Localization.AtPrime v.asIdeal) =
      ((freyCurveInt A B).Δ).natAbs.factorization (Ideal.absNorm v.asIdeal) := by
  intro _
  let R := Localization.AtPrime v.asIdeal
  let φ : ℤ →+* R := (algebraMap (𝓞 ℚ) R).comp (Int.castRingHom (𝓞 ℚ))
  let W_R : WeierstrassCurve R := (freyCurveInt A B).map φ
  have hbc : W_R.baseChange ℚ = freyCurve A B := freyCurve_local_model A B v
  have hmin : (freyCurve A B).IsMinimal R :=
    (freyCurve_local_reduction hsum hA hB hC hcopAB hB32 hA4 v).1
  have _ : (W_R.baseChange ℚ).IsMinimal R := hbc.symm ▸ hmin
  have hval := WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
    R (freyCurve A B) (W' := W_R) 1 (by rw [one_smul, hbc])
  have hΔ_ne : (freyCurveInt A B).Δ ≠ 0 := by
    have hEll := freyCurve_isElliptic hsum hA hB hC hB32 hA4
    rw [WeierstrassCurve.isElliptic_iff, freyCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ, isUnit_iff_ne_zero] at hEll
    intro h0; apply hEll; simp [h0]
  have hW_Δ : W_R.Δ = algebraMap (𝓞 ℚ) R ((freyCurveInt A B).Δ : 𝓞 ℚ) := by
    rw [WeierstrassCurve.map_Δ]; rfl
  rw [hW_Δ, addVal_atPrime_int_eq_factorization v hΔ_ne] at hval
  exact_mod_cast hval

private lemma rat_ideal_eq_span_of_counts {I : Ideal (𝓞 ℚ)} (hI : I ≠ ⊥) {N : ℕ} (hN : N ≠ 0)
    (hcnt : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      (Associates.mk v.asIdeal).count (Associates.mk I).factors =
        N.factorization (Ideal.absNorm v.asIdeal)) :
    I = Ideal.span {(N : 𝓞 ℚ)} := by
  have hspan_ne : Ideal.span {(N : 𝓞 ℚ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  have hmk_eq : Associates.mk I = Associates.mk (Ideal.span {(N : 𝓞 ℚ)}) := by
    have hfac1_ne : (Associates.mk I).factors ≠ ⊤ :=
      (Associates.factors_eq_top_iff_zero.not).mpr (Associates.mk_ne_zero.mpr hI)
    have hfac2_ne : (Associates.mk (Ideal.span {(N : 𝓞 ℚ)})).factors ≠ ⊤ :=
      (Associates.factors_eq_top_iff_zero.not).mpr (Associates.mk_ne_zero.mpr hspan_ne)
    obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hfac1_ne
    obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hfac2_ne
    have hs_eq : s₁ = s₂ := by
      ext ⟨P, hP_irred⟩
      have hP : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred
      rw [← Associates.count_some hP_irred s₁, ← Associates.count_some hP_irred s₂, hs₁, hs₂]
      obtain ⟨p, hp_eq⟩ := Associates.mk_surjective P
      subst hp_eq
      have hp_prime : Prime p := Associates.prime_mk.mp hP
      have hp_ne : p ≠ ⊥ := hp_prime.ne_zero
      have hp_isPrime : p.IsPrime := Ideal.isPrime_of_prime hp_prime
      let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) := ⟨p, hp_isPrime, hp_ne⟩
      change (Associates.mk v.asIdeal).count (Associates.mk I).factors =
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(N : 𝓞 ℚ)})).factors
      rw [hcnt v]
      symm
      set q : ℕ := Ideal.absNorm v.asIdeal
      have hq : q.Prime := by
        rw [show q = Ideal.absNorm v.asIdeal from rfl, Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator v
      set k : ℕ := N.factorization q
      obtain ⟨m, hm⟩ := Nat.ordProj_dvd N q
      have hm_ne : m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hm; exact hN hm
      have hq_ndvd_m : ¬ q ∣ m := by
        intro hqm
        have hqk1 : q ^ (k + 1) ∣ N := by
          rw [hm, pow_succ]; exact mul_dvd_mul_left (q ^ k) hqm
        have hle := (hq.pow_dvd_iff_le_factorization hN).mp hqk1
        omega
      have hv_span : v.asIdeal = Ideal.span {(q : 𝓞 ℚ)} :=
        (Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal).symm
      have hspan_split : Ideal.span {(N : 𝓞 ℚ)} = v.asIdeal ^ k * Ideal.span {(m : 𝓞 ℚ)} := by
        rw [hm, hv_span, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
        push_cast; rfl
      have hspan_m_ne : Ideal.span {(m : 𝓞 ℚ)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hm_ne
      have hv_mk_ne : Associates.mk v.asIdeal ≠ 0 := Associates.mk_ne_zero.mpr v.ne_bot
      have hcount_m : (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {(m : 𝓞 ℚ)})).factors = 0 := by
        have hfm_ne : (Associates.mk (Ideal.span {(m : 𝓞 ℚ)})).factors ≠ ⊤ :=
          (Associates.factors_eq_top_iff_zero.not).mpr (Associates.mk_ne_zero.mpr hspan_m_ne)
        obtain ⟨sm, hsm⟩ := WithTop.ne_top_iff_exists.mp hfm_ne
        rw [← hsm, Associates.count_some hP_irred sm]
        by_contra hne0
        have hmem : ⟨Associates.mk v.asIdeal, hP_irred⟩ ∈ sm :=
          Multiset.count_pos.mp (Nat.pos_of_ne_zero hne0)
        have hdvd_prod : Associates.mk v.asIdeal ∣
            (sm.map Subtype.val).prod :=
          Multiset.dvd_prod (Multiset.mem_map.mpr ⟨⟨Associates.mk v.asIdeal, hP_irred⟩, hmem, rfl⟩)
        have hprod_eq : (sm.map Subtype.val).prod = Associates.mk (Ideal.span {(m : 𝓞 ℚ)}) := by
          have := Associates.factors_prod (Associates.mk (Ideal.span {(m : 𝓞 ℚ)}))
          rwa [← hsm] at this
        rw [hprod_eq, Associates.mk_dvd_mk, hv_span,
          Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdvd_prod
        rcases hdvd_prod with ⟨x, hx⟩
        have hZ := congrArg Rat.ringOfIntegersEquiv hx
        rw [map_mul, map_natCast, map_natCast] at hZ
        exact hq_ndvd_m (Int.ofNat_dvd.mp ⟨Rat.ringOfIntegersEquiv x, hZ⟩)
      rw [hspan_split, ← Associates.mk_mul_mk, Associates.mk_pow,
        Associates.count_mul (pow_ne_zero k hv_mk_ne) (Associates.mk_ne_zero.mpr hspan_m_ne)
          hP_irred,
        Associates.count_pow hv_mk_ne hP_irred k, Associates.count_self hP_irred, hcount_m,
        mul_one, add_zero]
    have hfac_eq : (Associates.mk I).factors =
        (Associates.mk (Ideal.span {(N : 𝓞 ℚ)})).factors := by
      rw [← hs₁, ← hs₂, hs_eq]
    rw [← Associates.factors_prod (Associates.mk I),
      ← Associates.factors_prod (Associates.mk (Ideal.span {(N : 𝓞 ℚ)})), hfac_eq]
  rcases Associates.mk_eq_mk_iff_associated.mp hmk_eq with ⟨u, hu⟩
  have hu_top : (u : Ideal (𝓞 ℚ)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
  rw [← hu, hu_top, Ideal.mul_top]

/-- **Level-lowering conductor ideal of `freyCurve A B`**: if $p \ge 5$ is prime,
$p \mid v_2(B)$, and $p \mid v_q(A B C)$ for every prime $q \notin \{2, 3\}$, then
`(freyCurve A B).levelLoweringIdeal ℚ p` equals `(2)` or `(6)`. -/
theorem freyCurve_levelLoweringIdeal_eq_two_or_six
    {A B C : ℤ} (hsum : A + B + C = 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hcopAB : IsCoprime A B)
    (hB32 : 32 ∣ B) (hA4 : A ≡ -1 [ZMOD 4])
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hdiv2 : p ∣ B.natAbs.factorization 2)
    (hdiv : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → p ∣ (A * B * C).natAbs.factorization q) :
    let _ : (freyCurve A B).IsElliptic := freyCurve_isElliptic hsum hA hB hC hB32 hA4
    (freyCurve A B).levelLoweringIdeal ℚ p = Ideal.span {(2 : 𝓞 ℚ)} ∨
      (freyCurve A B).levelLoweringIdeal ℚ p = Ideal.span {(6 : 𝓞 ℚ)} := by
  intro _
  have h16 := (freyCurveInt_div_identities hB32 hA4).2
  have hb0_ne : B / 16 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h16; exact hB h16.symm
  have hΔ_int := freyCurveInt_Δ hsum hB32 hA4
  have hΔ_abs : ((freyCurveInt A B).Δ).natAbs = (A.natAbs * (B / 16).natAbs * C.natAbs) ^ 2 := by
    rw [hΔ_int, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul]
  have hB_abs : B.natAbs = 16 * (B / 16).natAbs := by
    have := congrArg Int.natAbs h16
    simpa [Int.natAbs_mul] using this.symm
  have hA_odd : ¬ (2 : ℤ) ∣ A := by
    intro ⟨k, hk⟩
    have h4A : (4 : ℤ) ∣ A + 1 := by
      have := Int.modEq_iff_dvd.mp hA4.symm
      simpa [sub_neg_eq_add] using this
    omega
  have hC_odd : ¬ (2 : ℤ) ∣ C := by
    intro ⟨k, hk⟩
    have h2B : (2 : ℤ) ∣ B := dvd_trans (by decide : (2 : ℤ) ∣ 32) hB32
    rcases h2B with ⟨m, hm⟩
    exact hA_odd ⟨-(m + k), by linarith⟩
  have hval_Δ : ∀ q : ℕ, q.Prime →
      ((freyCurveInt A B).Δ).natAbs.factorization q =
        if q = 2 then 2 * (B.natAbs.factorization 2 - 4)
        else 2 * (A * B * C).natAbs.factorization q := by
    intro q hq
    have hprod_ne : A.natAbs * (B / 16).natAbs * C.natAbs ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr hA) (Int.natAbs_ne_zero.mpr hb0_ne))
        (Int.natAbs_ne_zero.mpr hC)
    rw [hΔ_abs, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hA)
        (Int.natAbs_ne_zero.mpr hb0_ne)) (Int.natAbs_ne_zero.mpr hC),
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hA) (Int.natAbs_ne_zero.mpr hb0_ne),
      Finsupp.add_apply, Finsupp.add_apply]
    have hB_fac : B.natAbs.factorization q =
        (16 : ℕ).factorization q + (B / 16).natAbs.factorization q := by
      rw [hB_abs, Nat.factorization_mul (by decide) (Int.natAbs_ne_zero.mpr hb0_ne),
        Finsupp.add_apply]
    have h16_fac2 : (16 : ℕ).factorization 2 = 4 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same]
    have h16_fac_ne : q ≠ 2 → (16 : ℕ).factorization q = 0 := fun hq2 ↦ by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_of_ne hq2]
    split_ifs with hq2
    · subst hq2
      have hA0 : A.natAbs.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h ↦ hA_odd (Int.natCast_dvd.mpr h)
      have hC0 : C.natAbs.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h ↦ hC_odd (Int.natCast_dvd.mpr h)
      rw [hA0, hC0, zero_add, add_zero]
      rw [h16_fac2] at hB_fac
      omega
    · have hABC_fac : (A * B * C).natAbs.factorization q =
          A.natAbs.factorization q + B.natAbs.factorization q + C.natAbs.factorization q := by
        rw [Int.natAbs_mul, Int.natAbs_mul,
          Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hA)
            (Int.natAbs_ne_zero.mpr hB)) (Int.natAbs_ne_zero.mpr hC),
          Nat.factorization_mul (Int.natAbs_ne_zero.mpr hA) (Int.natAbs_ne_zero.mpr hB),
          Finsupp.add_apply, Finsupp.add_apply]
      rw [hABC_fac, hB_fac, h16_fac_ne hq2, zero_add]
  have hcount_other : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal ≠ 2 → Ideal.absNorm v.asIdeal ≠ 3 →
      (Associates.mk v.asIdeal).count
        (Associates.mk ((freyCurve A B).levelLoweringIdeal ℚ p)).factors = 0 := by
    intro v hv2 hv3
    have hq : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    rw [WeierstrassCurve.count_levelLoweringIdeal, WeierstrassCurve.loweredLevelExp_def]
    have hsemi := freyCurve_semistable hsum hA hB hC hcopAB hB32 hA4 v
    have hminval := freyCurve_localMinimalDiscriminantValuation hsum hA hB hC hcopAB hB32 hA4 v
    have hdvd_val : p ∣ (freyCurve A B).localMinimalDiscriminantValuation
        (Localization.AtPrime v.asIdeal) := by
      rw [hminval, hval_Δ _ hq]
      simp only [hv2, ↓reduceIte]
      exact dvd_mul_of_dvd_right (hdiv _ hq hv2 hv3) 2
    have hogg_cases : (freyCurve A B).algorithmicOggExponent (Localization.AtPrime v.asIdeal) = 0 ∨
        (freyCurve A B).algorithmicOggExponent (Localization.AtPrime v.asIdeal) = 1 := by omega
    rcases hogg_cases with h0 | h1
    · simp [h0]
    · simp [h1, hdvd_val]
  have hcount_two : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal = 2 →
      (Associates.mk v.asIdeal).count
        (Associates.mk ((freyCurve A B).levelLoweringIdeal ℚ p)).factors = 1 := by
    intro v hv2
    rw [WeierstrassCurve.count_levelLoweringIdeal, WeierstrassCurve.loweredLevelExp_def]
    have h2dvdB0 : (2 : ℤ) ∣ B / 16 := by
      rcases hB32 with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    have h2dvdΔ : (Ideal.absNorm v.asIdeal : ℤ) ∣ (freyCurveInt A B).Δ := by
      rw [hv2, hΔ_int]
      have h2m : (2 : ℤ) ∣ A * (B / 16) * C :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2dvdB0 A) C
      exact dvd_pow h2m (by decide)
    have hogg1 : (freyCurve A B).algorithmicOggExponent (Localization.AtPrime v.asIdeal) = 1 :=
      (freyCurve_local_reduction hsum hA hB hC hcopAB hB32 hA4 v).2.2 h2dvdΔ
    have hminval := freyCurve_localMinimalDiscriminantValuation hsum hA hB hC hcopAB hB32 hA4 v
    have hndvd_val : ¬ p ∣ (freyCurve A B).localMinimalDiscriminantValuation
        (Localization.AtPrime v.asIdeal) := by
      rw [hminval, hv2, hval_Δ 2 Nat.prime_two]
      simp only [↓reduceIte]
      intro hpd
      have hB2_ge : 5 ≤ B.natAbs.factorization 2 := by
        have h32nat : 2 ^ 5 ∣ B.natAbs := by
          rw [← Int.natCast_dvd]; exact_mod_cast hB32
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mp h32nat
      have heq_sub : 2 * (B.natAbs.factorization 2 - 4) + 8 = 2 * B.natAbs.factorization 2 := by
        omega
      have hp8 : p ∣ 8 := by
        have h2B : p ∣ 2 * B.natAbs.factorization 2 := dvd_mul_of_dvd_right hdiv2 2
        rw [← heq_sub] at h2B
        exact (Nat.dvd_add_right hpd).mp h2B
      have hle := Nat.le_of_dvd (by decide) hp8
      have hp2 : p = 2 := by
        have : p ∣ 2 ^ 3 := by simpa using hp8
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
      omega
    simp [hogg1, hndvd_val]
  let v3 : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    ⟨Ideal.span {((3 : ℕ) : 𝓞 ℚ)},
      (Ideal.span_singleton_prime (by norm_num : ((3 : ℕ) : 𝓞 ℚ) ≠ 0)).mpr (by
        have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
        have := (MulEquiv.prime_iff Rat.ringOfIntegersEquiv.symm.toMulEquiv).mpr hp3
        simpa using this),
      by rw [Ne, Ideal.span_singleton_eq_bot]; norm_num⟩
  have hv3_norm : Ideal.absNorm v3.asIdeal = 3 := by
    change Ideal.absNorm (Ideal.span {((3 : ℕ) : 𝓞 ℚ)}) = 3
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hcount_three_le :
      (Associates.mk v3.asIdeal).count
        (Associates.mk ((freyCurve A B).levelLoweringIdeal ℚ p)).factors ≤ 1 :=
    (WeierstrassCurve.count_levelLoweringIdeal_le_algorithmicOggExponent ℚ
      (freyCurve A B) p v3).trans
      (freyCurve_semistable hsum hA hB hC hcopAB hB32 hA4 v3)
  have hv_eq_v3 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal = 3 → v = v3 := fun v hv3 ↦ by
    ext1
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal, hv3]
  have h3cases :
      (Associates.mk v3.asIdeal).count
          (Associates.mk ((freyCurve A B).levelLoweringIdeal ℚ p)).factors = 0 ∨
      (Associates.mk v3.asIdeal).count
          (Associates.mk ((freyCurve A B).levelLoweringIdeal ℚ p)).factors = 1 := by omega
  rcases h3cases with h3_0 | h3_1
  · left
    refine rat_ideal_eq_span_of_counts (WeierstrassCurve.levelLoweringIdeal_ne_bot ℚ _ p)
      (by decide) fun v ↦ ?_
    by_cases hv2 : Ideal.absNorm v.asIdeal = 2
    · rw [hcount_two v hv2, hv2, Nat.Prime.factorization_self Nat.prime_two]
    · by_cases hv3 : Ideal.absNorm v.asIdeal = 3
      · rw [hv_eq_v3 v hv3, h3_0, hv3_norm]
        exact (Nat.factorization_eq_zero_of_not_dvd (by decide)).symm
      · rw [hcount_other v hv2 hv3]
        have hq : (Ideal.absNorm v.asIdeal).Prime := by
          rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
          exact Rat.HeightOneSpectrum.prime_natGenerator v
        exact (Nat.factorization_eq_zero_of_not_dvd fun h2 ↦
          hv2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)).symm
  · right
    refine rat_ideal_eq_span_of_counts (WeierstrassCurve.levelLoweringIdeal_ne_bot ℚ _ p)
      (by decide) fun v ↦ ?_
    have h6_fac : ∀ q : ℕ, q.Prime →
        (6 : ℕ).factorization q = if q = 2 ∨ q = 3 then 1 else 0 := fun q hq ↦ by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two,
        Nat.Prime.factorization Nat.prime_three, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hq2 : q = 2
      · subst hq2; simp
      · by_cases hq3 : q = 3
        · subst hq3; simp
        · simp [hq2, hq3, Ne.symm hq2, Ne.symm hq3]
    have hq : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    rw [h6_fac _ hq]
    by_cases hv2 : Ideal.absNorm v.asIdeal = 2
    · rw [hcount_two v hv2]; simp only [hv2, true_or, ↓reduceIte]
    · by_cases hv3 : Ideal.absNorm v.asIdeal = 3
      · rw [hv_eq_v3 v hv3, h3_1, hv3_norm]; simp only [or_true, ↓reduceIte]
      · rw [hcount_other v hv2 hv3]; simp only [hv2, hv3, or_self, ↓reduceIte]

/-! ### 5. Primitive Ternary Fermat Reduction for $x^p + y^p + 3^\alpha z^p = 0$ -/

private lemma factor_out_gcd_triple {x y z : ℤ} (hxyz : x * y * z ≠ 0) :
    ∃ (g : ℕ) (x' y' z' : ℤ), 0 < g ∧
      x = (g : ℤ) * x' ∧ y = (g : ℤ) * y' ∧ z = (g : ℤ) * z' ∧
      ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ x' ∧ (q : ℤ) ∣ y' ∧ (q : ℤ) ∣ z') := by
  let g : ℕ := Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs
  have hx0 : x ≠ 0 := fun h ↦ hxyz (by simp [h])
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _
    (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hx0))
  have hgx : (g : ℤ) ∣ x := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hgy : (g : ℤ) ∣ y := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hgz : (g : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨x', hx'⟩ := hgx
  obtain ⟨y', hy'⟩ := hgy
  obtain ⟨z', hz'⟩ := hgz
  refine ⟨g, x', y', z', hgpos, hx', hy', hz', fun q hq ⟨hqx, hqy, hqz⟩ ↦ ?_⟩
  have h1 : q * g ∣ x.natAbs := by
    rw [← Int.natCast_dvd]; push_cast
    rcases hqx with ⟨a, ha⟩; exact ⟨a, by rw [hx', ha]; ring⟩
  have h2 : q * g ∣ y.natAbs := by
    rw [← Int.natCast_dvd]; push_cast
    rcases hqy with ⟨b, hb⟩; exact ⟨b, by rw [hy', hb]; ring⟩
  have h3 : q * g ∣ z.natAbs := by
    rw [← Int.natCast_dvd]; push_cast
    rcases hqz with ⟨c, hc⟩; exact ⟨c, by rw [hz', hc]; ring⟩
  have hqg : q * g ∣ g := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
  have hle : q * g ≤ g := Nat.le_of_dvd hgpos hqg
  have hq2 := hq.two_le
  nlinarith

/-- **Primitive Frey–Hellegouarch reduction for ternary Fermat equations**: any nonzero integer
solution to $x^p + y^p + 3^\alpha z^p = 0$ with prime $p \ge 5$ yields a primitive triple
$(A, B, C)$ with $A + B + C = 0$, $\gcd(A, B) = 1$, $32 \mid B$, $A \equiv -1 \pmod{4}$,
$p \mid v_2(B)$, and $p \mid v_q(A B C)$ for all primes $q \notin \{2, 3\}$. -/
theorem exists_primitive_frey_triple_of_ternary_fermat {p α : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {x y z : ℤ} (h : x ^ p + y ^ p + (3 : ℤ) ^ α * z ^ p = 0) (hxyz : x * y * z ≠ 0) :
    ∃ A B C : ℤ, A + B + C = 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ IsCoprime A B ∧
      32 ∣ B ∧ A ≡ -1 [ZMOD 4] ∧ p ∣ B.natAbs.factorization 2 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → p ∣ (A * B * C).natAbs.factorization q := by
  let k : ℕ := α / p
  let r : ℕ := α % p
  have hr : r < p := Nat.mod_lt α hp.pos
  have hα : α = p * k + r := (Nat.div_add_mod α p).symm
  let z₁ : ℤ := (3 : ℤ) ^ k * z
  have hz₁_eq : x ^ p + y ^ p + (3 : ℤ) ^ r * z₁ ^ p = 0 := by
    have hpow : (3 : ℤ) ^ r * z₁ ^ p = (3 : ℤ) ^ α * z ^ p := by
      dsimp only [z₁]
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_comm k p, add_comm r, ← hα]
    rw [hpow]
    exact h
  have hxyz₁ : x * y * z₁ ≠ 0 :=
    mul_ne_zero (fun h0 ↦ hxyz (by rw [h0, zero_mul]))
      (mul_ne_zero (pow_ne_zero k (by norm_num)) (fun h0 ↦ hxyz (by simp [h0])))
  obtain ⟨g, x₂, y₂, z₂, hgpos, hx₂, hy₂, hz₂, hprim⟩ := factor_out_gcd_triple hxyz₁
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hgpos.ne'
  have heq₂ : x₂ ^ p + y₂ ^ p + (3 : ℤ) ^ r * z₂ ^ p = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero p hg_ne) ?_
    rw [mul_zero]
    calc
      (g : ℤ) ^ p * (x₂ ^ p + y₂ ^ p + (3 : ℤ) ^ r * z₂ ^ p)
        = ((g : ℤ) * x₂) ^ p + ((g : ℤ) * y₂) ^ p + (3 : ℤ) ^ r * ((g : ℤ) * z₂) ^ p := by
          rw [mul_pow, mul_pow, mul_pow]; ring
      _ = x ^ p + y ^ p + (3 : ℤ) ^ r * z₁ ^ p := by rw [← hx₂, ← hy₂, ← hz₂]
      _ = 0 := hz₁_eq
  have hx₂_ne : x₂ ≠ 0 := fun h0 ↦ hxyz₁ (by rw [hx₂, h0, mul_zero, zero_mul, zero_mul])
  have hy₂_ne : y₂ ≠ 0 := fun h0 ↦ hxyz₁ (by rw [hy₂, h0, mul_zero, mul_zero, zero_mul])
  have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ hxyz₁ (by rw [hz₂, h0, mul_zero, mul_zero])
  let T₁ : ℤ := x₂ ^ p
  let T₂ : ℤ := y₂ ^ p
  let T₃ : ℤ := (3 : ℤ) ^ r * z₂ ^ p
  have hTsum : T₁ + T₂ + T₃ = 0 := heq₂
  have hT₁_ne : T₁ ≠ 0 := pow_ne_zero p hx₂_ne
  have hT₂_ne : T₂ ≠ 0 := pow_ne_zero p hy₂_ne
  have hT₃_ne : T₃ ≠ 0 := mul_ne_zero (pow_ne_zero r (by norm_num)) (pow_ne_zero p hz₂_ne)
  have hpair_cop : ∀ q : ℕ, q.Prime →
      ¬ ((q : ℤ) ∣ T₁ ∧ (q : ℤ) ∣ T₂) ∧
      ¬ ((q : ℤ) ∣ T₁ ∧ (q : ℤ) ∣ T₃) ∧
      ¬ ((q : ℤ) ∣ T₂ ∧ (q : ℤ) ∣ T₃) := by
    intro q hq
    have hcontra : (q : ℤ) ∣ T₁ → (q : ℤ) ∣ T₂ → False := by
      intro h1 h2
      have hqx : (q : ℤ) ∣ x₂ := Int.Prime.dvd_pow' hq h1
      have hqy : (q : ℤ) ∣ y₂ := Int.Prime.dvd_pow' hq h2
      have hqp : (q : ℤ) ^ p ∣ T₃ := by
        obtain ⟨a, ha⟩ := hqx; obtain ⟨b, hb⟩ := hqy
        refine ⟨-(a ^ p + b ^ p), ?_⟩
        have hT3 : T₃ = -(T₁ + T₂) := by linarith
        rw [hT3, show T₁ = ((q : ℤ) * a) ^ p by rw [← ha],
          show T₂ = ((q : ℤ) * b) ^ p by rw [← hb], mul_pow, mul_pow]
        ring
      have hqz : (q : ℤ) ∣ z₂ := by
        by_cases hq3 : q = 3
        · subst hq3
          have h3p : (3 : ℤ) ^ p ∣ (3 : ℤ) ^ r * z₂ ^ p := hqp
          have h3pr : (3 : ℤ) ^ (p - r) ∣ z₂ ^ p := by
            rcases h3p with ⟨m, hm⟩
            refine ⟨m, mul_left_cancel₀ (pow_ne_zero r (by norm_num : (3 : ℤ) ≠ 0)) ?_⟩
            rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hr)]
            exact hm
          have h3z : (3 : ℤ) ∣ z₂ ^ p := dvd_trans (dvd_pow_self 3 (by omega)) h3pr
          exact Int.Prime.dvd_pow' Nat.prime_three h3z
        · have hcop3 : IsCoprime ((q : ℤ) ^ p) ((3 : ℤ) ^ r) := by
            rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow, Int.natAbs_pow,
              Int.natAbs_natCast]
            change Nat.Coprime (q ^ p) (3 ^ r)
            exact (hq.coprime_iff_not_dvd.mpr fun h3 ↦
              hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)).pow p r
          exact Int.Prime.dvd_pow' hq
            (dvd_trans (dvd_pow_self (q : ℤ) hp.ne_zero) (hcop3.dvd_of_dvd_mul_left hqp))
      exact hprim q hq ⟨hqx, hqy, hqz⟩
    refine ⟨fun ⟨h1, h2⟩ ↦ hcontra h1 h2, fun ⟨h1, h3⟩ ↦ hcontra h1 ?_,
      fun ⟨h2, h3⟩ ↦ hcontra ?_ h2⟩
    · have hT2 : T₂ = -(T₁ + T₃) := by linarith
      rw [hT2]; exact dvd_neg.mpr (dvd_add h1 h3)
    · have hT1 : T₁ = -(T₂ + T₃) := by linarith
      rw [hT1]; exact dvd_neg.mpr (dvd_add h2 h3)
  have hcop12 : IsCoprime T₁ T₂ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    exact (hpair_cop q hq).1 ⟨Int.natCast_dvd.mpr hq1, Int.natCast_dvd.mpr hq2⟩
  have hcop13 : IsCoprime T₁ T₃ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨q, hq, hq1, hq3⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    exact (hpair_cop q hq).2.1 ⟨Int.natCast_dvd.mpr hq1, Int.natCast_dvd.mpr hq3⟩
  have hcop23 : IsCoprime T₂ T₃ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨q, hq, hq2, hq3⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    exact (hpair_cop q hq).2.2 ⟨Int.natCast_dvd.mpr hq2, Int.natCast_dvd.mpr hq3⟩
  have hval_T_2 : ∀ t : ℤ, t = T₁ ∨ t = T₂ ∨ t = T₃ → (2 : ℤ) ∣ t →
      32 ∣ t ∧ p ∣ t.natAbs.factorization 2 := by
    intro t ht h2t
    rcases ht with rfl | rfl | rfl
    · have h2x : (2 : ℤ) ∣ x₂ := Int.Prime.dvd_pow' Nat.prime_two h2t
      have h32 : (32 : ℤ) ∣ x₂ ^ p :=
        dvd_trans (by
          have : (2 : ℤ) ^ 5 ∣ (2 : ℤ) ^ p := pow_dvd_pow (2 : ℤ) hp5
          simpa using this) (pow_dvd_pow_of_dvd h2x p)
      have hfac : (x₂ ^ p).natAbs.factorization 2 = p * x₂.natAbs.factorization 2 := by
        rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨h32, hfac ▸ dvd_mul_right p _⟩
    · have h2y : (2 : ℤ) ∣ y₂ := Int.Prime.dvd_pow' Nat.prime_two h2t
      have h32 : (32 : ℤ) ∣ y₂ ^ p :=
        dvd_trans (by
          have : (2 : ℤ) ^ 5 ∣ (2 : ℤ) ^ p := pow_dvd_pow (2 : ℤ) hp5
          simpa using this) (pow_dvd_pow_of_dvd h2y p)
      have hfac : (y₂ ^ p).natAbs.factorization 2 = p * y₂.natAbs.factorization 2 := by
        rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨h32, hfac ▸ dvd_mul_right p _⟩
    · have h2z : (2 : ℤ) ∣ z₂ := by
        have hcop23' : IsCoprime (2 : ℤ) ((3 : ℤ) ^ r) := by
          rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow]
          change Nat.Coprime 2 (3 ^ r)
          exact (by decide : Nat.Coprime 2 3).pow_right r
        exact Int.Prime.dvd_pow' Nat.prime_two (hcop23'.dvd_of_dvd_mul_left h2t)
      have h32 : (32 : ℤ) ∣ (3 : ℤ) ^ r * z₂ ^ p :=
        dvd_mul_of_dvd_right (dvd_trans (by
          have : (2 : ℤ) ^ 5 ∣ (2 : ℤ) ^ p := pow_dvd_pow (2 : ℤ) hp5
          simpa using this) (pow_dvd_pow_of_dvd h2z p)) _
      have hfac : ((3 : ℤ) ^ r * z₂ ^ p).natAbs.factorization 2 =
          p * z₂.natAbs.factorization 2 := by
        have h3r : ((3 : ℤ) ^ r * z₂ ^ p).natAbs = 3 ^ r * z₂.natAbs ^ p := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]; rfl
        rw [h3r, Nat.factorization_mul (pow_ne_zero r (by decide))
            (pow_ne_zero p (Int.natAbs_ne_zero.mpr hz₂_ne)),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
          Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), zero_add,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨h32, hfac ▸ dvd_mul_right p _⟩
  have hprod_div : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 →
      p ∣ (T₁ * T₂ * T₃).natAbs.factorization q := by
    intro q hq _ hq3
    have hTprod : (T₁ * T₂ * T₃).natAbs = 3 ^ r * (x₂.natAbs * y₂.natAbs * z₂.natAbs) ^ p := by
      dsimp only [T₁, T₂, T₃]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_pow, Int.natAbs_pow, mul_pow, mul_pow]
      change x₂.natAbs ^ p * y₂.natAbs ^ p * (3 ^ r * z₂.natAbs ^ p) = _
      ring
    rw [hTprod, Nat.factorization_mul (pow_ne_zero r (by decide))
        (pow_ne_zero p (mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr hx₂_ne)
          (Int.natAbs_ne_zero.mpr hy₂_ne)) (Int.natAbs_ne_zero.mpr hz₂_ne))),
      Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_eq_of_ne hq3, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right p _
  have pick_order : ∀ (U V W : ℤ), U + V + W = 0 → U ≠ 0 → V ≠ 0 → W ≠ 0 →
      IsCoprime U V → IsCoprime W V → (2 : ℤ) ∣ V → ¬ (2 : ℤ) ∣ U →
      (V = T₁ ∨ V = T₂ ∨ V = T₃) → U * V * W = T₁ * T₂ * T₃ →
      ∃ A B C : ℤ, A + B + C = 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ IsCoprime A B ∧
        32 ∣ B ∧ A ≡ -1 [ZMOD 4] ∧ p ∣ B.natAbs.factorization 2 ∧
        ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → p ∣ (A * B * C).natAbs.factorization q := by
    intro U V W hUVW hU hV hW hUV hWV h2V h2U hVT hprod
    obtain ⟨h32V, hdiv2V⟩ := hval_T_2 V hVT h2V
    have h4V : (4 : ℤ) ∣ V := dvd_trans (by decide : (4 : ℤ) ∣ 32) h32V
    have hUmod : U % 4 = 1 ∨ U % 4 = 3 := by omega
    rcases hUmod with hU1 | hU3
    · refine ⟨W, V, U, by linarith, hW, hV, hU, hWV, h32V, ?_, hdiv2V, fun q hq hq2 hq3 ↦ ?_⟩
      · rw [Int.ModEq]; omega
      · rw [show W * V * U = U * V * W by ring, hprod]; exact hprod_div q hq hq2 hq3
    · refine ⟨U, V, W, hUVW, hU, hV, hW, hUV, h32V, ?_, hdiv2V, fun q hq hq2 hq3 ↦ ?_⟩
      · rw [Int.ModEq]; omega
      · rw [hprod]; exact hprod_div q hq hq2 hq3
  by_cases h2T1 : (2 : ℤ) ∣ T₁
  · have hnot2T2 : ¬ (2 : ℤ) ∣ T₂ := fun h2 ↦ (hpair_cop 2 Nat.prime_two).1 ⟨h2T1, h2⟩
    exact pick_order T₂ T₁ T₃ (by linarith) hT₂_ne hT₁_ne hT₃_ne hcop12.symm hcop13.symm
      h2T1 hnot2T2 (Or.inl rfl) (by ring)
  · by_cases h2T2 : (2 : ℤ) ∣ T₂
    · exact pick_order T₁ T₂ T₃ hTsum hT₁_ne hT₂_ne hT₃_ne hcop12 hcop23.symm
        h2T2 h2T1 (Or.inr (Or.inl rfl)) rfl
    · have h2T3 : (2 : ℤ) ∣ T₃ := by omega
      exact pick_order T₁ T₃ T₂ (by linarith) hT₁_ne hT₃_ne hT₂_ne hcop13 hcop23
        h2T3 h2T1 (Or.inr (Or.inr rfl)) (by ring)

/-! ### 6. Non-Vacuity Witness (Under Standard Lean Axioms) -/

-- Concrete minimal semistable Frey–Hellegouarch curve witness: (A, B, C) = (-1, 32, -31).
example :
    (-1 : ℤ) + 32 + (-31) = 0 ∧
    IsCoprime (-1 : ℤ) 32 ∧
    (32 : ℤ) ∣ 32 ∧
    (-1 : ℤ) ≡ -1 [ZMOD 4] ∧
    (freyCurve (-1) 32).IsElliptic ∧
    (freyCurve (-1) 32).Δ = (3844 : ℚ) ∧
    (freyCurve (-1) 32).c₄ = (993 : ℚ) ∧
    4 ≤ Nat.card (AddSubgroup.torsionBy (freyCurve (-1) 32).toAffine.Point (2 : ℤ)) := by
  have hsum : (-1 : ℤ) + 32 + (-31) = 0 := by norm_num
  have hcop : IsCoprime (-1 : ℤ) 32 := ⟨-1, 0, by norm_num⟩
  have h32 : (32 : ℤ) ∣ 32 := dvd_rfl
  have hA4 : (-1 : ℤ) ≡ -1 [ZMOD 4] := Int.ModEq.refl _
  refine ⟨hsum, hcop, h32, hA4,
    freyCurve_isElliptic hsum (by norm_num) (by norm_num) (by norm_num) h32 hA4, ?_, ?_,
    freyCurve_fullTwoTorsion hsum (by norm_num) (by norm_num) (by norm_num) h32 hA4⟩
  · rw [freyCurve_Δ hsum h32 hA4]; norm_num
  · rw [freyCurve_c₄ h32 hA4]; norm_num

end PaperLib.NumberTheory
