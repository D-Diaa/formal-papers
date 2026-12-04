/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta.KatoThetaFunction
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CurveExports
public import PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal Algebraic Siegel Units on the Fine Modular Curve `Y₁(L)`

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module constructs
Kato's universal algebraic Siegel units ${}_c g_{L, a} \in (\mathrm{Y1CoordRing}\, R\, L)^\times$
on the fine modular curve $Y_1(L)_R$ ($4 \le L$, $L \in R^\times$, $\gcd(c, 6L) = 1$, $L \nmid a$)
from `KatoThetaFunction`, following K. Kato (*Astérisque* **295**, 2004, §1.4, Prop. 1.3):

1. **Global Invertibility and Definition on `Y₁(L)`**
   (`y1UniversalCurve`, `isUnit_y1UniversalCurve_evalEval_ψ`, `y1SiegelUnit`, `y1SiegelUnit_def`,
   `y1SiegelUnit_one_eq_katoTheta`, `y1SiegelUnit_neg`, `y1SiegelUnit_map`,
   `y1SiegelUnit_smoothing_compat`):
   proves that `((y1UniversalCurve R L h4).ψ k).evalEval 0 0` is globally invertible in
   `Y1CoordRing R L` whenever $L \nmid k$ and $L \in R^\times$, defines
   ${}_c g_{L, a} \in (\mathrm{Y1CoordRing}\, R\, L)^\times$, and proves evenness, base-change
   functoriality, and Kato's $(c_1, c_2)$-smoothing compatibility.
2. **Degeneracy Pullback, Diamond Equivariance, and Mod-$L$ Periodicity**
   (`y1CoordRingDegeneracyHom`, `y1CoordRingDegeneracyHom_self`, `y1CoordRingDegeneracyHom_comp`,
   `y1CoordRingDiamondAut`, `y1CoordRingDiamondAut_one`, `y1CoordRingDiamondAut_mul`,
   `y1CoordRingMap_y1CoordRingDegeneracyHom`, `y1CoordRingMap_y1CoordRingDiamondAut`,
   `y1CoordRingMap_away_to_complex_injective`, `y1SiegelUnit_add_mul`,
   `y1SiegelUnit_degeneracy_pullback`, `y1SiegelUnit_diamond_pullback`):
   lifts `EllObj.yOneDegeneracy` and `EllObj.yOneDiamondAction` to `Y1CoordRing R L`, establishes
   injectivity of base change from $\mathbb{Z}[1/L]$ to $\mathbb{C}$ via flatness, and proves
   unconditional mod-$L$ periodicity ${}_c g_{L, a + k L} = {}_c g_{L, a}$, degeneracy pullback
   $\pi^*({}_c g_{M, a}) = {}_c g_{N, (N/M) a}$, and diamond equivariance
   $\langle u \rangle^*({}_c g_{L, a}) = {}_c g_{L, u a}$ over every commutative ring $R$ with
   $L \in R^\times$.
3. **Complex Uniformization, Cusp-Order Calibration, and Non-Triviality**
   (`y1ComplexPoint_y1SiegelUnit`, `y1SiegelUnit_cuspOrder_calibration`,
   `y1SiegelUnit_nontrivial_levelFour`):
   proves holomorphy and non-vanishing of `y1ComplexPoint` on $\mathbb{H}$, calibrates the
   algebraic discriminant exponent $(c^2 - 1)/12$ against `SiegelUnitDistribution`, and certifies
   non-triviality `${}_5 g_{4, 1} \ne 1` in `(Y1CoordRing ℚ 4)ˣ` via the order-$4$ curve
   $E_{1, -1} / \mathbb{Q}$ (`289 ≠ 1`).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite Polynomial
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open PaperLib.NumberTheory.EulerSystems.Kato.SiegelUnitDistribution
open scoped Manifold TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

universe u

/-! ### 1. Universal Elliptic Curve and Global Algebraic Siegel Units on `Y₁(L)` -/

section UniversalSiegelUnits

/-- The universal Tate normal form elliptic curve `Y² + A X Y + B Y = X³ + B X²` over the affine
coordinate ring `Y1CoordRing R L` (`4 ≤ L`). -/
@[expose] def y1UniversalCurve (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    WeierstrassCurve (Y1CoordRing R L) :=
  WeierstrassCurve.tateNormalForm (y1CoordA R L h4) (y1CoordB R L h4)

/-- Definitional unfolding of `y1UniversalCurve R L h4`. -/
theorem y1UniversalCurve_def (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1UniversalCurve R L h4 = WeierstrassCurve.tateNormalForm (y1CoordA R L h4) (y1CoordB R L h4) :=
  rfl

/-- `y1UniversalCurve R L h4` is an elliptic Weierstrass curve over `Y1CoordRing R L`. -/
instance isElliptic_y1UniversalCurve (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1UniversalCurve R L h4).IsElliptic :=
  ⟨isUnit_tateNormalForm_y1Coord_Δ R L h4⟩

/-- The discriminant of `y1UniversalCurve R L h4` is globally invertible in `Y1CoordRing R L`. -/
theorem isUnit_y1UniversalCurve_Δ (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsUnit (y1UniversalCurve R L h4).Δ :=
  isUnit_tateNormalForm_y1Coord_Δ R L h4

/-- Base change of `y1UniversalCurve` along `y1CoordRingMap φ L h4`. -/
theorem map_y1UniversalCurve {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1UniversalCurve R L h4).map (y1CoordRingMap φ L h4) = y1UniversalCurve S L h4 := by
  rw [y1UniversalCurve, WeierstrassCurve.map_tateNormalForm, y1CoordRingMap_y1CoordA,
    y1CoordRingMap_y1CoordB, y1UniversalCurve]

private theorem addOrderOf_tateNormalForm_zero {K : Type u} [Field K] [DecidableEq K]
    {a b : K} (hb : b ≠ 0) {N : ℕ}
    (h : (a, b) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder K N) :
    addOrderOf (Affine.Point.some (W' := (WeierstrassCurve.tateNormalForm a b).toAffine) 0 0
      (WeierstrassCurve.nonsingular_tateNormalForm_zero a hb)) = N := by
  rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at h
  have h2 := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp h.2).2
  rwa [PointedWeierstrassCurve.tateNormalForm_def] at h2

/-- **Global Invertibility of Non-Zero-Mod-`L` Division Polynomials on `Y₁(L)`**: whenever `4 ≤ L`
and `(L : R)` is a unit in `R`, for every integer `k : ℤ` not divisible by `L`, the division
polynomial value `((y1UniversalCurve R L h4).ψ k).evalEval 0 0` is a unit in `Y1CoordRing R L`. -/
theorem isUnit_y1UniversalCurve_evalEval_ψ (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (k : ℤ) (hk : ¬((L : ℤ) ∣ k)) :
    IsUnit (((y1UniversalCurve R L h4).ψ k).evalEval 0 0) := by
  classical
  by_contra hnu
  obtain ⟨m, hm, hmem⟩ := Ideal.exists_le_maximal
    (Ideal.span {(((y1UniversalCurve R L h4).ψ k).evalEval 0 0)})
    (Ideal.span_singleton_ne_top hnu)
  have _ : m.IsMaximal := hm
  let K := Y1CoordRing R L ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  let q : Y1CoordRing R L →ₐ[R] K := Ideal.Quotient.mkₐ R m
  have hLK : IsUnit (L : K) := by
    simpa only [map_natCast] using hLR.map (algebraMap R K)
  let multK : K ⊗[R] Y1CoordRing R L →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K) q (fun _ _ ↦ Commute.all _ _)
  let ψK : Y1CoordRing K L →ₐ[K] K :=
    multK.comp (y1CoordRingBaseChangeEquiv R K L h4 hLR).symm.toAlgHom
  have hψK_map : ∀ x : Y1CoordRing R L, ψK (y1CoordRingMap (algebraMap R K) L h4 x) = q x := by
    intro x
    have htmul : y1CoordRingBaseChangeEquiv R K L h4 hLR (1 ⊗ₜ[R] x) =
        y1CoordRingMap (algebraMap R K) L h4 x := by
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    rw [← htmul]
    change multK ((y1CoordRingBaseChangeEquiv R K L h4 hLR).symm
      (y1CoordRingBaseChangeEquiv R K L h4 hLR (1 ⊗ₜ[R] x))) = q x
    rw [AlgEquiv.symm_apply_apply]
    dsimp only [multK]
    rw [Algebra.TensorProduct.lift_tmul]
    simp
  have hex := eval_y1Coord_mem_tateNormalFormExactOrder K L h4 hLK ψK
  rw [← y1CoordRingMap_y1CoordA (algebraMap R K) L h4,
    ← y1CoordRingMap_y1CoordB (algebraMap R K) L h4, hψK_map, hψK_map] at hex
  have hb : q (y1CoordB R L h4) ≠ 0 :=
    (PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp hex).1
  let WK := WeierstrassCurve.tateNormalForm (q (y1CoordA R L h4)) (q (y1CoordB R L h4))
  have hWK : (y1UniversalCurve R L h4).map q.toRingHom = WK := by
    rw [y1UniversalCurve, WeierstrassCurve.map_tateNormalForm]
    rfl
  have hψ0 : (WK.ψ k).evalEval 0 0 = 0 := by
    rw [← hWK, show (0 : K) = q.toRingHom 0 by simp, evalEval_ψ_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem (Ideal.subset_span rfl))
  have hns : WK.toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.nonsingular_tateNormalForm_zero (q (y1CoordA R L h4)) hb
  have hkill : k • (Affine.Point.some (W' := WK.toAffine) 0 0 hns) = 0 :=
    zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp (zsmul_eq_zero_of_evalEval_ψ_eq_zero WK hns k hψ0)
  have hord : addOrderOf (Affine.Point.some (W' := WK.toAffine) 0 0 hns) = L :=
    addOrderOf_tateNormalForm_zero hb hex
  have hdvd : (L : ℤ) ∣ k := by
    rw [← hord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hkill
  exact hk hdvd

/-- Multiplying an integer not divisible by `L` by a natural number `c` coprime to `6 L` remains
not divisible by `L`. -/
theorem not_dvd_mul_of_coprime {L c : ℕ} {a : ℤ}
    (hc : Nat.Coprime c (6 * L)) (ha : ¬((L : ℤ) ∣ a)) :
    ¬((L : ℤ) ∣ (c : ℤ) * a) := by
  have hcL : Nat.Coprime c L := hc.coprime_dvd_right (dvd_mul_left L 6)
  have hcopZ : IsCoprime (L : ℤ) (c : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcL).symm
  intro hd
  exact ha (hcopZ.dvd_of_dvd_mul_left hd)

/-- **Universal Algebraic Kato Siegel Unit on `Y₁(L)_R`** (*Astérisque* **295**, §1.4): for
`4 ≤ L`, `IsUnit (L : R)`, `Nat.Coprime c (6 * L)`, and `¬((L : ℤ) ∣ a)`, defined in
`(Y1CoordRing R L)ˣ` by
`${}_c g_{L, a} = (-1)^((c - 1)/2) · Δ_L^((c² - 1)/12) · ψ_a(0, 0)^(c²) · ψ_{c a}(0, 0)⁻¹`. -/
@[expose] def y1SiegelUnit (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) : (Y1CoordRing R L)ˣ :=
  katoThetaSignUnit (Y1CoordRing R L) c *
    (isUnit_tateNormalForm_y1Coord_Δ R L h4).unit ^ ((c ^ 2 - 1) / 12) *
    (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR a ha).unit ^ (c ^ 2) *
    (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c : ℤ) * a)
      (not_dvd_mul_of_coprime hc ha)).unit⁻¹

/-- Unfolding formula for `y1SiegelUnit`. -/
theorem y1SiegelUnit_def (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    y1SiegelUnit R L h4 hLR c hc a ha =
      katoThetaSignUnit (Y1CoordRing R L) c *
        (isUnit_tateNormalForm_y1Coord_Δ R L h4).unit ^ ((c ^ 2 - 1) / 12) *
        (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR a ha).unit ^ (c ^ 2) *
        (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c : ℤ) * a)
          (not_dvd_mul_of_coprime hc ha)).unit⁻¹ :=
  rfl

/-- At `a = 1`, `y1SiegelUnit` equals `katoTheta` evaluated at the universal origin `(0, 0)`. -/
theorem y1SiegelUnit_one_eq_katoTheta (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (h1 : ¬((L : ℤ) ∣ (1 : ℤ))) :
    y1SiegelUnit R L h4 hLR c hc 1 h1 =
      katoTheta (y1UniversalCurve R L h4) c 0 0 (isUnit_y1UniversalCurve_Δ R L h4)
        (by
          simpa only [mul_one] using
            isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c : ℤ) * 1)
              (not_dvd_mul_of_coprime hc h1)) := by
  ext
  rw [y1SiegelUnit_def, katoTheta_def]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec, WeierstrassCurve.ψ_one,
    Polynomial.evalEval_one, one_pow, mul_one]
  congr 2

/-- **Evenness of Algebraic Siegel Units**: `${}_c g_{L, -a} = {}_c g_{L, a}`. -/
theorem y1SiegelUnit_neg (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    y1SiegelUnit R L h4 hLR c hc (-a) (fun hd ↦ ha (dvd_neg.mp hd)) =
      y1SiegelUnit R L h4 hLR c hc a ha := by
  have hc6 : Nat.Coprime c 6 := hc.coprime_dvd_right (dvd_mul_right 6 L)
  have hodd : Odd (c ^ 2) := by
    have hne : ¬Even (c : ℤ) := not_even_of_coprime_six hc6
    have hc_odd : Odd c := Nat.not_even_iff_odd.mp (fun hev ↦ hne (by exact_mod_cast hev))
    exact hc_odd.pow
  have hneg_a : (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR (-a)
      (fun hd ↦ ha (dvd_neg.mp hd))).unit =
      -(isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR a ha).unit := by
    ext
    simp only [IsUnit.unit_spec, Units.val_neg, WeierstrassCurve.ψ_neg, Polynomial.evalEval_neg]
  have hneg_ca : (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c : ℤ) * (-a))
      (not_dvd_mul_of_coprime hc (fun hd ↦ ha (dvd_neg.mp hd)))).unit =
      -(isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c : ℤ) * a)
        (not_dvd_mul_of_coprime hc ha)).unit := by
    ext
    simp only [IsUnit.unit_spec, Units.val_neg, mul_neg, WeierstrassCurve.ψ_neg,
      Polynomial.evalEval_neg]
  rw [y1SiegelUnit_def, y1SiegelUnit_def, hneg_a, hneg_ca, hodd.neg_pow]
  ext
  simp only [Units.val_mul, Units.val_neg]
  rw [show (((-(isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c : ℤ) * a)
      (not_dvd_mul_of_coprime hc ha)).unit)⁻¹ : (Y1CoordRing R L)ˣ) : Y1CoordRing R L) =
      -(((isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c : ℤ) * a)
        (not_dvd_mul_of_coprime hc ha)).unit⁻¹ : (Y1CoordRing R L)ˣ) : Y1CoordRing R L) from by
    simp [inv_neg]]
  ring

/-- **Base-Change Functoriality of `y1SiegelUnit`** along any ring homomorphism `φ : R →+* S`. -/
theorem y1SiegelUnit_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    Units.map (y1CoordRingMap φ L h4 : Y1CoordRing R L →* Y1CoordRing S L)
        (y1SiegelUnit R L h4 hLR c hc a ha) =
      y1SiegelUnit S L h4 (by simpa only [map_natCast] using hLR.map φ) c hc a ha := by
  have hLS : IsUnit (L : S) := by simpa only [map_natCast] using hLR.map φ
  have hΔ : Units.map (y1CoordRingMap φ L h4 : Y1CoordRing R L →* Y1CoordRing S L)
      (isUnit_tateNormalForm_y1Coord_Δ R L h4).unit =
      (isUnit_tateNormalForm_y1Coord_Δ S L h4).unit := by
    ext
    simp only [Units.coe_map, IsUnit.unit_spec]
    change (y1CoordRingMap φ L h4) (y1UniversalCurve R L h4).Δ = (y1UniversalCurve S L h4).Δ
    rw [← WeierstrassCurve.map_Δ, map_y1UniversalCurve]
  have hψ : ∀ (k : ℤ) (hk : ¬((L : ℤ) ∣ k)),
      Units.map (y1CoordRingMap φ L h4 : Y1CoordRing R L →* Y1CoordRing S L)
        (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR k hk).unit =
        (isUnit_y1UniversalCurve_evalEval_ψ S L h4 hLS k hk).unit := by
    intro k hk
    ext
    simp only [Units.coe_map, IsUnit.unit_spec]
    have hm := evalEval_ψ_map (y1UniversalCurve R L h4) (y1CoordRingMap φ L h4) 0 0 k
    rw [map_y1UniversalCurve, map_zero] at hm
    exact hm.symm
  rw [y1SiegelUnit_def, y1SiegelUnit_def, map_mul, map_mul, map_mul, map_pow, map_pow, map_inv,
    map_katoThetaSignUnit, hΔ, hψ a ha, hψ ((c : ℤ) * a) (not_dvd_mul_of_coprime hc ha)]

/-- **Exact Kato $(c_1, c_2)$-Smoothing Compatibility in `(Y1CoordRing R L)ˣ`**:
`({}_{c₁} g_{L, a})^(c₂²) · ({}_{c₁} g_{L, c₂ a})⁻¹ =
 ({}_{c₂} g_{L, a})^(c₁²) · ({}_{c₂} g_{L, c₁ a})⁻¹`. -/
theorem y1SiegelUnit_smoothing_compat (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) {c₁ c₂ : ℕ} (hc₁ : Nat.Coprime c₁ (6 * L))
    (hc₂ : Nat.Coprime c₂ (6 * L)) (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    y1SiegelUnit R L h4 hLR c₁ hc₁ a ha ^ (c₂ ^ 2) *
        (y1SiegelUnit R L h4 hLR c₁ hc₁ ((c₂ : ℤ) * a) (not_dvd_mul_of_coprime hc₂ ha))⁻¹ =
      y1SiegelUnit R L h4 hLR c₂ hc₂ a ha ^ (c₁ ^ 2) *
        (y1SiegelUnit R L h4 hLR c₂ hc₂ ((c₁ : ℤ) * a) (not_dvd_mul_of_coprime hc₁ ha))⁻¹ := by
  have hc₁6 : Nat.Coprime c₁ 6 := hc₁.coprime_dvd_right (dvd_mul_right 6 L)
  have hc₂6 : Nat.Coprime c₂ 6 := hc₂.coprime_dvd_right (dvd_mul_right 6 L)
  have h12₁ : 12 * ((c₁ ^ 2 - 1) / 12) = c₁ ^ 2 - 1 := twelve_mul_div_twelve_of_coprime_six hc₁6
  have h12₂ : 12 * ((c₂ ^ 2 - 1) / 12) = c₂ ^ 2 - 1 := twelve_mul_div_twelve_of_coprime_six hc₂6
  have hc₁_pos : 1 ≤ c₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc₁6; omega
  have hc₂_pos : 1 ≤ c₂ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc₂6; omega
  have hc₁_sq : 1 ≤ c₁ ^ 2 := by nlinarith
  have hc₂_sq : 1 ≤ c₂ ^ 2 := by nlinarith
  have hev₁ : Even (c₁ ^ 2 - 1) :=
    even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 12) ⟨(c₁ ^ 2 - 1) / 12, h12₁.symm⟩)
  have hev₂ : Even (c₂ ^ 2 - 1) :=
    even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 12) ⟨(c₂ ^ 2 - 1) / 12, h12₂.symm⟩)
  have hΔ_exp : ((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1) = ((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1) := by
    have hmul : 12 * (((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1)) =
        12 * (((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1)) := by
      calc 12 * (((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1))
          = (12 * ((c₁ ^ 2 - 1) / 12)) * (c₂ ^ 2 - 1) := by ring
        _ = (c₁ ^ 2 - 1) * (c₂ ^ 2 - 1) := by rw [h12₁]
        _ = (c₂ ^ 2 - 1) * (c₁ ^ 2 - 1) := by ring
        _ = (12 * ((c₂ ^ 2 - 1) / 12)) * (c₁ ^ 2 - 1) := by rw [h12₂]
        _ = 12 * (((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1)) := by ring
    omega
  have hsign₁ : katoThetaSignUnit (Y1CoordRing R L) c₁ ^ (c₂ ^ 2) *
      (katoThetaSignUnit (Y1CoordRing R L) c₁)⁻¹ = 1 := by
    rw [show c₂ ^ 2 = (c₂ ^ 2 - 1) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel, mul_one]
    exact katoThetaSignUnit_pow_even _ c₁ hev₂
  have hsign₂ : katoThetaSignUnit (Y1CoordRing R L) c₂ ^ (c₁ ^ 2) *
      (katoThetaSignUnit (Y1CoordRing R L) c₂)⁻¹ = 1 := by
    rw [show c₁ ^ 2 = (c₁ ^ 2 - 1) + 1 by omega, pow_succ, mul_assoc, mul_inv_cancel, mul_one]
    exact katoThetaSignUnit_pow_even _ c₂ hev₁
  have hψ12 : (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c₁ : ℤ) * ((c₂ : ℤ) * a))
      (not_dvd_mul_of_coprime hc₁ (not_dvd_mul_of_coprime hc₂ ha))).unit =
      (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c₂ : ℤ) * ((c₁ : ℤ) * a))
        (not_dvd_mul_of_coprime hc₂ (not_dvd_mul_of_coprime hc₁ ha))).unit := by
    ext
    simp only [IsUnit.unit_spec]
    rw [show (c₁ : ℤ) * ((c₂ : ℤ) * a) = (c₂ : ℤ) * ((c₁ : ℤ) * a) by ring]
  simp only [y1SiegelUnit_def, mul_pow, mul_inv, inv_inv]
  set uΔ := (isUnit_tateNormalForm_y1Coord_Δ R L h4).unit
  set ua := (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR a ha).unit
  set u1a := (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c₁ : ℤ) * a)
    (not_dvd_mul_of_coprime hc₁ ha)).unit
  set u2a := (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c₂ : ℤ) * a)
    (not_dvd_mul_of_coprime hc₂ ha)).unit
  set u12 := (isUnit_y1UniversalCurve_evalEval_ψ R L h4 hLR ((c₁ : ℤ) * ((c₂ : ℤ) * a))
    (not_dvd_mul_of_coprime hc₁ (not_dvd_mul_of_coprime hc₂ ha))).unit
  have hΔ₁ : (uΔ ^ ((c₁ ^ 2 - 1) / 12)) ^ (c₂ ^ 2) * (uΔ ^ ((c₁ ^ 2 - 1) / 12))⁻¹ =
      uΔ ^ (((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1)) := by
    conv_lhs => rw [show c₂ ^ 2 = (c₂ ^ 2 - 1) + 1 by omega]
    rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one, ← pow_mul]
  have hΔ₂ : (uΔ ^ ((c₂ ^ 2 - 1) / 12)) ^ (c₁ ^ 2) * (uΔ ^ ((c₂ ^ 2 - 1) / 12))⁻¹ =
      uΔ ^ (((c₂ ^ 2 - 1) / 12) * (c₁ ^ 2 - 1)) := by
    conv_lhs => rw [show c₁ ^ 2 = (c₁ ^ 2 - 1) + 1 by omega]
    rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one, ← pow_mul]
  rw [← hψ12]
  have hpow_a : (ua ^ (c₁ ^ 2)) ^ (c₂ ^ 2) = (ua ^ (c₂ ^ 2)) ^ (c₁ ^ 2) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hpow_1 : (u1a⁻¹) ^ (c₂ ^ 2) = (u1a ^ (c₂ ^ 2))⁻¹ := inv_pow u1a (c₂ ^ 2)
  have hpow_2 : (u2a⁻¹) ^ (c₁ ^ 2) = (u2a ^ (c₁ ^ 2))⁻¹ := inv_pow u2a (c₁ ^ 2)
  calc katoThetaSignUnit (Y1CoordRing R L) c₁ ^ (c₂ ^ 2) *
        (uΔ ^ ((c₁ ^ 2 - 1) / 12)) ^ (c₂ ^ 2) * (ua ^ (c₁ ^ 2)) ^ (c₂ ^ 2) *
        (u1a⁻¹) ^ (c₂ ^ 2) * ((katoThetaSignUnit (Y1CoordRing R L) c₁)⁻¹ *
          (uΔ ^ ((c₁ ^ 2 - 1) / 12))⁻¹ * (u2a ^ (c₁ ^ 2))⁻¹ * u12)
      = (katoThetaSignUnit (Y1CoordRing R L) c₁ ^ (c₂ ^ 2) *
          (katoThetaSignUnit (Y1CoordRing R L) c₁)⁻¹) *
        ((uΔ ^ ((c₁ ^ 2 - 1) / 12)) ^ (c₂ ^ 2) * (uΔ ^ ((c₁ ^ 2 - 1) / 12))⁻¹) *
        ((ua ^ (c₁ ^ 2)) ^ (c₂ ^ 2) * (u1a⁻¹) ^ (c₂ ^ 2) * (u2a ^ (c₁ ^ 2))⁻¹ * u12) := by ac_rfl
    _ = 1 * uΔ ^ (((c₁ ^ 2 - 1) / 12) * (c₂ ^ 2 - 1)) *
        ((ua ^ (c₂ ^ 2)) ^ (c₁ ^ 2) * (u2a⁻¹) ^ (c₁ ^ 2) * (u1a ^ (c₂ ^ 2))⁻¹ * u12) := by
        rw [hsign₁, hΔ₁, hpow_a, hpow_1, hpow_2]; ac_rfl
    _ = (katoThetaSignUnit (Y1CoordRing R L) c₂ ^ (c₁ ^ 2) *
          (katoThetaSignUnit (Y1CoordRing R L) c₂)⁻¹) *
        ((uΔ ^ ((c₂ ^ 2 - 1) / 12)) ^ (c₁ ^ 2) * (uΔ ^ ((c₂ ^ 2 - 1) / 12))⁻¹) *
        ((ua ^ (c₂ ^ 2)) ^ (c₁ ^ 2) * (u2a⁻¹) ^ (c₁ ^ 2) * (u1a ^ (c₂ ^ 2))⁻¹ * u12) := by
        rw [hsign₂, hΔ₂, hΔ_exp]
    _ = _ := by ac_rfl

end UniversalSiegelUnits

/-! ### 2. Degeneracy Pullback, Diamond Equivariance, and Mod-`L` Periodicity -/

section TowerEquivariance

/-- The `R`-algebra degeneracy homomorphism `π^* : Y1CoordRing R M →ₐ[R] Y1CoordRing R N` induced
by `EllObj.yOneDegeneracy` across `M ∣ N` (`4 ≤ M`). -/
def y1CoordRingDegeneracyHom (R : Type u) [CommRing R] {M N : ℕ} [NeZero M] [NeZero N]
    (h4 : 4 ≤ M) (hMN : M ∣ N) :
    Y1CoordRing R M →ₐ[R] Y1CoordRing R N where
  toRingHom := ((EllObj.yOneDegeneracy (Spec (.of R)) h4 hMN).base.appTop).hom
  commutes' r := by
    change ((EllObj.yOneDegeneracy (Spec (.of R)) h4 hMN).base.appTop)
        ((EllObj.yOne (Spec (.of R)) M).structureMap.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
      (EllObj.yOne (Spec (.of R)) N).structureMap.appTop ((Scheme.ΓSpecIso (.of R)).inv r)
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      (EllObj.yOneDegeneracy (Spec (.of R)) h4 hMN).base_structureMap]

/-- At equal levels `N ∣ N`, `y1CoordRingDegeneracyHom` is the identity `R`-algebra map. -/
@[simp]
theorem y1CoordRingDegeneracyHom_self (R : Type u) [CommRing R] (N : ℕ) [NeZero N] (h4 : 4 ≤ N)
    (h : N ∣ N := dvd_rfl) :
    y1CoordRingDegeneracyHom R h4 h = AlgHom.id R (Y1CoordRing R N) := by
  ext x
  change (((EllObj.yOneDegeneracy (Spec (.of R)) h4 h).base.appTop).hom) x = x
  rw [EllObj.yOneDegeneracy_self]
  simp

/-- Functoriality of `y1CoordRingDegeneracyHom` across `L ∣ M ∣ N`. -/
theorem y1CoordRingDegeneracyHom_comp (R : Type u) [CommRing R] {L M N : ℕ} [NeZero L] [NeZero M]
    [NeZero N] (h4L : 4 ≤ L) (hLM : L ∣ M) (hMN : M ∣ N) :
    (y1CoordRingDegeneracyHom R (le_trans h4L (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M))
        hLM)) hMN).comp (y1CoordRingDegeneracyHom R h4L hLM) =
      y1CoordRingDegeneracyHom R h4L (hLM.trans hMN) := by
  ext x
  have hcomp := EllObj.yOneDegeneracy_comp (Spec (.of R)) h4L hLM hMN
  change (((EllObj.yOneDegeneracy (Spec (.of R)) _ hMN).base.appTop).hom)
      ((((EllObj.yOneDegeneracy (Spec (.of R)) h4L hLM).base.appTop).hom) x) =
    (((EllObj.yOneDegeneracy (Spec (.of R)) h4L (hLM.trans hMN)).base.appTop).hom) x
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, ← EllObj.comp_base,
    hcomp]

/-- The diamond `R`-algebra automorphism `⟨u⟩^* : Y1CoordRing R L ≃ₐ[R] Y1CoordRing R L` induced
by `EllObj.yOneDiamondAction` (`4 ≤ L`, `u ∈ (ZMod L)ˣ`). -/
def y1CoordRingDiamondAut (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) : Y1CoordRing R L ≃ₐ[R] Y1CoordRing R L :=
  let iso := (EllObj.yOneDiamondAction (Spec (.of R)) h4 (.op u)).asIso
  { toFun := (iso.hom.base.appTop).hom
    invFun := (iso.inv.base.appTop).hom
    left_inv x := by
      change ((iso.hom.base.appTop ≫ iso.inv.base.appTop).hom) x = x
      rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, iso.inv_hom_id]
      simp
    right_inv x := by
      change ((iso.inv.base.appTop ≫ iso.hom.base.appTop).hom) x = x
      rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, iso.hom_inv_id]
      simp
    map_mul' := (iso.hom.base.appTop).hom.map_mul
    map_add' := (iso.hom.base.appTop).hom.map_add
    commutes' r := by
      change (iso.hom.base.appTop)
          ((EllObj.yOne (Spec (.of R)) L).structureMap.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) =
        (EllObj.yOne (Spec (.of R)) L).structureMap.appTop ((Scheme.ΓSpecIso (.of R)).inv r)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, iso.hom.base_structureMap] }

/-- `y1CoordRingDiamondAut` is trivial at `u = 1`. -/
@[simp]
theorem y1CoordRingDiamondAut_one (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1CoordRingDiamondAut R L h4 1 = AlgEquiv.refl := by
  ext x
  change (((EllObj.yOneDiamondAction (Spec (.of R)) h4 1).asIso.hom.base.appTop).hom) x = x
  rw [map_one, Aut.one_asIso, Iso.refl_hom]
  simp

/-- Multiplicativity of `y1CoordRingDiamondAut` in `u ∈ (ZMod L)ˣ`. -/
theorem y1CoordRingDiamondAut_mul (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u v : (ZMod L)ˣ) (x : Y1CoordRing R L) :
    y1CoordRingDiamondAut R L h4 (u * v) x =
      y1CoordRingDiamondAut R L h4 u (y1CoordRingDiamondAut R L h4 v x) := by
  have hmul :
      (EllObj.yOneDiamondAction (Spec (.of R)) h4 (.op (u * v))).asIso.hom =
        (EllObj.yOneDiamondAction (Spec (.of R)) h4 (.op u)).asIso.hom ≫
          (EllObj.yOneDiamondAction (Spec (.of R)) h4 (.op v)).asIso.hom := by
    have h := congrArg (fun a : Aut _ ↦ a.asIso.hom)
      ((EllObj.yOneDiamondAction (Spec (.of R)) h4).map_mul (.op v) (.op u))
    rw [← MulOpposite.op_mul, Aut.mul_asIso, Iso.trans_hom] at h
    exact h
  change (((EllObj.yOneDiamondAction (Spec (.of R)) h4 (.op (u * v))).asIso.hom.base.appTop).hom)
      x = _
  rw [hmul, EllObj.comp_base, Scheme.Hom.comp_appTop]
  rfl

open MonObj in
/-- Shared base-change naturality for any `EllObj` arrows `dR, dS` between `yOne` models pulling
back `yOnePoint` to the same power `d`. -/
private theorem y1CoordRingMap_of_yOnePowHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (h4N : 4 ≤ N) (d : ℕ)
    (dR : EllObj.yOne (Spec (.of R)) N ⟶ EllObj.yOne (Spec (.of R)) M)
    (dS : EllObj.yOne (Spec (.of S)) N ⟶ EllObj.yOne (Spec (.of S)) M)
    (hdR : EllipticCurveGeom.pointsPullback dR.isPullback dR.zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := M)) =
      (EllObj.yOnePoint (B := Spec (.of R)) (N := N)) ^ d)
    (hdS : EllipticCurveGeom.pointsPullback dS.isPullback dS.zero_total
        (EllObj.yOnePoint (B := Spec (.of S)) (N := M)) =
      (EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ d)
    (x : Y1CoordRing R M) :
    y1CoordRingMap φ N h4N ((dR.base.appTop).hom x) =
      (dS.base.appTop).hom (y1CoordRingMap φ M h4M x) := by
  let b : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom φ)
  let dSp : pushBaseObj b (EllObj.yOne (Spec (.of S)) N) ⟶
      pushBaseObj b (EllObj.yOne (Spec (.of S)) M) :=
    EllObj.Hom.mk dS.base (by rw [← Category.assoc, dS.base_structureMap]) dS.total dS.isPullback
      dS.zero_total
  have hcomm : dSp ≫ yOnePushHom b M h4M = yOnePushHom b N h4N ≫ dR := by
    refine hom_yOne_Unique h4M ?_
    have hL : EllipticCurveGeom.pointsPullback (dSp ≫ yOnePushHom b M h4M).isPullback
        (dSp ≫ yOnePushHom b M h4M).zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := M)) =
        (EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ d := by
      symm
      rw [EllipticCurveGeom.eq_pointsPullback_iff, EllObj.comp_total, EllObj.comp_base]
      have h1 := EllipticCurveGeom.pointsPullback_left_comp dS.isPullback dS.zero_total
        (EllObj.yOnePoint (B := Spec (.of S)) (N := M))
      rw [hdS] at h1
      have h2 := EllipticCurveGeom.pointsPullback_left_comp (yOnePushHom b M h4M).isPullback
        (yOnePushHom b M h4M).zero_total (EllObj.yOnePoint (B := Spec (.of R)) (N := M))
      rw [pointsPullback_yOnePushHom] at h2
      change ((EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ d).left ≫
          dS.total ≫ (yOnePushHom b M h4M).total =
        (dS.base ≫ (yOnePushHom b M h4M).base) ≫
          (EllObj.yOnePoint (B := Spec (.of R)) (N := M)).left
      rw [reassoc_of% h1, h2, Category.assoc]
    have hR : EllipticCurveGeom.pointsPullback (yOnePushHom b N h4N ≫ dR).isPullback
        (yOnePushHom b N h4N ≫ dR).zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := M)) =
        (EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ d := by
      symm
      rw [EllipticCurveGeom.eq_pointsPullback_iff, EllObj.comp_total, EllObj.comp_base]
      have h1 := EllipticCurveGeom.pointsPullback_left_comp dR.isPullback dR.zero_total
        (EllObj.yOnePoint (B := Spec (.of R)) (N := M))
      rw [hdR] at h1
      have h2 := EllipticCurveGeom.pointsPullback_left_comp (yOnePushHom b N h4N).isPullback
        (yOnePushHom b N h4N).zero_total
        ((EllObj.yOnePoint (B := Spec (.of R)) (N := N)) ^ d)
      have hpow : EllipticCurveGeom.pointsPullback (yOnePushHom b N h4N).isPullback
          (yOnePushHom b N h4N).zero_total
          ((EllObj.yOnePoint (B := Spec (.of R)) (N := N)) ^ d) =
          (EllObj.yOnePoint (B := Spec (.of S)) (N := N)) ^ d := by
        rw [map_pow, pointsPullback_yOnePushHom]
      rw [hpow] at h2
      rw [reassoc_of% h2, h1, Category.assoc]
    exact hL.trans hR.symm
  have hbase : dS.base ≫ yOneBaseMap b M h4M = yOneBaseMap b N h4N ≫ dR.base := by
    have h := congrArg EllObj.Hom.base hcomm
    rw [EllObj.comp_base, EllObj.comp_base, yOnePushHom_base, yOnePushHom_base] at h
    exact h
  rw [y1CoordRingMap_apply, y1CoordRingMap_apply]
  change ((yOneBaseMap b N h4N).appTop.hom) ((dR.base.appTop.hom) x) =
    (dS.base.appTop.hom) (((yOneBaseMap b M h4M).appTop.hom) x)
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, ← hbase,
    Scheme.Hom.comp_appTop]
  rfl

/-- Naturality of `y1CoordRingDegeneracyHom` under base change `φ : R →+* S`. -/
theorem y1CoordRingMap_y1CoordRingDegeneracyHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {M N : ℕ} [NeZero M] [NeZero N] (h4 : 4 ≤ M) (hMN : M ∣ N)
    (x : Y1CoordRing R M) :
    y1CoordRingMap φ N (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN))
        (y1CoordRingDegeneracyHom R h4 hMN x) =
      y1CoordRingDegeneracyHom S h4 hMN (y1CoordRingMap φ M h4 x) :=
  y1CoordRingMap_of_yOnePowHom φ h4
    (le_trans h4 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)) (N / M)
    (EllObj.yOneDegeneracy (Spec (.of R)) h4 hMN)
    (EllObj.yOneDegeneracy (Spec (.of S)) h4 hMN)
    (EllObj.pointsPullback_yOneDegeneracy _ h4 hMN)
    (EllObj.pointsPullback_yOneDegeneracy _ h4 hMN) x

/-- Naturality of `y1CoordRingDiamondAut` under base change `φ : R →+* S`. -/
theorem y1CoordRingMap_y1CoordRingDiamondAut {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ) (x : Y1CoordRing R L) :
    y1CoordRingMap φ L h4 (y1CoordRingDiamondAut R L h4 u x) =
      y1CoordRingDiamondAut S L h4 u (y1CoordRingMap φ L h4 x) :=
  y1CoordRingMap_of_yOnePowHom φ h4 h4 u.val.val
    ((EllObj.yOneDiamondAction (Spec (.of R)) h4 (.op u)).asIso.hom)
    ((EllObj.yOneDiamondAction (Spec (.of S)) h4 (.op u)).asIso.hom)
    (by simp [EllObj.pointsPullback_yOneDiamondAction_hom])
    (by simp [EllObj.pointsPullback_yOneDiamondAction_hom]) x

/-- Canonical injective homomorphism `ℤ[1/L] →+* ℂ`. -/
@[expose] def awayIntToComplex (L : ℕ) [NeZero L] : Localization.Away (L : ℤ) →+* ℂ :=
  IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom ℂ)
    (isUnit_iff_ne_zero.mpr (by simp [NeZero.ne L]))

private theorem awayIntToComplex_injective (L : ℕ) [NeZero L] :
    Function.Injective (awayIntToComplex L) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (L : ℤ)) z
  let lk : Submonoid.powers (L : ℤ) := ⟨(L : ℤ) ^ k, k, rfl⟩
  have hmul := congrArg (· * ((L : ℂ) ^ k)) hz
  simp only [zero_mul] at hmul
  have hlk : awayIntToComplex L (algebraMap ℤ (Localization.Away (L : ℤ)) lk.1) = (L : ℂ) ^ k := by
    rw [awayIntToComplex, IsLocalization.Away.lift_eq]
    simp [lk]
  rw [← hlk, ← map_mul, IsLocalization.mk'_spec (M := Submonoid.powers (L : ℤ)) _ a lk,
    awayIntToComplex, IsLocalization.Away.lift_eq] at hmul
  have ha0 : a = 0 := Int.cast_injective (α := ℂ) (by simpa using hmul)
  simp [ha0]

/-- **Injectivity of Universal Base Change `Y1CoordRing ℤ[1/L] L →+* Y1CoordRing ℂ L`**:
follows from flatness of `Y1CoordRing ℤ[1/L] L` over `ℤ[1/L]` and `y1CoordRingBaseChangeEquiv`. -/
theorem y1CoordRingMap_away_to_complex_injective (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Function.Injective (y1CoordRingMap (awayIntToComplex L) L h4) := by
  let A := Localization.Away (L : ℤ)
  let _ : Algebra A ℂ := (awayIntToComplex L).toAlgebra
  have hLA : IsUnit (L : A) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := A) (L : ℤ)
  have _ : Module.Flat A (Y1CoordRing A L) := flat_y1CoordRing_of_isUnit A L h4 hLA
  let e := y1CoordRingBaseChangeEquiv A ℂ L h4 hLA
  let incR : Y1CoordRing A L →+* ℂ ⊗[A] Y1CoordRing A L :=
    (Algebra.TensorProduct.includeRight (R := A) (A := ℂ) (B := Y1CoordRing A L)).toRingHom
  have hcomp : y1CoordRingMap (awayIntToComplex L) L h4 = e.toRingHom.comp incR := by
    ext x
    change y1CoordRingMap (awayIntToComplex L) L h4 x =
      y1CoordRingBaseChangeEquiv A ℂ L h4 hLA (1 ⊗ₜ[A] x)
    rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    rfl
  rw [hcomp]
  have hlin : Function.Injective (LinearMap.rTensor (Y1CoordRing A L)
      (Algebra.linearMap A ℂ)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := Y1CoordRing A L)
      (f := Algebra.linearMap A ℂ) (awayIntToComplex_injective L)
  have hinc : Function.Injective incR := by
    intro x y hxy
    have h1 := hlin (show LinearMap.rTensor (Y1CoordRing A L) (Algebra.linearMap A ℂ)
        ((TensorProduct.lid A (Y1CoordRing A L)).symm x) =
        LinearMap.rTensor (Y1CoordRing A L) (Algebra.linearMap A ℂ)
        ((TensorProduct.lid A (Y1CoordRing A L)).symm y) by
      simpa [incR, TensorProduct.lid_symm_apply] using hxy)
    exact (TensorProduct.lid A (Y1CoordRing A L)).symm.injective h1
  exact e.injective.comp hinc

/-- Evaluation of `y1SiegelUnit` at a `K`-point `ψ` equals `katoTheta` at `a • (0, 0)`. -/
private theorem eval_y1SiegelUnit_eq_katoTheta_zsmul {K : Type u} [Field K] [DecidableEq K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K))
    (ψ : Y1CoordRing K L →ₐ[K] K) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let W := WeierstrassCurve.tateNormalForm (ψ (y1CoordA K L h4)) (ψ (y1CoordB K L h4))
    let hb : ψ (y1CoordB K L h4) ≠ 0 := ((isUnit_y1CoordB K L h4).map ψ).ne_zero
    let hns0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb
    ∀ (xa ya : K) (hnsa : W.toAffine.Nonsingular xa ya),
      a • Affine.Point.some (W' := W.toAffine) 0 0 hns0 = Affine.Point.some xa ya hnsa →
      ∀ (hΔ : IsUnit W.Δ) (hψc : IsUnit ((W.ψ c).evalEval xa ya)),
        ψ (y1SiegelUnit K L h4 hLK c hc a ha : Y1CoordRing K L) =
          (katoTheta W c xa ya hΔ hψc : K) := by
  intro W hb hns0 xa ya hnsa haP hΔ hψc
  have hW_map : (y1UniversalCurve K L h4).map ψ.toRingHom = W := by
    rw [y1UniversalCurve, WeierstrassCurve.map_tateNormalForm]
    rfl
  have hmul := evalEval_ψ_mul_point W hns0 hnsa (c : ℤ) a haP
  have hmap_ψ : ∀ (k : ℤ), ψ (((y1UniversalCurve K L h4).ψ k).evalEval 0 0) =
      (W.ψ k).evalEval 0 0 := fun k ↦ by
    have hm := evalEval_ψ_map (y1UniversalCurve K L h4) ψ.toRingHom 0 0 k
    rw [hW_map, map_zero] at hm
    exact hm.symm
  have hψca_ne : (W.ψ ((c : ℤ) * a)).evalEval 0 0 ≠ 0 := by
    have hu := (isUnit_y1UniversalCurve_evalEval_ψ K L h4 hLK ((c : ℤ) * a)
      (not_dvd_mul_of_coprime hc ha)).map ψ.toRingHom
    change IsUnit (ψ (((y1UniversalCurve K L h4).ψ ((c : ℤ) * a)).evalEval 0 0)) at hu
    rw [hmap_ψ] at hu
    exact hu.ne_zero
  have hmap_Δ : ψ (y1UniversalCurve K L h4).Δ = W.Δ := by
    rw [← hW_map, WeierstrassCurve.map_Δ]
    rfl
  have hLHS : ψ (y1SiegelUnit K L h4 hLK c hc a ha : Y1CoordRing K L) *
      (W.ψ ((c : ℤ) * a)).evalEval 0 0 =
      (-1 : K) ^ ((c - 1) / 2) * W.Δ ^ ((c ^ 2 - 1) / 12) *
        ((W.ψ a).evalEval 0 0) ^ (c ^ 2) := by
    rw [← hmap_ψ ((c : ℤ) * a), ← map_mul]
    have hmul_u : (y1SiegelUnit K L h4 hLK c hc a ha : Y1CoordRing K L) *
        (((y1UniversalCurve K L h4).ψ ((c : ℤ) * a)).evalEval 0 0) =
        (-1 : Y1CoordRing K L) ^ ((c - 1) / 2) *
          (y1UniversalCurve K L h4).Δ ^ ((c ^ 2 - 1) / 12) *
          (((y1UniversalCurve K L h4).ψ a).evalEval 0 0) ^ (c ^ 2) := by
      rw [y1SiegelUnit_def]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_katoThetaSignUnit, IsUnit.unit_spec]
      rw [mul_assoc, mul_assoc, show (((isUnit_y1UniversalCurve_evalEval_ψ K L h4 hLK
          ((c : ℤ) * a) (not_dvd_mul_of_coprime hc ha)).unit⁻¹ : (Y1CoordRing K L)ˣ) :
          Y1CoordRing K L) *
          (((y1UniversalCurve K L h4).ψ ((c : ℤ) * a)).evalEval 0 0) = 1 from by simp, mul_one]
      rw [← y1UniversalCurve]
    rw [hmul_u, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, hmap_Δ, hmap_ψ a]
  have hRHS : (katoTheta W c xa ya hΔ hψc : K) * (W.ψ ((c : ℤ) * a)).evalEval 0 0 =
      (-1 : K) ^ ((c - 1) / 2) * W.Δ ^ ((c ^ 2 - 1) / 12) *
        ((W.ψ a).evalEval 0 0) ^ (c ^ 2) := by
    rw [hmul, Int.natAbs_natCast, ← mul_assoc, coe_katoTheta_mul_evalEval_ψ]
  exact mul_right_cancel₀ hψca_ne (hLHS.trans hRHS.symm)

private theorem exists_some_zsmul_tateNormalForm {K : Type u} [Field K] [DecidableEq K]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLK : IsUnit (L : K))
    (ψ : Y1CoordRing K L →ₐ[K] K) (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    let W := WeierstrassCurve.tateNormalForm (ψ (y1CoordA K L h4)) (ψ (y1CoordB K L h4))
    let hb : ψ (y1CoordB K L h4) ≠ 0 := ((isUnit_y1CoordB K L h4).map ψ).ne_zero
    let hns0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb
    ∃ (xa ya : K) (hnsa : W.toAffine.Nonsingular xa ya),
      a • Affine.Point.some (W' := W.toAffine) 0 0 hns0 = Affine.Point.some xa ya hnsa := by
  intro W hb hns0
  have hex := eval_y1Coord_mem_tateNormalFormExactOrder K L h4 hLK ψ
  have hord : addOrderOf (Affine.Point.some (W' := W.toAffine) 0 0 hns0) = L :=
    addOrderOf_tateNormalForm_zero hb hex
  have hne : a • Affine.Point.some (W' := W.toAffine) 0 0 hns0 ≠ 0 := by
    intro h0
    exact ha (hord ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0)
  exact Affine.Point.exists_eq_some_of_ne_zero hne

/-- **Exact Mod-$L$ Periodicity of Universal Algebraic Siegel Units**: for every commutative ring
`R` with `IsUnit (L : R)` (`4 ≤ L`), every `c` coprime to `6 L`, every `a` with `L ∤ a`, and
every `k : ℤ`, `${}_c g_{L, a + k L} = {}_c g_{L, a}` in `(Y1CoordRing R L)ˣ`. -/
theorem y1SiegelUnit_add_mul (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a k : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    y1SiegelUnit R L h4 hLR c hc (a + k * (L : ℤ))
        (fun hd ↦ ha ((dvd_add_left (dvd_mul_left (L : ℤ) k)).mp hd)) =
      y1SiegelUnit R L h4 hLR c hc a ha := by
  have ha' : ¬((L : ℤ) ∣ a + k * (L : ℤ)) :=
    fun hd ↦ ha ((dvd_add_left (dvd_mul_left (L : ℤ) k)).mp hd)
  have hLℂ : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hℂ : y1SiegelUnit ℂ L h4 hLℂ c hc (a + k * (L : ℤ)) ha' =
      y1SiegelUnit ℂ L h4 hLℂ c hc a ha := by
    classical
    ext
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_y1ComplexPoint_eq_zero h4
    intro z
    rw [map_sub, sub_eq_zero]
    let ψ := y1ComplexPoint L h4 z
    obtain ⟨xa, ya, hnsa, haP⟩ := exists_some_zsmul_tateNormalForm L h4 hLℂ ψ a ha
    have hex := eval_y1Coord_mem_tateNormalFormExactOrder ℂ L h4 hLℂ ψ
    let W := WeierstrassCurve.tateNormalForm (ψ (y1CoordA ℂ L h4)) (ψ (y1CoordB ℂ L h4))
    have hΔ : IsUnit W.Δ := by
      have h1 := (isUnit_tateNormalForm_y1Coord_Δ ℂ L h4).map ψ.toRingHom
      rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at h1
    let hb : ψ (y1CoordB ℂ L h4) ≠ 0 := ((isUnit_y1CoordB ℂ L h4).map ψ).ne_zero
    let hns0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb
    have hord : addOrderOf (Affine.Point.some (W' := W.toAffine) 0 0 hns0) = L :=
      addOrderOf_tateNormalForm_zero hb hex
    have hLP : (L : ℤ) • Affine.Point.some (W' := W.toAffine) 0 0 hns0 = 0 := by
      rw [natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero]
    have ha'P : (a + k * (L : ℤ)) • Affine.Point.some (W' := W.toAffine) 0 0 hns0 =
        Affine.Point.some xa ya hnsa := by
      rw [add_zsmul, mul_zsmul, hLP, zsmul_zero, add_zero]
      exact haP
    have hψc : IsUnit ((W.ψ c).evalEval xa ya) := by
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
      have hc0 : (c : ℤ) • Affine.Point.some xa ya hnsa = 0 :=
        zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
          (zsmul_eq_zero_of_evalEval_ψ_eq_zero W hnsa c h0)
      rw [← haP, ← mul_zsmul] at hc0
      exact not_dvd_mul_of_coprime hc ha (hord ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0)
    rw [eval_y1SiegelUnit_eq_katoTheta_zsmul L h4 hLℂ ψ c hc (a + k * (L : ℤ)) ha' xa ya hnsa ha'P
        hΔ hψc,
      eval_y1SiegelUnit_eq_katoTheta_zsmul L h4 hLℂ ψ c hc a ha xa ya hnsa haP hΔ hψc]
  have hLA : IsUnit (L : Localization.Away (L : ℤ)) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ)
  have hAway : y1SiegelUnit (Localization.Away (L : ℤ)) L h4 hLA c hc (a + k * (L : ℤ)) ha' =
      y1SiegelUnit (Localization.Away (L : ℤ)) L h4 hLA c hc a ha := by
    ext
    apply y1CoordRingMap_away_to_complex_injective L h4
    have h1 := congrArg Units.val (y1SiegelUnit_map (awayIntToComplex L) L h4 hLA c hc
      (a + k * (L : ℤ)) ha')
    have h2 := congrArg Units.val (y1SiegelUnit_map (awayIntToComplex L) L h4 hLA c hc a ha)
    exact h1.trans ((congrArg Units.val hℂ).trans h2.symm)
  let φR : Localization.Away (L : ℤ) →+* R :=
    IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom R) (by simpa using hLR)
  have hpush := congrArg
    (Units.map (y1CoordRingMap φR L h4 : Y1CoordRing (Localization.Away (L : ℤ)) L →*
      Y1CoordRing R L)) hAway
  rwa [y1SiegelUnit_map, y1SiegelUnit_map] at hpush

private theorem projModelOver_eqToHom {R : Type u} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) :
    eqToHom (congrArg WeierstrassCurve.projModel h) ≫ W₂.projModelOver = W₁.projModelOver := by
  subst h; simp

private theorem projModelZero_eqToHom {R : Type u} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) :
    W₁.projModelZero ≫ eqToHom (congrArg WeierstrassCurve.projModel h) = W₂.projModelZero := by
  subst h; simp

private theorem projModelAffinePoint_eqToHom {R : Type u} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) {x y : R} (heq : W₁.toAffine.Equation x y) :
    W₁.projModelAffinePoint heq ≫ eqToHom (congrArg WeierstrassCurve.projModel h) =
      W₂.projModelAffinePoint (h ▸ heq) := by
  subst h; simp

private theorem katoTheta_congr_curve {R : Type*} [CommRing R] {W₁ W₂ : WeierstrassCurve R}
    (h : W₁ = W₂) (c : ℕ) (x y : R)
    (hΔ₁ : IsUnit W₁.Δ) (hΔ₂ : IsUnit W₂.Δ)
    (hψ₁ : IsUnit ((W₁.ψ c).evalEval x y)) (hψ₂ : IsUnit ((W₂.ψ c).evalEval x y)) :
    katoTheta W₁ c x y hΔ₁ hψ₁ = katoTheta W₂ c x y hΔ₂ hψ₂ := by
  subst h; rfl

open MonObj in
private theorem projModelAffinePoint_pow_left {K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (d : ℕ)
    {xd yd : K} (hns0 : W.toAffine.Nonsingular 0 0) (hnsd : W.toAffine.Nonsingular xd yd)
    (hPd_eq : d • Affine.Point.some (W' := W.toAffine) 0 0 hns0 = Affine.Point.some xd yd hnsd) :
    let pt0 : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap :=
      Over.homMk (W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv)
        (by
          change W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv ≫
              W.toEllipticCurveGeom.structureMap = 𝟙 _
          rw [show W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeom.structureMap =
              W.projModelOver from by
                rw [← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc],
            WeierstrassCurve.projModelAffinePoint_projModelOver])
    (pt0 ^ d).left = W.projModelAffinePoint hnsd.1 ≫ W.toEllipticCurveGeomIso.inv := by
  intro pt0
  rw [← zpow_natCast, ← EllipticCurveGeom.comp_mulBy, Over.comp_left]
  change (W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv) ≫
      (W.toEllipticCurveGeom.mulBy (d : ℤ)).left = _
  have hmul_iso : W.toEllipticCurveGeomIso.inv ≫ (W.toEllipticCurveGeom.mulBy (d : ℤ)).left =
      W.projModelMulBy (d : ℤ) ≫ W.toEllipticCurveGeomIso.inv := by
    rw [WeierstrassCurve.projModelMulBy_eq W (d : ℤ), Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, hmul_iso, ← Category.assoc]
  have hmul_pt := WeierstrassCurve.projModelPoint_projModelMulBy_of_zsmul_some W (RingHom.id K)
    (h := hns0) (n := (d : ℤ)) (h' := hnsd)
    ((natCast_zsmul (Affine.Point.some (W' := W.toAffine) 0 0 hns0) d).trans hPd_eq)
  have hmul_pt' : W.projModelAffinePoint hns0.1 ≫ W.projModelMulBy (d : ℤ) =
      W.projModelAffinePoint hnsd.1 := by
    simpa [WeierstrassCurve.projModelAffinePoint_def] using hmul_pt
  rw [hmul_pt']

open MonObj in
/-- Abstract scheme-level variable-change pullback lemma over a field `K`: avoids unfolding
`tateNormalForm` inside the categorical pullback and `projModelMulBy` calculation. -/
private theorem base_comp_eq_of_variableChange_powHom {K : Type} [Field K] [DecidableEq K]
    {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M)
    (d : ℕ) (f : EllObj.yOne (Spec (.of K)) N ⟶ EllObj.yOne (Spec (.of K)) M)
    (hf : EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllObj.yOnePoint (B := Spec (.of K)) (N := M)) =
      (EllObj.yOnePoint (B := Spec (.of K)) (N := N)) ^ d)
    (W W₁ : WeierstrassCurve K) [W.IsElliptic] [W₁.IsElliptic]
    (C₁ : VariableChange K) (hC₁_curve : C₁ • W = W₁)
    (hns0 : W.toAffine.Nonsingular 0 0) (hns1 : W₁.toAffine.Nonsingular 0 0)
    {xd yd : K} (hnsd : W.toAffine.Nonsingular xd yd)
    (hPd_eq : d • Affine.Point.some (W' := W.toAffine) 0 0 hns0 = Affine.Point.some xd yd hnsd)
    (hC₁_r : C₁.r = xd) (hC₁_t : C₁.t = yd)
    (k₀ : ({ base := Spec (.of K), structureMap := 𝟙 _, curve := W.toEllipticCurveGeom } :
        EllObj (Spec (.of K))) ⟶ EllObj.yOne (Spec (.of K)) N)
    (k₁ : ({ base := Spec (.of K), structureMap := 𝟙 _, curve := W₁.toEllipticCurveGeom } :
        EllObj (Spec (.of K))) ⟶ EllObj.yOne (Spec (.of K)) M)
    (hk₀_pb : EllipticCurveGeom.pointsPullback k₀.isPullback k₀.zero_total
        (EllObj.yOnePoint (B := Spec (.of K)) (N := N)) =
      Over.homMk (W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv)
        (by
          change W.projModelAffinePoint hns0.1 ≫ W.toEllipticCurveGeomIso.inv ≫
              W.toEllipticCurveGeom.structureMap = 𝟙 _
          rw [show W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeom.structureMap =
              W.projModelOver from by
                rw [← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc],
            WeierstrassCurve.projModelAffinePoint_projModelOver]))
    (hk₁_pb : EllipticCurveGeom.pointsPullback k₁.isPullback k₁.zero_total
        (EllObj.yOnePoint (B := Spec (.of K)) (N := M)) =
      Over.homMk (W₁.projModelAffinePoint hns1.1 ≫ W₁.toEllipticCurveGeomIso.inv)
        (by
          change W₁.projModelAffinePoint hns1.1 ≫ W₁.toEllipticCurveGeomIso.inv ≫
              W₁.toEllipticCurveGeom.structureMap = 𝟙 _
          rw [show W₁.toEllipticCurveGeomIso.inv ≫ W₁.toEllipticCurveGeom.structureMap =
              W₁.projModelOver from by
                rw [← W₁.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc],
            WeierstrassCurve.projModelAffinePoint_projModelOver])) :
    k₀.base ≫ f.base = k₁.base := by
  let isoProj : W₁.projModel ≅ W.projModel :=
    eqToIso (congrArg WeierstrassCurve.projModel hC₁_curve.symm) ≪≫
      W.projModelVariableChangeIso C₁
  let isoGeom : W₁.toEllipticCurveGeom.carrier ≅ W.toEllipticCurveGeom.carrier :=
    W₁.toEllipticCurveGeomIso ≪≫ isoProj ≪≫ W.toEllipticCurveGeomIso.symm
  let X₀ : EllObj (Spec (.of K)) :=
    { base := Spec (.of K), structureMap := 𝟙 _, curve := W.toEllipticCurveGeom }
  let X₁ : EllObj (Spec (.of K)) :=
    { base := Spec (.of K), structureMap := 𝟙 _, curve := W₁.toEllipticCurveGeom }
  have hiso_str : isoGeom.hom ≫ W.toEllipticCurveGeom.structureMap =
      W₁.toEllipticCurveGeom.structureMap := by
    dsimp only [isoGeom, isoProj]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    have h1 : W.toEllipticCurveGeomIso.inv ≫ W.toEllipticCurveGeom.structureMap =
        W.projModelOver := by
      rw [← W.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    rw [h1, WeierstrassCurve.projModelVariableChangeIso_hom_projModelOver,
      projModelOver_eqToHom hC₁_curve.symm,
      WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver]
  have hiso_zero : W₁.toEllipticCurveGeom.zero ≫ isoGeom.hom = W.toEllipticCurveGeom.zero := by
    dsimp only [isoGeom, isoProj]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    rw [← Category.assoc, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, ← Category.assoc,
      projModelZero_eqToHom hC₁_curve.symm, ← Category.assoc,
      WeierstrassCurve.projModelZero_projModelVariableChangeIso_hom,
      ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let eEll : X₁ ⟶ X₀ :=
    { base := 𝟙 _
      base_structureMap := Category.id_comp _
      total := isoGeom.hom
      isPullback := IsPullback.of_horiz_isIso ⟨by rw [hiso_str, Category.comp_id]⟩
      zero_total := by rw [Category.id_comp]; exact hiso_zero }
  have heEll_eq : eEll ≫ (k₀ ≫ f) = k₁ := by
    refine hom_yOne_Unique h4M ?_
    rw [hk₁_pb]
    have hcomp_outer := EllipticCurveGeom.pointsPullback_comp (k₀ ≫ f).isPullback
      (k₀ ≫ f).zero_total eEll.isPullback eEll.zero_total
      (EllObj.yOnePoint (B := Spec (.of K)) (N := M))
    have hcomp_inner := EllipticCurveGeom.pointsPullback_comp f.isPullback f.zero_total
      k₀.isPullback k₀.zero_total
      (EllObj.yOnePoint (B := Spec (.of K)) (N := M))
    rw [hf, map_pow, hk₀_pb] at hcomp_inner
    rw [hcomp_inner] at hcomp_outer
    rw [hcomp_outer]
    symm
    rw [EllipticCurveGeom.eq_pointsPullback_iff]
    simp only [Over.homMk_left, eEll]
    rw [projModelAffinePoint_pow_left W d hns0 hnsd hPd_eq]
    dsimp only [isoGeom, isoProj]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [projModelAffinePoint_eqToHom hC₁_curve.symm,
      WeierstrassCurve.projModelAffinePoint_projModelVariableChangeIso_hom,
      WeierstrassCurve.projModelAffinePoint_inj]
    simp [hC₁_r, hC₁_t]
  have h := congrArg EllObj.Hom.base heEll_eq
  simpa only [EllObj.comp_base, eEll, Category.id_comp] using h

open MonObj in
/-- Unified field-point classification lemma for any `EllObj` morphism
`f : yOne (Spec K) N ⟶ yOne (Spec K) M` pulling `yOnePoint M` back to `yOnePoint N ^ d`
(applied to both degeneracy morphisms `d = N / M` and diamond automorphisms `d = u.val.val`). -/
private theorem eval_yOnePowHom_eq_tateCoeffs {K : Type} [Field K] [DecidableEq K]
    {M N : ℕ} [NeZero M] [NeZero N] (h4M : 4 ≤ M) (h4N : 4 ≤ N) (hNK : IsUnit (N : K))
    (d : ℕ) (f : EllObj.yOne (Spec (.of K)) N ⟶ EllObj.yOne (Spec (.of K)) M)
    (hf : EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllObj.yOnePoint (B := Spec (.of K)) (N := M)) =
      (EllObj.yOnePoint (B := Spec (.of K)) (N := N)) ^ d)
    (hord_d : ∀ {G : Type} [AddCommGroup G] {P : G}, addOrderOf P = N → addOrderOf (d • P) = M)
    (ψ : Y1CoordRing K N →ₐ[K] K) :
    let W := WeierstrassCurve.tateNormalForm (ψ (y1CoordA K N h4N)) (ψ (y1CoordB K N h4N))
    let hb : ψ (y1CoordB K N h4N) ≠ 0 := ((isUnit_y1CoordB K N h4N).map ψ).ne_zero
    let hns0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb
    let P : W.toAffine.Point := Affine.Point.some 0 0 hns0
    (ψ ((f.base.appTop).hom (y1CoordA K M h4M)), ψ ((f.base.appTop).hom (y1CoordB K M h4M))) =
      (⟨W, d • P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs := by
  intro W hb hns0 P
  have hex := eval_y1Coord_mem_tateNormalFormExactOrder K N h4N hNK ψ
  have hord : addOrderOf P = N := addOrderOf_tateNormalForm_zero hb hex
  have hEll : W.IsElliptic := by
    rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff] at hex
    have h1 := ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hex.2).1
    rwa [PointedWeierstrassCurve.tateNormalForm_curve] at h1
  have hordP : addOrderOf (d • P) = M := hord_d hord
  have hX_d : (⟨W, d • P⟩ : PointedWeierstrassCurve K) ∈ PointedWeierstrassCurve.exactOrder K M :=
    (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨hEll, hordP⟩
  have h2d : 2 • (d • P) ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by omega)
  have h3d : 3 • (d • P) ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by omega)
  obtain ⟨hb', C₁, hC₁⟩ :=
    PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨W, d • P⟩ h2d h3d
  set a' := (⟨W, d • P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs.1
  set b' := (⟨W, d • P⟩ : PointedWeierstrassCurve K).tateNormalFormCoeffs.2
  set W₁ := WeierstrassCurve.tateNormalForm a' b'
  have hns1 : W₁.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero a' hb'
  have hC₁_def : C₁ • (⟨W, d • P⟩ : PointedWeierstrassCurve K) = ⟨W₁, .some 0 0 hns1⟩ := by
    rwa [PointedWeierstrassCurve.tateNormalForm_def] at hC₁
  have hC₁_curve : C₁ • W = W₁ := congrArg PointedWeierstrassCurve.curve hC₁_def
  have _ : W₁.IsElliptic := hC₁_curve ▸ inferInstance
  have hmem₁ := PointedWeierstrassCurve.tateNormalFormCoeffs_mem_tateNormalFormExactOrder h4M hX_d
  have hord₁ : addOrderOf (PointedWeierstrassCurve.tateNormalForm a' hb').point = M := by
    obtain ⟨_, hm⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp hmem₁
    exact ((PointedWeierstrassCurve.mem_exactOrder_iff _).mp hm).2
  have hord₀ : addOrderOf (PointedWeierstrassCurve.tateNormalForm (ψ (y1CoordA K N h4N)) hb).point =
      N := by
    rwa [PointedWeierstrassCurve.tateNormalForm_def]
  obtain ⟨k₀, hk₀_pb, hk₀A, hk₀B⟩ :=
    exists_hom_yOne_and_eval_of_tateNormalFormExactOrder K N h4N hb hord₀
  obtain ⟨k₁, hk₁_pb, hk₁A, hk₁B⟩ :=
    exists_hom_yOne_and_eval_of_tateNormalFormExactOrder K M h4M hb' hord₁
  have hψ_eq : ((Scheme.ΓSpecIso (.of K)).hom.hom).comp (k₀.base.appTop).hom = ψ.toRingHom := by
    let ψ' : Y1CoordRing K N →ₐ[K] K :=
      { toRingHom := ((Scheme.ΓSpecIso (.of K)).hom.hom).comp (k₀.base.appTop).hom
        commutes' c := by
          have hw : k₀.base ≫ (EllObj.yOne (Spec (.of K)) N).structureMap = 𝟙 (Spec (.of K)) :=
            k₀.base_structureMap
          have hid := congrArg (fun g : CommRingCat.of K ⟶ _ ↦ g.hom c)
            (Scheme.ΓSpecIso (.of K)).inv_hom_id
          change ((Scheme.ΓSpecIso (.of K)).hom.hom)
            ((k₀.base.appTop).hom (((EllObj.yOne (Spec (.of K)) N).structureMap.appTop).hom
              ((Scheme.ΓSpecIso (.of K)).inv.hom c))) = c
          rw [← CommRingCat.comp_apply _ k₀.base.appTop, ← Scheme.Hom.comp_appTop, hw,
            Scheme.Hom.id_appTop, CommRingCat.id_apply]
          exact hid }
    exact congrArg AlgHom.toRingHom
      (y1CoordRing_algHom_ext N h4N hNK (f := ψ') (g := ψ) hk₀A hk₀B)
  have hPd_ne : d • P ≠ 0 := by intro h0; rw [h0, addOrderOf_zero] at hordP; omega
  obtain ⟨xd, yd, hnsd, hPd_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hPd_ne
  have hC₁_rt : C₁.r = xd ∧ C₁.t = yd := by
    have h1 : C₁ • (⟨W, .some xd yd hnsd⟩ : PointedWeierstrassCurve K) =
        ⟨W₁, .some 0 0 hns1⟩ := by
      rwa [← hPd_eq]
    have h2 := (PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff C₁ hnsd hns1).mp h1
    exact ⟨by simpa using h2.2.1, by simpa using h2.2.2⟩
  have hbase_eq : k₀.base ≫ f.base = k₁.base :=
    base_comp_eq_of_variableChange_powHom h4M d f hf W W₁ C₁ hC₁_curve hns0 hns1 hnsd hPd_eq
      hC₁_rt.1 hC₁_rt.2 k₀ k₁ hk₀_pb hk₁_pb
  have hcomp_eval : ∀ x : Y1CoordRing K M,
      ψ ((f.base.appTop).hom x) =
        ((Scheme.ΓSpecIso (.of K)).hom.hom).comp (k₁.base.appTop).hom x := fun x ↦ by
    change ψ.toRingHom ((f.base.appTop).hom x) = _
    rw [← hψ_eq]
    change ((Scheme.ΓSpecIso (.of K)).hom.hom) ((k₀.base.appTop).hom ((f.base.appTop).hom x)) = _
    rw [← CommRingCat.comp_apply _ k₀.base.appTop, ← Scheme.Hom.comp_appTop, hbase_eq]
    rfl
  exact Prod.ext ((hcomp_eval (y1CoordA K M h4M)).trans hk₁A)
    ((hcomp_eval (y1CoordB K M h4M)).trans hk₁B)

open MonObj in
/-- Unified Siegel-unit pullback over `ℂ` along any `EllObj` morphism `f : yOne ℂ N ⟶ yOne ℂ M`
pulling `yOnePoint M` back to `yOnePoint N ^ d`. -/
private theorem y1SiegelUnit_powHom_complex {M N : ℕ} [NeZero M] [NeZero N]
    (h4M : 4 ≤ M) (h4N : 4 ≤ N) (d : ℕ)
    (f : EllObj.yOne (Spec (.of ℂ)) N ⟶ EllObj.yOne (Spec (.of ℂ)) M)
    (hf : EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllObj.yOnePoint (B := Spec (.of ℂ)) (N := M)) =
      (EllObj.yOnePoint (B := Spec (.of ℂ)) (N := N)) ^ d)
    (hord_d : ∀ {G : Type} [AddCommGroup G] {P : G}, addOrderOf P = N → addOrderOf (d • P) = M)
    (c : ℕ) (hcM : Nat.Coprime c (6 * M)) (hcN : Nat.Coprime c (6 * N))
    (a : ℤ) (ha : ¬((M : ℤ) ∣ a)) (haN : ¬((N : ℤ) ∣ (d : ℤ) * a)) :
    have hMℂ : IsUnit (M : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne M))
    have hNℂ : IsUnit (N : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
    Units.map ((f.base.appTop).hom : Y1CoordRing ℂ M →* Y1CoordRing ℂ N)
        (y1SiegelUnit ℂ M h4M hMℂ c hcM a ha) =
      y1SiegelUnit ℂ N h4N hNℂ c hcN ((d : ℤ) * a) haN := by
  classical
  intro hMℂ hNℂ
  ext
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_y1ComplexPoint_eq_zero h4N
  intro z
  rw [map_sub, sub_eq_zero]
  let ψ := y1ComplexPoint N h4N z
  let fAlg : Y1CoordRing ℂ M →ₐ[ℂ] Y1CoordRing ℂ N :=
    { toRingHom := (f.base.appTop).hom
      commutes' r := by
        change (f.base.appTop)
            ((EllObj.yOne (Spec (.of ℂ)) M).structureMap.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv r)) =
          (EllObj.yOne (Spec (.of ℂ)) N).structureMap.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv r)
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, f.base_structureMap] }
  let ψM : Y1CoordRing ℂ M →ₐ[ℂ] ℂ := ψ.comp fAlg
  let W := WeierstrassCurve.tateNormalForm (ψ (y1CoordA ℂ N h4N)) (ψ (y1CoordB ℂ N h4N))
  let hb : ψ (y1CoordB ℂ N h4N) ≠ 0 := ((isUnit_y1CoordB ℂ N h4N).map ψ).ne_zero
  let hns0 : W.toAffine.Nonsingular 0 0 := WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb
  let P : W.toAffine.Point := Affine.Point.some 0 0 hns0
  have hcoeff := eval_yOnePowHom_eq_tateCoeffs h4M h4N hNℂ d f hf hord_d ψ
  have hex := eval_y1Coord_mem_tateNormalFormExactOrder ℂ N h4N hNℂ ψ
  have hord : addOrderOf P = N := addOrderOf_tateNormalForm_zero hb hex
  have hordP : addOrderOf (d • P) = M := hord_d hord
  have h2d : 2 • (d • P) ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by omega)
  have h3d : 3 • (d • P) ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by omega)
  obtain ⟨hb', C, hC⟩ :=
    PointedWeierstrassCurve.exists_smul_eq_tateNormalForm ⟨W, d • P⟩ h2d h3d
  let WM := WeierstrassCurve.tateNormalForm (ψM (y1CoordA ℂ M h4M)) (ψM (y1CoordB ℂ M h4M))
  have hA_eq : (⟨W, d • P⟩ : PointedWeierstrassCurve ℂ).tateNormalFormCoeffs.1 =
      ψM (y1CoordA ℂ M h4M) := (congrArg Prod.fst hcoeff).symm
  have hB_eq : (⟨W, d • P⟩ : PointedWeierstrassCurve ℂ).tateNormalFormCoeffs.2 =
      ψM (y1CoordB ℂ M h4M) := (congrArg Prod.snd hcoeff).symm
  have hC_def : C • (⟨W, d • P⟩ : PointedWeierstrassCurve ℂ) =
      ⟨WM, .some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _
        ((isUnit_y1CoordB ℂ M h4M).map ψM).ne_zero)⟩ := by
    have h1 : C • (⟨W, d • P⟩ : PointedWeierstrassCurve ℂ) =
        PointedWeierstrassCurve.tateNormalForm
          (⟨W, d • P⟩ : PointedWeierstrassCurve ℂ).tateNormalFormCoeffs.1 hb' := hC
    have h2 : PointedWeierstrassCurve.tateNormalForm
          (⟨W, d • P⟩ : PointedWeierstrassCurve ℂ).tateNormalFormCoeffs.1 hb' =
        PointedWeierstrassCurve.tateNormalForm (ψM (y1CoordA ℂ M h4M))
          ((isUnit_y1CoordB ℂ M h4M).map ψM).ne_zero := by
      have htnf_eq : ∀ {a₁ a₂ b₁ b₂ : ℂ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0), a₁ = a₂ → b₁ = b₂ →
          PointedWeierstrassCurve.tateNormalForm a₁ hb₁ =
            PointedWeierstrassCurve.tateNormalForm a₂ hb₂ := by
        intro a₁ a₂ b₁ b₂ hb₁ hb₂ ha hb; subst ha; subst hb; rfl
      exact htnf_eq hb' ((isUnit_y1CoordB ℂ M h4M).map ψM).ne_zero hA_eq hB_eq
    exact h1.trans (h2.trans (PointedWeierstrassCurve.tateNormalForm_def _ _))
  have hC_curve : C • W = WM := congrArg PointedWeierstrassCurve.curve hC_def
  obtain ⟨xaM, yaM, hnsaM, haPM⟩ := exists_some_zsmul_tateNormalForm M h4M hMℂ ψM a ha
  have hΔW : IsUnit W.Δ := by
    have h1 := (isUnit_tateNormalForm_y1Coord_Δ ℂ N h4N).map ψ.toRingHom
    rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at h1
  have hΔWM : IsUnit WM.Δ := by
    have h1 := (isUnit_tateNormalForm_y1Coord_Δ ℂ M h4M).map ψM.toRingHom
    rwa [← WeierstrassCurve.map_Δ, WeierstrassCurve.map_tateNormalForm] at h1
  have hsmul_a : C • (⟨W, ((d : ℤ) * a) • P⟩ : PointedWeierstrassCurve ℂ) =
      ⟨WM, Affine.Point.some xaM yaM hnsaM⟩ := by
    have hpt0 : cast (congrArg (fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point) hC_curve)
        ((Affine.Point.equivVariableChange W C).symm (d • P)) =
        Affine.Point.some 0 0 (WeierstrassCurve.nonsingular_tateNormalForm_zero _
          ((isUnit_y1CoordB ℂ M h4M).map ψM).ne_zero) := by
      have hcast_eq : ∀ {X Y : PointedWeierstrassCurve ℂ} (h : X = Y),
          cast (congrArg (fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point)
            (congrArg PointedWeierstrassCurve.curve h)) X.point = Y.point := by
        intro X Y h; subst h; rfl
      simpa [PointedWeierstrassCurve.smul_point] using hcast_eq hC_def
    apply PointedWeierstrassCurve.ext_cast hC_curve
    rw [PointedWeierstrassCurve.smul_point, ← Affine.Point.coe_addEquivVariableChange_symm,
      mul_comm (d : ℤ) a, mul_zsmul, natCast_zsmul, map_zsmul,
      Affine.Point.coe_addEquivVariableChange_symm]
    have hcast_zsmul : ∀ {E₁ E₂ : WeierstrassCurve ℂ} (heq : E₁ = E₂) (k : ℤ)
        (Q : E₁.toAffine.Point),
        cast (congrArg (fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point) heq) (k • Q) =
          k • cast (congrArg (fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point) heq) Q := by
      intro E₁ E₂ heq k Q; subst heq; rfl
    rw [hcast_zsmul hC_curve, hpt0]
    exact haPM
  set xN : ℂ := C.u ^ 2 * xaM + C.r
  set yN : ℂ := C.u ^ 3 * yaM + C.u ^ 2 * C.s * xaM + C.t
  have hnsN : W.toAffine.Nonsingular xN yN := by
    have hnsC : (C • W).toAffine.Nonsingular xaM yaM := hC_curve ▸ hnsaM
    exact (WeierstrassCurve.Affine.variableChange_nonsingular W C xaM yaM).mpr hnsC
  have hP_N : ((d : ℤ) * a) • P = Affine.Point.some xN yN hnsN := by
    have h1 : C • (⟨W, Affine.Point.some xN yN hnsN⟩ : PointedWeierstrassCurve ℂ) =
        ⟨WM, Affine.Point.some xaM yaM hnsaM⟩ := by
      rw [PointedWeierstrassCurve.smul_mk_some_eq_mk_some_iff]
      exact ⟨hC_curve, rfl, rfl⟩
    have h3 : (⟨W, ((d : ℤ) * a) • P⟩ : PointedWeierstrassCurve ℂ) =
        ⟨W, Affine.Point.some xN yN hnsN⟩ := smul_left_cancel C (hsmul_a.trans h1.symm)
    have hpt_inj : ∀ {E : WeierstrassCurve ℂ} {Q₁ Q₂ : E.toAffine.Point},
        (⟨E, Q₁⟩ : PointedWeierstrassCurve ℂ) = ⟨E, Q₂⟩ → Q₁ = Q₂ := by
      intro E Q₁ Q₂ h; injection h
    exact hpt_inj h3
  have hψM_u : IsUnit ((WM.ψ c).evalEval xaM yaM) := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hc0 := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
      (zsmul_eq_zero_of_evalEval_ψ_eq_zero WM hnsaM c h0)
    rw [← haPM, ← mul_zsmul] at hc0
    have hexM := eval_y1Coord_mem_tateNormalFormExactOrder ℂ M h4M hMℂ ψM
    have hordM : addOrderOf (Affine.Point.some (W' := WM.toAffine) 0 0
        (WeierstrassCurve.nonsingular_tateNormalForm_zero _
          ((isUnit_y1CoordB ℂ M h4M).map ψM).ne_zero)) = M :=
      addOrderOf_tateNormalForm_zero ((isUnit_y1CoordB ℂ M h4M).map ψM).ne_zero hexM
    exact not_dvd_mul_of_coprime hcM ha (hordM ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hc0)
  have hψN_u : IsUnit ((W.ψ c).evalEval xN yN) := by
    have hvc := evalEval_variableChange_ψ W C xaM yaM c
    rw [hC_curve] at hvc
    exact isUnit_of_mul_isUnit_right (x := (↑C.u⁻¹ : ℂ) ^ ((c : ℤ).natAbs ^ 2 - 1))
      (hvc ▸ hψM_u)
  change ψM (y1SiegelUnit ℂ M h4M hMℂ c hcM a ha : Y1CoordRing ℂ M) =
    ψ (y1SiegelUnit ℂ N h4N hNℂ c hcN ((d : ℤ) * a) haN : Y1CoordRing ℂ N)
  rw [eval_y1SiegelUnit_eq_katoTheta_zsmul M h4M hMℂ ψM c hcM a ha xaM yaM hnsaM haPM hΔWM hψM_u,
    eval_y1SiegelUnit_eq_katoTheta_zsmul N h4N hNℂ ψ c hcN ((d : ℤ) * a) haN xN yN hnsN hP_N
      hΔW hψN_u]
  have hθ_eq : katoTheta WM c xaM yaM hΔWM hψM_u = katoTheta W c xN yN hΔW hψN_u := by
    have hΔC : IsUnit (C • W).Δ := hC_curve ▸ hΔWM
    have hψC : IsUnit (((C • W).ψ c).evalEval xaM yaM) := hC_curve ▸ hψM_u
    rw [katoTheta_congr_curve hC_curve.symm c xaM yaM hΔWM hΔC hψM_u hψC]
    exact katoTheta_variableChange W C (hcN.coprime_dvd_right (dvd_mul_right 6 N))
      xaM yaM hΔW hΔC hψN_u hψC
  exact congrArg Units.val hθ_eq

/-- **Exact Algebraic Degeneracy Pullback of Universal Siegel Units**: for every commutative ring
`R`, every `4 ≤ M`, every `M ∣ N` with `IsUnit (N : R)`, every `c` coprime to `6 N`, and every
`a : ℤ` with `M ∤ a`,
`π^*({}_c g_{M, a}) = {}_c g_{N, (N / M) a}` in `(Y1CoordRing R N)ˣ`. -/
theorem y1SiegelUnit_degeneracy_pullback (R : Type) [CommRing R] {M N : ℕ} [NeZero M] [NeZero N]
    (h4M : 4 ≤ M) (hMN : M ∣ N) (hNR : IsUnit (N : R))
    (c : ℕ) (hcN : Nat.Coprime c (6 * N)) (a : ℤ) (ha : ¬((M : ℤ) ∣ a)) :
    let h4N : 4 ≤ N := le_trans h4M (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
    have hMR : IsUnit (M : R) := isUnit_of_mul_isUnit_left (y := ((N / M : ℕ) : R)) (by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hMN]; exact hNR)
    have hcM : Nat.Coprime c (6 * M) := hcN.coprime_dvd_right (mul_dvd_mul_left 6 hMN)
    have haN : ¬((N : ℤ) ∣ ((N / M : ℕ) : ℤ) * a) := by
      intro ⟨q, hq⟩
      have hM_mul : ((N / M : ℕ) : ℤ) * (M : ℤ) = (N : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hMN
      have hpos : ((N / M : ℕ) : ℤ) ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
          (Nat.pos_of_ne_zero (NeZero.ne M))
        omega
      refine ha ⟨q, mul_left_cancel₀ hpos ?_⟩
      calc ((N / M : ℕ) : ℤ) * a = (N : ℤ) * q := hq
        _ = ((N / M : ℕ) : ℤ) * ((M : ℤ) * q) := by rw [← hM_mul]; ring
    Units.map ((y1CoordRingDegeneracyHom R h4M hMN).toRingHom :
        Y1CoordRing R M →* Y1CoordRing R N)
        (y1SiegelUnit R M h4M hMR c hcM a ha) =
      y1SiegelUnit R N h4N hNR c hcN (((N / M : ℕ) : ℤ) * a) haN := by
  intro h4N hMR hcM haN
  have hℂ := y1SiegelUnit_powHom_complex h4M h4N (N / M)
    (EllObj.yOneDegeneracy (Spec (.of ℂ)) h4M hMN)
    (EllObj.pointsPullback_yOneDegeneracy _ h4M hMN)
    (fun {G} _ {P} hord ↦ by
      have hdiv_ne : N / M ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hMN)
          (Nat.pos_of_ne_zero (NeZero.ne M))).ne'
      rw [addOrderOf_nsmul' P hdiv_ne, hord,
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd hMN), Nat.div_div_self hMN (NeZero.ne N)])
    c hcM hcN a ha haN
  let A := Localization.Away (N : ℤ)
  have hNA : IsUnit (N : A) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := A) (N : ℤ)
  have hMA : IsUnit (M : A) := isUnit_of_mul_isUnit_left (y := ((N / M : ℕ) : A)) (by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hMN]; exact hNA)
  have hAway : Units.map ((y1CoordRingDegeneracyHom A h4M hMN).toRingHom :
      Y1CoordRing A M →* Y1CoordRing A N)
      (y1SiegelUnit A M h4M hMA c hcM a ha) =
      y1SiegelUnit A N h4N hNA c hcN (((N / M : ℕ) : ℤ) * a) haN := by
    ext
    apply y1CoordRingMap_away_to_complex_injective N h4N
    change y1CoordRingMap (awayIntToComplex N) N h4N
        (y1CoordRingDegeneracyHom A h4M hMN _) =
      y1CoordRingMap (awayIntToComplex N) N h4N _
    rw [y1CoordRingMap_y1CoordRingDegeneracyHom]
    have h1 := congrArg Units.val (y1SiegelUnit_map (awayIntToComplex N) M h4M hMA c hcM a ha)
    have h2 := congrArg Units.val (y1SiegelUnit_map (awayIntToComplex N) N h4N hNA c hcN
      (((N / M : ℕ) : ℤ) * a) haN)
    simp only [Units.coe_map] at h1 h2
    change y1CoordRingDegeneracyHom ℂ h4M hMN
        ((y1CoordRingMap (awayIntToComplex N) M h4M : Y1CoordRing A M →* Y1CoordRing ℂ M) _) =
      (y1CoordRingMap (awayIntToComplex N) N h4N : Y1CoordRing A N →* Y1CoordRing ℂ N) _
    rw [h1, h2]
    exact congrArg Units.val hℂ
  let φR : A →+* R := IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom R) (by simpa using hNR)
  ext
  have hpush := congrArg
    (fun v : (Y1CoordRing A N)ˣ ↦ y1CoordRingMap φR N h4N (v : Y1CoordRing A N)) hAway
  change y1CoordRingMap φR N h4N (y1CoordRingDegeneracyHom A h4M hMN _) =
    y1CoordRingMap φR N h4N _ at hpush
  rw [y1CoordRingMap_y1CoordRingDegeneracyHom] at hpush
  have h1 : y1CoordRingMap φR M h4M (y1SiegelUnit A M h4M hMA c hcM a ha : Y1CoordRing A M) =
      (y1SiegelUnit R M h4M hMR c hcM a ha : Y1CoordRing R M) := by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe] using
      congrArg Units.val (y1SiegelUnit_map φR M h4M hMA c hcM a ha)
  have h2 : y1CoordRingMap φR N h4N
        (y1SiegelUnit A N h4N hNA c hcN (((N / M : ℕ) : ℤ) * a) haN : Y1CoordRing A N) =
      (y1SiegelUnit R N h4N hNR c hcN (((N / M : ℕ) : ℤ) * a) haN : Y1CoordRing R N) := by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe] using congrArg Units.val
      (y1SiegelUnit_map φR N h4N hNA c hcN (((N / M : ℕ) : ℤ) * a) haN)
  rw [h1, h2] at hpush
  exact hpush

/-- **Exact Algebraic Diamond Equivariance of Universal Siegel Units**: for every commutative ring
`R` with `IsUnit (L : R)` (`4 ≤ L`), every `u ∈ (ZMod L)ˣ`, every `c` coprime to `6 L`, and every
`a : ℤ` with `L ∤ a`,
`⟨u⟩^*({}_c g_{L, a}) = {}_c g_{L, u · a}` in `(Y1CoordRing R L)ˣ`. -/
theorem y1SiegelUnit_diamond_pullback (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) (u : (ZMod L)ˣ) (c : ℕ) (hc : Nat.Coprime c (6 * L))
    (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    have hau : ¬((L : ℤ) ∣ (u.val.val : ℤ) * a) := by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : IsCoprime (L : ℤ) (u.val.val : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit)).symm
      intro hd
      exact ha (hcop.dvd_of_dvd_mul_left hd)
    Units.map ((y1CoordRingDiamondAut R L h4 u).toRingHom : Y1CoordRing R L →* Y1CoordRing R L)
        (y1SiegelUnit R L h4 hLR c hc a ha) =
      y1SiegelUnit R L h4 hLR c hc ((u.val.val : ℤ) * a) hau := by
  intro hau
  have hℂ := y1SiegelUnit_powHom_complex h4 h4 u.val.val
    ((EllObj.yOneDiamondAction (Spec (.of ℂ)) h4 (.op u)).asIso.hom)
    (by simp [EllObj.pointsPullback_yOneDiamondAction_hom])
    (fun {G} _ {P} hord ↦ by
      have hu_unit : IsUnit ((u.val.val : ℕ) : ZMod L) := by simp
      have hcop : Nat.Coprime L u.val.val :=
        ((ZMod.isUnit_iff_coprime u.val.val L).mp hu_unit).symm
      have hcop' : Nat.Coprime (addOrderOf P) u.val.val := hord.symm ▸ hcop
      exact hcop'.addOrderOf_nsmul.trans hord)
    c hc hc a ha hau
  let A := Localization.Away (L : ℤ)
  have hLA : IsUnit (L : A) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := A) (L : ℤ)
  have hAway : Units.map ((y1CoordRingDiamondAut A L h4 u).toRingHom :
      Y1CoordRing A L →* Y1CoordRing A L)
      (y1SiegelUnit A L h4 hLA c hc a ha) =
      y1SiegelUnit A L h4 hLA c hc ((u.val.val : ℤ) * a) hau := by
    ext
    apply y1CoordRingMap_away_to_complex_injective L h4
    change y1CoordRingMap (awayIntToComplex L) L h4 (y1CoordRingDiamondAut A L h4 u _) =
      y1CoordRingMap (awayIntToComplex L) L h4 _
    rw [y1CoordRingMap_y1CoordRingDiamondAut]
    have h1 := congrArg Units.val (y1SiegelUnit_map (awayIntToComplex L) L h4 hLA c hc a ha)
    have h2 := congrArg Units.val (y1SiegelUnit_map (awayIntToComplex L) L h4 hLA c hc
      ((u.val.val : ℤ) * a) hau)
    simp only [Units.coe_map] at h1 h2
    change y1CoordRingDiamondAut ℂ L h4 u
        ((y1CoordRingMap (awayIntToComplex L) L h4 : Y1CoordRing A L →* Y1CoordRing ℂ L) _) =
      (y1CoordRingMap (awayIntToComplex L) L h4 : Y1CoordRing A L →* Y1CoordRing ℂ L) _
    rw [h1, h2]
    exact congrArg Units.val hℂ
  let φR : A →+* R := IsLocalization.Away.lift (L : ℤ) (g := Int.castRingHom R) (by simpa using hLR)
  ext
  have hpush := congrArg
    (fun v : (Y1CoordRing A L)ˣ ↦ y1CoordRingMap φR L h4 (v : Y1CoordRing A L)) hAway
  change y1CoordRingMap φR L h4 (y1CoordRingDiamondAut A L h4 u _) =
    y1CoordRingMap φR L h4 _ at hpush
  rw [y1CoordRingMap_y1CoordRingDiamondAut] at hpush
  have h1 : y1CoordRingMap φR L h4 (y1SiegelUnit A L h4 hLA c hc a ha : Y1CoordRing A L) =
      (y1SiegelUnit R L h4 hLR c hc a ha : Y1CoordRing R L) := by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe] using
      congrArg Units.val (y1SiegelUnit_map φR L h4 hLA c hc a ha)
  have h2 : y1CoordRingMap φR L h4
        (y1SiegelUnit A L h4 hLA c hc ((u.val.val : ℤ) * a) hau : Y1CoordRing A L) =
      (y1SiegelUnit R L h4 hLR c hc ((u.val.val : ℤ) * a) hau : Y1CoordRing R L) := by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe] using congrArg Units.val
      (y1SiegelUnit_map φR L h4 hLA c hc ((u.val.val : ℤ) * a) hau)
  rw [h1, h2] at hpush
  exact hpush

end TowerEquivariance

/-! ### 3. Complex Uniformization, Cusp-Order Calibration, and Non-Triviality -/

section AnalyticBridgeAndWitness

/-- **Holomorphic Upper-Half-Plane Evaluation and Non-Vanishing of Universal Siegel Units**:
at every `z ∈ ℍ`, evaluating `y1SiegelUnit ℂ L` via `y1ComplexPoint L h4 z` produces a holomorphic,
nowhere-vanishing function on `ℍ`. -/
theorem y1ComplexPoint_y1SiegelUnit (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (c : ℕ) (hc : Nat.Coprime c (6 * L)) (a : ℤ) (ha : ¬((L : ℤ) ∣ a)) :
    have hLℂ : IsUnit (L : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
    (MDiff fun z : UpperHalfPlane ↦
      y1ComplexPoint L h4 z (y1SiegelUnit ℂ L h4 hLℂ c hc a ha : Y1CoordRing ℂ L)) ∧
    (∀ z : UpperHalfPlane,
      y1ComplexPoint L h4 z (y1SiegelUnit ℂ L h4 hLℂ c hc a ha : Y1CoordRing ℂ L) ≠ 0) := by
  intro hLℂ
  refine ⟨mdifferentiable_y1ComplexPoint h4 _, fun z ↦ ?_⟩
  exact ((y1SiegelUnit ℂ L h4 hLℂ c hc a ha).isUnit.map (y1ComplexPoint L h4 z).toRingHom).ne_zero

/-- **Cusp-Order Calibration with `SiegelUnitDistribution`**: the algebraic discriminant exponent
`(c² - 1) / 12` of `y1SiegelUnit` at a width-`L` cusp matches `smoothedCuspOrder L c 0` and
`smoothedCuspOrderInt L c 0 = ((c² - 1) / 12) * L`. -/
theorem y1SiegelUnit_cuspOrder_calibration {L c : ℕ} (h4 : 4 ≤ L) (hc : Nat.Coprime c (6 * L)) :
    smoothedCuspOrder L c 0 = (((c ^ 2 - 1) / 12 : ℕ) * L : ℕ) ∧
      smoothedCuspOrderInt L c 0 = (((c ^ 2 - 1) / 12 : ℕ) : ℤ) * (L : ℤ) := by
  have hc6 : Nat.Coprime c 6 := hc.coprime_dvd_right (dvd_mul_right 6 L)
  have h12 : 12 * ((c ^ 2 - 1) / 12) = c ^ 2 - 1 := twelve_mul_div_twelve_of_coprime_six hc6
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hc6; omega
  have hcsq : 1 ≤ c ^ 2 := by nlinarith
  have hint_div : ((c : ℤ) ^ 2 - 1) / 12 = (((c ^ 2 - 1) / 12 : ℕ) : ℤ) := by
    have hcast : (c : ℤ) ^ 2 - 1 = 12 * (((c ^ 2 - 1) / 12 : ℕ) : ℤ) := by
      have hsub : ((c ^ 2 - 1 : ℕ) : ℤ) = (c : ℤ) ^ 2 - 1 := by
        rw [Int.ofNat_sub hcsq]; push_cast; rfl
      conv_lhs => rw [← hsub, ← h12]
      push_cast
      rfl
    rw [hcast, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hint : smoothedCuspOrderInt L c 0 = (((c ^ 2 - 1) / 12 : ℕ) : ℤ) * (L : ℤ) := by
    change (((c : ℤ) ^ 2 - 1) / 12) * (L : ℤ) +
        (c : ℤ) * (0 % (L : ℤ)) * (((c : ℤ) * (0 % (L : ℤ))) / (L : ℤ)) -
        ((((c : ℤ) * (0 % (L : ℤ))) / (L : ℤ)) *
          ((((c : ℤ) * (0 % (L : ℤ))) / (L : ℤ)) + 1) / 2) * (L : ℤ) -
        (((c : ℤ) * ((c : ℤ) - 1)) / 2) * (0 % (L : ℤ)) = _
    simp only [Int.zero_emod, mul_zero, Int.zero_ediv, zero_add, sub_zero]
    rw [hint_div]
    ring
  refine ⟨?_, hint⟩
  rw [smoothedCuspOrder_eq_intCast 0 (by omega) hc6, hint]
  push_cast
  rfl

/-- **Non-Triviality Witness for `y1SiegelUnit` on `Y₁(4)_ℚ`**: the universal Siegel unit
`${}_5 g_{4, 1} \in (\mathrm{Y1CoordRing}\, \mathbb{Q}\, 4)^\times$` is strictly non-trivial
(`≠ 1`), specializing to `289 ∈ ℚˣ` at the rational point `(1, -1)` (`E_{1, -1}`). -/
theorem y1SiegelUnit_nontrivial_levelFour :
    have h4Q : IsUnit (4 : ℚ) := by norm_num
    have hc : Nat.Coprime 5 (6 * 4) := by norm_num
    have h1 : ¬((4 : ℤ) ∣ (1 : ℤ)) := by omega
    y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1 ≠ 1 := by
  intro h4Q hc h1 heq
  let W := WeierstrassCurve.tateNormalForm (1 : ℚ) (-1)
  have hΔ17 : W.Δ = 17 := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, WeierstrassCurve.tateNormalForm_a₁, WeierstrassCurve.tateNormalForm_a₂,
      WeierstrassCurve.tateNormalForm_a₃, WeierstrassCurve.tateNormalForm_a₄,
      WeierstrassCurve.tateNormalForm_a₆]
    norm_num
  have hΔ : IsUnit W.Δ := by rw [hΔ17, isUnit_iff_ne_zero]; norm_num
  have _ : W.IsElliptic := ⟨hΔ⟩
  have hb : (-1 : ℚ) ≠ 0 := by norm_num
  have hψ2 : W.ψ₂.evalEval 0 0 = -1 := by
    simp [W, WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
  have hΨ3 : W.Ψ₃.eval 0 = -1 := by
    simp [W, WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
  have hpre4 : W.preΨ₄.eval 0 = 0 := by
    simp [W, WeierstrassCurve.preΨ₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hψ4 : (W.ψ 4).evalEval 0 0 = 0 := by
    rw [WeierstrassCurve.ψ_four, Polynomial.evalEval_mul, Polynomial.evalEval_C, hpre4, zero_mul]
  have hord4 : addOrderOf (PointedWeierstrassCurve.tateNormalForm (1 : ℚ) hb).point = 4 := by
    rw [PointedWeierstrassCurve.tateNormalForm_def]
    dsimp only
    have hkill4 : (4 : ℕ) • Affine.Point.some (W' := W.toAffine) 0 0
        (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hb) = 0 := by
      have hz := zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mp
        (zsmul_eq_zero_of_evalEval_ψ_eq_zero W
          (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hb) 4 hψ4)
      rwa [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, natCast_zsmul] at hz
    refine (addOrderOf_eq_iff (by norm_num)).mpr ⟨hkill4, fun m hm4 hm0 hmkill ↦ ?_⟩
    have hψm := evalEval_ψ_eq_zero_of_zsmul_eq_zero W
      (WeierstrassCurve.nonsingular_tateNormalForm_zero 1 hb) (m : ℤ) (by
        rw [zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero, natCast_zsmul]
        exact hmkill)
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp at hψm
    · rw [show ((2 : ℕ) : ℤ) = 2 by rfl, WeierstrassCurve.ψ_two, hψ2] at hψm
      norm_num at hψm
    · rw [show ((3 : ℕ) : ℤ) = 3 by rfl, WeierstrassCurve.ψ_three, Polynomial.evalEval_C,
        hΨ3] at hψm
      norm_num at hψm
  have hmem : ((1 : ℚ), (-1 : ℚ)) ∈ PointedWeierstrassCurve.tateNormalFormExactOrder ℚ 4 := by
    rw [PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff]
    refine ⟨hb, (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr ⟨?_, hord4⟩⟩
    rw [PointedWeierstrassCurve.tateNormalForm_curve]
    exact inferInstance
  obtain ⟨ψ, ⟨hψA, hψB⟩, -⟩ :=
    existsUnique_y1CoordRing_algHom_of_tateNormalFormExactOrder ℚ 4 (by omega) h4Q hmem
  have hev1 : ψ (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1 : Y1CoordRing ℚ 4) = 1 := by
    rw [heq, Units.val_one, map_one]
  have hψW : (y1UniversalCurve ℚ 4 (by omega)).map ψ.toRingHom = W := by
    rw [y1UniversalCurve, WeierstrassCurve.map_tateNormalForm]
    exact congrArg₂ WeierstrassCurve.tateNormalForm hψA hψB
  have hψ5 : (W.ψ 5).evalEval 0 0 = 1 := by
    have h5 : (5 : ℤ) = 2 * 2 + 1 := by norm_num
    have hEq : W.toAffine.Equation 0 0 := WeierstrassCurve.equation_tateNormalForm_zero 1 (-1)
    rw [evalEval_ψ_eq_evalEval_Ψ _ hEq 5, evalEval_Ψ_odd _ 5 (by intro ⟨k, hk⟩; omega),
      h5, WeierstrassCurve.preΨ_odd]
    have hev2 : Even (2 : ℤ) := ⟨1, by norm_num⟩
    simp only [hev2, ↓reduceIte, show (2 + 2 : ℤ) = 4 by norm_num,
      show (2 - 1 : ℤ) = 1 by norm_num, show (2 + 1 : ℤ) = 3 by norm_num,
      WeierstrassCurve.preΨ_four, WeierstrassCurve.preΨ_two, WeierstrassCurve.preΨ_one,
      WeierstrassCurve.preΨ_three, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, one_pow, hpre4, hΨ3]
    norm_num
  have hmul : ψ (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1 : Y1CoordRing ℚ 4) *
      (W.ψ 5).evalEval 0 0 = (-1 : ℚ) ^ ((5 - 1) / 2) * W.Δ ^ ((5 ^ 2 - 1) / 12) := by
    have h1u : (y1SiegelUnit ℚ 4 (by omega) h4Q 5 hc 1 h1 : Y1CoordRing ℚ 4) *
        (((y1UniversalCurve ℚ 4 (by omega)).ψ 5).evalEval 0 0) =
        (-1 : Y1CoordRing ℚ 4) ^ ((5 - 1) / 2) *
          (y1UniversalCurve ℚ 4 (by omega)).Δ ^ ((5 ^ 2 - 1) / 12) := by
      have hψ5u : IsUnit (((y1UniversalCurve ℚ 4 (by omega)).ψ (5 : ℕ)).evalEval 0 0) := by
        simpa only [mul_one, Nat.cast_ofNat] using isUnit_y1UniversalCurve_evalEval_ψ ℚ 4 (by omega)
          h4Q ((5 : ℤ) * 1) (not_dvd_mul_of_coprime hc h1)
      have hθ := coe_katoTheta_mul_evalEval_ψ (y1UniversalCurve ℚ 4 (by omega)) 5 0 0
        (isUnit_y1UniversalCurve_Δ ℚ 4 (by omega)) hψ5u
      rw [← y1SiegelUnit_one_eq_katoTheta ℚ 4 (by omega) h4Q 5 hc h1] at hθ
      exact hθ
    have hmap := congrArg ψ h1u
    rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one] at hmap
    have hmap_Δ : ψ (y1UniversalCurve ℚ 4 (by omega)).Δ = W.Δ := by
      rw [← hψW, WeierstrassCurve.map_Δ]
      rfl
    have hmap_ψ : ψ (((y1UniversalCurve ℚ 4 (by omega)).ψ 5).evalEval 0 0) =
        (W.ψ 5).evalEval 0 0 := by
      have hm := evalEval_ψ_map (y1UniversalCurve ℚ 4 (by omega)) ψ.toRingHom 0 0 5
      rw [hψW, map_zero] at hm
      exact hm.symm
    rwa [hmap_Δ, hmap_ψ] at hmap
  rw [hev1, hψ5, hΔ17] at hmul
  norm_num at hmul

end AnalyticBridgeAndWitness

end PaperLib.NumberTheory.EulerSystems.Kato.BeilinsonKatoZeta

end
