module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CyclotomicTateBase
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.LaurentFieldTateAut
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant

import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Equalizer
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Homomorphism
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Global Formal Tate Curve and `L`-Torsion Sections over `D⟦u⟧[1/u]`

For an integer level `L ≥ 1`, let `D := CycloBase L = (𝓞 ℚ(ζ_L))[1/L]` and
`PowerSeriesLoc D := Localization.Away (PowerSeries.X : D⟦X⟧)`. This module constructs:

1. **Formal Tate curve `tateCurveOverLoc A L`**: the Weierstrass curve over `PowerSeriesLoc A`
   obtained by pulling back `TauCeti.tateCurve` along `q ↦ u^L`. Its discriminant, `c₄`, and `c₆`
   are units in `PowerSeriesLoc A`, and under `locPowerSeriesToLaurentField ι` it specializes to
   `TauCeti.tateCurveAt (u₀ ^ L)`.
2. **Power-series integrality of Tate `L`-torsion coordinates**: for every `(a, b) ∈ (ℤ/Lℤ)² \ {0}`,
   the analytic coordinates `X(ζ^a u^b)` and `Y(ζ^a u^b)` lie in the closed subring `D⟦u⟧` of
   `LaurentField (CycloField L)`, yielding integral coordinates `tateCoordX L a b hab`,
   `tateCoordY L a b hab : D⟦X⟧` solving the Tate Weierstrass equation over `PowerSeriesLoc D`.
3. **Global `L`-torsion homomorphism `tateTorsionHom L`**: lifting the analytic group law from
   `Spec (LaurentField (CycloField L))` to `Spec (PowerSeriesLoc D)` via scheme-theoretic dominance
   (`TauCeti.ext_of_isSchemeTheoreticallyDominant`) yields a group homomorphism
   `(ℤ/Lℤ)² →* E_u(Spec (PowerSeriesLoc D))` whose value at every nonzero `(a, b)` is an affine
   section. Consequently, every exact-order pair has naive exact order `L` over
   `Spec (PowerSeriesLoc D)`, and the homomorphism remains injective after base change to any field
   `Ω` of arbitrary characteristic.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*, in *Elliptic curves, modular forms,
  & Fermat's last theorem*, International Press (1995), 162–184.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Limits MonoidalCategory PowerSeries Topology
open TauCeti TauCeti.AlgebraicGeometry
open scoped LaurentSeries

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### 1. Formal Tate Curve over `A⟦X⟧` and `A⟦X⟧[1/X]` -/

section FormalTateCurve

/-- The localized power-series ring `A⟦X⟧[1/X] = Localization.Away (PowerSeries.X : A⟦X⟧)`. -/
abbrev PowerSeriesLoc (A : Type*) [CommRing A] : Type _ :=
  Localization.Away (PowerSeries.X : A⟦X⟧)

/-- The formal Tate curve pulled back along `q ↦ u ^ L` over `A⟦u⟧`. -/
noncomputable def tateCurveOverPowerSeries (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    WeierstrassCurve A⟦X⟧ :=
  (TauCeti.tateCurve.map (PowerSeries.expand L (NeZero.ne L)).toRingHom).map
    (PowerSeries.map (Int.castRingHom A))

/-- The formal Tate curve pulled back along `q ↦ u ^ L` over `A⟦u⟧[1/u]`. -/
noncomputable def tateCurveOverLoc (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    WeierstrassCurve (PowerSeriesLoc A) :=
  (tateCurveOverPowerSeries A L).map (algebraMap A⟦X⟧ (PowerSeriesLoc A))

theorem tateCurveOverLoc_eq (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    tateCurveOverLoc A L =
      ((TauCeti.tateCurve.map (PowerSeries.expand L (NeZero.ne L)).toRingHom).map
        (PowerSeries.map (Int.castRingHom A))).map (algebraMap A⟦X⟧ (PowerSeriesLoc A)) := (rfl)

@[simp]
theorem tateCurveOverLoc_a₁ (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    (tateCurveOverLoc A L).a₁ = 1 := by
  simp [tateCurveOverLoc, tateCurveOverPowerSeries]

@[simp]
theorem tateCurveOverLoc_a₂ (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    (tateCurveOverLoc A L).a₂ = 0 := by
  simp [tateCurveOverLoc, tateCurveOverPowerSeries]

@[simp]
theorem tateCurveOverLoc_a₃ (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    (tateCurveOverLoc A L).a₃ = 0 := by
  simp [tateCurveOverLoc, tateCurveOverPowerSeries]

/-- The discriminant of `tateCurveOverLoc A L` is a unit in `A⟦X⟧[1/X]`. -/
theorem isUnit_tateCurveOverLoc_Δ (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    IsUnit (tateCurveOverLoc A L).Δ := by
  obtain ⟨u, -, hu, hΔ⟩ := TauCeti.exists_tateCurve_Δ_eq_X_mul
  simp only [tateCurveOverLoc, tateCurveOverPowerSeries, WeierstrassCurve.map_Δ, hΔ, map_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.expand_X, map_pow, PowerSeries.map_X]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := PowerSeriesLoc A)
    (PowerSeries.X : A⟦X⟧)).pow L).mul (((hu.map _).map _).map _)

/-- `tateCurveOverLoc A L` is an elliptic curve over `A⟦X⟧[1/X]`. -/
instance isElliptic_tateCurveOverLoc (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    (tateCurveOverLoc A L).IsElliptic :=
  ⟨isUnit_tateCurveOverLoc_Δ A L⟩

/-- `c₄` of `tateCurveOverLoc A L` is a unit in `A⟦X⟧[1/X]`. -/
theorem isUnit_tateCurveOverLoc_c₄ (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    IsUnit (tateCurveOverLoc A L).c₄ := by
  have hc₄ : IsUnit TauCeti.tateCurve.c₄ :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [TauCeti.constantCoeff_tateCurve_c₄]; simp)
  simp only [tateCurveOverLoc, tateCurveOverPowerSeries, WeierstrassCurve.map_c₄]
  exact ((hc₄.map _).map _).map _

/-- `c₆` of `tateCurveOverLoc A L` is a unit in `A⟦X⟧[1/X]`. -/
theorem isUnit_tateCurveOverLoc_c₆ (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    IsUnit (tateCurveOverLoc A L).c₆ := by
  have hc₆ : IsUnit TauCeti.tateCurve.c₆ := by
    rw [PowerSeries.isUnit_iff_constantCoeff, TauCeti.tateCurve_c₆]
    simp [TauCeti.constantCoeff_divisorSumSeries]
  simp only [tateCurveOverLoc, tateCurveOverPowerSeries, WeierstrassCurve.map_c₆]
  exact ((hc₆.map _).map _).map _

/-- The formal reciprocal `j`-invariant `(tateReciprocalJ(u^L))` times `j` equals `1`. -/
theorem tateCurveOverLoc_mul_reciprocalJ (A : Type*) [CommRing A] (L : ℕ) [NeZero L] :
    algebraMap A⟦X⟧ (PowerSeriesLoc A)
      (PowerSeries.map (Int.castRingHom A)
        (PowerSeries.expand L (NeZero.ne L) TauCeti.tateReciprocalJ)) *
      (tateCurveOverLoc A L).j = 1 := by
  let f : ℤ⟦X⟧ →+* PowerSeriesLoc A :=
    (algebraMap A⟦X⟧ (PowerSeriesLoc A)).comp
      ((PowerSeries.map (Int.castRingHom A)).comp (PowerSeries.expand L (NeZero.ne L)).toRingHom)
  have hrel : f TauCeti.tateReciprocalJ * (tateCurveOverLoc A L).c₄ ^ 3 =
      (tateCurveOverLoc A L).Δ := by
    have h := congrArg f TauCeti.tateReciprocalJ_mul_c₄_pow_three
    rw [map_mul, map_pow] at h
    simpa only [tateCurveOverLoc, tateCurveOverPowerSeries, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_Δ, f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      using h
  have hΔu : (((tateCurveOverLoc A L).Δ'⁻¹ : (PowerSeriesLoc A)ˣ) : PowerSeriesLoc A) *
      ((tateCurveOverLoc A L).Δ' : PowerSeriesLoc A) = 1 :=
    Units.inv_mul _
  rw [WeierstrassCurve.j, mul_left_comm]
  change (((tateCurveOverLoc A L).Δ'⁻¹ : (PowerSeriesLoc A)ˣ) : PowerSeriesLoc A) *
    (f TauCeti.tateReciprocalJ * (tateCurveOverLoc A L).c₄ ^ 3) = 1
  rw [hrel, ← WeierstrassCurve.coe_Δ', hΔu]

/-- The uniformizer `u₀ = X` as a unit of `LaurentField K`. -/
noncomputable def laurentUniformizer (K : Type*) [Field K] : (LaurentField K)ˣ :=
  Units.mk0 ((WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single 1 (1 : K))) fun h0 ↦ by
    have h1 := congrArg (fun s : LaurentField K ↦
      (WithAbs.equiv (laurentAbsVal K) s).coeff 1) h0
    simp at h1

theorem coe_laurentUniformizer (K : Type*) [Field K] :
    (laurentUniformizer K : LaurentField K) =
      (WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single 1 (1 : K)) := (rfl)

theorem norm_laurentUniformizer (K : Type*) [Field K] :
    ‖(laurentUniformizer K : LaurentField K)‖ = (2 : ℝ) ^ (-1 : ℤ) := by
  classical
  have hne : (HahnSeries.single (1 : ℤ) (1 : K) : K⸨X⸩) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun s : K⸨X⸩ ↦ s.coeff 1) h0
    simp at h1
  rw [coe_laurentUniformizer, laurentField_norm_eq, RingEquiv.apply_symm_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    HahnSeries.order_single (one_ne_zero : (1 : K) ≠ 0)]

/-- The Tate parameter `q₀ = u₀ ^ L` as a unit of `LaurentField K`. -/
noncomputable def laurentTateParam (K : Type*) [Field K] (L : ℕ) : (LaurentField K)ˣ :=
  laurentUniformizer K ^ L

theorem laurentTateParam_eq (K : Type*) [Field K] (L : ℕ) :
    laurentTateParam K L = laurentUniformizer K ^ L := (rfl)

theorem coe_laurentTateParam (K : Type*) [Field K] (L : ℕ) :
    (laurentTateParam K L : LaurentField K) =
      (WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single (L : ℤ) (1 : K)) := by
  apply (WithAbs.equiv (laurentAbsVal K)).injective
  rw [RingEquiv.apply_symm_apply, laurentTateParam, Units.val_pow_eq_pow_val, map_pow,
    coe_laurentUniformizer, RingEquiv.apply_symm_apply]
  induction L with
  | zero => simp [HahnSeries.single_zero_one]
  | succ n ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]

theorem norm_laurentTateParam (K : Type*) [Field K] (L : ℕ) :
    ‖(laurentTateParam K L : LaurentField K)‖ = (2 : ℝ) ^ (-(L : ℤ)) := by
  rw [laurentTateParam, Units.val_pow_eq_pow_val, norm_pow, norm_laurentUniformizer,
    ← zpow_natCast, ← zpow_mul]
  congr 1
  omega

theorem norm_laurentTateParam_lt_one (K : Type*) [Field K] (L : ℕ) [NeZero L] :
    ‖(laurentTateParam K L : LaurentField K)‖ < 1 := by
  rw [norm_laurentTateParam]
  have hpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
  calc (2 : ℝ) ^ (-(L : ℤ)) < (2 : ℝ) ^ (0 : ℤ) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
    _ = 1 := zpow_zero 2

/-- Mapping `tateCurveOverLoc A L` along `locPowerSeriesToLaurentField ι` gives
`TauCeti.tateCurveAt (laurentTateParam K L)`. -/
theorem map_tateCurveOverLoc_eq_tateCurveAt {A K : Type*} [CommRing A] [Field K] (ι : A →+* K)
    (L : ℕ) [NeZero L] :
    (tateCurveOverLoc A L).map (locPowerSeriesToLaurentField ι) =
      TauCeti.tateCurveAt (laurentTateParam K L) (norm_laurentTateParam_lt_one K L) := by
  rw [tateCurveOverLoc, tateCurveOverPowerSeries, WeierstrassCurve.map_map,
    WeierstrassCurve.map_map, WeierstrassCurve.map_map, TauCeti.tateCurveAt_def]
  congr 1
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    locPowerSeriesToLaurentField_algebraMap]
  have hmap : powerSeriesToLaurentField ι
      (PowerSeries.map (Int.castRingHom A) (PowerSeries.expand L (NeZero.ne L) f)) =
      powerSeriesToLaurentField (Int.castRingHom K) (PowerSeries.expand L (NeZero.ne L) f) := by
    apply (WithAbs.equiv (laurentAbsVal K)).injective
    ext n
    cases n with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat,
        PowerSeries.coeff_map, Int.coe_castRingHom, map_intCast]
    | negSucc m =>
      rw [equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m),
        equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m)]
  rw [hmap]
  have hq : ‖(WithAbs.equiv (laurentAbsVal K)).symm (HahnSeries.single (L : ℤ) (1 : K))‖ < 1 := by
    simpa only [← coe_laurentTateParam K L] using norm_laurentTateParam_lt_one K L
  have hev := (evalIntSeries_eq_powerSeriesToLaurentField_expand (K := K) L hq f).symm
  have hcast : ∀ (q₁ q₂ : LaurentField K) (h₁ : ‖q₁‖ < 1) (h₂ : ‖q₂‖ < 1),
      q₁ = q₂ → evalIntSeries q₁ h₁ f = evalIntSeries q₂ h₂ f := by
    rintro q _ h₁ h₂ rfl
    rfl
  exact hev.trans (hcast _ _ hq (norm_laurentTateParam_lt_one K L) (coe_laurentTateParam K L).symm)

end FormalTateCurve

/-! ### 2. Cyclotomic Tate `L`-Torsion Parameters and Power-Series Integrality -/

section TateTorsionCoordinates

/-- `cycloZeta L` as a unit of `CycloBase L`. -/
noncomputable def cycloZetaUnit (L : ℕ) [NeZero L] : (CycloBase L)ˣ where
  val := cycloZeta L
  inv := cycloZeta L ^ (L - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos L)]
    exact (isPrimitiveRoot_cycloZeta L).pow_eq_one
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos L)]
    exact (isPrimitiveRoot_cycloZeta L).pow_eq_one

@[simp]
theorem coe_cycloZetaUnit (L : ℕ) [NeZero L] : (cycloZetaUnit L : CycloBase L) = cycloZeta L :=
  (rfl)

/-- The primitive `L`-th root of unity `ζ₀` inside `(LaurentField (CycloField L))ˣ`. -/
noncomputable def laurentZeta (L : ℕ) [NeZero L] : (LaurentField (CycloField L))ˣ :=
  Units.map
    (((powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))).comp
      PowerSeries.C) : CycloBase L →* LaurentField (CycloField L))
    (cycloZetaUnit L)

theorem coe_laurentZeta (L : ℕ) [NeZero L] :
    (laurentZeta L : LaurentField (CycloField L)) =
      powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))
        (PowerSeries.C (cycloZeta L)) := (rfl)

theorem laurentZeta_pow_L (L : ℕ) [NeZero L] : laurentZeta L ^ L = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, coe_laurentZeta, ← map_pow, ← map_pow,
    (isPrimitiveRoot_cycloZeta L).pow_eq_one, map_one, map_one]

theorem norm_laurentZeta (L : ℕ) [NeZero L] :
    ‖(laurentZeta L : LaurentField (CycloField L))‖ = 1 := by
  have h1 : ‖(laurentZeta L : LaurentField (CycloField L))‖ ^ L = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, laurentZeta_pow_L, Units.val_one, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt (NeZero.ne L)).ne h1
  · exact (one_lt_pow₀ hgt (NeZero.ne L)).ne' h1

/-- The multiplicative Tate parameter `ζ₀ ^ a.val * u₀ ^ b.val` for `(a, b) : ZMod L × ZMod L`. -/
noncomputable def tateParam (L : ℕ) [NeZero L] (a b : ZMod L) :
    (LaurentField (CycloField L))ˣ :=
  laurentZeta L ^ a.val * laurentUniformizer (CycloField L) ^ b.val

theorem tateParam_eq (L : ℕ) [NeZero L] (a b : ZMod L) :
    tateParam L a b = laurentZeta L ^ a.val * laurentUniformizer (CycloField L) ^ b.val := (rfl)

theorem norm_tateParam (L : ℕ) [NeZero L] (a b : ZMod L) :
    ‖(tateParam L a b : LaurentField (CycloField L))‖ = (2 : ℝ) ^ (-(b.val : ℤ)) := by
  rw [tateParam, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_mul,
    norm_pow, norm_laurentZeta, one_pow, one_mul, norm_pow, norm_laurentUniformizer,
    ← zpow_natCast, ← zpow_mul]
  congr 1
  omega

/-- `tateParam L a b` lies in `q₀^ℤ` if and only if `(a, b) = (0, 0)`. -/
theorem tateParam_mem_zpowers_iff (L : ℕ) [NeZero L] (a b : ZMod L) :
    tateParam L a b ∈ Subgroup.zpowers (laurentTateParam (CycloField L) L) ↔ (a, b) = (0, 0) := by
  constructor
  · rintro ⟨k, hk⟩
    have hnorm := congrArg (fun x : (LaurentField (CycloField L))ˣ ↦
      ‖(x : LaurentField (CycloField L))‖) hk
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_laurentTateParam, norm_tateParam,
      ← zpow_mul] at hnorm
    have hexp : -(L : ℤ) * k = -(b.val : ℤ) :=
      StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) hnorm
    have hb_lt : b.val < L := ZMod.val_lt b
    have hk0 : k = 0 := by nlinarith
    subst hk0
    have hb0 : b.val = 0 := by omega
    have hb : b = 0 := (ZMod.val_eq_zero b).mp hb0
    subst hb
    simp only [zpow_zero, ZMod.val_zero, pow_zero, mul_one, tateParam] at hk
    have hcoeff0 := congrArg (fun x : (LaurentField (CycloField L))ˣ ↦
      (WithAbs.equiv (laurentAbsVal (CycloField L)) (x : LaurentField (CycloField L))).coeff 0) hk
    have h1 : (WithAbs.equiv (laurentAbsVal (CycloField L))
        ((laurentZeta L ^ a.val : (LaurentField (CycloField L))ˣ) :
          LaurentField (CycloField L))).coeff 0 =
        (algebraMap (CycloBase L) (CycloField L) (cycloZeta L)) ^ a.val := by
      rw [Units.val_pow_eq_pow_val, coe_laurentZeta, ← map_pow, ← map_pow]
      have hc := equiv_powerSeriesToLaurentField_coeff_nat
        (algebraMap (CycloBase L) (CycloField L)) (PowerSeries.C (cycloZeta L ^ a.val)) 0
      rw [Nat.cast_zero, PowerSeries.coeff_zero_C] at hc
      rw [hc, map_pow]
    have h0 : (WithAbs.equiv (laurentAbsVal (CycloField L)) (1 : LaurentField (CycloField L))).coeff
        0 = 1 := by
      rw [map_one]
      simp
    rw [Units.val_one, h0, h1, ← map_pow] at hcoeff0
    have ha_pow : cycloZeta L ^ a.val = 1 :=
      IsFractionRing.injective (CycloBase L) (CycloField L)
        (by rw [map_one]; exact hcoeff0.symm)
    have hdvd : L ∣ a.val := (isPrimitiveRoot_cycloZeta L).dvd_of_pow_eq_one a.val ha_pow
    have ha_lt : a.val < L := ZMod.val_lt a
    have ha0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd ha_lt
    have ha : a = 0 := (ZMod.val_eq_zero a).mp ha0
    exact Prod.ext ha rfl
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [tateParam]

/-- The injective multiplicative homomorphism `(ℤ/Lℤ)² →* (LaurentField (CycloField L))ˣ / q₀^ℤ`
sending `(a, b)` to `[ζ₀^a u₀^b]`. -/
noncomputable def tateParamHom (L : ℕ) [NeZero L] :
    Multiplicative (ZMod L × ZMod L) →*
      (LaurentField (CycloField L))ˣ ⧸ Subgroup.zpowers (laurentTateParam (CycloField L) L) where
  toFun x := QuotientGroup.mk (tateParam L x.toAdd.1 x.toAdd.2)
  map_one' := by
    change QuotientGroup.mk (s := Subgroup.zpowers (laurentTateParam (CycloField L) L))
      (tateParam L 0 0) = 1
    simp [tateParam]
  map_mul' x y := by
    let a₁ := x.toAdd.1
    let b₁ := x.toAdd.2
    let a₂ := y.toAdd.1
    let b₂ := y.toAdd.2
    change QuotientGroup.mk (s := Subgroup.zpowers (laurentTateParam (CycloField L) L))
        (tateParam L (a₁ + a₂) (b₁ + b₂)) =
      QuotientGroup.mk (s := Subgroup.zpowers (laurentTateParam (CycloField L) L))
        (tateParam L a₁ b₁ * tateParam L a₂ b₂)
    rw [QuotientGroup.eq]
    have ha_mod : a₁.val + a₂.val ≡ (a₁ + a₂).val [MOD L] := by
      rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
    have hb_mod : b₁.val + b₂.val ≡ (b₁ + b₂).val [MOD L] := by
      rw [Nat.ModEq, ZMod.val_add, Nat.mod_mod]
    have hζ_eq : laurentZeta L ^ (a₁.val + a₂.val) = laurentZeta L ^ (a₁ + a₂).val := by
      have hdvd : (L : ℤ) ∣ ((a₁.val + a₂.val : ℕ) : ℤ) - ((a₁ + a₂).val : ℤ) :=
        Int.ModEq.dvd (Int.natCast_modEq_iff.mpr ha_mod.symm)
      obtain ⟨m, hm⟩ := hdvd
      have h1 : laurentZeta L ^ ((a₁.val + a₂.val : ℕ) : ℤ) =
          laurentZeta L ^ ((a₁ + a₂).val : ℤ) * (laurentZeta L ^ L) ^ m := by
        rw [← zpow_natCast (laurentZeta L) L, ← zpow_mul, ← zpow_add]
        congr 1
        omega
      simpa only [laurentZeta_pow_L, one_zpow, mul_one, zpow_natCast] using h1
    have hu_dvd : (L : ℤ) ∣ ((b₁.val + b₂.val : ℕ) : ℤ) - ((b₁ + b₂).val : ℤ) :=
      Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hb_mod.symm)
    obtain ⟨n, hn⟩ := hu_dvd
    refine ⟨n, ?_⟩
    have hmul : (tateParam L (a₁ + a₂) (b₁ + b₂))⁻¹ * (tateParam L a₁ b₁ * tateParam L a₂ b₂) =
        laurentUniformizer (CycloField L) ^ ((b₁.val + b₂.val : ℕ) : ℤ) *
          (laurentUniformizer (CycloField L) ^ ((b₁ + b₂).val : ℤ))⁻¹ := by
      simp only [tateParam, zpow_natCast]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, hζ_eq, mul_inv_rev]
      group
    rw [hmul, ← zpow_sub, hn, laurentTateParam, ← zpow_natCast]
    dsimp only
    rw [← zpow_mul]

theorem tateParamHom_injective (L : ℕ) [NeZero L] : Function.Injective (tateParamHom L) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  change QuotientGroup.mk (s := Subgroup.zpowers (laurentTateParam (CycloField L) L))
    (tateParam L x.toAdd.1 x.toAdd.2) = 1 at hx
  rw [QuotientGroup.eq_one_iff, tateParam_mem_zpowers_iff] at hx
  exact Multiplicative.toAdd.injective hx

/-- The range of `powerSeriesToLaurentField ι` is precisely the subring of Laurent series with
nonnegative support and coefficients in `ι.range`. -/
theorem mem_range_powerSeriesToLaurentField_iff {A K : Type*} [CommRing A] [Field K]
    (ι : A →+* K) (f : LaurentField K) :
    f ∈ Set.range (powerSeriesToLaurentField ι) ↔
      (∀ n : ℤ, n < 0 → (WithAbs.equiv (laurentAbsVal K) f).coeff n = 0) ∧
      ∀ n : ℕ, (WithAbs.equiv (laurentAbsVal K) f).coeff (n : ℤ) ∈ ι.range := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun n hn ↦ equiv_powerSeriesToLaurentField_coeff_neg ι g hn,
      fun n ↦ ⟨PowerSeries.coeff n g, (equiv_powerSeriesToLaurentField_coeff_nat ι g n).symm⟩⟩
  · rintro ⟨hneg, hnat⟩
    choose c hc using hnat
    refine ⟨PowerSeries.mk c, (WithAbs.equiv (laurentAbsVal K)).injective ?_⟩
    ext n
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat, PowerSeries.coeff_mk,
        hc m]
    | negSucc m =>
      rw [equiv_powerSeriesToLaurentField_coeff_neg ι _ (Int.negSucc_lt_zero m),
        hneg _ (Int.negSucc_lt_zero m)]

/-- The range of `powerSeriesToLaurentField ι` is a closed subset of `LaurentField K`. -/
theorem isClosed_range_powerSeriesToLaurentField {A K : Type*} [CommRing A] [Field K]
    (ι : A →+* K) : IsClosed (Set.range (powerSeriesToLaurentField ι)) := by
  have heq : Set.range (powerSeriesToLaurentField ι) =
      {f : LaurentField K |
        (∀ n : ℤ, n < 0 → (WithAbs.equiv (laurentAbsVal K) f).coeff n = 0) ∧
        ∀ n : ℕ, (WithAbs.equiv (laurentAbsVal K) f).coeff (n : ℤ) ∈ ι.range} :=
    Set.ext (mem_range_powerSeriesToLaurentField_iff ι)
  rw [heq]
  exact laurentField_isClosed_powerSeries_subring ι

/-- If `w` lies in `powerSeriesToLaurentField ι` and `‖w‖ < 1`, then `(1 - w)⁻¹` also lies in
`powerSeriesToLaurentField ι`. -/
private theorem inv_one_sub_mem_range_of_norm_lt_one {A K : Type*} [CommRing A] [Field K]
    {ι : A →+* K} (hι : Function.Injective ι) {w : LaurentField K}
    (hw : w ∈ Set.range (powerSeriesToLaurentField ι)) (hnorm : ‖w‖ < 1) :
    (1 - w)⁻¹ ∈ Set.range (powerSeriesToLaurentField ι) := by
  obtain ⟨g, rfl⟩ := hw
  have h0 : PowerSeries.constantCoeff g = 0 := by
    apply hι
    rw [map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hcoeff := laurentField_coeff_eq_of_norm_sub_lt (K := K)
      (f := powerSeriesToLaurentField ι g) (g := 0) (k := 0)
      (by simpa only [sub_zero, neg_zero, zpow_zero] using hnorm)
    rw [map_zero, HahnSeries.coeff_zero] at hcoeff
    have h0' := equiv_powerSeriesToLaurentField_coeff_nat ι g 0
    rw [Nat.cast_zero] at h0'
    rw [← h0', hcoeff]
  have hu : IsUnit (1 - g) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [map_sub, map_one, h0, sub_zero]; exact isUnit_one)
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧), ?_⟩
  have hne : (1 : LaurentField K) - powerSeriesToLaurentField ι g ≠ 0 := by
    intro hzero
    have h1 : powerSeriesToLaurentField ι g = 1 := (sub_eq_zero.mp hzero).symm
    rw [h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  apply mul_right_cancel₀ hne
  rw [inv_mul_cancel₀ hne, ← map_one (powerSeriesToLaurentField ι), ← map_sub, ← hu_eq, ← map_mul,
    Units.inv_mul, map_one]

/-- Helper: `q₀ ^ (n + 1) * w` lies in `D⟦u⟧` and has norm `< 1`. -/
private theorem tateParam_mul_qpow_mem_range (L : ℕ) [NeZero L] (a b : ZMod L) (n : ℕ) :
    ((laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ^ (n + 1) *
        (tateParam L a b : LaurentField (CycloField L))) ∈
      Set.range (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))) ∧
    ‖(laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ^ (n + 1) *
        (tateParam L a b : LaurentField (CycloField L))‖ < 1 := by
  let ι := algebraMap (CycloBase L) (CycloField L)
  have hu_eq : (laurentUniformizer (CycloField L) : LaurentField (CycloField L)) =
      powerSeriesToLaurentField ι PowerSeries.X := (powerSeriesToLaurentField_X ι).symm
  have hq_eq : (laurentTateParam (CycloField L) L : LaurentField (CycloField L)) =
      powerSeriesToLaurentField ι (PowerSeries.X ^ L) := by
    rw [laurentTateParam, Units.val_pow_eq_pow_val, hu_eq, map_pow]
  have hmem : ((laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ^ (n + 1) *
      (tateParam L a b : LaurentField (CycloField L))) ∈
      Set.range (powerSeriesToLaurentField ι) := by
    refine ⟨PowerSeries.X ^ (L * (n + 1) + b.val) * PowerSeries.C (cycloZeta L ^ a.val), ?_⟩
    rw [tateParam, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hq_eq,
      coe_laurentZeta, hu_eq, ← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    rw [← pow_mul, pow_add]
    ring
  refine ⟨hmem, ?_⟩
  rw [norm_mul, norm_pow, norm_laurentTateParam, norm_tateParam, ← zpow_natCast, ← zpow_mul,
    ← zpow_add₀ (by norm_num)]
  have hpos : (0 : ℤ) < (L : ℤ) * ((n + 1 : ℕ) : ℤ) + (b.val : ℤ) := by
    have hL : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
    have hn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
    have hb : (0 : ℤ) ≤ (b.val : ℤ) := Nat.cast_nonneg _
    nlinarith
  have hneg : -(L : ℤ) * ((n + 1 : ℕ) : ℤ) + -(b.val : ℤ) < 0 := by linarith
  calc (2 : ℝ) ^ (-(L : ℤ) * ((n + 1 : ℕ) : ℤ) + -(b.val : ℤ))
      < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) hneg
    _ = 1 := zpow_zero 2

/-- Helper: `q₀ ^ (n + 1) * w⁻¹` lies in `D⟦u⟧` and has norm `< 1`. -/
private theorem tateParam_inv_mul_qpow_mem_range (L : ℕ) [NeZero L] (a b : ZMod L) (n : ℕ) :
    ((laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ^ (n + 1) *
        (tateParam L a b : LaurentField (CycloField L))⁻¹) ∈
      Set.range (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))) ∧
    ‖(laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ^ (n + 1) *
        (tateParam L a b : LaurentField (CycloField L))⁻¹‖ < 1 := by
  let ι := algebraMap (CycloBase L) (CycloField L)
  have hu_eq : (laurentUniformizer (CycloField L) : LaurentField (CycloField L)) =
      powerSeriesToLaurentField ι PowerSeries.X := (powerSeriesToLaurentField_X ι).symm
  have hb_lt : b.val < L := ZMod.val_lt b
  have hexp_ge : 1 ≤ L * (n + 1) - b.val := by
    have : L ≤ L * (n + 1) := Nat.le_mul_of_pos_right L (Nat.succ_pos n)
    omega
  have hζ_inv : (laurentZeta L : LaurentField (CycloField L))⁻¹ =
      powerSeriesToLaurentField ι (PowerSeries.C (cycloZeta L ^ (L - 1))) := by
    rw [← Units.val_inv_eq_inv_val]
    have hinv : (laurentZeta L)⁻¹ = laurentZeta L ^ (L - 1) := by
      apply mul_left_cancel (a := laurentZeta L)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel (NeZero.pos L), laurentZeta_pow_L]
    rw [hinv, Units.val_pow_eq_pow_val, coe_laurentZeta, ← map_pow, ← map_pow]
  have hmem : ((laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ^ (n + 1) *
      (tateParam L a b : LaurentField (CycloField L))⁻¹) ∈
      Set.range (powerSeriesToLaurentField ι) := by
    refine ⟨PowerSeries.X ^ (L * (n + 1) - b.val) *
        PowerSeries.C (cycloZeta L ^ ((L - 1) * a.val)), ?_⟩
    have hsplit : (laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ^ (n + 1) *
        (laurentUniformizer (CycloField L) : LaurentField (CycloField L))⁻¹ ^ b.val =
        (laurentUniformizer (CycloField L) : LaurentField (CycloField L)) ^
          (L * (n + 1) - b.val) := by
      rw [laurentTateParam, Units.val_pow_eq_pow_val, ← pow_mul, inv_pow]
      have hne : (laurentUniformizer (CycloField L) : LaurentField (CycloField L)) ^ b.val ≠ 0 :=
        pow_ne_zero _ (laurentUniformizer (CycloField L)).ne_zero
      apply mul_right_cancel₀ hne
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, ← pow_add,
        Nat.sub_add_cancel (le_trans hb_lt.le (Nat.le_mul_of_pos_right L (Nat.succ_pos n)))]
    rw [tateParam, Units.val_mul, mul_inv, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ← inv_pow, ← inv_pow, mul_left_comm, hsplit, hζ_inv, hu_eq, ← map_pow, ← map_pow, ← map_pow,
      ← pow_mul, ← map_mul]
    congr 1
    ring
  refine ⟨hmem, ?_⟩
  rw [norm_mul, norm_pow, norm_inv, norm_laurentTateParam, norm_tateParam, ← zpow_natCast,
    ← zpow_mul, ← zpow_neg, ← zpow_add₀ (by norm_num)]
  have hneg : -(L : ℤ) * ((n + 1 : ℕ) : ℤ) + - -(b.val : ℤ) < 0 := by
    have h1 : (L : ℤ) ≤ (L : ℤ) * ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right L (Nat.succ_pos n)
    have h2 : (b.val : ℤ) < (L : ℤ) := by exact_mod_cast hb_lt
    linarith
  calc (2 : ℝ) ^ (-(L : ℤ) * ((n + 1 : ℕ) : ℤ) + - -(b.val : ℤ))
      < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) hneg
    _ = 1 := zpow_zero 2

/-- For `(a, b) ≠ 0`, `(1 - tateParam L a b)⁻¹` lies in `D⟦u⟧`. -/
private theorem inv_one_sub_tateParam_mem_range (L : ℕ) [NeZero L] (a b : ZMod L)
    (hab : (a, b) ≠ 0) :
    (1 - (tateParam L a b : LaurentField (CycloField L)))⁻¹ ∈
      Set.range (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))) := by
  let ι := algebraMap (CycloBase L) (CycloField L)
  have hι : Function.Injective ι := IsFractionRing.injective (CycloBase L) (CycloField L)
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun h ↦ hab (Prod.ext h rfl)
    have ha0 : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha ((ZMod.val_eq_zero a).mp h)
    have haL : a.val < L := ZMod.val_lt a
    obtain ⟨u, hu⟩ := isUnit_one_sub_cycloZeta_pow L ha0 haL
    refine ⟨PowerSeries.C ((u⁻¹ : (CycloBase L)ˣ) : CycloBase L), ?_⟩
    have hval : (1 : LaurentField (CycloField L)) -
        (tateParam L a 0 : LaurentField (CycloField L)) =
        powerSeriesToLaurentField ι (PowerSeries.C (u : CycloBase L)) := by
      rw [tateParam, ZMod.val_zero, pow_zero, mul_one, Units.val_pow_eq_pow_val, coe_laurentZeta,
        ← map_pow, ← map_pow, hu, map_sub, map_one, map_sub, map_one]
    have hne : (1 : LaurentField (CycloField L)) -
        (tateParam L a 0 : LaurentField (CycloField L)) ≠ 0 := by
      rw [hval]
      intro h0
      have h1 := powerSeriesToLaurentField_injective hι (h0.trans (map_zero _).symm)
      have h2 := congrArg PowerSeries.constantCoeff h1
      simp only [PowerSeries.constantCoeff_C, map_zero] at h2
      exact u.ne_zero h2
    apply mul_right_cancel₀ hne
    rw [inv_mul_cancel₀ hne, hval, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  · have hb0 : 0 < b.val := Nat.pos_of_ne_zero fun h ↦ hb ((ZMod.val_eq_zero b).mp h)
    have hmem : (tateParam L a b : LaurentField (CycloField L)) ∈
        Set.range (powerSeriesToLaurentField ι) := by
      refine ⟨PowerSeries.C (cycloZeta L ^ a.val) * PowerSeries.X ^ b.val, ?_⟩
      rw [tateParam, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        coe_laurentZeta, map_mul, map_pow, map_pow, map_pow, powerSeriesToLaurentField_X,
        coe_laurentUniformizer]
    have hnorm : ‖(tateParam L a b : LaurentField (CycloField L))‖ < 1 := by
      rw [norm_tateParam]
      calc (2 : ℝ) ^ (-(b.val : ℤ)) < (2 : ℝ) ^ (0 : ℤ) :=
            zpow_lt_zpow_right₀ (by norm_num) (by omega)
        _ = 1 := zpow_zero 2
    exact inv_one_sub_mem_range_of_norm_lt_one hι hmem hnorm

/-- A `tsum` of elements in a closed subring lies in the subring. -/
private theorem tsum_mem_range_powerSeriesToLaurentField {A K : Type*} [CommRing A] [Field K]
    (ι : A →+* K) {f : ℕ → LaurentField K} (hf_sum : Summable f)
    (hf_mem : ∀ n, f n ∈ Set.range (powerSeriesToLaurentField ι)) :
    (∑' n : ℕ, f n) ∈ Set.range (powerSeriesToLaurentField ι) := by
  refine (isClosed_range_powerSeriesToLaurentField ι).mem_of_tendsto hf_sum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun m ↦ ?_)
  induction m with
  | zero => exact ⟨0, map_zero _⟩
  | succ m ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨g₁, hg₁⟩ := ih
    obtain ⟨g₂, hg₂⟩ := hf_mem m
    exact ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂]⟩

/-- `divisorSumAt 1 q₀` lies in `D⟦u⟧`. -/
private theorem divisorSumAt_one_mem_range (L : ℕ) [NeZero L] :
    TauCeti.divisorSumAt 1 (laurentTateParam (CycloField L) L : LaurentField (CycloField L)) ∈
      Set.range (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))) := by
  let ι := algebraMap (CycloBase L) (CycloField L)
  have hq : ‖(WithAbs.equiv (laurentAbsVal (CycloField L))).symm
      (HahnSeries.single (L : ℤ) (1 : CycloField L))‖ < 1 := by
    simpa only [← coe_laurentTateParam (CycloField L) L] using
      norm_laurentTateParam_lt_one (CycloField L) L
  have heq : TauCeti.divisorSumAt 1
      (laurentTateParam (CycloField L) L : LaurentField (CycloField L)) =
      powerSeriesToLaurentField (Int.castRingHom (CycloField L))
        (PowerSeries.expand L (NeZero.ne L) (TauCeti.divisorSumSeries 1)) := by
    rw [← TauCeti.evalIntSeries_divisorSumSeries 1 _
      (norm_laurentTateParam_lt_one (CycloField L) L)]
    have hcast : ∀ (q₁ q₂ : LaurentField (CycloField L)) (h₁ : ‖q₁‖ < 1) (h₂ : ‖q₂‖ < 1),
        q₁ = q₂ → evalIntSeries q₁ h₁ (TauCeti.divisorSumSeries 1) =
          evalIntSeries q₂ h₂ (TauCeti.divisorSumSeries 1) := by
      rintro q _ h₁ h₂ rfl; rfl
    exact (hcast _ _ _ hq (coe_laurentTateParam (CycloField L) L)).trans
      (evalIntSeries_eq_powerSeriesToLaurentField_expand L hq _)
  refine ⟨PowerSeries.map (Int.castRingHom (CycloBase L))
    (PowerSeries.expand L (NeZero.ne L) (TauCeti.divisorSumSeries 1)), ?_⟩
  rw [heq]
  apply (WithAbs.equiv (laurentAbsVal (CycloField L))).injective
  ext n
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, equiv_powerSeriesToLaurentField_coeff_nat,
      PowerSeries.coeff_map, Int.coe_castRingHom, map_intCast]
  | negSucc m =>
    rw [equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m),
      equiv_powerSeriesToLaurentField_coeff_neg _ _ (Int.negSucc_lt_zero m)]

/-- The first Tate coordinate `X(ζ^a u^b)` lies in `D⟦u⟧` for `(a, b) ≠ 0`. -/
theorem tateUniformizationX_mem_range (L : ℕ) [NeZero L] (a b : ZMod L) (hab : (a, b) ≠ 0) :
    TauCeti.tateUniformizationX (laurentTateParam (CycloField L) L) (tateParam L a b) ∈
      Set.range (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))) := by
  let ι := algebraMap (CycloBase L) (CycloField L)
  have hι : Function.Injective ι := IsFractionRing.injective (CycloBase L) (CycloField L)
  let q₀ := laurentTateParam (CycloField L) L
  let hq₀ := norm_laurentTateParam_lt_one (CycloField L) L
  let u := tateParam L a b
  rw [TauCeti.tateUniformizationX_eq_tsum_nat q₀ hq₀ u]
  have hmem_add : ∀ {x y}, x ∈ Set.range (powerSeriesToLaurentField ι) →
      y ∈ Set.range (powerSeriesToLaurentField ι) →
      x + y ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, map_add _ _ _⟩
  have hmem_sub : ∀ {x y}, x ∈ Set.range (powerSeriesToLaurentField ι) →
      y ∈ Set.range (powerSeriesToLaurentField ι) →
      x - y ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f - g, map_sub _ _ _⟩
  have hmem_mul : ∀ {x y}, x ∈ Set.range (powerSeriesToLaurentField ι) →
      y ∈ Set.range (powerSeriesToLaurentField ι) →
      x * y ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f * g, map_mul _ _ _⟩
  have hmem_pow : ∀ {x} (m : ℕ), x ∈ Set.range (powerSeriesToLaurentField ι) →
      x ^ m ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ m ⟨f, rfl⟩; exact ⟨f ^ m, map_pow _ _ _⟩
  have hu_mem : (u : LaurentField (CycloField L)) ∈ Set.range (powerSeriesToLaurentField ι) := by
    refine ⟨PowerSeries.C (cycloZeta L ^ a.val) * PowerSeries.X ^ b.val, ?_⟩
    dsimp only [u]
    rw [tateParam, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      coe_laurentZeta, map_mul, map_pow, map_pow, map_pow, powerSeriesToLaurentField_X,
      coe_laurentUniformizer]
  have hterm0 : (u : LaurentField (CycloField L)) / (1 - (u : LaurentField (CycloField L))) ^ 2 ∈
      Set.range (powerSeriesToLaurentField ι) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact hmem_mul hu_mem (hmem_pow 2 (inv_one_sub_tateParam_mem_range L a b hab))
  have hterm1 : (∑' n : ℕ, (q₀ : LaurentField (CycloField L)) ^ (n + 1) *
      (u : LaurentField (CycloField L)) /
      (1 - (q₀ : LaurentField (CycloField L)) ^ (n + 1) * (u : LaurentField (CycloField L))) ^ 2) ∈
      Set.range (powerSeriesToLaurentField ι) := by
    refine tsum_mem_range_powerSeriesToLaurentField ι
      (TauCeti.summable_tateUniformizationX_nat _ hq₀ _) fun n ↦ ?_
    obtain ⟨hm, hn⟩ := tateParam_mul_qpow_mem_range L a b n
    rw [div_eq_mul_inv, ← inv_pow]
    exact hmem_mul hm (hmem_pow 2 (inv_one_sub_mem_range_of_norm_lt_one hι hm hn))
  have hterm2 : (∑' n : ℕ, (q₀ : LaurentField (CycloField L)) ^ (n + 1) *
      (u : LaurentField (CycloField L))⁻¹ /
      (1 - (q₀ : LaurentField (CycloField L)) ^ (n + 1) *
        (u : LaurentField (CycloField L))⁻¹) ^ 2) ∈
      Set.range (powerSeriesToLaurentField ι) := by
    refine tsum_mem_range_powerSeriesToLaurentField ι
      (TauCeti.summable_tateUniformizationX_nat _ hq₀ _) fun n ↦ ?_
    obtain ⟨hm, hn⟩ := tateParam_inv_mul_qpow_mem_range L a b n
    rw [div_eq_mul_inv, ← inv_pow]
    exact hmem_mul hm (hmem_pow 2 (inv_one_sub_mem_range_of_norm_lt_one hι hm hn))
  exact hmem_sub (hmem_add (hmem_add hterm0 hterm1) hterm2)
    (hmem_mul ⟨2, map_ofNat _ 2⟩ (divisorSumAt_one_mem_range L))

/-- The second Tate coordinate `Y(ζ^a u^b)` lies in `D⟦u⟧` for `(a, b) ≠ 0`. -/
theorem tateUniformizationY_mem_range (L : ℕ) [NeZero L] (a b : ZMod L) (hab : (a, b) ≠ 0) :
    TauCeti.tateUniformizationY (laurentTateParam (CycloField L) L) (tateParam L a b) ∈
      Set.range (powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L))) := by
  let ι := algebraMap (CycloBase L) (CycloField L)
  have hι : Function.Injective ι := IsFractionRing.injective (CycloBase L) (CycloField L)
  let q₀ := laurentTateParam (CycloField L) L
  let hq₀ := norm_laurentTateParam_lt_one (CycloField L) L
  let u := tateParam L a b
  rw [TauCeti.tateUniformizationY_eq_tsum_nat q₀ hq₀ u]
  have hmem_add : ∀ {x y}, x ∈ Set.range (powerSeriesToLaurentField ι) →
      y ∈ Set.range (powerSeriesToLaurentField ι) →
      x + y ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, map_add _ _ _⟩
  have hmem_neg : ∀ {x}, x ∈ Set.range (powerSeriesToLaurentField ι) →
      -x ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ ⟨f, rfl⟩; exact ⟨-f, map_neg _ _⟩
  have hmem_mul : ∀ {x y}, x ∈ Set.range (powerSeriesToLaurentField ι) →
      y ∈ Set.range (powerSeriesToLaurentField ι) →
      x * y ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f * g, map_mul _ _ _⟩
  have hmem_pow : ∀ {x} (m : ℕ), x ∈ Set.range (powerSeriesToLaurentField ι) →
      x ^ m ∈ Set.range (powerSeriesToLaurentField ι) := by
    rintro _ m ⟨f, rfl⟩; exact ⟨f ^ m, map_pow _ _ _⟩
  have hu_mem : (u : LaurentField (CycloField L)) ∈ Set.range (powerSeriesToLaurentField ι) := by
    refine ⟨PowerSeries.C (cycloZeta L ^ a.val) * PowerSeries.X ^ b.val, ?_⟩
    dsimp only [u]
    rw [tateParam, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      coe_laurentZeta, map_mul, map_pow, map_pow, map_pow, powerSeriesToLaurentField_X,
      coe_laurentUniformizer]
  have hterm0 : (u : LaurentField (CycloField L)) ^ 2 /
      (1 - (u : LaurentField (CycloField L))) ^ 3 ∈ Set.range (powerSeriesToLaurentField ι) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact hmem_mul (hmem_pow 2 hu_mem) (hmem_pow 3 (inv_one_sub_tateParam_mem_range L a b hab))
  have hterm1 : (∑' n : ℕ, ((q₀ : LaurentField (CycloField L)) ^ (n + 1) *
      (u : LaurentField (CycloField L))) ^ 2 /
      (1 - (q₀ : LaurentField (CycloField L)) ^ (n + 1) * (u : LaurentField (CycloField L))) ^ 3) ∈
      Set.range (powerSeriesToLaurentField ι) := by
    refine tsum_mem_range_powerSeriesToLaurentField ι
      (TauCeti.summable_tateUniformizationY_nat _ hq₀ _) fun n ↦ ?_
    obtain ⟨hm, hn⟩ := tateParam_mul_qpow_mem_range L a b n
    rw [div_eq_mul_inv, ← inv_pow]
    exact hmem_mul (hmem_pow 2 hm) (hmem_pow 3 (inv_one_sub_mem_range_of_norm_lt_one hι hm hn))
  have hterm2 : (∑' n : ℕ, -((q₀ : LaurentField (CycloField L)) ^ (n + 1) *
      (u : LaurentField (CycloField L))⁻¹) /
      (1 - (q₀ : LaurentField (CycloField L)) ^ (n + 1) *
        (u : LaurentField (CycloField L))⁻¹) ^ 3) ∈
      Set.range (powerSeriesToLaurentField ι) := by
    refine tsum_mem_range_powerSeriesToLaurentField ι
      (TauCeti.summable_tateUniformizationY_nat_neg _ hq₀ _) fun n ↦ ?_
    obtain ⟨hm, hn⟩ := tateParam_inv_mul_qpow_mem_range L a b n
    rw [div_eq_mul_inv, ← inv_pow]
    exact hmem_mul (hmem_neg hm) (hmem_pow 3 (inv_one_sub_mem_range_of_norm_lt_one hι hm hn))
  exact hmem_add (hmem_add (hmem_add hterm0 hterm1) hterm2) (divisorSumAt_one_mem_range L)

/-- The integral first Tate coordinate `X(ζ^a u^b) ∈ (CycloBase L)⟦u⟧`. -/
noncomputable def tateCoordX (L : ℕ) [NeZero L] (a b : ZMod L) (hab : (a, b) ≠ 0) :
    (CycloBase L)⟦X⟧ :=
  (tateUniformizationX_mem_range L a b hab).choose

/-- The integral second Tate coordinate `Y(ζ^a u^b) ∈ (CycloBase L)⟦u⟧`. -/
noncomputable def tateCoordY (L : ℕ) [NeZero L] (a b : ZMod L) (hab : (a, b) ≠ 0) :
    (CycloBase L)⟦X⟧ :=
  (tateUniformizationY_mem_range L a b hab).choose

@[simp]
theorem powerSeriesToLaurentField_tateCoordX (L : ℕ) [NeZero L] (a b : ZMod L) (hab : (a, b) ≠ 0) :
    powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L)) (tateCoordX L a b hab) =
      TauCeti.tateUniformizationX (laurentTateParam (CycloField L) L) (tateParam L a b) :=
  (tateUniformizationX_mem_range L a b hab).choose_spec

@[simp]
theorem powerSeriesToLaurentField_tateCoordY (L : ℕ) [NeZero L] (a b : ZMod L) (hab : (a, b) ≠ 0) :
    powerSeriesToLaurentField (algebraMap (CycloBase L) (CycloField L)) (tateCoordY L a b hab) =
      TauCeti.tateUniformizationY (laurentTateParam (CycloField L) L) (tateParam L a b) :=
  (tateUniformizationY_mem_range L a b hab).choose_spec

/-- The integral coordinates `(tateCoordX L a b hab, tateCoordY L a b hab)` satisfy the affine
Weierstrass equation of `tateCurveOverLoc (CycloBase L) L`. -/
theorem tateCoord_equation (L : ℕ) [NeZero L] (a b : ZMod L) (hab : (a, b) ≠ 0) :
    (tateCurveOverLoc (CycloBase L) L).toAffine.Equation
      (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) (tateCoordX L a b hab))
      (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L)) (tateCoordY L a b hab)) := by
  let ι := algebraMap (CycloBase L) (CycloField L)
  let g := locPowerSeriesToLaurentField ι
  have hg_inj : Function.Injective g :=
    locPowerSeriesToLaurentField_injective (IsFractionRing.injective (CycloBase L) (CycloField L))
  have hnotMem : tateParam L a b ∉ Subgroup.zpowers (laurentTateParam (CycloField L) L) :=
    (tateParam_mem_zpowers_iff L a b).not.mpr hab
  have heq_an := TauCeti.equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers
    (laurentTateParam (CycloField L) L) (tateParam L a b)
    (norm_laurentTateParam_lt_one (CycloField L) L) hnotMem
  rw [← map_tateCurveOverLoc_eq_tateCurveAt ι L] at heq_an
  rw [← powerSeriesToLaurentField_tateCoordX L a b hab,
    ← powerSeriesToLaurentField_tateCoordY L a b hab,
    ← locPowerSeriesToLaurentField_algebraMap ι,
    ← locPowerSeriesToLaurentField_algebraMap ι] at heq_an
  rw [WeierstrassCurve.Affine.equation_iff] at heq_an ⊢
  apply hg_inj
  simpa only [map_sub, map_add, map_mul, map_pow, map_zero, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆] using heq_an

end TateTorsionCoordinates

/-! ### 3. Global `L`-Torsion Homomorphism and Naive Exact Order -/

section GlobalTorsionHom

open scoped MonObj

/-- Base-change homomorphism on sections of the projective model of a Weierstrass curve along a
ring homomorphism `f : R →+* S`. -/
private noncomputable def projModelPullbackPointsHom {R S : Type} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S) :
    (𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) →*
      (𝟙_ (Over (Spec (.of S))) ⟶ Over.mk (W.map f).projModelOver) where
  toFun P := Over.homMk
    ((W.isPullback_projModelBaseChange f).lift
      (Spec.map (CommRingCat.ofHom f) ≫ P.left) (𝟙 _) (by
        have hPw : P.left ≫ W.projModelOver = 𝟙 (Spec (.of R)) := by
          simpa only [Over.tensorUnit_hom, Over.mk_hom] using Over.w P
        rw [Category.assoc, hPw, Category.comp_id]
        change Spec.map (CommRingCat.ofHom f) = 𝟙 (Spec (.of S)) ≫ Spec.map (CommRingCat.ofHom f)
        rw [Category.id_comp]))
    (IsPullback.lift_snd _ _ _ _)
  map_one' := by
    ext1
    apply (W.isPullback_projModelBaseChange f).hom_ext
    · simp [Hom.one_def, WeierstrassCurve.projModelZero_projModelBaseChange]
    · simp [Hom.one_def]
  map_mul' P Q := by
    ext1
    apply (W.isPullback_projModelBaseChange f).hom_ext
    · conv_lhs => simp only [Over.homMk_left, IsPullback.lift_fst]
      simp only [Hom.mul_def, Over.comp_left, Over.lift_left,
        WeierstrassCurve.mul_projModelOver_left, Category.assoc,
        WeierstrassCurve.additionMorphism_projModelBaseChange]
      conv_lhs => rw [← Category.assoc]
      conv_rhs => rw [← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · simp [IsPullback.lift_fst]
      · simp [IsPullback.lift_fst]
    · simp [Hom.mul_def]

private theorem projModelPullbackPointsHom_comp_baseChange {R S : Type} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
    (P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver) :
    (projModelPullbackPointsHom W f P).left ≫ W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom f) ≫ P.left :=
  IsPullback.lift_fst _ _ _ _

/-- Raw section of `(tateCurveOverLoc (CycloBase L) L).projModel` associated to
`x : Multiplicative (ZMod L × ZMod L)`. -/
noncomputable def tateProjSection (L : ℕ) [NeZero L] (x : Multiplicative (ZMod L × ZMod L)) :
    𝟙_ (Over (Spec (.of (PowerSeriesLoc (CycloBase L))))) ⟶
      Over.mk (tateCurveOverLoc (CycloBase L) L).projModelOver := by
  classical
  exact if h : x.toAdd = 0 then
    1
  else
    Over.homMk
      ((tateCurveOverLoc (CycloBase L) L).projModelAffinePoint
        (tateCoord_equation L x.toAdd.1 x.toAdd.2 h))
      (WeierstrassCurve.projModelAffinePoint_projModelOver _)

theorem tateProjSection_one (L : ℕ) [NeZero L] : tateProjSection L 1 = 1 := by
  classical
  simp [tateProjSection]

theorem tateProjSection_of_ne_zero (L : ℕ) [NeZero L] {a b : ZMod L} (hab : (a, b) ≠ 0) :
    (tateProjSection L (.ofAdd (a, b))).left =
      (tateCurveOverLoc (CycloBase L) L).projModelAffinePoint (tateCoord_equation L a b hab) := by
  classical
  simp [tateProjSection, hab]

/-- Under base change to `LaurentField (CycloField L)`, `tateProjSection L x` corresponds to
`TauCeti.tateUniformization q₀ hq₀ (tateParamHom L x)`. -/
private theorem projModelPullbackPointsHom_tateProjSection (L : ℕ) [NeZero L]
    [DecidableEq (LaurentField (CycloField L))] (x : Multiplicative (ZMod L × ZMod L)) :
    let W := tateCurveOverLoc (CycloBase L) L
    let i := algebraMap (CycloBase L) (CycloField L)
    let g := locPowerSeriesToLaurentField i
    let hW : W.map g = TauCeti.tateCurveAt (laurentTateParam (CycloField L) L)
      (norm_laurentTateParam_lt_one (CycloField L) L) := map_tateCurveOverLoc_eq_tateCurveAt i L
    projModelPullbackPointsHom W g (tateProjSection L x) =
      (W.map g).projModelPointsMulEquiv.symm
        (.ofAdd (cast (congrArg (fun V : WeierstrassCurve (LaurentField (CycloField L)) ↦
            V.toAffine.Point) hW.symm)
          (TauCeti.tateUniformization (laurentTateParam (CycloField L) L)
            (norm_laurentTateParam_lt_one (CycloField L) L) (tateParamHom L x)))) := by
  intro W i g hW
  let q₀ := laurentTateParam (CycloField L) L
  let hq₀ := norm_laurentTateParam_lt_one (CycloField L) L
  by_cases hx : x.toAdd = 0
  · have hx1 : x = 1 := Multiplicative.toAdd.injective hx
    subst hx1
    rw [tateProjSection_one, map_one, map_one, TauCeti.tateUniformization_one,
      WeierstrassCurve.Affine.Point.cast_zero hW.symm]
    exact (map_one (W.map g).projModelPointsMulEquiv.symm).symm
  · have hx_param : tateParamHom L x ≠ 1 := by
      intro h1
      exact hx
        (congrArg Multiplicative.toAdd (tateParamHom_injective L (h1.trans (map_one _).symm)))
    have hnotMem : tateParam L x.toAdd.1 x.toAdd.2 ∉ Subgroup.zpowers q₀ :=
      (tateParam_mem_zpowers_iff L x.toAdd.1 x.toAdd.2).not.mpr hx
    have hEq_W : (W.map g).toAffine.Equation
        (g (algebraMap _ _ (tateCoordX L x.toAdd.1 x.toAdd.2 hx)))
        (g (algebraMap _ _ (tateCoordY L x.toAdd.1 x.toAdd.2 hx))) :=
      (tateCoord_equation L x.toAdd.1 x.toAdd.2 hx).map g
    have hns_W : (W.map g).toAffine.Nonsingular
        (g (algebraMap _ _ (tateCoordX L x.toAdd.1 x.toAdd.2 hx)))
        (g (algebraMap _ _ (tateCoordY L x.toAdd.1 x.toAdd.2 hx))) :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq_W
    have hcast_eq :
        cast (congrArg (fun V : WeierstrassCurve (LaurentField (CycloField L)) ↦ V.toAffine.Point)
            hW.symm)
          (TauCeti.tateUniformization q₀ hq₀ (tateParamHom L x)) =
        WeierstrassCurve.Affine.Point.some
          (g (algebraMap _ _ (tateCoordX L x.toAdd.1 x.toAdd.2 hx)))
          (g (algebraMap _ _ (tateCoordY L x.toAdd.1 x.toAdd.2 hx))) hns_W := by
      change cast _ (TauCeti.tateUniformization q₀ hq₀
        (QuotientGroup.mk (tateParam L x.toAdd.1 x.toAdd.2))) = _
      rw [TauCeti.tateUniformization_mk_of_notMem_zpowers q₀ _ hq₀ hnotMem]
      simp only [WeierstrassCurve.Affine.Point.mk,
        WeierstrassCurve.Affine.Point.cast_some hW.symm,
        WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨(powerSeriesToLaurentField_tateCoordX L _ _ hx).symm.trans
          (locPowerSeriesToLaurentField_algebraMap i _).symm,
        (powerSeriesToLaurentField_tateCoordY L _ _ hx).symm.trans
          (locPowerSeriesToLaurentField_algebraMap i _).symm⟩
    rw [hcast_eq]
    ext1
    apply (W.isPullback_projModelBaseChange g).hom_ext
    · rw [projModelPullbackPointsHom_comp_baseChange,
        WeierstrassCurve.projModelPointsMulEquiv_symm_apply_left, toAdd_ofAdd,
        WeierstrassCurve.projModelPointsEquiv_symm_some_projModelBaseChange W g hns_W]
      have hsec : (tateProjSection L x).left =
          W.projModelAffinePoint (tateCoord_equation L x.toAdd.1 x.toAdd.2 hx) := by
        simp [tateProjSection, hx, W]
      rw [hsec, ← WeierstrassCurve.projModelAffinePoint_projModelBaseChange,
        WeierstrassCurve.projModelAffinePoint_def,
        WeierstrassCurve.projModelPoint_projModelBaseChange]
      exact (WeierstrassCurve.projModelPoint_eq_projModelPoint_iff_of_apply_eq rfl).mpr
        ⟨RingHom.id_comp g, rfl⟩
    · exact (Over.w _).trans
        (Over.w ((W.map g).projModelPointsMulEquiv.symm
          (.ofAdd (WeierstrassCurve.Affine.Point.some _ _ hns_W)))).symm

/-- `tateProjSection L` is a multiplicative homomorphism, lifted from `LaurentField (CycloField L)`
by scheme-theoretic dominance. -/
theorem tateProjSection_mul (L : ℕ) [NeZero L] (x y : Multiplicative (ZMod L × ZMod L)) :
    tateProjSection L (x * y) = tateProjSection L x * tateProjSection L y := by
  classical
  let W := tateCurveOverLoc (CycloBase L) L
  let i := algebraMap (CycloBase L) (CycloField L)
  let g := locPowerSeriesToLaurentField i
  let hW : W.map g = TauCeti.tateCurveAt (laurentTateParam (CycloField L) L)
    (norm_laurentTateParam_lt_one (CycloField L) L) := map_tateCurveOverLoc_eq_tateCurveAt i L
  have hg_inj : Function.Injective g :=
    locPowerSeriesToLaurentField_injective (IsFractionRing.injective (CycloBase L) (CycloField L))
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom g)) :=
    (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).mpr hg_inj
  have hcast_add : ∀ {V₁ V₂ : WeierstrassCurve (LaurentField (CycloField L))} (h : V₁ = V₂)
      (P Q : V₁.toAffine.Point),
      cast (congrArg (fun V : WeierstrassCurve (LaurentField (CycloField L)) ↦ V.toAffine.Point) h)
        (P + Q) =
      cast (congrArg (fun V : WeierstrassCurve (LaurentField (CycloField L)) ↦ V.toAffine.Point) h)
        P +
      cast (congrArg (fun V : WeierstrassCurve (LaurentField (CycloField L)) ↦ V.toAffine.Point) h)
        Q := by
    rintro _ _ rfl P Q; rfl
  have hpb : projModelPullbackPointsHom W g (tateProjSection L (x * y)) =
      projModelPullbackPointsHom W g (tateProjSection L x * tateProjSection L y) := by
    rw [map_mul, projModelPullbackPointsHom_tateProjSection L (x * y),
      projModelPullbackPointsHom_tateProjSection L x,
      projModelPullbackPointsHom_tateProjSection L y, ← map_mul, ← ofAdd_add, ← hcast_add hW.symm,
      map_mul, TauCeti.tateUniformization_mul]
  ext1
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom g))
    W.projModelOver ?_ ?_
  · exact (Over.w (tateProjSection L (x * y))).trans
      (Over.w (tateProjSection L x * tateProjSection L y)).symm
  · rw [← projModelPullbackPointsHom_comp_baseChange W g,
      ← projModelPullbackPointsHom_comp_baseChange W g, hpb]

/-- The global `L`-torsion homomorphism
`(ℤ/Lℤ)² →* (tateCurveOverLoc (CycloBase L) L).toEllipticCurveGeom(Spec (PowerSeriesLoc D))`. -/
noncomputable def tateTorsionHom (L : ℕ) [NeZero L] :
    Multiplicative (ZMod L × ZMod L) →*
      (𝟙_ (Over (Spec (.of (PowerSeriesLoc (CycloBase L))))) ⟶
        Over.mk (tateCurveOverLoc (CycloBase L) L).toEllipticCurveGeom.structureMap) where
  toFun x :=
    tateProjSection L x ≫ (tateCurveOverLoc (CycloBase L) L).toEllipticCurveGeomOverIso.inv
  map_one' := by
    rw [tateProjSection_one]
    exact map_one (IsMonHom.monoidHom
      (tateCurveOverLoc (CycloBase L) L).toEllipticCurveGeomOverIso.inv _)
  map_mul' x y := by
    rw [tateProjSection_mul]
    exact map_mul (IsMonHom.monoidHom
      (tateCurveOverLoc (CycloBase L) L).toEllipticCurveGeomOverIso.inv _) _ _

theorem tateTorsionHom_left_comp_iso_hom (L : ℕ) [NeZero L] {a b : ZMod L} (hab : (a, b) ≠ 0) :
    (tateTorsionHom L (.ofAdd (a, b))).left ≫
        (tateCurveOverLoc (CycloBase L) L).toEllipticCurveGeomIso.hom =
      (tateCurveOverLoc (CycloBase L) L).projModelAffinePoint (tateCoord_equation L a b hab) := by
  rw [tateTorsionHom, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, Category.assoc,
    WeierstrassCurve.toEllipticCurveGeomOverIso_inv_left, Iso.inv_hom_id, Category.comp_id,
    tateProjSection_of_ne_zero L hab]

/-- Pairs `(a, b) ∈ (ℤ/Lℤ)²` of exact additive order `L`. -/
abbrev ExactOrderPair (L : ℕ) : Type :=
  {p : ZMod L × ZMod L // addOrderOf p = L}

/-- Every `p : ExactOrderPair L` gives a section of naive exact order `L` on
`tateCurveOverLoc (CycloBase L) L` over `Spec (PowerSeriesLoc (CycloBase L))`. -/
theorem isOfNaiveExactOrder_tateTorsionHom (L : ℕ) [NeZero L] (p : ExactOrderPair L) :
    (tateCurveOverLoc (CycloBase L) L).toEllipticCurveGeom.IsOfNaiveExactOrder
      (tateTorsionHom L (.ofAdd p.1)) L := by
  let W := tateCurveOverLoc (CycloBase L) L
  rw [EllipticCurveGeom.isOfNaiveExactOrder_iff]
  refine ⟨?_, fun d hd hdL ↦ ?_⟩
  · have hLp : L • p.1 = 0 := by
      have h := addOrderOf_nsmul_eq_zero p.1
      rwa [p.2] at h
    rw [← map_pow, ← ofAdd_nsmul, hLp, ofAdd_zero, map_one]
  · rw [EllipticCurveGeom.isEmpty_equalizer_one_iff]
    intro s heq
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
    have hd_lt : d < L := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos L) hd) hdL
    have hdp_ne : d • p.1 ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hd_pos.ne' (p.2.symm ▸ hd_lt)
    have hpow : (tateTorsionHom L (.ofAdd p.1) ^ d).left ≫ W.toEllipticCurveGeomIso.hom =
        W.projModelAffinePoint (tateCoord_equation L (d • p.1).1 (d • p.1).2 hdp_ne) := by
      rw [← map_pow, ← ofAdd_nsmul]
      exact tateTorsionHom_left_comp_iso_hom L hdp_ne
    have h1 := congrArg W.toEllipticCurveGeomIso.hom heq
    rw [← Scheme.Hom.comp_apply, hpow, ← Scheme.Hom.comp_apply,
      WeierstrassCurve.zero_toEllipticCurveGeomIso_hom] at h1
    exact ((W.ne_projModelZero_iff_mem_basicOpen
      (W.projModelAffinePoint_projModelOver _) s).mpr
      (W.projModelAffinePoint_mem_basicOpen _ s)) h1

/-- Base change of `tateTorsionHom L` along any ring homomorphism `ψ : PowerSeriesLoc D →+* Ω`
into any ring `Ω`. -/
noncomputable def tateTorsionHomBaseChange (L : ℕ) [NeZero L] {Ω : Type} [CommRing Ω]
    (ψ : PowerSeriesLoc (CycloBase L) →+* Ω) :
    Multiplicative (ZMod L × ZMod L) →*
      (𝟙_ (Over (Spec (.of Ω))) ⟶
        Over.mk ((tateCurveOverLoc (CycloBase L) L).map ψ).toEllipticCurveGeom.structureMap) where
  toFun x :=
    projModelPullbackPointsHom (tateCurveOverLoc (CycloBase L) L) ψ (tateProjSection L x) ≫
      ((tateCurveOverLoc (CycloBase L) L).map ψ).toEllipticCurveGeomOverIso.inv
  map_one' := by
    rw [tateProjSection_one, map_one]
    exact map_one (IsMonHom.monoidHom
      ((tateCurveOverLoc (CycloBase L) L).map ψ).toEllipticCurveGeomOverIso.inv _)
  map_mul' x y := by
    rw [tateProjSection_mul, map_mul]
    exact map_mul (IsMonHom.monoidHom
      ((tateCurveOverLoc (CycloBase L) L).map ψ).toEllipticCurveGeomOverIso.inv _) _ _

/-- On nonzero `(a, b)`, `tateTorsionHomBaseChange L ψ` is the mapped affine point. -/
theorem tateTorsionHomBaseChange_left_comp_iso_hom (L : ℕ) [NeZero L] {Ω : Type} [CommRing Ω]
    (ψ : PowerSeriesLoc (CycloBase L) →+* Ω) {a b : ZMod L} (hab : (a, b) ≠ 0) :
    (tateTorsionHomBaseChange L ψ (.ofAdd (a, b))).left ≫
        ((tateCurveOverLoc (CycloBase L) L).map ψ).toEllipticCurveGeomIso.hom =
      ((tateCurveOverLoc (CycloBase L) L).map ψ).projModelAffinePoint
        ((tateCoord_equation L a b hab).map ψ) := by
  let W := tateCurveOverLoc (CycloBase L) L
  rw [tateTorsionHomBaseChange, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, Category.assoc,
    WeierstrassCurve.toEllipticCurveGeomOverIso_inv_left, Iso.inv_hom_id, Category.comp_id]
  apply (W.isPullback_projModelBaseChange ψ).hom_ext
  · rw [projModelPullbackPointsHom_comp_baseChange, tateProjSection_of_ne_zero L hab,
      WeierstrassCurve.projModelAffinePoint_projModelBaseChange]
  · exact (Over.w _).trans (WeierstrassCurve.projModelAffinePoint_projModelOver _).symm

/-- Over any field `Ω` (of arbitrary characteristic), `tateTorsionHomBaseChange L ψ` is
injective. -/
theorem tateTorsionHomBaseChange_injective (L : ℕ) [NeZero L] {Ω : Type} [Field Ω]
    (ψ : PowerSeriesLoc (CycloBase L) →+* Ω) :
    Function.Injective (tateTorsionHomBaseChange L ψ) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hx1
  have hab : x.toAdd ≠ 0 := fun h ↦ hx1 (Multiplicative.toAdd.injective h)
  let Wψ := (tateCurveOverLoc (CycloBase L) L).map ψ
  have hpt : (tateTorsionHomBaseChange L ψ x).left ≫ Wψ.toEllipticCurveGeomIso.hom =
      Wψ.projModelAffinePoint ((tateCoord_equation L x.toAdd.1 x.toAdd.2 hab).map ψ) :=
    tateTorsionHomBaseChange_left_comp_iso_hom L ψ hab
  have h1 := congrArg (fun f : 𝟙_ (Over (Spec (.of Ω))) ⟶
      Over.mk Wψ.toEllipticCurveGeom.structureMap ↦ f.left ≫ Wψ.toEllipticCurveGeomIso.hom) hx
  rw [hpt, EllipticCurveGeom.hom_one_left, Over.tensorUnit_hom, Category.assoc,
    WeierstrassCurve.zero_toEllipticCurveGeomIso_hom] at h1
  have h1' : Wψ.projModelAffinePoint ((tateCoord_equation L x.toAdd.1 x.toAdd.2 hab).map ψ) =
      𝟙 (Spec (.of Ω)) ≫ Wψ.projModelZero := h1
  rw [Category.id_comp] at h1'
  let s : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  exact ((Wψ.ne_projModelZero_iff_mem_basicOpen (Wψ.projModelAffinePoint_projModelOver _) s).mpr
    (Wψ.projModelAffinePoint_mem_basicOpen _ s))
    (congrArg (fun f : Spec (.of Ω) ⟶ Wψ.projModel ↦ f s) h1')

end GlobalTorsionHom

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

end
