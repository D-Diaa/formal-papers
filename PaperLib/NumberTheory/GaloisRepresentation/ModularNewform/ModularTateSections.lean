module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularTateSplitting
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Equalizer
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Tate Torsion Sections and Complete Étale Splitting of `Y₁(L)` over `S_L`

Building on `ModularTateSplitting`, over any integral domain `R` containing a primitive `L`-th root
of unity `ζ` with `4 ≤ L` and `IsUnit (L : R)`, this module constructs:

1. **Formal `L`-torsion points `(tatePointX, tatePointY)` in `R⟦X⟧ × R⟦X⟧`** on `tateCurvePS R L`
   for every `p : TateIndex L`, matching `TauCeti.tateUniformizationHom` under `tateLaurentToAbs R`.
2. **Naive exact order `L` over `S_L := TateLaurentRing R`**: proved via scheme-theoretic dominance
   (`TauCeti.ext_of_isSchemeTheoreticallyDominant`) for `P ^ L = 1` and clopenness of torsion
   equalizers (`EllipticCurveGeom.isClopen_range_equalizer_ι_left_of_mulBy_eq_one`) on the
   connected spectrum `Spec S_L`.
3. **Complete splitting `exists_y1CoordRing_tensor_tateLaurent_equiv`** (in
   `ModularTateEquivariance`): `S_L ⊗[R[X]] Y1CoordRing R L ≃ₐ[S_L] (TateIndex L → S_L)` via
   `bijective_pi_of_finiteEtale_sections`, with `Multiplicative (ZMod L)` shear equivariance.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*, in *Elliptic curves, modular forms,
  & Fermat's last theorem*, International Press (1995), 162–184.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  Polynomial PowerSeries TensorProduct
open scoped MonObj
open TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularTateSections

universe u

/-! ### 1. Formal `L`-Torsion Points on `tateCurvePS R L` and Analytic Matching -/

section FormalTorsionPoints

variable {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]

/-- If `(a, 0) ∈ (ZMod L)²` has exact order `L`, then `L` does not divide `a.val` and
`1 - ζ ^ a.val` is a unit in `R` whenever `IsUnit (L : R)` and `IsPrimitiveRoot ζ L`. -/
private theorem isUnit_one_sub_zeta_of_snd_eq_zero {ζ : R} (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L) {p : TateIndex L} (hb : p.1.2 = 0) :
    IsUnit (1 - ζ ^ p.1.1.val) := by
  refine isUnit_one_sub_pow_of_isPrimitiveRoot (Nat.pos_of_ne_zero (NeZero.ne L)) hLR hζ ?_
  intro hdvd
  have ha0 : p.1.1 = 0 := by
    rw [← ZMod.natCast_zmod_val p.1.1, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hp0 : p.1 = 0 := Prod.ext ha0 hb
  have hord : addOrderOf p.1 = 1 := by rw [hp0, addOrderOf_zero]
  have _h1 : (1 : ℕ) = L := hord.symm.trans p.order_eq
  have hlt := p.lex_lt
  rw [hp0, neg_zero] at hlt
  rcases hlt with h | ⟨-, h⟩ <;> exact (lt_irrefl _ h)

/-- Helper: if `p.1.2 ≠ 0`, then `0 < p.1.2.val` and `0 < L - p.1.2.val`. -/
private theorem pos_val_and_sub_of_snd_ne_zero {p : TateIndex L} (hb : p.1.2 ≠ 0) :
    0 < p.1.2.val ∧ 0 < L - p.1.2.val := by
  have hlt : p.1.2.val < L := ZMod.val_lt p.1.2
  have hpos : 0 < p.1.2.val := by
    by_contra h0
    have hz : p.1.2.val = 0 := by omega
    exact hb ((ZMod.val_eq_zero p.1.2).mp hz)
  exact ⟨hpos, by omega⟩

omit [IsDomain R] in
theorem zeta_pow_val_add_neg_val {ζ : R} (hζ : IsPrimitiveRoot ζ L) (a : ZMod L) :
    ζ ^ a.val * ζ ^ (-a).val = 1 := by
  rw [← pow_add]
  by_cases ha : a = 0
  · subst ha; simp
  · have : NeZero a := ⟨ha⟩
    rw [ZMod.val_neg_of_ne_zero a, Nat.add_sub_of_le (ZMod.val_lt a).le, hζ.pow_eq_one]

/-- Formal `x`-coordinate in `R⟦X⟧` of the `L`-torsion point indexed by `p : TateIndex L`
on `tateCurvePS R L`. -/
noncomputable def tatePointX (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) : R⟦X⟧ :=
  if hb : p.1.2 = 0 then
    let u := (isUnit_one_sub_zeta_of_snd_eq_zero hLR hζ hb).unit
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ L
    have hbp : PowerSeries.constantCoeff bp = 0 := by
      simp [bp, NeZero.ne L]
    PowerSeries.C ((u⁻¹ : Rˣ) : R) ^ 2 * clearedSubst (ζ ^ p.1.1.val) hbp TauCeti.tateClearedX
  else
    let hpos := pos_val_and_sub_of_snd_ne_zero hb
    let ap : R⟦X⟧ := PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val)
    have hap : PowerSeries.constantCoeff ap = 0 := by simp [ap, hpos.1.ne']
    have hbp : PowerSeries.constantCoeff bp = 0 := by simp [bp, hpos.2.ne']
    bivariateSubst hap hbp (TauCeti.tateFormalX R)

/-- Formal `y`-coordinate in `R⟦X⟧` of the `L`-torsion point indexed by `p : TateIndex L`
on `tateCurvePS R L`. -/
noncomputable def tatePointY (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) : R⟦X⟧ :=
  if hb : p.1.2 = 0 then
    let u := (isUnit_one_sub_zeta_of_snd_eq_zero hLR hζ hb).unit
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ L
    have hbp : PowerSeries.constantCoeff bp = 0 := by
      simp [bp, NeZero.ne L]
    PowerSeries.C ((u⁻¹ : Rˣ) : R) ^ 3 * clearedSubst (ζ ^ p.1.1.val) hbp TauCeti.tateClearedY
  else
    let hpos := pos_val_and_sub_of_snd_ne_zero hb
    let ap : R⟦X⟧ := PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val)
    have hap : PowerSeries.constantCoeff ap = 0 := by simp [ap, hpos.1.ne']
    have hbp : PowerSeries.constantCoeff bp = 0 := by simp [bp, hpos.2.ne']
    bivariateSubst hap hbp (TauCeti.tateFormalY R)

/-- Every formal point `(tatePointX, tatePointY)` satisfies the Weierstrass equation of
`tateCurvePS R L` over `R⟦X⟧`. -/
theorem equation_tatePoint (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) :
    (tateCurvePS R L).toAffine.Equation (tatePointX ζ hLR hζ p) (tatePointY ζ hLR hζ p) := by
  classical
  by_cases hb : p.1.2 = 0
  · simp only [tatePointX, tatePointY, hb, ↓reduceDIte]
    let u := (isUnit_one_sub_zeta_of_snd_eq_zero hLR hζ hb).unit
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ L
    have hbp : PowerSeries.constantCoeff bp = 0 := by simp [bp, NeZero.ne L]
    have hprod : PowerSeries.C (ζ ^ p.1.1.val) * bp = (PowerSeries.X : R⟦X⟧) ^ L := by
      dsimp only [bp]
      rw [← mul_assoc, ← map_mul, zeta_pow_val_add_neg_val hζ p.1.1, map_one, one_mul]
    have hparam : ∀ f : ℤ⟦X⟧,
        clearedSubst (ζ ^ p.1.1.val) hbp (TauCeti.tateClearedParamHom f) = tateQMap R L f := by
      intro f
      rw [clearedSubst_tateClearedParamHom, hprod, tateQMap_apply]
    have heq := congrArg (clearedSubst (ζ ^ p.1.1.val) hbp) TauCeti.tateClearedY_sq_add_mul_eq
    simp only [map_add, map_mul, map_pow, hparam] at heq
    have hc1sub : clearedSubst (ζ ^ p.1.1.val) hbp (PowerSeries.C (1 - Polynomial.X)) =
        PowerSeries.C (u : R) := by
      rw [clearedSubst_C, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
      rfl
    rw [hc1sub] at heq
    have hu_inv : PowerSeries.C ((u⁻¹ : Rˣ) : R) * PowerSeries.C (u : R) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [tateCurvePS_a₁, tateCurvePS_a₂, tateCurvePS_a₃, tateCurvePS_a₄, tateCurvePS_a₆]
    set Xc := clearedSubst (ζ ^ p.1.1.val) hbp TauCeti.tateClearedX
    set Yc := clearedSubst (ζ ^ p.1.1.val) hbp TauCeti.tateClearedY
    set ui : R⟦X⟧ := PowerSeries.C ((u⁻¹ : Rˣ) : R)
    set uc : R⟦X⟧ := PowerSeries.C (u : R)
    set a4 := tateQMap R L TauCeti.tateCurve.a₄
    set a6 := tateQMap R L TauCeti.tateCurve.a₆
    have hmul6 := congrArg (fun z ↦ ui ^ 6 * z) heq
    have h1 : ui ^ 6 * (uc * Xc * Yc) = (ui ^ 2 * Xc) * (ui ^ 3 * Yc) := by
      calc ui ^ 6 * (uc * Xc * Yc) = (ui * uc) * (ui ^ 2 * Xc) * (ui ^ 3 * Yc) := by ring
        _ = (ui ^ 2 * Xc) * (ui ^ 3 * Yc) := by rw [hu_inv, one_mul]
    have h2 : ui ^ 6 * (uc ^ 4 * a4 * Xc) = a4 * (ui ^ 2 * Xc) := by
      calc ui ^ 6 * (uc ^ 4 * a4 * Xc) = (ui * uc) ^ 4 * (a4 * (ui ^ 2 * Xc)) := by ring
        _ = a4 * (ui ^ 2 * Xc) := by rw [hu_inv, one_pow, one_mul]
    have h3 : ui ^ 6 * (uc ^ 6 * a6) = a6 := by
      calc ui ^ 6 * (uc ^ 6 * a6) = (ui * uc) ^ 6 * a6 := by ring
        _ = a6 := by rw [hu_inv, one_pow, one_mul]
    linear_combination hmul6 - h1 + h2 + h3
  · simp only [tatePointX, tatePointY, hb, ↓reduceDIte]
    let hpos := pos_val_and_sub_of_snd_ne_zero hb
    let ap : R⟦X⟧ := PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val)
    have hap : PowerSeries.constantCoeff ap = 0 := by simp [ap, hpos.1.ne']
    have hbp : PowerSeries.constantCoeff bp = 0 := by simp [bp, hpos.2.ne']
    have hprod : ap * bp = (PowerSeries.X : R⟦X⟧) ^ L := by
      dsimp only [ap, bp]
      calc (PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val) *
            (PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val))
          = PowerSeries.C (ζ ^ p.1.1.val * ζ ^ (-p.1.1).val) *
              PowerSeries.X ^ (p.1.2.val + (L - p.1.2.val)) := by
            rw [map_mul, pow_add]; ring
        _ = PowerSeries.X ^ L := by
            rw [zeta_pow_val_add_neg_val hζ p.1.1, map_one, one_mul,
              Nat.add_sub_of_le (ZMod.val_lt p.1.2).le]
    have hcomp : (bivariateSubst hap hbp).comp (TauCeti.tateParamHom R) = tateQMap R L := by
      ext f
      rw [RingHom.comp_apply, bivariateSubst_comp_tateParamHom, hprod, tateQMap_apply]
    have heq := (TauCeti.equation_tateFormalX_tateFormalY R).map (bivariateSubst hap hbp)
    dsimp only [WeierstrassCurve.Affine.map] at heq
    rw [WeierstrassCurve.map_map, hcomp] at heq
    exact heq

/-- The analytic Tate parameter `u_{a, b} = ι(C(ζ^a) * X^b)` as a unit of
`WithAbs (laurentAbs (FractionRing R))`. -/
noncomputable def tateParamOfPair (ζ : R) (hζ : IsPrimitiveRoot ζ L) (p : ZMod L × ZMod L) :
    (WithAbs (laurentAbs (FractionRing R)))ˣ :=
  Units.mk0
    (powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
      (PowerSeries.C (ζ ^ p.1.val) * PowerSeries.X ^ p.2.val))
    (fun h0 ↦ by
      have hζne : algebraMap R (FractionRing R) (ζ ^ p.1.val) ≠ 0 := by
        intro hz
        have hz0 : ζ ^ p.1.val = 0 :=
          IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero _).symm)
        have h1 : (1 : R) = 0 := by
          have := zeta_pow_val_add_neg_val hζ p.1
          rw [hz0, zero_mul] at this
          exact this.symm
        exact one_ne_zero h1
      have hnorm : ‖powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
          (PowerSeries.C (ζ ^ p.1.val) * PowerSeries.X ^ p.2.val)‖ =
          (2 : ℝ) ^ (-(p.2.val : ℤ)) := by
        rw [map_mul, norm_mul, norm_powerSeriesToLaurentAbs_C_of_ne_zero _ hζne, one_mul,
          norm_powerSeriesToLaurentAbs_X_pow]
      rw [h0, norm_zero] at hnorm
      exact (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(p.2.val : ℤ))).ne hnorm)

theorem norm_tateParamOfPair (ζ : R) (hζ : IsPrimitiveRoot ζ L) (p : ZMod L × ZMod L) :
    ‖(tateParamOfPair ζ hζ p : WithAbs (laurentAbs (FractionRing R)))‖ =
      (2 : ℝ) ^ (-(p.2.val : ℤ)) := by
  have hζne : algebraMap R (FractionRing R) (ζ ^ p.1.val) ≠ 0 := by
    intro hz
    have hz0 : ζ ^ p.1.val = 0 :=
      IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero _).symm)
    have h1 : (1 : R) = 0 := by
      have := zeta_pow_val_add_neg_val hζ p.1
      rw [hz0, zero_mul] at this
      exact this.symm
    exact one_ne_zero h1
  change ‖powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
    (PowerSeries.C (ζ ^ p.1.val) * PowerSeries.X ^ p.2.val)‖ = _
  rw [map_mul, norm_mul, norm_powerSeriesToLaurentAbs_C_of_ne_zero _ hζne, one_mul,
    norm_powerSeriesToLaurentAbs_X_pow]

/-- Scoped normality instance for `Subgroup.zpowers (tateParamAbs R L)`. -/
scoped instance instNormalZpowersTateParamAbs :
    (Subgroup.zpowers (tateParamAbs R L)).Normal :=
  ⟨fun _ hn g ↦ by rwa [mul_comm g, mul_inv_cancel_right]⟩

/-- Scoped `CommGroup` instance on the Tate quotient keeping typeclass depth shallow. -/
noncomputable scoped instance instCommGroupTateParamQuot :
    CommGroup ((WithAbs (laurentAbs (FractionRing R)))ˣ ⧸
      Subgroup.zpowers (tateParamAbs R L)) :=
  let _ : CommGroup (WithAbs (laurentAbs (FractionRing R)))ˣ := inferInstance
  QuotientGroup.Quotient.commGroup _

/-- The map `(a, b) ↦ [u_{a, b}] ∈ Λˣ ⧸ q_Λ^ℤ` is an injective group homomorphism from
`Multiplicative (ZMod L × ZMod L)` into the `L`-torsion of `Λˣ ⧸ q_Λ^ℤ`. -/
noncomputable def tateParamQuotHom (ζ : R) (hζ : IsPrimitiveRoot ζ L) :
    Multiplicative (ZMod L × ZMod L) →*
      (WithAbs (laurentAbs (FractionRing R)))ˣ ⧸ Subgroup.zpowers (tateParamAbs R L) where
  toFun p := QuotientGroup.mk (tateParamOfPair ζ hζ p.toAdd)
  map_one' := by
    apply (QuotientGroup.eq_one_iff _).mpr
    have h1 : tateParamOfPair ζ hζ (0, 0) = 1 := by
      apply Units.ext
      change powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
        (PowerSeries.C (ζ ^ (0 : ZMod L).val) * PowerSeries.X ^ (0 : ZMod L).val) = 1
      simp
    change tateParamOfPair ζ hζ (0, 0) ∈ _
    rw [h1]
    exact Subgroup.one_mem _
  map_mul' p q := by
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hζ_pow : ∀ x y : ZMod L, ζ ^ x.val * ζ ^ y.val = ζ ^ (x + y).val := by
      intro x y
      rw [← pow_add, ZMod.val_add]
      conv_lhs => rw [← Nat.div_add_mod (x.val + y.val) L]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hdiv : (p.toAdd.2.val + q.toAdd.2.val) =
        L * ((p.toAdd.2.val + q.toAdd.2.val) / L) + (p.toAdd.2 + q.toAdd.2).val := by
      rw [ZMod.val_add]
      exact (Nat.div_add_mod _ _).symm
    refine ⟨(((p.toAdd.2.val + q.toAdd.2.val) / L : ℕ) : ℤ), ?_⟩
    dsimp only
    rw [zpow_natCast, _root_.eq_inv_mul_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, coe_tateParamAbs]
    change powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
        (PowerSeries.C (ζ ^ (p.toAdd.1 + q.toAdd.1).val) *
          PowerSeries.X ^ (p.toAdd.2 + q.toAdd.2).val) *
        (powerSeriesToLaurentAbs (algebraMap R (FractionRing R)) (PowerSeries.X ^ L)) ^
          ((p.toAdd.2.val + q.toAdd.2.val) / L) =
      powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
        (PowerSeries.C (ζ ^ p.toAdd.1.val) * PowerSeries.X ^ p.toAdd.2.val) *
      powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
        (PowerSeries.C (ζ ^ q.toAdd.1.val) * PowerSeries.X ^ q.toAdd.2.val)
    rw [← map_pow, ← map_mul, ← map_mul]
    congr 1
    rw [← pow_mul, mul_assoc, ← pow_add, add_comm (p.toAdd.2 + q.toAdd.2).val, ← hdiv, pow_add,
      ← hζ_pow, map_mul]
    ring

theorem tateParamQuotHom_apply (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (p : Multiplicative (ZMod L × ZMod L)) :
    tateParamQuotHom ζ hζ p = QuotientGroup.mk (tateParamOfPair ζ hζ p.toAdd) := by rfl

theorem tateParamQuotHom_injective (ζ : R) (hζ : IsPrimitiveRoot ζ L) :
    Function.Injective (tateParamQuotHom ζ hζ) := by
  rw [injective_iff_map_eq_one]
  intro p hp
  obtain ⟨m, hm⟩ := (QuotientGroup.eq_one_iff _).mp hp
  have hnorm := congrArg (fun u : (WithAbs (laurentAbs (FractionRing R)))ˣ ↦
    ‖(u : WithAbs (laurentAbs (FractionRing R)))‖) hm
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_tateParamAbs, norm_tateParamOfPair,
    ← zpow_mul] at hnorm
  have hpow_inj : -(L : ℤ) * m = -(p.toAdd.2.val : ℤ) := by
    have hlog := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hnorm
    exact hlog
  have hb_lt : p.toAdd.2.val < L := ZMod.val_lt p.toAdd.2
  have hLm : (L : ℤ) * m = (p.toAdd.2.val : ℤ) := by linarith
  have hm0 : m = 0 := by
    have _h1 : (0 : ℤ) ≤ (L : ℤ) * m := by linarith [Int.natCast_nonneg p.toAdd.2.val]
    have _h2 : (L : ℤ) * m < (L : ℤ) := by
      have : (p.toAdd.2.val : ℤ) < (L : ℤ) := by exact_mod_cast hb_lt
      linarith
    have _hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    nlinarith
  have hb0_val : p.toAdd.2.val = 0 := by
    have : (p.toAdd.2.val : ℤ) = 0 := by rw [hm0, mul_zero] at hLm; exact hLm.symm
    exact_mod_cast this
  have hb0 : p.toAdd.2 = 0 := (ZMod.val_eq_zero p.toAdd.2).mp hb0_val
  dsimp only at hm
  rw [hm0, zpow_zero] at hm
  have hu1 : powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
      (PowerSeries.C (ζ ^ p.toAdd.1.val)) = 1 := by
    have hval := congrArg Units.val hm
    change 1 = powerSeriesToLaurentAbs (algebraMap R (FractionRing R))
      (PowerSeries.C (ζ ^ p.toAdd.1.val) * PowerSeries.X ^ p.toAdd.2.val) at hval
    rw [hb0_val, pow_zero, mul_one] at hval
    exact hval.symm
  have hC1 : PowerSeries.C (ζ ^ p.toAdd.1.val) = (1 : R⟦X⟧) :=
    powerSeriesToLaurentAbs_injective (IsFractionRing.injective R (FractionRing R))
      (hu1.trans (map_one _).symm)
  have hζ1 : ζ ^ p.toAdd.1.val = 1 := by
    have := congrArg PowerSeries.constantCoeff hC1
    simpa using this
  have ha_dvd : L ∣ p.toAdd.1.val := (hζ.pow_eq_one_iff_dvd p.toAdd.1.val).mp hζ1
  have ha0 : p.toAdd.1 = 0 := by
    rw [← ZMod.natCast_zmod_val p.toAdd.1, ZMod.natCast_eq_zero_iff]
    exact ha_dvd
  exact Multiplicative.toAdd.injective (Prod.ext ha0 hb0)

/-- Under `powerSeriesToLaurentAbs`, the formal coordinates `(tatePointX, tatePointY)` agree with
`TauCeti.tateUniformizationX` and `TauCeti.tateUniformizationY` at `tateParamOfPair ζ hζ p.1`. -/
theorem tatePoint_toAbs (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) :
    powerSeriesToLaurentAbs (algebraMap R (FractionRing R)) (tatePointX ζ hLR hζ p) =
      TauCeti.tateUniformizationX (tateParamAbs R L) (tateParamOfPair ζ hζ p.1) ∧
    powerSeriesToLaurentAbs (algebraMap R (FractionRing R)) (tatePointY ζ hLR hζ p) =
      TauCeti.tateUniformizationY (tateParamAbs R L) (tateParamOfPair ζ hζ p.1) := by
  classical
  set φ := algebraMap R (FractionRing R)
  by_cases hb : p.1.2 = 0
  · simp only [tatePointX, tatePointY, hb, ↓reduceDIte]
    let uR := (isUnit_one_sub_zeta_of_snd_eq_zero hLR hζ hb).unit
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ L
    have hbp : PowerSeries.constantCoeff bp = 0 := by simp [bp, NeZero.ne L]
    have hζne : φ (ζ ^ p.1.1.val) ≠ 0 := by
      intro hz
      have hz0 : ζ ^ p.1.1.val = 0 :=
        IsFractionRing.injective R (FractionRing R) (hz.trans (map_zero _).symm)
      have h1 : (1 : R) = 0 := by
        have := zeta_pow_val_add_neg_val hζ p.1.1
        rw [hz0, zero_mul] at this
        exact this.symm
      exact one_ne_zero h1
    have hζne1 : φ (ζ ^ p.1.1.val) ≠ 1 := by
      intro h1
      have hR1 : ζ ^ p.1.1.val = 1 :=
        IsFractionRing.injective R (FractionRing R) (h1.trans (map_one _).symm)
      have hu0 : (uR : R) = 0 := by
        change 1 - ζ ^ p.1.1.val = 0
        rw [hR1, sub_self]
      exact uR.ne_zero hu0
    have hbp0 : powerSeriesToLaurentAbs φ bp ≠ 0 := by
      intro hz
      have hbp_eq : bp = 0 :=
        powerSeriesToLaurentAbs_injective (IsFractionRing.injective R (FractionRing R))
          (hz.trans (map_zero _).symm)
      have hprod : PowerSeries.C (ζ ^ p.1.1.val) * bp = (PowerSeries.X : R⟦X⟧) ^ L := by
        dsimp only [bp]
        rw [← mul_assoc, ← map_mul, zeta_pow_val_add_neg_val hζ p.1.1, map_one, one_mul]
      rw [hbp_eq, mul_zero] at hprod
      have hc := congrArg (PowerSeries.coeff L) hprod
      simp at hc
    have hX := powerSeriesToLaurentAbs_clearedSubst_tateClearedX φ hbp hζne hζne1 hbp0
    have hY := powerSeriesToLaurentAbs_clearedSubst_tateClearedY φ hbp hζne hζne1 hbp0
    have hζΛ : powerSeriesToLaurentAbs φ (PowerSeries.C (ζ ^ p.1.1.val)) ≠ 0 := by
      intro hz
      have hn := norm_powerSeriesToLaurentAbs_C_of_ne_zero φ hζne
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    let uΛ : (WithAbs (laurentAbs (FractionRing R)))ˣ :=
      Units.mk0 (powerSeriesToLaurentAbs φ (PowerSeries.C (ζ ^ p.1.1.val))) hζΛ
    let qΛ : (WithAbs (laurentAbs (FractionRing R)))ˣ :=
      uΛ * Units.mk0 (powerSeriesToLaurentAbs φ bp) hbp0
    have hu_eq : uΛ = tateParamOfPair ζ hζ p.1 := by
      apply Units.ext
      change powerSeriesToLaurentAbs φ (PowerSeries.C (ζ ^ p.1.1.val)) =
        powerSeriesToLaurentAbs φ (PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val)
      rw [hb, ZMod.val_zero, pow_zero, mul_one]
    have hq_eq : qΛ = tateParamAbs R L := by
      apply Units.ext
      rw [Units.val_mul, coe_tateParamAbs]
      change powerSeriesToLaurentAbs φ (PowerSeries.C (ζ ^ p.1.1.val)) *
          powerSeriesToLaurentAbs φ bp =
        powerSeriesToLaurentAbs φ ((PowerSeries.X : R⟦X⟧) ^ L)
      rw [← map_mul]
      congr 1
      dsimp only [bp]
      rw [← mul_assoc, ← map_mul, zeta_pow_val_add_neg_val hζ p.1.1, map_one, one_mul]
    have hmul_inv : powerSeriesToLaurentAbs φ (PowerSeries.C ((uR⁻¹ : Rˣ) : R)) *
        (1 - (uΛ : WithAbs (laurentAbs (FractionRing R)))) = 1 := by
      have h1 : (1 - (uΛ : WithAbs (laurentAbs (FractionRing R)))) =
          powerSeriesToLaurentAbs φ (PowerSeries.C (uR : R)) := by
        change 1 - powerSeriesToLaurentAbs φ (PowerSeries.C (ζ ^ p.1.1.val)) =
          powerSeriesToLaurentAbs φ (PowerSeries.C (1 - ζ ^ p.1.1.val))
        rw [map_sub, map_one, map_sub, map_one]
      rw [h1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
    constructor
    · rw [map_mul, map_pow, hX, ← mul_assoc, ← mul_pow, hmul_inv, one_pow, one_mul]
      change TauCeti.tateUniformizationX qΛ uΛ =
        TauCeti.tateUniformizationX (tateParamAbs R L) (tateParamOfPair ζ hζ p.1)
      rw [hu_eq, hq_eq]
    · rw [map_mul, map_pow, hY, ← mul_assoc, ← mul_pow, hmul_inv, one_pow, one_mul]
      change TauCeti.tateUniformizationY qΛ uΛ =
        TauCeti.tateUniformizationY (tateParamAbs R L) (tateParamOfPair ζ hζ p.1)
      rw [hu_eq, hq_eq]
  · simp only [tatePointX, tatePointY, hb, ↓reduceDIte]
    let hpos := pos_val_and_sub_of_snd_ne_zero hb
    let ap : R⟦X⟧ := PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val)
    have hap : PowerSeries.constantCoeff ap = 0 := by simp [ap, hpos.1.ne']
    have hbp : PowerSeries.constantCoeff bp = 0 := by simp [bp, hpos.2.ne']
    have hu_eq : (tateParamOfPair ζ hζ p.1 : WithAbs (laurentAbs (FractionRing R))) =
        powerSeriesToLaurentAbs φ ap := rfl
    have hv_ne : powerSeriesToLaurentAbs φ bp ≠ 0 := by
      intro hz
      have hbp_eq : bp = 0 :=
        powerSeriesToLaurentAbs_injective (IsFractionRing.injective R (FractionRing R))
          (hz.trans (map_zero _).symm)
      have hprod : ap * bp = (PowerSeries.X : R⟦X⟧) ^ L := by
        dsimp only [ap, bp]
        calc (PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val) *
              (PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val))
            = PowerSeries.C (ζ ^ p.1.1.val * ζ ^ (-p.1.1).val) *
                PowerSeries.X ^ (p.1.2.val + (L - p.1.2.val)) := by
              rw [map_mul, pow_add]; ring
          _ = PowerSeries.X ^ L := by
              rw [zeta_pow_val_add_neg_val hζ p.1.1, map_one, one_mul,
                Nat.add_sub_of_le (ZMod.val_lt p.1.2).le]
      rw [hbp_eq, mul_zero] at hprod
      have hc := congrArg (PowerSeries.coeff L) hprod
      simp at hc
    let vΛ : (WithAbs (laurentAbs (FractionRing R)))ˣ :=
      Units.mk0 (powerSeriesToLaurentAbs φ bp) hv_ne
    have hv_eq : (vΛ : WithAbs (laurentAbs (FractionRing R))) = powerSeriesToLaurentAbs φ bp := rfl
    have hq_eq : tateParamOfPair ζ hζ p.1 * vΛ = tateParamAbs R L := by
      apply Units.ext
      rw [Units.val_mul, coe_tateParamAbs]
      change powerSeriesToLaurentAbs φ ap * powerSeriesToLaurentAbs φ bp =
        powerSeriesToLaurentAbs φ ((PowerSeries.X : R⟦X⟧) ^ L)
      rw [← map_mul]
      congr 1
      dsimp only [ap, bp]
      calc (PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val) *
            (PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val))
          = PowerSeries.C (ζ ^ p.1.1.val * ζ ^ (-p.1.1).val) *
              PowerSeries.X ^ (p.1.2.val + (L - p.1.2.val)) := by
            rw [map_mul, pow_add]; ring
        _ = PowerSeries.X ^ L := by
            rw [zeta_pow_val_add_neg_val hζ p.1.1, map_one, one_mul,
              Nat.add_sub_of_le (ZMod.val_lt p.1.2).le]
    have hFX : TauCeti.tateFormalX R =
        PowerSeries.map (PowerSeries.map (Int.castRingHom R)) (TauCeti.tateFormalX ℤ) :=
      (TauCeti.map_map_tateFormalX (Int.castRingHom R)).symm
    have hFY : TauCeti.tateFormalY R =
        PowerSeries.map (PowerSeries.map (Int.castRingHom R)) (TauCeti.tateFormalY ℤ) :=
      (TauCeti.map_map_tateFormalY (Int.castRingHom R)).symm
    constructor
    · rw [hFX, powerSeriesToLaurentAbs_bivariateSubst_eq φ hap hbp]
      have h := TauCeti.evalIntBivariateSeries_tateFormalX (tateParamOfPair ζ hζ p.1) vΛ
        (by rw [hu_eq]; exact norm_powerSeriesToLaurentAbs_lt_one φ hap)
        (norm_powerSeriesToLaurentAbs_lt_one φ hbp)
      rw [hq_eq] at h
      simpa only [hu_eq, hv_eq] using h
    · rw [hFY, powerSeriesToLaurentAbs_bivariateSubst_eq φ hap hbp]
      have h := TauCeti.evalIntBivariateSeries_tateFormalY (tateParamOfPair ζ hζ p.1) vΛ
        (by rw [hu_eq]; exact norm_powerSeriesToLaurentAbs_lt_one φ hap)
        (norm_powerSeriesToLaurentAbs_lt_one φ hbp)
      rw [hq_eq] at h
      simpa only [hu_eq, hv_eq] using h


/-- Rescaling `(tatePointX p, tatePointY p)` by `ζ ^ g.toAdd.val` matches the Tate uniformization
at the sheared parameter `(p.1.1 + g.toAdd * p.1.2, p.1.2)` under `powerSeriesToLaurentAbs`. -/
theorem tatePoint_rescale_toAbs (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) (p : TateIndex L) :
    let φ := algebraMap R (FractionRing R)
    let p' : ZMod L × ZMod L := (p.1.1 + g.toAdd * p.1.2, p.1.2)
    powerSeriesToLaurentAbs φ (PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointX ζ hLR hζ p)) =
      TauCeti.tateUniformizationX (tateParamAbs R L) (tateParamOfPair ζ hζ p') ∧
    powerSeriesToLaurentAbs φ (PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointY ζ hLR hζ p)) =
      TauCeti.tateUniformizationY (tateParamAbs R L) (tateParamOfPair ζ hζ p') := by
  classical
  intro φ p'
  have hζpow : ∀ n : ℕ, ζ ^ (n % L) = ζ ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n L]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hζ_add : ∀ a b : ZMod L, ζ ^ a.val * ζ ^ b.val = ζ ^ (a + b).val := fun a b ↦ by
    rw [← pow_add, ZMod.val_add]; exact (hζpow (a.val + b.val)).symm
  have hζ_mul : ∀ a b : ZMod L, (ζ ^ a.val) ^ b.val = ζ ^ (a * b).val := fun a b ↦ by
    rw [← pow_mul, ZMod.val_mul]; exact (hζpow (a.val * b.val)).symm
  by_cases hb : p.1.2 = 0
  · have hp'_eq : p' = p.1 := by ext <;> simp [p', hb]
    rw [hp'_eq]
    have hbp_fix : PowerSeries.rescale (ζ ^ g.toAdd.val)
        (PowerSeries.C (ζ ^ (-p.1.1).val) * (PowerSeries.X : R⟦X⟧) ^ L) =
        PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ L := by
      rw [map_mul, rescale_C_eq, map_pow (PowerSeries.rescale _), PowerSeries.rescale_X, mul_pow,
        ← map_pow (PowerSeries.C (R := R)), ← pow_mul, mul_comm g.toAdd.val L, pow_mul,
        hζ.pow_eq_one, one_pow, map_one, one_mul]
    have hcl_congr : ∀ {b₁ b₂ : R⟦X⟧} (h1 : PowerSeries.constantCoeff b₁ = 0)
        (h2 : PowerSeries.constantCoeff b₂ = 0) (F : (Polynomial ℤ)⟦X⟧),
        b₁ = b₂ → clearedSubst (ζ ^ p.1.1.val) h1 F = clearedSubst (ζ ^ p.1.1.val) h2 F := by
      rintro _ _ _ _ _ rfl; rfl
    have hrX : PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointX ζ hLR hζ p) =
        tatePointX ζ hLR hζ p := by
      simp only [tatePointX, hb, ↓reduceDIte]
      rw [map_mul, map_pow, rescale_C_eq]
      congr 1
      refine (rescale_clearedSubst (ζ ^ g.toAdd.val) (ζ ^ p.1.1.val) _ ?_ _).trans
        (hcl_congr _ _ _ hbp_fix)
      rw [hbp_fix]; simp [NeZero.ne L]
    have hrY : PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointY ζ hLR hζ p) =
        tatePointY ζ hLR hζ p := by
      simp only [tatePointY, hb, ↓reduceDIte]
      rw [map_mul, map_pow, rescale_C_eq]
      congr 1
      refine (rescale_clearedSubst (ζ ^ g.toAdd.val) (ζ ^ p.1.1.val) _ ?_ _).trans
        (hcl_congr _ _ _ hbp_fix)
      rw [hbp_fix]; simp [NeZero.ne L]
    rw [hrX, hrY]
    exact tatePoint_toAbs ζ hLR hζ p
  · have hpos := pos_val_and_sub_of_snd_ne_zero hb
    let ap : R⟦X⟧ := PowerSeries.C (ζ ^ p.1.1.val) * PowerSeries.X ^ p.1.2.val
    let bp : R⟦X⟧ := PowerSeries.C (ζ ^ (-p.1.1).val) * PowerSeries.X ^ (L - p.1.2.val)
    let ap' : R⟦X⟧ := PowerSeries.C (ζ ^ p'.1.val) * PowerSeries.X ^ p'.2.val
    let bp' : R⟦X⟧ := PowerSeries.C (ζ ^ (-p'.1).val) * PowerSeries.X ^ (L - p'.2.val)
    have hap : PowerSeries.constantCoeff ap = 0 := by simp [ap, hpos.1.ne']
    have hbp : PowerSeries.constantCoeff bp = 0 := by simp [bp, hpos.2.ne']
    have hap_res : PowerSeries.rescale (ζ ^ g.toAdd.val) ap = ap' := by
      dsimp only [ap, ap', p']
      rw [map_mul, rescale_C_eq, map_pow (PowerSeries.rescale _), PowerSeries.rescale_X, mul_pow,
        ← map_pow (PowerSeries.C (R := R)), ← mul_assoc, ← map_mul, hζ_mul, hζ_add]
    have hbp_res : PowerSeries.rescale (ζ ^ g.toAdd.val) bp = bp' := by
      dsimp only [bp, bp', p']
      rw [map_mul, rescale_C_eq, map_pow (PowerSeries.rescale _), PowerSeries.rescale_X, mul_pow,
        ← map_pow (PowerSeries.C (R := R)), ← mul_assoc, ← map_mul]
      congr 2
      have hLsub : (ζ ^ g.toAdd.val) ^ (L - p.1.2.val) = ζ ^ (-(g.toAdd * p.1.2)).val := by
        have hprod : (ζ ^ g.toAdd.val) ^ (L - p.1.2.val) * (ζ ^ g.toAdd.val) ^ p.1.2.val = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (ZMod.val_lt _).le, ← pow_mul, mul_comm, pow_mul,
            hζ.pow_eq_one, one_pow]
        have hprod2 : ζ ^ (-(g.toAdd * p.1.2)).val * ζ ^ (g.toAdd * p.1.2).val = 1 := by
          rw [mul_comm]; exact zeta_pow_val_add_neg_val hζ (g.toAdd * p.1.2)
        rw [hζ_mul] at hprod
        have hunit : IsUnit (ζ ^ (g.toAdd * p.1.2).val) :=
          IsUnit.of_mul_eq_one (ζ ^ (-(g.toAdd * p.1.2)).val) (zeta_pow_val_add_neg_val hζ _)
        exact hunit.mul_right_cancel (hprod.trans hprod2.symm)
      rw [hLsub, hζ_add]
      congr 1
      rw [neg_add]
    have hap' : PowerSeries.constantCoeff ap' = 0 := by simp [ap', p', hpos.1.ne']
    have hbp' : PowerSeries.constantCoeff bp' = 0 := by simp [bp', p', hpos.2.ne']
    have hbiv_congr : ∀ {a₁ a₂ b₁ b₂ : R⟦X⟧} (ha₁ : PowerSeries.constantCoeff a₁ = 0)
        (hb₁ : PowerSeries.constantCoeff b₁ = 0) (ha₂ : PowerSeries.constantCoeff a₂ = 0)
        (hb₂ : PowerSeries.constantCoeff b₂ = 0) (F : R⟦X⟧⟦X⟧),
        a₁ = a₂ → b₁ = b₂ → bivariateSubst ha₁ hb₁ F = bivariateSubst ha₂ hb₂ F := by
      rintro _ _ _ _ _ _ _ _ _ rfl rfl; rfl
    have hrX : PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointX ζ hLR hζ p) =
        bivariateSubst hap' hbp' (TauCeti.tateFormalX R) := by
      simp only [tatePointX, hb, ↓reduceDIte]
      exact (rescale_bivariateSubst (ζ ^ g.toAdd.val) hap hbp
        (by rw [hap_res]; exact hap') (by rw [hbp_res]; exact hbp')
        (TauCeti.tateFormalX R)).trans (hbiv_congr _ _ _ _ _ hap_res hbp_res)
    have hrY : PowerSeries.rescale (ζ ^ g.toAdd.val) (tatePointY ζ hLR hζ p) =
        bivariateSubst hap' hbp' (TauCeti.tateFormalY R) := by
      simp only [tatePointY, hb, ↓reduceDIte]
      exact (rescale_bivariateSubst (ζ ^ g.toAdd.val) hap hbp
        (by rw [hap_res]; exact hap') (by rw [hbp_res]; exact hbp')
        (TauCeti.tateFormalY R)).trans (hbiv_congr _ _ _ _ _ hap_res hbp_res)
    have hbp'_ne : powerSeriesToLaurentAbs φ bp' ≠ 0 := by
      intro hz
      have hb0 : bp' = 0 := powerSeriesToLaurentAbs_injective
        (IsFractionRing.injective R (FractionRing R)) (hz.trans (map_zero _).symm)
      have hprod : ap' * bp' = (PowerSeries.X : R⟦X⟧) ^ L := by
        dsimp only [ap', bp']
        calc (PowerSeries.C (ζ ^ p'.1.val) * PowerSeries.X ^ p'.2.val) *
              (PowerSeries.C (ζ ^ (-p'.1).val) * PowerSeries.X ^ (L - p'.2.val))
            = PowerSeries.C (ζ ^ p'.1.val * ζ ^ (-p'.1).val) *
                PowerSeries.X ^ (p'.2.val + (L - p'.2.val)) := by
              rw [map_mul, pow_add]; ring
          _ = PowerSeries.X ^ L := by
              rw [zeta_pow_val_add_neg_val hζ p'.1, map_one, one_mul,
                Nat.add_sub_of_le (ZMod.val_lt p'.2).le]
      rw [hb0, mul_zero] at hprod
      have hc := congrArg (PowerSeries.coeff L) hprod
      simp at hc
    let vΛ : (WithAbs (laurentAbs (FractionRing R)))ˣ :=
      Units.mk0 (powerSeriesToLaurentAbs φ bp') hbp'_ne
    have hv_eq : (vΛ : WithAbs (laurentAbs (FractionRing R))) =
        powerSeriesToLaurentAbs φ bp' := rfl
    have hq_eq : tateParamOfPair ζ hζ p' * vΛ = tateParamAbs R L := by
      apply Units.ext
      rw [Units.val_mul, coe_tateParamAbs]
      change powerSeriesToLaurentAbs φ ap' * powerSeriesToLaurentAbs φ bp' =
        powerSeriesToLaurentAbs φ ((PowerSeries.X : R⟦X⟧) ^ L)
      rw [← map_mul]; congr 1
      dsimp only [ap', bp']
      calc (PowerSeries.C (ζ ^ p'.1.val) * PowerSeries.X ^ p'.2.val) *
            (PowerSeries.C (ζ ^ (-p'.1).val) * PowerSeries.X ^ (L - p'.2.val))
          = PowerSeries.C (ζ ^ p'.1.val * ζ ^ (-p'.1).val) *
              PowerSeries.X ^ (p'.2.val + (L - p'.2.val)) := by
            rw [map_mul, pow_add]; ring
        _ = PowerSeries.X ^ L := by
            rw [zeta_pow_val_add_neg_val hζ p'.1, map_one, one_mul,
              Nat.add_sub_of_le (ZMod.val_lt p'.2).le]
    have hFX : TauCeti.tateFormalX R =
        PowerSeries.map (PowerSeries.map (Int.castRingHom R)) (TauCeti.tateFormalX ℤ) :=
      (TauCeti.map_map_tateFormalX (Int.castRingHom R)).symm
    have hFY : TauCeti.tateFormalY R =
        PowerSeries.map (PowerSeries.map (Int.castRingHom R)) (TauCeti.tateFormalY ℤ) :=
      (TauCeti.map_map_tateFormalY (Int.castRingHom R)).symm
    have hu_eq : (tateParamOfPair ζ hζ p' : WithAbs (laurentAbs (FractionRing R))) =
        powerSeriesToLaurentAbs φ ap' := rfl
    constructor
    · rw [hrX, hFX, powerSeriesToLaurentAbs_bivariateSubst_eq φ hap' hbp']
      have h := TauCeti.evalIntBivariateSeries_tateFormalX (tateParamOfPair ζ hζ p') vΛ
        (by rw [hu_eq]; exact norm_powerSeriesToLaurentAbs_lt_one φ hap')
        (norm_powerSeriesToLaurentAbs_lt_one φ hbp')
      rw [hq_eq] at h; simpa only [hu_eq, hv_eq] using h
    · rw [hrY, hFY, powerSeriesToLaurentAbs_bivariateSubst_eq φ hap' hbp']
      have h := TauCeti.evalIntBivariateSeries_tateFormalY (tateParamOfPair ζ hζ p') vΛ
        (by rw [hu_eq]; exact norm_powerSeriesToLaurentAbs_lt_one φ hap')
        (norm_powerSeriesToLaurentAbs_lt_one φ hbp')
      rw [hq_eq] at h; simpa only [hu_eq, hv_eq] using h

end FormalTorsionPoints

/-! ### 2. Exact Order `L` over `S_L`, Classifying Sections, and Complete Splitting -/

section TateY1Splitting

/-- The formal Tate curve over `S_L = TateLaurentRing R` as an object of `Ell / Spec R`. -/
@[expose] noncomputable def tateEllObj (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    EllObj (Spec (.of R)) where
  base := Spec (.of (TateLaurentRing R))
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap R (TateLaurentRing R)))
  curve := (tateCurveSL R L).toEllipticCurveGeom

/-- The `S_L`-point of `tateCurveSL R L` induced by `(tatePointX, tatePointY)`. -/
noncomputable def tatePointSL {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) :
    𝟙_ (Over (tateEllObj R L).base) ⟶ Over.mk (tateEllObj R L).curve.structureMap :=
  Over.homMk
    ((tateCurveSL R L).projModelAffinePoint
      ((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
      ((tateCurveSL R L).toEllipticCurveGeomIso).inv)
    (by
      change ((tateCurveSL R L).projModelAffinePoint _ ≫
        ((tateCurveSL R L).toEllipticCurveGeomIso).inv) ≫
        (tateCurveSL R L).toEllipticCurveGeom.structureMap = 𝟙 _
      rw [Category.assoc, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver,
        Iso.inv_hom_id_assoc]
      exact WeierstrassCurve.projModelAffinePoint_projModelOver _)

/-- Base map `Spec Λ ⟶ (tateEllObj R L).base` induced by `tateLaurentToAbs R`. -/
noncomputable def tateAbsSpecMap (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) [NeZero L] :
    Spec (.of (WithAbs (laurentAbs (FractionRing R)))) ⟶ (tateEllObj R L).base :=
  Spec.map (CommRingCat.ofHom (tateLaurentToAbs R))

theorem tateAbsSpecMap_def (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) [NeZero L] :
    tateAbsSpecMap R L = Spec.map (CommRingCat.ofHom (tateLaurentToAbs R)) := by rfl

/-- Base-change morphism on elliptic curve carriers from `TauCeti.tateCurveAt (tateParamAbs R L)`
over `Λ = WithAbs (laurentAbs (FractionRing R))` to `(tateEllObj R L).curve` over
`TateLaurentRing R`. -/
noncomputable def tatePullbackAbsMap (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) [NeZero L] :
    (TauCeti.tateCurveAt (tateParamAbs R L)
      (norm_tateParamAbs_lt_one R L)).toEllipticCurveGeom.carrier ⟶
      (tateEllObj R L).curve.carrier :=
  let WΛ := TauCeti.tateCurveAt (tateParamAbs R L) (norm_tateParamAbs_lt_one R L)
  (WΛ.toEllipticCurveGeomIso).hom ≫
    eqToHom (congrArg WeierstrassCurve.projModel (tateCurveSL_map_tateLaurentToAbs R L).symm) ≫
    (tateCurveSL R L).projModelBaseChange (tateLaurentToAbs R) ≫
    ((tateCurveSL R L).toEllipticCurveGeomIso).inv

theorem tatePullbackAbsMap_def (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) [NeZero L] :
    let WΛ := TauCeti.tateCurveAt (tateParamAbs R L) (norm_tateParamAbs_lt_one R L)
    tatePullbackAbsMap R L =
      (WΛ.toEllipticCurveGeomIso).hom ≫
        eqToHom (congrArg WeierstrassCurve.projModel (tateCurveSL_map_tateLaurentToAbs R L).symm) ≫
        (tateCurveSL R L).projModelBaseChange (tateLaurentToAbs R) ≫
        ((tateCurveSL R L).toEllipticCurveGeomIso).inv := by rfl

theorem isPullback_tatePullbackAbsMap (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) [NeZero L] :
    let WΛ := TauCeti.tateCurveAt (tateParamAbs R L) (norm_tateParamAbs_lt_one R L)
    IsPullback (tatePullbackAbsMap R L) WΛ.toEllipticCurveGeom.structureMap
      (tateEllObj R L).curve.structureMap (tateAbsSpecMap R L) := by
  intro WΛ
  have heq := tateCurveSL_map_tateLaurentToAbs R L
  have hpb := (tateCurveSL R L).isPullback_projModelBaseChange (tateLaurentToAbs R)
  refine hpb.of_iso
    (((WΛ.toEllipticCurveGeomIso).trans
      (eqToIso (congrArg WeierstrassCurve.projModel heq.symm))).symm)
    ((tateCurveSL R L).toEllipticCurveGeomIso).symm (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · dsimp only [WΛ]
    simp only [Iso.symm_hom, Iso.trans_inv, eqToIso.inv, tatePullbackAbsMap, Category.assoc]
    rw [Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · dsimp only [WΛ]
    simp only [Iso.symm_hom, Iso.trans_inv, eqToIso.inv, Iso.refl_hom, Category.comp_id,
      Category.assoc]
    rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
    exact (WeierstrassCurve.eqToHom_projModelOver heq).symm
  · simp only [Iso.symm_hom, Iso.refl_hom]
    change (tateCurveSL R L).projModelOver =
      (tateCurveSL R L).toEllipticCurveGeomIso.inv ≫
        (tateCurveSL R L).toEllipticCurveGeom.structureMap
    rw [← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  · change Spec.map (CommRingCat.ofHom (tateLaurentToAbs R)) ≫ 𝟙 _ =
      𝟙 _ ≫ Spec.map (CommRingCat.ofHom (tateLaurentToAbs R))
    simp

theorem zero_tatePullbackAbsMap (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) [NeZero L] :
    let WΛ := TauCeti.tateCurveAt (tateParamAbs R L) (norm_tateParamAbs_lt_one R L)
    WΛ.toEllipticCurveGeom.zero ≫ tatePullbackAbsMap R L =
      tateAbsSpecMap R L ≫ (tateEllObj R L).curve.zero := by
  intro WΛ
  dsimp only [WΛ]
  have heq := tateCurveSL_map_tateLaurentToAbs R L
  change (TauCeti.tateCurveAt (tateParamAbs R L)
      (norm_tateParamAbs_lt_one R L)).toEllipticCurveGeom.zero ≫
      ((TauCeti.tateCurveAt (tateParamAbs R L)
        (norm_tateParamAbs_lt_one R L)).toEllipticCurveGeomIso).hom ≫
      eqToHom (congrArg WeierstrassCurve.projModel heq.symm) ≫
      (tateCurveSL R L).projModelBaseChange (tateLaurentToAbs R) ≫
      ((tateCurveSL R L).toEllipticCurveGeomIso).inv =
    Spec.map (CommRingCat.ofHom (tateLaurentToAbs R)) ≫ (tateCurveSL R L).toEllipticCurveGeom.zero
  rw [WeierstrassCurve.zero_toEllipticCurveGeomIso_hom_assoc]
  have hzeq : (TauCeti.tateCurveAt (tateParamAbs R L)
        (norm_tateParamAbs_lt_one R L)).projModelZero ≫
      eqToHom (congrArg WeierstrassCurve.projModel heq.symm) =
      ((tateCurveSL R L).map (tateLaurentToAbs R)).projModelZero := by
    have h := eqToHom_naturality (fun W' : WeierstrassCurve _ ↦ W'.projModelZero) heq.symm
    simpa only [eqToHom_refl, Category.id_comp] using h
  rw [reassoc_of% hzeq, WeierstrassCurve.projModelZero_projModelBaseChange_assoc,
    ← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Over a field, `projModelPointsEquiv` maps `projModelAffinePoint haff` to the affine point
`WeierstrassCurve.Affine.Point.some x y _`. -/
theorem projModelPointsEquiv_projModelAffinePoint {K : Type u} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] {x y : K} (haff : W.toAffine.Equation x y) :
    W.projModelPointsEquiv
        ⟨W.projModelAffinePoint haff, W.projModelAffinePoint_projModelOver haff⟩ =
      WeierstrassCurve.Affine.Point.some x y
        (WeierstrassCurve.Affine.equation_iff_nonsingular.mp haff) := by
  classical
  have hPeq : (W.toProjective.map (RingHom.id K)).Equation ![x, y, 1] := by
    have h1 : W.toProjective.Equation ![x, y, 1] :=
      (WeierstrassCurve.Projective.equation_some x y).mpr haff
    simpa only [WeierstrassCurve.map_id] using h1
  have hu2 : IsUnit (![x, y, 1] (2 : Fin 3)) := by simp
  have hsub : (⟨W.projModelAffinePoint haff, W.projModelAffinePoint_projModelOver haff⟩ :
      {g : Spec (.of K) ⟶ W.projModel // g ≫ W.projModelOver = 𝟙 _}) =
      ⟨W.projModelPoint (RingHom.id K) (P := ![x, y, 1]) hPeq (i := 2) hu2, by
        rw [WeierstrassCurve.projModelPoint_projModelOver, CommRingCat.ofHom_id, Spec.map_id]⟩ :=
    Subtype.ext (W.projModelAffinePoint_def haff)
  rw [hsub, WeierstrassCurve.projModelPointsEquiv_projModelPoint]
  have hNS : W.toProjective.Nonsingular ![x, y, 1] :=
    (WeierstrassCurve.Projective.nonsingular_some x y).mpr
      (WeierstrassCurve.Affine.equation_iff_nonsingular.mp haff)
  exact WeierstrassCurve.Projective.Point.toAffine_some hNS

/-- Analytic pullback of `tatePointSL` along `tateLaurentToAbs R` corresponds under
`toEllipticCurveGeomPointsMulEquiv` to `TauCeti.tateUniformizationHom` of `tateParamQuotHom p.1`. -/
theorem tatePointSL_pullback_abs {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    [DecidableEq (WithAbs (laurentAbs (FractionRing R)))]
    (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) :
    let qΛ := tateParamAbs R L
    let hq := norm_tateParamAbs_lt_one R L
    let WΛ := TauCeti.tateCurveAt qΛ hq
    (WΛ.toEllipticCurveGeomPointsMulEquiv
      (EllipticCurveGeom.pointsPullback (isPullback_tatePullbackAbsMap R L)
        (zero_tatePullbackAbsMap R L) (tatePointSL ζ hLR hζ p))).toAdd =
      TauCeti.tateUniformizationHom qΛ hq
        (Additive.ofMul (tateParamQuotHom ζ hζ (Multiplicative.ofAdd p.1))) := by
  intro qΛ hq WΛ
  let Λ := WithAbs (laurentAbs (FractionRing R))
  let _ : CommGroup (Λˣ ⧸ Subgroup.zpowers qΛ) := instCommGroupTateParamQuot
  have h1 := tatePoint_toAbs ζ hLR hζ p
  have hu_ne : QuotientGroup.mk (tateParamOfPair ζ hζ p.1) ≠ (1 : Λˣ ⧸ Subgroup.zpowers qΛ) := by
    intro hmk1
    have hp0 : Multiplicative.ofAdd p.1 = 1 :=
      tateParamQuotHom_injective ζ hζ (hmk1.trans (map_one _).symm)
    have hp_zero : p.1 = 0 := Multiplicative.ofAdd.injective hp0
    have hlt := p.lex_lt
    rw [hp_zero, neg_zero] at hlt
    rcases hlt with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  have heqW : (tateCurveSL R L).map (tateLaurentToAbs R) = WΛ :=
    tateCurveSL_map_tateLaurentToAbs R L
  have hx_eq : tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) (tatePointX ζ hLR hζ p)) =
      TauCeti.tateUniformizationX qΛ (tateParamOfPair ζ hζ p.1) := by
    rw [tateLaurentToAbs_algebraMap]; exact h1.1
  have hy_eq : tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) (tatePointY ζ hLR hζ p)) =
      TauCeti.tateUniformizationY qΛ (tateParamOfPair ζ hζ p.1) := by
    rw [tateLaurentToAbs_algebraMap]; exact h1.2
  have haff : WΛ.toAffine.Equation
      (TauCeti.tateUniformizationX qΛ (tateParamOfPair ζ hζ p.1))
      (TauCeti.tateUniformizationY qΛ (tateParamOfPair ζ hζ p.1)) := by
    have h := ((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R))).map
      (tateLaurentToAbs R)
    dsimp only [WeierstrassCurve.Affine.map] at h
    rw [← hx_eq, ← hy_eq, ← heqW]
    exact h
  have hpt_eq : EllipticCurveGeom.pointsPullback (isPullback_tatePullbackAbsMap R L)
      (zero_tatePullbackAbsMap R L) (tatePointSL ζ hLR hζ p) =
      Over.homMk (WΛ.projModelAffinePoint haff ≫ (WΛ.toEllipticCurveGeomIso).inv)
        (by
          change (WΛ.projModelAffinePoint haff ≫ (WΛ.toEllipticCurveGeomIso).inv) ≫
            WΛ.toEllipticCurveGeom.structureMap = 𝟙 _
          rw [Category.assoc, ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver,
            Iso.inv_hom_id_assoc]
          exact WeierstrassCurve.projModelAffinePoint_projModelOver _) := by
    symm
    apply (EllipticCurveGeom.eq_pointsPullback_iff (isPullback_tatePullbackAbsMap R L)
      (zero_tatePullbackAbsMap R L)).mpr
    simp only [Over.homMk_left, tatePointSL, tatePullbackAbsMap, tateAbsSpecMap, Category.assoc]
    change WΛ.projModelAffinePoint haff ≫ WΛ.toEllipticCurveGeomIso.inv ≫
        WΛ.toEllipticCurveGeomIso.hom ≫
          eqToHom (congrArg WeierstrassCurve.projModel heqW.symm) ≫
            (tateCurveSL R L).projModelBaseChange (tateLaurentToAbs R) ≫
              (tateCurveSL R L).toEllipticCurveGeomIso.inv =
      Spec.map (CommRingCat.ofHom (tateLaurentToAbs R)) ≫
        (tateCurveSL R L).projModelAffinePoint
          ((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
          (tateCurveSL R L).toEllipticCurveGeomIso.inv
    rw [Iso.inv_hom_id_assoc]
    have hbase := WeierstrassCurve.projModelAffinePoint_projModelBaseChange
      (W := tateCurveSL R L) (tateLaurentToAbs R)
      ((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R)))
    have htr : WΛ.projModelAffinePoint haff ≫
        eqToHom (congrArg WeierstrassCurve.projModel heqW.symm) =
        ((tateCurveSL R L).map (tateLaurentToAbs R)).projModelAffinePoint
          (((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R))).map
            (tateLaurentToAbs R)) := by
      have hnat : ∀ (W₁ W₂ : WeierstrassCurve Λ) (hW : W₁ = W₂) {x₁ y₁ x₂ y₂ : Λ}
          (he1 : W₁.toAffine.Equation x₁ y₁) (he2 : W₂.toAffine.Equation x₂ y₂),
          x₁ = x₂ → y₁ = y₂ →
          W₂.projModelAffinePoint he2 ≫ eqToHom (congrArg WeierstrassCurve.projModel hW.symm) =
            W₁.projModelAffinePoint he1 := by
        rintro W₁ _ rfl x₁ y₁ _ _ he1 he2 rfl rfl
        simp
      exact hnat _ _ heqW _ _ hx_eq hy_eq
    rw [reassoc_of% htr, reassoc_of% hbase]
  rw [hpt_eq, WeierstrassCurve.toAdd_toEllipticCurveGeomPointsMulEquiv]
  simp only [Over.homMk_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [projModelPointsEquiv_projModelAffinePoint WΛ haff, TauCeti.tateUniformizationHom_apply,
    toMul_ofMul]
  change WeierstrassCurve.Affine.Point.some _ _ _ =
    TauCeti.tateUniformization qΛ hq (QuotientGroup.mk (tateParamOfPair ζ hζ p.1))
  rw [TauCeti.tateUniformization_of_ne_one qΛ hq hu_ne, WeierstrassCurve.Affine.Point.mk]
  simp only [TauCeti.tateQuotientCoordinates_mk]

private theorem isDomain_tateLaurentRing (R : Type u) [CommRing R] [IsDomain R] :
    IsDomain (TateLaurentRing R) := by
  have hinj := tateLaurentToAbs_injective R
  have : Nontrivial (TateLaurentRing R) := ⟨⟨0, 1, fun h01 ↦ by
    have h := congrArg (tateLaurentToAbs R) h01
    rw [map_zero, map_one] at h
    exact zero_ne_one h⟩⟩
  have : NoZeroDivisors (TateLaurentRing R) := ⟨fun {a b} hab ↦ by
    have h := congrArg (tateLaurentToAbs R) hab
    rw [map_mul, map_zero, mul_eq_zero] at h
    rcases h with ha | hb
    · left; exact hinj (ha.trans (map_zero _).symm)
    · right; exact hinj (hb.trans (map_zero _).symm)⟩
  exact NoZeroDivisors.to_isDomain _

/-- Every formal point `tatePointSL ζ hLR hζ p` has naive exact order `L` on `tateCurveSL R L`
over `Spec (TateLaurentRing R)`. -/
theorem isOfNaiveExactOrder_tatePointSL {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) :
    (tateEllObj R L).curve.IsOfNaiveExactOrder (tatePointSL ζ hLR hζ p) L := by
  classical
  let Λ := WithAbs (laurentAbs (FractionRing R))
  let qΛ := tateParamAbs R L
  let hq := norm_tateParamAbs_lt_one R L
  let WΛ := TauCeti.tateCurveAt qΛ hq
  let E := (tateEllObj R L).curve
  let P := tatePointSL ζ hLR hζ p
  let φSpec := tateAbsSpecMap R L
  have hdom : IsSchemeTheoreticallyDominant φSpec :=
    (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).mpr
      (tateLaurentToAbs_injective R)
  have hg := isPullback_tatePullbackAbsMap R L
  have h0 := zero_tatePullbackAbsMap R L
  let PΛ := EllipticCurveGeom.pointsPullback hg h0 P
  have hPΛ_val : (WΛ.toEllipticCurveGeomPointsMulEquiv PΛ).toAdd =
      TauCeti.tateUniformizationHom qΛ hq
        (Additive.ofMul (tateParamQuotHom ζ hζ (Multiplicative.ofAdd p.1))) :=
    tatePointSL_pullback_abs ζ hLR hζ p
  have hPΛ_pow : ∀ k : ℕ, PΛ ^ k = 1 ↔ k • p.1 = 0 := by
    intro k
    rw [← MulEquiv.map_eq_one_iff WΛ.toEllipticCurveGeomPointsMulEquiv, map_pow,
      ← toAdd_eq_zero, toAdd_pow, hPΛ_val, ← map_nsmul,
      (TauCeti.tateUniformizationHom_injective qΛ hq).eq_iff' (map_zero _),
      ← toMul_eq_one, toMul_nsmul, toMul_ofMul, ← map_pow,
      (tateParamQuotHom_injective ζ hζ).eq_iff' (map_one _),
      ← toAdd_eq_zero, toAdd_pow, toAdd_ofAdd]
  have hPL : P ^ L = 1 := by
    apply Over.OverMorphism.ext
    refine TauCeti.ext_of_isSchemeTheoreticallyDominant φSpec E.structureMap ?_ ?_
    · rw [EllipticCurveGeom.left_comp_structureMap, EllipticCurveGeom.left_comp_structureMap]
    · have h1 : (PΛ ^ L).left ≫ tatePullbackAbsMap R L = φSpec ≫ (P ^ L).left := by
        dsimp only [PΛ]
        rw [← map_pow (EllipticCurveGeom.pointsPullback hg h0),
          EllipticCurveGeom.pointsPullback_left_comp]
      have h2 : (1 : 𝟙_ (Over (Spec (.of Λ))) ⟶ Over.mk WΛ.toEllipticCurveGeom.structureMap).left ≫
          tatePullbackAbsMap R L =
          φSpec ≫ (1 : 𝟙_ (Over (tateEllObj R L).base) ⟶ Over.mk E.structureMap).left := by
        rw [EllipticCurveGeom.hom_one_left, EllipticCurveGeom.hom_one_left]
        change (𝟙 _ ≫ WΛ.toEllipticCurveGeom.zero) ≫ tatePullbackAbsMap R L =
          φSpec ≫ 𝟙 _ ≫ E.zero
        rw [Category.id_comp, Category.id_comp]
        exact h0
      have hL0 : L • p.1 = 0 :=
        (congrArg (· • p.1) p.order_eq.symm).trans (addOrderOf_nsmul_eq_zero p.1)
      rw [← h1, (hPΛ_pow L).mpr hL0, h2]
  refine EllipticCurveGeom.isOfNaiveExactOrder_iff.mpr ⟨hPL, fun d hd hdL ↦ ?_⟩
  have hL_res : ∀ s : (tateEllObj R L).base,
      ((L : ℤ) : (tateEllObj R L).base.residueField s) ≠ 0 := fun s ↦ by
    have hu : IsUnit (L : TateLaurentRing R) := by
      simpa [map_natCast] using hLR.map (algebraMap R (TateLaurentRing R))
    have := residueField_natCast_ne_zero_of_isUnit hu s
    exact_mod_cast this
  have hPdL : (P ^ d) ≫ E.mulBy (L : ℤ) = 1 := by
    rw [EllipticCurveGeom.comp_mulBy, zpow_natCast, ← pow_mul, mul_comm, pow_mul, hPL, one_pow]
  have h1L : (1 : 𝟙_ (Over (tateEllObj R L).base) ⟶ Over.mk E.structureMap) ≫
      E.mulBy (L : ℤ) = 1 := by
    rw [EllipticCurveGeom.comp_mulBy, one_zpow]
  have hclopen : IsClopen (Set.range (equalizer.ι (P ^ d) 1).left) :=
    E.isClopen_range_equalizer_ι_left_of_mulBy_eq_one hL_res hPdL h1L
  have hopen : IsOpenImmersion (equalizer.ι (P ^ d) 1).left :=
    E.isOpenImmersion_equalizer_ι_left_of_mulBy_eq_one hL_res hPdL h1L
  let : IsDomain (TateLaurentRing R) := isDomain_tateLaurentRing R
  have hirr : IsPreirreducible (Set.univ : Set (PrimeSpectrum (TateLaurentRing R))) :=
    PrimeSpectrum.irreducibleSpace.isPreirreducible_univ
  let : PreconnectedSpace (𝟙_ (Over (tateEllObj R L).base)).left := by
    change PreconnectedSpace (PrimeSpectrum (TateLaurentRing R))
    exact ⟨hirr.isPreconnected⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact ⟨fun x ↦ Set.notMem_empty _ (hempty ▸ Set.mem_range_self x)⟩
  · exfalso
    have hsurj : Function.Surjective (equalizer.ι (P ^ d) 1).left :=
      Set.range_eq_univ.mp huniv
    have hiso : IsIso (equalizer.ι (P ^ d) 1).left :=
      (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hopen, ⟨hsurj⟩⟩
    have hPd1 : P ^ d = 1 := by
      apply Over.OverMorphism.ext
      rw [← cancel_epi (equalizer.ι (P ^ d) 1).left]
      exact congrArg Over.Hom.left (equalizer.condition (P ^ d) 1)
    have hPΛd1 : PΛ ^ d = 1 := by
      dsimp only [PΛ]
      rw [← map_pow (EllipticCurveGeom.pointsPullback hg h0), hPd1, map_one]
    have hd0 : d • p.1 = 0 := (hPΛ_pow d).mp hPΛd1
    have hL_dvd_d : L ∣ d := p.order_eq ▸ addOrderOf_dvd_of_nsmul_eq_zero hd0
    exact hdL (Nat.dvd_antisymm hd hL_dvd_d)

/-- Classifying morphism `tateEllObj R L ⟶ EllObj.yOne (Spec (.of R)) L` for each `p`. -/
noncomputable def tateY1EllHom {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L) (p : TateIndex L) :
    tateEllObj R L ⟶ EllObj.yOne (Spec (.of R)) L :=
  (EllObj.existsUnique_hom_yOne h4 (isOfNaiveExactOrder_tatePointSL ζ hLR hζ p)).choose

theorem tateY1EllHom_spec {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L) (p : TateIndex L) :
    EllipticCurveGeom.pointsPullback
        ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).isPullback
        ((tateY1EllHom ζ h4 hLR hζ p) ≫ EllObj.yOneι (Spec (.of R)) L).zero_total
        (EllObj.universalTatePoint (Spec (.of R))) =
      tatePointSL ζ hLR hζ p :=
  (EllObj.existsUnique_hom_yOne h4 (isOfNaiveExactOrder_tatePointSL ζ hLR hζ p)).choose_spec.1

/-- Ring homomorphism `Y1CoordRing R L →+* TateLaurentRing R` induced by `tateY1EllHom`, sending
`y1JInvariant R L` to `(tateCurveSL R L).j`. -/
noncomputable def tateY1RingHom {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L) (p : TateIndex L) :
    Y1CoordRing R L →+* TateLaurentRing R :=
  (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom.comp
    ((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom

theorem tateY1RingHom_comp_y1JAlgHom {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L) (p : TateIndex L) :
    (tateY1RingHom ζ h4 hLR hζ p).comp (y1JAlgHom R L h4).toRingHom =
      (Polynomial.aeval (tateCurveSL R L).j : R[X] →ₐ[R] TateLaurentRing R).toRingHom := by
  have h1 := appTop_comp_ellObjJRingHom (tateY1EllHom ζ h4 hLR hζ p)
  rw [ellObjJRingHom_yOne R L h4] at h1
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
    have hr := RingHom.congr_fun h1 (Polynomial.C r)
    rw [RingHom.comp_apply, ellObjJRingHom_C] at hr
    change (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom
        (((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom ((y1JAlgHom R L h4).toRingHom
          (Polynomial.C r))) = algebraMap R (TateLaurentRing R) r
    rw [hr]
    change (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom
        (((Spec.map (CommRingCat.ofHom (algebraMap R (TateLaurentRing R)))).appTop).hom
          ((Scheme.ΓSpecIso (.of R)).inv.hom r)) =
      algebraMap R (TateLaurentRing R) r
    have hspec : (Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R (TateLaurentRing R)))).appTop ≫
        (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom =
        CommRingCat.ofHom (algebraMap R (TateLaurentRing R)) := by
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of (TateLaurentRing R) ↦ f.hom r) hspec
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
    have hX := RingHom.congr_fun h1 Polynomial.X
    rw [RingHom.comp_apply, ellObjJRingHom_X] at hX
    change (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom
        (((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom ((y1JAlgHom R L h4).toRingHom
          Polynomial.X)) = (tateCurveSL R L).j
    rw [hX]
    change (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom
        ((tateCurveSL R L).toEllipticCurveGeom.j) = (tateCurveSL R L).j
    rw [WeierstrassCurve.j_toEllipticCurveGeom]
    exact congrArg (fun f : CommRingCat.of (TateLaurentRing R) ⟶ _ ↦ f.hom (tateCurveSL R L).j)
      (Scheme.ΓSpecIso (.of (TateLaurentRing R))).inv_hom_id

/-- `TateLaurentRing R` wrapped as a distinct type so its `R[X]`-algebra structure `X ↦ j(q)`
does not collide with the canonical inclusion `R[X] →+* R⟦X⟧ →+* TateLaurentRing R`. -/
def TateJBase (R : Type u) [CommRing R] (_L : ℕ) : Type u :=
  TateLaurentRing R

noncomputable instance instCommRingTateJBase (R : Type u) [CommRing R] (L : ℕ) :
    CommRing (TateJBase R L) :=
  inferInstanceAs (CommRing (TateLaurentRing R))

instance instIsDomainTateJBase (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) :
    IsDomain (TateJBase R L) :=
  isDomain_tateLaurentRing R

/-- Underlying ring equivalence `TateJBase R L ≃+* TateLaurentRing R`. -/
noncomputable def tateJBaseEquiv (R : Type u) [CommRing R] (L : ℕ) :
    TateJBase R L ≃+* TateLaurentRing R :=
  RingEquiv.refl (TateLaurentRing R)

/-- Canonical `R[X]`-algebra structure on `TateJBase R L` sending `X ↦ (tateCurveSL R L).j`. -/
noncomputable instance instAlgebraPolyTateJBase (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    Algebra R[X] (TateJBase R L) :=
  ((tateJBaseEquiv R L).symm.toRingHom.comp
    (Polynomial.aeval (tateCurveSL R L).j : R[X] →ₐ[R] TateLaurentRing R).toRingHom).toAlgebra

theorem algebraMap_tateJBase (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (f : R[X]) :
    tateJBaseEquiv R L (algebraMap R[X] (TateJBase R L) f) =
      Polynomial.aeval (tateCurveSL R L).j f := by
  change (tateJBaseEquiv R L) ((tateJBaseEquiv R L).symm (Polynomial.aeval (tateCurveSL R L).j f)) =
    _
  exact (tateJBaseEquiv R L).apply_symm_apply _

/-- The `TateJBase R L`-algebra section `TateJBase R L ⊗[R[X]] Y1CoordRing R L →ₐ[TateJBase R L]
TateJBase R L` indexed by `p : TateIndex L`. -/
noncomputable def tateSectionSL {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L)
    [Algebra R[X] (Y1CoordRing R L)]
    (hY1 : algebraMap R[X] (Y1CoordRing R L) = (y1JAlgHom R L h4).toRingHom)
    (p : TateIndex L) :
    TateJBase R L ⊗[R[X]] Y1CoordRing R L →ₐ[TateJBase R L] TateJBase R L :=
  Algebra.TensorProduct.lift (AlgHom.id _ _)
    { toRingHom := (tateJBaseEquiv R L).symm.toRingHom.comp (tateY1RingHom ζ h4 hLR hζ p)
      commutes' := fun f ↦ by
        apply (tateJBaseEquiv R L).injective
        change (tateJBaseEquiv R L) ((tateJBaseEquiv R L).symm
            (tateY1RingHom ζ h4 hLR hζ p (algebraMap R[X] (Y1CoordRing R L) f))) =
          tateJBaseEquiv R L (algebraMap R[X] (TateJBase R L) f)
        rw [RingEquiv.apply_symm_apply, algebraMap_tateJBase, hY1]
        exact congrArg (fun g : R[X] →+* TateLaurentRing R ↦ g f)
          (tateY1RingHom_comp_y1JAlgHom ζ h4 hLR hζ p) }
    (fun _ _ ↦ Commute.all _ _)

/-- Over `Λ`, `(TauCeti.tateCurveAt qΛ hq).j` differs from `0` and `1728` in every characteristic,
since `‖j‖ = 2 ^ L > 1` while `‖0‖ = 0` and `‖1728‖ ≤ 1`. -/
private theorem tateCurveAt_j_ne_zero_and_1728 (R : Type u) [CommRing R] [IsDomain R] (L : ℕ)
    [NeZero L] :
    let WΛ := TauCeti.tateCurveAt (tateParamAbs R L) (norm_tateParamAbs_lt_one R L)
    WΛ.j ≠ 0 ∧ WΛ.j ≠ 1728 := by
  intro WΛ
  have hj_gt : 1 < ‖WΛ.j‖ := by
    rw [TauCeti.norm_tateCurveAt_j, norm_tateParamAbs]
    have hL : 0 < (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    rw [← zpow_neg, neg_neg]
    exact one_lt_zpow₀ (by norm_num : (1 : ℝ) < 2) hL
  refine ⟨fun h0 ↦ by rw [h0, norm_zero] at hj_gt; norm_num at hj_gt, fun h1728 ↦ ?_⟩
  have hle : ‖(1728 : WithAbs (laurentAbs (FractionRing R)))‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one (WithAbs (laurentAbs (FractionRing R))) 1728
  rw [h1728] at hj_gt
  linarith

/-- The sections `tateSectionSL` are pairwise distinct on `TateIndex L`. -/
theorem tateSectionSL_injective {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L)
    [Algebra R[X] (Y1CoordRing R L)]
    (hY1 : algebraMap R[X] (Y1CoordRing R L) = (y1JAlgHom R L h4).toRingHom) :
    Function.Injective (tateSectionSL ζ h4 hLR hζ hY1) := by
  classical
  intro p q hpq
  have hring : tateY1RingHom ζ h4 hLR hζ p = tateY1RingHom ζ h4 hLR hζ q := by
    ext y
    have h := AlgHom.congr_fun hpq ((1 : TateJBase R L) ⊗ₜ[R[X]] y)
    have h' : (tateJBaseEquiv R L).symm (tateY1RingHom ζ h4 hLR hζ p y) =
        (tateJBaseEquiv R L).symm (tateY1RingHom ζ h4 hLR hζ q y) := by
      simpa [tateSectionSL] using h
    exact (tateJBaseEquiv R L).symm.injective h'
  let Y := EllObj.yOne (Spec (.of R)) L
  have : IsAffine Y.base := isAffine_yOne_of_isUnit R L hLR
  let kp := tateY1EllHom ζ h4 hLR hζ p
  let kq := tateY1EllHom ζ h4 hLR hζ q
  have hbase_eq : kp.base = kq.base := by
    have happ : (kp.base.appTop).hom = (kq.base.appTop).hom := by
      have h1 : (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom.comp (kp.base.appTop).hom =
          (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom.comp (kq.base.appTop).hom := hring
      ext y
      have hinj : Function.Injective (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom :=
        (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom).1
      exact hinj (RingHom.congr_fun h1 y)
    have happ' : kp.base.appTop = kq.base.appTop := CommRingCat.hom_ext happ
    apply (cancel_mono Y.base.toSpecΓ).mp
    rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ']
  let _Λ := WithAbs (laurentAbs (FractionRing R))
  let qΛ := tateParamAbs R L
  let hq := norm_tateParamAbs_lt_one R L
  let WΛ := TauCeti.tateCurveAt qΛ hq
  let φSpec := tateAbsSpecMap R L
  let g := tatePullbackAbsMap R L
  have hg := isPullback_tatePullbackAbsMap R L
  have h0 := zero_tatePullbackAbsMap R L
  have hp_pb := hg.paste_horiz kp.isPullback
  have hq_pb' : IsPullback (g ≫ kq.total) WΛ.toEllipticCurveGeom.structureMap Y.curve.structureMap
      (φSpec ≫ kp.base) := by
    rw [hbase_eq]
    exact hg.paste_horiz kq.isPullback
  let e : WΛ.toEllipticCurveGeom.carrier ≅ WΛ.toEllipticCurveGeom.carrier :=
    hp_pb.isoIsPullback _ _ hq_pb'
  have he_fst : e.hom ≫ g ≫ kq.total = g ≫ kp.total := hp_pb.isoIsPullback_hom_fst _ _ hq_pb'
  have he_snd : e.hom ≫ WΛ.toEllipticCurveGeom.structureMap =
      WΛ.toEllipticCurveGeom.structureMap := hp_pb.isoIsPullback_hom_snd _ _ hq_pb'
  have he_zero : WΛ.toEllipticCurveGeom.zero ≫ e.hom = WΛ.toEllipticCurveGeom.zero := by
    apply hq_pb'.hom_ext
    · rw [Category.assoc, he_fst]
      have h0' : WΛ.toEllipticCurveGeom.zero ≫ g = φSpec ≫ (tateEllObj R L).curve.zero := h0
      calc WΛ.toEllipticCurveGeom.zero ≫ g ≫ kp.total
          = (WΛ.toEllipticCurveGeom.zero ≫ g) ≫ kp.total := (Category.assoc _ _ _).symm
        _ = φSpec ≫ (tateEllObj R L).curve.zero ≫ kp.total := by rw [h0', Category.assoc]
        _ = φSpec ≫ kp.base ≫ Y.curve.zero := by rw [kp.zero_total]
        _ = φSpec ≫ kq.base ≫ Y.curve.zero := by rw [hbase_eq]
        _ = φSpec ≫ (tateEllObj R L).curve.zero ≫ kq.total := by rw [← kq.zero_total]
        _ = (WΛ.toEllipticCurveGeom.zero ≫ g) ≫ kq.total := by rw [← Category.assoc, ← h0']
        _ = WΛ.toEllipticCurveGeom.zero ≫ g ≫ kq.total := Category.assoc _ _ _
    · simp [he_snd]
  let PΛp := EllipticCurveGeom.pointsPullback hg h0 (tatePointSL ζ hLR hζ p)
  let PΛq := EllipticCurveGeom.pointsPullback hg h0 (tatePointSL ζ hLR hζ q)
  have he_pt : PΛp.left ≫ e.hom = PΛq.left := by
    let yι := EllObj.yOneι (Spec (.of R)) L
    have hpb_tate := hq_pb'.paste_horiz yι.isPullback
    apply hpb_tate.hom_ext
    · have hp_spec := congrArg Over.Hom.left (tateY1EllHom_spec ζ h4 hLR hζ p)
      have hq_spec := congrArg Over.Hom.left (tateY1EllHom_spec ζ h4 hLR hζ q)
      have hp_t : (tatePointSL ζ hLR hζ p).left ≫ kp.total ≫ yι.total =
          kp.base ≫ yι.base ≫ (EllObj.universalTatePoint (Spec (.of R))).left := by
        have hcomp := EllipticCurveGeom.pointsPullback_left_comp
          (kp ≫ yι).isPullback (kp ≫ yι).zero_total (EllObj.universalTatePoint (Spec (.of R)))
        rw [hp_spec] at hcomp
        change (tatePointSL ζ hLR hζ p).left ≫ (kp.total ≫ yι.total) =
          (kp.base ≫ yι.base) ≫ (EllObj.universalTatePoint (Spec (.of R))).left at hcomp
        simpa only [Category.assoc] using hcomp
      have hq_t : (tatePointSL ζ hLR hζ q).left ≫ kq.total ≫ yι.total =
          kq.base ≫ yι.base ≫ (EllObj.universalTatePoint (Spec (.of R))).left := by
        have hcomp := EllipticCurveGeom.pointsPullback_left_comp
          (kq ≫ yι).isPullback (kq ≫ yι).zero_total (EllObj.universalTatePoint (Spec (.of R)))
        rw [hq_spec] at hcomp
        change (tatePointSL ζ hLR hζ q).left ≫ (kq.total ≫ yι.total) =
          (kq.base ≫ yι.base) ≫ (EllObj.universalTatePoint (Spec (.of R))).left at hcomp
        simpa only [Category.assoc] using hcomp
      have hPΛp_g : PΛp.left ≫ g = φSpec ≫ (tatePointSL ζ hLR hζ p).left :=
        EllipticCurveGeom.pointsPullback_left_comp hg h0 _
      have hPΛq_g : PΛq.left ≫ g = φSpec ≫ (tatePointSL ζ hLR hζ q).left :=
        EllipticCurveGeom.pointsPullback_left_comp hg h0 _
      calc (PΛp.left ≫ e.hom) ≫ (g ≫ kq.total) ≫ yι.total
          = PΛp.left ≫ (e.hom ≫ g ≫ kq.total) ≫ yι.total := by simp only [Category.assoc]
        _ = (PΛp.left ≫ g) ≫ kp.total ≫ yι.total := by rw [he_fst]; simp only [Category.assoc]
        _ = φSpec ≫ (tatePointSL ζ hLR hζ p).left ≫ kp.total ≫ yι.total := by
            rw [hPΛp_g, Category.assoc]
        _ = φSpec ≫ kp.base ≫ yι.base ≫ (EllObj.universalTatePoint (Spec (.of R))).left := by
            rw [hp_t]
        _ = φSpec ≫ kq.base ≫ yι.base ≫ (EllObj.universalTatePoint (Spec (.of R))).left := by
            rw [hbase_eq]
        _ = φSpec ≫ (tatePointSL ζ hLR hζ q).left ≫ kq.total ≫ yι.total := by rw [← hq_t]
        _ = (PΛq.left ≫ g) ≫ kq.total ≫ yι.total := by rw [← Category.assoc, ← hPΛq_g]
        _ = PΛq.left ≫ (g ≫ kq.total) ≫ yι.total := by simp only [Category.assoc]
    · rw [Category.assoc, he_snd, EllipticCurveGeom.left_comp_structureMap,
        EllipticCurveGeom.left_comp_structureMap]
  let eProj : WΛ.projModel ≅ WΛ.projModel :=
    (WΛ.toEllipticCurveGeomIso).symm.trans (e.trans WΛ.toEllipticCurveGeomIso)
  have heProj_over : eProj.hom ≫ WΛ.projModelOver = WΛ.projModelOver := by
    simp only [eProj, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, he_snd,
      ← WeierstrassCurve.toEllipticCurveGeomIso_hom_projModelOver, Iso.inv_hom_id_assoc]
  have heProj_zero : WΛ.projModelZero ≫ eProj.hom = WΛ.projModelZero := by
    simp only [eProj, Iso.trans_hom, Iso.symm_hom]
    rw [← WeierstrassCurve.zero_toEllipticCurveGeomIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
      reassoc_of% he_zero, WeierstrassCurve.zero_toEllipticCurveGeomIso_hom]
  obtain ⟨C, hC, hCe⟩ :=
    (WeierstrassCurve.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom
      eProj heProj_over heProj_zero).exists
  obtain ⟨hj0, hj1728⟩ := tateCurveAt_j_ne_zero_and_1728 R L
  have hPΛp_val := tatePointSL_pullback_abs ζ hLR hζ p
  have hPΛq_val := tatePointSL_pullback_abs ζ hLR hζ q
  rcases WΛ.eq_one_or_eq_negVariableChange_of_smul_eq hj0 hj1728 hC with rfl | rfl
  · have heProj_id : eProj.hom = 𝟙 WΛ.projModel := by
      rw [hCe, WeierstrassCurve.projModelVariableChangeIso_one, eqToIso.hom, eqToHom_trans,
        eqToHom_refl]
    have he_id : e.hom = 𝟙 WΛ.toEllipticCurveGeom.carrier := by
      have h1 : (WΛ.toEllipticCurveGeomIso).inv ≫ e.hom ≫ WΛ.toEllipticCurveGeomIso.hom =
          𝟙 WΛ.projModel := heProj_id
      have h2 := congrArg (fun f ↦ WΛ.toEllipticCurveGeomIso.hom ≫ f ≫
        WΛ.toEllipticCurveGeomIso.inv) h1
      simpa [Category.assoc] using h2
    have hPeq : PΛp = PΛq := by
      apply Over.OverMorphism.ext
      have hpt : PΛp.left ≫ 𝟙 WΛ.toEllipticCurveGeom.carrier = PΛq.left := he_id ▸ he_pt
      exact (Category.comp_id PΛp.left).symm.trans hpt
    have hadd : p.1 = q.1 := by
      have h1 := congrArg (fun x ↦ (WΛ.toEllipticCurveGeomPointsMulEquiv x).toAdd) hPeq
      rw [hPΛp_val, hPΛq_val] at h1
      have h2 := TauCeti.tateUniformizationHom_injective qΛ hq h1
      have h3 := tateParamQuotHom_injective ζ hζ (Additive.ofMul.injective h2)
      exact Multiplicative.ofAdd.injective h3
    exact TateIndex.ext hadd
  · exfalso
    have heProj_neg : eProj.hom = WΛ.projModelNeg := by
      obtain ⟨C', hC', hC'e⟩ :=
        (WeierstrassCurve.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom
          (asIso WΛ.projModelNeg) WΛ.projModelNeg_projModelOver
          WΛ.projModelZero_projModelNeg).exists
      rcases WΛ.eq_one_or_eq_negVariableChange_of_smul_eq hj0 hj1728 hC' with rfl | rfl
      · exfalso
        have hneg_id : WΛ.projModelNeg = 𝟙 WΛ.projModel := by
          simpa [WeierstrassCurve.projModelVariableChangeIso_one] using hC'e
        have hgeom_neg_id : WΛ.toEllipticCurveGeom.neg = 𝟙 WΛ.toEllipticCurveGeom.carrier := by
          have h1 := WΛ.neg_toEllipticCurveGeomIso_hom
          rw [hneg_id, Category.comp_id] at h1
          exact (cancel_mono WΛ.toEllipticCurveGeomIso.hom).mp (by simpa using h1)
        have hPinv : PΛp⁻¹ = PΛp := by
          apply Over.OverMorphism.ext
          have hinv : (PΛp⁻¹).left = PΛp.left ≫ WΛ.toEllipticCurveGeom.neg := by
            rw [← zpow_neg_one, ← EllipticCurveGeom.comp_mulBy, Over.comp_left,
              EllipticCurveGeom.mulBy_neg_one_left]
          rw [hinv, hgeom_neg_id]
          exact Category.comp_id PΛp.left
        have hpeq : -p.1 = p.1 := by
          have h1 := congrArg (fun x ↦ (WΛ.toEllipticCurveGeomPointsMulEquiv x).toAdd) hPinv
          rw [map_inv, toAdd_inv, hPΛp_val, ← map_neg, ← ofMul_inv, ← map_inv, ← ofAdd_neg] at h1
          exact Multiplicative.ofAdd.injective (tateParamQuotHom_injective ζ hζ
            (Additive.ofMul.injective (TauCeti.tateUniformizationHom_injective qΛ hq h1)))
        exact ne_neg_of_addOrderOf_eq h4 p.order_eq hpeq.symm
      · exact hCe.trans hC'e.symm
    have he_neg : e.hom = WΛ.toEllipticCurveGeom.neg := by
      have h1 : (WΛ.toEllipticCurveGeomIso).inv ≫ e.hom ≫ WΛ.toEllipticCurveGeomIso.hom =
          WΛ.projModelNeg := heProj_neg
      have h2 := congrArg (fun f ↦ WΛ.toEllipticCurveGeomIso.hom ≫ f ≫
        WΛ.toEllipticCurveGeomIso.inv) h1
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h2
      rw [h2, ← WeierstrassCurve.neg_toEllipticCurveGeomIso_hom_assoc, Iso.hom_inv_id,
        Category.comp_id]
    have hPeq : PΛp⁻¹ = PΛq := by
      apply Over.OverMorphism.ext
      have hinv : (PΛp⁻¹).left = PΛp.left ≫ WΛ.toEllipticCurveGeom.neg := by
        rw [← zpow_neg_one, ← EllipticCurveGeom.comp_mulBy, Over.comp_left,
          EllipticCurveGeom.mulBy_neg_one_left]
      rw [hinv, ← he_neg]
      exact he_pt
    have hadd : -p.1 = q.1 := by
      have h1 := congrArg (fun x ↦ (WΛ.toEllipticCurveGeomPointsMulEquiv x).toAdd) hPeq
      rw [map_inv, toAdd_inv, hPΛp_val, hPΛq_val, ← map_neg, ← ofMul_inv, ← map_inv,
        ← ofAdd_neg] at h1
      have h2 := TauCeti.tateUniformizationHom_injective qΛ hq h1
      have h3 := tateParamQuotHom_injective ζ hζ (Additive.ofMul.injective h2)
      exact Multiplicative.ofAdd.injective h3
    have hp_lt : tateLexLt p.1 (-p.1) := p.lex_lt
    have hq_lt : tateLexLt (-p.1) p.1 := by
      have h := q.lex_lt
      rw [← hadd, neg_neg] at h
      exact h
    rcases hp_lt with h1 | ⟨h1eq, h1lt⟩ <;> rcases hq_lt with h2 | ⟨h2eq, h2lt⟩
    · exact lt_asymm h1 h2
    · exact h1.ne h2eq.symm
    · exact h2.ne h1eq.symm
    · exact lt_asymm h1lt h2lt

@[simp]
theorem tateEllObj_structureMap (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (tateEllObj R L).structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap R (TateLaurentRing R))) := by rfl

theorem tatePointSL_left {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (p : TateIndex L) :
    (tatePointSL ζ hLR hζ p).left =
      (tateCurveSL R L).projModelAffinePoint
          ((equation_tatePoint ζ hLR hζ p).map (algebraMap R⟦X⟧ (TateLaurentRing R))) ≫
        ((tateCurveSL R L).toEllipticCurveGeomIso).inv := by rfl

theorem tateY1RingHom_apply {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L) (p : TateIndex L) (y : Y1CoordRing R L) :
    tateY1RingHom ζ h4 hLR hζ p y =
      (Scheme.ΓSpecIso (.of (TateLaurentRing R))).hom.hom
        (((tateY1EllHom ζ h4 hLR hζ p).base.appTop).hom y) := by rfl

@[simp]
theorem tateSectionSL_tmul {R : Type u} [CommRing R] [IsDomain R] {L : ℕ} [NeZero L]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R))
    (hζ : IsPrimitiveRoot ζ L)
    [Algebra R[X] (Y1CoordRing R L)]
    (hY1 : algebraMap R[X] (Y1CoordRing R L) = (y1JAlgHom R L h4).toRingHom)
    (p : TateIndex L) (s : TateJBase R L) (y : Y1CoordRing R L) :
    tateSectionSL ζ h4 hLR hζ hY1 p (s ⊗ₜ[R[X]] y) =
      s * (tateJBaseEquiv R L).symm (tateY1RingHom ζ h4 hLR hζ p y) := by
  simp [tateSectionSL]

end TateY1Splitting

end PaperLib.GaloisRepresentation.ModularNewform.ModularTateSections
