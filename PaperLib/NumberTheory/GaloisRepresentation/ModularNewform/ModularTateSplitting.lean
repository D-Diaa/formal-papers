module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularJLine
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularTateCusp
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.AnnulusEvaluation
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.CoordinateEvaluation
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.FormalPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Homomorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Specialization

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.NaiveExactOrder.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Equalizer
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.OfWeierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Equation
import TauCeti.AlgebraicGeometry.ModularCurve.YOne
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Formal Tate Curve Infrastructure for `Y₁(L)` at Infinity

This module builds the formal Tate curve and ultrametric evaluation infrastructure over a
commutative ring `R` and its punctured formal disc `TateLaurentRing R := Localization.Away X`:

1. **Canonical `L`-torsion index set `TateIndex L`**: lexicographically normalized
   representatives of elements of `(ZMod L)²` of exact order `L ≥ 4` modulo `{±1}` (`tateRep`,
   `tateRep_eq_iff`).
2. **Formal Tate curve over `R⟦X⟧` and `TateLaurentRing R`**: base change of `TauCeti.tateCurve`
   along `q = X ^ L` (`tateQMap`, `tateCurvePS`, `tateCurveSL`), ellipticity over
   `TateLaurentRing R` (`isElliptic_tateCurveSL`), and properties of the reciprocal `j`-invariant
   (`tateRecipJPS`, `isUnit_tateCurveSL_j_mul_sub`).
3. **Ultrametric embedding and specialization**: the injective embedding `tateLaurentToAbs` into
   `WithAbs (laurentAbs (FractionRing R))` for an integral domain `R`, identifying `tateCurveSL`
   with `TauCeti.tateCurveAt` (`tateCurveSL_map_tateLaurentToAbs`), together with convergence
   bridges for power series substitution (`powerSeriesToLaurentAbs_subst_eq_tsum`,
   `powerSeriesToLaurentAbs_subst_int_eq_evalIntSeries`).
4. **Bivariate and cleared coordinate evaluations**: formal evaluation homomorphisms
   `evalAtZeroConst`, `bivariateSubst`, and `clearedSubst` (with `PowerSeries.rescale`
   equivariance), and their ultrametric comparison with `TauCeti.evalIntBivariateSeries`,
   `TauCeti.tateUniformizationX`, and `TauCeti.tateUniformizationY`
   (`powerSeriesToLaurentAbs_bivariateSubst_eq`,
   `powerSeriesToLaurentAbs_clearedSubst_tateClearedX`,
   `powerSeriesToLaurentAbs_clearedSubst_tateClearedY`).

## References

* J. Tate, *A review of non-Archimedean elliptic functions*, in *Elliptic curves, modular forms,
  & Fermat's last theorem*, International Press (1995), 162–184.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  Polynomial PowerSeries TensorProduct
open scoped ArithmeticFunction.sigma
open TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting

universe u

/-! ### 1. Index Set of `L`-Torsion Points up to `±1` and Formal Tate Curve -/

section FormalTatePoints

/-- Lexicographic order on `ZMod L × ZMod L` (by second coordinate first, then first coordinate)
used to pick one canonical representative from each `{±p}` pair of exact order `L ≥ 4`. -/
@[expose] def tateLexLt {L : ℕ} (p q : ZMod L × ZMod L) : Prop :=
  p.2.val < q.2.val ∨ (p.2.val = q.2.val ∧ p.1.val < q.1.val)

/-- Canonical representatives of elements of `(ZMod L)²` of exact order `L` modulo `{±1}`. -/
@[ext]
structure TateIndex (L : ℕ) [NeZero L] : Type where
  /-- Canonical coordinate pair `(a, b) ∈ (ZMod L)²`. -/
  val : ZMod L × ZMod L
  /-- Exact additive order `L` in `(ZMod L)²`. -/
  order_eq : addOrderOf val = L
  /-- Lexicographic normalization selecting one representative from `{±val}`. -/
  lex_lt : tateLexLt val (-val)

noncomputable instance instFintypeTateIndex (L : ℕ) [NeZero L] : Fintype (TateIndex L) :=
  let _ := Classical.decPred fun p : ZMod L × ZMod L ↦ addOrderOf p = L ∧ tateLexLt p (-p)
  Fintype.ofEquiv {p : ZMod L × ZMod L // addOrderOf p = L ∧ tateLexLt p (-p)}
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun p ↦ ⟨p.val, p.order_eq, p.lex_lt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable instance instDecidableEqTateIndex (L : ℕ) [NeZero L] : DecidableEq (TateIndex L) :=
  fun _ _ ↦ Classical.propDecidable _

/-- For `L ≥ 4`, no element of exact order `L` in `(ZMod L)²` equals its negative. -/
theorem ne_neg_of_addOrderOf_eq {L : ℕ} (h4 : 4 ≤ L) {p : ZMod L × ZMod L}
    (hp : addOrderOf p = L) : p ≠ -p := by
  intro h
  have h2 : (2 : ℕ) • p = 0 := by
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp h
  have hdvd : L ∣ 2 := hp ▸ addOrderOf_dvd_of_nsmul_eq_zero h2
  have hle : L ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- For `L ≥ 4`, every element `p ∈ (ZMod L)²` of exact order `L` has a unique canonical
representative in `TateIndex L` up to `{±1}`. -/
noncomputable def tateRep {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (p : ZMod L × ZMod L)
    (hp : addOrderOf p = L) : TateIndex L :=
  let _ := Classical.dec
  if h : tateLexLt p (-p) then ⟨p, hp, h⟩
  else ⟨-p, by simpa [addOrderOf_neg] using hp, by
    have hne : p ≠ -p := ne_neg_of_addOrderOf_eq h4 hp
    simp only [tateLexLt, not_or, not_lt, not_and] at h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact Or.inl (by simpa using hlt)
    · refine Or.inr ⟨by simpa using heq, ?_⟩
      have h1le : (-p.1).val ≤ p.1.val := h.2 heq.symm
      rcases lt_or_eq_of_le h1le with h1lt | h1eq
      · simpa using h1lt
      · exfalso
        apply hne
        ext
        · exact ZMod.val_injective L h1eq.symm
        · exact ZMod.val_injective L heq.symm⟩

theorem tateRep_val_eq_or_neg {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (p : ZMod L × ZMod L)
    (hp : addOrderOf p = L) :
    (tateRep h4 p hp).1 = p ∨ (tateRep h4 p hp).1 = -p := by
  classical
  dsimp only [tateRep]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem tateRep_eq_iff {L : ℕ} [NeZero L] (h4 : 4 ≤ L) {p q : ZMod L × ZMod L}
    (hp : addOrderOf p = L) (hq : addOrderOf q = L) :
    tateRep h4 p hp = tateRep h4 q hq ↔ p = q ∨ p = -q := by
  constructor
  · intro heq
    have hval : (tateRep h4 p hp).val = (tateRep h4 q hq).val := congrArg TateIndex.val heq
    rcases tateRep_val_eq_or_neg h4 p hp with hp1 | hp1 <;>
      rcases tateRep_val_eq_or_neg h4 q hq with hq1 | hq1
    · exact Or.inl (hp1.symm.trans (hval.trans hq1))
    · exact Or.inr (hp1.symm.trans (hval.trans hq1))
    · exact Or.inr (neg_eq_iff_eq_neg.mp (hp1.symm.trans (hval.trans hq1)))
    · exact Or.inl (neg_inj.mp (hp1.symm.trans (hval.trans hq1)))
  · intro h
    apply TateIndex.ext
    have hlex_asym : ∀ u : ZMod L × ZMod L, tateLexLt u (-u) → ¬ tateLexLt (-u) u := by
      intro u hu hnu
      rcases hu with h1 | ⟨h1, h2⟩ <;> rcases hnu with h3 | ⟨h3, h4'⟩ <;> omega
    have h1 := tateRep_val_eq_or_neg h4 p hp
    have h2 := tateRep_val_eq_or_neg h4 q hq
    have hl1 : tateLexLt (tateRep h4 p hp).val (-(tateRep h4 p hp).val) := (tateRep h4 p hp).lex_lt
    have hl2 : tateLexLt (tateRep h4 q hq).val (-(tateRep h4 q hq).val) := (tateRep h4 q hq).lex_lt
    rcases h with rfl | rfl
    · rfl
    · rcases h1 with hp1 | hp1 <;> rcases h2 with hq1 | hq1
      · exfalso
        rw [hp1] at hl1; rw [hq1] at hl2
        exact hlex_asym q hl2 (by simpa using hl1)
      · exact hp1.trans hq1.symm
      · exact hp1.trans (by simpa using hq1.symm)
      · exfalso
        rw [hp1] at hl1; rw [hq1] at hl2
        exact hlex_asym (-q) hl2 (by simpa using hl1)

/-- The `q = X ^ L` substitution homomorphism `ℤ⟦X⟧ →+* R⟦X⟧`. -/
noncomputable def tateQMap (R : Type u) [CommRing R] (L : ℕ) [NeZero L] : ℤ⟦X⟧ →+* R⟦X⟧ :=
  (PowerSeries.substAlgHom (R := R) (PowerSeries.HasSubst.X_pow (NeZero.ne L))).toRingHom.comp
    (PowerSeries.map (Int.castRingHom R))

theorem tateQMap_apply (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (f : ℤ⟦X⟧) :
    tateQMap R L f = PowerSeries.subst ((PowerSeries.X : R⟦X⟧) ^ L)
      (PowerSeries.map (Int.castRingHom R) f) := by
  exact congrFun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow (NeZero.ne L))) _

@[simp]
theorem tateQMap_X (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    tateQMap R L PowerSeries.X = (PowerSeries.X : R⟦X⟧) ^ L := by
  change PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (NeZero.ne L))
      (PowerSeries.map (Int.castRingHom R) PowerSeries.X) = _
  rw [PowerSeries.map_X, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X (PowerSeries.HasSubst.X_pow (NeZero.ne L))]

/-- The formal Tate curve over `R⟦X⟧` with parameter `q = X ^ L`. -/
@[expose] noncomputable def tateCurvePS (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    WeierstrassCurve R⟦X⟧ :=
  TauCeti.tateCurve.map (tateQMap R L)

@[simp]
theorem tateCurvePS_a₁ (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (tateCurvePS R L).a₁ = 1 := by
  simp [tateCurvePS, TauCeti.tateCurve_a₁]

@[simp]
theorem tateCurvePS_a₂ (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (tateCurvePS R L).a₂ = 0 := by
  simp [tateCurvePS, TauCeti.tateCurve_a₂]

@[simp]
theorem tateCurvePS_a₃ (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (tateCurvePS R L).a₃ = 0 := by
  simp [tateCurvePS, TauCeti.tateCurve_a₃]

@[simp]
theorem tateCurvePS_a₄ (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (tateCurvePS R L).a₄ = tateQMap R L TauCeti.tateCurve.a₄ := by
  simp [tateCurvePS]

@[simp]
theorem tateCurvePS_a₆ (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (tateCurvePS R L).a₆ = tateQMap R L TauCeti.tateCurve.a₆ := by
  simp [tateCurvePS]

theorem tateCurvePS_map_eq_self {R : Type u} [CommRing R] {L : ℕ} [NeZero L]
    (φ : R⟦X⟧ →+* R⟦X⟧) (hφ : ∀ f : ℤ⟦X⟧, φ (tateQMap R L f) = tateQMap R L f) :
    (tateCurvePS R L).map φ = tateCurvePS R L := by
  rw [tateCurvePS, WeierstrassCurve.map_map]
  congr 1
  exact RingHom.ext hφ

/-- The punctured formal disc `S_L := Localization.Away (X : R⟦X⟧)`. -/
abbrev TateLaurentRing (R : Type u) [CommRing R] : Type u :=
  Localization.Away (PowerSeries.X : R⟦X⟧)

/-- The formal Tate curve over `S_L = Localization.Away (X : R⟦X⟧)` with parameter `q = X ^ L`. -/
@[expose] noncomputable def tateCurveSL (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    WeierstrassCurve (TateLaurentRing R) :=
  (tateCurvePS R L).map (algebraMap R⟦X⟧ (TateLaurentRing R))

theorem tateCurveSL_map_eq_self {R : Type u} [CommRing R] {L : ℕ} [NeZero L]
    (φSL : TateLaurentRing R →+* TateLaurentRing R) (φPS : R⟦X⟧ →+* R⟦X⟧)
    (hPS : (tateCurvePS R L).map φPS = tateCurvePS R L)
    (hcomp : φSL.comp (algebraMap R⟦X⟧ (TateLaurentRing R)) =
      (algebraMap R⟦X⟧ (TateLaurentRing R)).comp φPS) :
    (tateCurveSL R L).map φSL = tateCurveSL R L := by
  rw [tateCurveSL, WeierstrassCurve.map_map, hcomp, ← WeierstrassCurve.map_map, hPS]

/-- The formal Tate curve over `S_L` is elliptic (its discriminant is `X ^ L` times a unit). -/
instance isElliptic_tateCurveSL (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (tateCurveSL R L).IsElliptic := by
  obtain ⟨u, -, hu, hΔ⟩ := TauCeti.exists_tateCurve_Δ_eq_X_mul
  refine ⟨?_⟩
  rw [tateCurveSL, tateCurvePS, WeierstrassCurve.map_map, WeierstrassCurve.map_Δ, hΔ, map_mul]
  simp only [RingHom.comp_apply, tateQMap_X, map_pow]
  have hXu : IsUnit (algebraMap R⟦X⟧ (TateLaurentRing R) PowerSeries.X) :=
    IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)
  exact (hXu.pow L).mul ((hu.map (tateQMap R L)).map (algebraMap R⟦X⟧ (TateLaurentRing R)))

/-- The reciprocal `j`-invariant `t = 1 / j(W_q) ∈ R⟦X⟧`, a series of `X`-order `L` with
`constantCoeff = 0`. -/
noncomputable def tateRecipJPS (R : Type u) [CommRing R] (L : ℕ) [NeZero L] : R⟦X⟧ :=
  tateQMap R L TauCeti.tateReciprocalJ

theorem tateRecipJPS_eq_subst (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    tateRecipJPS R L =
      PowerSeries.subst (PowerSeries.X ^ L)
        (PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ) := by
  change PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (NeZero.ne L))
      (PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ) = _
  rw [PowerSeries.coe_substAlgHom]

theorem constantCoeff_tateRecipJPS (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    PowerSeries.constantCoeff (tateRecipJPS R L) = 0 := by
  change PowerSeries.constantCoeff
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (NeZero.ne L))
        (PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ)) = 0
  rw [PowerSeries.coe_substAlgHom, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_subst_X_pow (NeZero.ne L)]
  simp [TauCeti.constantCoeff_tateReciprocalJ]

theorem tateRecipJPS_mul_j_eq_one (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    algebraMap R⟦X⟧ (TateLaurentRing R) (tateRecipJPS R L) * (tateCurveSL R L).j = 1 := by
  have _hc4_unit : IsUnit (tateCurveSL R L).c₄ := by
    have hu : IsUnit TauCeti.tateCurve.c₄ :=
      PowerSeries.isUnit_iff_constantCoeff.mpr
        (by rw [TauCeti.constantCoeff_tateCurve_c₄]; exact isUnit_one)
    rw [tateCurveSL, tateCurvePS, WeierstrassCurve.map_map, WeierstrassCurve.map_c₄]
    exact hu.map _
  have hmul : algebraMap R⟦X⟧ (TateLaurentRing R) (tateRecipJPS R L) * (tateCurveSL R L).c₄ ^ 3 =
      (tateCurveSL R L).Δ := by
    have h0 := congrArg ((algebraMap R⟦X⟧ (TateLaurentRing R)).comp (tateQMap R L))
      TauCeti.tateReciprocalJ_mul_c₄_pow_three
    simpa [tateRecipJPS, tateCurveSL, tateCurvePS, WeierstrassCurve.map_map,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ] using h0
  have hΔ_mul : (tateCurveSL R L).Δ * (((tateCurveSL R L).Δ'⁻¹ : (TateLaurentRing R)ˣ) :
      TateLaurentRing R) = 1 := by
    change ((tateCurveSL R L).Δ' : TateLaurentRing R) *
      (((tateCurveSL R L).Δ'⁻¹ : (TateLaurentRing R)ˣ) : TateLaurentRing R) = 1
    exact Units.mul_inv _
  rw [WeierstrassCurve.j, mul_left_comm, hmul, mul_comm, hΔ_mul]

/-- Over `S_L`, the element `j(W_q) * (j(W_q) - 1728)` is a unit (in every characteristic). -/
theorem isUnit_tateCurveSL_j_mul_sub (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    IsUnit ((tateCurveSL R L).j * ((tateCurveSL R L).j - 1728)) := by
  have hj_unit : IsUnit (tateCurveSL R L).j :=
    isUnit_iff_exists_inv.mpr ⟨_, by rw [mul_comm]; exact tateRecipJPS_mul_j_eq_one R L⟩
  have h1sub : IsUnit (1 - 1728 * tateRecipJPS R L) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul,
      constantCoeff_tateRecipJPS, mul_zero, sub_zero]
    exact isUnit_one
  have hfac : (tateCurveSL R L).j - 1728 =
      (tateCurveSL R L).j * algebraMap R⟦X⟧ (TateLaurentRing R) (1 - 1728 * tateRecipJPS R L) := by
    rw [map_sub, map_one, map_mul, map_ofNat, mul_sub, mul_one, mul_left_comm,
      mul_comm (tateCurveSL R L).j, tateRecipJPS_mul_j_eq_one, mul_one]
  rw [hfac]
  exact hj_unit.mul (hj_unit.mul (h1sub.map _))

/-- Canonical injective embedding `S_L = Localization.Away (X : R⟦X⟧) →+* WithAbs (laurentAbs K)`
for an integral domain `R` with `K = FractionRing R`. -/
noncomputable def tateLaurentToAbs (R : Type u) [CommRing R] [IsDomain R] :
    TateLaurentRing R →+* WithAbs (laurentAbs (FractionRing R)) :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : R⟦X⟧))
    (g := powerSeriesToLaurentAbs (algebraMap R (FractionRing R))) (by
      rintro ⟨_, n, rfl⟩
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
      have hn := norm_powerSeriesToLaurentAbs_X_pow (algebraMap R (FractionRing R)) n
      rw [h0, norm_zero] at hn
      exact (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℤ))).ne hn)

@[simp]
theorem tateLaurentToAbs_algebraMap (R : Type u) [CommRing R] [IsDomain R] (f : R⟦X⟧) :
    tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) f) =
      powerSeriesToLaurentAbs (algebraMap R (FractionRing R)) f :=
  IsLocalization.lift_eq _ f

theorem tateLaurentToAbs_injective (R : Type u) [CommRing R] [IsDomain R] :
    Function.Injective (tateLaurentToAbs R) := by
  intro x y hxy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (PowerSeries.X : R⟦X⟧)) x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (PowerSeries.X : R⟦X⟧)) y
  dsimp only at hxy
  rw [IsLocalization.mk'_eq_iff_eq]
  have h1 : tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) (t.1 * a)) =
      tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) (s.1 * b)) := by
    have hs : tateLaurentToAbs R (IsLocalization.mk' (TateLaurentRing R) a s) *
        tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) s.1) =
        tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) a) := by
      rw [← map_mul, IsLocalization.mk'_spec]
    have ht : tateLaurentToAbs R (IsLocalization.mk' (TateLaurentRing R) b t) *
        tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) t.1) =
        tateLaurentToAbs R (algebraMap R⟦X⟧ (TateLaurentRing R) b) := by
      rw [← map_mul, IsLocalization.mk'_spec]
    rw [map_mul, map_mul, map_mul, map_mul, ← hs, ← ht, hxy]
    ring
  rw [tateLaurentToAbs_algebraMap, tateLaurentToAbs_algebraMap] at h1
  have hab : t.1 * a = s.1 * b :=
    powerSeriesToLaurentAbs_injective (IsFractionRing.injective R (FractionRing R)) h1
  rw [hab]

private theorem equiv_powerSeriesToLaurentAbs_C {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) (r : R) :
    WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ (PowerSeries.C r)) =
      HahnSeries.single (0 : ℤ) (φ r) := by
  rw [equiv_powerSeriesToLaurentAbs, PowerSeries.map_C]
  ext j
  cases j with
  | ofNat n =>
    change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (φ r))).coeff (n : ℤ) =
      (HahnSeries.single (0 : ℤ) (φ r)).coeff (n : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C, HahnSeries.coeff_single]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  | negSucc n =>
    rw [HahnSeries.coeff_single, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range (by simp)]
    simp

/-- The element `PowerSeries.C r` in `R⟦X⟧` has norm `≤ 1` in `WithAbs (laurentAbs K)`,
and norm `= 1` when `r ≠ 0`. -/
theorem norm_powerSeriesToLaurentAbs_C_le_one {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) (r : R) :
    ‖powerSeriesToLaurentAbs φ (PowerSeries.C r)‖ ≤ 1 := by
  change laurentAbs K
    (WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ (PowerSeries.C r))) ≤ 1
  rw [equiv_powerSeriesToLaurentAbs_C]
  by_cases hr : φ r = 0
  · simp [hr]
  · rw [laurentAbs_apply_of_ne_zero (HahnSeries.single_ne_zero hr), HahnSeries.order_single hr]
    simp

theorem norm_powerSeriesToLaurentAbs_C_of_ne_zero {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {r : R} (hr : φ r ≠ 0) :
    ‖powerSeriesToLaurentAbs φ (PowerSeries.C r)‖ = 1 := by
  change laurentAbs K
    (WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ (PowerSeries.C r))) = 1
  rw [equiv_powerSeriesToLaurentAbs_C, laurentAbs_apply_of_ne_zero (HahnSeries.single_ne_zero hr),
    HahnSeries.order_single hr]
  simp

/-- Any power series `f ∈ R⟦X⟧` has norm `≤ 1` in `WithAbs (laurentAbs K)`, and if `X ^ k ∣ f`
then `‖ι f‖ ≤ 2 ^ (-k)`. -/
theorem norm_powerSeriesToLaurentAbs_le_of_forall_coeff_zero {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) (f : R⟦X⟧) (m : ℕ) (hm : ∀ n < m, PowerSeries.coeff n f = 0) :
    ‖powerSeriesToLaurentAbs φ f‖ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  change laurentAbs K (WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ f)) ≤ _
  set s : LaurentSeries K := HahnSeries.ofPowerSeries ℤ K (PowerSeries.map φ f)
  rw [equiv_powerSeriesToLaurentAbs]
  by_cases h0 : s = 0
  · change laurentAbs K s ≤ _
    rw [h0, map_zero]
    positivity
  change laurentAbs K s ≤ _
  rw [laurentAbs_apply_of_ne_zero h0]
  refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg ?_)
  by_contra hlt
  push Not at hlt
  have hlc : s.coeff s.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr h0
  cases hord : s.order with
  | ofNat n =>
    rw [hord, Int.ofNat_eq_natCast] at hlt
    rw [hord] at hlc
    have hn : n < m := by exact_mod_cast hlt
    change (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map φ f)).coeff (n : ℤ) ≠ 0 at hlc
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, hm n hn, map_zero] at hlc
    exact hlc rfl
  | negSucc n =>
    rw [hord] at hlc
    have hz : s.coeff (Int.negSucc n) = 0 := by
      dsimp only [s]
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range (by simp)
    exact hlc hz

/-- If `PowerSeries.constantCoeff a = 0`, then `‖powerSeriesToLaurentAbs φ a‖ < 1`. -/
theorem norm_powerSeriesToLaurentAbs_lt_one {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {a : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) :
    ‖powerSeriesToLaurentAbs φ a‖ < 1 := by
  have hle := norm_powerSeriesToLaurentAbs_le_of_forall_coeff_zero φ a 1 (fun n hn ↦ by
    obtain rfl : n = 0 := by omega
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact ha)
  exact hle.trans_lt (by norm_num)

/-- General convergence bridge: for any `f : R⟦X⟧` and `a : R⟦X⟧` with `constantCoeff a = 0`,
substituting `a` into `f` and embedding into `WithAbs (laurentAbs K)` agrees with the ultrametric
sum `∑' n, ι(C (coeff n f)) * (ι a) ^ n`. -/
theorem powerSeriesToLaurentAbs_subst_eq_tsum {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {a : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (f : R⟦X⟧) :
    powerSeriesToLaurentAbs φ (PowerSeries.subst a f) =
      ∑' n : ℕ, powerSeriesToLaurentAbs φ (PowerSeries.C (PowerSeries.coeff n f)) *
        (powerSeriesToLaurentAbs φ a) ^ n := by
  have hsubst : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hnorm_a : ‖powerSeriesToLaurentAbs φ a‖ < 1 := norm_powerSeriesToLaurentAbs_lt_one φ ha
  have hpow_dvd : ∀ d k : ℕ, k < d → PowerSeries.coeff k (a ^ d) = 0 := by
    intro d
    induction d with
    | zero => intro k hk; omega
    | succ d ih =>
      intro k hk
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, ha, mul_zero]
      · have hx1 : x.1 < d := by omega
        rw [ih x.1 hx1, zero_mul]
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖powerSeriesToLaurentAbs φ (PowerSeries.C (PowerSeries.coeff n f)) *
        (powerSeriesToLaurentAbs φ a) ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hnorm_a)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) n)
      (norm_powerSeriesToLaurentAbs_C_le_one φ _)
  have hsum : HasSum (fun n : ℕ ↦
      powerSeriesToLaurentAbs φ (PowerSeries.C (PowerSeries.coeff n f)) *
        (powerSeriesToLaurentAbs φ a) ^ n) (powerSeriesToLaurentAbs φ (PowerSeries.subst a f)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    let partialPS : R⟦X⟧ := ∑ n ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff n f) * a ^ n
    have hmap_partial : ∑ n ∈ Finset.range N,
        powerSeriesToLaurentAbs φ (PowerSeries.C (PowerSeries.coeff n f)) *
          (powerSeriesToLaurentAbs φ a) ^ n = powerSeriesToLaurentAbs φ partialPS := by
      simp only [partialPS, map_sum, map_mul, map_pow]
    rw [hmap_partial, ← map_sub]
    have hcoeff : ∀ k < N, PowerSeries.coeff k (partialPS - PowerSeries.subst a f) = 0 := by
      intro k hk
      rw [map_sub, sub_eq_zero, PowerSeries.coeff_subst' hsubst]
      have hsupp : Function.support (fun d : ℕ ↦
          PowerSeries.coeff d f • PowerSeries.coeff k (a ^ d)) ⊆ (Finset.range N : Set ℕ) := by
        intro d hd
        by_contra hnot
        have hle : N ≤ d := not_lt.mp (by simpa using hnot)
        exact hd (by dsimp only; rw [hpow_dvd d k (hk.trans_le hle), smul_zero])
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      simp only [partialPS, map_sum, PowerSeries.coeff_C_mul, smul_eq_mul]
    have hle := norm_powerSeriesToLaurentAbs_le_of_forall_coeff_zero φ _ N hcoeff
    have hpow_le : (2 : ℝ) ^ (-(N : ℤ)) ≤ (1 / 2 : ℝ) ^ M := by
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact (hle.trans hpow_le).trans_lt hM
  exact hsum.tsum_eq.symm

/-- For an integer power series `f : ℤ⟦X⟧` and `a ∈ R⟦X⟧` with `constantCoeff a = 0`,
`ι (subst a (map (Int.castRingHom R) f)) = evalIntSeries (ι a) _ f`. -/
theorem powerSeriesToLaurentAbs_subst_int_eq_evalIntSeries {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {a : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (f : ℤ⟦X⟧) :
    powerSeriesToLaurentAbs φ (PowerSeries.subst a (PowerSeries.map (Int.castRingHom R) f)) =
      TauCeti.evalIntSeries (powerSeriesToLaurentAbs φ a)
        (norm_powerSeriesToLaurentAbs_lt_one φ ha) f := by
  rw [powerSeriesToLaurentAbs_subst_eq_tsum φ ha, TauCeti.evalIntSeries_apply]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_map, eq_intCast]
  have hC : powerSeriesToLaurentAbs φ (PowerSeries.C ((PowerSeries.coeff n f : ℤ) : R)) =
      ((PowerSeries.coeff n f : ℤ) : WithAbs (laurentAbs K)) := by
    rw [map_intCast (PowerSeries.C (R := R)) (PowerSeries.coeff n f), map_intCast]
  rw [hC]

/-- The Tate parameter `q_Λ = ι(X ^ L)` as a unit of `WithAbs (laurentAbs (FractionRing R))`. -/
noncomputable def tateParamAbs (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) :
    (WithAbs (laurentAbs (FractionRing R)))ˣ :=
  Units.mk0 (powerSeriesToLaurentAbs (algebraMap R (FractionRing R)) ((PowerSeries.X : R⟦X⟧) ^ L))
    (fun h0 ↦ by
      have hn := norm_powerSeriesToLaurentAbs_X_pow (algebraMap R (FractionRing R)) L
      rw [h0, norm_zero] at hn
      exact (zpow_pos (by norm_num : (0 : ℝ) < 2) (-(L : ℤ))).ne hn)

theorem coe_tateParamAbs (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) :
    (tateParamAbs R L : WithAbs (laurentAbs (FractionRing R))) =
      powerSeriesToLaurentAbs (algebraMap R (FractionRing R)) ((PowerSeries.X : R⟦X⟧) ^ L) := by
  rfl

theorem norm_tateParamAbs (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) :
    ‖(tateParamAbs R L : WithAbs (laurentAbs (FractionRing R)))‖ = (2 : ℝ) ^ (-(L : ℤ)) :=
  norm_powerSeriesToLaurentAbs_X_pow (algebraMap R (FractionRing R)) L

theorem norm_tateParamAbs_lt_one (R : Type u) [CommRing R] [IsDomain R] (L : ℕ) [NeZero L] :
    ‖(tateParamAbs R L : WithAbs (laurentAbs (FractionRing R)))‖ < 1 := by
  rw [norm_tateParamAbs]
  have hL : (-(L : ℤ)) < 0 := by
    have := Nat.pos_of_ne_zero (NeZero.ne L)
    omega
  simpa using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hL

/-- Over `Λ = WithAbs (laurentAbs (FractionRing R))`, the image of `tateCurveSL R L` along
`tateLaurentToAbs R` is identically `TauCeti.tateCurveAt (tateParamAbs R L) _`. -/
theorem tateCurveSL_map_tateLaurentToAbs (R : Type u) [CommRing R] [IsDomain R] (L : ℕ)
    [NeZero L] :
    (tateCurveSL R L).map (tateLaurentToAbs R) =
      TauCeti.tateCurveAt (tateParamAbs R L) (norm_tateParamAbs_lt_one R L) := by
  rw [tateCurveSL, tateCurvePS, WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    TauCeti.tateCurveAt_def]
  congr 1
  ext f
  simp only [RingHom.comp_apply, tateLaurentToAbs_algebraMap, tateQMap, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  have hX0 : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ L) = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (NeZero.ne L)]
  exact powerSeriesToLaurentAbs_subst_int_eq_evalIntSeries
    (algebraMap R (FractionRing R)) hX0 f

/-- Evaluation of `(R⟦X⟧)⟦v⟧` at `v = b ∈ X · R⟦X⟧`, producing a ring homomorphism
`(R⟦X⟧)⟦X⟧ →+* R⟦X⟧` whose `k`-th coefficient is computed from the truncation at `k + 1`. -/
private theorem coeff_pow_eq_zero_of_constantCoeff_zero {R : Type u} [CommRing R] {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) :
    ∀ d k : ℕ, k < d → PowerSeries.coeff k (b ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hadd : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hb, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private theorem coeff_mul_pow_eq_zero_of_constantCoeff_zero {R : Type u} [CommRing R] {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) (c : R⟦X⟧) {d k : ℕ} (hk : k < d) :
    PowerSeries.coeff k (c * b ^ d) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hadd : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [coeff_pow_eq_zero_of_constantCoeff_zero hb d x.2 (by omega), mul_zero]

/-- Truncated evaluation `∑_{d < N} (coeff d F) * b ^ d` in `R⟦X⟧`. -/
private noncomputable def evalTrunc {R : Type u} [CommRing R] (b : R⟦X⟧) (N : ℕ)
    (F : (R⟦X⟧)⟦X⟧) : R⟦X⟧ :=
  ∑ d ∈ Finset.range N, PowerSeries.coeff d F * b ^ d

private theorem coeff_evalTrunc_eq_of_lt {R : Type u} [CommRing R] {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) (F : (R⟦X⟧)⟦X⟧) {k N₁ N₂ : ℕ}
    (h1 : k < N₁) (h2 : k < N₂) :
    PowerSeries.coeff k (evalTrunc b N₁ F) = PowerSeries.coeff k (evalTrunc b N₂ F) := by
  have hred : ∀ N, k < N → PowerSeries.coeff k (evalTrunc b N F) =
      PowerSeries.coeff k (evalTrunc b (k + 1) F) := by
    intro N hN
    simp only [evalTrunc, map_sum]
    symm
    refine Finset.sum_subset (Finset.range_mono hN) fun d _ hd ↦ ?_
    have hlt : k < d := by
      have : ¬ d < k + 1 := by simpa using hd
      omega
    exact coeff_mul_pow_eq_zero_of_constantCoeff_zero hb _ hlt
  exact (hred N₁ h1).trans (hred N₂ h2).symm

/-- Ring homomorphism `(R⟦X⟧)⟦X⟧ →+* R⟦X⟧` evaluating the outer variable at `b ∈ R⟦X⟧` with
`constantCoeff b = 0`. -/
noncomputable def evalAtZeroConst {R : Type u} [CommRing R] {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) : (R⟦X⟧)⟦X⟧ →+* R⟦X⟧ where
  toFun F := PowerSeries.mk fun k ↦ PowerSeries.coeff k (evalTrunc b (k + 1) F)
  map_one' := by
    ext k
    simp only [PowerSeries.coeff_mk, evalTrunc, map_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro d _ hd
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, zero_mul, map_zero]
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.succ_pos k))).elim
  map_zero' := by
    ext k
    simp [evalTrunc]
  map_add' F G := by
    ext k
    simp only [map_add, PowerSeries.coeff_mk, evalTrunc, add_mul, Finset.sum_add_distrib]
  map_mul' F G := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hfg : PowerSeries.coeff k (evalTrunc b (k + 1) F * evalTrunc b (k + 1) G) =
        PowerSeries.coeff k (evalTrunc b (k + 1) (F * G)) := by
      dsimp only [evalTrunc]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum]
      have hLHS : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          PowerSeries.coeff k ((PowerSeries.coeff i F * b ^ i) * (PowerSeries.coeff j G * b ^ j)) =
          ∑ x ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)),
            PowerSeries.coeff k ((PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) *
              b ^ (x.1 + x.2)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [pow_add]
        ring
      rw [hLHS]
      have hRHS : ∑ d ∈ Finset.range (k + 1),
            PowerSeries.coeff k (PowerSeries.coeff d (F * G) * b ^ d) =
          ∑ d ∈ Finset.range (k + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
            PowerSeries.coeff k
              ((PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) * b ^ (x.1 + x.2)) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hmul_d : PowerSeries.coeff d (F * G) =
            ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
              PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G := PowerSeries.coeff_mul d F G
        rw [hmul_d, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
      rw [hRHS]
      have hsplit : (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun x ↦ x.1 + x.2 ≤ k) =
          (Finset.range (k + 1)).biUnion (fun d ↦ Finset.HasAntidiagonal.antidiagonal d) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
          Finset.HasAntidiagonal.mem_antidiagonal]
        constructor
        · rintro ⟨⟨_, _⟩, hle⟩
          exact ⟨i + j, by omega, rfl⟩
        · rintro ⟨d, hd, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hrest : ∑ x ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
          (fun x ↦ ¬ x.1 + x.2 ≤ k),
          PowerSeries.coeff k ((PowerSeries.coeff x.1 F * PowerSeries.coeff x.2 G) *
            b ^ (x.1 + x.2)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hlt : k < x.1 + x.2 := not_le.mp (Finset.mem_filter.mp hx).2
        exact coeff_mul_pow_eq_zero_of_constantCoeff_zero hb _ hlt
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1) ×ˢ Finset.range (k + 1))
        (fun x ↦ x.1 + x.2 ≤ k), hrest, add_zero, hsplit, Finset.sum_biUnion]
      intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp hx1).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hx2))
    rw [← hfg, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadd : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      coeff_evalTrunc_eq_of_lt hb F (N₁ := x.1 + 1) (N₂ := k + 1) (Nat.lt_succ_self x.1) (by omega),
      coeff_evalTrunc_eq_of_lt hb G (N₁ := x.2 + 1) (N₂ := k + 1) (Nat.lt_succ_self x.2) (by omega)]

theorem evalAtZeroConst_C {R : Type u} [CommRing R] {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) (c : R⟦X⟧) :
    evalAtZeroConst hb (PowerSeries.C c) = c := by
  ext k
  simp only [evalAtZeroConst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    evalTrunc, map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro d _ hd
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, zero_mul, map_zero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (Nat.succ_pos k))).elim

theorem evalAtZeroConst_X {R : Type u} [CommRing R] {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) :
    evalAtZeroConst hb PowerSeries.X = b := by
  ext k
  simp only [evalAtZeroConst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  by_cases hk : k = 0
  · subst hk
    simp [evalTrunc, hb]
  · rw [coeff_evalTrunc_eq_of_lt hb PowerSeries.X (Nat.lt_succ_self k) (by omega : k < k + 2)]
    simp only [evalTrunc, map_sum]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd
      rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ (hd h).elim, zero_mul, map_zero]
    · intro h1
      exact (h1 (Finset.mem_range.mpr (by omega))).elim

/-- Ultrametric convergence of `evalAtZeroConst`: for any `F : (R⟦X⟧)⟦X⟧` and `b ∈ X · R⟦X⟧`,
`ι (evalAtZeroConst hb F) = ∑' d, ι (coeff d F) * (ι b) ^ d`. -/
theorem powerSeriesToLaurentAbs_evalAtZeroConst {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {b : R⟦X⟧} (hb : PowerSeries.constantCoeff b = 0) (F : (R⟦X⟧)⟦X⟧) :
    powerSeriesToLaurentAbs φ (evalAtZeroConst hb F) =
      ∑' d : ℕ, powerSeriesToLaurentAbs φ (PowerSeries.coeff d F) *
        (powerSeriesToLaurentAbs φ b) ^ d := by
  have hnorm_b := norm_powerSeriesToLaurentAbs_lt_one φ hb
  have hnorm_c : ∀ d : ℕ, ‖powerSeriesToLaurentAbs φ (PowerSeries.coeff d F)‖ ≤ 1 := fun d ↦ by
    simpa using norm_powerSeriesToLaurentAbs_le_of_forall_coeff_zero φ (PowerSeries.coeff d F) 0
      (fun _ hk ↦ (Nat.not_lt_zero _ hk).elim)
  have hsum_norm : Summable (fun d : ℕ ↦
      ‖powerSeriesToLaurentAbs φ (PowerSeries.coeff d F) *
        (powerSeriesToLaurentAbs φ b) ^ d‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hnorm_b)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) d) (hnorm_c d)
  refine (HasSum.tsum_eq ?_).symm
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨M, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have hpart : ∑ d ∈ Finset.range N,
      powerSeriesToLaurentAbs φ (PowerSeries.coeff d F) * (powerSeriesToLaurentAbs φ b) ^ d =
      powerSeriesToLaurentAbs φ (evalTrunc b N F) := by
    simp only [evalTrunc, map_sum, map_mul, map_pow]
  rw [hpart, ← map_sub]
  have hcoeff : ∀ k < N, PowerSeries.coeff k (evalTrunc b N F - evalAtZeroConst hb F) = 0 := by
    intro k hk
    rw [map_sub, sub_eq_zero]
    simp only [evalAtZeroConst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk]
    exact coeff_evalTrunc_eq_of_lt hb F hk (Nat.lt_succ_self k)
  have hle := norm_powerSeriesToLaurentAbs_le_of_forall_coeff_zero φ _ N hcoeff
  have hpow_le : (2 : ℝ) ^ (-(N : ℤ)) ≤ (1 / 2 : ℝ) ^ M := by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  exact (hle.trans hpow_le).trans_lt hM

/-- Bivariate substitution `R⟦u⟧⟦v⟧ →+* R⟦X⟧` sending `u ↦ a` and `v ↦ b` when
`constantCoeff a = 0` and `constantCoeff b = 0`. -/
noncomputable def bivariateSubst {R : Type u} [CommRing R] {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    R⟦X⟧⟦X⟧ →+* R⟦X⟧ :=
  (evalAtZeroConst hb).comp
    (PowerSeries.map
      (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero ha)).toRingHom)

theorem bivariateSubst_comp_tateParamHom {R : Type u} [CommRing R] {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) (f : ℤ⟦X⟧) :
    bivariateSubst ha hb (TauCeti.tateParamHom R f) =
      PowerSeries.subst (a * b) (PowerSeries.map (Int.castRingHom R) f) := by
  have hha := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hab0 : PowerSeries.constantCoeff (a * b) = 0 := by rw [map_mul, ha, zero_mul]
  have hhab : PowerSeries.HasSubst (a * b) := PowerSeries.HasSubst.of_constantCoeff_zero hab0
  have hcoeff_inner : ∀ d : ℕ,
      PowerSeries.coeff d
        (PowerSeries.map (PowerSeries.substAlgHom hha).toRingHom (TauCeti.tateParamHom R f)) =
      PowerSeries.C ((PowerSeries.coeff d f : ℤ) : R) * a ^ d := by
    intro d
    rw [PowerSeries.coeff_map]
    have hc : PowerSeries.coeff d (TauCeti.tateParamHom R f) =
        PowerSeries.C ((PowerSeries.coeff d f : ℤ) : R) * PowerSeries.X ^ d := by
      ext k
      rw [TauCeti.coeff_coeff_tateParamHom, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]
    rw [hc, map_mul, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_C, PowerSeries.subst_X hha]
    rfl
  ext k
  simp only [bivariateSubst, evalAtZeroConst, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_subst' hhab]
  have hsupp : Function.support (fun d : ℕ ↦
      PowerSeries.coeff d (PowerSeries.map (Int.castRingHom R) f) •
        PowerSeries.coeff k ((a * b) ^ d)) ⊆ (Finset.range (k + 1) : Set ℕ) := by
    intro d hd
    by_contra hnot
    have hlt : k < d := by
      have : ¬ d < k + 1 := by simpa using hnot
      omega
    have hab0 : PowerSeries.constantCoeff (a * b) = 0 := by rw [map_mul, ha, zero_mul]
    exact hd (by dsimp only; rw [coeff_pow_eq_zero_of_constantCoeff_zero hab0 d k hlt, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [evalTrunc, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [hcoeff_inner d, PowerSeries.coeff_map, eq_intCast, mul_assoc, ← mul_pow,
    PowerSeries.coeff_C_mul, smul_eq_mul]

/-- Bivariate substitution of an integral series agrees with `TauCeti.evalIntBivariateSeries`
under `powerSeriesToLaurentAbs`. -/
theorem powerSeriesToLaurentAbs_bivariateSubst_eq {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {a b : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    (hb : PowerSeries.constantCoeff b = 0) (f : ℤ⟦X⟧⟦X⟧) :
    powerSeriesToLaurentAbs φ
      (bivariateSubst ha hb (PowerSeries.map (PowerSeries.map (Int.castRingHom R)) f)) =
      TauCeti.evalIntBivariateSeries
        (powerSeriesToLaurentAbs φ a) (norm_powerSeriesToLaurentAbs_lt_one φ ha)
        (powerSeriesToLaurentAbs φ b) (norm_powerSeriesToLaurentAbs_lt_one φ hb) f := by
  have _hha := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [bivariateSubst, RingHom.comp_apply, powerSeriesToLaurentAbs_evalAtZeroConst φ hb,
    TauCeti.evalIntBivariateSeries_apply]
  refine tsum_congr fun d ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  rw [powerSeriesToLaurentAbs_subst_int_eq_evalIntSeries φ ha, TauCeti.evalIntSeries_apply]

/-- `PowerSeries.rescale c` commutes with `evalAtZeroConst`. -/
theorem rescale_evalAtZeroConst {R : Type u} [CommRing R] (c : R) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0)
    (hb' : PowerSeries.constantCoeff (PowerSeries.rescale c b) = 0) (F : R⟦X⟧⟦X⟧) :
    PowerSeries.rescale c (evalAtZeroConst hb F) =
      evalAtZeroConst hb' (PowerSeries.map (PowerSeries.rescale c) F) := by
  ext k
  rw [PowerSeries.coeff_rescale]
  simp only [evalAtZeroConst, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, evalTrunc]
  rw [← PowerSeries.coeff_rescale, map_sum]
  refine congrArg (PowerSeries.coeff k) (Finset.sum_congr rfl fun d _ ↦ ?_)
  rw [map_mul, map_pow, PowerSeries.coeff_map]

/-- `PowerSeries.rescale c` commutes with `bivariateSubst`. -/
theorem rescale_bivariateSubst {R : Type u} [CommRing R] (c : R) {a b : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0)
    (ha' : PowerSeries.constantCoeff (PowerSeries.rescale c a) = 0)
    (hb' : PowerSeries.constantCoeff (PowerSeries.rescale c b) = 0) (F : R⟦X⟧⟦X⟧) :
    PowerSeries.rescale c (bivariateSubst ha hb F) = bivariateSubst ha' hb' F := by
  rw [bivariateSubst, RingHom.comp_apply, rescale_evalAtZeroConst c hb hb', bivariateSubst,
    RingHom.comp_apply]
  congr 1
  ext d k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom]
  have hha := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hha' := PowerSeries.HasSubst.of_constantCoeff_zero ha'
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_subst' hha, PowerSeries.coeff_subst' hha']
  have hsupp₁ : Function.support (fun m : ℕ ↦
      PowerSeries.coeff m (PowerSeries.coeff d F) • PowerSeries.coeff k (a ^ m)) ⊆
      (Finset.range (k + 1) : Set ℕ) := by
    intro m hm
    by_contra hnot
    have hlt : k < m := by
      have : ¬ m < k + 1 := by simpa using hnot
      omega
    exact hm (by dsimp only; rw [coeff_pow_eq_zero_of_constantCoeff_zero ha m k hlt, smul_zero])
  have hsupp₂ : Function.support (fun m : ℕ ↦
      PowerSeries.coeff m (PowerSeries.coeff d F) •
        PowerSeries.coeff k (PowerSeries.rescale c a ^ m)) ⊆
      (Finset.range (k + 1) : Set ℕ) := by
    intro m hm
    by_contra hnot
    have hlt : k < m := by
      have : ¬ m < k + 1 := by simpa using hnot
      omega
    exact hm (by dsimp only; rw [coeff_pow_eq_zero_of_constantCoeff_zero ha' m k hlt, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, ← map_pow (PowerSeries.rescale c), PowerSeries.coeff_rescale]
  ring

/-- Evaluation of `(Polynomial ℤ)⟦v⟧` at `u = r ∈ R` and `v = b ∈ X · R⟦X⟧`. -/
noncomputable def clearedSubst {R : Type u} [CommRing R] (r : R) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) : (Polynomial ℤ)⟦X⟧ →+* R⟦X⟧ :=
  (evalAtZeroConst hb).comp
    (PowerSeries.map (PowerSeries.C.comp (Polynomial.eval₂RingHom (Int.castRingHom R) r)))

theorem clearedSubst_C {R : Type u} [CommRing R] (r : R) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) (p : Polynomial ℤ) :
    clearedSubst r hb (PowerSeries.C p) =
      PowerSeries.C (Polynomial.eval₂ (Int.castRingHom R) r p) := by
  rw [clearedSubst, RingHom.comp_apply, PowerSeries.map_C, evalAtZeroConst_C]
  rfl

/-- `PowerSeries.rescale c` fixes constant power series `PowerSeries.C r`. -/
theorem rescale_C_eq {R : Type u} [CommRing R] (c r : R) :
    PowerSeries.rescale c (PowerSeries.C r) = PowerSeries.C r := by
  ext k
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  cases k <;> simp

/-- `PowerSeries.rescale c` commutes with `clearedSubst`. -/
theorem rescale_clearedSubst {R : Type u} [CommRing R] (c r : R) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0)
    (hb' : PowerSeries.constantCoeff (PowerSeries.rescale c b) = 0) (F : (Polynomial ℤ)⟦X⟧) :
    PowerSeries.rescale c (clearedSubst r hb F) = clearedSubst r hb' F := by
  rw [clearedSubst, RingHom.comp_apply, rescale_evalAtZeroConst c hb hb', clearedSubst,
    RingHom.comp_apply]
  congr 1
  ext d k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.comp_apply, rescale_C_eq]

theorem clearedSubst_tateClearedParamHom {R : Type u} [CommRing R] (r : R) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) (f : ℤ⟦X⟧) :
    clearedSubst r hb (TauCeti.tateClearedParamHom f) =
      PowerSeries.subst (PowerSeries.C r * b) (PowerSeries.map (Int.castRingHom R) f) := by
  have hrb0 : PowerSeries.constantCoeff (PowerSeries.C r * b) = 0 := by
    rw [map_mul, hb, mul_zero]
  have hhrb := PowerSeries.HasSubst.of_constantCoeff_zero hrb0
  ext k
  simp only [clearedSubst, evalAtZeroConst, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_subst' hhrb]
  have hsupp : Function.support (fun d : ℕ ↦
      PowerSeries.coeff d (PowerSeries.map (Int.castRingHom R) f) •
        PowerSeries.coeff k ((PowerSeries.C r * b) ^ d)) ⊆ (Finset.range (k + 1) : Set ℕ) := by
    intro d hd
    by_contra hnot
    have hlt : k < d := by
      have : ¬ d < k + 1 := by simpa using hnot
      omega
    exact hd (by dsimp only; rw [coeff_pow_eq_zero_of_constantCoeff_zero hrb0 d k hlt, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [evalTrunc, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [PowerSeries.coeff_map, TauCeti.coeff_tateClearedParamHom, RingHom.comp_apply,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, eq_intCast, mul_pow,
    ← map_pow (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul, smul_eq_mul]
  ring

/-- Evaluation of `tateClearedX` and `tateClearedY` on the unit circle agrees with
`(1 - u) ^ 2 * tateUniformizationX` and `(1 - u) ^ 3 * tateUniformizationY`. -/
private theorem hasSum_sum_divisors_intCast_mul_pow_abs {K : Type u} [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (a : ℕ → ℤ) (F : K → K)
    (hF : ∀ r : K, ‖r‖ < 1 → ∑' m : ℕ, (a (m + 1) : K) * r ^ (m + 1) = F r) {s : K}
    (hs : ‖s‖ ≤ 1) {q : K} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ (∑ d ∈ N.divisors, (a d : K) * s ^ d) * q ^ N)
      (∑' c : ℕ, F (q ^ (c + 1) * s)) := by
  have hg (d : ℕ) : ‖(a d : K) * s ^ d‖ ≤ 1 := by
    rw [norm_mul, norm_pow, ← one_mul 1]
    exact mul_le_mul (IsUltrametricDist.norm_intCast_le_one K _) (pow_le_one₀ (norm_nonneg _) hs)
      (by positivity) zero_le_one
  convert TauCeti.hasSum_sum_divisors_mul_pow hg hq using 1
  refine tsum_congr fun c ↦ ?_
  have hr : ‖q ^ (c + 1) * s‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) hs).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero c))
  rw [← hF _ hr]
  refine tsum_congr fun m ↦ ?_
  rw [mul_pow, pow_mul]
  ring

theorem powerSeriesToLaurentAbs_clearedSubst_tateClearedX {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {r : R} {b : R⟦X⟧} (hb : PowerSeries.constantCoeff b = 0)
    (hr0 : φ r ≠ 0) (hr1 : φ r ≠ 1) (hb0 : powerSeriesToLaurentAbs φ b ≠ 0) :
    let u : (WithAbs (laurentAbs K))ˣ := Units.mk0 (powerSeriesToLaurentAbs φ (PowerSeries.C r))
      (fun h0 ↦ by
        have := norm_powerSeriesToLaurentAbs_C_of_ne_zero φ hr0
        rw [h0, norm_zero] at this
        norm_num at this)
    let q : (WithAbs (laurentAbs K))ˣ := u * Units.mk0 (powerSeriesToLaurentAbs φ b) hb0
    powerSeriesToLaurentAbs φ (clearedSubst r hb TauCeti.tateClearedX) =
      (1 - (u : WithAbs (laurentAbs K))) ^ 2 * TauCeti.tateUniformizationX q u := by
  intro u q
  have hu : ‖(u : WithAbs (laurentAbs K))‖ = 1 := norm_powerSeriesToLaurentAbs_C_of_ne_zero φ hr0
  have hb_lt : ‖powerSeriesToLaurentAbs φ b‖ < 1 := norm_powerSeriesToLaurentAbs_lt_one φ hb
  have hq : ‖(q : WithAbs (laurentAbs K))‖ < 1 := by
    change ‖(u : WithAbs (laurentAbs K)) * powerSeriesToLaurentAbs φ b‖ < 1
    rw [norm_mul, hu, one_mul]
    exact hb_lt
  have hu₁ : (u : WithAbs (laurentAbs K)) ≠ 1 := by
    intro h1
    have hEq := congrArg (fun x ↦ (WithAbs.equiv (laurentAbs K) x).coeff 0) h1
    have hL : (WithAbs.equiv (laurentAbs K) (u : WithAbs (laurentAbs K))).coeff 0 = φ r := by
      change (WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ (PowerSeries.C r))).coeff 0 =
        φ r
      rw [equiv_powerSeriesToLaurentAbs_C, HahnSeries.coeff_single]
      simp
    have hR : (WithAbs.equiv (laurentAbs K) (1 : WithAbs (laurentAbs K))).coeff 0 = 1 := by
      change (1 : LaurentSeries K).coeff 0 = 1
      simp
    exact hr1 (hL.symm.trans (hEq.trans hR))
  have hui : ‖(u : WithAbs (laurentAbs K))⁻¹‖ ≤ 1 := by rw [norm_inv, hu, inv_one]
  have hF (s : WithAbs (laurentAbs K)) (hs : ‖s‖ < 1) :
      ∑' m : ℕ, (((m + 1 : ℕ) : ℤ) : WithAbs (laurentAbs K)) * s ^ (m + 1) = s / (1 - s) ^ 2 := by
    simpa only [Int.cast_natCast] using TauCeti.tsum_natCast_succ_mul_pow_succ s hs
  have hA := hasSum_sum_divisors_intCast_mul_pow_abs (fun d ↦ (d : ℤ)) _ hF hu.le hq
  have hB := hasSum_sum_divisors_intCast_mul_pow_abs (fun d ↦ (d : ℤ)) _ hF hui hq
  have hS := (TauCeti.summable_divisorSumSeries 1 hq).hasSum
  have hdiv_eq : powerSeriesToLaurentAbs φ b = (q : WithAbs (laurentAbs K)) / u := by
    change powerSeriesToLaurentAbs φ b =
      ((u : WithAbs (laurentAbs K)) * powerSeriesToLaurentAbs φ b) / u
    rw [mul_div_cancel_left₀ _ u.ne_zero]
  have hterm : ∀ N : ℕ,
      Polynomial.aeval (u : WithAbs (laurentAbs K))
        (∑ d ∈ N.divisors, (d : Polynomial ℤ) * (Polynomial.X ^ (N + d) +
          Polynomial.X ^ (N - d) - 2 * Polynomial.X ^ N)) *
        ((q : WithAbs (laurentAbs K)) / u) ^ N =
      (∑ d ∈ N.divisors, (d : WithAbs (laurentAbs K)) * (u : WithAbs (laurentAbs K)) ^ d) *
          (q : WithAbs (laurentAbs K)) ^ N +
        (∑ d ∈ N.divisors, (d : WithAbs (laurentAbs K)) * (u : WithAbs (laurentAbs K))⁻¹ ^ d) *
          (q : WithAbs (laurentAbs K)) ^ N -
        2 * ((σ 1 N : WithAbs (laurentAbs K)) * (q : WithAbs (laurentAbs K)) ^ N) := by
    intro N
    rw [ArithmeticFunction.sigma_one_apply]
    push_cast
    rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.divisor_le hd)
    simp only [map_mul, map_add, map_sub, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X,
      Nat.add_sub_cancel_left, div_pow, inv_pow]
    have hu0 : (u : WithAbs (laurentAbs K)) ≠ 0 := u.ne_zero
    field_simp [hu0]
    ring
  have hP := ((hA.add hB).sub (hS.mul_left 2)).congr_fun fun N ↦ (by
    simpa only [Int.cast_natCast] using hterm N)
  have heval_poly : ∀ p : Polynomial ℤ,
      powerSeriesToLaurentAbs φ (PowerSeries.C (Polynomial.eval₂RingHom (Int.castRingHom R) r p)) =
        Polynomial.aeval (u : WithAbs (laurentAbs K)) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, map_pow, map_mul, map_pow, map_mul,
        map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hC : powerSeriesToLaurentAbs φ (PowerSeries.C (Int.castRingHom R c)) =
          (c : WithAbs (laurentAbs K)) := by
        change powerSeriesToLaurentAbs φ (PowerSeries.C (c : R)) = _
        rw [map_intCast (PowerSeries.C (R := R)) c, map_intCast]
      rw [hC, eq_intCast]
      rfl
  rw [TauCeti.tateClearedX_def, map_add, map_mul]
  simp only [clearedSubst, RingHom.comp_apply, PowerSeries.map_C, evalAtZeroConst_C, map_add,
    map_mul, heval_poly, powerSeriesToLaurentAbs_evalAtZeroConst φ hb]
  have htsum : (∑' d : ℕ,
      powerSeriesToLaurentAbs φ
        (PowerSeries.coeff d
          (PowerSeries.map (PowerSeries.C.comp (Polynomial.eval₂RingHom (Int.castRingHom R) r))
            (PowerSeries.mk fun N ↦ ∑ d ∈ N.divisors, (d : Polynomial ℤ) *
              (Polynomial.X ^ (N + d) + Polynomial.X ^ (N - d) - 2 * Polynomial.X ^ N)))) *
        (powerSeriesToLaurentAbs φ b) ^ d) =
      ∑' N : ℕ, Polynomial.aeval (u : WithAbs (laurentAbs K))
        (∑ d ∈ N.divisors, (d : Polynomial ℤ) * (Polynomial.X ^ (N + d) +
          Polynomial.X ^ (N - d) - 2 * Polynomial.X ^ N)) *
        ((q : WithAbs (laurentAbs K)) / u) ^ N := by
    refine tsum_congr fun N ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, RingHom.comp_apply, heval_poly, hdiv_eq]
  rw [htsum, hP.tsum_eq, ← TauCeti.divisorSumAt_def, TauCeti.tateUniformizationX_eq_tsum_nat q hq u]
  have h₁ : (1 : WithAbs (laurentAbs K)) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu₁)
  simp only [Polynomial.aeval_X, map_pow, map_sub, map_one]
  field_simp [h₁]
  ring

theorem powerSeriesToLaurentAbs_clearedSubst_tateClearedY {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) {r : R} {b : R⟦X⟧} (hb : PowerSeries.constantCoeff b = 0)
    (hr0 : φ r ≠ 0) (hr1 : φ r ≠ 1) (hb0 : powerSeriesToLaurentAbs φ b ≠ 0) :
    let u : (WithAbs (laurentAbs K))ˣ := Units.mk0 (powerSeriesToLaurentAbs φ (PowerSeries.C r))
      (fun h0 ↦ by
        have := norm_powerSeriesToLaurentAbs_C_of_ne_zero φ hr0
        rw [h0, norm_zero] at this
        norm_num at this)
    let q : (WithAbs (laurentAbs K))ˣ := u * Units.mk0 (powerSeriesToLaurentAbs φ b) hb0
    powerSeriesToLaurentAbs φ (clearedSubst r hb TauCeti.tateClearedY) =
      (1 - (u : WithAbs (laurentAbs K))) ^ 3 * TauCeti.tateUniformizationY q u := by
  intro u q
  have hu : ‖(u : WithAbs (laurentAbs K))‖ = 1 := norm_powerSeriesToLaurentAbs_C_of_ne_zero φ hr0
  have hb_lt : ‖powerSeriesToLaurentAbs φ b‖ < 1 := norm_powerSeriesToLaurentAbs_lt_one φ hb
  have hq : ‖(q : WithAbs (laurentAbs K))‖ < 1 := by
    change ‖(u : WithAbs (laurentAbs K)) * powerSeriesToLaurentAbs φ b‖ < 1
    rw [norm_mul, hu, one_mul]
    exact hb_lt
  have hu₁ : (u : WithAbs (laurentAbs K)) ≠ 1 := by
    intro h1
    have hEq := congrArg (fun x ↦ (WithAbs.equiv (laurentAbs K) x).coeff 0) h1
    have hL : (WithAbs.equiv (laurentAbs K) (u : WithAbs (laurentAbs K))).coeff 0 = φ r := by
      change (WithAbs.equiv (laurentAbs K) (powerSeriesToLaurentAbs φ (PowerSeries.C r))).coeff 0 =
        φ r
      rw [equiv_powerSeriesToLaurentAbs_C, HahnSeries.coeff_single]
      simp
    have hR : (WithAbs.equiv (laurentAbs K) (1 : WithAbs (laurentAbs K))).coeff 0 = 1 := by
      change (1 : LaurentSeries K).coeff 0 = 1
      simp
    exact hr1 (hL.symm.trans (hEq.trans hR))
  have hui : ‖(u : WithAbs (laurentAbs K))⁻¹‖ ≤ 1 := by rw [norm_inv, hu, inv_one]
  have hF₁ (s : WithAbs (laurentAbs K)) (hs : ‖s‖ < 1) :
      ∑' m : ℕ, ((((m + 1).choose 2 : ℕ) : ℤ) : WithAbs (laurentAbs K)) * s ^ (m + 1) =
        s ^ 2 / (1 - s) ^ 3 := by
    simpa only [Int.cast_natCast] using TauCeti.tsum_choose_two_mul_pow_succ s hs
  have hF₂ (s : WithAbs (laurentAbs K)) (hs : ‖s‖ < 1) :
      ∑' m : ℕ, ((-(m + 1 + 1).choose 2 : ℤ) : WithAbs (laurentAbs K)) * s ^ (m + 1) =
        -s / (1 - s) ^ 3 := by
    simpa only [Int.cast_neg, Int.cast_natCast] using TauCeti.tsum_neg_choose_two_mul_pow_succ s hs
  have hA := hasSum_sum_divisors_intCast_mul_pow_abs (fun d ↦ (d.choose 2 : ℤ)) _ hF₁ hu.le hq
  have hB := hasSum_sum_divisors_intCast_mul_pow_abs (fun d ↦ -((d + 1).choose 2 : ℤ)) _ hF₂ hui hq
  have hS := (TauCeti.summable_divisorSumSeries 1 hq).hasSum
  have hdiv_eq : powerSeriesToLaurentAbs φ b = (q : WithAbs (laurentAbs K)) / u := by
    change powerSeriesToLaurentAbs φ b =
      ((u : WithAbs (laurentAbs K)) * powerSeriesToLaurentAbs φ b) / u
    rw [mul_div_cancel_left₀ _ u.ne_zero]
  have hterm : ∀ N : ℕ,
      Polynomial.aeval (u : WithAbs (laurentAbs K))
        (∑ d ∈ N.divisors, ((d.choose 2 : Polynomial ℤ) * Polynomial.X ^ (N + d) -
          ((d + 1).choose 2 : Polynomial ℤ) * Polynomial.X ^ (N - d) +
            (d : Polynomial ℤ) * Polynomial.X ^ N)) *
        ((q : WithAbs (laurentAbs K)) / u) ^ N =
      (∑ d ∈ N.divisors, ((d.choose 2 : ℕ) : WithAbs (laurentAbs K)) *
          (u : WithAbs (laurentAbs K)) ^ d) * (q : WithAbs (laurentAbs K)) ^ N +
        (∑ d ∈ N.divisors, -(((d + 1).choose 2 : ℕ) : WithAbs (laurentAbs K)) *
          (u : WithAbs (laurentAbs K))⁻¹ ^ d) * (q : WithAbs (laurentAbs K)) ^ N +
        (σ 1 N : WithAbs (laurentAbs K)) * (q : WithAbs (laurentAbs K)) ^ N := by
    intro N
    rw [ArithmeticFunction.sigma_one_apply]
    push_cast
    rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.divisor_le hd)
    simp only [map_mul, map_add, map_sub, map_pow, map_natCast, Polynomial.aeval_X,
      Nat.add_sub_cancel_left, div_pow, inv_pow]
    have hu0 : (u : WithAbs (laurentAbs K)) ≠ 0 := u.ne_zero
    field_simp [hu0]
    ring
  have hP := ((hA.add hB).add hS).congr_fun fun N ↦ (by
    simpa only [Int.cast_neg, Int.cast_natCast] using hterm N)
  have heval_poly : ∀ p : Polynomial ℤ,
      powerSeriesToLaurentAbs φ (PowerSeries.C (Polynomial.eval₂RingHom (Int.castRingHom R) r p)) =
        Polynomial.aeval (u : WithAbs (laurentAbs K)) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, map_pow, map_mul, map_pow, map_mul,
        map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hC : powerSeriesToLaurentAbs φ (PowerSeries.C (Int.castRingHom R c)) =
          (c : WithAbs (laurentAbs K)) := by
        change powerSeriesToLaurentAbs φ (PowerSeries.C (c : R)) = _
        rw [map_intCast (PowerSeries.C (R := R)) c, map_intCast]
      rw [hC, eq_intCast]
      rfl
  rw [TauCeti.tateClearedY_def, map_add, map_mul]
  simp only [clearedSubst, RingHom.comp_apply, PowerSeries.map_C, evalAtZeroConst_C, map_add,
    map_mul, heval_poly, powerSeriesToLaurentAbs_evalAtZeroConst φ hb]
  have htsum : (∑' d : ℕ,
      powerSeriesToLaurentAbs φ
        (PowerSeries.coeff d
          (PowerSeries.map (PowerSeries.C.comp (Polynomial.eval₂RingHom (Int.castRingHom R) r))
            (PowerSeries.mk fun N ↦ ∑ d ∈ N.divisors, ((d.choose 2 : Polynomial ℤ) *
              Polynomial.X ^ (N + d) - ((d + 1).choose 2 : Polynomial ℤ) * Polynomial.X ^ (N - d) +
              (d : Polynomial ℤ) * Polynomial.X ^ N)))) *
        (powerSeriesToLaurentAbs φ b) ^ d) =
      ∑' N : ℕ, Polynomial.aeval (u : WithAbs (laurentAbs K))
        (∑ d ∈ N.divisors, ((d.choose 2 : Polynomial ℤ) * Polynomial.X ^ (N + d) -
          ((d + 1).choose 2 : Polynomial ℤ) * Polynomial.X ^ (N - d) +
            (d : Polynomial ℤ) * Polynomial.X ^ N)) *
        ((q : WithAbs (laurentAbs K)) / u) ^ N := by
    refine tsum_congr fun N ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, RingHom.comp_apply, heval_poly, hdiv_eq]
  rw [htsum, hP.tsum_eq, ← TauCeti.divisorSumAt_def, TauCeti.tateUniformizationY_eq_tsum_nat q hq u]
  have h₁ : (1 : WithAbs (laurentAbs K)) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu₁)
  simp only [Polynomial.aeval_X, map_pow, map_sub, map_one]
  field_simp [h₁]
  ring

end FormalTatePoints

end PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting
