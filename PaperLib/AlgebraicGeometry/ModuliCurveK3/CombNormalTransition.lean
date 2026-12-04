module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalCharts.EvalRange
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalCharts.Realization

import Mathlib.Tactic.FieldSimp

/-!
# Normal-Bundle Chart Transitions and `U₀₁` Coordinate Extraction

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`), this module establishes:

1. **Chart-transition compatibility** (`realizesQ_iff_transport_of_chartGlue`): `RealizesQ`
   is preserved in both directions by any localization isomorphism `e : Away s0 ≃ₐ[k] Away s1`
   compatible with `chartGlueEquiv` (covering `chartGlueEquiv` itself, `nodeGlueEquiv`, and its
   inverse).
2. **Coordinate extraction on `U₀₁`** (`exists_q_of_normal_U01`): every normal section on
   `Localization.Away yZero` realizes a canonical tuple `q : Fin (s + 1) → Fin (r - 1) → RatFunc k`.

## Main declarations

* `AlgebraicGeometry.realizesQ_iff_transport_of_chartGlue`: equivalence of `RealizesQ` across any
  localization isomorphism compatible with `chartGlueEquiv`.
* `AlgebraicGeometry.exists_q_of_normal_U01`: extraction of a canonical `𝒪(r + 2)` normal
  coordinate tuple `q` realized by any normal section on `U₀₁ = Localization.Away yZero`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (qFromU uFromQ_qFromU chartGlueEquiv_compLin
  compLocalGen0_chartGlue_compat compPt eval_homCoord_affineVeronesePt)

section NormalTransition

variable {k : Type*} [Field k] {r s : ℕ}

private theorem chartGlue_locComp_equiv (hr : 2 ≤ r) (C : RationalComb k r s)
    (s0 s1 : MvPolynomial (Fin r) k)
    (e : Localization.Away s0 ≃ₐ[k] Localization.Away s1)
    (h0 : IsUnit (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)
      (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))))
    (h1 : IsUnit (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s1)
      (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)))))
    (hsq : e.toAlgHom.comp
        (IsLocalization.Away.liftAlgHom
          (S := Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))
          (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) (Localization.Away s0))
          (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr))) h0) =
      (IsLocalization.Away.liftAlgHom
        (S := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))
        (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) (Localization.Away s1))
        (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) h1).comp
        (chartGlueEquiv k (Nat.le_of_succ_le hr)).toAlgHom)
    (α : Fin (s + 1)) :
    let f0' := s0 * compLin C α 0 0
    let f1' := s1 * compLin C α (Fin.last r) 0
    let S0' := Localization.Away f0'
    let S1' := Localization.Away f1'
    ∃ e' : S0' ≃ₐ[k] S1',
      (∀ x : Localization.Away s0, e' (locAwayLiftOfDvd (dvd_mul_right s0 _) x) =
        locAwayLiftOfDvd (dvd_mul_right s1 _) (e x)) ∧
      (∀ l : Fin (r - 1),
        e' (locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0) (compLocalGen0 hr C α 0 l)) =
          locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1)
            (compLocalGen0 hr C α (Fin.last r) l)) ∧
      (∀ (hs0 : evChartComp C α 0 s0 ≠ 0) (hs1 : evChartComp C α (Fin.last r) s1 ≠ 0) (x : S0'),
        evLocComp C α (Fin.last r) f1'
          (evChartComp_mul_compLin0_ne_zero C α (Fin.last r) (compG_ne_zero C α) hs1) (e' x) =
        evLocComp C α 0 f0'
          (evChartComp_mul_compLin0_ne_zero C α 0 (compF_ne_zero C α) hs0) x) ∧
      (evChartComp C α 0 s0 ≠ 0 ↔ evChartComp C α (Fin.last r) s1 ≠ 0) := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let S0 := Localization.Away s0
  let S1 := Localization.Away s1
  let ι0 : Localization.Away xLast →ₐ[k] S0 :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away xLast)
      (f := IsScalarTower.toAlgHom k P S0) xLast h0
  let ι1 : Localization.Away yZero →ₐ[k] S1 :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away yZero)
      (f := IsScalarTower.toAlgHom k P S1) yZero h1
  have hι0_alg : ∀ p : P, ι0 (algebraMap P _ p) = algebraMap P S0 p := fun p ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq xLast h0 p)
  have hι1_alg : ∀ p : P, ι1 (algebraMap P _ p) = algebraMap P S1 p := fun p ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq yZero h1 p)
  have hsq' : e.toAlgHom.comp ι0 = ι1.comp (chartGlueEquiv k hr1).toAlgHom := hsq
  have he_lin : e (algebraMap P S0 (compLin C α 0 0)) =
      algebraMap P S1 (compLin C α (Fin.last r) 0) *
        ι1 (IsLocalization.Away.invSelf yZero) := by
    have h := AlgHom.congr_fun hsq' (algebraMap P _ (compLin C α 0 0))
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hι0_alg] at h
    rw [h, chartGlueEquiv_compLin hr1 C α 0, map_mul, hι1_alg]
  let f0' := s0 * compLin C α 0 0
  let f1' := s1 * compLin C α (Fin.last r) 0
  let S0' := Localization.Away f0'
  let S1' := Localization.Away f1'
  let j0 : S0 →ₐ[k] S0' :=
    IsLocalization.Away.liftAlgHom (S := S0) (f := IsScalarTower.toAlgHom k P S0') s0
      (isUnit_of_dvd_unit (map_dvd (algebraMap P S0') (dvd_mul_right s0 _))
        (IsLocalization.Away.algebraMap_isUnit f0'))
  let j1 : S1 →ₐ[k] S1' :=
    IsLocalization.Away.liftAlgHom (S := S1) (f := IsScalarTower.toAlgHom k P S1') s1
      (isUnit_of_dvd_unit (map_dvd (algebraMap P S1') (dvd_mul_right s1 _))
        (IsLocalization.Away.algebraMap_isUnit f1'))
  have hj0_eq : j0.toRingHom = locAwayLiftOfDvd (dvd_mul_right s0 (compLin C α 0 0)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s0)
    refine RingHom.ext fun p ↦ ?_
    change j0 (algebraMap P S0 p) =
      locAwayLiftOfDvd (dvd_mul_right s0 (compLin C α 0 0)) (algebraMap P S0 p)
    rw [locAwayLiftOfDvd_algebraMap]
    exact (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq ..)
  have hj1_eq : j1.toRingHom =
      locAwayLiftOfDvd (dvd_mul_right s1 (compLin C α (Fin.last r) 0)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s1)
    refine RingHom.ext fun p ↦ ?_
    change j1 (algebraMap P S1 p) =
      locAwayLiftOfDvd (dvd_mul_right s1 (compLin C α (Fin.last r) 0)) (algebraMap P S1 p)
    rw [locAwayLiftOfDvd_algebraMap]
    exact (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq ..)
  have hinv_mul_y0 : IsLocalization.Away.invSelf yZero *
      algebraMap P (Localization.Away yZero) yZero = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf yZero
  have hu_f0' : IsUnit ((j1.comp e.toAlgHom) (algebraMap P S0 f0')) := by
    rw [map_mul, map_mul]
    have hu_s0 : IsUnit (j1 (e (algebraMap P S0 s0))) :=
      ((IsLocalization.Away.algebraMap_isUnit s0).map e.toRingHom).map j1.toRingHom
    have hu_y0inv : IsUnit (ι1 (IsLocalization.Away.invSelf yZero)) :=
      (isUnit_iff_exists_inv.mpr ⟨algebraMap P _ yZero, hinv_mul_y0⟩).map ι1.toRingHom
    have hu_l1 : IsUnit (j1 (algebraMap P S1 (compLin C α (Fin.last r) 0))) := by
      change IsUnit (j1.toRingHom (algebraMap P S1 (compLin C α (Fin.last r) 0)))
      rw [hj1_eq, locAwayLiftOfDvd_algebraMap]
      exact isUnit_of_dvd_unit (map_dvd (algebraMap P S1') (dvd_mul_left _ s1))
        (IsLocalization.Away.algebraMap_isUnit f1')
    have hu_l0 : IsUnit (j1 (e (algebraMap P S0 (compLin C α 0 0)))) := by
      rw [he_lin, map_mul]
      exact hu_l1.mul (hu_y0inv.map j1.toRingHom)
    exact hu_s0.mul hu_l0
  have he_lin_symm : e.symm (algebraMap P S1 (compLin C α (Fin.last r) 0)) =
      algebraMap P S0 (compLin C α 0 0) * e.symm (ι1 (algebraMap P _ yZero)) := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply, he_lin, mul_assoc,
      ← map_mul, hinv_mul_y0, map_one, mul_one]
  have hu_f1' : IsUnit ((j0.comp e.symm.toAlgHom) (algebraMap P S1 f1')) := by
    rw [map_mul, map_mul]
    have hu_s1 : IsUnit (j0 (e.symm (algebraMap P S1 s1))) :=
      ((IsLocalization.Away.algebraMap_isUnit s1).map e.symm.toRingHom).map j0.toRingHom
    have hu_y0 : IsUnit (ι1 (algebraMap P _ yZero)) := by
      rw [hι1_alg]; exact h1
    have hu_l0 : IsUnit (j0 (algebraMap P S0 (compLin C α 0 0))) := by
      change IsUnit (j0.toRingHom (algebraMap P S0 (compLin C α 0 0)))
      rw [hj0_eq, locAwayLiftOfDvd_algebraMap]
      exact isUnit_of_dvd_unit (map_dvd (algebraMap P S0') (dvd_mul_left _ s0))
        (IsLocalization.Away.algebraMap_isUnit f0')
    have hu_l1 : IsUnit (j0 (e.symm (algebraMap P S1 (compLin C α (Fin.last r) 0)))) := by
      rw [he_lin_symm, map_mul]
      exact hu_l0.mul ((hu_y0.map e.symm.toRingHom).map j0.toRingHom)
    exact hu_s1.mul hu_l1
  let toF : S0' →ₐ[k] S1' :=
    IsLocalization.Away.liftAlgHom (S := S0')
      (f := (j1.comp e.toAlgHom).comp (IsScalarTower.toAlgHom k P S0)) f0' hu_f0'
  let invF : S1' →ₐ[k] S0' :=
    IsLocalization.Away.liftAlgHom (S := S1')
      (f := (j0.comp e.symm.toAlgHom).comp (IsScalarTower.toAlgHom k P S1)) f1' hu_f1'
  have htoF_alg : ∀ p : P, toF (algebraMap P S0' p) = j1 (e (algebraMap P S0 p)) := fun p ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq f0' hu_f0' p)
  have hinvF_alg : ∀ p : P, invF (algebraMap P S1' p) = j0 (e.symm (algebraMap P S1 p)) :=
    fun p ↦
      (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq f1' hu_f1' p)
  have htoF_j0 : toF.comp j0 = j1.comp e.toAlgHom := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s0)
    refine RingHom.ext fun p ↦ ?_
    change toF (j0 (algebraMap P S0 p)) = j1 (e (algebraMap P S0 p))
    have hj0p : j0 (algebraMap P S0 p) = algebraMap P S0' p := by
      change j0.toRingHom (algebraMap P S0 p) = _; rw [hj0_eq, locAwayLiftOfDvd_algebraMap]
    rw [hj0p, htoF_alg]
  have hinvF_j1 : invF.comp j1 = j0.comp e.symm.toAlgHom := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s1)
    refine RingHom.ext fun p ↦ ?_
    change invF (j1 (algebraMap P S1 p)) = j0 (e.symm (algebraMap P S1 p))
    have hj1p : j1 (algebraMap P S1 p) = algebraMap P S1' p := by
      change j1.toRingHom (algebraMap P S1 p) = _; rw [hj1_eq, locAwayLiftOfDvd_algebraMap]
    rw [hj1p, hinvF_alg]
  have hleft : invF.comp toF = AlgHom.id k S0' := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers f0')
    refine RingHom.ext fun p ↦ ?_
    change invF (toF (algebraMap P S0' p)) = algebraMap P S0' p
    rw [htoF_alg]
    have h := AlgHom.congr_fun hinvF_j1 (e (algebraMap P S0 p))
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
    rw [h]
    change j0.toRingHom (algebraMap P S0 p) = _; rw [hj0_eq, locAwayLiftOfDvd_algebraMap]
  have hright : toF.comp invF = AlgHom.id k S1' := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers f1')
    refine RingHom.ext fun p ↦ ?_
    change toF (invF (algebraMap P S1' p)) = algebraMap P S1' p
    rw [hinvF_alg]
    have h := AlgHom.congr_fun htoF_j0 (e.symm (algebraMap P S1 p))
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h
    rw [h]
    change j1.toRingHom (algebraMap P S1 p) = _; rw [hj1_eq, locAwayLiftOfDvd_algebraMap]
  let e' : S0' ≃ₐ[k] S1' := AlgEquiv.ofAlgHom toF invF hright hleft
  have he'_j0 : ∀ x : S0, e' (locAwayLiftOfDvd (dvd_mul_right s0 _) x) =
      locAwayLiftOfDvd (dvd_mul_right s1 _) (e x) := fun x ↦ by
    have h := AlgHom.congr_fun htoF_j0 x
    change toF (j0.toRingHom x) = j1.toRingHom (e x) at h
    rw [hj0_eq, hj1_eq] at h
    exact h
  have he'_gen : ∀ l : Fin (r - 1),
      e' (locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0) (compLocalGen0 hr C α 0 l)) =
        locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1)
          (compLocalGen0 hr C α (Fin.last r) l) := fun l ↦ by
    let lift0 : Localization.Away (compLin C α 0 0) →ₐ[k] S0' :=
      IsLocalization.Away.liftAlgHom
        (S := Localization.Away (compLin C α 0 0))
        (f := IsScalarTower.toAlgHom k P S0') (compLin C α 0 0)
        (isUnit_of_dvd_unit (map_dvd (algebraMap P S0') (dvd_mul_left _ s0))
          (IsLocalization.Away.algebraMap_isUnit f0'))
    let π0' : Localization.Away (compLin C α 0 0) →ₐ[k] S1' :=
      e'.toAlgHom.comp lift0
    let π1' : Localization.Away (compLin C α (Fin.last r) 0) →ₐ[k] S1' :=
      IsLocalization.Away.liftAlgHom
        (S := Localization.Away (compLin C α (Fin.last r) 0))
        (f := IsScalarTower.toAlgHom k P S1') (compLin C α (Fin.last r) 0)
        (isUnit_of_dvd_unit (map_dvd (algebraMap P S1') (dvd_mul_left _ s1))
          (IsLocalization.Away.algebraMap_isUnit f1'))
    have hπ0'_eq : ∀ z, π0' z =
        e' (locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0) z) := fun z ↦ by
      have hring : lift0.toRingHom =
          locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α 0 0))
        refine RingHom.ext fun p ↦ ?_
        change lift0 (algebraMap P _ p) =
          locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0) (algebraMap P _ p)
        rw [locAwayLiftOfDvd_algebraMap]
        exact (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq ..)
      exact congrArg e' (RingHom.congr_fun hring z)
    have hπ1'_eq : ∀ z, π1' z =
        locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1) z := fun z ↦ by
      have hring : π1'.toRingHom =
          locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C α (Fin.last r) 0))
        refine RingHom.ext fun p ↦ ?_
        change π1' (algebraMap P _ p) =
          locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1) (algebraMap P _ p)
        rw [locAwayLiftOfDvd_algebraMap]
        exact (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq ..)
      exact RingHom.congr_fun hring z
    rw [← hπ0'_eq, ← hπ1'_eq]
    exact compLocalGen0_chartGlue_compat hr C α S1' π0' π1'
      ((j1.comp e.toAlgHom).comp ι0) (j1.comp ι1)
      (by rw [AlgHom.comp_assoc, ← hsq', ← AlgHom.comp_assoc])
      (fun p ↦ by
        rw [hπ0'_eq, locAwayLiftOfDvd_algebraMap]
        change toF (algebraMap P S0' p) = j1 (e (ι0 (algebraMap P _ p)))
        rw [hι0_alg, htoF_alg])
      (fun p ↦ by
        rw [hπ1'_eq, locAwayLiftOfDvd_algebraMap]
        change algebraMap P S1' p = j1 (ι1 (algebraMap P _ p))
        rw [hι1_alg]
        change _ = j1.toRingHom (algebraMap P S1 p)
        rw [hj1_eq, locAwayLiftOfDvd_algebraMap]) l
  have hev_eq : ∀ (hs0 : evChartComp C α 0 s0 ≠ 0) (hs1 : evChartComp C α (Fin.last r) s1 ≠ 0)
      (x : S0'),
      evLocComp C α (Fin.last r) f1'
        (evChartComp_mul_compLin0_ne_zero C α (Fin.last r) (compG_ne_zero C α) hs1) (e' x) =
      evLocComp C α 0 f0'
        (evChartComp_mul_compLin0_ne_zero C α 0 (compF_ne_zero C α) hs0) x := fun hs0 hs1 x ↦ by
    let ev0' := evLocComp C α 0 f0'
      (evChartComp_mul_compLin0_ne_zero C α 0 (compF_ne_zero C α) hs0)
    let ev1' := evLocComp C α (Fin.last r) f1'
      (evChartComp_mul_compLin0_ne_zero C α (Fin.last r) (compG_ne_zero C α) hs1)
    have hev1_ι1 : (ev1'.comp j1).comp ι1 =
        evLocComp C α (Fin.last r) yZero (evChartComp_chart1Zero_ne_zero hr1 C α) := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers yZero)
      refine RingHom.ext fun p ↦ ?_
      change ev1' (j1 (ι1 (algebraMap P _ p))) =
        evLocComp C α (Fin.last r) yZero (evChartComp_chart1Zero_ne_zero hr1 C α)
          (algebraMap P _ p)
      rw [hι1_alg]
      have hj1p : j1 (algebraMap P S1 p) = algebraMap P S1' p := by
        change j1.toRingHom (algebraMap P S1 p) = _; rw [hj1_eq, locAwayLiftOfDvd_algebraMap]
      rw [hj1p, evLocComp_algebraMap, evLocComp_algebraMap]
    have hring : ev1'.toRingHom.comp e'.toRingHom = ev0'.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f0')
      refine RingHom.ext fun p ↦ ?_
      change ev1' (toF (algebraMap P S0' p)) = ev0' (algebraMap P S0' p)
      rw [htoF_alg p, evLocComp_algebraMap]
      have hp := AlgHom.congr_fun hsq' (algebraMap P _ p)
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hι0_alg] at hp
      rw [hp]
      have h1' := AlgHom.congr_fun hev1_ι1 (chartGlueEquiv k hr1 (algebraMap P _ p))
      simp only [AlgHom.comp_apply] at h1'
      rw [h1', evLocComp_chartGlueEquiv hr1 C α, evLocComp_algebraMap]
    exact RingHom.congr_fun hring x
  have hiff : evChartComp C α 0 s0 ≠ 0 ↔ evChartComp C α (Fin.last r) s1 ≠ 0 := by
    constructor
    · intro hs0
      let ev0 := evLocComp C α 0 s0 hs0
      have hev0_ι0 : ev0.comp ι0 =
          evLocComp C α 0 xLast (evChartComp_chart0Last_ne_zero hr1 C α) := by
        apply AlgHom.toRingHom_injective
        apply IsLocalization.ringHom_ext (Submonoid.powers xLast)
        refine RingHom.ext fun p ↦ ?_
        change ev0 (ι0 (algebraMap P _ p)) =
          evLocComp C α 0 xLast (evChartComp_chart0Last_ne_zero hr1 C α) (algebraMap P _ p)
        rw [hι0_alg, evLocComp_algebraMap, evLocComp_algebraMap]
      have hcomp_s1 : ev0 (e.symm (algebraMap P S1 s1)) = evChartComp C α (Fin.last r) s1 := by
        have hinv : e.symm (algebraMap P S1 s1) =
            ι0 ((chartGlueEquiv k hr1).symm (algebraMap P _ s1)) := by
          apply e.injective
          rw [AlgEquiv.apply_symm_apply]
          have h := AlgHom.congr_fun hsq' ((chartGlueEquiv k hr1).symm (algebraMap P _ s1))
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h
          rw [hι1_alg] at h
          exact h.symm
        rw [hinv]
        have h := AlgHom.congr_fun hev0_ι0 ((chartGlueEquiv k hr1).symm (algebraMap P _ s1))
        simp only [AlgHom.comp_apply] at h
        rw [h, ← evLocComp_chartGlueEquiv hr1 C α, AlgEquiv.apply_symm_apply,
          evLocComp_algebraMap]
      rw [← hcomp_s1]
      exact isUnit_iff_ne_zero.mp
        (((IsLocalization.Away.algebraMap_isUnit s1).map e.symm.toRingHom).map ev0.toRingHom)
    · intro hs1
      let ev1 := evLocComp C α (Fin.last r) s1 hs1
      have hev1_ι1 : ev1.comp ι1 =
          evLocComp C α (Fin.last r) yZero (evChartComp_chart1Zero_ne_zero hr1 C α) := by
        apply AlgHom.toRingHom_injective
        apply IsLocalization.ringHom_ext (Submonoid.powers yZero)
        refine RingHom.ext fun p ↦ ?_
        change ev1 (ι1 (algebraMap P _ p)) =
          evLocComp C α (Fin.last r) yZero (evChartComp_chart1Zero_ne_zero hr1 C α)
            (algebraMap P _ p)
        rw [hι1_alg, evLocComp_algebraMap, evLocComp_algebraMap]
      have hcomp_s0 : ev1 (e (algebraMap P S0 s0)) = evChartComp C α 0 s0 := by
        have h := AlgHom.congr_fun hsq' (algebraMap P _ s0)
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hι0_alg] at h
        rw [h]
        have h1' := AlgHom.congr_fun hev1_ι1 (chartGlueEquiv k hr1 (algebraMap P _ s0))
        simp only [AlgHom.comp_apply] at h1'
        rw [h1', evLocComp_chartGlueEquiv hr1 C α, evLocComp_algebraMap]
      rw [← hcomp_s0]
      exact isUnit_iff_ne_zero.mp
        (((IsLocalization.Away.algebraMap_isUnit s0).map e.toRingHom).map ev1.toRingHom)
  exact ⟨e', he'_j0, he'_gen, hev_eq, hiff⟩

private theorem restrictNormalOfDvd_transportNormal (C : RationalComb k r s)
    (s0 s1 : MvPolynomial (Fin r) k)
    (e : Localization.Away s0 ≃ₐ[k] Localization.Away s1)
    (hmap : Ideal.map e.toRingHom
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)) (combIdeal0 C)) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s1)) (combIdeal1 C))
    (φ₀ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)) (combIdeal0 C)
        →ₗ[Localization.Away s0]
        (Localization.Away s0 ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)) (combIdeal0 C)))
    (α : Fin (s + 1))
    (e' : Localization.Away (s0 * compLin C α 0 0) ≃ₐ[k]
      Localization.Away (s1 * compLin C α (Fin.last r) 0))
    (he'_j0 : ∀ x : Localization.Away s0, e' (locAwayLiftOfDvd (dvd_mul_right s0 _) x) =
      locAwayLiftOfDvd (dvd_mul_right s1 _) (e x)) :
    ∃ hmap' : Ideal.map e'.toRingHom
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k) _) (combIdeal0 C)) =
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) _) (combIdeal1 C),
      restrictNormalOfDvd (combIdeal1 C) (dvd_mul_right s1 (compLin C α (Fin.last r) 0))
          (transportNormal e.toRingEquiv hmap φ₀) =
        transportNormal e'.toRingEquiv hmap'
          (restrictNormalOfDvd (combIdeal0 C) (dvd_mul_right s0 (compLin C α 0 0)) φ₀) := by
  let P := MvPolynomial (Fin r) k
  let S0 := Localization.Away s0
  let S1 := Localization.Away s1
  have hring_sq : e'.toRingHom.comp (locAwayLiftOfDvd (dvd_mul_right s0 (compLin C α 0 0))) =
      (locAwayLiftOfDvd (dvd_mul_right s1 (compLin C α (Fin.last r) 0))).comp e.toRingHom :=
    RingHom.ext he'_j0
  have hmap' : Ideal.map e'.toRingHom
      (Ideal.map (algebraMap P _) (combIdeal0 C)) =
      Ideal.map (algebraMap P _) (combIdeal1 C) := by
    rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_right s0 _) (combIdeal0 C),
      ← map_ideal_locAwayLiftOfDvd (dvd_mul_right s1 _) (combIdeal1 C),
      Ideal.map_map, hring_sq, ← Ideal.map_map, hmap]
  refine ⟨hmap', ?_⟩
  apply normalAway_ext
  intro x
  have hx_s0 : e.symm (algebraMap P S1 x.1) ∈
      Ideal.map (algebraMap P S0) (combIdeal0 C) := by
    have hm : algebraMap P S1 x.1 ∈ Ideal.map e.toRingHom
        (Ideal.map (algebraMap P S0) (combIdeal0 C)) := by
      rw [hmap]; exact Ideal.mem_map_of_mem _ x.2
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    have : e.symm (algebraMap P S1 x.1) = y := by rw [← hyx]; exact e.symm_apply_apply y
    rw [this]; exact hy
  have harg1 : e'.toRingEquiv
      (locAwayLiftOfDvd (dvd_mul_right s0 _) (e.symm (algebraMap P S1 x.1))) =
      algebraMap P _ x.1 := by
    change e' (locAwayLiftOfDvd (dvd_mul_right s0 _) (e.symm (algebraMap P S1 x.1))) = _
    rw [he'_j0, AlgEquiv.apply_symm_apply, locAwayLiftOfDvd_algebraMap]
  have harg_eq : (⟨algebraMap P _ x.1, Ideal.mem_map_of_mem _ x.2⟩ :
      Ideal.map (algebraMap P _) (combIdeal1 C)) =
      ⟨e'.toRingEquiv (locAwayLiftOfDvd (dvd_mul_right s0 _) (e.symm (algebraMap P S1 x.1))),
        by rw [harg1]; exact Ideal.mem_map_of_mem _ x.2⟩ := Subtype.ext harg1.symm
  conv_rhs => rw [harg_eq]
  rw [transportNormal_apply e'.toRingEquiv hmap'
    (restrictNormalOfDvd (combIdeal0 C) (dvd_mul_right s0 (compLin C α 0 0)) φ₀)
    ⟨locAwayLiftOfDvd (dvd_mul_right s0 _) (e.symm (algebraMap P S1 x.1)), by
      rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_right s0 _) (combIdeal0 C)]
      exact Ideal.mem_map_of_mem _ hx_s0⟩,
    restrictNormalOfDvd_algebraMap (combIdeal1 C)
      (dvd_mul_right s1 (compLin C α (Fin.last r) 0)) _ x,
    restrictNormalOfDvd_apply (combIdeal0 C) (dvd_mul_right s0 (compLin C α 0 0)) φ₀
      ⟨e.symm (algebraMap P S1 x.1), hx_s0⟩]
  have htrans_x : transportNormal e.toRingEquiv hmap φ₀
      ⟨algebraMap P S1 x.1, Ideal.mem_map_of_mem _ x.2⟩ =
      Ideal.quotientMap _ e.toRingHom (Ideal.map_le_iff_le_comap.mp hmap.le)
        (φ₀ ⟨e.symm (algebraMap P S1 x.1), hx_s0⟩) := by
    have ha : (⟨algebraMap P S1 x.1, Ideal.mem_map_of_mem _ x.2⟩ :
        Ideal.map (algebraMap P S1) (combIdeal1 C)) =
        ⟨e.toRingEquiv (e.symm (algebraMap P S1 x.1)), by
          change e (e.symm _) ∈ _
          rw [AlgEquiv.apply_symm_apply]; exact Ideal.mem_map_of_mem _ x.2⟩ :=
      Subtype.ext (AlgEquiv.apply_symm_apply e _).symm
    rw [ha, transportNormal_apply e.toRingEquiv hmap φ₀ ⟨e.symm (algebraMap P S1 x.1), hx_s0⟩]
  rw [htrans_x]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (φ₀ ⟨e.symm (algebraMap P S1 x.1), hx_s0⟩)
  rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (he'_j0 z).symm

/-- Compatibility of `RealizesQ` with any localization isomorphism `e : Away s0 ≃ₐ[k] Away s1`
compatible with `chartGlueEquiv` (covering both `chartGlueEquiv` itself and `nodeGlueEquiv`). -/
theorem realizesQ_iff_transport_of_chartGlue (hr : 2 ≤ r) (C : RationalComb k r s)
    (s0 s1 : MvPolynomial (Fin r) k)
    (e : Localization.Away s0 ≃ₐ[k] Localization.Away s1)
    (h0 : IsUnit (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)
      (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))))
    (h1 : IsUnit (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s1)
      (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)))))
    (hsq : e.toAlgHom.comp
        (IsLocalization.Away.liftAlgHom
          (S := Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))
          (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) (Localization.Away s0))
          (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr))) h0) =
      (IsLocalization.Away.liftAlgHom
        (S := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k))
        (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin r) k) (Localization.Away s1))
        (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) h1).comp
        (chartGlueEquiv k (Nat.le_of_succ_le hr)).toAlgHom)
    (hmap : Ideal.map e.toRingHom
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)) (combIdeal0 C)) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s1)) (combIdeal1 C))
    (q : Fin (s + 1) → Fin (r - 1) → RatFunc k)
    (φ₀ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)) (combIdeal0 C)
        →ₗ[Localization.Away s0]
        (Localization.Away s0 ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s0)) (combIdeal0 C))) :
    RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C) s0 q φ₀ ↔
      RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C) s1 q
        (transportNormal e.toRingEquiv hmap φ₀) := by
  let P := MvPolynomial (Fin r) k
  constructor
  · intro hφ₀ α hs1
    obtain ⟨e', he'_j0, he'_gen, hev_eq, hiff⟩ :=
      chartGlue_locComp_equiv hr C s0 s1 e h0 h1 hsq α
    have hs0 : evChartComp C α 0 s0 ≠ 0 := hiff.mpr hs1
    obtain ⟨d, hd_ne, hd_mem, h_eq⟩ := hφ₀ α hs0
    obtain ⟨hmap', hcomm⟩ :=
      restrictNormalOfDvd_transportNormal C s0 s1 e hmap φ₀ α e' he'_j0
    have hd'_mem : ∀ l : Fin (r - 1),
        e' d * locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1)
            (compLocalGen0 hr C α (Fin.last r) l) ∈
          Ideal.map (algebraMap P _) (combIdeal1 C) := fun l ↦ by
      rw [← he'_gen l, ← map_mul, ← hmap']
      exact Ideal.mem_map_of_mem _ (hd_mem l)
    refine ⟨e' d, ?_, hd'_mem, fun l ↦ ?_⟩
    · rw [hev_eq hs0 hs1 d]; exact hd_ne
    · rw [hcomm]
      have harg : (⟨e' d * locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1)
            (compLocalGen0 hr C α (Fin.last r) l), hd'_mem l⟩ :
          Ideal.map (algebraMap P _) (combIdeal1 C)) =
          ⟨e'.toRingEquiv (d * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
            (compLocalGen0 hr C α 0 l)), by
              change e' _ ∈ _; rw [map_mul, he'_gen l]; exact hd'_mem l⟩ :=
        Subtype.ext (by dsimp only; change _ = e' _; rw [map_mul, he'_gen l])
      rw [harg, transportNormal_apply e'.toRingEquiv hmap' _
        ⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
          (compLocalGen0 hr C α 0 l), hd_mem l⟩]
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
        (restrictNormalOfDvd (combIdeal0 C) (dvd_mul_right s0 (compLin C α 0 0)) φ₀
          ⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
            (compLocalGen0 hr C α 0 l), hd_mem l⟩)
      rw [← hz, Ideal.quotientMap_mk, evLocCompQuot_mk]
      change evLocComp C α (Fin.last r) (s1 * compLin C α (Fin.last r) 0) _ (e' z) = _
      rw [hev_eq hs0 hs1 z, hev_eq hs0 hs1 d]
      have := h_eq l
      rw [← hz, evLocCompQuot_mk] at this
      exact this
  · intro hφ₁ α hs0
    obtain ⟨e', he'_j0, he'_gen, hev_eq, hiff⟩ :=
      chartGlue_locComp_equiv hr C s0 s1 e h0 h1 hsq α
    have hs1 : evChartComp C α (Fin.last r) s1 ≠ 0 := hiff.mp hs0
    obtain ⟨d₁, hd₁_ne, hd₁_mem, h_eq⟩ := hφ₁ α hs1
    obtain ⟨hmap', hcomm⟩ :=
      restrictNormalOfDvd_transportNormal C s0 s1 e hmap φ₀ α e' he'_j0
    have hd_mem : ∀ l : Fin (r - 1),
        e'.symm d₁ * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
            (compLocalGen0 hr C α 0 l) ∈
          Ideal.map (algebraMap P _) (combIdeal0 C) := fun l ↦ by
      have hm : e' (e'.symm d₁ * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
          (compLocalGen0 hr C α 0 l)) ∈
          Ideal.map e'.toRingHom (Ideal.map (algebraMap P _) (combIdeal0 C)) := by
        rw [map_mul, AlgEquiv.apply_symm_apply, he'_gen l, hmap']
        exact hd₁_mem l
      rw [Ideal.mem_map_iff_of_surjective e'.toRingHom e'.surjective] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact (e'.injective hyx) ▸ hy
    refine ⟨e'.symm d₁, ?_, hd_mem, fun l ↦ ?_⟩
    · rw [← hev_eq hs0 hs1 (e'.symm d₁), AlgEquiv.apply_symm_apply]; exact hd₁_ne
    · have hl := h_eq l
      rw [hcomm] at hl
      have harg : (⟨d₁ * locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) s1)
            (compLocalGen0 hr C α (Fin.last r) l), hd₁_mem l⟩ :
          Ideal.map (algebraMap P _) (combIdeal1 C)) =
          ⟨e'.toRingEquiv (e'.symm d₁ * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
            (compLocalGen0 hr C α 0 l)), by
              change e' _ ∈ _
              rw [map_mul, AlgEquiv.apply_symm_apply, he'_gen l]; exact hd₁_mem l⟩ :=
        Subtype.ext (by
          dsimp only; change _ = e' _
          rw [map_mul, AlgEquiv.apply_symm_apply, he'_gen l])
      rw [harg, transportNormal_apply e'.toRingEquiv hmap' _
        ⟨e'.symm d₁ * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
          (compLocalGen0 hr C α 0 l), hd_mem l⟩] at hl
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
        (restrictNormalOfDvd (combIdeal0 C) (dvd_mul_right s0 (compLin C α 0 0)) φ₀
          ⟨e'.symm d₁ * locAwayLiftOfDvd (dvd_mul_left (compLin C α 0 0) s0)
            (compLocalGen0 hr C α 0 l), hd_mem l⟩)
      rw [← hz, Ideal.quotientMap_mk, evLocCompQuot_mk] at hl
      change evLocComp C α (Fin.last r) (s1 * compLin C α (Fin.last r) 0) _ (e' z) = _ at hl
      rw [hev_eq hs0 hs1 z] at hl
      rw [← hz, evLocCompQuot_mk, ← hev_eq hs0 hs1 (e'.symm d₁), AlgEquiv.apply_symm_apply]
      exact hl

private theorem eq_zero_of_aeval_inv_X {p : k[X]}
    (hp : Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ p = 0) :
    p = 0 := by
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hrev : t ^ p.natDegree * Polynomial.aeval t⁻¹ p =
      algebraMap k[X] (RatFunc k)
        (∑ a ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff a) * Polynomial.X ^ (p.natDegree - a)) := by
    rw [Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1) (Nat.lt_succ_of_le le_rfl),
      Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haK : a ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [map_mul, map_pow, Algebra.smul_def, inv_pow]
    change t ^ p.natDegree * (algebraMap k (RatFunc k) (p.coeff a) * (t ^ a)⁻¹) =
      algebraMap k (RatFunc k) (p.coeff a) * t ^ (p.natDegree - a)
    rw [show t ^ p.natDegree = t ^ (p.natDegree - a) * t ^ a by
      rw [← pow_add, Nat.sub_add_cancel haK]]
    field_simp [pow_ne_zero a ht0]
  rw [hp, mul_zero] at hrev
  have hsum0 : (∑ a ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff a) * Polynomial.X ^ (p.natDegree - a)) = 0 :=
    IsFractionRing.injective k[X] (RatFunc k) (hrev.symm.trans (map_zero _).symm)
  have hlc : p.coeff p.natDegree = 0 := by
    have hc0 := congrArg (fun q ↦ Polynomial.eval 0 q) hsum0
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum,
      Finset.sum_eq_single p.natDegree] at hc0
    · simpa [Polynomial.coe_evalRingHom] using hc0
    · intro a ha han
      have haK : a ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        zero_pow (by omega : p.natDegree - a ≠ 0)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  exact Polynomial.leadingCoeff_eq_zero.mp hlc

/-- Every normal section `ξ` on `U₀₁ = Localization.Away yZero` realizes some canonical
`q : Fin (s + 1) → Fin (r - 1) → RatFunc k`. -/
theorem exists_q_of_normal_U01 (hr : 2 ≤ r) (C : RationalComb k r s)
    (ξ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero (by omega : 1 ≤ r)) :
            MvPolynomial (Fin r) k)))
          (combIdeal1 C)
        →ₗ[Localization.Away (MvPolynomial.X (chart1Zero (by omega : 1 ≤ r)) :
          MvPolynomial (Fin r) k)]
        (Localization.Away (MvPolynomial.X (chart1Zero (by omega : 1 ≤ r)) :
          MvPolynomial (Fin r) k) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart1Zero (by omega : 1 ≤ r)) :
              MvPolynomial (Fin r) k)))
            (combIdeal1 C))) :
    ∃ q : Fin (s + 1) → Fin (r - 1) → RatFunc k,
      RealizesQ hr C (Fin.last r) (compG_ne_zero C) (combIdeal1 C) (combIdeal1_eq_iInf C)
        (MvPolynomial.X (chart1Zero (by omega : 1 ≤ r))) q ξ := by
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  have hex_sep : ∀ α : Fin (s + 1), ∃ d : P,
      evChartComp C α (Fin.last r) d ≠ 0 ∧
      ∀ β : Fin (s + 1), β ≠ α → d ∈ compIdeal1 C β := fun α ↦ by
    have hnotnode : ∀ (i : Fin s) (m : Fin (r + 2)),
        compPt C α (Fin.last r) 0 1 ≠ compPt C 0 (Fin.last r) 1 (C.spinePt i m) := by
      intro i m heq
      have hvec : (C.comp α).mulVec (veroneseHom r 0 1) =
          ((C.comp α).mulVec (veroneseHom r 0 1) (Fin.last r) /
            (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r)) •
            (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) := by
        ext l
        have h1 := eval_homCoord_affineVeronesePt (C.comp α) (Fin.last r) 0 1
          (C.inf_Xr_ne_zero α) l
        have h2 := eval_homCoord_affineVeronesePt (C.comp 0) (Fin.last r) 1 (C.spinePt i m)
          (C.node_Xr_ne_zero i m) l
        change MvPolynomial.eval (compPt C α (Fin.last r) 0 1) _ = _ at h1
        change MvPolynomial.eval (compPt C 0 (Fin.last r) 1 (C.spinePt i m)) _ = _ at h2
        rw [heq] at h1
        have h3 := h1.symm.trans h2
        simp only [Pi.smul_apply, smul_eq_mul]
        have ha := C.inf_Xr_ne_zero α
        have hb := C.node_Xr_ne_zero i m
        field_simp [ha, hb] at h3 ⊢
        exact h3
      have hsc : (C.comp α).mulVec (veroneseHom r 0 1) (Fin.last r) /
          (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r) ≠ 0 :=
        div_ne_zero (C.inf_Xr_ne_zero α) (C.node_Xr_ne_zero i m)
      refine Fin.cases ?_ (fun j ↦ ?_) α hvec hsc
      · intro hvec hsc
        have h := congrArg ((C.comp 0)⁻¹.mulVec) hvec
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.comp_det_ne_zero 0)),
          Matrix.one_mulVec, Matrix.one_mulVec] at h
        have h0 := congrFun h 0
        simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, Fin.val_zero, Nat.sub_zero,
          pow_zero, mul_one, one_pow, zero_pow (by omega : r ≠ 0)] at h0
        exact hsc h0.symm
      · intro hvec hsc
        obtain ⟨_, hu1, _, _, _⟩ := C.exact_spine_tooth j 1 (C.spinePt i m) 0 1
          (Or.inl one_ne_zero) (Or.inr one_ne_zero) _ hsc hvec
        exact hu1 rfl
    obtain ⟨g, hg⟩ := exists_smoothOpenElem_ne_zero_of_not_node hr1 C α (Fin.last r) true 0 1
      (Or.inr one_ne_zero) (by simp) (C.inf_Xr_ne_zero α) hnotnode
    let d : P := ∏ β ∈ Finset.univ.erase α, minor2x2 (C.comp β) (Fin.last r) (g β).1 (g β).2
    have hd_eval : MvPolynomial.eval (compPt C α (Fin.last r) 0 1) d ≠ 0 := by
      intro hdz
      apply hg
      change MvPolynomial.eval (compPt C α (Fin.last r) 0 1)
        ((if (true : Bool) then compLin C α (Fin.last r) (Fin.last r)
          else compLin C α (Fin.last r) 0) * d) = 0
      rw [map_mul, hdz, mul_zero]
    refine ⟨d, ?_, fun β hβ ↦ ?_⟩
    · intro h0
      obtain ⟨Q, R, hR0, hrev, hval⟩ := exists_rev_of_evU1Comp C α d
      rw [h0] at hrev
      have hR_ne : Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ R ≠ 0 := by
        intro hR
        exact hR0 (by rw [eq_zero_of_aeval_inv_X hR, Polynomial.eval_zero])
      have hQ0 : Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ Q = 0 :=
        (div_eq_zero_iff.mp hrev.symm).resolve_right hR_ne
      rw [eq_zero_of_aeval_inv_X hQ0, Polynomial.eval_zero, zero_div] at hval
      exact hd_eval hval.symm
    · have hdvd : minor2x2 (C.comp β) (Fin.last r) (g β).1 (g β).2 ∣ d :=
        Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩)
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact Ideal.mul_mem_right c _ (minor2x2_mem_compIdeal C β (Fin.last r) (compG_ne_zero C β)
        (g β).1 (g β).2)
  choose d hd_ne hd_mem using hex_sep
  have hd_mul_mem : ∀ (α : Fin (s + 1)) (l : Fin (r - 1)),
      algebraMap P (Localization.Away (yZero * compLin C α (Fin.last r) 0)) (d α) *
          locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) yZero)
            (compLocalGen0 hr C α (Fin.last r) l) ∈
        Ideal.map (algebraMap P (Localization.Away (yZero * compLin C α (Fin.last r) 0)))
          (combIdeal1 C) := fun α l ↦ by
    rw [combIdeal1_eq_iInf, map_iInf_localization_away, Submodule.mem_iInf]
    intro β
    by_cases hβ : β = α
    · subst hβ
      refine Ideal.mul_mem_left _ _ ?_
      rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_left (compLin C β (Fin.last r) 0) yZero),
        show compIdeal1 C β = RingHom.ker (evChartComp C β (Fin.last r)).toRingHom from rfl,
        ← span_compLocalGen0 hr C β (Fin.last r) (compG_ne_zero C β)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hd_mem α β hβ))
  let uVal : Fin (s + 1) → Fin (r - 1) → RatFunc k := fun α l ↦
    (evChartComp C α (Fin.last r) (d α))⁻¹ *
      evLocCompQuot C α (Fin.last r) (combIdeal1 C) (combIdeal1_le_ker C α)
        (yZero * compLin C α (Fin.last r) 0)
        (evChartComp_mul_compLin0_ne_zero C α (Fin.last r) (compG_ne_zero C α)
          (evChartComp_chart1Zero_ne_zero hr1 C α))
        (restrictNormalOfDvd (combIdeal1 C) (dvd_mul_right yZero (compLin C α (Fin.last r) 0)) ξ
          ⟨algebraMap P _ (d α) *
            locAwayLiftOfDvd (dvd_mul_left (compLin C α (Fin.last r) 0) yZero)
              (compLocalGen0 hr C α (Fin.last r) l), hd_mul_mem α l⟩)
  refine ⟨fun α ↦ qFromU (algebraMap k[X] (RatFunc k) Polynomial.X) (uVal α), fun α hf ↦ ?_⟩
  refine ⟨algebraMap P _ (d α), by rw [evLocComp_algebraMap]; exact hd_ne α, hd_mul_mem α,
    fun l ↦ ?_⟩
  rw [uFromQ_qFromU, evLocComp_algebraMap]
  dsimp only [uVal]
  rw [mul_inv_cancel_left₀ (hd_ne α)]

end NormalTransition

end AlgebraicGeometry
