module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Gluing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Jacobian
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffJacIdeal.Presentation
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerSeries.Deformation
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerSeries.SeriesAlgebra

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffChartJac.NodeContradiction
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffChartJac.SmoothContradiction
import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffChartJac.ValuationHelpers
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Generic Smoothness of the Formal Power-Series Birkhoff Deformation

Using the formal power-series deformation `exists_birkhoffPowerSeries_deform` and the chart
Jacobian contradictions in `BirkhoffChartJac`, this module proves that over the Laurent series
field `K = FractionRing (PowerSeries k)` (for an algebraically closed field `k` of
characteristic `0`), the Jacobian ideals of both Birkhoff charts contain `1`, while the universal
quadric multiplication matrix retains a maximal-rank minor with nonzero constant term.

## Main declarations

* `AlgebraicGeometry.exists_birkhoffPowerSeries_jac_unit`: constructs formal power-series Birkhoff
  structure constants `c` for any aligned rational comb `C : RationalComb k r s` (`2 ≤ r`) over an
  algebraically closed field `k` of characteristic `0` such that both chart Jacobian ideals over
  `FractionRing (PowerSeries k)` contain `1` and `birkhoffQuadMat hr hc` has a maximal-size square
  minor with nonzero constant term in `k`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section GenericSmoothnessMain

private theorem birkhoffJacIdeal_cast {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c₁ c₂ : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
      Fin (khoslaDegree r s) → R[X]}
    (h : c₁ = c₂) (hc₁ : IsBirkhoffConst r s c₁) (hc₂ : IsBirkhoffConst r s c₂)
    (e : BirkhoffAlg hr c₁ hc₁ ≃+* BirkhoffAlg hr c₂ hc₂)
    (he : ∀ x l, (e x).coord l = x.coord l) :
    Ideal.map e.toRingHom (birkhoffJacIdeal hr hc₁) = birkhoffJacIdeal hr hc₂ := by
  subst h
  have heid : e = RingEquiv.refl _ :=
    RingEquiv.ext fun x ↦ BirkhoffAlg.ext fun l ↦ he x l
  rw [heid]
  exact Ideal.map_id _

private theorem birkhoffT_cast {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c₁ c₂ : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
      Fin (khoslaDegree r s) → R[X]}
    (h : c₁ = c₂) (hc₁ : IsBirkhoffConst r s c₁) (hc₂ : IsBirkhoffConst r s c₂)
    (e : BirkhoffAlg hr c₁ hc₁ ≃+* BirkhoffAlg hr c₂ hc₂)
    (he : ∀ x l, (e x).coord l = x.coord l) :
    e (birkhoffT hr hc₁) = birkhoffT hr hc₂ := by
  subst h
  exact BirkhoffAlg.ext fun l ↦ he _ l

/-- **Chart `U₁` at `t' = 0` contradiction**: any specialization of `BirkhoffAlg hr _ hcK.rev`
into a valuation ring `V ⊆ F` sending `birkhoffT` into `maximalIdeal V` and killing
`birkhoffJacIdeal` yields a contradiction on a smooth open of `U₁`. -/
private theorem not_chart1_at_zero_of_jac_zero {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
      (PowerSeries k)[X]}
    (hc : IsBirkhoffConst r s c)
    (e1Base : BirkhoffAlg hr
      (birkhoffRevConst (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c))
      (IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc)) ≃+*
      (MvPolynomial (Fin r) k ⧸ combIdeal1 C))
    (he1T : e1Base (birkhoffT hr
        (IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc))) =
        Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))))
    (he1Gen : ∀ j : Fin (r - 1),
      e1Base (birkhoffGen hr
        (IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc))
        ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩) =
      Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.X ⟨j.val + 1, by have := j.isLt; omega⟩))
    (he1C : ∀ a : k,
      e1Base (algebraMap k _ a) = Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.C a))
    (V : ValuationSubring F) (fV : PowerSeries k →+* V)
    (hfV_max : fV PowerSeries.X ∈ IsLocalRing.maximalIdeal V)
    (q1 : BirkhoffAlg hr (birkhoffRevConst (birkhoffMapConst (algebraMap (PowerSeries k)
        (FractionRing (PowerSeries k))) c))
      (IsBirkhoffConst.rev (IsBirkhoffConst.map (algebraMap (PowerSeries k)
        (FractionRing (PowerSeries k))) hc)) →+* F)
    (hfV_eq : ∀ a : PowerSeries k,
      (fV a : F) = q1 (algebraMap (FractionRing (PowerSeries k)) _
        (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) a)))
    (hq1_jac : ∀ x ∈ birkhoffJacIdeal hr
      (IsBirkhoffConst.rev (IsBirkhoffConst.map (algebraMap (PowerSeries k)
        (FractionRing (PowerSeries k))) hc)), q1 x = 0)
    (ht1_mem : q1 (birkhoffT hr
      (IsBirkhoffConst.rev (IsBirkhoffConst.map (algebraMap (PowerSeries k)
        (FractionRing (PowerSeries k))) hc))) ∈ V)
    (ht1_max : (⟨q1 (birkhoffT hr
      (IsBirkhoffConst.rev (IsBirkhoffConst.map (algebraMap (PowerSeries k)
        (FractionRing (PowerSeries k))) hc))), ht1_mem⟩ : V) ∈ IsLocalRing.maximalIdeal V) :
    False := by
  let R := PowerSeries k
  let K := FractionRing R
  let hc_rev := IsBirkhoffConst.rev hc
  let hc0_rev := IsBirkhoffConst.rev (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc)
  let hcK_rev := IsBirkhoffConst.rev (IsBirkhoffConst.map (algebraMap R K) hc)
  have hrev_map_K : birkhoffRevConst (birkhoffMapConst (algebraMap R K) c) =
      birkhoffMapConst (algebraMap R K) (birkhoffRevConst c) :=
    birkhoffRevConst_map (algebraMap R K) c
  have hrev_map_0 : birkhoffRevConst (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c) =
      birkhoffMapConst (PowerSeries.constantCoeff (R := k)) (birkhoffRevConst c) :=
    birkhoffRevConst_map (PowerSeries.constantCoeff (R := k)) c
  -- Cast `q1` along `hrev_map_K` so `exists_birkhoff_hom_to_valuationSubring` applies directly.
  let eCastK : BirkhoffAlg hr (birkhoffMapConst (algebraMap R K) (birkhoffRevConst c))
      (IsBirkhoffConst.map (algebraMap R K) hc_rev) ≃+*
      BirkhoffAlg hr (birkhoffRevConst (birkhoffMapConst (algebraMap R K) c)) hcK_rev :=
    { toFun := fun x ↦ ⟨x.coord⟩
      invFun := fun x ↦ ⟨x.coord⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ BirkhoffAlg.ext fun l ↦ by
        change (x * y).coord l = _
        simp only [BirkhoffAlg.mul_coord, hrev_map_K]
      map_add' := fun _ _ ↦ rfl }
  let q1' := q1.comp eCastK.toRingHom
  have hq1'_T : q1' (birkhoffT hr (IsBirkhoffConst.map (algebraMap R K) hc_rev)) =
      q1 (birkhoffT hr hcK_rev) := congrArg q1 (BirkhoffAlg.ext fun _ ↦ rfl)
  obtain ⟨qV1, hqV1⟩ := exists_birkhoff_hom_to_valuationSubring hr hc_rev q1' V fV
    (fun a ↦ by
      rw [hfV_eq a]; exact congrArg q1 (BirkhoffAlg.ext fun _ ↦ rfl))
    (by rw [hq1'_T]; exact ht1_mem)
  -- Descend `qV1` to `E = V ⧸ maximalIdeal V`, factoring through `PowerSeries.constantCoeff`.
  let E := V ⧸ IsLocalRing.maximalIdeal V
  let _ : Field E := Ideal.Quotient.field (IsLocalRing.maximalIdeal V)
  let mkE : V →+* E := Ideal.Quotient.mk (IsLocalRing.maximalIdeal V)
  let ιE : k →+* E := (mkE.comp fV).comp PowerSeries.C
  have hmkE_fV : ∀ g : R, mkE (fV g) = ιE (PowerSeries.constantCoeff (R := k) g) := fun g ↦ by
    have hdvd : PowerSeries.X ∣ g - PowerSeries.C (PowerSeries.constantCoeff (R := k) g) := by
      rw [← pow_one (PowerSeries.X : R), PowerSeries.X_pow_dvd_iff]
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp
    obtain ⟨h, hh⟩ := hdvd
    have h1 := congrArg (mkE.comp fV) hh
    simp only [RingHom.comp_apply, map_sub, map_mul] at h1
    rw [show mkE (fV PowerSeries.X) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hfV_max,
      zero_mul, sub_eq_zero] at h1
    exact h1
  let eCast0 : BirkhoffAlg hr (birkhoffMapConst (PowerSeries.constantCoeff (R := k))
      (birkhoffRevConst c)) (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc_rev) ≃+*
      BirkhoffAlg hr (birkhoffRevConst (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) c))
        hc0_rev :=
    { toFun := fun x ↦ ⟨x.coord⟩
      invFun := fun x ↦ ⟨x.coord⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ BirkhoffAlg.ext fun l ↦ by
        change (x * y).coord l = _
        simp only [BirkhoffAlg.mul_coord, hrev_map_0]
      map_add' := fun _ _ ↦ rfl }
  -- Direct construction using `eval₂RingHom ιE (mkE (qV1 (birkhoffT)))`.
  let tE : E := mkE (qV1 (birkhoffT hr hc_rev))
  let vE : Fin (khoslaDegree r s) → E := fun l ↦ mkE (qV1 (birkhoffGen hr hc_rev l))
  have hqV1_coord : ∀ x : BirkhoffAlg hr (birkhoffRevConst c) hc_rev,
      mkE (qV1 x) = ∑ l, Polynomial.eval₂RingHom ιE tE
        ((x.coord l).map (PowerSeries.constantCoeff (R := k))) * vE l := fun x ↦ by
    conv_lhs => rw [birkhoffAlg_eq_sum x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_mul]
    congr 1
    rw [← aeval_birkhoffT]
    induction (x.coord l) using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.map_add, hp₁, hp₂]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, map_mul, map_pow, Polynomial.map_monomial,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      congr 1
      have ha : qV1 (algebraMap R _ a) = fV a := Subtype.ext (by
        rw [hqV1, hfV_eq a]
        refine congrArg q1 (BirkhoffAlg.ext fun m ↦ ?_)
        change (birkhoffAlgMap hr hc_rev (algebraMap R K) (algebraMap R _ a)).coord m =
          (algebraMap K (BirkhoffAlg hr _ hcK_rev) (algebraMap R K a)).coord m
        rw [birkhoffAlgMap_coord, BirkhoffAlg.algebraMap_base_coord,
          BirkhoffAlg.algebraMap_base_coord]
        split_ifs <;> simp)
      rw [ha, hmkE_fV a]
  let qE1' : BirkhoffAlg hr
      (birkhoffMapConst (PowerSeries.constantCoeff (R := k)) (birkhoffRevConst c))
      (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc_rev) →+* E :=
    { toFun := fun y ↦ ∑ l, Polynomial.eval₂RingHom ιE tE (y.coord l) * vE l
      map_one' := by
        have h := hqV1_coord 1
        rw [map_one, map_one] at h
        have h1 : ∀ l, ((1 : BirkhoffAlg hr (birkhoffRevConst c) hc_rev).coord l).map
            (PowerSeries.constantCoeff (R := k)) =
            (1 : BirkhoffAlg hr (birkhoffMapConst (PowerSeries.constantCoeff (R := k))
              (birkhoffRevConst c))
              (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc_rev)).coord l :=
          fun l ↦ by simp only [BirkhoffAlg.one_coord]; split_ifs <;> simp
        simp_rw [h1] at h
        exact h.symm
      map_mul' := fun y₁ y₂ ↦ by
        let x₁ : BirkhoffAlg hr (birkhoffRevConst c) hc_rev :=
          ⟨fun l ↦ (y₁.coord l).map PowerSeries.C⟩
        let x₂ : BirkhoffAlg hr (birkhoffRevConst c) hc_rev :=
          ⟨fun l ↦ (y₂.coord l).map PowerSeries.C⟩
        have hcomp : (PowerSeries.constantCoeff (R := k)).comp PowerSeries.C = RingHom.id k :=
          RingHom.ext fun a ↦ PowerSeries.constantCoeff_C a
        have hm1 : birkhoffAlgMap hr hc_rev (PowerSeries.constantCoeff (R := k)) x₁ = y₁ :=
          BirkhoffAlg.ext fun l ↦ by
            simp [x₁, Polynomial.map_map, hcomp]
        have hm2 : birkhoffAlgMap hr hc_rev (PowerSeries.constantCoeff (R := k)) x₂ = y₂ :=
          BirkhoffAlg.ext fun l ↦ by
            simp [x₂, Polynomial.map_map, hcomp]
        have h12 := hqV1_coord (x₁ * x₂)
        have h1 := hqV1_coord x₁
        have h2 := hqV1_coord x₂
        rw [map_mul, map_mul] at h12
        rw [h1, h2] at h12
        have hcoord : ∀ l, ((x₁ * x₂).coord l).map (PowerSeries.constantCoeff (R := k)) =
            (y₁ * y₂).coord l := fun l ↦ by
          have := congrArg (fun z ↦ z.coord l)
            (show birkhoffAlgMap hr hc_rev (PowerSeries.constantCoeff (R := k)) (x₁ * x₂) =
              y₁ * y₂ by rw [map_mul, hm1, hm2])
          exact this
        have hx1c : ∀ l, (x₁.coord l).map (PowerSeries.constantCoeff (R := k)) = y₁.coord l :=
          fun l ↦ congrArg (fun z ↦ z.coord l) hm1
        have hx2c : ∀ l, (x₂.coord l).map (PowerSeries.constantCoeff (R := k)) = y₂.coord l :=
          fun l ↦ congrArg (fun z ↦ z.coord l) hm2
        simp_rw [hcoord, hx1c, hx2c] at h12
        exact h12.symm
      map_zero' := by
        simp only [BirkhoffAlg.zero_coord, map_zero, zero_mul, Finset.sum_const_zero]
      map_add' := fun y₁ y₂ ↦ by
        simp only [BirkhoffAlg.add_coord, map_add, add_mul, Finset.sum_add_distrib] }
  have hqE1'_comp : ∀ x : BirkhoffAlg hr (birkhoffRevConst c) hc_rev,
      qE1' (birkhoffAlgMap hr hc_rev (PowerSeries.constantCoeff (R := k)) x) = mkE (qV1 x) :=
    fun x ↦ (hqV1_coord x).symm
  -- `qV1` kills `birkhoffJacIdeal hr hc_rev`, hence `qE1'` kills its image!
  have hqV1_jac : ∀ x ∈ birkhoffJacIdeal hr hc_rev, qV1 x = 0 := fun x hx ↦ by
    apply Subtype.ext
    rw [hqV1, ZeroMemClass.coe_zero]
    have hmemK : birkhoffAlgMap hr hc_rev (algebraMap R K) x ∈
        birkhoffJacIdeal hr (IsBirkhoffConst.map (algebraMap R K) hc_rev) := by
      rw [← map_birkhoffJacIdeal_algMap (hc := hc_rev) (algebraMap R K)]
      exact Ideal.mem_map_of_mem _ hx
    have hmemCast : eCastK (birkhoffAlgMap hr hc_rev (algebraMap R K) x) ∈
        birkhoffJacIdeal hr hcK_rev := by
      have hJacEq : Ideal.map eCastK.toRingHom
          (birkhoffJacIdeal hr (IsBirkhoffConst.map (algebraMap R K) hc_rev)) =
          birkhoffJacIdeal hr hcK_rev :=
        birkhoffJacIdeal_cast hr hrev_map_K.symm _ _ eCastK fun _ _ ↦ rfl
      rw [← hJacEq]
      exact Ideal.mem_map_of_mem _ hmemK
    exact hq1_jac _ hmemCast
  have hqE1'_jac : ∀ y ∈ birkhoffJacIdeal hr
      (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc_rev), qE1' y = 0 := by
    intro y hy
    rw [← map_birkhoffJacIdeal_algMap (hc := hc_rev) (PowerSeries.constantCoeff (R := k))] at hy
    refine Submodule.span_induction (p := fun y _ ↦ qE1' y = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r' a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hy
    rintro _ ⟨x, hx, rfl⟩
    rw [hqE1'_comp, hqV1_jac x hx, map_zero]
  let qE1 : BirkhoffAlg hr _ hc0_rev →+* E := qE1'.comp eCast0.symm.toRingHom
  have hqE1_jac : ∀ y ∈ birkhoffJacIdeal hr hc0_rev, qE1 y = 0 := by
    intro y hy
    have hJacEq : Ideal.map eCast0.toRingHom
        (birkhoffJacIdeal hr
          (IsBirkhoffConst.map (PowerSeries.constantCoeff (R := k)) hc_rev)) =
        birkhoffJacIdeal hr hc0_rev :=
      birkhoffJacIdeal_cast hr hrev_map_0.symm _ _ eCast0 fun _ _ ↦ rfl
    rw [← hJacEq, Ideal.mem_map_iff_of_surjective eCast0.toRingHom eCast0.surjective] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    change qE1' (eCast0.symm (eCast0 w)) = 0
    rw [RingEquiv.symm_apply_apply]
    exact hqE1'_jac w hw
  -- Construct `χ₁_0 : MvPolynomial (Fin r) k →+* E` on chart `U₁`.
  let χ1 : MvPolynomial (Fin r) k →+* E :=
    (qE1.comp e1Base.symm.toRingHom).comp (Ideal.Quotient.mk (combIdeal1 C))
  have hχ1_I : ∀ f ∈ combIdeal1 C, χ1 f = 0 := fun f hf ↦ by
    change qE1 (e1Base.symm (Ideal.Quotient.mk (combIdeal1 C) f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero, map_zero]
  have hχ1_y0 : χ1 (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))) = 0 := by
    change qE1 (e1Base.symm (Ideal.Quotient.mk (combIdeal1 C)
      (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))))) = 0
    rw [← he1T, RingEquiv.symm_apply_apply]
    have hTcast : eCast0.symm (birkhoffT hr hc0_rev) =
        birkhoffAlgMap hr hc_rev (PowerSeries.constantCoeff (R := k)) (birkhoffT hr hc_rev) := by
      rw [birkhoffAlgMap_birkhoffT]
      exact birkhoffT_cast hr hrev_map_0 _ _ eCast0.symm fun _ _ ↦ rfl
    change qE1' (eCast0.symm (birkhoffT hr hc0_rev)) = 0
    rw [hTcast, hqE1'_comp]
    have hqV1_T : qV1 (birkhoffT hr hc_rev) =
        ⟨q1 (birkhoffT hr hcK_rev), ht1_mem⟩ := Subtype.ext (by
      rw [hqV1, birkhoffAlgMap_birkhoffT, hq1'_T])
    rw [hqV1_T]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht1_max
  let e1Emb : Fin r ↪ Fin (khoslaDegree r s) :=
    ⟨fun j ↦ ⟨j.val, by
        change j.val < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩,
      fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have he1Emb : ∀ j : Fin r,
      e1Base (birkhoffPres hr hc0_rev (MvPolynomial.X (e1Emb j))) =
        Ideal.Quotient.mk (combIdeal1 C) (MvPolynomial.X j) := fun j ↦ by
    by_cases hj : j.val = 0
    · have hj_eq : j = chart1Zero (Nat.le_of_succ_le hr) := Fin.ext hj
      subst hj_eq
      have h0 : e1Emb (chart1Zero (Nat.le_of_succ_le hr)) = ⟨0, khoslaDegree_pos hr⟩ :=
        Fin.ext rfl
      rw [h0, birkhoffPres_X_zero, he1T]
    · let j' : Fin (r - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hjeq : j = ⟨j'.val + 1, by have := j'.isLt; omega⟩ := Fin.ext (by dsimp [j']; omega)
      have heq : e1Emb j = ⟨j'.val + 1, by
          change j'.val + 1 < r * s + r
          have := j'.isLt; have := Nat.zero_le (r * s); omega⟩ :=
        Fin.ext (by change j.val = j'.val + 1; dsimp only [j']; omega)
      rw [heq, birkhoffPres_X_nonzero ⟨⟨j'.val + 1, by
        change j'.val + 1 < r * s + r
        have := j'.isLt; have := Nat.zero_le (r * s); omega⟩, Nat.succ_ne_zero _⟩,
        he1Gen j', ← hjeq]
  have hχ1_jac : ∀ (f : Fin (r - 1) → MvPolynomial (Fin r) k),
      (∀ a, f a ∈ combIdeal1 C) →
      ∀ (cols : Fin (r - 1) → Fin r),
        (Matrix.of fun a b ↦ χ1 (MvPolynomial.pderiv (cols b) (f a))).det = 0 :=
    fun f hf cols ↦ chart_jac_zero_of_birkhoff_hom hr hc0_rev (combIdeal1 C) e1Base e1Emb
      he1Emb he1C qE1 hqE1_jac f hf cols
  -- Some `coverElem1 hr C u` is nonzero under `χ1`.
  have hex_u : ∃ u : CoverIdx r s, χ1 (coverElem1 hr C u) ≠ 0 := by
    by_contra hall
    have hle : combIdeal1 C ⊔ Ideal.span (Set.range (coverElem1 hr C)) ≤ RingHom.ker χ1 := by
      refine sup_le hχ1_I ?_
      rw [Ideal.span_le]
      rintro _ ⟨u, rfl⟩
      by_contra hne
      exact hall ⟨u, hne⟩
    rw [combIdeal1_sup_cover_eq_top hr C] at hle
    have h1 : χ1 1 = 0 := hle Submodule.mem_top
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨u, hu⟩ := hex_u
  rcases u with w | ⟨i, m⟩
  · rw [coverElem1_inl] at hu
    exact not_smoothOpen_of_jac_zero hr C (Fin.last r) (compG_ne_zero C) χ1
      (combIdeal1 C) (combIdeal1_eq_iInf C) hχ1_I hχ1_jac w hu
  · rw [coverElem1_inr] at hu
    obtain ⟨d_el, hd_el⟩ := chart1Zero_dvd_sNode1 hr C i m
    exact hu (by rw [hd_el, map_mul, hχ1_y0, zero_mul])

/-- **Chart `U₀` finite contradiction**: any specialization of `BirkhoffAlg hr _ hcK` into a
valuation ring `V ⊆ F` sending `birkhoffT` into `V` and killing `birkhoffJacIdeal` contradicts the
first-order node smoothing and smooth-open cover of `U₀`. -/
private theorem not_chart0_at_finite_of_jac_zero {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
      (PowerSeries k)[X]}
    (hc : IsBirkhoffConst r s c)
    (I₀1 : Ideal (TruncPoly (MvPolynomial (Fin r) k) 1))
    (e0First : BirkhoffAlg hr (birkhoffMapConst (powerSeriesToTrunc k 1) c)
      (IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc) ≃+*
      (TruncPoly (MvPolynomial (Fin r) k) 1 ⧸ I₀1))
    (hI₀1_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) 1) I₀1 = combIdeal0 C)
    (hnode : ∀ (i : Fin s) (j : Fin (r + 2)),
      ∃ (h : TruncPoly (Localization.Away (sNode0 hr C i j)) 1)
        (q : Localization.Away (sNode0 hr C i j)),
        h ∈ Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k) _) 1) I₀1 ∧
        h = truncC _ 1 (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i j * nodeB0 hr C i j)) +
          truncEps _ 1 * truncC _ 1 q ∧
        evNodePt0 hr C i j q = 1)
    (he1stT : e0First (birkhoffT hr (IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc)) =
      Ideal.Quotient.mk I₀1 (truncC (MvPolynomial (Fin r) k) 1
        (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)))))
    (he1stGen : ∀ j : Fin (r - 1),
      e0First (birkhoffGen hr (IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc)
        ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := j.isLt; have := Nat.zero_le (r * s); omega⟩) =
      Ideal.Quotient.mk I₀1 (truncC (MvPolynomial (Fin r) k) 1
        (MvPolynomial.X ⟨j.val, by have := j.isLt; omega⟩)))
    (he1stC : ∀ a : TruncPoly k 1,
      e0First (algebraMap (TruncPoly k 1) _ a) =
        Ideal.Quotient.mk I₀1 (truncMap MvPolynomial.C 1 a))
    (V : ValuationSubring F) (fV : PowerSeries k →+* V)
    (hv_ne : fV PowerSeries.X ≠ 0)
    (hv_max : fV PowerSeries.X ∈ IsLocalRing.maximalIdeal V)
    (q : BirkhoffAlg hr
      (birkhoffMapConst (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) c)
      (IsBirkhoffConst.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) hc) →+* F)
    (hfV_eq : ∀ a : PowerSeries k,
      (fV a : F) = q (algebraMap (FractionRing (PowerSeries k)) _
        (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) a)))
    (hq_jac : ∀ x ∈ birkhoffJacIdeal hr
      (IsBirkhoffConst.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) hc),
      q x = 0)
    (ht : q (birkhoffT hr
      (IsBirkhoffConst.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) hc)) ∈ V) :
    False := by
  classical
  let R := PowerSeries k
  let K := FractionRing R
  let hcK := IsBirkhoffConst.map (algebraMap R K) hc
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let v : V := fV PowerSeries.X
  obtain ⟨qV, hqV⟩ := exists_birkhoff_hom_to_valuationSubring hr hc q V fV hfV_eq ht
  have hqV_jac : ∀ x ∈ birkhoffJacIdeal hr hc, qV x = 0 := fun x hx ↦ Subtype.ext (by
    rw [hqV, ZeroMemClass.coe_zero]
    apply hq_jac
    rw [← map_birkhoffJacIdeal_algMap (hc := hc) (algebraMap R K)]
    exact Ideal.mem_map_of_mem _ hx)
  let R2 := V ⧸ Ideal.span {v ^ 2}
  let mk2 : V →+* R2 := Ideal.Quotient.mk (Ideal.span {v ^ 2})
  let vbar : R2 := mk2 v
  have hvbar2 : vbar ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let φ2 : TruncPoly k 1 →+* R2 := Ideal.Quotient.lift
    (Ideal.span {Polynomial.X ^ 2})
    (Polynomial.eval₂RingHom ((mk2.comp fV).comp PowerSeries.C) vbar)
    (fun p hp ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change vbar ^ 2 * _ = 0
      rw [hvbar2, zero_mul])
  have hφ2_trunc : ∀ g : R, φ2 (powerSeriesToTrunc k 1 g) = mk2 (fV g) := fun g ↦ by
    have hdvd : PowerSeries.X ^ 2 ∣ g - (PowerSeries.trunc 2 g : R) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      simp [hn]
    obtain ⟨h, hh⟩ := hdvd
    have h1 := congrArg (mk2.comp fV) hh
    simp only [RingHom.comp_apply, map_sub, map_mul, map_pow] at h1
    change mk2 (fV g) - mk2 (fV (PowerSeries.trunc 2 g : R)) = vbar ^ 2 * mk2 (fV h) at h1
    rw [hvbar2, zero_mul, sub_eq_zero] at h1
    rw [h1]
    change Polynomial.eval₂RingHom ((mk2.comp fV).comp PowerSeries.C) vbar
        (PowerSeries.trunc 2 g) = mk2 (fV (PowerSeries.trunc 2 g : R))
    induction (PowerSeries.trunc 2 g) using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.coe_add, hp₁, hp₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, map_mul, map_pow]
      rfl
  -- Build `q1 : BirkhoffAlg hr (birkhoffMapConst (powerSeriesToTrunc k 1) c) _ →+* R2`.
  let hc1 := IsBirkhoffConst.map (powerSeriesToTrunc k 1) hc
  let t2 : R2 := mk2 (qV (birkhoffT hr hc))
  let v2 : Fin (khoslaDegree r s) → R2 := fun l ↦ mk2 (qV (birkhoffGen hr hc l))
  have hqV_mod2 : ∀ x : BirkhoffAlg hr c hc,
      mk2 (qV x) = ∑ l, Polynomial.eval₂RingHom φ2 t2
        ((x.coord l).map (powerSeriesToTrunc k 1)) * v2 l := fun x ↦ by
    conv_lhs => rw [birkhoffAlg_eq_sum x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_mul]
    congr 1
    rw [← aeval_birkhoffT]
    induction (x.coord l) using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.map_add, hp₁, hp₂]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, map_mul, map_pow, map_mul, map_pow, Polynomial.map_monomial,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      congr 1
      have ha : qV (algebraMap R _ a) = fV a := Subtype.ext (by
        rw [hqV, hfV_eq a]
        refine congrArg q (BirkhoffAlg.ext fun m ↦ ?_)
        change (birkhoffAlgMap hr hc (algebraMap R K) (algebraMap R _ a)).coord m =
          (algebraMap K (BirkhoffAlg hr _ hcK) (algebraMap R K a)).coord m
        rw [birkhoffAlgMap_coord, BirkhoffAlg.algebraMap_base_coord,
          BirkhoffAlg.algebraMap_base_coord]
        split_ifs <;> simp)
      rw [ha, hφ2_trunc a]
  have htoTrunc_surj : Function.Surjective (powerSeriesToTrunc k 1) := fun z ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨(p : R), ?_⟩
    change Ideal.Quotient.mk _ (PowerSeries.trunc 2 (p : R)) = Ideal.Quotient.mk _ p
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro n hn
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
    simp [hn]
  choose lift1 hlift1 using htoTrunc_surj
  let q1 : BirkhoffAlg hr (birkhoffMapConst (powerSeriesToTrunc k 1) c) hc1 →+* R2 :=
    { toFun := fun y ↦ ∑ l, Polynomial.eval₂RingHom φ2 t2 (y.coord l) * v2 l
      map_one' := by
        have h := hqV_mod2 1
        rw [map_one, map_one] at h
        have h1 : ∀ l, ((1 : BirkhoffAlg hr c hc).coord l).map (powerSeriesToTrunc k 1) =
            (1 : BirkhoffAlg hr (birkhoffMapConst (powerSeriesToTrunc k 1) c) hc1).coord l :=
          fun l ↦ by simp only [BirkhoffAlg.one_coord]; split_ifs <;> simp
        simp_rw [h1] at h
        exact h.symm
      map_mul' := fun y₁ y₂ ↦ by
        let liftPoly : (TruncPoly k 1)[X] → R[X] := fun p ↦
          ∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.monomial n (lift1 (p.coeff n))
        have hlift_map : ∀ p : (TruncPoly k 1)[X],
            (liftPoly p).map (powerSeriesToTrunc k 1) = p := fun p ↦ by
          ext n
          rw [Polynomial.coeff_map]
          dsimp only [liftPoly]
          rw [polynomial_finset_sum_coeff]
          by_cases hn : n ≤ p.natDegree
          · rw [Finset.sum_eq_single n]
            · simp [hlift1]
            · intro m _ hmn; simp [hmn]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hnot
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            have h0 : ∑ m ∈ Finset.range (p.natDegree + 1),
                (Polynomial.monomial m (lift1 (p.coeff m))).coeff n = 0 := by
              refine Finset.sum_eq_zero fun m hm ↦ ?_
              have hmn : m ≠ n := by have := Finset.mem_range.mp hm; omega
              simp [hmn]
            rw [h0, map_zero]
        let x₁ : BirkhoffAlg hr c hc := ⟨fun l ↦ liftPoly (y₁.coord l)⟩
        let x₂ : BirkhoffAlg hr c hc := ⟨fun l ↦ liftPoly (y₂.coord l)⟩
        have hm1 : birkhoffAlgMap hr hc (powerSeriesToTrunc k 1) x₁ = y₁ :=
          BirkhoffAlg.ext fun l ↦ hlift_map (y₁.coord l)
        have hm2 : birkhoffAlgMap hr hc (powerSeriesToTrunc k 1) x₂ = y₂ :=
          BirkhoffAlg.ext fun l ↦ hlift_map (y₂.coord l)
        have h12 := hqV_mod2 (x₁ * x₂)
        have h1 := hqV_mod2 x₁
        have h2 := hqV_mod2 x₂
        rw [map_mul, map_mul, h1, h2] at h12
        have hcoord : ∀ l, ((x₁ * x₂).coord l).map (powerSeriesToTrunc k 1) =
            (y₁ * y₂).coord l := fun l ↦
          congrArg (fun z ↦ z.coord l)
            (show birkhoffAlgMap hr hc (powerSeriesToTrunc k 1) (x₁ * x₂) = y₁ * y₂ by
              rw [map_mul, hm1, hm2])
        have hx1c : ∀ l, (x₁.coord l).map (powerSeriesToTrunc k 1) = y₁.coord l :=
          fun l ↦ congrArg (fun z ↦ z.coord l) hm1
        have hx2c : ∀ l, (x₂.coord l).map (powerSeriesToTrunc k 1) = y₂.coord l :=
          fun l ↦ congrArg (fun z ↦ z.coord l) hm2
        simp_rw [hcoord, hx1c, hx2c] at h12
        exact h12.symm
      map_zero' := by
        simp only [BirkhoffAlg.zero_coord, map_zero, zero_mul, Finset.sum_const_zero]
      map_add' := fun y₁ y₂ ↦ by
        simp only [BirkhoffAlg.add_coord, map_add, add_mul, Finset.sum_add_distrib] }
  have hq1_comp : ∀ x : BirkhoffAlg hr c hc,
      q1 (birkhoffAlgMap hr hc (powerSeriesToTrunc k 1) x) = mk2 (qV x) :=
    fun x ↦ (hqV_mod2 x).symm
  have hq1_jac : ∀ y ∈ birkhoffJacIdeal hr hc1, q1 y = 0 := by
    intro y hy
    rw [← map_birkhoffJacIdeal_algMap (hc := hc) (powerSeriesToTrunc k 1)] at hy
    refine Submodule.span_induction (p := fun y _ ↦ q1 y = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r' a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hy
    rintro _ ⟨x, hx, rfl⟩
    rw [hq1_comp, hqV_jac x hx, map_zero]
  -- Construct `χ₁ : TruncPoly P 1 →+* R2` via `e0First.symm`.
  let χ₁ : TruncPoly P 1 →+* R2 :=
    (q1.comp e0First.symm.toRingHom).comp (Ideal.Quotient.mk I₀1)
  have hχ₁_I : ∀ f ∈ I₀1, χ₁ f = 0 := fun f hf ↦ by
    change q1 (e0First.symm (Ideal.Quotient.mk I₀1 f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero, map_zero]
  have hχ₁_eps : χ₁ (truncEps P 1) = vbar := by
    have heps_eq : truncEps P 1 = truncMap MvPolynomial.C 1 (truncEps k 1) :=
      (truncMap_truncEps MvPolynomial.C 1).symm
    change q1 (e0First.symm (Ideal.Quotient.mk I₀1 (truncEps P 1))) = vbar
    rw [heps_eq, ← he1stC (truncEps k 1), RingEquiv.symm_apply_apply]
    have heps_alg : algebraMap (TruncPoly k 1) _ (truncEps k 1) =
        birkhoffAlgMap hr hc (powerSeriesToTrunc k 1) (algebraMap R _ PowerSeries.X) :=
      BirkhoffAlg.ext fun l ↦ by
        simp only [birkhoffAlgMap_coord, BirkhoffAlg.algebraMap_base_coord]
        split_ifs
        · rw [Polynomial.map_C]
          congr 1
          change Ideal.Quotient.mk _ Polynomial.X =
            Ideal.Quotient.mk _ (PowerSeries.trunc 2 (PowerSeries.X : R))
          rw [PowerSeries.trunc_X]
        · simp
    rw [heps_alg, hq1_comp]
    have hX : qV (algebraMap R _ PowerSeries.X) = v := Subtype.ext (by
      rw [hqV, hfV_eq PowerSeries.X]
      refine congrArg q (BirkhoffAlg.ext fun m ↦ ?_)
      change (birkhoffAlgMap hr hc (algebraMap R K)
          (algebraMap R _ PowerSeries.X)).coord m =
        (algebraMap K (BirkhoffAlg hr _ hcK) (algebraMap R K PowerSeries.X)).coord m
      rw [birkhoffAlgMap_coord, BirkhoffAlg.algebraMap_base_coord,
        BirkhoffAlg.algebraMap_base_coord]
      split_ifs <;> simp)
    rw [hX]
  -- First-order Jacobian minor vanishing via `det_jac_block_mem_birkhoffJacIdeal`.
  let e0Emb : Fin r ↪ Fin (khoslaDegree r s) :=
    ⟨fun j ↦ if h : j.val < r - 1 then
        ⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := Nat.zero_le (r * s); omega⟩
      else ⟨0, khoslaDegree_pos hr⟩,
      fun a b hab ↦ by
        have hv := congrArg Fin.val hab
        by_cases ha : a.val < r - 1 <;> by_cases hb : b.val < r - 1
        · simp only [ha, hb, ↓reduceDIte] at hv; exact Fin.ext (by omega)
        · simp only [ha, hb, ↓reduceDIte] at hv; omega
        · simp only [ha, hb, ↓reduceDIte] at hv; omega
        · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)⟩
  have hχ₁_jac : ∀ (f : Fin (r - 1) → MvPolynomial (Fin r) (TruncPoly k 1)),
      (∀ l, mvToTrunc k r 1 (f l) ∈ I₀1) →
      ∀ (cols : Fin (r - 1) → Fin r),
        (Matrix.of fun l c ↦
          χ₁ (mvToTrunc k r 1 (MvPolynomial.pderiv (cols c) (f l)))).det = 0 := by
    intro f hf cols
    let π1Ring : MvPolynomial (Fin r) (TruncPoly k 1) →+*
        BirkhoffAlg hr (birkhoffMapConst (powerSeriesToTrunc k 1) c) hc1 :=
      (e0First.symm.toRingHom.comp (Ideal.Quotient.mk I₀1)).comp (mvToTrunc k r 1)
    have hπ1_C : ∀ a : TruncPoly k 1,
        π1Ring (MvPolynomial.C a) = algebraMap _ _ a := fun a ↦ by
      change e0First.symm (Ideal.Quotient.mk I₀1 (mvToTrunc k r 1 (MvPolynomial.C a))) = _
      rw [mvToTrunc_C, ← he1stC a, RingEquiv.symm_apply_apply]
    let π1 : MvPolynomial (Fin r) (TruncPoly k 1) →ₐ[TruncPoly k 1]
        BirkhoffAlg hr (birkhoffMapConst (powerSeriesToTrunc k 1) c) hc1 :=
      { toRingHom := π1Ring, commutes' := hπ1_C }
    have hπ1_X : ∀ j : Fin r,
        π1 (MvPolynomial.X j) = birkhoffPres hr hc1 (MvPolynomial.X (e0Emb j)) := fun j ↦ by
      change e0First.symm (Ideal.Quotient.mk I₀1 (mvToTrunc k r 1 (MvPolynomial.X j))) = _
      rw [mvToTrunc_X]
      by_cases hj : j.val < r - 1
      · have heq : e0Emb j = ⟨j.val + 1, by
            change j.val + 1 < r * s + r
            have := Nat.zero_le (r * s); omega⟩ := by
          change (if h : j.val < r - 1 then _ else _) = _
          simp only [hj, ↓reduceDIte]
        rw [heq, birkhoffPres_X_nonzero ⟨⟨j.val + 1, by
          change j.val + 1 < r * s + r
          have := Nat.zero_le (r * s); omega⟩, Nat.succ_ne_zero _⟩,
          ← he1stGen ⟨j.val, hj⟩, RingEquiv.symm_apply_apply]
      · have hj_last : j = chart0Last hr1 := Fin.ext
          (show j.val = r - 1 by have := j.isLt; omega)
        have heq : e0Emb j = ⟨0, khoslaDegree_pos hr⟩ := by
          change (if h : j.val < r - 1 then _ else _) = _
          simp only [hj, ↓reduceDIte]
        rw [heq, birkhoffPres_X_zero, hj_last, ← he1stT, RingEquiv.symm_apply_apply]
    have hlift : ∀ m : Fin (khoslaDegree r s), m ∉ Set.range e0Emb →
        ∃ Q : MvPolynomial (Fin r) (TruncPoly k 1),
          π1 Q = birkhoffPres hr hc1 (MvPolynomial.X m) := by
      intro m _
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
        (e0First (birkhoffPres hr hc1 (MvPolynomial.X m)))
      obtain ⟨Q, hQ⟩ := mvToTrunc_surjective (k := k) r 1 z
      refine ⟨Q, ?_⟩
      change e0First.symm (Ideal.Quotient.mk I₀1 (mvToTrunc k r 1 Q)) = _
      rw [hQ, hz, RingEquiv.symm_apply_apply]
    have hπ1_f : ∀ l, π1 (f l) = 0 := fun l ↦ by
      change e0First.symm (Ideal.Quotient.mk I₀1 (mvToTrunc k r 1 (f l))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hf l), map_zero]
    have hmem := det_jac_block_mem_birkhoffJacIdeal e0Emb π1 hπ1_X hlift f hπ1_f cols
    have h0 := hq1_jac _ hmem
    rw [RingHom.map_det] at h0
    exact h0
  -- Build `χ₀ = mkE2 ∘ χ₁ ∘ truncC P 1 : P →+* E` for the base cover.
  let E := V ⧸ IsLocalRing.maximalIdeal V
  let _ : Field E := Ideal.Quotient.field (IsLocalRing.maximalIdeal V)
  let mkE2 : R2 →+* E := Ideal.quotientMap (I := Ideal.span {v ^ 2})
    (IsLocalRing.maximalIdeal V) (RingHom.id V) (show Ideal.span {v ^ 2} ≤ _ from by
      rw [Ideal.comap_id, Ideal.span_singleton_le_iff_mem, sq]
      exact Ideal.mul_mem_left _ v hv_max)
  let χ₀ : P →+* E := (mkE2.comp χ₁).comp (truncC P 1)
  have hχ₀_I : ∀ f ∈ combIdeal0 C, χ₀ f = 0 := fun f hf ↦ by
    rw [← hI₀1_base] at hf
    have hsurj : Function.Surjective (truncToBase P 1) := fun g ↦
      ⟨truncC P 1 g, truncToBase_truncC 1 g⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hf
    obtain ⟨R1, hR1⟩ := truncPoly_one_eq z
    have hz0 := congrArg mkE2 (hχ₁_I z hz_mem)
    rw [hR1, hz_eq, map_add, map_mul, hχ₁_eps, map_add, map_mul,
      show mkE2 vbar = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv_max,
      zero_mul, add_zero, map_zero] at hz0
    exact hz0
  have hχ₀_jac : ∀ (f : Fin (r - 1) → P), (∀ a, f a ∈ combIdeal0 C) →
      ∀ (cols : Fin (r - 1) → Fin r),
        (Matrix.of fun a b ↦ χ₀ (MvPolynomial.pderiv (cols b) (f a))).det = 0 := by
    intro f hf cols
    have hlift_f : ∀ a,
        ∃ R_a : P, truncC P 1 (f a) + truncEps P 1 * truncC P 1 R_a ∈ I₀1 := by
      intro a
      have ha := hf a
      rw [← hI₀1_base] at ha
      have hsurj : Function.Surjective (truncToBase P 1) := fun g ↦
        ⟨truncC P 1 g, truncToBase_truncC 1 g⟩
      obtain ⟨z, hz_mem, hz_eq⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp ha
      obtain ⟨R_a, hR_a⟩ := truncPoly_one_eq z
      refine ⟨R_a, ?_⟩
      rw [← hz_eq, ← hR_a]
      exact hz_mem
    choose R_f hR_f using hlift_f
    let f1 : Fin (r - 1) → MvPolynomial (Fin r) (TruncPoly k 1) := fun a ↦
      MvPolynomial.map (truncC k 1) (f a) +
        MvPolynomial.C (truncEps k 1) * MvPolynomial.map (truncC k 1) (R_f a)
    have hf1_mem : ∀ a, mvToTrunc k r 1 (f1 a) ∈ I₀1 := fun a ↦ by
      dsimp only [f1]
      rw [map_add, map_mul, mvToTrunc_map_truncC, mvToTrunc_map_truncC, mvToTrunc_C,
        truncMap_truncEps]
      exact hR_f a
    have h0 := congrArg mkE2 (hχ₁_jac f1 hf1_mem cols)
    rw [RingHom.map_det, map_zero] at h0
    convert h0 using 2
    ext a b
    dsimp only [f1, χ₀]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, pderiv_map_comm,
      map_mul, mvToTrunc_map_truncC, mvToTrunc_C, truncMap_truncEps]
    rw [hχ₁_eps, show mkE2 vbar = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv_max,
      zero_mul, add_zero]
    rfl
  -- By `combIdeal0_sup_cover_eq_top`, some `coverElem0 hr C u` is nonzero under `χ₀`.
  have hex_u : ∃ u : CoverIdx r s, χ₀ (coverElem0 hr C u) ≠ 0 := by
    by_contra hall
    have hle : combIdeal0 C ⊔ Ideal.span (Set.range (coverElem0 hr C)) ≤
        RingHom.ker χ₀ := by
      refine sup_le hχ₀_I ?_
      rw [Ideal.span_le]
      rintro _ ⟨u, rfl⟩
      by_contra hne
      exact hall ⟨u, hne⟩
    rw [combIdeal0_sup_cover_eq_top hr C] at hle
    have h1 : χ₀ 1 = 0 := hle Submodule.mem_top
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨u, hu⟩ := hex_u
  rcases u with w | ⟨i, m⟩
  · rw [coverElem0_inl] at hu
    exact not_smoothOpen_of_jac_zero hr C 0 (compF_ne_zero C) χ₀
      (combIdeal0 C) (combIdeal0_eq_iInf C) hχ₀_I hχ₀_jac w hu
  · rw [coverElem0_inr] at hu
    exact not_nodeOpen_of_jac_zero hr C i m V v hv_ne hv_max I₀1 hI₀1_base (hnode i m)
      χ₁ hχ₁_eps hχ₁_I hχ₁_jac hu

/-- **Generic smoothness of the formal power-series Birkhoff family**: over an algebraically
closed field `k` of characteristic `0`, for any `hr : 2 ≤ r` and `C : RationalComb k r s`, there
exist formal power-series Birkhoff structure constants `c` satisfying `IsBirkhoffConst r s c`
such that over `FractionRing (PowerSeries k)` both the chart `U₀` and reversed chart `U₁`
Jacobian ideals (`birkhoffJacIdeal`) contain `1`, while `birkhoffQuadMat hr hc` has a square
minor of size `min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)` whose
determinant has nonzero constant term in `k`. -/
theorem exists_birkhoffPowerSeries_jac_unit {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 2 ≤ r) (C : RationalComb k r s) :
    ∃ (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) →
        (PowerSeries k)[X])
      (hc : IsBirkhoffConst r s c)
      (rows : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
        Sym2 (Fin (r + 1)))
      (cols : Fin (min ((r + 2).choose 2) (2 * khoslaDegree r s + 1 - khoslaGenus r s)) →
        BirkhoffSec2Idx r s),
      (1 : BirkhoffAlg hr
          (birkhoffMapConst (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) c)
          (IsBirkhoffConst.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) hc)) ∈
        birkhoffJacIdeal hr
          (IsBirkhoffConst.map (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) hc) ∧
      (1 : BirkhoffAlg hr
          (birkhoffRevConst (birkhoffMapConst
            (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) c))
          (IsBirkhoffConst.rev
            (IsBirkhoffConst.map
              (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) hc))) ∈
        birkhoffJacIdeal hr
          (IsBirkhoffConst.rev
            (IsBirkhoffConst.map
              (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))) hc)) ∧
      PowerSeries.constantCoeff (R := k)
        (((birkhoffQuadMat hr hc).submatrix rows cols).det) ≠ 0 := by
  classical
  obtain ⟨c, hc, I₀1, e0Base, e1Base, e0First, rows, cols, hI₀1_base, hnode,
    ⟨he0T, he0Gen, he0C⟩, ⟨he1T, he1Gen, he1C⟩,
    ⟨he1stT, he1stGen, he1stC⟩, hdet_ne⟩ := exists_birkhoffPowerSeries_deform hr C
  let R := PowerSeries k
  let K := FractionRing R
  let hcK := IsBirkhoffConst.map (algebraMap R K) hc
  let hcK_rev := IsBirkhoffConst.rev hcK
  let A₀_K := BirkhoffAlg hr (birkhoffMapConst (algebraMap R K) c) hcK
  let A₁_K := BirkhoffAlg hr (birkhoffRevConst (birkhoffMapConst (algebraMap R K) c)) hcK_rev
  -- Step 1: Prove `1 ∈ birkhoffJacIdeal hr hcK`.
  have hjac0 : (1 : A₀_K) ∈ birkhoffJacIdeal hr hcK := by
    by_contra h1_not
    have hne_top : birkhoffJacIdeal hr hcK ≠ ⊤ := fun htop ↦
      h1_not (htop ▸ Submodule.mem_top)
    obtain ⟨𝔪, h𝔪_max, h𝔪_le⟩ := Ideal.exists_le_maximal _ hne_top
    let _ : Field (A₀_K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let F := A₀_K ⧸ 𝔪
    let q : A₀_K →+* F := Ideal.Quotient.mk 𝔪
    have hq_jac : ∀ x ∈ birkhoffJacIdeal hr hcK, q x = 0 := fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (h𝔪_le hx)
    let f : R →+* F := q.comp ((algebraMap K A₀_K).comp (algebraMap R K))
    obtain ⟨V, hfV_mem, hfV_loc⟩ := IsLocalRing.exists_factor_valuationRing f
    let fV : R →+* V := f.codRestrict V.toSubring hfV_mem
    have hfV_eq : ∀ a : R,
        (fV a : F) = q (algebraMap K A₀_K (algebraMap R K a)) := fun _ ↦ rfl
    let v : V := fV PowerSeries.X
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hX_F : f PowerSeries.X = 0 := congrArg Subtype.val hv0
      have hX_K : algebraMap R K PowerSeries.X ≠ 0 := by
        simpa only [map_zero] using (IsFractionRing.injective R K).ne_iff.mpr PowerSeries.X_ne_zero
      exact hX_K ((q.comp (algebraMap K A₀_K)).injective.eq_iff.mp
        (by simpa [f, map_zero] using hX_F))
    have hv_max : v ∈ IsLocalRing.maximalIdeal V := by
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      have hXu : IsUnit (PowerSeries.X : R) := hfV_loc.map_nonunit _ hu
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at hXu
      exact not_isUnit_zero hXu
    let t : F := q (birkhoffT hr hcK)
    by_cases ht : t ∈ V
    · exact not_chart0_at_finite_of_jac_zero hr C hc I₀1 e0First hI₀1_base hnode
        he1stT he1stGen he1stC V fV hv_ne hv_max q hfV_eq hq_jac ht
    · -- Case 2: `t ∉ V`. Transfer via `birkhoffGlueEquiv` to `U₁` at `t⁻¹`.
      have ht_ne : t ≠ 0 := fun h0 ↦ ht (h0 ▸ V.zero_mem)
      have ht_inv_mem : t⁻¹ ∈ V := (V.mem_or_inv_mem t).resolve_left ht
      have ht_inv_max : (⟨t⁻¹, ht_inv_mem⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
        rw [IsLocalRing.mem_maximalIdeal]
        intro hu
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
        have hwt : (w : F) = t := by
          have h1 : t⁻¹ * (w : F) = 1 := by
            simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val hw
          calc (w : F) = (t * t⁻¹) * (w : F) := by rw [mul_inv_cancel₀ ht_ne, one_mul]
            _ = t * (t⁻¹ * (w : F)) := by ring
            _ = t := by rw [h1, mul_one]
        exact ht (hwt ▸ w.2)
      let qLoc : Localization.Away (birkhoffT hr hcK) →+* F :=
        IsLocalization.Away.lift (birkhoffT hr hcK) (isUnit_iff_ne_zero.mpr ht_ne)
      let q1 : A₁_K →+* F :=
        (qLoc.comp (birkhoffGlueEquiv hr hcK).symm.toRingHom).comp
          (algebraMap A₁_K (Localization.Away (birkhoffT hr hcK_rev)))
      have hq1_T : q1 (birkhoffT hr hcK_rev) = t⁻¹ := by
        have hmul : t * q1 (birkhoffT hr hcK_rev) = 1 := by
          have h1 : birkhoffGlueEquiv hr hcK (algebraMap A₀_K _ (birkhoffT hr hcK)) *
              algebraMap A₁_K _ (birkhoffT hr hcK_rev) = 1 := by
            rw [birkhoffGlueEquiv_algebraMap, birkhoffToLocRev_birkhoffT, mul_comm,
              IsLocalization.Away.mul_invSelf]
          have h2 := congrArg (qLoc.comp (birkhoffGlueEquiv hr hcK).symm.toRingHom) h1
          simp only [RingHom.comp_apply, map_mul, map_one] at h2
          change qLoc ((birkhoffGlueEquiv hr hcK).symm
              (birkhoffGlueEquiv hr hcK (algebraMap A₀_K _ (birkhoffT hr hcK)))) *
            q1 (birkhoffT hr hcK_rev) = 1 at h2
          rw [AlgEquiv.symm_apply_apply, IsLocalization.Away.lift_eq] at h2
          exact h2
        calc q1 (birkhoffT hr hcK_rev)
            = (t⁻¹ * t) * q1 (birkhoffT hr hcK_rev) := by rw [inv_mul_cancel₀ ht_ne, one_mul]
          _ = t⁻¹ * (t * q1 (birkhoffT hr hcK_rev)) := by ring
          _ = t⁻¹ := by rw [hmul, mul_one]
      have hq1_alg : ∀ a : R,
          (fV a : F) = q1 (algebraMap K A₁_K (algebraMap R K a)) := fun a ↦ by
        rw [hfV_eq a]
        change q (algebraMap K A₀_K (algebraMap R K a)) =
          qLoc ((birkhoffGlueEquiv hr hcK).symm
            (algebraMap A₁_K _ (algebraMap K A₁_K (algebraMap R K a))))
        have hc_eq : (birkhoffGlueEquiv hr hcK).symm
            (algebraMap A₁_K _ (algebraMap K A₁_K (algebraMap R K a))) =
            algebraMap A₀_K _ (algebraMap K A₀_K (algebraMap R K a)) := by
          rw [← IsScalarTower.algebraMap_apply K A₁_K _,
            ← IsScalarTower.algebraMap_apply K A₀_K _]
          exact (birkhoffGlueEquiv hr hcK).symm.commutes (algebraMap R K a)
        rw [hc_eq, IsLocalization.Away.lift_eq]
      have hq1_jac : ∀ x ∈ birkhoffJacIdeal hr hcK_rev, q1 x = 0 := fun x hx ↦ by
        have hmem : algebraMap A₁_K (Localization.Away (birkhoffT hr hcK_rev)) x ∈
            Ideal.map (birkhoffGlueEquiv hr hcK).toRingHom
              (Ideal.map (algebraMap A₀_K (Localization.Away (birkhoffT hr hcK)))
                (birkhoffJacIdeal hr hcK)) := by
          rw [map_birkhoffJacIdeal_glue hr hcK]
          exact Ideal.mem_map_of_mem _ hx
        rw [Ideal.mem_map_iff_of_surjective (birkhoffGlueEquiv hr hcK).toRingHom
          (birkhoffGlueEquiv hr hcK).surjective] at hmem
        obtain ⟨y, hy, hy_eq⟩ := hmem
        have hsym : (birkhoffGlueEquiv hr hcK).symm (algebraMap A₁_K _ x) = y := by
          rw [← hy_eq]; exact (birkhoffGlueEquiv hr hcK).symm_apply_apply y
        change qLoc ((birkhoffGlueEquiv hr hcK).symm (algebraMap A₁_K _ x)) = 0
        rw [hsym]
        refine Submodule.span_induction (p := fun z _ ↦ qLoc z = 0) ?_ (map_zero _)
          (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun r' a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hy
        rintro _ ⟨w, hw, rfl⟩
        rw [IsLocalization.Away.lift_eq]
        exact hq_jac w hw
      exact not_chart1_at_zero_of_jac_zero hr C hc e1Base he1T he1Gen he1C V fV hv_max q1
        hq1_alg hq1_jac (hq1_T.symm ▸ ht_inv_mem) (by simpa only [hq1_T] using ht_inv_max)
  -- Step 2: Prove `1 ∈ birkhoffJacIdeal hr hcK_rev`.
  have hjac1 : (1 : A₁_K) ∈ birkhoffJacIdeal hr hcK_rev := by
    by_contra h1_not
    have hne_top : birkhoffJacIdeal hr hcK_rev ≠ ⊤ := fun htop ↦
      h1_not (htop ▸ Submodule.mem_top)
    obtain ⟨𝔪, h𝔪_max, h𝔪_le⟩ := Ideal.exists_le_maximal _ hne_top
    let _ : Field (A₁_K ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let F := A₁_K ⧸ 𝔪
    let q1 : A₁_K →+* F := Ideal.Quotient.mk 𝔪
    have hq1_jac : ∀ x ∈ birkhoffJacIdeal hr hcK_rev, q1 x = 0 := fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (h𝔪_le hx)
    by_cases ht1 : q1 (birkhoffT hr hcK_rev) = 0
    · let f : R →+* F := q1.comp ((algebraMap K A₁_K).comp (algebraMap R K))
      obtain ⟨V, hfV_mem, hfV_loc⟩ := IsLocalRing.exists_factor_valuationRing f
      let fV : R →+* V := f.codRestrict V.toSubring hfV_mem
      have hv_max : fV PowerSeries.X ∈ IsLocalRing.maximalIdeal V := by
        rw [IsLocalRing.mem_maximalIdeal]
        intro hu
        have hXu : IsUnit (PowerSeries.X : R) := hfV_loc.map_nonunit _ hu
        rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at hXu
        exact not_isUnit_zero hXu
      exact not_chart1_at_zero_of_jac_zero hr C hc e1Base he1T he1Gen he1C V fV hv_max q1
        (fun _ ↦ rfl) hq1_jac (ht1.symm ▸ V.zero_mem)
        (by
          have h0 : (⟨q1 (birkhoffT hr hcK_rev), ht1.symm ▸ V.zero_mem⟩ : V) = 0 :=
            Subtype.ext ht1
          rw [h0]
          exact Submodule.zero_mem _)
    · -- `q1 (birkhoffT hr hcK_rev) ≠ 0`: glue back to `A₀_K` where `1 ∈ birkhoffJacIdeal`.
      let q1Loc : Localization.Away (birkhoffT hr hcK_rev) →+* F :=
        IsLocalization.Away.lift (birkhoffT hr hcK_rev) (isUnit_iff_ne_zero.mpr ht1)
      have h1_mem : (1 : Localization.Away (birkhoffT hr hcK_rev)) ∈
          Ideal.map (algebraMap A₁_K (Localization.Away (birkhoffT hr hcK_rev)))
            (birkhoffJacIdeal hr hcK_rev) := by
        rw [← map_birkhoffJacIdeal_glue hr hcK]
        have h1_0 : (1 : Localization.Away (birkhoffT hr hcK)) ∈
            Ideal.map (algebraMap A₀_K (Localization.Away (birkhoffT hr hcK)))
              (birkhoffJacIdeal hr hcK) := by
          rw [← map_one (algebraMap A₀_K (Localization.Away (birkhoffT hr hcK)))]
          exact Ideal.mem_map_of_mem _ hjac0
        rw [← map_one (birkhoffGlueEquiv hr hcK).toRingHom]
        exact Ideal.mem_map_of_mem _ h1_0
      have h1_zero : q1Loc 1 = 0 := by
        refine Submodule.span_induction (p := fun z _ ↦ q1Loc z = 0) ?_ (map_zero _)
          (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun r' a _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) h1_mem
        rintro _ ⟨w, hw, rfl⟩
        rw [IsLocalization.Away.lift_eq]
        exact hq1_jac w hw
      rw [map_one] at h1_zero
      exact one_ne_zero h1_zero
  exact ⟨c, hc, rows, cols, hjac0, hjac1, hdet_ne⟩

end GenericSmoothnessMain

end AlgebraicGeometry
