module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalExt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evaluation Range Lemmas and Regularity for Comb Normal-Bundle Charts

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 1`, and `r ≥ 2` for node opens
and Veronese normal coordinates), this module proves range membership criteria for the component
localization evaluation homomorphism `evLocComp` on smooth principal opens (`b = false` and
`b = true`, on both `U₀` and `U₁`) and node opens (`sNode0`), covering `compO0`/`compO1`, twisted
powers `X⁻¹ ^ d * q`, simple poles `(X - C z)⁻¹`, and Veronese normal coordinates `uFromQ`/`vFromQ`,
together with finite and infinite regularity on `U₁`.

## Main declarations

* `AlgebraicGeometry.evChartComp_compLin_ne_zero`,
  `AlgebraicGeometry.evChartComp_mul_compLin0_ne_zero`: nonvanishing of component linear forms
  under `evChartComp`.
* `AlgebraicGeometry.X_mem_range_evLocComp`, `AlgebraicGeometry.inv_X_mem_range_evLocComp`,
  `AlgebraicGeometry.poly_mem_range_evLocComp`,
  `AlgebraicGeometry.div_compPoly_pow_mem_range_evLocComp`,
  `AlgebraicGeometry.inv_X_pow_mul_div_compPoly_pow_mem_range_evLocComp`: rational function
  elements in `Set.range (evLocComp C α row0 f hf)`.
* `AlgebraicGeometry.compO0_subset_range_evLocComp`,
  `AlgebraicGeometry.compO1_subset_range_evLocComp`,
  `AlgebraicGeometry.inv_X_pow_mul_compO0_subset_range_evLocComp`,
  `AlgebraicGeometry.inv_X_pow_mul_compO1_subset_range_evLocComp`: `compO0`/`compO1` and twisted
  power range inclusions.
* `AlgebraicGeometry.inv_X_sub_C_mem_range_evLocComp0`,
  `AlgebraicGeometry.inv_X_sub_C_mem_range_evLocComp1`,
  `AlgebraicGeometry.inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp0`,
  `AlgebraicGeometry.inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp1`,
  `AlgebraicGeometry.inv_X_sub_other_spinePt_mem_range_ev0S`,
  `AlgebraicGeometry.inv_X_sub_other_toothPt_mem_range_ev1S`: simple-pole range inclusions on
  smooth and node opens.
* `AlgebraicGeometry.smoothOpenElem_eval_spineNode_eq_zero`,
  `AlgebraicGeometry.smoothOpenElem_eval_toothNode_eq_zero`: vanishing of `smoothOpenElem` at
  spine and tooth nodes.
* `AlgebraicGeometry.uFromQ_mem_range_evLocComp`, `AlgebraicGeometry.vFromQ_mem_range_evLocComp`:
  lifting Veronese normal coordinates `uFromQ` and `vFromQ` to `Localization.Away f`.
* `AlgebraicGeometry.exists_rat_eval_of_evLocComp1`, `AlgebraicGeometry.exists_rev_of_evU1Comp`,
  `AlgebraicGeometry.exists_rat_eval_inf_of_evLocComp1`: finite and infinite regularity on `U₁`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry
  (uFromQ vFromQ affineVeronesePt affineVeronesePt_apply eval_minor2x2_affineVeronesePt
    compPt nodePt nodePt_eq_tooth eval_div_pow_eq_eval_compPt)

section EvLocCompRange

variable {k : Type*} [Field k] {r s : ℕ}

/-- The component linear form `compLin C α row0 m` does not vanish under `evChartComp` when
`compPoly C α row0 ≠ 0`. -/
theorem evChartComp_compLin_ne_zero (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0) (m : Fin (r + 1)) :
    evChartComp C α row0 (compLin C α row0 m) ≠ 0 := by
  rw [evChartComp_compLin C α row0 hrow m]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero (pow_ne_zero m.val Polynomial.X_ne_zero))
    (RatFunc.algebraMap_ne_zero hrow)

/-- Multiplying a polynomial nonvanishing under `evChartComp` by `compLin C α row0 0` preserves
nonvanishing when `compPoly C α row0 ≠ 0`. -/
theorem evChartComp_mul_compLin0_ne_zero (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    {f : MvPolynomial (Fin r) k} (hf : evChartComp C α row0 f ≠ 0) :
    evChartComp C α row0 (f * compLin C α row0 0) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero hf (evChartComp_compLin_ne_zero C α row0 hrow 0)

/-- The coordinate `X` lies in the range of `evLocComp C α row0 f hf` whenever `1 ≤ r` and
`compLin C α row0 0 ∣ f`. -/
theorem X_mem_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (hdvd : compLin C α row0 0 ∣ f) :
    algebraMap k[X] (RatFunc k) Polynomial.X ∈ Set.range (evLocComp C α row0 f hf) := by
  let x : Localization.Away f :=
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)
        (compLin C α row0 (⟨0, by omega⟩ : Fin r).succ) *
      locAwayLiftOfDvd hdvd (IsLocalization.Away.invSelf (compLin C α row0 0))
  refine ⟨x, ?_⟩
  dsimp only [x]
  rw [map_mul, evLocComp_algebraMap, evLocComp_locAwayLiftOfDvd]
  have hL0 : evChartComp C α row0 (compLin C α row0 0) =
      1 / algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
    simpa using evChartComp_compLin C α row0 hrow 0
  have hL1 : evChartComp C α row0 (compLin C α row0 (⟨0, by omega⟩ : Fin r).succ) =
      algebraMap k[X] (RatFunc k) Polynomial.X /
        algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
    have h := evChartComp_compLin C α row0 hrow (⟨0, by omega⟩ : Fin r).succ
    rw [Fin.val_succ] at h
    dsimp only at h
    rw [zero_add, pow_one] at h
    exact h
  have hP0 : algebraMap k[X] (RatFunc k) (compPoly C α row0) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hrow
  have hinv : evLocComp C α row0 (compLin C α row0 0)
        (evChartComp_ne_zero_of_dvd C α row0 hdvd hf)
        (IsLocalization.Away.invSelf (compLin C α row0 0)) =
      algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
    have hmul := congrArg
      (evLocComp C α row0 (compLin C α row0 0) (evChartComp_ne_zero_of_dvd C α row0 hdvd hf))
      (IsLocalization.Away.mul_invSelf (compLin C α row0 0))
    rw [map_mul, map_one, evLocComp_algebraMap, hL0] at hmul
    apply mul_left_cancel₀ (div_ne_zero one_ne_zero hP0)
    rw [hmul, one_div_mul_cancel hP0]
  rw [hL1, hinv, div_mul_cancel₀ _ hP0]

/-- The inverse coordinate `X⁻¹` lies in the range of `evLocComp C α row0 f hf` whenever `1 ≤ r`
and `compLin C α row0 (Fin.last r) ∣ f`. -/
theorem inv_X_mem_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (hdvd : compLin C α row0 (Fin.last r) ∣ f) :
    (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ∈ Set.range (evLocComp C α row0 f hf) := by
  let mPrev : Fin (r + 1) := ⟨r - 1, by omega⟩
  let x : Localization.Away f :=
    algebraMap (MvPolynomial (Fin r) k) (Localization.Away f) (compLin C α row0 mPrev) *
      locAwayLiftOfDvd hdvd (IsLocalization.Away.invSelf (compLin C α row0 (Fin.last r)))
  refine ⟨x, ?_⟩
  dsimp only [x]
  rw [map_mul, evLocComp_algebraMap, evLocComp_locAwayLiftOfDvd]
  have hLr : evChartComp C α row0 (compLin C α row0 (Fin.last r)) =
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ r /
        algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
    simpa [Fin.val_last] using evChartComp_compLin C α row0 hrow (Fin.last r)
  have hLm : evChartComp C α row0 (compLin C α row0 mPrev) =
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ (r - 1) /
        algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
    simpa [mPrev] using evChartComp_compLin C α row0 hrow mPrev
  have hP0 : algebraMap k[X] (RatFunc k) (compPoly C α row0) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hrow
  have ht0 : algebraMap k[X] (RatFunc k) Polynomial.X ≠ 0 :=
    RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hLr_ne : evChartComp C α row0 (compLin C α row0 (Fin.last r)) ≠ 0 :=
    evChartComp_compLin_ne_zero C α row0 hrow (Fin.last r)
  have hinv : evLocComp C α row0 (compLin C α row0 (Fin.last r))
        (evChartComp_ne_zero_of_dvd C α row0 hdvd hf)
        (IsLocalization.Away.invSelf (compLin C α row0 (Fin.last r))) =
      algebraMap k[X] (RatFunc k) (compPoly C α row0) /
        (algebraMap k[X] (RatFunc k) Polynomial.X) ^ r := by
    have hmul := congrArg
      (evLocComp C α row0 (compLin C α row0 (Fin.last r))
        (evChartComp_ne_zero_of_dvd C α row0 hdvd hf))
      (IsLocalization.Away.mul_invSelf (compLin C α row0 (Fin.last r)))
    rw [map_mul, map_one, evLocComp_algebraMap] at hmul
    apply mul_left_cancel₀ hLr_ne
    rw [hmul, hLr]
    field_simp [hP0, pow_ne_zero r ht0]
  rw [hLm, hinv]
  have hpow : (algebraMap k[X] (RatFunc k) Polynomial.X) ^ r =
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ (r - 1) *
        algebraMap k[X] (RatFunc k) Polynomial.X := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [hpow]
  field_simp [hP0, ht0, pow_ne_zero (r - 1) ht0]

/-- Every polynomial `P : k[X]` lies in the range of `evLocComp C α row0 f hf` whenever `1 ≤ r`
and `compLin C α row0 0 ∣ f`. -/
theorem poly_mem_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (hdvd : compLin C α row0 0 ∣ f) (P : k[X]) :
    algebraMap k[X] (RatFunc k) P ∈ Set.range (evLocComp C α row0 f hf) := by
  obtain ⟨x, hx⟩ := X_mem_range_evLocComp hr C α row0 hrow f hf hdvd
  refine ⟨Polynomial.aeval x P, ?_⟩
  have hcomp := (Polynomial.aeval_algHom_apply (evLocComp C α row0 f hf) x P).symm
  have h2 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    Polynomial.X P
  rw [Polynomial.aeval_X_left_apply] at h2
  rw [hx] at hcomp
  exact hcomp.trans h2

/-- Any rational function `P / (compPoly C α row0)^N` lies in the range of
`evLocComp C α row0 f hf` whenever `1 ≤ r` and `compLin C α row0 0 ∣ f`. -/
theorem div_compPoly_pow_mem_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s)
    (α : Fin (s + 1)) (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (hdvd : compLin C α row0 0 ∣ f) (P : k[X]) (N : ℕ) :
    algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) (compPoly C α row0) ^ N ∈
      Set.range (evLocComp C α row0 f hf) := by
  obtain ⟨xP, hxP⟩ := poly_mem_range_evLocComp hr C α row0 hrow f hf hdvd P
  refine ⟨xP * (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)
      (compLin C α row0 0)) ^ N, ?_⟩
  rw [map_mul, map_pow, hxP, evLocComp_algebraMap]
  have hL0 : evChartComp C α row0 (compLin C α row0 0) =
      1 / algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
    simpa using evChartComp_compLin C α row0 hrow 0
  rw [hL0, one_div_pow, mul_one_div]

/-- Any twisted rational function `X⁻¹ ^ d * (P / (compPoly C α row0)^N)` with
`P.natDegree ≤ r * N + d` lies in the range of `evLocComp C α row0 f hf` whenever `1 ≤ r` and
`compLin C α row0 (Fin.last r) ∣ f`. -/
theorem inv_X_pow_mul_div_compPoly_pow_mem_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s)
    (α : Fin (s + 1)) (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (hdvd : compLin C α row0 (Fin.last r) ∣ f) (d : ℕ) {P : k[X]} {N : ℕ}
    (hdeg : P.natDegree ≤ r * N + d) :
    (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ^ d *
        (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) (compPoly C α row0) ^ N) ∈
      Set.range (evLocComp C α row0 f hf) := by
  obtain ⟨y, hy⟩ := inv_X_mem_range_evLocComp hr C α row0 hrow f hf hdvd
  let K : ℕ := r * N + d
  let revP : k[X] := ∑ a ∈ Finset.range (K + 1), Polynomial.C (P.coeff a) * Polynomial.X ^ (K - a)
  refine ⟨Polynomial.aeval y revP *
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)
        (compLin C α row0 (Fin.last r))) ^ N, ?_⟩
  rw [map_mul, map_pow, evLocComp_algebraMap]
  have hrev : evLocComp C α row0 f hf (Polynomial.aeval y revP) =
      Polynomial.aeval ((algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹) revP := by
    rw [← hy]; exact (Polynomial.aeval_algHom_apply (evLocComp C α row0 f hf) y revP).symm
  rw [hrev]
  have hLr : evChartComp C α row0 (compLin C α row0 (Fin.last r)) =
      (algebraMap k[X] (RatFunc k) Polynomial.X) ^ r /
        algebraMap k[X] (RatFunc k) (compPoly C α row0) := by
    simpa [Fin.val_last] using evChartComp_compLin C α row0 hrow (Fin.last r)
  rw [hLr]
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hrev_eq : Polynomial.aeval t⁻¹ revP = t⁻¹ ^ K * algebraMap k[X] (RatFunc k) P := by
    dsimp only [revP]
    rw [map_sum]
    conv_rhs =>
      rw [Polynomial.as_sum_range_C_mul_X_pow' (p := P) (n := K + 1) (Nat.lt_succ_of_le hdeg),
        map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow]
    change algebraMap k (RatFunc k) (P.coeff a) * t⁻¹ ^ (K - a) =
      t⁻¹ ^ K * (algebraMap k (RatFunc k) (P.coeff a) * t ^ a)
    rw [show t⁻¹ ^ K = t⁻¹ ^ (K - a) * t⁻¹ ^ a by rw [← pow_add, Nat.sub_add_cancel haK]]
    have hinv : t⁻¹ ^ a * t ^ a = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
    calc algebraMap k (RatFunc k) (P.coeff a) * t⁻¹ ^ (K - a)
        = algebraMap k (RatFunc k) (P.coeff a) * t⁻¹ ^ (K - a) * (t⁻¹ ^ a * t ^ a) := by
          rw [hinv, mul_one]
      _ = t⁻¹ ^ (K - a) * t⁻¹ ^ a * (algebraMap k (RatFunc k) (P.coeff a) * t ^ a) := by ring
  rw [hrev_eq]
  change t⁻¹ ^ (r * N + d) * algebraMap k[X] (RatFunc k) P *
      (t ^ r / algebraMap k[X] (RatFunc k) (compPoly C α row0)) ^ N =
    t⁻¹ ^ d * (algebraMap k[X] (RatFunc k) P /
      algebraMap k[X] (RatFunc k) (compPoly C α row0) ^ N)
  rw [pow_add, div_pow, ← pow_mul]
  have hcancel : t⁻¹ ^ (r * N) * t ^ (r * N) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
  calc t⁻¹ ^ (r * N) * t⁻¹ ^ d * algebraMap k[X] (RatFunc k) P *
        (t ^ (r * N) / algebraMap k[X] (RatFunc k) (compPoly C α row0) ^ N)
      = (t⁻¹ ^ (r * N) * t ^ (r * N)) *
          (t⁻¹ ^ d * (algebraMap k[X] (RatFunc k) P /
            algebraMap k[X] (RatFunc k) (compPoly C α row0) ^ N)) := by ring
    _ = t⁻¹ ^ d * (algebraMap k[X] (RatFunc k) P /
          algebraMap k[X] (RatFunc k) (compPoly C α row0) ^ N) := by rw [hcancel, one_mul]

/-- Every section in `compO0 C α d` lies in the range of `evLocComp C α 0 f hf` whenever `1 ≤ r`
and `compLin C α 0 0 ∣ f`. -/
theorem compO0_subset_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α 0 f ≠ 0)
    (hdvd : compLin C α 0 0 ∣ f) {d : ℕ} {q : RatFunc k} (hq : q ∈ compO0 C α d) :
    q ∈ Set.range (evLocComp C α 0 f hf) := by
  rcases hq with ⟨P, N, _, rfl⟩
  rw [compF_def]
  exact div_compPoly_pow_mem_range_evLocComp hr C α 0 (compF_ne_zero C α) f hf hdvd P N

/-- Every section in `compO1 C α d` lies in the range of `evLocComp C α (Fin.last r) f hf`
whenever `1 ≤ r` and `compLin C α (Fin.last r) 0 ∣ f`. -/
theorem compO1_subset_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α (Fin.last r) f ≠ 0)
    (hdvd : compLin C α (Fin.last r) 0 ∣ f) {d : ℕ} {q : RatFunc k} (hq : q ∈ compO1 C α d) :
    q ∈ Set.range (evLocComp C α (Fin.last r) f hf) := by
  rcases hq with ⟨P, N, _, rfl⟩
  rw [compG_def]
  exact div_compPoly_pow_mem_range_evLocComp hr C α (Fin.last r) (compG_ne_zero C α) f hf hdvd P N

/-- For `q ∈ compO0 C α d`, the twisted rational function `X⁻¹ ^ d * q` lies in the range of
`evLocComp C α 0 f hf` whenever `1 ≤ r` and `compLin C α 0 (Fin.last r) ∣ f`. -/
theorem inv_X_pow_mul_compO0_subset_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s)
    (α : Fin (s + 1)) (f : MvPolynomial (Fin r) k) (hf : evChartComp C α 0 f ≠ 0)
    (hdvd : compLin C α 0 (Fin.last r) ∣ f) {d : ℕ} {q : RatFunc k} (hq : q ∈ compO0 C α d) :
    (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ^ d * q ∈
      Set.range (evLocComp C α 0 f hf) := by
  rcases hq with ⟨P, N, hdeg, rfl⟩
  rw [compF_def]
  exact inv_X_pow_mul_div_compPoly_pow_mem_range_evLocComp hr C α 0 (compF_ne_zero C α)
    f hf hdvd d (natDegree_compF C α ▸ hdeg)

/-- For `q ∈ compO1 C α d`, the twisted rational function `X⁻¹ ^ d * q` lies in the range of
`evLocComp C α (Fin.last r) f hf` whenever `1 ≤ r` and
`compLin C α (Fin.last r) (Fin.last r) ∣ f`. -/
theorem inv_X_pow_mul_compO1_subset_range_evLocComp (hr : 1 ≤ r) (C : RationalComb k r s)
    (α : Fin (s + 1)) (f : MvPolynomial (Fin r) k) (hf : evChartComp C α (Fin.last r) f ≠ 0)
    (hdvd : compLin C α (Fin.last r) (Fin.last r) ∣ f) {d : ℕ} {q : RatFunc k}
    (hq : q ∈ compO1 C α d) :
    (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ^ d * q ∈
      Set.range (evLocComp C α (Fin.last r) f hf) := by
  rcases hq with ⟨P, N, hdeg, rfl⟩
  rw [compG_def]
  exact inv_X_pow_mul_div_compPoly_pow_mem_range_evLocComp hr C α (Fin.last r) (compG_ne_zero C α)
    f hf hdvd d (natDegree_compG C α ▸ hdeg)

private theorem exists_factor_X_sub_C_of_evChart0 (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α 0 f ≠ 0)
    (z : k) (hF0 : (compF C α).eval z ≠ 0)
    (hfz : MvPolynomial.eval (compPt C α 0 1 z) f = 0) :
    ∃ (Q : k[X]) (N : ℕ), Q.natDegree ≤ r * N ∧
      (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z))⁻¹ =
        (algebraMap k[X] (RatFunc k) Q / algebraMap k[X] (RatFunc k) (compF C α) ^ N) *
          evLocComp C α 0 f hf (IsLocalization.Away.invSelf f) := by
  have hf_mem : evU0Comp C α f ∈ compChart0 C α := (evU0_mem_combChart0 C f).1 α
  obtain ⟨N, P, hPdeg, hP⟩ := (mem_compChart0_iff C α _).mp hf_mem
  have hPz : P.eval z = 0 := by
    change evChartComp C α 0 f = _ at hP
    rw [compF_def] at hF0 hP
    have hev : P.eval z / (compPoly C α 0).eval z ^ N = 0 :=
      (eval_div_pow_eq_eval_compPt C α 0 z hF0 f N P hP).trans hfz
    exact (div_eq_zero_iff.mp hev).resolve_right (pow_ne_zero N hF0)
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hPz
  have hQdeg : Q.natDegree ≤ r * N := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have h := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ0,
        Polynomial.natDegree_X_sub_C] at h
      have hcomm : N * r = r * N := mul_comm N r
      omega
  refine ⟨Q, N, hQdeg, ?_⟩
  have hmul := congrArg (evLocComp C α 0 f hf) (IsLocalization.Away.mul_invSelf f)
  rw [map_mul, map_one, evLocComp_algebraMap] at hmul
  have hF_rat : algebraMap k[X] (RatFunc k) (compF C α) ^ N ≠ 0 :=
    pow_ne_zero N (RatFunc.algebraMap_ne_zero (compF_ne_zero C α))
  have hlin_ne : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero z)
  have hP' : evChartComp C α 0 f =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z) *
        (algebraMap k[X] (RatFunc k) Q / algebraMap k[X] (RatFunc k) (compF C α) ^ N) := by
    change evU0Comp C α f = _
    rw [hP, hQ, map_mul, mul_div_assoc]
  apply mul_left_cancel₀ hlin_ne
  rw [mul_inv_cancel₀ hlin_ne, ← mul_assoc, ← hP', hmul]

private theorem exists_factor_X_sub_C_of_evChart1 (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α (Fin.last r) f ≠ 0)
    (z : k) (hG0 : (compG C α).eval z ≠ 0)
    (hfz : MvPolynomial.eval (compPt C α (Fin.last r) 1 z) f = 0) :
    ∃ (Q : k[X]) (N : ℕ), Q.natDegree ≤ r * N ∧
      (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z))⁻¹ =
        (algebraMap k[X] (RatFunc k) Q / algebraMap k[X] (RatFunc k) (compG C α) ^ N) *
          evLocComp C α (Fin.last r) f hf (IsLocalization.Away.invSelf f) := by
  have hf_mem : evU1Comp C α f ∈ compChart1 C α := (evU1_mem_combChart1 C f).1 α
  obtain ⟨N, P, hPdeg, hP⟩ := (mem_compChart1_iff C α _).mp hf_mem
  have hPz : P.eval z = 0 := by
    change evChartComp C α (Fin.last r) f = _ at hP
    rw [compG_def] at hG0 hP
    have hev : P.eval z / (compPoly C α (Fin.last r)).eval z ^ N = 0 :=
      (eval_div_pow_eq_eval_compPt C α (Fin.last r) z hG0 f N P hP).trans hfz
    exact (div_eq_zero_iff.mp hev).resolve_right (pow_ne_zero N hG0)
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hPz
  have hQdeg : Q.natDegree ≤ r * N := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have h := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ0,
        Polynomial.natDegree_X_sub_C] at h
      have hcomm : N * r = r * N := mul_comm N r
      omega
  refine ⟨Q, N, hQdeg, ?_⟩
  have hmul := congrArg (evLocComp C α (Fin.last r) f hf) (IsLocalization.Away.mul_invSelf f)
  rw [map_mul, map_one, evLocComp_algebraMap] at hmul
  have hlin_ne : algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero z)
  have hP' : evChartComp C α (Fin.last r) f =
      algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z) *
        (algebraMap k[X] (RatFunc k) Q / algebraMap k[X] (RatFunc k) (compG C α) ^ N) := by
    change evU1Comp C α f = _
    rw [hP, hQ, map_mul, mul_div_assoc]
  apply mul_left_cancel₀ hlin_ne
  rw [mul_inv_cancel₀ hlin_ne, ← mul_assoc, ← hP', hmul]

/-- The simple pole `(X - C z)⁻¹` lies in the range of `evLocComp C α 0 f hf` whenever `1 ≤ r`,
`compLin C α 0 0 ∣ f`, `(compF C α).eval z ≠ 0`, and `f` vanishes at `compPt C α 0 1 z`. -/
theorem inv_X_sub_C_mem_range_evLocComp0 (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α 0 f ≠ 0)
    (hdvd : compLin C α 0 0 ∣ f) (z : k) (hF0 : (compF C α).eval z ≠ 0)
    (hfz : MvPolynomial.eval (compPt C α 0 1 z) f = 0) :
    (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z))⁻¹ ∈
      Set.range (evLocComp C α 0 f hf) := by
  obtain ⟨Q, N, _, heq⟩ := exists_factor_X_sub_C_of_evChart0 C α f hf z hF0 hfz
  obtain ⟨xQ, hxQ⟩ := compO0_subset_range_evLocComp hr C α f hf hdvd (d := 0)
    ⟨Q, N, by rw [natDegree_compF]; omega, rfl⟩
  refine ⟨xQ * IsLocalization.Away.invSelf f, ?_⟩
  rw [map_mul, hxQ, ← heq]

/-- The simple pole `(X - C z)⁻¹` lies in the range of `evLocComp C α (Fin.last r) f hf` whenever
`1 ≤ r`, `compLin C α (Fin.last r) 0 ∣ f`, `(compG C α).eval z ≠ 0`, and `f` vanishes at
`compPt C α (Fin.last r) 1 z`. -/
theorem inv_X_sub_C_mem_range_evLocComp1 (hr : 1 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α (Fin.last r) f ≠ 0)
    (hdvd : compLin C α (Fin.last r) 0 ∣ f) (z : k) (hG0 : (compG C α).eval z ≠ 0)
    (hfz : MvPolynomial.eval (compPt C α (Fin.last r) 1 z) f = 0) :
    (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z))⁻¹ ∈
      Set.range (evLocComp C α (Fin.last r) f hf) := by
  obtain ⟨Q, N, _, heq⟩ := exists_factor_X_sub_C_of_evChart1 C α f hf z hG0 hfz
  obtain ⟨xQ, hxQ⟩ := compO1_subset_range_evLocComp hr C α f hf hdvd (d := 0)
    ⟨Q, N, by rw [natDegree_compG]; omega, rfl⟩
  refine ⟨xQ * IsLocalization.Away.invSelf f, ?_⟩
  rw [map_mul, hxQ, ← heq]

/-- The twisted simple pole `X⁻¹ ^ d * (X - C z)⁻¹` lies in the range of `evLocComp C α 0 f hf`
whenever `1 ≤ r`, `compLin C α 0 (Fin.last r) ∣ f`, `(compF C α).eval z ≠ 0`, and `f` vanishes at
`compPt C α 0 1 z`. -/
theorem inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp0 (hr : 1 ≤ r) (C : RationalComb k r s)
    (α : Fin (s + 1)) (f : MvPolynomial (Fin r) k) (hf : evChartComp C α 0 f ≠ 0)
    (hdvd : compLin C α 0 (Fin.last r) ∣ f) (d : ℕ) (z : k) (hF0 : (compF C α).eval z ≠ 0)
    (hfz : MvPolynomial.eval (compPt C α 0 1 z) f = 0) :
    (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ^ d *
        (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z))⁻¹ ∈
      Set.range (evLocComp C α 0 f hf) := by
  obtain ⟨Q, N, hQdeg, heq⟩ := exists_factor_X_sub_C_of_evChart0 C α f hf z hF0 hfz
  obtain ⟨xQ, hxQ⟩ := inv_X_pow_mul_compO0_subset_range_evLocComp hr C α f hf hdvd (d := d)
    ⟨Q, N, by rw [natDegree_compF]; omega, rfl⟩
  refine ⟨xQ * IsLocalization.Away.invSelf f, ?_⟩
  rw [map_mul, hxQ, heq, mul_assoc]

/-- The twisted simple pole `X⁻¹ ^ d * (X - C z)⁻¹` lies in the range of
`evLocComp C α (Fin.last r) f hf` whenever `1 ≤ r`, `compLin C α (Fin.last r) (Fin.last r) ∣ f`,
`(compG C α).eval z ≠ 0`, and `f` vanishes at `compPt C α (Fin.last r) 1 z`. -/
theorem inv_X_pow_mul_inv_X_sub_C_mem_range_evLocComp1 (hr : 1 ≤ r) (C : RationalComb k r s)
    (α : Fin (s + 1)) (f : MvPolynomial (Fin r) k) (hf : evChartComp C α (Fin.last r) f ≠ 0)
    (hdvd : compLin C α (Fin.last r) (Fin.last r) ∣ f) (d : ℕ) (z : k)
    (hG0 : (compG C α).eval z ≠ 0) (hfz : MvPolynomial.eval (compPt C α (Fin.last r) 1 z) f = 0) :
    (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ^ d *
        (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C z))⁻¹ ∈
      Set.range (evLocComp C α (Fin.last r) f hf) := by
  obtain ⟨Q, N, hQdeg, heq⟩ := exists_factor_X_sub_C_of_evChart1 C α f hf z hG0 hfz
  obtain ⟨xQ, hxQ⟩ := inv_X_pow_mul_compO1_subset_range_evLocComp hr C α f hf hdvd (d := d)
    ⟨Q, N, by rw [natDegree_compG]; omega, rfl⟩
  refine ⟨xQ * IsLocalization.Away.invSelf f, ?_⟩
  rw [map_mul, hxQ, heq, mul_assoc]

/-- On the node open `D(sNode0 hr C i m)`, the simple pole `(X - C (C.spinePt i' m'))⁻¹` at any
other spine node `(i', m') ≠ (i, m)` lies in the range of `ev0S hr C i m`. -/
theorem inv_X_sub_other_spinePt_mem_range_ev0S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (i' : Fin s) (m' : Fin (r + 2)) (hne : (i', m') ≠ (i, m)) :
    (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.spinePt i' m')))⁻¹ ∈
      Set.range (ev0S hr C i m) := by
  rw [ev0S_def]
  exact inv_X_sub_C_mem_range_evLocComp0 (by omega) C 0 (sNode0 hr C i m)
    (sNode0_ev0_ne_zero hr C i m) (compLin0_dvd_sNode0 hr C i m) (C.spinePt i' m')
    (compF_eval_spine_ne_zero C i' m') (sNode0_eval_other_eq_zero hr C i m i' m' hne)

/-- On the node open `D(sNode0 hr C i m)`, the simple pole `(X - C (C.toothPt i m'))⁻¹` at any
other node `m' ≠ m` on tooth `i` lies in the range of `ev1S hr C i m`. -/
theorem inv_X_sub_other_toothPt_mem_range_ev1S (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (m' : Fin (r + 2)) (hne : m' ≠ m) :
    (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C (C.toothPt i m')))⁻¹ ∈
      Set.range (ev1S hr C i m) := by
  rw [ev1S_def]
  have hpair : (i, m') ≠ (i, m) := fun h ↦ hne (Prod.mk.inj h).2
  have hev0 : MvPolynomial.eval (compPt C i.succ 0 1 (C.toothPt i m')) (sNode0 hr C i m) = 0 := by
    rw [← nodePt_eq_tooth C 0 i m']
    exact sNode0_eval_other_eq_zero hr C i m i m' hpair
  exact inv_X_sub_C_mem_range_evLocComp0 (by omega) C i.succ (sNode0 hr C i m)
    (sNode0_ev1_ne_zero hr C i m) (compLinTooth_dvd_sNode0 hr C i m) (C.toothPt i m')
    (compF_eval_tooth_ne_zero C i m') hev0

/-- A smooth principal open polynomial `smoothOpenElem C row0 (0, b, g)` on the spine vanishes at
every spine node `(i, m)` whose tooth representative has nonzero `row0` coordinate. -/
theorem smoothOpenElem_eval_spineNode_eq_zero (C : RationalComb k r s) (row0 : Fin (r + 1))
    (b : Bool) (g : Fin (s + 1) → Fin r × Fin r) (i : Fin s) (m : Fin (r + 2))
    (hw1 : (C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m)) row0 ≠ 0) :
    MvPolynomial.eval (compPt C 0 row0 1 (C.spinePt i m))
      (smoothOpenElem C row0 (0, b, g)) = 0 := by
  have hpt : compPt C 0 row0 1 (C.spinePt i m) = compPt C i.succ row0 1 (C.toothPt i m) := by
    obtain ⟨hγ, hw⟩ := nodeRatio_spec C i m
    ext j
    change affineVeronesePt (C.comp 0) row0 1 (C.spinePt i m) j =
      affineVeronesePt (C.comp i.succ) row0 1 (C.toothPt i m) j
    simp only [affineVeronesePt_apply, hw, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hγ]
  rw [hpt]
  have hdvd : minor2x2 (C.comp i.succ) row0 (g i.succ).1 (g i.succ).2 ∣
      smoothOpenElem C row0 (0, b, g) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)) _
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, map_mul]
  have hm0 : MvPolynomial.eval (compPt C i.succ row0 1 (C.toothPt i m))
      (minor2x2 (C.comp i.succ) row0 (g i.succ).1 (g i.succ).2) = 0 :=
    eval_minor2x2_affineVeronesePt (C.comp_det_ne_zero i.succ) row0 1 (C.toothPt i m) hw1 _ _
  rw [hm0, zero_mul]

/-- A smooth principal open polynomial `smoothOpenElem C row0 (i.succ, b, g)` on tooth `i` vanishes
at every tooth node `(i, m)` whose spine representative has nonzero `row0` coordinate. -/
theorem smoothOpenElem_eval_toothNode_eq_zero (C : RationalComb k r s) (row0 : Fin (r + 1))
    (b : Bool) (g : Fin (s + 1) → Fin r × Fin r) (i : Fin s) (m : Fin (r + 2))
    (hw0 : (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) row0 ≠ 0) :
    MvPolynomial.eval (compPt C i.succ row0 1 (C.toothPt i m))
      (smoothOpenElem C row0 (i.succ, b, g)) = 0 := by
  have hpt : compPt C i.succ row0 1 (C.toothPt i m) = compPt C 0 row0 1 (C.spinePt i m) := by
    obtain ⟨hγ, hw⟩ := nodeRatio_spec C i m
    ext j
    change affineVeronesePt (C.comp i.succ) row0 1 (C.toothPt i m) j =
      affineVeronesePt (C.comp 0) row0 1 (C.spinePt i m) j
    simp only [affineVeronesePt_apply, hw, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hγ]
  rw [hpt]
  have hdvd : minor2x2 (C.comp 0) row0 (g 0).1 (g 0).2 ∣
      smoothOpenElem C row0 (i.succ, b, g) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩)) _
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, map_mul]
  have hm0 : MvPolynomial.eval (compPt C 0 row0 1 (C.spinePt i m))
      (minor2x2 (C.comp 0) row0 (g 0).1 (g 0).2) = 0 :=
    eval_minor2x2_affineVeronesePt (C.comp_det_ne_zero 0) row0 1 (C.spinePt i m) hw0 _ _
  rw [hm0, zero_mul]

/-- Each Veronese normal coordinate `uFromQ X q b` lies in the range of
`evLocComp C α row0 f hf` whenever `2 ≤ r`, `compLin C α row0 0 ∣ f`, and every entry `q j` lies
in that range. -/
theorem uFromQ_mem_range_evLocComp (hr : 2 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (hdvd : compLin C α row0 0 ∣ f) (q : Fin (r - 1) → RatFunc k)
    (hq : ∀ j : Fin (r - 1), q j ∈ Set.range (evLocComp C α row0 f hf)) (b : Fin (r - 1)) :
    uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) q b ∈
      Set.range (evLocComp C α row0 f hf) := by
  obtain ⟨xt, hxt⟩ := X_mem_range_evLocComp (by omega) C α row0 hrow f hf hdvd
  choose xq hxq using hq
  refine ⟨∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : Localization.Away f) * xt ^ (b.val - a.1) *
        xq ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩, ?_⟩
  rw [map_sum]
  change ∑ a ∈ (Finset.range (b.val + 1)).attach, _ =
    ∑ a ∈ (Finset.range (b.val + 1)).attach,
      ((b.val - a.1 + 1 : ℕ) : RatFunc k) *
        (algebraMap k[X] (RatFunc k) Polynomial.X) ^ (b.val - a.1) *
        q ⟨r - 2 - a.1, by have := Finset.mem_range.mp a.2; omega⟩
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_mul, map_natCast, map_pow, hxt, hxq]

/-- Each infinity-chart Veronese normal coordinate `vFromQ X q j` lies in the range of
`evLocComp C α row0 f hf` whenever `2 ≤ r`, `compLin C α row0 (Fin.last r) ∣ f`, and every twisted
entry `X⁻¹ ^ (r + 2) * q j` lies in that range. -/
theorem vFromQ_mem_range_evLocComp (hr : 2 ≤ r) (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (hrow : compPoly C α row0 ≠ 0)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (hdvd : compLin C α row0 (Fin.last r) ∣ f) (q : Fin (r - 1) → RatFunc k)
    (hq : ∀ j : Fin (r - 1),
      (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ^ (r + 2) * q j ∈
        Set.range (evLocComp C α row0 f hf))
    (j : Fin (r - 1)) :
    vFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) q j ∈
      Set.range (evLocComp C α row0 f hf) := by
  obtain ⟨xti, hxti⟩ := inv_X_mem_range_evLocComp (by omega) C α row0 hrow f hf hdvd
  choose xq hxq using hq
  refine ⟨∑ a ∈ (Finset.range (j.val + 1)).attach,
      ((j.val - a.1 + 1 : ℕ) : Localization.Away f) * xti ^ (j.val - a.1) *
        xq ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩, ?_⟩
  rw [map_sum]
  change ∑ a ∈ (Finset.range (j.val + 1)).attach, _ =
    ∑ a ∈ (Finset.range (j.val + 1)).attach,
      ((j.val - a.1 + 1 : ℕ) : RatFunc k) *
        (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ ^ (j.val - a.1 + r + 2) *
        q ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_mul, map_natCast, map_pow, hxti, hxq, pow_add, pow_add]
  ring

/-- Any `x : Localization.Away f` on `U₁` evaluates under `evLocComp` to a ratio `P / Q` regular
at any finite point `t` with `(compG C α).eval t ≠ 0` and `f(p) ≠ 0`. -/
theorem exists_rat_eval_of_evLocComp1 (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α (Fin.last r) f ≠ 0)
    (t : k) (hG0 : (compG C α).eval t ≠ 0)
    (hf_pt : MvPolynomial.eval (compPt C α (Fin.last r) 1 t) f ≠ 0)
    (x : Localization.Away f) :
    ∃ P Q : k[X], Q.eval t ≠ 0 ∧
      evLocComp C α (Fin.last r) f hf x =
        algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q := by
  have hG_rat : algebraMap k[X] (RatFunc k) (compG C α) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (compG_ne_zero C α)
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj f x
  have hp_mem : evU1Comp C α p ∈ compChart1 C α := (evU1_mem_combChart1 C p).1 α
  have hf_mem : evU1Comp C α f ∈ compChart1 C α := (evU1_mem_combChart1 C f).1 α
  obtain ⟨N₁, P₁, _, hP₁⟩ := (mem_compChart1_iff C α _).mp hp_mem
  obtain ⟨N₂, P₂, _, hP₂⟩ := (mem_compChart1_iff C α _).mp hf_mem
  have hev_f : P₂.eval t / (compG C α).eval t ^ N₂ =
      MvPolynomial.eval (compPt C α (Fin.last r) 1 t) f := by
    change evChartComp C α (Fin.last r) f = _ at hP₂
    rw [compG_def] at hG0 hP₂ ⊢
    exact eval_div_pow_eq_eval_compPt C α (Fin.last r) t hG0 f N₂ P₂ hP₂
  have hP2_ne : P₂.eval t ≠ 0 := by
    intro hz; rw [hz, zero_div] at hev_f; exact hf_pt hev_f.symm
  refine ⟨P₁ * (compG C α) ^ (n * N₂), P₂ ^ n * (compG C α) ^ N₁, ?_, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero n hP2_ne) (pow_ne_zero N₁ hG0)
  · have hx_mul := congrArg (evLocComp C α (Fin.last r) f hf) hp
    simp only [map_mul, map_pow, evLocComp_algebraMap] at hx_mul
    change evLocComp C α (Fin.last r) f hf x * (evU1Comp C α f) ^ n = evU1Comp C α p at hx_mul
    rw [hP₁, hP₂] at hx_mul
    have hf_pow_ne : (algebraMap k[X] (RatFunc k) P₂ /
        algebraMap k[X] (RatFunc k) (compG C α) ^ N₂) ^ n ≠ 0 := by
      rw [← hP₂]; exact pow_ne_zero n hf
    apply mul_right_cancel₀ hf_pow_ne
    rw [hx_mul]
    simp only [map_mul, map_pow, div_pow, ← pow_mul]
    have hP2_rat : algebraMap k[X] (RatFunc k) P₂ ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h ↦ hP2_ne (by simp [h]))
    field_simp [hG_rat, hP2_rat]
    ring

/-- Polynomial evaluation on `U₁` expressed in the uniformizer `X⁻¹` at `∞ = (0, 1)`. -/
theorem exists_rev_of_evU1Comp (C : RationalComb k r s) (α : Fin (s + 1))
    (p : MvPolynomial (Fin r) k) :
    let ti : RatFunc k := (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹
    ∃ Q R : k[X], R.eval 0 ≠ 0 ∧
      evChartComp C α (Fin.last r) p = Polynomial.aeval ti Q / Polynomial.aeval ti R ∧
      Q.eval 0 / R.eval 0 = MvPolynomial.eval (compPt C α (Fin.last r) 0 1) p := by
  let t : RatFunc k := algebraMap k[X] (RatFunc k) Polynomial.X
  let ti : RatFunc k := t⁻¹
  have ht0 : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hti0 : ti ≠ 0 := inv_ne_zero ht0
  have hne_aeval : ∀ R : k[X], R.eval 0 ≠ 0 → Polynomial.aeval ti R ≠ 0 := fun R hR0 ↦ by
    intro h0
    let K := R.natDegree
    let revR : k[X] :=
      ∑ a ∈ Finset.range (K + 1), Polynomial.C (R.coeff a) * Polynomial.X ^ (K - a)
    have hrev : t ^ K * Polynomial.aeval ti R = algebraMap k[X] (RatFunc k) revR := by
      dsimp only [revR]
      rw [Polynomial.aeval_eq_sum_range' (n := K + 1) (Nat.lt_succ_of_le le_rfl),
        Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [map_mul, map_pow, Algebra.smul_def, inv_pow]
      change t ^ K * (algebraMap k (RatFunc k) (R.coeff a) * (t ^ a)⁻¹) =
        algebraMap k (RatFunc k) (R.coeff a) * t ^ (K - a)
      rw [show t ^ K = t ^ (K - a) * t ^ a by rw [← pow_add, Nat.sub_add_cancel haK]]
      field_simp [pow_ne_zero a ht0]
    rw [h0, mul_zero] at hrev
    have hrev0 : revR = 0 :=
      IsFractionRing.injective k[X] (RatFunc k) (hrev.symm.trans (map_zero _).symm)
    have hcoeff : revR.coeff K = R.eval 0 := by
      dsimp only [revR]
      simp_rw [← Polynomial.lcoeff_apply]
      rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single 0]
      · simp [Polynomial.coeff_zero_eq_eval_zero]
      · intro a ha ha0
        have haK : a ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : K ≠ K - a := by omega
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) hnot
    exact hR0 (hcoeff.symm.trans (by rw [hrev0, Polynomial.coeff_zero]))
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C c, 1, by simp, ?_, by simp⟩
    rw [Polynomial.aeval_C, map_one, div_one, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨Q₁, R₁, hR1, heq1, hval1⟩ := ih₁
    obtain ⟨Q₂, R₂, hR2, heq2, hval2⟩ := ih₂
    refine ⟨Q₁ * R₂ + Q₂ * R₁, R₁ * R₂, by simp [hR1, hR2], ?_, ?_⟩
    · rw [map_add, heq1, heq2, map_add, map_mul, map_mul, map_mul]
      change Polynomial.aeval ti Q₁ / Polynomial.aeval ti R₁ +
          Polynomial.aeval ti Q₂ / Polynomial.aeval ti R₂ =
        (Polynomial.aeval ti Q₁ * Polynomial.aeval ti R₂ +
          Polynomial.aeval ti Q₂ * Polynomial.aeval ti R₁) /
          (Polynomial.aeval ti R₁ * Polynomial.aeval ti R₂)
      field_simp [hne_aeval R₁ hR1, hne_aeval R₂ hR2]
    · simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← hval1, ← hval2]
      field_simp [hR1, hR2]
  | mul_X p j ih =>
    obtain ⟨Q₁, R₁, hR1, heq1, hval1⟩ := ih
    let Pj := compPoly C α ((Fin.last r).succAbove j)
    let revPoly : k[X] → k[X] := fun q ↦
      ∑ a ∈ Finset.range (r + 1), Polynomial.C (q.coeff a) * Polynomial.X ^ (r - a)
    have hrev_eval0 : ∀ q : k[X], (revPoly q).eval 0 = q.coeff r := fun q ↦ by
      dsimp only [revPoly]
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single r]
      · simp [Polynomial.coe_evalRingHom]
      · intro a ha har
        have har' : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hne : r - a ≠ 0 := by omega
        simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
    have hrev_aeval : ∀ q : k[X], q.natDegree ≤ r →
        t ^ r * Polynomial.aeval ti (revPoly q) = algebraMap k[X] (RatFunc k) q := fun q hq ↦ by
      dsimp only [revPoly]
      rw [map_sum, Finset.mul_sum]
      conv_rhs =>
        rw [Polynomial.as_sum_range_C_mul_X_pow' (p := q) (n := r + 1) (Nat.lt_succ_of_le hq),
          map_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow]
      change t ^ r * (algebraMap k (RatFunc k) (q.coeff a) * t⁻¹ ^ (r - a)) =
        algebraMap k (RatFunc k) (q.coeff a) * t ^ a
      rw [show t ^ r = t ^ a * t ^ (r - a) by rw [← pow_add, Nat.add_sub_cancel' har]]
      have hinv : t ^ (r - a) * t⁻¹ ^ (r - a) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
      calc t ^ a * t ^ (r - a) * (algebraMap k (RatFunc k) (q.coeff a) * t⁻¹ ^ (r - a))
          = algebraMap k (RatFunc k) (q.coeff a) * t ^ a *
              (t ^ (r - a) * t⁻¹ ^ (r - a)) := by ring
        _ = algebraMap k (RatFunc k) (q.coeff a) * t ^ a := by rw [hinv, mul_one]
    have hR2 : (revPoly (compG C α)).eval 0 ≠ 0 := by
      rw [hrev_eval0]; exact compG_coeff_r_ne_zero C α
    refine ⟨Q₁ * revPoly Pj, R₁ * revPoly (compG C α), by simp [hR1, hR2], ?_, ?_⟩
    · have hX : evChartComp C α (Fin.last r) (MvPolynomial.X j) =
          Polynomial.aeval ti (revPoly Pj) / Polynomial.aeval ti (revPoly (compG C α)) := by
        have hX0 : evChartComp C α (Fin.last r) (MvPolynomial.X j) =
            algebraMap k[X] (RatFunc k) Pj / algebraMap k[X] (RatFunc k) (compG C α) := by
          rw [← homCoord_succAbove (k := k) r (Fin.last r) j,
            evChartComp_homCoord C α (Fin.last r) (compG_ne_zero C α), compG_def]
        rw [hX0, ← hrev_aeval Pj (natDegree_compPoly_le C α _),
          ← hrev_aeval (compG C α) (natDegree_compG C α).le]
        exact mul_div_mul_left _ _ (pow_ne_zero r ht0)
      rw [map_mul, heq1, hX, map_mul, map_mul, div_mul_div_comm]
    · rw [Polynomial.eval_mul, Polynomial.eval_mul, ← div_mul_div_comm, hval1, map_mul,
        MvPolynomial.eval_X, hrev_eval0, hrev_eval0, compPoly_coeff_r, compG_def,
        compPoly_coeff_r]
      rfl

/-- Any `x : Localization.Away f` on `U₁` evaluates under `evLocComp` to a ratio `Q(X⁻¹) / R(X⁻¹)`
with `R(0) ≠ 0` whenever `f` does not vanish at `∞ = (0, 1)`. -/
theorem exists_rat_eval_inf_of_evLocComp1 (C : RationalComb k r s) (α : Fin (s + 1))
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α (Fin.last r) f ≠ 0)
    (hf_inf : MvPolynomial.eval (compPt C α (Fin.last r) 0 1) f ≠ 0)
    (x : Localization.Away f) :
    let ti : RatFunc k := (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹
    ∃ Q R : k[X], R.eval 0 ≠ 0 ∧
      evLocComp C α (Fin.last r) f hf x = Polynomial.aeval ti Q / Polynomial.aeval ti R := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj f x
  obtain ⟨Qp, Rp, hRp, hep, _⟩ := exists_rev_of_evU1Comp C α p
  obtain ⟨Qf, Rf, hRf, hef, hvalf⟩ := exists_rev_of_evU1Comp C α f
  have hQf0 : Qf.eval 0 ≠ 0 := by
    intro h0; rw [h0, zero_div] at hvalf; exact hf_inf hvalf.symm
  refine ⟨Qp * Rf ^ n, Rp * Qf ^ n, by simp [hRp, hQf0], ?_⟩
  have hx_mul := congrArg (evLocComp C α (Fin.last r) f hf) hp
  simp only [map_mul, map_pow, evLocComp_algebraMap] at hx_mul
  rw [hep, hef] at hx_mul
  have hf_pow_ne : (Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ Qf /
      Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ Rf) ^ n ≠ 0 := by
    rw [← hef]; exact pow_ne_zero n hf
  have hQf_ne : Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ Qf ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hef
    exact hf hef
  have hRf_ne : Polynomial.aeval (algebraMap k[X] (RatFunc k) Polynomial.X)⁻¹ Rf ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hef
    exact hf hef
  apply mul_right_cancel₀ hf_pow_ne
  rw [hx_mul]
  simp only [map_mul, map_pow, div_pow]
  field_simp [hQf_ne, hRf_ne]

end EvLocCompRange

end AlgebraicGeometry
