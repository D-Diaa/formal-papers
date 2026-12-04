module

public import PaperLib.Analysis.FractionalCalculus.UnitInterval
public import PaperLib.Analysis.FractionalCalculus.UnitIntervalUpper
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Power-Law Singular Value Asymptotics for Riemann–Liouville Integration on $L^2(0, 1)$

Establishes two-sided power-law asymptotics for the approximation numbers (singular values) of the
left-sided Riemann–Liouville fractional integral operator `MeasureTheory.rlOp` ($J^\kappa$,
$\kappa > 0$) on `MeasureTheory.L2UnitInterval`:
$$c_1 (n + 1)^{-\kappa} \le a_n(J^\kappa) \le c_2 (n + 1)^{-\kappa}
\qquad (n \in \mathbb{N})$$
for explicit positive constants $0 < c_1 \le c_2$ depending only on $\kappa$, combining
`MeasureTheory.singularValue_rlOp_upper` with the matched lower bound via compactly supported
polynomial spline wavelets.

## Main declarations

* `MeasureTheory.singularValue_rlOp_asymp`: for every $\kappa > 0$, there exist $0 < c_1 \le c_2$
  such that $c_1 (n + 1)^{-\kappa} \le a_n(J^\kappa) \le c_2 (n + 1)^{-\kappa}$ for all
  $n \in \mathbb{N}$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Nat NNReal Polynomial Real Topology

namespace MeasureTheory

section SingularValueAsymptotics

private noncomputable def bumpPoly (m : ℕ) : ℝ[X] :=
  Polynomial.X ^ m * (1 - Polynomial.X) ^ m

private theorem X_pow_dvd_iterate_derivative_bumpPoly (m : ℕ) :
    ∀ k ≤ m, Polynomial.X ^ (m - k) ∣ (Polynomial.derivative^[k] (bumpPoly m)) := by
  intro k hk
  induction k with
  | zero => simp [bumpPoly]
  | succ k ih =>
    rcases ih (by omega) with ⟨q, hq⟩
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', hq, hsub, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow]
    refine ⟨((m - (k + 1) + 1 : ℕ) : ℝ) • q + Polynomial.X * q.derivative, ?_⟩
    rw [pow_succ', Polynomial.smul_eq_C_mul, Nat.add_sub_cancel]
    ring

private theorem one_sub_X_pow_dvd_iterate_derivative_bumpPoly (m : ℕ) :
    ∀ k ≤ m, (1 - Polynomial.X) ^ (m - k) ∣ (Polynomial.derivative^[k] (bumpPoly m)) := by
  intro k hk
  induction k with
  | zero => simp [bumpPoly]
  | succ k ih =>
    rcases ih (by omega) with ⟨q, hq⟩
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', hq, hsub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X]
    refine ⟨-(((m - (k + 1) + 1 : ℕ) : ℝ) • q) + (1 - Polynomial.X) * q.derivative, ?_⟩
    rw [pow_succ', Polynomial.smul_eq_C_mul]
    simp only [Nat.add_sub_cancel, zero_sub, mul_neg, mul_one]
    ring

private theorem eval_zero_iterate_derivative_bumpPoly {m k : ℕ} (hk : k < m) :
    (Polynomial.derivative^[k] (bumpPoly m)).eval 0 = 0 := by
  obtain ⟨q, hq⟩ := X_pow_dvd_iterate_derivative_bumpPoly m k hk.le
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega), zero_mul]

private theorem eval_one_iterate_derivative_bumpPoly {m k : ℕ} (hk : k < m) :
    (Polynomial.derivative^[k] (bumpPoly m)).eval 1 = 0 := by
  obtain ⟨q, hq⟩ := one_sub_X_pow_dvd_iterate_derivative_bumpPoly m k hk.le
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, sub_self, zero_pow (by omega), zero_mul]

private theorem integral_rpow_kernel_poly_deriv_left :
    ∀ (k : ℕ), 1 ≤ k → ∀ (q : ℝ[X]),
      (∀ r < k, (Polynomial.derivative^[r] q).eval 0 = 0) → ∀ s : ℝ,
      ∫ t in (0 : ℝ)..s, ((s - t) ^ (k - 1) / ((k - 1)! : ℝ)) *
        (Polynomial.derivative^[k] q).eval t = q.eval s
  | 0, hk, _, _, _ => absurd hk (by omega)
  | 1, _, q, hq, s => by
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      Function.iterate_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ ↦ q.eval x) (q.derivative.eval t) t := fun t _ ↦ q.hasDerivAt t
    have hq0 : q.eval 0 = 0 := hq 0 zero_lt_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (q.derivative.continuous.intervalIntegrable _ _), hq0, sub_zero]
  | k + 2, _, q, hq, s => by
    have hk1 : 1 ≤ k + 1 := by omega
    let u : ℝ → ℝ := fun t ↦ (s - t) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)
    let u' : ℝ → ℝ := fun t ↦ -((s - t) ^ k / ((k ! : ℕ) : ℝ))
    let v : ℝ → ℝ := fun t ↦ (Polynomial.derivative^[k + 1] q).eval t
    let v' : ℝ → ℝ := fun t ↦ (Polynomial.derivative^[k + 2] q).eval t
    have hu_cont : ContinuousOn u (Set.uIcc (0 : ℝ) s) := by
      unfold u; fun_prop
    have hv_cont : ContinuousOn v (Set.uIcc (0 : ℝ) s) :=
      (Polynomial.derivative^[k + 1] q).continuous.continuousOn
    have hu_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) s) (max (0 : ℝ) s), HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ s - x) (-1) t :=
        (hasDerivAt_id t).const_sub s
      have h2 := (h1.pow (k + 1)).div_const (((k + 1)! : ℕ) : ℝ)
      have hfac : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k ! : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      convert h2 using 1
      dsimp only [u']
      rw [hfac, Nat.add_sub_cancel]
      field_simp [hne1, hne2]
    have hv_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) s) (max (0 : ℝ) s), HasDerivAt v (v' t) t := by
      intro t _
      have hhd := (Polynomial.derivative^[k + 1] q).hasDerivAt t
      rw [← Function.iterate_succ_apply' Polynomial.derivative (k + 1) q] at hhd
      exact hhd
    have hu'_int : IntervalIntegrable u' volume 0 s := by
      unfold u'; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hv'_int : IntervalIntegrable v' volume 0 s :=
      (Polynomial.derivative^[k + 2] q).continuous.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hus : u s = 0 := by simp [u]
    have hv0 : v 0 = 0 := hq (k + 1) (Nat.lt_succ_self (k + 1))
    have hrew : (fun t ↦ u' t * v t) = fun t ↦
        -(((s - t) ^ k / ((k ! : ℕ) : ℝ)) * (Polynomial.derivative^[k + 1] q).eval t) := by
      ext t; dsimp only [u', v]; ring
    dsimp only [u, v, v'] at hibp hus hv0
    change ∫ t in (0 : ℝ)..s, ((s - t) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) *
      (Polynomial.derivative^[k + 2] q).eval t = q.eval s
    rw [hibp, hus, zero_mul, hv0, mul_zero, sub_self, zero_sub, hrew,
      intervalIntegral.integral_neg, neg_neg]
    exact integral_rpow_kernel_poly_deriv_left (k + 1) hk1 q
      (fun r hr ↦ hq r (Nat.lt_succ_of_lt hr)) s

private theorem integral_rpow_kernel_poly_deriv_unit :
    ∀ (k : ℕ), 1 ≤ k → ∀ (q : ℝ[X]),
      (∀ r < k, (Polynomial.derivative^[r] q).eval 0 = 0) →
      (∀ r < k, (Polynomial.derivative^[r] q).eval 1 = 0) →
      ∀ z : ℝ, ∫ t in (0 : ℝ)..1, ((z - t) ^ (k - 1) / ((k - 1)! : ℝ)) *
        (Polynomial.derivative^[k] q).eval t = 0
  | 0, hk, _, _, _, _ => absurd hk (by omega)
  | 1, _, q, hq0, hq1, _ => by
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      Function.iterate_one]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ q.eval x) (q.derivative.eval t) t := fun t _ ↦ q.hasDerivAt t
    have hv0 : q.eval 0 = 0 := hq0 0 zero_lt_one
    have hv1 : q.eval 1 = 0 := hq1 0 zero_lt_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (q.derivative.continuous.intervalIntegrable _ _), hv1, hv0, sub_self]
  | k + 2, _, q, hq0, hq1, z => by
    have hk1 : 1 ≤ k + 1 := by omega
    let u : ℝ → ℝ := fun t ↦ (z - t) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)
    let u' : ℝ → ℝ := fun t ↦ -((z - t) ^ k / ((k ! : ℕ) : ℝ))
    let v : ℝ → ℝ := fun t ↦ (Polynomial.derivative^[k + 1] q).eval t
    let v' : ℝ → ℝ := fun t ↦ (Polynomial.derivative^[k + 2] q).eval t
    have hu_cont : ContinuousOn u (Set.uIcc (0 : ℝ) 1) := by
      unfold u; fun_prop
    have hv_cont : ContinuousOn v (Set.uIcc (0 : ℝ) 1) :=
      (Polynomial.derivative^[k + 1] q).continuous.continuousOn
    have hu_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ z - x) (-1) t :=
        (hasDerivAt_id t).const_sub z
      have h2 := (h1.pow (k + 1)).div_const (((k + 1)! : ℕ) : ℝ)
      have hfac : (((k + 1)! : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k ! : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      convert h2 using 1
      dsimp only [u']
      rw [hfac, Nat.add_sub_cancel]
      field_simp [hne1, hne2]
    have hv_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := by
      intro t _
      have hhd := (Polynomial.derivative^[k + 1] q).hasDerivAt t
      rw [← Function.iterate_succ_apply' Polynomial.derivative (k + 1) q] at hhd
      exact hhd
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      unfold u'; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hv'_int : IntervalIntegrable v' volume 0 1 :=
      (Polynomial.derivative^[k + 2] q).continuous.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hv1 : v 1 = 0 := hq1 (k + 1) (Nat.lt_succ_self (k + 1))
    have hv0 : v 0 = 0 := hq0 (k + 1) (Nat.lt_succ_self (k + 1))
    have hrew : (fun t ↦ u' t * v t) = fun t ↦
        -(((z - t) ^ k / ((k ! : ℕ) : ℝ)) * (Polynomial.derivative^[k + 1] q).eval t) := by
      ext t; dsimp only [u', v]; ring
    dsimp only [u, v, v'] at hibp hv1 hv0
    change ∫ t in (0 : ℝ)..1, ((z - t) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) *
      (Polynomial.derivative^[k + 2] q).eval t = 0
    rw [hibp, hv1, mul_zero, hv0, mul_zero, sub_self, zero_sub, hrew,
      intervalIntegral.integral_neg, neg_neg]
    exact integral_rpow_kernel_poly_deriv_unit (k + 1) hk1 q
      (fun r hr ↦ hq0 r (Nat.lt_succ_of_lt hr)) (fun r hr ↦ hq1 r (Nat.lt_succ_of_lt hr)) z

private noncomputable def bumpInFun (m n : ℕ) (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  let a : ℝ := (j : ℝ) * h
  let b : ℝ := ((j : ℝ) + 1) * h
  if a < t ∧ t < b then
    (Polynomial.derivative^[m] (bumpPoly m)).eval ((t - a) / h)
  else 0

private noncomputable def bumpOutFun (m n : ℕ) (j : Fin (n + 1)) (s : ℝ) : ℝ :=
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  let a : ℝ := (j : ℝ) * h
  let b : ℝ := ((j : ℝ) + 1) * h
  if a < s ∧ s < b then
    h ^ m * (bumpPoly m).eval ((s - a) / h)
  else 0

private theorem memLp_bumpInFun (m n : ℕ) (j : Fin (n + 1)) :
    MemLp (bumpInFun m n j) 2 unitIntervalIooMeasure := by
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  let a : ℝ := (j : ℝ) * h
  let b : ℝ := ((j : ℝ) + 1) * h
  let g : ℝ → ℝ := fun t ↦ (Polynomial.derivative^[m] (bumpPoly m)).eval ((t - a) / h)
  have hg_cont : Continuous g :=
    (Polynomial.derivative^[m] (bumpPoly m)).continuous.comp (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hmeas : Measurable (bumpInFun m n j) := by
    refine Measurable.ite ?_ hg_cont.measurable measurable_const
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max M 0) (.of_forall fun t ↦ ?_)
  dsimp only [bumpInFun]
  split_ifs with ht
  · exact (hM t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left M 0)
  · simp

private theorem memLp_bumpOutFun (m n : ℕ) (j : Fin (n + 1)) :
    MemLp (bumpOutFun m n j) 2 unitIntervalIooMeasure := by
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  let a : ℝ := (j : ℝ) * h
  let b : ℝ := ((j : ℝ) + 1) * h
  let g : ℝ → ℝ := fun s ↦ h ^ m * (bumpPoly m).eval ((s - a) / h)
  have hg_cont : Continuous g :=
    continuous_const.mul ((bumpPoly m).continuous.comp (by fun_prop))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hmeas : Measurable (bumpOutFun m n j) := by
    refine Measurable.ite ?_ hg_cont.measurable measurable_const
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max M 0) (.of_forall fun s ↦ ?_)
  dsimp only [bumpOutFun]
  split_ifs with hs
  · exact (hM s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left M 0)
  · simp

private noncomputable def bumpInLp (m n : ℕ) (j : Fin (n + 1)) : L2UnitInterval :=
  (memLp_bumpInFun m n j).toLp (bumpInFun m n j)

private noncomputable def bumpOutLp (m n : ℕ) (j : Fin (n + 1)) : L2UnitInterval :=
  (memLp_bumpOutFun m n j).toLp (bumpOutFun m n j)

private theorem coeFn_rlOp_bumpInLp {m : ℕ} (hm : 1 ≤ m) (hm_pos : (0 : ℝ) < m)
    (n : ℕ) (j : Fin (n + 1)) :
    ⇑(rlOp m hm_pos (bumpInLp m n j)) =ᵐ[unitIntervalIooMeasure] bumpOutFun m n j := by
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  let a : ℝ := (j : ℝ) * h
  let b : ℝ := ((j : ℝ) + 1) * h
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hab : a < b := by dsimp only [a, b]; linarith
  have hba : (b - a) / h = 1 := by
    dsimp only [a, b, h]
    field_simp
    ring
  have hGamma : Real.Gamma m = (((m - 1)! : ℕ) : ℝ) := by
    have hm_eq : (m : ℝ) = (((m - 1 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel]
    rw [hm_eq, Real.Gamma_nat_eq_factorial]
  filter_upwards [coeFn_rlOp hm_pos (bumpInLp m n j), ae_restrict_mem measurableSet_Ioo]
    with s hs_rl hs_ioo
  have hs_rl' : ⇑(rlOp m hm_pos (bumpInLp m n j)) s =
      ∫ t in Set.Ioo (0 : ℝ) s, rlKernel m s t * bumpInFun m n j t := by
    rw [hs_rl]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub : Set.Ioo (0 : ℝ) s ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right hs_ioo.2.le
    have hcoe : ⇑(bumpInLp m n j) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] bumpInFun m n j :=
      (memLp_bumpInFun m n j).coeFn_toLp
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_restrict_of_ae_restrict_of_subset hsub hcoe)] with t ht ht_mem
    rw [ht ht_mem, rlKernel_of_lt ht_mem.2]
  rw [hs_rl']
  rcases le_or_gt s a with hsa | has
  · have hzero : bumpOutFun m n j s = 0 := by
      dsimp only [bumpOutFun]
      split_ifs with h'
      · exact absurd h'.1 (not_lt_of_ge hsa)
      · rfl
    rw [hzero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hta : ¬(a < t) := not_lt.mpr (ht.2.le.trans hsa)
    have hbin : bumpInFun m n j t = 0 := by
      dsimp only [bumpInFun]
      split_ifs with h'
      · exact absurd h'.1 hta
      · rfl
    rw [hbin, mul_zero]
  · let u : ℝ := min s b
    have hau : a < u := lt_min has hab
    have hus : u ≤ s := min_le_left s b
    have hub : u ≤ b := min_le_right s b
    have hsub_u : Set.Ioo a u ⊆ Set.Ioo 0 s := Set.Ioo_subset_Ioo ha0 hus
    have hind : ∫ t in Set.Ioo (0 : ℝ) s, rlKernel m s t * bumpInFun m n j t =
        ∫ t in Set.Ioo a u, ((s - t) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
          (Polynomial.derivative^[m] (bumpPoly m)).eval ((t - a) / h) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [bumpInFun]
      by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) s <;> by_cases ht2 : t ∈ Set.Ioo a u
      · have hts : t < s := ht1.2
        have htb : t < b := ht2.2.trans_le hub
        rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, rlKernel_of_lt hts]
        split_ifs with h'
        · rw [hGamma, ← Real.rpow_natCast (s - t) (m - 1), Nat.cast_sub hm, Nat.cast_one]
        · exact absurd ⟨ht2.1, htb⟩ h'
      · rw [Set.indicator_of_mem ht1, Set.indicator_of_notMem ht2]
        split_ifs with htb
        · exact absurd ⟨htb.1, lt_min ht1.2 htb.2⟩ ht2
        · simp
      · exact absurd (hsub_u ht2) ht1
      · rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
    rw [hind, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hau.le]
    let z : ℝ := (s - a) / h
    let x₂ : ℝ := (u - a) / h
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun t ↦ ((s - t) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
        (Polynomial.derivative^[m] (bumpPoly m)).eval ((t - a) / h))
      hh_pos.ne' a (a := (0 : ℝ)) (b := x₂)
    have ha_eq : h * 0 + a = a := by ring
    have hu_eq : h * x₂ + a = u := by
      dsimp only [x₂]; field_simp [hh_pos.ne']; ring
    rw [ha_eq, hu_eq] at hcomp
    have hmul_eq : ∫ t in a..u, ((s - t) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
          (Polynomial.derivative^[m] (bumpPoly m)).eval ((t - a) / h) =
        h ^ m * ∫ x in (0 : ℝ)..x₂, ((z - x) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
          (Polynomial.derivative^[m] (bumpPoly m)).eval x := by
      have h1 : h * ∫ x in (0 : ℝ)..x₂,
            ((s - (h * x + a)) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
              (Polynomial.derivative^[m] (bumpPoly m)).eval ((h * x + a - a) / h) =
          ∫ t in a..u, ((s - t) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
            (Polynomial.derivative^[m] (bumpPoly m)).eval ((t - a) / h) := by
        rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
      have h2 : ∫ x in (0 : ℝ)..x₂,
            h * (((s - (h * x + a)) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
              (Polynomial.derivative^[m] (bumpPoly m)).eval ((h * x + a - a) / h)) =
          ∫ x in (0 : ℝ)..x₂,
            h ^ m * (((z - x) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
              (Polynomial.derivative^[m] (bumpPoly m)).eval x) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hx_arg : (h * x + a - a) / h = x := by
          field_simp [hh_pos.ne']; ring
        have hs_arg : s - (h * x + a) = h * (z - x) := by
          dsimp only [z]; field_simp [hh_pos.ne']; ring
        have hm_sub : (m - 1) + 1 = m := Nat.sub_add_cancel hm
        rw [hx_arg, hs_arg, mul_pow]
        calc h * ((h ^ (m - 1) * (z - x) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
              (Polynomial.derivative^[m] (bumpPoly m)).eval x)
            = (h * h ^ (m - 1)) * (((z - x) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
                (Polynomial.derivative^[m] (bumpPoly m)).eval x) := by
              ring
          _ = h ^ m * (((z - x) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
                (Polynomial.derivative^[m] (bumpPoly m)).eval x) := by
              rw [← pow_succ', hm_sub]
      rw [← h1]
      calc h * ∫ x in (0 : ℝ)..x₂,
            ((s - (h * x + a)) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
              (Polynomial.derivative^[m] (bumpPoly m)).eval ((h * x + a - a) / h)
          = ∫ x in (0 : ℝ)..x₂,
              h * (((s - (h * x + a)) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
                (Polynomial.derivative^[m] (bumpPoly m)).eval ((h * x + a - a) / h)) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ x in (0 : ℝ)..x₂,
              h ^ m * (((z - x) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
                (Polynomial.derivative^[m] (bumpPoly m)).eval x) := h2
        _ = h ^ m * ∫ x in (0 : ℝ)..x₂,
              ((z - x) ^ (m - 1) / (((m - 1)! : ℕ) : ℝ)) *
                (Polynomial.derivative^[m] (bumpPoly m)).eval x :=
            intervalIntegral.integral_const_mul _ _
    rw [hmul_eq]
    rcases lt_or_ge s b with hsb | hbs
    · have hu_s : u = s := min_eq_left hsb.le
      have hx₂_z : x₂ = z := by simp only [x₂, z, hu_s]
      rw [hx₂_z, integral_rpow_kernel_poly_deriv_left m hm (bumpPoly m)
        (fun r hr ↦ eval_zero_iterate_derivative_bumpPoly hr) z]
      dsimp only [bumpOutFun]
      split_ifs with h'
      · rfl
      · exact absurd ⟨has, hsb⟩ h'
    · have hu_b : u = b := min_eq_right hbs
      have hx₂_1 : x₂ = 1 := by simp only [x₂, hu_b, hba]
      rw [hx₂_1, integral_rpow_kernel_poly_deriv_unit m hm (bumpPoly m)
        (fun r hr ↦ eval_zero_iterate_derivative_bumpPoly hr)
        (fun r hr ↦ eval_one_iterate_derivative_bumpPoly hr) z, mul_zero]
      dsimp only [bumpOutFun]
      split_ifs with h'
      · exact absurd h'.2 (not_lt_of_ge hbs)
      · rfl

private noncomputable def bumpInEnergy (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((Polynomial.derivative^[m] (bumpPoly m)).eval x) ^ 2

private noncomputable def bumpOutEnergy (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((bumpPoly m).eval x) ^ 2

private theorem bumpOutEnergy_pos (m : ℕ) : 0 < bumpOutEnergy m := by
  refine intervalIntegral.integral_pos zero_lt_one
    (((bumpPoly m).continuous.pow 2).continuousOn)
    (fun x _ ↦ sq_nonneg _) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [bumpPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one]
  norm_num

private theorem inner_bumpInLp (m n : ℕ) (i j : Fin (n + 1)) :
    ⟪bumpInLp m n i, bumpInLp m n j⟫_ℝ =
      if i = j then ((n : ℝ) + 1)⁻¹ * bumpInEnergy m else 0 := by
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  rw [MeasureTheory.L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial]
  have hcongr : ∫ x, bumpInLp m n j x * bumpInLp m n i x ∂unitIntervalIooMeasure =
      ∫ x, bumpInFun m n i x * bumpInFun m n j x ∂unitIntervalIooMeasure := by
    refine integral_congr_ae ?_
    have hi : ⇑(bumpInLp m n i) =ᵐ[unitIntervalIooMeasure] bumpInFun m n i :=
      (memLp_bumpInFun m n i).coeFn_toLp
    have hj : ⇑(bumpInLp m n j) =ᵐ[unitIntervalIooMeasure] bumpInFun m n j :=
      (memLp_bumpInFun m n j).coeFn_toLp
    filter_upwards [hi, hj] with x hxi hxj
    rw [hxi, hxj, mul_comm]
  rw [hcongr, unitIntervalIooMeasure_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hij : i = j
  · subst hij
    simp only [reduceIte, ← sq]
    let a : ℝ := (i : ℝ) * h
    let b : ℝ := ((i : ℝ) + 1) * h
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have hab : a < b := by dsimp only [a, b]; linarith
    have hb1 : b ≤ 1 := by
      dsimp only [b, h]
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact_mod_cast (i.isLt : (i : ℕ) + 1 ≤ n + 1)
    have hind : ∫ x in Set.Ioc (0 : ℝ) 1, bumpInFun m n i x ^ 2 =
        ∫ x in a..b, ((Polynomial.derivative^[m] (bumpPoly m)).eval ((x - a) / h)) ^ 2 := by
      have hsub_ab : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo ha0 hb1
      have hfn : (fun x : ℝ ↦ bumpInFun m n i x ^ 2) =
          (Set.Ioo a b).indicator
            (fun x ↦ ((Polynomial.derivative^[m] (bumpPoly m)).eval ((x - a) / h)) ^ 2) := by
        ext x
        dsimp only [bumpInFun]
        split_ifs with h'
        · rw [Set.indicator_of_mem h']
        · rw [Set.indicator_of_notMem h', sq, mul_zero]
      rw [integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, hfn,
        Set.indicator_indicator, Set.inter_eq_right.mpr hsub_ab,
        integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab.le]
    rw [intervalIntegral.integral_of_le zero_le_one, hind]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun x : ℝ ↦ ((Polynomial.derivative^[m] (bumpPoly m)).eval ((x - a) / h)) ^ 2)
      hh_pos.ne' a (a := (0 : ℝ)) (b := 1)
    have h0 : h * 0 + a = a := by ring
    have h1 : h * 1 + a = b := by dsimp only [a, b]; ring
    rw [h0, h1] at hcomp
    have h2 : h * ∫ x in (0 : ℝ)..1,
          ((Polynomial.derivative^[m] (bumpPoly m)).eval ((h * x + a - a) / h)) ^ 2 =
        ∫ x in a..b, ((Polynomial.derivative^[m] (bumpPoly m)).eval ((x - a) / h)) ^ 2 := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
    rw [← h2]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hx : (h * x + a - a) / h = x := by field_simp [hh_pos.ne']; ring
    rw [hx]
  · simp only [hij, reduceIte]
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    dsimp only [bumpInFun]
    split_ifs with h1 h2
    · exfalso
      have hij' : (i : ℕ) ≠ (j : ℕ) := Fin.val_injective.ne hij
      rcases lt_or_gt_of_ne hij' with hlt | hgt
      · have hbi : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh_pos.le
        linarith [h1.2, h2.1]
      · have hbj : ((j : ℝ) + 1) * h ≤ (i : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh_pos.le
        linarith [h1.1, h2.2]
    · simp
    · simp
    · simp

private theorem inner_bumpOutLp (m n : ℕ) (i j : Fin (n + 1)) :
    ⟪bumpOutLp m n i, bumpOutLp m n j⟫_ℝ =
      if i = j then (((n : ℝ) + 1)⁻¹) ^ (2 * m + 1) * bumpOutEnergy m else 0 := by
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  rw [MeasureTheory.L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial]
  have hcongr : ∫ x, bumpOutLp m n j x * bumpOutLp m n i x ∂unitIntervalIooMeasure =
      ∫ x, bumpOutFun m n i x * bumpOutFun m n j x ∂unitIntervalIooMeasure := by
    refine integral_congr_ae ?_
    have hi : ⇑(bumpOutLp m n i) =ᵐ[unitIntervalIooMeasure] bumpOutFun m n i :=
      (memLp_bumpOutFun m n i).coeFn_toLp
    have hj : ⇑(bumpOutLp m n j) =ᵐ[unitIntervalIooMeasure] bumpOutFun m n j :=
      (memLp_bumpOutFun m n j).coeFn_toLp
    filter_upwards [hi, hj] with x hxi hxj
    rw [hxi, hxj, mul_comm]
  rw [hcongr, unitIntervalIooMeasure_eq_Ioc]
  by_cases hij : i = j
  · subst hij
    simp only [reduceIte, ← sq]
    let a : ℝ := (i : ℝ) * h
    let b : ℝ := ((i : ℝ) + 1) * h
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have hab : a < b := by dsimp only [a, b]; linarith
    have hb1 : b ≤ 1 := by
      dsimp only [b, h]
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact_mod_cast (i.isLt : (i : ℕ) + 1 ≤ n + 1)
    have hind : ∫ x in Set.Ioc (0 : ℝ) 1, bumpOutFun m n i x ^ 2 =
        ∫ x in a..b, (h ^ m * (bumpPoly m).eval ((x - a) / h)) ^ 2 := by
      have hsub_ab : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo ha0 hb1
      have hfn : (fun x : ℝ ↦ bumpOutFun m n i x ^ 2) =
          (Set.Ioo a b).indicator
            (fun x ↦ (h ^ m * (bumpPoly m).eval ((x - a) / h)) ^ 2) := by
        ext x
        dsimp only [bumpOutFun]
        split_ifs with h'
        · rw [Set.indicator_of_mem h']
        · rw [Set.indicator_of_notMem h', sq, mul_zero]
      rw [integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, hfn,
        Set.indicator_indicator, Set.inter_eq_right.mpr hsub_ab,
        integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab.le]
    rw [hind]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun x : ℝ ↦ (h ^ m * (bumpPoly m).eval ((x - a) / h)) ^ 2)
      hh_pos.ne' a (a := (0 : ℝ)) (b := 1)
    have h0 : h * 0 + a = a := by ring
    have h1 : h * 1 + a = b := by dsimp only [a, b]; ring
    rw [h0, h1] at hcomp
    have h2 : h * ∫ x in (0 : ℝ)..1,
          (h ^ m * (bumpPoly m).eval ((h * x + a - a) / h)) ^ 2 =
        ∫ x in a..b, (h ^ m * (bumpPoly m).eval ((x - a) / h)) ^ 2 := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
    rw [← h2]
    have hrew : (fun x : ℝ ↦ (h ^ m * (bumpPoly m).eval ((h * x + a - a) / h)) ^ 2) =
        fun x : ℝ ↦ h ^ (2 * m) * ((bumpPoly m).eval x) ^ 2 := by
      ext x
      have hx : (h * x + a - a) / h = x := by field_simp [hh_pos.ne']; ring
      rw [hx]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, ← mul_assoc, ← pow_succ']
    rfl
  · simp only [hij, reduceIte]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
    dsimp only [bumpOutFun]
    split_ifs with h1 h2
    · exfalso
      have hij' : (i : ℕ) ≠ (j : ℕ) := Fin.val_injective.ne hij
      rcases lt_or_gt_of_ne hij' with hlt | hgt
      · have hbi : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh_pos.le
        linarith [h1.2, h2.1]
      · have hbj : ((j : ℝ) + 1) * h ≤ (i : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh_pos.le
        linarith [h1.1, h2.2]
    · simp
    · simp
    · simp

private theorem bumpInEnergy_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bumpInEnergy m := by
  have hnn : 0 ≤ bumpInEnergy m :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn (fun h0 ↦ ?_)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnorm_in : ‖bumpInLp m 0 0‖ = 0 := by
    have hsq : ‖bumpInLp m 0 0‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_bumpInLp]
      simp [← h0]
    exact sq_eq_zero_iff.mp hsq
  have hin0 : bumpInLp m 0 0 = 0 := norm_eq_zero.mp hnorm_in
  have hout0 : bumpOutLp m 0 0 = 0 := by
    have h1 : rlOp m hm_pos (bumpInLp m 0 0) = bumpOutLp m 0 0 :=
      Lp.ext ((coeFn_rlOp_bumpInLp hm hm_pos 0 0).trans (memLp_bumpOutFun m 0 0).coeFn_toLp.symm)
    rw [hin0, map_zero] at h1
    exact h1.symm
  have hnorm_out : ‖bumpOutLp m 0 0‖ ^ 2 = 0 := by rw [hout0, norm_zero, sq, mul_zero]
  rw [← real_inner_self_eq_norm_sq, inner_bumpOutLp] at hnorm_out
  simp only [reduceIte, CharP.cast_eq_zero, zero_add, inv_one, one_pow, one_mul] at hnorm_out
  exact (bumpOutEnergy_pos m).ne' hnorm_out

private theorem singularValue_rlOp_nat_lower {m : ℕ} (hm : 1 ≤ m) (hm_pos : (0 : ℝ) < m) :
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, c * ((n : ℝ) + 1) ^ (-(m : ℝ)) ≤ ((rlOp m hm_pos).singularValue n : ℝ) := by
  have hin_pos : 0 < bumpInEnergy m := bumpInEnergy_pos hm
  have hout_pos : 0 < bumpOutEnergy m := bumpOutEnergy_pos m
  let c : ℝ := Real.sqrt (bumpOutEnergy m / bumpInEnergy m)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hout_pos hin_pos)
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  let h : ℝ := ((n : ℝ) + 1)⁻¹
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hli : LinearIndependent ℝ (bumpInLp m n) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum i
    have hinner : ⟪bumpInLp m n i, ∑ j : Fin (n + 1), coeff j • bumpInLp m n j⟫_ℝ = 0 := by
      rw [hsum, inner_zero_right]
    rw [inner_sum] at hinner
    simp_rw [inner_smul_right, inner_bumpInLp, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, reduceIte] at hinner
    rcases mul_eq_zero.mp hinner with h0 | hprod
    · exact h0
    · exact absurd hprod (mul_pos hh_pos hin_pos).ne'
  have hpow_m : ((n : ℝ) + 1) ^ (-(m : ℝ)) = h ^ m := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), Real.rpow_natCast]
  rw [hpow_m]
  refine (rlOp m hm_pos).le_singularValue_of_linearIndependent hli fun x hx ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨coeff, rfl⟩ := hx
  have hx_sq : ‖∑ j : Fin (n + 1), coeff j • bumpInLp m n j‖ ^ 2 =
      (∑ j : Fin (n + 1), coeff j ^ 2) * (h * bumpInEnergy m) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    trans ∑ j : Fin (n + 1), coeff j ^ 2 * (h * bumpInEnergy m)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      simp only [inner_smul_left, conj_trivial, inner_smul_right, inner_bumpInLp, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs
      change coeff j * (coeff j * (h * bumpInEnergy m)) = coeff j ^ 2 * (h * bumpInEnergy m)
      ring
    · rw [Finset.sum_mul]
  have hTx_eq : rlOp m hm_pos (∑ j : Fin (n + 1), coeff j • bumpInLp m n j) =
      ∑ j : Fin (n + 1), coeff j • bumpOutLp m n j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : rlOp m hm_pos (bumpInLp m n j) = bumpOutLp m n j :=
      Lp.ext ((coeFn_rlOp_bumpInLp hm hm_pos n j).trans (memLp_bumpOutFun m n j).coeFn_toLp.symm)
    rw [map_smul, hj_eq]
  have hTx_sq : ‖rlOp m hm_pos (∑ j : Fin (n + 1), coeff j • bumpInLp m n j)‖ ^ 2 =
      (∑ j : Fin (n + 1), coeff j ^ 2) * (h ^ (2 * m + 1) * bumpOutEnergy m) := by
    rw [hTx_eq, ← real_inner_self_eq_norm_sq, sum_inner]
    trans ∑ j : Fin (n + 1), coeff j ^ 2 * (h ^ (2 * m + 1) * bumpOutEnergy m)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]
      simp only [inner_smul_left, conj_trivial, inner_smul_right, inner_bumpOutLp, mul_ite,
        mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs
      change coeff j * (coeff j * (h ^ (2 * m + 1) * bumpOutEnergy m)) =
        coeff j ^ 2 * (h ^ (2 * m + 1) * bumpOutEnergy m)
      ring
    · rw [Finset.sum_mul]
  have hsq_le : (c * h ^ m * ‖∑ j : Fin (n + 1), coeff j • bumpInLp m n j‖) ^ 2 ≤
      ‖rlOp m hm_pos (∑ j : Fin (n + 1), coeff j • bumpInLp m n j)‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hout_pos.le hin_pos.le), hx_sq, hTx_sq]
    have h1 : (h ^ m) ^ 2 * h = h ^ (2 * m + 1) := by
      rw [← pow_mul, mul_comm m 2, ← pow_succ]
    have heq : bumpOutEnergy m / bumpInEnergy m * (h ^ m) ^ 2 *
          ((∑ j : Fin (n + 1), coeff j ^ 2) * (h * bumpInEnergy m)) =
        (∑ j : Fin (n + 1), coeff j ^ 2) * (h ^ (2 * m + 1) * bumpOutEnergy m) := by
      calc bumpOutEnergy m / bumpInEnergy m * (h ^ m) ^ 2 *
            ((∑ j : Fin (n + 1), coeff j ^ 2) * (h * bumpInEnergy m))
          = (∑ j : Fin (n + 1), coeff j ^ 2) *
              ((h ^ m) ^ 2 * h * (bumpOutEnergy m / bumpInEnergy m * bumpInEnergy m)) := by ring
        _ = (∑ j : Fin (n + 1), coeff j ^ 2) * (h ^ (2 * m + 1) * bumpOutEnergy m) := by
            rw [h1, div_mul_cancel₀ _ hin_pos.ne']
    exact heq.le
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq_le

private theorem singularValue_rlOp_lower {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * ((n : ℝ) + 1) ^ (-κ) ≤ ((rlOp κ hκ).singularValue n : ℝ) := by
  let m : ℕ := Nat.floor κ + 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hκ_lt : κ < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Nat.lt_floor_add_one κ
  let β : ℝ := (m : ℝ) - κ
  have hβ : 0 < β := sub_pos.mpr hκ_lt
  obtain ⟨c_m, hc_m, hlow_m⟩ := singularValue_rlOp_nat_lower hm hm_pos
  obtain ⟨C_β, hC_β, hupp_β⟩ := singularValue_rlOp_upper hβ
  let c : ℝ := (2 : ℝ) ^ (-(m : ℝ)) * c_m / C_β
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun n ↦ ?_⟩
  have hcomp : (rlOp β hβ).comp (rlOp κ hκ) = rlOp m hm_pos := by
    rw [rlOp_comp_rlOp]
    congr 1
    dsimp only [β]
    ring
  have hmul := NNReal.coe_le_coe.mpr ((rlOp β hβ).singularValue_comp_add_le_mul (rlOp κ hκ) n n)
  rw [hcomp] at hmul
  have h1 := hlow_m (n + n)
  have h2 : (C_β * ((n : ℝ) + 1) ^ (-β)) * ((rlOp κ hκ).singularValue n : ℝ) ≥
      ((rlOp m hm_pos).singularValue (n + n) : ℝ) := by
    refine hmul.trans (mul_le_mul_of_nonneg_right (hupp_β n) (NNReal.coe_nonneg _))
  have hn2 : ((n + n : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    push_cast; linarith
  have hrpow2 : (2 : ℝ) ^ (-(m : ℝ)) * ((n : ℝ) + 1) ^ (-(m : ℝ)) ≤
      (((n + n : ℕ) : ℝ) + 1) ^ (-(m : ℝ)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hn2 (by linarith : -(m : ℝ) ≤ 0)
    rwa [Real.mul_rpow zero_le_two (by positivity)] at hle
  have hlow_step : (2 : ℝ) ^ (-(m : ℝ)) * c_m * ((n : ℝ) + 1) ^ (-(m : ℝ)) ≤
      (C_β * ((n : ℝ) + 1) ^ (-β)) * ((rlOp κ hκ).singularValue n : ℝ) := by
    calc (2 : ℝ) ^ (-(m : ℝ)) * c_m * ((n : ℝ) + 1) ^ (-(m : ℝ))
        = c_m * ((2 : ℝ) ^ (-(m : ℝ)) * ((n : ℝ) + 1) ^ (-(m : ℝ))) := by ring
      _ ≤ c_m * (((n + n : ℕ) : ℝ) + 1) ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow2 hc_m.le
      _ ≤ ((rlOp m hm_pos).singularValue (n + n) : ℝ) := h1
      _ ≤ (C_β * ((n : ℝ) + 1) ^ (-β)) * ((rlOp κ hκ).singularValue n : ℝ) := h2
  have hden_pos : 0 < C_β * ((n : ℝ) + 1) ^ (-β) := by positivity
  rw [← div_le_iff₀' hden_pos] at hlow_step
  refine le_trans ?_ hlow_step
  have hexp : ((n : ℝ) + 1) ^ (-κ) = ((n : ℝ) + 1) ^ (-(m : ℝ)) / ((n : ℝ) + 1) ^ (-β) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [eq_div_iff (Real.rpow_pos_of_pos hpos (-β)).ne', ← Real.rpow_add hpos]
    congr 1
    dsimp only [β]
    ring
  rw [hexp]
  dsimp only [c]
  ring_nf
  exact le_rfl

/-- Two-sided power-law singular value asymptotics for `rlOp κ hκ` on `L2UnitInterval`:
for every `0 < κ`, there exist `0 < c₁ ≤ c₂` such that
`c₁ * (n + 1) ^ (-κ) ≤ (rlOp κ hκ).singularValue n ≤ c₂ * (n + 1) ^ (-κ)` for all `n : ℕ`. -/
theorem singularValue_rlOp_asymp {κ : ℝ} (hκ : 0 < κ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, c₁ * ((n : ℝ) + 1) ^ (-κ) ≤ ((rlOp κ hκ).singularValue n : ℝ) ∧
        ((rlOp κ hκ).singularValue n : ℝ) ≤ c₂ * ((n : ℝ) + 1) ^ (-κ) := by
  obtain ⟨c₁, hc₁, hlow⟩ := singularValue_rlOp_lower hκ
  obtain ⟨C₂, _, hupp⟩ := singularValue_rlOp_upper hκ
  refine ⟨c₁, max c₁ C₂, hc₁, le_max_left c₁ C₂, fun n ↦ ⟨hlow n, (hupp n).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_right c₁ C₂) (by positivity)

end SingularValueAsymptotics

end MeasureTheory
