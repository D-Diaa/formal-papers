/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Meromorphic.NormalForm

import PaperLib.Analysis.Polynomial.RootLocation
import PaperLib.RingTheory.PowerSeries.OpenDiscCalculus
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Meromorphic Polynomial Splitting, Coefficient Bounds, and Limit Divisibility

This module develops analytic and algebraic power-series decomposition tools on convergence discs
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Disc analyticity and Cauchy coefficient growth**: analyticity of `f.evalSeries` on
   `Metric.ball 0 r` (`0 < r`, `ENNReal.ofReal r ≤ f.radius`) and exponential coefficient bounds
   `‖coeff k f‖ ≤ C * r ^ k` for `r > ρ⁻¹` whenever `ENNReal.ofReal ρ ≤ f.radius` (`0 < ρ`).
2. **Meromorphic ball witnesses and polynomial splitting**: any `g : ℂ⟦X⟧` with `0 < g.radius`,
   at most `n` poles on every `Metric.ball 0 r` (`0 < r < R`, `R > 0`), and no `n`-pole witness
   beyond `R` decomposes as `g = A * B⁻¹ + h` with `B = ∏ i : Fin q, (1 - lam i * X)` (`q ≤ n`,
   `R⁻¹ < ‖lam i‖` antitone), `IsCoprime A B`, `deg A < q` (or `q = 0 ∧ A = 0`),
   `ENNReal.ofReal R ≤ h.radius`, and `((B : ℂ⟦X⟧) * h).radius = ENNReal.ofReal R`.
3. **Limit divisibility and analytic continuation**: if coprime `B, A : ℂ[X]` (`B ≠ 0`, roots of
   `B` in open `U`) satisfy `B ∣ Q m * A - R m`, `Q m → Qstar` and `R m → F` locally uniformly on
   `U`, and `F` vanishes to order `≥ B.rootMultiplicity u` at roots of `B`, then `B ∣ Qstar`; if
   `D ≠ 0` has roots in open `U ⊆ V` and analytic `G` on `V` equals `D.eval * f` on `U`, then
   `toMeromorphicNFOn (G / D.eval) V` is analytic on `V` and extends `f`.

## Main results

* `PaperLib.PowerSeries.analyticOnNhd_evalSeries_of_le_radius`,
  `PaperLib.PowerSeries.norm_coeff_le_of_le_radius`,
  `PaperLib.PowerSeries.norm_coeff_le_of_radius_ge_one`
* `PaperLib.PowerSeries.HasMeromorphicBallWitness`,
  `PaperLib.PowerSeries.hasMeromorphicBallWitness_iff`,
  `PaperLib.PowerSeries.HasMeromorphicBallWitness.mono`,
  `PaperLib.PowerSeries.HasMeromorphicBallWitness.exists_meromorphicOn`
* `PaperLib.PowerSeries.exists_meromorphic_poly_splitting`
* `PaperLib.PowerSeries.dvd_of_tendstoLocallyUniformlyOn_poly_mul`,
  `PaperLib.PowerSeries.analyticOnNhd_toMeromorphicNFOn_div_of_eqOn`

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, Cambridge Univ. Press, 1996.
* R. B. Burckel, *An Introduction to Classical Complex Analysis, Vol. 1*, Birkhäuser, 1979.
* J. Nuttall, *J. Math. Anal. Appl.* **31** (1970), 147–153; Ch. Pommerenke, ibid. **41** (1973).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Polynomial PowerSeries
open PowerSeries

namespace PaperLib.PowerSeries

/-! ### 1. Disc analyticity and exponential coefficient bounds -/

private lemma hasFPowerSeriesOnBall_evalSeries_of_le_radius {f : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hf : ENNReal.ofReal r ≤ f.radius) :
    HasFPowerSeriesOnBall f.evalSeries
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f) 0 (ENNReal.ofReal r) := by
  have hrad_pos : 0 < f.radius := (ENNReal.ofReal_pos.mpr hr).trans_le hf
  have hrad : ENNReal.ofReal r ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).radius := by
    rwa [← radius_eq_radius_ofScalars ℂ f]
  have hball := (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).hasFPowerSeriesOnBall
    (by rw [← radius_eq_radius_ofScalars ℂ f]; exact hrad_pos)
  have hfun : (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f).sum = f.evalSeries := by
    ext z; exact (evalSeries_eq_ofScalarsSum f z).symm
  rw [hfun] at hball
  exact hball.mono (ENNReal.ofReal_pos.mpr hr) hrad

/-- If `ENNReal.ofReal r ≤ f.radius` for `0 < r`, then `f.evalSeries` is analytic on
`Metric.ball 0 r`. -/
theorem analyticOnNhd_evalSeries_of_le_radius {f : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hf : ENNReal.ofReal r ≤ f.radius) :
    AnalyticOnNhd ℂ f.evalSeries (Metric.ball 0 r) := by
  have hset : Metric.ball (0 : ℂ) r = Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    ext z; simp [Metric.mem_ball]
  rw [hset]
  exact (hasFPowerSeriesOnBall_evalSeries_of_le_radius hr hf).analyticOnNhd

/-- If `ENNReal.ofReal ρ ≤ f.radius` with `0 < ρ`, then for every `r > ρ⁻¹` there exists
`C ≥ 0` such that `‖coeff k f‖ ≤ C * r ^ k` for all `k : ℕ`. -/
theorem norm_coeff_le_of_le_radius {R : Type*} [NormedRing R] {f : R⟦X⟧} {ρ r : ℝ}
    (hρ : 0 < ρ) (hf : ENNReal.ofReal ρ ≤ f.radius) (hr : ρ⁻¹ < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖coeff k f‖ ≤ C * r ^ k := by
  have hr_pos : 0 < r := (inv_pos.mpr hρ).trans hr
  have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
  have hinv_lt : r⁻¹ < ρ := by
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hρ) hr
  have hres : f.IsRestricted (r⁻¹) := isRestricted_of_lt_radius <| by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hinv_pos]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hinv_lt) hf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((isRestricted_iff' (r⁻¹) f).mp hres) 1 zero_lt_one
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ ‖coeff k f‖ * (r⁻¹) ^ k)
  refine ⟨C, zero_le_one.trans (le_max_left _ _), fun k ↦ ?_⟩
  have hk_bd : ‖coeff k f‖ * (r⁻¹) ^ k ≤ C := by
    by_cases hk : k < N + 1
    · exact (Finset.le_sup' (fun j ↦ ‖coeff j f‖ * (r⁻¹) ^ j)
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · have hdist := hN k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (pow_nonneg hinv_pos.le _))] at hdist
      exact hdist.le.trans (le_max_left _ _)
  calc
    ‖coeff k f‖ = (‖coeff k f‖ * (r⁻¹) ^ k) * r ^ k := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
    _ ≤ C * r ^ k := mul_le_mul_of_nonneg_right hk_bd (pow_nonneg hr_pos.le k)

/-- If `1 ≤ f.radius`, then for every `r > 1` there exists `C ≥ 0` such that
`‖coeff k f‖ ≤ C * r ^ k` for all `k : ℕ`. -/
theorem norm_coeff_le_of_radius_ge_one {R : Type*} [NormedRing R] {f : R⟦X⟧}
    (hf : 1 ≤ f.radius) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖coeff k f‖ ≤ C * r ^ k :=
  norm_coeff_le_of_le_radius zero_lt_one (ENNReal.ofReal_one ▸ hf) (by simpa using hr)

/-! ### 2. Meromorphic polynomial splitting -/

private lemma analyticAt_eval_poly (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ P.eval z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (p + q).eval = fun w ↦ p.eval w + q.eval w := funext fun _ ↦ Polynomial.eval_add
    rw [hfun]; exact hp.add hq
  | monomial n a =>
    have hfun : (Polynomial.monomial n a).eval = fun w ↦ a * w ^ n :=
      funext fun _ ↦ Polynomial.eval_monomial
    rw [hfun]; exact analyticAt_const.mul (analyticAt_id.pow n)

private lemma analyticOnNhd_eval_poly (P : ℂ[X]) (s : Set ℂ) : AnalyticOnNhd ℂ P.eval s :=
  fun z _ ↦ analyticAt_eval_poly P z

private lemma onOpenDisc_coe_poly (P : ℂ[X]) (r : ℝ) : (P : ℂ⟦X⟧).OnOpenDisc r :=
  PowerSeries.onOpenDisc_coe P

private lemma analyticOrderAt_sub_pow (u : ℂ) :
    ∀ k : ℕ, analyticOrderAt (fun w : ℂ ↦ (w - u) ^ k) u = (k : ℕ∞)
  | 0 => by
    simp [(analyticAt_const (𝕜 := ℂ) (x := u) (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr
      one_ne_zero]
  | k + 1 => by
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ w - u) u := analyticAt_id.sub analyticAt_const
    have hord1 : analyticOrderAt (fun w : ℂ ↦ w - u) u = 1 := by simp
    have hmul : (fun w : ℂ ↦ (w - u) ^ (k + 1)) =
        (fun w : ℂ ↦ (w - u) ^ k) * (fun w : ℂ ↦ w - u) := funext fun w ↦ by simp [pow_succ]
    have hpow : AnalyticAt ℂ (fun w : ℂ ↦ (w - u) ^ k) u := hlin.pow k
    rw [hmul, analyticOrderAt_mul hpow hlin, analyticOrderAt_sub_pow u k, hord1,
      Nat.cast_add, Nat.cast_one]

private lemma analyticOrderAt_eval_poly {P : ℂ[X]} (hP : P ≠ 0) (u : ℂ) :
    analyticOrderAt P.eval u = (P.rootMultiplicity u : ℕ∞) := by
  obtain ⟨Q, hQ_eq, hQ_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP u
  have hQu : Q.eval u ≠ 0 := fun h0 ↦ hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have heval : P.eval = (fun w : ℂ ↦ (w - u) ^ P.rootMultiplicity u) * Q.eval := funext fun w ↦ by
    conv_lhs => rw [hQ_eq]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  have hpow : AnalyticAt ℂ (fun w : ℂ ↦ (w - u) ^ P.rootMultiplicity u) u :=
    (analyticAt_id.sub analyticAt_const).pow _
  rw [heval, analyticOrderAt_mul hpow (analyticAt_eval_poly Q u),
    analyticOrderAt_sub_pow u (P.rootMultiplicity u),
    (analyticAt_eval_poly Q u).analyticOrderAt_eq_zero.mpr hQu, add_zero]

private lemma iteratedDeriv_sub_pow (u : ℂ) :
    ∀ (j k : ℕ) (w : ℂ),
      iteratedDeriv j (fun z : ℂ ↦ (z - u) ^ k) w =
        (Nat.descFactorial k j : ℂ) * (w - u) ^ (k - j)
  | 0, _, _ => by simp
  | _ + 1, 0, _ => by
    have hderiv : deriv (fun z : ℂ ↦ (z - u) ^ 0) = fun _ : ℂ ↦ (0 : ℂ) := funext fun _ ↦ by simp
    rw [iteratedDeriv_succ', hderiv]; simp
  | j + 1, k' + 1, w => by
    have hderiv : deriv (fun z : ℂ ↦ (z - u) ^ (k' + 1)) =
        fun z : ℂ ↦ ((k' + 1 : ℕ) : ℂ) * (z - u) ^ k' := funext fun _ ↦ by simp
    have hdesc : (k' + 1).descFactorial (j + 1) = (k' + 1) * k'.descFactorial j := by
      induction j with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ (k' + 1), Nat.descFactorial_succ k', ih,
          show k' + 1 - (m + 1) = k' - m by omega]; ring
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow u j k' w,
      hdesc, Nat.add_sub_add_right]
    push_cast; ring

private lemma iteratedDeriv_sub_pow_self (u : ℂ) (j k : ℕ) :
    iteratedDeriv j (fun z : ℂ ↦ (z - u) ^ k) u = if j = k then (k.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_sub_pow u j k u, sub_self]
  by_cases hjk : j = k
  · subst hjk; simp [Nat.descFactorial_self]
  · simp only [hjk, ↓reduceIte]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [zero_pow (by omega : k - j ≠ 0), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]

private lemma eventually_eval_ne_zero_nhdsNE {Q : ℂ[X]} (hQ : Q ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, Q.eval w ≠ 0 := by
  let S : Finset ℂ := Q.roots.toFinset.erase z
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [S])),
    self_mem_nhdsWithin] with w hw hne hroot
  exact hw (Finset.mem_erase.mpr
    ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hroot)⟩)

private lemma natCast_le_analyticOrderAt_iff_iteratedDeriv {φ : ℂ → ℂ} {z : ℂ}
    (hφ : AnalyticAt ℂ φ z) :
    ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt φ z ↔ ∀ j < m, iteratedDeriv j φ z = 0
  | 0 => by simp
  | m + 1 => by
    constructor
    · intro hm j hj
      have hne0 : analyticOrderAt φ z ≠ 0 := fun h0 ↦ not_lt_of_ge
        (h0 ▸ (Nat.cast_le.mpr (Nat.succ_pos m)).trans hm) (by decide)
      have hφz : φ z = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero hne0
      have hd : analyticOrderAt φ z = analyticOrderAt (deriv φ) z + 1 := by
        simpa [hφz] using hφ.analyticOrderAt_deriv_add_one.symm
      have hdm : (m : ℕ∞) ≤ analyticOrderAt (deriv φ) z := by
        rw [hd, Nat.cast_add, Nat.cast_one] at hm
        exact WithTop.le_of_add_le_add_right WithTop.coe_ne_top hm
      have hih := (natCast_le_analyticOrderAt_iff_iteratedDeriv hφ.deriv m).mp hdm
      rcases j with _ | j'
      · simpa using hφz
      · simpa [iteratedDeriv_succ'] using hih j' (Nat.lt_of_succ_lt_succ hj)
    · intro h
      have hφz : φ z = 0 := by simpa using h 0 (Nat.succ_pos m)
      have hih : (m : ℕ∞) ≤ analyticOrderAt (deriv φ) z :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv hφ.deriv m).mpr fun j hj ↦ by
          simpa [iteratedDeriv_succ'] using h (j + 1) (Nat.add_lt_add_right hj 1)
      have hd : analyticOrderAt φ z = analyticOrderAt (deriv φ) z + 1 := by
        simpa [hφz] using hφ.analyticOrderAt_deriv_add_one.symm
      rw [hd, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left hih 1

private lemma powerSeries_eq_of_eventuallyEq_evalSeries {f₁ f₂ : ℂ⟦X⟧}
    (hf₁ : 0 < f₁.radius) (hf₂ : 0 < f₂.radius) (heq : f₁.evalSeries =ᶠ[𝓝 0] f₂.evalSeries) :
    f₁ = f₂ := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hf₁ hf₂)
  have hr₀_pos : 0 < (r₁ : ℝ) := NNReal.coe_pos.mpr (by simpa using hr₁_pos)
  have hle₁ : ENNReal.ofReal (r₁ : ℝ) ≤ f₁.radius :=
    ENNReal.ofReal_coe_nnreal ▸ hr₁_lt.le.trans (min_le_left _ _)
  have hle₂ : ENNReal.ofReal (r₁ : ℝ) ≤ f₂.radius :=
    ENNReal.ofReal_coe_nnreal ▸ hr₁_lt.le.trans (min_le_right _ _)
  ext n
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (((hasFPowerSeriesOnBall_evalSeries_of_le_radius hr₀_pos hle₁).hasFPowerSeriesAt.congr
      heq).eq_formalMultilinearSeries
      (hasFPowerSeriesOnBall_evalSeries_of_le_radius hr₀_pos hle₂).hasFPowerSeriesAt)) n

private lemma exists_powerSeries_of_analyticOnNhd_ball {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r)) :
    ∃ T : ℂ⟦X⟧, ENNReal.ofReal r ≤ T.radius ∧ Set.EqOn T.evalSeries F (Metric.ball 0 r) := by
  let T : ℂ⟦X⟧ := mk fun k ↦ (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k F 0
  have hT_hasSum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun k ↦ coeff k T * z ^ k) (F z) :=
    fun z hz ↦ (Complex.hasSum_taylorSeries_on_ball hF.differentiableOn hz).congr_fun
      fun k ↦ by simp only [T, coeff_mk, sub_zero, smul_eq_mul]; ring
  have hrad : ENNReal.ofReal r ≤ T.radius := ENNReal.le_of_forall_nnreal_lt fun s hs ↦ by
    have hs_lt : (s : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (by simpa using hs)
    have hlim : Tendsto (fun k ↦ ‖coeff k T * (s : ℂ) ^ k‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hT_hasSum (s : ℂ)
        (by simpa [Metric.mem_ball, dist_zero_right] using hs_lt)).summable.tendsto_atTop_zero.norm
    simpa using le_radius_of_isRestricted ((_root_.PowerSeries.isRestricted_iff' (s : ℝ) T).mpr
      (hlim.congr fun k ↦ by simp [norm_pow]))
  exact ⟨T, hrad, fun z hz ↦ by rw [evalSeries_def, (hT_hasSum z hz).tsum_eq]⟩

private lemma le_radius_and_eqOn_of_analyticOnNhd_eventuallyEq {F : ℂ → ℂ} {f : ℂ⟦X⟧} {r : ℝ}
    (hr : 0 < r) (hf : 0 < f.radius) (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (heq : F =ᶠ[𝓝 0] f.evalSeries) :
    ENNReal.ofReal r ≤ f.radius ∧ Set.EqOn F f.evalSeries (Metric.ball 0 r) := by
  obtain ⟨T, hT_rad, hT_eq⟩ := exists_powerSeries_of_analyticOnNhd_ball hr hF
  have hTf : T = f := powerSeries_eq_of_eventuallyEq_evalSeries
    ((ENNReal.ofReal_pos.mpr hr).trans_le hT_rad) hf
    (EventuallyEq.trans (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun z hz ↦ hT_eq hz)
      heq)
  subst hTf; exact ⟨hT_rad, hT_eq.symm⟩

private lemma eval_zero_prod_one_sub_C_mul_X {q : ℕ} (lam : Fin q → ℂ) :
    (∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X)).eval 0 = 1 := by
  simp [Polynomial.eval_prod]

private lemma natDegree_prod_one_sub_C_mul_X {q : ℕ} {lam : Fin q → ℂ}
    (hlam : ∀ i : Fin q, lam i ≠ 0) :
    (∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X)).natDegree = q := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin q)),
      (1 - Polynomial.C (lam i) * Polynomial.X) ≠ 0 := fun i _ h ↦ by
    have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) h; simp at h0
  rw [Polynomial.natDegree_prod _ _ hne]
  have hdeg : ∀ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X).natDegree = 1 := fun i ↦ by
    have hform : 1 - Polynomial.C (lam i) * Polynomial.X =
        Polynomial.C (-lam i) * Polynomial.X + Polynomial.C 1 := by
      rw [map_neg, neg_mul, sub_eq_add_neg, add_comm, map_one]
    rw [hform, Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr (hlam i))]
  simp [hdeg]

private lemma exists_sorted_list_norm_ge (M : Multiset ℂ) :
    ∃ L : List ℂ, (L : Multiset ℂ) = M ∧ L.Pairwise (fun a b : ℂ ↦ ‖b‖ ≤ ‖a‖) := by
  let r : ℂ → ℂ → Prop := fun a b ↦ ‖b‖ ≤ ‖a‖
  have hr_trans : IsTrans ℂ r := ⟨fun _ _ _ hab hbc ↦ hbc.trans hab⟩
  have hr_total : Std.Total r := ⟨fun a b ↦ le_total ‖b‖ ‖a‖⟩
  let L := M.toList.mergeSort (fun a b ↦ decide (r a b))
  exact ⟨L, (Multiset.coe_eq_coe.mpr (List.mergeSort_perm M.toList _)).trans M.coe_toList,
    List.pairwise_mergeSort' r M.toList⟩

private lemma poleOrderSum_eq_of_witness {g : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    {P₁ P₂ : ℂ[X]} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    {h₁ h₂ : ℂ → ℂ} (hh₁ : AnalyticOnNhd ℂ h₁ (Metric.ball 0 r))
    (hh₂ : AnalyticOnNhd ℂ h₂ (Metric.ball 0 r))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (heq₁ : ∀ z ∈ Metric.ball 0 r₁, P₁.eval z * g.evalSeries z = h₁ z)
    (hr₂ : 0 < r₂)
    (heq₂ : ∀ z ∈ Metric.ball 0 r₂, P₂.eval z * g.evalSeries z = h₂ z) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h₁ w / P₁.eval w) (Metric.ball 0 r) z) 0).toNat) =
    ∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h₂ w / P₂.eval w) (Metric.ball 0 r) z) 0).toNat := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), P₂.eval z * h₁ z = P₁.eval z * h₂ z := by
    refine (eventually_nhdsWithin_of_eventually_nhds (Eventually.mono
      (Metric.ball_mem_nhds 0 (lt_min hr₁ hr₂)) fun z hz ↦ ?_)).frequently
    calc P₂.eval z * h₁ z = P₂.eval z * (P₁.eval z * g.evalSeries z) := by
          rw [heq₁ z (Metric.ball_subset_ball (min_le_left _ _) hz)]
      _ = P₁.eval z * (P₂.eval z * g.evalSeries z) := by ring
      _ = P₁.eval z * h₂ z := by rw [heq₂ z (Metric.ball_subset_ball (min_le_right _ _) hz)]
  have hid : Set.EqOn (fun z ↦ P₂.eval z * h₁ z) (fun z ↦ P₁.eval z * h₂ z) (Metric.ball 0 r) :=
    ((analyticOnNhd_eval_poly P₂ _).mul hh₁).eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_eval_poly P₁ _).mul hh₂)
      (convex_ball 0 r).isPreconnected (Metric.mem_ball_self hr) hfreq
  have hmero₁ : MeromorphicOn (fun w ↦ h₁ w / P₁.eval w) (Metric.ball 0 r) :=
    hh₁.meromorphicOn.div (analyticOnNhd_eval_poly P₁ _).meromorphicOn
  have hmero₂ : MeromorphicOn (fun w ↦ h₂ w / P₂.eval w) (Metric.ball 0 r) :=
    hh₂.meromorphicOn.div (analyticOnNhd_eval_poly P₂ _).meromorphicOn
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hev_eq : (fun w ↦ h₁ w / P₁.eval w) =ᶠ[𝓝[≠] z] fun w ↦ h₂ w / P₂.eval w := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hz),
      eventually_eval_ne_zero_nhdsNE hP₁ z, eventually_eval_ne_zero_nhdsNE hP₂ z] with
      w hw hP₁w hP₂w
    have hidw := hid hw; dsimp only at hidw
    rw [div_eq_div_iff hP₁w hP₂w, mul_comm (h₁ w), hidw, mul_comm]
  rw [hmero₁.divisor_apply hz, hmero₂.divisor_apply hz, meromorphicOrderAt_congr hev_eq]

private lemma support_poleOrder_subset_roots {P : ℂ[X]} (hP : P ≠ 0) {h : ℂ → ℂ} {r r₂ : ℝ}
    [DecidablePred (· ∈ Metric.ball (0 : ℂ) r)]
    (hle : r ≤ r₂) (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r₂))
    (hm : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂)) :
    Metric.ball (0 : ℂ) r ∩ Function.support (fun z ↦
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z) 0).toNat) ⊆
      (P.roots.toFinset.filter (· ∈ Metric.ball (0 : ℂ) r) : Set ℂ) := fun z ⟨hzb, hznz⟩ ↦ by
  have hz2 : z ∈ Metric.ball (0 : ℂ) r₂ := Metric.ball_subset_ball hle hzb
  have hPz : P.eval z = 0 := by
    by_contra hne
    have hnn : 0 ≤ MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z := by
      rw [hm.divisor_apply hz2]
      exact WithTop.untop₀_nonneg.mpr
        (((hh z hz2).div (analyticAt_eval_poly P z) hne).meromorphicOrderAt_nonneg)
    simp only [Function.mem_support, ne_eq] at hznz; omega
  exact Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hPz), hzb⟩)

private lemma poleOrderSum_mono {r₁ r₂ : ℝ} (hle : r₁ ≤ r₂)
    {P : ℂ[X]} (hP : P ≠ 0) {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r₂)) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r₁,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₁) z) 0).toNat) ≤
    ∑ᶠ z ∈ Metric.ball (0 : ℂ) r₂,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z) 0).toNat := by
  classical
  have hmero2 : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) :=
    hh.meromorphicOn.div (analyticOnNhd_eval_poly P _).meromorphicOn
  have hsum_eq : ∀ r ≤ r₂, (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) =
      ∑ z ∈ P.roots.toFinset with z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z) 0).toNat := by
    intro r hr
    have hm_r : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r) :=
      (hh.mono (Metric.ball_subset_ball hr)).meromorphicOn.div
        (analyticOnNhd_eval_poly P _).meromorphicOn
    have hcongr : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) =
        ∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
          (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z) 0).toNat :=
      finsum_mem_congr rfl fun z hz ↦ by
        rw [hm_r.divisor_apply hz, hmero2.divisor_apply (Metric.ball_subset_ball hr hz)]
    rw [hcongr]
    exact finsum_mem_eq_sum_of_subset _ (support_poleOrder_subset_roots hP hr hh hmero2)
      fun z hz ↦ (Finset.mem_filter.mp hz).2
  rw [hsum_eq r₁ hle, hsum_eq r₂ le_rfl]
  exact Finset.sum_le_sum_of_subset fun z hz ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hz).1, Metric.ball_subset_ball hle (Finset.mem_filter.mp hz).2⟩

/-- A complex power series `g : ℂ⟦X⟧` admits a polynomial-cleared meromorphic extension on
`Metric.ball 0 r` with at most `n` poles (counted with multiplicity) if there exist a nonzero
polynomial `P : ℂ[X]`, an analytic function `h : ℂ → ℂ` on `Metric.ball 0 r`, and a radius
`r₀ ∈ (0, r]` with `ENNReal.ofReal r₀ ≤ g.radius` such that `P.eval z * g.evalSeries z = h z` on
`Metric.ball 0 r₀` and the total pole multiplicity of `h / P.eval` on `Metric.ball 0 r` is at
most `n`. -/
def HasMeromorphicBallWitness (g : ℂ⟦X⟧) (r : ℝ) (n : ℕ) : Prop :=
  ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
    (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
      ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) ≤ n

/-- Logical equivalence unfolding `PaperLib.PowerSeries.HasMeromorphicBallWitness`. -/
theorem hasMeromorphicBallWitness_iff {g : ℂ⟦X⟧} {r : ℝ} {n : ℕ} :
    HasMeromorphicBallWitness g r n ↔
      ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
        (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
          (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w)
            (Metric.ball 0 r) z) 0).toNat) ≤ n :=
  Iff.rfl

/-- A meromorphic ball witness restricts to any smaller positive concentric disc and any larger
pole-count bound. -/
theorem HasMeromorphicBallWitness.mono {g : ℂ⟦X⟧} {r₁ r₂ : ℝ} {n₁ n₂ : ℕ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hn : n₁ ≤ n₂) (hg : HasMeromorphicBallWitness g r₂ n₁) :
    HasMeromorphicBallWitness g r₁ n₂ := by
  obtain ⟨P, hP, h, hh, ⟨r₀, hr₀, _, hr₀rad, heq⟩, hcnt⟩ := hg
  refine ⟨P, hP, h, hh.mono (Metric.ball_subset_ball hr),
    ⟨min r₀ r₁, lt_min hr₀ hr₁, min_le_right _ _,
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr₀rad,
      fun z hz ↦ heq z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩,
    (poleOrderSum_mono hr hP hh).trans (hcnt.trans hn)⟩

/-- Every `HasMeromorphicBallWitness g r n` yields a canonical meromorphic normal-form extension
`f : ℂ → ℂ` on `Metric.ball 0 r` that agrees with `g.evalSeries` on a positive disc around `0`,
has finitely many poles in `Metric.ball 0 r`, and has total pole multiplicity at most `n`. -/
theorem HasMeromorphicBallWitness.exists_meromorphicOn {g : ℂ⟦X⟧} {r : ℝ} {n : ℕ}
    (hg : HasMeromorphicBallWitness g r n) :
    ∃ f : ℂ → ℂ, MeromorphicOn f (Metric.ball 0 r) ∧
      (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
        Set.EqOn f g.evalSeries (Metric.ball 0 r₀)) ∧
      (Metric.ball (0 : ℂ) r ∩ Function.support (fun z ↦
        (-min (MeromorphicOn.divisor f (Metric.ball 0 r) z) 0).toNat)).Finite ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor f (Metric.ball 0 r) z) 0).toNat) ≤ n := by
  classical
  obtain ⟨P, hP, h, hh, ⟨r₀, hr₀, hr₀r, hr₀rad, heq⟩, hcnt⟩ := hg
  let qfn : ℂ → ℂ := fun w ↦ h w / P.eval w
  have hmero : MeromorphicOn qfn (Metric.ball 0 r) :=
    hh.meromorphicOn.div (analyticOnNhd_eval_poly P _).meromorphicOn
  let f : ℂ → ℂ := toMeromorphicNFOn qfn (Metric.ball 0 r)
  have hdiv_eq : MeromorphicOn.divisor f (Metric.ball 0 r) =
      MeromorphicOn.divisor qfn (Metric.ball 0 r) :=
    MeromorphicOn.divisor_of_toMeromorphicNFOn hmero
  have hg_an : AnalyticOnNhd ℂ g.evalSeries (Metric.ball 0 r₀) :=
    analyticOnNhd_evalSeries_of_le_radius hr₀ hr₀rad
  have hf_nf0 : MeromorphicNFOn f (Metric.ball 0 r₀) := fun z hz ↦
    (meromorphicNFOn_toMeromorphicNFOn qfn (Metric.ball 0 r)) (Metric.ball_subset_ball hr₀r hz)
  have hf_ev_all : ∀ z ∈ Metric.ball (0 : ℂ) r₀, f =ᶠ[𝓝[≠] z] g.evalSeries := fun z hz ↦ by
    have hq_ev : qfn =ᶠ[𝓝[≠] z] g.evalSeries := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hz),
        eventually_eval_ne_zero_nhdsNE hP z] with w hw hPw
      dsimp only [qfn]; rw [← heq w hw, mul_div_cancel_left₀ _ hPw]
    exact (hmero.toMeromorphicNFOn_eq_self_on_nhdsNE (Metric.ball_subset_ball hr₀r hz)).trans hq_ev
  have hf_an0 : AnalyticOnNhd ℂ f (Metric.ball 0 r₀) := by
    refine hf_nf0.divisor_nonneg_iff_analyticOnNhd.mp fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0 : ℂ) r₀
    · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
        hf_nf0.meromorphicOn.divisor_apply hz, WithTop.untop₀_nonneg,
        meromorphicOrderAt_congr (hf_ev_all z hz)]
      exact (hg_an z hz).meromorphicOrderAt_nonneg
    · simp [hz]
  have hf_eq : Set.EqOn f g.evalSeries (Metric.ball 0 r₀) := fun z hz ↦
    (((hf_an0 z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hg_an z hz).continuousAt).mp (hf_ev_all z hz)).eq_of_nhds
  refine ⟨f, (meromorphicNFOn_toMeromorphicNFOn qfn (Metric.ball 0 r)).meromorphicOn,
    ⟨r₀, hr₀, hr₀r, hr₀rad, hf_eq⟩, ?_, hdiv_eq ▸ hcnt⟩
  rw [hdiv_eq]
  exact (P.roots.toFinset.filter (· ∈ Metric.ball (0 : ℂ) r)).finite_toSet.subset
    (support_poleOrder_subset_roots hP le_rfl hh hmero)

private lemma max_poleCount_on_ball {g : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hm_lt : ∀ r : ℝ, 0 < r → r < R → HasMeromorphicBallWitness g r n) :
    ∃ q : ℕ, q ≤ n ∧ ∃ rstar : ℝ, 0 < rstar ∧ rstar < R ∧
      (∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 rstar) ∧
        (∃ r₀ > 0, r₀ ≤ rstar ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) rstar,
          (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w)
            (Metric.ball 0 rstar) z) 0).toNat) = q) ∧
      (∀ r : ℝ, 0 < r → r < R →
        ∀ {P : ℂ[X]}, P ≠ 0 → ∀ {h : ℂ → ℂ}, AnalyticOnNhd ℂ h (Metric.ball 0 r) →
          ∀ {r₀ : ℝ}, 0 < r₀ → r₀ ≤ r → ENNReal.ofReal r₀ ≤ g.radius →
          (∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) →
          (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
            (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w)
              (Metric.ball 0 r) z) 0).toNat) ≤ q) := by
  classical
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ (P : ℂ[X]), P ≠ 0 ∧ ∃ (h : ℂ → ℂ),
      AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧ (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) = k
  have hS_ne : S.Nonempty := by
    obtain ⟨P, hP, h, hh, hwit, hcnt⟩ := hm_lt (R / 2) (half_pos hR) (half_lt_self hR)
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcnt),
      R / 2, half_pos hR, half_lt_self hR, P, hP, h, hh, hwit, rfl⟩⟩
  let q := S.max' hS_ne
  obtain ⟨hq_mem, rstar, hrstar0, hrstarR, Pstar, hPstar, hstar, hhstar, hwitstar, hqstar⟩ :=
    Finset.mem_filter.mp (S.max'_mem hS_ne)
  refine ⟨q, Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_mem), rstar, hrstar0, hrstarR,
    ⟨Pstar, hPstar, hstar, hhstar, hwitstar, hqstar⟩,
    fun r hr0 hrR P hP h hh r₀ hr₀ hr₀r hr₀rad heq ↦ ?_⟩
  obtain ⟨P', hP', h', hh', ⟨r₀', hr₀', _, _, heq'⟩, hcnt'⟩ := hm_lt r hr0 hrR
  have hsum_eq := poleOrderSum_eq_of_witness hr0 hP hP' hh hh' hr₀ heq hr₀' heq'
  have hk_le : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) ≤
      n := hsum_eq.symm ▸ hcnt'
  exact S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le),
    r, hr0, hrR, P, hP, h, hh, ⟨r₀, hr₀, hr₀r, hr₀rad, heq⟩, rfl⟩)

private lemma ord_sum_eq_of_isMeromorphicOnBall {r : ℝ}
    [DecidablePred (· ∈ Metric.ball (0 : ℂ) r)]
    {P : ℂ[X]} (hP : P ≠ 0) {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r))
    {q : ℕ}
    (hq : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) =
        q) :
    let f := fun w ↦ h w / P.eval w
    let ord := fun z ↦ (-min (MeromorphicOn.divisor f (Metric.ball 0 r) z) 0).toNat
    let S := P.roots.toFinset.filter fun z ↦ z ∈ Metric.ball (0 : ℂ) r ∧ 0 < ord z
    ∑ z ∈ S, ord z = q := by
  classical
  intro f ord S
  have hmero : MeromorphicOn f (Metric.ball 0 r) :=
    hh.meromorphicOn.div (analyticOnNhd_eval_poly P _).meromorphicOn
  have hsupp : Metric.ball (0 : ℂ) r ∩ Function.support ord ⊆ (S : Set ℂ) := fun z ⟨hzb, hznz⟩ ↦
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp
      (support_poleOrder_subset_roots hP le_rfl hh hmero ⟨hzb, hznz⟩))
    Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hmem.1, hmem.2, Nat.pos_of_ne_zero (by simpa [Function.mem_support] using hznz)⟩)
  rw [← hq]
  exact (finsum_mem_eq_sum_of_subset _ hsupp fun z hz ↦ (Finset.mem_filter.mp hz).2.1).symm

private lemma analyticOrderAt_eval_poly_eq_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) (u : ℂ) :
    meromorphicOrderAt P.eval u = (P.rootMultiplicity u : ℤ) := by
  rw [(analyticAt_eval_poly P u).meromorphicOrderAt_eq, analyticOrderAt_eval_poly hP u]
  rfl

private lemma meromorphic_mul_poly_analyticOnNhd {g : ℂ⟦X⟧} {r₀ r : ℝ} (hr₀ : 0 < r₀)
    (hr₀r : r₀ ≤ r) (hg_rad : 0 < g.radius)
    {P₀ Pr : ℂ[X]} (hP₀ : P₀ ≠ 0) (hPr : Pr ≠ 0)
    {h₀ hr_fn : ℂ → ℂ} (hh₀ : AnalyticOnNhd ℂ h₀ (Metric.ball 0 r₀))
    (hhr : AnalyticOnNhd ℂ hr_fn (Metric.ball 0 r))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (heq₀ : ∀ z ∈ Metric.ball 0 r₁, P₀.eval z * g.evalSeries z = h₀ z)
    (hr₂ : 0 < r₂)
    (heqr : ∀ z ∈ Metric.ball 0 r₂, Pr.eval z * g.evalSeries z = hr_fn z)
    {q : ℕ}
    (hqr : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ hr_fn w / Pr.eval w)
        (Metric.ball 0 r) z) 0).toNat) = q)
    {S₀ : Finset ℂ} {ord : ℂ → ℕ} {B : ℂ[X]}
    (hS₀_sub : (S₀ : Set ℂ) ⊆ Metric.ball 0 r₀)
    (hS₀_ord : ∀ u ∈ S₀, 0 < ord u ∧
      meromorphicOrderAt (fun w ↦ h₀ w / P₀.eval w) u = -(ord u : ℤ))
    (hsum : ∑ u ∈ S₀, ord u = q)
    (hB_ord : ∀ u ∈ S₀, meromorphicOrderAt B.eval u = (ord u : ℤ)) :
    let f_r := fun w ↦ hr_fn w / Pr.eval w
    let F := toMeromorphicNFOn (fun w ↦ B.eval w * f_r w) (Metric.ball 0 r)
    AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧
      F =ᶠ[𝓝 0] ((B : ℂ⟦X⟧) * g).evalSeries ∧
      (∀ u ∈ S₀, meromorphicOrderAt F u = 0) := by
  classical
  intro f_r F
  let f₀ : ℂ → ℂ := fun w ↦ h₀ w / P₀.eval w
  have hid :
      Set.EqOn (fun z ↦ Pr.eval z * h₀ z) (fun z ↦ P₀.eval z * hr_fn z) (Metric.ball 0 r₀) := by
    have hfreq : ∃ᶠ z in 𝓝[≠] 0, Pr.eval z * h₀ z = P₀.eval z * hr_fn z := by
      refine (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem
        (Metric.ball_mem_nhds 0 (lt_min hr₁ hr₂)) fun z hz ↦ ?_)).frequently
      calc
        Pr.eval z * h₀ z = Pr.eval z * (P₀.eval z * g.evalSeries z) := by
          rw [heq₀ z (Metric.ball_subset_ball (min_le_left _ _) hz)]
        _ = P₀.eval z * (Pr.eval z * g.evalSeries z) := by ring
        _ = P₀.eval z * hr_fn z := by
          rw [heqr z (Metric.ball_subset_ball (min_le_right _ _) hz)]
    exact ((analyticOnNhd_eval_poly Pr _).mul hh₀).eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_eval_poly P₀ _).mul (hhr.mono (Metric.ball_subset_ball hr₀r)))
      (convex_ball 0 r₀).isPreconnected (Metric.mem_ball_self hr₀) hfreq
  have heq_f : ∀ z ∈ Metric.ball (0 : ℂ) r₀, f_r =ᶠ[𝓝[≠] z] f₀ := fun z hz ↦ by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hz),
      eventually_eval_ne_zero_nhdsNE hP₀ z, eventually_eval_ne_zero_nhdsNE hPr z] with
      w hw hP₀w hPrw
    have hidw := hid hw; dsimp only at hidw
    rw [div_eq_div_iff hPrw hP₀w, mul_comm (hr_fn w), ← hidw, mul_comm]
  have hmero_r : MeromorphicOn f_r (Metric.ball 0 r) :=
    hhr.meromorphicOn.div (analyticOnNhd_eval_poly Pr _).meromorphicOn
  have hmero_prod : MeromorphicOn (fun w ↦ B.eval w * f_r w) (Metric.ball 0 r) :=
    (analyticOnNhd_eval_poly B _).meromorphicOn.mul hmero_r
  have hpole_eq_S₀ : ∀ u ∈ S₀,
      (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) u) 0).toNat = ord u := fun u hu ↦ by
    have hub : u ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hr₀r (hS₀_sub hu)
    rw [hmero_r.divisor_apply hub, meromorphicOrderAt_congr (heq_f u (hS₀_sub hu)),
      (hS₀_ord u hu).2,
      show (-(ord u : ℤ) : WithTop ℤ) = ((-(ord u : ℤ) : ℤ) : WithTop ℤ) from rfl,
      WithTop.untop₀_coe]
    omega
  have hS₀_r : (S₀ : Set ℂ) ⊆ Metric.ball (0 : ℂ) r := hS₀_sub.trans (Metric.ball_subset_ball hr₀r)
  have hfin_supp : (Metric.ball (0 : ℂ) r ∩ Function.support (fun z ↦
      (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) z) 0).toNat)).Finite :=
    (Pr.roots.toFinset.filter (· ∈ Metric.ball (0 : ℂ) r)).finite_toSet.subset
      (support_poleOrder_subset_roots hPr le_rfl hhr hmero_r)
  have hord_zero_outside : ∀ z ∈ Metric.ball (0 : ℂ) r, z ∉ S₀ →
      0 ≤ meromorphicOrderAt f_r z := by
    intro z hzb hz_not; by_contra hneg; push Not at hneg
    have hnz : (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) z) 0).toNat ≠ 0 := by
      rw [hmero_r.divisor_apply hzb]
      cases hord : meromorphicOrderAt f_r z with
      | top => rw [hord] at hneg; exact absurd hneg (not_lt.mpr le_top)
      | coe k =>
        rw [hord] at hneg; have hk : k < 0 := by exact_mod_cast hneg
        simp only [WithTop.untop₀_coe]; omega
    let T : Finset ℂ := insert z (hfin_supp.toFinset ∪ S₀)
    have hsum_T : ∑ w ∈ T, (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) w) 0).toNat = q := by
      rw [← hqr]
      refine (finsum_mem_eq_sum_of_subset _ (fun w ⟨hwb, hwn⟩ ↦ Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (hfin_supp.mem_toFinset.mpr ⟨hwb, hwn⟩)))) fun w hw ↦ ?_).symm
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hzb
      · rcases Finset.mem_union.mp hw' with hw1 | hw2
        · exact (hfin_supp.mem_toFinset.mp hw1).1
        · exact hS₀_r hw2
    have hsub : insert z S₀ ⊆ T := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw')
    have hge_q : q + (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) z) 0).toNat ≤ q := calc
      q + (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) z) 0).toNat
          = (∑ u ∈ S₀, (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) u) 0).toNat) +
              (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) z) 0).toNat := by
        rw [← hsum, Finset.sum_congr rfl hpole_eq_S₀]
      _ = ∑ w ∈ insert z S₀, (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) w) 0).toNat := by
        rw [Finset.sum_insert hz_not, add_comm]
      _ ≤ ∑ w ∈ T, (-min (MeromorphicOn.divisor f_r (Metric.ball 0 r) w) 0).toNat :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      _ = q := hsum_T
    omega
  have hord_prod_nonneg : ∀ z ∈ Metric.ball (0 : ℂ) r,
      0 ≤ meromorphicOrderAt (fun w ↦ B.eval w * f_r w) z := fun z hzb ↦ by
    rw [show (fun w ↦ B.eval w * f_r w) = B.eval * f_r from rfl,
      meromorphicOrderAt_mul (analyticAt_eval_poly B z).meromorphicAt (hmero_r z hzb)]
    by_cases hzS : z ∈ S₀
    · rw [hB_ord z hzS, meromorphicOrderAt_congr (heq_f z (hS₀_sub hzS)), (hS₀_ord z hzS).2]
      norm_cast; simp
    · exact add_nonneg (analyticAt_eval_poly B z).meromorphicOrderAt_nonneg
        (hord_zero_outside z hzb hzS)
  have hdiv_nn : 0 ≤ MeromorphicOn.divisor F (Metric.ball 0 r) := by
    rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hmero_prod]
    intro z; by_cases hz : z ∈ Metric.ball (0 : ℂ) r
    · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
        hmero_prod.divisor_apply hz, WithTop.untop₀_nonneg]
      exact hord_prod_nonneg z hz
    · simp [hz]
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 r) :=
    (meromorphicNFOn_toMeromorphicNFOn _ (Metric.ball 0 r)).divisor_nonneg_iff_analyticOnNhd.mp
      hdiv_nn
  have hBg_rad : 0 < ((B : ℂ⟦X⟧) * g).radius :=
    lt_of_lt_of_le (by simp [hg_rad]) (min_radius_le_radius_mul (B : ℂ⟦X⟧) g)
  obtain ⟨r_sm, hr_sm_pos, hr_sm_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min (ENNReal.ofReal_pos.mpr hr₂) (lt_min hBg_rad hg_rad))
  have hr_sm_r2 : (r_sm : ℝ) ≤ r₂ := ((ENNReal.ofReal_lt_ofReal_iff hr₂).mp
    (by simpa using hr_sm_lt.trans_le (min_le_left _ _))).le
  have hr_sm_pos' : 0 < (r_sm : ℝ) := NNReal.coe_pos.mpr (by simpa using hr_sm_pos)
  have hg_disc : g.OnOpenDisc (r_sm : ℝ) :=
    (isRestricted_of_lt_radius
      (by simpa using hr_sm_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).onOpenDisc
  have hBg_an0 : AnalyticAt ℂ ((B : ℂ⟦X⟧) * g).evalSeries 0 :=
    (analyticOnNhd_evalSeries_of_le_radius hr_sm_pos' (by
      simpa using (hr_sm_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le))
      0 (Metric.mem_ball_self hr_sm_pos')
  have hF_nhds0 : F =ᶠ[𝓝 0] ((B : ℂ⟦X⟧) * g).evalSeries :=
    ((hF_an 0 (Metric.mem_ball_self (hr₀.trans_le hr₀r))).continuousAt
      |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hBg_an0.continuousAt).mp <|
    (hmero_prod.toMeromorphicNFOn_eq_self_on_nhdsNE
      (Metric.mem_ball_self (hr₀.trans_le hr₀r))).trans <| by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Metric.ball_mem_nhds 0 hr_sm_pos'), eventually_eval_ne_zero_nhdsNE hPr 0] with w hw hPrw
      have hw_norm : ‖w‖ < (r_sm : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have heval := (onOpenDisc_coe_poly B (r_sm : ℝ)).evalSeries_mul hg_disc hw_norm
      rw [evalSeries_coe] at heval; dsimp only [f_r]
      rw [heval, ← heqr w (Metric.ball_subset_ball hr_sm_r2 hw)]; field_simp [hPrw]
  refine ⟨hF_an, hF_nhds0, fun u hu ↦ ?_⟩
  rw [meromorphicOrderAt_toMeromorphicNFOn hmero_prod (hS₀_r hu),
    show (fun w ↦ B.eval w * f_r w) = B.eval * f_r from rfl,
    meromorphicOrderAt_mul (analyticAt_eval_poly B u).meromorphicAt (hmero_r u (hS₀_r hu)),
    hB_ord u hu, meromorphicOrderAt_congr (heq_f u (hS₀_sub hu)), (hS₀_ord u hu).2]; norm_cast; simp

private lemma isCoprime_prod_one_sub_C_mul_X {A : ℂ[X]} {S₀ : Finset ℂ} {ord : ℂ → ℕ}
    (hS₀_ne0 : ∀ u ∈ S₀, (u : ℂ) ≠ 0) (hA : ∀ u ∈ S₀, A.eval u ≠ 0) :
    IsCoprime A (∏ u ∈ S₀, (1 - Polynomial.C u⁻¹ * Polynomial.X) ^ ord u) := by
  refine IsCoprime.prod_right fun u hu ↦ IsCoprime.pow_right ?_
  have heq : 1 - Polynomial.C u⁻¹ * Polynomial.X =
      Polynomial.C (-u⁻¹) * (Polynomial.X - Polynomial.C u) := by
    rw [map_neg, neg_mul, mul_sub, ← map_mul, inv_mul_cancel₀ (hS₀_ne0 u hu), map_one]; ring
  rw [heq]
  have hunit : IsCoprime A (Polynomial.C (-u⁻¹)) := ⟨0, Polynomial.C (-u), by
    rw [zero_mul, zero_add, ← map_mul, neg_mul_neg, mul_inv_cancel₀ (hS₀_ne0 u hu), map_one]⟩
  have hlin : IsCoprime A (Polynomial.X - Polynomial.C u) := by
    have hdiv := Polynomial.modByMonic_add_div A (Polynomial.X - Polynomial.C u)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
    refine ⟨Polynomial.C (A.eval u)⁻¹,
      -(Polynomial.C (A.eval u)⁻¹ * (A /ₘ (Polynomial.X - Polynomial.C u))), ?_⟩
    have hsub : A - (Polynomial.X - Polynomial.C u) * (A /ₘ (Polynomial.X - Polynomial.C u)) =
        Polynomial.C (A.eval u) := by linear_combination -hdiv
    calc
      _ = Polynomial.C (A.eval u)⁻¹ *
            (A - (Polynomial.X - Polynomial.C u) * (A /ₘ (Polynomial.X - Polynomial.C u))) := by
        ring
      _ = 1 := by rw [hsub, ← map_mul, inv_mul_cancel₀ (hA u hu), map_one]
  exact hunit.mul_right hlin

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ} {j : ℕ}
    (hf : ∀ i ∈ s, ContDiffAt ℂ j (f i) z) :
    iteratedDeriv j (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, iteratedDeriv j (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfun : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w :=
      funext fun w ↦ Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add (hf a (Finset.mem_insert_self a t))
      (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Meromorphic polynomial splitting**: if `g : ℂ⟦X⟧` has `0 < g.radius`, admits a meromorphic
witness with at most `n` poles on every `Metric.ball 0 r` (`0 < r < R`, for a threshold `R > 0`),
and admits no such witness on `Metric.ball 0 R'` for any `R' > R`, then `g` splits as
`g = A * B⁻¹ + h` where `B = ∏ i : Fin q, (1 - C (lam i) * X)` (`q ≤ n`, `R⁻¹ < ‖lam i‖`,
`‖lam i‖` antitone), `IsCoprime A B`, `deg A < q` (or `q = 0 ∧ A = 0`),
`ENNReal.ofReal R ≤ h.radius`, `((B : ℂ⟦X⟧) * h).radius = ENNReal.ofReal R`, and `h.evalSeries`
is analytic on `Metric.ball 0 R`. -/
theorem exists_meromorphic_poly_splitting {g : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hg_rad : 0 < g.radius)
    (hm_lt : ∀ r : ℝ, 0 < r → r < R → HasMeromorphicBallWitness g r n)
    (hm_gt : ∀ R' : ℝ, R < R' → ¬ HasMeromorphicBallWitness g R' n) :
    ∃ (q : ℕ) (lam : Fin q → ℂ) (A B : ℂ[X]) (h : ℂ⟦X⟧),
      q ≤ n ∧
      (∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖) ∧
      (∀ i : Fin q, R⁻¹ < ‖lam i‖) ∧
      B = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X) ∧
      B.eval 0 = 1 ∧
      B.natDegree = q ∧
      ((q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q)) ∧
      IsCoprime A B ∧
      g = (A : ℂ⟦X⟧) * (B : ℂ⟦X⟧)⁻¹ + h ∧
      ENNReal.ofReal R ≤ h.radius ∧
      (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧) ∧
      ((B : ℂ⟦X⟧) * h).radius = ENNReal.ofReal R ∧
      AnalyticOnNhd ℂ h.evalSeries (Metric.ball 0 R) := by
  classical
  obtain ⟨q, hqn, rstar, hrstar0, hrstarR, ⟨Pstar, hPstar, hstar, hhstar,
    ⟨r₁star, hr₁star, _, _, heqstar⟩, hqstar⟩, hmax_q⟩ := max_poleCount_on_ball hR hm_lt
  let r₀ : ℝ := (rstar + R) / 2
  have hrstar_lt_r₀ : rstar < r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := hrstar0.trans hrstar_lt_r₀
  have hr₀_ltR : r₀ < R := by dsimp [r₀]; linarith
  obtain ⟨P₀, hP₀, h₀, hh₀, ⟨r₁, hr₁, hr₁r₀, hr₁rad, heq₀⟩, _⟩ := hm_lt r₀ hr₀_pos hr₀_ltR
  have hqr₀ : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r₀,
      (-min (MeromorphicOn.divisor (fun w ↦ h₀ w / P₀.eval w) (Metric.ball 0 r₀) z) 0).toNat) =
        q := by
    refine le_antisymm (hmax_q r₀ hr₀_pos hr₀_ltR hP₀ hh₀ hr₁ hr₁r₀ hr₁rad heq₀) ?_
    have heq_rstar : (∑ᶠ z ∈ Metric.ball (0 : ℂ) rstar,
        (-min (MeromorphicOn.divisor (fun w ↦ h₀ w / P₀.eval w)
          (Metric.ball 0 rstar) z) 0).toNat) = q := by
      rw [poleOrderSum_eq_of_witness hrstar0 hP₀ hPstar
          (hh₀.mono (Metric.ball_subset_ball hrstar_lt_r₀.le)) hhstar
          (lt_min hr₁ hrstar0) (fun z hz ↦ heq₀ z (Metric.ball_subset_ball (min_le_left _ _) hz))
          hr₁star heqstar, hqstar]
    exact heq_rstar ▸ poleOrderSum_mono hrstar_lt_r₀.le hP₀ hh₀
  let f₀ : ℂ → ℂ := fun w ↦ h₀ w / P₀.eval w
  let ord : ℂ → ℕ := fun z ↦ (-min (MeromorphicOn.divisor f₀ (Metric.ball 0 r₀) z) 0).toNat
  let S₀ : Finset ℂ := P₀.roots.toFinset.filter fun z ↦ z ∈ Metric.ball (0 : ℂ) r₀ ∧ 0 < ord z
  have hsum_q : ∑ u ∈ S₀, ord u = q := by
    convert ord_sum_eq_of_isMeromorphicOnBall hP₀ hh₀ hqr₀
  have hS₀_sub : (S₀ : Set ℂ) ⊆ Metric.ball 0 r₀ := fun u hu ↦
    (Finset.mem_filter.mp hu).2.1
  have hmero₀ : MeromorphicOn f₀ (Metric.ball 0 r₀) :=
    hh₀.meromorphicOn.div (analyticOnNhd_eval_poly P₀ _).meromorphicOn
  have hS₀_ord : ∀ u ∈ S₀, 0 < ord u ∧ meromorphicOrderAt f₀ u = -(ord u : ℤ) := by
    intro u hu
    have hpos_ord : 0 < ord u := (Finset.mem_filter.mp hu).2.2
    have hub : u ∈ Metric.ball (0 : ℂ) r₀ := hS₀_sub hu
    refine ⟨hpos_ord, ?_⟩
    rw [show ord u = (-min (MeromorphicOn.divisor f₀ (Metric.ball 0 r₀) u) 0).toNat from rfl,
      hmero₀.divisor_apply hub] at hpos_ord ⊢
    cases hmf : meromorphicOrderAt f₀ u with
    | top => rw [hmf] at hpos_ord; simp at hpos_ord
    | coe k =>
      rw [hmf, WithTop.untop₀_coe] at hpos_ord
      rw [WithTop.untop₀_coe]
      have hk_neg : k < 0 := by omega
      rw [min_eq_left hk_neg.le]
      exact_mod_cast (show (-(-k).toNat : ℤ) = k by omega).symm
  have h0_not_S₀ : (0 : ℂ) ∉ S₀ := by
    intro h0
    have h0_an : AnalyticAt ℂ g.evalSeries 0 :=
      (analyticOnNhd_evalSeries_of_le_radius hr₁ hr₁rad) 0 (Metric.mem_ball_self hr₁)
    have hf₀_g : f₀ =ᶠ[𝓝[≠] (0 : ℂ)] g.evalSeries := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 hr₁),
        eventually_eval_ne_zero_nhdsNE hP₀ 0] with w hw hPw
      dsimp [f₀]
      rw [← heq₀ w hw, mul_div_cancel_left₀ _ hPw]
    have hnn := (meromorphicOrderAt_congr hf₀_g).symm ▸ h0_an.meromorphicOrderAt_nonneg
    rw [(hS₀_ord 0 h0).2] at hnn
    have : 0 ≤ -(ord 0 : ℤ) := by exact_mod_cast hnn
    have := (hS₀_ord 0 h0).1
    omega
  have hS₀_ne0 : ∀ u ∈ S₀, u ≠ 0 := fun u hu h0 ↦ h0_not_S₀ (h0 ▸ hu)
  have hS₀_ltR : ∀ u ∈ S₀, ‖u‖ < R := fun u hu ↦
    (by simpa [Metric.mem_ball, dist_zero_right] using hS₀_sub hu : ‖u‖ < r₀).trans hr₀_ltR
  let B₀ : ℂ[X] := ∏ u ∈ S₀, (1 - Polynomial.C u⁻¹ * Polynomial.X) ^ ord u
  let M : Multiset ℂ := ∑ u ∈ S₀, Multiset.replicate (ord u) u⁻¹
  have hM_card : M.card = q := by
    simp only [M, Multiset.card_sum, Multiset.card_replicate, hsum_q]
  obtain ⟨L, hL_mult, hL_sorted⟩ := exists_sorted_list_norm_ge M
  have hL_len : L.length = q := by
    rw [← Multiset.coe_card L, hL_mult, hM_card]
  let lam : Fin q → ℂ := fun i ↦ L[i.1]'(hL_len ▸ i.2)
  have hlam_anti : ∀ i j : Fin q, i ≤ j → ‖lam j‖ ≤ ‖lam i‖ := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hL_sorted) i.1 j.1 (hL_len ▸ i.2) (hL_len ▸ j.2) hlt
  have hlam_gtR : ∀ i : Fin q, R⁻¹ < ‖lam i‖ := fun i ↦ by
    have hmem : lam i ∈ M := by
      rw [← hL_mult, Multiset.mem_coe]
      exact List.getElem_mem (hL_len ▸ i.2)
    obtain ⟨u, hu, hrep⟩ := Multiset.mem_sum.mp hmem
    rw [Multiset.eq_of_mem_replicate hrep, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.mpr (hS₀_ne0 u hu)) (hS₀_ltR u hu)
  have hB₀_eq : B₀ = ∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X) := by
    have hfin_prod : ∀ (k : ℕ) (xs : List ℂ) (hk : xs.length = k),
        (∏ i : Fin k, (1 - Polynomial.C (xs[i.1]'(hk ▸ i.2)) * Polynomial.X)) =
          (xs.map fun m ↦ 1 - Polynomial.C m * Polynomial.X).prod := by
      intro k; induction k with
      | zero => intro xs hk; cases xs with | nil => simp | cons _ _ => simp at hk
      | succ k ih =>
        intro xs hk; cases xs with
        | nil => simp at hk
        | cons x xs' =>
          rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, ← ih xs' (Nat.succ.inj hk)]; rfl
    have h1 : (∏ i : Fin q, (1 - Polynomial.C (lam i) * Polynomial.X)) =
        (L.map fun m ↦ 1 - Polynomial.C m * Polynomial.X).prod := hfin_prod q L hL_len
    have h2 : (Multiset.map (fun m ↦ 1 - Polynomial.C m * Polynomial.X) M).prod = B₀ := by
      dsimp [M, B₀]; induction S₀ using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
          Multiset.prod_replicate, Finset.prod_insert ha, ih]
    rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe, hL_mult, h2]
  have hB₀_eval0 : B₀.eval 0 = 1 := hB₀_eq ▸ eval_zero_prod_one_sub_C_mul_X lam
  have hB₀_deg : B₀.natDegree = q := hB₀_eq ▸ natDegree_prod_one_sub_C_mul_X
    fun i h ↦ by
      have := (inv_pos.mpr hR).trans (hlam_gtR i)
      rw [h, norm_zero] at this
      linarith
  have hB₀_ne : B₀ ≠ 0 := fun h ↦ by
    have := hB₀_eval0; rw [h, Polynomial.eval_zero] at this; norm_num at this
  have hB₀_ord : ∀ u ∈ S₀, meromorphicOrderAt B₀.eval u = (ord u : ℤ) := fun u hu ↦ by
    rw [analyticOrderAt_eval_poly_eq_rootMultiplicity B₀ hB₀_ne u]
    have hsplit : B₀ = (1 - Polynomial.C u⁻¹ * Polynomial.X) ^ ord u *
        ∏ v ∈ S₀.erase u, (1 - Polynomial.C v⁻¹ * Polynomial.X) ^ ord v :=
      (Finset.mul_prod_erase S₀ (fun v ↦ (1 - Polynomial.C v⁻¹ * Polynomial.X) ^ ord v) hu).symm
    have hfac1 : (1 - Polynomial.C u⁻¹ * Polynomial.X) ^ ord u =
        Polynomial.C ((-u⁻¹) ^ ord u) * (Polynomial.X - Polynomial.C u) ^ ord u := by
      rw [map_pow, ← mul_pow]; congr 1
      rw [map_neg, neg_mul, mul_sub, ← map_mul, inv_mul_cancel₀ (hS₀_ne0 u hu), map_one]; ring
    have hrest_ne : (Polynomial.C ((-u⁻¹) ^ ord u) *
        ∏ v ∈ S₀.erase u, (1 - Polynomial.C v⁻¹ * Polynomial.X) ^ ord v).eval u ≠ 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, mul_ne_zero_iff]
      refine ⟨pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero (hS₀_ne0 u hu))),
        Finset.prod_ne_zero_iff.mpr fun v hv ↦ pow_ne_zero _ ?_⟩
      intro h0
      have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
      have huv1 : v⁻¹ * u = 1 := sub_eq_zero.mp h0 |>.symm
      have hv0 : v ≠ 0 := hS₀_ne0 v (Finset.mem_erase.mp hv).2
      exact hv_ne ((inv_mul_eq_one₀ hv0).mp huv1)
    have hB_prod : B₀ = (Polynomial.X - Polynomial.C u) ^ ord u *
        (Polynomial.C ((-u⁻¹) ^ ord u) *
          ∏ v ∈ S₀.erase u, (1 - Polynomial.C v⁻¹ * Polynomial.X) ^ ord v) := by
      rw [hsplit, hfac1]; ring
    have hrm_rest : (Polynomial.C ((-u⁻¹) ^ ord u) *
        ∏ v ∈ S₀.erase u, (1 - Polynomial.C v⁻¹ * Polynomial.X) ^ ord v).rootMultiplicity u = 0 :=
      Polynomial.rootMultiplicity_eq_zero hrest_ne
    have hne_rest : (Polynomial.C ((-u⁻¹) ^ ord u) *
        ∏ v ∈ S₀.erase u, (1 - Polynomial.C v⁻¹ * Polynomial.X) ^ ord v) ≠ 0 :=
      fun h ↦ hrest_ne (by rw [h, Polynomial.eval_zero])
    rw [hB_prod, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _
      (Polynomial.X_sub_C_ne_zero u)) hne_rest), hrm_rest, add_zero,
      Polynomial.rootMultiplicity_X_sub_C_pow]
  -- Prove `(B₀ : ℂ⟦X⟧) * g` has radius ≥ R and is nonzero at all `u ∈ S₀`.
  let G_ser : ℂ⟦X⟧ := (B₀ : ℂ⟦X⟧) * g
  have hG_an_and_ne : ∀ r : ℝ, r₀ ≤ r → r < R →
      ENNReal.ofReal r ≤ G_ser.radius ∧ (∀ u ∈ S₀, G_ser.evalSeries u ≠ 0) := by
    intro r hr₀r hrR
    have hr_pos : 0 < r := hr₀_pos.trans_le hr₀r
    obtain ⟨Pr, hPr, hr_fn, hhr, ⟨r₂, hr₂, hr₂r, hr₂rad, heqr⟩, _⟩ := hm_lt r hr_pos hrR
    have hqr : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ hr_fn w / Pr.eval w)
          (Metric.ball 0 r) z) 0).toNat) = q := by
      refine le_antisymm (hmax_q r hr_pos hrR hPr hhr hr₂ hr₂r hr₂rad heqr) ?_
      have heq_r₀ : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r₀,
          (-min (MeromorphicOn.divisor (fun w ↦ hr_fn w / Pr.eval w)
            (Metric.ball 0 r₀) z) 0).toNat) = q := by
        rw [poleOrderSum_eq_of_witness hr₀_pos hPr hP₀ (hhr.mono (Metric.ball_subset_ball hr₀r))
          hh₀ (lt_min hr₂ hr₀_pos)
          (fun z hz ↦ heqr z (Metric.ball_subset_ball (min_le_left _ _) hz)) hr₁ heq₀, hqr₀]
      exact heq_r₀ ▸ poleOrderSum_mono hr₀r hPr hhr
    obtain ⟨hF_an, hF_nhds0, hF_ord⟩ := meromorphic_mul_poly_analyticOnNhd hr₀_pos hr₀r hg_rad
      hP₀ hPr hh₀ hhr hr₁ heq₀ hr₂ heqr hqr hS₀_sub hS₀_ord hsum_q hB₀_ord
    have hG_rad_pos : 0 < G_ser.radius :=
      lt_of_lt_of_le (by simp [hg_rad]) (min_radius_le_radius_mul (B₀ : ℂ⟦X⟧) g)
    obtain ⟨hG_rad, hG_eqOn⟩ := le_radius_and_eqOn_of_analyticOnNhd_eventuallyEq hr_pos
      hG_rad_pos hF_an hF_nhds0
    refine ⟨hG_rad, fun u hu ↦ ?_⟩
    have hub : u ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hr₀r (hS₀_sub hu)
    have heq_u : toMeromorphicNFOn (fun w ↦ B₀.eval w * (hr_fn w / Pr.eval w)) (Metric.ball 0 r)
        =ᶠ[𝓝 u] G_ser.evalSeries :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hub) fun w hw ↦ hG_eqOn hw
    have hG_an_u : AnalyticAt ℂ G_ser.evalSeries u :=
      (analyticOnNhd_evalSeries_of_le_radius hr_pos hG_rad) u hub
    have hord0 : meromorphicOrderAt G_ser.evalSeries u = 0 :=
      (meromorphicOrderAt_congr (heq_u.filter_mono nhdsWithin_le_nhds)).symm.trans (hF_ord u hu)
    intro h0
    have h1 : (1 : ℕ∞) ≤ analyticOrderAt G_ser.evalSeries u :=
      Order.one_le_iff_ne_zero.mpr (hG_an_u.analyticOrderAt_ne_zero.mpr h0)
    rw [hG_an_u.meromorphicOrderAt_eq] at hord0
    cases h : analyticOrderAt G_ser.evalSeries u with
    | top => rw [h] at hord0; simp at hord0
    | coe m =>
      rw [h] at h1 hord0
      have hm1 : 1 ≤ m := by exact_mod_cast h1
      have hm0 : ((m : ℤ) : WithTop ℤ) = 0 := hord0
      norm_cast at hm0
      omega
  have hG_radR : ENNReal.ofReal R ≤ G_ser.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs_lt : (s : ℝ) < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp (by simpa using hs)
    have hr_le : max r₀ (s : ℝ) < R := max_lt hr₀_ltR hs_lt
    have hrad := (hG_an_and_ne (max r₀ (s : ℝ)) (le_max_left _ _) hr_le).1
    have hs_le : (s : ℝ≥0∞) ≤ ENNReal.ofReal (max r₀ (s : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_max_right r₀ (s : ℝ))
    exact hs_le.trans hrad
  have hG_anR : AnalyticOnNhd ℂ G_ser.evalSeries (Metric.ball 0 R) :=
    analyticOnNhd_evalSeries_of_le_radius hR hG_radR
  have hG_ne_S₀ : ∀ u ∈ S₀, G_ser.evalSeries u ≠ 0 :=
    (hG_an_and_ne r₀ le_rfl hr₀_ltR).2
  -- Construct `A` by splitting on `q = 0` vs `1 ≤ q`.
  have hA_exists : ∃ A : ℂ[X], ((q = 0 ∧ A = 0) ∨ (1 ≤ q ∧ A.natDegree < q)) ∧
      (∀ u ∈ S₀, A.eval u ≠ 0) ∧
      AnalyticOnNhd ℂ (toMeromorphicNFOn
        (fun z ↦ (G_ser.evalSeries z - A.eval z) / B₀.eval z) (Metric.ball 0 R))
        (Metric.ball 0 R) := by
    by_cases hq0 : q = 0
    · have hS₀_empty : S₀ = ∅ := by
        by_contra hne
        obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have := Finset.single_le_sum (f := ord) (fun _ _ ↦ Nat.zero_le _) hu
        have := (hS₀_ord u hu).1
        omega
      have hB₀_unit : ∀ z ∈ Metric.ball (0 : ℂ) R, B₀.eval z ≠ 0 := fun z _ hBz ↦ by
        have hdeg0 : B₀.natDegree = 0 := hB₀_deg.trans hq0
        have hB1 : B₀ = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_zero_eq_eval_zero,
            hB₀_eval0, map_one]
        simp [hB1] at hBz
      let qfn : ℂ → ℂ := fun z ↦ (G_ser.evalSeries z - (0 : ℂ[X]).eval z) / B₀.eval z
      have hqfn_an : AnalyticOnNhd ℂ qfn (Metric.ball 0 R) := fun z hz ↦
        ((hG_anR z hz).sub (analyticAt_eval_poly 0 z)).div
          (analyticAt_eval_poly B₀ z) (hB₀_unit z hz)
      refine ⟨0, Or.inl ⟨hq0, rfl⟩, fun u hu ↦ absurd hu (by simp [hS₀_empty]), ?_⟩
      rwa [toMeromorphicNFOn_eq_self.mpr hqfn_an.meromorphicNFOn]
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      let T : ℂ → ℂ[X] := fun u ↦ ∑ j ∈ Finset.range (ord u),
        Polynomial.C ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j G_ser.evalSeries u) *
          (Polynomial.X - Polynomial.C u) ^ j
      let I : S₀ → Ideal ℂ[X] := fun u ↦ Ideal.span {(Polynomial.X - Polynomial.C (u : ℂ)) ^ ord u}
      have hI_cop : Pairwise (Function.onFun IsCoprime I) := fun u v huv ↦ by
        dsimp only [Function.onFun, I]
        rw [Ideal.isCoprime_span_singleton_iff]
        have hne : (u : ℂ) ≠ v := fun h ↦ huv (Subtype.ext h)
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr hne))).pow
      obtain ⟨A₀, hA₀⟩ := Ideal.exists_forall_sub_mem_ideal hI_cop (fun u : S₀ ↦ T u)
      let B_monic : ℂ[X] := ∏ u ∈ S₀, (Polynomial.X - Polynomial.C u) ^ ord u
      have hB_monic : B_monic.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ ↦
        (Polynomial.monic_X_sub_C u).pow _
      have hB_monic_deg : B_monic.natDegree = q := by
        rw [Polynomial.natDegree_prod _ _ (fun u _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero u))]
        simp [hsum_q]
      have hB_monic_ne1 : B_monic ≠ 1 := fun h ↦ by
        have := hB_monic_deg; rw [h, Polynomial.natDegree_one] at this; omega
      let A : ℂ[X] := A₀ %ₘ B_monic
      have hA_deg : A.natDegree < q :=
        hB_monic_deg ▸ Polynomial.natDegree_modByMonic_lt A₀ hB_monic hB_monic_ne1
      have hA_dvd : ∀ u ∈ S₀, (Polynomial.X - Polynomial.C u) ^ ord u ∣ A - T u := fun u hu ↦ by
        have h1 : (Polynomial.X - Polynomial.C u) ^ ord u ∣ A₀ - T u :=
          Ideal.mem_span_singleton.mp (hA₀ ⟨u, hu⟩)
        have h2 : (Polynomial.X - Polynomial.C u) ^ ord u ∣ B_monic :=
          Finset.dvd_prod_of_mem _ hu
        have h3 : A₀ - A = B_monic * (A₀ /ₘ B_monic) := by
          have hd := Polynomial.modByMonic_add_div A₀ B_monic
          calc
            A₀ - A = (A + B_monic * (A₀ /ₘ B_monic)) - A := by rw [hd]
            _ = B_monic * (A₀ /ₘ B_monic) := by ring
        have h4 : (Polynomial.X - Polynomial.C u) ^ ord u ∣ A₀ - A :=
          h3 ▸ dvd_mul_of_dvd_left h2 _
        simpa [sub_sub_sub_cancel_left] using h1.sub h4
      have hA_eval : ∀ u ∈ S₀, A.eval u ≠ 0 := fun u hu ↦ by
        obtain ⟨R_u, hR_u⟩ := hA_dvd u hu
        have hAT : A.eval u = (T u).eval u := by
          have := congrArg (fun p : ℂ[X] ↦ p.eval u) hR_u
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_pow (hS₀_ord u hu).1.ne',
            zero_mul, sub_eq_zero] at this
          exact this
        have hT0 : (T u).eval u = G_ser.evalSeries u := by
          simp only [T, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, sub_self]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj0; simp [zero_pow hj0]
          · intro h0_not; exact absurd (Finset.mem_range.mpr (hS₀_ord u hu).1) h0_not
        rw [hAT, hT0]
        exact hG_ne_S₀ u hu
      let qfn : ℂ → ℂ := fun z ↦ (G_ser.evalSeries z - A.eval z) / B₀.eval z
      have hqfn_mero : MeromorphicOn qfn (Metric.ball 0 R) :=
        (hG_anR.sub (analyticOnNhd_eval_poly A _)).meromorphicOn.div
          (analyticOnNhd_eval_poly B₀ _).meromorphicOn
      let hfn := toMeromorphicNFOn qfn (Metric.ball 0 R)
      have hdiv_nn : 0 ≤ MeromorphicOn.divisor hfn (Metric.ball 0 R) := by
        rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hqfn_mero]
        intro z
        by_cases hz : z ∈ Metric.ball (0 : ℂ) R
        · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
            hqfn_mero.divisor_apply hz, WithTop.untop₀_nonneg]
          by_cases hzS : z ∈ S₀
          · obtain ⟨R_z, hR_z⟩ := hA_dvd z hzS
            have hA_eq : A = T z + (Polynomial.X - Polynomial.C z) ^ ord z * R_z :=
              sub_eq_iff_eq_add'.mp hR_z
            let φ : ℂ → ℂ := fun w ↦ G_ser.evalSeries w - (T z).eval w
            have hφ_an : AnalyticAt ℂ φ z :=
              (hG_anR z hz).sub (analyticAt_eval_poly (T z) z)
            have hφ_deriv : ∀ j < ord z, iteratedDeriv j φ z = 0 := fun j hj ↦ by
              have hT_deriv : iteratedDeriv j (fun w ↦ (T z).eval w) z =
                  iteratedDeriv j G_ser.evalSeries z := by
                have hT_eval : (fun w ↦ (T z).eval w) = fun w ↦ ∑ i ∈ Finset.range (ord z),
                    ((Nat.factorial i : ℂ)⁻¹ * iteratedDeriv i G_ser.evalSeries z) *
                      (w - z) ^ i := by
                  ext w; simp [T, Polynomial.eval_finsetSum]
                rw [hT_eval, iteratedDeriv_finset_sum (Finset.range (ord z))
                  (fun i w ↦ ((Nat.factorial i : ℂ)⁻¹ * iteratedDeriv i G_ser.evalSeries z) *
                    (w - z) ^ i) (fun i _ ↦ by
                      have h1 : AnalyticAt ℂ (fun w ↦
                          ((Nat.factorial i : ℂ)⁻¹ * iteratedDeriv i G_ser.evalSeries z) *
                            (w - z) ^ i) z :=
                        analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow i)
                      exact h1.contDiffAt)]
                simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_self z j]
                rw [Finset.sum_eq_single j]
                · simp only [↓reduceIte]
                  have hfac : (Nat.factorial j : ℂ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
                  field_simp [hfac]
                · intro i _ hij; simp [Ne.symm hij]
                · intro hj_not; exact absurd (Finset.mem_range.mpr hj) hj_not
              have hsub : φ = G_ser.evalSeries - (fun w ↦ (T z).eval w) := rfl
              rw [hsub, iteratedDeriv_sub ((hG_anR z hz).contDiffAt)
                ((analyticAt_eval_poly (T z) z).contDiffAt), hT_deriv, sub_self]
            have hord_φ : (ord z : ℕ∞) ≤ analyticOrderAt φ z :=
              (natCast_le_analyticOrderAt_iff_iteratedDeriv hφ_an (ord z)).mpr hφ_deriv
            have hord_num : (ord z : ℤ) ≤
                meromorphicOrderAt (fun w ↦ G_ser.evalSeries w - A.eval w) z := by
              have hnum_eq : (fun w ↦ G_ser.evalSeries w - A.eval w) =
                  fun w ↦ φ w - ((Polynomial.X - Polynomial.C z) ^ ord z * R_z).eval w := by
                ext w; simp only [φ, hA_eq, Polynomial.eval_add]; ring
              have hrem_an : AnalyticAt ℂ
                  (fun w ↦ -((Polynomial.X - Polynomial.C z) ^ ord z * R_z).eval w) z :=
                (analyticAt_eval_poly _ z).neg
              have hrem_ord : (ord z : ℕ∞) ≤ analyticOrderAt
                  (fun w ↦ -((Polynomial.X - Polynomial.C z) ^ ord z * R_z).eval w) z := by
                rw [natCast_le_analyticOrderAt hrem_an]
                exact ⟨fun w ↦ -R_z.eval w, (analyticAt_eval_poly R_z z).neg,
                  Eventually.of_forall fun w ↦ by simp [smul_eq_mul]⟩
              have hmin :
                  (ord z : ℕ∞) ≤ analyticOrderAt (fun w ↦ G_ser.evalSeries w - A.eval w) z := by
                rw [hnum_eq]
                exact (le_min hord_φ hrem_ord).trans (le_analyticOrderAt_add (f := φ)
                  (g := fun w ↦ -((Polynomial.X - Polynomial.C z) ^ ord z * R_z).eval w))
              have hGA_an : AnalyticAt ℂ (fun w ↦ G_ser.evalSeries w - A.eval w) z :=
                (hG_anR z hz).sub (analyticAt_eval_poly A z)
              rw [hGA_an.meromorphicOrderAt_eq]
              cases h : analyticOrderAt (fun w ↦ G_ser.evalSeries w - A.eval w) z with
              | top => simp
              | coe m =>
                rw [h] at hmin
                change ((ord z : ℤ) : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ)
                exact_mod_cast (ENat.natCast_le_natCast.mp hmin)
            rw [show qfn = (G_ser.evalSeries - A.eval) / B₀.eval from rfl,
              meromorphicOrderAt_div ((hG_anR z hz).sub (analyticAt_eval_poly A z)).meromorphicAt
                (analyticAt_eval_poly B₀ z).meromorphicAt, hB₀_ord z hzS,
              show (G_ser.evalSeries - A.eval) = fun w ↦ G_ser.evalSeries w - A.eval w from rfl]
            cases hord : meromorphicOrderAt (fun w ↦ G_ser.evalSeries w - A.eval w) z with
            | top => simp
            | coe k =>
              rw [hord] at hord_num
              have hk_le : (ord z : ℤ) ≤ k := by exact_mod_cast hord_num
              have hsub_wt : (k : WithTop ℤ) - ((ord z : ℤ) : WithTop ℤ) =
                  ((k - (ord z : ℤ) : ℤ) : WithTop ℤ) := rfl
              rw [hsub_wt, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl,
                WithTop.coe_le_coe]
              exact sub_nonneg.mpr hk_le
          · have hBz : B₀.eval z ≠ 0 := by
              rw [show B₀.eval z = ∏ u ∈ S₀, (1 - u⁻¹ * z) ^ ord u by
                simp [B₀, Polynomial.eval_prod]]
              refine Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _ ?_
              intro h0
              have hu_eq' : u⁻¹ * z = 1 := (sub_eq_zero.mp h0).symm
              exact hzS (((inv_mul_eq_one₀ (hS₀_ne0 u hu)).mp hu_eq') ▸ hu)
            exact (((hG_anR z hz).sub (analyticAt_eval_poly A z)).div
              (analyticAt_eval_poly B₀ z) hBz).meromorphicOrderAt_nonneg
        · simp [hz]
      exact ⟨A, Or.inr ⟨hq1, hA_deg⟩, hA_eval,
        (meromorphicNFOn_toMeromorphicNFOn _ (Metric.ball 0 R)).divisor_nonneg_iff_analyticOnNhd.mp
          hdiv_nn⟩
  obtain ⟨A, hA_deg, hA_eval, hhfn_an⟩ := hA_exists
  have hcop : IsCoprime A B₀ := isCoprime_prod_one_sub_C_mul_X hS₀_ne0 hA_eval
  let hfn : ℂ → ℂ := toMeromorphicNFOn
    (fun z ↦ (G_ser.evalSeries z - A.eval z) / B₀.eval z) (Metric.ball 0 R)
  obtain ⟨h, hh_rad, hh_eqOn⟩ := exists_powerSeries_of_analyticOnNhd_ball hR hhfn_an
  have hh_an : AnalyticOnNhd ℂ h.evalSeries (Metric.ball 0 R) :=
    analyticOnNhd_evalSeries_of_le_radius hR hh_rad
  have hh_rad_pos : 0 < h.radius := (ENNReal.ofReal_pos.mpr hR).trans_le hh_rad
  have hBh_rad_pos : 0 < ((B₀ : ℂ⟦X⟧) * h).radius :=
    lt_of_lt_of_le (by simp [hh_rad_pos]) (min_radius_le_radius_mul (B₀ : ℂ⟦X⟧) h)
  have hGA_rad_pos : 0 < (G_ser - (A : ℂ⟦X⟧)).radius :=
    lt_of_lt_of_le (lt_min ((ENNReal.ofReal_pos.mpr hR).trans_le hG_radR)
      (by rw [← Polynomial.coe_neg, radius_coe]; exact bot_lt_top))
      (min_radius_le_radius_add G_ser (-(A : ℂ⟦X⟧)))
  have hBh_eq_GA : (B₀ : ℂ⟦X⟧) * h = (B₀ : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧) := by
    refine powerSeries_eq_of_eventuallyEq_evalSeries hBh_rad_pos hGA_rad_pos ?_
    obtain ⟨r_sm, hr_sm_pos, hr_sm_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (lt_min (lt_min hBh_rad_pos hGA_rad_pos)
        (lt_min hh_rad_pos ((ENNReal.ofReal_pos.mpr hR).trans_le hG_radR)))
    have hr_pos : 0 < (r_sm : ℝ) := NNReal.coe_pos.mpr (by simpa using hr_sm_pos)
    have hB_disc : (B₀ : ℂ⟦X⟧).OnOpenDisc (r_sm : ℝ) := onOpenDisc_coe_poly B₀ (r_sm : ℝ)
    have hh_disc : h.OnOpenDisc (r_sm : ℝ) :=
      (isRestricted_of_lt_radius
        (by simpa using hr_sm_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).onOpenDisc
    have hG_disc : G_ser.OnOpenDisc (r_sm : ℝ) :=
      (isRestricted_of_lt_radius
        (by simpa using
          hr_sm_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).onOpenDisc
    have hA_disc : (A : ℂ⟦X⟧).OnOpenDisc (r_sm : ℝ) := onOpenDisc_coe_poly A (r_sm : ℝ)
    have hqfn_mero : MeromorphicOn (fun z ↦ (G_ser.evalSeries z - A.eval z) / B₀.eval z)
        (Metric.ball 0 R) :=
      (hG_anR.sub (analyticOnNhd_eval_poly A _)).meromorphicOn.div
        (analyticOnNhd_eval_poly B₀ _).meromorphicOn
    have h_ev_nhdsNE : ((B₀ : ℂ⟦X⟧) * h).evalSeries =ᶠ[𝓝[≠] (0 : ℂ)]
        (G_ser - (A : ℂ⟦X⟧)).evalSeries := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (Metric.ball_mem_nhds 0 (lt_min hr_pos hR)),
        hqfn_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (Metric.mem_ball_self hR),
        eventually_eval_ne_zero_nhdsNE hB₀_ne 0] with z hz hnf hBz
      have hz_sm : ‖z‖ < (r_sm : ℝ) := by
        have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hz)
        simpa [dist_zero_right] using this
      have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball (min_le_right _ _) hz
      have h1 := hB_disc.evalSeries_mul hh_disc hz_sm
      have h2 := hG_disc.evalSeries_sub hA_disc hz_sm
      rw [evalSeries_coe] at h1 h2
      have hfn_z : h.evalSeries z = hfn z := hh_eqOn hzR
      dsimp only [hfn] at hfn_z ⊢
      rw [h1, h2, hfn_z, hnf, mul_div_cancel₀ _ hBz]
    have hBh_an0 : AnalyticAt ℂ ((B₀ : ℂ⟦X⟧) * h).evalSeries 0 :=
      (analyticOnNhd_evalSeries_of_le_radius hr_pos (by
        simpa using (hr_sm_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le))
        0 (Metric.mem_ball_self hr_pos)
    have hGA_an0 : AnalyticAt ℂ (G_ser - (A : ℂ⟦X⟧)).evalSeries 0 :=
      (analyticOnNhd_evalSeries_of_le_radius hr_pos (by
        simpa using (hr_sm_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le))
        0 (Metric.mem_ball_self hr_pos)
    exact (hBh_an0.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hGA_an0.continuousAt).mp h_ev_nhdsNE
  have hg_split : g = (A : ℂ⟦X⟧) * (B₀ : ℂ⟦X⟧)⁻¹ + h := by
    have hB_coeff0 : constantCoeff (B₀ : ℂ⟦X⟧) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero,
        hB₀_eval0]
      exact one_ne_zero
    have hinv : (B₀ : ℂ⟦X⟧) * (B₀ : ℂ⟦X⟧)⁻¹ = 1 := _root_.PowerSeries.mul_inv_cancel _ hB_coeff0
    calc
      g = ((B₀ : ℂ⟦X⟧) * g) * (B₀ : ℂ⟦X⟧)⁻¹ := by
        rw [mul_right_comm, hinv, one_mul]
      _ = ((A : ℂ⟦X⟧) + (B₀ : ℂ⟦X⟧) * h) * (B₀ : ℂ⟦X⟧)⁻¹ := by
        rw [hBh_eq_GA]; ring
      _ = (A : ℂ⟦X⟧) * (B₀ : ℂ⟦X⟧)⁻¹ + h := by
        rw [add_mul, mul_right_comm, hinv, one_mul]
  have hBh_radR : ((B₀ : ℂ⟦X⟧) * h).radius = ENNReal.ofReal R := by
    refine le_antisymm ?_
      ((le_min (by simp) hh_rad).trans (min_radius_le_radius_mul (B₀ : ℂ⟦X⟧) h))
    by_contra! hgt
    obtain ⟨R', hRR', hR'_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
    have hR_lt_R' : R < (R' : ℝ) := (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr (by
      exact_mod_cast (ENNReal.ofReal_pos.mpr hR).trans hRR'))).mp (by simpa using hRR')
    have hR'_pos : 0 < (R' : ℝ) := hR.trans hR_lt_R'
    let H : ℂ⟦X⟧ := (B₀ : ℂ⟦X⟧) * g
    have hH_eq : H = (B₀ : ℂ⟦X⟧) * h + (A : ℂ⟦X⟧) := by
      dsimp [H]; rw [hBh_eq_GA]; ring
    have hH_rad : ENNReal.ofReal (R' : ℝ) ≤ H.radius := by
      rw [hH_eq]
      refine le_trans ?_ (min_radius_le_radius_add ((B₀ : ℂ⟦X⟧) * h) (A : ℂ⟦X⟧))
      simp only [radius_coe, le_top, inf_of_le_left]
      exact ENNReal.ofReal_coe_nnreal.symm ▸ hR'_rad.le
    have hH_an : AnalyticOnNhd ℂ H.evalSeries (Metric.ball 0 (R' : ℝ)) :=
      analyticOnNhd_evalSeries_of_le_radius hR'_pos hH_rad
    obtain ⟨r_sm, hr_sm_pos, hr_sm_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (lt_min (ENNReal.ofReal_pos.mpr hR'_pos)
        (lt_min ((ENNReal.ofReal_pos.mpr hR'_pos).trans_le hH_rad) hg_rad))
    have hr_sm_pos' : 0 < (r_sm : ℝ) := NNReal.coe_pos.mpr (by simpa using hr_sm_pos)
    have hr_sm_R' : (r_sm : ℝ) ≤ (R' : ℝ) := ((ENNReal.ofReal_lt_ofReal_iff hR'_pos).mp
      (by simpa using hr_sm_lt.trans_le (min_le_left _ _))).le
    have hr_sm_rad_lt : ENNReal.ofReal (r_sm : ℝ) < g.radius :=
      ENNReal.ofReal_coe_nnreal.symm ▸
        lt_of_lt_of_le hr_sm_lt ((min_le_right _ _).trans (min_le_right _ _))
    have hr_sm_rad : ENNReal.ofReal (r_sm : ℝ) ≤ g.radius := hr_sm_rad_lt.le
    have hB_disc : (B₀ : ℂ⟦X⟧).OnOpenDisc (r_sm : ℝ) := onOpenDisc_coe_poly B₀ (r_sm : ℝ)
    have hg_disc : g.OnOpenDisc (r_sm : ℝ) :=
      (isRestricted_of_lt_radius (by simpa using hr_sm_rad_lt)).onOpenDisc
    have heq_H : ∀ z ∈ Metric.ball (0 : ℂ) (r_sm : ℝ),
        B₀.eval z * g.evalSeries z = H.evalSeries z := fun z hz ↦ by
      have hz_norm : ‖z‖ < (r_sm : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have h1 := hB_disc.evalSeries_mul hg_disc hz_norm
      rw [evalSeries_coe] at h1
      exact h1.symm
    have hmero_fn : MeromorphicOn (fun w ↦ H.evalSeries w / B₀.eval w)
        (Metric.ball 0 (R' : ℝ)) :=
      hH_an.meromorphicOn.div (analyticOnNhd_eval_poly B₀ _).meromorphicOn
    have hpole_R'_le : (∑ᶠ z ∈ Metric.ball (0 : ℂ) (R' : ℝ),
        (-min (MeromorphicOn.divisor (fun w ↦ H.evalSeries w / B₀.eval w)
          (Metric.ball 0 (R' : ℝ)) z) 0).toNat) ≤ q := by
      by_cases hH_zero : ∀ w ∈ Metric.ball (0 : ℂ) (R' : ℝ), H.evalSeries w = 0
      · have hzero_term : ∀ z ∈ Metric.ball (0 : ℂ) (R' : ℝ),
            (-min (MeromorphicOn.divisor (fun w ↦ H.evalSeries w / B₀.eval w)
              (Metric.ball 0 (R' : ℝ)) z) 0).toNat = 0 := fun z hz ↦ by
          have hev0 : (fun w ↦ H.evalSeries w / B₀.eval w) =ᶠ[𝓝[≠] z] (0 : ℂ → ℂ) := by
            filter_upwards [eventually_nhdsWithin_of_eventually_nhds
              (Metric.isOpen_ball.mem_nhds hz)] with w hw
            simp [hH_zero w hw]
          rw [hmero_fn.divisor_apply hz, meromorphicOrderAt_congr hev0]
          simp
        rw [finsum_mem_congr rfl hzero_term]
        simp
      · push Not at hH_zero
        obtain ⟨w₀, hw₀_ball, hw₀_ne⟩ := hH_zero
        have hH_ntop : ∀ z ∈ Metric.ball (0 : ℂ) (R' : ℝ),
            analyticOrderAt H.evalSeries z ≠ ⊤ := fun z hz ↦
          hH_an.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 (R' : ℝ)).isPreconnected
            hw₀_ball hz (by simp [(hH_an w₀ hw₀_ball).analyticOrderAt_eq_zero.2 hw₀_ne])
        have hpole_bd : ∀ z ∈ Metric.ball (0 : ℂ) (R' : ℝ),
            (-min (MeromorphicOn.divisor (fun w ↦ H.evalSeries w / B₀.eval w)
              (Metric.ball 0 (R' : ℝ)) z) 0).toNat ≤
            analyticOrderNatAt (fun w ↦ B₀.eval w) z := fun z hz ↦ by
          rw [hmero_fn.divisor_apply hz, show (fun w ↦ H.evalSeries w / B₀.eval w) =
              H.evalSeries / B₀.eval from rfl,
            meromorphicOrderAt_div (hH_an z hz).meromorphicAt
              (analyticAt_eval_poly B₀ z).meromorphicAt,
            (hH_an z hz).meromorphicOrderAt_eq, (analyticAt_eval_poly B₀ z).meromorphicOrderAt_eq,
            ← Nat.cast_analyticOrderNatAt (hH_ntop z hz),
            ← Nat.cast_analyticOrderNatAt (by
              rw [analyticOrderAt_eval_poly hB₀_ne z]; exact ENat.natCast_ne_top _)]
          have hsub_untop (a b : ℕ) :
              ((ENat.map Nat.cast (a : ℕ∞) : WithTop ℤ) -
                (ENat.map Nat.cast (b : ℕ∞) : WithTop ℤ)).untop₀ = (a : ℤ) - (b : ℤ) := rfl
          rw [hsub_untop]
          omega
        let T : Finset ℂ := B₀.roots.toFinset.filter (· ∈ Metric.ball (0 : ℂ) (R' : ℝ))
        calc
          (∑ᶠ z ∈ Metric.ball (0 : ℂ) (R' : ℝ),
              (-min (MeromorphicOn.divisor (fun w ↦ H.evalSeries w / B₀.eval w)
                (Metric.ball 0 (R' : ℝ)) z) 0).toNat)
              = ∑ z ∈ T, (-min (MeromorphicOn.divisor (fun w ↦ H.evalSeries w / B₀.eval w)
                (Metric.ball 0 (R' : ℝ)) z) 0).toNat :=
            finsum_mem_eq_sum_of_subset _
              (support_poleOrder_subset_roots hB₀_ne le_rfl hH_an hmero_fn)
              fun _ hz ↦ (Finset.mem_filter.mp hz).2
          _ ≤ ∑ z ∈ T, analyticOrderNatAt (fun w ↦ B₀.eval w) z :=
            Finset.sum_le_sum fun z hz ↦ hpole_bd z (Finset.mem_filter.mp hz).2
          _ ≤ ∑ᶠ z ∈ Metric.ball (0 : ℂ) (R' : ℝ), analyticOrderNatAt (fun w ↦ B₀.eval w) z := by
            have hsupp_B : Metric.ball (0 : ℂ) (R' : ℝ) ∩
                Function.support (fun z ↦ analyticOrderNatAt (fun w ↦ B₀.eval w) z) ⊆
                  (T : Set ℂ) :=
              fun z ⟨hzb, hznz⟩ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB₀_ne).mpr
                  (apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := fun w ↦ B₀.eval w) hznz)),
                  hzb⟩)
            rw [finsum_mem_eq_sum_of_subset _ hsupp_B fun _ hz ↦ (Finset.mem_filter.mp hz).2]
          _ = (B₀.roots.filter fun z ↦ dist z 0 < (R' : ℝ)).card :=
            Polynomial.finsum_analyticOrderNatAt_eval_ball hB₀_ne 0 (R' : ℝ)
          _ ≤ B₀.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
          _ ≤ B₀.natDegree := Polynomial.card_roots' B₀
          _ = q := hB₀_deg
    exact hm_gt (R' : ℝ) hR_lt_R' ⟨B₀, hB₀_ne, H.evalSeries, hH_an,
      ⟨(r_sm : ℝ), hr_sm_pos', hr_sm_R', hr_sm_rad, heq_H⟩, hpole_R'_le.trans hqn⟩
  exact ⟨q, lam, A, B₀, h, hqn, hlam_anti, hlam_gtR, hB₀_eq, hB₀_eval0, hB₀_deg, hA_deg, hcop,
    hg_split, hh_rad, hBh_eq_GA, hBh_radR, hh_an⟩

/-! ### 3. Limit divisibility and analytic continuation across a polynomial denominator -/

private lemma analyticOnNhd_iteratedDeriv {U : Set ℂ} :
    ∀ (k : ℕ) (g : ℂ → ℂ), AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ (iteratedDeriv k g) U
  | 0, g, hg => by simpa using hg
  | k + 1, g, hg => by
    have hk := analyticOnNhd_iteratedDeriv k g hg
    simpa [iteratedDeriv_succ] using hk.deriv

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ m : ℕ, DifferentiableOn ℂ (F m) U)
    (hconv : TendstoLocallyUniformlyOn F f atTop U) :
    ∀ j : ℕ, TendstoLocallyUniformlyOn (fun m ↦ iteratedDeriv j (F m)) (iteratedDeriv j f) atTop U
  | 0 => by simpa using hconv
  | j + 1 => by
    have ih := tendstoLocallyUniformlyOn_iteratedDeriv hU hF hconv j
    have hdiff_j : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv j (F m)) U := fun m ↦
      (analyticOnNhd_iteratedDeriv j (F m) ((hF m).analyticOnNhd hU)).differentiableOn
    simpa [Function.comp_def, iteratedDeriv_succ] using
      ih.deriv (Eventually.of_forall hdiff_j) hU

private lemma tendstoLocallyUniformlyOn_eval_mul_const {U : Set ℂ} (hU : IsOpen U)
    {Q : ℕ → ℂ[X]} {Qstar A : ℂ[X]}
    (hQ : TendstoLocallyUniformlyOn (fun m z ↦ (Q m).eval z) Qstar.eval atTop U) :
    TendstoLocallyUniformlyOn (fun m z ↦ (Q m * A).eval z)
      (fun z ↦ (Qstar * A).eval z) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hQ ⊢
  intro K hKU hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn A.continuous.continuousOn
  let M : ℝ := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right C 0]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain hQ_ev := (Metric.tendstoUniformlyOn_iff.mp (hQ K hKU hK)) (ε / M) (div_pos hε hM)
  filter_upwards [hQ_ev] with m hm z hz
  have hAz : ‖A.eval z‖ ≤ M := (hC z hz).trans ((le_max_left C 0).trans (by dsimp [M]; linarith))
  have hQz : ‖(Q m).eval z - Qstar.eval z‖ < ε / M := by
    simpa [Complex.dist_eq, norm_sub_rev] using hm z hz
  rw [dist_comm, Complex.dist_eq]
  calc ‖(Q m * A).eval z - (Qstar * A).eval z‖
      = ‖(Q m).eval z - Qstar.eval z‖ * ‖A.eval z‖ := by
        simp only [Polynomial.eval_mul, ← sub_mul, norm_mul]
    _ ≤ ‖(Q m).eval z - Qstar.eval z‖ * M := mul_le_mul_of_nonneg_left hAz (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hQz hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- **Limit divisibility**: if `B, A : ℂ[X]` are coprime with `B ≠ 0` and every root of `B` lies
in an open set `U ⊆ ℂ`, `(Q m).eval` converges locally uniformly on `U` to `Qstar.eval`, and a
polynomial sequence `R m` satisfying `B ∣ Q m * A - R m` converges locally uniformly on `U` to a
function `F` vanishing at every root `u` of `B` to analytic order at least `B.rootMultiplicity u`
(for example `F = 0` or `F = B.eval * G` with `G` analytic at each root of `B`), then
`B ∣ Qstar`. -/
theorem dvd_of_tendstoLocallyUniformlyOn_poly_mul {U : Set ℂ} (hU : IsOpen U)
    {B A : ℂ[X]} (hB : B ≠ 0) (hcop : IsCoprime A B)
    (hroots : ∀ z : ℂ, B.eval z = 0 → z ∈ U)
    {F : ℂ → ℂ} (hF : ∀ u : ℂ, B.eval u = 0 →
      AnalyticAt ℂ F u ∧ (B.rootMultiplicity u : ℕ∞) ≤ analyticOrderAt F u)
    {Q R : ℕ → ℂ[X]} {Qstar : ℂ[X]}
    (hmod : ∀ m : ℕ, B ∣ Q m * A - R m)
    (hQ_conv : TendstoLocallyUniformlyOn (fun m z ↦ (Q m).eval z) Qstar.eval atTop U)
    (hR_conv : TendstoLocallyUniformlyOn (fun m z ↦ (R m).eval z) F atTop U) :
    B ∣ Qstar := by
  by_cases hQstar0 : Qstar = 0
  · subst hQstar0; exact dvd_zero B
  have hsplit : B = Polynomial.C B.leadingCoeff *
      ∏ u ∈ B.roots.toFinset, (Polynomial.X - Polynomial.C u) ^ B.rootMultiplicity u := by
    conv_lhs => rw [(IsAlgClosed.splits B).eq_prod_roots]
    congr 1
    exact (Finset.prod_multiset_map_count B.roots (fun u ↦ Polynomial.X - Polynomial.C u)).trans
      (Finset.prod_congr rfl fun u _ ↦ by rw [Polynomial.count_roots])
  have hQA_conv := tendstoLocallyUniformlyOn_eval_mul_const hU (A := A) hQ_conv
  have hR_deriv := tendstoLocallyUniformlyOn_iteratedDeriv hU
    (fun k ↦ (analyticOnNhd_eval_poly (R k) _).differentiableOn) hR_conv
  have hQA_deriv := tendstoLocallyUniformlyOn_iteratedDeriv hU
    (fun k ↦ (analyticOnNhd_eval_poly (Q k * A) _).differentiableOn) hQA_conv
  have hdvd_pow : ∀ u ∈ B.roots.toFinset,
      (Polynomial.X - Polynomial.C u) ^ B.rootMultiplicity u ∣ Qstar := fun u hu ↦ by
    have hBu : B.eval u = 0 := (Polynomial.mem_roots hB).mp (Multiset.mem_toFinset.mp hu)
    have hub : u ∈ U := hroots u hBu
    let m : ℕ := B.rootMultiplicity u
    have hm_dvd_B : (Polynomial.X - Polynomial.C u) ^ m ∣ B :=
      Polynomial.pow_rootMultiplicity_dvd B u
    have hlim_zero : ∀ j < m, iteratedDeriv j F u = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv (hF u hBu).1 m).mp (hF u hBu).2
    have hdiff_zero : ∀ k : ℕ, ∀ j < m,
        iteratedDeriv j (fun z ↦ (Q k * A - R k).eval z) u = 0 := fun k j hj ↦ by
      obtain ⟨S, hS⟩ := hm_dvd_B.trans (hmod k)
      have hord : (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ (Q k * A - R k).eval z) u := by
        rw [natCast_le_analyticOrderAt (analyticAt_eval_poly _ u)]
        refine ⟨S.eval, analyticAt_eval_poly S u, Eventually.of_forall fun z ↦ ?_⟩
        rw [hS]; simp [Polynomial.eval_mul, Polynomial.eval_pow, smul_eq_mul]
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv (analyticAt_eval_poly _ u) m).mp hord j hj
    have hQstar_A_zero : ∀ j < m,
        iteratedDeriv j (fun z ↦ (Qstar * A).eval z) u = 0 := fun j hj ↦ by
      have h1 := (hR_deriv j).tendsto_at hub; rw [hlim_zero j hj] at h1
      have h0 : Tendsto (fun k ↦ iteratedDeriv j (fun z ↦ (Q k * A).eval z) u) atTop (𝓝 0) :=
        h1.congr fun k ↦ by
          have hsub : (fun z ↦ (Q k * A - R k).eval z) =
              fun z ↦ (Q k * A).eval z - (R k).eval z := funext fun _ ↦ by simp
          have hzd := hdiff_zero k j hj
          rw [hsub, iteratedDeriv_fun_sub (analyticAt_eval_poly _ u).contDiffAt
            (analyticAt_eval_poly _ u).contDiffAt, sub_eq_zero] at hzd
          exact hzd.symm
      exact tendsto_nhds_unique ((hQA_deriv j).tendsto_at hub) h0
    have hord_QstarA : (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ (Qstar * A).eval z) u :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv (analyticAt_eval_poly _ u) m).mpr hQstar_A_zero
    have hAu : A.eval u ≠ 0 := fun h0 ↦ by
      obtain ⟨U₀, V₀, hUV⟩ := hcop
      have hev := congrArg (fun p : ℂ[X] ↦ p.eval u) hUV; simp [h0, hBu] at hev
    have hord_Qstar : (m : ℕ∞) ≤ analyticOrderAt Qstar.eval u := by
      have hmul : (fun z ↦ (Qstar * A).eval z) = Qstar.eval * A.eval := funext fun _ ↦ by simp
      rwa [hmul, analyticOrderAt_mul (analyticAt_eval_poly Qstar u) (analyticAt_eval_poly A u),
        (analyticAt_eval_poly A u).analyticOrderAt_eq_zero.mpr hAu, add_zero] at hord_QstarA
    rw [analyticOrderAt_eval_poly hQstar0 u, ENat.natCast_le_natCast] at hord_Qstar
    exact (pow_dvd_pow _ hord_Qstar).trans (Polynomial.pow_rootMultiplicity_dvd Qstar u)
  obtain ⟨q₀, hq₀⟩ : (∏ u ∈ B.roots.toFinset,
      (Polynomial.X - Polynomial.C u) ^ B.rootMultiplicity u) ∣ Qstar :=
    Finset.prod_dvd_of_coprime (fun u _ v _ huv ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr huv))).pow)
      hdvd_pow
  rw [hsplit]
  refine ⟨Polynomial.C B.leadingCoeff⁻¹ * q₀, ?_⟩
  calc Qstar = 1 * Qstar := (one_mul _).symm
    _ = (Polynomial.C B.leadingCoeff * Polynomial.C B.leadingCoeff⁻¹) *
          ((∏ u ∈ B.roots.toFinset, (Polynomial.X - Polynomial.C u) ^ B.rootMultiplicity u) *
            q₀) := by
      rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hB), map_one, hq₀]
    _ = Polynomial.C B.leadingCoeff *
          (∏ u ∈ B.roots.toFinset, (Polynomial.X - Polynomial.C u) ^ B.rootMultiplicity u) *
          (Polynomial.C B.leadingCoeff⁻¹ * q₀) := by ring

/-- **Analytic continuation across a polynomial denominator**: if `D : ℂ[X]` is nonzero with all
roots in an open set `U ⊆ V`, `f : ℂ → ℂ` is analytic on `U`, `G : ℂ → ℂ` is analytic on `V`, and
`G z = D.eval z * f z` for all `z ∈ U`, then `toMeromorphicNFOn (fun z ↦ G z / D.eval z) V` is
analytic on `V` and agrees with `f` on `U`. -/
theorem analyticOnNhd_toMeromorphicNFOn_div_of_eqOn {U V : Set ℂ} (hU : IsOpen U) (hUV : U ⊆ V)
    {D : ℂ[X]} (hD : D ≠ 0) (hroots : ∀ z : ℂ, D.eval z = 0 → z ∈ U)
    {f G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hG : AnalyticOnNhd ℂ G V)
    (heq : Set.EqOn G (fun z ↦ D.eval z * f z) U) :
    AnalyticOnNhd ℂ (toMeromorphicNFOn (fun z ↦ G z / D.eval z) V) V ∧
      Set.EqOn (toMeromorphicNFOn (fun z ↦ G z / D.eval z) V) f U := by
  let qfn : ℂ → ℂ := fun z ↦ G z / D.eval z
  have hqfn_mero : MeromorphicOn qfn V :=
    hG.meromorphicOn.div (analyticOnNhd_eval_poly D _).meromorphicOn
  let F := toMeromorphicNFOn qfn V
  have h_nhdsNE_eq : ∀ z ∈ U, qfn =ᶠ[𝓝[≠] z] f := fun z hz ↦ by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hz),
      eventually_eval_ne_zero_nhdsNE hD z] with w hw hDw
    dsimp [qfn]; rw [heq hw, mul_div_cancel_left₀ _ hDw]
  have hdiv_nn : 0 ≤ MeromorphicOn.divisor F V := by
    rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hqfn_mero]
    intro z
    by_cases hz : z ∈ V
    · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
        hqfn_mero.divisor_apply hz, WithTop.untop₀_nonneg]
      by_cases hzU : z ∈ U
      · rw [meromorphicOrderAt_congr (h_nhdsNE_eq z hzU)]
        exact (hf z hzU).meromorphicOrderAt_nonneg
      · exact ((hG z hz).div (analyticAt_eval_poly D z)
          fun h ↦ hzU (hroots z h)).meromorphicOrderAt_nonneg
    · simp [hz]
  have hF_an : AnalyticOnNhd ℂ F V :=
    (meromorphicNFOn_toMeromorphicNFOn _ V).divisor_nonneg_iff_analyticOnNhd.mp hdiv_nn
  refine ⟨hF_an, fun z hz ↦ ?_⟩
  have h_ev : F =ᶠ[𝓝[≠] z] f :=
    (hqfn_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (hUV hz)).trans (h_nhdsNE_eq z hz)
  exact (((hF_an z (hUV hz)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hf z hz).continuousAt).mp h_ev).eq_of_nhds

end PaperLib.PowerSeries
