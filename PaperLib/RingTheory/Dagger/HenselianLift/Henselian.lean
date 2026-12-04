module

public import PaperLib.RingTheory.Dagger.HenselianLift.Basic
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Basic

import TauCeti.RingTheory.Dagger.WeakCompletion.Noetherian
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Idempotent

/-!
# Henselian Pair Structure of Integral Monsky–Washnitzer Algebras and Weak Completions

This module establishes ultrametric contraction for Hensel steps, proves that
`intWashnitzerAlgebra σ K` is Henselian along its Jacobson radical and along `(π)` for
`‖(π : K)‖ < 1`, and deduces that `(weakCompletion π S, (π))` is a Henselian pair with
idempotent lifting bijections along `Ideal.Quotient.mk` and `weakCompletion.evalOne`.

## Main declarations

- `TauCeti.Dagger.intWashnitzerAlgebra.henselianRing_jacobson`,
  `TauCeti.Dagger.intWashnitzerAlgebra.henselianRing_span`.
- `TauCeti.Dagger.weakCompletion.henselianRing`,
  `TauCeti.Dagger.weakCompletion.span_le_jacobson`,
  `TauCeti.Dagger.weakCompletion.bijOn_quotient_mk_isIdempotentElem`,
  `TauCeti.Dagger.weakCompletion.bijOn_evalOne_isIdempotentElem`.
-/

public section

open Finset
open scoped Topology

namespace TauCeti.Dagger

local notation "Ball" => Subring.unitClosedBall

/-! ### Henselianity of Integral Monsky–Washnitzer Algebras and Weak Completions -/

section UltrametricContraction

private theorem norm_eval_le_of_norm_le_one {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] (P : Polynomial R) {B : ℝ} (hB0 : 0 ≤ B) (hP : ∀ k, ‖P.coeff k‖ ≤ B)
    {a : R} (ha : ‖a‖ ≤ 1) : ‖P.eval a‖ ≤ B := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun k _ ↦ ?_
  have hak : ‖a ^ k‖ ≤ 1 := (norm_pow_le a k).trans (pow_le_one₀ (norm_nonneg a) ha)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hak).trans (hP k))

private theorem norm_eval_sub_eval_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] (P : Polynomial R) {B : ℝ} (hB0 : 0 ≤ B) (hP : ∀ k, ‖P.coeff k‖ ≤ B)
    {a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖P.eval a - P.eval b‖ ≤ B * ‖a - b‖ := by
  let N := P.natDegree + 1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _),
    Polynomial.eval_eq_sum_range' (n := N) (Nat.lt_succ_self _), ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hB0 (norm_nonneg _)) fun k _ ↦ ?_
  have hpow : ‖a ^ k - b ^ k‖ ≤ ‖a - b‖ := by
    rw [← geom_sum₂_mul, mul_comm]
    refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
    have hai : ‖a ^ i‖ ≤ 1 := (norm_pow_le a i).trans (pow_le_one₀ (norm_nonneg a) ha)
    have hbk : ‖b ^ (k - 1 - i)‖ ≤ 1 := (norm_pow_le b _).trans (pow_le_one₀ (norm_nonneg b) hb)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hbk).trans hai)
  rw [← mul_sub]; exact (norm_mul_le _ _).trans (mul_le_mul (hP k) hpow (norm_nonneg _) hB0)

private theorem exists_fixedPoint_henselStep {T : Type*} [NormedCommRing T] [IsUltrametricDist T]
    [NormOneClass T] [CompleteSpace T] {e v : T} {R : Polynomial T} {q B : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (h1B : 1 < B) (hqB4 : q * B ^ 4 < 1)
    (he : ‖e‖ ≤ q) (hv : ‖v‖ ≤ B) (hR : ∀ k, ‖R.coeff k‖ ≤ B) :
    ∃ yLim : T, Filter.Tendsto (fun n ↦ (fun y ↦ -v - v * e * y ^ 2 * R.eval (e * y))^[n] 0)
      Filter.atTop (𝓝 yLim) ∧ -v - v * e * yLim ^ 2 * R.eval (e * yLim) = yLim := by
  have hB0 : 0 ≤ B := zero_le_one.trans h1B.le
  have hqB1 : q * B ≤ 1 := by have : B ≤ B ^ 4 := le_self_pow₀ h1B.le (by omega); nlinarith
  let step (y : T) : T := -v - v * e * y ^ 2 * R.eval (e * y)
  have hve : ‖v * e‖ ≤ B * q := (norm_mul_le _ _).trans (mul_le_mul hv he (norm_nonneg _) hB0)
  have hself {y : T} (hy : ‖y‖ ≤ B) : ‖step y‖ ≤ B := by
    have hey : ‖e * y‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul he hy (norm_nonneg _) hq0.le).trans hqB1)
    have hReval := norm_eval_le_of_norm_le_one R hB0 hR hey
    have hy2 : ‖y ^ 2‖ ≤ B ^ 2 := (norm_pow_le y 2).trans (pow_le_pow_left₀ (norm_nonneg y) hy 2)
    have hvey2 : ‖v * e * y ^ 2‖ ≤ B * q * B ^ 2 :=
      (norm_mul_le _ _).trans (mul_le_mul hve hy2 (norm_nonneg _) (by positivity))
    have hterm : ‖v * e * y ^ 2 * R.eval (e * y)‖ ≤ B :=
      (norm_mul_le _ _).trans
        ((mul_le_mul hvey2 hReval (norm_nonneg _) (by positivity)).trans (by nlinarith))
    dsimp only [step]; rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max (-v) _).trans
      (max_le (by simpa using hv) (by simpa using hterm))
  have hlip {y z : T} (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) :
      ‖step y - step z‖ ≤ (q * B ^ 4) * ‖y - z‖ := by
    have hey : ‖e * y‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul he hy (norm_nonneg _) hq0.le).trans hqB1)
    have hez : ‖e * z‖ ≤ 1 :=
      (norm_mul_le _ _).trans ((mul_le_mul he hz (norm_nonneg _) hq0.le).trans hqB1)
    have hReval_y := norm_eval_le_of_norm_le_one R hB0 hR hey
    have hRdiff : ‖R.eval (e * y) - R.eval (e * z)‖ ≤ B * q * ‖y - z‖ := by
      refine (norm_eval_sub_eval_le R hB0 hR hey hez).trans ?_; rw [← mul_sub]
      have he_sub : ‖e * (y - z)‖ ≤ q * ‖y - z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left he_sub hB0).trans_eq (by ring)
    have hyz_add : ‖y + z‖ ≤ B := (IsUltrametricDist.norm_add_le_max y z).trans (max_le hy hz)
    have hpart1 : ‖(y - z) * (y + z) * R.eval (e * y)‖ ≤ B ^ 3 * ‖y - z‖ := by
      have h12 : ‖(y - z) * (y + z)‖ ≤ ‖y - z‖ * B :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hyz_add (norm_nonneg _))
      refine (norm_mul_le _ _).trans
        ((mul_le_mul h12 hReval_y (norm_nonneg _) (by positivity)).trans ?_)
      have : B ^ 2 ≤ B ^ 3 := by nlinarith
      nlinarith [norm_nonneg (y - z)]
    have hpart2 : ‖z ^ 2 * (R.eval (e * y) - R.eval (e * z))‖ ≤ B ^ 3 * ‖y - z‖ := by
      have hz2 : ‖z ^ 2‖ ≤ B ^ 2 := (norm_pow_le z 2).trans (pow_le_pow_left₀ (norm_nonneg z) hz 2)
      refine (norm_mul_le _ _).trans
        ((mul_le_mul hz2 hRdiff (norm_nonneg _) (by positivity)).trans ?_)
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ B ^ 3 * ‖y - z‖) hq1.le).trans_eq'
        (by ring)
    have hsum := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hpart1 hpart2)
    rw [show step y - step z =
      -(v * e) * ((y - z) * (y + z) * R.eval (e * y) + z ^ 2 * (R.eval (e * y) - R.eval (e * z)))
      by dsimp only [step]; ring]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (by simpa using hve) hsum (norm_nonneg _) (by positivity)).trans_eq (by ring))
  let ySeq (n : ℕ) : T := step^[n] 0
  have hbound (n : ℕ) : ‖ySeq n‖ ≤ B := by
    induction n with
    | zero => simpa [ySeq] using hB0
    | succ n ih => simpa only [ySeq, Function.iterate_succ_apply'] using hself ih
  have hdist (n : ℕ) : dist (ySeq n) (ySeq (n + 1)) ≤ dist (ySeq 0) (ySeq 1) * (q * B ^ 4) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show ySeq (n + 1) = step (ySeq n) from Function.iterate_succ_apply' step n 0,
        show ySeq (n + 2) = step (ySeq (n + 1)) from Function.iterate_succ_apply' step (n + 1) 0,
        dist_eq_norm]
      refine (hlip (hbound n) (hbound (n + 1))).trans ?_; rw [← dist_eq_norm, pow_succ]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring)
  obtain ⟨yLim, hyLim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (q * B ^ 4) (dist (ySeq 0) (ySeq 1)) hqB4 hdist)
  have hyLim_b : ‖yLim‖ ≤ B := le_of_tendsto' hyLim.norm hbound
  have hstep_lim : Filter.Tendsto (fun n ↦ step (ySeq n)) Filter.atTop (𝓝 (step yLim)) := by
    rw [Metric.tendsto_nhds]; intro ε hε; have hpos : 0 < q * B ^ 4 := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hyLim (ε / (q * B ^ 4)) (div_pos hε hpos)] with n hn
    rw [dist_eq_norm] at hn ⊢
    exact (hlip (hbound n) hyLim_b).trans_lt
      ((mul_lt_mul_of_pos_left hn hpos).trans_eq (mul_div_cancel₀ ε hpos.ne'))
  exact ⟨yLim, hyLim, tendsto_nhds_unique
    (by simpa only [ySeq, Function.iterate_succ_apply'] using hstep_lim)
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr hyLim)⟩

end UltrametricContraction

namespace intWashnitzerAlgebra

section Henselian

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Over a complete ultrametric normed field `K`, `intWashnitzerAlgebra σ K` is Henselian along its
Jacobson radical for every variable type `σ`. -/
instance henselianRing_jacobson (σ : Type*) :
    HenselianRing (intWashnitzerAlgebra σ K) (Ring.jacobson (intWashnitzerAlgebra σ K)) where
  jac := le_rfl
  is_henselian f hf a₀ ha₀ hder := by
    classical
    let W₀ := intWashnitzerAlgebra σ K
    have : IsLocalHom (Ideal.Quotient.mk (Ring.jacobson W₀)) := isLocalHom_of_le_jacobson le_rfl
    obtain ⟨u, hu_eq⟩ := isUnit_of_map_unit (Ideal.Quotient.mk (Ring.jacobson W₀)) _ hder
    let v : W₀ := ↑u⁻¹; have huv : (u : W₀) * v = 1 := u.mul_inv; let e : W₀ := f.eval a₀
    have he_coeff : ∀ t, ‖_root_.MvPowerSeries.coeff t (e : MvPowerSeries σ K)‖ < 1 :=
      mem_jacobson_bot_intWashnitzerAlgebra_iff.mp (by rwa [Ideal.jacobson_bot])
    have he_norm : ‖toWashnitzerAlgebra σ K e‖ < 1 :=
      (washnitzerAlgebra.norm_lt_iff (f := toWashnitzerAlgebra σ K e) (r := 1)).mpr fun t ↦ by
        rw [coe_toWashnitzerAlgebra]; exact he_coeff t
    let g : Polynomial W₀ := Polynomial.taylor a₀ f; let R : Polynomial W₀ := g.divX.divX
    have hg_decomp (x : W₀) : f.eval (a₀ + x) = e + (u : W₀) * x + x ^ 2 * R.eval x := by
      have hc1 : g.divX.coeff 0 = (u : W₀) := by
        rw [Polynomial.coeff_divX, zero_add]
        exact (Polynomial.taylor_coeff_one a₀ f).trans hu_eq.symm
      rw [add_comm, ← Polynomial.taylor_eval, show Polynomial.taylor a₀ f = g from rfl,
        (Polynomial.X_mul_divX_add g).symm, (Polynomial.X_mul_divX_add g.divX).symm,
        Polynomial.taylor_coeff_zero a₀ f, hc1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      ring
    let q : ℝ := (1 + ‖toWashnitzerAlgebra σ K e‖) / 2
    have hq_def : q = (1 + ‖toWashnitzerAlgebra σ K e‖) / 2 := rfl
    have he_nn : 0 ≤ ‖toWashnitzerAlgebra σ K e‖ := norm_nonneg _
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have he_lt_q : ∀ t, ‖_root_.MvPowerSeries.coeff t (e : MvPowerSeries σ K)‖ < q := fun t ↦ by
      have hle := washnitzerAlgebra.norm_coeff_le (toWashnitzerAlgebra σ K e) t
      rw [coe_toWashnitzerAlgebra] at hle; linarith
    have hB_near : ∀ᶠ b in 𝓝[>] (1 : ℝ), q * b ^ 4 < 1 := by
      have hcont : Continuous fun b : ℝ ↦ q * b ^ 4 := by fun_prop
      exact (hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hq1)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨B, hB_lt, h1B⟩ := (hB_near.and (self_mem_nhdsWithin (s := Set.Ioi 1))).exists
    have hB0 : 0 ≤ B := zero_le_one.trans (h1B : (1 : ℝ) < B).le
    have hw_lt_B (w : W₀) (t : σ →₀ ℕ) :
        ‖_root_.MvPowerSeries.coeff t (w : MvPowerSeries σ K)‖ < B :=
      (norm_coeff_le_one w t).trans_lt h1B
    have hev_e := eventually_isRestricted_forall_norm_coeff_mul_pow_lt
      (intWashnitzerAlgebra_le e.2) he_lt_q
    have hev_v := eventually_isRestricted_forall_norm_coeff_mul_pow_lt
      (intWashnitzerAlgebra_le v.2) (hw_lt_B v)
    have hev_R : ∀ᶠ ρ in 𝓝[>] (1 : ℝ), ∀ k ∈ (range (R.natDegree + 1) : Set ℕ),
        _root_.MvPowerSeries.IsRestricted (fun _ : σ ↦ ρ)
          ((R.coeff k : W₀) : MvPowerSeries σ K) ∧
          ∀ t, ‖_root_.MvPowerSeries.coeff t ((R.coeff k : W₀) : MvPowerSeries σ K)‖ *
            ρ ^ t.degree < B :=
      (Finset.finite_toSet (range (R.natDegree + 1))).eventually_all.mpr fun k _ ↦
        eventually_isRestricted_forall_norm_coeff_mul_pow_lt
          (intWashnitzerAlgebra_le (R.coeff k).2) (hw_lt_B (R.coeff k))
    obtain ⟨ρ, ⟨⟨⟨he_ρ, he_bound⟩, ⟨hv_ρ, hv_bound⟩⟩, hR_ρ⟩, hρ1⟩ :=
      (((hev_e.and hev_v).and hev_R).and (self_mem_nhdsWithin (s := Set.Ioi 1))).exists
    have hρ_gt : (1 : ℝ) < ρ := hρ1; have : Fact (0 < ρ) := ⟨zero_lt_one.trans hρ_gt⟩
    let eρ : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ) := ⟨e, he_ρ⟩
    let vρ : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ) := ⟨v, hv_ρ⟩
    have heρ_norm : ‖eρ‖ ≤ q := (_root_.MvPowerSeries.norm_le_iff (f := eρ)).mpr fun t ↦ by
      simpa only [Finsupp.prod_pow_eq_pow_degree] using (he_bound t).le
    have hvρ_norm : ‖vρ‖ ≤ B := (_root_.MvPowerSeries.norm_le_iff (f := vρ)).mpr fun t ↦ by
      simpa only [Finsupp.prod_pow_eq_pow_degree] using (hv_bound t).le
    let Rρ_coeff (k : ℕ) : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ) :=
      if hk : k ∈ range (R.natDegree + 1) then ⟨R.coeff k, (hR_ρ k hk).1⟩ else 0
    let Rρ : Polynomial (_root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)) :=
      ∑ k ∈ range (R.natDegree + 1), Polynomial.monomial k (Rρ_coeff k)
    have hRρ_coeff_eq (k : ℕ) : Rρ.coeff k = Rρ_coeff k := by
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial_apply]
      rw [Finset.sum_ite_eq']
      dsimp only [Rρ_coeff]
      by_cases hk : k ∈ range (R.natDegree + 1)
      · rw [ite_eq_left hk, dite_eq_left hk]
      · rw [ite_eq_right hk, dite_eq_right hk]
    have hRρ_norm (k : ℕ) : ‖Rρ.coeff k‖ ≤ B := by
      rw [hRρ_coeff_eq]; dsimp only [Rρ_coeff]; split_ifs with hk
      · exact _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by
          simpa only [Finsupp.prod_pow_eq_pow_degree] using ((hR_ρ k hk).2 t).le
      · simpa using hB0
    have hRρ_coe (k : ℕ) :
        ((Rρ.coeff k : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)) :
          MvPowerSeries σ K) = (R.coeff k : W₀) := by
      rw [hRρ_coeff_eq]; dsimp only [Rρ_coeff]; split_ifs with hk; · rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [mem_range, not_lt] at hk; omega)]; rfl
    have hReval_coe
        (zρ : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)) (zW : W₀)
        (hz : (zρ : MvPowerSeries σ K) = zW) :
        ((Rρ.eval (eρ * zρ) :
          _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)) :
            MvPowerSeries σ K) = (R.eval (e * zW) : W₀) := by
      let N := max Rρ.natDegree R.natDegree + 1
      rw [Polynomial.eval_eq_sum_range' (n := N) (by omega),
        Polynomial.eval_eq_sum_range' (n := N) (by omega)]
      push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hRρ_coe k]; congr 1; congr 1
      change (e : MvPowerSeries σ K) * (zρ : MvPowerSeries σ K) = _; rw [hz]
    obtain ⟨yLim, hyLim, hyLim_fix⟩ :=
      exists_fixedPoint_henselStep hq0 hq1 h1B hB_lt heρ_norm hvρ_norm hRρ_norm
    let stepW (y : W₀) : W₀ := -v - v * e * y ^ 2 * R.eval (e * y)
    let stepρ (y : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)) :=
      -vρ - vρ * eρ * y ^ 2 * Rρ.eval (eρ * y)
    have hy_compat (n : ℕ) :
        ((stepρ^[n] 0 : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)) :
          MvPowerSeries σ K) = (stepW^[n] 0 : W₀) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [Function.iterate_succ_apply', stepρ, stepW, AddSubgroupClass.coe_sub,
          NegMemClass.coe_neg, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
        rw [ih, hReval_coe _ _ ih]
    have hyLim_coeff_le (t : σ →₀ ℕ) :
        ‖_root_.MvPowerSeries.coeff t (yLim : MvPowerSeries σ K)‖ ≤ 1 := by
      have hct := ((_root_.MvPowerSeries.continuous_coeff_isRestrictedSubring
        (c := fun _ : σ ↦ ρ) t).tendsto yLim).comp hyLim
      refine le_of_tendsto' hct.norm fun n ↦ ?_
      dsimp only [Function.comp_apply]; rw [hy_compat n]; exact norm_coeff_le_one (stepW^[n] 0) t
    let y : W₀ := ⟨(yLim : MvPowerSeries σ K), mem_intWashnitzerAlgebra_iff.mpr
      ⟨mem_washnitzerAlgebra.mpr ⟨ρ, hρ_gt, yLim.2⟩, hyLim_coeff_le⟩⟩
    have hy_fix : stepW y = y := Subtype.ext <| by
      simpa only [stepW, y, AddSubgroupClass.coe_sub, NegMemClass.coe_neg, MulMemClass.coe_mul,
        SubmonoidClass.coe_pow, hReval_coe yLim y rfl] using
        congrArg (fun z : _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : σ ↦ ρ) ↦
          (z : MvPowerSeries σ K)) hyLim_fix
    refine ⟨a₀ + e * y, ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, hg_decomp (e * y)]
      have huy : (u : W₀) * y = -1 - e * y ^ 2 * R.eval (e * y) :=
        calc (u : W₀) * y = (u : W₀) * stepW y := by rw [hy_fix]
          _ = -((u : W₀) * v) - ((u : W₀) * v) * e * y ^ 2 * R.eval (e * y) := by
              dsimp only [stepW]; ring
          _ = -1 - e * y ^ 2 * R.eval (e * y) := by rw [huv]; ring
      calc e + (u : W₀) * (e * y) + (e * y) ^ 2 * R.eval (e * y)
          = e * (1 + (u : W₀) * y + e * y ^ 2 * R.eval (e * y)) := by ring
        _ = 0 := by rw [huy]; ring
    · rw [add_sub_cancel_left]; exact Ideal.mul_mem_right y _ ha₀

/-- For `π ∈ K°` with `‖(π : K)‖ < 1`, `(intWashnitzerAlgebra σ K, (π))` is Henselian. -/
theorem henselianRing_span {σ : Type*} {π : Ball K} (hπ1 : ‖(π : K)‖ < 1) :
    HenselianRing (intWashnitzerAlgebra σ K)
      (Ideal.span {algebraMap (Ball K) (intWashnitzerAlgebra σ K) π}) := by
  refine Ideal.henselianRing_of_le (I := Ring.jacobson (intWashnitzerAlgebra σ K)) ?_
  rw [Ideal.span_singleton_le_iff_mem, ← Ideal.jacobson_bot,
    mem_jacobson_bot_intWashnitzerAlgebra_iff]
  intro t
  classical
  rw [coe_algebraMap, _root_.MvPowerSeries.coeff_C]
  split_ifs; · exact hπ1
  · rw [norm_zero]; exact zero_lt_one

end Henselian

end intWashnitzerAlgebra

namespace weakCompletion

section HenselianPair

variable {K S : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing S] [Algebra (Ball K) S] [Algebra.FiniteType (Ball K) S]

/-- Over `O = K°`, for `π ≠ 0` with `‖(π : K)‖ < 1` and finitely generated `O`-algebra `S`,
`(weakCompletion π S, (π))` is a Henselian pair. -/
theorem henselianRing {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    HenselianRing (weakCompletion π S)
      (Ideal.span {algebraMap (Ball K) (weakCompletion π S) π}) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := Ball K) (A := S)
  have hx : Algebra.adjoin (Ball K) (Set.range ((↑) : s → S)) = ⊤ := by
    simpa only [Subtype.range_coe_subtype, Finset.setOfPred_mem] using hs
  let ψ := evalIntWashnitzerAlgebra hπ hπ1 ((↑) : s → S)
  have : HenselianRing (intWashnitzerAlgebra s K)
      (Ideal.span {algebraMap (Ball K) (intWashnitzerAlgebra s K) π}) :=
    intWashnitzerAlgebra.henselianRing_span hπ1
  have hmap : (Ideal.span {algebraMap (Ball K) (intWashnitzerAlgebra s K) π}).map ψ.toRingHom =
      Ideal.span {algebraMap (Ball K) (weakCompletion π S) π} := by
    rw [Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ψ.commutes]
  rw [← hmap]
  exact ψ.toRingHom.henselianRing_of_surjective (evalIntWashnitzerAlgebra_surjective hπ hπ1 _ hx) _

/-- Under `π ≠ 0` and `‖(π : K)‖ < 1`, `(π)` lies in `Ring.jacobson (weakCompletion π S)`. -/
theorem span_le_jacobson {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Ideal.span {algebraMap (Ball K) (weakCompletion π S) π} ≤
      Ring.jacobson (weakCompletion π S) := by
  have := henselianRing (S := S) hπ hπ1; exact HenselianRing.jac

/-- Quotienting `weakCompletion π S` by `(π)` induces a bijection on idempotents when `π ≠ 0` and
`‖(π : K)‖ < 1`. -/
theorem bijOn_quotient_mk_isIdempotentElem {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Set.BijOn (Ideal.Quotient.mk (Ideal.span {algebraMap (Ball K) (weakCompletion π S) π}))
      {e : weakCompletion π S | IsIdempotentElem e} {t | IsIdempotentElem t} := by
  have := henselianRing (S := S) hπ hπ1
  exact TauCeti.HenselianRing.bijOn_quotient_mk_isIdempotentElem _

/-- Reduction `evalOne π : S† →ₐ[K°] S ⧸ (π)` induces a bijection on idempotents when `π ≠ 0` and
`‖(π : K)‖ < 1`. -/
theorem bijOn_evalOne_isIdempotentElem {π : Ball K} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    Set.BijOn (evalOne π (S := S)) {e : weakCompletion π S | IsIdempotentElem e}
      {t : S ⧸ Ideal.span {algebraMap (Ball K) S π} | IsIdempotentElem t} := by
  let eQ := quotientEquiv π (S := S)
  have hbij_eq : Set.BijOn eQ {t | IsIdempotentElem t}
      {t : S ⧸ Ideal.span {algebraMap (Ball K) S π} | IsIdempotentElem t} :=
    ⟨fun _ ht ↦ ht.map eQ, eQ.injective.injOn, fun u hu ↦
      ⟨eQ.symm u, hu.map eQ.symm, eQ.apply_symm_apply u⟩⟩
  have hcomp : (evalOne π (S := S) :
      weakCompletion π S → S ⧸ Ideal.span {algebraMap (Ball K) S π}) =
        eQ ∘ Ideal.Quotient.mk (Ideal.span {algebraMap (Ball K) (weakCompletion π S) π}) :=
    funext fun z ↦ (quotientEquiv_mk π z).symm
  rw [hcomp]; exact hbij_eq.comp (bijOn_quotient_mk_isIdempotentElem hπ hπ1)

end HenselianPair

end weakCompletion

end TauCeti.Dagger
