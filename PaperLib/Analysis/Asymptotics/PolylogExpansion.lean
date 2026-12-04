module

public import PaperLib.Analysis.Asymptotics.ExpansiveSeries

import PaperLib.Analysis.Asymptotics.EulerMaclaurin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Euler–Maclaurin Singular Expansions for Real Polylogarithms

Reusable Layer 3 Euler–Maclaurin singular asymptotic expansions built on
`PaperLib.Analysis.Asymptotics.ExpansiveSeries`,
`PaperLib.Analysis.Asymptotics.EulerMaclaurin`, and
`TauCeti.MeasureTheory.Integral.RpowLaplace`.

## Main declarations

* `Asymptotics.exists_polylog_exp_neg_expansion`
* `Asymptotics.isBigO_boseEinsteinSum_one_one_sub_main`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### Elementary Helpers -/

private lemma one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))

private lemma exp_sub_one_eq (u : ℝ) : Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
  rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma abs_exp_neg_sub_one_le {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ u := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  linarith [Real.add_one_le_exp (-u)]

private lemma abs_setIntegral_le_of_le {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ}
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) (h : ∀ x ∈ s, |f x| ≤ g x) :
    |∫ x in s, f x| ≤ ∫ x in s, g x :=
  (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hf.norm hg hs fun x hx ↦ by rw [Real.norm_eq_abs]; exact h x hx)

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Icc (0 : ℝ) b, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ Icc (0 : ℝ) b, 0 ≤ f' x)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) b) : 0 ≤ f u :=
  h0.trans (monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).deriv ▸ hnn z (interior_subset hz))
    ⟨le_rfl, hu.1.trans hu.2⟩ hu hu.1)

private lemma sum_Icc_eq_add_Ioc_int (f : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, f (k : ℝ) = f 1 + ∑ n ∈ Finset.Ioc (1 : ℤ) (N : ℤ), f (n : ℝ) := by
  rw [show Finset.Icc 1 N = {1} ∪ Finset.Ioc 1 N by ext k; simp; omega,
    Finset.sum_union (by simp), Finset.sum_singleton, Nat.cast_one]; congr 1
  exact Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
    (fun _ hk ↦ Finset.mem_Ioc.mpr (by have := Finset.mem_Ioc.mp hk; omega))
    (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun z hz ↦ ⟨z.toNat, Finset.mem_Ioc.mpr
      (by have := Finset.mem_Ioc.mp hz; omega), Int.toNat_of_nonneg
      (by have := Finset.mem_Ioc.mp hz; omega)⟩) (fun _ _ ↦ by simp)

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, f (i + 1) = ∑ k ∈ Finset.Icc 1 N, f k :=
  Finset.sum_nbij (· + 1)
    (fun _ hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr
      (by have := Finset.mem_Icc.mp hk; omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
    (fun _ _ ↦ rfl)

private lemma integrableOn_rpow_mul_exp_neg_Ioi_zero {q η : ℝ} (hq : 0 < q) (hη : 0 < η) :
    IntegrableOn (fun x : ℝ ↦ x ^ (q - 1) * Real.exp (-η * x)) (Ioi 0) volume :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hq hη).congr_fun
    (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi

private lemma integral_rpow_mul_exp_neg_Ioi_eq {q η : ℝ} (hq : 0 < q) (hη : 0 < η) :
    ∫ x in Ioi (0 : ℝ), x ^ (q - 1) * Real.exp (-η * x) = Real.Gamma q * η ^ (-q) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hq hη
  rw [one_div, Real.inv_rpow hη.le, ← Real.rpow_neg hη.le, mul_comm] at h1
  rw [← h1]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul]

private lemma integrableOn_rpow_exp_neg_mul_Ioi_one {η : ℝ} (hη : 0 < η) (p : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-η * x)) (Ioi 1) volume := by
  refine ((integrableOn_rpow_mul_exp_neg_Ioi_zero (q := max p 0 + 1)
      (by linarith [le_max_right p 0]) hη).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
    (((continuousOn_id.rpow_const fun _ (hx : (1 : ℝ) < _) ↦
      Or.inl (zero_lt_one.trans hx).ne').mul
      (continuous_const.mul continuous_id).rexp.continuousOn).aestronglyMeasurable
      measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) p)
    (Real.exp_pos _)), add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx.le (le_max_left p 0))
    (Real.exp_nonneg _)

/-! ### Euler–Maclaurin Singular Expansions for Real Polylogarithms -/

private def polylogDerivCoeff (α : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, 0 => polylogDerivCoeff α r 0 * (α - 1 - (r : ℝ))
  | r + 1, j + 1 => polylogDerivCoeff α r (j + 1) * (α - 1 - ((r - (j + 1) : ℕ) : ℝ)) -
      polylogDerivCoeff α r j

private lemma polylogDerivCoeff_eq_zero_of_lt (α : ℝ) :
    ∀ r j : ℕ, r < j → polylogDerivCoeff α r j = 0
  | 0, 0, h => (Nat.not_lt_zero 0 h).elim
  | 0, _ + 1, _ => rfl
  | r + 1, 0, h => (Nat.not_lt_zero _ h).elim
  | r + 1, j + 1, h => by
      simp [polylogDerivCoeff, polylogDerivCoeff_eq_zero_of_lt α r (j + 1) (by omega),
        polylogDerivCoeff_eq_zero_of_lt α r j (by omega)]

private noncomputable def polylogDeriv (α η : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (r + 1),
      polylogDerivCoeff α r j * η ^ j * x ^ (α - 1 - ((r - j : ℕ) : ℝ))) * Real.exp (-η * x)

private lemma polylogDeriv_eval_zero_eta (α : ℝ) (r : ℕ) (x : ℝ) :
    polylogDeriv α 0 r x = polylogDerivCoeff α r 0 * x ^ (α - 1 - (r : ℝ)) := by
  dsimp only [polylogDeriv]; rw [neg_zero, zero_mul, Real.exp_zero, mul_one,
    Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [zero_pow hj]) (by simp)]; simp

private lemma hasDerivAt_polylogDeriv (α η : ℝ) (r : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (polylogDeriv α η r) (polylogDeriv α η (r + 1) x) x := by
  let c := polylogDerivCoeff α
  have hsum := HasDerivAt.fun_sum (u := Finset.range (r + 1)) fun j _ ↦
    (Real.hasDerivAt_rpow_const (p := α - 1 - ((r - j : ℕ) : ℝ)) (Or.inl hx.ne')).const_mul
      (c r j * η ^ j)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-η * y)) (-η * Real.exp (-η * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (-η * x)).comp x ((hasDerivAt_id x).const_mul (-η))
  refine (hsum.fun_mul hexp).congr_deriv ?_
  change _ = (∑ j ∈ Finset.range (r + 2), c (r + 1) j * η ^ j *
      x ^ (α - 1 - ((r + 1 - j : ℕ) : ℝ))) * Real.exp (-η * x)
  symm; rw [← mul_assoc _ (-η), ← add_mul]; congr 1
  have hA : ∑ j ∈ Finset.range (r + 1), c r j * η ^ j *
        ((α - 1 - ((r - j : ℕ) : ℝ)) * x ^ (α - 1 - ((r - j : ℕ) : ℝ) - 1)) =
      ∑ j ∈ Finset.range (r + 2), (c r j * (α - 1 - ((r - j : ℕ) : ℝ))) *
        η ^ j * x ^ (α - 1 - ((r + 1 - j : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ (n := r + 1),
      show c r (r + 1) = 0 from polylogDerivCoeff_eq_zero_of_lt α r (r + 1) (Nat.lt_succ_self r)]
    simp only [zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show r + 1 - j = r - j + 1 by have := Finset.mem_range.mp hj; omega]; push_cast; ring_nf
  have hB : (∑ j ∈ Finset.range (r + 1), c r j * η ^ j *
        x ^ (α - 1 - ((r - j : ℕ) : ℝ))) * (-η) =
      ∑ j ∈ Finset.range (r + 2), (if j = 0 then 0 else -c r (j - 1)) *
        η ^ j * x ^ (α - 1 - ((r + 1 - j : ℕ) : ℝ)) := by
    rw [Finset.sum_range_succ' (n := r + 1), Finset.sum_mul]
    simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  rw [hA, hB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by cases j <;> simp [c, polylogDerivCoeff]; ring

/-- **Euler–Maclaurin singular expansion for real polylogarithms**: for every $\alpha > 0$, there
exists $A \in \mathbb{R}$ such that $\sum_{k \ge 1} k^{\alpha - 1} \mathrm{e}^{-\eta k} -
\Gamma(\alpha) \eta^{-\alpha} - A = O(\eta)$ as $\eta \to 0^+$. -/
theorem exists_polylog_exp_neg_expansion {α : ℝ} (hα : 0 < α) :
    ∃ A : ℝ,
      (fun η : ℝ ↦ (∑' k : ℕ+, (k : ℝ) ^ (α - 1) * Real.exp (-η * (k : ℝ))) -
        Real.Gamma α * η ^ (-α) - A) =O[𝓝[>] 0] id := by
  let m : ℕ := ⌊α⌋₊ + 3; have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hmα : α + 2 < (m : ℝ) := by
    have := Nat.lt_floor_add_one α; dsimp only [m]; push_cast; linarith
  let a : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * _root_.bernoulli r / (r.factorial : ℝ)
  let c := polylogDerivCoeff α; let P := polylogDeriv α; let B := bernoulliPolyBound m
  have hBnn : 0 ≤ B := bernoulliPolyBound_nonneg m
  have hcont_p (η : ℝ) (r : ℕ) : ContinuousOn (P η r) (Ioi 0) :=
    (continuousOn_finsetSum _ fun _ _ ↦ continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ (hx : 0 < _) ↦ Or.inl hx.ne')).mul
      (continuous_const.mul continuous_id).rexp.continuousOn
  have hB0_int : IntegrableOn (fun x ↦ periodicBernoulli m x * P 0 m x) (Ioi 1) volume :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : α - 1 - (m : ℝ) < -1) zero_lt_one).const_mul
      (B * |c m 0|)).mono' ((measurable_periodicBernoulli m).aestronglyMeasurable.mul
        (((hcont_p 0 m).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi))
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) ↦ by
        dsimp only [P]; rw [polylogDeriv_eval_zero_eta, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _), mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_periodicBernoulli_le_bernoulliPolyBound m x)
          (by positivity))
  refine ⟨-(1 / α) + 1 / 2 - (∑ r ∈ Finset.Icc 2 m, a r * P 0 (r - 1) 1) +
    ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) * ∫ x in Ioi (1 : ℝ), periodicBernoulli m x * P 0 m x,
    ?_⟩
  have hB_abs (η x : ℝ) (hη : 0 < η) (hx : 1 < x) (j : ℕ) :
      |periodicBernoulli m x * (c m j * η ^ j * x ^ (α - 1 - ((m - j : ℕ) : ℝ)) *
        Real.exp (-η * x))| ≤
      B * |c m j| * η ^ j * (x ^ (α - 1 - ((m - j : ℕ) : ℝ)) * Real.exp (-η * x)) := by
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hη j),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (abs_periodicBernoulli_le_bernoulliPolyBound m x)
      (by positivity)).trans_eq (by dsimp only [B]; ring)
  have hBj_int (η : ℝ) (hη : 0 < η) (j : ℕ) : IntegrableOn (fun x ↦ periodicBernoulli m x *
      (c m j * η ^ j * x ^ (α - 1 - ((m - j : ℕ) : ℝ)) * Real.exp (-η * x))) (Ioi 1) volume :=
    ((integrableOn_rpow_exp_neg_mul_Ioi_one hη (α - 1 - ((m - j : ℕ) : ℝ))).const_mul
      (B * |c m j| * η ^ j)).mono'
      ((measurable_periodicBernoulli m).mul ((measurable_const.mul (measurable_id.pow_const _)).mul
        (measurable_const.mul measurable_id).exp)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ Real.norm_eq_abs _ ▸ hB_abs η x hη hx j)
  have hBη_int (η : ℝ) (hη : 0 < η) :
      IntegrableOn (fun x ↦ periodicBernoulli m x * P η m x) (Ioi 1) volume :=
    IntegrableOn.congr_fun (integrable_finsetSum (Finset.range (m + 1)) fun j _ ↦ hBj_int η hη j)
      (fun x _ ↦ by dsimp only [P, polylogDeriv, c]; rw [Finset.sum_mul, Finset.mul_sum])
      measurableSet_Ioi
  have hEM (η : ℝ) (hη : 0 < η) :
      (∑' k : ℕ+, (k : ℝ) ^ (α - 1) * Real.exp (-η * (k : ℝ))) - Real.Gamma α * η ^ (-α) =
        -(∫ x in Ioc (0 : ℝ) 1, x ^ (α - 1) * Real.exp (-η * x)) + (1 / 2) * Real.exp (-η) -
        (∑ r ∈ Finset.Icc 2 m, a r * P η (r - 1) 1) + ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ∫ x in Ioi (1 : ℝ), periodicBernoulli m x * P η m x := by
    let g : ℝ → ℝ := fun x ↦ x ^ (α - 1) * Real.exp (-η * x)
    have hf_int0 : IntegrableOn g (Ioi 0) volume := integrableOn_rpow_mul_exp_neg_Ioi_zero hα hη
    have hsplit_int : ∫ x in Ioi (1 : ℝ), g x =
        Real.Gamma α * η ^ (-α) - ∫ x in Ioc (0 : ℝ) 1, g x := by
      have hU := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf_int0.mono_set Ioc_subset_Ioi_self) (hf_int0.mono_set (Ioi_subset_Ioi zero_le_one))
      rw [Ioc_union_Ioi_eq_Ioi zero_le_one, integral_rpow_mul_exp_neg_Ioi_eq hα hη] at hU; linarith
    have hp0 (x : ℝ) : P η 0 x = g x := by simp [P, polylogDeriv, polylogDerivCoeff, g]
    have hfin (N : ℕ) (hN : 1 ≤ N) :
        ∑ k ∈ Finset.Icc 1 N, g (k : ℝ) = (∫ x in (1 : ℝ)..(N : ℝ), g x) +
          (g (N : ℝ) + Real.exp (-η)) / 2 +
          (∑ r ∈ Finset.Icc 2 m, a r * (P η (r - 1) N - P η (r - 1) 1)) +
          ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            ∫ x in (1 : ℝ)..(N : ℝ), periodicBernoulli m x * P η m x := by
      have h1 := sum_Ioc_euler_maclaurin_derivChain (D := P η) hm1 (a := (1 : ℤ)) (b := (N : ℤ))
        (by exact_mod_cast hN) (fun r _ x hx ↦ hasDerivAt_polylogDeriv α η r
          ((by norm_num : (0 : ℝ) < ((1 : ℤ) : ℝ)).trans_le hx.1))
        ((hcont_p η m).mono fun x hx ↦ (by norm_num : (0 : ℝ) < ((1 : ℤ) : ℝ)).trans_le hx.1)
      have hs := sum_Icc_eq_add_Ioc_int g hN; simp_rw [hp0, Int.cast_one, Int.cast_natCast] at h1 hs
      have hg1 : g 1 = Real.exp (-η) := by simp [g]
      linarith
    have hp_lim (r : ℕ) : Tendsto (fun N : ℕ ↦ P η r N) atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum (Finset.range (r + 1)) fun j _ ↦ by
        simpa only [mul_zero] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
          (α - 1 - ((r - j : ℕ) : ℝ)) η hη).comp tendsto_natCast_atTop_atTop).const_mul
          (c r j * η ^ j)
      simp only [Finset.sum_const_zero] at hsum
      exact hsum.congr fun N ↦ by
        dsimp only [P, polylogDeriv, c, Function.comp_apply]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hg_sum : Summable (fun k : ℕ ↦ g (k : ℝ)) := by
      simpa only [one_mul, g] using
        (isSlowlyVarying_const zero_lt_one).summable_nat_rpow_mul_exp measurable_const α hη
    have heq := tendsto_nhds_unique (show Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, g (k : ℝ))
        atTop (𝓝 (∑' k : ℕ+, g (k : ℝ))) by
      rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ g (k : ℝ))]
      exact (hg_sum.comp_injective Nat.succ_injective).hasSum.tendsto_sum_nat.congr
        (sum_range_succ_eq_sum_Icc (g ·)))
      (((((intervalIntegral_tendsto_integral_Ioi 1 (hf_int0.mono_set (Ioi_subset_Ioi zero_le_one))
          tendsto_natCast_atTop_atTop).add
        ((((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α - 1) η hη).comp
          tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := Real.exp (-η)))).div_const
            2)).add
        (tendsto_finsetSum (Finset.Icc 2 m) fun r _ ↦
          ((hp_lim (r - 1)).sub (tendsto_const_nhds (x := P η (r - 1) 1))).const_mul (a r))).add
        ((intervalIntegral_tendsto_integral_Ioi 1 (hBη_int η hη)
          tendsto_natCast_atTop_atTop).const_mul ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)))).congr'
        ((eventually_ge_atTop 1).mono fun N hN ↦ (hfin N hN).symm))
    rw [hsplit_int, zero_add, show ∑ r ∈ Finset.Icc 2 m, a r * (0 - P η (r - 1) 1) =
        -(∑ r ∈ Finset.Icc 2 m, a r * P η (r - 1) 1) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at heq; linarith
  have hterm1 : (fun η : ℝ ↦ (∫ x in Ioc (0 : ℝ) 1, x ^ (α - 1) * Real.exp (-η * x)) - 1 / α)
      =O[𝓝[>] 0] id := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1 / (α + 1), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hI (q : ℝ) (hq : 0 < q) : ∫ x in Ioc (0 : ℝ) 1, x ^ (q - 1) = 1 / q := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), Real.one_rpow, sub_zero, sub_add_cancel]
    have h1_int : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).1
    have h2_int : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * Real.exp (-η * x)) (Ioc 0 1) volume :=
      (integrableOn_rpow_mul_exp_neg_Ioi_zero hα hη).mono_set Ioc_subset_Ioi_self
    rw [← hI α hα, ← integral_sub h2_int h1_int, Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
      abs_of_pos hη]
    have hle := abs_setIntegral_le_of_le measurableSet_Ioc (h2_int.sub h1_int)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α)).1.const_mul η)
      fun x hx ↦ by
        dsimp only [Pi.sub_apply]
        rw [show x ^ (α - 1) * Real.exp (-η * x) - x ^ (α - 1) =
          x ^ (α - 1) * (Real.exp (-η * x) - 1) by ring, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hx.1 _), neg_mul]
        exact (mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_le (mul_pos hη hx.1).le)
          (Real.rpow_nonneg hx.1.le _)).trans_eq
          (by rw [mul_left_comm, ← Real.rpow_add_one hx.1.ne', sub_add_cancel])
    have hα_int : ∫ x in Ioc (0 : ℝ) 1, x ^ α = 1 / (α + 1) := by
      simpa only [add_sub_cancel_right] using hI (α + 1) (by linarith)
    rw [integral_const_mul, hα_int] at hle
    exact hle.trans_eq (mul_comm η (1 / (α + 1)))
  have hterm2 : (fun η : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-η) - 1 / 2) =O[𝓝[>] 0] id := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1 / 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hη,
      show (1 / 2 : ℝ) * Real.exp (-η) - 1 / 2 = (1 / 2) * (Real.exp (-η) - 1) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_le hη.le) (by norm_num)
  have hterm3 : (fun η : ℝ ↦ ∑ r ∈ Finset.Icc 2 m, a r * (P η (r - 1) 1 - P 0 (r - 1) 1))
      =O[𝓝[>] 0] id := by
    refine IsBigO.fun_sum fun r hr ↦ IsBigO.const_mul_left ?_ (a r)
    have hr0 : 0 < r := by have := Finset.mem_Icc.mp hr; omega
    have h0 : (fun η : ℝ ↦ c (r - 1) 0 * (Real.exp (-η) - 1)) =O[𝓝[>] 0] id := by
      rw [Asymptotics.isBigO_iff]; refine ⟨|c (r - 1) 0|, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hη, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_le hη.le) (abs_nonneg _)
    have hj : (fun η : ℝ ↦ ∑ j ∈ Finset.Ico 1 r, c (r - 1) j * η ^ j * Real.exp (-η))
        =O[𝓝[>] 0] id := IsBigO.fun_sum fun j hj ↦ by
      rw [Asymptotics.isBigO_iff]; refine ⟨|c (r - 1) j|, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with η (hη : 0 < η) (hη1 : η < 1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hη, abs_mul, abs_mul, abs_pow,
        abs_of_pos hη, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith))).trans (mul_le_mul_of_nonneg_left
          ((pow_le_pow_of_le_one hη.le hη1.le (Finset.mem_Ico.mp hj).1).trans_eq (pow_one η))
          (abs_nonneg _))
    refine (h0.add hj).congr_left fun η ↦ ?_
    dsimp only [P]; rw [polylogDeriv_eval_zero_eta]; dsimp only [polylogDeriv, c]
    rw [show r - 1 + 1 = r by omega, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hr0,
      add_mul, Finset.sum_mul]; simp only [Real.one_rpow, mul_one, pow_zero]; ring
  have hterm4 : (fun η : ℝ ↦ (∫ x in Ioi (1 : ℝ), periodicBernoulli m x * P η m x) -
      ∫ x in Ioi (1 : ℝ), periodicBernoulli m x * P 0 m x) =O[𝓝[>] 0] id := by
    have h0_sub (η : ℝ) (hη : 0 < η) : IntegrableOn (fun x ↦ periodicBernoulli m x *
        (c m 0 * x ^ (α - 1 - (m : ℝ)) * (Real.exp (-η * x) - 1))) (Ioi 1) volume :=
      ((hBj_int η hη 0).sub hB0_int).congr_fun (fun x _ ↦ by
        dsimp only [Pi.sub_apply, P, c]
        rw [polylogDeriv_eval_zero_eta, pow_zero, mul_one, Nat.sub_zero]; ring) measurableSet_Ioi
    have h0 : (fun η : ℝ ↦ ∫ x in Ioi (1 : ℝ), periodicBernoulli m x *
        (c m 0 * x ^ (α - 1 - (m : ℝ)) * (Real.exp (-η * x) - 1))) =O[𝓝[>] 0] id := by
      have h0_int : IntegrableOn (fun x : ℝ ↦ x ^ (α - (m : ℝ))) (Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      rw [Asymptotics.isBigO_iff]; refine ⟨B * |c m 0| * ∫ x in Ioi (1 : ℝ), x ^ (α - (m : ℝ)), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hη]
      refine (abs_setIntegral_le_of_le measurableSet_Ioi (h0_sub η hη)
        (h0_int.const_mul (B * |c m 0| * η)) fun x (hx : 1 < x) ↦ ?_).trans_eq
        (by rw [integral_const_mul]; ring)
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _), neg_mul,
        mul_assoc |c m 0|]
      exact (mul_le_mul (abs_periodicBernoulli_le_bernoulliPolyBound m x)
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
          (abs_exp_neg_sub_one_le (mul_pos hη hx0).le) (Real.rpow_nonneg hx0.le _)).trans_eq
          (show x ^ (α - 1 - (m : ℝ)) * (η * x) = η * x ^ (α - (m : ℝ)) by
            rw [mul_left_comm, ← Real.rpow_add_one hx0.ne']; congr 2; ring)) (abs_nonneg (c m 0)))
        (by positivity) hBnn).trans_eq (by dsimp only [B]; ring)
    have hj : (fun η : ℝ ↦ ∑ j ∈ Finset.Ico 1 (m + 1), ∫ x in Ioi (1 : ℝ), periodicBernoulli m x *
        (c m j * η ^ j * x ^ (α - 1 - ((m - j : ℕ) : ℝ)) * Real.exp (-η * x))) =O[𝓝[>] 0] id :=
      IsBigO.fun_sum fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        have hm_sub : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm
        rw [Asymptotics.isBigO_iff]
        by_cases hj2 : j ≤ 2
        · have hp : α - 1 - ((m - j : ℕ) : ℝ) < -1 := by
            have : (j : ℝ) ≤ 2 := by exact_mod_cast hj2
            linarith
          refine ⟨B * |c m j| * ∫ x in Ioi (1 : ℝ), x ^ (α - 1 - ((m - j : ℕ) : ℝ)), ?_⟩
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with η (hη : 0 < η) (hη1 : η < 1)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hη]
          refine (abs_setIntegral_le_of_le measurableSet_Ioi (hBj_int η hη j)
            ((integrableOn_Ioi_rpow_of_lt hp zero_lt_one).const_mul (B * |c m j| * η))
            fun x (hx : 1 < x) ↦ (hB_abs η x hη hx j).trans <|
              (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
                (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
                (Real.exp_le_one_iff.mpr (by nlinarith))) (by positivity)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                ((pow_le_pow_of_le_one hη.le hη1.le hj1).trans_eq (pow_one η))
                (by positivity)) (Real.rpow_nonneg (zero_lt_one.trans hx).le _))).trans_eq
            (by rw [integral_const_mul]; ring)
        · have hq : (0 : ℝ) < ((j - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hq_cast : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := Nat.cast_sub (by omega)
          refine ⟨B * |c m j| * Real.Gamma ((j - 2 : ℕ) : ℝ), ?_⟩
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with η (hη : 0 < η) (hη1 : η < 1)
          have hq_int := integrableOn_rpow_mul_exp_neg_Ioi_zero hq hη
          rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hη]
          have h1 := (abs_setIntegral_le_of_le measurableSet_Ioi (hBj_int η hη j)
            ((hq_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (B * |c m j| * η ^ j))
            fun x (hx : 1 < x) ↦ (hB_abs η x hη hx j).trans <| mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx.le
                (by linarith : α - 1 - ((m - j : ℕ) : ℝ) ≤ ((j - 2 : ℕ) : ℝ) - 1))
                (Real.exp_nonneg _)) (by positivity)).trans_eq (integral_const_mul _ _)
          have h2 : ∫ x in Ioi (1 : ℝ), x ^ (((j - 2 : ℕ) : ℝ) - 1) * Real.exp (-η * x) ≤
              Real.Gamma ((j - 2 : ℕ) : ℝ) * η ^ (-((j - 2 : ℕ) : ℝ)) :=
            integral_rpow_mul_exp_neg_Ioi_eq hq hη ▸ setIntegral_mono_set hq_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
                mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))
              (Ioi_subset_Ioi zero_le_one).eventuallySubset
          have hpow : η ^ j * η ^ (-((j - 2 : ℕ) : ℝ)) ≤ η := by
            rw [← Real.rpow_natCast η j, ← Real.rpow_add hη, hq_cast,
              show (j : ℝ) + -((j : ℝ) - 2) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
            nlinarith
          exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans <|
            (by ring : B * |c m j| * η ^ j * (Real.Gamma ((j - 2 : ℕ) : ℝ) *
                η ^ (-((j - 2 : ℕ) : ℝ))) = (B * |c m j| * Real.Gamma ((j - 2 : ℕ) : ℝ)) *
                (η ^ j * η ^ (-((j - 2 : ℕ) : ℝ)))).le.trans
              (mul_le_mul_of_nonneg_left hpow
                (mul_nonneg (mul_nonneg hBnn (abs_nonneg _)) (Real.Gamma_pos_of_pos hq).le))
    refine (h0.add hj).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [← integral_sub (hBη_int η hη) hB0_int, ← integral_finsetSum (Finset.Ico 1 (m + 1))
      fun j _ ↦ hBj_int η hη j, ← integral_add (h0_sub η hη)
      (integrable_finsetSum (Finset.Ico 1 (m + 1)) fun j _ ↦ hBj_int η hη j)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only [P, c]; rw [polylogDeriv_eval_zero_eta]; dsimp only [polylogDeriv]
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), add_mul,
      Finset.sum_mul, mul_add, Finset.mul_sum]; simp only [pow_zero, mul_one, Nat.sub_zero]; ring
  refine (((hterm1.neg_left.add hterm2).sub hterm3).add
    (hterm4.const_mul_left ((-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [hEM η hη, show ∑ r ∈ Finset.Icc 2 m, a r * (P η (r - 1) 1 - P 0 (r - 1) 1) =
    (∑ r ∈ Finset.Icc 2 m, a r * P η (r - 1) 1) - (∑ r ∈ Finset.Icc 2 m, a r * P 0 (r - 1) 1) by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; linarith

private lemma integral_Ioi_div_exp_sub_one :
    ∫ u in Ioi (0 : ℝ), u / (Real.exp u - 1) = Real.pi ^ 2 / 6 := by
  let f : ℕ → ℝ → ℝ := fun n u ↦ u * Real.exp (-((n + 1 : ℕ) : ℝ) * u)
  have hf_int (n : ℕ) : IntegrableOn (f n) (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_Ioi_zero two_pos (Nat.cast_pos.mpr (Nat.succ_pos n))).congr_fun
      (fun _ _ ↦ by dsimp only [f]; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one])
      measurableSet_Ioi
  have hf_val (n : ℕ) : ∫ u in Ioi (0 : ℝ), f n u = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 := integral_rpow_mul_exp_neg_Ioi_eq two_pos (Nat.cast_pos.mpr (Nat.succ_pos n))
    simp_rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.Gamma_two, one_mul] at h1
    rw [h1, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
      Real.rpow_natCast, one_div]
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖f n u‖) :=
    (hasSum_zeta_two.summable.comp_injective Nat.succ_injective).congr fun n ↦ by
      rw [Function.comp_apply, ← hf_val n]
      exact (setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
        dsimp only [f]; rw [Real.norm_eq_abs, abs_of_pos (mul_pos hu (Real.exp_pos _))]).symm
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u (hu : 0 < u) ↦
      show u / (Real.exp u - 1) = ∑' n : ℕ, f n u by
        rw [show u / (Real.exp u - 1) = (u * Real.exp (-u)) * (1 - Real.exp (-u))⁻¹ by
            rw [exp_sub_one_eq, div_mul_eq_div_div, div_eq_mul_inv (u / Real.exp u), div_eq_mul_inv,
              ← Real.exp_neg],
          ← tsum_geometric_of_lt_one (Real.exp_nonneg (-u))
            (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)), ← tsum_mul_left]
        exact tsum_congr fun n ↦ by
          dsimp only [f]; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast
          ring),
    ← integral_tsum_of_summable_integral_norm hf_int hnorm_sum]
  simp_rw [hf_val]; have h0 := hasSum_zeta_two.tsum_eq
  rw [Summable.tsum_eq_zero_add hasSum_zeta_two.summable] at h0; simpa using h0

/-- **Exact divisor-series Euler–Maclaurin expansion** ($\gamma = \beta = 1$): as $\xi \to 0^+$,
`boseEinsteinSum 1 1 ξ - (π² / 6) * ξ⁻² + (1 / 2) * ξ⁻¹ = O(1)`. -/
theorem isBigO_boseEinsteinSum_one_one_sub_main :
    (fun ξ : ℝ ↦ boseEinsteinSum 1 1 ξ - (Real.pi ^ 2 / 6) * ξ ^ (-2 : ℝ) +
      (1 / 2 : ℝ) * ξ ^ (-1 : ℝ)) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ u / (Real.exp u - 1)
  let g' : ℝ → ℝ := fun u ↦ ((1 - u) * Real.exp u - 1) / (Real.exp u - 1) ^ 2
  let g'' : ℝ → ℝ := fun u ↦ Real.exp u * ((u - 2) * Real.exp u + u + 2) / (Real.exp u - 1) ^ 3
  have hexp_ne (u : ℝ) (hu : 0 < u) : Real.exp u - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
  have hg1 (u : ℝ) (hu : 0 < u) : HasDerivAt g (g' u) u := by
    convert (hasDerivAt_id' u).fun_div ((Real.hasDerivAt_exp u).sub_const 1) (hexp_ne u hu) using 1
    ring
  have hg2 (u : ℝ) (hu : 0 < u) : HasDerivAt g' (g'' u) u := by
    convert ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_mul
      (Real.hasDerivAt_exp u)).sub_const 1).fun_div
      (((Real.hasDerivAt_exp u).sub_const 1).fun_pow 2) (pow_ne_zero 2 (hexp_ne u hu)) using 1
    dsimp only [g'']; field_simp [hexp_ne u hu]; ring
  have hh_pos (u : ℝ) (hu : 0 < u) : 0 ≤ (u - 2) * Real.exp u + u + 2 :=
    nonneg_of_hasDerivAt_nonneg (f := fun z ↦ (z - 2) * Real.exp z + z + 2)
      (f' := fun z ↦ (z - 1) * Real.exp z + 1) (by norm_num)
      (fun z _ ↦ by convert ((((hasDerivAt_id' z).sub_const 2).fun_mul
        (Real.hasDerivAt_exp z)).fun_add (hasDerivAt_id' z)).add_const 2 using 1; ring)
      (fun y hy ↦ nonneg_of_hasDerivAt_nonneg (f := fun z ↦ (z - 1) * Real.exp z + 1)
        (f' := fun z ↦ z * Real.exp z) (by norm_num)
        (fun z _ ↦ by convert (((hasDerivAt_id' z).sub_const 1).fun_mul
          (Real.hasDerivAt_exp z)).add_const 1 using 1; ring)
        (fun z hz ↦ mul_nonneg hz.1 (Real.exp_nonneg z)) hy) ⟨hu.le, le_rfl⟩
  have hsum3 (u : ℝ) (hu : 0 < u) : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have := Real.sum_le_exp_of_nonneg hu.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
  have hg_approx (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) : |g u - (1 - u / 2)| ≤ (1 / 4) * u ^ 2 := by
    have hden : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu0)
    rw [show g u - (1 - u / 2) = ((u - 2) * Real.exp u + u + 2) / (2 * (Real.exp u - 1)) by
        dsimp only [g]; field_simp [hden.ne']; ring,
      abs_of_nonneg (div_nonneg (hh_pos u hu0) (by positivity))]
    exact (div_le_div₀ (by positivity)
      (by nlinarith [hsum3 u hu0] : (u - 2) * Real.exp u + u + 2 ≤ u ^ 3 / 2)
      (by positivity : (0 : ℝ) < 2 * u) (by linarith [Real.add_one_le_exp u])).trans_eq
      (by field_simp [hu0.ne']; ring)
  have hg'_bounds (u : ℝ) (hu : 0 < u) : -(1 / 2 : ℝ) ≤ g' u ∧ g' u ≤ 0 := by
    have hden : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_ne_zero (hexp_ne u hu)
    have hexp_inv : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by
      have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_nonneg u)
      linarith) hden.le⟩
    rw [show g' u = ((1 - u) * Real.exp u - 1) / (Real.exp u - 1) ^ 2 from rfl, ← neg_div,
      le_div_iff₀ hden]
    have hpos : 0 < 1 + u + u ^ 2 / 2 := by positivity
    have hinv : Real.exp (-u) ≤ (1 + u + u ^ 2 / 2)⁻¹ :=
      Real.exp_neg u ▸ inv_anti₀ hpos (hsum3 u hu)
    have h2u : 2 * u ≤ Real.exp u - Real.exp (-u) := by
      have : 0 ≤ 1 + u + u ^ 2 / 2 - (1 + u + u ^ 2 / 2)⁻¹ - 2 * u := by
        rw [show 1 + u + u ^ 2 / 2 - (1 + u + u ^ 2 / 2)⁻¹ - 2 * u =
          u ^ 4 / (4 * (1 + u + u ^ 2 / 2)) by field_simp [hpos.ne']; ring]; positivity
      linarith [hsum3 u hu]
    have hmul := mul_le_mul_of_nonneg_right h2u (Real.exp_nonneg u)
    rw [sub_mul, hexp_inv] at hmul; nlinarith
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun u : ℝ ↦ 2 * u⁻¹) ((eventually_gt_atTop (0 : ℝ)).mono
      fun u (hu0 : 0 < u) ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (div_pos hu0 (by linarith [Real.one_lt_exp_iff.mpr hu0]))]
        exact (div_le_div_of_nonneg_left hu0.le (by positivity : (0 : ℝ) < u ^ 2 / 2)
          (by linarith [hsum3 u hu0])).trans_eq (by field_simp [hu0.ne']))
      (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  have hcont_g'' : ContinuousOn g'' (Ioi 0) :=
    (continuousOn_id.rexp.mul (((continuousOn_id.sub continuousOn_const).mul
      continuousOn_id.rexp).add continuousOn_id |>.add continuousOn_const)).div
      ((continuousOn_id.rexp.sub continuousOn_const).pow 3)
      fun u (hu : 0 < u) ↦ pow_ne_zero 3 (hexp_ne u hu)
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ξ (hξ : 0 < ξ) (hξ1 : ξ < 1)
  have hg_int0 : IntegrableOn g (Ioi 0) volume :=
    (integrableOn_boseEinsteinKernel (γ := 1) (β := 1) (by norm_num)).congr_fun
      (fun u (hu : 0 < u) ↦ by
        dsimp only [g]; rw [Real.rpow_one, Real.rpow_one, exp_sub_one_eq, Real.exp_neg]
        field_simp [(Real.exp_pos u).ne', (one_sub_exp_neg_pos hu).ne']) measurableSet_Ioi
  have hd2_ξ (x : ℝ) (hx : 1 ≤ x) : HasDerivAt (fun y : ℝ ↦ ξ * g' (ξ * y))
      (ξ ^ 2 * g'' (ξ * x)) x := by
    simpa [Function.comp_def, mul_comm, mul_assoc, pow_two] using
      ((hg2 (ξ * x) (mul_pos hξ (zero_lt_one.trans_le hx))).comp x
        ((hasDerivAt_id' x).const_mul ξ)).const_mul ξ
  have hEM_fin_est (N : ℕ) (hN : 1 ≤ N) :
      |(∑ k ∈ Finset.Icc 1 N, g (ξ * (k : ℝ))) - (∫ x in (1 : ℝ)..(N : ℝ), g (ξ * x)) -
        g ξ / 2| ≤ g (ξ * (N : ℝ)) / 2 + ξ / 8 := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hcont'' : ContinuousOn (fun x : ℝ ↦ ξ ^ 2 * g'' (ξ * x)) (Icc (1 : ℝ) (N : ℝ)) :=
      continuousOn_const.mul (hcont_g''.comp (continuousOn_const.mul continuousOn_id)
        fun _ hx ↦ mul_pos hξ (zero_lt_one.trans_le hx.1))
    have h1 := trapezoidal_euler_maclaurin_second_order_derivChain (f := fun x ↦ g (ξ * x))
      (f' := fun x ↦ ξ * g' (ξ * x)) (f'' := fun x ↦ ξ ^ 2 * g'' (ξ * x)) (a := (1 : ℤ))
      (b := (N : ℤ)) (by exact_mod_cast hN) (fun x hx ↦ by
        simpa [Function.comp_def, mul_comm] using (hg1 (ξ * x)
          (mul_pos hξ (zero_lt_one.trans_le (by simpa using hx.1)))).comp x
            ((hasDerivAt_id' x).const_mul ξ))
      (fun x hx ↦ hd2_ξ x (by simpa using hx.1)) (by simpa using hcont'')
    have hs := sum_Icc_eq_add_Ioc_int (fun x ↦ g (ξ * x)) hN
    simp only [Int.cast_one, Int.cast_natCast, mul_one] at h1 hs
    have hftc : ∫ x in (1 : ℝ)..(N : ℝ), ξ ^ 2 * g'' (ξ * x) = ξ * g' (ξ * (N : ℝ)) - ξ * g' ξ := by
      simpa [mul_one] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hd2_ξ x (by
        rw [uIcc_of_le h1N] at hx; exact hx.1)) (hcont''.intervalIntegrable_of_Icc h1N)
    let B := ∫ x in (1 : ℝ)..(N : ℝ), periodicBernoulli 2 x * (ξ ^ 2 * g'' (ξ * x))
    have hB_le : |B| ≤ ξ / 12 := by
      have hnn (x : ℝ) (hx : x ∈ Ioc (1 : ℝ) (N : ℝ)) : 0 ≤ ξ ^ 2 * g'' (ξ * x) :=
        mul_nonneg (sq_nonneg ξ) (div_nonneg (mul_nonneg (Real.exp_nonneg _)
          (hh_pos _ (mul_pos hξ (zero_lt_one.trans hx.1)))) (pow_nonneg (sub_pos.mpr
            (Real.one_lt_exp_iff.mpr (mul_pos hξ (zero_lt_one.trans hx.1)))).le 3))
      have hB_int : IntegrableOn (fun x : ℝ ↦ periodicBernoulli 2 x * (ξ ^ 2 * g'' (ξ * x)))
          (Ioc 1 (N : ℝ)) volume :=
        (((hcont''.intervalIntegrable_of_Icc h1N).1.norm.const_mul (1 / 6)).mono'
          ((measurable_periodicBernoulli 2).aestronglyMeasurable.mul
            ((hcont''.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
          ((ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_periodicBernoulli_two_le x) (abs_nonneg _)))
      have hm := abs_setIntegral_le_of_le measurableSet_Ioc hB_int
        ((hcont''.intervalIntegrable_of_Icc h1N).1.const_mul (1 / 6)) fun x hx ↦ by
          rw [abs_mul, abs_of_nonneg (hnn x hx)]
          exact mul_le_mul_of_nonneg_right (abs_periodicBernoulli_two_le x) (hnn x hx)
      rw [← intervalIntegral.integral_of_le h1N, integral_const_mul,
        ← intervalIntegral.integral_of_le h1N, hftc] at hm
      nlinarith [(hg'_bounds ξ hξ).1, (hg'_bounds (ξ * (N : ℝ)) (by positivity)).2]
    have hgN_nn : 0 ≤ g (ξ * (N : ℝ)) := div_nonneg (by positivity)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).le
    have hg'_diff : |ξ * g' (ξ * (N : ℝ)) - ξ * g' ξ| ≤ ξ := by
      have hA := hg'_bounds (ξ * (N : ℝ)) (by positivity); have hB := hg'_bounds ξ hξ
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [show (∑ k ∈ Finset.Icc 1 N, g (ξ * (k : ℝ))) - (∫ x in (1 : ℝ)..(N : ℝ), g (ξ * x)) -
        g ξ / 2 = g (ξ * (N : ℝ)) / 2 + (ξ * g' (ξ * (N : ℝ)) - ξ * g' ξ) / 12 - (1 / 2) * B by
      dsimp only [B]; linarith]
    have htri : |g (ξ * (N : ℝ)) / 2 + (ξ * g' (ξ * (N : ℝ)) - ξ * g' ξ) / 12 - (1 / 2) * B| ≤
        g (ξ * (N : ℝ)) / 2 + |ξ * g' (ξ * (N : ℝ)) - ξ * g' ξ| / 12 + (1 / 2) * |B| := by
      refine (abs_sub _ _).trans <| (add_le_add (abs_add_le _ _) le_rfl).trans_eq ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ g (ξ * (N : ℝ)) / 2), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hsum_g : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, g (ξ * (k : ℝ))) atTop
      (𝓝 (ξ * boseEinsteinSum 1 1 ξ)) := by
    have hterm_g (k : ℕ) : ξ * (((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) * Real.exp (-ξ * ((k + 1 : ℕ) : ℝ)) /
        (1 - Real.exp (-ξ * ((k + 1 : ℕ) : ℝ))) ^ (1 : ℝ)) = g (ξ * ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [g]; rw [Real.rpow_one, Real.rpow_one, exp_sub_one_eq, neg_mul, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne', (one_sub_exp_neg_pos (by positivity)).ne']
    rw [boseEinsteinSum_def, tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) *
      Real.exp (-ξ * (k : ℝ)) / (1 - Real.exp (-ξ * (k : ℝ))) ^ (1 : ℝ)), ← tsum_mul_left,
      tsum_congr hterm_g]
    exact ((((summable_pnat_iff_summable_succ (f := fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) *
      Real.exp (-ξ * (k : ℝ)) / (1 - Real.exp (-ξ * (k : ℝ))) ^ (1 : ℝ))).mp
      (summable_boseEinsteinTerm 1 1 hξ)).mul_left ξ).congr hterm_g).hasSum.tendsto_sum_nat.congr
      (sum_range_succ_eq_sum_Icc (fun k ↦ g (ξ * (k : ℝ))))
  have hEM_lim_est : |ξ * boseEinsteinSum 1 1 ξ - (∫ x in Ioi (1 : ℝ), g (ξ * x)) - g ξ / 2| ≤
      ξ / 8 :=
    le_of_tendsto_of_tendsto (((hsum_g.sub (intervalIntegral_tendsto_integral_Ioi 1
      ((integrableOn_Ioi_comp_mul_left_iff g 1 hξ).mpr
        (hg_int0.mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ ξ * 1))))
      tendsto_natCast_atTop_atTop)).sub tendsto_const_nhds).abs)
      (by simpa using ((hg_lim.comp ((tendsto_id.const_mul_atTop hξ).comp
        tendsto_natCast_atTop_atTop)).div_const 2).add (tendsto_const_nhds (x := ξ / 8)))
      ((eventually_ge_atTop 1).mono hEM_fin_est)
  have hcov : ∫ x in Ioi (1 : ℝ), g (ξ * x) =
      ξ⁻¹ * (Real.pi ^ 2 / 6 - ∫ u in Ioc (0 : ℝ) ξ, g u) := by
    have h1 := integral_comp_mul_left_Ioi' g (1 : ℝ) hξ; rw [smul_eq_mul, mul_one] at h1
    have hU := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_int0.mono_set Ioc_subset_Ioi_self) (hg_int0.mono_set (Ioi_subset_Ioi hξ.le))
    rw [Ioc_union_Ioi_eq_Ioi hξ.le, integral_Ioi_div_exp_sub_one] at hU
    rw [eq_inv_mul_iff_mul_eq₀ hξ.ne', h1]; linarith
  have hlin_int : IntegrableOn (fun u : ℝ ↦ 1 - u / 2) (Ioc 0 ξ) volume :=
    (continuous_const.sub (continuous_id.div_const 2)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hsub_int : ∫ u in Ioc (0 : ℝ) ξ, g u =
      (ξ - ξ ^ 2 / 4) + ∫ u in Ioc (0 : ℝ) ξ, (g u - (1 - u / 2)) := by
    have h_lin : ∫ u in Ioc (0 : ℝ) ξ, (1 - u / 2) = ξ - ξ ^ 2 / 4 := by
      rw [← intervalIntegral.integral_of_le hξ.le, intervalIntegral.integral_sub
        (f := fun _ ↦ (1 : ℝ)) (g := fun u ↦ u / 2) intervalIntegrable_const
        ((continuous_id.div_const 2).intervalIntegrable _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_div, integral_id]
      simp only [smul_eq_mul, sub_zero, mul_one]; ring
    have h1 := integral_add hlin_int ((hg_int0.mono_set Ioc_subset_Ioi_self).sub hlin_int)
    dsimp only [Pi.sub_apply] at h1; rw [← h_lin, ← h1]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hI_est : |∫ u in Ioc (0 : ℝ) ξ, (g u - (1 - u / 2))| ≤ (1 / 12) * ξ ^ 3 := by
    have hq_int : IntegrableOn (fun u : ℝ ↦ (1 / 4 : ℝ) * u ^ 2) (Ioc 0 ξ) volume :=
      (continuousOn_const.mul (continuousOn_id.pow 2)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h1 := abs_setIntegral_le_of_le measurableSet_Ioc
      ((hg_int0.mono_set Ioc_subset_Ioi_self).sub hlin_int) hq_int
      fun u hu ↦ hg_approx u hu.1 (hu.2.trans hξ1.le)
    dsimp only [Pi.sub_apply] at h1
    have hpow : ∫ u in Ioc (0 : ℝ) ξ, (1 / 4 : ℝ) * u ^ 2 = (1 / 12) * ξ ^ 3 := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hξ.le, integral_pow]; norm_num; ring
    linarith
  let E := ξ * boseEinsteinSum 1 1 ξ - (∫ x in Ioi (1 : ℝ), g (ξ * x)) - g ξ / 2
  let J := ∫ u in Ioc (0 : ℝ) ξ, (g u - (1 - u / 2))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, show ξ ^ (-2 : ℝ) = (ξ ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hξ.le, Real.rpow_natCast],
    Real.rpow_neg_one, show boseEinsteinSum 1 1 ξ - (Real.pi ^ 2 / 6) * (ξ ^ 2)⁻¹ +
      (1 / 2 : ℝ) * ξ⁻¹ = ξ⁻¹ * (E - ξ⁻¹ * J + (1 / 2) * (g ξ - (1 - ξ / 2))) by
      dsimp only [E, J]; rw [hcov, hsub_int]; field_simp [hξ.ne']; ring,
    abs_mul, abs_of_pos (inv_pos.mpr hξ), inv_mul_le_iff₀ hξ]
  have htri : |E - ξ⁻¹ * J + (1 / 2) * (g ξ - (1 - ξ / 2))| ≤
      |E| + ξ⁻¹ * |J| + (1 / 2) * |g ξ - (1 - ξ / 2)| := by
    refine (abs_add_le _ _).trans <| (add_le_add (abs_sub _ _) le_rfl).trans_eq ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hξ), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hI' : ξ⁻¹ * |J| ≤ (1 / 12) * ξ ^ 2 :=
    (mul_le_mul_of_nonneg_left hI_est (inv_pos.mpr hξ).le).trans_eq (by field_simp [hξ.ne'])
  nlinarith [hg_approx ξ hξ hξ1.le]

end Asymptotics
