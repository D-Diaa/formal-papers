module

public import PaperLib.Analysis.Distribution.PeriodicGevrey.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spectral Multipliers, Gevrey Difference Bounds, Stream-Function Operators, and Compact Truncations

Linear spectral-operator, calculus, and finite-mode approximation theory on mean-free periodic
Gevrey–Sobolev spaces `PaperLib.PeriodicGevrey.PeriodicGevreySpace`:

1. **Lattice `p`-series**: for `p > d`, `∑' k ≠ 0, |k|^{-p}` converges to `latticeSumConst d p > 0`.
2. **Levermore–Oliver Gevrey difference inequality**: mean-value bound for
   `|ξ^r exp(φ ξ) - η^r exp(φ η)|` (`r ≥ 1`, `φ ≥ 0`, `ξ, η ≥ 0`) with `gevreyDiffConst r`,
   specialized to lattice weights `gevreyWeight r 1 φ`.
3. **Spectral multipliers & derivatives**: isometric `fracLaplacian α` and `gevreyExpOp δ`, sharp
   regularity trade `gevreyTradeCLM` (`(α / δ)^α`), and `partialDerivCLM j` matching `fderiv`.
4. **Planar stream-velocity calculus (`d = 2`)**: isometric `perpGradCLM`, `laplacianSubOneCLM`
   (`Δ - 1`) and `invLaplacianSubOneCLM` (`(Δ - 1)⁻¹`), and contractive `streamVelCLM`.
5. **Frequency truncation & compactness**: `modeBox d N`, `freqTrunc N`, `freqTruncLift`,
   exponential/polynomial tail bounds, and Rellich–Kondrachov / Gevrey compactness.

## Main declarations

* Lattice `p`-series: `PaperLib.PeriodicGevrey.summable_freqNorm_inv_rpow`,
  `PaperLib.PeriodicGevrey.summable_freqNorm_inv_two_mul_sub_three_halves`,
  `PaperLib.PeriodicGevrey.latticeSumConst`, `PaperLib.PeriodicGevrey.latticeSumConst_pos`.
* Gevrey difference bounds: `PaperLib.PeriodicGevrey.gevreyDiffConst`,
  `PaperLib.PeriodicGevrey.abs_rpow_mul_exp_sub_le`,
  `PaperLib.PeriodicGevrey.abs_gevreyWeight_sub_le`.
* Multipliers & derivatives: `PaperLib.PeriodicGevrey.fracLaplacian`,
  `PaperLib.PeriodicGevrey.gevreyExpOp`, `PaperLib.PeriodicGevrey.gevreyTradeCLM`,
  `PaperLib.PeriodicGevrey.gevrey_trade_rpow`, `PaperLib.PeriodicGevrey.gevrey_trade_half`,
  `PaperLib.PeriodicGevrey.partialDerivCLM`,
  `PaperLib.PeriodicGevrey.fderiv_eval_eq_eval_partialDerivCLM`.
* Planar stream-velocity operators: `PaperLib.PeriodicGevrey.perpGradCLM`,
  `PaperLib.PeriodicGevrey.norm_perpGradCLM_eq`, `PaperLib.PeriodicGevrey.isDivFree_perpGradCLM`,
  `PaperLib.PeriodicGevrey.laplacianSubOneCLM`, `PaperLib.PeriodicGevrey.invLaplacianSubOneCLM`,
  `PaperLib.PeriodicGevrey.streamVelCLM`, `PaperLib.PeriodicGevrey.norm_streamVelCLM_le`,
  `PaperLib.PeriodicGevrey.streamVel_eq_and_norm_sq_le`.
* Truncation & compactness: `PaperLib.PeriodicGevrey.modeBox`, `PaperLib.PeriodicGevrey.freqTrunc`,
  `PaperLib.PeriodicGevrey.tendsto_freqTrunc`, `PaperLib.PeriodicGevrey.freqTruncLift`,
  `PaperLib.PeriodicGevrey.norm_inclusion_sub_freqTrunc_exp_le`,
  `PaperLib.PeriodicGevrey.isCompactOperator_freqTruncLift`,
  `PaperLib.PeriodicGevrey.isCompactOperator_inclusion_of_lt`,
  `PaperLib.PeriodicGevrey.isCompactOperator_inclusion_of_phi_lt`.

## References

* C. Foias and R. Temam, *J. Funct. Anal.* 87 (1989), doi:10.1016/0022-1236(89)90015-3.
* C. D. Levermore and M. Oliver, *J. Differential Equations* 133 (1997), doi:10.1006/jdeq.1996.3200.
* I. Kukavica and V. Vicol, *Proc. Amer. Math. Soc.* 137 (2009),
  doi:10.1090/s0002-9939-08-09693-7.
* L. Rodino, *Linear Partial Differential Operators in Gevrey Spaces*, World Scientific, 1993,
  doi:10.1142/1550.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, doi:10.1007/978-3-642-16830-7.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace PaperLib.PeriodicGevrey

/-! ### 1. Lattice Frequency `p`-Series Summability -/

section LatticePSeries

private theorem freqNorm_inv_ite_nonneg {d : ℕ} (p : ℝ) (k : Fin d → ℤ) :
    0 ≤ (if k = 0 then (0 : ℝ) else freqNorm k ^ (-p)) := by
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (freqNorm_nonneg k) (-p)

/-- For `p > d`, the nonzero-mode lattice `p`-series `k ↦ |k|^{-p}` is summable over `ℤᵈ`. -/
theorem summable_freqNorm_inv_rpow {d : ℕ} {p : ℝ} (hp : (d : ℝ) < p) :
    Summable fun k : Fin d → ℤ ↦ if k = 0 then (0 : ℝ) else freqNorm k ^ (-p) := by
  have hp_pos : 0 < p := (Nat.cast_nonneg d).trans_lt hp
  have hp2 : (d : ℝ) / 2 < p / 2 := by linarith
  have hbase :=
    (PeriodicBox.summable_inv_one_add_freqSq_rpow (twoPiVec d) hp2).mul_left ((2 : ℝ) ^ (p / 2))
  refine Summable.of_nonneg_of_le (freqNorm_inv_ite_nonneg p) (fun k ↦ ?_) hbase
  split_ifs with hk
  · exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg (twoPiVec d) k]) _)
  · rw [freqSq_twoPiVec, ← freqNorm_sq]
    have ht1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
    have ht0 : 0 < freqNorm k := zero_lt_one.trans_le ht1
    have hsq1 : 1 ≤ freqNorm k ^ 2 := one_le_pow₀ ht1
    have hrp : (2 * freqNorm k ^ 2) ^ (-(p / 2)) ≤ (1 + freqNorm k ^ 2) ^ (-(p / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 (by positivity))
    have h2t : (2 * freqNorm k ^ 2) ^ (-(p / 2)) =
        (2 : ℝ) ^ (-(p / 2)) * freqNorm k ^ (-p) := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast (freqNorm k) 2,
        ← Real.rpow_mul ht0.le]; congr 2; ring
    rw [h2t, Real.rpow_neg zero_le_two] at hrp
    exact (inv_mul_le_iff₀ (by positivity)).1 hrp

/-- Specialization of `summable_freqNorm_inv_rpow` to `p = 2 * (r - 3 / 2)` when
`d / 2 + 3 / 2 < r`. -/
theorem summable_freqNorm_inv_two_mul_sub_three_halves {d : ℕ} {r : ℝ}
    (hr : (d : ℝ) / 2 + 3 / 2 < r) :
    Summable fun k : Fin d → ℤ ↦
      if k = 0 then (0 : ℝ) else freqNorm k ^ (-(2 * (r - 3 / 2))) :=
  summable_freqNorm_inv_rpow (by linarith)

/-- Lattice zeta sum `∑' k ≠ 0, |k|^{-p}` over `ℤᵈ \ {0}`. -/
def latticeSumConst (d : ℕ) (p : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, if k = 0 then (0 : ℝ) else freqNorm k ^ (-p)

theorem latticeSumConst_def (d : ℕ) (p : ℝ) :
    latticeSumConst d p = ∑' k : Fin d → ℤ, if k = 0 then (0 : ℝ) else freqNorm k ^ (-p) := by rfl

/-- `latticeSumConst d p` is nonnegative for all `d` and `p`. -/
theorem latticeSumConst_nonneg (d : ℕ) (p : ℝ) : 0 ≤ latticeSumConst d p := by
  rw [latticeSumConst_def]; exact tsum_nonneg (freqNorm_inv_ite_nonneg p)

/-- When `0 < d` and `d < p`, `latticeSumConst d p` is strictly positive. -/
theorem latticeSumConst_pos {d : ℕ} {p : ℝ} (hd : 0 < d) (hp : (d : ℝ) < p) :
    0 < latticeSumConst d p := by
  rw [latticeSumConst_def]
  let k₀ : Fin d → ℤ := fun _ ↦ 1
  have hk₀ : k₀ ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, hd⟩; simp [k₀] at h0
  refine (summable_freqNorm_inv_rpow hp).tsum_pos (freqNorm_inv_ite_nonneg p) k₀ ?_
  simp only [hk₀, ↓reduceIte]; exact Real.rpow_pos_of_pos (freqNorm_pos_of_ne_zero hk₀) (-p)

end LatticePSeries

/-! ### 2. Levermore–Oliver Algebraic Gevrey Difference Inequality -/

section GevreyDifference

/-- Constant `(r + 1) * 2^r` in the Levermore–Oliver Gevrey weight difference inequality. -/
def gevreyDiffConst (r : ℝ) : ℝ := (r + 1) * (2 : ℝ) ^ r

theorem gevreyDiffConst_def (r : ℝ) :
    gevreyDiffConst r = (r + 1) * (2 : ℝ) ^ r := by rfl

/-- `gevreyDiffConst r` is strictly positive whenever `1 ≤ r`. -/
theorem gevreyDiffConst_pos {r : ℝ} (hr : 1 ≤ r) : 0 < gevreyDiffConst r := by
  rw [gevreyDiffConst_def]
  have : 0 < r + 1 := by linarith
  positivity

private theorem add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (by positivity) hmax hp
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
  · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

private theorem deriv_rpow_exp_bound {r φ c ξ η : ℝ} (hr : 1 ≤ r) (hφ : 0 ≤ φ)
    (hη : 0 ≤ η) (hc0 : 0 < c) (hcM : c ≤ |ξ - η| + η) :
    (r * c ^ (r - 1) + φ * c ^ r) * Real.exp (φ * c) ≤
      gevreyDiffConst r *
        ((|ξ - η| ^ (r - 1) + η ^ (r - 1)) +
          φ * (|ξ - η| ^ r + η ^ r) * Real.exp (φ * (|ξ - η| + η))) := by
  have hexp_le : Real.exp (φ * c) ≤ 1 + φ * c * Real.exp (φ * c) := by
    have h1 : 1 - φ * c ≤ Real.exp (-(φ * c)) := by linarith [Real.add_one_le_exp (-(φ * c))]
    have h2 : (1 - φ * c) * Real.exp (φ * c) ≤ Real.exp (-(φ * c)) * Real.exp (φ * c) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have hcr : c * c ^ (r - 1) = c ^ r := by
    rw [← Real.rpow_one_add' hc0.le (by linarith)]; congr 1; ring
  have hstep1 : (r * c ^ (r - 1) + φ * c ^ r) * Real.exp (φ * c) ≤
      (r + 1) * (c ^ (r - 1) + φ * c ^ r * Real.exp (φ * c)) := by
    have hc_nonneg : 0 ≤ c ^ (r - 1) := Real.rpow_nonneg hc0.le _
    have hmul : c ^ (r - 1) * Real.exp (φ * c) ≤ c ^ (r - 1) + φ * c ^ r * Real.exp (φ * c) := by
      calc
        c ^ (r - 1) * Real.exp (φ * c)
          ≤ c ^ (r - 1) * (1 + φ * c * Real.exp (φ * c)) :=
            mul_le_mul_of_nonneg_left hexp_le hc_nonneg
        _ = c ^ (r - 1) + φ * (c * c ^ (r - 1)) * Real.exp (φ * c) := by ring
        _ = c ^ (r - 1) + φ * c ^ r * Real.exp (φ * c) := by rw [hcr]
    have hrmul : r * (c ^ (r - 1) * Real.exp (φ * c)) ≤
        r * (c ^ (r - 1) + φ * c ^ r * Real.exp (φ * c)) :=
      mul_le_mul_of_nonneg_left hmul (by linarith)
    calc
      (r * c ^ (r - 1) + φ * c ^ r) * Real.exp (φ * c)
        = r * (c ^ (r - 1) * Real.exp (φ * c)) + φ * c ^ r * Real.exp (φ * c) := by ring
      _ ≤ r * (c ^ (r - 1) + φ * c ^ r * Real.exp (φ * c)) +
            (c ^ (r - 1) + φ * c ^ r * Real.exp (φ * c)) :=
          add_le_add hrmul (le_add_of_nonneg_left hc_nonneg)
      _ = (r + 1) * (c ^ (r - 1) + φ * c ^ r * Real.exp (φ * c)) := by ring
  set δ := |ξ - η|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hc_r1 : c ^ (r - 1) ≤ (2 : ℝ) ^ r * (δ ^ (r - 1) + η ^ (r - 1)) := by
    have h1 : c ^ (r - 1) ≤ (δ + η) ^ (r - 1) := Real.rpow_le_rpow hc0.le hcM (by linarith)
    have h2 := add_rpow_le_two_rpow_mul hδ hη (by linarith : 0 ≤ r - 1)
    have h2pow : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ r :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h2pow (by positivity)))
  have hc_r : c ^ r ≤ (2 : ℝ) ^ r * (δ ^ r + η ^ r) :=
    (Real.rpow_le_rpow hc0.le hcM (by linarith)).trans
      (add_rpow_le_two_rpow_mul hδ hη (by linarith))
  have hexpM : Real.exp (φ * c) ≤ Real.exp (φ * (δ + η)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcM hφ)
  have hprod : φ * c ^ r * Real.exp (φ * c) ≤
      (2 : ℝ) ^ r * (φ * (δ ^ r + η ^ r) * Real.exp (φ * (δ + η))) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hc_r hφ) hexpM (Real.exp_nonneg _)
      (by positivity)).trans_eq (by ring)
  refine hstep1.trans ?_
  rw [gevreyDiffConst_def, mul_assoc (r + 1)]
  exact mul_le_mul_of_nonneg_left ((add_le_add hc_r1 hprod).trans_eq (by ring)) (by linarith)

/-- **Levermore–Oliver algebraic Gevrey difference inequality** (`1 ≤ r`, `0 ≤ φ`, `0 ≤ ξ, η`). -/
theorem abs_rpow_mul_exp_sub_le {r φ ξ η : ℝ} (hr : 1 ≤ r) (hφ : 0 ≤ φ) (hξ : 0 ≤ ξ)
    (hη : 0 ≤ η) :
    |ξ ^ r * Real.exp (φ * ξ) - η ^ r * Real.exp (φ * η)| ≤
      gevreyDiffConst r * |ξ - η| *
        ((|ξ - η| ^ (r - 1) + η ^ (r - 1)) +
          φ * (|ξ - η| ^ r + η ^ r) * Real.exp (φ * (|ξ - η| + η))) := by
  rcases eq_or_ne ξ η with rfl | hne
  · simp
  · let g : ℝ → ℝ := fun t ↦ t ^ r * Real.exp (φ * t)
    let g' : ℝ → ℝ := fun t ↦ (r * t ^ (r - 1) + φ * t ^ r) * Real.exp (φ * t)
    have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inr hr)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (φ * s)) (Real.exp (φ * t) * (φ * 1)) t :=
        ((hasDerivAt_id t).const_mul φ).exp
      convert h1.mul h2 using 1; dsimp only [g']; ring
    have hg_cont : Continuous g :=
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    let a := min ξ η
    let b := max ξ η
    have hab : a < b := min_lt_max.2 hne
    have ha0 : 0 ≤ a := le_min hξ hη
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hab hg_cont.continuousOn
      fun t _ ↦ hg_deriv t
    have hc0 : 0 < c := ha0.trans_lt hc_mem.1
    have hb_le : b ≤ |ξ - η| + η :=
      max_le (by linarith [le_abs_self (ξ - η)]) (le_add_of_nonneg_left (abs_nonneg _))
    have hcM : c ≤ |ξ - η| + η := hc_mem.2.le.trans hb_le
    have hab_diff : b - a = |ξ - η| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le, abs_of_neg (sub_neg.2 hlt)]
      · simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le, abs_of_pos (sub_pos.2 hgt)]
    have hg_diff : |g ξ - g η| = |g b - g a| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le, abs_sub_comm]
      · simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le]
    have hg'_nonneg : 0 ≤ g' c := mul_nonneg
      (add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hc0.le _))
        (mul_nonneg hφ (Real.rpow_nonneg hc0.le _))) (Real.exp_nonneg _)
    have hmvt : |g b - g a| = |ξ - η| * g' c := by
      have hmul : g b - g a = g' c * (b - a) :=
        ((eq_div_iff (sub_ne_zero.2 hab.ne')).1 hc_eq).symm
      rw [hmul, abs_mul, abs_of_nonneg hg'_nonneg, abs_of_pos (sub_pos.2 hab), hab_diff, mul_comm]
    calc
      |g ξ - g η| = |ξ - η| * g' c := hg_diff.trans hmvt
      _ ≤ |ξ - η| * (gevreyDiffConst r *
            ((|ξ - η| ^ (r - 1) + η ^ (r - 1)) +
              φ * (|ξ - η| ^ r + η ^ r) * Real.exp (φ * (|ξ - η| + η)))) :=
        mul_le_mul_of_nonneg_left (deriv_rpow_exp_bound hr hφ hη hc0 hcM) (abs_nonneg _)
      _ = _ := by ring

/-- Lattice corollary of `abs_rpow_mul_exp_sub_le` for `gevreyWeight r 1 φ` at nonzero modes. -/
theorem abs_gevreyWeight_sub_le {d : ℕ} {r φ : ℝ} (hr : 1 ≤ r) (hφ : 0 ≤ φ)
    {j k : Fin d → ℤ} (hk : k ≠ 0) (hjk : j + k ≠ 0) :
    |gevreyWeight r 1 φ (j + k) - gevreyWeight r 1 φ k| ≤
      gevreyDiffConst r * freqNorm j *
        ((freqNorm j ^ (r - 1) + freqNorm k ^ (r - 1)) +
          φ * (freqNorm j ^ r + freqNorm k ^ r) *
            Real.exp (φ * (freqNorm j + freqNorm k))) := by
  rw [gevreyWeight_of_ne_zero r 1 φ hjk, gevreyWeight_of_ne_zero r 1 φ hk]
  simp only [div_one, Real.rpow_one]
  have hdiff : |freqNorm (j + k) - freqNorm k| ≤ freqNorm j := by
    simpa only [add_sub_cancel_right] using abs_freqNorm_sub_le (j + k) k
  refine (abs_rpow_mul_exp_sub_le hr hφ (freqNorm_nonneg (j + k)) (freqNorm_nonneg k)).trans ?_
  have hC : 0 ≤ gevreyDiffConst r := (gevreyDiffConst_pos hr).le
  have h1 : |freqNorm (j + k) - freqNorm k| ^ (r - 1) ≤ freqNorm j ^ (r - 1) :=
    Real.rpow_le_rpow (abs_nonneg _) hdiff (by linarith)
  have h2 : |freqNorm (j + k) - freqNorm k| ^ r ≤ freqNorm j ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) hdiff (by linarith)
  have h3 : Real.exp (φ * (|freqNorm (j + k) - freqNorm k| + freqNorm k)) ≤
      Real.exp (φ * (freqNorm j + freqNorm k)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hφ)
  have hinner :
      (|freqNorm (j + k) - freqNorm k| ^ (r - 1) + freqNorm k ^ (r - 1)) +
        φ * (|freqNorm (j + k) - freqNorm k| ^ r + freqNorm k ^ r) *
          Real.exp (φ * (|freqNorm (j + k) - freqNorm k| + freqNorm k)) ≤
      (freqNorm j ^ (r - 1) + freqNorm k ^ (r - 1)) +
        φ * (freqNorm j ^ r + freqNorm k ^ r) * Real.exp (φ * (freqNorm j + freqNorm k)) := by
    refine add_le_add (by linarith) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hφ) h3
      (Real.exp_nonneg _) (mul_nonneg hφ (add_nonneg (Real.rpow_nonneg (freqNorm_nonneg j) r)
        (Real.rpow_nonneg (freqNorm_nonneg k) r)))
  have hnn_lhs : 0 ≤ (|freqNorm (j + k) - freqNorm k| ^ (r - 1) + freqNorm k ^ (r - 1)) +
      φ * (|freqNorm (j + k) - freqNorm k| ^ r + freqNorm k ^ r) *
        Real.exp (φ * (|freqNorm (j + k) - freqNorm k| + freqNorm k)) :=
    add_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (freqNorm_nonneg k) _))
      (mul_nonneg (mul_nonneg hφ (add_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
        (Real.rpow_nonneg (freqNorm_nonneg k) r))) (Real.exp_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff hC) hinner hnn_lhs
    (mul_nonneg hC (freqNorm_nonneg j))

end GevreyDifference

/-! ### 3. Fractional Laplacian, Gevrey Weight Shift, Regularity Trade, and Partial Derivatives -/

section SpectralOperators

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Isometric cast along equality of Sobolev regularity parameters `r₁ = r₂`. -/
def castOrder {r₁ r₂ s φ : ℝ} (h : r₁ = r₂) :
    PeriodicGevreySpace d r₁ s φ E ≃ₗᵢ[ℂ] PeriodicGevreySpace d r₂ s φ E :=
  h ▸ LinearIsometryEquiv.refl ℂ (PeriodicGevreySpace d r₁ s φ E)

@[simp] theorem castOrder_coeff {r₁ r₂ s φ : ℝ} (h : r₁ = r₂)
    (u : PeriodicGevreySpace d r₁ s φ E) (k : Fin d → ℤ) :
    (castOrder h u).coeff k = u.coeff k := by subst h; rfl

private theorem hasSum_norm_sq_fracLaplacian {r s φ : ℝ}
    (u : PeriodicGevreySpace d r s φ E) (β : ℝ) :
    HasSum (fun k : Fin d → ℤ ↦ gevreyWeight (r - 2 * β) s φ k ^ 2 *
      ‖if k = 0 then (0 : E) else ((freqNorm k ^ (2 * β) : ℝ) : ℂ) • u.coeff k‖ ^ 2)
      (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (freqNorm_nonneg k) _)]
    have hk0 : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
    have hw : gevreyWeight (r - 2 * β) s φ k * freqNorm k ^ (2 * β) = gevreyWeight r s φ k := by
      rw [gevreyWeight_of_ne_zero _ s φ hk, gevreyWeight_of_ne_zero r s φ hk]
      calc
        freqNorm k ^ (r - 2 * β) * Real.exp (φ * freqNorm k ^ (1 / s)) * freqNorm k ^ (2 * β)
          = (freqNorm k ^ (r - 2 * β) * freqNorm k ^ (2 * β)) *
              Real.exp (φ * freqNorm k ^ (1 / s)) := by ring
        _ = freqNorm k ^ r * Real.exp (φ * freqNorm k ^ (1 / s)) := by
              rw [← Real.rpow_add hk0]; congr 2; ring
    calc
      gevreyWeight (r - 2 * β) s φ k ^ 2 * (freqNorm k ^ (2 * β) * ‖u.coeff k‖) ^ 2
        = (gevreyWeight (r - 2 * β) s φ k * freqNorm k ^ (2 * β)) ^ 2 * ‖u.coeff k‖ ^ 2 := by ring
      _ = gevreyWeight r s φ k ^ 2 * ‖u.coeff k‖ ^ 2 := by rw [hw]

private def fracLaplacianAux {r₁ r₂ s φ : ℝ} (β : ℝ) (h : r₁ = r₂ + 2 * β)
    (u : PeriodicGevreySpace d r₁ s φ E) : PeriodicGevreySpace d r₂ s φ E where
  coeff k := if k = 0 then 0 else ((freqNorm k ^ (2 * β) : ℝ) : ℂ) • u.coeff k
  coeff_zero := by simp
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    have hsum := (hasSum_norm_sq_fracLaplacian u β).summable
    have hr2 : r₂ = r₁ - 2 * β := by linarith
    subst hr2
    convert hsum using 1; ext k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _), mul_pow]

/-- Fractional negative Laplacian `(-Δ)^α` multiplying nonzero mode `k` by `|k|^{2α}`. -/
def fracLaplacian {r s φ : ℝ} (α : ℝ) :
    PeriodicGevreySpace d (r + 2 * α) s φ E ≃ₗᵢ[ℂ] PeriodicGevreySpace d r s φ E where
  toFun := fracLaplacianAux α rfl
  invFun := fracLaplacianAux (-α) (by ring)
  map_add' u v := by ext k; simp only [fracLaplacianAux, add_coeff]; split_ifs <;> simp [smul_add]
  map_smul' c u := by
    ext k; simp only [fracLaplacianAux, smul_coeff, RingHom.id_apply]
    split_ifs
    · simp
    · exact smul_comm _ c (u.coeff k)
  left_inv u := by
    ext k; dsimp only [fracLaplacianAux]; split_ifs with hk
    · subst hk; simp
    · have hk0 : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hk0]
      have hz : 2 * -α + 2 * α = 0 := by ring
      rw [hz, Real.rpow_zero, Complex.ofReal_one, one_smul]
  right_inv v := by
    ext k; dsimp only [fracLaplacianAux]; split_ifs with hk
    · subst hk; simp
    · have hk0 : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add hk0]
      have hz : 2 * α + 2 * -α = 0 := by ring
      rw [hz, Real.rpow_zero, Complex.ofReal_one, one_smul]
  norm_map' u := by
    change ‖fracLaplacianAux α rfl u‖ = ‖u‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := hasSum_norm_sq (fracLaplacianAux α rfl u)
    have h2 := hasSum_norm_sq_fracLaplacian u α
    have hr_eq : r + 2 * α - 2 * α = r := by ring
    rw [hr_eq] at h2; exact h1.unique h2

theorem fracLaplacian_def {r s φ : ℝ} (α : ℝ) (u : PeriodicGevreySpace d (r + 2 * α) s φ E) :
    (fracLaplacian α u).coeff =
      fun k ↦ if k = 0 then 0 else ((freqNorm k ^ (2 * α) : ℝ) : ℂ) • u.coeff k := by rfl

@[simp, grind =] theorem fracLaplacian_coeff {r s φ : ℝ} (α : ℝ)
    (u : PeriodicGevreySpace d (r + 2 * α) s φ E) (k : Fin d → ℤ) :
    (fracLaplacian α u).coeff k =
      if k = 0 then 0 else ((freqNorm k ^ (2 * α) : ℝ) : ℂ) • u.coeff k := by rfl

theorem norm_fracLaplacian {r s φ : ℝ} (α : ℝ)
    (u : PeriodicGevreySpace d (r + 2 * α) s φ E) :
    ‖fracLaplacian α u‖ = ‖u‖ := (fracLaplacian α).norm_map u

/-- `fracLaplacian α` preserves `IsRealHermitian J`. -/
theorem IsRealHermitian.fracLaplacian {r s φ : ℝ} {J : E ≃ₗᵢ[ℝ] E} (α : ℝ)
    {u : PeriodicGevreySpace d (r + 2 * α) s φ E} (hu : IsRealHermitian J u) :
    IsRealHermitian J (PaperLib.PeriodicGevrey.fracLaplacian α u) := by
  rw [isRealHermitian_iff] at hu ⊢; intro k
  simp only [fracLaplacian_coeff, neg_eq_zero]
  split_ifs
  · simp
  · rw [freqNorm_neg, Complex.coe_smul, Complex.coe_smul, hu k, J.map_smul]

/-- `fracLaplacian α` preserves `IsDivFree`. -/
theorem IsDivFree.fracLaplacian {r s φ : ℝ} (α : ℝ)
    {u : PeriodicGevreySpace d (r + 2 * α) s φ (EuclideanSpace ℂ (Fin d))} (hu : IsDivFree u) :
    IsDivFree (PaperLib.PeriodicGevrey.fracLaplacian α u) := by
  rw [isDivFree_iff] at hu ⊢; intro k
  by_cases hk : k = 0
  · subst hk; simp
  · have h :
        (∑ j : Fin d, ((k j : ℝ) : ℂ) * (PaperLib.PeriodicGevrey.fracLaplacian α u).coeff k j) =
          ((freqNorm k ^ (2 * α) : ℝ) : ℂ) * ∑ j : Fin d, ((k j : ℝ) : ℂ) * u.coeff k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [fracLaplacian_coeff, hk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h, hu k, mul_zero]

/-- Homogeneous fractional power `|∇|^r = (-Δ)^{r/2}` onto `PeriodicGevreySpace d 0 s φ E`. -/
def homogLaplacianToZero {r s φ : ℝ} :
    PeriodicGevreySpace d r s φ E ≃ₗᵢ[ℂ] PeriodicGevreySpace d 0 s φ E :=
  (castOrder (by ring : r = 0 + 2 * (r / 2))).trans (fracLaplacian (r / 2))

theorem norm_homogLaplacianToZero {r s φ : ℝ} (u : PeriodicGevreySpace d r s φ E) :
    ‖homogLaplacianToZero u‖ = ‖u‖ := homogLaplacianToZero.norm_map u

private theorem hasSum_norm_sq_gevreyExpOp {r s φ : ℝ}
    (u : PeriodicGevreySpace d r s φ E) (δ : ℝ) :
    HasSum (fun k : Fin d → ℤ ↦ gevreyWeight r s (φ - δ) k ^ 2 *
      ‖if k = 0 then (0 : E) else (Real.exp (δ * freqNorm k ^ (1 / s)) : ℂ) • u.coeff k‖ ^ 2)
      (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hw : gevreyWeight r s (φ - δ) k * Real.exp (δ * freqNorm k ^ (1 / s)) =
        gevreyWeight r s φ k := by
      rw [gevreyWeight_of_ne_zero r s (φ - δ) hk, gevreyWeight_of_ne_zero r s φ hk, mul_assoc,
        ← Real.exp_add]; congr 2; ring
    calc
      gevreyWeight r s (φ - δ) k ^ 2 *
          (Real.exp (δ * freqNorm k ^ (1 / s)) * ‖u.coeff k‖) ^ 2
        = (gevreyWeight r s (φ - δ) k * Real.exp (δ * freqNorm k ^ (1 / s))) ^ 2 *
            ‖u.coeff k‖ ^ 2 := by ring
      _ = gevreyWeight r s φ k ^ 2 * ‖u.coeff k‖ ^ 2 := by rw [hw]

private def gevreyExpOpAux {r s φ₁ φ₂ : ℝ} (δ : ℝ) (h : φ₁ = φ₂ + δ)
    (u : PeriodicGevreySpace d r s φ₁ E) : PeriodicGevreySpace d r s φ₂ E where
  coeff k := if k = 0 then 0 else (Real.exp (δ * freqNorm k ^ (1 / s)) : ℂ) • u.coeff k
  coeff_zero := by simp
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    have hsum := (hasSum_norm_sq_gevreyExpOp u δ).summable
    have hφ2 : φ₂ = φ₁ - δ := by linarith
    subst hφ2; convert hsum using 1; ext k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _), mul_pow]

/-- Exponential Gevrey multiplier `exp(δ |k|^{1/s})` shifting radius `φ + δ` to `φ`. -/
def gevreyExpOp {r s φ : ℝ} (δ : ℝ) :
    PeriodicGevreySpace d r s (φ + δ) E ≃ₗᵢ[ℂ] PeriodicGevreySpace d r s φ E where
  toFun := gevreyExpOpAux δ rfl
  invFun := gevreyExpOpAux (-δ) (by ring)
  map_add' u v := by ext k; simp only [gevreyExpOpAux, add_coeff]; split_ifs <;> simp [smul_add]
  map_smul' c u := by
    ext k; simp only [gevreyExpOpAux, smul_coeff, RingHom.id_apply]
    split_ifs
    · simp
    · exact smul_comm _ c (u.coeff k)
  left_inv u := by
    ext k; dsimp only [gevreyExpOpAux]; split_ifs with hk
    · subst hk; simp
    · rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      have hz : -δ * freqNorm k ^ (1 / s) + δ * freqNorm k ^ (1 / s) = 0 := by ring
      rw [hz, Real.exp_zero, Complex.ofReal_one, one_smul]
  right_inv v := by
    ext k; dsimp only [gevreyExpOpAux]; split_ifs with hk
    · subst hk; simp
    · rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      have hz : δ * freqNorm k ^ (1 / s) + -δ * freqNorm k ^ (1 / s) = 0 := by ring
      rw [hz, Real.exp_zero, Complex.ofReal_one, one_smul]
  norm_map' u := by
    change ‖gevreyExpOpAux δ rfl u‖ = ‖u‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := hasSum_norm_sq (gevreyExpOpAux δ rfl u)
    have h2 := hasSum_norm_sq_gevreyExpOp u δ
    have hφ_eq : φ + δ - δ = φ := by ring
    rw [hφ_eq] at h2; exact h1.unique h2

theorem gevreyExpOp_def {r s φ : ℝ} (δ : ℝ) (u : PeriodicGevreySpace d r s (φ + δ) E) :
    (gevreyExpOp δ u).coeff =
      fun k ↦ if k = 0 then 0 else (Real.exp (δ * freqNorm k ^ (1 / s)) : ℂ) • u.coeff k := by rfl

@[simp, grind =] theorem gevreyExpOp_coeff {r s φ : ℝ} (δ : ℝ)
    (u : PeriodicGevreySpace d r s (φ + δ) E) (k : Fin d → ℤ) :
    (gevreyExpOp δ u).coeff k =
      if k = 0 then 0 else (Real.exp (δ * freqNorm k ^ (1 / s)) : ℂ) • u.coeff k := by rfl

theorem norm_gevreyExpOp {r s φ : ℝ} (δ : ℝ)
    (u : PeriodicGevreySpace d r s (φ + δ) E) :
    ‖gevreyExpOp δ u‖ = ‖u‖ := (gevreyExpOp δ).norm_map u

/-- `gevreyExpOp δ` preserves `IsRealHermitian J`. -/
theorem IsRealHermitian.gevreyExpOp {r s φ : ℝ} {J : E ≃ₗᵢ[ℝ] E} (δ : ℝ)
    {u : PeriodicGevreySpace d r s (φ + δ) E} (hu : IsRealHermitian J u) :
    IsRealHermitian J (PaperLib.PeriodicGevrey.gevreyExpOp δ u) := by
  rw [isRealHermitian_iff] at hu ⊢; intro k
  simp only [gevreyExpOp_coeff, neg_eq_zero]
  split_ifs
  · simp
  · rw [freqNorm_neg, Complex.coe_smul, Complex.coe_smul, hu k, J.map_smul]

/-- `gevreyExpOp δ` preserves `IsDivFree`. -/
theorem IsDivFree.gevreyExpOp {r s φ : ℝ} (δ : ℝ)
    {u : PeriodicGevreySpace d r s (φ + δ) (EuclideanSpace ℂ (Fin d))} (hu : IsDivFree u) :
    IsDivFree (PaperLib.PeriodicGevrey.gevreyExpOp δ u) := by
  rw [isDivFree_iff] at hu ⊢; intro k
  by_cases hk : k = 0
  · subst hk; simp
  · have h :
        (∑ j : Fin d, ((k j : ℝ) : ℂ) * (PaperLib.PeriodicGevrey.gevreyExpOp δ u).coeff k j) =
          (Real.exp (δ * freqNorm k ^ (1 / s)) : ℂ) *
            ∑ j : Fin d, ((k j : ℝ) : ℂ) * u.coeff k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [gevreyExpOp_coeff, hk, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h, hu k, mul_zero]

private theorem gevreyWeight_trade_le {r α s φ δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) {k : Fin d → ℤ} (hk : k ≠ 0) :
    gevreyWeight (r + α) s φ k ≤ (α / δ) ^ α * gevreyWeight r s (φ + δ) k := by
  set t := freqNorm k
  have ht1 : 1 ≤ t := one_le_freqNorm_of_ne_zero hk
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hts : t ≤ t ^ (1 / s) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 (one_le_one_div hs₀ hs₁)
  have hexp_base : δ / α * t ≤ Real.exp (δ / α * t) := by
    linarith [Real.add_one_le_exp (δ / α * t)]
  have hrpow : (δ / α * t) ^ α ≤ Real.exp (δ * t ^ (1 / s)) := by
    have h1 : (δ / α * t) ^ α ≤ (Real.exp (δ / α * t)) ^ α :=
      Real.rpow_le_rpow (by positivity) hexp_base hα.le
    have h2 : (Real.exp (δ / α * t)) ^ α = Real.exp (δ * t) := by
      rw [← Real.exp_mul]; congr 1; field_simp [hα.ne']
    exact (h1.trans_eq h2).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts hδ.le))
  have htα : t ^ α ≤ (α / δ) ^ α * Real.exp (δ * t ^ (1 / s)) := by
    rw [Real.mul_rpow (by positivity) ht0.le] at hrpow
    have hinv : ((δ / α) ^ α)⁻¹ = (α / δ) ^ α := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [← hinv]
    exact (le_inv_mul_iff₀ (by positivity)).2 hrpow
  rw [gevreyWeight_of_ne_zero (r + α) s φ hk, gevreyWeight_of_ne_zero r s (φ + δ) hk,
    Real.rpow_add ht0, add_mul, Real.exp_add]
  calc
    t ^ r * t ^ α * Real.exp (φ * t ^ (1 / s))
      = t ^ α * (t ^ r * Real.exp (φ * t ^ (1 / s))) := by ring
    _ ≤ ((α / δ) ^ α * Real.exp (δ * t ^ (1 / s))) * (t ^ r * Real.exp (φ * t ^ (1 / s))) :=
      mul_le_mul_of_nonneg_right htα (by positivity)
    _ = (α / δ) ^ α *
          (t ^ r * (Real.exp (φ * t ^ (1 / s)) * Real.exp (δ * t ^ (1 / s)))) := by ring

private def gevreyTradeAux {r α s φ δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (u : PeriodicGevreySpace d r s (φ + δ) E) :
    PeriodicGevreySpace d (r + α) s φ E where
  coeff := u.coeff
  coeff_zero := u.coeff_zero
  memℓp := by
    refine (u.memℓp.const_smul ((α / δ) ^ α)).mono' fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [u.coeff_zero]
    · rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _),
        Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _),
        Real.norm_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gevreyWeight_trade_le hα hδ hs₀ hs₁ hk) (norm_nonneg _)

private theorem norm_gevreyTradeAux_le {r α s φ δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hs₀ : 0 < s)
    (hs₁ : s ≤ 1) (u : PeriodicGevreySpace d r s (φ + δ) E) :
    ‖gevreyTradeAux hα hδ hs₀ hs₁ u‖ ≤ (α / δ) ^ α * ‖u‖ := by
  let C : ℝ := (α / δ) ^ α
  have hC : 0 ≤ C := by positivity
  have hsq : ‖gevreyTradeAux hα hδ hs₀ hs₁ u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_)
      (hasSum_norm_sq (gevreyTradeAux hα hδ hs₀ hs₁ u))
      ((hasSum_norm_sq u).mul_left (C ^ 2))
    by_cases hk : k = 0
    · subst hk; simp [gevreyTradeAux, u.coeff_zero]
    · dsimp only [gevreyTradeAux]
      have hw := gevreyWeight_trade_le (r := r) (φ := φ) hα hδ hs₀ hs₁ hk
      have hsqw : gevreyWeight (r + α) s φ k ^ 2 ≤ C ^ 2 * gevreyWeight r s (φ + δ) k ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (gevreyWeight_nonneg _ _ _ _) hw 2
      exact (mul_le_mul_of_nonneg_right hsqw (sq_nonneg _)).trans_eq (by ring)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- Continuous linear embedding trading Gevrey radius increment `δ > 0` for Sobolev regularity gain
`α > 0` when `0 < s ≤ 1`. -/
def gevreyTradeCLM {r α s φ δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    PeriodicGevreySpace d r s (φ + δ) E →L[ℂ] PeriodicGevreySpace d (r + α) s φ E :=
  LinearMap.mkContinuous
    { toFun := gevreyTradeAux hα hδ hs₀ hs₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((α / δ) ^ α) (norm_gevreyTradeAux_le hα hδ hs₀ hs₁)

theorem gevreyTradeCLM_def {r α s φ δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u : PeriodicGevreySpace d r s (φ + δ) E) :
    (gevreyTradeCLM hα hδ hs₀ hs₁ u).coeff = u.coeff := by rfl

@[simp, grind =] theorem gevreyTradeCLM_coeff {r α s φ δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hs₀ : 0 < s) (hs₁ : s ≤ 1) (u : PeriodicGevreySpace d r s (φ + δ) E) (k : Fin d → ℤ) :
    (gevreyTradeCLM hα hδ hs₀ hs₁ u).coeff k = u.coeff k := by rfl

/-- **Sharp exponential-for-regularity trade bound**:
`‖gevreyTradeCLM hα hδ hs₀ hs₁ u‖ ≤ (α / δ) ^ α * ‖u‖`. -/
theorem gevrey_trade_rpow {r α s φ δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u : PeriodicGevreySpace d r s (φ + δ) E) :
    ‖gevreyTradeCLM hα hδ hs₀ hs₁ u‖ ≤ (α / δ) ^ α * ‖u‖ :=
  norm_gevreyTradeAux_le hα hδ hs₀ hs₁ u

/-- Specialization of `gevrey_trade_rpow` to `α = 1 / 2` and `s = 1`, giving `(2 * δ) ^ (-1 / 2)`.
-/
theorem gevrey_trade_half {r φ δ : ℝ} (hδ : 0 < δ)
    (u : PeriodicGevreySpace d r 1 (φ + δ) E) :
    ‖gevreyTradeCLM (by norm_num : (0 : ℝ) < 1 / 2) hδ zero_lt_one le_rfl u‖ ≤
      (2 * δ) ^ (-(1 / 2 : ℝ)) * ‖u‖ := by
  refine (gevrey_trade_rpow (by norm_num) hδ zero_lt_one le_rfl u).trans_eq ?_
  congr 1
  have hdiv : (1 / 2 : ℝ) / δ = (2 * δ)⁻¹ := by field_simp [hδ.ne']
  rw [hdiv, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

private theorem gevreyWeight_partialDeriv_le {r s φ : ℝ} (j : Fin d)
    (u : PeriodicGevreySpace d (r + 1) s φ E) (k : Fin d → ℤ) :
    gevreyWeight r s φ k * ‖(Complex.I * (k j : ℂ)) • u.coeff k‖ ≤
      gevreyWeight (r + 1) s φ k * ‖u.coeff k‖ := by
  by_cases hk : k = 0
  · subst hk; simp [u.coeff_zero]
  · rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    have hkj : |(k j : ℝ)| ≤ freqNorm k := by
      rw [← Real.sqrt_sq_eq_abs, freqNorm_def]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ)) (Finset.mem_univ j))
    have hk0 : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
    have hw : gevreyWeight r s φ k * freqNorm k = gevreyWeight (r + 1) s φ k := by
      rw [gevreyWeight_of_ne_zero r s φ hk, gevreyWeight_of_ne_zero (r + 1) s φ hk,
        Real.rpow_add hk0, Real.rpow_one]; ring
    calc
      gevreyWeight r s φ k * (|(k j : ℝ)| * ‖u.coeff k‖)
        ≤ gevreyWeight r s φ k * (freqNorm k * ‖u.coeff k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkj (norm_nonneg _))
            (gevreyWeight_nonneg _ _ _ _)
      _ = gevreyWeight (r + 1) s φ k * ‖u.coeff k‖ := by rw [← mul_assoc, hw]

private def partialDerivAux {r s φ : ℝ} (j : Fin d)
    (u : PeriodicGevreySpace d (r + 1) s φ E) : PeriodicGevreySpace d r s φ E where
  coeff k := (Complex.I * (k j : ℂ)) • u.coeff k
  coeff_zero := by simp [u.coeff_zero]
  memℓp := u.memℓp.mono' fun k ↦ by
    rw [norm_smul (gevreyWeight r s φ k), norm_smul (gevreyWeight (r + 1) s φ k),
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _),
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _)]
    exact gevreyWeight_partialDeriv_le j u k

private theorem norm_partialDerivAux_le {r s φ : ℝ} (j : Fin d)
    (u : PeriodicGevreySpace d (r + 1) s φ E) : ‖partialDerivAux j u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  have hsq : ‖partialDerivAux j u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (partialDerivAux j u)) (hasSum_norm_sq u)
    have h := pow_le_pow_left₀ (mul_nonneg (gevreyWeight_nonneg _ _ _ _) (norm_nonneg _))
      (gevreyWeight_partialDeriv_le j u k) 2
    simpa only [partialDerivAux, mul_pow] using h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Spectral `j`-th partial derivative `∂_j` multiplying mode `k` by `i * k_j`. -/
def partialDerivCLM {r s φ : ℝ} (j : Fin d) :
    PeriodicGevreySpace d (r + 1) s φ E →L[ℂ] PeriodicGevreySpace d r s φ E :=
  LinearMap.mkContinuous
    { toFun := partialDerivAux j
      map_add' := fun u v ↦ by ext k; simp [partialDerivAux, smul_add]
      map_smul' := fun c u ↦ by
        ext k; simp only [partialDerivAux, smul_coeff, RingHom.id_apply]
        exact smul_comm _ c (u.coeff k) }
    1 (norm_partialDerivAux_le j)

theorem partialDerivCLM_def {r s φ : ℝ} (j : Fin d) (u : PeriodicGevreySpace d (r + 1) s φ E) :
    (partialDerivCLM j u).coeff = fun k ↦ (Complex.I * (k j : ℂ)) • u.coeff k := by rfl

@[simp, grind =] theorem partialDerivCLM_coeff {r s φ : ℝ} (j : Fin d)
    (u : PeriodicGevreySpace d (r + 1) s φ E) (k : Fin d → ℤ) :
    (partialDerivCLM j u).coeff k = (Complex.I * (k j : ℂ)) • u.coeff k := by rfl

/-- `partialDerivCLM j` is a contraction. -/
theorem norm_partialDerivCLM_le {r s φ : ℝ} (j : Fin d)
    (u : PeriodicGevreySpace d (r + 1) s φ E) : ‖partialDerivCLM j u‖ ≤ ‖u‖ := by
  change ‖partialDerivAux j u‖ ≤ ‖u‖
  simpa only [one_mul] using norm_partialDerivAux_le j u

/-- `partialDerivCLM j` preserves `IsRealHermitian J`. -/
theorem IsRealHermitian.partialDerivCLM {r s φ : ℝ} {J : E ≃ₗᵢ[ℝ] E}
    (hJc : ∀ (c : ℂ) (v : E), J (c • v) = starRingEnd ℂ c • J v) (j : Fin d)
    {u : PeriodicGevreySpace d (r + 1) s φ E} (hu : IsRealHermitian J u) :
    IsRealHermitian J (PaperLib.PeriodicGevrey.partialDerivCLM j u) := by
  rw [isRealHermitian_iff] at hu ⊢; intro k
  simp only [partialDerivCLM_coeff, Pi.neg_apply, Int.cast_neg, mul_neg, hu k, hJc, map_mul,
    Complex.conj_I, map_intCast, neg_mul]

private def phaseCLM (k : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, (k i : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i

private theorem phaseCLM_apply (k : Fin d → ℤ) (x : Fin d → ℝ) :
    phaseCLM k x = ∑ i : Fin d, (k i : ℝ) * x i := by simp [phaseCLM]

private theorem norm_phaseCLM_le (k : Fin d → ℤ) : ‖phaseCLM k‖ ≤ (d : ℝ) * freqNorm k := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg d) (freqNorm_nonneg k)) fun x ↦ ?_
  rw [phaseCLM_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk_coord (i : Fin d) : |(k i : ℝ)| ≤ freqNorm k := by
    rw [← Real.sqrt_sq_eq_abs, freqNorm_def]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun m _ ↦ sq_nonneg (k m : ℝ)) (Finset.mem_univ i))
  calc
    ∑ i : Fin d, |(k i : ℝ) * x i| = ∑ i : Fin d, |(k i : ℝ)| * |x i| :=
      Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ _i : Fin d, freqNorm k * ‖x‖ :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hk_coord i) (norm_le_pi_norm x i) (abs_nonneg _) (freqNorm_nonneg k)
    _ = (d : ℝ) * freqNorm k * ‖x‖ := by simp [mul_assoc]

private theorem hasFDerivAt_torusChar_smul (k : Fin d → ℤ) (v : E) (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ torusChar k y • v)
      ((phaseCLM k).smulRight ((torusChar k x * Complex.I) • v)) x := by
  let S : ℂ →L[ℝ] E := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have he : HasDerivAt e (torusChar k x * Complex.I) (phaseCLM k x) := by
    have h0 : HasDerivAt e (e (phaseCLM k x) * (Complex.I * 1)) (phaseCLM k x) :=
      (((hasDerivAt_id ((phaseCLM k x : ℝ) : ℂ)).const_mul Complex.I).cexp).comp_ofReal
    simpa only [e, mul_one, torusChar_def, phaseCLM_apply] using h0
  have hcomp := S.hasFDerivAt.comp x (he.hasFDerivAt.comp x (phaseCLM k).hasFDerivAt)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [S, e, torusChar_def, phaseCLM_apply]
  · ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, S,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
    exact smul_assoc (phaseCLM k y) (torusChar k x * Complex.I) v

/-- Classical directional derivative compatibility: when `0 < φ` and `0 < s ≤ 1`, the `j`-th
coordinate Fréchet derivative of `eval u` equals `eval (partialDerivCLM j u)`. -/
theorem fderiv_eval_eq_eval_partialDerivCLM [CompleteSpace E] {r s φ : ℝ}
    (hφ : 0 < φ) (hs₀ : 0 < s) (hs₁ : s ≤ 1) (j : Fin d)
    (u : PeriodicGevreySpace d (r + 1) s φ E) (x : Fin d → ℝ) :
    fderiv ℝ (eval u) x (Pi.single j 1) = eval (partialDerivCLM j u) x := by
  let f : (Fin d → ℤ) → (Fin d → ℝ) → E := fun k y ↦ torusChar k y • u.coeff k
  let f' : (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] E :=
    fun k y ↦ (phaseCLM k).smulRight ((torusChar k y * Complex.I) • u.coeff k)
  let bound : (Fin d → ℤ) → ℝ := fun k ↦ (d : ℝ) * (freqNorm k ^ (1 : ℝ) * ‖u.coeff k‖)
  have hbound : Summable bound :=
    (summable_freqNorm_pow_mul_norm_coeff_of_pos_phi 1 hφ hs₀ hs₁ u).mul_left (d : ℝ)
  have hf' (k : Fin d → ℤ) (y : Fin d → ℝ) : ‖f' k y‖ ≤ bound k := by
    have hsmul : ‖f' k y‖ ≤ ‖phaseCLM k‖ * ‖(torusChar k y * Complex.I) • u.coeff k‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul (phaseCLM k z), Real.norm_eq_abs]
      calc
        |phaseCLM k z| * ‖(torusChar k y * Complex.I) • u.coeff k‖
          ≤ (‖phaseCLM k‖ * ‖z‖) * ‖(torusChar k y * Complex.I) • u.coeff k‖ :=
            mul_le_mul_of_nonneg_right ((phaseCLM k).le_opNorm z) (norm_nonneg _)
        _ = ‖phaseCLM k‖ * ‖(torusChar k y * Complex.I) • u.coeff k‖ * ‖z‖ := by ring
    refine hsmul.trans ?_
    rw [norm_smul, norm_mul, norm_torusChar, Complex.norm_I, mul_one, one_mul]
    calc
      ‖phaseCLM k‖ * ‖u.coeff k‖ ≤ ((d : ℝ) * freqNorm k) * ‖u.coeff k‖ :=
        mul_le_mul_of_nonneg_right (norm_phaseCLM_le k) (norm_nonneg _)
      _ = bound k := by simp [bound, mul_assoc]
  have hf0 : Summable fun k ↦ f k 0 :=
    (summable_freqNorm_pow_mul_norm_coeff_of_pos_phi 0 hφ hs₀ hs₁ u).of_norm_bounded
      fun k ↦ by simp [f]
  have htsum : HasFDerivAt (eval u) (∑' k, f' k x) x := by
    rw [show eval u = fun y ↦ ∑' k, f k y from funext (eval_def u)]
    exact hasFDerivAt_tsum hbound (fun k y ↦ hasFDerivAt_torusChar_smul k (u.coeff k) y) hf' hf0 x
  have hsum_f' : Summable fun k ↦ f' k x := hbound.of_norm_bounded fun k ↦ hf' k x
  have happly : (∑' k, f' k x) (Pi.single j 1) = ∑' k, f' k x (Pi.single j 1) := by
    simpa using (ContinuousLinearMap.apply ℝ E (Pi.single j (1 : ℝ))).map_tsum hsum_f'
  rw [htsum.fderiv, happly, eval_def]
  refine tsum_congr fun k ↦ ?_
  have hph : phaseCLM k (Pi.single j 1) = (k j : ℝ) := by
    rw [phaseCLM_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [f', ContinuousLinearMap.smulRight_apply, hph, ← Complex.coe_smul, smul_smul,
    partialDerivCLM_coeff, Complex.ofReal_intCast]
  congr 1; ring

end SpectralOperators

/-! ### 4. Planar Perp-Gradient, Shifted Helmholtz Inverse, and Stream-Velocity Bound -/

section PlanarStreamVelocity

variable {r s φ : ℝ}

private def perpGradVec (k : Fin 2 → ℤ) (c : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-Complex.I * (k 1 : ℂ) * c, Complex.I * (k 0 : ℂ) * c]

private theorem norm_sq_perpGradVec (k : Fin 2 → ℤ) (c : ℂ) :
    ‖perpGradVec k c‖ ^ 2 = freqNorm k ^ 2 * ‖c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, freqNorm_sq, Fin.sum_univ_two]
  simp only [perpGradVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    WithLp.ofLp_toLp, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast,
    mul_pow, sq_abs]
  ring

private theorem hasSum_norm_sq_perpGrad (ψ : PeriodicGevreySpace 2 (r + 1) s φ ℂ) :
    HasSum (fun k : Fin 2 → ℤ ↦ gevreyWeight r s φ k ^ 2 * ‖perpGradVec k (ψ.coeff k)‖ ^ 2)
      (‖ψ‖ ^ 2) := by
  convert hasSum_norm_sq ψ using 2 with k
  rw [norm_sq_perpGradVec]
  by_cases hk : k = 0
  · subst hk; simp [ψ.coeff_zero]
  · have hk0 : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
    have hw : gevreyWeight r s φ k * freqNorm k = gevreyWeight (r + 1) s φ k := by
      rw [gevreyWeight_of_ne_zero r s φ hk, gevreyWeight_of_ne_zero (r + 1) s φ hk,
        Real.rpow_add hk0, Real.rpow_one]; ring
    calc
      gevreyWeight r s φ k ^ 2 * (freqNorm k ^ 2 * ‖ψ.coeff k‖ ^ 2)
        = (gevreyWeight r s φ k * freqNorm k) ^ 2 * ‖ψ.coeff k‖ ^ 2 := by ring
      _ = gevreyWeight (r + 1) s φ k ^ 2 * ‖ψ.coeff k‖ ^ 2 := by rw [hw]

private def perpGradAux (ψ : PeriodicGevreySpace 2 (r + 1) s φ ℂ) :
    PeriodicGevreySpace 2 r s φ (EuclideanSpace ℂ (Fin 2)) where
  coeff k := perpGradVec k (ψ.coeff k)
  coeff_zero := by ext i; fin_cases i <;> simp [perpGradVec, ψ.coeff_zero]
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    convert (hasSum_norm_sq_perpGrad ψ).summable using 1; ext k
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _), mul_pow]

private def perpGradLI :
    PeriodicGevreySpace 2 (r + 1) s φ ℂ →ₗᵢ[ℂ]
      PeriodicGevreySpace 2 r s φ (EuclideanSpace ℂ (Fin 2)) where
  toFun := perpGradAux
  map_add' ψ₁ ψ₂ := by ext k i; fin_cases i <;> simp [perpGradAux, perpGradVec, mul_add]
  map_smul' c ψ := by
    ext k i; fin_cases i
    · simp only [perpGradAux, perpGradVec, smul_coeff, RingHom.id_apply, PiLp.smul_apply,
        WithLp.ofLp_toLp, Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul]; ring
    · simp only [perpGradAux, perpGradVec, smul_coeff, RingHom.id_apply, PiLp.smul_apply,
        WithLp.ofLp_toLp, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      ring
  norm_map' ψ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ((hasSum_norm_sq (perpGradAux ψ)).unique (hasSum_norm_sq_perpGrad ψ))

/-- Planar perpendicular gradient `∇^⊥ = (-∂₂, ∂₁)`. -/
def perpGradCLM :
    PeriodicGevreySpace 2 (r + 1) s φ ℂ →L[ℂ]
      PeriodicGevreySpace 2 r s φ (EuclideanSpace ℂ (Fin 2)) :=
  perpGradLI.toContinuousLinearMap

theorem perpGradCLM_def (ψ : PeriodicGevreySpace 2 (r + 1) s φ ℂ) (k : Fin 2 → ℤ) :
    (perpGradCLM ψ).coeff k =
      WithLp.toLp 2 ![-Complex.I * (k 1 : ℂ) * ψ.coeff k,
        Complex.I * (k 0 : ℂ) * ψ.coeff k] := by rfl

@[simp, grind =] theorem perpGradCLM_coeff (ψ : PeriodicGevreySpace 2 (r + 1) s φ ℂ)
    (k : Fin 2 → ℤ) :
    (perpGradCLM ψ).coeff k =
      WithLp.toLp 2 ![-Complex.I * (k 1 : ℂ) * ψ.coeff k,
        Complex.I * (k 0 : ℂ) * ψ.coeff k] := by rfl

/-- `perpGradCLM` is an exact isometry: `‖perpGradCLM ψ‖ = ‖ψ‖`. -/
@[simp] theorem norm_perpGradCLM_eq (ψ : PeriodicGevreySpace 2 (r + 1) s φ ℂ) :
    ‖perpGradCLM ψ‖ = ‖ψ‖ := perpGradLI.norm_map ψ

/-- Every output of `perpGradCLM` is divergence-free (`∇ · ∇^⊥ ψ = 0`). -/
theorem isDivFree_perpGradCLM (ψ : PeriodicGevreySpace 2 (r + 1) s φ ℂ) :
    IsDivFree (perpGradCLM ψ) := by
  rw [isDivFree_iff]; intro k; rw [Fin.sum_univ_two]
  simp only [perpGradCLM_coeff, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_intCast]
  ring

/-- `perpGradCLM` maps scalar real-Hermitian stream functions to real-Hermitian vector fields. -/
theorem IsRealHermitian.perpGradCLM {ψ : PeriodicGevreySpace 2 (r + 1) s φ ℂ}
    (hψ : IsRealHermitian Complex.conjLIE ψ) :
    IsRealHermitian (euclidConjLIE 2) (PaperLib.PeriodicGevrey.perpGradCLM ψ) := by
  rw [isRealHermitian_iff] at hψ ⊢
  intro k; ext i
  have hk := hψ k
  simp only [Complex.conjLIE_apply] at hk
  fin_cases i
  · simp only [perpGradCLM_coeff, euclidConjLIE_apply, WithLp.ofLp_toLp, Fin.zero_eta,
      Matrix.cons_val_zero, Pi.neg_apply, Int.cast_neg, hk, map_mul, map_neg, Complex.conj_I,
      map_intCast]; ring
  · simp only [perpGradCLM_coeff, euclidConjLIE_apply, WithLp.ofLp_toLp, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.neg_apply, Int.cast_neg, hk, map_mul,
      Complex.conj_I, map_intCast]; ring

private theorem gevreyWeight_laplacianSubOne_le (ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ)
    (k : Fin 2 → ℤ) :
    gevreyWeight r s φ k *
        ‖if k = 0 then (0 : ℂ) else -((freqNorm k ^ 2 + 1 : ℝ) : ℂ) * ψ.coeff k‖ ≤
      2 * (gevreyWeight (r + 2) s φ k * ‖ψ.coeff k‖) := by
  by_cases hk : k = 0
  · subst hk; simp [ψ.coeff_zero]
  · simp only [hk, ↓reduceIte, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ freqNorm k ^ 2 + 1)]
    have ht1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
    have ht0 : 0 < freqNorm k := zero_lt_one.trans_le ht1
    have hsq1 : 1 ≤ freqNorm k ^ 2 := one_le_pow₀ ht1
    have h12 : freqNorm k ^ 2 + 1 ≤ 2 * freqNorm k ^ 2 := by linarith
    have hw : gevreyWeight r s φ k * freqNorm k ^ 2 = gevreyWeight (r + 2) s φ k := by
      rw [gevreyWeight_of_ne_zero r s φ hk, gevreyWeight_of_ne_zero (r + 2) s φ hk,
        Real.rpow_add ht0, Real.rpow_two]; ring
    calc
      gevreyWeight r s φ k * ((freqNorm k ^ 2 + 1) * ‖ψ.coeff k‖)
        ≤ gevreyWeight r s φ k * (2 * freqNorm k ^ 2 * ‖ψ.coeff k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12 (norm_nonneg _))
            (gevreyWeight_nonneg _ _ _ _)
      _ = 2 * ((gevreyWeight r s φ k * freqNorm k ^ 2) * ‖ψ.coeff k‖) := by ring
      _ = 2 * (gevreyWeight (r + 2) s φ k * ‖ψ.coeff k‖) := by rw [hw]

private def laplacianSubOneAux (ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ) :
    PeriodicGevreySpace 2 r s φ ℂ where
  coeff k := if k = 0 then 0 else -((freqNorm k ^ 2 + 1 : ℝ) : ℂ) * ψ.coeff k
  coeff_zero := by simp
  memℓp := (ψ.memℓp.const_smul (2 : ℝ)).mono' fun k ↦ by
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _),
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _), Real.norm_of_nonneg zero_le_two]
    exact gevreyWeight_laplacianSubOne_le ψ k

private theorem norm_laplacianSubOneAux_le (ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ) :
    ‖laplacianSubOneAux ψ‖ ≤ 2 * ‖ψ‖ := by
  have hsq : ‖laplacianSubOneAux ψ‖ ^ 2 ≤ (2 * ‖ψ‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (laplacianSubOneAux ψ))
      ((hasSum_norm_sq ψ).mul_left (2 ^ 2))
    have h := pow_le_pow_left₀ (mul_nonneg (gevreyWeight_nonneg _ _ _ _) (norm_nonneg _))
      (gevreyWeight_laplacianSubOne_le ψ k) 2
    simpa only [laplacianSubOneAux, mul_pow] using h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Shifted Helmholtz operator `Δ - 1`, multiplying nonzero mode `k` by `-(|k|² + 1)`. -/
def laplacianSubOneCLM :
    PeriodicGevreySpace 2 (r + 2) s φ ℂ →L[ℂ] PeriodicGevreySpace 2 r s φ ℂ :=
  LinearMap.mkContinuous
    { toFun := laplacianSubOneAux
      map_add' := fun u v ↦ by
        ext k; simp only [laplacianSubOneAux, add_coeff]; split_ifs <;> simp [mul_add]
      map_smul' := fun c u ↦ by
        ext k; simp only [laplacianSubOneAux, smul_coeff, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> [simp; ring] }
    2 norm_laplacianSubOneAux_le

theorem laplacianSubOneCLM_def (ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ) :
    (laplacianSubOneCLM ψ).coeff =
      fun k ↦ if k = 0 then 0 else -((freqNorm k ^ 2 + 1 : ℝ) : ℂ) * ψ.coeff k := by rfl

@[simp, grind =] theorem laplacianSubOneCLM_coeff (ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ)
    (k : Fin 2 → ℤ) :
    (laplacianSubOneCLM ψ).coeff k =
      if k = 0 then 0 else -((freqNorm k ^ 2 + 1 : ℝ) : ℂ) * ψ.coeff k := by rfl

theorem norm_laplacianSubOneCLM_le (ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ) :
    ‖laplacianSubOneCLM ψ‖ ≤ 2 * ‖ψ‖ := by
  change ‖laplacianSubOneAux ψ‖ ≤ 2 * ‖ψ‖
  exact norm_laplacianSubOneAux_le ψ

private theorem gevreyWeight_invLaplacianSubOne_le (w : PeriodicGevreySpace 2 r s φ ℂ)
    (k : Fin 2 → ℤ) :
    gevreyWeight (r + 2) s φ k *
        ‖if k = 0 then (0 : ℂ) else -((freqNorm k ^ 2 + 1 : ℝ)⁻¹ : ℂ) * w.coeff k‖ ≤
      gevreyWeight r s φ k * ‖w.coeff k‖ := by
  by_cases hk : k = 0
  · subst hk; simp [w.coeff_zero]
  · simp only [hk, ↓reduceIte, norm_mul, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ freqNorm k ^ 2 + 1)]
    have ht0 : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
    have hw : gevreyWeight (r + 2) s φ k = gevreyWeight r s φ k * freqNorm k ^ 2 := by
      rw [gevreyWeight_of_ne_zero (r + 2) s φ hk, gevreyWeight_of_ne_zero r s φ hk,
        Real.rpow_add ht0, Real.rpow_two]; ring
    have hfrac : freqNorm k ^ 2 * (freqNorm k ^ 2 + 1)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity), one_mul]; linarith
    calc
      gevreyWeight (r + 2) s φ k * ((freqNorm k ^ 2 + 1)⁻¹ * ‖w.coeff k‖)
        = gevreyWeight r s φ k * (freqNorm k ^ 2 * (freqNorm k ^ 2 + 1)⁻¹) * ‖w.coeff k‖ := by
            rw [hw]; ring
      _ ≤ gevreyWeight r s φ k * 1 * ‖w.coeff k‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfrac (gevreyWeight_nonneg _ _ _ _)) (norm_nonneg _)
      _ = gevreyWeight r s φ k * ‖w.coeff k‖ := by ring

private def invLaplacianSubOneAux (w : PeriodicGevreySpace 2 r s φ ℂ) :
    PeriodicGevreySpace 2 (r + 2) s φ ℂ where
  coeff k := if k = 0 then 0 else -((freqNorm k ^ 2 + 1 : ℝ)⁻¹ : ℂ) * w.coeff k
  coeff_zero := by simp
  memℓp := w.memℓp.mono' fun k ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _),
      Real.norm_of_nonneg (gevreyWeight_nonneg _ _ _ _)]
    exact gevreyWeight_invLaplacianSubOne_le w k

private theorem norm_invLaplacianSubOneAux_le (w : PeriodicGevreySpace 2 r s φ ℂ) :
    ‖invLaplacianSubOneAux w‖ ≤ 1 * ‖w‖ := by
  rw [one_mul]
  have hsq : ‖invLaplacianSubOneAux w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (invLaplacianSubOneAux w)) (hasSum_norm_sq w)
    have h := pow_le_pow_left₀ (mul_nonneg (gevreyWeight_nonneg _ _ _ _) (norm_nonneg _))
      (gevreyWeight_invLaplacianSubOne_le w k) 2
    simpa only [invLaplacianSubOneAux, mul_pow] using h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Shifted Helmholtz inverse `(Δ - 1)⁻¹`, multiplying nonzero mode `k` by `-(|k|² + 1)⁻¹`. -/
def invLaplacianSubOneCLM :
    PeriodicGevreySpace 2 r s φ ℂ →L[ℂ] PeriodicGevreySpace 2 (r + 2) s φ ℂ :=
  LinearMap.mkContinuous
    { toFun := invLaplacianSubOneAux
      map_add' := fun u v ↦ by
        ext k; simp only [invLaplacianSubOneAux, add_coeff]; split_ifs <;> simp [mul_add]
      map_smul' := fun c u ↦ by
        ext k; simp only [invLaplacianSubOneAux, smul_coeff, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> [simp; ring] }
    1 norm_invLaplacianSubOneAux_le

theorem invLaplacianSubOneCLM_def (w : PeriodicGevreySpace 2 r s φ ℂ) :
    (invLaplacianSubOneCLM w).coeff =
      fun k ↦ if k = 0 then 0 else -((freqNorm k ^ 2 + 1 : ℝ)⁻¹ : ℂ) * w.coeff k := by rfl

@[simp, grind =] theorem invLaplacianSubOneCLM_coeff (w : PeriodicGevreySpace 2 r s φ ℂ)
    (k : Fin 2 → ℤ) :
    (invLaplacianSubOneCLM w).coeff k =
      if k = 0 then 0 else -((freqNorm k ^ 2 + 1 : ℝ)⁻¹ : ℂ) * w.coeff k := by rfl

/-- `invLaplacianSubOneCLM` is a contraction. -/
theorem norm_invLaplacianSubOneCLM_le (w : PeriodicGevreySpace 2 r s φ ℂ) :
    ‖invLaplacianSubOneCLM w‖ ≤ ‖w‖ := by
  change ‖invLaplacianSubOneAux w‖ ≤ ‖w‖
  simpa only [one_mul] using norm_invLaplacianSubOneAux_le w

/-- `laplacianSubOneCLM` is a left inverse to `invLaplacianSubOneCLM`. -/
@[simp] theorem laplacianSubOneCLM_invLaplacianSubOneCLM (w : PeriodicGevreySpace 2 r s φ ℂ) :
    laplacianSubOneCLM (invLaplacianSubOneCLM w) = w := by
  ext k; by_cases hk : k = 0
  · subst hk; simp [w.coeff_zero]
  · simp only [laplacianSubOneCLM_coeff, invLaplacianSubOneCLM_coeff, hk, ↓reduceIte]
    have hne : ((freqNorm k ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    calc
      -((freqNorm k ^ 2 + 1 : ℝ) : ℂ) * (-(((freqNorm k ^ 2 + 1 : ℝ) : ℂ)⁻¹) * w.coeff k)
        = (((freqNorm k ^ 2 + 1 : ℝ) : ℂ) * ((freqNorm k ^ 2 + 1 : ℝ) : ℂ)⁻¹) * w.coeff k := by
            ring
      _ = w.coeff k := by rw [mul_inv_cancel₀ hne, one_mul]

/-- `invLaplacianSubOneCLM` is a left inverse to `laplacianSubOneCLM`. -/
@[simp] theorem invLaplacianSubOneCLM_laplacianSubOneCLM
    (ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ) :
    invLaplacianSubOneCLM (laplacianSubOneCLM ψ) = ψ := by
  ext k; by_cases hk : k = 0
  · subst hk; simp [ψ.coeff_zero]
  · simp only [invLaplacianSubOneCLM_coeff, laplacianSubOneCLM_coeff, hk, ↓reduceIte]
    have hne : ((freqNorm k ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    calc
      -(((freqNorm k ^ 2 + 1 : ℝ) : ℂ)⁻¹) * (-((freqNorm k ^ 2 + 1 : ℝ) : ℂ) * ψ.coeff k)
        = (((freqNorm k ^ 2 + 1 : ℝ) : ℂ)⁻¹ * ((freqNorm k ^ 2 + 1 : ℝ) : ℂ)) * ψ.coeff k := by
            ring
      _ = ψ.coeff k := by rw [inv_mul_cancel₀ hne, one_mul]

/-- `invLaplacianSubOneCLM` preserves scalar `IsRealHermitian Complex.conjLIE`. -/
theorem IsRealHermitian.invLaplacianSubOneCLM {w : PeriodicGevreySpace 2 r s φ ℂ}
    (hw : IsRealHermitian Complex.conjLIE w) :
    IsRealHermitian Complex.conjLIE (PaperLib.PeriodicGevrey.invLaplacianSubOneCLM w) := by
  rw [isRealHermitian_iff] at hw ⊢
  intro k
  have hk := hw k
  simp only [Complex.conjLIE_apply] at hk ⊢
  simp only [invLaplacianSubOneCLM_coeff, neg_eq_zero]
  split_ifs
  · simp
  · rw [freqNorm_neg, hk, map_mul, map_neg, map_inv₀, Complex.conj_ofReal]

/-- Shifted Biot–Savart velocity operator `u = ∇^⊥ (Δ - 1)⁻¹ w` mapping scalar vorticity in `r` to
divergence-free velocity in `r + 1`. -/
def streamVelCLM :
    PeriodicGevreySpace 2 r s φ ℂ →L[ℂ]
      PeriodicGevreySpace 2 (r + 1) s φ (EuclideanSpace ℂ (Fin 2)) :=
  perpGradCLM.comp
    ((castOrder (by ring : r + 2 = (r + 1) + 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      invLaplacianSubOneCLM)

theorem streamVelCLM_def (w : PeriodicGevreySpace 2 r s φ ℂ) :
    streamVelCLM w =
      perpGradCLM (castOrder (by ring : r + 2 = (r + 1) + 1) (invLaplacianSubOneCLM w)) := by rfl

@[simp] theorem streamVelCLM_coeff (w : PeriodicGevreySpace 2 r s φ ℂ) (k : Fin 2 → ℤ) :
    (streamVelCLM w).coeff k =
      WithLp.toLp 2
        ![-Complex.I * (k 1 : ℂ) * (invLaplacianSubOneCLM w).coeff k,
          Complex.I * (k 0 : ℂ) * (invLaplacianSubOneCLM w).coeff k] := by
  simp [streamVelCLM_def]

/-- **Sharp velocity-to-vorticity contraction**: `‖streamVelCLM w‖ ≤ ‖w‖`. -/
theorem norm_streamVelCLM_le (w : PeriodicGevreySpace 2 r s φ ℂ) :
    ‖streamVelCLM w‖ ≤ ‖w‖ := by
  rw [streamVelCLM_def, norm_perpGradCLM_eq, LinearIsometryEquiv.norm_map]
  exact norm_invLaplacianSubOneCLM_le w

/-- Squared velocity-to-vorticity bound `‖streamVelCLM w‖ ^ 2 ≤ ‖w‖ ^ 2`. -/
theorem norm_streamVelCLM_sq_le (w : PeriodicGevreySpace 2 r s φ ℂ) :
    ‖streamVelCLM w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_streamVelCLM_le w) 2

/-- Every velocity `streamVelCLM w` is divergence-free. -/
theorem isDivFree_streamVelCLM (w : PeriodicGevreySpace 2 r s φ ℂ) :
    IsDivFree (streamVelCLM w) :=
  isDivFree_perpGradCLM _

/-- `streamVelCLM` maps real-Hermitian scalar vorticity to a real-Hermitian vector field. -/
theorem IsRealHermitian.streamVelCLM {w : PeriodicGevreySpace 2 r s φ ℂ}
    (hw : IsRealHermitian Complex.conjLIE w) :
    IsRealHermitian (euclidConjLIE 2) (PaperLib.PeriodicGevrey.streamVelCLM w) := by
  rw [streamVelCLM_def]
  refine IsRealHermitian.perpGradCLM ?_
  rw [isRealHermitian_iff]; intro k
  simpa using (isRealHermitian_iff _ _).1 hw.invLaplacianSubOneCLM k

/-- Stream-function recovery: if `(Δ - 1) ψ = w` and `u = ∇^⊥ ψ`, then `u = streamVelCLM w` and
`‖u‖ ^ 2 ≤ ‖w‖ ^ 2`. -/
theorem streamVel_eq_and_norm_sq_le {ψ : PeriodicGevreySpace 2 (r + 2) s φ ℂ}
    {w : PeriodicGevreySpace 2 r s φ ℂ}
    {u : PeriodicGevreySpace 2 (r + 1) s φ (EuclideanSpace ℂ (Fin 2))}
    (hψ : laplacianSubOneCLM ψ = w)
    (hu : u = perpGradCLM (castOrder (by ring : r + 2 = (r + 1) + 1) ψ)) :
    u = streamVelCLM w ∧ ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hψ_inv : ψ = invLaplacianSubOneCLM w := by
    rw [← hψ, invLaplacianSubOneCLM_laplacianSubOneCLM]
  have hu_eq : u = streamVelCLM w := by rw [hu, hψ_inv, ← streamVelCLM_def]
  exact ⟨hu_eq, hu_eq ▸ norm_streamVelCLM_sq_le w⟩

end PlanarStreamVelocity

/-! ### 5. Finite-Mode Truncation `freqTrunc` and Compact Inclusions -/

section TruncationAndCompactness

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Symmetric cubic frequency box `{k : Fin d → ℤ | ∀ i, |k i| ≤ N}` of half-width `N`. -/
def modeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem modeBox_def (d N : ℕ) :
    modeBox d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

@[simp, grind =] theorem mem_modeBox {N : ℕ} {k : Fin d → ℤ} :
    k ∈ modeBox d N ↔ ∀ i : Fin d, |k i| ≤ (N : ℤ) := by simp [modeBox_def, abs_le]

theorem neg_mem_modeBox {N : ℕ} {k : Fin d → ℤ} :
    -k ∈ modeBox d N ↔ k ∈ modeBox d N := by simp

private def freqTruncAux {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E) :
    PeriodicGevreySpace d r s φ E where
  coeff k := if k ∈ modeBox d N then u.coeff k else 0
  coeff_zero := by simp [u.coeff_zero]
  memℓp := u.memℓp.mono' fun k ↦ by split_ifs <;> [exact le_rfl; simp]

private theorem norm_freqTruncAux_le {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E) :
    ‖freqTruncAux N u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  have hsq : ‖freqTruncAux N u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (freqTruncAux N u)) (hasSum_norm_sq u)
    dsimp only [freqTruncAux]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Orthogonal spectral projection `P_N` onto frequencies `k ∈ modeBox d N` (`|k_i| ≤ N`). -/
def freqTrunc {r s φ : ℝ} (N : ℕ) :
    PeriodicGevreySpace d r s φ E →L[ℂ] PeriodicGevreySpace d r s φ E :=
  LinearMap.mkContinuous
    { toFun := freqTruncAux N
      map_add' := fun u v ↦ by
        ext k; simp only [freqTruncAux, add_coeff]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext k; simp only [freqTruncAux, smul_coeff, RingHom.id_apply]; split_ifs <;> simp }
    1 (norm_freqTruncAux_le N)

theorem freqTrunc_def {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E) :
    (freqTrunc N u).coeff = fun k ↦ if k ∈ modeBox d N then u.coeff k else 0 := by rfl

@[simp, grind =] theorem freqTrunc_coeff {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E)
    (k : Fin d → ℤ) :
    (freqTrunc N u).coeff k = if k ∈ modeBox d N then u.coeff k else 0 := by rfl

/-- Idempotence of `freqTrunc N`. -/
@[simp] theorem freqTrunc_idem {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E) :
    freqTrunc N (freqTrunc N u) = freqTrunc N u := by
  ext k; simp only [freqTrunc_coeff]; split_ifs <;> rfl

/-- Self-adjointness of `freqTrunc N` with respect to the Gevrey inner product. -/
theorem inner_freqTrunc_left {r s φ : ℝ} (N : ℕ) (u v : PeriodicGevreySpace d r s φ E) :
    ⟪freqTrunc N u, v⟫_ℂ = ⟪u, freqTrunc N v⟫_ℂ := by
  refine (hasSum_inner (freqTrunc N u) v).unique ?_
  convert hasSum_inner u (freqTrunc N v) using 2 with k
  simp only [freqTrunc_coeff]; split_ifs <;> simp

/-- Contraction bound `‖freqTrunc N u‖ ≤ ‖u‖`. -/
theorem norm_freqTrunc_le {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E) :
    ‖freqTrunc N u‖ ≤ ‖u‖ := by
  change ‖freqTruncAux N u‖ ≤ ‖u‖
  simpa only [one_mul] using norm_freqTruncAux_le N u

/-- Tail contraction bound `‖u - freqTrunc N u‖ ≤ ‖u‖`. -/
theorem norm_sub_freqTrunc_le {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E) :
    ‖u - freqTrunc N u‖ ≤ ‖u‖ := by
  have hsq : ‖u - freqTrunc N u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (u - freqTrunc N u)) (hasSum_norm_sq u)
    simp only [sub_coeff, freqTrunc_coeff]
    split_ifs
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]; positivity
    · simp only [sub_zero, le_rfl]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- `freqTrunc N` preserves `IsRealHermitian J`. -/
theorem IsRealHermitian.freqTrunc {r s φ : ℝ} {J : E ≃ₗᵢ[ℝ] E} (N : ℕ)
    {u : PeriodicGevreySpace d r s φ E} (hu : IsRealHermitian J u) :
    IsRealHermitian J (PaperLib.PeriodicGevrey.freqTrunc N u) := by
  rw [isRealHermitian_iff] at hu ⊢; intro k
  simp only [freqTrunc_coeff, neg_mem_modeBox]; split_ifs <;> simp [hu k]

/-- `freqTrunc N` preserves `IsDivFree`. -/
theorem IsDivFree.freqTrunc {r s φ : ℝ} (N : ℕ)
    {u : PeriodicGevreySpace d r s φ (EuclideanSpace ℂ (Fin d))} (hu : IsDivFree u) :
    IsDivFree (PaperLib.PeriodicGevrey.freqTrunc N u) := by
  rw [isDivFree_iff] at hu ⊢; intro k
  simp only [freqTrunc_coeff]
  split_ifs
  · exact hu k
  · simp

/-- Strong convergence `freqTrunc N u → u` as `N → ∞`. -/
theorem tendsto_freqTrunc {r s φ : ℝ} (u : PeriodicGevreySpace d r s φ E) :
    Tendsto (fun N : ℕ ↦ freqTrunc N u) atTop (𝓝 u) := by
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ gevreyWeight r s φ k ^ 2 * ‖u.coeff k‖ ^ 2)
    (hasSum_norm_sq u).summable (fun k ↦ ?_) (Eventually.of_forall fun N k ↦ ?_)
  · let M : ℕ := ∑ i : Fin d, (k i).natAbs
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop M] with N hN
    have hmem : k ∈ modeBox d N := by
      rw [mem_modeBox]; intro i
      have hi : (k i).natAbs ≤ N :=
        (Finset.single_le_sum (fun m _ ↦ Nat.zero_le (k m).natAbs) (Finset.mem_univ i)).trans hN
      exact (Int.abs_eq_natAbs (k i)).trans_le (by exact_mod_cast hi)
    simp [hmem]
  · simp only [freqTrunc_coeff, mul_pow]
    split_ifs
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]; positivity
    · simp only [zero_sub, norm_neg, le_rfl]

private def singleCLM (r s φ : ℝ) (k : Fin d → ℤ) :
    E →L[ℂ] PeriodicGevreySpace d r s φ E :=
  LinearMap.mkContinuous
    { toFun := single r s φ k
      map_add' := single_add r s φ k
      map_smul' := single_smul r s φ k }
    (gevreyWeight r s φ k) fun v ↦ by
      change ‖single r s φ k v‖ ≤ gevreyWeight r s φ k * ‖v‖
      by_cases hk : k = 0
      · subst hk; simp only [single_zero_left, norm_zero]
        exact mul_nonneg (gevreyWeight_nonneg _ _ _ _) (norm_nonneg v)
      · rw [norm_single_of_ne_zero r s φ hk v]

/-- Lift of `freqTrunc N` from `(r, s, φ)` to arbitrary target parameters `(r', s', φ')`. -/
def freqTruncLift {r s φ : ℝ} (N : ℕ) (r' s' φ' : ℝ) :
    PeriodicGevreySpace d r s φ E →L[ℂ] PeriodicGevreySpace d r' s' φ' E :=
  ∑ k ∈ modeBox d N, (singleCLM r' s' φ' k).comp (coeffCLM r s φ k)

theorem freqTruncLift_def {r s φ : ℝ} (N : ℕ) (r' s' φ' : ℝ)
    (u : PeriodicGevreySpace d r s φ E) :
    freqTruncLift N r' s' φ' u = ∑ k ∈ modeBox d N, single r' s' φ' k (u.coeff k) := by
  simp [freqTruncLift, singleCLM]

@[simp, grind =] theorem freqTruncLift_coeff {r s φ : ℝ} (N : ℕ) (r' s' φ' : ℝ)
    (u : PeriodicGevreySpace d r s φ E) (m : Fin d → ℤ) :
    (freqTruncLift N r' s' φ' u).coeff m = if m ∈ modeBox d N then u.coeff m else 0 := by
  rw [freqTruncLift_def, sum_coeff]
  by_cases hm0 : m = 0
  · subst hm0; simp only [u.coeff_zero, ite_self, single_coeff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h <;> [exact absurd h.1.symm h.2; rfl]
  · by_cases hm : m ∈ modeBox d N
    · rw [Finset.sum_eq_single m]
      · simp [hm, hm0]
      · intro k _ hkm; simp [Ne.symm hkm]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · simp [hm]
      · intro k hk; have hmk : m ≠ k := fun h ↦ hm (h ▸ hk); simp [hmk]

@[simp] theorem freqTruncLift_same {r s φ : ℝ} (N : ℕ) (u : PeriodicGevreySpace d r s φ E) :
    freqTruncLift N r s φ u = freqTrunc N u := by ext k; simp

private theorem add_one_le_freqNorm_of_notMem_modeBox {N : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ modeBox d N) : (N : ℝ) + 1 ≤ freqNorm k := by
  rw [mem_modeBox] at hk; push Not at hk; obtain ⟨i, hi⟩ := hk
  have hi1 : (N : ℤ) + 1 ≤ |k i| := by omega
  have hir : (N : ℝ) + 1 ≤ |(k i : ℝ)| := by exact_mod_cast hi1
  refine hir.trans ?_
  rw [← Real.sqrt_sq_eq_abs, freqNorm_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

/-- **Exponential Gevrey tail bound** (`s = 1`, `0 < δ`, `r₁ ≤ r₂`):
`‖v - freqTrunc N v‖ ≤ exp(-δ * (N + 1)) * ‖u‖` for `v = inclusion hr _ zero_le_one u`. -/
theorem norm_inclusion_sub_freqTrunc_exp_le {r₁ r₂ φ δ : ℝ} (hr : r₁ ≤ r₂) (hδ : 0 < δ) (N : ℕ)
    (u : PeriodicGevreySpace d r₂ 1 (φ + δ) E) :
    ‖inclusion hr (by linarith : φ ≤ φ + δ) zero_le_one u -
        freqTrunc N (inclusion hr (by linarith : φ ≤ φ + δ) zero_le_one u)‖ ≤
      Real.exp (-δ * ((N : ℝ) + 1)) * ‖u‖ := by
  set v := inclusion hr (by linarith : φ ≤ φ + δ) zero_le_one u
  set C := Real.exp (-δ * ((N : ℝ) + 1))
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hsq : ‖v - freqTrunc N v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (v - freqTrunc N v))
      ((hasSum_norm_sq u).mul_left (C ^ 2))
    simp only [sub_coeff, freqTrunc_coeff, v, inclusion_coeff]
    split_ifs with hk
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]; positivity
    · simp only [sub_zero]
      have hN1 : (N : ℝ) + 1 ≤ freqNorm k := add_one_le_freqNorm_of_notMem_modeBox hk
      have hk1 : 1 ≤ freqNorm k := (le_add_of_nonneg_left (Nat.cast_nonneg N)).trans hN1
      have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, freqNorm_zero] at hk1; linarith
      have hw : gevreyWeight r₁ 1 φ k ≤ C * gevreyWeight r₂ 1 (φ + δ) k := by
        rw [gevreyWeight_of_ne_zero r₁ 1 φ hk_ne, gevreyWeight_of_ne_zero r₂ 1 (φ + δ) hk_ne]
        simp only [div_one, Real.rpow_one]
        have hpow : freqNorm k ^ r₁ ≤ freqNorm k ^ r₂ := Real.rpow_le_rpow_of_exponent_le hk1 hr
        have hexp : Real.exp (φ * freqNorm k) ≤ C * Real.exp ((φ + δ) * freqNorm k) := by
          rw [show C * Real.exp ((φ + δ) * freqNorm k) =
            Real.exp (-δ * ((N : ℝ) + 1) + (φ + δ) * freqNorm k) from (Real.exp_add _ _).symm]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hN1 hδ.le; linarith
        calc
          freqNorm k ^ r₁ * Real.exp (φ * freqNorm k)
            ≤ freqNorm k ^ r₂ * (C * Real.exp ((φ + δ) * freqNorm k)) :=
              mul_le_mul hpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg (freqNorm_nonneg k) r₂)
          _ = C * (freqNorm k ^ r₂ * Real.exp ((φ + δ) * freqNorm k)) := by ring
      have hsqw : gevreyWeight r₁ 1 φ k ^ 2 ≤ C ^ 2 * gevreyWeight r₂ 1 (φ + δ) k ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (gevreyWeight_nonneg _ _ _ _) hw 2
      exact (mul_le_mul_of_nonneg_right hsqw (sq_nonneg _)).trans_eq (by ring)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- **Polynomial Sobolev tail bound** (`r₁ ≤ r₂`, `φ₁ ≤ φ₂`, `0 ≤ s`):
`‖v - freqTrunc N v‖ ≤ (N + 1)^{-(r₂ - r₁)} * ‖u‖` for `v = inclusion hr hφ hs u`. -/
theorem norm_inclusion_sub_freqTrunc_rpow_le {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ ≤ φ₂)
    (hs : 0 ≤ s) (N : ℕ) (u : PeriodicGevreySpace d r₂ s φ₂ E) :
    ‖inclusion hr hφ hs u - freqTrunc N (inclusion hr hφ hs u)‖ ≤
      ((N : ℝ) + 1) ^ (-(r₂ - r₁)) * ‖u‖ := by
  set v := inclusion hr hφ hs u
  set C := ((N : ℝ) + 1) ^ (-(r₂ - r₁))
  have hC : 0 ≤ C := by positivity
  have hsq : ‖v - freqTrunc N v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq (v - freqTrunc N v))
      ((hasSum_norm_sq u).mul_left (C ^ 2))
    simp only [sub_coeff, freqTrunc_coeff, v, inclusion_coeff]
    split_ifs with hk
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]; positivity
    · simp only [sub_zero]
      have hN1 : (N : ℝ) + 1 ≤ freqNorm k := add_one_le_freqNorm_of_notMem_modeBox hk
      have hk1 : 1 ≤ freqNorm k := (le_add_of_nonneg_left (Nat.cast_nonneg N)).trans hN1
      have hk0 : 0 < freqNorm k := zero_lt_one.trans_le hk1
      have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, freqNorm_zero] at hk1; linarith
      have hw : gevreyWeight r₁ s φ₁ k ≤ C * gevreyWeight r₂ s φ₂ k := by
        have hmono : gevreyWeight r₂ s φ₁ k ≤ gevreyWeight r₂ s φ₂ k :=
          gevreyWeight_le_of_le le_rfl hφ hs k
        have hrpow : freqNorm k ^ (r₁ - r₂) ≤ C := by
          have : r₁ - r₂ = -(r₂ - r₁) := by ring
          rw [this]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hN1 (neg_nonpos.2 (sub_nonneg.2 hr))
        have hsplit : gevreyWeight r₁ s φ₁ k = freqNorm k ^ (r₁ - r₂) * gevreyWeight r₂ s φ₁ k := by
          rw [gevreyWeight_of_ne_zero r₁ s φ₁ hk_ne, gevreyWeight_of_ne_zero r₂ s φ₁ hk_ne,
            ← mul_assoc, ← Real.rpow_add hk0]; congr 2; ring
        rw [hsplit]
        exact mul_le_mul hrpow hmono (gevreyWeight_nonneg _ _ _ _) hC
      have hsqw : gevreyWeight r₁ s φ₁ k ^ 2 ≤ C ^ 2 * gevreyWeight r₂ s φ₂ k ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (gevreyWeight_nonneg _ _ _ _) hw 2
      exact (mul_le_mul_of_nonneg_right hsqw (sq_nonneg _)).trans_eq (by ring)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- Each finite-mode lift `freqTruncLift N r' s' φ'` is a compact operator when `E` is locally
compact. -/
theorem isCompactOperator_freqTruncLift [LocallyCompactSpace E] {r s φ : ℝ} (N : ℕ)
    (r' s' φ' : ℝ) :
    IsCompactOperator (freqTruncLift (d := d) (E := E) (r := r) (s := s) (φ := φ) N r' s' φ') := by
  rw [freqTruncLift]
  refine Finset.sum_induction _
    (fun G : PeriodicGevreySpace d r s φ E →L[ℂ] PeriodicGevreySpace d r' s' φ' E ↦
      IsCompactOperator G)
    (fun _ _ hG hG' ↦ hG.add hG') (by simpa using isCompactOperator_zero) fun k _ ↦ ?_
  rw [ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_of_locallyCompactSpace_dom (coeffCLM r s φ k)).clm_comp _

/-- **Rellich–Kondrachov compactness on `PeriodicGevreySpace`**: when `r₁ < r₂`, `φ₁ ≤ φ₂`, `0 ≤ s`,
and `E` is complete and locally compact, `inclusion hr.le hφ hs` is a compact operator. -/
theorem isCompactOperator_inclusion_of_lt [CompleteSpace E] [LocallyCompactSpace E]
    {r₁ r₂ s φ₁ φ₂ : ℝ} (hr : r₁ < r₂) (hφ : φ₁ ≤ φ₂) (hs : 0 ≤ s) :
    IsCompactOperator (inclusion (d := d) (E := E) hr.le hφ hs) := by
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun N : ℕ ↦ freqTruncLift N r₁ s φ₁) ?_
    (Eventually.of_forall fun N ↦ isCompactOperator_freqTruncLift N r₁ s φ₁)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(r₂ - r₁))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 hr)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have heq : freqTruncLift N r₁ s φ₁ u - inclusion hr.le hφ hs u =
      -(inclusion hr.le hφ hs u - freqTrunc N (inclusion hr.le hφ hs u)) := by
    ext k; simp [sub_eq_add_neg, add_comm]
  rw [sub_apply, heq, norm_neg]
  exact norm_inclusion_sub_freqTrunc_rpow_le hr.le hφ hs N u

/-- **Gevrey-radius compactness**: for `s = 1`, `r₁ ≤ r₂`, and strictly smaller radius `φ₁ < φ₂`,
when `E` is complete and locally compact, `inclusion hr hφ.le zero_le_one` is compact. -/
theorem isCompactOperator_inclusion_of_phi_lt [CompleteSpace E] [LocallyCompactSpace E]
    {r₁ r₂ φ₁ φ₂ : ℝ} (hr : r₁ ≤ r₂) (hφ : φ₁ < φ₂) :
    IsCompactOperator (inclusion (d := d) (E := E) (s := 1) hr hφ.le zero_le_one) := by
  obtain ⟨δ, rfl⟩ : ∃ δ, φ₂ = φ₁ + δ := ⟨φ₂ - φ₁, by ring⟩
  have hδ : 0 < δ := by linarith
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun N : ℕ ↦ freqTruncLift N r₁ 1 φ₁) ?_
    (Eventually.of_forall fun N ↦ isCompactOperator_freqTruncLift N r₁ 1 φ₁)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ Real.exp (-δ * ((N : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun u ↦ ?_
  have heq : freqTruncLift N r₁ 1 φ₁ u - inclusion hr hφ.le zero_le_one u =
      -(inclusion hr hφ.le zero_le_one u - freqTrunc N (inclusion hr hφ.le zero_le_one u)) := by
    ext k; simp [sub_eq_add_neg, add_comm]
  rw [sub_apply, heq, norm_neg]
  exact norm_inclusion_sub_freqTrunc_exp_le hr hδ N u

end TruncationAndCompactness

end PaperLib.PeriodicGevrey
