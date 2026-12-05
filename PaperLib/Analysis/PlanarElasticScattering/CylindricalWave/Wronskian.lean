module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel

/-!
# Small-Argument Asymptotics, Lommel Wronskians, and Nonvanishing of Hankel Functions

Small-argument logarithmic and pole asymptotics of Neumann's integer-order Weber–Bessel function
`Real.besselYInt`, Lommel's Wronskian identities for `(J_n, Y_n)`, `(J_n, H_n^{(1)})`, and
`(H_n^{(1)}, H_n^{(2)})`, Hermitian Wronskian imaginary parts, and unconditional strict
nonvanishing of `Complex.hankelH1Int`, `Complex.hankelH2Int`, and their derivatives on `(0, ∞)`.

## Main declarations

* `Real.tendsto_besselYInt_zero_sub_log`, `Real.tendsto_pow_mul_besselYInt_natCast`:
  small-argument logarithmic (`n = 0`) and pole (`m ≥ 1`) asymptotics as `x → 0⁺`.
* `Real.wronskian_besselJ_besselYInt`, `Real.besselJ_add_one_mul_besselYInt_sub`,
  `Complex.wronskian_besselJ_hankelH1Int`, `Complex.wronskian_hankelH1Int_hankelH2Int`:
  Lommel Wronskian identities on `(0, ∞)`.
* `Complex.im_star_hankelH1Int_mul_deriv`, `Complex.im_star_hankelH2Int_mul_deriv`,
  `Complex.hankelH1Int_ne_zero`, `Complex.norm_hankelH1Int_pos`,
  `Complex.deriv_hankelH1Int_ne_zero`, `Complex.norm_deriv_hankelH1Int_pos`,
  `Complex.hankelH2Int_ne_zero`, `Complex.deriv_hankelH2Int_ne_zero`: Hermitian Wronskian pairings
  and strict nonvanishing on `(0, ∞)`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

private lemma tendsto_nhdsGT_zero_of_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_log_div_two_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * Real.log (x / 2)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ Real.log u * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h0 : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsGT_zero_of_continuous (fun x : ℝ ↦ x / 2) (by fun_prop)
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h0, eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ half_pos hx⟩
  refine (((h1.comp hhalf).const_mul 2).congr' ?_).trans (by simp)
  filter_upwards [self_mem_nhdsWithin] with x _; dsimp only [Function.comp_apply]; ring

/-! ### Small-Argument Singular Asymptotics and Lommel Wronskians -/

namespace Real

/-- Small-argument logarithmic asymptotic of `Y_0`:
`lim_{x → 0⁺} (Y_0(x) - (2 / π) (log(x / 2) + γ)) = 0`. -/
theorem tendsto_besselYInt_zero_sub_log :
    Tendsto (fun x : ℝ ↦
      besselYInt 0 x - 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun x : ℝ ↦
      besselYInt 0 x - 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant)) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦
        (2 / Real.pi * ((besselJ 0 x - 1) / x)) * (x * Real.log (x / 2)) +
          2 / Real.pi * Real.eulerMascheroniConstant * (besselJ 0 x - 1) -
          (1 / Real.pi) * besselYSeriesNat 0 x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [besselYInt_zero_order, besselYNat_of_pos 0 hx, besselYSingularNat_zero, Nat.cast_zero]
    linear_combination
      -(2 / Real.pi * Real.log (x / 2)) * (div_mul_cancel₀ (besselJ 0 x - 1) hx.ne')
  rw [tendsto_congr' hev]
  have hslope : Tendsto (fun x : ℝ ↦ (besselJ 0 x - 1) / x) (𝓝[>] 0) (𝓝 0) := by
    have hb1 : besselJ 1 0 = 0 := by simp
    simpa [besselJ_zero_zero, hb1, smul_eq_mul, inv_mul_eq_div] using
      (hasDerivAt_besselJ_zero 0).tendsto_slope_zero_right
  have hb0 : Tendsto (fun x : ℝ ↦ besselJ 0 x - 1) (𝓝[>] 0) (𝓝 0) := by
    simpa [besselJ_zero_zero] using
      tendsto_nhdsGT_zero_of_continuous (fun x : ℝ ↦ besselJ (0 : ℕ) x - 1)
        ((continuous_besselJ_natCast 0).sub continuous_const)
  have hs0 : Tendsto (besselYSeriesNat 0) (𝓝[>] 0) (𝓝 0) := by
    simpa [besselYSeriesNat_at_zero] using
      tendsto_nhdsGT_zero_of_continuous (besselYSeriesNat 0) (continuous_besselYSeriesNat 0)
  simpa using (((hslope.const_mul (2 / Real.pi)).mul tendsto_mul_log_div_two_nhdsGT_zero).add
    (hb0.const_mul (2 / Real.pi * Real.eulerMascheroniConstant))).sub (hs0.const_mul (1 / Real.pi))

/-- Small-argument pole asymptotic for `m ≥ 1`:
`lim_{x → 0⁺} x^m Y_m(x) = -(2^m (m - 1)!) / π`. -/
theorem tendsto_pow_mul_besselYInt_natCast {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun x : ℝ ↦ x ^ m * besselYInt m x) (𝓝[>] 0)
      (𝓝 (-(2 ^ m * ((m - 1).factorial : ℝ)) / Real.pi)) := by
  have hev : (fun x : ℝ ↦ x ^ m * besselYInt m x) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦
        (2 / Real.pi * (x ^ (m - 1) * besselJ m x)) * (x * Real.log (x / 2)) +
          (2 / Real.pi * Real.eulerMascheroniConstant) * (x ^ m * besselJ m x) -
          (1 / Real.pi) * (∑ k ∈ Finset.range m,
            (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * 2 ^ m * (x / 2) ^ (2 * k)) -
          (1 / Real.pi) * (x ^ m * besselYSeriesNat m x) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hpow_m : x ^ m = x ^ (m - 1) * x := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hsing : x ^ m * besselYSingularNat m x = ∑ k ∈ Finset.range m,
        (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * 2 ^ m * (x / 2) ^ (2 * k) := by
      rw [besselYSingularNat_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hz : (x / 2) ^ (m : ℤ) * (x / 2) ^ (2 * (k : ℤ) - (m : ℤ)) = (x / 2) ^ (2 * k) := by
        rw [← zpow_add₀ (half_pos hx).ne',
          show (m : ℤ) + (2 * (k : ℤ) - (m : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; omega,
          zpow_natCast]
      rw [show x ^ m = 2 ^ m * (x / 2) ^ (m : ℤ) by
        rw [zpow_natCast, div_pow, mul_div_cancel₀ _ (pow_ne_zero m two_ne_zero)]]
      linear_combination (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * 2 ^ m * hz
    rw [besselYInt_natCast_of_pos m hx]
    linear_combination
      (2 / Real.pi * Real.log (x / 2) * besselJ m x) * hpow_m - (1 / Real.pi) * hsing
  rw [tendsto_congr' hev]
  have hbJ1 : Tendsto (fun x : ℝ ↦ x ^ (m - 1) * besselJ (m : ℝ) x) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_nhdsGT_zero_of_continuous (fun x : ℝ ↦ x ^ (m - 1) * besselJ (m : ℝ) x)
      ((continuous_pow (m - 1)).mul (continuous_besselJ_natCast m))
    rwa [besselJ_zero, ite_eq_right (Nat.cast_ne_zero.mpr (by omega)), mul_zero] at ht
  have hbJ2 : Tendsto (fun x : ℝ ↦ x ^ m * besselJ (m : ℝ) x) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : m ≠ 0)] using tendsto_nhdsGT_zero_of_continuous
      (fun x : ℝ ↦ x ^ m * besselJ (m : ℝ) x)
      ((continuous_pow m).mul (continuous_besselJ_natCast m))
  have hser : Tendsto (fun x : ℝ ↦ x ^ m * besselYSeriesNat m x) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : m ≠ 0)] using tendsto_nhdsGT_zero_of_continuous
      (fun x : ℝ ↦ x ^ m * besselYSeriesNat m x)
      ((continuous_pow m).mul (continuous_besselYSeriesNat m))
  have hsum : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range m,
      (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * 2 ^ m * (x / 2) ^ (2 * k))
      (𝓝[>] 0) (𝓝 (2 ^ m * ((m - 1).factorial : ℝ))) := by
    have ht := tendsto_nhdsGT_zero_of_continuous (fun x : ℝ ↦ ∑ k ∈ Finset.range m,
      (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * 2 ^ m * (x / 2) ^ (2 * k)) (by fun_prop)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rwa [Finset.sum_range_succ' _ j, Finset.sum_eq_zero fun i _ ↦ by
      simp [zero_pow (by omega : 2 * (i + 1) ≠ 0)], zero_add, Nat.factorial_zero, Nat.cast_one,
      div_one, add_tsub_cancel_right, pow_zero, mul_one, mul_comm (((j - 0).factorial : ℝ)),
      Nat.sub_zero] at ht
  have hlim := (((hbJ1.const_mul (2 / Real.pi)).mul tendsto_mul_log_div_two_nhdsGT_zero).add
    (hbJ2.const_mul (2 / Real.pi * Real.eulerMascheroniConstant))).sub
    (hsum.const_mul (1 / Real.pi)) |>.sub (hser.const_mul (1 / Real.pi))
  rwa [show 2 / Real.pi * 0 * 0 + 2 / Real.pi * Real.eulerMascheroniConstant * 0 -
      1 / Real.pi * (2 ^ m * ((m - 1).factorial : ℝ)) - 1 / Real.pi * 0 =
      -(2 ^ m * ((m - 1).factorial : ℝ)) / Real.pi by ring] at hlim

private lemma wronskian_besselJ_besselYInt_shift (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselJ n x * deriv (besselYInt n) x - deriv (besselJ n) x * besselYInt n x =
      besselJ ((n + 1 : ℤ) : ℝ) x * besselYInt n x - besselJ n x * besselYInt (n + 1) x := by
  rw [deriv_besselJ_int n hx.ne', deriv_besselYInt n hx,
    show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring]; ring

private lemma wronskian_besselJ_besselYInt_step (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselJ (n + 1 : ℤ) x * deriv (besselYInt (n + 1)) x -
        deriv (besselJ (n + 1 : ℤ)) x * besselYInt (n + 1) x =
      besselJ n x * deriv (besselYInt n) x - deriv (besselJ n) x * besselYInt n x := by
  rw [wronskian_besselJ_besselYInt_shift n hx]
  have hJ : deriv (besselJ (n + 1 : ℤ)) x =
      besselJ n x - ((n + 1 : ℤ) : ℝ) / x * besselJ (n + 1 : ℤ) x := by
    rw [deriv_besselJ_int_eq_sub_div]
    have hrec := two_mul_self_mul_besselJ ((n + 1 : ℤ) : ℝ) x
    rw [show ((n + 1 : ℤ) : ℝ) - 1 = (n : ℝ) by push_cast; ring] at hrec ⊢
    field_simp [hx.ne']; linarith
  rw [hJ, (hasDerivAt_besselYInt_sub_div (n + 1) hx).deriv, show n + 1 - 1 = n by omega]; ring

private lemma hasDerivAt_mul_wronskian_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦
        y * (besselJ 0 y * deriv (besselYInt 0) y - deriv (besselJ 0) y * besselYInt 0 y))
      0 x := by
  have hdJ1 :=
    (((contDiff_besselJ_int 0).contDiffAt (x := x)).differentiableAt (by norm_num)).hasDerivAt
  have hdJ2 := (((contDiff_besselJ_int 0).contDiffAt (x := x)).derivWithin (m := 1) (by simp))
    |>.differentiableAt one_ne_zero |>.hasDerivAt
  have hdY1 := ((contDiffAt_besselYInt 0 hx).differentiableAt (by norm_num)).hasDerivAt
  have hdY2 := (((contDiffAt_besselYInt 0 hx).derivWithin (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasDerivAt
  have hd := (hasDerivAt_id' x).mul ((hdJ1.mul hdY2).sub (hdJ2.mul hdY1))
  simp only [Int.cast_zero] at hd hdJ1 hdJ2
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  have hJ_ode := sq_mul_deriv_deriv_besselJ_int_add 0 x
  have hY_ode := sq_mul_deriv_deriv_besselYInt_add 0 hx
  simp only [Int.cast_zero] at hJ_ode hY_ode
  apply mul_left_cancel₀ hx.ne'
  linear_combination (besselJ 0 x) * hY_ode - (besselYInt 0 x) * hJ_ode

/-- **Lommel's Wronskian identity**: `J_n(x) Y_n'(x) - J_n'(x) Y_n(x) = 2 / (π x)` for all
`n : ℤ` and `0 < x`. -/
theorem wronskian_besselJ_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselJ n x * deriv (besselYInt n) x - deriv (besselJ n) x * besselYInt n x =
      2 / (Real.pi * x) := by
  have hzero : ∀ {y : ℝ}, 0 < y →
      besselJ 0 y * deriv (besselYInt 0) y - deriv (besselJ 0) y * besselYInt 0 y =
        2 / (Real.pi * y) := fun {y} hy ↦ by
    let F : ℝ → ℝ := fun t ↦
      t * (besselJ 0 t * deriv (besselYInt 0) t - deriv (besselJ 0) t * besselYInt 0 t)
    have hconst : ∀ z > 0, F z = F y := fun z hz ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun t (ht : 0 < t) ↦
          (hasDerivAt_mul_wronskian_zero ht).differentiableAt.differentiableWithinAt)
        (fun t (ht : 0 < t) ↦ (hasDerivAt_mul_wronskian_zero ht).deriv) hz hy
    have htend : Tendsto F (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
      have hev : F =ᶠ[𝓝[>] 0] fun z : ℝ ↦
          -(besselJ 0 z) * (z ^ 1 * besselYInt (1 : ℕ) z) +
            (besselJ 1 z / z) * (z ^ 2 * (besselYInt 0 z -
              2 / Real.pi * (Real.log (z / 2) + Real.eulerMascheroniConstant))) +
            (2 / Real.pi * besselJ 1 z) * (z * Real.log (z / 2)) +
            (2 / Real.pi * Real.eulerMascheroniConstant) * (z * besselJ 1 z) := by
        filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
        dsimp only [F]; rw [deriv_besselYInt_zero hz, deriv_besselJ_zero z, pow_one, Nat.cast_one]
        field_simp [hz.ne']; ring
      rw [tendsto_congr' hev]
      have hb0 : Tendsto (fun z : ℝ ↦ -besselJ 0 z) (𝓝[>] 0) (𝓝 (-1)) := by
        simpa [besselJ_zero_zero] using tendsto_nhdsGT_zero_of_continuous
          (fun z : ℝ ↦ -besselJ (0 : ℕ) z) ((continuous_besselJ_natCast 0).neg)
      have hy1 := tendsto_pow_mul_besselYInt_natCast (le_rfl : 1 ≤ 1)
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at hy1
      have hb1_div : Tendsto (fun z : ℝ ↦ besselJ 1 z / z) (𝓝[>] 0) (𝓝 (1 / 2)) := by
        have hd : HasDerivAt (besselJ (1 : ℝ)) (1 / 2) 0 := by
          simpa [besselJ_zero_zero, besselJ_zero] using hasDerivAt_besselJ_int 1 0
        have hb1_0 : besselJ (1 : ℝ) 0 = 0 := by simp
        simpa [hb1_0, smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero_right
      have hz2 : Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsGT_zero_of_continuous (fun z : ℝ ↦ z ^ 2) (continuous_pow 2)
      have hb1 : Tendsto (besselJ (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [besselJ_zero] using
          tendsto_nhdsGT_zero_of_continuous (besselJ (1 : ℕ)) (continuous_besselJ_natCast 1)
      have hzb1 : Tendsto (fun z : ℝ ↦ z * besselJ 1 z) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_nhdsGT_zero_of_continuous (fun z : ℝ ↦ z * besselJ (1 : ℕ) z)
          (continuous_id.mul (continuous_besselJ_natCast 1))
      have hlim := (((hb0.mul hy1).add (hb1_div.mul (hz2.mul tendsto_besselYInt_zero_sub_log))).add
        ((hb1.const_mul (2 / Real.pi)).mul tendsto_mul_log_div_two_nhdsGT_zero)).add
        (hzb1.const_mul (2 / Real.pi * Real.eulerMascheroniConstant))
      rwa [show (-1 : ℝ) * (-(2 ^ 1) / Real.pi) + 1 / 2 * (0 * 0) + 2 / Real.pi * 0 * 0 +
          2 / Real.pi * Real.eulerMascheroniConstant * 0 = 2 / Real.pi by ring] at hlim
    have htend_const : Tendsto F (𝓝[>] 0) (𝓝 (F y)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz ↦ (hconst z hz).symm)
    have hFy : F y = 2 / Real.pi := tendsto_nhds_unique htend_const htend
    dsimp only [F] at hFy; field_simp [hy.ne', Real.pi_ne_zero] at hFy ⊢; linarith
  have hnat : ∀ m : ℕ,
      besselJ (m : ℤ) x * deriv (besselYInt m) x - deriv (besselJ (m : ℤ)) x * besselYInt m x =
        2 / (Real.pi * x) := fun m ↦ by
    induction m with
    | zero => simpa using hzero hx
    | succ m ih => rw [Nat.cast_succ, wronskian_besselJ_besselYInt_step (m : ℤ) hx, ih]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · have hJ_fun : besselJ ((-(m : ℤ) : ℤ) : ℝ) = fun y ↦ (-1 : ℝ) ^ (m : ℤ) * besselJ (m : ℤ) y :=
      funext fun y ↦ by simpa using besselJ_neg_int (m : ℤ) y
    have hdJ : deriv (besselJ ((-(m : ℤ) : ℤ) : ℝ)) x =
        (-1 : ℝ) ^ (m : ℤ) * deriv (besselJ (m : ℤ)) x := by
      rw [hJ_fun, deriv_const_mul _
        (((contDiff_besselJ_int m).contDiffAt (x := x)).differentiableAt (by norm_num))]
    have hdY : deriv (besselYInt (-(m : ℤ))) x =
        (-1 : ℝ) ^ (m : ℤ) * deriv (besselYInt m) x := by
      rw [funext fun y ↦ besselYInt_neg_int (m : ℤ) y,
        deriv_const_mul _ ((contDiffAt_besselYInt m hx).differentiableAt (by norm_num))]
    rw [hdJ, hdY, congrFun hJ_fun x, besselYInt_neg_int]
    have hsq : (-1 : ℝ) ^ (m : ℤ) * (-1 : ℝ) ^ (m : ℤ) = 1 := by
      rw [zpow_natCast, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (besselJ (m : ℤ) x * deriv (besselYInt m) x -
      deriv (besselJ (m : ℤ)) x * besselYInt m x) * hsq + hnat m

/-- **Adjacent-order Lommel Wronskian**:
`J_{n + 1}(x) Y_n(x) - J_n(x) Y_{n + 1}(x) = 2 / (π x)` for all `n : ℤ` and `0 < x`. -/
theorem besselJ_add_one_mul_besselYInt_sub (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselJ (n + 1 : ℤ) x * besselYInt n x - besselJ n x * besselYInt (n + 1) x =
      2 / (Real.pi * x) := by
  rw [← wronskian_besselJ_besselYInt_shift n hx, wronskian_besselJ_besselYInt n hx]

end Real

namespace Complex

/-- **Wronskian of `J_n` and `H_n^{(1)}`**:
`J_n(x) (H_n^{(1)})'(x) - J_n'(x) H_n^{(1)}(x) = 2 i / (π x)` for `0 < x`. -/
theorem wronskian_besselJ_hankelH1Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (Real.besselJ n x : ℂ) * deriv (hankelH1Int n) x -
      ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) * hankelH1Int n x =
      2 * Complex.I / (Real.pi * x) := by
  rw [deriv_hankelH1Int_eq_add n hx, hankelH1Int_def]
  have hwc := congrArg ofReal (Real.wronskian_besselJ_besselYInt n hx)
  push_cast at hwc; linear_combination Complex.I * hwc

/-- **Wronskian of `H_n^{(1)}` and `H_n^{(2)}`**:
`H_n^{(1)}(x) (H_n^{(2)})'(x) - (H_n^{(1)})'(x) H_n^{(2)}(x) = -4 i / (π x)` for `0 < x`. -/
theorem wronskian_hankelH1Int_hankelH2Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH1Int n x * deriv (hankelH2Int n) x - deriv (hankelH1Int n) x * hankelH2Int n x =
      -(4 * Complex.I) / (Real.pi * x) := by
  rw [deriv_hankelH1Int_eq_add n hx, deriv_hankelH2Int_eq_sub n hx, hankelH1Int_def,
    hankelH2Int_def]
  have hwc := congrArg ofReal (Real.wronskian_besselJ_besselYInt n hx)
  push_cast at hwc; linear_combination -2 * Complex.I * hwc

/-- Imaginary part of the Hermitian Wronskian pairing for `H_n^{(1)}`:
`Im(conj(H_n^{(1)}(x)) (H_n^{(1)})'(x)) = 2 / (π x)` for `0 < x`. -/
theorem im_star_hankelH1Int_mul_deriv (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (star (hankelH1Int n x) * deriv (hankelH1Int n) x).im = 2 / (Real.pi * x) := by
  rw [star_hankelH1Int, hankelH2Int_def, deriv_hankelH1Int_eq_add n hx]
  have hw := Real.wronskian_besselJ_besselYInt n hx
  simp only [mul_im, sub_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im,
    mul_zero, sub_zero, add_zero, sub_im, add_im, zero_sub, zero_add]; linarith

/-- Imaginary part of the Hermitian Wronskian pairing for `H_n^{(2)}`:
`Im(conj(H_n^{(2)}(x)) (H_n^{(2)})'(x)) = -2 / (π x)` for `0 < x`. -/
theorem im_star_hankelH2Int_mul_deriv (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (star (hankelH2Int n x) * deriv (hankelH2Int n) x).im = -(2 / (Real.pi * x)) := by
  rw [star_hankelH2Int, hankelH1Int_def, deriv_hankelH2Int_eq_sub n hx]
  have hw := Real.wronskian_besselJ_besselYInt n hx
  simp only [mul_im, sub_re, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im,
    mul_zero, sub_zero, add_zero, sub_im, add_im, zero_sub, zero_add]; linarith

/-- Strict nonvanishing `H_n^{(1)}(x) ≠ 0` on `(0, ∞)`. -/
theorem hankelH1Int_ne_zero (n : ℤ) {x : ℝ} (hx : 0 < x) : hankelH1Int n x ≠ 0 := fun h0 ↦ by
  have him := im_star_hankelH1Int_mul_deriv n hx
  rw [h0, star_zero, zero_mul, zero_im] at him; linarith [div_pos two_pos (mul_pos Real.pi_pos hx)]

/-- Strict positivity `0 < ‖H_n^{(1)}(x)‖` on `(0, ∞)`. -/
theorem norm_hankelH1Int_pos (n : ℤ) {x : ℝ} (hx : 0 < x) : 0 < ‖hankelH1Int n x‖ :=
  norm_pos_iff.mpr (hankelH1Int_ne_zero n hx)

/-- Strict nonvanishing `(H_n^{(1)})'(x) ≠ 0` on `(0, ∞)`. -/
theorem deriv_hankelH1Int_ne_zero (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH1Int n) x ≠ 0 := fun h0 ↦ by
  have him := im_star_hankelH1Int_mul_deriv n hx
  rw [h0, mul_zero, zero_im] at him; linarith [div_pos two_pos (mul_pos Real.pi_pos hx)]

/-- Strict positivity `0 < ‖(H_n^{(1)})'(x)‖` on `(0, ∞)`. -/
theorem norm_deriv_hankelH1Int_pos (n : ℤ) {x : ℝ} (hx : 0 < x) :
    0 < ‖deriv (hankelH1Int n) x‖ :=
  norm_pos_iff.mpr (deriv_hankelH1Int_ne_zero n hx)

/-- Strict nonvanishing `H_n^{(2)}(x) ≠ 0` on `(0, ∞)`. -/
theorem hankelH2Int_ne_zero (n : ℤ) {x : ℝ} (hx : 0 < x) : hankelH2Int n x ≠ 0 := by
  rw [← star_hankelH1Int]; exact star_ne_zero.mpr (hankelH1Int_ne_zero n hx)

/-- Strict nonvanishing `(H_n^{(2)})'(x) ≠ 0` on `(0, ∞)`. -/
theorem deriv_hankelH2Int_ne_zero (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH2Int n) x ≠ 0 := by
  rw [deriv_hankelH2Int_eq_star n hx]; exact star_ne_zero.mpr (deriv_hankelH1Int_ne_zero n hx)

end Complex

end
