module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.CylinderFunction.HankelBridge
import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Multipole
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Graf's Addition Theorem for Zero-Order Cylinder Functions

This module proves Graf's zero-order addition theorem for Bessel, Weber–Bessel, and Hankel
cylinder functions on concentric regimes `0 ≤ x < y` (and unconditionally for `Real.besselJ` across
all `x, y, θ ∈ ℝ`), together with large-order geometric decay `O((x / y) ^ |n|)`, absolute
two-sided summability on `ℤ`, complex-order cylinder bridges, and two-dimensional Euclidean
two-point multipole expansions.

## Main declarations

* `Complex.isBigO_besselJ_mul_hankelH2Int`, `Complex.isBigO_besselJ_mul_hankelH1Int`,
  `Real.isBigO_besselJ_mul_besselYInt`: large-order geometric decay `O((x / y) ^ |n|)` along
  `Filter.cofinite` for `0 ≤ x < y`.
* `Complex.summable_norm_besselJ_mul_hankelH2Int`, `Complex.summable_besselJ_mul_hankelH2Int`,
  `Complex.summable_norm_besselJ_mul_hankelH1Int`, `Complex.summable_besselJ_mul_hankelH1Int`,
  `Real.summable_abs_besselJ_mul_besselYInt`, `Real.summable_besselJ_mul_besselYInt`: absolute
  summability over `n : ℤ` for `0 ≤ x < y`.
* `Complex.hasSum_graf_hankelH2Int`, `Complex.tsum_graf_hankelH2Int`,
  `Complex.hasSum_graf_hankelH1Int`, `Complex.tsum_graf_hankelH1Int`,
  `Complex.hasSum_graf_besselJ`, `Real.hasSum_graf_besselJ`, `Real.tsum_graf_besselJ`,
  `Real.hasSum_graf_besselYInt`, `Real.tsum_graf_besselYInt`: Graf's zero-order addition theorems
  for integer-order Hankel, Bessel, and Weber–Bessel functions.
* `Complex.hasSum_graf_hankelH2`, `Complex.hasSum_graf_hankelH1`, `Complex.hasSum_graf_besselY`:
  complex-order cylinder bridges along `(0, ∞)`.
* `Complex.hasSum_planar_graf_hankelH2Int`, `Complex.tsum_planar_graf_hankelH2Int`,
  `Complex.hasSum_planar_graf_hankelH1Int`, `Complex.tsum_planar_graf_hankelH1Int`: planar
  Euclidean two-point Graf expansions at wavenumber `k > 0`.
-/

public section

noncomputable section

open Filter Set Asymptotics MeasureTheory
open scoped Topology Real ContDiff Interval

/-! ### Chord positivity, parity invariance, and large-order geometric summability -/

private lemma chord_sq_ge_sub_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (θ : ℝ) :
    (y - x) ^ 2 ≤ x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ := by
  have hprod : 0 ≤ 2 * x * y * (1 - Real.cos θ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))
  linarith

private lemma sqrt_chord_pos {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    0 < Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) :=
  Real.sqrt_pos.mpr ((sq_pos_of_pos (sub_pos.mpr hxy)).trans_le
    (chord_sq_ge_sub_sq hx (hx.trans hxy.le) θ))

private lemma besselJ_int_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0) : Real.besselJ n 0 = 0 := by
  have hb := Real.abs_besselJ_int_le_pow_div_factorial n (L := 0) le_rfl
  rwa [mul_zero, zero_pow (Int.natAbs_ne_zero.mpr hn), zero_div, abs_nonpos_iff] at hb

private lemma tendsto_natAbs_cofinite : Tendsto Int.natAbs cofinite atTop := by
  rw [tendsto_atTop]
  intro N
  rw [eventually_cofinite]
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq, not_le] at hn
  exact ⟨by omega, by omega⟩

private lemma besselJ_mul_hankelH2Int_neg (n : ℤ) (x y : ℝ) :
    (Real.besselJ (-n : ℤ) x : ℂ) * Complex.hankelH2Int (-n) y =
      (Real.besselJ n x : ℂ) * Complex.hankelH2Int n y := by
  rw [Real.besselJ_neg_int, Complex.hankelH2Int_neg_int, Complex.ofReal_mul,
    Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  linear_combination (Real.besselJ n x : ℂ) * Complex.hankelH2Int n y * hsq

namespace Complex

/-- Large-order geometric decay `J_n(x) H_n^{(2)}(y) = O((x / y) ^ |n|)` along `Filter.cofinite`
for `0 ≤ x < y`. -/
theorem isBigO_besselJ_mul_hankelH2Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH2Int n y) =O[cofinite]
      (fun n : ℤ ↦ (x / y) ^ n.natAbs) := by
  have hy : 0 < y := hx.trans_lt hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cofinite_ne 0] with n hn
    simp [besselJ_int_zero_of_ne_zero hn]
  · have hrat : (fun m : ℕ ↦
        hankelH2Int m y /
          (I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) * ((y / 2 : ℝ) : ℂ) ^ (-(m : ℤ))))
        =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      have hinv : (fun m : ℕ ↦ (m : ℝ)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
        rw [norm_inv, Real.norm_natCast, norm_one, mul_one]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)
      have hone : (fun _ : ℕ ↦ (1 : ℂ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
        IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by simp)
      exact (((isBigO_hankelH2Int_div_factorial_pow_sub_one hy).trans hinv).add hone).congr_left
        fun _ ↦ sub_add_cancel _ _
    have hnat : (fun m : ℕ ↦ (Real.besselJ (m : ℤ) x : ℂ) * hankelH2Int m y) =O[atTop]
        (fun m : ℕ ↦ (x / y) ^ m) := by
      rw [isBigO_iff] at hrat ⊢
      obtain ⟨C, hC⟩ := hrat
      refine ⟨max C 0 / Real.pi, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ), hC] with m _ hmC
      have hC_nn : 0 ≤ max C 0 := le_max_right C 0
      have hmC' : ‖hankelH2Int m y /
          (I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) * ((y / 2 : ℝ) : ℂ) ^ (-(m : ℤ)))‖
          ≤ max C 0 := by
        rw [norm_one, mul_one] at hmC
        exact hmC.trans (le_max_left C 0)
      set D : ℂ :=
        I * ((((m - 1).factorial : ℝ) / Real.pi : ℝ) : ℂ) * ((y / 2 : ℝ) : ℂ) ^ (-(m : ℤ))
      have hD_norm : ‖D‖ = (((m - 1).factorial : ℝ) / Real.pi) * (y / 2) ^ (-(m : ℤ)) := by
        dsimp [D]
        rw [norm_mul, norm_mul, norm_I, one_mul, ← ofReal_zpow, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (zpow_pos (half_pos hy) _).le]
      have hH_le : ‖hankelH2Int m y‖ ≤ max C 0 * ‖D‖ := by
        rwa [norm_div, div_le_iff₀ (by rw [hD_norm]; positivity)] at hmC'
      have hJ_le : |Real.besselJ (m : ℝ) x| ≤ (x / 2) ^ m / (m.factorial : ℝ) := by
        simpa [show 2 * (x / 2) = x by ring] using
          Real.abs_besselJ_int_le_pow_div_factorial (m : ℤ) (half_pos hx_pos).le
      have hfac_le : ((m - 1).factorial : ℝ) / (m.factorial : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.factorial_le (Nat.sub_le m 1)
      have hpow_eq : (x / 2) ^ m * (y / 2) ^ (-(m : ℤ)) = (x / y) ^ m := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow]; congr 1; field_simp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast,
        Real.norm_of_nonneg (pow_nonneg (div_nonneg hx_pos.le hy.le) m)]
      calc |Real.besselJ (m : ℝ) x| * ‖hankelH2Int m y‖
          ≤ ((x / 2) ^ m / (m.factorial : ℝ)) * (max C 0 * ‖D‖) := by gcongr
        _ = (max C 0 / Real.pi) * (((m - 1).factorial : ℝ) / (m.factorial : ℝ)) *
              ((x / 2) ^ m * (y / 2) ^ (-(m : ℤ))) := by rw [hD_norm]; ring
        _ ≤ (max C 0 / Real.pi) * 1 * (x / y) ^ m := by rw [hpow_eq]; gcongr
        _ = (max C 0 / Real.pi) * (x / y) ^ m := by ring
    refine (hnat.comp_tendsto tendsto_natAbs_cofinite).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    refine Eventually.of_forall fun n ↦ ?_
    dsimp only [Function.comp_apply]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simp
    · rw [Int.natAbs_neg, Int.natAbs_natCast, besselJ_mul_hankelH2Int_neg]

/-- Large-order geometric decay `J_n(x) H_n^{(1)}(y) = O((x / y) ^ |n|)` along `Filter.cofinite`
for `0 ≤ x < y`. -/
theorem isBigO_besselJ_mul_hankelH1Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH1Int n y) =O[cofinite]
      (fun n : ℤ ↦ (x / y) ^ n.natAbs) := by
  rw [isBigO_iff]
  obtain ⟨C, hC⟩ := isBigO_iff.mp (isBigO_besselJ_mul_hankelH2Int hx hxy)
  refine ⟨C, hC.mono fun n hn ↦ ?_⟩
  rwa [← star_hankelH2Int, norm_mul, norm_star, ← norm_mul]

/-- Absolute summability of `J_n(x) H_n^{(2)}(y)` over `n : ℤ` for `0 ≤ x < y`. -/
theorem summable_norm_besselJ_mul_hankelH2Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Summable fun n : ℤ ↦ ‖(Real.besselJ n x : ℂ) * hankelH2Int n y‖ := by
  have hy : 0 < y := hx.trans_lt hxy
  have hgeom : Summable fun m : ℕ ↦ (x / y) ^ m :=
    summable_geometric_of_lt_one (div_nonneg hx hy.le) ((div_lt_one hy).mpr hxy)
  have hnat : Summable fun m : ℕ ↦ ‖(Real.besselJ (m : ℤ) x : ℂ) * hankelH2Int m y‖ := by
    have hbig : (fun m : ℕ ↦ (Real.besselJ (m : ℤ) x : ℂ) * hankelH2Int m y) =O[atTop]
        (fun m : ℕ ↦ (x / y) ^ m) :=
      (((isBigO_besselJ_mul_hankelH2Int hx hxy).comp_tendsto
        (Nat.cofinite_eq_atTop ▸ Function.Injective.tendsto_cofinite Int.ofNat_injective))
        |>.congr_left fun _ ↦ rfl).congr_right fun _ ↦ by simp
    exact summable_of_isBigO_nat hgeom hbig.norm_left
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun m ↦ by rw [besselJ_mul_hankelH2Int_neg]⟩

/-- Summability of `J_n(x) H_n^{(2)}(y)` over `n : ℤ` for `0 ≤ x < y`. -/
theorem summable_besselJ_mul_hankelH2Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Summable fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH2Int n y :=
  (summable_norm_besselJ_mul_hankelH2Int hx hxy).of_norm

/-- Absolute summability of `J_n(x) H_n^{(1)}(y)` over `n : ℤ` for `0 ≤ x < y`. -/
theorem summable_norm_besselJ_mul_hankelH1Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Summable fun n : ℤ ↦ ‖(Real.besselJ n x : ℂ) * hankelH1Int n y‖ :=
  (summable_norm_besselJ_mul_hankelH2Int hx hxy).congr fun n ↦ by
    rw [← star_hankelH2Int, norm_mul, norm_mul, norm_star]

/-- Summability of `J_n(x) H_n^{(1)}(y)` over `n : ℤ` for `0 ≤ x < y`. -/
theorem summable_besselJ_mul_hankelH1Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Summable fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH1Int n y :=
  (summable_norm_besselJ_mul_hankelH1Int hx hxy).of_norm

end Complex

namespace Real

/-- Large-order geometric decay `J_n(x) Y_n(y) = O((x / y) ^ |n|)` along `Filter.cofinite`
for `0 ≤ x < y`. -/
theorem isBigO_besselJ_mul_besselYInt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    (fun n : ℤ ↦ besselJ n x * besselYInt n y) =O[cofinite]
      (fun n : ℤ ↦ (x / y) ^ n.natAbs) := by
  refine (IsBigO.of_bound 1 ?_).trans (Complex.isBigO_besselJ_mul_hankelH1Int hx hxy)
  refine Eventually.of_forall fun n ↦ ?_
  rw [one_mul, Real.norm_eq_abs, ← show ((besselJ n x : ℂ) * Complex.hankelH1Int n y).im =
    besselJ n x * besselYInt n y by rw [Complex.hankelH1Int_def]; simp]
  exact Complex.abs_im_le_norm _

/-- Absolute summability of `|J_n(x) Y_n(y)|` over `n : ℤ` for `0 ≤ x < y`. -/
theorem summable_abs_besselJ_mul_besselYInt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Summable fun n : ℤ ↦ |besselJ n x * besselYInt n y| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (Complex.summable_norm_besselJ_mul_hankelH1Int hx hxy)
  rw [← show ((besselJ n x : ℂ) * Complex.hankelH1Int n y).im =
    besselJ n x * besselYInt n y by rw [Complex.hankelH1Int_def]; simp]
  exact Complex.abs_im_le_norm _

/-- Summability of `J_n(x) Y_n(y)` over `n : ℤ` for `0 ≤ x < y`. -/
theorem summable_besselJ_mul_besselYInt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Summable fun n : ℤ ↦ besselJ n x * besselYInt n y :=
  (summable_abs_besselJ_mul_besselYInt hx hxy).of_norm

end Real

/-! ### Wirtinger ladder operators and polar Fourier recurrences -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e0 : E2 := EuclideanSpace.single 0 1

private def e1 : E2 := EuclideanSpace.single 1 1

private def pvec (r θ : ℝ) : E2 := (r * Real.cos θ) • e0 + (r * Real.sin θ) • e1

private lemma pvec_zero_left (θ : ℝ) : pvec 0 θ = 0 := by simp [pvec]

private lemma pvec_apply_zero (r θ : ℝ) : pvec r θ 0 = r * Real.cos θ := by simp [pvec, e0, e1]

private lemma pvec_apply_one (r θ : ℝ) : pvec r θ 1 = r * Real.sin θ := by simp [pvec, e0, e1]

private lemma norm_pvec (r θ : ℝ) : ‖pvec r θ‖ = |r| := by
  have hsq : ‖pvec r θ‖ ^ 2 = |r| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pvec_apply_zero, pvec_apply_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma pvec_mem_ball {r R : ℝ} (hr : |r| < R) (θ : ℝ) :
    pvec r θ ∈ Metric.ball (0 : E2) R := by
  simpa [Metric.mem_ball, norm_pvec] using hr

private lemma contDiff_pvec_uncurry : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ pvec p.1 p.2) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2) • e0 + (p.1 * Real.sin p.2) • e1)
  fun_prop

private lemma continuous_pvec_right (r : ℝ) : Continuous (pvec r) := by
  change Continuous (fun θ : ℝ ↦ (r * Real.cos θ) • e0 + (r * Real.sin θ) • e1)
  fun_prop

private lemma hasDerivAt_pvec_left (r θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ pvec s θ) (Real.cos θ • e0 + Real.sin θ • e1) r := by
  have h0 := ((hasDerivAt_id r).mul_const (Real.cos θ)).smul_const e0
  have h1 := ((hasDerivAt_id r).mul_const (Real.sin θ)).smul_const e1
  exact (h0.add h1).congr_deriv (by simp)

private lemma hasDerivAt_pvec_right (r θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pvec r t) ((-r * Real.sin θ) • e0 + (r * Real.cos θ) • e1) θ := by
  have h0 := ((Real.hasDerivAt_cos θ).const_mul r).smul_const e0
  have h1 := ((Real.hasDerivAt_sin θ).const_mul r).smul_const e1
  exact (h0.add h1).congr_deriv (by simp [neg_mul, mul_neg])

private def wirtingerPlus (g : E2 → ℂ) (p : E2) : ℂ :=
  fderiv ℝ g p e0 + Complex.I * fderiv ℝ g p e1

private def wirtingerMinus (g : E2 → ℂ) (p : E2) : ℂ :=
  fderiv ℝ g p e0 - Complex.I * fderiv ℝ g p e1

private def angularCoeff (n : ℤ) (g : E2 → ℂ) (r : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (pvec r θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))

private lemma contDiffOn_angularIntegrand (n : ℤ) {g : E2 → ℂ} {R : ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ g (pvec p.1 p.2) * Complex.exp (-Complex.I * (n : ℂ) * (p.2 : ℂ)))
      (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * Real.pi]]) := by
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ pvec p.1 p.2)
      (Ioo (-R) R ×ˢ [[(0 : ℝ), 2 * Real.pi]]) (Metric.ball 0 R) := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩; exact pvec_mem_ball (abs_lt.mpr hr) θ
  have hg_comp := hg.comp (contDiff_pvec_uncurry.contDiffOn.of_le (by simp)) hmaps
  have hexp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (p.2 : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))
  exact hg_comp.mul hexp.contDiffOn

private lemma continuousAt_angularCoeff_zero (n : ℤ) {g : E2 → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) :
    ContinuousAt (angularCoeff n g) 0 := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (pvec r θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      (Ioo (-R) R) := by
    rw [← contDiffOn_zero (𝕜 := ℝ)]
    exact ContDiffOn.parametric_intervalIntegral isOpen_Ioo
      ((contDiffOn_angularIntegrand n hg).of_le zero_le_one)
  exact continuousAt_const.mul (hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hR⟩))

private lemma angularCoeff_zero_zero (g : E2 → ℂ) : angularCoeff 0 g 0 = g 0 := by
  simp only [angularCoeff, pvec_zero_left, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  field_simp [h2pi]

private lemma continuous_fderiv_pvec (v : E2) {g : E2 → ℂ} {R r : ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) (hr : |r| < R) :
    Continuous fun θ : ℝ ↦ fderiv ℝ g (pvec r θ) v :=
  ((hg.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
    continuousOn_const).comp_continuous (continuous_pvec_right r) fun θ ↦ pvec_mem_ball hr θ

private lemma hasDerivAt_angularCoeff (n : ℤ) {g : E2 → ℂ} {R r : ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) (hr : |r| < R) :
    HasDerivAt (angularCoeff n g)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e0 +
            (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e1) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) r := by
  let F : ℝ → ℝ → ℂ :=
    fun s θ ↦ g (pvec s θ) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  let F' : ℝ → ℝ → ℂ :=
    fun s θ ↦ ((Real.cos θ : ℂ) * fderiv ℝ g (pvec s θ) e0 +
      (Real.sin θ : ℂ) * fderiv ℝ g (pvec s θ) e1) *
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  set δ : ℝ := (|r| + R) / 2
  have hδ_gt : |r| < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < R := by dsimp [δ]; linarith
  have hs_nhds : Icc (-δ) δ ∈ 𝓝 r := Icc_mem_nhds (abs_lt.mp hδ_gt).1 (abs_lt.mp hδ_gt).2
  have hcont_F : ∀ s, |s| < R → Continuous (F s) := fun s hs ↦
    (hg.continuousOn.comp_continuous (continuous_pvec_right s)
      (fun θ ↦ pvec_mem_ball hs θ)).mul (by fun_prop)
  have hcont_F' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    have hmaps : MapsTo (fun p : ℝ × ℝ ↦ pvec p.1 p.2)
        (Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) (Metric.ball 0 R) := by
      rintro ⟨s, θ⟩ ⟨hs, _⟩; exact pvec_mem_ball ((abs_le.mpr hs).trans_lt hδ_lt) θ
    have hcf (v : E2) : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ g (pvec p.1 p.2) v)
        (Icc (-δ) δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      ((hg.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
        continuousOn_const).comp contDiff_pvec_uncurry.continuous.continuousOn hmaps
    have hcos_c : Continuous fun p : ℝ × ℝ ↦ (Real.cos p.2 : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
    have hsin_c : Continuous fun p : ℝ × ℝ ↦ (Real.sin p.2 : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)
    exact ((hcos_c.continuousOn.mul (hcf e0)).add
      (hsin_c.continuousOn.mul (hcf e1))).mul (by fun_prop)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_F'
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := r) (s := Icc (-δ) δ) (bound := fun _ ↦ M)
    (a := 0) (b := 2 * Real.pi) (μ := volume) hs_nhds
    (by
      filter_upwards [hs_nhds] with s hs
      exact (hcont_F s ((abs_le.mpr hs).trans_lt hδ_lt)).aestronglyMeasurable)
    ((hcont_F r hr).intervalIntegrable _ _)
    ((((by fun_prop : Continuous fun θ : ℝ ↦ (Real.cos θ : ℂ)).mul
      (continuous_fderiv_pvec e0 hg hr)).add
      ((by fun_prop : Continuous fun θ : ℝ ↦ (Real.sin θ : ℂ)).mul
        (continuous_fderiv_pvec e1 hg hr)) |>.mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun θ hθ s hs ↦ by
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ
      exact hM (s, θ) ⟨hs, Ioc_subset_Icc_self hθ⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ s hs ↦ by
      have hs_lt : |s| < R := (abs_le.mpr hs).trans_lt hδ_lt
      have hdg : DifferentiableAt ℝ g (pvec s θ) :=
        (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (pvec_mem_ball hs_lt θ))).differentiableAt
          one_ne_zero
      have hp := (hdg.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pvec_left s θ)).mul_const
        (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      exact hp.congr_deriv (by simp [F', map_add, map_smul, Complex.real_smul]))).2
  exact hd_int.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹

private lemma mul_angularCoeff_eq_integral (n : ℤ) {g : E2 → ℂ} {R r : ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) (hr0 : 0 < r) (hrR : r < R) :
    ((n : ℂ) / (r : ℂ)) * angularCoeff n g r =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.I * (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e0 -
            Complex.I * (Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e1) *
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  have hr_abs : |r| < R := by rwa [abs_of_pos hr0]
  let E : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  let H : ℝ → ℂ := fun θ ↦ g (pvec r θ) * E θ
  let G₁ : ℝ → ℂ := fun θ ↦
    (-(r * Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e0 +
      (r * Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e1) * E θ
  let G₂ : ℝ → ℂ := fun θ ↦ (-Complex.I * (n : ℂ)) * H θ
  have hcont_g : Continuous fun θ : ℝ ↦ g (pvec r θ) :=
    hg.continuousOn.comp_continuous (continuous_pvec_right r) fun θ ↦ pvec_mem_ball hr_abs θ
  have hcont_G₁ : Continuous G₁ :=
    ((((by fun_prop : Continuous fun θ : ℝ ↦ -(r * Real.sin θ : ℂ)).mul
      (continuous_fderiv_pvec e0 hg hr_abs)).add
      ((by fun_prop : Continuous fun θ : ℝ ↦ (r * Real.cos θ : ℂ)).mul
        (continuous_fderiv_pvec e1 hg hr_abs))).mul (by dsimp [E]; fun_prop))
  have hcont_G₂ : Continuous G₂ := continuous_const.mul (hcont_g.mul (by dsimp [E]; fun_prop))
  have hderiv_H : ∀ θ : ℝ, HasDerivAt H (G₁ θ + G₂ θ) θ := fun θ ↦ by
    have hdg : DifferentiableAt ℝ g (pvec r θ) :=
      (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (pvec_mem_ball hr_abs θ))).differentiableAt
        one_ne_zero
    have hd1 : HasDerivAt (fun t ↦ g (pvec r t))
        (-(r * Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e0 +
          (r * Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e1) θ :=
      (hdg.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_pvec_right r θ)).congr_deriv
        (by simp [map_add, map_smul, Complex.real_smul, neg_mul])
    have hd2 : HasDerivAt E ((-Complex.I * (n : ℂ)) * E θ) θ := by
      have hc : HasDerivAt (fun t : ℝ ↦ -Complex.I * (n : ℂ) * (t : ℂ))
          (-Complex.I * (n : ℂ)) θ := by
        simpa [mul_one] using
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ)).const_mul
            (-Complex.I * (n : ℂ))
      exact hc.cexp.congr_deriv (by dsimp [E]; ring)
    exact (hd1.mul hd2).congr_deriv (by dsimp [H, G₁, G₂]; ring)
  have hftc : (∫ θ in (0 : ℝ)..(2 * Real.pi), (G₁ θ + G₂ θ)) = H (2 * Real.pi) - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv_H θ)
      ((hcont_G₁.add hcont_G₂).intervalIntegrable _ _)
  have hper : H (2 * Real.pi) - H 0 = 0 := by
    dsimp [H, E]
    have hp : pvec r (2 * Real.pi) = pvec r 0 := by simp [pvec]
    have he : Complex.exp (-Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hp, he]; simp
  rw [hper, intervalIntegral.integral_add (hcont_G₁.intervalIntegrable _ _)
    (hcont_G₂.intervalIntegrable _ _)] at hftc
  have hint_G₂ : (∫ θ in (0 : ℝ)..(2 * Real.pi), G₂ θ) =
      (-Complex.I * (n : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ :=
    intervalIntegral.integral_const_mul _ _
  have heq : (-Complex.I * (n : ℂ)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), G₁ θ := by linear_combination hftc - hint_G₂
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hdef : angularCoeff n g r = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ :=
    rfl
  calc ((n : ℂ) / (r : ℂ)) * angularCoeff n g r
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((Complex.I / (r : ℂ)) *
            ((-Complex.I * (n : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ)) := by
          rw [hdef]; field_simp [hr_ne]
          simp only [Complex.I_sq]; ring
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), -(Complex.I / (r : ℂ)) * G₁ θ := by
          rw [heq, mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Complex.I * (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e0 -
              Complex.I * (Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e1) * E θ := by
          congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          dsimp [G₁]; push_cast; field_simp [hr_ne]; ring

private lemma deriv_angularCoeff_sub_eq_wirtingerPlus (n : ℤ) {g : E2 → ℂ} {R r : ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) (hr0 : 0 < r) (hrR : r < R) :
    deriv (angularCoeff n g) r - ((n : ℂ) / (r : ℂ)) * angularCoeff n g r =
      angularCoeff (n + 1) (wirtingerPlus g) r := by
  have hr_abs : |r| < R := by rwa [abs_of_pos hr0]
  rw [(hasDerivAt_angularCoeff n hg hr_abs).deriv, mul_angularCoeff_eq_integral n hg hr0 hrR,
    ← mul_sub]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ ((Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e0 +
        (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e1) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    ((((by fun_prop : Continuous fun θ : ℝ ↦ (Real.cos θ : ℂ)).mul
      (continuous_fderiv_pvec e0 hg hr_abs)).add
      ((by fun_prop : Continuous fun θ : ℝ ↦ (Real.sin θ : ℂ)).mul
        (continuous_fderiv_pvec e1 hg hr_abs))).mul (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ (Complex.I * (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e0 -
        Complex.I * (Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e1) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    ((((by fun_prop : Continuous fun θ : ℝ ↦ Complex.I * (Real.sin θ : ℂ)).mul
      (continuous_fderiv_pvec e0 hg hr_abs)).sub
      ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.I * (Real.cos θ : ℂ)).mul
        (continuous_fderiv_pvec e1 hg hr_abs))).mul (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2]
  dsimp [angularCoeff, wirtingerPlus]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * ((n + 1 : ℤ) : ℂ) * (θ : ℂ)) =
      ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [show -Complex.I * ((n + 1 : ℤ) : ℂ) * (θ : ℂ) =
      (-(θ : ℂ)) * Complex.I + (-Complex.I * (n : ℂ) * (θ : ℂ)) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hexp]
  linear_combination
    (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e1 *
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Complex.I_sq

private lemma deriv_angularCoeff_add_eq_wirtingerMinus (n : ℤ) {g : E2 → ℂ} {R r : ℝ}
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 R)) (hr0 : 0 < r) (hrR : r < R) :
    deriv (angularCoeff n g) r + ((n : ℂ) / (r : ℂ)) * angularCoeff n g r =
      angularCoeff (n - 1) (wirtingerMinus g) r := by
  have hr_abs : |r| < R := by rwa [abs_of_pos hr0]
  rw [(hasDerivAt_angularCoeff n hg hr_abs).deriv, mul_angularCoeff_eq_integral n hg hr0 hrR,
    ← mul_add]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ ((Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e0 +
        (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e1) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    ((((by fun_prop : Continuous fun θ : ℝ ↦ (Real.cos θ : ℂ)).mul
      (continuous_fderiv_pvec e0 hg hr_abs)).add
      ((by fun_prop : Continuous fun θ : ℝ ↦ (Real.sin θ : ℂ)).mul
        (continuous_fderiv_pvec e1 hg hr_abs))).mul (by fun_prop)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ (Complex.I * (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e0 -
        Complex.I * (Real.cos θ : ℂ) * fderiv ℝ g (pvec r θ) e1) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    ((((by fun_prop : Continuous fun θ : ℝ ↦ Complex.I * (Real.sin θ : ℂ)).mul
      (continuous_fderiv_pvec e0 hg hr_abs)).sub
      ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.I * (Real.cos θ : ℂ)).mul
        (continuous_fderiv_pvec e1 hg hr_abs))).mul (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi1 hi2]
  dsimp [angularCoeff, wirtingerMinus]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * ((n - 1 : ℤ) : ℂ) * (θ : ℂ)) =
      ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    rw [show -Complex.I * ((n - 1 : ℤ) : ℂ) * (θ : ℂ) =
      (θ : ℂ) * Complex.I + (-Complex.I * (n : ℂ) * (θ : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_ofReal_mul_I]
    ring
  rw [hexp]
  linear_combination
    (Real.sin θ : ℂ) * fderiv ℝ g (pvec r θ) e1 *
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Complex.I_sq

/-! ### Shifted Hankel multipoles and radial Wronskian separation -/

private def hankelMultipole (n : ℤ) (z : E2) : ℂ :=
  Elasticity.cylindricalMultipole (Complex.hankelH2Int n) n z

private def shiftedMultipole (n : ℤ) (q p : E2) : ℂ :=
  hankelMultipole n (p - q)

private lemma sub_ne_zero_of_mem_ball {q p : E2} (hp : p ∈ Metric.ball (0 : E2) ‖q‖) :
    p - q ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  intro hsub; rw [sub_eq_zero.mp hsub] at hp; exact lt_irrefl _ hp

private lemma contDiffOn_shiftedMultipole (n : ℤ) (q : E2) :
    ContDiffOn ℝ ∞ (shiftedMultipole n q) (Metric.ball 0 ‖q‖) := fun p hp ↦ by
  have hz : p - q ≠ 0 := sub_ne_zero_of_mem_ball hp
  exact ((Elasticity.contDiffAt_cylindricalMultipole n hz
    (Complex.contDiffAt_hankelH2Int n (norm_pos_iff.mpr hz))).comp p
    (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt

private lemma fderiv_shiftedMultipole_apply (n : ℤ) {q p : E2}
    (hp : p ∈ Metric.ball (0 : E2) ‖q‖) (v : E2) :
    fderiv ℝ (shiftedMultipole n q) p v = fderiv ℝ (hankelMultipole n) (p - q) v := by
  have hz : p - q ≠ 0 := sub_ne_zero_of_mem_ball hp
  have hd : DifferentiableAt ℝ (hankelMultipole n) (p - q) :=
    (Elasticity.contDiffAt_cylindricalMultipole (m := 1) n hz
      ((Complex.contDiffAt_hankelH2Int n (norm_pos_iff.mpr hz)).of_le (by simp))).differentiableAt
      one_ne_zero
  have hcomp : HasFDerivAt (shiftedMultipole n q)
      ((fderiv ℝ (hankelMultipole n) (p - q)).comp (ContinuousLinearMap.id ℝ E2 - 0)) p :=
    (hd.hasFDerivAt.comp p ((hasFDerivAt_id p).sub (hasFDerivAt_const q p))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hcomp.fderiv]; simp

private lemma wirtingerPlus_hankelMultipole (n : ℤ) {z : E2} (hz : z ≠ 0) :
    wirtingerPlus (hankelMultipole n) z = -hankelMultipole (n + 1) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnc : ((‖z‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hp_ne : Elasticity.polarPhasor z ≠ 0 := Elasticity.polarPhasor_ne_zero hz
  have hZ : DifferentiableAt ℝ (Complex.hankelH2Int n) ‖z‖ :=
    (Complex.hasDerivAt_hankelH2Int n hpos).differentiableAt
  change fderiv ℝ (Elasticity.cylindricalMultipole (Complex.hankelH2Int n) n) z e0 +
      Complex.I * fderiv ℝ (Elasticity.cylindricalMultipole (Complex.hankelH2Int n) n) z e1 =
    -Elasticity.cylindricalMultipole (Complex.hankelH2Int (n + 1)) (n + 1) z
  rw [Elasticity.fderiv_cylindricalMultipole_apply n hz hZ e0,
    Elasticity.fderiv_cylindricalMultipole_apply n hz hZ e1,
    show e0 0 = 1 by simp [e0], show e0 1 = 0 by simp [e0],
    show e1 0 = 0 by simp [e1], show e1 1 = 1 by simp [e1],
    Elasticity.cylindricalMultipole_def, Elasticity.cylindricalMultipole_def,
    Complex.deriv_hankelH2Int n hpos, zpow_add₀ hp_ne, zpow_one]
  conv_rhs =>
    arg 1; arg 2; arg 2
    rw [Elasticity.polarPhasor_of_ne_zero hz]
  push_cast; field_simp [hnc]; ring_nf; rw [Complex.I_sq]; ring

private lemma wirtingerMinus_hankelMultipole (n : ℤ) {z : E2} (hz : z ≠ 0) :
    wirtingerMinus (hankelMultipole n) z = hankelMultipole (n - 1) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnc : ((‖z‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hp_ne : Elasticity.polarPhasor z ≠ 0 := Elasticity.polarPhasor_ne_zero hz
  have hZ : DifferentiableAt ℝ (Complex.hankelH2Int n) ‖z‖ :=
    (Complex.hasDerivAt_hankelH2Int n hpos).differentiableAt
  change fderiv ℝ (Elasticity.cylindricalMultipole (Complex.hankelH2Int n) n) z e0 -
      Complex.I * fderiv ℝ (Elasticity.cylindricalMultipole (Complex.hankelH2Int n) n) z e1 =
    Elasticity.cylindricalMultipole (Complex.hankelH2Int (n - 1)) (n - 1) z
  have hderiv : deriv (Complex.hankelH2Int n) ‖z‖ =
      Complex.hankelH2Int (n - 1) ‖z‖ - ((n : ℂ) / (‖z‖ : ℂ)) * Complex.hankelH2Int n ‖z‖ :=
    (Complex.hasDerivAt_hankelH2Int_sub_div n hpos).deriv
  have hpinv : (Elasticity.polarPhasor z)⁻¹ =
      ((z 0 : ℂ) - Complex.I * (z 1 : ℂ)) / (‖z‖ : ℂ) := by
    rw [← Elasticity.star_polarPhasor, Elasticity.polarPhasor_of_ne_zero hz]
    change (starRingEnd ℂ) _ = _
    rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [Elasticity.fderiv_cylindricalMultipole_apply n hz hZ e0,
    Elasticity.fderiv_cylindricalMultipole_apply n hz hZ e1,
    show e0 0 = 1 by simp [e0], show e0 1 = 0 by simp [e0],
    show e1 0 = 0 by simp [e1], show e1 1 = 1 by simp [e1],
    Elasticity.cylindricalMultipole_def, Elasticity.cylindricalMultipole_def,
    hderiv, zpow_sub₀ hp_ne, zpow_one,
    div_eq_mul_inv (Elasticity.polarPhasor z ^ n), hpinv]
  push_cast; field_simp [hnc]; ring_nf; rw [Complex.I_sq]; ring

private lemma angularCoeff_wirtingerPlus_shiftedMultipole (m k : ℤ) {q : E2} {r : ℝ}
    (hr0 : 0 < r) (hrq : r < ‖q‖) :
    angularCoeff m (wirtingerPlus (shiftedMultipole k q)) r =
      -angularCoeff m (shiftedMultipole (k + 1) q) r := by
  dsimp [angularCoeff]
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hp : pvec r θ ∈ Metric.ball (0 : E2) ‖q‖ := pvec_mem_ball (by rwa [abs_of_pos hr0]) θ
  have hw : wirtingerPlus (shiftedMultipole k q) (pvec r θ) =
      -shiftedMultipole (k + 1) q (pvec r θ) := by
    dsimp [wirtingerPlus]
    rw [fderiv_shiftedMultipole_apply k hp e0, fderiv_shiftedMultipole_apply k hp e1]
    exact wirtingerPlus_hankelMultipole k (sub_ne_zero_of_mem_ball hp)
  rw [hw, neg_mul]

private lemma angularCoeff_wirtingerMinus_shiftedMultipole (m k : ℤ) {q : E2} {r : ℝ}
    (hr0 : 0 < r) (hrq : r < ‖q‖) :
    angularCoeff m (wirtingerMinus (shiftedMultipole k q)) r =
      angularCoeff m (shiftedMultipole (k - 1) q) r := by
  dsimp [angularCoeff]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hp : pvec r θ ∈ Metric.ball (0 : E2) ‖q‖ := pvec_mem_ball (by rwa [abs_of_pos hr0]) θ
  have hw : wirtingerMinus (shiftedMultipole k q) (pvec r θ) =
      shiftedMultipole (k - 1) q (pvec r θ) := by
    dsimp [wirtingerMinus]
    rw [fderiv_shiftedMultipole_apply k hp e0, fderiv_shiftedMultipole_apply k hp e1]
    exact wirtingerMinus_hankelMultipole k (sub_ne_zero_of_mem_ball hp)
  rw [hw]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' r : ℝ} (hf : HasDerivAt f f' r) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) r :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hf).congr_deriv (by simp)

private lemma hasDerivAt_besselJ_add_one_sub_div (n : ℤ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ (Real.besselJ (n + 1 : ℤ) s : ℂ))
      ((Real.besselJ n r : ℂ) - (((n + 1 : ℤ) : ℂ) / (r : ℂ)) * (Real.besselJ (n + 1 : ℤ) r : ℂ))
      r := by
  have hd_real : HasDerivAt (Real.besselJ (n + 1 : ℤ))
      (Real.besselJ n r - ((n + 1 : ℤ) : ℝ) / r * Real.besselJ (n + 1 : ℤ) r) r := by
    refine (Real.hasDerivAt_besselJ_int (n + 1) r).congr_deriv ?_
    have hrec := Real.two_mul_self_mul_besselJ ((n + 1 : ℤ) : ℝ) r
    rw [show ((n + 1 : ℤ) : ℝ) - 1 = (n : ℝ) by push_cast; ring] at hrec ⊢
    field_simp [hr.ne']; linarith
  refine (hasDerivAt_ofReal_comp hd_real).congr_deriv ?_
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]

private lemma radial_wronskian_is_const (n : ℤ) {q : E2} {Z₀ Z₁ : ℝ → ℂ}
    (hZ₀ : ∀ r ∈ Ioo 0 ‖q‖, HasDerivAt Z₀ (((n : ℂ) / (r : ℂ)) * Z₀ r - Z₁ r) r)
    (hZ₁ : ∀ r ∈ Ioo 0 ‖q‖,
      HasDerivAt Z₁ (-(((n + 1 : ℤ) : ℂ) / (r : ℂ)) * Z₁ r + Z₀ r) r) :
    ∀ ⦃r₁⦄, r₁ ∈ Ioo 0 ‖q‖ → ∀ ⦃r₂⦄, r₂ ∈ Ioo 0 ‖q‖ →
      (r₁ : ℂ) * (angularCoeff n (shiftedMultipole 0 q) r₁ * Z₁ r₁ -
          angularCoeff (n + 1) (shiftedMultipole 1 q) r₁ * Z₀ r₁) =
        (r₂ : ℂ) * (angularCoeff n (shiftedMultipole 0 q) r₂ * Z₁ r₂ -
          angularCoeff (n + 1) (shiftedMultipole 1 q) r₂ * Z₀ r₂) := by
  set A : ℝ → ℂ := angularCoeff n (shiftedMultipole 0 q)
  set B : ℝ → ℂ := fun r ↦ -angularCoeff (n + 1) (shiftedMultipole 1 q) r
  set W : ℝ → ℂ := fun r ↦ (r : ℂ) * (A r * Z₁ r + B r * Z₀ r)
  have hderiv_zero : ∀ r ∈ Ioo 0 ‖q‖, HasDerivAt W 0 r := by
    intro r ⟨hr0, hrq⟩
    have hr_abs : |r| < ‖q‖ := by rwa [abs_of_pos hr0]
    have hg0 : ContDiffOn ℝ 1 (shiftedMultipole 0 q) (Metric.ball 0 ‖q‖) :=
      (contDiffOn_shiftedMultipole 0 q).of_le (by simp)
    have hg1 : ContDiffOn ℝ 1 (shiftedMultipole 1 q) (Metric.ball 0 ‖q‖) :=
      (contDiffOn_shiftedMultipole 1 q).of_le (by simp)
    have hdA : HasDerivAt A (((n : ℂ) / (r : ℂ)) * A r + B r) r := by
      refine (hasDerivAt_angularCoeff n hg0 hr_abs).congr_deriv ?_
      rw [← (hasDerivAt_angularCoeff n hg0 hr_abs).deriv]
      have hsub := deriv_angularCoeff_sub_eq_wirtingerPlus n hg0 hr0 hrq
      rw [angularCoeff_wirtingerPlus_shiftedMultipole (n + 1) 0 hr0 hrq, zero_add] at hsub
      dsimp [A, B] at hsub ⊢; linear_combination hsub
    have hdB : HasDerivAt B (-(((n + 1 : ℤ) : ℂ) / (r : ℂ)) * B r - A r) r := by
      refine (hasDerivAt_angularCoeff (n + 1) hg1 hr_abs).neg.congr_deriv ?_
      rw [← (hasDerivAt_angularCoeff (n + 1) hg1 hr_abs).deriv]
      have hadd := deriv_angularCoeff_add_eq_wirtingerMinus (n + 1) hg1 hr0 hrq
      rw [angularCoeff_wirtingerMinus_shiftedMultipole (n + 1 - 1) 1 hr0 hrq,
        add_sub_cancel_right, sub_self] at hadd
      dsimp [A, B] at hadd ⊢; linear_combination -hadd
    have hdR : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := by
      simpa using hasDerivAt_ofReal_comp (hasDerivAt_id r)
    have hdW := (hdR.mul ((hdA.mul (hZ₁ r ⟨hr0, hrq⟩)).add (hdB.mul (hZ₀ r ⟨hr0, hrq⟩))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine hdW.congr_deriv ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    simp only [Pi.add_apply, Pi.mul_apply]
    push_cast; field_simp [hr_ne]; ring
  intro r₁ hr₁ r₂ hr₂
  have heq := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun r hr ↦ (hderiv_zero r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hderiv_zero r hr).deriv) hr₁ hr₂
  simpa only [W, A, B, neg_mul, ← sub_eq_add_neg] using heq

private lemma exists_angularCoeff_eq_mul_besselJ (n : ℤ) {q : E2} (hq : q ≠ 0) :
    ∃ α : ℂ, ∀ r ∈ Ioo 0 ‖q‖,
      angularCoeff n (shiftedMultipole 0 q) r = α * (Real.besselJ n r : ℂ) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  set A : ℝ → ℂ := angularCoeff n (shiftedMultipole 0 q)
  set C : ℝ → ℂ := angularCoeff (n + 1) (shiftedMultipole 1 q)
  have hJ_zero : ∀ r ∈ Ioo 0 ‖q‖,
      A r * (Real.besselJ (n + 1 : ℤ) r : ℂ) - C r * (Real.besselJ n r : ℂ) = 0 := by
    intro r hr
    set WJ : ℝ → ℂ := fun s ↦
      (s : ℂ) * (A s * (Real.besselJ (n + 1 : ℤ) s : ℂ) - C s * (Real.besselJ n s : ℂ))
    have hconst := radial_wronskian_is_const n (q := q)
      (Z₀ := fun s ↦ (Real.besselJ n s : ℂ))
      (Z₁ := fun s ↦ (Real.besselJ (n + 1 : ℤ) s : ℂ))
      (fun s hs ↦ by
        refine (hasDerivAt_ofReal_comp
          ((Real.hasDerivAt_besselJ (n : ℝ) hs.1).congr_deriv
            (by rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring]))).congr_deriv ?_
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast])
      (fun s hs ↦ (hasDerivAt_besselJ_add_one_sub_div n hs.1).congr_deriv (by ring))
    have hcont_WJ : ContinuousAt WJ 0 := by
      have hg0 : ContDiffOn ℝ 1 (shiftedMultipole 0 q) (Metric.ball 0 ‖q‖) :=
        (contDiffOn_shiftedMultipole 0 q).of_le (by simp)
      have hg1 : ContDiffOn ℝ 1 (shiftedMultipole 1 q) (Metric.ball 0 ‖q‖) :=
        (contDiffOn_shiftedMultipole 1 q).of_le (by simp)
      exact Complex.continuous_ofReal.continuousAt.mul
        (((continuousAt_angularCoeff_zero n hq_pos hg0).mul
          (Complex.continuous_ofReal.comp (Real.continuous_besselJ_int (n + 1))).continuousAt).sub
          ((continuousAt_angularCoeff_zero (n + 1) hq_pos hg1).mul
            (Complex.continuous_ofReal.comp (Real.continuous_besselJ_int n)).continuousAt))
    have htend0 : Tendsto WJ (𝓝[Ioo 0 ‖q‖] 0) (𝓝 0) := by
      simpa [WJ] using hcont_WJ.tendsto.mono_left nhdsWithin_le_nhds
    have htend_const : Tendsto WJ (𝓝[Ioo 0 ‖q‖] 0) (𝓝 (WJ r)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ hconst hr hs)
    have hne : (𝓝[Ioo 0 ‖q‖] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hq_pos.ne]; exact ⟨le_rfl, hq_pos.le⟩)
    exact (mul_eq_zero.mp (tendsto_nhds_unique htend_const htend0)).resolve_left
      (Complex.ofReal_ne_zero.mpr hr.1.ne')
  set r₀ : ℝ := ‖q‖ / 2
  have hr₀ : r₀ ∈ Ioo 0 ‖q‖ := ⟨half_pos hq_pos, half_lt_self hq_pos⟩
  set WY : ℝ → ℂ := fun s ↦
    (s : ℂ) * (A s * (Real.besselYInt (n + 1) s : ℂ) - C s * (Real.besselYInt n s : ℂ))
  refine ⟨-((Real.pi : ℂ) / 2) * WY r₀, fun r hr ↦ ?_⟩
  have hWY : WY r = WY r₀ :=
    radial_wronskian_is_const n (q := q)
      (Z₀ := fun s ↦ (Real.besselYInt n s : ℂ))
      (Z₁ := fun s ↦ (Real.besselYInt (n + 1) s : ℂ))
      (fun s hs ↦ by
        simpa [sub_eq_neg_add, add_comm] using
          hasDerivAt_ofReal_comp (Real.hasDerivAt_besselYInt n hs.1))
      (fun s hs ↦ by
        simpa [add_sub_cancel_right, sub_eq_neg_add, add_comm] using
          hasDerivAt_ofReal_comp (Real.hasDerivAt_besselYInt_sub_div (n + 1) hs.1))
      hr hr₀
  have hwronsk : (Real.besselJ (n + 1 : ℤ) r : ℂ) * (Real.besselYInt n r : ℂ) -
      (Real.besselJ n r : ℂ) * (Real.besselYInt (n + 1) r : ℂ) =
      2 / ((Real.pi : ℂ) * (r : ℂ)) := by
    simpa using congrArg Complex.ofReal (Real.besselJ_add_one_mul_besselYInt_sub n hr.1)
  have hcomb : (r : ℂ) * A r * ((Real.besselJ (n + 1 : ℤ) r : ℂ) * (Real.besselYInt n r : ℂ) -
      (Real.besselJ n r : ℂ) * (Real.besselYInt (n + 1) r : ℂ)) =
      -WY r * (Real.besselJ n r : ℂ) := by
    dsimp [WY]; linear_combination (r : ℂ) * (Real.besselYInt n r : ℂ) * hJ_zero r hr
  rw [hwronsk, hWY] at hcomb
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hr_ne, hpi_ne] at hcomb ⊢
  linear_combination hcomb

private lemma angularCoeff_shiftedMultipole_eq (n : ℤ) {q : E2} (hq : q ≠ 0) {r : ℝ}
    (hr0 : 0 < r) (hrq : r < ‖q‖) :
    angularCoeff n (shiftedMultipole 0 q) r =
      shiftedMultipole (-n) q 0 * (Real.besselJ n r : ℂ) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨α, hα⟩ := exists_angularCoeff_eq_mul_besselJ n hq
  suffices hα_eq : α = shiftedMultipole (-n) q 0 by rw [← hα_eq]; exact hα r ⟨hr0, hrq⟩
  have hlim_zero (g : E2 → ℂ) (hg : ContDiffOn ℝ 1 g (Metric.ball 0 ‖q‖))
      (hval : ∀ s ∈ Ioo 0 ‖q‖, angularCoeff 0 g s = α * (Real.besselJ (0 : ℤ) s : ℂ)) :
      α = g 0 := by
    have ht1 : Tendsto (angularCoeff 0 g) (𝓝[Ioo 0 ‖q‖] 0) (𝓝 (g 0)) := by
      rw [← angularCoeff_zero_zero g]
      exact (continuousAt_angularCoeff_zero 0 hq_pos hg).tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (angularCoeff 0 g) (𝓝[Ioo 0 ‖q‖] 0) (𝓝 α) := by
      have hc : ContinuousAt (fun s : ℝ ↦ α * (Real.besselJ (0 : ℤ) s : ℂ)) 0 :=
        continuousAt_const.mul
          (Complex.continuous_ofReal.comp (Real.continuous_besselJ_int 0)).continuousAt
      have h0 : α * (Real.besselJ (0 : ℤ) 0 : ℂ) = α := by simp
      refine (h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs; exact (hval s hs).symm
    have hne : (𝓝[Ioo 0 ‖q‖] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hq_pos.ne]; exact ⟨le_rfl, hq_pos.le⟩)
    exact tendsto_nhds_unique ht2 ht1
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have step : ∀ k : ℕ, k ≤ m → ∀ s ∈ Ioo 0 ‖q‖,
        angularCoeff ((m : ℤ) - (k : ℤ)) (shiftedMultipole (-(k : ℤ)) q) s =
          α * (Real.besselJ (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) s : ℂ) := by
      intro k; induction k with
      | zero =>
        intro _ s hs
        have h0 := hα s hs
        simpa only [Int.natCast_zero, sub_zero, neg_zero] using h0
      | succ k ih =>
        intro hkm s hs
        have ih' := ih (Nat.le_of_succ_le hkm)
        set idx : ℤ := (m : ℤ) - ((k + 1 : ℕ) : ℤ)
        have hidx1 : (m : ℤ) - (k : ℤ) = idx + 1 := by dsimp [idx]; omega
        have hg : ContDiffOn ℝ 1 (shiftedMultipole (-(k : ℤ)) q) (Metric.ball 0 ‖q‖) :=
          (contDiffOn_shiftedMultipole (-(k : ℤ)) q).of_le (by simp)
        have hadd := deriv_angularCoeff_add_eq_wirtingerMinus (idx + 1) hg hs.1 hs.2
        rw [angularCoeff_wirtingerMinus_shiftedMultipole (idx + 1 - 1) (-(k : ℤ)) hs.1 hs.2,
          add_sub_cancel_right, show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at hadd
        have hder : deriv (angularCoeff (idx + 1) (shiftedMultipole (-(k : ℤ)) q)) s =
            α * ((Real.besselJ idx s : ℂ) -
              (((idx + 1 : ℤ) : ℂ) / (s : ℂ)) * (Real.besselJ (idx + 1 : ℤ) s : ℂ)) := by
          have hev : angularCoeff (idx + 1) (shiftedMultipole (-(k : ℤ)) q) =ᶠ[𝓝 s]
              fun t ↦ α * (Real.besselJ (idx + 1 : ℤ) t : ℂ) := by
            filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
            have ht' := ih' t ht
            rwa [hidx1] at ht'
          rw [hev.deriv_eq]
          exact ((hasDerivAt_besselJ_add_one_sub_div idx hs.1).const_mul α).deriv
        have hval_s : angularCoeff (idx + 1) (shiftedMultipole (-(k : ℤ)) q) s =
            α * (Real.besselJ (idx + 1 : ℤ) s : ℂ) := by
          have hs' := ih' s hs
          rwa [hidx1] at hs'
        rw [hder, hval_s] at hadd
        linear_combination -hadd
    exact hlim_zero (shiftedMultipole (-(m : ℤ)) q)
      ((contDiffOn_shiftedMultipole (-(m : ℤ)) q).of_le (by simp)) fun s hs ↦ by
        have hm0 := step m le_rfl s hs
        rwa [sub_self] at hm0
  · have step : ∀ k : ℕ, k ≤ m → ∀ s ∈ Ioo 0 ‖q‖,
        angularCoeff (-(m : ℤ) + (k : ℤ)) (shiftedMultipole (k : ℤ) q) s =
          α * (Real.besselJ ((-(m : ℤ) + (k : ℤ) : ℤ) : ℝ) s : ℂ) := by
      intro k; induction k with
      | zero =>
        intro _ s hs
        have h0 := hα s hs
        simpa only [Int.natCast_zero, add_zero] using h0
      | succ k ih =>
        intro hkm s hs
        have ih' := ih (Nat.le_of_succ_le hkm)
        set idx : ℤ := -(m : ℤ) + (k : ℤ)
        have hidx1 : -(m : ℤ) + ((k + 1 : ℕ) : ℤ) = idx + 1 := by dsimp [idx]; omega
        have hg : ContDiffOn ℝ 1 (shiftedMultipole (k : ℤ) q) (Metric.ball 0 ‖q‖) :=
          (contDiffOn_shiftedMultipole (k : ℤ) q).of_le (by simp)
        have hsub := deriv_angularCoeff_sub_eq_wirtingerPlus idx hg hs.1 hs.2
        rw [angularCoeff_wirtingerPlus_shiftedMultipole (idx + 1) (k : ℤ) hs.1 hs.2] at hsub
        have hder : deriv (angularCoeff idx (shiftedMultipole (k : ℤ) q)) s =
            α * (((idx : ℂ) / (s : ℂ)) * (Real.besselJ idx s : ℂ) -
              (Real.besselJ (idx + 1 : ℤ) s : ℂ)) := by
          have hev : angularCoeff idx (shiftedMultipole (k : ℤ) q) =ᶠ[𝓝 s]
              fun t ↦ α * (Real.besselJ idx t : ℂ) := by
            filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; exact ih' t ht
          rw [hev.deriv_eq]
          have hdJ : HasDerivAt (fun t : ℝ ↦ (Real.besselJ idx t : ℂ))
              (((idx : ℂ) / (s : ℂ)) * (Real.besselJ idx s : ℂ) -
                (Real.besselJ (idx + 1 : ℤ) s : ℂ)) s := by
            refine (hasDerivAt_ofReal_comp ((Real.hasDerivAt_besselJ (idx : ℝ) hs.1).congr_deriv
              (by rw [show (idx : ℝ) + 1 = ((idx + 1 : ℤ) : ℝ) by push_cast; ring]))).congr_deriv ?_
            rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]
          exact (hdJ.const_mul α).deriv
        rw [hder, ih' s hs] at hsub
        rw [hidx1, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
        linear_combination hsub
    simpa [neg_neg] using hlim_zero (shiftedMultipole (m : ℤ) q)
      ((contDiffOn_shiftedMultipole (m : ℤ) q).of_le (by simp)) fun s hs ↦ by
        have hm0 := step m le_rfl s hs
        rwa [neg_add_cancel] at hm0

private lemma shiftedMultipole_neg_at_axis (n : ℤ) {y : ℝ} (hy : 0 < y) :
    shiftedMultipole (-n) (y • e0) 0 = Complex.hankelH2Int n y := by
  dsimp [shiftedMultipole, hankelMultipole]
  rw [zero_sub, Elasticity.cylindricalMultipole_def]
  have hnorm : ‖-(y • e0)‖ = y := by
    rw [show -(y • e0) = pvec (-y) 0 by simp [pvec, neg_smul], norm_pvec, abs_neg, abs_of_pos hy]
  have hne : -(y • e0) ≠ 0 := fun h0 ↦ hy.ne' (by rw [← hnorm, h0, norm_zero])
  have hphasor : Elasticity.polarPhasor (-(y • e0)) = -1 := by
    rw [Elasticity.polarPhasor_of_ne_zero hne, hnorm,
      show (-(y • e0)) 0 = -y by simp [e0], show (-(y • e0)) 1 = 0 by simp [e0] ]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    push_cast; field_simp [hyc]; ring
  rw [hnorm, hphasor, Complex.hankelH2Int_neg_int]
  have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n) = 1 := by
    rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  linear_combination Complex.hankelH2Int n y * hpow

/-! ### Graf's addition theorems and planar Euclidean corollaries -/

private def circlePoint (x : ℝ) (t : AddCircle (2 * Real.pi)) : E2 :=
  (x * (fourier 1 t).re) • e0 + (x * (fourier 1 t).im) • e1

private lemma circlePoint_coe (x θ : ℝ) :
    circlePoint x (θ : AddCircle (2 * Real.pi)) = pvec x θ := by
  have h1 : fourier (T := 2 * Real.pi) 1 (θ : AddCircle (2 * Real.pi)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]; congr 1
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]
  simp only [circlePoint, pvec, h1, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma norm_circlePoint {x : ℝ} (hx : 0 ≤ x) (t : AddCircle (2 * Real.pi)) :
    ‖circlePoint x t‖ = x := by
  have hsq : ‖circlePoint x t‖ ^ 2 = x ^ 2 := by
    have h1 : ‖fourier 1 t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    have hns : (fourier 1 t).re ^ 2 + (fourier 1 t).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (fourier 1 t)
      rw [h1, one_pow, Complex.normSq_apply] at h; linarith
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      show circlePoint x t 0 = x * (fourier 1 t).re by simp [circlePoint, e0, e1],
      show circlePoint x t 1 = x * (fourier 1 t).im by simp [circlePoint, e0, e1],
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linear_combination x ^ 2 * hns
  exact (sq_eq_sq₀ (norm_nonneg _) hx).mp hsq

private lemma norm_pvec_sub_axis (x y θ : ℝ) :
    ‖pvec x θ - y • e0‖ = Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    show (pvec x θ - y • e0) 0 = x * Real.cos θ - y by simp [pvec, e0, e1],
    show (pvec x θ - y • e0) 1 = x * Real.sin θ by simp [pvec, e0, e1],
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  linear_combination x ^ 2 * Real.cos_sq_add_sin_sq θ

namespace Complex

/-- **Graf's zero-order addition theorem for `Complex.hankelH2Int`** (`0 ≤ x < y`):
`∑_{n ∈ ℤ} J_n(x) H_n^{(2)}(y) e^{i n θ} = H_0^{(2)}(√(x^2 + y^2 - 2 x y cos θ))`. -/
theorem hasSum_graf_hankelH2Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH2Int n y * exp (I * (n : ℂ) * (θ : ℂ)))
      (hankelH2Int 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ))) := by
  have hy : 0 < y := hx.trans_lt hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [show Real.sqrt (0 ^ 2 + y ^ 2 - 2 * 0 * y * Real.cos θ) = y by simp [Real.sqrt_sq hy.le] ]
    simpa using hasSum_single (f := fun n : ℤ ↦
      (Real.besselJ n 0 : ℂ) * hankelH2Int n y * exp (I * (n : ℂ) * (θ : ℂ))) 0 fun n hn ↦ by
      simp [besselJ_int_zero_of_ne_zero hn]
  · let hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let q : E2 := y • e0
    have hq_norm : ‖q‖ = y := by
      rw [show q = pvec y 0 by simp [q, pvec], norm_pvec, abs_of_pos hy]
    have hq_ne : q ≠ 0 := fun h0 ↦ hy.ne (by rw [← hq_norm, h0, norm_zero])
    have hc_cp : Continuous (circlePoint x) :=
      (((continuous_re.comp (map_continuous (fourier 1))).const_mul x).smul
        continuous_const).add
        (((continuous_im.comp (map_continuous (fourier 1))).const_mul x).smul continuous_const)
    let f : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun t ↦ shiftedMultipole 0 q (circlePoint x t),
        (contDiffOn_shiftedMultipole 0 q).continuousOn.comp_continuous hc_cp fun t ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_circlePoint hx_pos.le, hq_norm]; exact hxy⟩
    have hcoeff : ∀ n : ℤ,
        @fourierCoeff (2 * Real.pi) hT _ _ _ f n =
          (Real.besselJ n x : ℂ) * hankelH2Int n y := fun n ↦ by
      rw [@fourierCoeff_eq_intervalIntegral (2 * Real.pi) hT _ _ _ f n 0, zero_add]
      have hint : (1 / (2 * Real.pi)) •
          (∫ t in (0 : ℝ)..(2 * Real.pi),
            @fourier (2 * Real.pi) (-n) t • f (t : AddCircle (2 * Real.pi))) =
          angularCoeff n (shiftedMultipole 0 q) x := by
        rw [Complex.real_smul, one_div, Complex.ofReal_inv]
        dsimp [angularCoeff]; congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hf_exp : @fourier (2 * Real.pi) (-n) (t : AddCircle (2 * Real.pi)) =
            exp (-I * (n : ℂ) * (t : ℂ)) := by
          rw [fourier_coe_apply]; congr 1
          have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
          push_cast; field_simp [hpi]
        change @fourier (2 * Real.pi) (-n) (t : AddCircle (2 * Real.pi)) *
            shiftedMultipole 0 q (circlePoint x t) = _
        rw [hf_exp, circlePoint_coe, mul_comm]
      rw [hint, angularCoeff_shiftedMultipole_eq n hq_ne hx_pos (hq_norm.symm ▸ hxy),
        shiftedMultipole_neg_at_axis n hy, mul_comm]
    have hsum_coeff : Summable (@fourierCoeff (2 * Real.pi) hT _ _ _ f) := by
      rw [funext hcoeff]; exact summable_besselJ_mul_hankelH2Int hx_pos.le hxy
    have hpt := @has_pointwise_sum_fourier_series_of_summable (2 * Real.pi) hT f hsum_coeff
      (θ : AddCircle (2 * Real.pi))
    have hf_eval : f (θ : AddCircle (2 * Real.pi)) =
        hankelH2Int 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ)) := by
      change shiftedMultipole 0 q (circlePoint x (θ : AddCircle (2 * Real.pi))) = _
      rw [circlePoint_coe]; dsimp [shiftedMultipole, hankelMultipole]
      rw [Elasticity.cylindricalMultipole_def, zpow_zero, mul_one, norm_pvec_sub_axis]
    rw [hf_eval] at hpt
    refine hpt.congr_fun fun n ↦ ?_
    rw [hcoeff n, smul_eq_mul, fourier_coe_apply]; congr 2
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]

/-- Infinite-series (`tsum`) form of Graf's zero-order addition theorem for
`Complex.hankelH2Int`. -/
theorem tsum_graf_hankelH2Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    (∑' n : ℤ, (Real.besselJ n x : ℂ) * hankelH2Int n y * exp (I * (n : ℂ) * (θ : ℂ))) =
      hankelH2Int 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ)) :=
  (hasSum_graf_hankelH2Int hx hxy θ).tsum_eq

/-- **Graf's zero-order addition theorem for `Complex.hankelH1Int`** (`0 ≤ x < y`):
`∑_{n ∈ ℤ} J_n(x) H_n^{(1)}(y) e^{i n θ} = H_0^{(1)}(√(x^2 + y^2 - 2 x y cos θ))`. -/
theorem hasSum_graf_hankelH1Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH1Int n y * exp (I * (n : ℂ) * (θ : ℂ)))
      (hankelH1Int 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ))) := by
  have hc := Complex.conjCLE.toContinuousLinearMap.hasSum (hasSum_graf_hankelH2Int hx hxy (-θ))
  rw [Real.cos_neg] at hc
  change HasSum (fun n : ℤ ↦ star _) (star _) at hc
  rw [star_hankelH2Int] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [star_mul, star_mul, star_hankelH2Int, show star (Real.besselJ n x : ℂ) =
    (Real.besselJ n x : ℂ) from Complex.conj_ofReal _]
  have hexp : star (exp (I * (n : ℂ) * ((-θ : ℝ) : ℂ))) = exp (I * (n : ℂ) * (θ : ℂ)) := by
    change starRingEnd ℂ _ = _
    rw [← exp_conj, map_mul, map_mul, conj_I, ofReal_neg, map_neg, conj_ofReal, map_intCast]
    congr 1; ring
  rw [hexp]; ring

/-- Infinite-series (`tsum`) form of Graf's zero-order addition theorem for
`Complex.hankelH1Int`. -/
theorem tsum_graf_hankelH1Int {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    (∑' n : ℤ, (Real.besselJ n x : ℂ) * hankelH1Int n y * exp (I * (n : ℂ) * (θ : ℂ))) =
      hankelH1Int 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ)) :=
  (hasSum_graf_hankelH1Int hx hxy θ).tsum_eq

private lemma summable_abs_besselJ_int_real (x : ℝ) :
    Summable fun n : ℤ ↦ |Real.besselJ n x| := by
  have hnat : Summable fun m : ℕ ↦ |Real.besselJ (m : ℤ) x| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial (|x| / 2))
    have hb := Real.abs_besselJ_int_le_pow_div_factorial (m : ℤ)
      (div_nonneg (abs_nonneg x) zero_le_two)
    rw [Int.natAbs_natCast, show 2 * (|x| / 2) = |x| by ring] at hb
    have hbx : |(Real.besselJ ((m : ℤ) : ℝ) |x|)| = |Real.besselJ ((m : ℤ) : ℝ) x| := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, Real.besselJ_int_neg, abs_mul, abs_zpow, abs_neg, abs_one,
          one_zpow, one_mul]
    rwa [hbx] at hb
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Real.besselJ_neg_int, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- **Graf's zero-order addition theorem for `Real.besselJ` (complex exponential form)** across
all `x, y, θ ∈ ℝ`:
`∑_{n ∈ ℤ} J_n(x) J_n(y) e^{i n θ} = J_0(√(x^2 + y^2 - 2 x y cos θ))`. -/
theorem hasSum_graf_besselJ (x y θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * (Real.besselJ n y : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)))
      (Real.besselJ 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ))) := by
  have hdom : HasSum
      (fun n : ℤ ↦ ∫ ψ in (-Real.pi)..Real.pi,
        (Real.besselJ n x : ℂ) * exp (I * ((n : ℂ) * (ψ : ℂ) - (y : ℂ) * Real.sin (ψ - θ))))
      (∫ ψ in (-Real.pi)..Real.pi,
        exp (I * ((x : ℂ) * Real.sin ψ - (y : ℂ) * Real.sin (ψ - θ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ |Real.besselJ n x|) (fun n ↦ by fun_prop)
      (fun n ↦ ae_of_all _ fun ψ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ summable_abs_besselJ_int_real x)
      intervalIntegrable_const (ae_of_all _ fun ψ _ ↦ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show I * ((n : ℂ) * (ψ : ℂ) - (y : ℂ) * Real.sin (ψ - θ)) =
          (((n : ℝ) * ψ - y * Real.sin (ψ - θ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, mul_one]
    · have hja := (hasSum_jacobiAnger (x : ℂ) ψ).mul_right (exp (-I * (y : ℂ) * Real.sin (ψ - θ)))
      refine (hja.congr_fun fun n ↦ ?_).trans_eq ?_
      · rw [← Real.ofReal_besselJ_intCast, mul_assoc, ← exp_add]; congr 2; ring
      · rw [← exp_add]; congr 1; ring_nf
  have hmul := hdom.mul_left (2 * (Real.pi : ℂ))⁻¹
  have hterm (n : ℤ) :
      (2 * (Real.pi : ℂ))⁻¹ * (∫ ψ in (-Real.pi)..Real.pi,
        (Real.besselJ n x : ℂ) * exp (I * ((n : ℂ) * (ψ : ℂ) - (y : ℂ) * Real.sin (ψ - θ)))) =
        (Real.besselJ n x : ℂ) * (Real.besselJ n y : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)) := by
    let g : ℝ → ℂ := fun u ↦ exp (I * ((n : ℂ) * ((u + θ : ℝ) : ℂ) - (y : ℂ) * Real.sin u))
    have hper : Function.Periodic g (2 * Real.pi) := fun u ↦ by
      dsimp [g]; rw [Real.sin_add_two_pi,
        show I * ((n : ℂ) * ((u + 2 * Real.pi + θ : ℝ) : ℂ) - (y : ℂ) * Real.sin u) =
          (n : ℂ) * (2 * Real.pi * I) +
            I * ((n : ℂ) * ((u + θ : ℝ) : ℂ) - (y : ℂ) * Real.sin u) by push_cast; ring,
        exp_add, exp_int_mul_two_pi_mul_I, one_mul]
    have hshift : (∫ ψ in (-Real.pi)..Real.pi,
        exp (I * ((n : ℂ) * (ψ : ℂ) - (y : ℂ) * Real.sin (ψ - θ)))) =
        ∫ u in (-Real.pi)..Real.pi, g u := by
      have hcomp : (∫ ψ in (-Real.pi)..Real.pi, g (ψ - θ)) =
          ∫ u in (-Real.pi - θ)..(Real.pi - θ), g u :=
        intervalIntegral.integral_comp_sub_right g θ
      have hp := hper.intervalIntegral_add_eq (-Real.pi - θ) (-Real.pi)
      rw [show -Real.pi - θ + 2 * Real.pi = Real.pi - θ by ring,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
      refine (intervalIntegral.integral_congr fun ψ _ ↦ ?_).trans (hcomp.trans hp)
      dsimp [g]; congr 2; push_cast; ring
    have hg_pull : (∫ u in (-Real.pi)..Real.pi, g u) =
        exp (I * (n : ℂ) * (θ : ℂ)) *
          ∫ u in (-Real.pi)..Real.pi,
            exp (I * (((-y : ℝ) : ℂ) * Real.sin u - ((-n : ℤ) : ℂ) * (u : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [g]; rw [← exp_add]; congr 1; push_cast; ring
    have hbJ : (2 * (Real.pi : ℂ))⁻¹ *
        (∫ u in (-Real.pi)..Real.pi,
          exp (I * (((-y : ℝ) : ℂ) * Real.sin u - ((-n : ℤ) : ℂ) * (u : ℂ)))) =
        (Real.besselJ n y : ℂ) := by
      rw [← besselJ_int_eq_integral (-n) ((-y : ℝ) : ℂ), ← Real.ofReal_besselJ_intCast,
        Real.besselJ_neg_int, Real.besselJ_int_neg, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
      have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
      linear_combination (Real.besselJ n y : ℂ) * hsq
    rw [intervalIntegral.integral_const_mul, hshift, hg_pull]
    linear_combination (Real.besselJ n x : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)) * hbJ
  have hrhs : (2 * (Real.pi : ℂ))⁻¹ * (∫ ψ in (-Real.pi)..Real.pi,
        exp (I * ((x : ℂ) * Real.sin ψ - (y : ℂ) * Real.sin (ψ - θ)))) =
      (Real.besselJ 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ)) : ℂ) := by
    set A : ℝ := x - y * Real.cos θ
    set B : ℝ := y * Real.sin θ
    set z : ℂ := (A : ℂ) + I * (B : ℂ)
    set R : ℝ := Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ)
    have hR : ‖z‖ = R := by
      have hsq : A ^ 2 + B ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ := by
        dsimp [A, B]; linear_combination y ^ 2 * Real.cos_sq_add_sin_sq θ
      rw [Complex.norm_def, Complex.normSq_apply, show z.re = A by simp [z],
        show z.im = B by simp [z], ← sq, ← sq, hsq]
    set α : ℝ := z.arg
    have hA : R * Real.cos α = A := by rw [← hR, Complex.norm_mul_cos_arg]; simp [z]
    have hB : R * Real.sin α = B := by rw [← hR, Complex.norm_mul_sin_arg]; simp [z]
    have htrig (ψ : ℝ) : x * Real.sin ψ - y * Real.sin (ψ - θ) = R * Real.sin (ψ + α) := by
      rw [Real.sin_sub, Real.sin_add]
      linear_combination -Real.sin ψ * hA - Real.cos ψ * hB
    let h : ℝ → ℂ := fun u ↦ exp (I * ((R : ℂ) * Real.sin u))
    have hper_h : Function.Periodic h (2 * Real.pi) := fun u ↦ by
      dsimp [h]; rw [Real.sin_add_two_pi]
    have hshift_h : (∫ ψ in (-Real.pi)..Real.pi,
        exp (I * ((x : ℂ) * Real.sin ψ - (y : ℂ) * Real.sin (ψ - θ)))) =
        ∫ u in (-Real.pi)..Real.pi, h u := by
      have hcomp : (∫ ψ in (-Real.pi)..Real.pi, h (ψ + α)) =
          ∫ u in (-Real.pi + α)..(Real.pi + α), h u :=
        intervalIntegral.integral_comp_add_right h α
      have hp := hper_h.intervalIntegral_add_eq (-Real.pi + α) (-Real.pi)
      rw [show -Real.pi + α + 2 * Real.pi = Real.pi + α by ring,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
      refine (intervalIntegral.integral_congr fun ψ _ ↦ ?_).trans (hcomp.trans hp)
      dsimp [h]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, htrig ψ,
        Complex.ofReal_mul]
    rw [hshift_h, show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, Real.ofReal_besselJ_intCast 0 R,
      besselJ_int_eq_integral 0 (R : ℂ)]
    simp [h]
  rw [hrhs] at hmul
  exact hmul.congr_fun fun n ↦ (hterm n).symm

/-- **Graf's zero-order addition theorem for `Complex.hankelH2`** (`0 ≤ x < y`):
complex-order cylinder bridge along `(0, ∞)`. -/
theorem hasSum_graf_hankelH2 {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH2 (n : ℂ) (y : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)))
      (hankelH2 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) : ℂ)) := by
  have hy : 0 < y := hx.trans_lt hxy
  have hR : 0 < Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) := sqrt_chord_pos hx hxy θ
  rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) by simp, hankelH2_intCast_ofReal_eq_hankelH2Int 0 hR]
  exact (hasSum_graf_hankelH2Int hx hxy θ).congr_fun fun n ↦ by
    rw [hankelH2_intCast_ofReal_eq_hankelH2Int n hy]

/-- **Graf's zero-order addition theorem for `Complex.hankelH1`** (`0 ≤ x < y`):
complex-order cylinder bridge along `(0, ∞)`. -/
theorem hasSum_graf_hankelH1 {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * hankelH1 (n : ℂ) (y : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)))
      (hankelH1 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) : ℂ)) := by
  have hy : 0 < y := hx.trans_lt hxy
  have hR : 0 < Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) := sqrt_chord_pos hx hxy θ
  rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) by simp, hankelH1_intCast_ofReal_eq_hankelH1Int 0 hR]
  exact (hasSum_graf_hankelH1Int hx hxy θ).congr_fun fun n ↦ by
    rw [hankelH1_intCast_ofReal_eq_hankelH1Int n hy]

/-- **Graf's zero-order addition theorem for `Complex.besselY`** (`0 ≤ x < y`):
complex-order cylinder bridge along `(0, ∞)`. -/
theorem hasSum_graf_besselY {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ (Real.besselJ n x : ℂ) * besselY (n : ℂ) (y : ℂ) * exp (I * (n : ℂ) * (θ : ℂ)))
      (besselY 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) : ℂ)) := by
  have hy : 0 < y := hx.trans_lt hxy
  have hR : 0 < Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) := sqrt_chord_pos hx hxy θ
  have hsub := ((hasSum_graf_hankelH1Int hx hxy θ).sub (hasSum_graf_hankelH2Int hx hxy θ)).mul_left
    ((2 * I)⁻¹)
  rw [show (0 : ℂ) = ((0 : ℤ) : ℂ) by simp, besselY_intCast_ofReal_eq_besselYInt 0 hR]
  have hrhs : (2 * I)⁻¹ *
      (hankelH1Int 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ)) -
        hankelH2Int 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ))) =
      (Real.besselYInt 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ)) : ℂ) := by
    rw [hankelH1Int_sub_hankelH2Int]; field_simp [I_ne_zero]
  rw [hrhs] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  rw [besselY_intCast_ofReal_eq_besselYInt n hy, ← sub_mul, ← mul_sub, hankelH1Int_sub_hankelH2Int]
  field_simp [I_ne_zero]

private lemma norm_polar_sub_eq_sqrt_chord {ρ ρ' : ℝ} (φ φ' : ℝ) :
    ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![ρ' * Real.cos φ', ρ' * Real.sin φ']‖ =
      Real.sqrt (ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * Real.cos (φ - φ')) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, Real.cos_sub]
  linear_combination
    ρ ^ 2 * Real.cos_sq_add_sin_sq φ + ρ' ^ 2 * Real.cos_sq_add_sin_sq φ'

/-- **Planar two-point Graf addition theorem for `Complex.hankelH2Int`**:
for wavenumber `k > 0`, `0 ≤ ρ < ρ'`, and polar angles `φ, φ' ∈ ℝ`,
`∑_{n ∈ ℤ} J_n(k ρ) H_n^{(2)}(k ρ') e^{i n (φ - φ')} = H_0^{(2)}(k ‖p(ρ, φ) - p(ρ', φ')‖)`. -/
theorem hasSum_planar_graf_hankelH2Int {k ρ ρ' : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hρρ' : ρ < ρ') (φ φ' : ℝ) :
    HasSum
      (fun n : ℤ ↦
        (Real.besselJ n (k * ρ) : ℂ) * hankelH2Int n (k * ρ') * exp (I * (n : ℂ) * (φ - φ')))
      (hankelH2Int 0
        (k * ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![ρ' * Real.cos φ', ρ' * Real.sin φ']‖)) := by
  have hg := hasSum_graf_hankelH2Int (mul_nonneg hk.le hρ) (mul_lt_mul_of_pos_left hρρ' hk) (φ - φ')
  have hrad : Real.sqrt ((k * ρ) ^ 2 + (k * ρ') ^ 2 - 2 * (k * ρ) * (k * ρ') * Real.cos (φ - φ')) =
      k * ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![ρ' * Real.cos φ', ρ' * Real.sin φ']‖ := by
    rw [norm_polar_sub_eq_sqrt_chord,
      show (k * ρ) ^ 2 + (k * ρ') ^ 2 - 2 * (k * ρ) * (k * ρ') * Real.cos (φ - φ') =
        k ^ 2 * (ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * Real.cos (φ - φ')) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [hrad] at hg
  exact hg.congr_fun fun n ↦ by rw [ofReal_sub]

/-- Infinite-series (`tsum`) form of `Complex.hasSum_planar_graf_hankelH2Int`. -/
theorem tsum_planar_graf_hankelH2Int {k ρ ρ' : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hρρ' : ρ < ρ') (φ φ' : ℝ) :
    (∑' n : ℤ,
        (Real.besselJ n (k * ρ) : ℂ) * hankelH2Int n (k * ρ') * exp (I * (n : ℂ) * (φ - φ'))) =
      hankelH2Int 0
        (k * ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![ρ' * Real.cos φ', ρ' * Real.sin φ']‖) :=
  (hasSum_planar_graf_hankelH2Int hk hρ hρρ' φ φ').tsum_eq

/-- **Planar two-point Graf addition theorem for `Complex.hankelH1Int`**:
for wavenumber `k > 0`, `0 ≤ ρ < ρ'`, and polar angles `φ, φ' ∈ ℝ`,
`∑_{n ∈ ℤ} J_n(k ρ) H_n^{(1)}(k ρ') e^{i n (φ - φ')} = H_0^{(1)}(k ‖p(ρ, φ) - p(ρ', φ')‖)`. -/
theorem hasSum_planar_graf_hankelH1Int {k ρ ρ' : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hρρ' : ρ < ρ') (φ φ' : ℝ) :
    HasSum
      (fun n : ℤ ↦
        (Real.besselJ n (k * ρ) : ℂ) * hankelH1Int n (k * ρ') * exp (I * (n : ℂ) * (φ - φ')))
      (hankelH1Int 0
        (k * ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![ρ' * Real.cos φ', ρ' * Real.sin φ']‖)) := by
  have hg := hasSum_graf_hankelH1Int (mul_nonneg hk.le hρ) (mul_lt_mul_of_pos_left hρρ' hk) (φ - φ')
  have hrad : Real.sqrt ((k * ρ) ^ 2 + (k * ρ') ^ 2 - 2 * (k * ρ) * (k * ρ') * Real.cos (φ - φ')) =
      k * ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![ρ' * Real.cos φ', ρ' * Real.sin φ']‖ := by
    rw [norm_polar_sub_eq_sqrt_chord,
      show (k * ρ) ^ 2 + (k * ρ') ^ 2 - 2 * (k * ρ) * (k * ρ') * Real.cos (φ - φ') =
        k ^ 2 * (ρ ^ 2 + ρ' ^ 2 - 2 * ρ * ρ' * Real.cos (φ - φ')) by ring,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [hrad] at hg
  exact hg.congr_fun fun n ↦ by rw [ofReal_sub]

/-- Infinite-series (`tsum`) form of `Complex.hasSum_planar_graf_hankelH1Int`. -/
theorem tsum_planar_graf_hankelH1Int {k ρ ρ' : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hρρ' : ρ < ρ') (φ φ' : ℝ) :
    (∑' n : ℤ,
        (Real.besselJ n (k * ρ) : ℂ) * hankelH1Int n (k * ρ') * exp (I * (n : ℂ) * (φ - φ'))) =
      hankelH1Int 0
        (k * ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) -
          WithLp.toLp 2 ![ρ' * Real.cos φ', ρ' * Real.sin φ']‖) :=
  (hasSum_planar_graf_hankelH1Int hk hρ hρρ' φ φ').tsum_eq

end Complex

namespace Real

/-- **Graf's zero-order addition theorem for `Real.besselJ`** across all `x, y, θ ∈ ℝ`:
`∑_{n ∈ ℤ} J_n(x) J_n(y) cos(n θ) = J_0(√(x^2 + y^2 - 2 x y cos θ))`. -/
theorem hasSum_graf_besselJ (x y θ : ℝ) :
    HasSum (fun n : ℤ ↦ besselJ n x * besselJ n y * cos (n * θ))
      (besselJ 0 (sqrt (x ^ 2 + y ^ 2 - 2 * x * y * cos θ))) := by
  have hre := Complex.reCLM.hasSum (Complex.hasSum_graf_besselJ x y θ)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hexp : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hexp, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- Infinite-series (`tsum`) form of Graf's zero-order addition theorem for `Real.besselJ`. -/
theorem tsum_graf_besselJ (x y θ : ℝ) :
    (∑' n : ℤ, besselJ n x * besselJ n y * cos (n * θ)) =
      besselJ 0 (sqrt (x ^ 2 + y ^ 2 - 2 * x * y * cos θ)) :=
  (hasSum_graf_besselJ x y θ).tsum_eq

/-- **Graf's zero-order addition theorem for `Real.besselYInt`** (`0 ≤ x < y`):
`∑_{n ∈ ℤ} J_n(x) Y_n(y) cos(n θ) = Y_0(√(x^2 + y^2 - 2 x y cos θ))`. -/
theorem hasSum_graf_besselYInt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ besselJ n x * besselYInt n y * cos (n * θ))
      (besselYInt 0 (sqrt (x ^ 2 + y ^ 2 - 2 * x * y * cos θ))) := by
  have him1 := Complex.imCLM.hasSum (Complex.hasSum_graf_hankelH1Int hx hxy θ)
  have himJ := Complex.imCLM.hasSum (Complex.hasSum_graf_besselJ x y θ)
  simp only [Complex.imCLM_apply, Complex.im_hankelH1Int, Complex.ofReal_im] at him1 himJ
  have hsub := him1.sub himJ
  rw [sub_zero] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hexp : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      (cos (n * θ) : ℂ) + (sin (n * θ) : ℂ) * Complex.I := by
    rw [show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I]
  rw [hexp, Complex.hankelH1Int_def]
  simp only [Complex.add_im, Complex.mul_im, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Infinite-series (`tsum`) form of Graf's zero-order addition theorem for `Real.besselYInt`. -/
theorem tsum_graf_besselYInt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (θ : ℝ) :
    (∑' n : ℤ, besselJ n x * besselYInt n y * cos (n * θ)) =
      besselYInt 0 (sqrt (x ^ 2 + y ^ 2 - 2 * x * y * cos θ)) :=
  (hasSum_graf_besselYInt hx hxy θ).tsum_eq

end Real

end
