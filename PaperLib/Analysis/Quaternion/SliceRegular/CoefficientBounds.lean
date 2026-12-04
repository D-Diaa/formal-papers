module

public import PaperLib.Analysis.Quaternion.SliceRegular.PowerSeries

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Quaternionic Schwarz, Wiener, and Carathéodory Bounds and Extremal Families

Generalized quaternionic Schwarz lemma, quaternionic Wiener / Rocchetta--Gentili--Sarfatti
coefficient bound, quaternionic Carathéodory coefficient bounds, and canonical slice-regular
extremal families (`Quaternion.sliceMoebius`, `Quaternion.sliceGeometric`,
`Quaternion.sliceKoebe`) on the open unit ball $B_{\mathbb{H}}(0, 1)$, proved under standard
Lean axioms.

## Main declarations

- `Quaternion.norm_le_pow_of_isLeftSliceRegularOn_ball`,
  `Quaternion.norm_le_pow_of_isLeftSliceRegularOn_ball_of_iteratedSliceDeriv`:
  generalized quaternionic Schwarz lemma for zeros of order $\ge n$ at $0$.
- `Quaternion.norm_sliceTaylorCoeff_le_one_sub_norm_sq`:
  quaternionic Wiener / Rocchetta--Gentili--Sarfatti bound $\|p_k\| \le 1 - \|f(0)\|^2$.
- `Quaternion.norm_sliceTaylorCoeff_le_two_mul_re_zero`,
  `Quaternion.norm_sliceTaylorCoeff_le_two_mul_one_sub_re_zero`:
  quaternionic Carathéodory coefficient bounds for $\mathrm{Re}(f) \ge 0$ and
  $\mathrm{Re}(f) \le 1$.
- `Quaternion.sliceMoebius`, `Quaternion.sliceGeometric`, `Quaternion.sliceKoebe`,
  `Quaternion.norm_sliceTaylorCoeff_sliceMoebius_one_eq`,
  `Quaternion.caratheodory_bound_sharpness_witness`: canonical extremal families and sharpness
  witnesses.
-/

public section

open Filter Topology Metric Set PaperLib.Quaternion
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

private lemma isSliceDomain_ball_zero {R : ℝ} (hR : 0 < R) : IsSliceDomain (ball (0 : ℍ) R) := by
  simpa using isSliceDomain_ball_coe_real (c := 0) hR

private lemma isAxiallySymmetric_ball_zero (R : ℝ) : IsAxiallySymmetric (ball (0 : ℍ) R) := by
  simpa using isAxiallySymmetric_ball_coe_real 0 R

private lemma complex_taylorCoeffAtZero_eq_of_hasSum {F : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k : ℕ ↦ c k * z ^ k) (F z)) (k : ℕ) :
    Complex.taylorCoeffAtZero F k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt F p 0 := hasFPowerSeriesAt_iff.mpr <| h.mono fun z hz ↦ by
    rw [zero_add]; exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

/-! ### 3. Generalized Schwarz lemma, quaternionic Wiener bound, and Carathéodory bound -/

section SchwarzWienerCaratheodory

private lemma complex_isLittleO_pow_of_taylorCoeffAtZero_eq_zero {h : ℂ → ℂ} {m : ℕ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hvan : ∀ j < m + 1, Complex.taylorCoeffAtZero h j = 0) :
    (fun w : ℂ ↦ h w - h 0) =o[𝓝 (0 : ℂ)] fun w : ℂ ↦ ‖w - 0‖ ^ m := by
  have hh0 : h 0 = 0 := by simpa using hvan 0 (Nat.zero_lt_succ m)
  have hsum_half : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero h k‖ * (1 / 2 : ℝ) ^ k) :=
    Complex.summable_norm_taylorCoeffAtZero_mul_pow hh (by norm_num)
  have hsum_shift : Summable (fun k : ℕ ↦
      ‖Complex.taylorCoeffAtZero h (k + (m + 1))‖ * (1 / 2 : ℝ) ^ k) := by
    refine (((summable_nat_add_iff (m + 1)).mpr hsum_half).mul_left
      (((1 / 2 : ℝ) ^ (m + 1))⁻¹)).congr fun k ↦ ?_
    have hne : (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    rw [show (1 / 2 : ℝ) ^ (k + (m + 1)) = (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k by
      rw [pow_add, mul_comm]]
    field_simp [hne]
  set C : ℝ := ∑' k : ℕ, ‖Complex.taylorCoeffAtZero h (k + (m + 1))‖ * (1 / 2 : ℝ) ^ k
  have hbig : (fun w : ℂ ↦ h w - h 0) =O[𝓝 (0 : ℂ)] fun w : ℂ ↦ ‖w‖ ^ (m + 1) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
    have hsum_w := Complex.hasSum_taylorCoeffAtZero_mul_pow hh (mem_ball_zero_iff.mpr (by linarith))
    rw [← hasSum_nat_add_iff' (m + 1)] at hsum_w
    have hzero_fin : ∑ j ∈ Finset.range (m + 1), Complex.taylorCoeffAtZero h j * w ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hvan j (Finset.mem_range.mp hj), zero_mul]
    have hshift : HasSum (fun k : ℕ ↦
        Complex.taylorCoeffAtZero h (k + (m + 1)) * w ^ (k + (m + 1))) (h w) := by
      simpa [hzero_fin] using hsum_w
    have hbound : ‖h w‖ ≤ C * ‖w‖ ^ (m + 1) :=
      hshift.norm_le_of_bounded (hsum_shift.hasSum.mul_right (‖w‖ ^ (m + 1))) fun k ↦ by
        rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le k) (norm_nonneg _))
          (pow_nonneg (norm_nonneg w) _)
    simpa [hh0, Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _)] using hbound
  refine hbig.trans_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [ball_mem_nhds (0 : ℂ) hc] with w hw
  rw [sub_zero, Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _), pow_succ']
  exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hw).le (pow_nonneg (norm_nonneg w) m)

/-- **Generalized quaternionic Schwarz lemma**: if $\omega$ is left slice regular on
$B_{\mathbb{H}}(0, 1)$ with $\|\omega(q)\| \le 1$ and vanishing Maclaurin coefficients of order
$< n$, then $\|\omega(q)\| \le \|q\|^n$ on $B_{\mathbb{H}}(0, 1)$. -/
theorem norm_le_pow_of_isLeftSliceRegularOn_ball {ω : ℍ → ℍ} {n : ℕ}
    (hω : IsLeftSliceRegularOn ω (ball (0 : ℍ) 1))
    (hbound : ∀ q ∈ ball (0 : ℍ) 1, ‖ω q‖ ≤ 1)
    (hvanish : ∀ j < n, sliceTaylorCoeff ω j = 0)
    {q : ℍ} (hq : q ∈ ball (0 : ℍ) 1) : ‖ω q‖ ≤ ‖q‖ ^ n := by
  cases n with
  | zero => simpa using hbound q hq
  | succ m =>
    by_cases hωq : ω q = 0
    · rw [hωq, norm_zero]; positivity
    obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
    obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
    set z : ℂ := ⟨q.re, ‖q.im‖⟩
    have hz : z ∈ ball (0 : ℂ) 1 := by
      rwa [← slicePreimage_ball_zero hI 1, mem_slicePreimage_iff, hIq]
    set F : ℂ → ℂ := sliceSplitFst ω hI hJ hIJ
    set G : ℂ → ℂ := sliceSplitSnd ω hI hJ hIJ
    obtain ⟨hF, hG⟩ := (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
      ω hI hJ hIJ (isOpen_slicePreimage I isOpen_ball)).mp (hω hI)
    rw [slicePreimage_ball_zero hI 1] at hF hG
    set r : ℝ := ‖ω q‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hωq
    have hr_sq : ‖F z‖ ^ 2 + ‖G z‖ ^ 2 = r ^ 2 := by
      simpa [F, G, r, hIq] using norm_sq_sliceSplitFst_add_sliceSplitSnd ω hI hJ hIJ z
    set h : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * (star (F z) * F w + star (G z) * G w)
    have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
      ((hF.const_mul _).add (hG.const_mul _)).const_mul _
    have hh_van : ∀ j < m + 1, Complex.taylorCoeffAtZero h j = 0 := fun j hj ↦ by
      have h0 := hvanish j hj
      rw [sliceTaylorCoeff_eq_sliceSplit isOpen_ball (mem_ball_self zero_lt_one) hω hI hJ hIJ j]
        at h0
      have hFG0 : Complex.taylorCoeffAtZero F j = 0 ∧ Complex.taylorCoeffAtZero G j = 0 :=
        (sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp (by simpa [F, G] using h0)
      have hsum_h : ∀ᶠ w in 𝓝 (0 : ℂ), HasSum (fun k : ℕ ↦
          ((r : ℂ)⁻¹ * (star (F z) * Complex.taylorCoeffAtZero F k +
            star (G z) * Complex.taylorCoeffAtZero G k)) * w ^ k) (h w) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
        exact (((Complex.hasSum_taylorCoeffAtZero_mul_pow hF hw).mul_left (star (F z))).add
          ((Complex.hasSum_taylorCoeffAtZero_mul_pow hG hw).mul_left (star (G z)))).mul_left
          (r : ℂ)⁻¹ |>.congr_fun fun k ↦ by ring
      rw [complex_taylorCoeffAtZero_eq_of_hasSum hsum_h j, hFG0.1, hFG0.2]; simp
    have hh0 : h 0 = 0 := by simpa using hh_van 0 (Nat.zero_lt_succ m)
    have hh_maps : MapsTo h (ball (0 : ℂ) 1) (closedBall (h 0) 1) := fun w hw ↦ by
      rw [hh0, mem_closedBall_zero_iff]
      have hFGw : ‖F w‖ ^ 2 + ‖G w‖ ^ 2 ≤ 1 := by
        rw [norm_sq_sliceSplitFst_add_sliceSplitSnd ω hI hJ hIJ w]
        have hb := hbound _ (by rwa [← mem_slicePreimage_iff, slicePreimage_ball_zero hI 1])
        nlinarith [norm_nonneg (ω (sliceEmbed I w))]
      have htri : ‖star (F z) * F w + star (G z) * G w‖ ≤ ‖F z‖ * ‖F w‖ + ‖G z‖ * ‖G w‖ := by
        simpa [norm_mul, norm_star] using norm_add_le (star (F z) * F w) (star (G z) * G w)
      have hcs : ‖star (F z) * F w + star (G z) * G w‖ ≤ r := by
        have h1 : (‖F z‖ * ‖F w‖ + ‖G z‖ * ‖G w‖) ^ 2 ≤
            (‖F z‖ ^ 2 + ‖G z‖ ^ 2) * (‖F w‖ ^ 2 + ‖G w‖ ^ 2) := by
          nlinarith [sq_nonneg (‖F z‖ * ‖G w‖ - ‖G z‖ * ‖F w‖)]
        nlinarith [htri, h1, hr_sq, hFGw, hr_pos, norm_nonneg (F z), norm_nonneg (F w),
          norm_nonneg (G z), norm_nonneg (G w)]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hr_pos.le)).trans
        (le_of_eq (inv_mul_cancel₀ hr_pos.ne'))
    have hsch := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hh_diff hh_maps
      (complex_isLittleO_pow_of_taylorCoeffAtZero_eq_zero hh_diff hh_van) hz
    have hhz : h z = (r : ℂ) := by
      dsimp only [h]
      rw [Complex.star_def, mul_comm (starRingEnd ℂ (F z)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, mul_comm (starRingEnd ℂ (G z)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, hr_sq, Complex.ofReal_pow, sq,
        ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
    have hnorm_z : ‖z‖ = ‖q‖ := by rw [← norm_sliceEmbed hI, hIq]
    simpa [hh0, hhz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hnorm_z, r] using hsch

/-- Generalized quaternionic Schwarz lemma using vanishing iterated slice derivatives at $0$. -/
theorem norm_le_pow_of_isLeftSliceRegularOn_ball_of_iteratedSliceDeriv {ω : ℍ → ℍ} {n : ℕ}
    (hω : IsLeftSliceRegularOn ω (ball (0 : ℍ) 1))
    (hbound : ∀ q ∈ ball (0 : ℍ) 1, ‖ω q‖ ≤ 1)
    (hvanish : ∀ j < n, iteratedSliceDeriv j ω 0 = 0)
    {q : ℍ} (hq : q ∈ ball (0 : ℍ) 1) : ‖ω q‖ ≤ ‖q‖ ^ n :=
  norm_le_pow_of_isLeftSliceRegularOn_ball hω hbound
    (fun j hj ↦ (sliceTaylorCoeff_eq_zero_iff ω j).mpr (hvanish j hj)) hq

private lemma mul_star_eq_coe_norm_sq (q : ℍ) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
  rw [← show normSq q = ‖q‖ ^ 2 by rw [normSq_eq_norm_mul_self, sq]]
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    re_coe, imI_coe, imJ_coe, imK_coe, normSq_def'] <;> ring

private lemma taylorCoeffAtZero_sliceSplitFst_of_sliceEmbed {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) 1)) {I J : ℍ}
    (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {k : ℕ} {w : ℂ} (hIw : sliceEmbed I w = sliceTaylorCoeff f k) :
    Complex.taylorCoeffAtZero (sliceSplitFst f hI hJ hIJ) k = w := by
  have hsplit := sliceTaylorCoeff_eq_sliceSplit isOpen_ball (mem_ball_self zero_lt_one)
    hf hI hJ hIJ k
  rw [← hIw] at hsplit
  exact ((sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp <|
    hsplit.symm.trans (by rw [sliceEmbed_zero, zero_mul, add_zero])).1

/-- **Quaternionic Wiener / Rocchetta--Gentili--Sarfatti bound**: for left slice-regular $f$ on
$B_{\mathbb{H}}(0, 1)$ with $\|f(q)\| \le 1$, $\|p_k\| \le 1 - \|f(0)\|^2$ for all $k \ge 1$. -/
theorem norm_sliceTaylorCoeff_le_one_sub_norm_sq {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) 1))
    (hbound : ∀ q ∈ ball (0 : ℍ) 1, ‖f q‖ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) : ‖sliceTaylorCoeff f k‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  classical
  set u : ℍ := if f 0 = 0 then 1 else (‖f 0‖⁻¹ : ℝ) • star (f 0)
  have hu_norm : ‖u‖ = 1 := by
    by_cases h0 : f 0 = 0
    · rw [show u = 1 from ite_eq_left_iff.mpr fun h ↦ absurd h0 h, norm_one]
    · have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr h0
      rw [show u = (‖f 0‖⁻¹ : ℝ) • star (f 0) from ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_star,
        inv_mul_cancel₀ hpos.ne']
  have hf0u : f 0 * u = (‖f 0‖ : ℍ) := by
    by_cases h0 : f 0 = 0
    · rw [show u = 1 from ite_eq_left_iff.mpr fun h ↦ absurd h0 h, h0, zero_mul, norm_zero,
        coe_zero]
    · have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr h0
      rw [show u = (‖f 0‖⁻¹ : ℝ) • star (f 0) from ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        mul_smul_comm, mul_star_eq_coe_norm_sq, ← coe_mul_eq_smul, ← coe_mul]
      congr 1; rw [sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  set h : ℍ → ℍ := fun q ↦ f q * u
  have hh : IsLeftSliceRegularOn h (ball (0 : ℍ) 1) := hf.mul_const u
  have hcoeff_h : sliceTaylorCoeff h k = sliceTaylorCoeff f k * u :=
    sliceTaylorCoeff_mul_const isOpen_ball (mem_ball_self zero_lt_one) hf u k
  obtain ⟨I, hI, hIck⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed (sliceTaylorCoeff h k)
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  set F : ℂ → ℂ := sliceSplitFst h hI hJ hIJ
  obtain ⟨hF_diff, _⟩ := (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
    h hI hJ hIJ (isOpen_slicePreimage I isOpen_ball)).mp (hh hI)
  rw [slicePreimage_ball_zero hI 1] at hF_diff
  have hF_bound : Complex.IsBoundedByOneOnDisc F :=
    Complex.isBoundedByOneOnDisc_iff.mpr ⟨hF_diff, fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      have hq : sliceEmbed I z ∈ ball (0 : ℍ) 1 := by
        rwa [← mem_slicePreimage_iff, slicePreimage_ball_zero hI 1]
      have hsq : ‖F z‖ ^ 2 ≤ ‖h (sliceEmbed I z)‖ ^ 2 := by
        rw [← norm_sq_sliceSplitFst_add_sliceSplitSnd h hI hJ hIJ z]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hhq : ‖h (sliceEmbed I z)‖ ≤ 1 := by simpa [h, norm_mul, hu_norm] using hbound _ hq
      nlinarith [norm_nonneg (F z), norm_nonneg (h (sliceEmbed I z))]⟩
  have hF0 : F 0 = (‖f 0‖ : ℂ) := ((sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp <| by
    rw [sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd, sliceEmbed_zero, sliceEmbed_coe_real,
      zero_mul, add_zero]; exact hf0u).1
  have hres := hF_bound.norm_taylorCoeffAtZero_le hk
  rw [taylorCoeffAtZero_sliceSplitFst_of_sliceEmbed hh hI hJ hIJ hIck, hF0, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg (f 0)), ← norm_sliceEmbed hI, hIck, hcoeff_h, norm_mul,
    hu_norm, mul_one] at hres
  exact hres

/-- **Quaternionic Carathéodory bound**: for left slice-regular $f$ on $B_{\mathbb{H}}(0, 1)$
with $\mathrm{Re}(f(q)) \ge 0$, $\|p_k\| \le 2\,\mathrm{Re}(f(0))$ for all $k \ge 1$. -/
theorem norm_sliceTaylorCoeff_le_two_mul_re_zero {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) 1))
    (hre : ∀ q ∈ ball (0 : ℍ) 1, 0 ≤ (f q).re)
    {k : ℕ} (hk : 1 ≤ k) : ‖sliceTaylorCoeff f k‖ ≤ 2 * (f 0).re := by
  obtain ⟨I, hI, hIck⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed (sliceTaylorCoeff f k)
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  set F : ℂ → ℂ := sliceSplitFst f hI hJ hIJ
  obtain ⟨hF_diff, _⟩ := (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
    f hI hJ hIJ (isOpen_slicePreimage I isOpen_ball)).mp (hf hI)
  rw [slicePreimage_ball_zero hI 1] at hF_diff
  have hF_car : Complex.IsCaratheodoryOnDisc F :=
    Complex.isCaratheodoryOnDisc_iff.mpr ⟨hF_diff, fun z hz ↦ by
      rw [re_sliceSplitFst]
      exact hre _ (by rwa [← mem_slicePreimage_iff, slicePreimage_ball_zero hI 1])⟩
  have hres := hF_car.norm_iteratedDeriv_zero_div_factorial_le hk
  rw [div_eq_inv_mul, ← Complex.taylorCoeffAtZero_def,
    taylorCoeffAtZero_sliceSplitFst_of_sliceEmbed hf hI hJ hIJ hIck,
    show (F 0).re = (f 0).re by simp [F], ← norm_sliceEmbed hI, hIck] at hres
  exact hres

/-- **Upper-bounded real part Carathéodory bound**: for left slice-regular $f$ on
$B_{\mathbb{H}}(0, 1)$ with $\mathrm{Re}(f(q)) \le 1$, $\|p_k\| \le 2(1 - \mathrm{Re}(f(0)))$
for all $k \ge 1$. -/
theorem norm_sliceTaylorCoeff_le_two_mul_one_sub_re_zero {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) 1))
    (hre : ∀ q ∈ ball (0 : ℍ) 1, (f q).re ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) : ‖sliceTaylorCoeff f k‖ ≤ 2 * (1 - (f 0).re) := by
  have hres := norm_sliceTaylorCoeff_le_two_mul_re_zero ((isLeftSliceRegularOn_const 1 _).sub hf)
    (fun q hq ↦ by simpa [sub_nonneg] using hre q hq) hk
  have hcoeff : sliceTaylorCoeff (fun q : ℍ ↦ 1 - f q) k = -sliceTaylorCoeff f k := by
    rw [sliceTaylorCoeff_sub isOpen_ball (mem_ball_self zero_lt_one)
      (isLeftSliceRegularOn_const 1 _) hf k, sliceTaylorCoeff_const,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.one_le_iff_ne_zero.mp hk), zero_sub]
  simpa [hcoeff, norm_neg] using hres

end SchwarzWienerCaratheodory

/-! ### 4. Concrete extremal slice-regular families on the open unit ball -/

section ExtremalFamilies

/-- Real-centered quaternionic Möbius map $M_{a, u}(q) := (1 - a q)^{-1} (a - q) u$. -/
noncomputable def sliceMoebius (a : ℝ) (u : ℍ) (q : ℍ) : ℍ :=
  (1 - a • q)⁻¹ * ((a : ℍ) - q) * u

/-- Definitional unfolding of `Quaternion.sliceMoebius`. -/
theorem sliceMoebius_def (a : ℝ) (u : ℍ) (q : ℍ) :
    sliceMoebius a u q = (1 - a • q)⁻¹ * ((a : ℍ) - q) * u := by rfl

/-- Evaluating `Quaternion.sliceMoebius a u` at $0$ gives $a u$. -/
@[simp, grind =] theorem sliceMoebius_apply_zero (a : ℝ) (u : ℍ) :
    sliceMoebius a u 0 = (a : ℍ) * u := by simp [sliceMoebius_def]

/-- Along any slice $I \in \mathbb{S}$, `Quaternion.sliceMoebius a u` lifts `Complex.bohrExtremal a`
right-multiplied by $u$. -/
theorem sliceMoebius_sliceEmbed {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (a : ℝ) (u : ℍ) (z : ℂ) :
    sliceMoebius a u (sliceEmbed I z) = sliceEmbed I (Complex.bohrExtremal a z) * u := by
  rw [sliceMoebius_def, Complex.bohrExtremal_apply, div_eq_inv_mul, sliceEmbed_mul hI,
    sliceEmbed_inv hI, sliceEmbed_sub, sliceEmbed_one, sliceEmbed_mul hI, sliceEmbed_coe_real,
    sliceEmbed_sub, sliceEmbed_coe_real, coe_mul_eq_smul]

private lemma norm_one_sub_smul_pos {a : ℝ} (ha : |a| < 1) {q : ℍ} (hq : ‖q‖ ≤ 1) :
    0 < ‖1 - a • q‖ := by
  have h1 : ‖a • q‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_of_le_one_right (abs_nonneg a) hq).trans_lt ha
  linarith [norm_sub_norm_le (1 : ℍ) (a • q), norm_one (α := ℍ)]

/-- Representation of `Quaternion.sliceMoebius a u` as $(1 - a q)^{-\ast} \ast ((a - q) u)$. -/
theorem sliceMoebius_eq_sliceMul_sliceInv {a : ℝ} (ha : |a| < 1) (u : ℍ)
    {q : ℍ} (hq : q ∈ ball (0 : ℍ) 1) :
    sliceMoebius a u q =
      sliceMul (sliceInv (fun p : ℍ ↦ 1 - a • p)) (fun p : ℍ ↦ ((a : ℍ) - p) * u) q := by
  have hden_reg : IsLeftSliceRegularOn (fun p : ℍ ↦ 1 - a • p) (ball (0 : ℍ) 1) :=
    (isLeftSliceRegularOn_const 1 _).sub ((isLeftSliceRegularOn_id _).real_smul a)
  have hdom := isSliceDomain_ball_zero zero_lt_one
  have hsym := isAxiallySymmetric_ball_zero 1
  have hrc : EqOn (regularConj (fun p : ℍ ↦ 1 - a • p)) (fun p : ℍ ↦ 1 - a • p)
      (ball (0 : ℍ) 1) :=
    eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
      (IsLeftSliceRegularOn.regularConj hdom hsym hden_reg) hden_reg
      fun t _ ↦ by
        rw [regularConj_coe_real, ← coe_mul_eq_smul, ← coe_mul, ← coe_one, ← coe_sub, star_coe]
  have hne : ∀ p ∈ ball (0 : ℍ) 1, 1 - a • p ≠ 0 := fun p hp ↦
    norm_pos_iff.mp (norm_one_sub_smul_pos ha (mem_ball_zero_iff.mp hp).le)
  have hfs : sliceSymmetrize (fun p : ℍ ↦ 1 - a • p) q ≠ 0 :=
    sliceSymmetrize_ne_zero hdom hsym hden_reg hq fun p hp ↦ hne p (hsym hq hp)
  have hcomm : (1 - a • q) * q = q * (1 - a • q) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hT : sliceQuotientMap (fun p : ℍ ↦ 1 - a • p) q = q := by
    rw [sliceQuotientMap_def, hrc hq, mul_assoc, ← hcomm, ← mul_assoc,
      inv_mul_cancel₀ (hne q hq), one_mul]
  rw [sliceInv_sliceMul_eq_inv_mul_comp_sliceQuotientMap hdom hsym hden_reg _ hq hfs, hT,
    sliceMoebius_def, mul_assoc]

/-- For $|a| < 1$, `Quaternion.sliceMoebius a u` is left slice regular on $B_{\mathbb{H}}(0, 1)$.
-/
theorem isLeftSliceRegularOn_sliceMoebius {a : ℝ} (ha : |a| < 1) (u : ℍ) :
    IsLeftSliceRegularOn (sliceMoebius a u) (ball (0 : ℍ) 1) := by
  have h1 : IsLeftSliceRegularOn (fun q : ℍ ↦ (1 - a • q)⁻¹ * ((a : ℍ) - q)) (ball (0 : ℍ) 1) := by
    intro I hI z hz
    rw [slicePreimage_ball_zero hI 1] at hz
    have hdat := ((Complex.isUnitDiscSelfMap_bohrExtremal ha).differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact ⟨_, hasLeftSliceDerivAt_of_hasDerivAt_sliceEmbed hI
      (Filter.Eventually.of_forall fun w ↦ by
        simpa [sliceMoebius_def] using sliceMoebius_sliceEmbed hI a 1 w) hdat⟩
  rw [show sliceMoebius a u = fun q : ℍ ↦ (1 - a • q)⁻¹ * ((a : ℍ) - q) * u from
    funext (sliceMoebius_def a u)]
  exact h1.mul_const u

/-- For $|a| < 1$, `Quaternion.sliceMoebius a u` is continuous on $\overline{B}_{\mathbb{H}}(0, 1)$.
-/
theorem continuousOn_sliceMoebius_closedBall {a : ℝ} (ha : |a| < 1) (u : ℍ) :
    ContinuousOn (sliceMoebius a u) (closedBall (0 : ℍ) 1) := by
  rw [show sliceMoebius a u = fun q : ℍ ↦ (1 - a • q)⁻¹ * ((a : ℍ) - q) * u from
    funext (sliceMoebius_def a u)]
  exact (((continuous_const.sub (continuous_id.const_smul a)).continuousOn.inv₀ fun q hq ↦
    norm_pos_iff.mp (norm_one_sub_smul_pos ha (mem_closedBall_zero_iff.mp hq))).mul
    (continuous_const.sub continuous_id).continuousOn).mul continuousOn_const

private lemma norm_sq_one_sub_smul_sub_norm_sq_sub (a : ℝ) (q : ℍ) :
    ‖1 - a • q‖ ^ 2 - ‖(a : ℍ) - q‖ ^ 2 = (1 - a ^ 2) * (1 - ‖q‖ ^ 2) := by
  rw [show ‖1 - a • q‖ ^ 2 = normSq (1 - a • q) by rw [normSq_eq_norm_mul_self, sq],
    show ‖(a : ℍ) - q‖ ^ 2 = normSq ((a : ℍ) - q) by rw [normSq_eq_norm_mul_self, sq],
    show ‖q‖ ^ 2 = normSq q by rw [normSq_eq_norm_mul_self, sq], normSq_def', normSq_def',
    normSq_def']
  simp only [re_sub, re_one, re_smul, re_coe, imI_sub, imI_one, imI_smul, imI_coe,
    imJ_sub, imJ_one, imJ_smul, imJ_coe, imK_sub, imK_one, imK_smul, imK_coe, smul_eq_mul]
  ring

/-- Strict unit-ball estimate $\|M_{a, u}(q)\| < \|u\|$ for $|a| < 1$, $u \ne 0$, $\|q\| < 1$. -/
theorem norm_sliceMoebius_lt {a : ℝ} (ha : |a| < 1) {u : ℍ} (hu : u ≠ 0)
    {q : ℍ} (hq : q ∈ ball (0 : ℍ) 1) : ‖sliceMoebius a u q‖ < ‖u‖ := by
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hdiff : 0 < ‖1 - a • q‖ ^ 2 - ‖(a : ℍ) - q‖ ^ 2 := by
    rw [norm_sq_one_sub_smul_sub_norm_sq_sub]
    exact mul_pos (by linarith) (by nlinarith [mem_ball_zero_iff.mp hq, norm_nonneg q])
  have hlt : ‖(a : ℍ) - q‖ < ‖1 - a • q‖ := by
    nlinarith [norm_nonneg ((a : ℍ) - q), norm_nonneg (1 - a • q)]
  rw [sliceMoebius_def, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hu) <| by
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ ((norm_nonneg _).trans_lt hlt), mul_one]; exact hlt

/-- Closed-ball bound $\|M_{a, u}(q)\| \le \|u\|$ for $|a| < 1$ and $\|q\| \le 1$. -/
theorem norm_sliceMoebius_le_of_mem_closedBall {a : ℝ} (ha : |a| < 1) (u : ℍ)
    {q : ℍ} (hq : q ∈ closedBall (0 : ℍ) 1) : ‖sliceMoebius a u q‖ ≤ ‖u‖ := by
  have hq_le : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hq
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hdiff : 0 ≤ ‖1 - a • q‖ ^ 2 - ‖(a : ℍ) - q‖ ^ 2 := by
    rw [norm_sq_one_sub_smul_sub_norm_sq_sub]
    exact mul_nonneg (by linarith) (by nlinarith [norm_nonneg q])
  have hle : ‖(a : ℍ) - q‖ ≤ ‖1 - a • q‖ := by
    nlinarith [norm_nonneg ((a : ℍ) - q), norm_nonneg (1 - a • q)]
  rw [sliceMoebius_def, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg u) <| by
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_one_sub_smul_pos ha hq_le), mul_one]; exact hle

/-- Boundary identity $\|M_{a, u}(q)\| = \|u\|$ for $|a| < 1$ and $\|q\| = 1$. -/
theorem norm_sliceMoebius_eq_of_norm_eq_one {a : ℝ} (ha : |a| < 1) (u : ℍ)
    {q : ℍ} (hq : ‖q‖ = 1) : ‖sliceMoebius a u q‖ = ‖u‖ := by
  have hdiff : ‖1 - a • q‖ ^ 2 - ‖(a : ℍ) - q‖ ^ 2 = 0 := by
    rw [norm_sq_one_sub_smul_sub_norm_sq_sub, hq]; ring
  have heq : ‖(a : ℍ) - q‖ = ‖1 - a • q‖ := by
    nlinarith [norm_nonneg ((a : ℍ) - q), norm_nonneg (1 - a • q)]
  rw [sliceMoebius_def, norm_mul, norm_mul, norm_inv, heq,
    inv_mul_cancel₀ (norm_one_sub_smul_pos ha hq.le).ne', one_mul]

/-- The $0$-th Maclaurin coefficient of `Quaternion.sliceMoebius a u` is $a u$. -/
theorem sliceTaylorCoeff_sliceMoebius_zero (a : ℝ) (u : ℍ) :
    sliceTaylorCoeff (sliceMoebius a u) 0 = (a : ℍ) * u := by simp

/-- For $|a| < 1$, the $(k + 1)$-st Maclaurin coefficient of `Quaternion.sliceMoebius a u` is
$(-(1 - a^2) a^k) \cdot u$. -/
theorem sliceTaylorCoeff_sliceMoebius_succ {a : ℝ} (ha : |a| < 1) (u : ℍ) (k : ℕ) :
    sliceTaylorCoeff (sliceMoebius a u) (k + 1) = (-(1 - a ^ 2) * a ^ k) • u := by
  set φ : ℍ → ℍ := fun q ↦ (1 - a • q)⁻¹ * ((a : ℍ) - q)
  have h1 : IsLeftSliceRegularOn φ (ball (0 : ℍ) 1) := by
    rw [show φ = sliceMoebius a 1 from funext fun q ↦ by simp [φ, sliceMoebius_def]]
    exact isLeftSliceRegularOn_sliceMoebius ha 1
  have hI := imI_mem_imaginaryUnitSphere
  have hJ := imJ_mem_imaginaryUnitSphere
  have hIJ : ⟪(⟨0, 1, 0, 0⟩ : ℍ), ⟨0, 0, 1, 0⟩⟫ = 0 := by simp [inner_def]
  have hFG : ∀ z : ℂ, sliceSplitFst φ hI hJ hIJ z = Complex.bohrExtremal a z ∧
      sliceSplitSnd φ hI hJ hIJ z = 0 := fun z ↦ (sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp <| by
    rw [sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd, sliceEmbed_zero, zero_mul, add_zero]
    simpa [φ, sliceMoebius_def] using sliceMoebius_sliceEmbed hI a 1 z
  have hcoeff1 : sliceTaylorCoeff φ (k + 1) = ((-(1 - a ^ 2) * a ^ k : ℝ) : ℍ) := by
    rw [sliceTaylorCoeff_eq_sliceSplit isOpen_ball (mem_ball_self zero_lt_one) h1 hI hJ hIJ (k + 1),
      show sliceSplitFst φ hI hJ hIJ = Complex.bohrExtremal a from funext fun z ↦ (hFG z).1,
      show sliceSplitSnd φ hI hJ hIJ = fun _ ↦ (0 : ℂ) from funext fun z ↦ (hFG z).2,
      Complex.taylorCoeffAtZero_bohrExtremal_succ ha k, Complex.taylorCoeffAtZero_const 0 (k + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sliceEmbed_zero, zero_mul, add_zero]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, sliceEmbed_coe_real]
  rw [show sliceMoebius a u = fun p ↦ φ p * u from funext (sliceMoebius_def a u),
    sliceTaylorCoeff_mul_const isOpen_ball (mem_ball_self zero_lt_one) h1 u (k + 1),
    hcoeff1, coe_mul_eq_smul]

/-- **Sharpness witness for the quaternionic Wiener bound**: `Quaternion.sliceMoebius a u` attains
equality at $k = 1$ for $|a| < 1$ and $\|u\| = 1$. -/
theorem norm_sliceTaylorCoeff_sliceMoebius_one_eq {a : ℝ} (ha : |a| < 1) {u : ℍ} (hu : ‖u‖ = 1) :
    ‖sliceTaylorCoeff (sliceMoebius a u) 1‖ = 1 - ‖sliceMoebius a u 0‖ ^ 2 := by
  have ha2 : 0 ≤ 1 - a ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  rw [sliceTaylorCoeff_sliceMoebius_succ ha u 0, pow_zero, mul_one, norm_smul, hu, mul_one,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg ha2, sliceMoebius_apply_zero, norm_mul, hu, mul_one,
    norm_coe, Real.norm_eq_abs, sq_abs]

/-- The slice geometric function $g_u(q) := (1 - q u)^{-\ast}$. -/
noncomputable def sliceGeometric (u : ℍ) (q : ℍ) : ℍ := sliceInv (fun p : ℍ ↦ 1 - p * u) q

/-- Definitional unfolding of `Quaternion.sliceGeometric`. -/
theorem sliceGeometric_def (u : ℍ) (q : ℍ) :
    sliceGeometric u q = sliceInv (fun p : ℍ ↦ 1 - p * u) q := by rfl

/-- Evaluating `Quaternion.sliceGeometric u` at $0$ gives $1$. -/
@[simp, grind =] theorem sliceGeometric_zero (u : ℍ) : sliceGeometric u 0 = 1 := by
  simpa [sliceGeometric_def] using sliceInv_coe_real (fun p : ℍ ↦ 1 - p * u) 0

/-- For $\|u\| \le 1$, `Quaternion.sliceGeometric u` is left slice regular on
$B_{\mathbb{H}}(0, 1)$. -/
theorem isLeftSliceRegularOn_sliceGeometric {u : ℍ} (hu : ‖u‖ ≤ 1) :
    IsLeftSliceRegularOn (sliceGeometric u) (ball (0 : ℍ) 1) := by
  have hlin : IsLeftSliceRegularOn (fun p : ℍ ↦ 1 - p * u) (ball (0 : ℍ) 1) :=
    (isLeftSliceRegularOn_const 1 _).sub ((isLeftSliceRegularOn_id _).mul_const u)
  rw [show sliceGeometric u = sliceInv (fun p : ℍ ↦ 1 - p * u) from funext (sliceGeometric_def u)]
  refine IsLeftSliceRegularOn.sliceInv (isSliceDomain_ball_zero zero_lt_one)
    (isAxiallySymmetric_ball_zero 1) hlin
    fun q hq h0 ↦ ?_
  have h1 : ‖q * u‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul] at h1
  linarith [(mul_le_of_le_one_right (norm_nonneg q) hu).trans_lt (mem_ball_zero_iff.mp hq)]

private lemma tsum_geom_eq_inv_one_sub {x : ℍ} (hx : ‖x‖ < 1) :
    (∑' k : ℕ, x ^ k) = (1 - x)⁻¹ := by
  have hsum : Summable (fun k : ℕ ↦ x ^ k) :=
    Summable.of_norm (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx)
  have h1x : 1 - x ≠ 0 := fun h0 ↦ by
    have : ‖x‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have hmul : (1 - x) * (∑' k : ℕ, x ^ k) = 1 := by
    rw [sub_mul, one_mul, ← tsum_mul_left, hsum.tsum_eq_zero_add, pow_zero,
      tsum_congr fun k ↦ (pow_succ' x k).symm, add_sub_cancel_right]
  exact mul_left_cancel₀ h1x (by rw [hmul, mul_inv_cancel₀ h1x])

private lemma summable_norm_pow_mul_pow {u : ℍ} (hu : ‖u‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ‖u ^ k‖ * r ^ k) := by
  simpa [norm_pow, mul_pow] using
    summable_geometric_of_lt_one (by positivity) ((mul_le_of_le_one_left hr0 hu).trans_lt hr1)

/-- Power-series expansion $\sum_{k=0}^\infty q^k u^k = (1 - q u)^{-\ast}$ on
$B_{\mathbb{H}}(0, 1)$ for $\|u\| \le 1$. -/
theorem hasSum_sliceGeometric {u : ℍ} (hu : ‖u‖ ≤ 1) {q : ℍ} (hq : q ∈ ball (0 : ℍ) 1) :
    HasSum (fun k : ℕ ↦ q ^ k * u ^ k) (sliceGeometric u q) := by
  have hconv : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun k : ℕ ↦ ‖u ^ k‖ * r ^ k) :=
    fun _ hr0 hr1 ↦ summable_norm_pow_mul_pow hu hr0 hr1
  have heq : EqOn (sliceGeometric u) (fun p : ℍ ↦ ∑' k : ℕ, p ^ k * u ^ k) (ball (0 : ℍ) 1) := by
    refine eqOn_of_isLeftSliceRegularOn_of_eqOn_real (isSliceDomain_ball_zero zero_lt_one)
      (isAxiallySymmetric_ball_zero 1) (isLeftSliceRegularOn_sliceGeometric hu)
      (isLeftSliceRegularOn_tsum_pow_mul_const hconv) fun t ht ↦ ?_
    rw [sliceGeometric_def, sliceInv_coe_real]
    have ht1 : |t| < 1 := by simpa [mem_ball_zero_iff, norm_coe, Real.norm_eq_abs] using ht
    have hx : ‖(t : ℍ) * u‖ < 1 := by
      rw [norm_mul, norm_coe, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg t) hu).trans_lt ht1
    simp_rw [show ∀ k : ℕ, (t : ℍ) ^ k * u ^ k = ((t : ℍ) * u) ^ k from
      fun k ↦ ((show Commute (t : ℍ) u from coe_commutes t u).mul_pow k).symm]
    exact (tsum_geom_eq_inv_one_sub hx).symm
  rw [heq hq]
  exact (Summable.of_norm_bounded (hconv ‖q‖ (norm_nonneg q) (mem_ball_zero_iff.mp hq)) fun n ↦ by
    rw [norm_mul, norm_pow, mul_comm]).hasSum

/-- For $\|u\| \le 1$, the $k$-th Maclaurin coefficient of `Quaternion.sliceGeometric u` is $u^k$.
-/
theorem sliceTaylorCoeff_sliceGeometric {u : ℍ} (hu : ‖u‖ ≤ 1) (k : ℕ) :
    sliceTaylorCoeff (sliceGeometric u) k = u ^ k := by
  rw [sliceTaylorCoeff_congr zero_lt_one (fun q hq ↦ (hasSum_sliceGeometric hu hq).tsum_eq.symm) k]
  exact sliceTaylorCoeff_tsum_pow_mul_const zero_lt_one
    (fun _ hr0 hr1 ↦ summable_norm_pow_mul_pow hu hr0 hr1) k

/-- Maclaurin coefficients of $q \mapsto q (1 - q u)^{-\ast}$ for $\|u\| \le 1$. -/
theorem sliceTaylorCoeff_id_mul_sliceGeometric {u : ℍ} (hu : ‖u‖ ≤ 1) (k : ℕ) :
    sliceTaylorCoeff (fun q : ℍ ↦ q * sliceGeometric u q) k =
      if k = 0 then 0 else u ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [sliceTaylorCoeff_mul_id_succ isOpen_ball (mem_ball_self zero_lt_one)
      (isLeftSliceRegularOn_sliceGeometric hu) k, sliceTaylorCoeff_sliceGeometric hu k]

/-- The slice Koebe function $K_u(q) := q ((1 - q u)^{-\ast} \ast (1 - q u)^{-\ast})$. -/
noncomputable def sliceKoebe (u : ℍ) (q : ℍ) : ℍ :=
  q * sliceMul (sliceGeometric u) (sliceGeometric u) q

/-- Definitional unfolding of `Quaternion.sliceKoebe`. -/
theorem sliceKoebe_def (u : ℍ) (q : ℍ) :
    sliceKoebe u q = q * sliceMul (sliceGeometric u) (sliceGeometric u) q := by rfl

/-- Evaluating `Quaternion.sliceKoebe u` at $0$ gives $0$. -/
@[simp, grind =] theorem sliceKoebe_zero (u : ℍ) : sliceKoebe u 0 = 0 := by simp [sliceKoebe_def]

/-- For $\|u\| \le 1$, `Quaternion.sliceKoebe u` is left slice regular on $B_{\mathbb{H}}(0, 1)$.
-/
theorem isLeftSliceRegularOn_sliceKoebe {u : ℍ} (hu : ‖u‖ ≤ 1) :
    IsLeftSliceRegularOn (sliceKoebe u) (ball (0 : ℍ) 1) := by
  have hg := isLeftSliceRegularOn_sliceGeometric hu
  rw [show sliceKoebe u = fun q : ℍ ↦ q * sliceMul (sliceGeometric u) (sliceGeometric u) q from
    funext (sliceKoebe_def u)]
  exact IsLeftSliceRegularOn.id_mul
    (IsLeftSliceRegularOn.sliceMul (isSliceDomain_ball_zero zero_lt_one)
      (isAxiallySymmetric_ball_zero 1) hg hg)

/-- For $\|u\| \le 1$, the $k$-th Maclaurin coefficient of `Quaternion.sliceKoebe u` is
$k \cdot u^{k - 1}$ for $k \ge 1$ and $0$ for $k = 0$. -/
theorem sliceTaylorCoeff_sliceKoebe {u : ℍ} (hu : ‖u‖ ≤ 1) (k : ℕ) :
    sliceTaylorCoeff (sliceKoebe u) k = if k = 0 then 0 else (k : ℝ) • u ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hg := isLeftSliceRegularOn_sliceGeometric hu
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show sliceKoebe u = fun q : ℍ ↦ q * sliceMul (sliceGeometric u) (sliceGeometric u) q from
        funext (sliceKoebe_def u),
      sliceTaylorCoeff_mul_id_succ isOpen_ball (mem_ball_self zero_lt_one)
        (IsLeftSliceRegularOn.sliceMul (isSliceDomain_ball_zero zero_lt_one)
          (isAxiallySymmetric_ball_zero 1) hg hg) k,
      sliceTaylorCoeff_sliceMul zero_lt_one hg hg k]
    have hsum : ∑ n ∈ Finset.range (k + 1),
        sliceTaylorCoeff (sliceGeometric u) n * sliceTaylorCoeff (sliceGeometric u) (k - n) =
        ∑ _n ∈ Finset.range (k + 1), u ^ k :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [sliceTaylorCoeff_sliceGeometric hu n, sliceTaylorCoeff_sliceGeometric hu (k - n),
          ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [hsum, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]

/-- **Sharpness witness for the quaternionic Carathéodory bound**: the Cayley function
$p(q) = 1 + 2 q (1 - q)^{-\ast}$ attains
$\|\mathrm{sliceTaylorCoeff}\ p\ k\| = 2\,\mathrm{Re}(p(0))$
for every $k \ge 1$. -/
theorem caratheodory_bound_sharpness_witness :
    ∃ p : ℍ → ℍ, IsLeftSliceRegularOn p (ball (0 : ℍ) 1) ∧
      (∀ q ∈ ball (0 : ℍ) 1, 0 ≤ (p q).re) ∧
      ∀ k : ℕ, 1 ≤ k → ‖sliceTaylorCoeff p k‖ = 2 * (p 0).re := by
  set p : ℍ → ℍ := fun q ↦ 1 + (2 : ℝ) • (q * sliceGeometric 1 q)
  have hg1 : IsLeftSliceRegularOn (sliceGeometric 1) (ball (0 : ℍ) 1) :=
    isLeftSliceRegularOn_sliceGeometric (by simp)
  refine ⟨p, (isLeftSliceRegularOn_const 1 _).add ((IsLeftSliceRegularOn.id_mul hg1).real_smul 2),
    fun q hq ↦ ?_, fun k hk ↦ ?_⟩
  · have hq_norm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    have h1q_ne : 1 - q ≠ 0 := fun h0 ↦ by
      have : ‖q‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      linarith
    have hgeo1 : sliceGeometric 1 q = (1 - q)⁻¹ := by
      rw [← (show HasSum (fun k : ℕ ↦ q ^ k) (sliceGeometric 1 q) by
        simpa using hasSum_sliceGeometric (u := 1) (by simp) hq).tsum_eq,
        tsum_geom_eq_inv_one_sub hq_norm]
    have hpq : p q = (1 + q) * (1 - q)⁻¹ := mul_right_cancel₀ h1q_ne <| by
      dsimp only [p]
      rw [hgeo1, add_mul, one_mul, smul_mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel₀ h1q_ne,
        mul_one, mul_one, two_smul]
      abel
    have hre_pos : (p q).re = (1 - ‖q‖ ^ 2) / ‖1 - q‖ ^ 2 := by
      rw [hpq, inv_def, mul_smul_comm, re_smul, smul_eq_mul, inv_mul_eq_div,
        normSq_eq_norm_mul_self, ← sq]
      congr 1
      rw [show ‖q‖ ^ 2 = normSq q by rw [normSq_eq_norm_mul_self, sq], normSq_def']
      simp only [re_mul, re_add, re_one, re_star, re_sub, imI_add, imI_one, imI_star, imI_sub,
        imJ_add, imJ_one, imJ_star, imJ_sub, imK_add, imK_one, imK_star, imK_sub]
      ring
    rw [hre_pos]
    exact div_nonneg (by nlinarith [norm_nonneg q]) (sq_nonneg _)
  · have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
    have hcoeff : sliceTaylorCoeff p k = (2 : ℝ) • (1 : ℍ) := by
      rw [sliceTaylorCoeff_add isOpen_ball (mem_ball_self zero_lt_one)
        (isLeftSliceRegularOn_const 1 _) ((IsLeftSliceRegularOn.id_mul hg1).real_smul 2) k,
        sliceTaylorCoeff_const, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, zero_add,
        sliceTaylorCoeff_real_smul isOpen_ball (mem_ball_self zero_lt_one)
          (IsLeftSliceRegularOn.id_mul hg1) 2 k,
        sliceTaylorCoeff_id_mul_sliceGeometric (by simp) k,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk0, one_pow]
    rw [hcoeff, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by norm_num)]
    simp [p]

end ExtremalFamilies

end Quaternion
