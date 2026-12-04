module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.NonnegFourierIntegrability
import PaperLib.Analysis.Fourier.WeberBessel
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AskeyBesselPositivity
import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.WendlandPosDef
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Odd-Dimensional Fourier Transform and Strict Positive Definiteness of Wendland C² Kernels

This module establishes the radial Fourier--Bessel representation, global Fourier nonnegativity,
`L¹` Fourier integrability, and strict positive definiteness of the compactly supported `C²`
Wendland radial basis kernel `K(x, y) = (1 - ‖x - y‖)_+^(m+3) ((m + 3) ‖x - y‖ + 1)` on
odd-dimensional Euclidean spaces `ℝ^(2m + 1)` for every `m : ℕ`.

Following Wendland's dimension-walk integration by parts against the upward Bessel ladder
identity, the `(2m + 1)`-dimensional radial Fourier transform reduces to a finite Beta--Bessel
integral evaluated via Euler Beta integration and Legendre Gamma duplication as a positive scalar
multiple of `₁F₂(m + 2; (3m + 6)/2, (3m + 7)/2; -(π‖ξ‖)²)`, whose nonnegativity follows from
the Askey--Fields--Ismail positivity theorem.

## Main results

* `PaperLib.RadialBasis.intervalIntegrable_wendlandC2Poly_mul_besselJ`,
  `PaperLib.RadialBasis.intervalIntegrable_one_sub_pow_mul_besselJ`: interval integrability on
  `[0, 1]` of both Bessel integrands appearing in the dimension-walk identity.
* `PaperLib.RadialBasis.intervalIntegral_wendlandC2Poly_mul_besselJ`: dimension-walk integration
  by parts on `[0, 1]` relating the `C²` Wendland polynomial against `J_{m - 1/2}(r z)` to the
  truncated power `(1 - r)^(m + 2)` against `J_{m + 1/2}(r z)`.
* `PaperLib.RadialBasis.intervalIntegral_one_sub_pow_mul_besselJ_eq_hypergeometric1F2`: exact
  evaluation of the finite Beta--Bessel integral in terms of `₁F₂`.
* `PaperLib.RadialBasis.continuous_wendlandC2Profile_odd`,
  `PaperLib.RadialBasis.integrable_wendlandC2Profile_odd`,
  `PaperLib.RadialBasis.wendlandC2Profile_odd_nonneg`,
  `PaperLib.RadialBasis.wendlandC2Profile_odd_le_one`,
  `PaperLib.RadialBasis.integral_wendlandC2Profile_odd_pos`: continuity, `L¹` integrability,
  unit-interval bounds `0 ≤ F_m x ≤ 1`, and strict integral positivity of the `C²` Wendland
  profile on `ℝ^(2m + 1)`.
* `PaperLib.RadialBasis.fourier_wendlandC2Profile_odd_im_eq_zero`: realness of the Fourier
  transform of the `C²` Wendland profile on `ℝ^(2m + 1)`.
* `PaperLib.RadialBasis.fourier_wendlandC2Profile_odd_re_nonneg`: nonnegativity of the Fourier
  transform of the `C²` Wendland profile on `ℝ^(2m + 1)`.
* `PaperLib.RadialBasis.integrable_fourier_wendlandC2Profile_odd`: `L¹` integrability of the
  Fourier transform on `ℝ^(2m + 1)`.
* `PaperLib.RadialBasis.isStrictlyPosDefKernel_wendlandC2_odd`: unconditional strict positive
  definiteness of the `C²` Wendland kernel on `ℝ^(2m + 1)`.

## References

* H. Wendland, *Piecewise polynomial, positive definite and compactly supported radial functions
  of minimal degree*, Adv. Comput. Math. **4** (1995), 389--396.
* H. Wendland, *Scattered Data Approximation*, Cambridge Univ. Press, 2004, Ch. 6 & Theorem 9.13.
* R. Askey, *Radial characteristic functions*, Univ. of Wisconsin Tech. Rep. 1262 (1973).
* J. Fields and M. E. H. Ismail, *On the positivity of some `₁F₂`'s*, SIAM J. Math. Anal. **6**
  (1975), 551--559.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.RadialBasis

open _root_.MeasureTheory _root_.Real Wendland Filter Set
open scoped FourierTransform Interval Topology RealInnerProductSpace

/-! ### Private Helpers: Continuity, Bounds, Polynomial Derivative, and Boundary Limits -/

private noncomputable def wendlandC2Poly (m : ℕ) (r : ℝ) : ℝ :=
  (1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1)

private noncomputable def wendlandC2Profile (m : ℕ) (r : ℝ) : ℝ :=
  wendlandTruncPow (m + 3) r * (((m + 3 : ℕ) : ℝ) * r + 1)

private lemma hasDerivAt_wendlandC2Poly (m : ℕ) (r : ℝ) :
    HasDerivAt (wendlandC2Poly m)
      (-(((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) * r * (1 - r) ^ (m + 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m + 3))
      (((m + 3 : ℕ) : ℝ) * (1 - r) ^ (m + 2) * (-1)) r := by
    have hpow := ((hasDerivAt_id r).const_sub (1 : ℝ)).pow (m + 3)
    exact hpow.congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ ((m + 3 : ℕ) : ℝ) * t + 1) (((m + 3 : ℕ) : ℝ) * 1) r :=
    ((hasDerivAt_id r).const_mul ((m + 3 : ℕ) : ℝ)).add_const (1 : ℝ)
  exact (h1.mul h2).congr_deriv (by push_cast; ring)

private lemma wendlandC2Poly_eq_profile {m : ℕ} {r : ℝ} (hr : r ≤ 1) :
    wendlandC2Profile m r = wendlandC2Poly m r := by
  rw [wendlandC2Profile, wendlandC2Poly, wendlandTruncPow_def, max_eq_left (sub_nonneg.mpr hr)]

private lemma wendlandC2Profile_of_one_le {m : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    wendlandC2Profile m r = 0 := by
  rw [wendlandC2Profile, wendlandTruncPow_def, max_eq_right (sub_nonpos.mpr hr),
    zero_pow (Nat.succ_ne_zero _), zero_mul]

private lemma wendlandC2Profile_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ wendlandC2Profile m r := by
  rw [wendlandC2Profile, wendlandTruncPow_def]
  have h1 : 0 ≤ max (1 - r) 0 ^ (m + 3) := pow_nonneg (le_max_right _ _) _
  have h2 : 0 ≤ ((m + 3 : ℕ) : ℝ) * r + 1 := by positivity
  exact mul_nonneg h1 h2

private lemma wendlandC2Profile_le_one (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    wendlandC2Profile m r ≤ 1 := by
  by_cases hlt : r ≤ 1
  · rw [wendlandC2Poly_eq_profile hlt]
    have hanti : AntitoneOn (wendlandC2Poly m) (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun x _ ↦ (hasDerivAt_wendlandC2Poly m x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_wendlandC2Poly m x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_wendlandC2Poly m x).deriv]
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
      have hcoef : 0 ≤ ((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) := by positivity
      have hpow : 0 ≤ x * (1 - x) ^ (m + 2) := mul_nonneg hx0 (pow_nonneg hx1 _)
      nlinarith
    have hle := hanti (left_mem_Icc.mpr zero_le_one) ⟨hr, hlt⟩ hr
    simpa [wendlandC2Poly] using hle
  · rw [wendlandC2Profile_of_one_le (le_of_not_ge hlt)]
    exact zero_le_one

private lemma continuousOn_rpow_mul_besselJ_Ioi (α ν : ℝ) {z : ℝ} (hz : 0 < z) :
    ContinuousOn (fun r : ℝ ↦ r ^ α * _root_.Real.besselJ ν (r * z)) (Ioi 0) := by
  have heq : EqOn (fun r : ℝ ↦ r ^ α * _root_.Real.besselJ ν (r * z))
      (fun r : ℝ ↦ r ^ (α + ν) * z ^ ν * ((r * z) ^ (-ν) * _root_.Real.besselJ ν (r * z)))
      (Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hrz : (r * z) ^ (-ν) = r ^ (-ν) * z ^ (-ν) := mul_rpow hr0.le hz.le
    calc r ^ α * _root_.Real.besselJ ν (r * z)
        = (r ^ (α + ν) * r ^ (-ν)) * (z ^ ν * z ^ (-ν)) * _root_.Real.besselJ ν (r * z) := by
          rw [← rpow_add hr0, add_neg_cancel_right, ← rpow_add hz, add_neg_cancel, rpow_zero,
            mul_one]
      _ = r ^ (α + ν) * z ^ ν * ((r * z) ^ (-ν) * _root_.Real.besselJ ν (r * z)) := by
          rw [hrz]; ring
  refine ContinuousOn.congr ?_ heq
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (α + ν) * z ^ ν) (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (mem_Ioi.mp hr).ne').mul continuousOn_const
  have h2 : ContinuousOn (fun r : ℝ ↦ (r * z) ^ (-ν) * _root_.Real.besselJ ν (r * z)) (Ioi 0) :=
    (PaperLib.Real.continuousOn_rpow_neg_mul_besselJ ν).comp
      (continuousOn_id.mul continuousOn_const) fun _ hr ↦ mul_pos hr hz
  exact h1.mul h2

private lemma exists_abs_rpow_mul_besselJ_le (α ν : ℝ) (hν : (-1 / 2 : ℝ) ≤ ν) {z : ℝ}
    (hz : 0 < z) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → |r ^ α * _root_.Real.besselJ ν (r * z)| ≤ C * r ^ (α + ν) := by
  obtain ⟨C₀, hC₀, hJ⟩ := PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le (by linarith : -1 < ν)
  refine ⟨C₀ * z ^ ν, mul_pos hC₀ (rpow_pos_of_pos hz ν), fun r hr ↦ ?_⟩
  have hrz_pos : 0 < r * z := mul_pos hr hz
  have h1le : (1 + r * z) ^ (-ν - 1 / 2) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hJb : |(r * z) ^ (-ν) * _root_.Real.besselJ ν (r * z)| ≤ C₀ := by
    calc |(r * z) ^ (-ν) * _root_.Real.besselJ ν (r * z)|
        ≤ C₀ * (1 + r * z) ^ (-ν - 1 / 2) := hJ (r * z) hrz_pos
      _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left h1le hC₀.le
      _ = C₀ := mul_one C₀
  have hprod_eq : r ^ α * _root_.Real.besselJ ν (r * z) =
      r ^ (α + ν) * z ^ ν * ((r * z) ^ (-ν) * _root_.Real.besselJ ν (r * z)) := by
    rw [mul_rpow hr.le hz.le]
    calc r ^ α * _root_.Real.besselJ ν (r * z)
        = (r ^ (α + ν) * r ^ (-ν)) * (z ^ ν * z ^ (-ν)) * _root_.Real.besselJ ν (r * z) := by
          rw [← rpow_add hr, add_neg_cancel_right, ← rpow_add hz, add_neg_cancel, rpow_zero,
            mul_one]
      _ = r ^ (α + ν) * z ^ ν * (r ^ (-ν) * z ^ (-ν) * _root_.Real.besselJ ν (r * z)) := by
          ring
  rw [hprod_eq, abs_mul, abs_of_nonneg (mul_nonneg (rpow_nonneg hr.le _) (rpow_nonneg hz.le _))]
  calc r ^ (α + ν) * z ^ ν * |(r * z) ^ (-ν) * _root_.Real.besselJ ν (r * z)|
      ≤ r ^ (α + ν) * z ^ ν * C₀ :=
        mul_le_mul_of_nonneg_left hJb (mul_nonneg (rpow_nonneg hr.le _) (rpow_nonneg hz.le _))
    _ = C₀ * z ^ ν * r ^ (α + ν) := by ring

private lemma intervalIntegrable_of_continuousOn_Ioi_of_bdd {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ioi 0)) {M : ℝ} (hM : ∀ r ∈ Ioc (0 : ℝ) 1, |g r| ≤ M) :
    IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hdom : IntegrableOn (fun _ : ℝ ↦ M) (Ioc 0 1) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [_root_.Real.norm_eq_abs]
  exact hM r hr

private lemma tendsto_intervalIntegral_inv_add_two {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    Tendsto (fun N : ℕ ↦ ∫ r in (1 / ((N : ℝ) + 2))..1, g r) atTop
      (𝓝 (∫ r in (0 : ℝ)..1, g r)) := by
  have hg_ioc : IntegrableOn g (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg
  let ε : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 2)
  have hε_pos : ∀ N : ℕ, 0 < ε N := fun N ↦ by dsimp [ε]; positivity
  have hε_lt_one : ∀ N : ℕ, ε N < 1 := fun N ↦ by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ 1 / (((N + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact ht.congr fun N ↦ by dsimp [ε]; push_cast; ring_nf
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hlim : Tendsto (fun N : ℕ ↦ ∫ r in Ioc (0 : ℝ) 1, Set.indicator (Ioc (ε N) 1) g r)
      atTop (𝓝 (∫ r in Ioc (0 : ℝ) 1, g r)) := by
    refine tendsto_integral_of_dominated_convergence (fun r ↦ ‖g r‖) ?_ hg_ioc.norm ?_ ?_
    · exact fun N ↦ hg_ioc.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact fun N ↦ (ae_restrict_mem measurableSet_Ioc).mono fun r _ ↦
        norm_indicator_le_norm_self g r
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_pos : 0 < r := hr.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε_lim.eventually (gt_mem_nhds hr_pos)] with N hN
      rw [Set.indicator_of_mem (⟨hN, hr.2⟩ : r ∈ Ioc (ε N) 1)]
  refine hlim.congr fun N ↦ ?_
  have hsub : Ioc (ε N) 1 ⊆ Ioc 0 1 := fun _ hx ↦ ⟨(hε_pos N).trans hx.1, hx.2⟩
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
    intervalIntegral.integral_of_le (hε_lt_one N).le]

/-! ### Dimension-Walk Integration by Parts and Beta--Bessel Evaluation -/

private lemma abs_wendlandC2Poly_le (m : ℕ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    |wendlandC2Poly m r| ≤ ((m + 4 : ℕ) : ℝ) := by
  have hr0 : 0 ≤ r := hr.1.le
  have h1 : 0 ≤ (1 - r) ^ (m + 3) := pow_nonneg (sub_nonneg.mpr hr.2) _
  have h2 : (1 - r) ^ (m + 3) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hr.2) (by linarith [hr.1])
  have h3 : 0 ≤ ((m + 3 : ℕ) : ℝ) * r + 1 := by positivity
  have h4 : ((m + 3 : ℕ) : ℝ) * r + 1 ≤ ((m + 4 : ℕ) : ℝ) := by
    push_cast
    nlinarith [hr.2, Nat.cast_nonneg (α := ℝ) m]
  rw [wendlandC2Poly, abs_of_nonneg (mul_nonneg h1 h3)]
  calc (1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1)
      ≤ 1 * ((m + 4 : ℕ) : ℝ) := mul_le_mul h2 h4 h3 zero_le_one
    _ = ((m + 4 : ℕ) : ℝ) := one_mul _

/-- **Interval integrability on `[0, 1]`** of the radial `C²` Wendland polynomial against
`r ^ (m + 1/2) * J_{m - 1/2}(r * z)` for `z > 0`. -/
theorem intervalIntegrable_wendlandC2Poly_mul_besselJ (m : ℕ) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable
      (fun r : ℝ ↦ (1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) *
        r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z))
      volume 0 1 := by
  let f1 : ℝ → ℝ := fun r ↦ wendlandC2Poly m r *
    (r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z))
  have hm12 : (-1 / 2 : ℝ) ≤ (m : ℝ) - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨C1, _, hJ1⟩ := exists_abs_rpow_mul_besselJ_le ((m : ℝ) + 1 / 2) ((m : ℝ) - 1 / 2) hm12 hz
  have hf1_cont : ContinuousOn f1 (Ioi 0) :=
    (continuous_iff_continuousAt.mpr fun r ↦
      (hasDerivAt_wendlandC2Poly m r).continuousAt).continuousOn.mul
      (continuousOn_rpow_mul_besselJ_Ioi ((m : ℝ) + 1 / 2) ((m : ℝ) - 1 / 2) hz)
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_Ioi_of_bdd hf1_cont
      (M := ((m + 4 : ℕ) : ℝ) * C1) fun r hr ↦ ?_
    rw [abs_mul]
    have hr2m : r ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) - 1 / 2)) ≤ 1 :=
      rpow_le_one hr.1.le hr.2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc |wendlandC2Poly m r| *
          |r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z)|
        ≤ ((m + 4 : ℕ) : ℝ) * (C1 * r ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) - 1 / 2))) :=
          mul_le_mul (abs_wendlandC2Poly_le m hr) (hJ1 r hr.1) (abs_nonneg _) (by positivity)
      _ ≤ ((m + 4 : ℕ) : ℝ) * (C1 * 1) := by gcongr
      _ = ((m + 4 : ℕ) : ℝ) * C1 := by ring
  exact hf1_int.congr fun r _ ↦ by dsimp only [f1, wendlandC2Poly]; ring

/-- **Interval integrability on `[0, 1]`** of
`(1 - r) ^ (m + 2) * r ^ (m + 3/2) * J_{m + 1/2}(r * z)` for `z > 0`. -/
theorem intervalIntegrable_one_sub_pow_mul_besselJ (m : ℕ) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable
      (fun r : ℝ ↦ (1 - r) ^ (m + 2) * r ^ ((m : ℝ) + 3 / 2) *
        _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z))
      volume 0 1 := by
  let f2 : ℝ → ℝ := fun r ↦ (1 - r) ^ (m + 2) *
    (r ^ ((m : ℝ) + 3 / 2) * _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z))
  have hp12 : (-1 / 2 : ℝ) ≤ (m : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨C2, _, hJ2⟩ := exists_abs_rpow_mul_besselJ_le ((m : ℝ) + 3 / 2) ((m : ℝ) + 1 / 2) hp12 hz
  have hf2_cont : ContinuousOn f2 (Ioi 0) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ (1 - r) ^ (m + 2)).continuousOn).mul
      (continuousOn_rpow_mul_besselJ_Ioi ((m : ℝ) + 3 / 2) ((m : ℝ) + 1 / 2) hz)
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_Ioi_of_bdd hf2_cont (M := C2) fun r hr ↦ ?_
    rw [abs_mul]
    have h1r : |(1 - r) ^ (m + 2)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hr.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr hr.2) (by linarith [hr.1])
    have hr2m : r ^ (((m : ℝ) + 3 / 2) + ((m : ℝ) + 1 / 2)) ≤ 1 :=
      rpow_le_one hr.1.le hr.2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc |(1 - r) ^ (m + 2)| *
          |r ^ ((m : ℝ) + 3 / 2) * _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z)|
        ≤ 1 * (C2 * r ^ (((m : ℝ) + 3 / 2) + ((m : ℝ) + 1 / 2))) :=
          mul_le_mul h1r (hJ2 r hr.1) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (C2 * 1) := by gcongr
      _ = C2 := by ring
  exact hf2_int.congr fun r _ ↦ by dsimp only [f2]; ring

/-- **Radial dimension-walk integration by parts** for the `C²` Wendland polynomial against the
Bessel function `J_{m - 1/2}` on `[0, 1]`. -/
theorem intervalIntegral_wendlandC2Poly_mul_besselJ (m : ℕ) {z : ℝ} (hz : 0 < z) :
    ∫ r in (0 : ℝ)..1,
        (1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) *
          r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) =
      (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) *
        ∫ r in (0 : ℝ)..1,
          (1 - r) ^ (m + 2) * r ^ ((m : ℝ) + 3 / 2) *
            _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z) := by
  let f1 : ℝ → ℝ := fun r ↦ wendlandC2Poly m r *
    (r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z))
  let f2 : ℝ → ℝ := fun r ↦ (1 - r) ^ (m + 2) *
    (r ^ ((m : ℝ) + 3 / 2) * _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z))
  have hp12 : (-1 / 2 : ℝ) ≤ (m : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨C3, _, hJ3⟩ := exists_abs_rpow_mul_besselJ_le ((m : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) hp12 hz
  have hP_bdd : ∀ r ∈ Ioc (0 : ℝ) 1, |wendlandC2Poly m r| ≤ ((m + 4 : ℕ) : ℝ) :=
    fun r hr ↦ abs_wendlandC2Poly_le m hr
  have hf1_int : IntervalIntegrable f1 volume 0 1 :=
    (intervalIntegrable_wendlandC2Poly_mul_besselJ m hz).congr
      fun r _ ↦ by dsimp only [f1, wendlandC2Poly]; ring
  have hf2_int : IntervalIntegrable f2 volume 0 1 :=
    (intervalIntegrable_one_sub_pow_mul_besselJ m hz).congr
      fun r _ ↦ by dsimp only [f2]; ring
  let G : ℝ → ℝ := fun r ↦
    z⁻¹ * (r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z))
  have hG_deriv : ∀ {r : ℝ}, 0 < r →
      HasDerivAt G (r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z)) r := by
    intro r hr
    have hbes := _root_.Real.hasDerivAt_rpow_mul_besselJ ((m : ℝ) - 1 / 2) (mul_pos hr hz)
    have hsub : (m : ℝ) - 1 / 2 + 1 = (m : ℝ) + 1 / 2 := by ring
    rw [hsub] at hbes
    have hlin : HasDerivAt (fun y : ℝ ↦ y * z) z r := by
      simpa using (hasDerivAt_id r).mul_const z
    have hcomp := hbes.comp r hlin
    have hscaled := hcomp.const_mul (z ^ (-((m : ℝ) + 3 / 2)))
    have hev : (fun y : ℝ ↦ z ^ (-((m : ℝ) + 3 / 2)) *
        (((fun y' : ℝ ↦ y' ^ ((m : ℝ) + 1 / 2) *
          _root_.Real.besselJ ((m : ℝ) + 1 / 2) y') ∘ fun y' : ℝ ↦ y' * z) y)) =ᶠ[𝓝 r] G := by
      filter_upwards [eventually_gt_nhds hr] with y hy
      dsimp only [G, Function.comp_apply]
      rw [mul_rpow hy.le hz.le, show z ^ (-((m : ℝ) + 3 / 2)) *
          (y ^ ((m : ℝ) + 1 / 2) * z ^ ((m : ℝ) + 1 / 2) *
            _root_.Real.besselJ ((m : ℝ) + 1 / 2) (y * z)) =
          (z ^ (-((m : ℝ) + 3 / 2)) * z ^ ((m : ℝ) + 1 / 2)) *
            (y ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) + 1 / 2) (y * z)) by ring,
        ← rpow_add hz, show -((m : ℝ) + 3 / 2) + ((m : ℝ) + 1 / 2) = -1 by ring, rpow_neg_one]
    refine (hscaled.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [mul_rpow hr.le hz.le,
      show z ^ (-((m : ℝ) + 3 / 2)) *
          ((r ^ ((m : ℝ) + 1 / 2) * z ^ ((m : ℝ) + 1 / 2) *
            _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z)) * z) =
        (z ^ (-((m : ℝ) + 3 / 2)) * z ^ ((m : ℝ) + 1 / 2) * z) *
          (r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z)) by ring,
      ← rpow_add hz, show -((m : ℝ) + 3 / 2) + ((m : ℝ) + 1 / 2) = -1 by ring,
      rpow_neg_one, inv_mul_cancel₀ hz.ne', one_mul]
  let ε : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 2)
  have hε_pos : ∀ N : ℕ, 0 < ε N := fun N ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ N : ℕ, ε N < 1 := fun N ↦ by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hibp : ∀ N : ℕ,
      ∫ r in (ε N)..1, f1 r = - (wendlandC2Poly m (ε N) * G (ε N)) +
        (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) * ∫ r in (ε N)..1, f2 r := by
    intro N
    have hεN_pos : 0 < ε N := hε_pos N
    have hεN_le : ε N ≤ 1 := (hε_lt N).le
    have hu_deriv : ∀ r ∈ uIcc (ε N) 1, HasDerivAt (wendlandC2Poly m)
        (-(((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) * r * (1 - r) ^ (m + 2)) r := fun r _ ↦
      hasDerivAt_wendlandC2Poly m r
    have hv_deriv : ∀ r ∈ uIcc (ε N) 1, HasDerivAt G
        (r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z)) r := fun r hr ↦ by
      rw [uIcc_of_le hεN_le] at hr
      exact hG_deriv (hεN_pos.trans_le hr.1)
    have hu'_int : IntervalIntegrable
        (fun r : ℝ ↦ -(((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) * r * (1 - r) ^ (m + 2))
        volume (ε N) 1 :=
      (by fun_prop : Continuous fun r : ℝ ↦
        -(((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) * r * (1 - r) ^ (m + 2)).intervalIntegrable _ _
    have hv'_int : IntervalIntegrable
        (fun r : ℝ ↦ r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z))
        volume (ε N) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hεN_le]
      exact (continuousOn_rpow_mul_besselJ_Ioi ((m : ℝ) + 1 / 2) ((m : ℝ) - 1 / 2) hz).mono
        fun r hr ↦ hεN_pos.trans_le hr.1
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hu_deriv hv_deriv hu'_int hv'_int
    have hP1 : wendlandC2Poly m 1 = 0 := by simp [wendlandC2Poly]
    have hcongr : ∫ r in (ε N)..1,
        (-(((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) * r * (1 - r) ^ (m + 2)) * G r =
        -((((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) * ∫ r in (ε N)..1, f2 r) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hεN_le] at hr
      have hr_pos : 0 < r := hεN_pos.trans_le hr.1
      dsimp only [G, f2]
      have hr_pow : r * r ^ ((m : ℝ) + 1 / 2) = r ^ ((m : ℝ) + 3 / 2) := by
        calc r * r ^ ((m : ℝ) + 1 / 2)
            = r ^ (1 : ℝ) * r ^ ((m : ℝ) + 1 / 2) := by rw [rpow_one]
          _ = r ^ (1 + ((m : ℝ) + 1 / 2)) := (rpow_add hr_pos 1 ((m : ℝ) + 1 / 2)).symm
          _ = r ^ ((m : ℝ) + 3 / 2) := by congr 1; ring
      calc (-(((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ)) * r * (1 - r) ^ (m + 2)) *
            (z⁻¹ * (r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z)))
          = -((((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) *
              ((1 - r) ^ (m + 2) * ((r * r ^ ((m : ℝ) + 1 / 2)) *
                _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z)))) := by ring
        _ = -((((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) *
              ((1 - r) ^ (m + 2) * (r ^ ((m : ℝ) + 3 / 2) *
                _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z)))) := by rw [hr_pow]
    change ∫ r in (ε N)..1, f1 r = _ at hparts
    rw [hP1, zero_mul, zero_sub, hcongr, sub_neg_eq_add] at hparts
    exact hparts
  have hbd_lim : Tendsto (fun N : ℕ ↦ -(wendlandC2Poly m (ε N) * G (ε N))) atTop (𝓝 0) := by
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ ↦ 1 / (((N + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact ht.congr fun N ↦ by dsimp [ε]; push_cast; ring_nf
    refine squeeze_zero_norm (a := fun N : ℕ ↦
        ((m + 4 : ℕ) : ℝ) * (z⁻¹ * C3) * (ε N) ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2))) ?_ ?_
    · intro N
      rw [norm_neg, _root_.Real.norm_eq_abs, abs_mul]
      have hP := hP_bdd (ε N) ⟨hε_pos N, (hε_lt N).le⟩
      have hG : |G (ε N)| ≤ z⁻¹ * C3 * (ε N) ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2)) := by
        dsimp only [G]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hz)]
        calc z⁻¹ * |(ε N) ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) + 1 / 2) (ε N * z)|
            ≤ z⁻¹ * (C3 * (ε N) ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2))) :=
              mul_le_mul_of_nonneg_left (hJ3 (ε N) (hε_pos N)) (inv_pos.mpr hz).le
          _ = z⁻¹ * C3 * (ε N) ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2)) := by ring
      calc |wendlandC2Poly m (ε N)| * |G (ε N)|
          ≤ ((m + 4 : ℕ) : ℝ) * (z⁻¹ * C3 * (ε N) ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2))) :=
            mul_le_mul hP hG (abs_nonneg _) (by positivity)
        _ = ((m + 4 : ℕ) : ℝ) * (z⁻¹ * C3) * (ε N) ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2)) := by
            ring
    · have hp : 0 < ((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2) := by
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hrp : Tendsto (fun x : ℝ ↦ ((m + 4 : ℕ) : ℝ) * (z⁻¹ * C3) *
          x ^ (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2))) (𝓝 0) (𝓝 0) := by
        simpa only [zero_rpow hp.ne', mul_zero] using
          ((continuousAt_rpow_const 0 (((m : ℝ) + 1 / 2) + ((m : ℝ) + 1 / 2))
            (Or.inr hp.le)).tendsto.const_mul (((m + 4 : ℕ) : ℝ) * (z⁻¹ * C3)))
      exact hrp.comp hε_lim
  have hlim_l := tendsto_intervalIntegral_inv_add_two hf1_int
  have hlim_r := hbd_lim.add
    ((tendsto_intervalIntegral_inv_add_two hf2_int).const_mul
      (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z))
  rw [zero_add] at hlim_r
  have heq_int := tendsto_nhds_unique hlim_l (hlim_r.congr fun N ↦ (hibp N).symm)
  calc ∫ r in (0 : ℝ)..1, (1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) *
        r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z)
      = ∫ r in (0 : ℝ)..1, f1 r := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        dsimp only [f1, wendlandC2Poly]
        ring
    _ = (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) * ∫ r in (0 : ℝ)..1, f2 r := heq_int
    _ = (((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) *
          ∫ r in (0 : ℝ)..1, (1 - r) ^ (m + 2) * r ^ ((m : ℝ) + 3 / 2) *
            _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z) := by
        congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        dsimp only [f2]
        ring

/-- **Beta--Bessel evaluation as a `₁F₂` hypergeometric series** on `[0, 1]`. -/
theorem intervalIntegral_one_sub_pow_mul_besselJ_eq_hypergeometric1F2 (m : ℕ) {z : ℝ}
    (hz : 0 < z) :
    ∫ r in (0 : ℝ)..1,
        (1 - r) ^ (m + 2) * r ^ ((m : ℝ) + 3 / 2) *
          _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z) =
      (z / 2) ^ ((m : ℝ) + 1 / 2) *
        ((2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
          _root_.Real.Gamma ((m : ℝ) + 2) /
          (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) *
            _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))) *
        _root_.Real.hypergeometric1F2 ((m : ℝ) + 2) ((3 * (m : ℝ) + 6) / 2)
          ((3 * (m : ℝ) + 7) / 2) (-(z ^ 2) / 4) := by
  let term : ℕ → ℝ → ℝ := fun n r ↦
    ((-1 : ℝ) ^ n * (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) /
      ((n.factorial : ℝ) * _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2))) *
      ((1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2))
  have hterm_int : ∀ n : ℕ, IntervalIntegrable (term n) volume 0 1 := fun n ↦
    (by fun_prop : Continuous (term n)).intervalIntegrable 0 1
  let bound : ℕ → ℝ := fun n ↦
    ((z / 2) ^ ((m : ℝ) + 1 / 2) / _root_.Real.Gamma ((m : ℝ) + 3 / 2)) *
      ((z ^ 2 / 4) ^ n / (n.factorial : ℝ))
  have hbound_sum : Summable bound :=
    (_root_.Real.summable_pow_div_factorial (z ^ 2 / 4)).mul_left _
  have hterm_le : ∀ n : ℕ, ∀ r ∈ (Ι (0 : ℝ) 1), ‖term n r‖ ≤ bound n := by
    intro n r hr
    rw [uIoc_of_le zero_le_one] at hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1 : r ≤ 1 := hr.2
    have hpoly_le : |(1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2)| ≤ 1 := by
      have h1 : 0 ≤ (1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2) :=
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1) _) (pow_nonneg hr0 _)
      rw [abs_of_nonneg h1]
      calc (1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2)
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (sub_nonneg.mpr hr1) (by linarith))
            (pow_le_one₀ hr0 hr1) (pow_nonneg hr0 _) zero_le_one
        _ = 1 := one_mul 1
    have hG_inv_le : (_root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2))⁻¹ ≤
        (_root_.Real.Gamma ((m : ℝ) + 3 / 2))⁻¹ := by
      rw [show (n : ℝ) + (m : ℝ) + 3 / 2 = (m : ℝ) + 3 / 2 + n by ring]
      have h1 := _root_.Real.inv_Gamma_add_natCast_le
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m : ℝ) + 3 / 2) n
      have hn1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
      have hG_nn : 0 ≤ (_root_.Real.Gamma ((m : ℝ) + 3 / 2))⁻¹ :=
        inv_nonneg.mpr (_root_.Real.Gamma_pos_of_pos (by positivity)).le
      exact h1.trans (div_le_self hG_nn hn1)
    have hz_pow : (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) =
        (z / 2) ^ ((m : ℝ) + 1 / 2) * (z ^ 2 / 4) ^ n := by
      rw [show 2 * (n : ℝ) + (m : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + ((2 * n : ℕ) : ℝ) by
            push_cast; ring,
        rpow_add (by positivity : 0 < z / 2), rpow_natCast, pow_mul]
      congr 1
      ring
    rw [_root_.Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (rpow_pos_of_pos (by positivity : 0 < z / 2) _),
      abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (_root_.Real.Gamma_pos_of_pos (by positivity))),
      hz_pow, div_eq_mul_inv, mul_inv]
    calc (z / 2) ^ ((m : ℝ) + 1 / 2) * (z ^ 2 / 4) ^ n *
          ((n.factorial : ℝ)⁻¹ * (_root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2))⁻¹) *
          |(1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2)|
        ≤ (z / 2) ^ ((m : ℝ) + 1 / 2) * (z ^ 2 / 4) ^ n *
            ((n.factorial : ℝ)⁻¹ * (_root_.Real.Gamma ((m : ℝ) + 3 / 2))⁻¹) * 1 := by
          gcongr
      _ = bound n := by dsimp [bound]; ring
  have hsum_ae : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) 1 →
      HasSum (fun n : ℕ ↦ term n r) ((1 - r) ^ (m + 2) * r ^ ((m : ℝ) + 3 / 2) *
        _root_.Real.besselJ ((m : ℝ) + 1 / 2) (r * z)) := by
    refine ae_of_all volume fun r hr ↦ ?_
    rw [uIoc_of_le zero_le_one] at hr
    have hr_pos : 0 < r := hr.1
    have hbes := (_root_.Real.hasSum_besselJ ((m : ℝ) + 1 / 2) (r * z)).mul_left
      ((1 - r) ^ (m + 2) * r ^ ((m : ℝ) + 3 / 2))
    refine hbes.congr_fun fun n ↦ ?_
    dsimp only [term]
    have hrz_pow : (r * z / 2) ^ (2 * (n : ℝ) + ((m : ℝ) + 1 / 2)) =
        r ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) * (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) := by
      rw [show r * z / 2 = r * (z / 2) by ring, mul_rpow hr_pos.le (by positivity), ← add_assoc]
    have hr_comb : r ^ ((m : ℝ) + 3 / 2) * r ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) =
        r ^ (2 * n + 2 * m + 2) := by
      rw [← rpow_add hr_pos,
        show ((m : ℝ) + 3 / 2) + (2 * (n : ℝ) + (m : ℝ) + 1 / 2) =
          ((2 * n + 2 * m + 2 : ℕ) : ℝ) by push_cast; ring,
        rpow_natCast]
    have hG_arg : (n : ℝ) + ((m : ℝ) + 1 / 2) + 1 = (n : ℝ) + (m : ℝ) + 3 / 2 := by ring
    rw [hrz_pow, hG_arg]
    symm
    calc (1 - r) ^ (m + 2) * r ^ ((m : ℝ) + 3 / 2) *
          ((-1 : ℝ) ^ n * (r ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) *
            (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2)) /
            ((n.factorial : ℝ) * _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2)))
        = ((-1 : ℝ) ^ n * (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) /
            ((n.factorial : ℝ) * _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2))) *
            ((1 - r) ^ (m + 2) * (r ^ ((m : ℝ) + 3 / 2) *
              r ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2))) := by
          ring
      _ = ((-1 : ℝ) ^ n * (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) /
            ((n.factorial : ℝ) * _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2))) *
            ((1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2)) := by rw [hr_comb]
  have hhasSum_int := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ ↦ bound n) (fun n ↦ (by fun_prop : Continuous (term n)).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ (hterm_le n)) (ae_of_all _ fun _ _ ↦ hbound_sum)
    intervalIntegrable_const hsum_ae
  have hterm_eval : ∀ n : ℕ, ∫ r in (0 : ℝ)..1, term n r =
      (z / 2) ^ ((m : ℝ) + 1 / 2) *
        ((2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
          _root_.Real.Gamma ((m : ℝ) + 2) /
          (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) *
            _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))) *
        ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) /
          ((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) *
            (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2) * (n.factorial : ℝ)) *
          (-(z ^ 2) / 4) ^ n) := by
    intro n
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul]
    have hbeta_eq : ∫ r in (0 : ℝ)..1, (1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2) =
        _root_.Real.Gamma (2 * (n : ℝ) + 2 * (m : ℝ) + 3) * _root_.Real.Gamma ((m : ℝ) + 3) /
          _root_.Real.Gamma (2 * (n : ℝ) + 3 * (m : ℝ) + 6) := by
      have ha : 0 < 2 * (n : ℝ) + 2 * (m : ℝ) + 3 := by positivity
      have hb : 0 < (m : ℝ) + 3 := by positivity
      have hcongr : ∫ r in (0 : ℝ)..1, (1 - r) ^ (m + 2) * r ^ (2 * n + 2 * m + 2) =
          ∫ r in (0 : ℝ)..1, r ^ ((2 * (n : ℝ) + 2 * (m : ℝ) + 3) - 1) *
            (1 - r) ^ (((m : ℝ) + 3) - 1) := by
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [show (2 * (n : ℝ) + 2 * (m : ℝ) + 3) - 1 = ((2 * n + 2 * m + 2 : ℕ) : ℝ) by
              push_cast; ring,
          show ((m : ℝ) + 3) - 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
          rpow_natCast, rpow_natCast, mul_comm]
      rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
        ProbabilityTheory.beta.eq_def,
        show 2 * (n : ℝ) + 2 * (m : ℝ) + 3 + ((m : ℝ) + 3) =
          2 * (n : ℝ) + 3 * (m : ℝ) + 6 by ring]
    have hdup1 := _root_.Real.Gamma_mul_Gamma_add_half ((n : ℝ) + (m : ℝ) + 3 / 2)
    have hdup2 := _root_.Real.Gamma_mul_Gamma_add_half ((n : ℝ) + (3 * (m : ℝ) + 6) / 2)
    have hs1_eq : 2 * ((n : ℝ) + (m : ℝ) + 3 / 2) = 2 * (n : ℝ) + 2 * (m : ℝ) + 3 := by ring
    have hs1_half : ((n : ℝ) + (m : ℝ) + 3 / 2) + 1 / 2 = (n : ℝ) + (m : ℝ) + 2 := by ring
    have hs2_eq : 2 * ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) = 2 * (n : ℝ) + 3 * (m : ℝ) + 6 := by ring
    have hs2_half : ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) + 1 / 2 =
        (n : ℝ) + (3 * (m : ℝ) + 7) / 2 := by ring
    rw [hs1_eq, hs1_half] at hdup1
    rw [hs2_eq, hs2_half] at hdup2
    have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hG1_ne : _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2) ≠ 0 :=
      (_root_.Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG36_n_ne : _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) ≠ 0 :=
      (_root_.Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG37_n_ne : _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2) ≠ 0 :=
      (_root_.Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGm2_ne : _root_.Real.Gamma ((m : ℝ) + 2) ≠ 0 :=
      (_root_.Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG36_ne : _root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) ≠ 0 :=
      (_root_.Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG37_ne : _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2) ≠ 0 :=
      (_root_.Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpoch1 : _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 2) =
        (ascPochhammer ℝ n).eval ((m : ℝ) + 2) * _root_.Real.Gamma ((m : ℝ) + 2) := by
      have hdiv := _root_.Real.Gamma_add_nat_div_Gamma_eq (n := n) ((m : ℝ) + 2)
        (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k])
      rw [show (m : ℝ) + 2 + (n : ℝ) = (n : ℝ) + (m : ℝ) + 2 by ring, div_eq_iff hGm2_ne] at hdiv
      exact hdiv
    have hpoch2 : (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2))⁻¹ =
        ((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2))⁻¹ *
          (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2))⁻¹ := by
      have hinv := _root_.Real.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add
        ((3 * (m : ℝ) + 6) / 2) n
      have hpn : (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) ≠ 0 :=
        (ascPochhammer_pos n _ (by positivity)).ne'
      rw [show (3 * (m : ℝ) + 6) / 2 + (n : ℝ) = (n : ℝ) + (3 * (m : ℝ) + 6) / 2 by ring] at hinv
      exact (eq_inv_mul_iff_mul_eq₀ hpn).mpr hinv.symm
    have hpoch3 : (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2))⁻¹ =
        ((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2))⁻¹ *
          (_root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))⁻¹ := by
      have hinv := _root_.Real.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add
        ((3 * (m : ℝ) + 7) / 2) n
      have hpn : (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2) ≠ 0 :=
        (ascPochhammer_pos n _ (by positivity)).ne'
      rw [show (3 * (m : ℝ) + 7) / 2 + (n : ℝ) = (n : ℝ) + (3 * (m : ℝ) + 7) / 2 by ring] at hinv
      exact (eq_inv_mul_iff_mul_eq₀ hpn).mpr hinv.symm
    have hpow_z : (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) =
        (z / 2) ^ ((m : ℝ) + 1 / 2) * (z ^ 2 / 4) ^ n := by
      rw [show 2 * (n : ℝ) + (m : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + ((2 * n : ℕ) : ℝ) by
            push_cast; ring,
        rpow_add (by positivity : 0 < z / 2), rpow_natCast, pow_mul]
      congr 1
      ring
    have hpow_negz : (-1 : ℝ) ^ n * (z ^ 2 / 4) ^ n = (-(z ^ 2) / 4) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    have hpow_two : (2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) /
        (2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) = (2 : ℝ) ^ (-((m : ℝ) + 3)) := by
      rw [← rpow_sub two_pos]
      congr 1
      ring
    have hGamma_num : _root_.Real.Gamma (2 * (n : ℝ) + 2 * (m : ℝ) + 3) =
        _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2) *
          _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 2) /
          ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) * √π) := by
      rw [eq_div_iff (mul_ne_zero (rpow_pos_of_pos two_pos _).ne' hpi_ne)]
      linarith
    have hGamma_den : _root_.Real.Gamma (2 * (n : ℝ) + 3 * (m : ℝ) + 6) =
        _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) *
          _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2) /
          ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) * √π) := by
      rw [eq_div_iff (mul_ne_zero (rpow_pos_of_pos two_pos _).ne' hpi_ne)]
      linarith
    rw [hbeta_eq, hGamma_num, hGamma_den]
    have hratio : _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2) *
          _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 2) /
          ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) * √π) *
          _root_.Real.Gamma ((m : ℝ) + 3) /
          (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) *
            _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2) /
            ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) * √π)) /
          _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2) =
        (2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
          _root_.Real.Gamma ((m : ℝ) + 2) /
          (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) *
            _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2)) *
          ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) /
            ((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) *
              (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2))) := by
      have h2a_ne : (2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) ≠ 0 :=
        (rpow_pos_of_pos two_pos _).ne'
      have h2b_ne : (2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) ≠ 0 :=
        (rpow_pos_of_pos two_pos _).ne'
      calc _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2) *
            _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 2) /
            ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) * √π) *
            _root_.Real.Gamma ((m : ℝ) + 3) /
            (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) *
              _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2) /
              ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) * √π)) /
            _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2)
          = ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) /
              (2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3))) *
            _root_.Real.Gamma ((m : ℝ) + 3) * _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 2) *
            (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2))⁻¹ *
            (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2))⁻¹ := by
            field_simp [hpi_ne, hG1_ne, hG36_n_ne, hG37_n_ne, h2a_ne, h2b_ne]
        _ = (2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
            ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) * _root_.Real.Gamma ((m : ℝ) + 2)) *
            (((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2))⁻¹ *
              (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2))⁻¹) *
            (((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2))⁻¹ *
              (_root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))⁻¹) := by
            rw [hpow_two, hpoch1, hpoch2, hpoch3]
        _ = _ := by
            have hp36 : (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) ≠ 0 :=
              (ascPochhammer_pos n _ (by positivity)).ne'
            have hp37 : (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2) ≠ 0 :=
              (ascPochhammer_pos n _ (by positivity)).ne'
            field_simp [hG36_ne, hG37_ne, hp36, hp37]
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc (-1 : ℝ) ^ n * (z / 2) ^ (2 * (n : ℝ) + (m : ℝ) + 1 / 2) /
          ((n.factorial : ℝ) * _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2)) *
          (_root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2) *
            _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 2) /
            ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) * √π) *
            _root_.Real.Gamma ((m : ℝ) + 3) /
            (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) *
              _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2) /
              ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) * √π)))
        = (z / 2) ^ ((m : ℝ) + 1 / 2) *
            (_root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2) *
              _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 2) /
              ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 2 * (m : ℝ) + 3)) * √π) *
              _root_.Real.Gamma ((m : ℝ) + 3) /
              (_root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 6) / 2) *
                _root_.Real.Gamma ((n : ℝ) + (3 * (m : ℝ) + 7) / 2) /
                ((2 : ℝ) ^ (1 - (2 * (n : ℝ) + 3 * (m : ℝ) + 6)) * √π)) /
              _root_.Real.Gamma ((n : ℝ) + (m : ℝ) + 3 / 2)) *
            (((-1 : ℝ) ^ n * (z ^ 2 / 4) ^ n) / (n.factorial : ℝ)) := by
          rw [hpow_z]
          field_simp [hnf, hG1_ne]
      _ = _ := by
          rw [hratio, hpow_negz]
          ring
  have h1F2 := (_root_.Real.hasSum_hypergeometric1F2 ((m : ℝ) + 2)
    (b₁ := (3 * (m : ℝ) + 6) / 2) (b₂ := (3 * (m : ℝ) + 7) / 2)
    (fun n ↦ by positivity) (fun n ↦ by positivity) (-(z ^ 2) / 4)).mul_left
    ((z / 2) ^ ((m : ℝ) + 1 / 2) *
      ((2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
        _root_.Real.Gamma ((m : ℝ) + 2) /
        (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) *
          _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))))
  have heq_sum : (fun n : ℕ ↦ ∫ r in (0 : ℝ)..1, term n r) =
      fun n : ℕ ↦ (z / 2) ^ ((m : ℝ) + 1 / 2) *
        ((2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
          _root_.Real.Gamma ((m : ℝ) + 2) /
          (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) *
            _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))) *
        ((ascPochhammer ℝ n).eval ((m : ℝ) + 2) /
          ((ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 6) / 2) *
            (ascPochhammer ℝ n).eval ((3 * (m : ℝ) + 7) / 2) * (n.factorial : ℝ)) *
          (-(z ^ 2) / 4) ^ n) :=
    funext hterm_eval
  rw [heq_sum] at hhasSum_int
  exact hhasSum_int.unique h1F2

/-! ### Fourier Positivity, Integrability, and Strict Positive Definiteness in `ℝ^(2m + 1)` -/

/-- Continuity of the compactly supported `C²` Wendland radial profile on `ℝ^(2m + 1)`. -/
theorem continuous_wendlandC2Profile_odd (m : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      Wendland.wendlandTruncPow (m + 3) ‖x‖ * (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1)) := by
  have hprof : Continuous (wendlandC2Profile m) := by
    have heq : wendlandC2Profile m =
        fun r : ℝ ↦ max (1 - r) 0 ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) :=
      funext fun r ↦ by rw [wendlandC2Profile, Wendland.wendlandTruncPow_def]
    rw [heq]
    fun_prop
  exact hprof.comp continuous_norm

/-- `L¹` integrability of the compactly supported `C²` Wendland radial profile on `ℝ^(2m + 1)`. -/
theorem integrable_wendlandC2Profile_odd (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      Wendland.wendlandTruncPow (m + 3) ‖x‖ * (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1)) := by
  have hcont := continuous_wendlandC2Profile_odd m
  have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      wendlandC2Profile m ‖x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hlt
    exact hx (wendlandC2Profile_of_one_le hlt.le)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Pointwise nonnegativity of the compactly supported `C²` Wendland radial profile on
`ℝ^(2m + 1)`. -/
theorem wendlandC2Profile_odd_nonneg (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    0 ≤ Wendland.wendlandTruncPow (m + 3) ‖x‖ * (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1) :=
  wendlandC2Profile_nonneg m (norm_nonneg x)

/-- Uniform upper bound by `1` for the compactly supported `C²` Wendland radial profile on
`ℝ^(2m + 1)`. -/
theorem wendlandC2Profile_odd_le_one (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    Wendland.wendlandTruncPow (m + 3) ‖x‖ * (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1) ≤ 1 :=
  wendlandC2Profile_le_one m (norm_nonneg x)

/-- Strict positivity of the total integral of the `C²` Wendland radial profile on
`ℝ^(2m + 1)`. -/
theorem integral_wendlandC2Profile_odd_pos (m : ℕ) :
    0 < ∫ x : EuclideanSpace ℝ (Fin (2 * m + 1)),
      Wendland.wendlandTruncPow (m + 3) ‖x‖ * (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1) := by
  let F : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℝ := fun x ↦ wendlandC2Profile m ‖x‖
  have hcont : Continuous F := continuous_wendlandC2Profile_odd m
  have hf : Integrable F := integrable_wendlandC2Profile_odd m
  have hF0 : F 0 = 1 := by simp [F, wendlandC2Profile]
  have hsupp_ne : volume (Function.support F) ≠ 0 := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin (2 * m + 1)) | 0 < F x} :=
      isOpen_lt continuous_const hcont
    have hne : ({x : EuclideanSpace ℝ (Fin (2 * m + 1)) | 0 < F x}).Nonempty :=
      ⟨0, by simp [hF0]⟩
    have hsub : {x : EuclideanSpace ℝ (Fin (2 * m + 1)) | 0 < F x} ⊆ Function.support F :=
      fun x hx ↦ ne_of_gt hx
    exact ((hopen.measure_pos volume hne).trans_le (measure_mono hsub)).ne'
  exact (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ wendlandC2Profile_nonneg m (norm_nonneg x)) hf).mpr
    (pos_iff_ne_zero.mpr hsupp_ne)

private lemma fourier_wendlandC2Profile_odd_eq_ofReal (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    ∃ y : ℝ, 0 ≤ y ∧
      𝓕 (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        ((Wendland.wendlandTruncPow (m + 3) ‖x‖ *
          (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1) : ℝ) : ℂ)) ξ = (y : ℂ) := by
  change ∃ y : ℝ, 0 ≤ y ∧
    𝓕 (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ (wendlandC2Profile m ‖x‖ : ℂ)) ξ = (y : ℂ)
  by_cases hξ : ξ = 0
  · subst hξ
    refine ⟨∫ x : EuclideanSpace ℝ (Fin (2 * m + 1)), wendlandC2Profile m ‖x‖,
      integral_nonneg fun x ↦ wendlandC2Profile_nonneg m (norm_nonneg x), ?_⟩
    rw [Real.fourier_eq']
    have hsimp : (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        Complex.exp (((-2 * π * ⟪x, (0 : EuclideanSpace ℝ (Fin (2 * m + 1)))⟫ : ℝ) : ℂ) *
          Complex.I) • (wendlandC2Profile m ‖x‖ : ℂ)) =
        fun x ↦ (wendlandC2Profile m ‖x‖ : ℂ) := by
      ext x
      simp
    rw [hsimp]
    exact integral_ofReal
  · set z : ℝ := 2 * π * ‖ξ‖
    have hz : 0 < z := mul_pos (mul_pos two_pos pi_pos) (norm_pos_iff.mpr hξ)
    let v : EuclideanSpace ℝ (Fin (2 * m + 1)) := (-2 * π) • ξ
    have hv_ne : v ≠ 0 := smul_ne_zero (by linarith [pi_pos]) hξ
    have hv_norm : ‖v‖ = z := by
      dsimp only [v, z]
      rw [norm_smul, _root_.Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos pi_pos]
    have hE : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 1))) := by
      rw [finrank_euclideanSpace_fin]; omega
    have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 1))) : ℝ) =
        2 * (m : ℝ) + 1 := by
      rw [finrank_euclideanSpace_fin]; push_cast; ring
    have hF_int : Integrable (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        (wendlandC2Profile m ‖x‖ : ℂ)) :=
      (integrable_wendlandC2Profile_odd m).ofReal
    have hradial := _root_.MeasureTheory.fourierIntegral_radial_eq_besselJ hE
      (ϕ := fun r ↦ (wendlandC2Profile m r : ℂ)) hF_int hv_ne
    have hfour : 𝓕 (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        (wendlandC2Profile m ‖x‖ : ℂ)) ξ =
        ∫ x : EuclideanSpace ℝ (Fin (2 * m + 1)),
          (wendlandC2Profile m ‖x‖ : ℂ) * Complex.exp (Complex.I * (⟪v, x⟫ : ℂ)) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [v]
      rw [smul_eq_mul, mul_comm _ (wendlandC2Profile m ‖x‖ : ℂ), inner_smul_left,
        real_inner_comm]
      simp only [starRingEnd_apply, star_trivial]
      congr 2
      push_cast
      ring
    rw [hfour, hradial, hv_norm, hfinrank]
    have hexp1 : (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by ring
    have hexp2 : (m : ℝ) + 1 / 2 - 1 = (m : ℝ) - 1 / 2 := by ring
    rw [hexp1, hexp2]
    have hcongr_int :
        (∫ r in Set.Ioi (0 : ℝ), (wendlandC2Profile m r : ℂ) *
          ((r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ)) =
        ((∫ r in (0 : ℝ)..1, (1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) *
          r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ) := by
      have hind : EqOn (fun r : ℝ ↦ (wendlandC2Profile m r : ℂ) *
            ((r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ))
          (Set.indicator (Ioc (0 : ℝ) 1) fun r : ℝ ↦ (wendlandC2Profile m r : ℂ) *
            ((r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ))
          (Ioi 0) := by
        intro r hr
        by_cases hle : r ≤ 1
        · rw [Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr, hle⟩)]
        · have h1r : 1 ≤ r := le_of_not_ge hle
          rw [Set.indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 1 from fun hmem ↦ hle hmem.2)]
          dsimp only
          rw [wendlandC2Profile_of_one_le h1r, Complex.ofReal_zero, zero_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
      have hcongr_ioc : EqOn (fun r : ℝ ↦ (wendlandC2Profile m r : ℂ) *
            ((r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ))
          (fun r : ℝ ↦ (((1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) *
            r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ))
          (Ioc 0 1) := fun r hr ↦ by
        dsimp only
        rw [wendlandC2Poly_eq_profile hr.2, wendlandC2Poly, ← Complex.ofReal_mul]
        congr 1
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr_ioc]
      have hof : (∫ r in Ioc (0 : ℝ) 1,
          (((1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) *
            r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ)) =
          ((∫ r in (0 : ℝ)..1,
            (1 - r) ^ (m + 3) * (((m + 3 : ℕ) : ℝ) * r + 1) *
              r ^ ((m : ℝ) + 1 / 2) * _root_.Real.besselJ ((m : ℝ) - 1 / 2) (r * z) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact integral_ofReal
      exact hof
    rw [hcongr_int, ← Complex.ofReal_mul,
      intervalIntegral_wendlandC2Poly_mul_besselJ m hz,
      intervalIntegral_one_sub_pow_mul_besselJ_eq_hypergeometric1F2 m hz]
    let C₀ : ℝ := π ^ ((m : ℝ) + 1 / 2) * ((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
      _root_.Real.Gamma ((m : ℝ) + 2) /
      (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) * _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))
    have hC₀_pos : 0 < C₀ := by
      dsimp only [C₀]
      positivity
    have h1F2_nn := PaperLib.Real.wendlandOneFTwo_nonneg m (π * ‖ξ‖)
    have harg : -(z ^ 2) / 4 = -((π * ‖ξ‖) ^ 2) := by dsimp [z]; ring
    have hsimp_prod : ((2 * π) ^ ((m : ℝ) + 1 / 2) / z ^ ((m : ℝ) - 1 / 2)) *
        ((((m + 3 : ℕ) : ℝ) * ((m + 4 : ℕ) : ℝ) / z) *
          ((z / 2) ^ ((m : ℝ) + 1 / 2) *
            ((2 : ℝ) ^ (-((m : ℝ) + 3)) * _root_.Real.Gamma ((m : ℝ) + 3) *
              _root_.Real.Gamma ((m : ℝ) + 2) /
              (_root_.Real.Gamma ((3 * (m : ℝ) + 6) / 2) *
                _root_.Real.Gamma ((3 * (m : ℝ) + 7) / 2))) *
            _root_.Real.hypergeometric1F2 ((m : ℝ) + 2) ((3 * (m : ℝ) + 6) / 2)
              ((3 * (m : ℝ) + 7) / 2) (-(z ^ 2) / 4))) =
        C₀ * _root_.Real.hypergeometric1F2 ((m : ℝ) + 2) ((3 * (m : ℝ) + 6) / 2)
          ((3 * (m : ℝ) + 7) / 2) (-((π * ‖ξ‖) ^ 2)) := by
      have hz_ne : z ≠ 0 := hz.ne'
      have h2m_ne : (2 : ℝ) ^ ((m : ℝ) + 1 / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
      have hzm_ne : z ^ ((m : ℝ) - 1 / 2) ≠ 0 := (rpow_pos_of_pos hz _).ne'
      have hz_split : z ^ ((m : ℝ) + 1 / 2) = z ^ ((m : ℝ) - 1 / 2) * z := by
        rw [← rpow_add_one hz_ne]
        congr 1
        ring
      rw [mul_rpow two_pos.le pi_pos.le, div_rpow hz.le zero_le_two, hz_split, harg]
      dsimp only [C₀]
      field_simp [hz_ne, h2m_ne, hzm_ne]
    rw [hsimp_prod]
    exact ⟨_, mul_nonneg hC₀_pos.le h1F2_nn, rfl⟩

/-- The Fourier transform of the compactly supported `C²` Wendland radial profile on `ℝ^(2m + 1)`
is everywhere real-valued. -/
theorem fourier_wendlandC2Profile_odd_im_eq_zero (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    (𝓕 (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      ((Wendland.wendlandTruncPow (m + 3) ‖x‖ *
        (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1) : ℝ) : ℂ)) ξ).im = 0 := by
  obtain ⟨y, _, hy⟩ := fourier_wendlandC2Profile_odd_eq_ofReal m ξ
  rw [hy, Complex.ofReal_im]

/-- The Fourier transform of the compactly supported `C²` Wendland radial profile on `ℝ^(2m + 1)`
has everywhere nonnegative real part. -/
theorem fourier_wendlandC2Profile_odd_re_nonneg (m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (2 * m + 1))) :
    0 ≤ (𝓕 (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      ((Wendland.wendlandTruncPow (m + 3) ‖x‖ *
        (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1) : ℝ) : ℂ)) ξ).re := by
  obtain ⟨y, hy_nn, hy⟩ := fourier_wendlandC2Profile_odd_eq_ofReal m ξ
  rw [hy, Complex.ofReal_re]
  exact hy_nn

/-- The Fourier transform of the compactly supported `C²` Wendland radial profile on `ℝ^(2m + 1)`
is integrable. -/
theorem integrable_fourier_wendlandC2Profile_odd (m : ℕ) :
    Integrable (𝓕 (fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      ((Wendland.wendlandTruncPow (m + 3) ‖x‖ *
        (((m + 3 : ℕ) : ℝ) * ‖x‖ + 1) : ℝ) : ℂ))) := by
  refine PaperLib.MeasureTheory.integrable_fourier_of_nonneg
    (integrable_wendlandC2Profile_odd m).ofReal
    (Complex.continuous_ofReal.comp (continuous_wendlandC2Profile_odd m)) (C := 1) ?_
    (fourier_wendlandC2Profile_odd_im_eq_zero m) (fourier_wendlandC2Profile_odd_re_nonneg m)
  intro x
  change ‖(wendlandC2Profile m ‖x‖ : ℂ)‖ ≤ 1
  rw [Complex.norm_real, _root_.Real.norm_of_nonneg (wendlandC2Profile_nonneg m (norm_nonneg x))]
  exact wendlandC2Profile_le_one m (norm_nonneg x)

/-- **Strict positive definiteness of the `C²` Wendland kernel in odd dimension `2m + 1`**:
for every `m : ℕ`, the radial kernel
`K(x, y) = (1 - ‖x - y‖)_+^(m+3) ((m + 3) ‖x - y‖ + 1)` is strictly positive definite on
`EuclideanSpace ℝ (Fin (2 * m + 1))`. -/
theorem isStrictlyPosDefKernel_wendlandC2_odd (m : ℕ) :
    Matrix.IsStrictlyPosDefKernel (fun x y : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      Wendland.wendlandTruncPow (m + 3) ‖x - y‖ * (((m + 3 : ℕ) : ℝ) * ‖x - y‖ + 1)) := by
  have hspd := isStrictlyPosDef_of_fourier_nonneg_pos_at_zero
    (continuous_wendlandC2Profile_odd m) (integrable_wendlandC2Profile_odd m)
    (integrable_fourier_wendlandC2Profile_odd m)
    (fourier_wendlandC2Profile_odd_im_eq_zero m)
    (fourier_wendlandC2Profile_odd_re_nonneg m) (integral_wendlandC2Profile_odd_pos m)
  exact Matrix.isStrictlyPosDefKernel_iff_forall_posDef.mpr
    fun _ _ hx ↦ hspd.posDef_submatrix hx

end PaperLib.RadialBasis

end
