module

public import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.HafnerTransfer
public import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.SmoothConvexSupport
public import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.GammaSaddle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Borel-Mean Exponential-Sum Asymptotic via Oscillatory Gamma–Laplace Saddle

Combines the mollified multivariate Poisson summation expansion, Hlawka–Herz convex-body Fourier
asymptotics, and the oscillatory Gamma–Laplace saddle and medium-frequency decay bounds from
`GammaSaddle` to establish Nowak's three-dimensional Borel-mean exponential-sum asymptotic.

## Main results

* `PaperLib.LatticePointDiscrepancy.nowak_borelMean_asymptotic_core`: for any convex body
  `K ⊂ ℝ³` with `0 ∈ interior K` satisfying the directional Hlawka–Herz Fourier asymptotic, the
  Borel mean of `latticePointDiscrepancy K` matches Nowak's Gaussian-damped trigonometric sum up
  to `O(t^{3/4 + ε})`.

## References

* E. Hlawka, *Über Integrale auf konvexen Körpern I*, Monatsh. Math. **54** (1950), 1–36.
* W. G. Nowak, *On the divisor problem and on lattice points in bodies of revolution*,
  Arch. Math. (Basel) **47** (1986), 232–237.
* M. Kühleitner and W. G. Nowak, *Lattice points in bodies of revolution in ℝ³*,
  Arch. Math. (Basel) **83** (2004), 529–538.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Convolution FourierTransform InnerProductSpace Pointwise
open scoped RealInnerProductSpace Topology
open PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy

namespace PaperLib.LatticePointDiscrepancy

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev intVec (m : Fin 3 → ℤ) : E3 := WithLp.toLp 2 (fun i ↦ (m i : ℝ))

private lemma norm_cexp_I_mul_two (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_two_pi_I (r : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -2 * Real.pi * Complex.I * (r : ℂ) = ((-2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hd : ∀ x : ℝ, HasDerivAt f (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := fun x ↦
    (((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).congr_deriv (by simp)).cexp
  simpa [f] using convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1)
    (fun x _ ↦ (hd x).differentiableAt)
    (fun x _ ↦ by
      rw [(hd x).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    (Set.mem_univ 0) (Set.mem_univ θ)

private lemma volume_real_smul_convexBody (K : ConvexBody E3) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.volume.real (ρ • (K : Set E3)) =
      (MeasureTheory.volume (K : Set E3)).toReal * ρ ^ 3 := by
  have h1 : MeasureTheory.volume.real (ρ • (K : Set E3)) =
      ∫ x, (K : Set E3).indicator (fun _ ↦ (1 : ℝ)) (ρ⁻¹ • x) := by
    rw [← mul_one (volume.real _), ← smul_eq_mul, ← MeasureTheory.setIntegral_const (μ := volume),
      ← MeasureTheory.integral_indicator (K.isCompact.smul ρ).isClosed.measurableSet]
    congr 1; ext x; by_cases hx : ρ⁻¹ • x ∈ (K : Set E3)
    · simp [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne', hx]
    · simp [Set.mem_smul_set_iff_inv_smul_mem₀ hρ.ne', hx]
  rw [h1, MeasureTheory.Measure.integral_comp_smul volume _ ρ⁻¹,
    show Module.finrank ℝ E3 = 3 by simp [E3],
    abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr hρ) 3)), inv_pow, inv_inv,
    MeasureTheory.integral_indicator K.isClosed.measurableSet, MeasureTheory.setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, mul_comm]

private lemma pow_mul_exp_neg_le {z c : ℝ} (hz : 0 ≤ z) (hc : 0 < c) (n : ℕ) :
    z ^ n * Real.exp (-c * z) ≤ ((n : ℝ) / c) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp [mul_nonneg hc.le hz]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h2 : (c / n * z) ^ n ≤ Real.exp (c * z) :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (c / n * z)] : c / n * z ≤ Real.exp (c / n * z)) n).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne'])
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c * z)).le
  rw [← Real.exp_add, show c * z + -c * z = 0 by ring, Real.exp_zero, mul_pow, mul_assoc] at h3
  have hcn : 0 < (c / n) ^ n := pow_pos (div_pos hc hn_pos) n
  exact (by rw [inv_mul_cancel_left₀ hcn.ne'] :
    z ^ n * Real.exp (-c * z) = ((c / n) ^ n)⁻¹ * ((c / n) ^ n * (z ^ n * Real.exp (-c * z)))).le
    |>.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
      (by rw [mul_one, ← inv_pow, inv_div]))

/-! ### 3. Core Borel-Mean Exponential-Sum Asymptotic -/

private lemma one_le_norm_intVec {m : Fin 3 → ℤ} (hm : m ≠ 0) : 1 ≤ ‖intVec m‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  change 1 ≤ ‖WithLp.toLp 2 (fun j ↦ (m j : ℝ))‖
  rw [← EuclideanSpace.intPoint_def]
  exact (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(m i : ℝ)|).trans
    (EuclideanSpace.abs_le_norm_intPoint m i)

private lemma even_real_fourier_conj_neg {ψ : E3 → ℝ} (heven : ∀ y, ψ (-y) = ψ y) (ξ : E3) :
    starRingEnd ℂ (𝓕 (fun y ↦ (ψ y : ℂ)) (-ξ)) = 𝓕 (fun y ↦ (ψ y : ℂ)) ξ := by
  let ψC : E3 → ℂ := fun y ↦ (ψ y : ℂ)
  have hc : starRingEnd ℂ (𝓕 ψC (-ξ)) = 𝓕 ψC (-ξ) := by
    rw [Real.conj_fourier_apply]
    exact congrArg (fun f : E3 → ℂ ↦ 𝓕 f (-ξ)) (funext fun y ↦ by simp [ψC, heven y])
  have hn : 𝓕 ψC (-ξ) = 𝓕 ψC ξ := by
    have h := TauCeti.fourier_comp_smul ψC (-1 : ℝ) ξ
    rw [show (fun x : E3 ↦ ψC ((-1 : ℝ) • x)) = ψC by ext y; simp [ψC, heven y],
      show Module.finrank ℝ E3 = 3 by simp [E3]] at h
    norm_num at h; simpa using h.symm
  rw [hc, hn]

private lemma gammaWeight_tail_le {k u a b : ℝ} (hk : 0 < k) (hu : 0 < u)
    (hlog : Real.log (u / k * Real.exp (1 - a * (u / k))) ≤ -b) :
    (Real.Gamma (k + 1))⁻¹ * (Real.exp (-(a * u)) * u ^ k) ≤ Real.exp (-b * k) := by
  have hx0 : 0 < u / k := div_pos hu hk
  have hbase : u / k * Real.exp (1 - a * (u / k)) ≤ Real.exp (-b) := by
    simpa [Real.exp_log (mul_pos hx0 (Real.exp_pos _))] using Real.exp_le_exp.mpr hlog
  have hpow := Real.rpow_le_rpow (mul_pos hx0 (Real.exp_pos _)).le hbase hk.le
  have hlhs : (u / k * Real.exp (1 - a * (u / k))) ^ k =
      (Real.exp (-(a * u)) * u ^ k) / (k ^ k * Real.exp (-k)) := by
    rw [Real.mul_rpow hx0.le (Real.exp_pos _).le, Real.div_rpow hu.le hk.le, ← Real.exp_mul,
      show (1 - a * (u / k)) * k = k - a * u by field_simp [hk.ne'],
      Real.exp_sub, Real.exp_neg k, Real.exp_neg (a * u)]
    field_simp [(Real.exp_pos k).ne', (Real.exp_pos (a * u)).ne', (Real.rpow_pos_of_pos hk k).ne']
  rw [hlhs, ← Real.exp_mul] at hpow
  have hprod := (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hk k) (Real.exp_pos (-k)))).mp hpow
  have hk_le_G : k ^ k * Real.exp (-k) ≤ Real.Gamma (k + 1) := by
    have hint : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * v ^ k) (Set.Ioi 0) := by
      simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := k + 1) (by linarith)
    have hk_le_Ioi : k ^ k * Real.exp (-k) ≤ ∫ v in Set.Ioi k, Real.exp (-v) * v ^ k := by
      rw [← integral_exp_neg_Ioi k, ← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_mono_on ((integrableOn_exp_neg_Ioi k).const_mul _)
        (hint.mono_set (Set.Ioi_subset_Ioi hk.le)) measurableSet_Ioi fun v hv ↦ by
          nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk.le hv.le hk.le)
            (Real.exp_pos (-v)).le]
    refine hk_le_Ioi.trans ?_
    rw [show Real.Gamma (k + 1) = ∫ v in Set.Ioi 0, Real.exp (-v) * v ^ k by
      simpa [add_sub_cancel_right] using Real.Gamma_eq_integral (by linarith : 0 < k + 1)]
    refine MeasureTheory.setIntegral_mono_set hint ?_
      (Eventually.of_forall (Set.Ioi_subset_Ioi hk.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg (Real.exp_pos (-v)).le (Real.rpow_nonneg hv.le k)
  exact (inv_mul_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))).mpr
    ((hprod.trans (mul_le_mul_of_nonneg_left hk_le_G (Real.exp_pos _).le)).trans_eq (mul_comm _ _))

private lemma gamma_outer_tails_rpow_le {P : ℝ → ℝ} {C₀ t : ℝ} (hC₀ : 0 < C₀)
    (ht : Real.exp 2 ≤ t) (hmeas : AEStronglyMeasurable P (volume.restrict (Set.Ici 0)))
    (hbound : ∀ w ≥ 0, |P w| ≤ C₀ * (1 + w ^ (3 / 2 : ℝ))) :
    let X := (Real.log t)⁻¹; let k := t ^ 2 * Real.log t
    |(Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * P (X * u)) -
      (Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioc (k / 2) (8 * k),
        Real.exp (-u) * u ^ k * P (X * u))| ≤ 4112 * C₀ * Real.exp (-k / 20) := by
  intro X k
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht
  have hlogt : 2 ≤ Real.log t := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) ht
  have hX : 0 < X := inv_pos.mpr (by linarith); have hk : 0 < k := by positivity
  have hX_le1 : X ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hGpos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hint := AnalyticNumberTheory.integrableOn_gammaWeight_mul_of_rpow_bound hk hX hmeas hbound
  let T : Set ℝ := Set.Ioi 0 \ Set.Ioc (k / 2) (8 * k)
  have hsub : Set.Ioc (k / 2) (8 * k) ⊆ Set.Ioi 0 := fun _ hu ↦ lt_trans (half_pos hk) hu.1
  have hsplit : (∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * P (X * u)) -
      (∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k * P (X * u)) =
      ∫ u in T, Real.exp (-u) * u ^ k * P (X * u) := by
    rw [← Set.union_sdiff_cancel hsub, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioi.diff measurableSet_Ioc) (hint.mono_set hsub)
      (hint.mono_set Set.sdiff_subset)]; ring
  rw [← mul_sub, hsplit, abs_mul, abs_of_pos (inv_pos.mpr hGpos)]
  have hexp8_int : IntegrableOn (fun u : ℝ ↦
      Real.Gamma (k + 1) * (514 * C₀ * Real.exp (-k / 20)) * Real.exp (-(1 / 8 : ℝ) * u)) T :=
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 8 : ℝ) < 0) 0).mono_set
      Set.sdiff_subset).const_mul _
  have hpt : ∀ u ∈ T, ‖Real.exp (-u) * u ^ k * P (X * u)‖ ≤ Real.Gamma (k + 1) *
      (514 * C₀ * Real.exp (-k / 20)) * Real.exp (-(1 / 8 : ℝ) * u) := fun u ⟨hu0, hunot⟩ ↦ by
    have hx0 : 0 < u / k := div_pos hu0 hk
    have hlog : Real.log (u / k * Real.exp (1 - (3 / 4) * (u / k))) ≤ -(1 / 20) := by
      rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hunot
      rcases hunot with hle | hgt
      · have hx : u / k ≤ 1 / 2 := (div_le_iff₀ hk).mpr (by linarith only [hle])
        have h2x := Real.log_le_sub_one_of_pos (mul_pos zero_lt_two hx0)
        rw [Real.log_mul (by norm_num) hx0.ne'] at h2x; linarith [Real.log_two_gt_d9]
      · have hx : 8 ≤ u / k := (le_div_iff₀ hk).mpr hgt.le
        have h4x := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0 : ℝ) < 4))
        have hmul : Real.log (u / k) = 2 * Real.log 2 + Real.log (u / k / 4) := by
          rw [show u / k = 2 ^ 2 * (u / k / 4) by ring,
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
        rw [hmul]; linarith [Real.log_two_lt_d9]
    have hwt := mul_le_mul_of_nonneg_left (gammaWeight_tail_le hk hu0 hlog) hGpos.le
    rw [mul_inv_cancel_left₀ hGpos.ne', show -(1 / 20 : ℝ) * k = -k / 20 by ring] at hwt
    have hP_u : |P (X * u)| ≤ 2 * C₀ * (1 + u ^ 2) := by
      have hXu : X * u ≤ u := mul_le_of_le_one_left hu0.le hX_le1
      have h1 : (X * u) ^ (3 / 2 : ℝ) ≤ 1 + u ^ 2 := by
        rcases le_or_gt u 1 with hu1 | hu1
        · have hr := Real.rpow_le_rpow (mul_nonneg hX.le hu0.le) (hXu.trans hu1)
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
          rw [Real.one_rpow] at hr; linarith [sq_nonneg u]
        · have hr := (Real.rpow_le_rpow (mul_nonneg hX.le hu0.le) hXu (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num : (3 / 2 : ℝ) ≤ (2 : ℕ)))
          rw [Real.rpow_natCast] at hr; linarith
      nlinarith [hbound (X * u) (mul_nonneg hX.le hu0.le)]
    have hu2_exp : (1 + u ^ 2) * Real.exp (-(1 / 8 : ℝ) * u) ≤ 257 := by
      have h := pow_mul_exp_neg_le hu0.le (c := 1 / 8) (by norm_num) 2
      rw [show (((2 : ℕ) : ℝ) / (1 / 8 : ℝ)) ^ 2 = 256 by norm_num] at h
      have hexp1 : Real.exp (-(1 / 8 : ℝ) * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hu0])
      rw [add_mul, one_mul]; linarith only [h, hexp1]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu0 k))]
    have hwt0 : 0 ≤ Real.exp (-(3 / 4 * u)) * u ^ k :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hu0).le k)
    calc Real.exp (-u) * u ^ k * |P (X * u)| ≤ Real.exp (-u) * u ^ k * (2 * C₀ * (1 + u ^ 2)) :=
          mul_le_mul_of_nonneg_left hP_u (mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg (Set.mem_Ioi.mp hu0).le k))
      _ = 2 * C₀ * (Real.exp (-(3 / 4 * u)) * u ^ k) *
            ((1 + u ^ 2) * Real.exp (-(1 / 8 : ℝ) * u)) * Real.exp (-(1 / 8 : ℝ) * u) := by
          rw [show Real.exp (-u) = Real.exp (-(3 / 4 * u)) * Real.exp (-(1 / 8 : ℝ) * u) *
            Real.exp (-(1 / 8 : ℝ) * u) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
          ring
      _ ≤ 2 * C₀ * (Real.Gamma (k + 1) * Real.exp (-k / 20)) * 257 *
            Real.exp (-(1 / 8 : ℝ) * u) := by gcongr
      _ = Real.Gamma (k + 1) * (514 * C₀ * Real.exp (-k / 20)) *
            Real.exp (-(1 / 8 : ℝ) * u) := by ring
  have hexp8_le : ∫ u in T, Real.exp (-(1 / 8 : ℝ) * u) ≤ 8 := by
    have hsub_t := MeasureTheory.setIntegral_mono_set
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 8 : ℝ) < 0) 0)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (Set.sdiff_subset : T ⊆ Set.Ioi 0))
    rw [integral_exp_mul_Ioi (by norm_num : -(1 / 8 : ℝ) < 0) 0] at hsub_t
    simpa [neg_mul] using hsub_t.trans_eq (by norm_num)
  have hm := mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hexp8_int
    (ae_restrict_of_forall_mem (measurableSet_Ioi.diff measurableSet_Ioc) hpt))
    (inv_nonneg.mpr hGpos.le)
  rw [MeasureTheory.integral_const_mul, Real.norm_eq_abs, mul_assoc (Real.Gamma (k + 1)),
    inv_mul_cancel_left₀ hGpos.ne'] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left hexp8_le (by positivity)).trans_eq (by ring))

private lemma sum_inv_norm_int3_le {R : ℝ} (hR : 1 ≤ R) :
    ∑ m ∈ (AnalyticNumberTheory.intThreeBox R).filter (fun m ↦ m ≠ 0 ∧ ‖intVec m‖ ≤ R),
      ‖intVec m‖⁻¹ ≤ 250 * R ^ 2 :=
  (Finset.sum_le_sum fun _ hm ↦ by
    obtain ⟨_, hm_ne, hm_le⟩ := Finset.mem_filter.mp hm
    have hm_pos : 0 < ‖intVec _‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_intVec hm_ne)
    exact (by field_simp [hm_pos.ne'] : ‖intVec _‖⁻¹ = ‖intVec _‖ * (‖intVec _‖ ^ 2)⁻¹).le.trans
      (mul_le_mul_of_nonneg_right hm_le (by positivity))).trans
    ((Finset.mul_sum _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_left
      (AnalyticNumberTheory.sum_inv_norm_sq_int3_le R hR) (by linarith)).trans_eq (by ring)))

private lemma gamma_integral_re_mode {X k : ℝ} (hX : 0 < X) (hk : 0 < k) (c_amp : ℂ) (β : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k *
      (c_amp * ((Real.sqrt (X * u) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))).re) (Set.Ioi 0) ∧
    (Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ k *
      (c_amp * ((Real.sqrt (X * u) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))).re) =
    (c_amp * (((Real.Gamma (k + 1))⁻¹ : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-u) * u ^ k * Real.sqrt (X * u) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ)))).re := by
  let gC : ℝ → ℂ := fun u ↦ ((Real.exp (-u) * u ^ k * Real.sqrt (X * u) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))
  have hgC_int : IntegrableOn gC (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (k + 1 / 2)) (Set.Ioi 0) := by
      simpa [add_sub_cancel_right] using
        Real.GammaIntegral_convergent (s := k + 1 / 2 + 1) (by linarith)
    refine (hbase.const_mul (Real.sqrt X)).mono' (ContinuousOn.aestronglyMeasurable
      (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (((Real.continuous_exp.comp
        continuous_neg).continuousOn.mul (continuousOn_id.rpow_const fun _ hu ↦
          Or.inl (Set.mem_Ioi.mp hu).ne')).mul
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn))
      (by fun_prop)) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp only [gC]; rw [norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.sqrt_mul hX.le, Real.sqrt_eq_rpow u,
      abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le k))
        (mul_nonneg (Real.sqrt_nonneg X) (Real.rpow_nonneg hu.le _))),
      show Real.exp (-u) * u ^ k * (Real.sqrt X * u ^ (1 / 2 : ℝ)) =
        Real.sqrt X * (Real.exp (-u) * (u ^ k * u ^ (1 / 2 : ℝ))) by ring, ← Real.rpow_add hu]
  have hfn_eq : (fun u : ℝ ↦ Real.exp (-u) * u ^ k *
      (c_amp * ((Real.sqrt (X * u) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))).re) =
      fun u ↦ (c_amp * gC u).re := by
    ext u; rw [show c_amp * gC u = ((Real.exp (-u) * u ^ k : ℝ) : ℂ) *
      (c_amp * ((Real.sqrt (X * u) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))) by dsimp only [gC]; push_cast; ring,
      Complex.re_ofReal_mul]
  rw [hfn_eq]; refine ⟨Complex.reCLM.integrable_comp (hgC_int.const_mul c_amp), ?_⟩
  change (Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioi 0, Complex.reCLM (c_amp * gC u)) = _
  rw [Complex.reCLM.integral_comp_comm (hgC_int.const_mul c_amp), MeasureTheory.integral_const_mul]
  let Ig : ℂ := ∫ u in Set.Ioi (0 : ℝ), gC u
  change (Real.Gamma (k + 1))⁻¹ * (c_amp * Ig).re = (c_amp * (((Real.Gamma (k + 1))⁻¹ : ℂ) * Ig)).re
  rw [← Complex.re_ofReal_mul, Complex.ofReal_inv]; congr 1; ring

private noncomputable def intBall (B : ℝ) : Finset (Fin 3 → ℤ) :=
  (AnalyticNumberTheory.intThreeBox B).filter (fun m ↦ m ≠ 0 ∧ ‖intVec m‖ ≤ B)

private lemma intBall_subset_intBall {A B : ℝ} (hAB : A ≤ B) : intBall A ⊆ intBall B := fun _ hm ↦
  let ⟨_, hne, hle⟩ := Finset.mem_filter.mp hm
  Finset.mem_filter.mpr ⟨AnalyticNumberTheory.mem_intThreeBox_of_norm_le (hle.trans hAB), hne,
    hle.trans hAB⟩

private lemma lt_norm_of_notMem_intBall {m : Fin 3 → ℤ} (hm0 : m ≠ 0) {B : ℝ}
    (hm : m ∉ intBall B) : B < ‖intVec m‖ := by
  by_contra hle; push Not at hle
  exact hm (Finset.mem_filter.mpr ⟨AnalyticNumberTheory.mem_intThreeBox_of_norm_le hle, hm0, hle⟩)

private lemma sum_subtype_intBall {M : Type*} [AddCommMonoid M] (B : ℝ)
    (f : (Fin 3 → ℤ) → M) :
    ∑ m ∈ (intBall B).subtype (fun m ↦ m ≠ 0), f m.1 = ∑ m ∈ intBall B, f m :=
  Finset.sum_bij (fun m _ ↦ m.1) (fun _ hm ↦ Finset.mem_subtype.mp hm)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_filter.mp hm).2.1⟩, Finset.mem_subtype.mpr hm, rfl⟩)
    (fun _ _ ↦ rfl)

private noncomputable def smoothModeTerm (K : ConvexBody E3) (θ : (Fin 3 → ℤ) → ℝ)
    (c : ℂ) (m : Fin 3 → ℤ) (w : ℝ) : ℝ :=
  ((-(Real.sqrt w / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) * c *
    ((θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
      ((Real.sqrt w * K.innerSupportFun (intVec m) : ℝ) : ℂ)))).re

private lemma hlawka_sum_re_collapse (K : ConvexBody E3) (θ : (Fin 3 → ℤ) → ℝ)
    {ψ : E3 → ℝ} (hψ_even : ∀ y, ψ (-y) = ψ y) (B ρ δ : ℝ) :
    (∑ m ∈ intBall B,
      ((-(ρ / (4 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) *
        ((θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
            ((ρ * K.innerSupportFun (intVec m) : ℝ) : ℂ)) +
         (θ (-m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            ((ρ * K.innerSupportFun (intVec (-m)) : ℝ) : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • intVec m)).re) =
    ∑ m ∈ intBall B,
      ((-(ρ / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) *
        (θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
          ((ρ * K.innerSupportFun (intVec m) : ℝ) : ℂ)) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • intVec m)).re := by
  let ψC : E3 → ℂ := fun y ↦ (ψ y : ℂ)
  let halfT : (Fin 3 → ℤ) → ℂ := fun m ↦ (1 / 2 : ℂ) *
    ((-(ρ / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) * (θ m : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((ρ * K.innerSupportFun (intVec m) : ℝ) : ℂ)) *
      𝓕 ψC (δ • intVec m))
  have hvm_neg : ∀ m : Fin 3 → ℤ, intVec (-m) = -intVec m := fun m ↦ by
    change WithLp.toLp 2 _ = -WithLp.toLp 2 _
    rw [← EuclideanSpace.intPoint_def, EuclideanSpace.intPoint_neg, EuclideanSpace.intPoint_def]
  have hpair : ∀ m : Fin 3 → ℤ,
      ((-(ρ / (4 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) *
        ((θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
            ((ρ * K.innerSupportFun (intVec m) : ℝ) : ℂ)) +
         (θ (-m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            ((ρ * K.innerSupportFun (intVec (-m)) : ℝ) : ℂ))) *
        𝓕 ψC (δ • intVec m)).re = (halfT m).re + (halfT (-m)).re := fun m ↦ by
    have hconj : starRingEnd ℂ (halfT (-m)) =
        (-(ρ / (4 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) * (θ (-m) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((ρ * K.innerSupportFun (intVec (-m)) : ℝ) : ℂ)) * 𝓕 ψC (δ • intVec m) := by
      dsimp only [halfT, ψC]
      rw [show δ • intVec (-m) = -(δ • intVec m) by rw [hvm_neg, smul_neg],
        show ‖intVec (-m)‖ = ‖intVec m‖ by rw [hvm_neg, norm_neg]]
      simp only [map_mul, map_div₀, map_neg, Complex.conj_ofReal, map_one, map_ofNat,
        ← Complex.exp_conj, Complex.conj_I, even_real_fourier_conj_neg hψ_even]
      rw [show Complex.exp (-2 * ↑Real.pi * -Complex.I * ↑(ρ * K.innerSupportFun (intVec (-m)))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(ρ * K.innerSupportFun (intVec (-m)))) by
        congr 1; ring]; push_cast; ring
    rw [← Complex.conj_re (halfT (-m)), hconj, ← Complex.add_re]; congr 1
    dsimp only [halfT]; push_cast; ring
  have hneg_sum : ∑ m ∈ intBall B, (halfT (-m)).re = ∑ m ∈ intBall B, (halfT m).re := by
    refine Finset.sum_equiv (Equiv.neg (Fin 3 → ℤ)) (fun m ↦ ?_) (fun _ _ ↦ rfl)
    simp only [intBall, Finset.mem_filter, Equiv.neg_apply, neg_ne_zero]
    exact ⟨fun ⟨_, hne, hle⟩ ↦ by
        have hle' : ‖intVec (-m)‖ ≤ B := by
          rw [show intVec (-m) = -intVec m from hvm_neg m, norm_neg]; exact hle
        exact ⟨AnalyticNumberTheory.mem_intThreeBox_of_norm_le hle', hne, hle'⟩,
      fun ⟨_, hne, hle⟩ ↦ by
        rw [show intVec (-m) = -intVec m from hvm_neg m, norm_neg] at hle
        exact ⟨AnalyticNumberTheory.mem_intThreeBox_of_norm_le hle, hne, hle⟩⟩
  rw [Finset.sum_congr rfl fun m _ ↦ hpair m, Finset.sum_add_distrib, hneg_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [← Complex.add_re]; congr 1; dsimp only [halfT]; ring

private lemma mollified_ptwise_approx_on_Ioc
    (K : ConvexBody E3) (θ : (Fin 3 → ℤ) → ℝ) {θ_hi C_FT r_in C_40 : ℝ}
    (hθ_hi : 0 < θ_hi) (hθ_abs : ∀ {m : Fin 3 → ℤ}, m ≠ 0 → |θ m| ≤ θ_hi)
    (hCFT_pos : 0 < C_FT)
    (hFT_bd : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ ρ : ℝ, 0 < ρ → 1 ≤ ρ * ‖intVec m‖ →
      ‖(∫ x in ρ • (K : Set E3), Complex.exp (-2 * Real.pi * Complex.I * (⟪x, intVec m⟫_ℝ : ℂ))) -
        (-(ρ / (4 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) *
          ((θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun (intVec m) : ℝ) : ℂ)) +
           (θ (-m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun (intVec (-m)) : ℝ) : ℂ)))‖ ≤ C_FT / ‖intVec m‖ ^ 3)
    {ψ : E3 → ℝ} (hr_in : 0 < r_in) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_int : ∫ y, ψ y = 1) (hψ_even : ∀ y, ψ (-y) = ψ y)
    (hFψ_le1 : ∀ ξ : E3, ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖ ≤ 1)
    (hC40_pos : 0 < C_40)
    (hFψ_40 : ∀ ξ : E3, ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖ ≤ C_40 / (1 + ‖ξ‖) ^ 40)
    {S_m4 S_m35 : ℝ}
    (hsum_m4 : Summable (fun m : {m : Fin 3 → ℤ // m ≠ 0} ↦
      ‖EuclideanSpace.intPoint m.1‖ ^ (-4 : ℝ)))
    (hSm4_eq : S_m4 = ∑' m : {m : Fin 3 → ℤ // m ≠ 0}, ‖EuclideanSpace.intPoint m.1‖ ^ (-4 : ℝ))
    (hsum_m35 : Summable (fun m : {m : Fin 3 → ℤ // m ≠ 0} ↦
      ‖EuclideanSpace.intPoint m.1‖ ^ (-(7 / 2 : ℝ))))
    (hSm35_eq : S_m35 = ∑' m : {m : Fin 3 → ℤ // m ≠ 0},
      ‖EuclideanSpace.intPoint m.1‖ ^ (-(7 / 2 : ℝ)))
    {t : ℝ} (ht16 : 16 ≤ t) (ht_rin : 4 / r_in + 4 ≤ t) (hlogt_pos : 0 < Real.log t)
    {τ : ℝ} (hτ : |τ| = 1) {u : ℝ}
    (hu : u ∈ Set.Ioc (t ^ 2 * Real.log t / 2) (8 * (t ^ 2 * Real.log t))) :
    let X := (Real.log t)⁻¹; let δ := t ^ (-(5 / 4 : ℝ))
    let ρ := Real.sqrt (X * u) + τ * (δ / r_in)
    let V_K := (MeasureTheory.volume (K : Set E3)).toReal
    |((∑' n : Fin 3 → ℤ,
          (((ρ • (K : Set E3)).indicator (fun _ ↦ (1 : ℝ))) ⋆
            (fun y ↦ δ⁻¹ ^ 3 * ψ (δ⁻¹ • y))) (intVec n)) - V_K * (Real.sqrt (X * u)) ^ 3) -
      ∑ m ∈ intBall (t ^ (3 / 2 : ℝ)), smoothModeTerm K θ
        (𝓕 (fun y ↦ (ψ y : ℂ)) (δ • intVec m) * Complex.exp (-2 * Real.pi * Complex.I *
          ((τ * (δ / r_in) * K.innerSupportFun (intVec m) : ℝ) : ℂ))) m (X * u)| ≤
      (37 * V_K / r_in + 64 * V_K * C_40 * S_m4 + C_FT * S_m35 + 50 * θ_hi / r_in + 1) *
        t ^ (3 / 4 : ℝ) := by
  intro X δ ρ V_K
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hX_pos : 0 < X := inv_pos.mpr hlogt_pos
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos ht_pos _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  have hVK_nn : 0 ≤ V_K := by positivity
  have hXk : X * (t ^ 2 * Real.log t) = t ^ 2 := by dsimp only [X]; field_simp [hlogt_pos.ne']
  have hXu_lo : t ^ 2 / 2 < X * u :=
    (by rw [← mul_div_assoc, hXk] : t ^ 2 / 2 = X * (t ^ 2 * Real.log t / 2)).trans_lt
      (mul_lt_mul_of_pos_left hu.1 hX_pos)
  have hXu_hi : X * u ≤ 8 * t ^ 2 :=
    (mul_le_mul_of_nonneg_left hu.2 hX_pos.le).trans_eq (by rw [mul_left_comm, hXk])
  have hsqXu_lo : t / 2 ≤ Real.sqrt (X * u) :=
    (Real.sqrt_sq (by positivity : 0 ≤ t / 2)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hsqXu_hi : Real.sqrt (X * u) ≤ 3 * t :=
    (Real.sqrt_le_sqrt (by nlinarith : X * u ≤ (3 * t) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have h1_rin : 1 / r_in < t / 4 := (by ring : 1 / r_in = (4 / r_in) / 4).trans_lt
    (div_lt_div_of_pos_right (by linarith only [ht_rin]) (by norm_num))
  have hδr_lt : δ / r_in < t / 4 := (div_le_div_of_nonneg_right hδ_le1 hr_in.le).trans_lt h1_rin
  have hτ_δr : |τ * (δ / r_in)| = δ / r_in := by
    rw [abs_mul, hτ, one_mul, abs_of_pos (div_pos hδ_pos hr_in)]
  have hρ_lo : t / 4 ≤ ρ := by have h := (abs_le.mp hτ_δr.le).1; dsimp only [ρ]; linarith
  have hρ_hi : ρ ≤ 4 * t := by have h := (abs_le.mp hτ_δr.le).2; dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have hsum_ρ : Summable (fun m : {m : Fin 3 → ℤ // m ≠ 0} ↦
      ‖(∫ x in ρ • (K : Set E3),
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, intVec m.1⟫_ℝ : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • intVec m.1)‖) := by
    simpa only [EuclideanSpace.intPoint_def] using
      summable_norm_fourier_mollified_convexBody K hψ_cd hψ_supp hδ_pos ρ
  have hpoiss_ρ : (((∑' n : Fin 3 → ℤ,
          (((ρ • (K : Set E3)).indicator (fun _ ↦ (1 : ℝ))) ⋆
            (fun y ↦ δ⁻¹ ^ 3 * ψ (δ⁻¹ • y))) (intVec n)) -
          (MeasureTheory.volume (K : Set E3)).toReal * ρ ^ 3 : ℝ) : ℂ) =
      ∑' m : {m : Fin 3 → ℤ // m ≠ 0},
        (∫ x in ρ • (K : Set E3),
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, intVec m.1⟫_ℝ : ℂ))) *
        𝓕 (fun y ↦ (ψ y : ℂ)) (δ • intVec m.1) := by
    simpa only [EuclideanSpace.intPoint_def] using
      mollified_convexBody_poisson_summation K hψ_cd hψ_supp hψ_int hδ_pos hρ_pos
  have hvol_diff : |V_K * ρ ^ 3 - V_K * (Real.sqrt (X * u)) ^ 3| ≤
      (37 * V_K / r_in) * t ^ (3 / 4 : ℝ) := by
    have hcube : |ρ ^ 3 - (Real.sqrt (X * u)) ^ 3| ≤ 37 * t ^ 2 * (δ / r_in) := by
      rw [show ρ ^ 3 - (Real.sqrt (X * u)) ^ 3 = (ρ - Real.sqrt (X * u)) *
        (ρ ^ 2 + ρ * Real.sqrt (X * u) + (Real.sqrt (X * u)) ^ 2) by ring, abs_mul,
        show ρ - Real.sqrt (X * u) = τ * (δ / r_in) by dsimp only [ρ]; ring, hτ_δr,
        abs_of_nonneg (by positivity)]
      have hq : ρ ^ 2 + ρ * Real.sqrt (X * u) + (Real.sqrt (X * u)) ^ 2 ≤ 37 * t ^ 2 := by
        nlinarith [hρ_pos, hρ_hi, Real.sqrt_nonneg (X * u), hsqXu_hi]
      nlinarith [div_pos hδ_pos hr_in]
    have ht2δ : t ^ 2 * δ = t ^ (3 / 4 : ℝ) := by
      dsimp only [δ]; rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; norm_num
    rw [← mul_sub, abs_mul, abs_of_nonneg hVK_nn]
    exact (mul_le_mul_of_nonneg_left hcube hVK_nn).trans_eq (by rw [← ht2δ]; ring)
  set R_cut : ℝ := t ^ (3 / 2 : ℝ); have hRcut_ge1 : 1 ≤ R_cut := Real.one_le_rpow ht1 (by norm_num)
  let ψC : E3 → ℂ := fun y ↦ (ψ y : ℂ)
  let dualTerm : (Fin 3 → ℤ) → ℂ := fun m ↦
    (∫ x in ρ • (K : Set E3), Complex.exp (-2 * Real.pi * Complex.I * (⟪x, intVec m⟫_ℝ : ℂ))) *
    𝓕 ψC (δ • intVec m)
  let S_cut := intBall R_cut
  let S_cut_sub : Finset {m : Fin 3 → ℤ // m ≠ 0} := S_cut.subtype (fun m ↦ m ≠ 0)
  have hsplit_cut := hsum_ρ.of_norm.sum_add_tsum_subtype_compl S_cut_sub
  have hsum_sub_eq := sum_subtype_intBall R_cut dualTerm
  have htail_ultra : ‖∑' m : {m : {m : Fin 3 → ℤ // m ≠ 0} // m ∉ S_cut_sub},
      dualTerm m.1.1‖ ≤ 64 * V_K * C_40 * S_m4 := by
    have hFT_triv : ∀ m : Fin 3 → ℤ, ‖∫ x in ρ • (K : Set E3),
        Complex.exp (-2 * Real.pi * Complex.I * (⟪x, intVec m⟫_ℝ : ℂ))‖ ≤ 64 * V_K * t ^ 3 :=
      fun _ ↦ (norm_setIntegral_le_of_norm_le_const (K.isCompact.smul ρ).measure_lt_top
        fun _ _ ↦ (norm_cexp_neg_two_pi_I _).le).trans (by
          rw [one_mul, volume_real_smul_convexBody K hρ_pos]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_hi 3)
            hVK_nn).trans_eq (by ring))
    have hterm_le : ∀ m : {m : {m : Fin 3 → ℤ // m ≠ 0} // m ∉ S_cut_sub},
        ‖dualTerm m.1.1‖ ≤ 64 * V_K * C_40 * ‖EuclideanSpace.intPoint m.1.1‖ ^ (-4 : ℝ) :=
      fun m ↦ by
        have hm_gt : R_cut < ‖intVec m.1.1‖ :=
          lt_norm_of_notMem_intBall m.1.2 (fun h ↦ m.2 (Finset.mem_subtype.mpr h))
        set nm := ‖intVec m.1.1‖; have hnm_pos : 0 < nm := lt_of_lt_of_le (by positivity) hm_gt.le
        have hψ_bd : ‖𝓕 ψC (δ • intVec m.1.1)‖ ≤ C_40 * (δ * nm) ^ (-40 : ℝ) := by
          have h1 := hFψ_40 (δ • intVec m.1.1)
          rw [norm_smul, Real.norm_of_nonneg hδ_pos.le] at h1
          exact h1.trans ((div_le_div_of_nonneg_left hC40_pos.le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith : δ * nm ≤ 1 + δ * nm) 40)).trans_eq
            (by rw [div_eq_mul_inv, ← Real.rpow_natCast,
              ← Real.rpow_neg (by positivity)]; norm_num))
        have hexp_calc : t ^ 3 * (δ * nm) ^ (-40 : ℝ) ≤ nm ^ (-4 : ℝ) := by
          rw [Real.mul_rpow hδ_pos.le hnm_pos.le, show nm ^ (-40 : ℝ) =
            nm ^ (-36 : ℝ) * nm ^ (-4 : ℝ) by rw [← Real.rpow_add hnm_pos]; norm_num]
          have hδ40 : δ ^ (-40 : ℝ) = t ^ (50 : ℝ) := by
            dsimp only [δ]; rw [← Real.rpow_mul ht_pos.le]; norm_num
          have hnm36 : nm ^ (-36 : ℝ) ≤ t ^ (-54 : ℝ) := by
            have h := Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt.le
              (by norm_num : (-36 : ℝ) ≤ 0)
            dsimp only [R_cut] at h
            rwa [← Real.rpow_mul ht_pos.le, show (3 / 2 : ℝ) * -36 = -54 by norm_num] at h
          have ht_le1 : t ^ 3 * t ^ (50 : ℝ) * t ^ (-54 : ℝ) ≤ 1 := by
            rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
          exact ((by rw [hδ40]; ring : t ^ 3 * (δ ^ (-40 : ℝ) * (nm ^ (-36 : ℝ) * nm ^ (-4 : ℝ))) =
            (t ^ 3 * t ^ (50 : ℝ) * nm ^ (-36 : ℝ)) * nm ^ (-4 : ℝ)).le.trans
            (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hnm36
              (by positivity)).trans ht_le1) (by positivity))).trans_eq (one_mul _)
        dsimp only [dualTerm]; rw [norm_mul, EuclideanSpace.intPoint_def]
        exact (mul_le_mul (hFT_triv m.1.1) hψ_bd (norm_nonneg _) (by positivity)).trans
          (by rw [show 64 * V_K * t ^ 3 * (C_40 * (δ * nm) ^ (-40 : ℝ)) =
            64 * V_K * C_40 * (t ^ 3 * (δ * nm) ^ (-40 : ℝ)) by ring]; gcongr)
    refine (norm_tsum_le_tsum_norm (hsum_ρ.subtype _)).trans ?_
    refine (Summable.tsum_le_tsum hterm_le (hsum_ρ.subtype _)
      ((hsum_m4.subtype _).mul_left (64 * V_K * C_40))).trans ?_
    rw [tsum_mul_left, hSm4_eq]
    exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le _
      {m | m ∉ S_cut_sub} (fun _ ↦ by positivity) hsum_m4) (by positivity)
  let hlawkaTerm : (Fin 3 → ℤ) → ℂ := fun m ↦
    (-(ρ / (4 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) *
      ((θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
          ((ρ * K.innerSupportFun (intVec m) : ℝ) : ℂ)) +
       (θ (-m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          ((ρ * K.innerSupportFun (intVec (-m)) : ℝ) : ℂ))) * 𝓕 ψC (δ • intVec m)
  have hFT_sum_err : ‖∑ m ∈ S_cut, (dualTerm m - hlawkaTerm m)‖ ≤
      C_FT * S_m35 * t ^ (3 / 4 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm_ft : ∀ m ∈ S_cut, ‖dualTerm m - hlawkaTerm m‖ ≤
        C_FT * t ^ (3 / 4 : ℝ) * ‖EuclideanSpace.intPoint m‖ ^ (-(7 / 2 : ℝ)) := fun m hm ↦ by
      obtain ⟨_, hm_ne, hm_le⟩ := Finset.mem_filter.mp hm
      set nm := ‖intVec m‖; have hm1 : 1 ≤ nm := one_le_norm_intVec hm_ne
      have hnm_pos : 0 < nm := by linarith only [hm1]
      dsimp only [dualTerm, hlawkaTerm]; rw [← sub_mul, norm_mul, EuclideanSpace.intPoint_def]
      refine (mul_le_mul (hFT_bd m hm_ne ρ hρ_pos (by nlinarith only [hρ_lo, hm1, ht16]))
        (hFψ_le1 (δ • intVec m)) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_one, div_eq_mul_inv]
      have hpow_split : (nm ^ 3)⁻¹ ≤ t ^ (3 / 4 : ℝ) * nm ^ (-(7 / 2 : ℝ)) := by
        have heq : (nm ^ 3)⁻¹ = nm ^ (1 / 2 : ℝ) * nm ^ (-(7 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast nm 3, ← Real.rpow_neg hnm_pos.le, ← Real.rpow_add hnm_pos]
          norm_num
        have hhalf : nm ^ (1 / 2 : ℝ) ≤ t ^ (3 / 4 : ℝ) :=
          (Real.rpow_le_rpow hnm_pos.le hm_le (by norm_num)).trans_eq
            (by dsimp only [R_cut]; rw [← Real.rpow_mul ht_pos.le]; norm_num)
        rw [heq]; exact mul_le_mul_of_nonneg_right hhalf (by positivity)
      exact (mul_le_mul_of_nonneg_left hpow_split hCFT_pos.le).trans_eq (by ring)
    have hsub_sum : ∑ m ∈ S_cut, ‖EuclideanSpace.intPoint m‖ ^ (-(7 / 2 : ℝ)) ≤ S_m35 := by
      rw [hSm35_eq, ← sum_subtype_intBall R_cut _]
      exact Summable.sum_le_tsum S_cut_sub (fun _ _ ↦ by positivity) hsum_m35
    exact (Finset.sum_le_sum hterm_ft).trans ((Finset.mul_sum _ _ _).symm.le.trans
      ((mul_le_mul_of_nonneg_left hsub_sum (by positivity)).trans_eq (by ring)))
  let hlawkaSingle : (Fin 3 → ℤ) → ℂ := fun m ↦
    (-(ρ / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) * (θ m : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((ρ * K.innerSupportFun (intVec m) : ℝ) : ℂ)) *
      𝓕 ψC (δ • intVec m)
  let c_med : (Fin 3 → ℤ) → ℂ := fun m ↦
    𝓕 ψC (δ • intVec m) * Complex.exp (-2 * Real.pi * Complex.I *
      ((τ * (δ / r_in) * K.innerSupportFun (intVec m) : ℝ) : ℂ))
  have hamp_shift : |∑ m ∈ S_cut,
      ((hlawkaSingle m).re - smoothModeTerm K θ (c_med m) m (X * u))| ≤
      (50 * θ_hi / r_in) * t ^ (3 / 4 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_s : ∀ m ∈ S_cut,
        |((hlawkaSingle m).re - smoothModeTerm K θ (c_med m) m (X * u))| ≤
          (θ_hi / (2 * Real.pi * r_in)) * δ * (‖intVec m‖ ^ 2)⁻¹ := fun m hm ↦ by
      obtain ⟨_, hm_ne, _⟩ := Finset.mem_filter.mp hm
      refine (Complex.abs_re_le_norm (_ - _)).trans ?_
      have heq : hlawkaSingle m -
          (-(Real.sqrt (X * u) / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) * c_med m *
            ((θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              ((Real.sqrt (X * u) * K.innerSupportFun (intVec m) : ℝ) : ℂ))) =
          ((-(ρ / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) -
            (-(Real.sqrt (X * u) / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ)) *
            (c_med m * (θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              ((Real.sqrt (X * u) * K.innerSupportFun (intVec m) : ℝ) : ℂ))) := by
        dsimp only [hlawkaSingle, c_med, ρ]
        rw [show -2 * Real.pi * Complex.I *
            ↑((Real.sqrt (X * u) + τ * (δ / r_in)) * K.innerSupportFun (intVec m)) =
          -2 * Real.pi * Complex.I * ↑(τ * (δ / r_in) * K.innerSupportFun (intVec m)) +
          -2 * Real.pi * Complex.I * ↑(Real.sqrt (X * u) * K.innerSupportFun (intVec m)) by
          push_cast; ring, Complex.exp_add]; ring
      change ‖hlawkaSingle m - _‖ ≤ _; rw [heq, norm_mul]
      have hamp_sub : ‖(-(ρ / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ) -
          (-(Real.sqrt (X * u) / (2 * Real.pi * ‖intVec m‖ ^ 2) : ℝ) : ℂ)‖ =
          (δ / r_in) / (2 * Real.pi * ‖intVec m‖ ^ 2) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs,
          show -(ρ / (2 * Real.pi * ‖intVec m‖ ^ 2)) -
              -(Real.sqrt (X * u) / (2 * Real.pi * ‖intVec m‖ ^ 2)) =
            -(τ * (δ / r_in)) / (2 * Real.pi * ‖intVec m‖ ^ 2) by dsimp only [ρ]; ring,
          abs_div, abs_neg, hτ_δr, abs_of_nonneg (by positivity)]
      have hc_le1 : ‖c_med m‖ ≤ 1 := by
        dsimp only [c_med]; rw [norm_mul, norm_cexp_neg_two_pi_I, mul_one]; exact hFψ_le1 _
      have hph_norm : ‖c_med m * (θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
          ((Real.sqrt (X * u) * K.innerSupportFun (intVec m) : ℝ) : ℂ))‖ ≤ θ_hi := by
        rw [norm_mul, norm_mul, norm_cexp_neg_two_pi_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hc_le1 (hθ_abs hm_ne) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [hamp_sub]; exact (mul_le_mul_of_nonneg_left hph_norm (by positivity)).trans_eq (by ring)
    have hδRcut : δ * R_cut ≤ t ^ (3 / 4 : ℝ) := by
      dsimp only [δ, R_cut]; rw [← Real.rpow_add ht_pos]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have hθ_fifth : θ_hi / (2 * Real.pi) ≤ θ_hi / 5 :=
      div_le_div_of_nonneg_left hθ_hi.le (by norm_num) (by linarith [Real.pi_gt_three])
    calc ∑ m ∈ S_cut, |((hlawkaSingle m).re - smoothModeTerm K θ (c_med m) m (X * u))|
        ≤ (θ_hi / (2 * Real.pi * r_in)) * δ * (250 * R_cut) :=
          (Finset.sum_le_sum hterm_s).trans ((Finset.mul_sum _ _ _).symm.le.trans
            (mul_le_mul_of_nonneg_left
              (AnalyticNumberTheory.sum_inv_norm_sq_int3_le R_cut hRcut_ge1) (by positivity)))
      _ = (250 / r_in) * (θ_hi / (2 * Real.pi)) * (δ * R_cut) := by ring
      _ ≤ (250 / r_in) * (θ_hi / 5) * t ^ (3 / 4 : ℝ) := by gcongr
      _ = (50 * θ_hi / r_in) * t ^ (3 / 4 : ℝ) := by ring
  have hpoiss_re : (∑' n : Fin 3 → ℤ,
      (((ρ • (K : Set E3)).indicator (fun _ ↦ (1 : ℝ))) ⋆
        (fun y ↦ δ⁻¹ ^ 3 * ψ (δ⁻¹ • y))) (intVec n)) -
      V_K * ρ ^ 3 = (∑' m : {m : Fin 3 → ℤ // m ≠ 0}, dualTerm m.1).re := by
    have h := congrArg Complex.re hpoiss_ρ; rwa [Complex.ofReal_re] at h
  have hsplit_re : (∑' m : {m : Fin 3 → ℤ // m ≠ 0}, dualTerm m.1).re =
      (∑ m ∈ S_cut, (dualTerm m).re) +
      (∑' m : {m : {m : Fin 3 → ℤ // m ≠ 0} // m ∉ S_cut_sub}, dualTerm m.1.1).re := by
    rw [← hsplit_cut, Complex.add_re, hsum_sub_eq, Complex.re_sum]
  have hhl_col := hlawka_sum_re_collapse K θ hψ_even R_cut ρ δ
  have htot_eq : ((∑' n : Fin 3 → ℤ,
      (((ρ • (K : Set E3)).indicator (fun _ ↦ (1 : ℝ))) ⋆
        (fun y ↦ δ⁻¹ ^ 3 * ψ (δ⁻¹ • y))) (intVec n)) -
      V_K * (Real.sqrt (X * u)) ^ 3) -
      ∑ m ∈ S_cut, smoothModeTerm K θ (c_med m) m (X * u) =
      (V_K * ρ ^ 3 - V_K * (Real.sqrt (X * u)) ^ 3) +
      (∑' m : {m : {m : Fin 3 → ℤ // m ≠ 0} // m ∉ S_cut_sub}, dualTerm m.1.1).re +
      (∑ m ∈ S_cut, (dualTerm m - hlawkaTerm m)).re +
      (∑ m ∈ S_cut, ((hlawkaSingle m).re - smoothModeTerm K θ (c_med m) m (X * u))) := by
    have hre_sub : (∑ m ∈ S_cut, (dualTerm m - hlawkaTerm m)).re =
        (∑ m ∈ S_cut, (dualTerm m).re) - (∑ m ∈ S_cut, (hlawkaTerm m).re) := by
      simp_rw [Complex.re_sum, Complex.sub_re, Finset.sum_sub_distrib]
    rw [hre_sub, Finset.sum_sub_distrib]
    dsimp only [S_cut, hlawkaTerm, hlawkaSingle, ψC] at hsplit_re hre_sub hhl_col ⊢
    linarith only [hpoiss_re, hsplit_re, hhl_col]
  rw [htot_eq]
  have hre1 := (Complex.abs_re_le_norm _).trans htail_ultra
  have hre2 := (Complex.abs_re_le_norm _).trans hFT_sum_err
  have ht34_ge1 : 1 ≤ t ^ (3 / 4 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  have hSm4_nn : 0 ≤ S_m4 := by rw [hSm4_eq]; exact tsum_nonneg fun _ ↦ by positivity
  refine ((((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl))).trans ?_
  have hm_nn := mul_nonneg (mul_nonneg hVK_nn hC40_pos.le) hSm4_nn
  nlinarith only [hvol_diff, hre1, hre2, hamp_shift, ht34_ge1, hm_nn]

private lemma gamma_osc_sqrt_X_pull {X k : ℝ} (hX : 0 < X) (β : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u) * u ^ k * Real.sqrt (X * u) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))) =
      ((Real.sqrt X : ℝ) : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
        ((Real.exp (-u) * u ^ k * Real.sqrt u : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ)) := by
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [Real.sqrt_mul hX.le u]; push_cast; ring

private noncomputable def nowakOscInt (t β : ℝ) : ℂ :=
  ((Real.Gamma (t ^ 2 * Real.log t + 1))⁻¹ : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
    ((Real.exp (-u) * u ^ (t ^ 2 * Real.log t) * Real.sqrt ((Real.log t)⁻¹ * u) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt u : ℂ))

private lemma nowak_gamma_saddle_low :
    ∃ C₁ > 0, ∃ t₁ ≥ Real.exp 2, ∀ t : ℝ, t₁ ≤ t → ∀ β : ℝ,
      ‖nowakOscInt t β - ((t * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt (t ^ 2 * Real.log t) : ℂ))‖ ≤
        C₁ * (1 + |β|) / Real.sqrt (Real.log t) := by
  obtain ⟨C, hC_pos, hC⟩ := gamma_oscillatory_saddle_approx
  refine ⟨C, hC_pos, Real.exp 2, le_rfl, fun t ht β ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht
  have hlogt : 2 ≤ Real.log t := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) ht
  have hlogt_pos : 0 < Real.log t := by linarith
  set k := t ^ 2 * Real.log t; set X := (Real.log t)⁻¹; have hX_pos : 0 < X := inv_pos.mpr hlogt_pos
  have hsk : Real.sqrt X * Real.sqrt k = t := by
    dsimp only [X, k]; rw [Real.sqrt_inv, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
    field_simp [(Real.sqrt_pos.mpr hlogt_pos).ne']
  dsimp only [nowakOscInt]
  have ht_sk : ((t * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) =
      ((Real.sqrt X : ℝ) : ℂ) * ((Real.sqrt k * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) := by
    rw [← hsk]; push_cast; ring
  rw [gamma_osc_sqrt_X_pull hX_pos β, ht_sk, mul_assoc ((Real.sqrt X : ℝ) : ℂ),
    mul_left_comm ((Real.Gamma (k + 1))⁻¹ : ℂ), ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hX_pos)]
  refine (mul_le_mul_of_nonneg_left (hC (mul_pos (sq_pos_of_pos ht_pos) hlogt_pos) β)
    (Real.sqrt_nonneg X)).trans ?_
  rw [show Real.sqrt X * C = C / Real.sqrt (Real.log t) by
    dsimp only [X]; rw [Real.sqrt_inv]; ring]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hC_pos.le (by linarith [abs_nonneg β]))
    (Real.sqrt_nonneg _)

private lemma nowak_gamma_saddle_med (ε₀ : ℝ) (hε₀ : ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 8))
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C₂ > 0, ∃ t₂ ≥ Real.exp 2, ∀ t : ℝ, t₂ ≤ t → ∀ β : ℝ, c₀ * t ^ ε₀ ≤ |β| →
      ‖nowakOscInt t β‖ ≤ C₂ * t ^ (-2 : ℝ) := by
  obtain ⟨hε₀_pos, hε₀_le⟩ := hε₀
  let N := Nat.ceil (8 / ε₀) + 4; let m_tail := Nat.ceil (8 / ε₀)
  obtain ⟨C_N, hCN_pos, hdecay⟩ := gamma_oscillatory_nonstationary_decay N
  set C_tail_exp := ((m_tail : ℝ) / (1 / 4 : ℝ)) ^ m_tail
  refine ⟨C_N * (1 / c₀ ^ N + C_tail_exp), by positivity, max (Real.exp 2) 16, le_max_left _ _,
    fun t ht β hβ ↦ ?_⟩
  have ht_exp2 : Real.exp 2 ≤ t := (le_max_left _ _).trans ht
  have ht16 : (16 : ℝ) ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlogt : 2 ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) ht_exp2
  have hlogt_pos : 0 < Real.log t := by linarith
  set k := t ^ 2 * Real.log t; set X := (Real.log t)⁻¹; set L := t ^ (ε₀ / 2)
  have hX_pos : 0 < X := inv_pos.mpr hlogt_pos
  have hsk : Real.sqrt k = t * Real.sqrt (Real.log t) := by
    dsimp only [k]; rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
  have hLk : 2 * L ≤ Real.sqrt k / 2 := by
    have hL_le : L ≤ t ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have h16 : (4 : ℝ) ≤ t ^ (15 / 16 : ℝ) :=
      ((show (4 : ℝ) ≤ (16 : ℝ) ^ (1 / 2 : ℝ) by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 15 / 16)))
      |>.trans (Real.rpow_le_rpow (by norm_num) ht16 (by norm_num))
    have h1 := mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg ht_pos.le (1 / 16 : ℝ))
    rw [← Real.rpow_add ht_pos, show (1 / 16 : ℝ) + 15 / 16 = 1 by norm_num, Real.rpow_one] at h1
    have hsq_ge1 : 1 ≤ Real.sqrt (Real.log t) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [hsk]; nlinarith
  have hL2 : L ^ 2 = t ^ ε₀ := by
    dsimp only [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
  have hterm1 : L ^ (N + 1) / |β| ^ N ≤ (1 / c₀ ^ N) * t ^ (-3 : ℝ) := by
    have hβ_pow : c₀ ^ N * L ^ (2 * N) ≤ |β| ^ N := by
      rw [pow_mul, hL2, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hβ N
    have hpow_t : L ^ (N + 1) / L ^ (2 * N) ≤ t ^ (-3 : ℝ) := by
      have hN_gt : 8 / ε₀ + 3 ≤ (N : ℝ) := by
        dsimp only [N]; push_cast; linarith [Nat.le_ceil (8 / ε₀)]
      have hN_sub : 6 / ε₀ ≤ (N : ℝ) - 1 := by
        linarith only [hN_gt, div_le_div_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 8) hε₀_pos.le]
      have hm := mul_le_mul_of_nonneg_left hN_sub (by positivity : 0 ≤ ε₀ / 2)
      have h3eq : ε₀ / 2 * (6 / ε₀) = 3 := by field_simp [hε₀_pos.ne']; ring
      have hdiv : L ^ (N + 1) / L ^ (2 * N) = t ^ ((ε₀ / 2) * (1 - (N : ℝ))) := by
        dsimp only [L]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_mul ht_pos.le, ← Real.rpow_sub ht_pos]; congr 1; push_cast; ring
      rw [hdiv]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by
        nlinarith only [hm, h3eq, show ε₀ / 2 * (1 - (N : ℝ)) = -(ε₀ / 2 * ((N : ℝ) - 1)) by ring])
    calc L ^ (N + 1) / |β| ^ N ≤ L ^ (N + 1) / (c₀ ^ N * L ^ (2 * N)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hβ_pow
      _ = (1 / c₀ ^ N) * (L ^ (N + 1) / L ^ (2 * N)) := by ring
      _ ≤ (1 / c₀ ^ N) * t ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hpow_t (by positivity)
  have hterm2 : Real.exp (-L ^ 2 / 4) ≤ C_tail_exp * t ^ (-3 : ℝ) := by
    have hpow_ge : t ^ (3 : ℝ) ≤ (L ^ 2) ^ m_tail := by
      rw [hL2, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
      have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil (8 / ε₀)) hε₀_pos.le
      rw [mul_div_cancel₀ _ hε₀_pos.ne'] at hm; linarith
    have h1 := pow_mul_exp_neg_le (sq_nonneg L) (c := 1 / 4) (by norm_num) m_tail
    rw [show -(1 / 4 : ℝ) * L ^ 2 = -L ^ 2 / 4 by ring] at h1
    have h2 := (mul_le_mul_of_nonneg_right hpow_ge (Real.exp_pos _).le).trans h1
    exact ((inv_mul_cancel_left₀ (by positivity : t ^ (3 : ℝ) ≠ 0) _).symm.trans_le
      (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
      (by rw [Real.rpow_neg ht_pos.le, mul_comm])
  have hXsk : Real.sqrt X * Real.sqrt k = t := by
    dsimp only [X]; rw [hsk, Real.sqrt_inv]; field_simp [(Real.sqrt_pos.mpr hlogt_pos).ne']
  have ht_m2 : t * t ^ (-3 : ℝ) = t ^ (-2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht_pos]; norm_num
  dsimp only [nowakOscInt]
  rw [gamma_osc_sqrt_X_pull hX_pos β, ← mul_left_comm, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hX_pos)]
  calc Real.sqrt X * ‖((Real.Gamma (k + 1))⁻¹ : ℂ) * _‖
      ≤ Real.sqrt X * (C_N * Real.sqrt k * (L ^ (N + 1) / |β| ^ N + Real.exp (-L ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left (hdecay (mul_pos (sq_pos_of_pos ht_pos) hlogt_pos)
          (Real.one_le_rpow ht1 (by positivity)) hLk
          (abs_pos.mp (lt_of_lt_of_le (by positivity) hβ))) (Real.sqrt_nonneg X)
    _ = C_N * t * (L ^ (N + 1) / |β| ^ N + Real.exp (-L ^ 2 / 4)) := by rw [← hXsk]; ring
    _ ≤ C_N * t * ((1 / c₀ ^ N + C_tail_exp) * t ^ (-3 : ℝ)) := by gcongr; linarith
    _ = C_N * (1 / c₀ ^ N + C_tail_exp) * t ^ (-2 : ℝ) := by rw [← ht_m2]; ring

private lemma p_fsmooth_continuous (K : ConvexBody E3) (θ : (Fin 3 → ℤ) → ℝ)
    (c : (Fin 3 → ℤ) → ℂ) (B : ℝ) :
    Continuous (fun w ↦ ∑ m ∈ intBall B, smoothModeTerm K θ (c m) m w) := by
  classical
  induction (intBall B) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert _ _ hm ih =>
    simp_rw [Finset.sum_insert hm]; refine Continuous.add ?_ ih; unfold smoothModeTerm; fun_prop

private lemma p_fsmooth_rpow_le (K : ConvexBody E3) (θ : (Fin 3 → ℤ) → ℝ)
    {θ_hi B : ℝ} (hθ_hi : 0 < θ_hi) (hθ_abs : ∀ {m : Fin 3 → ℤ}, m ≠ 0 → |θ m| ≤ θ_hi)
    (hB : 1 ≤ B) {c : (Fin 3 → ℤ) → ℂ} (hc : ∀ m, ‖c m‖ ≤ 1) {w : ℝ} (hw : 0 ≤ w) :
    |∑ m ∈ intBall B, smoothModeTerm K θ (c m) m w| ≤
      (50 * θ_hi * B + 1) * (1 + w ^ (3 / 2 : ℝ)) := by
  have hθ_fifth : θ_hi / (2 * Real.pi) ≤ θ_hi / 5 :=
    div_le_div_of_nonneg_left hθ_hi.le (by norm_num) (by linarith [Real.pi_gt_three])
  have hsq_le : Real.sqrt w ≤ 1 + w ^ (3 / 2 : ℝ) := by
    rcases le_or_gt w 1 with hw1 | hw1
    · linarith only [Real.sqrt_le_one.mpr hw1, Real.rpow_nonneg hw (3 / 2 : ℝ)]
    · have hs2 : Real.sqrt w ≤ w ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hw1.le (by norm_num)
      linarith only [hs2]
  have hterm_bd : ∀ m ∈ intBall B, |smoothModeTerm K θ (c m) m w| ≤
      (θ_hi / (2 * Real.pi)) * (‖intVec m‖ ^ 2)⁻¹ * (1 + w ^ (3 / 2 : ℝ)) := fun m hm ↦ by
    obtain ⟨_, hm_ne, _⟩ := Finset.mem_filter.mp hm
    have hnm0 : ‖intVec m‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_norm_intVec hm_ne)).ne'
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul (_ * c m), norm_mul _ (c m), norm_mul (θ m : ℂ), norm_cexp_neg_two_pi_I,
      mul_one, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (Real.sqrt_nonneg w), abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hsq_le (by positivity)) (hc m)
      (norm_nonneg _) (by positivity)) (hθ_abs hm_ne) (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [Real.pi_pos.ne', hnm0])
  have hcoeff : (θ_hi / (2 * Real.pi)) * (∑ m ∈ intBall B, (‖intVec m‖ ^ 2)⁻¹) ≤
      50 * θ_hi * B + 1 := by
    have hm := mul_le_mul hθ_fifth (AnalyticNumberTheory.sum_inv_norm_sq_int3_le B hB)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    change θ_hi / (2 * Real.pi) * (∑ m ∈ intBall B, (‖intVec m‖ ^ 2)⁻¹) ≤ θ_hi / 5 * (250 * B)
      at hm
    linarith only [hm.trans_eq (by ring : θ_hi / 5 * (250 * B) = 50 * θ_hi * B)]
  calc |∑ m ∈ intBall B, smoothModeTerm K θ (c m) m w|
      ≤ ∑ m ∈ intBall B, (θ_hi / (2 * Real.pi)) * (‖intVec m‖ ^ 2)⁻¹ * (1 + w ^ (3 / 2 : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_bd)
    _ = ((θ_hi / (2 * Real.pi)) * ∑ m ∈ intBall B, (‖intVec m‖ ^ 2)⁻¹) *
          (1 + w ^ (3 / 2 : ℝ)) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (50 * θ_hi * B + 1) * (1 + w ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)

private lemma fsmooth_eval_bound
    (K : ConvexBody E3) (θ : (Fin 3 → ℤ) → ℝ) {r_in a_H b_H θ_hi C_sad1 C_sad2 ε ε₀ t : ℝ}
    (hr_in : 0 < r_in) (ha_H : 0 < a_H) (hb_H : 0 < b_H)
    (hH_bounds : ∀ u : E3, a_H * ‖u‖ ≤ K.innerSupportFun u ∧ K.innerSupportFun u ≤ b_H * ‖u‖)
    (hθ_hi : 0 < θ_hi) (hθ_abs : ∀ {m : Fin 3 → ℤ}, m ≠ 0 → |θ m| ≤ θ_hi)
    (hCsad1 : 0 < C_sad1) (hCsad2 : 0 < C_sad2)
    (hsad1 : ∀ β : ℝ, ‖nowakOscInt t β - ((t * Real.exp (-β ^ 2 / 8) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β : ℂ) * (Real.sqrt (t ^ 2 * Real.log t) : ℂ))‖ ≤
        C_sad1 * (1 + |β|) / Real.sqrt (Real.log t))
    (hsad2 : ∀ β : ℝ, 2 * Real.pi * a_H * t ^ ε₀ ≤ |β| → ‖nowakOscInt t β‖ ≤ C_sad2 * t ^ (-2 : ℝ))
    (hε : 0 < ε) (hε₀_pos : 0 < ε₀) (hε₀_le8 : ε₀ ≤ 1 / 8) (hε₀_le : ε₀ ≤ ε)
    (hε₀_def : ε₀ = min ε (1 / 8)) (ht16 : 16 ≤ t) (ht_exp2 : Real.exp 2 ≤ t)
    (c_med : ℝ → (Fin 3 → ℤ) → ℂ) (hc_med_le1 : ∀ τ m, ‖c_med τ m‖ ≤ 1)
    (hc_med_sub1 : ∀ {τ : ℝ}, |τ| = 1 → ∀ m : Fin 3 → ℤ,
      ‖c_med τ m - 1‖ ≤ 2 * Real.pi * (1 + b_H / r_in) * t ^ (-(5 / 4 : ℝ)) * ‖intVec m‖)
    {τ : ℝ} (hτ : |τ| = 1) :
    let X := (Real.log t)⁻¹; let k := t ^ 2 * Real.log t
    let R := t ^ ε * Real.sqrt (Real.log t); let R_cut := t ^ (3 / 2 : ℝ)
    let c_H := (1 / 2 : ℝ) * Real.pi ^ 2 * a_H ^ 2
    let H_vec : (Fin 3 → ℤ) → ℝ := fun m ↦ K.innerSupportFun (intVec m)
    let P_Fsmooth : ℝ → ℝ := fun w ↦ ∑ m ∈ intBall R_cut, smoothModeTerm K θ (c_med τ m) m w
    let g_cos : (Fin 3 → ℤ) → ℝ := fun m ↦ θ m / (‖intVec m‖ ^ 2) *
      Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * X * (H_vec m) ^ 2) *
        Real.cos (2 * Real.pi * H_vec m * t)
    let S_target := -(1 / (2 * Real.pi)) * t * ∑ m ∈ intBall R, g_cos m
    let C_int := 82240 * (50 * θ_hi + 1) + 50 * θ_hi * C_sad2 +
      50 * θ_hi * C_sad1 * (1 + 2 * Real.pi * b_H) + 250 * θ_hi * (1 + b_H / r_in) +
      50 * θ_hi * ((3 : ℝ) / c_H) ^ 3 + 1
    |(Real.Gamma (k + 1))⁻¹ *
        (∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k * P_Fsmooth (X * u)) -
      S_target| ≤ C_int * t ^ ((3 / 4 : ℝ) + ε) := by
  intro X k R R_cut c_H H_vec P_Fsmooth g_cos S_target C_int
  let R₀ := t ^ ε₀ * Real.sqrt (Real.log t); set δ : ℝ := t ^ (-(5 / 4 : ℝ))
  have ht_pos : 0 < t := by linarith only [ht16]
  have ht1 : 1 ≤ t := by linarith only [ht16]
  have hlogt : 2 ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) ht_exp2
  have hlogt_pos : 0 < Real.log t := by linarith only [hlogt]
  have hlogt_le_t4 : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos (1 / 4))
    rw [Real.log_rpow ht_pos] at h1; linarith only [h1]
  have ht12_ge4 : (4 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith only [ht16] : (4 : ℝ) ^ 2 ≤ t)
  have hsqlog_le_t12 : Real.sqrt (Real.log t) ≤ t ^ (1 / 2 : ℝ) := by
    have hmul := mul_le_mul hlogt_le_t4 ht12_ge4 (by norm_num) (by positivity)
    rw [mul_assoc, ← Real.rpow_add ht_pos, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num] at hmul
    have ht34_t : t ^ (3 / 4 : ℝ) ≤ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    exact (Real.sqrt_le_sqrt (by linarith only [hmul, ht34_t])).trans_eq (Real.sqrt_eq_rpow t)
  have hX_pos : 0 < X := inv_pos.mpr hlogt_pos
  have hk_pos : 0 < k := mul_pos (sq_pos_of_pos ht_pos) hlogt_pos
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos ht_pos _
  have hcH_pos : 0 < c_H := by dsimp only [c_H]; positivity
  have hsqlog_ge1 : 1 ≤ Real.sqrt (Real.log t) :=
    (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (by linarith only [hlogt]))
  have hR₀_ge1 : 1 ≤ R₀ :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ht1 hε₀_pos.le) hsqlog_ge1
  have hR_ge1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ht1 hε.le) hsqlog_ge1
  have hRcut_ge1 : 1 ≤ R_cut := Real.one_le_rpow ht1 (by norm_num)
  have hR₀_le_Rcut : R₀ ≤ R_cut :=
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1 hε₀_le8) hsqlog_le_t12
      (Real.sqrt_nonneg _) (by positivity)).trans
      (by rw [← Real.rpow_add ht_pos]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
  have ht_target_ge : t ^ (3 / 4 : ℝ) ≤ t ^ ((3 / 4 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hε])
  have ht_target_ge1 : 1 ≤ t ^ ((3 / 4 : ℝ) + ε) :=
    (Real.one_le_rpow ht1 (by norm_num)).trans ht_target_ge
  have h2pi_fifth : (1 : ℝ) / (2 * Real.pi) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  let S_cut := intBall R_cut; let S_low := intBall R₀
  let S_med := S_cut.filter (fun m ↦ R₀ < ‖intVec m‖); let S_R := intBall R
  have hSlow_sub_Scut : S_low ⊆ S_cut := intBall_subset_intBall hR₀_le_Rcut
  have hScut_part : S_cut = S_low ∪ S_med ∧ Disjoint S_low S_med := by
    refine ⟨?_, Finset.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2⟩
    ext m; simp only [Finset.mem_union, S_cut, S_low, S_med, intBall, Finset.mem_filter]
    exact ⟨fun ⟨hb, hne, hle⟩ ↦ (le_or_gt ‖intVec m‖ R₀).elim
        (fun h ↦ Or.inl ⟨AnalyticNumberTheory.mem_intThreeBox_of_norm_le h, hne, h⟩)
        (fun h ↦ Or.inr ⟨⟨hb, hne, hle⟩, h⟩),
      by rintro (hm | ⟨hm, _⟩)
         exacts [Finset.mem_filter.mp (hSlow_sub_Scut (Finset.mem_filter.mpr hm)), hm]⟩
  have htail_F : |(Real.Gamma (k + 1))⁻¹ *
        (∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * P_Fsmooth (X * u)) -
      (Real.Gamma (k + 1))⁻¹ *
        (∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k * P_Fsmooth (X * u))| ≤
      82240 * (50 * θ_hi + 1) := by
    have h1 := gamma_outer_tails_rpow_le (C₀ := 50 * θ_hi * R_cut + 1) (by positivity) ht_exp2
      (p_fsmooth_continuous K θ (c_med τ) R_cut).aestronglyMeasurable.restrict
      (fun _ hw ↦ p_fsmooth_rpow_le K θ hθ_hi hθ_abs hRcut_ge1 (hc_med_le1 τ) hw)
    have hRcut_le_k : R_cut ≤ k :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans
        (by rw [Real.rpow_two]; dsimp only [k]; nlinarith only [hlogt, sq_nonneg t])
    have hk_exp : k * Real.exp (-k / 20) ≤ 20 := by
      have h := pow_mul_exp_neg_le hk_pos.le (c := 1 / 20) (by norm_num) 1
      rwa [pow_one, show -(1 / 20 : ℝ) * k = -k / 20 by ring,
        show ((1 : ℕ) : ℝ) / (1 / 20 : ℝ) = 20 by norm_num, pow_one] at h
    have hC0_le : 50 * θ_hi * R_cut + 1 ≤ (50 * θ_hi + 1) * k := by
      have hk1 : 1 ≤ k := by dsimp only [k]; nlinarith only [ht1, hlogt]
      nlinarith only [hRcut_le_k, hk1, hθ_hi]
    calc |(Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioi 0, _) -
          (Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioc (k / 2) (8 * k), _)|
        ≤ 4112 * ((50 * θ_hi + 1) * k) * Real.exp (-k / 20) :=
          h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC0_le (by norm_num)) (Real.exp_pos _).le)
      _ = 4112 * (50 * θ_hi + 1) * (k * Real.exp (-k / 20)) := by ring
      _ ≤ 82240 * (50 * θ_hi + 1) :=
          (mul_le_mul_of_nonneg_left hk_exp (by positivity)).trans_eq (by ring)
  let oscI : ℝ → ℂ := nowakOscInt t
  let β₁ : (Fin 3 → ℤ) → ℝ := fun m ↦ -2 * Real.pi * Real.sqrt X * H_vec m
  let J : (Fin 3 → ℤ) → ℝ := fun m ↦ (Real.Gamma (k + 1))⁻¹ *
    ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * smoothModeTerm K θ (c_med τ m) m (X * u)
  have hgen_mode : ∀ m : Fin 3 → ℤ,
      IntegrableOn (fun u : ℝ ↦
        Real.exp (-u) * u ^ k * smoothModeTerm K θ (c_med τ m) m (X * u)) (Set.Ioi 0) ∧
      J m = (((-(1 / (2 * Real.pi * ‖intVec m‖ ^ 2)) * θ m : ℝ) : ℂ) * c_med τ m *
        oscI (β₁ m)).re := fun m ↦ by
    set a0 := -(1 / (2 * Real.pi * ‖intVec m‖ ^ 2))
    have hm := gamma_integral_re_mode hX_pos hk_pos (((a0 * θ m : ℝ) : ℂ) * c_med τ m) (β₁ m)
    have heq_on : Set.EqOn
        (fun u : ℝ ↦ Real.exp (-u) * u ^ k * smoothModeTerm K θ (c_med τ m) m (X * u))
        (fun u : ℝ ↦ Real.exp (-u) * u ^ k *
          ((((a0 * θ m : ℝ) : ℂ) * c_med τ m) * ((Real.sqrt (X * u) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (β₁ m : ℂ) * (Real.sqrt u : ℂ))).re) (Set.Ioi 0) := by
      intro u _; dsimp only [smoothModeTerm, a0, β₁, H_vec]; congr 2
      rw [Real.sqrt_mul hX_pos.le u,
        show -2 * Real.pi * Complex.I *
            ↑(Real.sqrt X * Real.sqrt u * K.innerSupportFun (intVec m)) =
          Complex.I * ↑(-2 * Real.pi * Real.sqrt X * K.innerSupportFun (intVec m)) *
            ↑(Real.sqrt u) by push_cast; ring]
      push_cast; ring
    exact ⟨hm.1.congr_fun heq_on.symm measurableSet_Ioi,
      (congrArg ((Real.Gamma (k + 1))⁻¹ * ·)
        (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_on)).trans hm.2⟩
  have hfull_split : (Real.Gamma (k + 1))⁻¹ *
      (∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * P_Fsmooth (X * u)) =
      (∑ m ∈ S_low, J m) + ∑ m ∈ S_med, J m := by
    rw [show (fun u : ℝ ↦ Real.exp (-u) * u ^ k * P_Fsmooth (X * u)) = fun u ↦ ∑ m ∈ S_cut,
          Real.exp (-u) * u ^ k * smoothModeTerm K θ (c_med τ m) m (X * u) by
        ext u; dsimp only [P_Fsmooth]; rw [Finset.mul_sum],
      MeasureTheory.integral_finsetSum _ fun m _ ↦ (hgen_mode m).1, Finset.mul_sum,
      hScut_part.1, Finset.sum_union hScut_part.2]
  have hX_R0 : Real.sqrt X * R₀ = t ^ ε₀ := by
    dsimp only [X, R₀]; rw [Real.sqrt_inv]; field_simp [(Real.sqrt_pos.mpr hlogt_pos).ne']
  have hmed_eval : |∑ m ∈ S_med, J m| ≤ 50 * θ_hi * C_sad2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ S_med, |J m| ≤
        (θ_hi / (2 * Real.pi)) * C_sad2 * t ^ (-2 : ℝ) * (‖intVec m‖ ^ 2)⁻¹ := fun m hm ↦ by
      obtain ⟨hm_cut, hm_gt⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hm_ne, _⟩ := Finset.mem_filter.mp hm_cut
      rw [(hgen_mode m).2]
      have hHm : a_H * R₀ ≤ H_vec m :=
        (mul_le_mul_of_nonneg_left hm_gt.le ha_H.le).trans (hH_bounds (intVec m)).1
      have hβ1_ge : 2 * Real.pi * a_H * t ^ ε₀ ≤ |β₁ m| := by
        rw [show β₁ m = -(2 * Real.pi * Real.sqrt X * H_vec m) by dsimp only [β₁]; ring,
          abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (le_trans (by positivity) hHm))]
        exact (by rw [← hX_R0]; ring :
          2 * Real.pi * a_H * t ^ ε₀ = 2 * Real.pi * Real.sqrt X * (a_H * R₀)).le.trans (by gcongr)
      refine (Complex.abs_re_le_norm _).trans ((norm_mul _ _).le.trans ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hθ_abs hm_ne) (by positivity))
        (hc_med_le1 τ m) (norm_nonneg _) (by positivity))
        (hsad2 (β₁ m) hβ1_ge) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht_m12 : t ^ (-2 : ℝ) * R_cut ≤ 1 := by
      dsimp only [R_cut]; rw [← Real.rpow_add ht_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    calc ∑ m ∈ S_med, |J m|
        ≤ (θ_hi / (2 * Real.pi)) * C_sad2 * t ^ (-2 : ℝ) * (250 * R_cut) :=
          ((Finset.sum_le_sum hterm).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity)).trans
            ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
              (AnalyticNumberTheory.sum_inv_norm_sq_int3_le R_cut hRcut_ge1) (by positivity)))
      _ ≤ (θ_hi / 5) * C_sad2 * t ^ (-2 : ℝ) * (250 * R_cut) := by
          gcongr; linarith [Real.pi_gt_three]
      _ = 50 * θ_hi * C_sad2 * (t ^ (-2 : ℝ) * R_cut) := by ring
      _ ≤ 50 * θ_hi * C_sad2 :=
          (mul_le_mul_of_nonneg_left ht_m12 (by positivity)).trans_eq (mul_one _)
  set S_low_cos : ℝ := -(1 / (2 * Real.pi)) * t * ∑ m ∈ S_low, g_cos m
  have hlow_eval : |(∑ m ∈ S_low, J m) - S_low_cos| ≤
      (50 * θ_hi * C_sad1 * (1 + 2 * Real.pi * b_H) + 250 * θ_hi * (1 + b_H / r_in)) *
        t ^ (3 / 4 : ℝ) := by
    rw [show S_low_cos = ∑ m ∈ S_low, -(1 / (2 * Real.pi)) * t * g_cos m by
      dsimp only [S_low_cos]; rw [Finset.mul_sum], ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsk_X : Real.sqrt X * Real.sqrt k = t := by
      dsimp only [X, k]; rw [Real.sqrt_inv, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
      field_simp [(Real.sqrt_pos.mpr hlogt_pos).ne']
    have hterm : ∀ m ∈ S_low, |J m - (-(1 / (2 * Real.pi)) * t * g_cos m)| ≤
        (θ_hi / (2 * Real.pi)) * C_sad1 * (1 + 2 * Real.pi * b_H) *
          (t ^ ε₀ / Real.sqrt (Real.log t)) * (‖intVec m‖ ^ 2)⁻¹ +
        θ_hi * (1 + b_H / r_in) * t * δ * ‖intVec m‖⁻¹ := fun m hm ↦ by
      obtain ⟨_, hm_ne, hm_le⟩ := Finset.mem_filter.mp hm
      have hnm_pos : 0 < ‖intVec m‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_intVec hm_ne)
      rw [(hgen_mode m).2]
      have hβ1_le : |β₁ m| ≤ 2 * Real.pi * b_H * t ^ ε₀ := by
        have hHm : H_vec m ≤ b_H * R₀ :=
          (hH_bounds (intVec m)).2.trans (mul_le_mul_of_nonneg_left hm_le hb_H.le)
        rw [show β₁ m = -(2 * Real.pi * Real.sqrt X * H_vec m) by dsimp only [β₁]; ring,
          abs_neg, abs_of_nonneg (mul_nonneg (by positivity)
            (le_trans (by positivity) (hH_bounds (intVec m)).1))]
        exact (mul_le_mul_of_nonneg_left hHm (by positivity)).trans_eq (by rw [← hX_R0]; ring)
      let mainC : ℂ := ((t * Real.exp (-(β₁ m) ^ 2 / 8) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (β₁ m : ℂ) * (Real.sqrt k : ℂ))
      have hmain_norm : ‖mainC‖ ≤ t := by
        dsimp only [mainC]; rw [norm_mul, norm_cexp_I_mul_two, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (mul_pos ht_pos (Real.exp_pos _))]
        exact mul_le_of_le_one_right ht_pos.le
          (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (β₁ m)]))
      have hre_eq : (((-(1 / (2 * Real.pi * ‖intVec m‖ ^ 2)) * θ m : ℝ) : ℂ) * mainC).re =
          -(1 / (2 * Real.pi)) * t * g_cos m := by
        dsimp only [mainC, β₁, g_cos]
        have hph : Complex.I * ((-2 * Real.pi * Real.sqrt X * H_vec m : ℝ) : ℂ) *
            (Real.sqrt k : ℂ) = ((-2 * Real.pi * H_vec m * t : ℝ) : ℂ) * Complex.I := by
          rw [← hsk_X]; push_cast; ring
        have hsqX : -(-2 * Real.pi * Real.sqrt X * H_vec m) ^ 2 / 8 =
            -(1 / 2 : ℝ) * Real.pi ^ 2 * X * (H_vec m) ^ 2 := by
          linear_combination -(1 / 2 : ℝ) * Real.pi ^ 2 * (H_vec m) ^ 2 * Real.sq_sqrt hX_pos.le
        rw [hph, hsqX, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im]
        rw [show -2 * Real.pi * H_vec m * t = -(2 * Real.pi * H_vec m * t) by ring,
          Real.cos_neg]; ring
      set pref : ℂ := ((-(1 / (2 * Real.pi * ‖intVec m‖ ^ 2)) * θ m : ℝ) : ℂ)
      have hpref_norm : ‖pref‖ ≤ θ_hi / (2 * Real.pi * ‖intVec m‖ ^ 2) := by
        dsimp only [pref]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hθ_abs hm_ne) (by positivity)).trans_eq (by ring)
      rw [← hre_eq, ← Complex.sub_re,
        show pref * c_med τ m * oscI (β₁ m) - pref * mainC =
          pref * c_med τ m * (oscI (β₁ m) - mainC) + pref * (c_med τ m - 1) * mainC by ring]
      refine ((Complex.abs_re_le_norm _).trans (norm_add_le _ _)).trans ?_
      have hb1_1 : 1 + |β₁ m| ≤ (1 + 2 * Real.pi * b_H) * t ^ ε₀ := by
        have htε1 := Real.one_le_rpow ht1 hε₀_pos.le; linarith only [hβ1_le, htε1]
      have hp1 : ‖pref * c_med τ m * (oscI (β₁ m) - mainC)‖ ≤ (θ_hi / (2 * Real.pi)) * C_sad1 *
          (1 + 2 * Real.pi * b_H) * (t ^ ε₀ / Real.sqrt (Real.log t)) * (‖intVec m‖ ^ 2)⁻¹ := by
        rw [norm_mul, norm_mul]
        exact (mul_le_mul (mul_le_mul hpref_norm (hc_med_le1 τ m) (norm_nonneg _) (by positivity))
          ((hsad1 (β₁ m)).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb1_1 hCsad1.le) (Real.sqrt_nonneg _)))
          (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [Real.pi_pos.ne', hnm_pos.ne', (Real.sqrt_pos.mpr hlogt_pos).ne'])
      have hp2 : ‖pref * (c_med τ m - 1) * mainC‖ ≤
          θ_hi * (1 + b_H / r_in) * t * δ * ‖intVec m‖⁻¹ := by
        rw [norm_mul, norm_mul]; exact (mul_le_mul (mul_le_mul hpref_norm (hc_med_sub1 hτ m)
          (norm_nonneg _) (by positivity)) hmain_norm (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp [Real.pi_pos.ne', hnm_pos.ne'])
      exact add_le_add hp1 hp2
    have hprod_R0 : (t ^ ε₀ / Real.sqrt (Real.log t)) * R₀ ≤ t ^ (3 / 4 : ℝ) := by
      dsimp only [R₀]; rw [div_mul_eq_mul_div, ← mul_assoc,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hlogt_pos).ne', ← Real.rpow_add ht_pos]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hε₀_le8])
    have htR0 : t * δ * R₀ ^ 2 ≤ t ^ (3 / 4 : ℝ) := by
      dsimp only [δ, R₀]
      rw [mul_pow, Real.sq_sqrt hlogt_pos.le, ← Real.rpow_natCast (t ^ ε₀) 2,
        ← Real.rpow_mul ht_pos.le]
      have h2ε0 : t ^ (ε₀ * 2) ≤ t ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hε₀_le8])
      calc t * t ^ (-(5 / 4 : ℝ)) * (t ^ (ε₀ * 2) * Real.log t)
          ≤ t ^ (1 : ℝ) * t ^ (-(5 / 4 : ℝ)) * (t ^ (1 / 4 : ℝ) * (4 * t ^ (1 / 4 : ℝ))) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul h2ε0 hlogt_le_t4 hlogt_pos.le (by positivity)) (by positivity)
        _ = 4 * t ^ (1 / 4 : ℝ) := by
            rw [show t ^ (1 : ℝ) * t ^ (-(5 / 4 : ℝ)) *
                (t ^ (1 / 4 : ℝ) * (4 * t ^ (1 / 4 : ℝ))) =
                4 * ((t ^ (1 : ℝ) * t ^ (-(5 / 4 : ℝ)) * t ^ (1 / 4 : ℝ)) * t ^ (1 / 4 : ℝ)) by
                ring,
              ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
              show (1 : ℝ) + -(5 / 4) + 1 / 4 = 0 by norm_num, Real.rpow_zero, one_mul]
        _ ≤ t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right ht12_ge4 (by positivity)
        _ = t ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
    have hs_part1 : ∑ m ∈ S_low, (θ_hi / (2 * Real.pi)) * C_sad1 * (1 + 2 * Real.pi * b_H) *
          (t ^ ε₀ / Real.sqrt (Real.log t)) * (‖intVec m‖ ^ 2)⁻¹ ≤
        50 * θ_hi * C_sad1 * (1 + 2 * Real.pi * b_H) * t ^ (3 / 4 : ℝ) := by
      rw [← Finset.mul_sum]
      calc (θ_hi / (2 * Real.pi)) * C_sad1 * (1 + 2 * Real.pi * b_H) *
            (t ^ ε₀ / Real.sqrt (Real.log t)) * ∑ m ∈ S_low, (‖intVec m‖ ^ 2)⁻¹
          ≤ (θ_hi / 5) * C_sad1 * (1 + 2 * Real.pi * b_H) *
              (t ^ ε₀ / Real.sqrt (Real.log t)) * (250 * R₀) :=
            mul_le_mul (by gcongr; linarith [Real.pi_gt_three])
              (AnalyticNumberTheory.sum_inv_norm_sq_int3_le R₀ hR₀_ge1)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 50 * θ_hi * C_sad1 * (1 + 2 * Real.pi * b_H) *
              ((t ^ ε₀ / Real.sqrt (Real.log t)) * R₀) := by ring
        _ ≤ 50 * θ_hi * C_sad1 * (1 + 2 * Real.pi * b_H) * t ^ (3 / 4 : ℝ) := by gcongr
    have hs_part2 : ∑ m ∈ S_low, θ_hi * (1 + b_H / r_in) * t * δ * ‖intVec m‖⁻¹ ≤
        250 * θ_hi * (1 + b_H / r_in) * t ^ (3 / 4 : ℝ) := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_inv_norm_int3_le hR₀_ge1) (by positivity)).trans
        ((by ring : θ_hi * (1 + b_H / r_in) * t * δ * (250 * R₀ ^ 2) =
          250 * θ_hi * (1 + b_H / r_in) * (t * δ * R₀ ^ 2)).le.trans (by gcongr))
    refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_add_distrib]
    exact (add_le_add hs_part1 hs_part2).trans_eq (by ring)
  have hcut_ext : |S_low_cos - S_target| ≤
      50 * θ_hi * ((3 : ℝ) / c_H) ^ 3 * t ^ ((3 / 4 : ℝ) + ε) := by
    rcases le_or_gt ε (1 / 8) with hε_le | hε_gt
    · have hS_eq : S_low = S_R := by dsimp only [S_low, S_R, R₀, R]; rw [hε₀_def, min_eq_left hε_le]
      dsimp only [S_low_cos, S_target]; rw [hS_eq, sub_self, abs_zero]; positivity
    · have hε0_eq : ε₀ = 1 / 8 := by rw [hε₀_def, min_eq_right hε_gt.le]
      have hR0_le_R : R₀ ≤ R := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le ht1 hε₀_le) (Real.sqrt_nonneg _)
      have hsub_SR : S_low ⊆ S_R := intBall_subset_intBall hR0_le_R
      rw [show S_low_cos - S_target = (1 / (2 * Real.pi)) * t * ∑ m ∈ S_R \ S_low, g_cos m by
          dsimp only [S_low_cos, S_target]; rw [← Finset.sum_sdiff hsub_SR]; ring,
        abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos ht_pos]
      have hterm_ext : ∀ m ∈ S_R \ S_low,
          |g_cos m| ≤ θ_hi * Real.exp (-c_H * t ^ (1 / 4 : ℝ)) * (‖intVec m‖ ^ 2)⁻¹ :=
        fun m hm ↦ by
          obtain ⟨hm_SR, hm_not⟩ := Finset.mem_sdiff.mp hm
          obtain ⟨_, hm_ne, _⟩ := Finset.mem_filter.mp hm_SR
          have hm_gt : R₀ < ‖intVec m‖ := lt_norm_of_notMem_intBall hm_ne hm_not
          dsimp only [g_cos]; rw [abs_mul, abs_mul, abs_div,
            abs_of_nonneg (sq_nonneg ‖intVec m‖), abs_of_pos (Real.exp_pos _)]
          have hHm : a_H * R₀ ≤ H_vec m :=
            (mul_le_mul_of_nonneg_left hm_gt.le ha_H.le).trans (hH_bounds _).1
          have hH2 : a_H ^ 2 * R₀ ^ 2 ≤ (H_vec m) ^ 2 := by
            simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hHm 2
          have hR0_sq : R₀ ^ 2 = t ^ (1 / 4 : ℝ) * Real.log t := by
            dsimp only [R₀]; rw [hε0_eq, mul_pow, Real.sq_sqrt hlogt_pos.le, ← Real.rpow_natCast,
              ← Real.rpow_mul ht_pos.le]; norm_num
          have hexp_arg : c_H * t ^ (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.pi ^ 2 * X * (H_vec m) ^ 2 :=
            (by dsimp only [c_H, X]; field_simp [hlogt_pos.ne'] : c_H * t ^ (1 / 4 : ℝ) =
              (1 / 2 : ℝ) * Real.pi ^ 2 * X * (a_H ^ 2 * (t ^ (1 / 4 : ℝ) * Real.log t))).le
              |>.trans (by rw [← hR0_sq]; gcongr)
          exact (mul_le_mul (mul_le_mul
            (div_le_div_of_nonneg_right (hθ_abs hm_ne) (sq_nonneg _))
            (Real.exp_le_exp.mpr (show -(1 / 2 : ℝ) * Real.pi ^ 2 * X * (H_vec m) ^ 2 ≤
              -c_H * t ^ (1 / 4 : ℝ) by linarith only [hexp_arg])) (Real.exp_pos _).le
            (by positivity)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
            (by rw [div_eq_mul_inv]; ring)
      have hsum_sdiff : |∑ m ∈ S_R \ S_low, g_cos m| ≤
          250 * θ_hi * R * Real.exp (-c_H * t ^ (1 / 4 : ℝ)) :=
        (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_ext)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by
            positivity)).trans ((Finset.mul_sum _ _ _).symm.le.trans ((mul_le_mul_of_nonneg_left
            (AnalyticNumberTheory.sum_inv_norm_sq_int3_le R hR_ge1) (by positivity)).trans_eq
            (by ring)))
      have htR_exp : t * R * Real.exp (-c_H * t ^ (1 / 4 : ℝ)) ≤
          ((3 : ℝ) / c_H) ^ 3 * t ^ ((3 / 4 : ℝ) + ε) := by
        have htR : t * R ≤ t ^ ((3 / 4 : ℝ) + ε) * (t ^ (1 / 4 : ℝ)) ^ 3 := by
          dsimp only [R]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqlog_le_t12 (by positivity)) ht_pos.le).trans_eq (by
            nth_rw 1 [← Real.rpow_one t]
            rw [← mul_assoc (t ^ (1 : ℝ)), ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
              ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul ht_pos.le,
              ← Real.rpow_add ht_pos]; congr 1; ring)
        exact (mul_le_mul_of_nonneg_right htR (Real.exp_pos _).le).trans
          ((by ring : (t ^ ((3 / 4 : ℝ) + ε) * (t ^ (1 / 4 : ℝ)) ^ 3) *
            Real.exp (-c_H * t ^ (1 / 4 : ℝ)) = t ^ ((3 / 4 : ℝ) + ε) *
            ((t ^ (1 / 4 : ℝ)) ^ 3 * Real.exp (-c_H * t ^ (1 / 4 : ℝ)))).le.trans
            ((mul_le_mul_of_nonneg_left
              (pow_mul_exp_neg_le (Real.rpow_nonneg ht_pos.le _) hcH_pos 3)
              (by positivity)).trans_eq (by ring)))
      calc 1 / (2 * Real.pi) * t * |∑ m ∈ S_R \ S_low, g_cos m|
          ≤ (1 / 5) * t * (250 * θ_hi * R * Real.exp (-c_H * t ^ (1 / 4 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2pi_fifth ht_pos.le) hsum_sdiff
              (abs_nonneg _) (by positivity)
        _ ≤ 50 * θ_hi * ((3 : ℝ) / c_H) ^ 3 * t ^ ((3 / 4 : ℝ) + ε) :=
            (by ring : (1 / 5) * t * (250 * θ_hi * R * Real.exp (-c_H * t ^ (1 / 4 : ℝ))) =
              50 * θ_hi * (t * R * Real.exp (-c_H * t ^ (1 / 4 : ℝ)))).le.trans
              ((mul_le_mul_of_nonneg_left htR_exp (by positivity)).trans_eq (by ring))
  have hident : (Real.Gamma (k + 1))⁻¹ *
      (∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k * P_Fsmooth (X * u)) - S_target =
      -((Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k * P_Fsmooth (X * u)) -
        (Real.Gamma (k + 1))⁻¹ *
          (∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k * P_Fsmooth (X * u))) +
      ((∑ m ∈ S_low, J m) - S_low_cos) + (∑ m ∈ S_med, J m) +
      (S_low_cos - S_target) := by linarith only [hfull_split]
  rw [hident]
  refine ((((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl))).trans ?_
  rw [abs_neg]; dsimp only [C_int]
  nlinarith only [htail_F, hlow_eval, hmed_eval, hcut_ext, ht_target_ge, ht_target_ge1,
    (by positivity : 0 ≤ 50 * θ_hi * C_sad1 * (1 + 2 * Real.pi * b_H) +
      250 * θ_hi * (1 + b_H / r_in)),
    (by positivity : 0 ≤ 82240 * (50 * θ_hi + 1) + 50 * θ_hi * C_sad2)]

/-- **Core Borel-Mean Exponential-Sum Asymptotic**: for a convex body `K ⊂ ℝ³` with
`0 ∈ interior K`, any uniformly positive/bounded directional weight `θ`, and the Hlawka–Herz
asymptotic hypothesis `hFT` for the Fourier transform of `1_{ρ K}`, the Borel mean of
`latticePointDiscrepancy K` matches Nowak's Gaussian-damped trigonometric sum up to
`O(t^{3/4 + ε})`. -/
theorem nowak_borelMean_asymptotic_core
    (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hK₀ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 3))))
    (θ : (Fin 3 → ℤ) → ℝ)
    (hθ : ∃ θ_lo θ_hi : ℝ, 0 < θ_lo ∧ θ_lo ≤ θ_hi ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → θ_lo ≤ θ m ∧ θ m ≤ θ_hi)
    (hFT : ∃ C_FT > 0, ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ ρ : ℝ, 0 < ρ →
      1 ≤ ρ * ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ →
      ‖(∫ x in ρ • (K : Set (EuclideanSpace ℝ (Fin 3))),
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪x, WithLp.toLp 2 (fun i ↦ (m i : ℝ))⟫_ℝ : ℂ))) -
        (-(ρ / (4 * Real.pi * ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2) : ℝ) : ℂ) *
          ((θ m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) : ℝ) : ℂ)) +
           (θ (-m) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              ((ρ * K.innerSupportFun (WithLp.toLp 2 (fun i ↦ ((-m) i : ℝ))) : ℝ) : ℂ)))‖ ≤
        C_FT / ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 3) :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ C > 0, ∃ t₀ ≥ Real.exp 2,
        ∀ t : ℝ, t₀ ≤ t →
          |AnalyticNumberTheory.borelMean (AnalyticNumberTheory.latticePointDiscrepancy K)
              (Real.log t)⁻¹ (t ^ 2 * Real.log t) -
            (-(1 / (2 * Real.pi)) * t *
              ∑ m ∈ (AnalyticNumberTheory.intThreeBox (t ^ ε * Real.sqrt (Real.log t))).filter
                  (fun m ↦ m ≠ 0 ∧ ‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ≤
                    t ^ ε * Real.sqrt (Real.log t)),
                θ m / (‖WithLp.toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2) *
                  Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * (Real.log t)⁻¹ *
                    K.innerSupportFun (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) ^ 2) *
                  Real.cos (2 * Real.pi *
                    K.innerSupportFun (WithLp.toLp 2 (fun i ↦ (m i : ℝ))) * t))| ≤
            C * t ^ ((3 / 4 : ℝ) + ε) := by
  intro ε hε
  set ε₀ : ℝ := min ε (1 / 8); have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le8 : ε₀ ≤ 1 / 8 := min_le_right _ _; have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK₀)
  obtain ⟨R₁, _, hK_sub₁⟩ := K.isBounded.exists_pos_norm_le
  set r_in : ℝ := r₀ / 2; have hr_in : 0 < r_in := half_pos hr₀
  have hcball_in : Metric.closedBall (0 : E3) r_in ⊆ (K : Set E3) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  have hK_out : (K : Set E3) ⊆ Metric.closedBall 0 (max r_in R₁) := fun x hx ↦
    mem_closedBall_zero_iff.mpr ((hK_sub₁ x hx).trans (le_max_right _ _))
  obtain ⟨ψ, hψ_cd, hψ_supp, hψ_nn, hψ_rad, hψ_cball, hψ_int⟩ :=
    exists_smooth_radial_unit_mollifier 3
  have hψ_even : ∀ y, ψ (-y) = ψ y := fun y ↦ hψ_rad (-y) y (norm_neg y)
  have hFψ_le1 : ∀ ξ : E3, ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ‖ ≤ 1 :=
    norm_fourier_mollifier_le_one hψ_nn hψ_int
  have hFψ_lip : ∀ ξ : E3, ‖𝓕 (fun y ↦ (ψ y : ℂ)) ξ - 1‖ ≤ 2 * Real.pi * ‖ξ‖ :=
    norm_fourier_mollifier_sub_one_le hψ_cd.continuous hψ_nn hψ_cball hψ_int
  obtain ⟨C_40, hC40_pos, hFψ_40⟩ := exists_fourier_mollifier_rapid_decay hψ_cd hψ_supp 40
  obtain ⟨a_H, b_H, ha_H, hb_H_ge, hH_bounds⟩ :=
    PaperLib.ConvexBody.exists_norm_bounds_innerSupportFun K hK₀
  have hb_H : 0 < b_H := lt_of_lt_of_le ha_H hb_H_ge
  obtain ⟨C_P, hCP_pos, hP_bd⟩ := AnalyticNumberTheory.exists_abs_latticePointDiscrepancy_le K
  obtain ⟨θ_lo, θ_hi, hθ_lo, hθ_le, hθ_bd⟩ := hθ
  have hθ_hi : 0 < θ_hi := lt_of_lt_of_le hθ_lo hθ_le
  have hθ_abs : ∀ {m : Fin 3 → ℤ}, m ≠ 0 → |θ m| ≤ θ_hi := fun {m} hm ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hθ_lo (hθ_bd m hm).1)]; exact (hθ_bd m hm).2
  obtain ⟨C_FT, hCFT_pos, hFT_bd⟩ := hFT
  obtain ⟨C_sad1, hCsad1, t_sad1, ht_sad1, hsad1⟩ := nowak_gamma_saddle_low
  obtain ⟨C_sad2, hCsad2, t_sad2, ht_sad2, hsad2⟩ :=
    nowak_gamma_saddle_med ε₀ ⟨hε₀_pos, hε₀_le8⟩ (2 * Real.pi * a_H) (by positivity)
  have hsum_m4 : Summable (fun m : {m : Fin 3 → ℤ // m ≠ 0} ↦
      ‖EuclideanSpace.intPoint m.1‖ ^ (-4 : ℝ)) :=
    (EuclideanSpace.summable_norm_rpow_neg_compl_zero 3 one_pos).congr fun _ ↦ by congr 1; norm_num
  have hsum_m35 : Summable (fun m : {m : Fin 3 → ℤ // m ≠ 0} ↦
      ‖EuclideanSpace.intPoint m.1‖ ^ (-(7 / 2 : ℝ))) :=
    (EuclideanSpace.summable_norm_rpow_neg_compl_zero 3 (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun _ ↦ by congr 1; norm_num
  set S_m4 : ℝ := ∑' m : {m : Fin 3 → ℤ // m ≠ 0}, ‖EuclideanSpace.intPoint m.1‖ ^ (-4 : ℝ)
  set S_m35 : ℝ := ∑' m : {m : Fin 3 → ℤ // m ≠ 0}, ‖EuclideanSpace.intPoint m.1‖ ^ (-(7 / 2 : ℝ))
  have hSm4_nn : 0 ≤ S_m4 := tsum_nonneg fun _ ↦ by positivity
  have hSm35_nn : 0 ≤ S_m35 := tsum_nonneg fun _ ↦ by positivity
  set V_K : ℝ := (MeasureTheory.volume (K : Set E3)).toReal
  have hVK_nn : 0 ≤ V_K := ENNReal.toReal_nonneg; set c_H : ℝ := (1 / 2 : ℝ) * Real.pi ^ 2 * a_H ^ 2
  have hcH_pos : 0 < c_H := by positivity
  set t₀ : ℝ := max (max t_sad1 t_sad2) (max (16 : ℝ) (4 / r_in + 4))
  have ht₀_exp2 : Real.exp 2 ≤ t₀ := ht_sad1.trans ((le_max_left _ _).trans (le_max_left _ _))
  set C_ptwise : ℝ :=
    37 * V_K / r_in + 64 * V_K * C_40 * S_m4 + C_FT * S_m35 + 50 * θ_hi / r_in + 1
  set C_int : ℝ := 82240 * (50 * θ_hi + 1) + 50 * θ_hi * C_sad2 +
    50 * θ_hi * C_sad1 * (1 + 2 * Real.pi * b_H) + 250 * θ_hi * (1 + b_H / r_in) +
    50 * θ_hi * ((3 : ℝ) / c_H) ^ 3 + 1
  set C_outer_P : ℝ := 4112 * C_P + 1
  refine ⟨C_outer_P + C_ptwise + C_int, by positivity, t₀, ht₀_exp2, fun t ht ↦ ?_⟩
  have ht_s1 : t_sad1 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht_s2 : t_sad2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht16 : (16 : ℝ) ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht_rin : 4 / r_in + 4 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht_exp2 : Real.exp 2 ≤ t := ht₀_exp2.trans ht
  have ht_pos : 0 < t := by linarith only [ht16]
  have ht1 : 1 ≤ t := by linarith only [ht16]
  have hlogt : 2 ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) ht_exp2
  have hlogt_pos : 0 < Real.log t := by linarith only [hlogt]
  set X : ℝ := (Real.log t)⁻¹; set k : ℝ := t ^ 2 * Real.log t; set δ : ℝ := t ^ (-(5 / 4 : ℝ))
  set R : ℝ := t ^ ε * Real.sqrt (Real.log t); set R_cut : ℝ := t ^ (3 / 2 : ℝ)
  have hX_pos : 0 < X := inv_pos.mpr hlogt_pos; have hk_pos : 0 < k := by positivity
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos ht_pos _
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  have hGpos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith only [hk_pos])
  have hRcut_ge1 : 1 ≤ R_cut := Real.one_le_rpow ht1 (by norm_num)
  have ht_target_ge1 : 1 ≤ t ^ ((3 / 4 : ℝ) + ε) := Real.one_le_rpow ht1 (by linarith only [hε])
  let S_cut := intBall R_cut; let S_R := intBall R; let ψC : E3 → ℂ := fun y ↦ (ψ y : ℂ)
  let H_vec : (Fin 3 → ℤ) → ℝ := fun m ↦ K.innerSupportFun (intVec m)
  let c_med : ℝ → (Fin 3 → ℤ) → ℂ := fun τ m ↦ 𝓕 ψC (δ • intVec m) *
    Complex.exp (-2 * Real.pi * Complex.I * ((τ * (δ / r_in) * H_vec m : ℝ) : ℂ))
  let P_Fsmooth : ℝ → ℝ → ℝ := fun τ w ↦ ∑ m ∈ S_cut, smoothModeTerm K θ (c_med τ m) m w
  have hc_med_le1 : ∀ τ m, ‖c_med τ m‖ ≤ 1 := fun τ m ↦ by
    dsimp only [c_med]; rw [norm_mul, norm_cexp_neg_two_pi_I, mul_one]; exact hFψ_le1 _
  have hc_med_sub1 : ∀ {τ : ℝ}, |τ| = 1 → ∀ m : Fin 3 → ℤ,
      ‖c_med τ m - 1‖ ≤ 2 * Real.pi * (1 + b_H / r_in) * δ * ‖intVec m‖ := fun {τ} hτ m ↦ by
    set e_τ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((τ * (δ / r_in) * H_vec m : ℝ) : ℂ))
    have he_sub1 : ‖e_τ - 1‖ ≤ 2 * Real.pi * (b_H / r_in) * δ * ‖intVec m‖ := by
      have heq : e_τ = Complex.exp (((-(2 * Real.pi * (τ * (δ / r_in)) * H_vec m) : ℝ) : ℂ) *
          Complex.I) := by dsimp only [e_τ]; congr 1; push_cast; ring
      have h1 := heq ▸ norm_cexp_mul_I_sub_one_le (-(2 * Real.pi * (τ * (δ / r_in)) * H_vec m))
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_mul, hτ, one_mul,
        abs_of_pos (div_pos hδ_pos hr_in),
        abs_of_nonneg (le_trans (by positivity) (hH_bounds (intVec m)).1)] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (hH_bounds (intVec m)).2 (by positivity))).trans_eq
        (by ring)
    have hψ_sub1 : ‖𝓕 ψC (δ • intVec m) - 1‖ ≤ 2 * Real.pi * δ * ‖intVec m‖ := by
      simpa [norm_smul, Real.norm_of_nonneg hδ_pos.le, mul_assoc] using hFψ_lip (δ • intVec m)
    rw [show c_med τ m - 1 = (𝓕 ψC (δ • intVec m) - 1) * e_τ + (e_τ - 1) by
      dsimp only [c_med, e_τ]; ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_cexp_neg_two_pi_I, mul_one]
    exact (add_le_add hψ_sub1 he_sub1).trans_eq (by ring)
  have hP_sandwich : ∀ u ∈ Set.Ioc (k / 2) (8 * k),
      P_Fsmooth (-1) (X * u) - C_ptwise * t ^ (3 / 4 : ℝ) ≤
        AnalyticNumberTheory.latticePointDiscrepancy K (X * u) ∧
      AnalyticNumberTheory.latticePointDiscrepancy K (X * u) ≤
        P_Fsmooth 1 (X * u) + C_ptwise * t ^ (3 / 4 : ℝ) := fun u hu ↦ by
    have hXk : X * k = t ^ 2 := by dsimp only [X, k]; field_simp [hlogt_pos.ne']
    have hXu_pos : 0 < X * u := mul_pos hX_pos (lt_trans (half_pos hk_pos) hu.1)
    have hsqXu_lo : t / 2 ≤ Real.sqrt (X * u) := by
      have hm := mul_lt_mul_of_pos_left hu.1 hX_pos; rw [← mul_div_assoc, hXk] at hm
      exact (Real.sqrt_sq (by positivity : 0 ≤ t / 2)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith only [hm, ht_pos]))
    have hδr_lt : δ / r_in < Real.sqrt (X * u) := by
      have h1 : 1 / r_in < t / 4 := (by ring : 1 / r_in = (4 / r_in) / 4).trans_lt
        (div_lt_div_of_pos_right (by linarith only [ht_rin]) (by norm_num))
      linarith only [(div_le_div_of_nonneg_right hδ_le1 hr_in.le).trans_lt h1, hsqXu_lo, ht_pos]
    classical
    have hfin := AnalyticNumberTheory.finite_latticePoints_of_subset_closedBall hK_out (X * u)
    let indXu : E3 → ℝ := (Real.sqrt (X * u) • (K : Set E3)).indicator (fun _ ↦ (1 : ℝ))
    have hind_zero : ∀ n ∉ hfin.toFinset, indXu (intVec n) = 0 := fun _ hn ↦
      Set.indicator_of_notMem (show intVec _ ∉ Real.sqrt (X * u) • (K : Set E3) from
        fun hm ↦ hn (hfin.mem_toFinset.mpr hm)) _
    have hcnt_tsum : (AnalyticNumberTheory.latticePointCount (K : Set E3) (X * u) : ℝ) =
        ∑' n : Fin 3 → ℤ, indXu (intVec n) := by
      rw [AnalyticNumberTheory.latticePointCount_of_nonneg _ hXu_pos.le,
        tsum_eq_sum (s := hfin.toFinset) hind_zero, Finset.sum_congr rfl fun n hn ↦
          Set.indicator_of_mem (show intVec n ∈ _ from hfin.mem_toFinset.mp hn) _,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset, hfin.coe_toFinset]
    have hind_sumble : Summable fun n : Fin 3 → ℤ ↦ indXu (intVec n) :=
      summable_of_ne_finset_zero (s := hfin.toFinset) hind_zero
    have hconv_sumble : ∀ ρ : ℝ, 0 < ρ → Summable fun n : Fin 3 → ℤ ↦
        (((ρ • (K : Set E3)).indicator (fun _ ↦ (1 : ℝ))) ⋆
          (fun y ↦ δ⁻¹ ^ 3 * ψ (δ⁻¹ • y))) (intVec n) := fun ρ _ ↦ by
      obtain ⟨R_c, hR_c⟩ := (hasCompactSupport_indicator_convolution_mollifier
        K hψ_supp hδ_pos ρ).isCompact.isBounded.subset_closedBall 0
      refine summable_of_ne_finset_zero (s := AnalyticNumberTheory.intThreeBox (max R_c 0))
        fun n hn ↦ by
          by_contra hne; exact hn (AnalyticNumberTheory.mem_intThreeBox_of_norm_le
            (mem_closedBall_zero_iff.mp (Metric.closedBall_subset_closedBall (le_max_left _ _)
              (hR_c (subset_tsupport _ hne)))))
    have hsand := indicator_convolution_sandwich K hr_in hcball_in hψ_cd.continuous hψ_nn hψ_cball
      hψ_int hδ_pos hδr_lt
    have htsum_lo := hcnt_tsum ▸ Summable.tsum_le_tsum (fun x ↦ (hsand (intVec x)).1)
      (hconv_sumble _ (sub_pos.mpr hδr_lt)) hind_sumble
    have htsum_hi := hcnt_tsum ▸ Summable.tsum_le_tsum (fun x ↦ (hsand (intVec x)).2)
      hind_sumble (hconv_sumble _ (by positivity))
    have hP_eq : AnalyticNumberTheory.latticePointDiscrepancy K (X * u) =
        (AnalyticNumberTheory.latticePointCount (K : Set E3) (X * u) : ℝ) -
          V_K * (Real.sqrt (X * u)) ^ 3 := by
      rw [AnalyticNumberTheory.latticePointDiscrepancy_of_nonneg K hXu_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul hXu_pos.le]; norm_num [V_K]
    have hap := fun {τ : ℝ} (hτ : |τ| = 1) ↦ mollified_ptwise_approx_on_Ioc K θ hθ_hi hθ_abs
      hCFT_pos hFT_bd hr_in hψ_cd hψ_supp hψ_int hψ_even hFψ_le1 hC40_pos hFψ_40 hsum_m4 rfl
      hsum_m35 rfl ht16 ht_rin hlogt_pos hτ hu
    rw [sub_eq_add_neg, ← neg_one_mul] at htsum_lo; nth_rw 1 [← one_mul (δ / r_in)] at htsum_hi
    rw [hP_eq]; exact ⟨by linarith only [htsum_lo, (abs_le.mp (hap (τ := -1) (by norm_num))).1],
      by linarith only [htsum_hi, (abs_le.mp (hap (τ := 1) (by norm_num))).2]⟩
  let g_cos : (Fin 3 → ℤ) → ℝ := fun m ↦ θ m / (‖intVec m‖ ^ 2) *
    Real.exp (-(1 / 2 : ℝ) * Real.pi ^ 2 * X * (H_vec m) ^ 2) * Real.cos (2 * Real.pi * H_vec m * t)
  set S_target : ℝ := -(1 / (2 * Real.pi)) * t * ∑ m ∈ S_R, g_cos m
  let I_P : ℝ := (Real.Gamma (k + 1))⁻¹ * ∫ u in Set.Ioc (k / 2) (8 * k),
    Real.exp (-u) * u ^ k * AnalyticNumberTheory.latticePointDiscrepancy K (X * u)
  let I_F : ℝ → ℝ := fun τ ↦ (Real.Gamma (k + 1))⁻¹ *
    ∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k * P_Fsmooth τ (X * u)
  have hFsmooth_eval : ∀ (τ : ℝ), |τ| = 1 → |I_F τ - S_target| ≤ C_int * t ^ ((3 / 4 : ℝ) + ε) :=
    fun τ hτ ↦ fsmooth_eval_bound K θ hr_in ha_H hb_H hH_bounds hθ_hi hθ_abs hCsad1 hCsad2
      (hsad1 t ht_s1) (hsad2 t ht_s2) hε hε₀_pos hε₀_le8 hε₀_le rfl ht16 ht_exp2 c_med hc_med_le1
      hc_med_sub1 hτ
  have hP_meas := AnalyticNumberTheory.aestronglyMeasurable_latticePointDiscrepancy K
  have hP_int :=
    AnalyticNumberTheory.integrableOn_gammaWeight_mul_of_rpow_bound hk_pos hX_pos hP_meas hP_bd
  have htail_P :
      |AnalyticNumberTheory.borelMean (AnalyticNumberTheory.latticePointDiscrepancy K) X k - I_P| ≤
        C_outer_P * t ^ ((3 / 4 : ℝ) + ε) := by
    rw [AnalyticNumberTheory.borelMean_def]
    have h1 := (gamma_outer_tails_rpow_le hCP_pos ht_exp2 hP_meas hP_bd).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith only [hk_pos]))
        (by positivity)).trans_eq (mul_one _))
    dsimp only [C_outer_P, I_P]; nlinarith only [h1, ht_target_ge1, hCP_pos]
  have hwt_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (s := k + 1) (by linarith only [hk_pos])
  have hsub_Ioi : Set.Ioc (k / 2) (8 * k) ⊆ Set.Ioi 0 := fun _ hu ↦ lt_trans (half_pos hk_pos) hu.1
  have hwt_le_one : (Real.Gamma (k + 1))⁻¹ *
      (∫ u in Set.Ioc (k / 2) (8 * k), Real.exp (-u) * u ^ k) ≤ 1 := by
    rw [inv_mul_le_iff₀ hGpos, mul_one,
      show Real.Gamma (k + 1) = ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ k by
        simpa [add_sub_cancel_right] using
          Real.Gamma_eq_integral (by linarith only [hk_pos] : 0 < k + 1)]
    refine MeasureTheory.setIntegral_mono_set hwt_int ?_ (Eventually.of_forall hsub_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le k)
  have hF_int_Ioc : ∀ τ : ℝ, IntegrableOn
      (fun u : ℝ ↦ Real.exp (-u) * u ^ k * P_Fsmooth τ (X * u)) (Set.Ioc (k / 2) (8 * k)) :=
    fun τ ↦ (AnalyticNumberTheory.integrableOn_gammaWeight_mul_of_rpow_bound
      (C₀ := 50 * θ_hi * R_cut + 1) hk_pos hX_pos
      (p_fsmooth_continuous K θ (c_med τ) R_cut).aestronglyMeasurable.restrict
      (fun _ hw ↦ p_fsmooth_rpow_le K θ hθ_hi hθ_abs hRcut_ge1 (hc_med_le1 τ) hw)).mono_set
      hsub_Ioi
  have hconst_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ k * (C_ptwise * t ^ (3 / 4 : ℝ)))
      (Set.Ioc (k / 2) (8 * k)) := (hwt_int.mono_set hsub_Ioi).mul_const _
  have hconst_le : (Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioc (k / 2) (8 * k),
      Real.exp (-u) * u ^ k * (C_ptwise * t ^ (3 / 4 : ℝ))) ≤
      C_ptwise * t ^ ((3 / 4 : ℝ) + ε) := by
    rw [MeasureTheory.integral_mul_const, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hwt_le_one (by dsimp only [C_ptwise]; positivity)).trans
      ((one_mul _).le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hε]))
        (by dsimp only [C_ptwise]; positivity)))
  have hmono_Ioc : ∀ {F G : ℝ → ℝ},
      IntegrableOn F (Set.Ioc (k / 2) (8 * k)) → IntegrableOn G (Set.Ioc (k / 2) (8 * k)) →
      (∀ u ∈ Set.Ioc (k / 2) (8 * k), F u ≤ G u) →
      (Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioc (k / 2) (8 * k), F u) ≤
        (Real.Gamma (k + 1))⁻¹ * (∫ u in Set.Ioc (k / 2) (8 * k), G u) := fun hF hG hle ↦
    mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on hF hG measurableSet_Ioc hle)
      (inv_nonneg.mpr hGpos.le)
  have hIoc_upper : I_P ≤ I_F 1 + C_ptwise * t ^ ((3 / 4 : ℝ) + ε) := by
    have hm := hmono_Ioc (hP_int.mono_set hsub_Ioi) ((hF_int_Ioc 1).add hconst_int) fun u hu ↦ by
      dsimp only [Pi.add_apply]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left
        (hP_sandwich u hu).2 (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hsub_Ioi hu).le k))
    dsimp only [Pi.add_apply] at hm
    rw [MeasureTheory.integral_add (hF_int_Ioc 1) hconst_int, mul_add] at hm
    change I_P ≤ I_F 1 + _ at hm; linarith only [hm, hconst_le]
  have hIoc_lower : I_F (-1) - C_ptwise * t ^ ((3 / 4 : ℝ) + ε) ≤ I_P := by
    have hm := hmono_Ioc ((hF_int_Ioc (-1)).sub hconst_int) (hP_int.mono_set hsub_Ioi) fun u hu ↦ by
      dsimp only [Pi.sub_apply]; rw [← mul_sub]; exact mul_le_mul_of_nonneg_left
        (hP_sandwich u hu).1 (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hsub_Ioi hu).le k))
    dsimp only [Pi.sub_apply] at hm
    rw [MeasureTheory.integral_sub (hF_int_Ioc (-1)) hconst_int, mul_sub] at hm
    change I_F (-1) - _ ≤ I_P at hm; linarith only [hm, hconst_le]
  have hf_hi := (abs_le.mp (hFsmooth_eval 1 (by norm_num))).2
  have hf_lo := (abs_le.mp (hFsmooth_eval (-1) (by norm_num))).1
  have hp_hi := (abs_le.mp htail_P).2; have hp_lo := (abs_le.mp htail_P).1
  change |AnalyticNumberTheory.borelMean (AnalyticNumberTheory.latticePointDiscrepancy K) X k -
    S_target| ≤ (C_outer_P + C_ptwise + C_int) * t ^ ((3 / 4 : ℝ) + ε)
  exact abs_le.mpr ⟨by linarith only [hp_lo, hIoc_lower, hf_lo],
    by linarith only [hp_hi, hIoc_upper, hf_hi]⟩

end PaperLib.LatticePointDiscrepancy
