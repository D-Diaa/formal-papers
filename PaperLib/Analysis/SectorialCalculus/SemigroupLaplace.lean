module

public import PaperLib.Analysis.SectorialCalculus.ExtendedCalculus
public import PaperLib.Analysis.SectorialCalculus.Generation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Semigroups.Resolvent.PowerBounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Sectoriality of $C_0$-Semigroup Generators, Extended Dunford–Riesz Class, and Laplace Averages

Sectoriality of angle $\pi / 2$ for exponentially bounded $C_0$-semigroup generators,
characterizations of the extended Dunford–Riesz class $\mathcal{E}$ (and real shifts
$\mathcal{E}_a$), complex Laplace transforms of positive Borel measures on $[0, \infty)$, strong
Bochner semigroup averages, and Haase's compatibility identity
$\int_{[0, \infty)} T(t)\,\mathrm{d}\nu(t) = (\mathcal{L}\nu)_a(a I - A)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open Complex (openSector closedSector sectorRay bcfZeroExtend HInftyBanachAlg HInftyZeroIdeal
  extendedHInftySubalg sectorResolvent I exp)
open scoped ENNReal NNReal Real

/-! ### Part 1: Sectoriality of angle $\pi / 2$ for $C_0$-semigroup generators -/
namespace TauCeti.Semigroups.StronglyContinuousSemigroup
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma re_neg_pos_of_notMem_closedSector_pi_div_two {z : ℂ}
    (hz : z ∉ closedSector (π / 2)) : 0 < (-z).re := by
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
  rw [Complex.neg_re, ← Complex.norm_mul_cos_arg z]
  have hcos : Real.cos z.arg < 0 := by
    rw [← Real.cos_abs z.arg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt hz.2
      ((Complex.abs_arg_le_pi z).trans_lt (by linarith [Real.pi_pos]))
  nlinarith [norm_pos_iff.mpr hz.1]

/-- **Sectoriality of angle $\pi / 2$ from a $C_0$-semigroup exponential bound**: if a
complex-linear $C_0$-semigroup `S` satisfies $\|S(t)\| \le M e^{a t}$ ($t \ge 0$), then
$-(A - a I)$ is sectorial of angle $\pi / 2$. -/
theorem isSectorialOfAngle_pi_div_two_neg_subScalar
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t)) :
    (-LinearPMap.subScalar (S.complexGenerator hS) (a : ℂ)).IsSectorialOfAngle (π / 2) := by
  set M' := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hb : S.HasGrowthBound a M' := hasGrowthBound_of_bound (le_max_right M 1) fun t ht ↦
    (hbound t ht).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (Real.exp_nonneg _))
  set B := S.expShift a; have hB := hS.expShift a
  have hbB : B.HasGrowthBound 0 M' := by simpa only [sub_self] using hb.expShift (lambda := a)
  set L := -LinearPMap.subScalar (S.complexGenerator hS) (a : ℂ)
  have hL_eq : L = -(B.complexGenerator hB) := by dsimp only [L, B]; rw [complexGenerator_expShift]
  have hmem_neg1 : (-1 : ℂ) ∈ L.resolventSet := by
    rw [hL_eq, LinearPMap.mem_resolventSet_neg_iff]
    exact B.mem_resolventSet_complexGenerator hB hbB (by simp)
  rw [LinearPMap.isSectorialOfAngle_iff]
  refine ⟨by positivity, by linarith [Real.pi_pos],
    LinearPMap.isClosed_of_mem_resolventSet hmem_neg1, ?_, ?_, ?_⟩
  · rw [hL_eq, LinearPMap.neg_domain, B.complexGenerator_domain hB]; exact B.dense_complexDomain hB
  · intro z hz; by_contra hz_not; refine ((L.mem_spectrum_iff z).mp hz) ?_
    rw [hL_eq, show z = -(-z) from (neg_neg z).symm, LinearPMap.mem_resolventSet_neg_iff]
    exact B.mem_resolventSet_complexGenerator hB hbB
      (re_neg_pos_of_notMem_closedSector_pi_div_two hz_not)
  · intro θ hθ_lo hθ_hi
    have hneg_cos : 0 < -Real.cos θ := neg_pos.mpr
      (Real.cos_neg_of_pi_div_two_lt_of_lt hθ_lo (by linarith [Real.pi_pos]))
    refine ⟨M' / (-Real.cos θ), div_pos hM'_pos hneg_cos, fun z hz ↦ ?_⟩
    have hneg_re := re_neg_pos_of_notMem_closedSector_pi_div_two
      (fun hm ↦ hz (Complex.closedSector_mono hθ_lo.le hm))
    have hres_B := B.mem_resolventSet_complexGenerator hB hbB hneg_re
    have hnorm_B : ‖(B.complexGenerator hB).resolvent (-z)‖ ≤ M' / (-z).re := by
      simpa only [sub_zero] using B.norm_resolvent_complexGenerator_le hB hbB hneg_re
    have hge : (-Real.cos θ) * ‖z‖ ≤ (-z).re := by
      rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
      have hcos : Real.cos z.arg ≤ Real.cos θ := by
        rw [← Real.cos_abs z.arg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (Complex.abs_arg_le_pi z) hz.2.le
      rw [Complex.neg_re, ← Complex.norm_mul_cos_arg z]; nlinarith [norm_nonneg z]
    rw [show L.resolvent z = -(B.complexGenerator hB).resolvent (-z) by
        rw [hL_eq, show z = -(-z) from (neg_neg z).symm, LinearPMap.resolvent_neg hres_B, neg_neg],
      smul_neg, norm_neg, norm_smul]
    exact (mul_le_mul_of_nonneg_left hnorm_B (norm_nonneg z)).trans <| by
      rw [show ‖z‖ * (M' / (-z).re) = (M' * ‖z‖) / (-z).re by ring,
        div_le_div_iff₀ hneg_re hneg_cos]; nlinarith [hM'_pos, hge]

/-- Special case $a = 0$: if $\|S(t)\| \le M$ ($t \ge 0$), then $-A$ is $\pi / 2$-sectorial. -/
theorem isSectorialOfAngle_pi_div_two_neg_complexGenerator
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M) :
    (-(S.complexGenerator hS)).IsSectorialOfAngle (π / 2) := by
  have h := S.isSectorialOfAngle_pi_div_two_neg_subScalar hS (a := 0) fun t ht ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hbound t ht
  rwa [Complex.ofReal_zero, LinearPMap.subScalar_zero] at h
end TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Part 2: Extended Dunford–Riesz class $\mathcal{E}$ and polynomial-limit criteria -/
namespace Complex

private lemma norm_inv_one_add_le_of_mem_openSector {θ : ℝ} (hθ : θ < π) {z : ℂ}
    (hz : z ∈ openSector θ) : ‖(1 + z)⁻¹‖ ≤ (Real.cos (θ / 2))⁻¹ / (1 + ‖z‖) := by
  obtain ⟨_, hzarg⟩ := mem_openSector_iff.mp hz
  have hθ0 : 0 < θ := lt_of_le_of_lt (abs_nonneg z.arg) hzarg
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_le : Real.cos θ ≤ Real.cos z.arg := by
    rw [← Real.cos_abs z.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ.le hzarg.le
  have hlb : Real.cos (θ / 2) * (1 + ‖z‖) ≤ ‖1 + z‖ := by
    have hsq : (Real.cos (θ / 2) * (1 + ‖z‖)) ^ 2 ≤ ‖1 + z‖ ^ 2 := by
      have hnorm_sq : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im, zero_add,
          Complex.sq_norm, normSq_apply]; ring
      have hhalf : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
        have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at h; linarith
      rw [hnorm_sq, ← norm_mul_cos_arg z, mul_pow, hhalf]
      nlinarith [norm_nonneg z, sub_nonneg.mpr hcos_le, mul_nonneg
        (by linarith [Real.cos_le_one θ] : 0 ≤ (1 - Real.cos θ) / 2) (sq_nonneg (1 - ‖z‖))]
    nlinarith [mul_nonneg hcos.le (show 0 ≤ 1 + ‖z‖ by positivity), norm_nonneg (1 + z)]
  have h1z : 0 < 1 + ‖z‖ := by positivity
  rw [norm_inv]
  exact (inv_anti₀ (mul_pos hcos h1z) hlb).trans_eq (by field_simp [hcos.ne', h1z.ne'])

private lemma isSectorDecay_of_bounds_at_zero_and_top {θ α β C₀ C₁ M : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M)
    {f : ℂ → ℂ} (hbdd : ∀ z ∈ openSector θ, ‖f z‖ ≤ M)
    (h0 : ∃ r₀ > 0, ∀ z ∈ openSector θ, ‖z‖ < r₀ → ‖f z‖ ≤ C₀ * ‖z‖ ^ α)
    (hInf : ∃ R₁ > 0, ∀ z ∈ openSector θ, R₁ < ‖z‖ → ‖f z‖ ≤ C₁ * ‖z‖ ^ (-β)) :
    IsSectorDecay θ f := by
  rw [isSectorDecay_iff_min_rpow]; obtain ⟨r₀, hr₀, h0b⟩ := h0; obtain ⟨R₁, hR₁, hInfb⟩ := hInf
  set s := min α β; have hs : 0 < s := lt_min hα hβ
  set r := min r₀ 1; have hr : 0 < r := lt_min hr₀ zero_lt_one
  set R := max R₁ 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  set K := max (r ^ (-s)) (R ^ s); set C := max (C₀ + 1) (max (C₁ + 1) (M * K + 1))
  refine ⟨s, hs, C, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun z hz ↦ ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (mem_openSector_iff.mp hz).1
  by_cases hsmall : ‖z‖ < r
  · have h1 : ‖z‖ ≤ 1 := hsmall.le.trans (min_le_right r₀ 1)
    rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge hzn h1 (by linarith))]
    exact (h0b z hz (lt_of_lt_of_le hsmall (min_le_left r₀ 1))).trans <|
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hzn h1 (min_le_left α β)) hC₀
        ).trans (mul_le_mul_of_nonneg_right ((by linarith : C₀ ≤ C₀ + 1).trans (le_max_left _ _))
          (Real.rpow_nonneg hzn.le s))
  · by_cases hbig : R < ‖z‖
    · have h1 : 1 ≤ ‖z‖ := (le_max_right R₁ 1).trans hbig.le
      rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))]
      exact (hInfb z hz (lt_of_le_of_lt (le_max_left R₁ 1) hbig)).trans <|
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1
          (neg_le_neg (min_le_right α β))) hC₁).trans (mul_le_mul_of_nonneg_right
          (((by linarith : C₁ ≤ C₁ + 1).trans (le_max_left _ _)).trans (le_max_right _ _))
          (Real.rpow_nonneg hzn.le (-s)))
    · push Not at hsmall hbig
      have hmin : min (r ^ s) (R ^ (-s)) ≤ min (‖z‖ ^ s) (‖z‖ ^ (-s)) :=
        le_min ((min_le_left _ _).trans (Real.rpow_le_rpow hr.le hsmall hs.le))
          ((min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hzn hbig (neg_nonpos.mpr hs.le)))
      have hprod : (1 : ℝ) ≤ K * min (r ^ s) (R ^ (-s)) := by
        rcases le_total (r ^ s) (R ^ (-s)) with hle | hle
        · rw [min_eq_left hle]; exact (by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero] :
            (1 : ℝ) = r ^ (-s) * r ^ s).trans_le
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le s))
        · rw [min_eq_right hle]; exact (by rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero] :
            (1 : ℝ) = R ^ s * R ^ (-s)).trans_le
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR.le (-s)))
      exact (hbdd z hz).trans <| (by
          rw [mul_assoc]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hM :
          M ≤ (M * K) * min (r ^ s) (R ^ (-s))).trans <|
        mul_le_mul ((by linarith : M * K ≤ M * K + 1).trans ((le_max_right _ _).trans
          (le_max_right _ _))) hmin (le_min (Real.rpow_nonneg hr.le s)
          (Real.rpow_nonneg hR.le (-s))) (le_trans (by linarith) (le_max_left _ _))

/-- **Polynomial-limit characterization of $\widetilde{H}^\infty_0(\Sigma_\theta)$** ($0 < \theta <
\pi$): $f \in$ `extendedHInftySubalg θ hθ` iff $f(z) - l_0 = O(\|z\|^\alpha)$ as $z \to 0$ and
$f(z) - l_\infty = O(\|z\|^{-\beta})$ as $z \to \infty$ on $\Sigma_\theta$. -/
theorem mem_extendedHInftySubalg_iff_polynomialLimits {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π)
    (f : HInftyBanachAlg (openSector θ)) :
    f ∈ extendedHInftySubalg θ hθ ↔
      ∃ l₀ lInf : ℂ,
        (∃ α : ℝ, 0 < α ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ z ∈ openSector θ, ‖z‖ < r₀ → ‖bcfZeroExtend f.1 z - l₀‖ ≤ C₀ * ‖z‖ ^ α) ∧
        (∃ β : ℝ, 0 < β ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ R₁ : ℝ, 0 < R₁ ∧
          ∀ z ∈ openSector θ, R₁ < ‖z‖ →
            ‖bcfZeroExtend f.1 z - lInf‖ ≤ C₁ * ‖z‖ ^ (-β)) := by
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1z_ne : ∀ z ∈ openSector θ, (1 : ℂ) + z ≠ 0 := fun z hz h0 ↦
    neg_one_notMem_closedSector hθ (by
      rw [show (-1 : ℂ) = z by linear_combination -h0]; exact openSector_subset_closedSector _ hz)
  have hbd_z : ∀ {s : ℝ}, s ≤ 1 → ∀ {z : ℂ}, z ∈ openSector θ → ‖z‖ ≤ 1 →
      ‖z * (1 + z)⁻¹‖ ≤ (Real.cos (θ / 2))⁻¹ * ‖z‖ ^ s := fun {_} hs {z} hz hz1 ↦ by
    rw [norm_mul, mul_comm]
    exact mul_le_mul ((norm_inv_one_add_le_of_mem_openSector hθ hz).trans
      (div_le_self (inv_nonneg.mpr hcos.le) (by linarith [norm_nonneg z])))
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (mem_openSector_iff.mp hz).1) hz1 hs)
      (norm_nonneg _) (inv_nonneg.mpr hcos.le)
  have hbd_i : ∀ {s : ℝ}, s ≤ 1 → ∀ {z : ℂ}, z ∈ openSector θ → 1 ≤ ‖z‖ →
      ‖(1 + z)⁻¹‖ ≤ (Real.cos (θ / 2))⁻¹ * ‖z‖ ^ (-s) := fun {_} hs {z} hz hz1 ↦ by
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr (mem_openSector_iff.mp hz).1
    refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hz1 (neg_le_neg hs)) (inv_nonneg.mpr hcos.le))
    rw [Real.rpow_neg hzp.le, Real.rpow_one, ← div_eq_mul_inv]
    exact (norm_inv_one_add_le_of_mem_openSector hθ hz).trans
      (div_le_div_of_nonneg_left (inv_nonneg.mpr hcos.le) hzp (by linarith))
  set R₁s := sectorResolvent θ (neg_one_notMem_closedSector hθ)
  have hev : ∀ (g g₀ : HInftyBanachAlg (openSector θ)) (c d : ℂ),
      g = g₀ + c • (1 : HInftyBanachAlg (openSector θ)) + d • R₁s →
      ∀ z ∈ openSector θ, bcfZeroExtend g.1 z = bcfZeroExtend g₀.1 z + c - d * (1 + z)⁻¹ :=
    fun g g₀ c d h z hz ↦ by
      rw [h, bcfZeroExtend_add_of_mem _ _ hz, bcfZeroExtend_add_of_mem _ _ hz,
        bcfZeroExtend_smul_of_mem _ _ hz, bcfZeroExtend_one_of_mem hz,
        bcfZeroExtend_smul_of_mem _ _ hz, bcfZeroExtend_of_mem R₁s.1 hz,
        coe_sectorResolvent_apply, show (-1 : ℂ) - z = -(1 + z) by ring, inv_neg]; ring
  constructor
  · intro hf; obtain ⟨f₀, hf₀, c, d, hdec⟩ := mem_extendedHInftySubalg_iff.mp hf
    obtain ⟨s, hs, K, hK, hfb⟩ := isSectorDecay_iff_min_rpow.mp (mem_hInftyZeroIdeal_iff.mp hf₀)
    refine ⟨c - d, c,
      ⟨min s 1, lt_min hs zero_lt_one, K + ‖d‖ * (Real.cos (θ / 2))⁻¹, by positivity, 1,
        zero_lt_one, fun z hz hzn ↦ ?_⟩,
      ⟨min s 1, lt_min hs zero_lt_one, K + ‖d‖ * (Real.cos (θ / 2))⁻¹, by positivity, 1,
        zero_lt_one, fun z hz hzn ↦ ?_⟩⟩
    · rw [show bcfZeroExtend f.1 z - (c - d) = bcfZeroExtend f₀.1 z + d * (z * (1 + z)⁻¹) by
        rw [hev f f₀ c d hdec z hz]; have := h1z_ne z hz; field_simp [this]; ring]
      have h1 := ((hfb z hz).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
          (norm_pos_iff.mpr (mem_openSector_iff.mp hz).1) hzn.le (min_le_left s 1)) hK.le)
      have h2 := (norm_mul d _).trans_le ((mul_le_mul_of_nonneg_left
        (hbd_z (min_le_right s 1) hz hzn.le) (norm_nonneg d)).trans_eq (mul_assoc _ _ _).symm)
      exact (norm_add_le _ _).trans (by linarith)
    · rw [show bcfZeroExtend f.1 z - c = bcfZeroExtend f₀.1 z - d * (1 + z)⁻¹ by
        rw [hev f f₀ c d hdec z hz]; ring]
      have h1 := ((hfb z hz).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hzn.le
          (neg_le_neg (min_le_left s 1))) hK.le)
      have h2 := (norm_mul d _).trans_le ((mul_le_mul_of_nonneg_left
        (hbd_i (min_le_right s 1) hz hzn.le) (norm_nonneg d)).trans_eq (mul_assoc _ _ _).symm)
      exact (norm_sub_le _ _).trans (by linarith)
  · rintro ⟨l₀, lInf, ⟨α, hα, C₀, hC₀, r₀, hr₀, h0b⟩, ⟨β, hβ, C₁, hC₁, R₁, hR₁, hInfb⟩⟩
    set d : ℂ := lInf - l₀; set f₀ : HInftyBanachAlg (openSector θ) := f - lInf • 1 - d • R₁s
    have hf_eq : f = f₀ + lInf • (1 : HInftyBanachAlg (openSector θ)) + d • R₁s := by
      dsimp only [f₀]; abel
    have hf₀_ev : ∀ z ∈ openSector θ,
        bcfZeroExtend f₀.1 z = bcfZeroExtend f.1 z - lInf + d * (1 + z)⁻¹ := fun z hz ↦ by
      linear_combination -(hev f f₀ lInf d hf_eq z hz)
    refine mem_extendedHInftySubalg_iff.mpr ⟨f₀, mem_hInftyZeroIdeal_iff.mpr ?_, lInf, d, hf_eq⟩
    refine isSectorDecay_of_bounds_at_zero_and_top (α := min α 1) (β := min β 1)
      (C₀ := C₀ + ‖d‖ * (Real.cos (θ / 2))⁻¹) (C₁ := C₁ + ‖d‖ * (Real.cos (θ / 2))⁻¹)
      (M := ‖f₀‖) (lt_min hα zero_lt_one) (lt_min hβ zero_lt_one) (by positivity)
      (by positivity) (norm_nonneg f₀) (fun z hz ↦ norm_bcfZeroExtend_le_of_mem_openSector f₀ hz)
      ⟨min r₀ 1, lt_min hr₀ zero_lt_one, fun z hz hzn ↦ ?_⟩
      ⟨max R₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1), fun z hz hzn ↦ ?_⟩
    · have hle1 : ‖z‖ ≤ 1 := hzn.le.trans (min_le_right r₀ 1)
      rw [show bcfZeroExtend f₀.1 z = (bcfZeroExtend f.1 z - l₀) - d * (z * (1 + z)⁻¹) by
        rw [hf₀_ev z hz]; have := h1z_ne z hz; dsimp only [d]; field_simp [this]; ring]
      have h1 := (h0b z hz (lt_of_lt_of_le hzn (min_le_left r₀ 1))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
          (norm_pos_iff.mpr (mem_openSector_iff.mp hz).1) hle1 (min_le_left α 1)) hC₀)
      have h2 := (norm_mul d _).trans_le ((mul_le_mul_of_nonneg_left
        (hbd_z (min_le_right α 1) hz hle1) (norm_nonneg d)).trans_eq (mul_assoc _ _ _).symm)
      exact (norm_sub_le _ _).trans (by linarith)
    · have hge1 : 1 ≤ ‖z‖ := (le_max_right R₁ 1).trans hzn.le; rw [hf₀_ev z hz]
      have h1 := (hInfb z hz (lt_of_le_of_lt (le_max_left R₁ 1) hzn)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hge1 (neg_le_neg (min_le_left β 1))) hC₁)
      have h2 := (norm_mul d _).trans_le ((mul_le_mul_of_nonneg_left
        (hbd_i (min_le_right β 1) hz hge1) (norm_nonneg d)).trans_eq (mul_assoc _ _ _).symm)
      exact (norm_add_le _ _).trans (by linarith)

/-- **Holomorphic-at-$0$ criterion for $\widetilde{H}^\infty_0(\Sigma_\theta)$**: bounded
holomorphy on $\Sigma_\theta$, differentiability at $0$, and $O(\|z\|^{-\beta})$ decay at $\infty$
imply `toHInftyBanachAlg hF ∈ extendedHInftySubalg θ hθ`. -/
theorem mem_extendedHInftySubalg_of_differentiableAt_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π)
    {F : ℂ → ℂ} (hF : IsBoundedHolomorphicOn (openSector θ) F) (h0 : DifferentiableAt ℂ F 0)
    {lInf : ℂ} {β C₁ R₁ : ℝ} (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hR₁ : 0 < R₁)
    (hInf : ∀ z ∈ openSector θ, R₁ < ‖z‖ → ‖F z - lInf‖ ≤ C₁ * ‖z‖ ^ (-β)) :
    toHInftyBanachAlg hF ∈ extendedHInftySubalg θ hθ := by
  rw [mem_extendedHInftySubalg_iff_polynomialLimits hθ0 hθ]
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp <| show
      ∀ᶠ z in 𝓝 (0 : ℂ), ‖F z - F 0‖ ≤ (‖deriv F 0‖ + 1) * ‖z‖ by
    filter_upwards [(h0.hasDerivAt.isLittleO).bound zero_lt_one] with z hz
    simp only [sub_zero, one_mul, smul_eq_mul] at hz
    have htri := norm_sub_le (F z - F 0 - z * deriv F 0) (-(z * deriv F 0))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_mul] at htri; linarith
  refine ⟨F 0, lInf, ⟨1, zero_lt_one, ‖deriv F 0‖ + 1, by positivity, r₀, hr₀, fun z hz hzn ↦ by
      rw [bcfZeroExtend_of_mem _ hz, coe_toHInftyBanachAlg_apply, Real.rpow_one]
      exact hball (by simpa [dist_eq_norm] using hzn)⟩,
    ⟨β, hβ, C₁, hC₁, R₁, hR₁, fun z hz hzn ↦ by
      rw [bcfZeroExtend_of_mem _ hz, coe_toHInftyBanachAlg_apply]; exact hInf z hz hzn⟩⟩

/-- The **extended Dunford–Riesz class** $\mathcal{E}$ for $\pi / 2$-sectorial operators. -/
def IsExtendedDunfordRiesz (F : ℂ → ℂ) : Prop :=
  ∃ θ : ℝ, ∃ hθ : θ ∈ Ioo (π / 2) π, ∃ hF : IsBoundedHolomorphicOn (openSector θ) F,
    toHInftyBanachAlg hF ∈ extendedHInftySubalg θ hθ.2

@[simp, grind =] lemma isExtendedDunfordRiesz_iff {F : ℂ → ℂ} :
    IsExtendedDunfordRiesz F ↔
      ∃ θ : ℝ, ∃ hθ : θ ∈ Ioo (π / 2) π, ∃ hF : IsBoundedHolomorphicOn (openSector θ) F,
        toHInftyBanachAlg hF ∈ extendedHInftySubalg θ hθ.2 := Iff.rfl

/-- The **shifted extended Dunford–Riesz class** $\mathcal{E}_a$. -/
def IsExtendedDunfordRieszShift (a : ℝ) (F : ℂ → ℂ) : Prop :=
  IsExtendedDunfordRiesz (fun z ↦ F (z - (a : ℂ)))

@[simp, grind =] lemma isExtendedDunfordRieszShift_iff {a : ℝ} {F : ℂ → ℂ} :
    IsExtendedDunfordRieszShift a F ↔ IsExtendedDunfordRiesz (fun z ↦ F (z - (a : ℂ))) := Iff.rfl

lemma isExtendedDunfordRieszShift_zero_iff {F : ℂ → ℂ} :
    IsExtendedDunfordRieszShift 0 F ↔ IsExtendedDunfordRiesz F := by
  simp [IsExtendedDunfordRieszShift]

/-- For $f = f_0 + c \cdot 1 + d \cdot R_{-1} \in \widetilde{H}^\infty_0(\Sigma_\theta)$
($0 < \theta < \pi$), $\lim_{t \to 0^+} f(t) = c - d$ and $\lim_{t \to +\infty} f(t) = c$. -/
theorem extendedHInftySubalg_limit_zero_and_top {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π)
    {f f₀ : HInftyBanachAlg (openSector θ)} (hf₀ : f₀ ∈ HInftyZeroIdeal θ) {c d : ℂ}
    (heq : f = f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
      d • sectorResolvent θ (neg_one_notMem_closedSector hθ)) :
    Tendsto (fun t : ℝ ↦ bcfZeroExtend f.1 (t : ℂ)) (𝓝[>] 0) (𝓝 (c - d)) ∧
    Tendsto (fun t : ℝ ↦ bcfZeroExtend f.1 (t : ℂ)) atTop (𝓝 c) := by
  obtain ⟨s, hs, M, hM, hb⟩ := isSectorDecay_iff_min_rpow.mp (mem_hInftyZeroIdeal_iff.mp hf₀)
  have hev : ∀ t : ℝ, 0 < t → bcfZeroExtend f.1 (t : ℂ) =
      bcfZeroExtend f₀.1 (t : ℂ) + c + d * ((-1 : ℂ) - (t : ℂ))⁻¹ := fun t ht ↦ by
    have hm := ofReal_mem_openSector ht hθ0
    rw [heq, bcfZeroExtend_add_of_mem _ _ hm, bcfZeroExtend_add_of_mem _ _ hm,
      bcfZeroExtend_smul_of_mem _ _ hm, bcfZeroExtend_one_of_mem hm,
      bcfZeroExtend_smul_of_mem _ _ hm,
      bcfZeroExtend_of_mem (sectorResolvent θ (neg_one_notMem_closedSector hθ)).1 hm,
      coe_sectorResolvent_apply, mul_one]
  have hbf : ∀ t : ℝ, 0 < t → ‖bcfZeroExtend f₀.1 (t : ℂ)‖ ≤ M * min (t ^ s) (t ^ (-s)) :=
    fun t ht ↦ by
      simpa [norm_real, Real.norm_of_nonneg ht.le] using hb (t : ℂ) (ofReal_mem_openSector ht hθ0)
  refine ⟨?_, ?_⟩
  · have hf₀_lim : Tendsto (fun t : ℝ ↦ bcfZeroExtend f₀.1 (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦
          (hbf t ht).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le))
        (by simpa [Real.zero_rpow hs.ne'] using
          (((Real.continuous_rpow_const hs.le).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul M)
    have hR_lim : Tendsto (fun t : ℝ ↦ ((-1 : ℂ) - (t : ℂ))⁻¹) (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ ((-1 : ℂ) - (t : ℂ))⁻¹) 0 :=
        (continuousAt_const.sub continuous_ofReal.continuousAt).inv₀ (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb : Tendsto (fun t : ℝ ↦
        bcfZeroExtend f₀.1 (t : ℂ) + c + d * ((-1 : ℂ) - (t : ℂ))⁻¹) (𝓝[>] 0) (𝓝 (c - d)) := by
      simpa only [zero_add, mul_neg, mul_one, ← sub_eq_add_neg] using
        (hf₀_lim.add (tendsto_const_nhds (x := c))).add (hR_lim.const_mul d)
    exact hcomb.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hev t ht).symm)
  · have hf₀_lim : Tendsto (fun t : ℝ ↦ bcfZeroExtend f₀.1 (t : ℂ)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
          (hbf t ht).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le))
        (by simpa using (tendsto_rpow_neg_atTop hs).const_mul M)
    have hR_lim : Tendsto (fun t : ℝ ↦ ((-1 : ℂ) - (t : ℂ))⁻¹) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [id]; rw [norm_inv, one_div]; refine inv_anti₀ ht ?_
      have h := (abs_le.mp (abs_re_le_norm ((-1 : ℂ) - (t : ℂ)))).1
      simp only [sub_re, neg_re, one_re, ofReal_re] at h; linarith
    have hcomb : Tendsto (fun t : ℝ ↦
        bcfZeroExtend f₀.1 (t : ℂ) + c + d * ((-1 : ℂ) - (t : ℂ))⁻¹) atTop (𝓝 c) := by
      simpa only [zero_add, mul_zero, add_zero] using
        (hf₀_lim.add (tendsto_const_nhds (x := c))).add (hR_lim.const_mul d)
    exact hcomb.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hev t ht).symm)
end Complex

/-! ### Part 3: Complex Laplace transform of measures on $[0, \infty)$ -/
namespace MeasureTheory

/-- Complex Laplace transform $\mathcal{L}\nu(z) = \int_{[0,\infty)} e^{-zt}\,\mathrm{d}\nu(t)$. -/
def laplaceMeasure (ν : Measure ℝ) (z : ℂ) : ℂ := ∫ t in Ici (0 : ℝ), exp (-z * (t : ℂ)) ∂ν

/-- Unfolding lemma for `laplaceMeasure`. -/
lemma laplaceMeasure_def (ν : Measure ℝ) (z : ℂ) :
    laplaceMeasure ν z = ∫ t in Ici (0 : ℝ), exp (-z * (t : ℂ)) ∂ν := rfl

@[simp, grind =] lemma laplaceMeasure_zero (ν : Measure ℝ) :
    laplaceMeasure ν 0 = ((ν.real (Ici (0 : ℝ))) : ℂ) := by simp [laplaceMeasure_def, Measure.real]

/-- Exponential integrability of $e^{-zt}$ on $[0, \infty)$ for $\mathrm{Re}\, z \ge -a$. -/
lemma integrableOn_exp_neg_mul_of_re_ge {ν : Measure ℝ} {a : ℝ}
    (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν) {z : ℂ} (hz : -a ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-z * (t : ℂ))) (Ici 0) ν :=
  hν.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ici).mono fun t (ht : 0 ≤ t) ↦ by
    rw [Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht))

/-- Exponentially tilting $\nu$ by $e^{at}$ shifts its Laplace transform to $z - a$. -/
theorem laplaceMeasure_tilted (ν : Measure ℝ) (a : ℝ) (z : ℂ) :
    laplaceMeasure (ν.withDensity (fun t ↦ ENNReal.ofReal (Real.exp (a * t)))) z =
      laplaceMeasure ν (z - (a : ℂ)) := by
  have hmeas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (a * t))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [laplaceMeasure_def, laplaceMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ici]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul, Complex.ofReal_exp,
    ← Complex.exp_add]; congr 1; push_cast; ring
end MeasureTheory

/-! ### Part 4: Strong Bochner semigroup average and Haase Proposition 3.3.2 -/
namespace TauCeti.Semigroups.StronglyContinuousSemigroup
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Integrability of the orbit $t \mapsto S(t) x$ on $[0, \infty)$ with respect to $\nu$. -/
lemma integrableOn_semigroup_orbit (S : StronglyContinuousSemigroup X) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : Measure ℝ} (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν) (x : X) :
    IntegrableOn (fun t : ℝ ↦ S.realOperator t x) (Ici 0) ν :=
  (hν.const_mul (M * ‖x‖)).mono'
    ((S.realOperator_continuousOn_Ici x).aestronglyMeasurable measurableSet_Ici)
    ((ae_restrict_mem measurableSet_Ici).mono fun t (ht : 0 ≤ t) ↦
      ((S.realOperator t).le_opNorm x).trans <|
        (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x)).trans_eq (by ring))

/-- Strong Bochner semigroup average $U_\nu x = \int_{[0, \infty)} S(t) x\,\mathrm{d}\nu(t)$. -/
def semigroupAverage (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {a M : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : Measure ℝ} (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν) :
    X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t in Ici (0 : ℝ), S.realOperator t x ∂ν
      map_add' := fun x y ↦ by
        simp only [ContinuousLinearMap.map_add]
        exact integral_add (S.integrableOn_semigroup_orbit hbound hν x)
          (S.integrableOn_semigroup_orbit hbound hν y)
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, hS.realOperator_map_smul]
        exact integral_smul c (fun t : ℝ ↦ S.realOperator t x) }
    (M * ∫ t in Ici (0 : ℝ), Real.exp (a * t) ∂ν) (fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_integral_le_of_norm_le (hν.const_mul (M * ‖x‖))
        ((ae_restrict_mem measurableSet_Ici).mono fun t (ht : 0 ≤ t) ↦
          ((S.realOperator t).le_opNorm x).trans <|
            (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x)).trans_eq (by ring))).trans_eq
        (by rw [integral_const_mul]; ring))

@[simp, grind =] lemma semigroupAverage_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : Measure ℝ} (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν) (x : X) :
    S.semigroupAverage hS hbound hν x = ∫ t in Ici (0 : ℝ), S.realOperator t x ∂ν := rfl

/-- Operator-norm bound for the strong Bochner semigroup average `semigroupAverage`. -/
lemma norm_semigroupAverage_le (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {a M : ℝ} (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : Measure ℝ} (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν) :
    ‖S.semigroupAverage hS hbound hν‖ ≤ M * ∫ t in Ici (0 : ℝ), Real.exp (a * t) ∂ν :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by
    simpa using (norm_nonneg (S.realOperator 0)).trans (hbound 0 le_rfl))
    (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ Real.exp_nonneg _)) _

/-! #### Private Bromwich, Cauchy-contour, and shift helpers for Haase Proposition 3.3.2 -/

private def zLine (c y : ℝ) : ℂ := (c : ℂ) + (y : ℂ) * I

private lemma continuous_zLine (c : ℝ) : Continuous (zLine c) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma continuous_sectorRay (γ : ℝ) : Continuous (sectorRay γ) := by
  rw [show sectorRay γ = fun t : ℝ ↦ (t : ℂ) * exp ((γ : ℂ) * I) from
    funext (Complex.sectorRay_def γ)]
  exact Complex.continuous_ofReal.mul continuous_const

private def rectBoundaryInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (zLine x c)) - (∫ x : ℝ in a..b, f (zLine x d)) +
    I * (∫ y : ℝ in c..d, f (zLine b y)) - I * (∫ y : ℝ in c..d, f (zLine a y))

private lemma rectBoundaryInt_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc c d)) : rectBoundaryInt f a b c d = 0 := by
  simpa [rectBoundaryInt, zLine, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (zLine a c) (zLine b d)
      (by simpa [zLine] using hf)

private lemma integrable_inv_one_add_sq_vert (c : ℝ) (hc : -1 < c) :
    Integrable (fun y : ℝ ↦ ((1 + zLine c y) ^ 2)⁻¹) := by
  have ha : 0 < 1 + c := by linarith
  have hcont : Continuous (fun y : ℝ ↦ ((1 + zLine c y) ^ 2)⁻¹) :=
    ((continuous_const.add (continuous_zLine c)).pow 2).inv₀ fun y ↦
      pow_ne_zero 2 fun h0 ↦ by have h := congrArg Complex.re h0; simp [zLine] at h; linarith
  have hdom : Integrable (fun y : ℝ ↦ ((1 + c) ^ 2 + y ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul ((1 + c) ^ 2)⁻¹
      ).congr (Eventually.of_forall fun y ↦ by dsimp only; field_simp [ha.ne'])
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [norm_inv, norm_pow, Complex.sq_norm, Complex.normSq_apply,
    show (1 + zLine c y).re = 1 + c by simp [zLine],
    show (1 + zLine c y).im = y by simp [zLine], sq, sq]

private lemma bromwich_inv_one_add_sq (u : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ y : ℝ, exp (zLine (1 / 2) y * (u : ℂ)) * ((1 + zLine (1 / 2) y) ^ 2)⁻¹ =
      if 0 ≤ u then ((u * Real.exp (-u) : ℝ) : ℂ) else 0 := by
  let h : ℝ → ℂ := fun t ↦ if 0 ≤ t then ((t * Real.exp (-(3 / 2 * t)) : ℝ) : ℂ) else 0
  have hh_cont : Continuous h := Continuous.if_le (by fun_prop) continuous_const continuous_const
    continuous_id fun t ht ↦ by simp [← ht]
  have hh_int : Integrable h := by
    have h1 : IntegrableOn (fun t : ℝ ↦ ((t * Real.exp (-(3 / 2 * t)) : ℝ) : ℂ)) (Ioi 0) :=
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 (by norm_num : (0 : ℝ) < 3 / 2)).congr_fun
        (fun t _ ↦ congrArg (· * _) (pow_one t)) measurableSet_Ioi).ofReal
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨(integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
      (fun t (ht : t ≤ 0) ↦ by rcases ht.eq_or_lt with rfl | hlt <;> simp [h, not_le.mpr, *])
      measurableSet_Iic, h1.congr_fun (fun t (ht : 0 < t) ↦ by simp [h, ht.le]) measurableSet_Ioi⟩
  have hFh : ∀ ξ : ℝ, FourierTransform.fourier h ξ =
      ((3 / 2 : ℂ) + (2 * π * ξ : ℂ) * I)⁻¹ ^ 2 := fun ξ ↦ by
    rw [Real.fourier_real_eq]
    have hi : Integrable (fun t : ℝ ↦ Real.fourierChar (-(t * ξ)) • h t) :=
      hh_int.norm.mono' ((Real.continuous_fourierChar.comp (continuous_id.mul continuous_const
        ).neg).smul hh_cont).aestronglyMeasurable (Eventually.of_forall fun t ↦ by
          rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero (fun t ht ↦ by
        rcases (mem_Iic.mp ht).eq_or_lt with rfl | hlt <;> simp [h, not_le.mpr, *]), zero_add]
    set a : ℂ := (3 / 2 : ℂ) + (2 * π * ξ : ℂ) * I
    have ha_re : 0 < a.re := by simp [a]
    have ha_ne : a ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [a] at this
    rw [show ∫ t in Ioi (0 : ℝ), Real.fourierChar (-(t * ξ)) • h t =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) * exp (-a * (t : ℂ)) from
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        simp only [h, ht.le, ↓reduceIte, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_exp]
        rw [← mul_assoc, mul_comm (exp _) (t : ℂ), mul_assoc, ← Complex.exp_add]
        congr 2; dsimp only [a]; push_cast; ring]
    let F : ℝ → ℂ := fun t ↦ -((t : ℂ) * a⁻¹ + a⁻¹ ^ 2) * exp (-a * (t : ℂ))
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F ((t : ℂ) * exp (-a * (t : ℂ))) t := fun t _ ↦ by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have h1 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) * a⁻¹ + a⁻¹ ^ 2)) (-a⁻¹) t := by
        simpa only [one_mul, Pi.neg_def] using ((hid.mul_const a⁻¹).add_const (a⁻¹ ^ 2)).neg
      have h2 : HasDerivAt (fun s : ℝ ↦ exp (-a * (s : ℂ))) (exp (-a * (t : ℂ)) * (-a)) t := by
        simpa only [mul_one] using (hid.const_mul (-a)).cexp
      refine (h1.mul h2).congr_deriv ?_; field_simp [ha_ne]; ring
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * exp (-a * (t : ℂ))) (Ioi 0) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 ha_re).mono' (by fun_prop)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp, pow_one,
            show (-a * (t : ℂ)).re = -(a.re * t) by simp])
    have hlim_F : Tendsto F atTop (𝓝 0) := by
      have h_lin : Tendsto (fun t : ℝ ↦ t * Real.exp (-(a.re * t))) atTop (𝓝 0) := by
        simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a.re ha_re
      have h_c : Tendsto (fun t : ℝ ↦ Real.exp (-(a.re * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <|
          tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha_re)
      have hsum : Tendsto (fun t : ℝ ↦ ‖a⁻¹‖ * (t * Real.exp (-(a.re * t))) +
          ‖a⁻¹ ^ 2‖ * Real.exp (-(a.re * t))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (h_lin.const_mul ‖a⁻¹‖).add (h_c.const_mul ‖a⁻¹ ^ 2‖)
      have ht1 : Tendsto (fun t : ℝ ↦ (‖a⁻¹‖ * t + ‖a⁻¹ ^ 2‖) * Real.exp (-(a.re * t)))
          atTop (𝓝 0) := hsum.congr fun t ↦ by ring
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) ht1
      dsimp only [F]; rw [norm_mul, norm_neg, Complex.norm_exp,
        show (-a * (t : ℂ)).re = -(a.re * t) by simp]
      exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans_eq (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, mul_comm])) (Real.exp_nonneg _)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_rhs hlim_F]; simp [F]
  have hFh_int : Integrable (FourierTransform.fourier h) :=
    ((integrable_inv_one_add_sq_vert (1 / 2) (by norm_num)).comp_mul_left'
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)).congr (Eventually.of_forall fun ξ ↦ by
        rw [hFh ξ, inv_pow]; dsimp only [zLine]; congr 2; push_cast; ring)
  have hu := congrFun (hh_cont.fourierInv_fourier_eq hh_int hFh_int) u
  rw [Real.fourierInv_eq'] at hu; simp_rw [hFh, RCLike.inner_apply, conj_trivial, smul_eq_mul] at hu
  have hchg := Measure.integral_comp_mul_left (fun y : ℝ ↦
    exp ((y : ℂ) * I * (u : ℂ)) * ((3 / 2 : ℂ) + (y : ℂ) * I)⁻¹ ^ 2) (2 * π)
  rw [abs_inv, abs_of_pos Real.two_pi_pos, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hchg
  rw [show (∫ ξ : ℝ, exp (↑(2 * π * (u * ξ)) * I) * ((3 / 2 : ℂ) + (2 * π * ξ : ℂ) * I)⁻¹ ^ 2) =
      (2 * π : ℂ)⁻¹ * ∫ y : ℝ, exp ((y : ℂ) * I * (u : ℂ)) * ((3 / 2 : ℂ) + (y : ℂ) * I)⁻¹ ^ 2 by
    rw [← hchg]; congr 1; ext ξ; congr 1 <;> [congr 1; congr 2] <;> (push_cast; ring)] at hu
  have hmul : (2 * π : ℂ)⁻¹ *
      ∫ y : ℝ, exp (zLine (1 / 2) y * (u : ℂ)) * ((1 + zLine (1 / 2) y) ^ 2)⁻¹ =
      exp (((1 / 2 * u : ℝ) : ℂ)) * h u := by
    rw [← hu, ← mul_assoc, mul_comm (exp _) _, mul_assoc]; congr 1
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show (1 : ℂ) + zLine (1 / 2) y = (3 / 2 : ℂ) + (y : ℂ) * I by
      dsimp only [zLine]; push_cast; ring, inv_pow, ← mul_assoc, ← Complex.exp_add]
    congr 2; dsimp only [zLine]; push_cast; ring
  rw [hmul]; dsimp only [h]; split_ifs with h0
  · simp only [Complex.ofReal_mul, Complex.ofReal_exp]
    rw [← mul_assoc, mul_comm (exp _) (u : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [mul_zero]

private lemma scalar_sectorContour_eq_verticalLine {θ φ s : ℝ}
    (hφ_lo : π / 2 < φ) (hφ_hi : φ < θ) (hθ : θ < π) (hs : 0 < s)
    {k : ℂ → ℂ} (hk_diff : DifferentiableOn ℂ k (openSector θ))
    {C : ℝ} (hC : 0 ≤ C) (hk_bd : ∀ z ∈ openSector θ, ‖k z‖ ≤ C / (1 + ‖z‖) ^ 2) :
    -((2 * π * I : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
        (k (sectorRay (-φ) t) * exp (sectorRay (-φ) t * (s : ℂ)) * exp (-(φ : ℂ) * I) -
         k (sectorRay φ t) * exp (sectorRay φ t * (s : ℂ)) * exp ((φ : ℂ) * I))) =
      (2 * π : ℂ)⁻¹ * ∫ y : ℝ, k (zLine (1 / 2) y) * exp (zLine (1 / 2) y * (s : ℂ)) := by
  have hφ0 : 0 < φ := by linarith [Real.pi_pos]
  let h : ℂ → ℂ := fun z ↦ k z * exp (z * (s : ℂ)); let eI : ℝ → ℂ := fun γ ↦ exp ((γ : ℂ) * I)
  let r := sectorRay; have mI : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have hh_diff : DifferentiableOn ℂ h (openSector θ) :=
    hk_diff.mul (Complex.differentiable_exp.differentiableOn.comp
      (differentiableOn_id.mul (differentiableOn_const (s : ℂ))) (mapsTo_univ _ _))
  have hhalf_mem : ∀ z : ℂ, 0 < z.re → z ∈ openSector θ := fun z hz ↦
    Complex.mem_openSector_iff.mpr ⟨fun h0 ↦ by simp [h0] at hz,
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)).trans (hφ_lo.trans hφ_hi)⟩
  have hyI_mem : ∀ y : ℝ, y ≠ 0 → (y : ℂ) * I ∈ openSector θ := fun y hy ↦ by
    refine Complex.mem_openSector_iff.mpr
      ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero, ?_⟩
    rcases lt_or_gt_of_ne hy with hyn | hyp
    · rw [show (y : ℂ) * I = ((-y : ℝ) : ℂ) * (-I) by push_cast; ring,
        Complex.arg_real_mul _ (neg_pos.mpr hyn), Complex.arg_neg_I, abs_neg,
        abs_of_pos (by positivity)]; exact hφ_lo.trans hφ_hi
    · rw [Complex.arg_real_mul _ hyp, Complex.arg_I, abs_of_pos (by positivity)]
      exact hφ_lo.trans hφ_hi
  have hexp_ray_le : ∀ γ : ℝ, |γ| ∈ Icc (π / 2) φ → ∀ t : ℝ, 0 ≤ t →
      ‖exp (r γ t * (s : ℂ))‖ ≤ 1 := fun γ hγ t ht ↦ by
    have hcos_le0 : Real.cos γ ≤ 0 := by
      rw [← Real.cos_abs γ]; exact Real.cos_nonpos_of_pi_div_two_le_of_le hγ.1
        (hγ.2.trans (hφ_hi.le.trans (by linarith [Real.pi_pos])))
    rw [Complex.norm_exp, show (r γ t * (s : ℂ)).re = t * Real.cos γ * s by
      simp [r, Complex.sectorRay_def, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im],
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht hcos_le0) hs.le
  have hray_int : ∀ γ : ℝ, |γ| ∈ Icc (π / 2) φ →
      IntegrableOn (fun t : ℝ ↦ h (r γ t) * eI γ) (Ioi 0) := fun γ hγ ↦ by
    have hγθ : |γ| < θ := hγ.2.trans_lt hφ_hi
    refine (integrable_inv_one_add_sq.const_mul C).integrableOn.mono'
      (((hh_diff.continuousOn.comp (continuous_sectorRay γ).continuousOn fun t ht ↦
        Complex.sectorRay_mem_openSector ht hγθ).mul continuousOn_const).aestronglyMeasurable mI)
      ((ae_restrict_mem mI).mono fun t (ht : 0 < t) ↦ ?_)
    have hk_t : ‖k (r γ t)‖ ≤ C / (1 + t) ^ 2 := by
      simpa only [r, Complex.norm_sectorRay γ ht.le] using
        hk_bd _ (Complex.sectorRay_mem_openSector ht hγθ)
    dsimp only [h, eI]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← div_eq_mul_inv]
    exact (mul_le_mul hk_t (hexp_ray_le γ hγ t ht.le) (norm_nonneg _) (by positivity)).trans
      (by rw [mul_one]; exact div_le_div_of_nonneg_left hC (by positivity) (by nlinarith))
  have hray_deform : ∀ γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → (∀ γ ∈ Icc γ₁ γ₂, |γ| ∈ Icc (π / 2) φ) →
      ∫ t in Ioi (0 : ℝ), h (r γ₁ t) * eI γ₁ = ∫ t in Ioi (0 : ℝ), h (r γ₂ t) * eI γ₂ :=
    fun γ₁ γ₂ h12 hstrip ↦ by
      let G : ℂ → ℂ := fun w ↦ h (exp w) * exp w
      have hrect : ∀ n : ℕ, rectBoundaryInt G (-(n : ℝ)) (n : ℝ) γ₁ γ₂ = 0 := fun n ↦
        rectBoundaryInt_eq_zero <| (hh_diff.comp Complex.differentiable_exp.differentiableOn
          fun w hw ↦ by
            have hw2 : w.im ∈ uIcc γ₁ γ₂ := hw.2; rw [uIcc_of_le h12] at hw2
            rw [show exp w = r w.im (Real.exp w.re) by dsimp only [r]; rw [Complex.sectorRay_def,
              Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]]
            exact Complex.sectorRay_mem_openSector (Real.exp_pos _)
              ((hstrip w.im hw2).2.trans_lt hφ_hi)).mul Complex.differentiable_exp.differentiableOn
      have hhoriz : ∀ γ : ℝ, |γ| ∈ Icc (π / 2) φ →
          Tendsto (fun n : ℕ ↦ ∫ x : ℝ in -(n : ℝ)..(n : ℝ), G (zLine x γ)) atTop
            (𝓝 (∫ t in Ioi (0 : ℝ), h (r γ t) * eI γ)) := fun γ hγ ↦ by
        let fγ : ℝ → ℂ := fun t ↦ h (r γ t) * eI γ; have hi := hray_int γ hγ
        have h1 : Tendsto (fun n : ℕ ↦ ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), fγ t)
            atTop (𝓝 (∫ t in Ioi (0 : ℝ), fγ t)) := by
          simp_rw [show ∀ n : ℕ, ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), fγ t =
              ∫ t in Ioi (0 : ℝ), (Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))).indicator fγ t
            from fun n ↦ by
              rw [intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith)),
                ← integral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
                inter_eq_right.mpr fun t (ht : t ∈ Ioc _ _) ↦ lt_trans (Real.exp_pos _) ht.1,
                integral_indicator measurableSet_Ioc]]
          refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖fγ t‖)
            (Eventually.of_forall fun _ ↦ hi.aestronglyMeasurable.indicator measurableSet_Ioc)
            (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
              norm_indicator_le_norm_self _ _) hi.norm ((ae_restrict_mem mI).mono fun t ht ↦
              tendsto_const_nhds.congr' <| by
                filter_upwards [((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
                    tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds ht),
                  (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
                    (eventually_ge_atTop t)] with n hn1 hn2
                exact (indicator_of_mem (s := Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)))
                  (mem_Ioc.mpr ⟨hn1, hn2⟩) fγ).symm)
        refine h1.congr fun n ↦ ?_
        rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
          Real.continuous_exp.continuousOn (fun x _ ↦ Real.hasDerivAt_exp x)
          (fun x _ ↦ (Real.exp_pos x).le)]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [G, fγ, eI, zLine, r, Function.comp_apply]
        rw [Complex.real_smul, Complex.sectorRay_def, Complex.ofReal_exp, ← Complex.exp_add,
          mul_comm (exp (x : ℂ)), mul_assoc, ← Complex.exp_add, add_comm ((γ : ℂ) * _)]
      have hvert : ∀ σ : ℝ, |σ| = 1 →
          Tendsto (fun n : ℕ ↦ I * ∫ y : ℝ in γ₁..γ₂, G (zLine (σ * (n : ℝ)) y)) atTop (𝓝 0) :=
        fun σ hσ ↦ by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun n ↦ ?_)
            (by simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
              tendsto_natCast_atTop_atTop).const_mul ((γ₂ - γ₁) * C))
          rw [norm_mul, Complex.norm_I, one_mul]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * Real.exp (-(n : ℝ)))
            fun y hy ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr h12)]; ring)
          rw [uIoc_of_le h12] at hy; have hy_cc : y ∈ Icc γ₁ γ₂ := ⟨hy.1.le, hy.2⟩
          set w : ℂ := zLine (σ * (n : ℝ)) y
          have hzw : exp w = r y (Real.exp (σ * (n : ℝ))) := by
            dsimp only [w, zLine, r]
            rw [Complex.sectorRay_def, Complex.ofReal_exp, ← Complex.exp_add]
          have hwn : ‖exp w‖ = Real.exp (σ * (n : ℝ)) := by rw [Complex.norm_exp]; simp [w, zLine]
          have hzm : exp w ∈ openSector θ := by
            rw [hzw]; exact Complex.sectorRay_mem_openSector (Real.exp_pos _)
              ((hstrip y hy_cc).2.trans_lt hφ_hi)
          dsimp only [G, h]; rw [norm_mul, norm_mul, hwn]
          have hbd1 : ‖k (exp w)‖ * ‖exp (exp w * (s : ℂ))‖ ≤
              (C / (1 + Real.exp (σ * (n : ℝ))) ^ 2) * 1 :=
            mul_le_mul (by simpa only [hwn] using hk_bd _ hzm)
              (by rw [hzw]; exact hexp_ray_le y (hstrip y hy_cc) _ (Real.exp_nonneg _))
              (norm_nonneg _) (by positivity)
          refine (mul_le_mul_of_nonneg_right hbd1 (Real.exp_nonneg _)).trans ?_
          rw [mul_one, div_mul_eq_mul_div, mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC
          rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
          · rw [one_mul, Real.exp_neg, div_le_iff₀ (by positivity)]
            exact (show Real.exp (n : ℝ) = (Real.exp (n : ℝ))⁻¹ * Real.exp (n : ℝ) ^ 2 by
              field_simp [(Real.exp_pos _).ne']).trans_le (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith) 2)
                (inv_nonneg.mpr (Real.exp_nonneg _)))
          · rw [neg_one_mul]
            exact div_le_self (Real.exp_nonneg _) (by nlinarith [Real.exp_nonneg (-(n : ℝ))])
      have hlim := ((hhoriz γ₁ (hstrip γ₁ ⟨le_rfl, h12⟩)).sub
        (hhoriz γ₂ (hstrip γ₂ ⟨h12, le_rfl⟩))).add
        (by simpa only [one_mul] using hvert 1 (by simp)) |>.sub
        (by simpa only [neg_one_mul] using hvert (-1) (by simp))
      simp only [add_zero, sub_zero] at hlim
      exact sub_eq_zero.mp <|
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hrect n).symm)
  have hlhs_eq : -((2 * π * I : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
        (k (r (-φ) t) * exp (r (-φ) t * (s : ℂ)) * exp (-(φ : ℂ) * I) -
         k (r φ t) * exp (r φ t * (s : ℂ)) * exp ((φ : ℂ) * I))) =
      (2 * π : ℂ)⁻¹ * ((∫ t in Ioi (0 : ℝ), h ((t : ℂ) * I)) +
        (∫ t in Ioi (0 : ℝ), h ((-(t : ℂ)) * I))) := by
    have hupper := hray_deform (π / 2) φ hφ_lo.le fun γ hγ ↦ by
      rw [abs_of_nonneg (le_trans (by positivity) hγ.1)]; exact hγ
    have hlower := hray_deform (-φ) (-(π / 2)) (neg_le_neg hφ_lo.le) fun γ hγ ↦ by
      rw [abs_of_nonpos (hγ.2.trans (by linarith [Real.pi_pos]))]
      exact ⟨by linarith [hγ.2], by linarith [hγ.1]⟩
    have hneg_exp : exp (-(φ : ℂ) * I) = eI (-φ) := by dsimp [eI]; push_cast; rfl
    have hI_φ := hray_int φ ⟨by rw [abs_of_pos hφ0]; exact hφ_lo.le, by rw [abs_of_pos hφ0]⟩
    have hI_nφ := hray_int (-φ)
      ⟨by rw [abs_neg, abs_of_pos hφ0]; exact hφ_lo.le, by rw [abs_neg, abs_of_pos hφ0]⟩
    rw [show ∫ t in Ioi (0 : ℝ),
        (k (r (-φ) t) * exp (r (-φ) t * (s : ℂ)) * exp (-(φ : ℂ) * I) -
         k (r φ t) * exp (r φ t * (s : ℂ)) * exp ((φ : ℂ) * I)) =
        (∫ t in Ioi (0 : ℝ), h (r (-(π / 2)) t) * eI (-(π / 2))) -
        (∫ t in Ioi (0 : ℝ), h (r (π / 2) t) * eI (π / 2)) by
      simp_rw [hneg_exp]; rw [integral_sub hI_nφ hI_φ, hlower, ← hupper]]
    have hexp_pos : exp (((π / 2 : ℝ) : ℂ) * I) = I := by
      simp [Complex.ofReal_div, Complex.exp_pi_div_two_mul_I]
    have hexp_neg : exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hexp_pos, Complex.inv_I]
    rw [show ∫ t in Ioi (0 : ℝ), h (r (π / 2) t) * eI (π / 2) =
        (∫ t in Ioi (0 : ℝ), h ((t : ℂ) * I)) * I by
      rw [← integral_mul_const]; exact setIntegral_congr_fun mI fun t _ ↦ by
        dsimp only [eI, r]; rw [Complex.sectorRay_def, hexp_pos],
      show ∫ t in Ioi (0 : ℝ), h (r (-(π / 2)) t) * eI (-(π / 2)) =
        -((∫ t in Ioi (0 : ℝ), h ((-(t : ℂ)) * I)) * I) by
      rw [← integral_mul_const, ← integral_neg]; exact setIntegral_congr_fun mI fun t _ ↦ by
        dsimp only [eI, r]; rw [Complex.sectorRay_def, hexp_neg]; simp only [mul_neg, neg_mul]]
    have h2pi_ne : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    field_simp [h2pi_ne, Complex.I_ne_zero]; ring
  rw [hlhs_eq]
  have hnorm_line : ∀ x y : ℝ, 0 < x → ‖h (zLine x y)‖ ≤ (C * Real.exp (x * s)) * (1 + y ^ 2)⁻¹ :=
    fun x y hx ↦ by
      have hy_le : |y| ≤ ‖zLine x y‖ := by simpa [zLine] using Complex.abs_im_le_norm (zLine x y)
      dsimp only [h]; rw [norm_mul, Complex.norm_exp,
        show (zLine x y * (s : ℂ)).re = x * s by simp [zLine], ← div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (hk_bd _ (hhalf_mem _ (by simp [zLine, hx])))
        (Real.exp_nonneg _)).trans <| by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [sq_abs y, abs_nonneg y, norm_nonneg (zLine x y)])
  have hvert_int : ∀ x : ℝ, 0 < x → Integrable (fun y : ℝ ↦ h (zLine x y)) := fun x hx ↦
    (integrable_inv_one_add_sq.const_mul (C * Real.exp (x * s))).mono'
      (hh_diff.continuousOn.comp_continuous (continuous_zLine x)
        fun y ↦ hhalf_mem _ (by simp [zLine, hx])).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hnorm_line x y hx)
  have hvert_shift : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ y : ℝ, h (zLine ε y) = ∫ y : ℝ, h (zLine (1 / 2) y) := fun ε hε hε2 ↦ by
    have hrect : ∀ n : ℕ, rectBoundaryInt h ε (1 / 2) (-(n : ℝ)) (n : ℝ) = 0 := fun n ↦
      rectBoundaryInt_eq_zero (hh_diff.mono fun z hz ↦ hhalf_mem z (lt_of_lt_of_le hε (by
        have h1 := hz.1; rw [uIcc_of_le hε2.le] at h1; exact h1.1)))
    have hhor : ∀ σ : ℝ, |σ| = 1 →
        Tendsto (fun n : ℕ ↦ ∫ x : ℝ in ε..(1 / 2 : ℝ), h (zLine x (σ * (n : ℝ)))) atTop (𝓝 0) :=
      fun σ hσ ↦ by
        have hlim_r : Tendsto (fun n : ℕ ↦
            (1 / 2 - ε) * (C * Real.exp (s / 2)) * (1 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)).const_mul
              ((1 / 2 - ε) * (C * Real.exp (s / 2)))
        refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_) hlim_r
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (C * Real.exp (s / 2)) * (1 / (n : ℝ) ^ 2)) fun x hx ↦ ?_).trans_eq
          (by rw [abs_of_pos (sub_pos.mpr hε2)]; ring)
        rw [uIoc_of_le hε2.le] at hx; set z : ℂ := zLine x (σ * (n : ℝ))
        have hzn : (n : ℝ) ≤ ‖z‖ := by
          simpa [z, zLine, abs_mul, hσ] using Complex.abs_im_le_norm z
        dsimp only [h]; rw [norm_mul, Complex.norm_exp,
          show (z * (s : ℂ)).re = x * s by simp [z, zLine]]
        have h1 : ‖k z‖ * Real.exp (x * s) ≤ (C / (1 + ‖z‖) ^ 2) * Real.exp (s / 2) :=
          mul_le_mul (hk_bd z (hhalf_mem z (by simp [z, zLine]; linarith [hx.1])))
            (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (Real.exp_nonneg _) (by positivity)
        exact h1.trans <| (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC
          (sq_pos_of_pos hn_pos) (pow_le_pow_left₀ hn_pos.le (by linarith) 2))
          (Real.exp_nonneg _)).trans_eq (by ring)
    have hnb : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hv_half := (intervalIntegral_tendsto_integral (hvert_int (1 / 2) (by norm_num))
      hnb tendsto_natCast_atTop_atTop).const_mul I
    have hv_eps := (intervalIntegral_tendsto_integral (hvert_int ε hε)
      hnb tendsto_natCast_atTop_atTop).const_mul I
    have hhb : Tendsto (fun n : ℕ ↦
        ∫ x : ℝ in ε..(1 / 2 : ℝ), h (zLine x (-(n : ℝ)))) atTop (𝓝 0) := by
      simpa only [neg_one_mul] using hhor (-1) (by simp)
    have hht : Tendsto (fun n : ℕ ↦
        ∫ x : ℝ in ε..(1 / 2 : ℝ), h (zLine x (n : ℝ))) atTop (𝓝 0) := by
      simpa only [one_mul] using hhor 1 (by simp)
    have hlim := ((hhb.sub hht).add hv_half).sub hv_eps; simp only [sub_self, zero_add] at hlim
    exact (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp (tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr fun n ↦ (show _ - _ + _ - _ = (0 : ℂ) from hrect n).symm)))).symm
  have hlim_eps : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, h (zLine (1 / ((n : ℝ) + 3)) y))
      atTop (𝓝 (∫ y : ℝ, h ((y : ℂ) * I))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ (C * Real.exp (s / 2)) * (1 + y ^ 2)⁻¹)
      (fun n ↦ (hvert_int _ (by positivity)).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul (C * Real.exp (s / 2)))
      (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
    · have hε_lt : (1 : ℝ) / ((n : ℝ) + 3) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact (hnorm_line _ y (by positivity)).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC) (by positivity)
    · filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by rw [ae_iff]; simp] with y hy
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, one_div]; ring_nf
      have harg : Tendsto (fun n : ℕ ↦ zLine (1 / ((n : ℝ) + 3)) y) atTop (𝓝 ((y : ℂ) * I)) := by
        simpa [zLine] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).add
          (tendsto_const_nhds (x := (y : ℂ) * I))
      exact (hh_diff.continuousOn.continuousAt
        ((Complex.isOpen_openSector θ).mem_nhds (hyI_mem y hy))).tendsto.comp harg
  have hImag_eq : ∫ y : ℝ, h ((y : ℂ) * I) = ∫ y : ℝ, h (zLine (1 / 2) y) :=
    tendsto_nhds_unique hlim_eps (tendsto_const_nhds.congr fun n ↦ (hvert_shift _ (by positivity)
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)).symm)
  have hI_int : Integrable (fun y : ℝ ↦ h ((y : ℂ) * I)) := by
    have hres_eq : (volume : Measure ℝ).restrict ({0}ᶜ : Set ℝ) = volume :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ h ((y : ℂ) * I)) volume := by
      rw [← hres_eq]; exact (hh_diff.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun y (hy : y ∈ ({0}ᶜ : Set ℝ)) ↦ hyI_mem y hy)).aestronglyMeasurable
        (measurableSet_singleton 0).compl
    refine (integrable_inv_one_add_sq.const_mul C).mono' hmeas
      ((show ∀ᵐ y : ℝ, y ≠ 0 by rw [ae_iff]; simp).mono fun y hy ↦ ?_)
    dsimp only [h]; rw [norm_mul, Complex.norm_exp,
      show ((y : ℂ) * I * (s : ℂ)).re = 0 by simp, Real.exp_zero, mul_one, ← div_eq_mul_inv]
    exact (by simpa using hk_bd _ (hyI_mem y hy) : ‖k _‖ ≤ C / (1 + |y|) ^ 2).trans
      (div_le_div_of_nonneg_left hC (by positivity) (by nlinarith [sq_abs y, abs_nonneg y]))
  congr 1
  have hsplit : ∫ y : ℝ, h ((y : ℂ) * I) =
      (∫ y in Iic (0 : ℝ), h ((y : ℂ) * I)) + (∫ y in Ioi (0 : ℝ), h ((y : ℂ) * I)) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) mI hI_int.integrableOn hI_int.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
  rw [← hImag_eq, hsplit, add_comm]; congr 1
  rw [setIntegral_congr_set (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
  have hneg := (MeasurableEquiv.neg ℝ).measurableEmbedding.setIntegral_map
    (μ := (volume : Measure ℝ)) (fun y : ℝ ↦ h ((y : ℂ) * I)) (Iio (0 : ℝ))
  have hmap_neg : Measure.map (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self (volume : Measure ℝ)
  rw [hmap_neg, show (MeasurableEquiv.neg ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by
    ext t; simp [MeasurableEquiv.neg]] at hneg
  rw [hneg]; exact setIntegral_congr_fun mI fun t _ ↦ by simp [MeasurableEquiv.neg]

private lemma resolvent_neg_one_sq_apply
    (B : StronglyContinuousSemigroup X) (hB : B.IsComplexLinear) {M : ℝ}
    (hb : B.HasGrowthBound 0 M) (x : X) :
    ((-(B.complexGenerator hB)).resolvent (-1)).comp ((-(B.complexGenerator hB)).resolvent (-1)) x =
      ∫ u in Ioi (0 : ℝ), (u * Real.exp (-u)) • B.realOperator u x := by
  have h1_mem := B.mem_resolventSet_complexGenerator hB hb (lambda := (1 : ℂ)) (by simp)
  rw [show (-(B.complexGenerator hB)).resolvent (-1) = -(B.complexGenerator hB).resolvent 1 by
    simpa using LinearPMap.resolvent_neg h1_mem, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.comp_neg, neg_neg]
  have hres1 : ((B.complexGenerator hB).resolvent 1).restrictScalars ℝ =
      B.resolvent hb 1 zero_lt_one := by
    simpa only [Complex.one_im, Complex.one_re, phaseShift_zero] using
      B.restrictScalars_resolvent_complexGenerator hB hb (lambda := (1 : ℂ)) (by simp)
  have hsq : (((B.complexGenerator hB).resolvent 1).comp ((B.complexGenerator hB).resolvent 1)) x =
      (B.resolvent hb 1 zero_lt_one ^ 2) x := by rw [sq, ContinuousLinearMap.mul_def, ← hres1]; rfl
  rw [hsq, B.resolvent_pow_succ_apply hb 1 zero_lt_one x]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, one_smul, pow_one, one_mul]

private lemma integral_Ioi_shift_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (ht : 0 ≤ t) (f : ℝ → E) :
    (∫ s in Ioi (0 : ℝ), if t ≤ s then f (s - t) else 0) = ∫ u in Ioi (0 : ℝ), f u := by
  have hae : (Ioi (0 : ℝ) ∩ Ici t : Set ℝ) =ᵐ[volume] Ioi t := by
    have hsub : Ioi t ⊆ Ioi (0 : ℝ) ∩ Ici t := fun s hs ↦ ⟨lt_of_le_of_lt ht hs, hs.le⟩
    have hdiff : (Ioi (0 : ℝ) ∩ Ici t) \ Ioi t ⊆ {t} := fun s hs ↦ by
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioi, mem_Ici, not_lt, mem_singleton_iff] at hs ⊢
      exact le_antisymm hs.2 hs.1.2
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (by simp),
      measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp)⟩
  simp_rw [show ∀ s : ℝ, (if t ≤ s then f (s - t) else 0) =
    (Ici t).indicator (fun s ↦ f (s - t)) s from fun s ↦ by simp [indicator, mem_Ici]]
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hae]
  have h1 := (MeasurableEquiv.addRight t).measurableEmbedding.setIntegral_map
    (μ := (volume : Measure ℝ)) (fun s ↦ f (s - t)) (Ioi t)
  have hmap : Measure.map (MeasurableEquiv.addRight t) (volume : Measure ℝ) = volume := by
    simpa [MeasurableEquiv.coe_addRight] using map_add_right_eq_self (volume : Measure ℝ) t
  rw [hmap, show (MeasurableEquiv.addRight t) ⁻¹' Ioi t = Ioi 0 by
    ext u; simp [MeasurableEquiv.coe_addRight]] at h1
  rw [h1]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    simp [MeasurableEquiv.coe_addRight]

private lemma integrableOn_Ioi_shift_sub {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (f : ℝ → E) (hf : IntegrableOn (fun u ↦ f (u + t)) (Ioi 0)) :
    IntegrableOn (fun s : ℝ ↦ if t ≤ s then f s else 0) (Ioi 0) := by
  rw [show (fun s : ℝ ↦ if t ≤ s then f s else 0) = (Ici t).indicator f by
      ext s; simp [indicator, mem_Ici], IntegrableOn, integrable_indicator_iff measurableSet_Ici,
    IntegrableOn, Measure.restrict_restrict measurableSet_Ici]
  refine IntegrableOn.mono_set ?_ inter_subset_left; rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hmap : Measure.map (MeasurableEquiv.addRight t) (volume : Measure ℝ) = volume := by
    simpa [MeasurableEquiv.coe_addRight] using map_add_right_eq_self (volume : Measure ℝ) t
  rw [← hmap, (MeasurableEquiv.addRight t).measurableEmbedding.integrableOn_map_iff,
    show (MeasurableEquiv.addRight t) ⁻¹' Ioi t = Ioi 0 by
      ext u; simp [MeasurableEquiv.coe_addRight]]
  exact hf

/-- Unshifted ($a = 0$) Laplace-average representation via `extendedSectorCalc`. -/
private theorem semigroupAverage_eq_extendedSectorCalc_zero
    (B : StronglyContinuousSemigroup X) (hB : B.IsComplexLinear) {M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖B.realOperator t‖ ≤ M)
    (hbound0 : ∀ t : ℝ, 0 ≤ t → ‖B.realOperator t‖ ≤ M * Real.exp (0 * t))
    {μ : Measure ℝ} [IsFiniteMeasure (μ.restrict (Ici (0 : ℝ)))]
    (hμ0 : IntegrableOn (fun t : ℝ ↦ Real.exp (0 * t)) (Ici 0) μ)
    {θ : ℝ} (hθ_lo : π / 2 < θ) (hθ_hi : θ < π)
    {g : HInftyBanachAlg (openSector θ)} (hg_ext : g ∈ extendedHInftySubalg θ hθ_hi)
    (hg_lap : ∀ z ∈ openSector θ, 0 < z.re → bcfZeroExtend g.1 z = laplaceMeasure μ z) :
    B.semigroupAverage hB (a := 0) hbound0 hμ0 =
      (-(B.complexGenerator hB)).extendedSectorCalc (π / 2) θ hθ_hi ⟨g, hg_ext⟩ := by
  let T := B.realOperator; let r := sectorRay; let z1 := zLine (1 / 2)
  have mI : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have mC : MeasurableSet (Ici (0 : ℝ)) := measurableSet_Ici
  have hM : 0 ≤ M := (norm_nonneg (T 0)).trans (hbound 0 le_rfl)
  set M' := max M 1
  have hbB : B.HasGrowthBound 0 M' := hasGrowthBound_of_bound (le_max_right M 1) fun t ht ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using (hbound t ht).trans (le_max_left M 1)
  have hL := B.isSectorialOfAngle_pi_div_two_neg_complexGenerator hB hbound
  set L := -(B.complexGenerator hB); have hθ0 : 0 < θ := by linarith [Real.pi_pos]
  have hμ_fin : μ (Ici (0 : ℝ)) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict (Ici (0 : ℝ))) univ
  have hμ_int1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0) μ := integrableOn_const (hs := hμ_fin)
  set U := B.semigroupAverage hB (a := 0) hbound0 hμ0
  set V := L.extendedSectorCalc (π / 2) θ hθ_hi ⟨g, hg_ext⟩
  obtain ⟨g₀, hg₀, c, d, hg_eq⟩ := Complex.mem_extendedHInftySubalg_iff.mp hg_ext
  set g0 : ℂ := c - d
  have hcd_eq : g0 = laplaceMeasure μ 0 := by
    have hlim_lap : Tendsto (fun t : ℝ ↦ laplaceMeasure μ (t : ℂ)) (𝓝[>] 0)
        (𝓝 (laplaceMeasure μ 0)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by fun_prop)
        (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦
          (ae_restrict_mem mC).mono fun u (hu : 0 ≤ u) ↦ by
            rw [Complex.norm_exp, show (-(t : ℂ) * (u : ℂ)).re = -(t * u) by simp,
              Real.exp_le_one_iff]; nlinarith)
        hμ_int1 ((ae_restrict_mem mC).mono fun u _ ↦ by
          have hc : ContinuousAt (fun t : ℝ ↦ exp (-(t : ℂ) * (u : ℂ))) 0 := by fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact tendsto_nhds_unique
      (Complex.extendedHInftySubalg_limit_zero_and_top hθ0 hθ_hi hg₀ hg_eq).1
      (hlim_lap.congr' <| Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦
        (hg_lap (t : ℂ) (Complex.ofReal_mem_openSector ht hθ0) (by simp [ht])).symm)
  set R₁ := sectorResolvent θ (Complex.neg_one_notMem_closedSector hθ_hi)
  have hR₁_mem := Complex.sectorResolvent_mem_extendedHInftySubalg hθ_hi
    (Complex.neg_one_notMem_closedSector hθ_hi)
  set k_alg : HInftyBanachAlg (openSector θ) :=
    (g - g0 • (1 : HInftyBanachAlg (openSector θ))) * (R₁ * R₁)
  have hk_mem_ideal : k_alg ∈ HInftyZeroIdeal θ := by
    have hg_sub : g - g0 • (1 : HInftyBanachAlg (openSector θ)) = g₀ + d • (1 + R₁) := by
      rw [hg_eq]; dsimp only [g0]; rw [sub_smul, smul_add]; abel
    have h1R : (1 + R₁) * R₁ = -Complex.sectorRegularizer θ hθ_hi := by
      rw [add_mul, one_mul, Complex.sectorResolvent_neg_one_sq hθ_hi]; abel
    rw [show k_alg = g₀ * (R₁ * R₁) + d • ((-Complex.sectorRegularizer θ hθ_hi) * R₁) by
      dsimp only [k_alg]; rw [hg_sub, add_mul, smul_mul_assoc, ← mul_assoc (1 + R₁) R₁ R₁, h1R]]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hg₀) ?_; rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
      (Submodule.neg_mem _ (Complex.sectorRegularizer_mem_hInftyZeroIdeal θ hθ_hi)))
  set RL1 : X →L[ℂ] X := L.resolvent (-1)
  have hk_calc : L.sectorCalc (π / 2) θ (bcfZeroExtend k_alg.1) =
      (V - g0 • ContinuousLinearMap.id ℂ X).comp (RL1.comp RL1) := by
    rw [← L.extendedSectorCalc_of_mem_hInftyZeroIdeal (π / 2) hθ0 hθ_hi hk_mem_ideal]
    have hk_sub : (⟨k_alg, Complex.hInftyZeroIdeal_le_extendedHInftySubalg hθ_hi hk_mem_ideal⟩ :
        extendedHInftySubalg θ hθ_hi) =
        (⟨g, hg_ext⟩ - g0 • (1 : extendedHInftySubalg θ hθ_hi)) *
          (⟨R₁, hR₁_mem⟩ * ⟨R₁, hR₁_mem⟩) := Subtype.ext rfl
    rw [← hL.coe_extendedSectorCalcAlgHom_apply hθ_lo hθ_hi, hk_sub, map_mul, map_sub, map_smul,
      map_one, map_mul, hL.coe_extendedSectorCalcAlgHom_apply hθ_lo hθ_hi,
      hL.coe_extendedSectorCalcAlgHom_apply hθ_lo hθ_hi,
      hL.extendedSectorCalc_sectorResolvent hθ_lo hθ_hi _]; rfl
  have hRL1_inj : ∀ y : X, RL1 y = 0 → y = 0 := fun y hy ↦ by
    have hres : (-1 : ℂ) ∈ L.resolventSet := by
      simpa using hL.neg_ofReal_mem_resolventSet zero_lt_one
    have h := LinearPMap.smul_sub_apply_resolvent hres y
    rw [show (⟨RL1 y, LinearPMap.resolvent_mem_domain hres y⟩ : L.domain) = 0 from Subtype.ext hy,
      L.map_zero, sub_zero, hy, smul_zero] at h; exact h.symm
  have hRL1_comm_U : RL1.comp U = U.comp RL1 := by
    have hneg1 : RL1 = -(B.complexGenerator hB).resolvent 1 := by
      dsimp only [RL1, L]; simpa using LinearPMap.resolvent_neg
        (B.mem_resolventSet_complexGenerator hB hbB (lambda := (1 : ℂ)) (by simp))
    ext x; dsimp only [U]; simp only [ContinuousLinearMap.comp_apply, semigroupAverage_apply]
    rw [← RL1.integral_comp_comm (B.integrableOn_semigroup_orbit hbound0 hμ0 x)]
    refine setIntegral_congr_fun mC fun t (ht : 0 ≤ t) ↦ ?_
    rw [hneg1, FunLike.coe_neg, Pi.neg_apply, Pi.neg_apply, ContinuousLinearMap.map_neg,
      B.resolvent_complexGenerator_apply hB hbB (by simp),
      B.resolvent_complexGenerator_apply hB hbB (by simp)]; congr 1
    have hint : IntegrableOn (fun s : ℝ ↦ exp (-((1 : ℂ) * (s : ℂ))) • T s x) (Ioi 0) :=
      (B.integrableOn_resolvent_integrand hbB 1 zero_lt_one x).congr (ae_of_all _ fun s ↦ by
        simp only [T, one_mul, ← Complex.coe_smul, Complex.ofReal_exp, Complex.ofReal_neg])
    rw [← (T t).integral_comp_comm hint]
    refine setIntegral_congr_fun mI fun s (hs : 0 < s) ↦ ?_
    rw [hB.realOperator_map_smul, ← B.realOperator_add_apply t s ht hs.le,
      ← B.realOperator_add_apply s t hs.le ht, add_comm]
  have hRL1_comm_V : RL1.comp V = V.comp RL1 := by
    have h1 : RL1 = (hL.extendedSectorCalcAlgHom hθ_lo hθ_hi) ⟨R₁, hR₁_mem⟩ := by
      rw [hL.coe_extendedSectorCalcAlgHom_apply hθ_lo hθ_hi]
      exact (hL.extendedSectorCalc_sectorResolvent hθ_lo hθ_hi _).symm
    have h2 : V = (hL.extendedSectorCalcAlgHom hθ_lo hθ_hi) ⟨g, hg_ext⟩ :=
      (hL.coe_extendedSectorCalcAlgHom_apply hθ_lo hθ_hi ⟨g, hg_ext⟩).symm
    rw [h1, h2, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul,
      mul_comm]
  suffices hkey : (U - g0 • ContinuousLinearMap.id ℂ X).comp (RL1.comp RL1) =
      L.sectorCalc (π / 2) θ (bcfZeroExtend k_alg.1) by
    ext x
    have hdiff : ((U - V).comp (RL1.comp RL1)) x = 0 := by
      have h2 := congrArg (fun S : X →L[ℂ] X ↦ S x) (hkey.trans hk_calc)
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, ContinuousLinearMap.id_apply] at h2 ⊢
      exact sub_eq_zero.mpr (sub_left_inj.mp h2)
    have hcomm : (U - V).comp RL1 = RL1.comp (U - V) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hRL1_comm_U, hRL1_comm_V]
    have hswap : RL1 (RL1 ((U - V) x)) = 0 := by
      have h3 : (RL1.comp RL1).comp (U - V) = (U - V).comp (RL1.comp RL1) := by
        rw [ContinuousLinearMap.comp_assoc, ← hcomm, ← ContinuousLinearMap.comp_assoc, ← hcomm,
          ContinuousLinearMap.comp_assoc]
      simpa only [ContinuousLinearMap.comp_apply] using
        (congrArg (fun S : X →L[ℂ] X ↦ S x) h3).trans hdiff
    exact sub_eq_zero.mp (hRL1_inj _ (hRL1_inj _ hswap))
  ext x
  have hBx : ∀ s : ℝ, 0 ≤ s → ‖T s x‖ ≤ M * ‖x‖ := fun s hs ↦
    ((T s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hbound s hs) (norm_nonneg x))
  set φ := (π / 2 + θ) / 2
  have hφ_lo : π / 2 < φ := by dsimp only [φ]; linarith
  have hφ_hi : φ < θ := by dsimp only [φ]; linarith
  have hφ0 : 0 < φ := by linarith [Real.pi_pos]
  have hcos_neg : Real.cos φ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hφ_lo (by linarith [Real.pi_pos])
  set k := bcfZeroExtend k_alg.1; let eI : ℝ → ℂ := fun γ ↦ exp ((γ : ℂ) * I)
  have hk_eq : ∀ z ∈ openSector θ, k z = (bcfZeroExtend g.1 z - g0) * ((1 + z) ^ 2)⁻¹ :=
    fun z hz ↦ by
      dsimp only [k, k_alg]
      rw [Complex.bcfZeroExtend_mul_of_mem _ _ hz, Complex.bcfZeroExtend_mul_of_mem _ _ hz,
        Complex.bcfZeroExtend_of_mem _ hz, Complex.bcfZeroExtend_of_mem _ hz,
        Complex.coe_sectorResolvent_apply]
      change (g.1 ⟨z, hz⟩ - g0 * 1) * (((-1 : ℂ) - z)⁻¹ * ((-1 : ℂ) - z)⁻¹) = _
      rw [Complex.bcfZeroExtend_of_mem g.1 hz, mul_one,
        show (-1 : ℂ) - z = -(1 + z) by ring, inv_neg, neg_mul_neg, sq, mul_inv]
  set Ck := (‖g‖ + ‖g0‖) * (Real.cos (θ / 2))⁻¹ ^ 2
  have hk_bd : ∀ z ∈ openSector θ, ‖k z‖ ≤ Ck / (1 + ‖z‖) ^ 2 := fun z hz ↦ by
    rw [hk_eq z hz, norm_mul, norm_inv, norm_pow]
    have h1 : ‖bcfZeroExtend g.1 z - g0‖ ≤ ‖g‖ + ‖g0‖ :=
      (norm_sub_le _ _).trans (add_le_add (Complex.norm_bcfZeroExtend_le_of_mem_openSector g hz)
        le_rfl)
    have h2 : (‖1 + z‖ ^ 2)⁻¹ ≤ (Real.cos (θ / 2))⁻¹ ^ 2 / (1 + ‖z‖) ^ 2 := by
      rw [← inv_pow, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by
        simpa only [norm_inv] using Complex.norm_inv_one_add_le_of_mem_openSector hθ_hi hz) 2
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by dsimp only [Ck]; ring)
  have hre_ray : ∀ α : ℝ, |α| = φ → ∀ t s : ℝ,
      (r α t * (s : ℂ)).re = -((-Real.cos φ) * t) * s := fun α hα t s ↦ by
    have hcos_α : Real.cos α = Real.cos φ := by rw [← Real.cos_abs α, hα]
    simp only [r, Complex.sectorRay_def, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, mul_zero, hcos_α]; ring
  have hres_ray : ∀ α : ℝ, |α| = φ → ∀ t : ℝ, 0 < t →
      L.resolvent (r α t) x = -∫ s in Ioi (0 : ℝ), exp (r α t * (s : ℂ)) • T s x :=
    fun α hα t ht ↦ by
      have hre_pos : 0 < (-r α t).re := by
        have h1 := hre_ray α hα t 1; simp only [Complex.ofReal_one, mul_one] at h1
        rw [Complex.neg_re, h1]; nlinarith
      have hneg : L.resolvent (r α t) = -(B.complexGenerator hB).resolvent (-r α t) := by
        dsimp only [L]; rw [show r α t = -(-r α t) from (neg_neg _).symm,
          LinearPMap.resolvent_neg (B.mem_resolventSet_complexGenerator hB hbB hre_pos), neg_neg]
      rw [hneg, FunLike.coe_neg, Pi.neg_apply, B.resolvent_complexGenerator_apply hB hbB hre_pos x]
      congr 1; exact setIntegral_congr_fun mI fun s _ ↦ by rw [neg_mul, neg_neg]
  let Fray : ℝ → ℝ → ℝ → X := fun α t s ↦ (k (r α t) * exp (r α t * (s : ℂ)) * eI α) • T s x
  have h_int_ray_s : ∀ α : ℝ, |α| = φ → ∀ t : ℝ, 0 < t →
      IntegrableOn (fun s : ℝ ↦ Fray α t s) (Ioi 0) := fun α hα t ht ↦ by
    have hc : 0 < (-Real.cos φ) * t := mul_pos (neg_pos.mpr hcos_neg) ht
    refine ((integrableOn_exp_mul_Ioi (a := -((-Real.cos φ) * t)) (by linarith) 0).const_mul
      (‖k (r α t)‖ * M * ‖x‖)).mono'
      ((((continuousOn_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul
        continuousOn_const).smul ((B.realOperator_continuousOn_Ici x).mono
          Ioi_subset_Ici_self)).aestronglyMeasurable mI)
      ((ae_restrict_mem mI).mono fun s (hs : 0 < s) ↦ ?_)
    dsimp only [Fray, eI]; rw [norm_smul, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, hre_ray α hα]
    exact (mul_le_mul_of_nonneg_left (hBx s hs.le) (by positivity)).trans_eq (by ring)
  set μ0 : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hfubini_ray : ∀ α : ℝ, |α| = φ →
      Integrable (fun p : ℝ × ℝ ↦ Fray α p.1 p.2) (μ0.prod μ0) := fun α hα ↦ by
    obtain ⟨δ, hδ, C₀, hC₀, hk_dec⟩ :=
      Complex.isSectorDecay_iff_min_rpow.mp (Complex.mem_hInftyZeroIdeal_iff.mp hk_mem_ideal)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Fray α p.1 p.2) (μ0.prod μ0) := by
      rw [show μ0.prod μ0 = volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) by
        dsimp only [μ0]; rw [Measure.prod_restrict]; rfl]
      exact (ContinuousOn.smul (((k_alg.2.continuousOn.comp
        ((continuous_sectorRay α).comp continuous_fst).continuousOn
        fun p (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦
          Complex.sectorRay_mem_openSector hp.1 (by rw [hα]; exact hφ_hi)).mul
        (Complex.continuous_exp.continuousOn.comp
          ((((continuous_sectorRay α).comp continuous_fst).mul
            (Complex.continuous_ofReal.comp continuous_snd)).continuousOn)
          (mapsTo_univ _ _))).mul continuousOn_const)
        ((B.realOperator_continuousOn_Ici x).comp continuous_snd.continuousOn
          fun p (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.2.le)).aestronglyMeasurable (mI.prod mI)
    rw [integrable_prod_iff hmeas]
    refine ⟨(ae_restrict_mem mI).mono fun t ht ↦ h_int_ray_s α hα t ht, ?_⟩
    have hmin : IntegrableOn (fun t : ℝ ↦ min (t ^ δ) (t ^ (-δ)) / t) (Ioi 0) := by
      rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
      refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' (r := δ - 1) (by linarith))).congr_fun
          (fun t ht ↦ by dsimp only; rw [min_eq_left
            (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)),
            Real.rpow_sub ht.1, Real.rpow_one]) measurableSet_Ioc,
        (integrableOn_Ioi_rpow_of_lt (by linarith : -δ - 1 < -1) zero_lt_one).congr_fun
          (fun t ht ↦ by dsimp only; rw [min_eq_right
            (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)),
            Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one]) measurableSet_Ioi⟩
    refine (hmin.const_mul (C₀ * M * ‖x‖ / (-Real.cos φ))).mono' hmeas.norm.integral_prod_right'
      ((ae_restrict_mem mI).mono fun t (ht : 0 < t) ↦ ?_)
    have hc : 0 < (-Real.cos φ) * t := mul_pos (neg_pos.mpr hcos_neg) ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hkt : ‖k (r α t)‖ ≤ C₀ * min (t ^ δ) (t ^ (-δ)) := by
      have h := hk_dec _ (Complex.sectorRay_mem_openSector ht (by rw [hα]; exact hφ_hi))
      rwa [Complex.norm_sectorRay α ht.le] at h
    have hint_s : ∫ s in Ioi (0 : ℝ), Real.exp (-((-Real.cos φ) * t) * s) =
        ((-Real.cos φ) * t)⁻¹ := by
      simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, pow_one, one_div,
        zero_add, neg_mul] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hc
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      ((integrableOn_exp_mul_Ioi (a := -((-Real.cos φ) * t)) (by linarith) 0).const_mul
        (C₀ * min (t ^ δ) (t ^ (-δ)) * M * ‖x‖))
      ((ae_restrict_mem mI).mono fun s (hs : 0 < s) ↦ by
        dsimp only [Fray, eI]; rw [norm_smul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
          mul_one, Complex.norm_exp, hre_ray α hα]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hkt (Real.exp_nonneg _)) (hBx s hs.le)
          (norm_nonneg _) (by positivity)).trans_eq (by ring))).trans_eq ?_
    rw [integral_const_mul, hint_s]; field_simp [(neg_pos.mpr hcos_neg).ne', ht.ne']
  have hkL_eq_vert : L.sectorCalc (π / 2) θ k x =
      ∫ s in Ioi (0 : ℝ), ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, k (z1 y) * exp (z1 y * (s : ℂ))) • T s x := by
    have hray_d : ∀ α : ℝ, |α| = φ → IntegrableOn (fun t : ℝ ↦
        (k (r α t) * eI α) • L.resolvent (r α t)) (Ioi 0) := fun α hα ↦
      hL.integrableOn_dunfordRay (γ := α) (θ := θ) (by rw [hα]; exact hφ_lo)
        (by rw [hα]; exact hφ_hi) hθ_hi.le (Complex.mem_hInftyZeroIdeal_iff.mp hk_mem_ideal)
        k_alg.2.continuousOn
    have h_abs_n : |-φ| = φ := by rw [abs_neg, abs_of_pos hφ0]
    have h_abs_p : |φ| = φ := abs_of_pos hφ0
    have hk_dunford : L.sectorCalc (π / 2) θ k x =
        (2 * π * I : ℂ)⁻¹ • ∫ t in Ioi (0 : ℝ),
          ((k (r (-φ) t) * eI (-φ)) • L.resolvent (r (-φ) t) x -
           (k (r φ t) * eI φ) • L.resolvent (r φ t) x) := by
      rw [LinearPMap.sectorCalc_def, LinearPMap.dunfordSectorIntegral_def,
        FunLike.coe_smul, Pi.smul_apply]; congr 1
      have hhi : IntegrableOn (fun t : ℝ ↦
          (k (r (-φ) t) * exp (-(φ : ℂ) * I)) • L.resolvent (r (-φ) t) -
          (k (r φ t) * exp ((φ : ℂ) * I)) • L.resolvent (r φ t)) (Ioi 0) :=
        ((hray_d (-φ) h_abs_n).sub (hray_d φ h_abs_p)).congr (ae_of_all _ fun t ↦ by
          simp only [Pi.sub_apply, eI, Complex.ofReal_neg, neg_mul])
      change (ContinuousLinearMap.apply ℂ X x) _ = _
      rw [← (ContinuousLinearMap.apply ℂ X x).integral_comp_comm hhi]
      exact setIntegral_congr_fun mI fun t _ ↦ by simp [eI, Complex.ofReal_neg, neg_mul]
    rw [hk_dunford]
    have hstep1 : ∫ t in Ioi (0 : ℝ),
        ((k (r (-φ) t) * eI (-φ)) • L.resolvent (r (-φ) t) x -
         (k (r φ t) * eI φ) • L.resolvent (r φ t) x) =
        -∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), (Fray (-φ) t s - Fray φ t s) := by
      rw [← integral_neg]; refine setIntegral_congr_fun mI fun t (ht : 0 < t) ↦ ?_
      have hterm : ∀ α : ℝ, |α| = φ → (k (r α t) * eI α) • L.resolvent (r α t) x =
            -∫ s in Ioi (0 : ℝ), Fray α t s := fun α hα ↦ by
        rw [hres_ray α hα t ht, smul_neg, ← integral_smul]
        congr 1; refine setIntegral_congr_fun mI fun s _ ↦ by
          dsimp only [Fray]; rw [smul_smul]; congr 1; ring
      rw [hterm (-φ) h_abs_n, hterm φ h_abs_p, neg_sub_neg, ← neg_sub,
        ← integral_sub (h_int_ray_s (-φ) h_abs_n t ht) (h_int_ray_s φ h_abs_p t ht)]
    have hprod_diff :
        Integrable (fun p : ℝ × ℝ ↦ Fray (-φ) p.1 p.2 - Fray φ p.1 p.2) (μ0.prod μ0) :=
      (hfubini_ray (-φ) h_abs_n).sub (hfubini_ray φ h_abs_p)
    rw [hstep1, integral_integral_swap hprod_diff, smul_neg, ← integral_smul, ← integral_neg]
    refine setIntegral_congr_fun mI fun s (hs : 0 < s) ↦ ?_
    have hpull : ∫ t in Ioi (0 : ℝ), (Fray (-φ) t s - Fray φ t s) =
        (∫ t in Ioi (0 : ℝ),
          (k (r (-φ) t) * exp (r (-φ) t * (s : ℂ)) * exp (-(φ : ℂ) * I) -
            k (r φ t) * exp (r φ t * (s : ℂ)) * exp ((φ : ℂ) * I))) • T s x := by
      rw [← integral_smul_const]
      exact setIntegral_congr_fun mI fun t _ ↦ by
        simp [Fray, eI, sub_smul, Complex.ofReal_neg, neg_mul]
    rw [hpull, smul_smul, ← neg_smul,
      scalar_sectorContour_eq_verticalLine hφ_lo hφ_hi hθ_hi hs k_alg.2 (by positivity) hk_bd]
  let ue : ℝ → ℝ := fun u ↦ u * Real.exp (-u)
  let kern : ℝ → ℝ → ℝ := fun s t ↦ if t ≤ s then ue (s - t) else 0
  set μI : Measure ℝ := μ.restrict (Ici (0 : ℝ))
  have hvert_eval : ∀ s : ℝ, 0 < s →
      (2 * π : ℂ)⁻¹ * ∫ y : ℝ, k (z1 y) * exp (z1 y * (s : ℂ)) =
        ∫ t in Ici (0 : ℝ), ((kern s t : ℂ) - (ue s : ℂ)) ∂μ := fun s hs ↦ by
    have hre_half : ∀ y u : ℝ, (z1 y * (u : ℂ)).re = 1 / 2 * u := fun y u ↦ by simp [z1, zLine]
    have h12_ne : ∀ y : ℝ, (1 : ℂ) + z1 y ≠ 0 :=
      fun y h0 ↦ by have h := congrArg Complex.re h0; simp [z1, zLine] at h; norm_num at h
    have hk_vert : ∀ y : ℝ, k (z1 y) * exp (z1 y * (s : ℂ)) =
        ∫ t in Ici (0 : ℝ), (exp (z1 y * ((s - t : ℝ) : ℂ)) - exp (z1 y * (s : ℂ))) *
          ((1 + z1 y) ^ 2)⁻¹ ∂μ := fun y ↦ by
      set z := z1 y
      have hzm : z ∈ openSector θ := Complex.mem_openSector_iff.mpr
        ⟨fun h0 ↦ by have := congrArg Complex.re h0; simp [z, z1, zLine] at this,
          (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [z, z1, zLine]))).trans hθ_lo⟩
      rw [hk_eq z hzm, hg_lap z hzm (by simp [z, z1, zLine]), hcd_eq, laplaceMeasure_def,
        laplaceMeasure_def]
      have hi1 := integrableOn_exp_neg_mul_of_re_ge (a := 0) (by simpa using hμ_int1)
        (z := z) (by simp [z, z1, zLine])
      rw [show ∫ t in Ici (0 : ℝ), exp (-(0 : ℂ) * (t : ℂ)) ∂μ =
          ∫ _ in Ici (0 : ℝ), (1 : ℂ) ∂μ by simp,
        ← integral_sub hi1 (integrableOn_const (hs := hμ_fin)),
        ← integral_mul_const, ← integral_mul_const]
      refine setIntegral_congr_fun mC fun t _ ↦ ?_
      rw [mul_assoc, mul_comm (((1 + z) ^ 2)⁻¹) _, ← mul_assoc, sub_mul, one_mul,
        ← Complex.exp_add]; congr 2; congr 1; push_cast; ring
    simp_rw [hk_vert]
    have hprod_yt : Integrable (fun p : ℝ × ℝ ↦
        (exp (z1 p.1 * ((s - p.2 : ℝ) : ℂ)) - exp (z1 p.1 * (s : ℂ))) *
          ((1 + z1 p.1) ^ 2)⁻¹) (volume.prod μI) := by
      have hcont : Continuous (fun p : ℝ × ℝ ↦
          (exp (z1 p.1 * ((s - p.2 : ℝ) : ℂ)) - exp (z1 p.1 * (s : ℂ))) *
            ((1 + z1 p.1) ^ 2)⁻¹) :=
        ((Complex.continuous_exp.comp (((continuous_zLine (1 / 2)).comp continuous_fst).mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)))).sub
          (Complex.continuous_exp.comp (((continuous_zLine (1 / 2)).comp continuous_fst).mul
          continuous_const))).mul (((continuous_const.add
          ((continuous_zLine (1 / 2)).comp continuous_fst)).pow 2).inv₀
          fun p ↦ pow_ne_zero 2 (h12_ne p.1))
      have hae : ∀ᵐ p ∂(volume.prod μI), p ∈ (univ : Set ℝ) ×ˢ Ici (0 : ℝ) :=
        (Measure.ae_prod_mem_iff_ae_ae_mem (MeasurableSet.univ.prod mC)).mpr
          (Eventually.of_forall fun _ ↦ (ae_restrict_mem mC).mono fun _ ht ↦ ⟨trivial, ht⟩)
      refine (((integrable_inv_one_add_sq_vert (1 / 2) (by norm_num)).norm.const_mul
        (2 * Real.exp (s / 2))).mul_prod hμ_int1).mono' hcont.aestronglyMeasurable
        (hae.mono fun p hp ↦ ?_)
      have hp2 : 0 ≤ p.2 := hp.2; rw [norm_mul, mul_one]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      have h1 : ‖exp (z1 p.1 * ((s - p.2 : ℝ) : ℂ))‖ ≤ Real.exp (s / 2) := by
        rw [Complex.norm_exp, hre_half]; exact Real.exp_le_exp.mpr (by linarith)
      have h2 : ‖exp (z1 p.1 * (s : ℂ))‖ = Real.exp (s / 2) := by
        rw [Complex.norm_exp, hre_half]; ring_nf
      linarith
    rw [integral_integral_swap hprod_yt, ← integral_const_mul]
    refine setIntegral_congr_fun mC fun t _ ↦ ?_
    have hi_sub : ∀ u : ℝ, Integrable (fun y : ℝ ↦ exp (z1 y * (u : ℂ)) * ((1 + z1 y) ^ 2)⁻¹) :=
      fun u ↦ ((integrable_inv_one_add_sq_vert (1 / 2) (by norm_num)).norm.const_mul
        (Real.exp (1 / 2 * u))).mono'
        ((Complex.continuous_exp.comp ((continuous_zLine (1 / 2)).mul continuous_const)).mul
          (((continuous_const.add (continuous_zLine (1 / 2))).pow 2).inv₀
            fun y ↦ pow_ne_zero 2 (h12_ne y))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by rw [norm_mul, Complex.norm_exp, hre_half])
    simp_rw [sub_mul]; rw [integral_sub (hi_sub (s - t)) (hi_sub s), mul_sub,
      bromwich_inv_one_add_sq (s - t), bromwich_inv_one_add_sq s]
    dsimp only [kern, ue]; simp only [hs.le, ↓reduceIte, sub_nonneg]; split_ifs
    · push_cast; ring
    · simp
  rw [hkL_eq_vert, show ∫ s in Ioi (0 : ℝ),
      ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, k (z1 y) * exp (z1 y * (s : ℂ))) • T s x =
      ∫ s in Ioi (0 : ℝ), ∫ t in Ici (0 : ℝ), ((kern s t : ℂ) - (ue s : ℂ)) • T s x ∂μ from
    setIntegral_congr_fun mI fun s (hs : 0 < s) ↦ by rw [hvert_eval s hs, integral_smul_const]]
  have hi_u : IntegrableOn ue (Ioi 0) := by
    simpa only [ue, pow_one, one_mul] using
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one
  have h_int_u : ∫ u in Ioi (0 : ℝ), ue u = 1 := by
    simpa only [ue, pow_one, one_mul, Nat.factorial_one, Nat.cast_one, one_pow, div_one] using
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 zero_lt_one
  have hkern_nn : ∀ s t : ℝ, 0 ≤ kern s t := fun s t ↦ by
    dsimp only [kern, ue]; split_ifs with hts
    · exact mul_nonneg (sub_nonneg.mpr hts) (Real.exp_nonneg _)
    · exact le_rfl
  have hprod_st : Integrable (fun p : ℝ × ℝ ↦
      ((kern p.1 p.2 : ℂ) - (ue p.1 : ℂ)) • T p.1 x) (μ0.prod μI) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ((kern p.1 p.2 : ℂ) - (ue p.1 : ℂ)) • T p.1 x) :=
      ((Complex.continuous_ofReal.comp (Continuous.if_le (by dsimp [ue]; fun_prop) continuous_const
        continuous_snd continuous_fst fun p hp ↦ by simp [ue, hp])).sub
        (by dsimp [ue]; fun_prop)).smul ((B.continuous_realOperator_apply x).comp continuous_fst)
    have hpt_st : ∀ t s : ℝ, 0 < s →
        ‖((kern s t : ℂ) - (ue s : ℂ)) • T s x‖ ≤ (M * ‖x‖) * (kern s t + ue s) := fun t s hs ↦ by
      rw [norm_smul]; have hue_nn : 0 ≤ ue s := mul_nonneg hs.le (Real.exp_nonneg _)
      have hsc : ‖(kern s t : ℂ) - (ue s : ℂ)‖ ≤ kern s t + ue s :=
        (norm_sub_le _ _).trans (add_le_add
          (by rw [Complex.norm_real, Real.norm_of_nonneg (hkern_nn s t)])
          (by rw [Complex.norm_real, Real.norm_of_nonneg hue_nn]))
      exact (mul_le_mul hsc (hBx s hs.le) (norm_nonneg _)
        (add_nonneg (hkern_nn s t) hue_nn)).trans_eq (mul_comm _ _)
    have hi_sh : ∀ t : ℝ, IntegrableOn (fun s ↦ kern s t) (Ioi 0) := fun t ↦
      integrableOn_Ioi_shift_sub t (fun s ↦ ue (s - t))
        (by simpa only [add_sub_cancel_right] using hi_u)
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem mC).mono fun t _ ↦ (((hi_sh t).add hi_u).const_mul (M * ‖x‖)).mono'
        (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        ((ae_restrict_mem mI).mono fun s hs ↦ hpt_st t s hs),
      (integrableOn_const (C := 2 * M * ‖x‖) (hs := hμ_fin)).mono'
        (hcont.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        ((ae_restrict_mem mC).mono fun t (ht : 0 ≤ t) ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hshift_r : ∫ s in Ioi (0 : ℝ), kern s t = 1 :=
      (integral_Ioi_shift_sub (E := ℝ) t ht ue).trans h_int_u
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (((hi_sh t).add hi_u).const_mul (M * ‖x‖))
      ((ae_restrict_mem mI).mono fun s hs ↦ hpt_st t s hs)).trans_eq ?_
    change ∫ s in Ioi (0 : ℝ), (M * ‖x‖) * (kern s t + ue s) = 2 * M * ‖x‖
    rw [integral_const_mul, integral_add (hi_sh t) hi_u, hshift_r, h_int_u]; ring
  rw [integral_integral_swap hprod_st]
  have hinner : ∀ t : ℝ, 0 ≤ t →
      (∫ s in Ioi (0 : ℝ), ((kern s t : ℂ) - (ue s : ℂ)) • T s x) =
        T t (RL1 (RL1 x)) - RL1 (RL1 x) := fun t ht ↦ by
    have hRL2 : RL1 (RL1 x) = ∫ u in Ioi (0 : ℝ), ue u • T u x :=
      resolvent_neg_one_sq_apply B hB hbB x
    have hi2 : IntegrableOn (fun s : ℝ ↦ ue s • T s x) (Ioi 0) := by
      simpa only [ue, pow_one, one_mul] using
        B.integrableOn_pow_mul_resolvent_integrand hbB 1 1 zero_lt_one x
    have hcomp_t : IntegrableOn (fun u : ℝ ↦ T t (ue u • T u x)) (Ioi 0) :=
      (T t).integrable_comp hi2
    have hi1 : IntegrableOn (fun s : ℝ ↦ kern s t • T s x) (Ioi 0) :=
      (integrableOn_Ioi_shift_sub t (fun s ↦ ue (s - t) • T s x)
        (hcomp_t.congr_fun (fun u (hu : 0 < u) ↦ by
          simp only [add_sub_cancel_right, map_smul]
          rw [← B.realOperator_add_apply t u ht hu.le, add_comm]) mI)).congr_fun
        (fun s _ ↦ by dsimp only [kern]; split_ifs <;> simp) mI
    rw [show (∫ s in Ioi (0 : ℝ), ((kern s t : ℂ) - (ue s : ℂ)) • T s x) =
        (∫ s in Ioi (0 : ℝ), kern s t • T s x) - (∫ s in Ioi (0 : ℝ), ue s • T s x) by
      rw [← integral_sub hi1 hi2]; exact setIntegral_congr_fun mI fun s _ ↦ by
        rw [sub_smul, Complex.coe_smul, Complex.coe_smul], hRL2]; congr 1
    rw [show (∫ s in Ioi (0 : ℝ), kern s t • T s x) =
        ∫ u in Ioi (0 : ℝ), ue u • T (u + t) x by
      rw [← integral_Ioi_shift_sub t ht (fun u ↦ ue u • T (u + t) x)]
      exact setIntegral_congr_fun mI fun s _ ↦ by
        dsimp only [kern]; split_ifs with hts
        · simp [sub_add_cancel]
        · simp, ← (T t).integral_comp_comm hi2]
    exact setIntegral_congr_fun mI fun u (hu : 0 < u) ↦ by
      rw [map_smul, ← B.realOperator_add_apply t u ht hu.le, add_comm]
  rw [setIntegral_congr_fun mC hinner,
    integral_sub (B.integrableOn_semigroup_orbit hbound0 hμ0 (RL1 (RL1 x)))
      (integrableOn_const (hs := hμ_fin)), setIntegral_const]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.id_apply]
  rw [show U (RL1 (RL1 x)) = ∫ t in Ici (0 : ℝ), T t (RL1 (RL1 x)) ∂μ from rfl,
    hcd_eq, laplaceMeasure_zero, Complex.coe_smul]

/-- **Laplace-average functional-calculus identity**: if a complex-linear $C_0$-semigroup `S`
satisfies $\|S(t)\| \le M e^{a t}$ ($t \ge 0$), $\int_{[0, \infty)} e^{a t}\,\mathrm{d}\nu(t) <
\infty$, and $z \mapsto \mathcal{L}\nu(z - a)$ agrees on $\Sigma_\theta \cap
\{\mathrm{Re}\, z > 0\}$ with $g \in \widetilde{H}^\infty_0(\Sigma_\theta)$
($\pi / 2 < \theta < \pi$), then $\int_{[0, \infty)} S(t)\,\mathrm{d}\nu(t) = g(-(A - a I))$. -/
theorem semigroupAverage_eq_extendedSectorCalc_laplaceMeasure
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {ν : Measure ℝ} (hν : IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Ici 0) ν)
    {θ : ℝ} (hθ_lo : π / 2 < θ) (hθ_hi : θ < π)
    {g : HInftyBanachAlg (openSector θ)} (hg_ext : g ∈ extendedHInftySubalg θ hθ_hi)
    (hg_lap : ∀ z ∈ openSector θ, 0 < z.re →
      bcfZeroExtend g.1 z = laplaceMeasure ν (z - (a : ℂ))) :
    S.semigroupAverage hS hbound hν =
      (-LinearPMap.subScalar (S.complexGenerator hS) (a : ℂ)).extendedSectorCalc
        (π / 2) θ hθ_hi ⟨g, hg_ext⟩ := by
  set B := S.expShift a; have hB := hS.expShift a
  have hbound_B : ∀ t : ℝ, 0 ≤ t → ‖B.realOperator t‖ ≤ M := fun t ht ↦ by
    rw [S.expShift_realOperator_of_nonneg a t ht, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_nonneg _)).trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp _) M, mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one]
  set ρ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (a * t))
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp (by fun_prop)
  set μ : Measure ℝ := ν.withDensity ρ
  have : IsFiniteMeasure (μ.restrict (Ici (0 : ℝ))) := by
    rw [restrict_withDensity measurableSet_Ici]
    exact isFiniteMeasure_withDensity
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp
        hν.hasFiniteIntegral).ne
  have hμ_fin : μ (Ici (0 : ℝ)) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict (Ici (0 : ℝ))) univ
  have hzero := B.semigroupAverage_eq_extendedSectorCalc_zero hB hbound_B
    (fun t ht ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hbound_B t ht)
    (by simpa only [zero_mul, Real.exp_zero] using integrableOn_const (hs := hμ_fin))
    hθ_lo hθ_hi hg_ext (fun z hz hre ↦ by
      rw [hg_lap z hz hre]; exact (laplaceMeasure_tilted ν a z).symm)
  rw [show -(B.complexGenerator hB) = -LinearPMap.subScalar (S.complexGenerator hS) (a : ℂ) by
    dsimp only [B]; rw [complexGenerator_expShift]] at hzero
  rw [← hzero]; ext x
  rw [semigroupAverage_apply, semigroupAverage_apply,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ici]
  refine setIntegral_congr_fun measurableSet_Ici fun t (ht : 0 ≤ t) ↦ ?_
  dsimp only [B, ρ]; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),
    S.expShift_realOperator_apply_of_nonneg a t ht, smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul]

end TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Part 5: Non-vacuity and sharpness witnesses -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-- **Sharpness of angle $\pi / 2$**: `phaseLadderSemigroup` has a $\pi / 2$-sectorial shifted
generator (while not analytic of any angle $< \pi / 2$). -/
theorem isSectorialOfAngle_pi_div_two_phaseLadderSemigroup :
    ∃ a : ℝ, (-LinearPMap.subScalar (phaseLadderSemigroup.complexGenerator
      isComplexLinear_phaseLadderSemigroup) (a : ℂ)).IsSectorialOfAngle (π / 2) := by
  obtain ⟨a, _, hb⟩ := phaseLadderSemigroup.existsGrowthBound
  exact ⟨a, phaseLadderSemigroup.isSectorialOfAngle_pi_div_two_neg_subScalar
    isComplexLinear_phaseLadderSemigroup hb.bound⟩

/-- Non-vacuity witness for `semigroupAverage` on any nontrivial complex Banach space `X`. -/
theorem semigroupAverage_id_dirac_one
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X] :
    let S := StronglyContinuousSemigroup.id X
    have hS : S.IsComplexLinear := S.isComplexLinear_iff.mpr fun t c x ↦ by simp [S]
    have hbd : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ 1 * Real.exp (0 * t) :=
      fun t _ ↦ by simp [S, realOperator_def]
    have hν : IntegrableOn (fun t : ℝ ↦ Real.exp (0 * t)) (Ici 0) (Measure.dirac 1) := by simp
    S.semigroupAverage hS hbd hν = ContinuousLinearMap.id ℂ X ∧
      S.semigroupAverage hS hbd hν ≠ 0 := by
  intro S hS hbd hν
  have heq : S.semigroupAverage hS hbd hν = ContinuousLinearMap.id ℂ X := by
    ext x; rw [semigroupAverage_apply, ContinuousLinearMap.id_apply,
      setIntegral_dirac (fun t ↦ S.realOperator t x) 1 (Ici (0 : ℝ))]; simp [S, realOperator_def]
  refine ⟨heq, ?_⟩; rw [heq]; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact fun h0 ↦ hx (by simpa using congrArg (fun T : X →L[ℂ] X ↦ T x) h0)
end TauCeti.Semigroups.StronglyContinuousSemigroup

/-- Positive witness for `Complex.IsExtendedDunfordRiesz`:
$z \mapsto (1 + z)^{-1} \in \mathcal{E}$. -/
theorem Complex.inv_one_add_isExtendedDunfordRiesz :
    Complex.IsExtendedDunfordRiesz (fun z : ℂ ↦ (1 + z)⁻¹) := by
  have hθ : (3 * π / 4) ∈ Ioo (π / 2) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos : 0 < Real.cos (3 * π / 4 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hF : Complex.IsBoundedHolomorphicOn (openSector (3 * π / 4)) (fun z : ℂ ↦ (1 + z)⁻¹) := by
    refine ⟨(differentiableOn_const (1 : ℂ)).add differentiableOn_id |>.inv fun z hz h0 ↦ ?_,
      (Real.cos (3 * π / 4 / 2))⁻¹, inv_nonneg.mpr hcos.le, fun z hz ↦
      (Complex.norm_inv_one_add_le_of_mem_openSector hθ.2 hz).trans
        (div_le_self (inv_nonneg.mpr hcos.le) (by linarith [norm_nonneg z]))⟩
    have h0' : (1 : ℂ) + z = 0 := h0
    exact Complex.neg_one_notMem_closedSector hθ.2 (by
      rw [show (-1 : ℂ) = z by linear_combination -h0']
      exact Complex.openSector_subset_closedSector _ hz)
  refine ⟨3 * π / 4, hθ, hF, ?_⟩
  have heq : Complex.toHInftyBanachAlg hF =
      (-1 : ℂ) • sectorResolvent (3 * π / 4) (Complex.neg_one_notMem_closedSector hθ.2) := by
    ext z; simp only [Subalgebra.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Complex.coe_toHInftyBanachAlg_apply, Complex.coe_sectorResolvent_apply]
    rw [show (-1 : ℂ) - z.1 = -(1 + z.1) by ring, inv_neg]; ring
  rw [heq]; exact Subalgebra.smul_mem _ (Complex.sectorResolvent_mem_extendedHInftySubalg hθ.2 _) _

/-- Negative witness for `Complex.IsExtendedDunfordRiesz`: $z \mapsto z \notin \mathcal{E}$. -/
theorem Complex.not_isExtendedDunfordRiesz_id : ¬ Complex.IsExtendedDunfordRiesz id := by
  rintro ⟨θ, hθ, ⟨_, M, _, hM⟩, _⟩; have hθ0 : 0 < θ := by linarith [Real.pi_pos, hθ.1]
  have h := hM (((max M 0 + 1 : ℝ) : ℂ)) (Complex.ofReal_mem_openSector (by positivity) hθ0)
  rw [id, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h; linarith [le_max_left M 0]

end
