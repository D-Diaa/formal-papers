module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheChaosApprox
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.RenormBlocks
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Uniform Chaos Norm and Spatial Increment Bounds for the Mollified SHE

This module proves $\varepsilon$-uniform Wiener chaos $L^2(\Delta_n)$ norm bounds and spatial
increment bounds for the renormalized mollified 1D multiplicative stochastic heat equation on
$[0, T] \times \mathbb{T}^1$, together with reusable algebraic, Hölder, and Brownian moment
estimates used in `SheChaosTime`:

* `exists_norm_toLp_sheApproxChaosKernel_le`: uniform $L^2(\Delta_n)$ bound
  $\|g_n^{(\varepsilon)}(t, x)\|_{L^2(\Delta_n)} \le M C R^n / (n!)^{1/4}$.
* `exists_norm_toLp_sheApproxChaosKernel_sub_space_le`: uniform spatial $L^2(\Delta_n)$ increment
  bound for Lipschitz initial data.
* `exists_lipschitz_of_contDiff_torus`, `integral_renormFactor_prod_pow`,
  `integral_mul_mul_le_holder424`, `integral_gluedWienerProcess_rpow_quarter_le`: supporting
  estimates for the temporal and space-time $L^{48}$ Kolmogorov bounds.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section AlgebraicHelpers

/-- Elementary factorial doubling bound $(2n)! \le 4^n (n!)^2$. -/
public lemma factorial_two_mul_le (n : ℕ) :
    ((2 * n).factorial : ℝ) ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have h1 : (2 * (k : ℝ) + 1) + 1 = 2 * ((k : ℝ) + 1) := by ring
    have h2 : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hprod : ((2 * (k : ℝ) + 1) + 1) * (2 * (k : ℝ) + 1) ≤
        4 * ((k : ℝ) + 1) ^ 2 := by
      rw [h1]; nlinarith
    have hfac_nn : (0 : ℝ) ≤ ((2 * k).factorial : ℝ) := by positivity
    calc (2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))
        = ((2 * (k : ℝ) + 1 + 1) * (2 * (k : ℝ) + 1)) * ((2 * k).factorial : ℝ) := by
          ring
      _ ≤ (4 * ((k : ℝ) + 1) ^ 2) * ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) :=
          mul_le_mul hprod ih hfac_nn (by positivity)
      _ = (4 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 2 := by
          rw [pow_succ]; ring

/-- Elementary factorial quadrupling bound $(4k)! \le 256^k (k!)^4$. -/
public lemma factorial_four_mul_le (k : ℕ) :
    ((4 * k).factorial : ℝ) ≤ (256 : ℝ) ^ k * (k.factorial : ℝ) ^ 4 := by
  have h1 := factorial_two_mul_le (2 * k)
  have h2 := factorial_two_mul_le k
  have h4k : 4 * k = 2 * (2 * k) := by omega
  rw [h4k]
  calc ((2 * (2 * k)).factorial : ℝ)
      ≤ (4 : ℝ) ^ (2 * k) * ((2 * k).factorial : ℝ) ^ 2 := h1
    _ ≤ (4 : ℝ) ^ (2 * k) * ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)
    _ = (256 : ℝ) ^ k * (k.factorial : ℝ) ^ 4 := by
        have h16 : (4 : ℝ) ^ (2 * k) = ((4 : ℝ) ^ 2) ^ k := by rw [pow_mul]
        have h256 : (256 : ℝ) = (4 : ℝ) ^ 2 * (4 : ℝ) ^ 2 := by norm_num
        rw [mul_pow, ← pow_mul, h16, h256, mul_pow]
        have h42 : (4 : ℝ) ^ (k * 2) = ((4 : ℝ) ^ 2) ^ k := by rw [mul_comm, pow_mul]
        rw [h42]; ring

/-- Power-difference bound $|a^{n+1} - b^{n+1}| \le (n+1) |a - b| (|a|^n + |b|^n)$. -/
public lemma abs_pow_sub_pow_le (a b : ℝ) (n : ℕ) :
    |a ^ (n + 1) - b ^ (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) * |a - b| * (|a| ^ n + |b| ^ n) := by
  have hgeom : a ^ (n + 1) - b ^ (n + 1) =
      (a - b) * ∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i) := by
    rw [mul_comm]
    simpa only [Nat.add_sub_cancel] using (geom_sum₂_mul a b (n + 1)).symm
  rw [hgeom, abs_mul]
  have hsum : |∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i)| ≤
      ((n + 1 : ℕ) : ℝ) * (|a| ^ n + |b| ^ n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), |a ^ i * b ^ (n - i)|
        ≤ ∑ _i ∈ Finset.range (n + 1), (|a| ^ n + |b| ^ n) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_pow, abs_pow]
          rcases le_total |a| |b| with hle | hle
          · calc |a| ^ i * |b| ^ (n - i)
                ≤ |b| ^ i * |b| ^ (n - i) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle i) (by positivity)
              _ = |b| ^ n := by rw [← pow_add, Nat.add_sub_of_le hin]
              _ ≤ |a| ^ n + |b| ^ n := le_add_of_nonneg_left (by positivity)
          · calc |a| ^ i * |b| ^ (n - i)
                ≤ |a| ^ i * |a| ^ (n - i) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hle (n - i))
                    (by positivity)
              _ = |a| ^ n := by rw [← pow_add, Nat.add_sub_of_le hin]
              _ ≤ |a| ^ n + |b| ^ n := le_add_of_nonneg_right (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * (|a| ^ n + |b| ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc |a - b| * |∑ i ∈ Finset.range (n + 1), a ^ i * b ^ (n - i)|
      ≤ |a - b| * (((n + 1 : ℕ) : ℝ) * (|a| ^ n + |b| ^ n)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = ((n + 1 : ℕ) : ℝ) * |a - b| * (|a| ^ n + |b| ^ n) := by ring

/-- Cauchy--Schwarz inequality for nonnegative $L^2$ functions in square-root form. -/
public lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ∫ x, f x * g x ∂ν ≤
      Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (∫ x, g x ^ 2 ∂ν) := by
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf_nn) (.of_forall hg_nn)
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h1

/-- Three-factor $(4, 2, 4)$ Hölder inequality for nonnegative functions. -/
public lemma integral_mul_mul_le_holder424 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {A B C : α → ℝ} (hA_nn : ∀ x, 0 ≤ A x) (hB_nn : ∀ x, 0 ≤ B x) (hC_nn : ∀ x, 0 ≤ C x)
    (hA_m : AEStronglyMeasurable A ν) (hB_m : AEStronglyMeasurable B ν)
    (hC_m : AEStronglyMeasurable C ν)
    (hA4 : Integrable (fun x ↦ A x ^ 4) ν) (hB2 : Integrable (fun x ↦ B x ^ 2) ν)
    (hC4 : Integrable (fun x ↦ C x ^ 4) ν) :
    ∫ x, A x * B x * C x ∂ν ≤
      Real.sqrt (Real.sqrt (∫ x, A x ^ 4 ∂ν)) * Real.sqrt (∫ x, B x ^ 2 ∂ν) *
        Real.sqrt (Real.sqrt (∫ x, C x ^ 4 ∂ν)) := by
  have hA2_lp : MemLp (fun x ↦ A x ^ 2) 2 ν := by
    rw [memLp_two_iff_integrable_sq ((continuous_pow 2).comp_aestronglyMeasurable hA_m)]
    simpa only [← pow_mul] using hA4
  have hC2_lp : MemLp (fun x ↦ C x ^ 2) 2 ν := by
    rw [memLp_two_iff_integrable_sq ((continuous_pow 2).comp_aestronglyMeasurable hC_m)]
    simpa only [← pow_mul] using hC4
  have hAC_sq_int : Integrable (fun x ↦ (A x * C x) ^ 2) ν := by
    have hmul : Integrable (fun x ↦ A x ^ 2 * C x ^ 2) ν := hA2_lp.integrable_mul hC2_lp
    simpa only [mul_pow] using hmul
  have hAC_lp : MemLp (fun x ↦ A x * C x) 2 ν :=
    (memLp_two_iff_integrable_sq (hA_m.mul hC_m)).mpr hAC_sq_int
  have hB_lp : MemLp B 2 ν := (memLp_two_iff_integrable_sq hB_m).mpr hB2
  have h1 := integral_mul_le_sqrt_mul_sqrt
    (fun x ↦ mul_nonneg (hA_nn x) (hC_nn x)) hB_nn hAC_lp hB_lp
  have h2 := integral_mul_le_sqrt_mul_sqrt (fun x ↦ sq_nonneg (A x)) (fun x ↦ sq_nonneg (C x))
    hA2_lp hC2_lp
  have heq : ∫ x, A x * B x * C x ∂ν = ∫ x, (A x * C x) * B x ∂ν :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  have hsq_eq : ∫ x, (A x * C x) ^ 2 ∂ν = ∫ x, A x ^ 2 * C x ^ 2 ∂ν :=
    integral_congr_ae (.of_forall fun x ↦ mul_pow (A x) (C x) 2)
  have hA4_eq : ∫ x, (A x ^ 2) ^ 2 ∂ν = ∫ x, A x ^ 4 ∂ν :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  have hC4_eq : ∫ x, (C x ^ 2) ^ 2 ∂ν = ∫ x, C x ^ 4 ∂ν :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [hA4_eq, hC4_eq] at h2
  rw [← heq, hsq_eq] at h1
  calc ∫ x, A x * B x * C x ∂ν
      ≤ Real.sqrt (∫ x, A x ^ 2 * C x ^ 2 ∂ν) * Real.sqrt (∫ x, B x ^ 2 ∂ν) := h1
    _ ≤ Real.sqrt (Real.sqrt (∫ x, A x ^ 4 ∂ν) * Real.sqrt (∫ x, C x ^ 4 ∂ν)) *
          Real.sqrt (∫ x, B x ^ 2 ∂ν) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.sqrt (∫ x, A x ^ 4 ∂ν)) * Real.sqrt (∫ x, B x ^ 2 ∂ν) *
          Real.sqrt (Real.sqrt (∫ x, C x ^ 4 ∂ν)) := by
        rw [Real.sqrt_mul (Real.sqrt_nonneg _)]; ring

/-- Second-moment and quarter-power moment bounds for $\sqrt{2} B_\delta$ under
`stdWienerInfinitePi`. -/
public lemma integral_gluedWienerProcess_rpow_quarter_le {δ : ℝ} (hδ : 0 ≤ δ) :
    Integrable (fun om ↦ (Real.sqrt 2 * gluedWienerProcess δ.toNNReal om) ^ 2)
        stdWienerInfinitePi ∧
      ∫ om, (Real.sqrt 2 * gluedWienerProcess δ.toNNReal om) ^ 2 ∂stdWienerInfinitePi = 2 * δ ∧
      Integrable (fun om ↦ |Real.sqrt 2 * gluedWienerProcess δ.toNNReal om| ^ (1 / 4 : ℝ))
        stdWienerInfinitePi ∧
      ∫ om, |Real.sqrt 2 * gluedWienerProcess δ.toNNReal om| ^ (1 / 4 : ℝ)
          ∂stdWienerInfinitePi ≤ (2 * δ) ^ (1 / 8 : ℝ) := by
  obtain ⟨hi0, heq0⟩ := integral_gluedWienerProcess_sub_sq le_rfl hδ
  have hsub0 : ∀ om, gluedWienerProcess δ.toNNReal om - gluedWienerProcess (0 : ℝ).toNNReal om =
      gluedWienerProcess δ.toNNReal om := fun om ↦ by
    rw [Real.toNNReal_zero, gluedWienerProcess_zero, sub_zero]
  simp_rw [hsub0, sub_zero] at hi0 heq0
  let X : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦ Real.sqrt 2 * gluedWienerProcess δ.toNNReal om
  have hX_m : Measurable X := measurable_const.mul (measurable_gluedWienerProcess δ.toNNReal)
  have hXa_m : Measurable fun om ↦ |X om| := continuous_abs.measurable.comp hX_m
  have hX2_eq : (fun om ↦ X om ^ 2) = fun om ↦ 2 * gluedWienerProcess δ.toNNReal om ^ 2 :=
    funext fun om ↦ by dsimp only [X]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hX2_int : Integrable (fun om ↦ X om ^ 2) stdWienerInfinitePi := by
    rw [hX2_eq]; exact hi0.const_mul 2
  have hX2_val : ∫ om, X om ^ 2 ∂stdWienerInfinitePi = 2 * δ := by
    rw [hX2_eq, integral_const_mul, heq0]
  have hX1_lp : MemLp (fun om ↦ |X om|) 2 stdWienerInfinitePi := by
    rw [memLp_two_iff_integrable_sq hXa_m.aestronglyMeasurable]
    simpa only [sq_abs] using hX2_int
  have h1_lp : MemLp (fun _ : ℕ → C(unitInterval, ℝ) ↦ (1 : ℝ)) 2 stdWienerInfinitePi :=
    memLp_const 1
  have hI1 : ∫ om, |X om| ∂stdWienerInfinitePi ≤ Real.sqrt (2 * δ) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt (fun om ↦ abs_nonneg (X om)) (fun _ ↦ zero_le_one)
      hX1_lp h1_lp
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one]
      at hcs
    rwa [hX2_val] at hcs
  have hX1_int : Integrable (fun om ↦ |X om|) stdWienerInfinitePi := hX1_lp.integrable one_le_two
  have hXhalf_lp : MemLp (fun om ↦ |X om| ^ (1 / 2 : ℝ)) 2 stdWienerInfinitePi := by
    rw [memLp_two_iff_integrable_sq (hXa_m.pow_const _).aestronglyMeasurable]
    have heq : (fun om ↦ (|X om| ^ (1 / 2 : ℝ)) ^ 2) = fun om ↦ |X om| := funext fun om ↦ by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _)]
    rwa [heq]
  have hIhalf :
      ∫ om, |X om| ^ (1 / 2 : ℝ) ∂stdWienerInfinitePi ≤ Real.sqrt (Real.sqrt (2 * δ)) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (fun om ↦ Real.rpow_nonneg (abs_nonneg (X om)) _) (fun _ ↦ zero_le_one) hXhalf_lp h1_lp
    have heq : (fun om ↦ (|X om| ^ (1 / 2 : ℝ)) ^ 2) = fun om ↦ |X om| := funext fun om ↦ by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _)]
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at hcs
    rw [heq] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt hI1)
  have hXhalf_int : Integrable (fun om ↦ |X om| ^ (1 / 2 : ℝ)) stdWienerInfinitePi :=
    hXhalf_lp.integrable one_le_two
  have hXq_lp : MemLp (fun om ↦ |X om| ^ (1 / 4 : ℝ)) 2 stdWienerInfinitePi := by
    rw [memLp_two_iff_integrable_sq (hXa_m.pow_const _).aestronglyMeasurable]
    have heq : (fun om ↦ (|X om| ^ (1 / 4 : ℝ)) ^ 2) = fun om ↦ |X om| ^ (1 / 2 : ℝ) :=
      funext fun om ↦ by
        rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
    rwa [heq]
  have hIq : ∫ om, |X om| ^ (1 / 4 : ℝ) ∂stdWienerInfinitePi ≤ (2 * δ) ^ (1 / 8 : ℝ) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (fun om ↦ Real.rpow_nonneg (abs_nonneg (X om)) _) (fun _ ↦ zero_le_one) hXq_lp h1_lp
    have heq : (fun om ↦ (|X om| ^ (1 / 4 : ℝ)) ^ 2) = fun om ↦ |X om| ^ (1 / 2 : ℝ) :=
      funext fun om ↦ by
        rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at hcs
    rw [heq] at hcs
    refine (hcs.trans (Real.sqrt_le_sqrt hIhalf)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  exact ⟨hX2_int, hX2_val, hXq_lp.integrable one_le_two, hIq⟩

/-- Every $C^\infty$ periodic function on $\mathbb{T}^1$ is globally Lipschitz with respect to
shifts by `torusQuotient 1 (fun _ ↦ r)`. -/
public lemma exists_lipschitz_of_contDiff_torus {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ (y : UnitAddTorus (Fin 1)) (r : ℝ),
      |w₀ (y + torusQuotient 1 fun _ ↦ r) - w₀ y| ≤ L₀ * |r| := by
  let g : ℝ → ℝ := fun s ↦ w₀ (torusQuotient 1 fun _ ↦ s)
  have hg_cd : ContDiff ℝ ∞ g :=
    hw₀.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
  have hderiv_c : Continuous (deriv g) := (hg_cd.continuous_deriv (by simp))
  have hper : ∀ s : ℝ, g (s + 1) = g s := fun s ↦ by
    dsimp only [g]; congr 1; ext i; simp only [torusQuotient_apply]
    exact QuotientAddGroup.eq.mpr ⟨-1, by simp⟩
  have hderiv_per : ∀ s : ℝ, deriv g (s + 1) = deriv g s := fun s ↦ by
    have hcomp : deriv (fun u ↦ g (u + 1)) s = deriv g (s + 1) := by
      have h1 := (hg_diff (s + 1)).hasDerivAt.comp s ((hasDerivAt_id s).add_const 1)
      simpa only [Function.comp_def, id_eq, mul_one] using h1.deriv
    have heq : (fun u ↦ g (u + 1)) = g := funext hper
    rw [← hcomp, heq]
  have hderiv_int : ∀ (m : ℤ) (s : ℝ), deriv g (s + m) = deriv g s := fun m ↦ by
    induction m using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have ih' := ih s
      push_cast at ih' ⊢
      rw [← add_assoc, hderiv_per, ih']
    | pred k ih =>
      intro s
      have h1 := hderiv_per (s - ((k : ℝ) + 1))
      have heq : s - ((k : ℝ) + 1) + 1 = s - (k : ℝ) := by ring
      rw [heq] at h1
      have h2 := ih s
      push_cast at h2 ⊢
      have heq1 : s + (-(k : ℝ) - 1) = s - ((k : ℝ) + 1) := by ring
      have heq2 : s - (k : ℝ) = s + -(k : ℝ) := by ring
      rw [heq1, ← h1, heq2]
      exact h2
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hderiv_c.continuousOn
  refine ⟨max 0 L, le_max_left 0 L, fun y r ↦ ?_⟩
  have hbd_all : ∀ s : ℝ, ‖deriv g s‖ ≤ max 0 L := fun s ↦ by
    let u : ℝ := s - (⌊s⌋ : ℝ)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hs : s = u + (⌊s⌋ : ℝ) := by dsimp only [u]; ring
    rw [hs, hderiv_int ⌊s⌋ u]
    exact (hL u hu).trans (le_max_right 0 L)
  let s₀ : ℝ := torusLift y 0
  have hy_eq : y = torusQuotient 1 fun _ ↦ s₀ := by
    have hfun : (fun _ : Fin 1 ↦ s₀) = torusLift y :=
      funext fun i ↦ congrArg (torusLift y) (Subsingleton.elim 0 i)
    rw [hfun, torusQuotient_torusLift]
  have hyr_eq : y + torusQuotient 1 (fun _ ↦ r) = torusQuotient 1 fun _ ↦ s₀ + r := by
    rw [hy_eq, ← torusQuotient_add]; congr 1
  rw [hyr_eq, hy_eq]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
    (fun s _ ↦ hg_diff s) (fun s _ ↦ hbd_all s) convex_univ (mem_univ s₀) (mem_univ (s₀ + r))
  simpa only [g, Real.norm_eq_abs, add_sub_cancel_left] using hmv

end AlgebraicHelpers

section UniformChaosBounds

/-- Uniform $L^p$ bound on the product of two independent renormalization factors under
`kpzBM2Measure`. -/
public lemma integral_renormFactor_prod_pow {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (fun q : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        (renormFactor ρ ε t (gluedWienerPath q.1) * renormFactor ρ ε t (gluedWienerPath q.2)) ^ p)
        kpzBM2Measure ∧
      ∫ q, (renormFactor ρ ε t (gluedWienerPath q.1) *
          renormFactor ρ ε t (gluedWienerPath q.2)) ^ p ∂kpzBM2Measure ≤ C ^ 2 := by
  obtain ⟨C, hC, hLp⟩ := exists_uniform_Lp_renormFactor hρ hT p
  refine ⟨C, hC, fun ε hε t ht ↦ ?_⟩
  obtain ⟨hint, hbd⟩ := hLp ε hε t ht
  have hmul : Integrable (fun q : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      renormFactor ρ ε t (gluedWienerPath q.1) ^ p *
      renormFactor ρ ε t (gluedWienerPath q.2) ^ p) kpzBM2Measure := by
    rw [kpzBM2Measure_def]; exact hint.mul_prod hint
  have heq : (fun q : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      (renormFactor ρ ε t (gluedWienerPath q.1) * renormFactor ρ ε t (gluedWienerPath q.2)) ^ p) =
      fun q ↦ renormFactor ρ ε t (gluedWienerPath q.1) ^ p *
        renormFactor ρ ε t (gluedWienerPath q.2) ^ p :=
    funext fun q ↦ mul_pow _ _ p
  rw [heq]
  refine ⟨hmul, ?_⟩
  rw [kpzBM2Measure_def,
    integral_prod_mul (f := fun om ↦ renormFactor ρ ε t (gluedWienerPath om) ^ p)
      (g := fun om ↦ renormFactor ρ ε t (gluedWienerPath om) ^ p)]
  have hnn : 0 ≤ ∫ om, renormFactor ρ ε t (gluedWienerPath om) ^ p ∂stdWienerInfinitePi :=
    integral_nonneg fun om ↦ pow_nonneg (by rw [renormFactor_apply]; exact (Real.exp_pos _).le) p
  rw [sq]
  exact mul_le_mul hbd hbd hnn hC

/-- **Uniform $L^2(\Delta_n)$ chaos norm bound for `sheApproxChaosKernel`**: for every
$\varepsilon \in (0, 1]$, $t \in [0, T]$, $x \in \mathbb{T}^1$, continuous $w_0$ with
$|w_0| \le M$, and $n \in \mathbb{N}$,
$$\|g_n^{(\varepsilon)}(t, x)\|_{L^2(\Delta_n)} \le M C R^n / (n!)^{1/4}.$$ -/
public theorem exists_norm_toLp_sheApproxChaosKernel_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), ∀ x : UnitAddTorus (Fin 1),
        ∀ {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {M : ℝ}, 0 ≤ M →
          (∀ y, |w₀ y| ≤ M) → ∀ n : ℕ,
            ‖(memLp_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ x n).toLp
              (sheApproxChaosKernel ρ ε w₀ n t x)‖ ≤
              M * C * R ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₂, hC₂, hPhi2⟩ := integral_renormFactor_prod_pow hρ.1 hT 2
  let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
  let R₀ : ℝ := 4 * (Real.sqrt T + 1) * L * Real.sqrt T
  have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀, L]; positivity
  refine ⟨Real.sqrt C₂, Real.sqrt (Real.sqrt 2 * R₀), by positivity, by positivity,
    fun ε hε t ht x w₀ hw₀ M hM_nn hM n ↦ ?_⟩
  let hmem := memLp_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ x n
  have hsq : ‖hmem.toLp (sheApproxChaosKernel ρ ε w₀ n t x)‖ ^ 2 =
      ((n.factorial : ℝ)⁻¹) * ∫ p,
        (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
        (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
        pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n ∂kpzBM2Measure := by
    rw [norm_sq_toLp_eq_integral_sq hmem]
    have hmul := integral_sheApproxChaosKernel_mul_eq hρ hε.1 ht.1 hw₀ hw₀ x x n
    simp_rw [sq, sub_self] at hmul ⊢
    exact hmul
  let A : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
    renormFactor ρ ε t (gluedWienerPath p.1) * renormFactor ρ ε t (gluedWienerPath p.2)
  let B : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
    |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ n
  have hA_nn : ∀ p, 0 ≤ A p := fun p ↦
    mul_nonneg (by rw [renormFactor_apply]; exact (Real.exp_pos _).le)
      (by rw [renormFactor_apply]; exact (Real.exp_pos _).le)
  have hB_nn : ∀ p, 0 ≤ B p := fun p ↦ pow_nonneg (abs_nonneg _) n
  have hA_m : Measurable A :=
    ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
      (measurable_gluedWienerPath.comp measurable_fst)).mul
    ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
      (measurable_gluedWienerPath.comp measurable_snd))
  have hB_m : Measurable B := by
    have hBeq : B = fun p ↦
        |rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ n :=
      funext fun p ↦ by dsimp only [B]; rw [pairCov_apply]
    rw [hBeq]
    exact ((continuous_rectPairCov hρ.1 ε t t 0).abs.pow n).measurable.comp
      ((measurable_gluedWienerPath.comp measurable_fst).prodMk
        (measurable_gluedWienerPath.comp measurable_snd))
  obtain ⟨hA2_int, hA2_bd⟩ := hPhi2 ε hε t ht
  obtain ⟨K_pc, _, hK_pc⟩ := abs_rectPairCov_le_const hρ.1 ε ht.1 ht.1
  have hB2_int : Integrable (fun p ↦ B p ^ 2) kpzBM2Measure :=
    Integrable.of_bound (hB_m.pow_const 2).aestronglyMeasurable ((K_pc ^ n) ^ 2)
      (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) n) ?_ 2
      change |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ n ≤ K_pc ^ n
      rw [pairCov_apply]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_pc 0 _ _) n)
  have hA_lp : MemLp A 2 kpzBM2Measure :=
    (memLp_two_iff_integrable_sq hA_m.aestronglyMeasurable).mpr hA2_int
  have hB_lp : MemLp B 2 kpzBM2Measure :=
    (memLp_two_iff_integrable_sq hB_m.aestronglyMeasurable).mpr hB2_int
  have hAB_int : Integrable (fun p ↦ A p * B p) kpzBM2Measure := hA_lp.integrable_mul hB_lp
  have hpt_abs : ∀ p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
      |(w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
        (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
        pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n| ≤
        M ^ 2 * (A p * B p) := fun p ↦ by
    have hp1 : 0 < renormFactor ρ ε t (gluedWienerPath p.1) := by
      rw [renormFactor_apply]; exact Real.exp_pos _
    have hp2 : 0 < renormFactor ρ ε t (gluedWienerPath p.2) := by
      rw [renormFactor_apply]; exact Real.exp_pos _
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hp1, abs_of_pos hp2]
    have h1 := hM (torusBM x t p.1)
    have h2 := hM (torusBM x t p.2)
    have hprod : |w₀ (torusBM x t p.1)| * |w₀ (torusBM x t p.2)| ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hM_nn
    have hre : |w₀ (torusBM x t p.1)| * renormFactor ρ ε t (gluedWienerPath p.1) *
        (|w₀ (torusBM x t p.2)| * renormFactor ρ ε t (gluedWienerPath p.2)) *
        |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ n =
        (|w₀ (torusBM x t p.1)| * |w₀ (torusBM x t p.2)|) * (A p * B p) := by
      dsimp only [A, B]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right hprod (mul_nonneg (hA_nn p) (hB_nn p))
  have hpt : ∀ p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
      (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
      (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
      pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n ≤
      M ^ 2 * (A p * B p) := fun p ↦ (le_abs_self _).trans (hpt_abs p)
  have hlhs_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
      (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
      (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
      pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n) kpzBM2Measure := by
    refine (hAB_int.const_mul (M ^ 2)).mono' ?_
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hpt_abs p)
    have hpc_m : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
        pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n) := by
      have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
          pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n) =
          fun p ↦ rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n :=
        funext fun p ↦ by rw [pairCov_apply]
      rw [heq]
      exact ((continuous_rectPairCov hρ.1 ε t t 0).pow n).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))
    exact (((hw₀.measurable.comp ((measurable_torusBM x t).comp measurable_fst)).mul
        ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
          (measurable_gluedWienerPath.comp measurable_fst))).mul
        ((hw₀.measurable.comp ((measurable_torusBM x t).comp measurable_snd)).mul
        ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
          (measurable_gluedWienerPath.comp measurable_snd)))).mul hpc_m |>.aestronglyMeasurable
  have hB2_bd : ∫ p, B p ^ 2 ∂kpzBM2Measure ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * R₀ ^ (2 * n) := by
    have heqB : (fun p ↦ B p ^ 2) =
        fun p ↦ |rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ (2 * n) :=
      funext fun p ↦ by dsimp only [B]; rw [pairCov_apply, ← pow_mul, mul_comm]
    rw [heqB]
    have hmom := integral_abs_rectPairCov_pow_le hρ.1 hε.1 ht.1 ht.2 ht.1 0 (2 * n)
    have ht_pow : t ^ (((2 * n : ℕ) : ℝ) / 2) ≤ (Real.sqrt T) ^ (2 * n) := by
      have hexp : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul, Real.sq_sqrt hT]
      exact pow_le_pow_left₀ ht.1 ht.2 n
    have hfac : Real.sqrt ((2 * n).factorial : ℝ) ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) := by
      calc Real.sqrt ((2 * n).factorial : ℝ)
          ≤ Real.sqrt ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (factorial_two_mul_le n)
        _ = Real.sqrt ((2 : ℝ) ^ (2 * n)) * Real.sqrt ((n.factorial : ℝ) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), pow_mul]; norm_num
        _ = (2 : ℝ) ^ n * (n.factorial : ℝ) := by
            rw [pow_mul', Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    refine hmom.trans ?_
    calc Real.sqrt ((2 * n).factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ (2 * n) *
          t ^ (((2 * n : ℕ) : ℝ) / 2)
        ≤ ((2 : ℝ) ^ n * (n.factorial : ℝ)) * (4 * (Real.sqrt T + 1) * L) ^ (2 * n) *
            (Real.sqrt T) ^ (2 * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac (by dsimp only [L]; positivity))
            ht_pow (Real.rpow_nonneg ht.1 _) (by dsimp only [L]; positivity)
      _ = (2 : ℝ) ^ n * (n.factorial : ℝ) * R₀ ^ (2 * n) := by
          dsimp only [R₀]; rw [mul_assoc, ← mul_pow]
  have hcs := integral_mul_le_sqrt_mul_sqrt hA_nn hB_nn hA_lp hB_lp
  have hsqrtA : Real.sqrt (∫ p, A p ^ 2 ∂kpzBM2Measure) ≤ C₂ := by
    calc Real.sqrt (∫ p, A p ^ 2 ∂kpzBM2Measure) ≤ Real.sqrt (C₂ ^ 2) := Real.sqrt_le_sqrt hA2_bd
      _ = C₂ := Real.sqrt_sq hC₂
  have hsqrtB : Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure) ≤
      (Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ) := by
    calc Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure)
        ≤ Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ) * R₀ ^ (2 * n)) := Real.sqrt_le_sqrt hB2_bd
      _ = Real.sqrt (((Real.sqrt 2 * R₀) ^ n) ^ 2 * (n.factorial : ℝ)) := by
          congr 1
          have hsq2 : ((Real.sqrt 2 * R₀) ^ n) ^ 2 = (2 : ℝ) ^ n * R₀ ^ (2 * n) := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num),
              ← pow_mul, mul_comm n 2]
          rw [hsq2]; ring
      _ = (Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsq_bd : ‖hmem.toLp (sheApproxChaosKernel ρ ε w₀ n t x)‖ ^ 2 ≤
      (M * Real.sqrt C₂ * (Real.sqrt (Real.sqrt 2 * R₀)) ^ n /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [hsq]
    have hint_le : ∫ p, (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
        (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
        pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n ∂kpzBM2Measure ≤
        M ^ 2 * (C₂ * ((Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ))) := by
      refine (integral_mono hlhs_int (hAB_int.const_mul (M ^ 2)) hpt).trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg M)
      exact mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) hC₂
    refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hfact_pos.le)).trans_eq ?_
    have hfac_div : (n.factorial : ℝ)⁻¹ * Real.sqrt (n.factorial : ℝ) =
        (((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2)⁻¹ := by
      have h1 : ((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (n.factorial : ℝ) := by
        rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hfact_pos.le,
          Real.sqrt_eq_rpow]
        norm_num
      rw [h1]
      have hsqf : Real.sqrt (n.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfact_pos).ne'
      have hsq2 : Real.sqrt (n.factorial : ℝ) ^ 2 = (n.factorial : ℝ) :=
        Real.sq_sqrt hfact_pos.le
      field_simp [hsqf, hfact_pos.ne']
      linarith
    have hRsq : (Real.sqrt (Real.sqrt 2 * R₀) ^ n) ^ 2 = (Real.sqrt 2 * R₀) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity)]
    have hrhs : (M * Real.sqrt C₂ * (Real.sqrt (Real.sqrt 2 * R₀)) ^ n /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        M ^ 2 * C₂ * (Real.sqrt 2 * R₀) ^ n * (((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2)⁻¹ := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC₂, hRsq, div_eq_mul_inv]
    rw [hrhs]
    calc (n.factorial : ℝ)⁻¹ *
          (M ^ 2 * (C₂ * ((Real.sqrt 2 * R₀) ^ n * Real.sqrt (n.factorial : ℝ))))
        = M ^ 2 * C₂ * (Real.sqrt 2 * R₀) ^ n *
            ((n.factorial : ℝ)⁻¹ * Real.sqrt (n.factorial : ℝ)) := by ring
      _ = M ^ 2 * C₂ * (Real.sqrt 2 * R₀) ^ n * (((n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2)⁻¹ := by
          rw [hfac_div]
  have hrhs_nn : 0 ≤ M * Real.sqrt C₂ * (Real.sqrt (Real.sqrt 2 * R₀)) ^ n /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by positivity
  nlinarith [norm_nonneg (hmem.toLp (sheApproxChaosKernel ρ ε w₀ n t x)), hsq_bd, hrhs_nn]

/-- **Uniform spatial increment $L^2(\Delta_n)$ bound for `sheApproxChaosKernel`**: for every
Lipschitz continuous $w_0$ with $|w_0| \le M$ and Lipschitz constant $L_0$, $\varepsilon \in (0,1]$,
$t \in [0, T]$, $x \in \mathbb{T}^1$, $r \in \mathbb{R}$, and $n \in \mathbb{N}$,
$$\|g_n^{(\varepsilon)}(t, x + [r]) - g_n^{(\varepsilon)}(t, x)\|_{L^2(\Delta_n)}
  \le \big(L_0 C_1 |r| + M C_2 |r|^{1/8}\big) R^n / (n!)^{1/4}.$$ -/
public theorem exists_norm_toLp_sheApproxChaosKernel_sub_space_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₁ C₂ R : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 1 ≤ R ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
        ∀ (x : UnitAddTorus (Fin 1)) (r : ℝ),
          ∀ {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {M L₀ : ℝ},
            0 ≤ M → 0 ≤ L₀ → (∀ y, |w₀ y| ≤ M) →
            (∀ (y : UnitAddTorus (Fin 1)) (u : ℝ),
              |w₀ (y + torusQuotient 1 fun _ ↦ u) - w₀ y| ≤ L₀ * |u|) →
            ∀ n : ℕ,
              let h : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ r
              ‖(memLp_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ (x + h) n).toLp
                  (sheApproxChaosKernel ρ ε w₀ n t (x + h)) -
                (memLp_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ x n).toLp
                  (sheApproxChaosKernel ρ ε w₀ n t x)‖ ≤
                (L₀ * C₁ * |r| + M * C₂ * |r| ^ (1 / 8 : ℝ)) * R ^ n /
                  (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨Ca, Ra, hCa, hRa, hL2⟩ := exists_norm_toLp_sheApproxChaosKernel_le hρ hT
  obtain ⟨C₄, hC₄, hPhi4⟩ := integral_renormFactor_prod_pow hρ.1 hT 4
  let L : ℝ := (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2
  let R₀ : ℝ := 4 * (Real.sqrt T + 1) * L * Real.sqrt T
  have hR₀_nn : 0 ≤ R₀ := by dsimp only [R₀, L]; positivity
  let C_sp : ℝ := 128 * L ^ 2 * (Real.sqrt T + 1) * T ^ (3 / 4 : ℝ)
  have hCsp_nn : 0 ≤ C_sp := by dsimp only [C_sp, L]; positivity
  let C₂ : ℝ := 2 * Real.sqrt (Real.sqrt C₄ * Real.sqrt C_sp)
  let R : ℝ := max (max 1 Ra) (2 * Real.sqrt (R₀ + 1))
  have hR_ge1 : 1 ≤ R := (le_max_left 1 Ra).trans (le_max_left _ _)
  have hRa_le : Ra ≤ R := (le_max_right 1 Ra).trans (le_max_left _ _)
  have hRb_le : 2 * Real.sqrt (R₀ + 1) ≤ R := le_max_right _ _
  refine ⟨Ca, C₂, R, hCa, by positivity, hR_ge1,
    fun ε hε t ht x r w₀ hw₀ M L₀ hM_nn hL₀_nn hM hLip n ↦ ?_⟩
  intro h
  let w_sh : UnitAddTorus (Fin 1) → ℝ := fun y ↦ w₀ (y + h)
  let w_df : UnitAddTorus (Fin 1) → ℝ := fun y ↦ w₀ (y + h) - w₀ y
  have hwsh_c : Continuous w_sh := hw₀.comp (continuous_id.add continuous_const)
  have hwdf_c : Continuous w_df := hwsh_c.sub hw₀
  let h1 := memLp_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ (x + h) n
  let h2 := memLp_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ x n
  let hmid := memLp_sheApproxChaosKernel hρ.1 ε ht.1 hwsh_c x n
  let hdf := memLp_sheApproxChaosKernel hρ.1 ε ht.1 hwdf_c x n
  -- Triangle split: `g(w₀, x+h) - g(w₀, x) = (g(w₀, x+h) - g(w_sh, x)) + g(w_df, x)`
  have hlin_pt : ∀ z, sheApproxChaosKernel ρ ε w_sh n t x z -
      sheApproxChaosKernel ρ ε w₀ n t x z = sheApproxChaosKernel ρ ε w_df n t x z := fun z ↦ by
    obtain ⟨E, _, hE⟩ := exists_bound_renormFactor hρ.1 ε ht.1
    obtain ⟨K, _, hK⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht.1
    have hint_f : ∀ {g : UnitAddTorus (Fin 1) → ℝ}, Continuous g →
        Integrable (fun omB ↦ g (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
          ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)) stdWienerInfinitePi :=
      fun {g} hg ↦ by
        obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
        refine Integrable.of_bound
          (((hg.measurable.comp (measurable_torusBM x t)).mul
            ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp measurable_gluedWienerPath)).mul
            (Finset.measurable_prod _ fun j _ ↦
              (continuous_pathNoiseKernel_joint hρ.1 ε t x).measurable.comp
                (measurable_gluedWienerPath.prodMk measurable_const))).aestronglyMeasurable
          (max 0 Mg * E * K ^ n) (.of_forall fun omB ↦ ?_)
        have hp : 0 < renormFactor ρ ε t (gluedWienerPath omB) := by
          rw [renormFactor_apply]; exact Real.exp_pos _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
        have hg1 : |g (torusBM x t omB)| ≤ max 0 Mg :=
          (Real.norm_eq_abs _ ▸ hMg _ (mem_univ _)).trans (le_max_right 0 Mg)
        have hkn : ∏ j : Fin n, |pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)| ≤ K ^ n := by
          calc ∏ j : Fin n, |pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)|
              ≤ ∏ _j : Fin n, K := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                fun j _ ↦ hK x _ (z j)
            _ = K ^ n := by simp
        exact mul_le_mul (mul_le_mul hg1 (hE _) hp.le (le_max_left 0 Mg)) hkn
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by
            have hE_nn : 0 ≤ E := hp.le.trans (hE _)
            have hK_nn : 0 ≤ K := (abs_nonneg _).trans (hK x (gluedWienerPath omB) (0, 0))
            positivity)
    simp only [sheApproxChaosKernel_apply]
    rw [← integral_sub (hint_f hwsh_c) (hint_f hw₀)]
    refine integral_congr_ae (.of_forall fun omB ↦ ?_)
    dsimp only [w_sh, w_df]; ring
  have hmid_sub_eq : hmid.toLp _ - h2.toLp _ = hdf.toLp _ := by
    rw [← MemLp.toLp_sub hmid h2]
    exact MemLp.toLp_congr (hmid.sub h2) hdf (.of_forall hlin_pt)
  have htri : ‖h1.toLp _ - h2.toLp _‖ ≤ ‖hdf.toLp _‖ + ‖h1.toLp _ - hmid.toLp _‖ := by
    have ht1 := norm_add_le (hmid.toLp _ - h2.toLp _) (h1.toLp _ - hmid.toLp _)
    rw [hmid_sub_eq] at ht1
    have hcan : (hmid.toLp _ - h2.toLp _) + (h1.toLp _ - hmid.toLp _) = h1.toLp _ - h2.toLp _ := by
      abel
    rw [← hmid_sub_eq, hcan, hmid_sub_eq] at ht1
    exact ht1
  have hpartA : ‖hdf.toLp _‖ ≤ L₀ * Ca * |r| * R ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
    have hb := hL2 ε hε t ht x hwdf_c (by positivity : 0 ≤ L₀ * |r|) (fun y ↦ hLip y r) n
    refine hb.trans ?_
    have hpow : Ra ^ n ≤ R ^ n := pow_le_pow_left₀ hRa hRa_le n
    have hmul : L₀ * |r| * Ca * Ra ^ n ≤ L₀ * Ca * |r| * R ^ n := by
      have : L₀ * |r| * Ca = L₀ * Ca * |r| := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    exact div_le_div_of_nonneg_right hmul (by positivity)
  -- Part B: `‖h1.toLp _ - hmid.toLp _‖` (0 for `n = 0`; 2-path cov + (4,2,4) Holder for `k+1`)
  have hpartB : ‖h1.toLp _ - hmid.toLp _‖ ≤
      M * C₂ * |r| ^ (1 / 8 : ℝ) * R ^ n / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
    cases n with
    | zero =>
      have h0_pt : ∀ z : Fin 0 → ℝ × UnitAddTorus (Fin 1),
          sheApproxChaosKernel ρ ε w₀ 0 t (x + h) z =
            sheApproxChaosKernel ρ ε w_sh 0 t x z := fun z ↦ by
        simp only [sheApproxChaosKernel_zero]
        refine integral_congr_ae (.of_forall fun omB ↦ ?_)
        dsimp only
        have hbm : torusBM (x + h) t omB = torusBM x t omB + h := by
          rw [torusBM_apply, torusBM_apply]; abel
        rw [hbm]
      have h0_eq : h1.toLp _ = hmid.toLp _ := MemLp.toLp_congr h1 hmid (.of_forall h0_pt)
      rw [h0_eq, sub_self, norm_zero]
      positivity
    | succ k =>
      have hsq : ‖h1.toLp _ - hmid.toLp _‖ ^ 2 =
          ((2 : ℝ) / ((k + 1).factorial : ℝ)) * ∫ p,
            w₀ (torusBM (x + h) t p.1) * w₀ (torusBM (x + h) t p.2) *
            (renormFactor ρ ε t (gluedWienerPath p.1) * renormFactor ρ ε t (gluedWienerPath p.2)) *
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
              pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1))
            ∂kpzBM2Measure := by
        rw [← MemLp.toLp_sub h1 hmid, norm_sq_toLp_eq_integral_sq (h1.sub hmid)]
        have hexp : (fun z ↦ (sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z -
              sheApproxChaosKernel ρ ε w_sh (k + 1) t x z) ^ 2) =
            fun z ↦
              (sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z *
                sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z +
              sheApproxChaosKernel ρ ε w_sh (k + 1) t x z *
                sheApproxChaosKernel ρ ε w_sh (k + 1) t x z) -
              2 * (sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z *
                sheApproxChaosKernel ρ ε w_sh (k + 1) t x z) :=
          funext fun z ↦ by ring
        have hi11 : Integrable (fun z ↦ sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z *
            sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z) (orderedSimplexMeasure (k + 1)) :=
          h1.integrable_mul h1
        have hi22 : Integrable (fun z ↦ sheApproxChaosKernel ρ ε w_sh (k + 1) t x z *
            sheApproxChaosKernel ρ ε w_sh (k + 1) t x z) (orderedSimplexMeasure (k + 1)) :=
          hmid.integrable_mul hmid
        have hi12 : Integrable (fun z ↦ sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z *
            sheApproxChaosKernel ρ ε w_sh (k + 1) t x z) (orderedSimplexMeasure (k + 1)) :=
          h1.integrable_mul hmid
        have hi_sum : Integrable (fun z ↦
            sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z *
              sheApproxChaosKernel ρ ε w₀ (k + 1) t (x + h) z +
            sheApproxChaosKernel ρ ε w_sh (k + 1) t x z *
              sheApproxChaosKernel ρ ε w_sh (k + 1) t x z) (orderedSimplexMeasure (k + 1)) :=
          hi11.add hi22
        dsimp only [Pi.sub_apply]
        rw [hexp, integral_sub hi_sum (hi12.const_mul 2), integral_add hi11 hi22,
          integral_const_mul,
          integral_sheApproxChaosKernel_mul_eq hρ hε.1 ht.1 hw₀ hw₀ (x + h) (x + h) (k + 1),
          integral_sheApproxChaosKernel_mul_eq hρ hε.1 ht.1 hwsh_c hwsh_c x x (k + 1),
          integral_sheApproxChaosKernel_mul_eq hρ hε.1 ht.1 hw₀ hwsh_c (x + h) x (k + 1)]
        have hsub_h : (x + h) - x = h := add_sub_cancel_left x h
        have hbm_sh : ∀ omB, w_sh (torusBM x t omB) = w₀ (torusBM (x + h) t omB) := fun omB ↦ by
          dsimp only [w_sh]; congr 1; rw [torusBM_apply, torusBM_apply]; abel
        simp_rw [sub_self, hsub_h, hbm_sh]
        obtain ⟨K_pc, _, hK_pc⟩ := abs_rectPairCov_le_const hρ.1 ε ht.1 ht.1
        obtain ⟨E_r, _, hE_r⟩ := exists_bound_renormFactor hρ.1 ε ht.1
        have hint_cov : ∀ h' : UnitAddTorus (Fin 1), Integrable (fun p :
            (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
            (w₀ (torusBM (x + h) t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
            (w₀ (torusBM (x + h) t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
            pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1))
            kpzBM2Measure := fun h' ↦ by
          have hpc_m : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
              pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)) := by
            have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
                pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)) =
                fun p ↦ rectPairCov ρ ε t t h' (gluedWienerPath p.1)
                  (gluedWienerPath p.2) ^ (k + 1) :=
              funext fun p ↦ by rw [pairCov_apply]
            rw [heq]
            exact ((continuous_rectPairCov hρ.1 ε t t h').pow (k + 1)).measurable.comp
              ((measurable_gluedWienerPath.comp measurable_fst).prodMk
                (measurable_gluedWienerPath.comp measurable_snd))
          refine Integrable.of_bound
            ((((hw₀.measurable.comp ((measurable_torusBM (x + h) t).comp measurable_fst)).mul
              ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
                (measurable_gluedWienerPath.comp measurable_fst))).mul
              ((hw₀.measurable.comp ((measurable_torusBM (x + h) t).comp measurable_snd)).mul
              ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
                (measurable_gluedWienerPath.comp measurable_snd)))).mul hpc_m).aestronglyMeasurable
            ((M * E_r) * (M * E_r) * K_pc ^ (k + 1)) (.of_forall fun p ↦ by
              have hp1 : 0 < renormFactor ρ ε t (gluedWienerPath p.1) := by
                rw [renormFactor_apply]; exact Real.exp_pos _
              have hp2 : 0 < renormFactor ρ ε t (gluedWienerPath p.2) := by
                rw [renormFactor_apply]; exact Real.exp_pos _
              have hE_nn : 0 ≤ E_r := hp1.le.trans (hE_r _)
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hp1,
                abs_of_pos hp2, pairCov_apply]
              exact mul_le_mul
                (mul_le_mul (mul_le_mul (hM _) (hE_r _) hp1.le hM_nn)
                  (mul_le_mul (hM _) (hE_r _) hp2.le hM_nn) (by positivity) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg _) (hK_pc h' _ _) (k + 1))
                (by positivity) (by positivity))
        have hcomb :
            ((k + 1).factorial : ℝ)⁻¹ * ∫ p,
                (w₀ (torusBM (x + h) t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
                (w₀ (torusBM (x + h) t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
                pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)
                ∂kpzBM2Measure +
              ((k + 1).factorial : ℝ)⁻¹ * ∫ p,
                (w₀ (torusBM (x + h) t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
                (w₀ (torusBM (x + h) t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
                pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)
                ∂kpzBM2Measure -
              2 * (((k + 1).factorial : ℝ)⁻¹ * ∫ p,
                (w₀ (torusBM (x + h) t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
                (w₀ (torusBM (x + h) t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
                pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)
                ∂kpzBM2Measure) =
            (2 / ((k + 1).factorial : ℝ)) *
              ((∫ p, (w₀ (torusBM (x + h) t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
                  (w₀ (torusBM (x + h) t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
                  pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)
                  ∂kpzBM2Measure) -
                ∫ p, (w₀ (torusBM (x + h) t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
                  (w₀ (torusBM (x + h) t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
                  pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)
                  ∂kpzBM2Measure) := by ring
        rw [hcomb, ← integral_sub (hint_cov 0) (hint_cov h)]
        congr 1; refine integral_congr_ae (.of_forall fun p ↦ by ring)
      let A : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
        renormFactor ρ ε t (gluedWienerPath p.1) * renormFactor ρ ε t (gluedWienerPath p.2)
      let B : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
        |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
          pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2)|
      let D₀ : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
        |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k
      let D₁ : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
        |pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k
      have hA_nn : ∀ p, 0 ≤ A p := fun p ↦
        mul_nonneg (by rw [renormFactor_apply]; exact (Real.exp_pos _).le)
          (by rw [renormFactor_apply]; exact (Real.exp_pos _).le)
      have hA_m : Measurable A :=
        ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
          (measurable_gluedWienerPath.comp measurable_fst)).mul
        ((continuous_renormFactor hρ.1 ε ht.1).measurable.comp
          (measurable_gluedWienerPath.comp measurable_snd))
      have hB_m : Measurable B := by
        have hBeq : B = fun p ↦
            |rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              rectPairCov ρ ε t t h (gluedWienerPath p.1) (gluedWienerPath p.2)| :=
          funext fun p ↦ by dsimp only [B]; simp only [pairCov_apply]
        rw [hBeq]
        exact ((continuous_rectPairCov hρ.1 ε t t 0).sub
          (continuous_rectPairCov hρ.1 ε t t h)).abs.measurable.comp
            ((measurable_gluedWienerPath.comp measurable_fst).prodMk
              (measurable_gluedWienerPath.comp measurable_snd))
      have hD_m : ∀ h' : UnitAddTorus (Fin 1), Measurable (fun p :
          (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
          |pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) := fun h' ↦ by
        have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
            |pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) =
            fun p ↦ |rectPairCov ρ ε t t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k :=
          funext fun p ↦ by rw [pairCov_apply]
        rw [heq]
        exact ((continuous_rectPairCov hρ.1 ε t t h').abs.pow k).measurable.comp
          ((measurable_gluedWienerPath.comp measurable_fst).prodMk
            (measurable_gluedWienerPath.comp measurable_snd))
      obtain ⟨hA4_int, hA4_bd⟩ := hPhi4 ε hε t ht
      obtain ⟨K_pc, _, hK_pc⟩ := abs_rectPairCov_le_const hρ.1 ε ht.1 ht.1
      have hB2_int : Integrable (fun p ↦ B p ^ 2) kpzBM2Measure :=
        Integrable.of_bound (hB_m.pow_const 2).aestronglyMeasurable ((2 * K_pc) ^ 2)
          (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            dsimp only [B]; simp only [pairCov_apply]
            have hb1 := hK_pc 0 (gluedWienerPath p.1) (gluedWienerPath p.2)
            have hb2 := hK_pc h (gluedWienerPath p.1) (gluedWienerPath p.2)
            exact (abs_sub _ _).trans (by linarith))
      have hD4_int : ∀ h' : UnitAddTorus (Fin 1), Integrable (fun p ↦
          (|pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) ^ 4)
          kpzBM2Measure := fun h' ↦
        Integrable.of_bound ((hD_m h').pow_const 4).aestronglyMeasurable ((K_pc ^ k) ^ 4)
          (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            refine pow_le_pow_left₀ (by positivity) ?_ 4
            rw [pairCov_apply]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_pc h' _ _) k)
      have hB2_bd : ∫ p, B p ^ 2 ∂kpzBM2Measure ≤ C_sp * |r| ^ (1 / 2 : ℝ) := by
        have heqB : (fun p ↦ B p ^ 2) = fun p ↦
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2)) ^ 2 :=
          funext fun p ↦ sq_abs _
        rw [heqB]
        have hCsp_eq : C_sp = 128 * (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 4 * (Real.sqrt T + 1) *
            T ^ (3 / 4 : ℝ) := by
          dsimp only [C_sp, L]; ring
        rw [hCsp_eq]
        exact integral_pairCov_sub_sq_le hρ.1 hT hε.1 ht.1 ht.2 r
      have hD4_bd : ∀ h' : UnitAddTorus (Fin 1),
          Real.sqrt (Real.sqrt (∫ p,
            (|pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) ^ 4
            ∂kpzBM2Measure)) ≤ (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ) := fun h' ↦ by
        have heqD : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
            (|pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) ^ 4) =
            fun p ↦ |rectPairCov ρ ε t t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^
              (4 * k) := funext fun p ↦ by rw [pairCov_apply, ← pow_mul, mul_comm]
        rw [heqD]
        have hmom := integral_abs_rectPairCov_pow_le hρ.1 hε.1 ht.1 ht.2 ht.1 h' (4 * k)
        have ht_pow : t ^ (((4 * k : ℕ) : ℝ) / 2) ≤ (Real.sqrt T) ^ (4 * k) := by
          have hexp : ((4 * k : ℕ) : ℝ) / 2 = ((2 * k : ℕ) : ℝ) := by push_cast; ring
          have h4k : 4 * k = 2 * (2 * k) := by omega
          have hsqT : (Real.sqrt T) ^ (4 * k) = T ^ (2 * k) := by
            rw [h4k, pow_mul, Real.sq_sqrt hT]
          rw [hexp, Real.rpow_natCast, hsqT]
          exact pow_le_pow_left₀ ht.1 ht.2 (2 * k)
        have hfac : Real.sqrt ((4 * k).factorial : ℝ) ≤ (16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := by
          calc Real.sqrt ((4 * k).factorial : ℝ)
              ≤ Real.sqrt ((256 : ℝ) ^ k * (k.factorial : ℝ) ^ 4) :=
                Real.sqrt_le_sqrt (factorial_four_mul_le k)
            _ = Real.sqrt (((16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) ^ 2) := by
                congr 1; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
            _ = (16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 := Real.sqrt_sq (by positivity)
        have h4le : ∫ p, |rectPairCov ρ ε t t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^
            (4 * k) ∂kpzBM2Measure ≤ ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4 := by
          refine hmom.trans ?_
          calc Real.sqrt ((4 * k).factorial : ℝ) * (4 * (Real.sqrt T + 1) * L) ^ (4 * k) *
                t ^ (((4 * k : ℕ) : ℝ) / 2)
              ≤ ((16 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) * (4 * (Real.sqrt T + 1) * L) ^ (4 * k) *
                  (Real.sqrt T) ^ (4 * k) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hfac (by dsimp only [L]; positivity))
                  ht_pow (Real.rpow_nonneg ht.1 _) (by dsimp only [L]; positivity)
            _ = ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4 := by
                have h24 : (2 : ℝ) ^ (4 * k) = (16 : ℝ) ^ k := by
                  rw [pow_mul]; norm_num
                have h4eq : (4 : ℕ) = 2 * 2 := rfl
                have hf4 : Real.sqrt (k.factorial : ℝ) ^ 4 = (k.factorial : ℝ) ^ 2 := by
                  rw [h4eq, pow_mul, Real.sq_sqrt (by positivity)]
                have hR4 : (2 * R₀) ^ (4 * k) =
                    (16 : ℝ) ^ k * (4 * (Real.sqrt T + 1) * L) ^ (4 * k) *
                      Real.sqrt T ^ (4 * k) := by
                  dsimp only [R₀]; rw [mul_pow, h24, mul_pow]; ring
                rw [mul_pow ((2 * R₀) ^ k), hf4, ← pow_mul, mul_comm k 4, hR4]; ring
        have h4eq : (4 : ℕ) = 2 * 2 := rfl
        calc Real.sqrt (Real.sqrt _)
            ≤ Real.sqrt (Real.sqrt (((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) ^ 4)) :=
              Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h4le)
          _ = (2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ) := by
              rw [h4eq, pow_mul, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      have hsqA4 : Real.sqrt (Real.sqrt (∫ p, A p ^ 4 ∂kpzBM2Measure)) ≤ Real.sqrt C₄ := by
        calc Real.sqrt (Real.sqrt (∫ p, A p ^ 4 ∂kpzBM2Measure))
            ≤ Real.sqrt (Real.sqrt (C₄ ^ 2)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hA4_bd)
          _ = Real.sqrt C₄ := by rw [Real.sqrt_sq hC₄]
      have hsqB2 : Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure) ≤
          Real.sqrt C_sp * |r| ^ (1 / 4 : ℝ) := by
        calc Real.sqrt (∫ p, B p ^ 2 ∂kpzBM2Measure)
            ≤ Real.sqrt (C_sp * |r| ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt hB2_bd
          _ = Real.sqrt C_sp * |r| ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_mul hCsp_nn, Real.sqrt_eq_rpow (|r| ^ (1 / 2 : ℝ)),
                ← Real.rpow_mul (abs_nonneg _)]
              norm_num
      have hH_le : ∀ h' : UnitAddTorus (Fin 1),
          ∫ p, A p * B p * |pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k
              ∂kpzBM2Measure ≤
            Real.sqrt C₄ * (Real.sqrt C_sp * |r| ^ (1 / 4 : ℝ)) *
              ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)) := fun h' ↦ by
        have hH := integral_mul_mul_le_holder424 hA_nn (fun p ↦ abs_nonneg _)
          (fun p ↦ pow_nonneg (abs_nonneg _) k) hA_m.aestronglyMeasurable hB_m.aestronglyMeasurable
          (hD_m h').aestronglyMeasurable hA4_int hB2_int (hD4_int h')
        exact hH.trans (mul_le_mul
          (mul_le_mul hsqA4 hsqB2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (hD4_bd h') (Real.sqrt_nonneg _) (by positivity))
      have hint_AB : ∀ h' : UnitAddTorus (Fin 1), Integrable (fun p ↦
          A p * B p * |pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k)
          kpzBM2Measure := fun h' ↦ by
        have hA2_lp : MemLp (fun p ↦ A p ^ 2) 2 kpzBM2Measure := by
          rw [memLp_two_iff_integrable_sq (hA_m.pow_const 2).aestronglyMeasurable]
          simpa only [← pow_mul] using hA4_int
        have hD2_lp : MemLp (fun p ↦
            (|pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) ^ 2) 2
            kpzBM2Measure := by
          rw [memLp_two_iff_integrable_sq ((hD_m h').pow_const 2).aestronglyMeasurable]
          have hpow : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
              ((|pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) ^ 2) ^ 2) =
              fun p ↦ (|pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) ^ 4 :=
            funext fun p ↦ by ring
          rw [hpow]; exact hD4_int h'
        have hAD_lp : MemLp (fun p ↦ A p *
            |pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) 2
            kpzBM2Measure := by
          refine (memLp_two_iff_integrable_sq (hA_m.mul (hD_m h')).aestronglyMeasurable).mpr ?_
          have hmul : Integrable (fun p ↦ A p ^ 2 *
              (|pairCov ρ ε t h' (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ k) ^ 2)
              kpzBM2Measure := hA2_lp.integrable_mul hD2_lp
          simpa only [Pi.mul_apply, mul_pow] using hmul
        have hB_lp : MemLp B 2 kpzBM2Measure :=
          (memLp_two_iff_integrable_sq hB_m.aestronglyMeasurable).mpr hB2_int
        have hi := hAD_lp.integrable_mul hB_lp
        exact hi.congr (.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)
      have hpt_abs : ∀ p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
          |w₀ (torusBM (x + h) t p.1) * w₀ (torusBM (x + h) t p.2) * A p *
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
              pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1))| ≤
          (M ^ 2 * ((k + 1 : ℕ) : ℝ)) * (A p * B p * D₀ p + A p * B p * D₁ p) := fun p ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hA_nn p)]
        have hw_bd : |w₀ (torusBM (x + h) t p.1)| * |w₀ (torusBM (x + h) t p.2)| ≤ M ^ 2 := by
          rw [sq]; exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM_nn
        have hp_bd := abs_pow_sub_pow_le
          (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2))
          (pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2)) k
        calc |w₀ (torusBM (x + h) t p.1)| * |w₀ (torusBM (x + h) t p.2)| * A p *
              |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
                pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)|
            ≤ M ^ 2 * A p * (((k + 1 : ℕ) : ℝ) * B p * (D₀ p + D₁ p)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hw_bd (hA_nn p)) hp_bd (abs_nonneg _)
                (mul_nonneg (sq_nonneg M) (hA_nn p))
          _ = (M ^ 2 * ((k + 1 : ℕ) : ℝ)) * (A p * B p * D₀ p + A p * B p * D₁ p) := by ring
      have hpt_bd : ∀ p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
          w₀ (torusBM (x + h) t p.1) * w₀ (torusBM (x + h) t p.2) * A p *
          (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
            pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)) ≤
          (M ^ 2 * ((k + 1 : ℕ) : ℝ)) * (A p * B p * D₀ p + A p * B p * D₁ p) := fun p ↦
        (le_abs_self _).trans (hpt_abs p)
      have hsum_AB : Integrable (fun p ↦ A p * B p * D₀ p + A p * B p * D₁ p) kpzBM2Measure :=
        (hint_AB 0).add (hint_AB h)
      have hlhs_i : Integrable (fun p ↦
          w₀ (torusBM (x + h) t p.1) * w₀ (torusBM (x + h) t p.2) * A p *
          (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
            pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)))
          kpzBM2Measure := by
        refine (hsum_AB.const_mul (M ^ 2 * ((k + 1 : ℕ) : ℝ))).mono' ?_
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hpt_abs p)
        have hdiff_m : Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
            pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
              pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)) := by
          have heq : (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
              pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
                pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1)) =
              fun p ↦ rectPairCov ρ ε t t 0 (gluedWienerPath p.1)
                (gluedWienerPath p.2) ^ (k + 1) -
                rectPairCov ρ ε t t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) :=
            funext fun p ↦ by simp only [pairCov_apply]
          rw [heq]
          exact (((continuous_rectPairCov hρ.1 ε t t 0).pow (k + 1)).sub
            ((continuous_rectPairCov hρ.1 ε t t h).pow (k + 1))).measurable.comp
            ((measurable_gluedWienerPath.comp measurable_fst).prodMk
              (measurable_gluedWienerPath.comp measurable_snd))
        exact ((((hw₀.measurable.comp ((measurable_torusBM (x + h) t).comp measurable_fst)).mul
          (hw₀.measurable.comp
            ((measurable_torusBM (x + h) t).comp measurable_snd))).mul hA_m).mul
          hdiff_m).aestronglyMeasurable
      have hsq_le : ‖h1.toLp _ - hmid.toLp _‖ ^ 2 ≤
          (M * C₂ * |r| ^ (1 / 8 : ℝ) * R ^ (k + 1) /
            ((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [hsq]
        have hint_le : ∫ p, w₀ (torusBM (x + h) t p.1) * w₀ (torusBM (x + h) t p.2) * A p *
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1) -
              pairCov ρ ε t h (gluedWienerPath p.1) (gluedWienerPath p.2) ^ (k + 1))
            ∂kpzBM2Measure ≤
            (M ^ 2 * ((k + 1 : ℕ) : ℝ)) *
              (2 * (Real.sqrt C₄ * (Real.sqrt C_sp * |r| ^ (1 / 4 : ℝ)) *
                ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ)))) := by
          refine (integral_mono hlhs_i (hsum_AB.const_mul _) hpt_bd).trans ?_
          rw [integral_const_mul, integral_add (hint_AB 0) (hint_AB h)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := add_le_add (hH_le 0) (hH_le h)
          linarith
        have hfac_succ : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hsqk1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
          calc Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (k + 1)) :=
                Real.sqrt_le_sqrt h1
            _ ≤ (2 : ℝ) ^ (k + 1) := Real.sqrt_le_iff.mpr ⟨by positivity, by
                have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
                nlinarith⟩
        have hR_pow : (2 * R₀) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (R ^ (k + 1)) ^ 2 := by
          have hRb2 : 4 * (R₀ + 1) ≤ R ^ 2 := by
            calc 4 * (R₀ + 1) = (2 * Real.sqrt (R₀ + 1)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
              _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hRb_le 2
          calc (2 * R₀) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ)
              ≤ (2 * (R₀ + 1)) ^ k * (2 : ℝ) ^ (k + 1) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k) hsqk1
                  (Real.sqrt_nonneg _) (by positivity)
            _ = 2 * (4 * (R₀ + 1)) ^ k := by
                have h4k : (4 * (R₀ + 1)) ^ k = (2 : ℝ) ^ k * (2 * (R₀ + 1)) ^ k := by
                  rw [← mul_pow]; congr 1; ring
                rw [h4k, pow_succ]; ring
            _ ≤ (4 * (R₀ + 1)) * (4 * (R₀ + 1)) ^ k :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (4 * (R₀ + 1)) ^ (k + 1) := (pow_succ' _ k).symm
            _ ≤ (R ^ 2) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hRb2 (k + 1)
            _ = (R ^ (k + 1)) ^ 2 := by rw [← pow_mul, mul_comm 2 (k + 1), pow_mul]
        have hfac_eq : (2 / ((k + 1).factorial : ℝ)) *
              ((M ^ 2 * ((k + 1 : ℕ) : ℝ)) *
                (2 * (Real.sqrt C₄ * (Real.sqrt C_sp * |r| ^ (1 / 4 : ℝ)) *
                  ((2 * R₀) ^ k * Real.sqrt (k.factorial : ℝ))))) =
            M ^ 2 * C₂ ^ 2 * |r| ^ (1 / 4 : ℝ) *
              ((2 * R₀) ^ k * Real.sqrt ((k + 1 : ℕ) : ℝ)) /
              Real.sqrt ((k + 1).factorial : ℝ) := by
          have hC2_sq : C₂ ^ 2 = 4 * (Real.sqrt C₄ * Real.sqrt C_sp) := by
            dsimp only [C₂]
            rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
          have hsq_fac : Real.sqrt ((k + 1).factorial : ℝ) =
              Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt (k.factorial : ℝ) := by
            rw [hfac_succ, Real.sqrt_mul hk1_pos.le]
          rw [hC2_sq, hsq_fac, hfac_succ]
          have hsqk1_ne : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk1_pos).ne'
          have hsqkf_ne : Real.sqrt (k.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkf_pos).ne'
          field_simp [hk1_pos.ne', hkf_pos.ne', hsqk1_ne, hsqkf_ne]
          rw [Real.sq_sqrt hkf_pos.le]; ring
        refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans ?_
        rw [hfac_eq]
        have hr_sq : (|r| ^ (1 / 8 : ℝ)) ^ 2 = |r| ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (_ ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num
        have hfac_rpow : (((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
            Real.sqrt ((k + 1).factorial : ℝ) := by
          rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity),
            Real.sqrt_eq_rpow]
          norm_num
        have hrhs : (M * C₂ * |r| ^ (1 / 8 : ℝ) * R ^ (k + 1) /
            ((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
            M ^ 2 * C₂ ^ 2 * |r| ^ (1 / 4 : ℝ) * (R ^ (k + 1)) ^ 2 /
              Real.sqrt ((k + 1).factorial : ℝ) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, hr_sq, hfac_rpow]
        rw [hrhs]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_pow (by positivity)) (Real.sqrt_nonneg _)
      have hrhs_nn : 0 ≤ M * C₂ * |r| ^ (1 / 8 : ℝ) * R ^ (k + 1) /
          ((k + 1).factorial : ℝ) ^ (1 / 4 : ℝ) := by positivity
      nlinarith [norm_nonneg (h1.toLp _ - hmid.toLp _), hsq_le, hrhs_nn]
  refine htri.trans ((add_le_add hpartA hpartB).trans_eq ?_)
  ring

end UniformChaosBounds

end ProbabilityTheory.KpzColeHopf

