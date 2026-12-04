module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyLower

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dual Wavelet Derivative-Pairing Kernel and Exact Coefficient Identities

This module provides the frequency-domain dual kernel and exact coefficient recovery identities
used in the 1D wavelet square-function upper bound:

1. **Weighted smooth bell and dual kernel `wavDualKer`**: at positive scale `j + 1`
   (`L = 2^{j+2} ≥ 4`, `s = 1 - 1 / L`), `wavDualKer e φ` carries the frequency multiplier
   `wavCoeff e n / (n * s ^ (n - 1))` and satisfies arbitrary-order spatial decay
   `exists_wavDualKer_decay` around `±wavCenter e`.
2. **Exact coefficient recovery**:
   - `wavCoeff_eq_integral_deriv_wavSum`: for `e.1.1 = j + 1`,
     `c e = ∫ φ, conj (wavDualKer e φ) • deriv (wavSum S c) (s * e^{2πiφ}) dφ`.
   - `norm_coeff_scale_zero_le`: for `e.1.1 = 0` and any `p > 0`,
     `‖c e‖ ≤ 80 * (3 * ∫ ‖wavSum S c‖^p) ^ (1 / p)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore PolydiscHardyWavelet PolydiscHardyMaximal PolydiscHardyLower

namespace PolydiscHardyDual

section WeightedBellDecay

/-- Smooth compactly supported cutoff equal to `1` on `[1/2, 3]` and `0` outside `(1/4, 4)`. -/
private noncomputable def bumpCut (u : ℝ) : ℝ :=
  smoothStep (8 * u - 3) * smoothStep (7 - 2 * u)

/-- Smooth positive denominator equal to `u` on `[1/4, ∞)` and bounded below by `1/8`. -/
private noncomputable def invDenom (u : ℝ) : ℝ :=
  u * smoothStep (16 * u - 3) + (1 - smoothStep (16 * u - 3))

/-- Smooth compactly supported reciprocal equal to `1/u` on `[1/2, 3]` and `0` outside
`(1/4, 4)`. -/
private noncomputable def invCut (u : ℝ) : ℝ :=
  bumpCut u / invDenom u

/-- Smooth modulation `invCut u * exp (α * u)` used to absorb `1 / (n * s^(n-1))`. -/
private noncomputable def wMod (α u : ℝ) : ℝ :=
  invCut u * Real.exp (α * u)

/-- Scale-`(j + 1)` weighted continuous frequency bell. -/
private noncomputable def wBell (j : ℕ) (x : ℝ) : ℝ :=
  let L : ℝ := (scaleLen (j + 1) : ℝ)
  let α : ℝ := -L * Real.log (1 - 1 / L)
  bellReal (j + 1) x * wMod α (x / L)

/-- Forward difference operator on `ℝ → ℝ`. -/
private def fwdDiff (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + 1) - f x

private lemma bumpCut_eq_one {u : ℝ} (hlo : 1 / 2 ≤ u) (hhi : u ≤ 3) : bumpCut u = 1 := by
  unfold bumpCut
  rw [smoothStep_eq_one_of_ge (by linarith), smoothStep_eq_one_of_ge (by linarith), mul_one]

private lemma bumpCut_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 4) : bumpCut u = 0 := by
  unfold bumpCut
  rw [smoothStep_eq_zero_of_le (by linarith), zero_mul]

private lemma bumpCut_eq_zero_of_ge {u : ℝ} (hu : 4 ≤ u) : bumpCut u = 0 := by
  unfold bumpCut
  rw [smoothStep_eq_zero_of_le (t := 7 - 2 * u) (by linarith), mul_zero]

private lemma invDenom_ge (u : ℝ) : (1 / 8 : ℝ) ≤ invDenom u := by
  unfold invDenom
  by_cases h : u ≤ 1 / 8
  · rw [smoothStep_eq_zero_of_le (by linarith)]; norm_num
  · push Not at h
    have h0 : 0 ≤ smoothStep (16 * u - 3) := smoothStep_nonneg _
    have h1 : smoothStep (16 * u - 3) ≤ 1 := smoothStep_le_one _
    nlinarith

private lemma invDenom_eq_self {u : ℝ} (hu : 1 / 4 ≤ u) : invDenom u = u := by
  unfold invDenom
  rw [smoothStep_eq_one_of_ge (by linarith)]; ring

private lemma invCut_eq_inv {u : ℝ} (hlo : 1 / 2 ≤ u) (hhi : u ≤ 3) : invCut u = 1 / u := by
  unfold invCut
  rw [bumpCut_eq_one hlo hhi, invDenom_eq_self (by linarith)]

private lemma invCut_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 4) : invCut u = 0 := by
  unfold invCut; rw [bumpCut_eq_zero_of_le hu, zero_div]

private lemma invCut_eq_zero_of_ge {u : ℝ} (hu : 4 ≤ u) : invCut u = 0 := by
  unfold invCut; rw [bumpCut_eq_zero_of_ge hu, zero_div]

private lemma contDiff_bumpCut : ContDiff ℝ (⊤ : ℕ∞) bumpCut := by
  unfold bumpCut
  exact ((contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    |>.mul ((contDiff_smoothStep (n := ⊤)).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id)))

private lemma contDiff_invDenom : ContDiff ℝ (⊤ : ℕ∞) invDenom := by
  unfold invDenom
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ smoothStep (16 * u - 3)) :=
    (contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (contDiff_id.mul hs).add (contDiff_const.sub hs)

private lemma contDiff_invCut : ContDiff ℝ (⊤ : ℕ∞) invCut :=
  contDiff_bumpCut.div contDiff_invDenom fun u ↦ by linarith [invDenom_ge u]

private lemma contDiff_wMod (α : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (wMod α) :=
  contDiff_invCut.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma exists_bound_iteratedDeriv_invCut (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedDeriv k invCut u‖ ≤ C := by
  have hcont : Continuous (iteratedDeriv k invCut) :=
    contDiff_invCut.continuous_iteratedDeriv k (by simp)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (1 / 4 : ℝ) 4) hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u ↦ ?_⟩
  by_cases h1 : u < 1 / 4
  · have hev : invCut =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with t ht
      exact invCut_eq_zero_of_le ht.le
    rw [(hev.iteratedDeriv k).eq_of_nhds]
    cases k with
    | zero => simp
    | succ m => rw [iteratedDeriv_const]; simp
  · by_cases h2 : 4 < u
    · have hev : invCut =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h2] with t ht
        exact invCut_eq_zero_of_ge ht.le
      rw [(hev.iteratedDeriv k).eq_of_nhds]
      cases k with
      | zero => simp
      | succ m => rw [iteratedDeriv_const]; simp
    · exact (hB u ⟨not_lt.mp h1, not_lt.mp h2⟩).trans (le_max_left _ _)

private lemma iteratedDeriv_comp_affine (M : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (a b x : ℝ) :
    iteratedDeriv M (fun t ↦ g (a * t + b)) x = a ^ M * iteratedDeriv M g (a * x + b) := by
  induction M generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t ↦ g (a * t + b)) =
        fun t ↦ a ^ m * iteratedDeriv m g (a * t + b) := funext fun t ↦ ih t
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv m g) (a * x + b) :=
      (hg.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
      simpa using (hasDerivAt_id x).const_mul a |>.add_const b
    have hcomp : HasDerivAt (fun t : ℝ ↦ a ^ m * iteratedDeriv m g (a * t + b))
        (a ^ m * (deriv (iteratedDeriv m g) (a * x + b) * a)) x :=
      (hdiff.hasDerivAt.comp x hlin).const_mul (a ^ m)
    rw [hcomp.deriv, pow_succ]
    ring

private lemma norm_iteratedDeriv_mul_le_on (M : ℕ) :
    ∀ {U : Set ℝ} (_hU : IsOpen U) (f g : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ (A B r : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ r →
        (∀ k ≤ M, ∀ x ∈ U, ‖iteratedDeriv k f x‖ ≤ A * r ^ k) →
        (∀ k ≤ M, ∀ x ∈ U, ‖iteratedDeriv k g x‖ ≤ B * r ^ k) →
        ∀ x ∈ U, ‖iteratedDeriv M (fun t ↦ f t * g t) x‖ ≤ (2 : ℝ) ^ M * (A * B) * r ^ M := by
  induction M with
  | zero =>
    intro U _ f g _ _ A B r hA hB _ hfB hgB x hx
    simpa [iteratedDeriv_zero] using
      mul_le_mul (hfB 0 le_rfl x hx) (hgB 0 le_rfl x hx) (norm_nonneg _) (by positivity)
  | succ m ih =>
    intro U hU f g hf hg A B r hA hB hr hfB hgB x hx
    have hderiv_mul : deriv (fun t ↦ f t * g t) =
        fun t ↦ deriv f t * g t + f t * deriv g t := by
      funext t
      exact deriv_mul (hf.differentiable (by simp)).differentiableAt
        (hg.differentiable (by simp)).differentiableAt
    rw [iteratedDeriv_succ', hderiv_mul]
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have h1 : ContDiffAt ℝ m (fun t ↦ deriv f t * g t) x :=
      (hf'.mul hg).contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ m (fun t ↦ f t * deriv g t) x :=
      (hf.mul hg').contDiffAt.of_le (by simp)
    change ‖iteratedDeriv m ((fun t ↦ deriv f t * g t) + (fun t ↦ f t * deriv g t)) x‖ ≤ _
    rw [iteratedDeriv_add h1 h2]
    have hbound1 : ‖iteratedDeriv m (fun t ↦ deriv f t * g t) x‖ ≤
        (2 : ℝ) ^ m * (A * r * B) * r ^ m := by
      refine ih hU (deriv f) g hf' hg (A * r) B r (mul_nonneg hA hr) hB hr ?_ ?_ x hx
      · intro k hk t ht
        rw [← iteratedDeriv_succ']
        calc
          ‖iteratedDeriv (k + 1) f t‖ ≤ A * r ^ (k + 1) := hfB (k + 1) (by omega) t ht
          _ = A * r * r ^ k := by rw [pow_succ]; ring
      · intro k hk t ht; exact hgB k (by omega) t ht
    have hbound2 : ‖iteratedDeriv m (fun t ↦ f t * deriv g t) x‖ ≤
        (2 : ℝ) ^ m * (A * (B * r)) * r ^ m := by
      refine ih hU f (deriv g) hf hg' A (B * r) r hA (mul_nonneg hB hr) hr ?_ ?_ x hx
      · intro k hk t ht; exact hfB k (by omega) t ht
      · intro k hk t ht
        rw [← iteratedDeriv_succ']
        calc
          ‖iteratedDeriv (k + 1) g t‖ ≤ B * r ^ (k + 1) := hgB (k + 1) (by omega) t ht
          _ = B * r * r ^ k := by rw [pow_succ]; ring
    calc
      ‖iteratedDeriv m (fun t ↦ deriv f t * g t) x +
          iteratedDeriv m (fun t ↦ f t * deriv g t) x‖
          ≤ ‖iteratedDeriv m (fun t ↦ deriv f t * g t) x‖ +
              ‖iteratedDeriv m (fun t ↦ f t * deriv g t) x‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ m * (A * r * B) * r ^ m + (2 : ℝ) ^ m * (A * (B * r)) * r ^ m :=
            add_le_add hbound1 hbound2
      _ = (2 : ℝ) ^ (m + 1) * (A * B) * r ^ (m + 1) := by rw [pow_succ, pow_succ]; ring

private lemma iteratedDeriv_exp_mul (k : ℕ) (α u : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (α * t)) u = α ^ k * Real.exp (α * u) := by
  induction k generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun t : ℝ ↦ Real.exp (α * t)) =
        fun t ↦ α ^ m * Real.exp (α * t) from funext ih]
    have hhd : HasDerivAt (fun t : ℝ ↦ α ^ m * Real.exp (α * t))
        (α ^ m * (Real.exp (α * u) * α)) u := by
      simpa [mul_one] using (((hasDerivAt_id u).const_mul α).exp).const_mul (α ^ m)
    rw [hhd.deriv, pow_succ]
    ring

private lemma exists_bound_iteratedDeriv_wMod (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ), 1 ≤ α → α ≤ 2 → ∀ u : ℝ,
      ‖iteratedDeriv M (wMod α) u‖ ≤ C := by
  choose Cinv hCinv_nn hCinv_le using exists_bound_iteratedDeriv_invCut
  set B : ℝ := ∑ k ∈ Finset.range (M + 1), Cinv k
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hCinv_nn k
  have hB_ge : ∀ k ≤ M, Cinv k ≤ B := fun k hk ↦
    Finset.single_le_sum (fun i _ ↦ hCinv_nn i) (Finset.mem_range.mpr (by omega))
  refine ⟨(2 : ℝ) ^ M * (B * Real.exp 10) * (2 : ℝ) ^ M, by positivity, fun α hα1 hα2 u ↦ ?_⟩
  by_cases h1 : u < 1 / 4
  · have hev : wMod α =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h1] with t ht
      simp [wMod, invCut_eq_zero_of_le ht.le]
    rw [(hev.iteratedDeriv M).eq_of_nhds]
    cases M with
    | zero => simp only [iteratedDeriv_zero, norm_zero]; positivity
    | succ m =>
      simp only [iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte, norm_zero]
      positivity
  · by_cases h2 : 4 < u
    · have hev : wMod α =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h2] with t ht
        simp [wMod, invCut_eq_zero_of_ge ht.le]
      rw [(hev.iteratedDeriv M).eq_of_nhds]
      cases M with
      | zero => simp only [iteratedDeriv_zero, norm_zero]; positivity
      | succ m =>
        simp only [iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte, norm_zero]
        positivity
    · have hu_mem : u ∈ Set.Ioo (1 / 8 : ℝ) 5 := ⟨by linarith, by linarith⟩
      refine norm_iteratedDeriv_mul_le_on M isOpen_Ioo invCut (fun t ↦ Real.exp (α * t))
        contDiff_invCut (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        B (Real.exp 10) 2 hB_nn (Real.exp_pos 10).le zero_le_two ?_ ?_ u hu_mem
      · intro k hk t _
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        calc
          ‖iteratedDeriv k invCut t‖ ≤ Cinv k := hCinv_le k t
          _ ≤ B := hB_ge k hk
          _ = B * 1 := (mul_one B).symm
          _ ≤ B * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hpow hB_nn
      · intro k _ t ht
        rw [iteratedDeriv_exp_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (α * t) ≤ Real.exp 10 :=
          Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
        have ha : α ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) hα2 k
        calc
          α ^ k * Real.exp (α * t) ≤ (2 : ℝ) ^ k * Real.exp 10 :=
            mul_le_mul ha hexp (Real.exp_pos _).le (by positivity)
          _ = Real.exp 10 * (2 : ℝ) ^ k := mul_comm _ _

private lemma alpha_mem_Icc (j : ℕ) :
    1 ≤ -(scaleLen (j + 1) : ℝ) * Real.log (1 - 1 / (scaleLen (j + 1) : ℝ)) ∧
    -(scaleLen (j + 1) : ℝ) * Real.log (1 - 1 / (scaleLen (j + 1) : ℝ)) ≤ 2 := by
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  have hL4 : (4 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast scaleLen_ge_four (j + 1)
  have hL_pos : 0 < L := by linarith
  have hs_ge : (3 / 4 : ℝ) ≤ 1 - 1 / L := by
    have : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
    linarith
  have hs_pos : 0 < 1 - 1 / L := by linarith
  constructor
  · have hlog := Real.log_le_sub_one_of_pos hs_pos
    have h1 : 1 / L ≤ -Real.log (1 - 1 / L) := by linarith
    have h2 : L * (1 / L) ≤ L * (-Real.log (1 - 1 / L)) :=
      mul_le_mul_of_nonneg_left h1 hL_pos.le
    rw [mul_one_div_cancel hL_pos.ne'] at h2
    linarith
  · have hinv_pos : 0 < (1 - 1 / L)⁻¹ := inv_pos.mpr hs_pos
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog
    have hdiff : (1 - 1 / L)⁻¹ - 1 ≤ 2 / L := by
      have hsub : (1 - 1 / L)⁻¹ - 1 = (1 / L) / (1 - 1 / L) := by
        rw [inv_eq_one_div, div_sub_one hs_pos.ne']
        ring
      rw [hsub, div_le_iff₀ hs_pos]
      have hhalf : 1 / L = (2 / L) * (1 / 2) := by ring
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : L * (-Real.log (1 - 1 / L)) ≤ L * (2 / L) :=
      mul_le_mul_of_nonneg_left (hlog.trans hdiff) hL_pos.le
    have hL2 : L * (2 / L) = 2 := by field_simp [hL_pos.ne']
    linarith

private lemma bellReal_succ_eq (j : ℕ) (t : ℝ) :
    bellReal (j + 1) t =
      smoothStep ((t - ((scaleStart (j + 1) : ℝ) - 1 / 2)) / (scaleOverlap (j + 1) : ℝ)) *
      smoothStep (((scaleStart (j + 2) : ℝ) - 1 / 2 - t) / (scaleOverlap (j + 2) : ℝ)) := rfl

private lemma bell_eq_bellReal (j n : ℕ) : bell j n = bellReal j (n : ℝ) := rfl

private lemma wavCoeff_eq (e : WavIdx) (n : ℕ) :
    wavCoeff e n = bell e.1.1 n * dctCos e.1.1 e.1.2 n := rfl

private lemma wavSum_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset WavIdx) (c : WavIdx → H) (z : ℂ) :
    wavSum S c z = ∑ e ∈ S, wavPoly e z • c e := rfl

private lemma contDiff_bellReal_succ (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bellReal (j + 1)) := by
  have : bellReal (j + 1) = fun t ↦
      smoothStep ((t - ((scaleStart (j + 1) : ℝ) - 1 / 2)) / (scaleOverlap (j + 1) : ℝ)) *
      smoothStep (((scaleStart (j + 2) : ℝ) - 1 / 2 - t) / (scaleOverlap (j + 2) : ℝ)) :=
    funext (bellReal_succ_eq j)
  rw [this]
  refine ((contDiff_smoothStep (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul
    ((contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma contDiff_wBell (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (wBell j) :=
  (contDiff_bellReal_succ j).mul ((contDiff_wMod _).comp (contDiff_id.div_const _))

private lemma exists_bound_iteratedDeriv_wBell (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x : ℝ),
      ‖iteratedDeriv M (wBell j) x‖ ≤ C / (scaleLen (j + 1) : ℝ) ^ M := by
  choose Cstep hCstep_nn hCstep_le using exists_bound_iteratedDeriv_smoothStep
  choose Cmod hCmod_nn hCmod_le using exists_bound_iteratedDeriv_wMod
  set Bstep : ℝ := ∑ k ∈ Finset.range (M + 1), Cstep k
  set Bmod : ℝ := ∑ k ∈ Finset.range (M + 1), Cmod k
  have hBstep_nn : 0 ≤ Bstep := Finset.sum_nonneg fun k _ ↦ hCstep_nn k
  have hBmod_nn : 0 ≤ Bmod := Finset.sum_nonneg fun k _ ↦ hCmod_nn k
  have hBstep_ge : ∀ k ≤ M, Cstep k ≤ Bstep := fun k hk ↦
    Finset.single_le_sum (fun i _ ↦ hCstep_nn i) (Finset.mem_range.mpr (by omega))
  have hBmod_ge : ∀ k ≤ M, Cmod k ≤ Bmod := fun k hk ↦
    Finset.single_le_sum (fun i _ ↦ hCmod_nn i) (Finset.mem_range.mpr (by omega))
  set Bbell : ℝ := (2 : ℝ) ^ M * (Bstep * Bstep)
  refine ⟨(2 : ℝ) ^ M * (Bbell * Bmod) * (4 : ℝ) ^ M, by positivity, fun j x ↦ ?_⟩
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (scaleLen_pos (j + 1))
  set α : ℝ := -L * Real.log (1 - 1 / L)
  obtain ⟨hα1, hα2⟩ := alpha_mem_Icc j
  have h4L : L = 4 * (scaleOverlap (j + 1) : ℝ) := by
    dsimp [L]; exact_mod_cast scaleLen_succ_eq_four_mul_overlap j
  have hbell_bound : ∀ k ≤ M, ∀ t : ℝ,
      ‖iteratedDeriv k (bellReal (j + 1)) t‖ ≤ Bbell * (4 / L) ^ k := by
    intro k hk t
    set a1 : ℝ := (scaleOverlap (j + 1) : ℝ)⁻¹
    set b1 : ℝ := -((scaleStart (j + 1) : ℝ) - 1 / 2) / (scaleOverlap (j + 1) : ℝ)
    set a2 : ℝ := -(scaleOverlap (j + 2) : ℝ)⁻¹
    set b2 : ℝ := ((scaleStart (j + 2) : ℝ) - 1 / 2) / (scaleOverlap (j + 2) : ℝ)
    have hbell_eq : bellReal (j + 1) =
        fun u ↦ smoothStep (a1 * u + b1) * smoothStep (a2 * u + b2) := by
      funext u; rw [bellReal_succ_eq]; dsimp only [a1, b1, a2, b2]
      congr 1 <;> [congr 1; congr 1] <;> ring
    rw [hbell_eq]
    have hε : (0 : ℝ) < (scaleOverlap (j + 1) : ℝ) := Nat.cast_pos.mpr (scaleOverlap_pos _)
    have ha1_abs : |a1| = 4 / L := by
      dsimp [a1]; rw [abs_of_nonneg (inv_nonneg.mpr hε.le), h4L]; field_simp [hε.ne']
    have ha2_abs : |a2| ≤ 4 / L := by
      have h2 : (scaleOverlap (j + 2) : ℝ) = 2 * (scaleOverlap (j + 1) : ℝ) := by
        exact_mod_cast scaleOverlap_succ_succ j
      dsimp [a2]
      rw [abs_neg, abs_of_nonneg (by positivity), h2, h4L, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ smoothStep (a1 * u + b1)) :=
      (contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ smoothStep (a2 * u + b2)) :=
      (contDiff_smoothStep (n := ⊤)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hm := norm_iteratedDeriv_mul_le_on k isOpen_univ _ _ hcd1 hcd2 Bstep Bstep (4 / L)
      hBstep_nn hBstep_nn (by positivity)
      (fun i hi u _ ↦ by
        rw [iteratedDeriv_comp_affine i (contDiff_smoothStep (n := ⊤)) a1 b1 u, norm_mul, norm_pow,
          Real.norm_eq_abs, ha1_abs]
        calc
          (4 / L) ^ i * ‖iteratedDeriv i smoothStep (a1 * u + b1)‖
              ≤ (4 / L) ^ i * Cstep i := mul_le_mul_of_nonneg_left (hCstep_le i _) (by positivity)
          _ ≤ (4 / L) ^ i * Bstep :=
                mul_le_mul_of_nonneg_left (hBstep_ge i (hi.trans hk)) (by positivity)
          _ = Bstep * (4 / L) ^ i := mul_comm _ _)
      (fun i hi u _ ↦ by
        rw [iteratedDeriv_comp_affine i (contDiff_smoothStep (n := ⊤)) a2 b2 u, norm_mul, norm_pow,
          Real.norm_eq_abs]
        calc
          |a2| ^ i * ‖iteratedDeriv i smoothStep (a2 * u + b2)‖
              ≤ (4 / L) ^ i * Cstep i :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha2_abs i) (hCstep_le i _)
                  (norm_nonneg _) (by positivity)
          _ ≤ (4 / L) ^ i * Bstep :=
                mul_le_mul_of_nonneg_left (hBstep_ge i (hi.trans hk)) (by positivity)
          _ = Bstep * (4 / L) ^ i := mul_comm _ _)
      t trivial
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hk
    calc
      ‖iteratedDeriv k (fun u ↦ smoothStep (a1 * u + b1) * smoothStep (a2 * u + b2)) t‖
          ≤ (2 : ℝ) ^ k * (Bstep * Bstep) * (4 / L) ^ k := hm
      _ ≤ Bbell * (4 / L) ^ k := by
            dsimp [Bbell]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2k (mul_nonneg hBstep_nn hBstep_nn)) (by positivity)
  have hmod_bound : ∀ k ≤ M, ∀ t : ℝ,
      ‖iteratedDeriv k (fun u ↦ wMod α (u / L)) t‖ ≤ Bmod * (4 / L) ^ k := by
    intro k hk t
    have heq : (fun u : ℝ ↦ wMod α (u / L)) = fun u ↦ wMod α (L⁻¹ * u + 0) := by
      funext u; ring_nf
    rw [heq, iteratedDeriv_comp_affine k (contDiff_wMod α) L⁻¹ 0 t, norm_mul, norm_pow,
      Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    have hinv : L⁻¹ ≤ 4 / L := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
    calc
      (L⁻¹) ^ k * ‖iteratedDeriv k (wMod α) (L⁻¹ * t + 0)‖
          ≤ (4 / L) ^ k * Cmod k :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hinv k) (hCmod_le k α hα1 hα2 _)
              (norm_nonneg _) (by positivity)
      _ ≤ (4 / L) ^ k * Bmod := mul_le_mul_of_nonneg_left (hBmod_ge k hk) (by positivity)
      _ = Bmod * (4 / L) ^ k := mul_comm _ _
  have hmain := norm_iteratedDeriv_mul_le_on M isOpen_univ (bellReal (j + 1))
    (fun u ↦ wMod α (u / L)) (contDiff_bellReal_succ j)
    ((contDiff_wMod α).comp (contDiff_id.div_const L))
    Bbell Bmod (4 / L) (by positivity) hBmod_nn (by positivity)
    (fun k hk t _ ↦ hbell_bound k hk t) (fun k hk t _ ↦ hmod_bound k hk t) x trivial
  calc
    ‖iteratedDeriv M (wBell j) x‖
        ≤ (2 : ℝ) ^ M * (Bbell * Bmod) * (4 / L) ^ M := hmain
    _ = (2 : ℝ) ^ M * (Bbell * Bmod) * (4 : ℝ) ^ M / L ^ M := by rw [div_pow]; ring

private lemma contDiff_fwdDiff {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fwdDiff f) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

private lemma iteratedDeriv_fwdDiff (M : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) :
    iteratedDeriv M (fwdDiff f) x = iteratedDeriv M f (x + 1) - iteratedDeriv M f x := by
  have h1 : iteratedDeriv M (fun t ↦ f (1 * t + 1)) x = iteratedDeriv M f (x + 1) := by
    rw [iteratedDeriv_comp_affine M hf 1 1 x, one_pow, one_mul, one_mul]
  have hshift : ContDiffAt ℝ M (fun t ↦ f (t + 1)) x :=
    ((hf.comp (contDiff_id.add contDiff_const)).contDiffAt).of_le (by simp)
  have hself : ContDiffAt ℝ M f x := hf.contDiffAt.of_le (by simp)
  change iteratedDeriv M ((fun t ↦ f (t + 1)) - f) x = _
  rw [iteratedDeriv_sub hshift hself]
  simpa only [one_mul] using congrArg (· - iteratedDeriv M f x) h1

private lemma exists_fwdDiff_iter_eq_iteratedDeriv (M : ℕ) :
    ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ x : ℝ,
      ∃ ξ ∈ Set.Icc x (x + (M : ℝ)), (fwdDiff^[M] f) x = iteratedDeriv M f ξ := by
  induction M with
  | zero =>
    intro f _ x
    exact ⟨x, ⟨le_rfl, by simp⟩, by simp [iteratedDeriv_zero]⟩
  | succ m ih =>
    intro f hf x
    rw [Function.iterate_succ_apply]
    obtain ⟨η, hη, hval⟩ := ih (fwdDiff f) (contDiff_fwdDiff hf) x
    rw [iteratedDeriv_fwdDiff m hf η] at hval
    have hcont : ContinuousOn (iteratedDeriv m f) (Set.Icc η (η + 1)) :=
      (hf.continuous_iteratedDeriv m (by simp)).continuousOn
    have hdiff : ∀ t ∈ Set.Ioo η (η + 1), DifferentiableAt ℝ (iteratedDeriv m f) t := fun t _ ↦
      (hf.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv m f) (by linarith : η < η + 1)
      hcont (fun t ht ↦ (hdiff t ht).differentiableWithinAt)
    refine ⟨ξ, ⟨hη.1.trans hξ.1.le, hξ.2.le.trans (by push_cast; linarith [hη.2])⟩, ?_⟩
    rw [hval, iteratedDeriv_succ, hslope]
    ring

private lemma norm_mul_sum_zpow_le_sum_fwdDiff (M : ℕ) :
    ∀ (A B : ℤ) (g : ℝ → ℝ) (w : ℂ),
      ‖w‖ = 1 →
      (∀ n : ℤ, n < A → g (n : ℝ) = 0) →
      (∀ n : ℤ, B ≤ n → g (n : ℝ) = 0) →
      ‖w - 1‖ ^ M * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖ ≤
        ∑ n ∈ Finset.Ico (A - M) B, ‖(fwdDiff^[M] g) (n : ℝ)‖ := by
  induction M with
  | zero =>
    intro A B g w hw _ _
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, Function.iterate_zero, id_eq]
    calc
      ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖
          ≤ ∑ n ∈ Finset.Ico A B, ‖(g (n : ℝ) : ℂ) * w ^ n‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico A B, ‖g (n : ℝ)‖ := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, norm_zpow, hw, one_zpow, mul_one]
  | succ m ih =>
    intro A B g w hw hlo hhi
    by_cases hAB : B ≤ A
    · rw [Finset.Ico_eq_empty_of_le hAB, Finset.sum_empty, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
      have hstep : (w - 1) * ∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n =
          -∑ n ∈ Finset.Ico (A - 1) B, ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ (n + 1) := by
        rw [sub_mul, one_mul, Finset.mul_sum]
        have h1 : ∑ n ∈ Finset.Ico A B, w * ((g (n : ℝ) : ℂ) * w ^ n) =
            ∑ n ∈ Finset.Ico (A - 1) B, (g (n : ℝ) : ℂ) * w ^ (n + 1) := by
          have hsub : Finset.Ico A B ⊆ Finset.Ico (A - 1) B := by
            intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun n _ ↦ by rw [zpow_add_one₀ hw0]; ring
          · intro n hn hnot
            simp only [Finset.mem_Ico] at hn hnot
            rw [hlo n (by omega), Complex.ofReal_zero, zero_mul]
        have h2 : ∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n =
            ∑ n ∈ Finset.Ico (A - 1) B, (g ((n + 1 : ℤ) : ℝ) : ℂ) * w ^ (n + 1) := by
          have hbij : ∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n =
              ∑ n ∈ Finset.Ico (A - 1) (B - 1), (g ((n + 1 : ℤ) : ℝ) : ℂ) * w ^ (n + 1) := by
            refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
            · intro _ _ _ _ h; omega
            · intro k hk; simp only [Finset.mem_Ico] at hk
              exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n _; rw [sub_add_cancel]
          rw [hbij]
          have hsub : Finset.Ico (A - 1) (B - 1) ⊆ Finset.Ico (A - 1) B := by
            intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          rw [← Finset.sum_subset hsub]
          intro n hn hnot
          simp only [Finset.mem_Ico] at hn hnot
          rw [hhi (n + 1) (by omega), Complex.ofReal_zero, zero_mul]
        rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [fwdDiff, Int.cast_add, Int.cast_one, Complex.ofReal_sub]; ring
      have hfactor : ∑ n ∈ Finset.Ico (A - 1) B,
          ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ (n + 1) =
          w * ∑ n ∈ Finset.Ico (A - 1) B, ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by rw [zpow_add_one₀ hw0]; ring
      have hnorm_eq : ‖w - 1‖ * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖ =
          ‖∑ n ∈ Finset.Ico (A - 1) B, ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ n‖ := by
        rw [← norm_mul, hstep, norm_neg, hfactor, norm_mul, hw, one_mul]
      have hlo' : ∀ n : ℤ, n < A - 1 → fwdDiff g (n : ℝ) = 0 := fun n hn ↦ by
        unfold fwdDiff
        have h1 : g ((n + 1 : ℤ) : ℝ) = 0 := hlo (n + 1) (by omega)
        simp only [Int.cast_add, Int.cast_one] at h1
        rw [h1, hlo n (by omega), sub_self]
      have hhi' : ∀ n : ℤ, B ≤ n → fwdDiff g (n : ℝ) = 0 := fun n hn ↦ by
        unfold fwdDiff
        have h1 : g ((n + 1 : ℤ) : ℝ) = 0 := hhi (n + 1) (by omega)
        simp only [Int.cast_add, Int.cast_one] at h1
        rw [h1, hhi n (by omega), sub_self]
      have hih := ih (A - 1) B (fwdDiff g) w hw hlo' hhi'
      rw [show A - 1 - (m : ℤ) = A - ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        ← Function.iterate_succ_apply] at hih
      calc
        ‖w - 1‖ ^ (m + 1) * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖
            = ‖w - 1‖ ^ m * (‖w - 1‖ * ‖∑ n ∈ Finset.Ico A B, (g (n : ℝ) : ℂ) * w ^ n‖) := by
              rw [pow_succ]; ring
        _ = ‖w - 1‖ ^ m * ‖∑ n ∈ Finset.Ico (A - 1) B,
              ((fwdDiff g (n : ℝ) : ℝ) : ℂ) * w ^ n‖ := by rw [hnorm_eq]
        _ ≤ ∑ n ∈ Finset.Ico (A - ((m + 1 : ℕ) : ℤ)) B,
              ‖(fwdDiff^[m + 1] g) (n : ℝ)‖ := hih

private lemma exists_wBell_sum_decay (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (ψ : AddCircle (1 : ℝ)),
      ‖∑ n ∈ wavSupp (j + 1), (wBell j (n : ℝ) : ℂ) * circleChar ψ ^ n‖ ≤
        C * (scaleLen (j + 1) : ℝ) / (1 + (scaleLen (j + 1) : ℝ) * ‖ψ‖) ^ M := by
  obtain ⟨Cd, hCd_nn, hCd⟩ := exists_bound_iteratedDeriv_wBell M
  obtain ⟨C0w, hC0w_nn, hC0w⟩ := exists_bound_iteratedDeriv_wBell 0
  set C0 : ℝ := (2 : ℝ) ^ M * (2 * C0w + ((2 : ℝ) + M) * Cd)
  refine ⟨C0, by positivity, fun j ψ ↦ ?_⟩
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  have hL_pos : 0 < L := Nat.cast_pos.mpr (scaleLen_pos (j + 1))
  have hL_ge1 : (1 : ℝ) ≤ L := by
    dsimp [L]; have := scaleLen_ge_four (j + 1); exact_mod_cast (by omega : 1 ≤ scaleLen (j + 1))
  rw [le_div_iff₀ (by positivity)]
  set S : ℂ := ∑ n ∈ wavSupp (j + 1), (wBell j (n : ℝ) : ℂ) * circleChar ψ ^ n
  have hS0 : ‖S‖ ≤ 2 * C0w * L := by
    calc
      ‖S‖ ≤ ∑ n ∈ wavSupp (j + 1), ‖(wBell j (n : ℝ) : ℂ) * circleChar ψ ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ wavSupp (j + 1), C0w := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real, norm_pow, norm_circleChar, one_pow, mul_one]
            simpa [iteratedDeriv_zero] using hC0w j (n : ℝ)
      _ = ((wavSupp (j + 1)).card : ℝ) * C0w := by simp
      _ ≤ (2 * L) * C0w := mul_le_mul_of_nonneg_right
            (by dsimp [L]; exact_mod_cast card_wavSupp_le (j + 1)) hC0w_nn
      _ = 2 * C0w * L := by ring
  have hSM : (L * ‖ψ‖) ^ M * ‖S‖ ≤ ((2 : ℝ) + M) * Cd * L := by
    set A : ℤ := ((scaleStart (j + 1) - scaleOverlap (j + 1) : ℕ) : ℤ)
    set B : ℤ := ((scaleStart (j + 1 + 1) + scaleOverlap (j + 1 + 1) : ℕ) : ℤ)
    have hS_int : S = ∑ n ∈ Finset.Ico A B,
        (wBell j (n : ℝ) : ℂ) * circleChar ψ ^ n := by
      dsimp only [S]; rw [wavSupp_def, ite_eq_right (Nat.succ_ne_zero j)]
      refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro _ _ _ _ h; exact Int.ofNat.inj h
      · intro k hk; simp only [Finset.mem_Ico] at hk
        exact ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; simp only [Int.cast_natCast, zpow_natCast]
    have hlo : ∀ n : ℤ, n < A → wBell j (n : ℝ) = 0 := fun n hn ↦ by
      unfold wBell
      have hle := scaleOverlap_succ_le_scaleStart j
      have hcast : ((n + 1 : ℤ) : ℝ) ≤ ((scaleStart (j + 1) - scaleOverlap (j + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ A)
      rw [Int.cast_add, Int.cast_one, Nat.cast_sub hle] at hcast
      rw [bellReal_succ_eq_zero_of_le j (by linarith), zero_mul]
    have hhi : ∀ n : ℤ, B ≤ n → wBell j (n : ℝ) = 0 := fun n hn ↦ by
      unfold wBell
      have hcast : ((scaleStart (j + 2) + scaleOverlap (j + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn
      rw [Nat.cast_add] at hcast
      rw [bellReal_eq_zero_of_ge (j + 1) (by linarith), zero_mul]
    have hparts := norm_mul_sum_zpow_le_sum_fwdDiff M A B (wBell j)
      (circleChar ψ) (norm_circleChar ψ) hlo hhi
    rw [← hS_int] at hparts
    have hsum_bd : ∑ n ∈ Finset.Ico (A - M) B, ‖(fwdDiff^[M] (wBell j)) (n : ℝ)‖ ≤
        ((Finset.Ico (A - M) B).card : ℝ) * (Cd / L ^ M) := by
      calc
        ∑ n ∈ Finset.Ico (A - M) B, ‖(fwdDiff^[M] (wBell j)) (n : ℝ)‖
            ≤ ∑ _ ∈ Finset.Ico (A - M) B, (Cd / L ^ M) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              obtain ⟨ξ, _, hξ⟩ := exists_fwdDiff_iter_eq_iteratedDeriv M
                (wBell j) (contDiff_wBell j) (n : ℝ)
              rw [hξ]; exact hCd j ξ
        _ = ((Finset.Ico (A - M) B).card : ℝ) * (Cd / L ^ M) := by simp
    have hcard_bd : ((Finset.Ico (A - M) B).card : ℝ) ≤ ((2 : ℝ) + M) * L := by
      have hcard_nat : (Finset.Ico (A - M) B).card ≤ 2 * scaleLen (j + 1) + M := by
        have hws := card_wavSupp_le (j + 1)
        simp only [wavSupp_def, Nat.succ_ne_zero, ↓reduceIte, Nat.card_Ico] at hws
        rw [Int.card_Ico]; omega
      have hcast : ((Finset.Ico (A - M) B).card : ℝ) ≤ 2 * L + M := by
        dsimp [L]; exact_mod_cast hcard_nat
      nlinarith
    have h4 : (4 * ‖ψ‖) ^ M ≤ ‖circleChar ψ - 1‖ ^ M :=
      pow_le_pow_left₀ (by positivity) (four_mul_norm_le_norm_circleChar_sub_one ψ) M
    have hcomb : (4 * ‖ψ‖) ^ M * ‖S‖ ≤ ((2 : ℝ) + M) * L * (Cd / L ^ M) :=
      (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans
        (hparts.trans (hsum_bd.trans (mul_le_mul_of_nonneg_right hcard_bd (by positivity))))
    have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have hmulL : (4 : ℝ) ^ M * ((L * ‖ψ‖) ^ M * ‖S‖) ≤ ((2 : ℝ) + M) * Cd * L := by
      have heq1 : (4 : ℝ) ^ M * ((L * ‖ψ‖) ^ M * ‖S‖) = L ^ M * ((4 * ‖ψ‖) ^ M * ‖S‖) := by
        rw [mul_pow, mul_pow]; ring
      rw [heq1]
      calc
        L ^ M * ((4 * ‖ψ‖) ^ M * ‖S‖) ≤ L ^ M * (((2 : ℝ) + M) * L * (Cd / L ^ M)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = ((2 : ℝ) + M) * Cd * L := by field_simp [hL_pos.ne']
    calc
      (L * ‖ψ‖) ^ M * ‖S‖ = 1 * ((L * ‖ψ‖) ^ M * ‖S‖) := (one_mul _).symm
      _ ≤ (4 : ℝ) ^ M * ((L * ‖ψ‖) ^ M * ‖S‖) := mul_le_mul_of_nonneg_right h14 (by positivity)
      _ ≤ ((2 : ℝ) + M) * Cd * L := hmulL
  have hpow_le : (1 + L * ‖ψ‖) ^ M ≤ (2 : ℝ) ^ M * (1 + (L * ‖ψ‖) ^ M) := by
    have hmax : 1 + L * ‖ψ‖ ≤ 2 * max 1 (L * ‖ψ‖) := by
      linarith [le_max_left (1 : ℝ) (L * ‖ψ‖), le_max_right (1 : ℝ) (L * ‖ψ‖)]
    calc
      (1 + L * ‖ψ‖) ^ M ≤ (2 * max 1 (L * ‖ψ‖)) ^ M := pow_le_pow_left₀ (by positivity) hmax M
      _ = (2 : ℝ) ^ M * (max 1 (L * ‖ψ‖)) ^ M := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ M * (1 + (L * ‖ψ‖) ^ M) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 (L * ‖ψ‖) with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle, one_pow]
              linarith [show (0 : ℝ) ≤ (L * ‖ψ‖) ^ M by positivity]
  calc
    ‖S‖ * (1 + L * ‖ψ‖) ^ M
        ≤ ‖S‖ * ((2 : ℝ) ^ M * (1 + (L * ‖ψ‖) ^ M)) :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
    _ = (2 : ℝ) ^ M * (‖S‖ + (L * ‖ψ‖) ^ M * ‖S‖) := by ring
    _ ≤ (2 : ℝ) ^ M * (2 * C0w * L + ((2 : ℝ) + M) * Cd * L) :=
          mul_le_mul_of_nonneg_left (add_le_add hS0 hSM) (by positivity)
    _ = C0 * L := by dsimp [C0]; ring

/-- Dual derivative-pairing kernel at scale `e.1.1 = j + 1`:
`wavDualKer e φ = ∑ n ∈ wavSupp e.1.1, (wavCoeff e n / (n * s^(n-1))) * circleChar φ ^ (n - 1)`
where `s = 1 - 1 / scaleLen e.1.1`. -/
noncomputable def wavDualKer (e : WavIdx) (φ : AddCircle (1 : ℝ)) : ℂ :=
  let s : ℝ := 1 - 1 / (scaleLen e.1.1 : ℝ)
  ∑ n ∈ wavSupp e.1.1,
    ((wavCoeff e n / ((n : ℝ) * s ^ (n - 1)) : ℝ) : ℂ) * circleChar φ ^ (n - 1)

theorem continuous_wavDualKer (e : WavIdx) : Continuous (wavDualKer e) := by
  unfold wavDualKer
  exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_circleChar.pow (n - 1))

/-- Arbitrary-order rapid spatial decay of `wavDualKer e` for every positive scale
`e.1.1 = j + 1`. -/
theorem exists_wavDualKer_decay (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (k : ℕ) (hk : k < scaleLen (j + 1)) (φ : AddCircle (1 : ℝ)),
      let e : WavIdx := ⟨(j + 1, k), hk⟩
      ‖wavDualKer e φ‖ ≤
        C / Real.sqrt (scaleLen (j + 1) : ℝ) *
          (1 / (1 + (scaleLen (j + 1) : ℝ) * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M +
           1 / (1 + (scaleLen (j + 1) : ℝ) * ‖φ + (wavCenter e : AddCircle (1 : ℝ))‖) ^ M) := by
  obtain ⟨Cw, hCw_nn, hCw⟩ := exists_wBell_sum_decay M
  refine ⟨Cw, hCw_nn, fun j k hk φ ↦ ?_⟩
  set e : WavIdx := ⟨(j + 1, k), hk⟩
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  have hL4 : (4 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast scaleLen_ge_four (j + 1)
  have hL_pos : 0 < L := by linarith
  set s : ℝ := 1 - 1 / L
  have hs_pos : 0 < s := by
    have : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
    dsimp [s]; linarith
  have hs_le1 : s ≤ 1 := by dsimp [s]; linarith [show (0 : ℝ) < 1 / L by positivity]
  set α : ℝ := -L * Real.log s
  have hcoeff_eq : ∀ n ∈ wavSupp (j + 1),
      bell (j + 1) n / ((n : ℝ) * s ^ (n - 1)) = (s / L) * wBell j (n : ℝ) := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_wavSupp_succ_bounds hn
    have hL_nat : scaleLen (j + 1) = 4 * 2 ^ j := by
      rw [scaleLen_succ, pow_succ, pow_succ]; ring
    have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hL_eq : L = 4 * (2 ^ j : ℝ) := by dsimp [L]; exact_mod_cast hL_nat
    have hn_lo_r : 3 * (2 ^ j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
    have hn_hi_r : (n : ℝ) ≤ 10 * (2 ^ j : ℝ) := by
      have : n ≤ 10 * 2 ^ j := by
        have h21 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        omega
      exact_mod_cast this
    have hu_lo : 1 / 2 ≤ (n : ℝ) / L := by rw [le_div_iff₀ hL_pos, hL_eq]; linarith
    have hu_hi : (n : ℝ) / L ≤ 3 := by rw [div_le_iff₀ hL_pos, hL_eq]; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : 1 ≤ n := by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
    have hexp : Real.exp (α * ((n : ℝ) / L)) = (s ^ n)⁻¹ := by
      have harg : α * ((n : ℝ) / L) = -(n : ℝ) * Real.log s := by
        dsimp [α]; field_simp [hL_pos.ne']
      rw [harg, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs_pos]
    unfold wBell wMod
    dsimp only
    rw [bell_eq_bellReal, invCut_eq_inv hu_lo hu_hi, hexp]
    have hpow : s ^ n = s * s ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ, mul_comm]
    rw [hpow]
    field_simp [hL_pos.ne', hn_pos.ne', hs_pos.ne', pow_ne_zero (n - 1) hs_pos.ne']
  set x : ℝ := wavCenter e
  set φ0 : ℝ := 2 * Real.pi * x * (-(scaleStart (j + 1) : ℝ) + 1 / 2)
  set cPlus : ℂ := Complex.exp ((φ0 : ℂ) * Complex.I)
  set cMinus : ℂ := Complex.exp ((-(φ0 : ℝ) : ℂ) * Complex.I)
  have hmul_char : circleChar φ * wavDualKer e φ =
      (((s / L) * (Real.sqrt (2 / L) / 2) : ℝ) : ℂ) *
        (cPlus * (∑ n ∈ wavSupp (j + 1),
          (wBell j (n : ℝ) : ℂ) * circleChar (φ + (x : AddCircle (1 : ℝ))) ^ n) +
         cMinus * (∑ n ∈ wavSupp (j + 1),
          (wBell j (n : ℝ) : ℂ) * circleChar (φ - (x : AddCircle (1 : ℝ))) ^ n)) := by
    unfold wavDualKer
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn_lo, _⟩ := mem_wavSupp_succ_bounds hn
    have hn1 : 1 ≤ n := by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
    have hchar_pow : circleChar φ * circleChar φ ^ (n - 1) = circleChar φ ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ, mul_comm]
    have harg : Real.pi * ((k : ℝ) + 1 / 2) *
        ((n : ℝ) - (scaleStart (j + 1) : ℝ) + 1 / 2) / L =
        2 * Real.pi * x * (n : ℝ) + φ0 := by
      dsimp only [x, φ0, L]; rw [wavCenter_def]; dsimp only [e]
      field_simp [hL_pos.ne']; ring
    have hcos : (Real.cos (2 * Real.pi * x * (n : ℝ) + φ0) : ℂ) =
        (cPlus * circleChar (x : AddCircle (1 : ℝ)) ^ n +
         cMinus * circleChar (-(x : AddCircle (1 : ℝ))) ^ n) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : cPlus * circleChar (x : AddCircle (1 : ℝ)) ^ n =
          Complex.exp (((2 * Real.pi * x * (n : ℝ) + φ0 : ℝ) : ℂ) * Complex.I) := by
        dsimp [cPlus]; rw [circleChar_coe_real, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      have h2 : cMinus * circleChar (-(x : AddCircle (1 : ℝ))) ^ n =
          Complex.exp (-((2 * Real.pi * x * (n : ℝ) + φ0 : ℝ) : ℂ) * Complex.I) := by
        dsimp [cMinus]
        have hneg : (-(x : AddCircle (1 : ℝ))) = ((-x : ℝ) : AddCircle (1 : ℝ)) := rfl
        rw [hneg, circleChar_coe_real, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1, h2]
    have hcoef_r : wavCoeff e n / ((n : ℝ) * s ^ (n - 1)) =
        (s / L) * wBell j (n : ℝ) * dctCos (j + 1) k n := by
      rw [wavCoeff_eq]; dsimp only [e]
      rw [mul_div_right_comm, hcoeff_eq n hn]
    rw [show circleChar φ *
          (((wavCoeff e n / ((n : ℝ) * s ^ (n - 1)) : ℝ) : ℂ) * circleChar φ ^ (n - 1)) =
          ((wavCoeff e n / ((n : ℝ) * s ^ (n - 1)) : ℝ) : ℂ) *
            (circleChar φ * circleChar φ ^ (n - 1)) by ring,
      hchar_pow, hcoef_r, dctCos_def, show (((n : ℕ) : ℤ) : ℝ) = (n : ℝ) by norm_cast,
      harg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hcos,
      circleChar_add, sub_eq_add_neg φ, circleChar_add, mul_pow, mul_pow]
    push_cast; ring
  have hnorm_eq : ‖wavDualKer e φ‖ = ‖circleChar φ * wavDualKer e φ‖ := by
    rw [norm_mul, norm_circleChar, one_mul]
  dsimp only
  rw [hnorm_eq, hmul_char, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc1 : ‖cPlus‖ = 1 := Complex.norm_exp_ofReal_mul_I φ0
  have hc2 : ‖cMinus‖ = 1 := by simpa [cMinus] using Complex.norm_exp_ofReal_mul_I (-φ0)
  have htri :
      ‖cPlus * (∑ n ∈ wavSupp (j + 1),
          (wBell j (n : ℝ) : ℂ) * circleChar (φ + (x : AddCircle (1 : ℝ))) ^ n) +
       cMinus * (∑ n ∈ wavSupp (j + 1),
          (wBell j (n : ℝ) : ℂ) * circleChar (φ - (x : AddCircle (1 : ℝ))) ^ n)‖ ≤
      Cw * L / (1 + L * ‖φ + (x : AddCircle (1 : ℝ))‖) ^ M +
      Cw * L / (1 + L * ‖φ - (x : AddCircle (1 : ℝ))‖) ^ M := by
    calc
      _ ≤ ‖cPlus * _‖ + ‖cMinus * _‖ := norm_add_le _ _
      _ = ‖∑ n ∈ wavSupp (j + 1),
            (wBell j (n : ℝ) : ℂ) * circleChar (φ + (x : AddCircle (1 : ℝ))) ^ n‖ +
          ‖∑ n ∈ wavSupp (j + 1),
            (wBell j (n : ℝ) : ℂ) * circleChar (φ - (x : AddCircle (1 : ℝ))) ^ n‖ := by
            rw [norm_mul, norm_mul, hc1, hc2, one_mul, one_mul]
      _ ≤ _ := add_le_add (hCw j (φ + (x : AddCircle (1 : ℝ))))
            (hCw j (φ - (x : AddCircle (1 : ℝ))))
  have hcoef : (s / L) * (Real.sqrt (2 / L) / 2) * L ≤ 1 / Real.sqrt L := by
    have hsq : Real.sqrt (2 / L) / 2 = 1 / (Real.sqrt 2 * Real.sqrt L) := by
      rw [Real.sqrt_div zero_le_two]
      have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hLne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hLne, h2ne]
      linarith
    have hcancel : (s / L) * (Real.sqrt (2 / L) / 2) * L = s / (Real.sqrt 2 * Real.sqrt L) := by
      rw [hsq]; field_simp [hL_pos.ne']
    rw [hcancel]
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    calc
      s / (Real.sqrt 2 * Real.sqrt L) ≤ 1 / (Real.sqrt 2 * Real.sqrt L) :=
        div_le_div_of_nonneg_right hs_le1 (by positivity)
      _ ≤ 1 / (1 * Real.sqrt L) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg L))
      _ = 1 / Real.sqrt L := by rw [one_mul]
  calc
    (s / L) * (Real.sqrt (2 / L) / 2) * _
        ≤ (s / L) * (Real.sqrt (2 / L) / 2) *
            (Cw * L / (1 + L * ‖φ + (x : AddCircle (1 : ℝ))‖) ^ M +
             Cw * L / (1 + L * ‖φ - (x : AddCircle (1 : ℝ))‖) ^ M) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
    _ = Cw * ((s / L) * (Real.sqrt (2 / L) / 2) * L) *
          (1 / (1 + L * ‖φ - (x : AddCircle (1 : ℝ))‖) ^ M +
           1 / (1 + L * ‖φ + (x : AddCircle (1 : ℝ))‖) ^ M) := by ring
    _ ≤ Cw * (1 / Real.sqrt L) *
          (1 / (1 + L * ‖φ - (x : AddCircle (1 : ℝ))‖) ^ M +
           1 / (1 + L * ‖φ + (x : AddCircle (1 : ℝ))‖) ^ M) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoef hCw_nn) (by positivity)
    _ = Cw / Real.sqrt L *
          (1 / (1 + L * ‖φ - (x : AddCircle (1 : ℝ))‖) ^ M +
           1 / (1 + L * ‖φ + (x : AddCircle (1 : ℝ))‖) ^ M) := by ring

end WeightedBellDecay

/-! ### Section 2: Exact Coefficient Identities and Scale-0 Bound -/

section CoefficientIdentities

private lemma integral_star_circleChar_pow_mul (m n : ℕ) :
    ∫ φ : AddCircle (1 : ℝ),
      starRingEnd ℂ (circleChar φ ^ m) * circleChar φ ^ n ∂unitCircleMeasure =
      if m = n then 1 else 0 := by
  have h := integral_circleChar_pow_mul_conj n m
  simpa [mul_comm, eq_comm] using h

private lemma differentiable_wavPoly (e : WavIdx) : Differentiable ℂ (wavPoly e) := by
  have heq : wavPoly e = fun z ↦ ∑ n ∈ wavSupp e.1.1, (wavCoeff e n : ℂ) * z ^ n :=
    funext (wavPoly_def e)
  rw [heq]
  exact Differentiable.fun_sum fun n _ ↦ (differentiable_const _).mul (differentiable_id.pow n)

theorem differentiable_wavSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset WavIdx) (c : WavIdx → H) : Differentiable ℂ (wavSum S c) := by
  have heq : wavSum S c = fun z ↦ ∑ e ∈ S, wavPoly e z • c e := funext (wavSum_eq S c)
  rw [heq]
  exact Differentiable.fun_sum fun e _ ↦ (differentiable_wavPoly e).smul_const (c e)

private lemma deriv_wavPoly_apply (e : WavIdx) (z : ℂ) :
    deriv (wavPoly e) z =
      ∑ n ∈ wavSupp e.1.1, (wavCoeff e n : ℂ) * ((n : ℂ) * z ^ (n - 1)) := by
  have hhd : HasDerivAt (wavPoly e)
      (∑ n ∈ wavSupp e.1.1, (wavCoeff e n : ℂ) * ((n : ℂ) * z ^ (n - 1))) z := by
    have heq : wavPoly e = fun w ↦ ∑ n ∈ wavSupp e.1.1, (wavCoeff e n : ℂ) * w ^ n :=
      funext (wavPoly_def e)
    rw [heq]
    exact HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n z).const_mul (wavCoeff e n : ℂ)
  exact hhd.deriv

private lemma deriv_wavSum_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Finset WavIdx) (c : WavIdx → H) (z : ℂ) :
    deriv (wavSum S c) z = ∑ e ∈ S, deriv (wavPoly e) z • c e := by
  have hhd : HasDerivAt (wavSum S c) (∑ e ∈ S, deriv (wavPoly e) z • c e) z := by
    have heq : wavSum S c = fun w ↦ ∑ e ∈ S, wavPoly e w • c e := funext (wavSum_eq S c)
    rw [heq]
    exact HasDerivAt.fun_sum fun e _ ↦ ((differentiable_wavPoly e z).hasDerivAt).smul_const (c e)
  exact hhd.deriv

/-- Exact coefficient recovery at scale `j + 1` via pairing `wavDualKer` with `deriv (wavSum S c)`
at radius `s = 1 - 1 / scaleLen (j + 1)`. -/
theorem wavCoeff_eq_integral_deriv_wavSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Finset WavIdx) (c : WavIdx → H)
    {j k : ℕ} (hk : k < scaleLen (j + 1)) (heS : (⟨(j + 1, k), hk⟩ : WavIdx) ∈ S) :
    let e : WavIdx := ⟨(j + 1, k), hk⟩
    let s : ℝ := 1 - 1 / (scaleLen (j + 1) : ℝ)
    c e = ∫ φ : AddCircle (1 : ℝ),
      starRingEnd ℂ (wavDualKer e φ) • deriv (wavSum S c) ((s : ℂ) * circleChar φ)
      ∂unitCircleMeasure := by
  set e : WavIdx := ⟨(j + 1, k), hk⟩
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  set s : ℝ := 1 - 1 / L
  have hL4 : (4 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast scaleLen_ge_four (j + 1)
  have hs_pos : 0 < s := by
    have : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
    dsimp [s]; linarith
  have hpair : ∀ e' : WavIdx,
      ∫ φ : AddCircle (1 : ℝ),
        starRingEnd ℂ (wavDualKer e φ) * deriv (wavPoly e') ((s : ℂ) * circleChar φ)
        ∂unitCircleMeasure = if e = e' then 1 else 0 := by
    intro e'
    have hpt : ∀ φ : AddCircle (1 : ℝ),
        starRingEnd ℂ (wavDualKer e φ) * deriv (wavPoly e') ((s : ℂ) * circleChar φ) =
        ∑ m ∈ wavSupp (j + 1), ∑ n ∈ wavSupp e'.1.1,
          (((wavCoeff e m / ((m : ℝ) * s ^ (m - 1)) * wavCoeff e' n * (n : ℝ) *
              s ^ (n - 1) : ℝ) : ℂ) *
            (starRingEnd ℂ (circleChar φ ^ (m - 1)) * circleChar φ ^ (n - 1))) := fun φ ↦ by
      rw [wavDualKer, map_sum, deriv_wavPoly_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, mul_pow]
      dsimp only [e, s, L]
      push_cast; ring
    simp_rw [hpt]
    have hint_m : ∀ m ∈ wavSupp (j + 1), Integrable (fun φ : AddCircle (1 : ℝ) ↦
        ∑ n ∈ wavSupp e'.1.1,
          (((wavCoeff e m / ((m : ℝ) * s ^ (m - 1)) * wavCoeff e' n * (n : ℝ) *
              s ^ (n - 1) : ℝ) : ℂ) *
            (starRingEnd ℂ (circleChar φ ^ (m - 1)) * circleChar φ ^ (n - 1))))
        unitCircleMeasure := fun m _ ↦
      (continuous_finsetSum _ fun n _ ↦ continuous_const.mul
        ((Complex.continuous_conj.comp (continuous_circleChar.pow (m - 1))).mul
          (continuous_circleChar.pow (n - 1)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ hint_m]
    have hinner : ∀ m ∈ wavSupp (j + 1),
        ∫ φ : AddCircle (1 : ℝ),
          ∑ n ∈ wavSupp e'.1.1,
            (((wavCoeff e m / ((m : ℝ) * s ^ (m - 1)) * wavCoeff e' n * (n : ℝ) *
                s ^ (n - 1) : ℝ) : ℂ) *
              (starRingEnd ℂ (circleChar φ ^ (m - 1)) * circleChar φ ^ (n - 1)))
          ∂unitCircleMeasure =
        ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) := by
      intro m hm
      obtain ⟨hm_lo, _⟩ := mem_wavSupp_succ_bounds hm
      have hm1 : 1 ≤ m := by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
      have hint_n : ∀ n ∈ wavSupp e'.1.1, Integrable (fun φ : AddCircle (1 : ℝ) ↦
          (((wavCoeff e m / ((m : ℝ) * s ^ (m - 1)) * wavCoeff e' n * (n : ℝ) *
              s ^ (n - 1) : ℝ) : ℂ) *
            (starRingEnd ℂ (circleChar φ ^ (m - 1)) * circleChar φ ^ (n - 1))))
          unitCircleMeasure := fun n _ ↦
        (continuous_const.mul
          ((Complex.continuous_conj.comp (continuous_circleChar.pow (m - 1))).mul
            (continuous_circleChar.pow (n - 1)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ hint_n]
      have hterm : ∀ n ∈ wavSupp e'.1.1,
          ∫ φ : AddCircle (1 : ℝ),
            (((wavCoeff e m / ((m : ℝ) * s ^ (m - 1)) * wavCoeff e' n * (n : ℝ) *
                s ^ (n - 1) : ℝ) : ℂ) *
              (starRingEnd ℂ (circleChar φ ^ (m - 1)) * circleChar φ ^ (n - 1)))
            ∂unitCircleMeasure =
          if n = m then ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) else 0 := by
        intro n _
        rw [integral_const_mul, integral_star_circleChar_pow_mul]
        by_cases hn0 : n = 0
        · subst hn0
          have hne : (0 : ℕ) ≠ m := by omega
          simp [hne]
        · have hn1 : 1 ≤ n := by omega
          by_cases hnm : n = m
          · subst hnm
            simp only [↓reduceIte, mul_one]
            congr 1
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hs_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hs_pos.ne'
            field_simp [hn_ne, hs_ne]
          · have hne1 : m - 1 ≠ n - 1 := by omega
            simp [hnm, hne1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hm'
      · rfl
      · rw [wavCoeff_eq_zero_of_notMem hm', mul_zero, Complex.ofReal_zero]
    rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum]
    have hsub : wavSupp (j + 1) ⊆ wavSupp (j + 1) ∪ wavSupp e'.1.1 := Finset.subset_union_left
    have hsum_eq : ∑ m ∈ wavSupp (j + 1), wavCoeff e m * wavCoeff e' m =
        ∑ m ∈ wavSupp (j + 1) ∪ wavSupp e'.1.1, wavCoeff e m * wavCoeff e' m := by
      refine Finset.sum_subset hsub fun m _ hnot ↦ ?_
      rw [wavCoeff_eq_zero_of_notMem (e := e) hnot, zero_mul]
    rw [hsum_eq, sum_wavCoeff_mul_wavCoeff e e']
    split_ifs <;> simp
  have hrew : ∀ φ : AddCircle (1 : ℝ),
      starRingEnd ℂ (wavDualKer e φ) • deriv (wavSum S c) ((s : ℂ) * circleChar φ) =
      ∑ e' ∈ S, (starRingEnd ℂ (wavDualKer e φ) * deriv (wavPoly e') ((s : ℂ) * circleChar φ)) •
        c e' := fun φ ↦ by
    rw [deriv_wavSum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ by rw [smul_smul]
  dsimp only
  simp_rw [hrew]
  rw [integral_finsetSum _ fun e' _ ↦ by
    have hc : Continuous (fun φ : AddCircle (1 : ℝ) ↦
        (starRingEnd ℂ (wavDualKer e φ) * deriv (wavPoly e') ((s : ℂ) * circleChar φ)) • c e') := by
      have hd : Continuous (fun φ : AddCircle (1 : ℝ) ↦
          deriv (wavPoly e') ((s : ℂ) * circleChar φ)) := by
        simp_rw [deriv_wavPoly_apply]
        exact continuous_finsetSum _ fun n _ ↦
          continuous_const.mul (continuous_const.mul
            ((continuous_const.mul continuous_circleChar).pow (n - 1)))
      exact ((Complex.continuous_conj.comp (continuous_wavDualKer e)).mul hd).smul continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hsmul : ∀ e' ∈ S,
      ∫ φ : AddCircle (1 : ℝ),
        (starRingEnd ℂ (wavDualKer e φ) * deriv (wavPoly e') ((s : ℂ) * circleChar φ)) • c e'
        ∂unitCircleMeasure = (if e = e' then (1 : ℂ) else 0) • c e' := fun e' _ ↦ by
    rw [integral_smul_const, hpair e']
  rw [Finset.sum_congr rfl hsmul]
  have hite : ∀ e' ∈ S, (if e = e' then (1 : ℂ) else 0) • c e' =
      if e' = e then c e else 0 := fun e' _ ↦ by
    by_cases h : e' = e
    · subst h; simp
    · have h' : e ≠ e' := Ne.symm h
      simp [h, h']
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' S e (fun _ ↦ c e)]
  simp [heS]

/-- Scale-`0` coefficient bound for all `p > 0` via the subharmonic Poisson majorant at radius
`1 / 2`. -/
theorem norm_coeff_scale_zero_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Finset WavIdx) (c : WavIdx → H) {p : ℝ} (hp : 0 < p)
    {k : ℕ} (hk : k < scaleLen 0) (heS : (⟨(0, k), hk⟩ : WavIdx) ∈ S) :
    ‖c ⟨(0, k), hk⟩‖ ≤
      80 * (3 * ∫ θ : AddCircle (1 : ℝ), ‖wavSum S c (circleChar θ)‖ ^ p ∂unitCircleMeasure) ^
        (1 / p) := by
  set e : WavIdx := ⟨(0, k), hk⟩
  set F : ℂ → H := wavSum S c
  -- Step 1: exact recovery of c e from F((1/2) * circleChar φ)
  set K0 : AddCircle (1 : ℝ) → ℂ := fun φ ↦
    ∑ m ∈ wavSupp 0, ((wavCoeff e m * (2 : ℝ) ^ m : ℝ) : ℂ) * circleChar φ ^ m
  have hrec : c e = ∫ φ : AddCircle (1 : ℝ),
      starRingEnd ℂ (K0 φ) • F ((1 / 2 : ℂ) * circleChar φ) ∂unitCircleMeasure := by
    have hpair : ∀ e' : WavIdx,
        ∫ φ : AddCircle (1 : ℝ),
          starRingEnd ℂ (K0 φ) * wavPoly e' ((1 / 2 : ℂ) * circleChar φ) ∂unitCircleMeasure =
          if e = e' then 1 else 0 := by
      intro e'
      have hpt : ∀ φ : AddCircle (1 : ℝ),
          starRingEnd ℂ (K0 φ) * wavPoly e' ((1 / 2 : ℂ) * circleChar φ) =
          ∑ m ∈ wavSupp 0, ∑ n ∈ wavSupp e'.1.1,
            (((wavCoeff e m * (2 : ℝ) ^ m * wavCoeff e' n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
              (starRingEnd ℂ (circleChar φ ^ m) * circleChar φ ^ n)) := fun φ ↦ by
        dsimp only [K0]; rw [wavPoly_def, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_mul, Complex.conj_ofReal, mul_pow]
        push_cast; ring
      simp_rw [hpt]
      have hint_m : ∀ m ∈ wavSupp 0, Integrable (fun φ : AddCircle (1 : ℝ) ↦
          ∑ n ∈ wavSupp e'.1.1,
            (((wavCoeff e m * (2 : ℝ) ^ m * wavCoeff e' n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
              (starRingEnd ℂ (circleChar φ ^ m) * circleChar φ ^ n)))
          unitCircleMeasure := fun m _ ↦
        (continuous_finsetSum _ fun n _ ↦ continuous_const.mul
          ((Complex.continuous_conj.comp (continuous_circleChar.pow m)).mul
            (continuous_circleChar.pow n))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ hint_m]
      have hinner : ∀ m ∈ wavSupp 0,
          ∫ φ : AddCircle (1 : ℝ),
            ∑ n ∈ wavSupp e'.1.1,
              (((wavCoeff e m * (2 : ℝ) ^ m * wavCoeff e' n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
                (starRingEnd ℂ (circleChar φ ^ m) * circleChar φ ^ n)) ∂unitCircleMeasure =
          ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) := by
        intro m _
        have hint_n : ∀ n ∈ wavSupp e'.1.1, Integrable (fun φ : AddCircle (1 : ℝ) ↦
            (((wavCoeff e m * (2 : ℝ) ^ m * wavCoeff e' n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
              (starRingEnd ℂ (circleChar φ ^ m) * circleChar φ ^ n)))
            unitCircleMeasure := fun n _ ↦
          (continuous_const.mul
            ((Complex.continuous_conj.comp (continuous_circleChar.pow m)).mul
              (continuous_circleChar.pow n))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum _ hint_n]
        have hterm : ∀ n ∈ wavSupp e'.1.1,
            ∫ φ : AddCircle (1 : ℝ),
              (((wavCoeff e m * (2 : ℝ) ^ m * wavCoeff e' n * (1 / 2 : ℝ) ^ n : ℝ) : ℂ) *
                (starRingEnd ℂ (circleChar φ ^ m) * circleChar φ ^ n)) ∂unitCircleMeasure =
            if n = m then ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) else 0 := fun n _ ↦ by
          rw [integral_const_mul, integral_star_circleChar_pow_mul]
          by_cases hmn : m = n
          · subst hmn
            simp only [↓reduceIte, mul_one]
            congr 1
            have h2 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
              rw [← mul_pow]; norm_num
            calc
              wavCoeff e m * (2 : ℝ) ^ m * wavCoeff e' m * (1 / 2 : ℝ) ^ m
                  = wavCoeff e m * wavCoeff e' m * ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) := by ring
              _ = wavCoeff e m * wavCoeff e' m := by rw [h2, mul_one]
          · have hnm : n ≠ m := Ne.symm hmn
            simp [hmn, hnm]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hm'
        · rfl
        · rw [wavCoeff_eq_zero_of_notMem hm', mul_zero, Complex.ofReal_zero]
      rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum]
      have hsum_eq : ∑ m ∈ wavSupp 0, wavCoeff e m * wavCoeff e' m =
          ∑ m ∈ wavSupp 0 ∪ wavSupp e'.1.1, wavCoeff e m * wavCoeff e' m := by
        refine Finset.sum_subset Finset.subset_union_left fun m _ hnot ↦ ?_
        rw [wavCoeff_eq_zero_of_notMem (e := e) hnot, zero_mul]
      rw [hsum_eq, sum_wavCoeff_mul_wavCoeff e e']
      split_ifs <;> simp
    have hrew : ∀ φ : AddCircle (1 : ℝ),
        starRingEnd ℂ (K0 φ) • F ((1 / 2 : ℂ) * circleChar φ) =
        ∑ e' ∈ S, (starRingEnd ℂ (K0 φ) * wavPoly e' ((1 / 2 : ℂ) * circleChar φ)) • c e' :=
      fun φ ↦ by
        dsimp only [F]; rw [wavSum_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e' _ ↦ by rw [smul_smul]
    simp_rw [hrew]
    have hK0_cont : Continuous K0 :=
      continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_circleChar.pow m)
    have hint_e' : ∀ e' ∈ S, Integrable (fun φ : AddCircle (1 : ℝ) ↦
        (starRingEnd ℂ (K0 φ) * wavPoly e' ((1 / 2 : ℂ) * circleChar φ)) • c e')
        unitCircleMeasure := fun e' _ ↦
      (((Complex.continuous_conj.comp hK0_cont).mul
        ((continuous_wavPoly e').comp (continuous_const.mul continuous_circleChar))).smul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ hint_e']
    have hsmul : ∀ e' ∈ S,
        ∫ φ : AddCircle (1 : ℝ),
          (starRingEnd ℂ (K0 φ) * wavPoly e' ((1 / 2 : ℂ) * circleChar φ)) • c e'
          ∂unitCircleMeasure = if e' = e then c e else 0 := fun e' _ ↦ by
      rw [integral_smul_const, hpair e']
      by_cases h : e' = e
      · subst h; simp
      · have h' : e ≠ e' := Ne.symm h; simp [h, h']
    rw [Finset.sum_congr rfl hsmul, Finset.sum_ite_eq' S e (fun _ ↦ c e)]
    simp [heS]
  -- Step 2: pointwise bounds on ‖K0 φ‖ ≤ 80 and ‖F((1/2)*circleChar φ)‖
  have hK0_le : ∀ φ : AddCircle (1 : ℝ), ‖K0 φ‖ ≤ 80 := fun φ ↦ by
    dsimp only [K0]
    calc
      ‖∑ m ∈ wavSupp 0, ((wavCoeff e m * (2 : ℝ) ^ m : ℝ) : ℂ) * circleChar φ ^ m‖
          ≤ ∑ m ∈ wavSupp 0, ‖((wavCoeff e m * (2 : ℝ) ^ m : ℝ) : ℂ) * circleChar φ ^ m‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _ ∈ wavSupp 0, (16 : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [wavSupp_zero, Finset.mem_range] at hm
            rw [norm_mul, Complex.norm_real, norm_pow, norm_circleChar, one_pow, mul_one,
              Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (a := (2 : ℝ) ^ m) (pow_nonneg zero_le_two m)]
            have hwc : |wavCoeff e m| ≤ 1 := by
              rw [wavCoeff_eq]; dsimp only [e]
              rw [dctCos_def, abs_mul, abs_mul, abs_of_nonneg (bell_nonneg _ _),
                abs_of_nonneg (Real.sqrt_nonneg _)]
              have hs : Real.sqrt (2 / (scaleLen 0 : ℝ)) ≤ 1 := by
                rw [scaleLen_zero]; exact Real.sqrt_le_one.mpr (by norm_num)
              calc
                bell 0 m * (Real.sqrt (2 / (scaleLen 0 : ℝ)) * |Real.cos _|)
                    ≤ 1 * (1 * 1) := mul_le_mul (bell_le_one _ _)
                      (mul_le_mul hs (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
                      (by positivity) zero_le_one
                _ = 1 := by norm_num
            have h2m : (2 : ℝ) ^ m ≤ 16 := by
              calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 16 := by norm_num
            nlinarith [abs_nonneg (wavCoeff e m)]
      _ = 80 := by rw [wavSupp_zero]; norm_num
  set I : ℝ := ∫ θ : AddCircle (1 : ℝ), ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have hF_half : ∀ φ : AddCircle (1 : ℝ),
      ‖F ((1 / 2 : ℂ) * circleChar φ)‖ ≤ (3 * I) ^ (1 / p) := fun φ ↦ by
    have hsub := norm_rpow_le_poissonIntegral_of_differentiableOn (R := 2) (by norm_num)
      ((differentiable_wavSum S c).differentiableOn) hp (r := 1 / 2) (by norm_num) (by norm_num) φ
    have hP_le : ∀ ψ : AddCircle (1 : ℝ), poissonKernel (1 / 2) ψ ≤ 3 := fun ψ ↦ by
      rw [poissonKernel_def]
      have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * circleChar ψ‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (((1 / 2 : ℝ) : ℂ) * circleChar ψ)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
          norm_circleChar, mul_one] at htri
        linarith
      have hden_sq : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * circleChar ψ‖ ^ 2 := by
        nlinarith
      rw [div_le_iff₀ (by linarith)]; linarith
    have hint_F : Integrable (fun ψ : AddCircle (1 : ℝ) ↦ ‖F (circleChar ψ)‖ ^ p)
        unitCircleMeasure :=
      (((continuous_wavSum S c).comp continuous_circleChar).norm.rpow_const fun _ ↦
        Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : ‖F ((1 / 2 : ℂ) * circleChar φ)‖ ^ p ≤ 3 * I := by
      have hint_P : Integrable (fun ψ : AddCircle (1 : ℝ) ↦
          poissonKernel (1 / 2) (φ - ψ) * ‖F (circleChar ψ)‖ ^ p) unitCircleMeasure :=
        (((continuous_poissonKernel (by norm_num) (by norm_num)).comp
          (continuous_const.sub continuous_id)).mul
          (((continuous_wavSum S c).comp continuous_circleChar).norm.rpow_const fun _ ↦
            Or.inr hp.le)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc
        ‖F ((1 / 2 : ℂ) * circleChar φ)‖ ^ p
            ≤ ∫ ψ, poissonKernel (1 / 2) (φ - ψ) * ‖F (circleChar ψ)‖ ^ p ∂unitCircleMeasure := by
              simpa using hsub
        _ ≤ ∫ ψ, 3 * ‖F (circleChar ψ)‖ ^ p ∂unitCircleMeasure :=
              integral_mono hint_P (hint_F.const_mul 3) fun ψ ↦
                mul_le_mul_of_nonneg_right (hP_le (φ - ψ)) (by positivity)
        _ = 3 * I := integral_const_mul 3 _
    calc
      ‖F ((1 / 2 : ℂ) * circleChar φ)‖
          = (‖F ((1 / 2 : ℂ) * circleChar φ)‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (3 * I) ^ (1 / p) := Real.rpow_le_rpow (by positivity) hle (by positivity)
  have hint_norm : Integrable (fun φ : AddCircle (1 : ℝ) ↦
      ‖starRingEnd ℂ (K0 φ) • F ((1 / 2 : ℂ) * circleChar φ)‖) unitCircleMeasure := by
    have hK0_cont : Continuous K0 :=
      continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_circleChar.pow m)
    exact (((Complex.continuous_conj.comp hK0_cont).smul
      ((continuous_wavSum S c).comp
        (continuous_const.mul continuous_circleChar))).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ‖c e‖ = ‖∫ φ : AddCircle (1 : ℝ),
        starRingEnd ℂ (K0 φ) • F ((1 / 2 : ℂ) * circleChar φ) ∂unitCircleMeasure‖ := by rw [hrec]
    _ ≤ ∫ φ : AddCircle (1 : ℝ),
          ‖starRingEnd ℂ (K0 φ) • F ((1 / 2 : ℂ) * circleChar φ)‖ ∂unitCircleMeasure :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ : AddCircle (1 : ℝ), (80 * (3 * I) ^ (1 / p)) ∂unitCircleMeasure := by
          refine integral_mono hint_norm (integrable_const _) fun φ ↦ ?_
          rw [norm_smul, Complex.norm_conj]
          exact mul_le_mul (hK0_le φ) (hF_half φ) (norm_nonneg _) (by norm_num)
    _ = 80 * (3 * I) ^ (1 / p) := by simp

end CoefficientIdentities

end PolydiscHardyDual
