module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusRepresentation.GaugeAction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Dimensional Fejér Approximation, Total Boundedness, and Non-Vacuity on $A_\theta$

This module constructs the finite-dimensional Fourier subspaces $V_N \subseteq A_\theta$, the
one-dimensional Fejér scalar kernel $K_M$, and the two-dimensional Cesàro–Fejér approximation
operators $\sigma_N$ on `cstarSubalgebra θ`. It proves strong convergence $\sigma_N(T) \to T$,
deduces operator-norm total boundedness of centered gauge-Lipschitz sets in $A_\theta$, and
records non-vacuity witnesses contrasting commutativity at $\theta = 0$ with noncommutativity at
$\theta = 1/2$ together with an active centered gauge-Lipschitz element for every $\theta$. All
results in this module are established under standard Lean axioms.

## Main declarations

* `TauCeti.SmoothNoncommutativeTorus.finiteFourierSubmodule`,
  `TauCeti.SmoothNoncommutativeTorus.fejerScalar`,
  `TauCeti.SmoothNoncommutativeTorus.cstarCesaroMean`,
  `TauCeti.SmoothNoncommutativeTorus.tendsto_cstarCesaroMean`,
  `totallyBounded_of_vacuumState_eq_zero_of_norm_conjStarAlgEquiv_sub_le`:
  finite-dimensional Fourier subspaces, Fejér kernel, two-dimensional Cesàro–Fejér approximation,
  and total boundedness of centered gauge-Lipschitz sets.
* `TauCeti.SmoothNoncommutativeTorus.instIsMulCommutativeCStarSubalgebraZero`,
  `TauCeti.SmoothNoncommutativeTorus.exists_mul_ne_mul_cstarSubalgebra_half`,
  `TauCeti.SmoothNoncommutativeTorus.exists_ne_zero_vacuumState_eq_zero_and_gaugeLipschitz`:
  commutativity at $\theta = 0$, noncommutativity at $\theta = 1/2$, and active gauge-Lipschitz
  witnesses.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped FourierTransform lp

namespace TauCeti.SmoothNoncommutativeTorus

/-! ### 1. Two-Dimensional Fejér Approximation and Total Boundedness on $A_\theta$ -/

section Fejer
variable {θ : ℝ}

variable (θ) in
/-- The finite-dimensional subspace
$V_N = \mathrm{span}_{\mathbb{C}}\{\lambda_\theta(U_1^{x_1} U_2^{x_2}) : |x_1|, |x_2| \le N\}$
of `cstarSubalgebra θ`. -/
def finiteFourierSubmodule (N : ℕ) : Submodule ℂ (cstarSubalgebra θ) :=
  Submodule.span ℂ ((fun x : ℤ × ℤ ↦ toCStarSubalgebra θ (single x 1)) ''
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))

/-- Definitional formula for `finiteFourierSubmodule`. -/
theorem finiteFourierSubmodule_def (θ : ℝ) (N : ℕ) :
    finiteFourierSubmodule θ N =
      Submodule.span ℂ ((fun x : ℤ × ℤ ↦ toCStarSubalgebra θ (single x 1)) ''
        ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N : Finset (ℤ × ℤ)) :
          Set (ℤ × ℤ))) := by rfl

/-- `finiteFourierSubmodule θ N` is finite-dimensional over `ℂ` for every `N : ℕ`. -/
instance instFiniteDimensionalFiniteFourierSubmodule (θ : ℝ) (N : ℕ) :
    FiniteDimensional ℂ (finiteFourierSubmodule θ N) :=
  FiniteDimensional.span_of_finite ℂ
    ((Finset.finite_toSet (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N)).image _)

/-- The nonnegative one-dimensional **Fejér scalar kernel**
$K_M(s) = M^{-1} \bigl|\sum_{j = 0}^{M - 1} e^{2\pi i j s}\bigr|^2$ (`0` at `M = 0`). -/
def fejerScalar (M : ℕ) (s : ℝ) : ℝ := (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, (𝐞 (s * (j : ℤ)) : ℂ)‖ ^ 2

/-- Definitional formula for `fejerScalar`. -/
theorem fejerScalar_def (M : ℕ) (s : ℝ) :
    fejerScalar M s = (M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, (𝐞 (s * (j : ℤ)) : ℂ)‖ ^ 2 := by rfl

/-- At `M = 0`, the Fejér scalar kernel `fejerScalar 0 s` vanishes. -/
@[simp, grind =] theorem fejerScalar_zero (s : ℝ) : fejerScalar 0 s = 0 := by simp [fejerScalar_def]

/-- At `M = 1`, the Fejér scalar kernel `fejerScalar 1 s` is identically `1`. -/
@[simp, grind =] theorem fejerScalar_one (s : ℝ) : fejerScalar 1 s = 1 := by simp [fejerScalar_def]

/-- At `s = 0`, the Fejér scalar kernel `fejerScalar M 0` evaluates to `(M : ℝ)`. -/
@[simp, grind =] theorem fejerScalar_apply_zero (M : ℕ) : fejerScalar M 0 = M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · rw [fejerScalar_def]; simp [sq, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℝ).mpr hM)]

/-- `fejerScalar M s` is nonnegative everywhere. -/
theorem fejerScalar_nonneg (M : ℕ) (s : ℝ) : 0 ≤ fejerScalar M s := by
  rw [fejerScalar_def]; positivity

/-- `fejerScalar M` is continuous on `ℝ` for every `M : ℕ`. -/
@[fun_prop] theorem continuous_fejerScalar (M : ℕ) : Continuous (fejerScalar M) := by
  rw [funext (fejerScalar_def M)]; fun_prop

private lemma ofReal_fejerScalar_eq_sum (M : ℕ) (s : ℝ) :
    ((fejerScalar M s : ℝ) : ℂ) = (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (𝐞 (s * ((j : ℤ) - (l : ℤ))) : ℂ) := by
  rw [fejerScalar_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Circle.starRingEnd_addChar, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 2; push_cast; ring

private lemma integral_ofReal_fejerScalar_mul_fourierChar (M : ℕ) (k : ℤ) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2), ((fejerScalar M s : ℝ) : ℂ) * (𝐞 (s * k) : ℂ) =
      (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if (j : ℤ) - l + k = 0 then 1 else 0 := by
  simp_rw [ofReal_fejerScalar_eq_sum, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable
    _ _]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ (by fun_prop : Continuous _).intervalIntegrable
    _ _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcongr : (fun s : ℝ ↦ (𝐞 (s * ((j : ℤ) - (l : ℤ))) : ℂ) * (𝐞 (s * k) : ℂ)) =
      fun s : ℝ ↦ (𝐞 (s * (((j : ℤ) - l + k : ℤ) : ℝ)) : ℂ) := by
    ext s; rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2; push_cast; ring
  rw [hcongr, intervalIntegral_fourierChar_int]

/-- Unit mass of `fejerScalar M` on `[-1/2, 1/2]` for `0 < M`. -/
theorem integral_fejerScalar {M : ℕ} (hM : 0 < M) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2), fejerScalar M s = 1 := by
  have hc := integral_ofReal_fejerScalar_mul_fourierChar M 0
  simp only [Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, add_zero,
    sub_eq_zero, Nat.cast_inj] at hc
  have hsum (j : ℕ) (hj : j ∈ Finset.range M) :
      (∑ l ∈ Finset.range M, if j = l then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm]) (fun h ↦ absurd hj h)]; simp
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), intervalIntegral.integral_ofReal] at hc
  exact Complex.ofReal_injective (hc.trans Complex.ofReal_one.symm)

private lemma integral_ofReal_fejerScalar_mul_fourierChar_of_le_abs {M : ℕ} {k : ℤ}
    (hk : (M : ℤ) ≤ |k|) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2), ((fejerScalar M s : ℝ) : ℂ) * (𝐞 (s * k) : ℂ) = 0 := by
  rw [integral_ofReal_fejerScalar_mul_fourierChar]
  have h0 : ∀ j ∈ Finset.range M, ∀ l ∈ Finset.range M,
      (if (j : ℤ) - l + k = 0 then (1 : ℂ) else 0) = 0 := by
    intro j hj l hl; rw [Finset.mem_range] at hj hl; have hk' := le_abs.1 hk
    have hne : (j : ℤ) - l + k ≠ 0 := by rcases hk' with h | h <;> omega
    simp [hne]
  rw [Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero (h0 j hj), mul_zero]

private lemma norm_fourierChar_sub_one (s : ℝ) :
    ‖(𝐞 s : ℂ) - 1‖ = 2 * |Real.sin (Real.pi * s)| := by
  rw [Real.fourierChar_apply, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hpi : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  rw [hpi, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]

private lemma norm_fourierChar_sub_one_le (s : ℝ) : ‖(𝐞 s : ℂ) - 1‖ ≤ 2 * Real.pi * |s| := by
  rw [Real.fourierChar_apply, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)])

private lemma four_mul_abs_le_norm_fourierChar_sub_one {s : ℝ} (hs : |s| ≤ 1 / 2) :
    4 * |s| ≤ ‖(𝐞 s : ℂ) - 1‖ := by
  rw [norm_fourierChar_sub_one]
  have hnn : 0 ≤ Real.sin (Real.pi * |s|) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le, Real.pi_pos])
  have habs : |Real.sin (Real.pi * s)| = Real.sin (Real.pi * |s|) := by
    rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at hnn ⊢; exact abs_of_nonneg hnn
    · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg] at hnn ⊢; rw [← abs_neg, abs_of_nonneg hnn]
  have hj := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |s|)
    (by linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le])
  rw [show 2 / Real.pi * (Real.pi * |s|) = 2 * |s| by field_simp [Real.pi_ne_zero]] at hj
  rw [habs]; linarith

private lemma fejerScalar_le_of_le_abs {M : ℕ} (hM : 0 < M) {δ s : ℝ}
    (hδ : 0 < δ) (hs_lo : δ ≤ |s|) (hs_hi : |s| ≤ 1 / 2) :
    fejerScalar M s ≤ (4 * (M : ℝ) * δ ^ 2)⁻¹ := by
  have hpow (j : ℕ) : (𝐞 (s * (j : ℤ)) : ℂ) = (𝐞 s : ℂ) ^ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [show s * (((k + 1 : ℕ) : ℤ) : ℝ) = s * ((k : ℤ) : ℝ) + s by push_cast; ring,
        AddChar.map_add_eq_mul, Circle.coe_mul, ih, pow_succ]
  have hgeom := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (geom_sum_mul (𝐞 s : ℂ) M)
  simp only [norm_mul, mul_pow] at hgeom; rw [Finset.sum_congr rfl fun j _ ↦ (hpow j).symm] at hgeom
  have hrhs : ‖(𝐞 s : ℂ) ^ M - 1‖ ^ 2 ≤ 4 := by
    have hle : ‖(𝐞 s : ℂ) ^ M - 1‖ ≤ 2 := (norm_sub_le ((𝐞 s : ℂ) ^ M) 1).trans
      (by rw [norm_pow, Circle.norm_coe, one_pow, norm_one]; norm_num)
    nlinarith [norm_nonneg ((𝐞 s : ℂ) ^ M - 1)]
  have hsin_sq : 16 * δ ^ 2 ≤ ‖(𝐞 s : ℂ) - 1‖ ^ 2 := by
    have h4 := (mul_le_mul_of_nonneg_left hs_lo (by positivity : (0 : ℝ) ≤ 4)).trans
      (four_mul_abs_le_norm_fourierChar_sub_one hs_hi)
    nlinarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [← one_div]; refine (le_div_iff₀' (by positivity)).2 ?_
  rw [fejerScalar_def, show 4 * (M : ℝ) * δ ^ 2 *
      ((M : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M, (𝐞 (s * (j : ℤ)) : ℂ)‖ ^ 2) =
      4 * δ ^ 2 * ‖∑ j ∈ Finset.range M, (𝐞 (s * (j : ℤ)) : ℂ)‖ ^ 2 by field_simp [hM_pos.ne']]
  nlinarith [mul_le_mul_of_nonneg_left hsin_sq
    (sq_nonneg ‖∑ j ∈ Finset.range M, (𝐞 (s * (j : ℤ)) : ℂ)‖), hgeom.trans_le hrhs]

/-- The first absolute moment `∫_{-1/2}^{1/2} fejerScalar (N + 1) s * |s|` tends to `0` as
`N → ∞`. -/
theorem tendsto_integral_fejerScalar_mul_abs :
    Tendsto (fun N : ℕ ↦ ∫ s in (-1 / 2 : ℝ)..(1 / 2), fejerScalar (N + 1) s * |s|)
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hδ : 0 < ε / 2 := half_pos hε
  have hlim : Tendsto (fun N : ℕ ↦ (8 * ((N + 1 : ℕ) : ℝ) * (ε / 2) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 8 * (ε / 2) ^ 2 * ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_inv_atTop_zero.comp (h1.congr fun N ↦ by ring)
  obtain ⟨N₀, hN₀⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num)
    fun s _ ↦ mul_nonneg (fejerScalar_nonneg _ _) (abs_nonneg _))]
  have hpt (s : ℝ) (hs : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
      fejerScalar (N + 1) s * |s| ≤
        fejerScalar (N + 1) s * (ε / 2) + (8 * ((N + 1 : ℕ) : ℝ) * (ε / 2) ^ 2)⁻¹ := by
    have hs_abs : |s| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    rcases lt_or_ge |s| (ε / 2) with hlt | hge
    · linarith [mul_le_mul_of_nonneg_left hlt.le (fejerScalar_nonneg (N + 1) s),
        show 0 ≤ (8 * ((N + 1 : ℕ) : ℝ) * (ε / 2) ^ 2)⁻¹ by positivity]
    · have h1 := mul_le_mul (fejerScalar_le_of_le_abs (Nat.succ_pos N) hδ hge hs_abs) hs_abs
        (abs_nonneg s) (by positivity)
      rw [show (4 * ((N + 1 : ℕ) : ℝ) * (ε / 2) ^ 2)⁻¹ * (1 / 2) =
        (8 * ((N + 1 : ℕ) : ℝ) * (ε / 2) ^ 2)⁻¹ by field_simp; ring] at h1
      linarith [mul_nonneg (fejerScalar_nonneg (N + 1) s) hδ.le]
  have hint_f : IntervalIntegrable (fun s : ℝ ↦ fejerScalar (N + 1) s * |s|)
      volume (-1 / 2) (1 / 2) :=
    ((continuous_fejerScalar (N + 1)).mul continuous_abs).intervalIntegrable _ _
  have hint_g1 : IntervalIntegrable (fun s : ℝ ↦ fejerScalar (N + 1) s * (ε / 2))
      volume (-1 / 2) (1 / 2) :=
    ((continuous_fejerScalar (N + 1)).mul continuous_const).intervalIntegrable _ _
  have hint_le := intervalIntegral.integral_mono_on (by norm_num) hint_f
    (hint_g1.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add hint_g1 intervalIntegrable_const,
    intervalIntegral.integral_mul_const, integral_fejerScalar (Nat.succ_pos N), one_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  linarith [hN₀ N hN]

variable (θ) in
/-- The two-dimensional **Cesàro–Fejér approximation operator** $\sigma_N$ on
`cstarSubalgebra θ`, convolving `cstarGaugeAut θ (t₁, t₂)` against
`fejerScalar (N + 1) t₁ * fejerScalar (N + 1) t₂` over `[-1/2, 1/2]^2`. -/
def cstarCesaroMean (N : ℕ) : cstarSubalgebra θ →L[ℂ] cstarSubalgebra θ :=
  gaugeAverageCLM θ (fun p ↦ ((fejerScalar (N + 1) p.1 * fejerScalar (N + 1) p.2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (((continuous_fejerScalar _).comp continuous_fst).mul
      ((continuous_fejerScalar _).comp continuous_snd))) (B := 1) <| by
      have hn (t₁ t₂ : ℝ) :
          ‖((fejerScalar (N + 1) t₁ * fejerScalar (N + 1) t₂ : ℝ) : ℂ)‖ =
            fejerScalar (N + 1) t₁ * fejerScalar (N + 1) t₂ := by
        rw [Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (fejerScalar_nonneg _ _) (fejerScalar_nonneg _ _))]
      simp_rw [hn, intervalIntegral.integral_const_mul, integral_fejerScalar (Nat.succ_pos N),
        mul_one]
      exact (integral_fejerScalar (Nat.succ_pos N)).le

/-- Integral formula for `cstarCesaroMean`. -/
theorem cstarCesaroMean_def (θ : ℝ) (N : ℕ) (T : cstarSubalgebra θ) :
    cstarCesaroMean θ N T = ∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
      ((fejerScalar (N + 1) t₁ * fejerScalar (N + 1) t₂ : ℝ) : ℂ) •
        cstarGaugeAut θ (t₁, t₂) T :=
  gaugeAverageCLM_apply _ _ _ T

private theorem norm_cstarCesaroMean_le (θ : ℝ) (N : ℕ) : ‖cstarCesaroMean θ N‖ ≤ 1 :=
  norm_gaugeAverageCLM_le _ _ _ zero_le_one _

/-- Contractivity `‖cstarCesaroMean θ N T‖ ≤ ‖T‖` of the two-dimensional Cesàro–Fejér operator. -/
theorem norm_cstarCesaroMean_apply_le (N : ℕ) (T : cstarSubalgebra θ) :
    ‖cstarCesaroMean θ N T‖ ≤ ‖T‖ :=
  ((cstarCesaroMean θ N).le_opNorm T).trans
    ((mul_le_mul_of_nonneg_right (norm_cstarCesaroMean_le θ N) (norm_nonneg T)).trans_eq
      (one_mul ‖T‖))

/-- Every Cesàro–Fejér approximant `cstarCesaroMean θ N T` lies in `finiteFourierSubmodule θ N`. -/
theorem cstarCesaroMean_mem_finiteFourierSubmodule (N : ℕ) (T : cstarSubalgebra θ) :
    cstarCesaroMean θ N T ∈ finiteFourierSubmodule θ N := by
  let V := finiteFourierSubmodule θ N
  have hsingle (y : ℤ × ℤ) (c : ℂ) :
      cstarCesaroMean θ N (toCStarSubalgebra θ (single y c)) ∈ V := by
    have hev : cstarCesaroMean θ N (toCStarSubalgebra θ (single y c)) =
        ((∫ t₁ in (-1 / 2 : ℝ)..(1 / 2), ((fejerScalar (N + 1) t₁ : ℝ) : ℂ) * (𝐞 (t₁ * y.1) : ℂ)) *
          (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((fejerScalar (N + 1) t₂ : ℝ) : ℂ) * (𝐞 (t₂ * y.2) : ℂ))) •
          toCStarSubalgebra θ (single y c) := by
      rw [cstarCesaroMean_def]
      exact (intervalIntegral.integral_congr fun t₁ _ ↦ intervalIntegral.integral_congr fun t₂ _ ↦
        by rw [Complex.ofReal_mul]).trans
        (prod_doubleIntegral_single (fun s ↦ (fejerScalar (N + 1) s : ℂ))
          (fun s ↦ (fejerScalar (N + 1) s : ℂ)) y c)
    rw [hev]
    let box : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
    by_cases hy : y ∈ box
    · refine V.smul_mem _ ?_; rw [toCStarSubalgebra_single_eq_smul]
      exact V.smul_mem c (Submodule.subset_span ⟨y, Finset.mem_coe.2 hy, rfl⟩)
    · have hout : ((N + 1 : ℕ) : ℤ) ≤ |y.1| ∨ ((N + 1 : ℕ) : ℤ) ≤ |y.2| := by
        simp only [box, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hy
        rcases hy with (h1 | h1) | (h2 | h2)
        · exact Or.inl (le_abs.2 (Or.inr (by omega)))
        · exact Or.inl (le_abs.2 (Or.inl (by omega)))
        · exact Or.inr (le_abs.2 (Or.inr (by omega)))
        · exact Or.inr (le_abs.2 (Or.inl (by omega)))
      have hzero : ((∫ t₁ in (-1 / 2 : ℝ)..(1 / 2),
            ((fejerScalar (N + 1) t₁ : ℝ) : ℂ) * (𝐞 (t₁ * y.1) : ℂ)) *
          (∫ t₂ in (-1 / 2 : ℝ)..(1 / 2),
            ((fejerScalar (N + 1) t₂ : ℝ) : ℂ) * (𝐞 (t₂ * y.2) : ℂ))) = 0 := by
        rcases hout with h1 | h2
        · rw [integral_ofReal_fejerScalar_mul_fourierChar_of_le_abs h1, zero_mul]
        · rw [integral_ofReal_fejerScalar_mul_fourierChar_of_le_abs h2, mul_zero]
      rw [(congrArg (· • toCStarSubalgebra θ (single y c)) hzero).trans
        (zero_smul ℂ (toCStarSubalgebra θ (single y c)))]
      exact V.zero_mem
  have hpre : IsClosed ((cstarCesaroMean θ N) ⁻¹' (V : Set (cstarSubalgebra θ))) :=
    V.isClosed_of_finiteDimensional.preimage (cstarCesaroMean θ N).continuous
  refine closure_minimal ?_ hpre (denseRange_toCStarSubalgebra.closure_eq ▸ mem_univ T)
  rintro _ ⟨a, rfl⟩
  exact hpre.mem_of_tendsto ((continuous_toCStarSubalgebra.tendsto a).comp (hasSum_single_coeff a))
    (Eventually.of_forall fun s ↦ by
      change cstarCesaroMean θ N (toCStarSubalgebra θ (∑ y ∈ s, single y (a.coeff y))) ∈ V
      rw [map_sum (toCStarSubalgebra θ), map_sum (cstarCesaroMean θ N)]
      exact V.sum_mem fun y _ ↦ hsingle y (a.coeff y))

/-- Uniform Cesàro–Fejér error bound on elements satisfying a gauge-Lipschitz bound. -/
theorem norm_cstarCesaroMean_sub_le_of_gaugeLipschitz (N : ℕ) {T : cstarSubalgebra θ} {C : ℝ}
    (hT : ∀ t : ℝ × ℝ, ‖(gaugeUnitary t).conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ (|t.1| + |t.2|) * C) :
    ‖cstarCesaroMean θ N T - T‖ ≤
      2 * (∫ s in (-1 / 2 : ℝ)..(1 / 2), fejerScalar (N + 1) s * |s|) * C := by
  rw [cstarCesaroMean_def]
  exact norm_doubleIntegral_prod_smul_sub_le (fejerScalar (N + 1))
    (continuous_fejerScalar (N + 1)) (fejerScalar_nonneg (N + 1))
    (integral_fejerScalar (Nat.succ_pos N)) (fun p ↦ cstarGaugeAut θ p T)
    (continuous_cstarGaugeAut_left T) T fun p ↦ by
      change ‖(cstarGaugeAut θ p T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ (|p.1| + |p.2|) * C
      rw [coe_cstarGaugeAut_apply]; exact hT p

/-- The two-dimensional Cesàro–Fejér operator fixes the unit `1 : cstarSubalgebra θ`. -/
@[simp, grind =] theorem cstarCesaroMean_one (N : ℕ) :
    cstarCesaroMean θ N (1 : cstarSubalgebra θ) = 1 := by
  have h := norm_cstarCesaroMean_sub_le_of_gaugeLipschitz (θ := θ) N (T := 1) (C := 0) fun t ↦ by
    simp
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h))

/-- **Two-dimensional Fejér approximation** on `cstarSubalgebra θ`: for every
`T : cstarSubalgebra θ`, `cstarCesaroMean θ N T` converges in norm to `T` as `N → ∞`. -/
theorem tendsto_cstarCesaroMean (T : cstarSubalgebra θ) :
    Tendsto (fun N : ℕ ↦ cstarCesaroMean θ N T) atTop (𝓝 T) := by
  have hsmooth (a : SmoothNoncommutativeTorus θ) :
      Tendsto (fun N : ℕ ↦ cstarCesaroMean θ N (toCStarSubalgebra θ a))
        atTop (𝓝 (toCStarSubalgebra θ a)) := by
    let K : ℝ := 2 * Real.pi * seminorm θ 1 a
    have hlip (t : ℝ × ℝ) :
        ‖(gaugeUnitary t).conjStarAlgEquiv
            (toCStarSubalgebra θ a : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
          (toCStarSubalgebra θ a : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ (|t.1| + |t.2|) * K := by
      rw [← coe_cstarGaugeAut_apply]
      change ‖cstarGaugeAut θ t (toCStarSubalgebra θ a) - toCStarSubalgebra θ a‖ ≤ _
      rw [cstarGaugeAut_toCStarSubalgebra, ← map_sub, norm_toCStarSubalgebra]
      refine (cstarNorm_le_tsum_norm_coeff _).trans ?_
      have hterm (x : ℤ × ℤ) : ‖(gaugeTranslate θ t a - a).coeff x‖ ≤
          (|t.1| + |t.2|) * (2 * Real.pi * (‖a.coeff x‖ * weight x ^ 1)) := by
        rw [coeff_sub, Pi.sub_apply, coeff_gaugeTranslate, ← sub_one_mul, norm_mul]
        refine (mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_le _)
          (norm_nonneg _)).trans ?_
        have h1 : |t.1 * x.1 + t.2 * x.2| ≤ |t.1| * |(x.1 : ℝ)| + |t.2| * |(x.2 : ℝ)| := by
          simpa [abs_mul] using abs_add_le (t.1 * (x.1 : ℝ)) (t.2 * (x.2 : ℝ))
        have habs : |t.1 * x.1 + t.2 * x.2| ≤ (|t.1| + |t.2|) * weight x :=
          h1.trans ((add_le_add (mul_le_mul_of_nonneg_left (abs_fst_le_weight x) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (abs_snd_le_weight x) (abs_nonneg _))).trans_eq (by ring))
        calc 2 * Real.pi * |t.1 * x.1 + t.2 * x.2| * ‖a.coeff x‖
            ≤ 2 * Real.pi * ((|t.1| + |t.2|) * weight x) * ‖a.coeff x‖ := by gcongr
          _ = (|t.1| + |t.2|) * (2 * Real.pi * (‖a.coeff x‖ * weight x ^ 1)) := by ring
      refine (Summable.tsum_le_tsum hterm
        (gaugeTranslate θ t a - a).isRapidDecay_coeff.summable_norm
        (((a.isRapidDecay_coeff.summable_norm_mul_weight_pow 1).mul_left
          (2 * Real.pi)).mul_left (|t.1| + |t.2|))).trans_eq ?_
      rw [tsum_mul_left, tsum_mul_left, ← seminorm_apply]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ norm_cstarCesaroMean_sub_le_of_gaugeLipschitz N hlip) ?_)
    simpa using (tendsto_integral_fejerScalar_mul_abs.const_mul 2).mul_const K
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 denseRange_toCStarSubalgebra T (ε / 3) (by linarith)
  filter_upwards [(hsmooth a).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε / 3 by linarith))] with N hN
  have h1 : dist (cstarCesaroMean θ N T) (cstarCesaroMean θ N (toCStarSubalgebra θ a)) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (norm_cstarCesaroMean_apply_le N _).trans_lt (by rwa [← dist_eq_norm])
  linarith [dist_triangle4 (cstarCesaroMean θ N T) (cstarCesaroMean θ N (toCStarSubalgebra θ a))
    (toCStarSubalgebra θ a) T, dist_comm (toCStarSubalgebra θ a) T, h1, Metric.mem_ball.1 hN, ha]

/-- **Fejér total boundedness**: any subset `S : Set (cstarSubalgebra θ)` of centered elements
(`vacuumState θ T = 0`) satisfying the uniform gauge-Lipschitz bound
`‖(gaugeUnitary t).conjStarAlgEquiv T - T‖ ≤ |t.1| + |t.2|` is operator-norm totally bounded in
`cstarSubalgebra θ`. -/
theorem totallyBounded_of_vacuumState_eq_zero_of_norm_conjStarAlgEquiv_sub_le
    {S : Set (cstarSubalgebra θ)}
    (hS : ∀ T ∈ S, vacuumState θ T = 0 ∧ ∀ t : ℝ × ℝ,
        ‖(gaugeUnitary t).conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
          (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ |t.1| + |t.2|) :
    TotallyBounded S := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦
      2 * (∫ s in (-1 / 2 : ℝ)..(1 / 2), fejerScalar (N + 1) s * |s|) * 1) atTop (𝓝 0) := by
    simpa using tendsto_integral_fejerScalar_mul_abs.const_mul 2
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  let V := finiteFourierSubmodule θ N
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hK : IsCompact ((fun v : V ↦ (v : cstarSubalgebra θ)) ''
      Metric.closedBall (0 : V) (1 / 2)) :=
    (isCompact_closedBall (0 : V) (1 / 2)).image continuous_subtype_val
  have hsub : cstarCesaroMean θ N '' S ⊆
      (fun v : V ↦ (v : cstarSubalgebra θ)) '' Metric.closedBall (0 : V) (1 / 2) := by
    rintro _ ⟨T, hTS, rfl⟩; obtain ⟨hvac, hlip⟩ := hS T hTS
    have hnorm_T : ‖T‖ ≤ 1 / 2 := by
      have hbound := norm_sub_vacuumState_smul_one_le (T := T) (C := 1) fun t ↦ by
        simpa only [mul_one] using hlip t
      rwa [hvac, zero_smul ℂ (1 : cstarSubalgebra θ), sub_zero, mul_one] at hbound
    refine ⟨⟨cstarCesaroMean θ N T, cstarCesaroMean_mem_finiteFourierSubmodule N T⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_cstarCesaroMean_apply_le N T).trans hnorm_T
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.1 (hK.totallyBounded.subset hsub) (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun T hTS ↦ ?_⟩
  obtain ⟨y, hyt, hy_dist⟩ : ∃ y ∈ t, dist (cstarCesaroMean θ N T) y < ε / 2 := by
    simpa [Set.mem_iUnion] using ht_cov (Set.mem_image_of_mem _ hTS)
  have herr : dist (cstarCesaroMean θ N T) T < ε / 2 := by
    rw [dist_eq_norm]
    exact (norm_cstarCesaroMean_sub_le_of_gaugeLipschitz N (C := 1) fun s ↦ by
      simpa only [mul_one] using (hS T hTS).2 s).trans_lt hN
  refine Set.mem_iUnion₂.2 ⟨y, hyt, Metric.mem_ball.2 ?_⟩
  linarith [dist_triangle T (cstarCesaroMean θ N T) y, dist_comm T (cstarCesaroMean θ N T)]

end Fejer

/-! ### 2. Non-Vacuity Witnesses: $\theta = 0$ Commutativity vs $\theta = 1/2$ Noncommutativity -/

section NonVacuity

/-- At `θ = 0`, multiplication in `SmoothNoncommutativeTorus 0` is commutative. -/
theorem mul_comm_zero (a b : SmoothNoncommutativeTorus 0) : a * b = b * a := by
  ext x; rw [coeff_mul, coeff_mul, ← (Equiv.subLeft x).tsum_eq]
  exact tsum_congr fun _ ↦ by simp [Equiv.subLeft_apply, twist_apply, mul_comm]

/-- `SmoothNoncommutativeTorus 0` is a commutative algebra. -/
instance instIsMulCommutativeZero : IsMulCommutative (SmoothNoncommutativeTorus 0) :=
  ⟨⟨mul_comm_zero⟩⟩

/-- At `θ = 0`, the $C^*$-completion `cstarSubalgebra 0` is commutative. -/
instance instIsMulCommutativeCStarSubalgebraZero : IsMulCommutative (cstarSubalgebra 0) := by
  have : IsMulCommutative (leftRegularRep 0).range := ⟨⟨by
      rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      exact Subtype.ext (by
        change leftRegularRep 0 a * leftRegularRep 0 b = leftRegularRep 0 b * leftRegularRep 0 a
        rw [← map_mul, ← map_mul, mul_comm_zero])⟩⟩
  rw [cstarSubalgebra_def]; infer_instance

/-- Explicit commutativity law `S * T = T * S` in `cstarSubalgebra 0`. -/
theorem mul_comm_cstarSubalgebra_zero (S T : cstarSubalgebra 0) : S * T = T * S :=
  instIsMulCommutativeCStarSubalgebraZero.is_comm.comm S T

/-- At `θ = 1 / 2`, the unitary generators in `cstarSubalgebra (1 / 2)` anti-commute, witnessing
noncommutativity of $A_{1/2}$. -/
theorem exists_mul_ne_mul_cstarSubalgebra_half :
    ∃ S T : cstarSubalgebra (1 / 2), S * T ≠ T * S := by
  refine ⟨toCStarSubalgebra (1 / 2) (U₂ (1 / 2)), toCStarSubalgebra (1 / 2) (U₁ (1 / 2)), ?_⟩
  intro h
  have hsmooth := toCStarSubalgebra_injective (by simpa only [← map_mul] using h)
  have hrel := U₂_mul_U₁ (θ := (1 / 2 : ℝ))
  have hexp : (𝐞 (1 / 2 : ℝ) : ℂ) = -1 := by
    rw [Real.fourierChar_apply,
      show (↑(2 * Real.pi * (1 / 2 : ℝ)) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [hsmooth, hexp] at hrel
  have h11 := congrArg (fun x : SmoothNoncommutativeTorus (1 / 2) ↦ x.coeff (1, 1)) hrel
  rw [show ((U₁ (1 / 2) : SmoothNoncommutativeTorus (1 / 2)) *
      (U₂ (1 / 2) : SmoothNoncommutativeTorus (1 / 2))) = single (1, 1) 1 by
    simpa using U₁_zpow_mul_U₂_zpow (θ := (1 / 2 : ℝ)) 1 1] at h11
  simp only [coeff_single, Pi.single_eq_same, neg_smul, one_smul, coeff_neg, Pi.neg_apply] at h11
  exact (by norm_num : (1 : ℂ) ≠ -1) h11

/-- `cstarSubalgebra (1 / 2)` is not multiplicatively commutative. -/
theorem not_isMulCommutative_cstarSubalgebra_half :
    ¬ IsMulCommutative (cstarSubalgebra (1 / 2)) := fun h ↦
  let ⟨S, T, hne⟩ := exists_mul_ne_mul_cstarSubalgebra_half
  hne (h.is_comm.comm S T)

/-- Non-vacuity witness for `totallyBounded_of_vacuumState_eq_zero_of_norm_conjStarAlgEquiv_sub_le`
and `norm_sub_vacuumState_smul_one_le`: for every `θ : ℝ`, `(2 * π)⁻¹ • toCStarSubalgebra θ (U₁ θ)`
is a nonzero centered element satisfying the unit gauge-Lipschitz bound. -/
theorem exists_ne_zero_vacuumState_eq_zero_and_gaugeLipschitz (θ : ℝ) :
    ∃ T : cstarSubalgebra θ, T ≠ 0 ∧ vacuumState θ T = 0 ∧ ∀ t : ℝ × ℝ,
        ‖(gaugeUnitary t).conjStarAlgEquiv (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
          (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ |t.1| + |t.2| := by
  let c₀ : ℂ := (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  let a : SmoothNoncommutativeTorus θ := single (1, 0) c₀
  refine ⟨toCStarSubalgebra θ a, ?_, by rw [vacuumState_toCStarSubalgebra]; simp [a], fun t ↦ ?_⟩
  · intro h0
    have hcoeff := congrArg (fun b : SmoothNoncommutativeTorus θ ↦ b.coeff (1, 0))
      (toCStarSubalgebra_injective (h0.trans (map_zero _).symm))
    simp [a, c₀, Real.pi_ne_zero] at hcoeff
  · rw [← coe_cstarGaugeAut_apply]
    change ‖cstarGaugeAut θ t (toCStarSubalgebra θ a) - toCStarSubalgebra θ a‖ ≤ |t.1| + |t.2|
    rw [cstarGaugeAut_toCStarSubalgebra, gaugeTranslate_single, ← map_sub, norm_toCStarSubalgebra]
    have hsub : (single (1, 0) ((𝐞 (t.1 * ((1 : ℤ) : ℝ) + t.2 * ((0 : ℤ) : ℝ)) : ℂ) * c₀) :
        SmoothNoncommutativeTorus θ) - single (1, 0) c₀ =
        single (1, 0) (((𝐞 t.1 : ℂ) - 1) * c₀) := by
      ext y; rcases eq_or_ne y (1, 0) with rfl | hy <;> simp [sub_mul, *]
    rw [hsub, cstarNorm_single, norm_mul, show ‖c₀‖ = (2 * Real.pi)⁻¹ by
      dsimp [c₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    exact (mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_le t.1) (by positivity)).trans
      (by rw [show 2 * Real.pi * |t.1| * (2 * Real.pi)⁻¹ = |t.1| by field_simp [Real.pi_ne_zero]]
          exact le_add_of_nonneg_right (abs_nonneg t.2))

end NonVacuity

end TauCeti.SmoothNoncommutativeTorus
