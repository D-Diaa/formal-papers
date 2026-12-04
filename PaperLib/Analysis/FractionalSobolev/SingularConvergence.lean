module

public import PaperLib.Analysis.FractionalSobolev.SingularWeighted

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Power-Difference Superposition Continuity and Singular Weighted Convergence

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E` and
fractional order `s`, this module establishes the strong `L^m` superposition continuity, weak
sequential continuity of singular power integrals, and weighted `L^m` convergence under uniform
essential bounds on `PaperLib.RealFracSobolev E s`:

1. **Power-difference `L^m` superposition continuity**:
   strong `L^{p m}(μ)` convergence implies `L^m(μ)` convergence of `|u_n| ^ p - |u₀| ^ p` for
   `1 ≤ p` and `1 ≤ m` (`tendsto_eLpNorm_abs_rpow_sub_zero`), specialized to subcritical
   (`2 * s < N`, `tendsto_eLpNorm_abs_rpow_sub_zero_of_strong`) and multi-exponent
   (`tendsto_eLpNorm_abs_rpow_sub_zero_of_forall_ge_two`) regimes.
2. **Singular integral bounds and weak sequential continuity**:
   for `0 < s`, `2 * s < N`, `0 < b`, and `2 ≤ p < (2 * N - 2 * b) / (N - 2 * s)`, every
   `u : RealFracSobolev E s` has integrable singular power `‖x‖ ^ (-b) * |u x| ^ p` bounded by
   `C * ‖u‖ ^ p`, and weak convergence `u_n ⇀ u₀` in `RealFracSobolev E s` implies
   `∫ x, ‖x‖ ^ (-b) * |u_n x| ^ p → ∫ x, ‖x‖ ^ (-b) * |u₀ x| ^ p`.
3. **Weighted `L^m(E)` convergence under uniform essential bounds and resolvent exponents**:
   strong `H^s` convergence under a uniform essential bound `|w_n x| ≤ M` and scalar convergence
   `a_n → a₀` implies `L^m(E)` convergence of `a_n * ‖x‖ ^ (-b) * |w_n x| ^ r` whenever
   `1 ≤ m < N / b` and `2 * N / (N * r + 2 * b) < m`, together with existence of Hölder-conjugate
   resolvent exponents `(m, q)` for `0 < b < 2 * s < N`.

## Main declarations

* `TauCeti.RealFracSobolev.tendsto_eLpNorm_abs_rpow_sub_zero`,
  `TauCeti.RealFracSobolev.massCriticalSingularExp_bounds`,
  `TauCeti.RealFracSobolev.tendsto_eLpNorm_abs_rpow_sub_zero_of_strong`,
  `TauCeti.RealFracSobolev.tendsto_eLpNorm_abs_rpow_sub_zero_of_forall_ge_two`:
  `L^m` superposition continuity for `|u| ^ p` and fractional Sobolev specializations.
* `TauCeti.RealFracSobolev.exists_integral_norm_neg_rpow_mul_abs_rpow_le`,
  `TauCeti.RealFracSobolev.integrable_norm_neg_rpow_mul_abs_rpow`,
  `TauCeti.RealFracSobolev.tendsto_integral_norm_neg_rpow_mul_abs_rpow_of_weak`:
  uniform singular integral bound, integrability, and weak sequential continuity on `H^s(E)`.
* `TauCeti.RealFracSobolev.tendsto_eLpNorm_smul_norm_neg_rpow_mul_abs_rpow`,
  `TauCeti.RealFracSobolev.exists_resolvent_holderConjugate_exponents`:
  weighted `L^m(E)` convergence under uniform essential bounds and Hölder-conjugate resolvent
  exponent existence.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Power-Difference `L^m` Continuity and Weak Sequential Continuity of Singular Energy -/

section SingularWeightedConvergence

/-- Elementary mean-value bound `|x ^ p - y ^ p| ≤ p * |x - y| * (x + y) ^ (p - 1)` for `x, y ≥ 0`
and `1 ≤ p`. -/
private lemma abs_rpow_sub_rpow_le_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    |x ^ p - y ^ p| ≤ p * |x - y| * (x + y) ^ (p - 1) := by
  have hp0 : 0 ≤ p := by linarith
  have hsub : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ ↦ t ^ p)
    (f' := fun t : ℝ ↦ p * t ^ (p - 1)) (s := Icc (min x y) (max x y))
    (C := p * (x + y) ^ (p - 1))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := le_trans (le_min hx hy) ht.1
      have htle : t ≤ x + y := ht.2.trans (max_le (le_add_of_nonneg_right hy)
        (le_add_of_nonneg_left hx))
      rw [Real.norm_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg ht0 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 htle hsub) hp0)
    (convex_Icc _ _) ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  simp only [Real.norm_eq_abs] at hmvt
  rw [abs_sub_comm y x, abs_sub_comm (y ^ p) (x ^ p)] at hmvt
  linarith

/-- **General `L^m` superposition continuity for `|u| ^ p`** (`1 ≤ p`, `1 ≤ m`): on any measure
space `(α, μ)`, if `u n → u₀` in `L^{p m}(μ)` (`eLpNorm (u n - u₀) (ofReal (p * m)) μ → 0`) and
`u₀ ∈ L^{p m}(μ)`, then `|u n| ^ p - |u₀| ^ p → 0` in `L^m(μ)`. -/
theorem tendsto_eLpNorm_abs_rpow_sub_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p m : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    {u : ℕ → α → ℝ} {u₀ : α → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hu₀ : MemLp u₀ (ENNReal.ofReal (p * m)) μ)
    (htend : Tendsto (fun n ↦ eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) μ)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ |u n x| ^ p - |u₀ x| ^ p) (ENNReal.ofReal m) μ)
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hm_pos : 0 < m := by linarith
  have hpm_pos : 0 < p * m := mul_pos hp_pos hm_pos
  have hpm_ge1 : 1 ≤ ENNReal.ofReal (p * m) :=
    ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le hp hm)
  rcases hp.eq_or_lt with rfl | hp_gt1
  · have hcongr : ∀ n, eLpNorm (fun x ↦ |u n x| ^ (1 : ℝ) - |u₀ x| ^ (1 : ℝ)) (ENNReal.ofReal m) μ ≤
        eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (1 * m)) μ := fun n ↦ by
      rw [one_mul]
      refine eLpNorm_mono_ae (((hu_meas n).norm.aemeasurable.pow_const 1).aestronglyMeasurable.sub
        (hu₀.aestronglyMeasurable.norm.aemeasurable.pow_const 1).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      simp only [Real.rpow_one, Real.norm_eq_abs]
      exact abs_abs_sub_abs_le_abs_sub (u n x) (u₀ x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) hcongr
  · have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt1
    set q₁ : ℝ := p * m
    set q₂ : ℝ := p * m / (p - 1)
    have hq₂_pos : 0 < q₂ := by positivity
    have htriple : ENNReal.HolderTriple (ENNReal.ofReal q₁) (ENNReal.ofReal q₂)
        (ENNReal.ofReal m) := by
      refine ⟨?_⟩
      rw [← ENNReal.ofReal_inv_of_pos hpm_pos, ← ENNReal.ofReal_inv_of_pos hq₂_pos,
        ← ENNReal.ofReal_inv_of_pos hm_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpm_pos.le) (inv_nonneg.mpr hq₂_pos.le)]
      congr 1; dsimp [q₁, q₂]; field_simp [hp_pos.ne', hm_pos.ne', hp1_pos.ne']; ring
    have hbound_n : ∀ n,
        eLpNorm (fun x ↦ |u n x| ^ p - |u₀ x| ^ p) (ENNReal.ofReal m) μ ≤
          ENNReal.ofReal p * eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) μ *
            (eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) μ +
              2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ) ^ (p - 1) := fun n ↦ by
      set d : α → ℝ := fun x ↦ u n x - u₀ x
      set s : α → ℝ := fun x ↦ |u n x| + |u₀ x|
      have hd_meas : AEStronglyMeasurable d μ := (hu_meas n).sub hu₀.aestronglyMeasurable
      have hs_meas : AEStronglyMeasurable s μ :=
        (hu_meas n).norm.add hu₀.aestronglyMeasurable.norm
      have hs_pow_meas : AEStronglyMeasurable (fun x ↦ (s x) ^ (p - 1)) μ :=
        (hs_meas.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
      have hf_meas : AEStronglyMeasurable (fun x ↦ |u n x| ^ p - |u₀ x| ^ p) μ :=
        ((hu_meas n).norm.aemeasurable.pow_const p).aestronglyMeasurable.sub
          (hu₀.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
      have hpt : ∀ x, ‖|u n x| ^ p - |u₀ x| ^ p‖ ≤ ‖p * d x * (s x) ^ (p - 1)‖ := fun x ↦ by
        have h1 := abs_rpow_sub_rpow_le_add_rpow (abs_nonneg (u n x)) (abs_nonneg (u₀ x)) hp
        have h2 : |(|u n x| - |u₀ x|)| ≤ |d x| := abs_abs_sub_abs_le_abs_sub (u n x) (u₀ x)
        have hs_nn : 0 ≤ (s x) ^ (p - 1) :=
          Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp_pos,
          abs_of_nonneg hs_nn]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 hp_pos.le) hs_nn)
      have hdom := eLpNorm_mono_ae (p := ENNReal.ofReal m) hf_meas (.of_forall hpt)
      have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ)
        (p := ENNReal.ofReal q₁) (q := ENNReal.ofReal q₂) (r := ENNReal.ofReal m)
        (fun a b : ℝ ↦ p * a * b) (Real.toNNReal p) (by fun_prop)
        hd_meas hs_pow_meas
        (.of_forall fun x ↦ by
          rw [Real.coe_toNNReal p hp_pos.le, norm_mul, norm_mul,
            Real.norm_of_nonneg hp_pos.le])
      have hp_enn : ((Real.toNNReal p : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal p := rfl
      rw [hp_enn] at hhold
      have hs_pow_norm : eLpNorm (fun x ↦ (s x) ^ (p - 1)) (ENNReal.ofReal q₂) μ =
          eLpNorm s (ENNReal.ofReal (p * m)) μ ^ (p - 1) := by
        have hq₂_0 : ENNReal.ofReal q₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hq₂_pos).ne'
        have hpm_0 : ENNReal.ofReal (p * m) ≠ 0 := (ENNReal.ofReal_pos.mpr hpm_pos).ne'
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₂_0 ENNReal.ofReal_ne_top hs_pow_meas,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hpm_0 ENNReal.ofReal_ne_top hs_meas,
          ENNReal.toReal_ofReal hq₂_pos.le, ENNReal.toReal_ofReal hpm_pos.le,
          ← ENNReal.rpow_mul, show 1 / (p * m) * (p - 1) = 1 / q₂ by
            dsimp [q₂]; field_simp [hp_pos.ne', hm_pos.ne', hp1_pos.ne']]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        have hs_nn : 0 ≤ s x := add_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hs_nn _), Real.eNorm_eq_ofReal hs_nn,
          ← ENNReal.ofReal_rpow_of_nonneg hs_nn hp1_pos.le, ← ENNReal.rpow_mul]
        congr 1; change (p - 1) * (p * m / (p - 1)) = p * m; field_simp [hp1_pos.ne']
      have hs_tri : eLpNorm s (ENNReal.ofReal (p * m)) μ ≤
          eLpNorm d (ENNReal.ofReal (p * m)) μ + 2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ := by
        have hpt_s : ∀ x, ‖s x‖ ≤ ‖|d x| + (|u₀ x| + |u₀ x|)‖ := fun x ↦ by
          have hs_nn : 0 ≤ s x := add_nonneg (abs_nonneg _) (abs_nonneg _)
          rw [Real.norm_of_nonneg hs_nn, Real.norm_of_nonneg (by positivity)]
          dsimp [s, d]
          have : |u n x| ≤ |u n x - u₀ x| + |u₀ x| := by
            simpa using abs_add_le (u n x - u₀ x) (u₀ x)
          linarith
        have hd_abs : eLpNorm (fun x ↦ |d x|) (ENNReal.ofReal (p * m)) μ =
            eLpNorm d (ENNReal.ofReal (p * m)) μ :=
          eLpNorm_congr_eNorm_ae hd_meas.norm hd_meas (.of_forall fun _ ↦ by simp)
        have hu₀_abs : eLpNorm (fun x ↦ |u₀ x|) (ENNReal.ofReal (p * m)) μ =
            eLpNorm u₀ (ENNReal.ofReal (p * m)) μ :=
          eLpNorm_congr_eNorm_ae hu₀.aestronglyMeasurable.norm hu₀.aestronglyMeasurable
            (.of_forall fun _ ↦ by simp)
        calc eLpNorm s (ENNReal.ofReal (p * m)) μ
            ≤ eLpNorm ((fun x ↦ |d x|) + ((fun x ↦ |u₀ x|) + fun x ↦ |u₀ x|))
                (ENNReal.ofReal (p * m)) μ :=
              eLpNorm_mono_ae hs_meas (.of_forall hpt_s)
          _ ≤ eLpNorm (fun x ↦ |d x|) (ENNReal.ofReal (p * m)) μ +
                eLpNorm ((fun x ↦ |u₀ x|) + fun x ↦ |u₀ x|) (ENNReal.ofReal (p * m)) μ :=
              eLpNorm_add_le hpm_ge1
          _ ≤ eLpNorm d (ENNReal.ofReal (p * m)) μ +
                (eLpNorm (fun x ↦ |u₀ x|) (ENNReal.ofReal (p * m)) μ +
                  eLpNorm (fun x ↦ |u₀ x|) (ENNReal.ofReal (p * m)) μ) := by
              rw [hd_abs]; exact add_le_add_right (eLpNorm_add_le hpm_ge1) _
          _ = eLpNorm d (ENNReal.ofReal (p * m)) μ + 2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ := by
              rw [hu₀_abs, two_mul]
      calc eLpNorm (fun x ↦ |u n x| ^ p - |u₀ x| ^ p) (ENNReal.ofReal m) μ
          ≤ ENNReal.ofReal p * eLpNorm d (ENNReal.ofReal q₁) μ *
              eLpNorm (fun x ↦ (s x) ^ (p - 1)) (ENNReal.ofReal q₂) μ := hdom.trans hhold
        _ = ENNReal.ofReal p * eLpNorm d (ENNReal.ofReal (p * m)) μ *
              eLpNorm s (ENNReal.ofReal (p * m)) μ ^ (p - 1) := by
            rw [hs_pow_norm]
        _ ≤ ENNReal.ofReal p * eLpNorm d (ENNReal.ofReal (p * m)) μ *
              (eLpNorm d (ENNReal.ofReal (p * m)) μ +
                2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ) ^ (p - 1) :=
            mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hs_tri hp1_pos.le) zero_le
    have hu₀_ne : eLpNorm u₀ (ENNReal.ofReal (p * m)) μ ≠ ∞ := hu₀.eLpNorm_ne_top
    have hsum_ne : 0 + 2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ ≠ ∞ := by
      rw [zero_add]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hu₀_ne
    have hpow_ne : (0 + 2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ) ^ (p - 1) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp1_pos.le hsum_ne
    have hrhs_tend : Tendsto (fun n ↦
        ENNReal.ofReal p * eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) μ *
          (eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) μ +
            2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ) ^ (p - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ENNReal.ofReal p *
          eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) μ) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul htend (Or.inr ENNReal.ofReal_ne_top)
      have h2 : Tendsto (fun n ↦
          (eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) μ +
            2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ) ^ (p - 1))
          atTop (𝓝 ((0 + 2 * eLpNorm u₀ (ENNReal.ofReal (p * m)) μ) ^ (p - 1))) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp
          (htend.add tendsto_const_nhds)
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul h1 (Or.inr hpow_ne) h2 (Or.inr ENNReal.zero_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun _ ↦ zero_le) hbound_n

/-- Explicit verification that the mass-critical singular exponent
`p = 2 + 2 * (2 * s - b) / dim E` lies strictly inside `(2, (2 * dim E - 2 * b) / (dim E - 2 * s))`
whenever `0 < s`, `2 * s < dim E`, and `b < 2 * s`. -/
theorem massCriticalSingularExp_bounds {E : Type*} [AddCommGroup E] [Module ℝ E] {s b : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hbs : b < 2 * s) :
    2 < 2 + 2 * (2 * s - b) / (Module.finrank ℝ E : ℝ) ∧
      2 + 2 * (2 * s - b) / (Module.finrank ℝ E : ℝ) <
        (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have h2sb : 0 < 2 * s - b := sub_pos.mpr hbs
  refine ⟨by linarith [div_pos (mul_pos zero_lt_two h2sb) hN_pos], ?_⟩
  rw [lt_div_iff₀ hsub_pos]
  have hcalc : (2 + 2 * (2 * s - b) / N) * (N - 2 * s) =
      (2 * N - 2 * b) - 4 * s * (2 * s - b) / N := by
    field_simp [hN_pos.ne']; ring
  rw [hcalc]
  linarith [div_pos (by positivity : 0 < 4 * s * (2 * s - b)) hN_pos]

/-- Sublinear Hölder superposition bound (`0 < r ≤ 1`): for measurable functions `f, g : α → ℝ`
and `0 < q`, `eLpNorm (|f| ^ r - |g| ^ r) (ofReal q) μ ≤ eLpNorm (f - g) (ofReal (r * q)) μ ^ r`. -/
private lemma eLpNorm_abs_rpow_sub_le_of_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {r q : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hq0 : 0 < q) :
    eLpNorm (fun x : α ↦ |f x| ^ r - |g x| ^ r) (ENNReal.ofReal q) μ ≤
      eLpNorm (fun x : α ↦ f x - g x) (ENNReal.ofReal (r * q)) μ ^ r := by
  have hdiff_m : AEStronglyMeasurable (fun x : α ↦ f x - g x) μ := hf.sub hg
  have hg_m : AEStronglyMeasurable (fun x : α ↦ |f x| ^ r - |g x| ^ r) μ :=
    ((hf.norm.aemeasurable.pow_const r).aestronglyMeasurable).sub
      ((hg.norm.aemeasurable.pow_const r).aestronglyMeasurable)
  have hd_m : AEStronglyMeasurable (fun x : α ↦ |f x - g x| ^ r) μ :=
    (hdiff_m.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hpt : ∀ x, ‖|f x| ^ r - |g x| ^ r‖ ≤ ‖|f x - g x| ^ r‖ := fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact (Real.abs_rpow_sub_rpow_le (abs_nonneg _) (abs_nonneg _) hr0.le hr1).trans
      (Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) hr0.le)
  have hrq_pos : 0 < r * q := mul_pos hr0 hq0
  have hpow_eq : eLpNorm (fun x : α ↦ |f x - g x| ^ r) (ENNReal.ofReal q) μ =
      eLpNorm (fun x : α ↦ f x - g x) (ENNReal.ofReal (r * q)) μ ^ r := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hd_m,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hrq_pos).ne'
        ENNReal.ofReal_ne_top hdiff_m,
      ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hrq_pos.le,
      ← ENNReal.rpow_mul, show 1 / (r * q) * r = 1 / q by field_simp [hr0.ne', hq0.ne']]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
      ← Real.eNorm_eq_ofReal_abs, ← ENNReal.rpow_mul]
  exact (eLpNorm_mono_ae hg_m (.of_forall hpt)).trans hpow_eq.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Subcritical `H^s` specialization of `tendsto_eLpNorm_abs_rpow_sub_zero`: when `0 < s`,
`2 * s < dim E`, `b < 2 * s`, `p = 2 + 2 * (2 * s - b) / N`, and
`1 ≤ m ≤ N ^ 2 / ((N - 2 * s) * (N + 2 * s - b))`, strong convergence `u n → u₀` in
`RealFracSobolev E s` implies `|u n| ^ p - |u₀| ^ p → 0` in `L^m(Ω)`. -/
theorem tendsto_eLpNorm_abs_rpow_sub_zero_of_strong {s b m : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hbs : b < 2 * s)
    (hm1 : 1 ≤ m)
    (hm_top : m ≤ (Module.finrank ℝ E : ℝ) ^ 2 /
      (((Module.finrank ℝ E : ℝ) - 2 * s) * ((Module.finrank ℝ E : ℝ) + 2 * s - b)))
    (Ω : Set E) {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hstrong : Tendsto u atTop (𝓝 u₀)) :
    let p := 2 + 2 * (2 * s - b) / (Module.finrank ℝ E : ℝ)
    Tendsto (fun n ↦ eLpNorm (fun x : E ↦ |u n x| ^ p - |u₀ x| ^ p) (ENNReal.ofReal m)
      (volume.restrict Ω)) atTop (𝓝 0) := by
  intro p
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hp_gt2 : 2 < p := (massCriticalSingularExp_bounds (E := E) hs hN hbs).1
  have hpm_ge2 : 2 ≤ p * m := by nlinarith
  have hpm_le_crit : p * m ≤ critExp E s := by
    have hnb_ne : N + 2 * s - b ≠ 0 := by linarith
    have hp_eq : p = 2 * (N + 2 * s - b) / N := by
      change 2 + 2 * (2 * s - b) / N = 2 * (N + 2 * s - b) / N
      field_simp [hN_pos.ne']
      ring
    calc p * m ≤ p * (N ^ 2 / ((N - 2 * s) * (N + 2 * s - b))) :=
          mul_le_mul_of_nonneg_left hm_top (by linarith)
      _ = critExp E s := by
          rw [hp_eq, critExp_def]
          change 2 * (N + 2 * s - b) / N * (N ^ 2 / ((N - 2 * s) * (N + 2 * s - b))) =
            2 * N / (N - 2 * s)
          field_simp [hN_pos.ne', hsub_pos.ne', hnb_ne]
  obtain ⟨C_sub, hC_sub_pos, hC_sub⟩ :=
    exists_eLpNorm_le_mul_norm (E := E) hs hN hpm_ge2 hpm_le_crit
  have hu₀_mem : MemLp (u₀ : E → ℝ) (ENNReal.ofReal (p * m)) (volume.restrict Ω) :=
    (memLp_of_le_critExp hs hN hpm_ge2 hpm_le_crit u₀).restrict Ω
  refine tendsto_eLpNorm_abs_rpow_sub_zero (by linarith) hm1
    (fun n ↦ (Lp.aestronglyMeasurable (u n).toLp).restrict) hu₀_mem ?_
  have hle : ∀ n, eLpNorm (fun x : E ↦ u n x - u₀ x) (ENNReal.ofReal (p * m)) (volume.restrict Ω) ≤
      ENNReal.ofReal C_sub * ENNReal.ofReal ‖u n - u₀‖ := fun n ↦ by
    have hae : (fun x : E ↦ u n x - u₀ x) =ᵐ[volume.restrict Ω] ((u n - u₀).toLp : E → ℝ) :=
      EventuallyEq.symm (ae_restrict_of_ae (toLp_sub (u n) u₀ ▸ Lp.coeFn_sub (u n).toLp u₀.toLp))
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC_sub (u n - u₀))
  have hrhs : Tendsto (fun n ↦ ENNReal.ofReal C_sub * ENNReal.ofReal ‖u n - u₀‖)
      atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun n ↦ ‖u n - u₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hstrong
    have hof : Tendsto (fun n ↦ ENNReal.ofReal ‖u n - u₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hof (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hle

/-- Critical/supercritical (`dim E ≤ 2 * s`) or multi-exponent specialization of
`tendsto_eLpNorm_abs_rpow_sub_zero`: if `2 ≤ p`, `1 ≤ m`, and `u n → u₀` in `L^q(Ω)` for every
`q ≥ 2`, then `|u n| ^ p - |u₀| ^ p → 0` in `L^m(Ω)`. -/
theorem tendsto_eLpNorm_abs_rpow_sub_zero_of_forall_ge_two {p m : ℝ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    {Ω : Set E} {u : ℕ → E → ℝ} {u₀ : E → ℝ}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict Ω))
    (hu₀ : ∀ q : ℝ, 2 ≤ q → MemLp u₀ (ENNReal.ofReal q) (volume.restrict Ω))
    (htend : ∀ q : ℝ, 2 ≤ q → Tendsto
      (fun n ↦ eLpNorm (fun x ↦ u n x - u₀ x) (ENNReal.ofReal q) (volume.restrict Ω))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ |u n x| ^ p - |u₀ x| ^ p) (ENNReal.ofReal m)
      (volume.restrict Ω)) atTop (𝓝 0) :=
  tendsto_eLpNorm_abs_rpow_sub_zero (by linarith) hm hu_meas
    (hu₀ (p * m) (by nlinarith)) (htend (p * m) (by nlinarith))

/-- **Singular integral finiteness and uniform Sobolev bound**:
for `0 < s`, `2 * s < dim E`, `0 < b`, and `2 ≤ p < (2 * N - 2 * b) / (N - 2 * s)` (which
automatically forces `b < 2 * s`), there exists `C > 0` such that every `u : RealFracSobolev E s`
satisfies `Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ p) volume` and
`∫ x : E, ‖x‖ ^ (-b) * |u x| ^ p ≤ C * ‖u‖ ^ p`. -/
theorem exists_integral_norm_neg_rpow_mul_abs_rpow_le {s b p : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hp2 : 2 ≤ p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : RealFracSobolev E s,
      Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ p) volume ∧
      (∫ x : E, ‖x‖ ^ (-b) * |u x| ^ p) ≤ C * ‖u‖ ^ p := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hp_pos : 0 < p := by linarith
  have hm_low : 2 * N / (N * p + 2 * b) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hm_high : 1 < critExp E s * N / (N * p + critExp E s * b) := by
    have hcrit_pos : 0 < critExp E s := critExp_pos hs hN
    rw [one_lt_div (by positivity)]
    have h1 : p * (N - 2 * s) < 2 * N - 2 * b := (lt_div_iff₀ hsub_pos).mp hp_top
    rw [critExp_def]
    dsimp [N] at *
    field_simp [hsub_pos.ne']
    nlinarith
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_eLpNorm_abs_rpow_mul_norm_neg_rpow_le (E := E) hs hN hb0 hp_pos hm_low hm_high
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hmem1 : MemLp (fun x : E ↦ |u x| ^ p * ‖x‖ ^ (-b)) (ENNReal.ofReal 1) volume :=
    memLp_abs_rpow_mul_norm_neg_rpow hs hN hb0 hp_pos hm_low hm_high u
  rw [ENNReal.ofReal_one] at hmem1
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ p) volume := by
    simpa only [mul_comm] using memLp_one_iff_integrable.mp hmem1
  refine ⟨hint, ?_⟩
  have hbd := (hC u).2
  rw [ENNReal.ofReal_one] at hbd
  have heq : ∫ x : E, ‖x‖ ^ (-b) * |u x| ^ p =
      (eLpNorm (fun x : E ↦ |u x| ^ p * ‖x‖ ^ (-b)) 1 volume).toReal := by
    have hnn : ∀ x : E, 0 ≤ |u x| ^ p * ‖x‖ ^ (-b) := fun x ↦ by positivity
    have hint' : Integrable (fun x : E ↦ |u x| ^ p * ‖x‖ ^ (-b)) volume :=
      memLp_one_iff_integrable.mp hmem1
    rw [eLpNorm_one_eq_lintegral_eNorm hint'.aestronglyMeasurable,
      show (fun x : E ↦ ‖|u x| ^ p * ‖x‖ ^ (-b)‖ₑ) =
        fun x : E ↦ ENNReal.ofReal (|u x| ^ p * ‖x‖ ^ (-b)) from
        funext fun x ↦ Real.eNorm_eq_ofReal (hnn x),
      ← ofReal_integral_eq_lintegral_ofReal hint' (.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  exact heq.trans_le hbd

/-- **Integrability of the singular power integrand** `x ↦ ‖x‖ ^ (-b) * |u x| ^ p` on `E` for
`0 < s`, `2 * s < dim E`, `0 < b`, and `2 ≤ p < (2 * N - 2 * b) / (N - 2 * s)`. -/
theorem integrable_norm_neg_rpow_mul_abs_rpow {s b p : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hp2 : 2 ≤ p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (u : RealFracSobolev E s) :
    Integrable (fun x : E ↦ ‖x‖ ^ (-b) * |u x| ^ p) volume :=
  (exists_integral_norm_neg_rpow_mul_abs_rpow_le hs hN hb0 hp2 hp_top).choose_spec.2 u |>.1

/-- Interior ball `B(0, R)` convergence of
`∫ x in ball 0 R, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)` under weak `RealFracSobolev E s`
convergence `u n ⇀ u₀` when `0 < s`, `2 * s < dim E`, `0 < b`,
`2 ≤ p < (2 * N - 2 * b) / (N - 2 * s)`, and `q ∈ (p * N / (N - b), critExp E s)` with `m = q / p`
and conjugate `m' = m / (m - 1)` satisfying `b * m' < N`. -/
private lemma tendsto_ball_integral_norm_neg_rpow_mul_abs_rpow_sub_of_weak {s b p q R : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hp2 : 2 ≤ p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    (hq_gt_p : p < q) (hq_lt : q < critExp E s)
    (hbm'_lt_N : b * ((q / p) / (q / p - 1)) < Module.finrank ℝ E)
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x in ball (0 : E) R,
      ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)) atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hq_ge2 : 2 ≤ q := hp2.trans hq_gt_p.le
  have hq_pos : 0 < q := by linarith
  set m : ℝ := q / p
  have hm_gt1 : 1 < m := (one_lt_div hp_pos).mpr hq_gt_p
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt1
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt1
  set m' : ℝ := m / (m - 1)
  have hm'_pos : 0 < m' := div_pos hm_pos hm1_pos
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal m') (ENNReal.ofReal m) 1 := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hm'_pos, ← ENNReal.ofReal_inv_of_pos hm_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hm'_pos.le) (inv_nonneg.mpr hm_pos.le),
      inv_one, ← ENNReal.ofReal_one]
    congr 1; dsimp [m']; field_simp [hm_pos.ne', hm1_pos.ne']; ring
  have hint_q := tendsto_setIntegral_abs_sub_rpow_zero_of_weak hs hN hq_ge2 hq_lt R hweak
  have heLp_q : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ u n x - u₀ x) (ENNReal.ofReal (p * m))
      (volume.restrict (ball (0 : E) R))) atTop (𝓝 0) := by
    have hpm_eq : p * m = q := by dsimp [m]; field_simp [hp_pos.ne']
    rw [hpm_eq]
    have h1 : ∀ n, eLpNorm (fun x : E ↦ u n x - u₀ x) (ENNReal.ofReal q)
        (volume.restrict (ball (0 : E) R)) =
        ENNReal.ofReal (∫ x in ball (0 : E) R, |u n x - u₀ x| ^ q) ^ (1 / q) := fun n ↦ by
      have hd_mem : MemLp (fun x : E ↦ u n x - u₀ x) (ENNReal.ofReal q)
          (volume.restrict (ball (0 : E) R)) :=
        ((memLp_of_le_critExp hs hN hq_ge2 hq_lt.le (u n - u₀)).restrict _).ae_eq
          (ae_restrict_of_ae (toLp_sub (u n) u₀ ▸ Lp.coeFn_sub (u n).toLp u₀.toLp))
      have hd_int : Integrable (fun x : E ↦ |u n x - u₀ x| ^ q)
          (volume.restrict (ball (0 : E) R)) := by
        simpa only [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
          hd_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
          ENNReal.ofReal_ne_top hd_mem.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le]
      have hlin_q : (∫⁻ x in ball (0 : E) R, ‖u n x - u₀ x‖ₑ ^ q) =
          ENNReal.ofReal (∫ x in ball (0 : E) R, |u n x - u₀ x| ^ q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hd_int (.of_forall fun _ ↦ by positivity)]
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
      rw [hlin_q]
    simp_rw [h1]
    have hof : Tendsto (fun n ↦ ENNReal.ofReal (∫ x in ball (0 : E) R, |u n x - u₀ x| ^ q))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_q
    have h1q : 0 < 1 / q := one_div_pos.mpr hq_pos
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos h1q] using
      ((ENNReal.continuous_rpow_const (y := 1 / q)).tendsto (0 : ℝ≥0∞)).comp hof
  have hu₀_mem_pm : MemLp (u₀ : E → ℝ) (ENNReal.ofReal (p * m))
      (volume.restrict (ball (0 : E) R)) := by
    have hpm_eq : p * m = q := by dsimp [m]; field_simp [hp_pos.ne']
    rw [hpm_eq]
    exact (memLp_of_le_critExp hs hN hq_ge2 hq_lt.le u₀).restrict _
  have hpdiff := tendsto_eLpNorm_abs_rpow_sub_zero (by linarith) hm_gt1.le
    (fun n ↦ (Lp.aestronglyMeasurable (u n).toLp).restrict) hu₀_mem_pm heLp_q
  have hw_m' : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal m')
      (volume.restrict (ball (0 : E) R)) :=
    memLp_norm_neg_rpow_ball hm'_pos hbm'_lt_N
  have hprod_eLp : Tendsto (fun n ↦ eLpNorm
      (fun x : E ↦ ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)) 1
      (volume.restrict (ball (0 : E) R))) atTop (𝓝 0) := by
    have hle_n : ∀ n, eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)) 1
        (volume.restrict (ball (0 : E) R)) ≤
        eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal m')
          (volume.restrict (ball (0 : E) R)) *
        eLpNorm (fun x : E ↦ |u n x| ^ p - |u₀ x| ^ p) (ENNReal.ofReal m)
          (volume.restrict (ball (0 : E) R)) := fun n ↦ by
      have hg_meas : AEStronglyMeasurable (fun x : E ↦ |u n x| ^ p - |u₀ x| ^ p)
          (volume.restrict (ball (0 : E) R)) :=
        (((Lp.aestronglyMeasurable (u n).toLp).restrict.norm.aemeasurable.pow_const p)
          |>.aestronglyMeasurable).sub
          (((Lp.aestronglyMeasurable u₀.toLp).restrict.norm.aemeasurable.pow_const p)
            |>.aestronglyMeasurable)
      simpa only [ENNReal.coe_one, one_mul] using
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := volume.restrict (ball (0 : E) R))
          (p := ENNReal.ofReal m') (q := ENNReal.ofReal m) (r := 1)
          (· * ·) (1 : ℝ≥0) (by fun_prop) hw_m'.aestronglyMeasurable hg_meas
          (.of_forall fun _ ↦ by simp [norm_mul])
    have hrhs0 : Tendsto (fun n ↦
        eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal m')
          (volume.restrict (ball (0 : E) R)) *
        eLpNorm (fun x : E ↦ |u n x| ^ p - |u₀ x| ^ p) (ENNReal.ofReal m)
          (volume.restrict (ball (0 : E) R))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hpdiff (Or.inr hw_m'.eLpNorm_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
      (fun _ ↦ zero_le) hle_n
  have hnorm_tend : Tendsto (fun n ↦
      (eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)) 1
        (volume.restrict (ball (0 : E) R))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprod_eLp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hint_diff : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p))
      (ball (0 : E) R) volume := by
    have h1 := (integrable_norm_neg_rpow_mul_abs_rpow hs hN hb0 hp2 hp_top (u n)).integrableOn
      (s := ball (0 : E) R)
    have h2 := (integrable_norm_neg_rpow_mul_abs_rpow hs hN hb0 hp2 hp_top u₀).integrableOn
      (s := ball (0 : E) R)
    exact (h1.sub h2).congr_fun (fun x _ ↦ (mul_sub _ _ _).symm) isOpen_ball.measurableSet
  calc ‖∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)‖
      ≤ ∫ x in ball (0 : E) R, ‖‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)‖ :=
        norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)) 1
          (volume.restrict (ball (0 : E) R))).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable]
        have hlin_d : (∫⁻ x in ball (0 : E) R, ‖‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)‖ₑ) =
            ENNReal.ofReal
              (∫ x in ball (0 : E) R, ‖‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)‖) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_diff.norm
            (.of_forall fun _ ↦ norm_nonneg _)]
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
        rw [hlin_d, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- **Weak sequential continuity of the singular power integral on `RealFracSobolev E s`**:
for `0 < s`, `2 * s < dim E`, `0 < b`, and `2 ≤ p < (2 * N - 2 * b) / (N - 2 * s)` (which
forces `b < 2 * s`), if `u n ⇀ u₀` weakly in `RealFracSobolev E s`, then
`∫ x : E, ‖x‖ ^ (-b) * |u n x| ^ p → ∫ x : E, ‖x‖ ^ (-b) * |u₀ x| ^ p`. -/
theorem tendsto_integral_norm_neg_rpow_mul_abs_rpow_of_weak {s b p : ℝ}
    (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hb0 : 0 < b) (hp2 : 2 ≤ p)
    (hp_top : p < (2 * (Module.finrank ℝ E : ℝ) - 2 * b) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {u : ℕ → RealFracSobolev E s} {u₀ : RealFracSobolev E s}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, ‖x‖ ^ (-b) * |u n x| ^ p) atTop
      (𝓝 (∫ x : E, ‖x‖ ^ (-b) * |u₀ x| ^ p)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have hp_sub : p * (N - 2 * s) < 2 * N - 2 * b := (lt_div_iff₀ hsub_pos).mp hp_top
  have hbs : b < 2 * s := by nlinarith
  have hNb_pos : 0 < N - b := by linarith
  have hp_pos : 0 < p := by linarith
  -- Choose `q ∈ (p * N / (N - b), critExp E s)` so `m = q / p > N / (N - b) > 1` and its
  -- conjugate `m' = m / (m - 1)` satisfies `b * m' < N`.
  have hq_low_lt_crit : p * N / (N - b) < critExp E s := by
    rw [critExp_def, div_lt_div_iff₀ hNb_pos hsub_pos]; dsimp [N] at *; nlinarith
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between hq_low_lt_crit
  have hq_gt_p : p < q := by
    have h1 : 1 < N / (N - b) := (one_lt_div hNb_pos).mpr (by linarith)
    have : p * 1 < p * (N / (N - b)) := mul_lt_mul_of_pos_left h1 hp_pos
    linarith [mul_div_assoc p N (N - b)]
  have hbm'_lt_N : b * ((q / p) / (q / p - 1)) < N := by
    have hm1_pos : 0 < q / p - 1 := sub_pos.mpr ((one_lt_div hp_pos).mpr hq_gt_p)
    have hm_gt_Nb : N / (N - b) < q / p := by
      rw [div_lt_div_iff₀ hNb_pos hp_pos]
      have := (div_lt_iff₀ hNb_pos).mp hq_gt; linarith
    have h1 : N < (q / p) * (N - b) := (div_lt_iff₀ hNb_pos).mp hm_gt_Nb
    rw [← mul_div_assoc, div_lt_iff₀ hm1_pos]; nlinarith
  -- Uniform norm bound on `(u n)` via Banach--Steinhaus (`isBounded_range_of_toWeakSpace`),
  -- and uniform `L^p(E)` bound on `(u n)` and `u₀`.
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  set M₀ : ℝ := max (max M ‖u₀‖) 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu_norm_le : ∀ n, ‖u n‖ ≤ M₀ := fun n ↦
    (hM (u n) (mem_range_self n)).trans ((le_max_left M ‖u₀‖).trans (le_max_left _ _))
  have hu₀_norm_le : ‖u₀‖ ≤ M₀ := (le_max_right M ‖u₀‖).trans (le_max_left _ _)
  obtain ⟨C_lp, hC_lp_pos, hC_lp⟩ :=
    exists_eLpNorm_le_mul_norm (E := E) hs hN hp2 (hq_gt_p.trans hq_lt).le
  have hint_Lp : ∀ v : RealFracSobolev E s, ‖v‖ ≤ M₀ →
      Integrable (fun x : E ↦ |v x| ^ p) volume ∧
      (∫ x : E, |v x| ^ p) ≤ (C_lp * M₀) ^ p := fun v hv ↦ by
    have hmem := memLp_of_le_critExp hs hN hp2 (hq_gt_p.trans hq_lt).le v
    have hint_v : Integrable (fun x : E ↦ |v x| ^ p) volume := by
      simpa only [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using
        hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    refine ⟨hint_v, ?_⟩
    have hv_le : ENNReal.ofReal C_lp * ENNReal.ofReal ‖v‖ ≤ ENNReal.ofReal (C_lp * M₀) := by
      rw [← ENNReal.ofReal_mul hC_lp_pos.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv hC_lp_pos.le)
    have hrpow := ENNReal.rpow_le_rpow ((hC_lp v).trans hv_le) hp_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable v.toLp),
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at hrpow
    have hlin_eq : (∫⁻ x : E, ‖v.toLp x‖ₑ ^ p) = ENNReal.ofReal (∫ x : E, |v x| ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_v (.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr fun x ↦ ?_
      rw [coe_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [hlin_eq] at hrpow
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrpow
  -- Epsilon-R splitting argument via `Metric.tendsto_atTop`.
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K_tail : ℝ := 2 * (C_lp * M₀) ^ p
  have hK_tail_pos : 0 < K_tail := by positivity
  set R : ℝ := max 1 ((2 * K_tail / ε) ^ (1 / b) + 1)
  have hR_pos : 0 < R := zero_lt_one.trans <| lt_of_lt_of_le
    (by linarith [show 0 < (2 * K_tail / ε) ^ (1 / b) by positivity]) (le_max_right _ _)
  have htail_small : R ^ (-b) * K_tail < ε / 2 := by
    have hR_gt_base : (2 * K_tail / ε) ^ (1 / b) < R :=
      (lt_add_one _).trans_le (le_max_right _ _)
    have hRb : 2 * K_tail / ε < R ^ b := by
      have := Real.rpow_lt_rpow (by positivity) hR_gt_base hb0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one] at this
    rw [Real.rpow_neg hR_pos.le, inv_mul_eq_div, div_lt_iff₀ (Real.rpow_pos_of_pos hR_pos b)]
    linarith [(div_lt_iff₀ hε).mp hRb]
  have hball_tend := tendsto_ball_integral_norm_neg_rpow_mul_abs_rpow_sub_of_weak (R := R)
    hs hN hb0 hp2 hp_top hq_gt_p hq_lt hbm'_lt_N hweak
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hball_tend (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hint_n := integrable_norm_neg_rpow_mul_abs_rpow hs hN hb0 hp2 hp_top (u n)
  have hint_0 := integrable_norm_neg_rpow_mul_abs_rpow hs hN hb0 hp2 hp_top u₀
  have hsub_eq : (fun x : E ↦ ‖x‖ ^ (-b) * |u n x| ^ p - ‖x‖ ^ (-b) * |u₀ x| ^ p) =
      fun x : E ↦ ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p) := by ext x; ring
  have hint_diff : Integrable (fun x : E ↦ ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)) volume :=
    hsub_eq ▸ hint_n.sub hint_0
  rw [Real.dist_eq, ← integral_sub hint_n hint_0]
  have hint_sub : ∫ x : E, (‖x‖ ^ (-b) * |u n x| ^ p - ‖x‖ ^ (-b) * |u₀ x| ^ p) =
      ∫ x : E, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p) :=
    integral_congr_ae (.of_forall fun x ↦ (mul_sub _ _ _).symm)
  rw [hint_sub, ← integral_add_compl (isOpen_ball (x := (0 : E)) (ε := R)).measurableSet hint_diff]
  have hball_n : |∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)| < ε / 2 := by
    simpa [Real.dist_eq] using hN₀ n hn
  have hcompl_n : |∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)| ≤
      R ^ (-b) * K_tail := by
    obtain ⟨hLp_n, hbd_n⟩ := hint_Lp (u n) (hu_norm_le n)
    obtain ⟨hLp_0, hbd_0⟩ := hint_Lp u₀ hu₀_norm_le
    have hpt : ∀ᵐ x ∂volume.restrict (ball (0 : E) R)ᶜ,
        ‖‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)‖ ≤
          R ^ (-b) * (|u n x| ^ p + |u₀ x| ^ p) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
      rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
      have hwR : ‖x‖ ^ (-b) ≤ R ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos hR_pos hx (neg_nonpos.mpr hb0.le)
      have habs : |(|u n x| ^ p - |u₀ x| ^ p)| ≤ |u n x| ^ p + |u₀ x| ^ p :=
        (abs_sub _ _).trans <| by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      exact mul_le_mul hwR habs (abs_nonneg _) (by positivity)
    calc |∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)|
        = ‖∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (ball (0 : E) R)ᶜ, ‖‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (ball (0 : E) R)ᶜ, R ^ (-b) * (|u n x| ^ p + |u₀ x| ^ p) :=
          integral_mono_ae hint_diff.integrableOn.norm
            (((hLp_n.add hLp_0).const_mul (R ^ (-b))).integrableOn) hpt
      _ ≤ ∫ x : E, R ^ (-b) * (|u n x| ^ p + |u₀ x| ^ p) :=
          setIntegral_le_integral ((hLp_n.add hLp_0).const_mul (R ^ (-b)))
            (.of_forall fun _ ↦ by positivity)
      _ = R ^ (-b) * ((∫ x : E, |u n x| ^ p) + ∫ x : E, |u₀ x| ^ p) := by
          rw [integral_const_mul, integral_add hLp_n hLp_0]
      _ ≤ R ^ (-b) * K_tail := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [K_tail]; linarith
  calc |(∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)) +
        ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)|
      ≤ |∫ x in ball (0 : E) R, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)| +
        |∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-b) * (|u n x| ^ p - |u₀ x| ^ p)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hball_n (hcompl_n.trans htail_small.le)
    _ = ε := add_halves ε

/-- `L^q` membership (`2 ≤ q`) for any `u : RealFracSobolev E s` essentially bounded by `M > 0`. -/
private lemma memLp_of_ge_two_of_ae_le {s M q : ℝ} (hM_pos : 0 < M) (hq2 : 2 ≤ q)
    (u : RealFracSobolev E s) (huM : ∀ᵐ x ∂volume, |u x| ≤ M) :
    MemLp (u : E → ℝ) (ENNReal.ofReal q) volume := by
  have hq_pos : 0 < q := by linarith
  rw [← integrable_norm_rpow_iff (Lp.aestronglyMeasurable u.toLp)
    (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top]
  have hu2 : Integrable (fun x : E ↦ |u x| ^ (2 : ℝ)) volume := by
    simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.norm_eq_abs] using
      (Lp.memLp u.toLp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine (hu2.const_mul (M ^ (q - 2))).mono'
    (((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [huM] with x hx
  rw [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  rcases eq_or_lt_of_le (abs_nonneg (u x)) with h0 | hpos
  · rw [← h0, Real.zero_rpow hq_pos.ne']; positivity
  · calc |u x| ^ q = |u x| ^ (q - 2) * |u x| ^ (2 : ℝ) := by
          rw [← Real.rpow_add hpos, sub_add_cancel]
      _ ≤ M ^ (q - 2) * |u x| ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hpos.le hx (sub_nonneg.mpr hq2)) (by positivity)

/-- `L²`–`L^∞` interpolation convergence (`2 ≤ q`): if `w n → w₀` in `L²(E)` and both `(w n)` and
`w₀` are essentially bounded by `M > 0`, then `w n → w₀` in `L^q(E)`. -/
private lemma tendsto_eLpNorm_sub_of_L2_of_ae_le {s M q : ℝ} (hM_pos : 0 < M) (hq2 : 2 ≤ q)
    {w : ℕ → RealFracSobolev E s} {w₀ : RealFracSobolev E s}
    (hL2 : Tendsto (fun n ↦ (w n).toLp) atTop (𝓝 w₀.toLp))
    (hw_ae_M : ∀ n, ∀ᵐ x ∂volume, |w n x| ≤ M)
    (hw₀_ae_M : ∀ᵐ x ∂volume, |w₀ x| ≤ M) :
    Tendsto (fun n ↦ eLpNorm (fun x : E ↦ w n x - w₀ x) (ENNReal.ofReal q) volume)
      atTop (𝓝 0) := by
  have hq_pos : 0 < q := by linarith
  have hle : ∀ n, eLpNorm (fun x : E ↦ w n x - w₀ x) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((2 * M) ^ ((q - 2) / q)) *
        ENNReal.ofReal (‖(w n).toLp - w₀.toLp‖ ^ (2 / q)) := fun n ↦ by
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hd_meas : AEStronglyMeasurable (fun x : E ↦ w n x - w₀ x) volume :=
      (Lp.aestronglyMeasurable (w n).toLp).sub (Lp.aestronglyMeasurable w₀.toLp)
    have hd_ae2M : ∀ᵐ x ∂volume, |w n x - w₀ x| ≤ 2 * M := by
      filter_upwards [hw_ae_M n, hw₀_ae_M] with x h1 h2
      calc |w n x - w₀ x| ≤ |w n x| + |w₀ x| := abs_sub _ _
        _ ≤ M + M := add_le_add h1 h2
        _ = 2 * M := by ring
    have hd_int2 : Integrable (fun x : E ↦ |w n x - w₀ x| ^ (2 : ℝ)) volume := by
      have hmem2 : MemLp (fun x : E ↦ w n x - w₀ x) 2 volume :=
        (Lp.memLp ((w n).toLp - w₀.toLp)).ae_eq (Lp.coeFn_sub (w n).toLp w₀.toLp)
      simpa only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.norm_eq_abs] using
        hmem2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hlin_le : ∫⁻ x : E, ‖w n x - w₀ x‖ₑ ^ q ≤
        ENNReal.ofReal ((2 * M) ^ (q - 2) * ‖(w n).toLp - w₀.toLp‖ ^ 2) := by
      have hpt : ∀ᵐ x ∂volume, ‖w n x - w₀ x‖ₑ ^ q ≤
          ENNReal.ofReal ((2 * M) ^ (q - 2) * |w n x - w₀ x| ^ (2 : ℝ)) := by
        filter_upwards [hd_ae2M] with x hx
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases eq_or_lt_of_le (abs_nonneg (w n x - w₀ x)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hq_pos.ne']; positivity
        · calc |w n x - w₀ x| ^ q = |w n x - w₀ x| ^ (q - 2) * |w n x - w₀ x| ^ (2 : ℝ) := by
                rw [← Real.rpow_add hpos, sub_add_cancel]
            _ ≤ (2 * M) ^ (q - 2) * |w n x - w₀ x| ^ (2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hpos.le hx (sub_nonneg.mpr hq2)) (by positivity)
      have hL2_eq : ∫ x : E, |w n x - w₀ x| ^ (2 : ℝ) = ‖(w n).toLp - w₀.toLp‖ ^ 2 := by
        have hsub_ae : ((w n).toLp - w₀.toLp : Lp ℝ 2 volume) =ᵐ[volume]
            (fun x : E ↦ w n x - w₀ x) := Lp.coeFn_sub (w n).toLp w₀.toLp
        have hlin2 : (∫⁻ x : E, ‖w n x - w₀ x‖ₑ ^ (2 : ℝ)) =
            ENNReal.ofReal (∫ x : E, |w n x - w₀ x| ^ (2 : ℝ)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hd_int2 (.of_forall fun _ ↦ by positivity)]
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
        rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hd_meas,
          show (2 : ℝ≥0∞).toReal = 2 by norm_num, hlin2,
          ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity),
          ENNReal.toReal_ofReal (by positivity),
          ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
          show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      calc ∫⁻ x : E, ‖w n x - w₀ x‖ₑ ^ q
          ≤ ∫⁻ x : E, ENNReal.ofReal ((2 * M) ^ (q - 2) * |w n x - w₀ x| ^ (2 : ℝ)) :=
            lintegral_mono_ae hpt
        _ = ENNReal.ofReal (∫ x : E, (2 * M) ^ (q - 2) * |w n x - w₀ x| ^ (2 : ℝ)) :=
            (ofReal_integral_eq_lintegral_ofReal (hd_int2.const_mul _)
              (.of_forall fun _ ↦ by positivity)).symm
        _ = ENNReal.ofReal ((2 * M) ^ (q - 2) * ‖(w n).toLp - w₀.toLp‖ ^ 2) := by
            rw [integral_const_mul, hL2_eq]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hd_meas,
      ENNReal.toReal_ofReal hq_pos.le]
    calc (∫⁻ x : E, ‖w n x - w₀ x‖ₑ ^ q) ^ (1 / q)
        ≤ ENNReal.ofReal ((2 * M) ^ (q - 2) * ‖(w n).toLp - w₀.toLp‖ ^ 2) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hlin_le (by positivity)
      _ = ENNReal.ofReal ((2 * M) ^ ((q - 2) / q)) *
            ENNReal.ofReal (‖(w n).toLp - w₀.toLp‖ ^ (2 / q)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (norm_nonneg _), mul_one_div,
            show ((2 : ℕ) : ℝ) * (1 / q) = 2 / q by push_cast; ring]
  have hrhs0 : Tendsto (fun n ↦ ENNReal.ofReal ((2 * M) ^ ((q - 2) / q)) *
      ENNReal.ofReal (‖(w n).toLp - w₀.toLp‖ ^ (2 / q))) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun n ↦ ‖(w n).toLp - w₀.toLp‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hL2
    have h2q : 0 < 2 / q := div_pos zero_lt_two hq_pos
    have hpow0 : Tendsto (fun n ↦ ‖(w n).toLp - w₀.toLp‖ ^ (2 / q)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow h2q.ne'] using
        (Real.continuous_rpow_const h2q.le).continuousAt.tendsto.comp hnorm0
    have hof0 : Tendsto (fun n ↦ ENNReal.ofReal (‖(w n).toLp - w₀.toLp‖ ^ (2 / q)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow0
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hof0 (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
    (fun _ ↦ zero_le) hle

/-- Weighted `L^m` membership of `x ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r` on `E` for an essentially bounded
`w₀ : RealFracSobolev E s` when `0 < b`, `0 < r`, `0 < m`, `b * m < dim E`, and
`2 * dim E / (dim E * r + 2 * b) < m`. -/
private lemma memLp_norm_neg_rpow_mul_abs_rpow_of_ae_le {s b r m M : ℝ}
    (hb0 : 0 < b) (hr_pos : 0 < r) (hm_pos : 0 < m) (hM_pos : 0 < M)
    (hbm_lt_N : b * m < (Module.finrank ℝ E : ℝ))
    (hm_low : 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) * r + 2 * b) < m)
    (w₀ : RealFracSobolev E s) (hw₀_ae_M : ∀ᵐ x ∂volume, |w₀ x| ≤ M) :
    MemLp (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) (ENNReal.ofReal m) volume := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_pos : 0 < N := by nlinarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have hf_m : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) volume :=
    ((measurable_norm.pow_const (-b)).aemeasurable.mul
      ((Lp.aestronglyMeasurable w₀.toLp).norm.aemeasurable.pow_const r)).aestronglyMeasurable
  have hball_lt : eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) (ENNReal.ofReal m)
      (volume.restrict (ball (0 : E) 1)) < ∞ := by
    have hw_ball := memLp_norm_neg_rpow_ball (E := E) (R := 1) hm_pos hbm_lt_N
    have hdom : eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) (ENNReal.ofReal m)
        (volume.restrict (ball (0 : E) 1)) ≤
        eLpNorm (fun x : E ↦ M ^ r * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
          (volume.restrict (ball (0 : E) 1)) := by
      refine eLpNorm_mono_ae hf_m.restrict ?_
      filter_upwards [ae_restrict_of_ae hw₀_ae_M] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx hr_pos.le)
        (by positivity)
    exact hdom.trans_lt (hw_ball.const_mul (M ^ r)).eLpNorm_lt_top
  have hcompl_lt : eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) (ENNReal.ofReal m)
      (volume.restrict (ball (0 : E) 1)ᶜ) < ∞ := by
    rcases le_or_gt 2 (r * m) with hrm_ge2 | hrm_lt2
    · have hpt : ∀ᵐ x ∂volume.restrict (ball (0 : E) 1)ᶜ,
          ‖‖x‖ ^ (-b) * |w₀ x| ^ r‖ ≤ ‖|w₀ x| ^ r‖ := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
        rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
      have hu_rm := memLp_of_ge_two_of_ae_le hM_pos hrm_ge2 w₀ hw₀_ae_M
      have hu_r_meas : AEStronglyMeasurable (fun x : E ↦ |w₀ x| ^ r) volume :=
        ((Lp.aestronglyMeasurable w₀.toLp).norm.aemeasurable.pow_const r).aestronglyMeasurable
      have hu_r_mem : MemLp (fun x : E ↦ |w₀ x| ^ r) (ENNReal.ofReal m) volume := by
        rw [← integrable_norm_rpow_iff hu_r_meas
          (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top]
        have := hu_rm.integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top
        refine this.congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hm_pos.le,
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
          Real.rpow_mul (abs_nonneg _)]
      exact ((eLpNorm_mono_ae hf_m.restrict hpt).trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans_lt hu_r_mem.eLpNorm_lt_top
    · set β₂ : ℝ := m * r / 2
      have hβ₂_pos : 0 < β₂ := by positivity
      have hβ₂_lt1 : β₂ < 1 := by dsimp [β₂]; linarith
      have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂_lt1
      have hden_low : 0 < N * r + 2 * b := by positivity
      have hm_sum_low : 2 * N < m * (N * r + 2 * b) := (div_lt_iff₀ hden_low).mp hm_low
      have hmb_compl : N < b * (m * (1 - β₂)⁻¹) := by
        rw [← mul_assoc, ← div_eq_mul_inv, lt_div_iff₀ h1mβ₂]; dsimp [β₂]; nlinarith
      have hw_c : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₂)⁻¹))
          (volume.restrict (ball (0 : E) 1)ᶜ) :=
        memLp_norm_neg_rpow_compl_ball zero_lt_one (by positivity) hmb_compl
      have h1 := eLpNorm_abs_rpow_mul_weight_restrict_le (S := (ball (0 : E) 1)ᶜ)
        (Lp.aestronglyMeasurable w₀.toLp) b hr_pos hm_pos hβ₂_pos hβ₂_lt1
      have hrmβ₂ : r * m * β₂⁻¹ = 2 := by dsimp [β₂]; field_simp [hm_pos.ne', hr_pos.ne']
      rw [hrmβ₂, ENNReal.ofReal_ofNat] at h1
      have hcomm : eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) (ENNReal.ofReal m)
          (volume.restrict (ball (0 : E) 1)ᶜ) =
          eLpNorm (fun x : E ↦ |w₀ x| ^ r * ‖x‖ ^ (-b)) (ENNReal.ofReal m)
            (volume.restrict (ball (0 : E) 1)ᶜ) :=
        eLpNorm_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      rw [hcomm]
      exact h1.trans_lt (ENNReal.mul_lt_top hw_c.eLpNorm_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hr_pos.le
          ((Lp.memLp w₀.toLp).restrict _).eLpNorm_ne_top))
  exact memLp_iff.mpr <| (eLpNorm_le_add_restrict_ball_compl hm_pos hf_m).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hball_lt, hcompl_lt⟩)

/-- Ball `B(0, 1)` convergence of `‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r)` in `L^m` when
`0 < b`, `0 < r`, `1 ≤ m`, and `b * m < dim E`. -/
private lemma tendsto_eLpNorm_ball_norm_neg_rpow_mul_abs_rpow_sub {s b r m M : ℝ}
    (hb0 : 0 < b) (hr_pos : 0 < r) (hm1 : 1 ≤ m) (hM_pos : 0 < M)
    (hbm_lt_N : b * m < (Module.finrank ℝ E : ℝ))
    {w : ℕ → RealFracSobolev E s} {w₀ : RealFracSobolev E s}
    (hw₀_ae_M : ∀ᵐ x ∂volume, |w₀ x| ≤ M)
    (htend_ge2 : ∀ q : ℝ, 2 ≤ q →
      Tendsto (fun n ↦ eLpNorm (fun x : E ↦ w n x - w₀ x) (ENNReal.ofReal q) volume)
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r)) (ENNReal.ofReal m)
      (volume.restrict (ball (0 : E) 1))) atTop (𝓝 0) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hm_pos : 0 < m := by linarith
  have hNbm_gt1 : 1 < N / (b * m) := (one_lt_div (by positivity)).mpr hbm_lt_N
  set t₀ : ℝ := min ((1 + N / (b * m)) / 2) (1 + r * m / 2)
  have ht₀_gt1 : 1 < t₀ := lt_min (by linarith) (by linarith [mul_pos hr_pos hm_pos])
  have ht₀_lt : t₀ < N / (b * m) := (min_le_left _ _).trans_lt (by linarith)
  have hbmt₀ : b * (m * t₀) < N := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < b * m)).mp ht₀_lt
    linarith
  set t₀' : ℝ := t₀ / (t₀ - 1)
  have ht₀1_pos : 0 < t₀ - 1 := sub_pos.mpr ht₀_gt1
  have ht₀'_gt1 : 1 < t₀' := (one_lt_div ht₀1_pos).mpr (by linarith)
  have hrmt₀'_ge2 : 2 ≤ r * (m * t₀') := by
    have ht₀_le : t₀ - 1 ≤ r * m / 2 := by
      have := min_le_right ((1 + N / (b * m)) / 2) (1 + r * m / 2)
      dsimp [t₀]; linarith
    dsimp [t₀']
    rw [← mul_assoc, ← mul_div_assoc, le_div_iff₀ ht₀1_pos]
    have : 2 * (t₀ - 1) ≤ r * m := by linarith
    nlinarith [ht₀_gt1]
  have hw_t₀ : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * t₀))
      (volume.restrict (ball (0 : E) 1)) :=
    memLp_norm_neg_rpow_ball (by positivity) hbmt₀
  have hg_lim : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
      (ENNReal.ofReal (m * t₀')) (volume.restrict (ball (0 : E) 1))) atTop (𝓝 0) := by
    rcases le_or_gt 1 r with hr1 | hr_lt1
    · refine tendsto_eLpNorm_abs_rpow_sub_zero hr1 (by nlinarith)
        (fun n ↦ (Lp.aestronglyMeasurable (w n).toLp).restrict)
        ((memLp_of_ge_two_of_ae_le hM_pos hrmt₀'_ge2 w₀ hw₀_ae_M).restrict _) ?_
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (htend_ge2 (r * (m * t₀')) hrmt₀'_ge2) (fun _ ↦ zero_le)
        (fun _ ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
    · have hle_hol : ∀ n, eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
          (ENNReal.ofReal (m * t₀')) (volume.restrict (ball (0 : E) 1)) ≤
          eLpNorm (fun x : E ↦ w n x - w₀ x)
            (ENNReal.ofReal (r * (m * t₀'))) volume ^ r := fun n ↦
        (eLpNorm_abs_rpow_sub_le_of_le_one (Lp.aestronglyMeasurable (w n).toLp).restrict
          (Lp.aestronglyMeasurable w₀.toLp).restrict hr_pos hr_lt1.le (by positivity)).trans
          (ENNReal.rpow_le_rpow (eLpNorm_mono_measure _ Measure.restrict_le_self) hr_pos.le)
      have hrhs_r : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ w n x - w₀ x)
          (ENNReal.ofReal (r * (m * t₀'))) volume ^ r) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hr_pos] using
          ((ENNReal.continuous_rpow_const (y := r)).tendsto (0 : ℝ≥0∞)).comp
            (htend_ge2 _ hrmt₀'_ge2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_r
        (fun _ ↦ zero_le) hle_hol
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (m * t₀)) (ENNReal.ofReal (m * t₀'))
      (ENNReal.ofReal m) := by
    refine ⟨?_⟩
    have h1 : 0 < m * t₀ := by positivity
    have h2 : 0 < m * t₀' := by positivity
    rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_inv_of_pos h2,
      ← ENNReal.ofReal_inv_of_pos hm_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr h1.le) (inv_nonneg.mpr h2.le)]
    congr 1; dsimp [t₀']; field_simp [hm_pos.ne', (zero_lt_one.trans ht₀_gt1).ne',
      ht₀1_pos.ne']; ring
  have hle_prod : ∀ n, eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
      (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)) ≤
      eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * t₀))
        (volume.restrict (ball (0 : E) 1)) *
      eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r) (ENNReal.ofReal (m * t₀'))
        (volume.restrict (ball (0 : E) 1)) := fun n ↦ by
    have hg_m : AEStronglyMeasurable (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
        (volume.restrict (ball (0 : E) 1)) :=
      (((Lp.aestronglyMeasurable (w n).toLp).restrict.norm.aemeasurable.pow_const r)
        |>.aestronglyMeasurable).sub
        (((Lp.aestronglyMeasurable w₀.toLp).restrict.norm.aemeasurable.pow_const r)
          |>.aestronglyMeasurable)
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := volume.restrict (ball (0 : E) 1))
        (p := ENNReal.ofReal (m * t₀)) (q := ENNReal.ofReal (m * t₀'))
        (r := ENNReal.ofReal m) (· * ·) (1 : ℝ≥0) (by fun_prop)
        hw_t₀.aestronglyMeasurable hg_m (.of_forall fun _ ↦ by simp [norm_mul])
  have hrhs_b : Tendsto (fun n ↦
      eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * t₀))
        (volume.restrict (ball (0 : E) 1)) *
      eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r) (ENNReal.ofReal (m * t₀'))
        (volume.restrict (ball (0 : E) 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hg_lim (Or.inr hw_t₀.eLpNorm_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_b
    (fun _ ↦ zero_le) hle_prod

/-- Exterior `(ball 0 1)ᶜ` convergence of `‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r)` in `L^m` when
`0 < b`, `0 < r`, `1 ≤ m`, and `2 * dim E / (dim E * r + 2 * b) < m`. -/
private lemma tendsto_eLpNorm_compl_ball_norm_neg_rpow_mul_abs_rpow_sub {s b r m M : ℝ}
    [Nontrivial E] (hb0 : 0 < b) (hr_pos : 0 < r) (hm1 : 1 ≤ m) (hM_pos : 0 < M)
    (hm_low : 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) * r + 2 * b) < m)
    {w : ℕ → RealFracSobolev E s} {w₀ : RealFracSobolev E s}
    (hw₀_ae_M : ∀ᵐ x ∂volume, |w₀ x| ≤ M)
    (htend_ge2 : ∀ q : ℝ, 2 ≤ q →
      Tendsto (fun n ↦ eLpNorm (fun x : E ↦ w n x - w₀ x) (ENNReal.ofReal q) volume)
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r)) (ENNReal.ofReal m)
      (volume.restrict (ball (0 : E) 1)ᶜ)) atTop (𝓝 0) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hm_pos : 0 < m := by linarith
  have hN_pos : 0 < N := Nat.cast_pos.mpr Module.finrank_pos
  rcases le_or_gt 2 (r * m) with hrm_ge2 | hrm_lt2
  · have hdom_c : ∀ n, eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
        (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ) ≤
        eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r) (ENNReal.ofReal m) volume := fun n ↦ by
      have hf_m : AEStronglyMeasurable
          (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
          (volume.restrict (ball (0 : E) 1)ᶜ) :=
        ((measurable_norm.pow_const (-b)).aemeasurable.mul
          ((((Lp.aestronglyMeasurable (w n).toLp).restrict.norm.aemeasurable.pow_const r)
            |>.aestronglyMeasurable).sub
            (((Lp.aestronglyMeasurable w₀.toLp).restrict.norm.aemeasurable.pow_const r)
              |>.aestronglyMeasurable)).aemeasurable).aestronglyMeasurable
      have hpt : ∀ᵐ x ∂volume.restrict (ball (0 : E) 1)ᶜ,
          ‖‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r)‖ ≤ ‖|w n x| ^ r - |w₀ x| ^ r‖ := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
        rw [mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))
      exact (eLpNorm_mono_ae hf_m hpt).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hlim_unw : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
        (ENNReal.ofReal m) volume) atTop (𝓝 0) := by
      rcases le_or_gt 1 r with hr1 | hr_lt1
      · exact tendsto_eLpNorm_abs_rpow_sub_zero hr1 hm1
          (fun n ↦ Lp.aestronglyMeasurable (w n).toLp)
          (memLp_of_ge_two_of_ae_le hM_pos hrm_ge2 w₀ hw₀_ae_M) (htend_ge2 (r * m) hrm_ge2)
      · have hle_r : ∀ n, eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
            (ENNReal.ofReal m) volume ≤
            eLpNorm (fun x : E ↦ w n x - w₀ x) (ENNReal.ofReal (r * m)) volume ^ r := fun n ↦
          eLpNorm_abs_rpow_sub_le_of_le_one (Lp.aestronglyMeasurable (w n).toLp)
            (Lp.aestronglyMeasurable w₀.toLp) hr_pos hr_lt1.le hm_pos
        have hrhs_r : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ w n x - w₀ x)
            (ENNReal.ofReal (r * m)) volume ^ r) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hr_pos] using
            ((ENNReal.continuous_rpow_const (y := r)).tendsto (0 : ℝ≥0∞)).comp
              (htend_ge2 (r * m) hrm_ge2)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_r
          (fun _ ↦ zero_le) hle_r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_unw
      (fun _ ↦ zero_le) hdom_c
  · set β₂ : ℝ := m * r / 2
    have hβ₂_pos : 0 < β₂ := by positivity
    have hβ₂_lt1 : β₂ < 1 := by dsimp [β₂]; linarith
    have h1mβ₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂_lt1
    have hden_low : 0 < N * r + 2 * b := by positivity
    have hm_sum_low : 2 * N < m * (N * r + 2 * b) := (div_lt_iff₀ hden_low).mp hm_low
    have hmb_compl : N < b * (m * (1 - β₂)⁻¹) := by
      rw [← mul_assoc, ← div_eq_mul_inv, lt_div_iff₀ h1mβ₂]; dsimp [β₂]; nlinarith
    have hw_c : MemLp (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₂)⁻¹))
        (volume.restrict (ball (0 : E) 1)ᶜ) :=
      memLp_norm_neg_rpow_compl_ball zero_lt_one (by positivity) hmb_compl
    have h2r_gt1 : 1 < 2 / r := (one_lt_div hr_pos).mpr (by nlinarith)
    have hg_2r : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
        (ENNReal.ofReal (2 / r)) volume) atTop (𝓝 0) := by
      rcases le_or_gt 1 r with hr1 | hr_lt1
      · refine tendsto_eLpNorm_abs_rpow_sub_zero hr1 h2r_gt1.le
          (fun n ↦ Lp.aestronglyMeasurable (w n).toLp) ?_ ?_
        · rw [mul_div_cancel₀ _ hr_pos.ne']
          exact memLp_of_ge_two_of_ae_le hM_pos le_rfl w₀ hw₀_ae_M
        · rw [mul_div_cancel₀ _ hr_pos.ne']; exact htend_ge2 2 le_rfl
      · have hle_r : ∀ n, eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
            (ENNReal.ofReal (2 / r)) volume ≤
            eLpNorm (fun x : E ↦ w n x - w₀ x) (ENNReal.ofReal 2) volume ^ r := fun n ↦ by
          have h := eLpNorm_abs_rpow_sub_le_of_le_one (Lp.aestronglyMeasurable (w n).toLp)
            (Lp.aestronglyMeasurable w₀.toLp) hr_pos hr_lt1.le (zero_lt_one.trans h2r_gt1)
          rwa [mul_div_cancel₀ _ hr_pos.ne'] at h
        have hrhs_r : Tendsto (fun n ↦ eLpNorm (fun x : E ↦ w n x - w₀ x)
            (ENNReal.ofReal 2) volume ^ r) atTop (𝓝 0) := by
          simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hr_pos] using
            ((ENNReal.continuous_rpow_const (y := r)).tendsto (0 : ℝ≥0∞)).comp
              (htend_ge2 2 le_rfl)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_r
          (fun _ ↦ zero_le) hle_r
    have htriple : ENNReal.HolderTriple (ENNReal.ofReal (m * (1 - β₂)⁻¹))
        (ENNReal.ofReal (2 / r)) (ENNReal.ofReal m) := by
      refine ⟨?_⟩
      have hp₁_pos : 0 < m * (1 - β₂)⁻¹ := by positivity
      have hp₂_pos : 0 < 2 / r := zero_lt_one.trans h2r_gt1
      rw [← ENNReal.ofReal_inv_of_pos hp₁_pos, ← ENNReal.ofReal_inv_of_pos hp₂_pos,
        ← ENNReal.ofReal_inv_of_pos hm_pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp₁_pos.le) (inv_nonneg.mpr hp₂_pos.le)]
      congr 1; dsimp [β₂]; field_simp [hm_pos.ne', hr_pos.ne', h1mβ₂.ne']; ring
    have hle_prod : ∀ n, eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
        (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ) ≤
        eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₂)⁻¹))
          (volume.restrict (ball (0 : E) 1)ᶜ) *
        eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r) (ENNReal.ofReal (2 / r)) volume :=
      fun n ↦ by
        have hg_m : AEStronglyMeasurable (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r)
            (volume.restrict (ball (0 : E) 1)ᶜ) :=
          (((Lp.aestronglyMeasurable (w n).toLp).restrict.norm.aemeasurable.pow_const r)
            |>.aestronglyMeasurable).sub
            (((Lp.aestronglyMeasurable w₀.toLp).restrict.norm.aemeasurable.pow_const r)
              |>.aestronglyMeasurable)
        have hhold := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
          (μ := volume.restrict (ball (0 : E) 1)ᶜ)
          (p := ENNReal.ofReal (m * (1 - β₂)⁻¹)) (q := ENNReal.ofReal (2 / r))
          (r := ENNReal.ofReal m) (· * ·) (1 : ℝ≥0) (by fun_prop)
          hw_c.aestronglyMeasurable hg_m (.of_forall fun _ ↦ by simp [norm_mul])
        simp only [ENNReal.coe_one, one_mul] at hhold
        exact hhold.trans (mul_le_mul_of_nonneg_left
          (eLpNorm_mono_measure _ Measure.restrict_le_self) zero_le)
    have hrhs_c : Tendsto (fun n ↦
        eLpNorm (fun x : E ↦ ‖x‖ ^ (-b)) (ENNReal.ofReal (m * (1 - β₂)⁻¹))
          (volume.restrict (ball (0 : E) 1)ᶜ) *
        eLpNorm (fun x : E ↦ |w n x| ^ r - |w₀ x| ^ r) (ENNReal.ofReal (2 / r)) volume)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hg_2r (Or.inr hw_c.eLpNorm_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_c
      (fun _ ↦ zero_le) hle_prod

/-- **Weighted `L^m(E)` convergence under strong `H^s` convergence and uniform `L^∞` bound**:
for `0 < b`, `0 < r`, and `m` satisfying `1 ≤ m < dim E / b` and
`2 * dim E / (dim E * r + 2 * b) < m` (in particular every `m > dim E / (2 * s)` in `[1, dim E / b)`
when `0 < b < 2 * s < dim E` and `r = 1 + 2 * (2 * s - b) / dim E`), if `w n → w₀` strongly in
`RealFracSobolev E s`, `(w n)` is uniformly a.e. bounded by `M`, and `a n → a₀` in `ℝ`, then
`x ↦ a n * ‖x‖ ^ (-b) * |w n x| ^ r` converges to `x ↦ a₀ * ‖x‖ ^ (-b) * |w₀ x| ^ r` in `L^m(E)`. -/
theorem tendsto_eLpNorm_smul_norm_neg_rpow_mul_abs_rpow {s b r m : ℝ}
    (hb0 : 0 < b) (hr_pos : 0 < r)
    (hm1 : 1 ≤ m) (hmb : m < (Module.finrank ℝ E : ℝ) / b)
    (hm_low : 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) * r + 2 * b) < m)
    {w : ℕ → RealFracSobolev E s} {w₀ : RealFracSobolev E s}
    (hw_strong : Tendsto w atTop (𝓝 w₀))
    (hw_bdd : ∃ M : ℝ, ∀ n, ∀ᵐ x ∂volume, |w n x| ≤ M)
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ eLpNorm (fun x : E ↦
      a n * ‖x‖ ^ (-b) * |w n x| ^ r - a₀ * ‖x‖ ^ (-b) * |w₀ x| ^ r)
      (ENNReal.ofReal m) volume) atTop (𝓝 0) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hm_pos : 0 < m := by linarith
  have hbm_lt_N : b * m < N := by
    have := (lt_div_iff₀ hb0).mp hmb; linarith
  have hN_pos : 0 < N := by nlinarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  have hm_ge1_enn : 1 ≤ ENNReal.ofReal m := ENNReal.one_le_ofReal.mpr hm1
  obtain ⟨M₁, hM₁⟩ := hw_bdd
  set M : ℝ := max M₁ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw_ae_M : ∀ n, ∀ᵐ x ∂volume, |w n x| ≤ M := fun n ↦
    (hM₁ n).mono fun _ hx ↦ hx.trans (le_max_left _ _)
  have hL2 : Tendsto (fun n ↦ (w n).toLp) atTop (𝓝 w₀.toLp) := by
    simpa only [Function.comp_def, toLpCLM_apply] using
      (toLpCLM (E := E) (s := s)).continuous.tendsto w₀ |>.comp hw_strong
  have hw₀_ae_M : ∀ᵐ x ∂volume, |w₀ x| ≤ M := by
    obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
    filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ hw_ae_M (φ k)] with x hx hbound
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hx)
      (Eventually.of_forall hbound)
  have htend_ge2 : ∀ q : ℝ, 2 ≤ q →
      Tendsto (fun n ↦ eLpNorm (fun x : E ↦ w n x - w₀ x) (ENNReal.ofReal q) volume)
        atTop (𝓝 0) :=
    fun _ hq2 ↦ tendsto_eLpNorm_sub_of_L2_of_ae_le hM_pos hq2 hL2 hw_ae_M hw₀_ae_M
  have hdiff_core : Tendsto (fun n ↦ eLpNorm
      (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r)) (ENNReal.ofReal m) volume)
      atTop (𝓝 0) := by
    have hball_lim := tendsto_eLpNorm_ball_norm_neg_rpow_mul_abs_rpow_sub
      hb0 hr_pos hm1 hM_pos hbm_lt_N hw₀_ae_M htend_ge2
    have hcompl_lim := tendsto_eLpNorm_compl_ball_norm_neg_rpow_mul_abs_rpow_sub
      hb0 hr_pos hm1 hM_pos hm_low hw₀_ae_M htend_ge2
    have hcomb : ∀ n, eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
        (ENNReal.ofReal m) volume ≤
        ENNReal.ofReal (max 1 ((2 : ℝ) ^ (1 / m))) *
          (eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
            (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)) +
           eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
            (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ)) := fun n ↦ by
      have hf_m : AEStronglyMeasurable (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
          volume :=
        ((measurable_norm.pow_const (-b)).aemeasurable.mul
          ((((Lp.aestronglyMeasurable (w n).toLp).norm.aemeasurable.pow_const r)
            |>.aestronglyMeasurable).sub
            (((Lp.aestronglyMeasurable w₀.toLp).norm.aemeasurable.pow_const r)
              |>.aestronglyMeasurable)).aemeasurable).aestronglyMeasurable
      exact eLpNorm_le_add_restrict_ball_compl hm_pos hf_m
    have hsum_lim : Tendsto (fun n ↦ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (1 / m))) *
        (eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
          (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)) +
         eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
          (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ))) atTop (𝓝 0) := by
      have hadd0 : Tendsto (fun n ↦
          eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
            (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)) +
          eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
            (ENNReal.ofReal m) (volume.restrict (ball (0 : E) 1)ᶜ)) atTop (𝓝 0) := by
        simpa only [add_zero] using hball_lim.add hcompl_lim
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hadd0 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) hcomb
  have hw₀_mem := memLp_norm_neg_rpow_mul_abs_rpow_of_ae_le
    hb0 hr_pos hm_pos hM_pos hbm_lt_N hm_low w₀ hw₀_ae_M
  obtain ⟨A_bdd, hA_bdd⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto a ha)
  set A₀ : ℝ := max A_bdd 1
  have htri : ∀ n, eLpNorm (fun x : E ↦
      a n * ‖x‖ ^ (-b) * |w n x| ^ r - a₀ * ‖x‖ ^ (-b) * |w₀ x| ^ r) (ENNReal.ofReal m) volume ≤
      ENNReal.ofReal A₀ * eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
        (ENNReal.ofReal m) volume +
      ENNReal.ofReal |a n - a₀| * eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r)
        (ENNReal.ofReal m) volume := fun n ↦ by
    have heq : (fun x : E ↦ a n * ‖x‖ ^ (-b) * |w n x| ^ r - a₀ * ‖x‖ ^ (-b) * |w₀ x| ^ r) =
        (a n • fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r)) +
        ((a n - a₀) • fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    refine (eLpNorm_add_le hm_ge1_enn).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
      have := hA_bdd (a n) (mem_range_self n)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have hrhs_tot : Tendsto (fun n ↦
      ENNReal.ofReal A₀ * eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
        (ENNReal.ofReal m) volume +
      ENNReal.ofReal |a n - a₀| * eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r)
        (ENNReal.ofReal m) volume) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal A₀ *
        eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * (|w n x| ^ r - |w₀ x| ^ r))
          (ENNReal.ofReal m) volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hdiff_core (Or.inr ENNReal.ofReal_ne_top)
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal |a n - a₀| *
        eLpNorm (fun x : E ↦ ‖x‖ ^ (-b) * |w₀ x| ^ r) (ENNReal.ofReal m) volume) atTop (𝓝 0) := by
      have ha0 : Tendsto (fun n ↦ |a n - a₀|) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp ha
      have hof : Tendsto (fun n ↦ ENNReal.ofReal |a n - a₀|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha0
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hof (Or.inr hw₀_mem.eLpNorm_ne_top)
    simpa only [add_zero] using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tot
    (fun _ ↦ zero_le) htri

end SingularWeightedConvergence

section ResolventExponents

/-- Existence of Hölder-conjugate resolvent exponents `(m, q)` for `0 < s`, `2 * s < dim E`, and
`0 < b < 2 * s`: there exist `m ∈ (max 1 (N / (2 * s)), N / b)` and `q ∈ (1, N / (N - 2 * s))`
with `m.HolderConjugate q`, and every such `m` satisfies the exterior integrability threshold
`2 * N / (N * (1 + 2 * (2 * s - b) / N) + 2 * b) < m`. -/
theorem exists_resolvent_holderConjugate_exponents {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s b : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E) (hb0 : 0 < b) (hbs : b < 2 * s) :
    let N := (Module.finrank ℝ E : ℝ)
    let r := 1 + 2 * (2 * s - b) / N
    ∃ m q : ℝ, 1 < m ∧ m < N / b ∧ 2 * N / (N * r + 2 * b) < m ∧
      1 < q ∧ q < N / (N - 2 * s) ∧ m.HolderConjugate q := by
  intro N r
  have hN_pos : 0 < N := by linarith
  have hsub_pos : 0 < N - 2 * s := sub_pos.mpr hN
  have h2s_pos : 0 < 2 * s := by linarith
  have hlow_lt_high : N / (2 * s) < N / b :=
    div_lt_div_of_pos_left hN_pos hb0 hbs
  have h1_lt_low : 1 < N / (2 * s) := (one_lt_div h2s_pos).mpr hN
  obtain ⟨m, hm_gt, hm_lt⟩ := exists_between hlow_lt_high
  have hm_gt1 : 1 < m := h1_lt_low.trans hm_gt
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt1
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt1
  set q : ℝ := m / (m - 1)
  have hq_gt1 : 1 < q := (one_lt_div hm1_pos).mpr (by linarith)
  have hmq : m.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hm_gt1, by dsimp [q]; field_simp [hm_pos.ne', hm1_pos.ne']; ring⟩
  have hq_lt : q < N / (N - 2 * s) := by
    have hm_2s : N < m * (2 * s) := (div_lt_iff₀ h2s_pos).mp hm_gt
    dsimp [q]
    rw [div_lt_div_iff₀ hm1_pos hsub_pos]
    nlinarith
  have hm_r_low : 2 * N / (N * r + 2 * b) < m := by
    have hden_eq : N * r + 2 * b = N + 4 * s := by
      dsimp [r]; field_simp [hN_pos.ne']; ring
    rw [hden_eq]
    have hle : 2 * N / (N + 4 * s) < N / (2 * s) := by
      rw [div_lt_div_iff₀ (by positivity) h2s_pos]
      nlinarith
    exact hle.trans hm_gt
  exact ⟨m, q, hm_gt1, hm_lt, hm_r_low, hq_gt1, hq_lt, hmq⟩

end ResolventExponents

end TauCeti.RealFracSobolev
