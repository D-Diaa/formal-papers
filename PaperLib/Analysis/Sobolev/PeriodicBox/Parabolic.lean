module

public import PaperLib.Analysis.Sobolev.PeriodicBox.PowerSeries

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Semilinear Parabolic Half-Gevrey Well-Posedness and Global Mild Uniqueness

This module builds on `PeriodicBox.PowerSeries` and `PeriodicBox.BackwardHeat` to formalize local
forward well-posedness in the half-Gevrey class `θ = 1 / 2` and global `L²`-Lipschitz mild
uniqueness for semilinear reaction-diffusion equations `u_t + (I - Δ) u = F(u)` on
`PeriodicBoxSobolev`:

1. **Half-Gevrey conjugated operators**: `gevreyDampReal`, `continuous_gevreyDampReal_apply`,
   `halfDampHeatReal`, `halfDampMul`, norm bounds, multilinearity, strong continuity, and exact
   intertwining laws `gevreyDampReal_comp_halfDampHeatReal` and `gevreyDampReal_comp_halfDampMul`.
2. **Forward mild uniqueness and half-Gevrey local existence (`s > d / 2`)**: quantitative `L²`
   Grönwall stability `norm_forwardHeatMild_sub_le`, locally Lipschitz uniqueness
   `eqOn_of_isForwardHeatMild`, and contraction-mapping existence of a unique forward mild
   solution in `G^{s, t, 1/2}` for any entire power-series nonlinearity `entireEval c` via
   `exists_local_halfGevrey_forwardHeatMild`.

## Main declarations

* `PeriodicBox.gevreyDampReal`, `PeriodicBox.continuous_gevreyDampReal_apply`,
  `PeriodicBox.norm_gevreyDampReal_le`.
* `PeriodicBox.halfDampHeatReal`, `PeriodicBox.norm_halfDampHeatReal_le`,
  `PeriodicBox.continuous_halfDampHeatReal_apply`,
  `PeriodicBox.gevreyDampReal_comp_halfDampHeatReal`.
* `PeriodicBox.halfDampMul`, `PeriodicBox.norm_halfDampMul_le`,
  `PeriodicBox.add_halfDampMul`, `PeriodicBox.halfDampMul_add`, `PeriodicBox.sub_halfDampMul`,
  `PeriodicBox.halfDampMul_sub`, `PeriodicBox.continuous_halfDampMul_apply`,
  `PeriodicBox.gevreyDampReal_comp_halfDampMul`.
* `PeriodicBox.norm_forwardHeatMild_sub_le`, `PeriodicBox.eqOn_of_isForwardHeatMild`,
  `PeriodicBox.exists_local_halfGevrey_forwardHeatMild`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

section PrivateHelpers

variable {d : ℕ}

private lemma one_le_one_add_freqSq (L : Fin d → ℝ) (k : Fin d → ℤ) :
    1 ≤ 1 + freqSq L k :=
  le_add_of_nonneg_right (freqSq_nonneg L k)

private lemma one_add_freqSq_pos (L : Fin d → ℝ) (k : Fin d → ℤ) :
    0 < 1 + freqSq L k :=
  zero_lt_one.trans_le (one_le_one_add_freqSq L k)

private def absSobolev {L : Fin d → ℝ} {s : ℝ} (u : PeriodicBoxSobolev L s) :
    PeriodicBoxSobolev L s :=
  ⟨fun k ↦ (‖u.coeff k‖ : ℂ), u.memℓp.mono' fun k ↦ by simp [Complex.norm_real]⟩

@[simp] private lemma absSobolev_coeff {L : Fin d → ℝ} {s : ℝ} (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) : (absSobolev u).coeff k = (‖u.coeff k‖ : ℂ) := rfl

private lemma norm_absSobolev {L : Fin d → ℝ} {s : ℝ} (u : PeriodicBoxSobolev L s) :
    ‖absSobolev u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (hasSum_norm_sq (absSobolev u)).unique ?_
  convert hasSum_norm_sq u using 2 with k
  rw [absSobolev_coeff, Complex.norm_real, norm_norm]

private lemma norm_L2_le_of_ae_bound {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᵐ x ∂volume.restrict (boxDomain a b),
      ‖(toL2 a b hab u) x‖ ≤ M * ‖(toL2 a b hab v) x‖) : ‖u‖ ≤ M * ‖v‖ := by
  let μ := volume.restrict (boxDomain a b)
  have he : eLpNorm (toL2 a b hab u) 2 μ ≤
      ENNReal.ofReal M * eLpNorm (toL2 a b hab v) 2 μ := by
    have h1 := eLpNorm_mono_ae (p := 2) (g := M • (toL2 a b hab v : (Fin d → ℝ) → ℂ))
      (Lp.aestronglyMeasurable _) <| hle.mono fun x hx ↦ by
        rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM] at h1
  rw [← norm_toL2 a b hab u, ← norm_toL2 a b hab v, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

end PrivateHelpers

/-! ### 1. Half-Gevrey Conjugated Operators -/

section HalfGevreyOperators

variable {d : ℕ}

/-- Real-valued Sobolev restriction of the Gevrey damping operator `gevreyDamp`. -/
def gevreyDampReal (L : Fin d → ℝ) (s σ θ : ℝ) :
    realSubmodule L s →L[ℝ] realSubmodule L s :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨gevreyDamp L s σ θ w.1, by
        rw [mem_realSubmodule]; ext k
        rw [conj_coeff, gevreyDamp_def, gevreyDamp_def, freqSq_neg, _root_.map_mul,
          Complex.conj_ofReal, ← conj_coeff, mem_realSubmodule.1 w.2]⟩
      map_add' := fun u v ↦ Subtype.ext ((gevreyDamp L s σ θ).map_add u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext <| by
        change gevreyDamp L s σ θ (r • u.1) = r • gevreyDamp L s σ θ u.1
        rw [← Complex.coe_smul, ← Complex.coe_smul, (gevreyDamp L s σ θ).map_smul] }
    1 fun w ↦ by
      rcases le_total 0 σ with hσ | hσ
      · change ‖gevreyDamp L s σ θ w.1‖ ≤ 1 * ‖w.1‖
        exact (norm_gevreyDamp_le hσ w.1).trans_eq (one_mul _).symm
      · change ‖gevreyDamp L s σ θ w.1‖ ≤ 1 * ‖w.1‖
        have heq : gevreyDamp L s σ θ w.1 = w.1 := by
          ext k; simp [gevreyDamp_def, max_eq_right hσ]
        rw [heq, one_mul]

@[simp] theorem coe_gevreyDampReal (L : Fin d → ℝ) (s σ θ : ℝ) (w : realSubmodule L s) :
    ((gevreyDampReal L s σ θ w : realSubmodule L s) : PeriodicBoxSobolev L s) =
      gevreyDamp L s σ θ (w : PeriodicBoxSobolev L s) := by rfl

/-- Contraction bound `‖gevreyDampReal L s σ θ w‖ ≤ ‖w‖`. -/
theorem norm_gevreyDampReal_le (L : Fin d → ℝ) (s σ θ : ℝ) (w : realSubmodule L s) :
    ‖gevreyDampReal L s σ θ w‖ ≤ ‖w‖ := by
  rcases le_total 0 σ with hσ | hσ
  · exact norm_gevreyDamp_le hσ w.1
  · change ‖gevreyDamp L s σ θ w.1‖ ≤ ‖w.1‖
    have heq : gevreyDamp L s σ θ w.1 = w.1 := by
      ext k; simp [gevreyDamp_def, max_eq_right hσ]
    rw [heq]

@[simp] theorem gevreyDampReal_zero (L : Fin d → ℝ) (s θ : ℝ) (w : realSubmodule L s) :
    gevreyDampReal L s 0 θ w = w := by
  apply Subtype.ext; ext k; simp [coe_gevreyDampReal]

/-- Strong continuity of `σ ↦ gevreyDampReal L s σ θ w` on `ℝ`. -/
theorem continuous_gevreyDampReal_apply (L : Fin d → ℝ) (s θ : ℝ) (w : realSubmodule L s) :
    Continuous fun σ : ℝ ↦ gevreyDampReal L s σ θ w := by
  rw [continuous_induced_rng, continuous_iff_continuousAt]
  intro σ₀
  dsimp only [Function.comp_def]
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ 4 * (normWeight L s k * ‖w.1.coeff k‖) ^ 2)
    ((hasSum_norm_sq w.1).summable.mul_left 4 |>.congr fun k ↦ by
      rw [mul_pow, normWeight_sq]) (fun k ↦ ?_) (Eventually.of_forall fun σ k ↦ ?_)
  · simp only [coe_gevreyDampReal, gevreyDamp_def]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_id.max continuous_const).neg.mul continuous_const))).mul
      continuous_const).continuousAt
  · simp only [coe_gevreyDampReal, gevreyDamp_def]
    have hbd (z : ℝ) : Real.exp (-max z 0 * (1 + freqSq L k) ^ θ) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_right _ _))
        (Real.rpow_nonneg (one_add_freqSq_pos L k).le _))
    have hdiff : ‖(Real.exp (-max σ 0 * (1 + freqSq L k) ^ θ) : ℂ) * w.1.coeff k -
        (Real.exp (-max σ₀ 0 * (1 + freqSq L k) ^ θ) : ℂ) * w.1.coeff k‖ ≤
        2 * ‖w.1.coeff k‖ := by
      rw [← _root_.sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      linarith [hbd σ, hbd σ₀]
    have hmul : normWeight L s k * ‖(Real.exp _ : ℂ) * w.1.coeff k -
        (Real.exp _ : ℂ) * w.1.coeff k‖ ≤ 2 * (normWeight L s k * ‖w.1.coeff k‖) :=
      (mul_le_mul_of_nonneg_left hdiff (normWeight_nonneg L s k)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) hmul 2).trans_eq
      (by ring)

private lemma halfDampHeat_mult_le_one (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) - (1 + freqSq L k))) ≤ 1 := by
  have hk1 : 1 ≤ 1 + freqSq L k := one_le_one_add_freqSq L k
  have hle : (1 + freqSq L k) ^ (1 / 2 : ℝ) ≤ (1 + freqSq L k) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  rw [Real.rpow_one] at hle
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (le_max_right t 0) (sub_nonpos.2 hle))

private lemma halfDampHeat_memℓp (L : Fin d → ℝ) (s t : ℝ) (w : realSubmodule L s) :
    Memℓp (fun k ↦ normWeight L s k •
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) - (1 + freqSq L k))) : ℂ) *
        w.1.coeff k)) 2 := by
  refine w.1.memℓp.mono' fun k ↦ ?_
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (halfDampHeat_mult_le_one L t k)) (norm_nonneg _)

private lemma norm_halfDampHeatReal_aux (L : Fin d → ℝ) (s t : ℝ) (w : realSubmodule L s) :
    ‖(⟨fun k ↦ (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        (1 + freqSq L k))) : ℂ) * w.1.coeff k, halfDampHeat_memℓp L s t w⟩ :
        PeriodicBoxSobolev L s)‖ ≤ 1 * ‖w.1‖ := by
  have hsq : ‖(⟨fun k ↦ (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      (1 + freqSq L k))) : ℂ) * w.1.coeff k, halfDampHeat_memℓp L s t w⟩ :
      PeriodicBoxSobolev L s)‖ ^ 2 ≤ (1 * ‖w.1‖) ^ 2 := by
    rw [one_mul]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq w.1)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have h1 : Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) - (1 + freqSq L k))) ^ 2 ≤
        1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (Real.exp_pos _).le (halfDampHeat_mult_le_one L t k) 2
    have hnn : 0 ≤ boxVol L * (1 + freqSq L k) ^ s :=
      mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (one_add_freqSq_pos L k).le s)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hnn).trans_eq
      (by ring)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Half-Gevrey damped heat propagator `exp(max t 0 * ((I - Δ)^{1/2} - (I - Δ)))` on
`realSubmodule L s`. -/
def halfDampHeatReal (L : Fin d → ℝ) (s t : ℝ) :
    realSubmodule L s →L[ℝ] realSubmodule L s :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨⟨fun k ↦ (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
          (1 + freqSq L k))) : ℂ) * w.1.coeff k, halfDampHeat_memℓp L s t w⟩, by
        rw [mem_realSubmodule]; ext k
        rw [conj_coeff]; dsimp only
        rw [freqSq_neg, _root_.map_mul, Complex.conj_ofReal, ← conj_coeff,
          mem_realSubmodule.1 w.2]⟩
      map_add' := fun u v ↦ Subtype.ext <| by ext k; simp [_root_.mul_add]
      map_smul' := fun r u ↦ Subtype.ext <| by ext k; simp [mul_left_comm] }
    1 fun w ↦ norm_halfDampHeatReal_aux L s t w

@[simp] theorem halfDampHeatReal_coeff (L : Fin d → ℝ) (s t : ℝ) (w : realSubmodule L s)
    (k : Fin d → ℤ) :
    (halfDampHeatReal L s t w).1.coeff k =
      (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) - (1 + freqSq L k))) : ℂ) *
        w.1.coeff k := by rfl

/-- Contraction bound `‖halfDampHeatReal L s t w‖ ≤ ‖w‖`. -/
theorem norm_halfDampHeatReal_le (L : Fin d → ℝ) (s t : ℝ) (w : realSubmodule L s) :
    ‖halfDampHeatReal L s t w‖ ≤ ‖w‖ :=
  (norm_halfDampHeatReal_aux L s t w).trans_eq (one_mul _)

/-- Strong continuity of `t ↦ halfDampHeatReal L s t w` on `ℝ`. -/
theorem continuous_halfDampHeatReal_apply (L : Fin d → ℝ) (s : ℝ) (w : realSubmodule L s) :
    Continuous fun t : ℝ ↦ halfDampHeatReal L s t w := by
  rw [continuous_induced_rng, continuous_iff_continuousAt]
  intro t₀
  dsimp only [Function.comp_def]
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ 4 * (normWeight L s k * ‖w.1.coeff k‖) ^ 2)
    ((hasSum_norm_sq w.1).summable.mul_left 4 |>.congr fun k ↦ by
      rw [mul_pow, normWeight_sq]) (fun k ↦ ?_) (Eventually.of_forall fun t k ↦ ?_)
  · simp only [halfDampHeatReal_coeff]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_id.max continuous_const).mul continuous_const))).mul
      continuous_const).continuousAt
  · simp only [halfDampHeatReal_coeff]
    have hdiff : ‖(Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        (1 + freqSq L k))) : ℂ) * w.1.coeff k -
        (Real.exp (max t₀ 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) - (1 + freqSq L k))) : ℂ) *
          w.1.coeff k‖ ≤ 2 * ‖w.1.coeff k‖ := by
      rw [← _root_.sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (norm_nonneg _)
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      linarith [halfDampHeat_mult_le_one L t k, halfDampHeat_mult_le_one L t₀ k]
    have h1 : normWeight L s k * ‖(Real.exp _ : ℂ) * w.1.coeff k -
        (Real.exp _ : ℂ) * w.1.coeff k‖ ≤ 2 * (normWeight L s k * ‖w.1.coeff k‖) :=
      (mul_le_mul_of_nonneg_left hdiff (normWeight_nonneg L s k)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) h1 2).trans_eq
      (by ring)

/-- Exact intertwining `gevreyDampReal (σ + t) (halfDampHeatReal t w) = heatSemigroupReal t
(gevreyDampReal σ w)` for `σ ≥ 0` and `t ≥ 0`. -/
theorem gevreyDampReal_comp_halfDampHeatReal (L : Fin d → ℝ) (s : ℝ) {σ t : ℝ} (hσ : 0 ≤ σ)
    (ht : 0 ≤ t) (w : realSubmodule L s) :
    gevreyDampReal L s (σ + t) (1 / 2) (halfDampHeatReal L s t w) =
      heatSemigroupReal L s t (gevreyDampReal L s σ (1 / 2) w) := by
  apply Subtype.ext; ext k
  rw [coe_gevreyDampReal, gevreyDamp_coeff (add_nonneg hσ ht), halfDampHeatReal_coeff,
    max_eq_left ht, coe_heatSemigroupReal, heatSemigroup_coeff ht, coe_gevreyDampReal,
    gevreyDamp_coeff hσ, ← _root_.mul_assoc, ← _root_.mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
  congr 3; ring

private lemma halfDampMul_exp_le_one (L : Fin d → ℝ) (t : ℝ) (k m : Fin d → ℤ) :
    Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) ≤ 1 := by
  have hsub := one_add_freqSq_rpow_add_le L (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl m (k - m)
  rw [add_sub_cancel] at hsub
  exact Real.exp_le_one_iff.2
    (mul_nonpos_of_nonneg_of_nonpos (le_max_right t 0) (sub_nonpos.2 hsub))

private lemma halfDampMul_coeff_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u v : realSubmodule L s) (k : Fin d → ℤ) :
    ‖∑' m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u.1.coeff m * v.1.coeff (k - m)‖ ≤
      ‖(mul hs (absSobolev u.1) (absSobolev v.1)).coeff k‖ := by
  have hs0 : Summable fun m ↦ ‖(Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
      u.1.coeff m * v.1.coeff (k - m)‖ := by
    refine (summable_norm_coeff_mul hs u.1 v.1 k).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      _root_.mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (halfDampMul_exp_le_one L t k m)
  have h1 : ‖∑' m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
      u.1.coeff m * v.1.coeff (k - m)‖ ≤
      ∑' m, ‖u.1.coeff m‖ * ‖v.1.coeff (k - m)‖ := by
    refine (norm_tsum_le_tsum_norm hs0).trans (Summable.tsum_le_tsum (fun m ↦ ?_) hs0
      (summable_norm_coeff_mul hs u.1 v.1 k))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      _root_.mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (halfDampMul_exp_le_one L t k m)
  have hhas : HasSum (fun m ↦ ((‖u.1.coeff m‖ * ‖v.1.coeff (k - m)‖ : ℝ) : ℂ))
      ((∑' m, ‖u.1.coeff m‖ * ‖v.1.coeff (k - m)‖ : ℝ) : ℂ) :=
    (summable_norm_coeff_mul hs u.1 v.1 k).hasSum.mapL Complex.ofRealCLM
  have heq : (mul hs (absSobolev u.1) (absSobolev v.1)).coeff k =
      ((∑' m, ‖u.1.coeff m‖ * ‖v.1.coeff (k - m)‖ : ℝ) : ℂ) := by
    rw [mul_coeff]
    refine (tsum_congr fun m ↦ ?_).trans hhas.tsum_eq
    simp only [absSobolev_coeff, Complex.ofReal_mul]
  rwa [heq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]

/-- Half-Gevrey conjugated Fourier convolution product on `realSubmodule L s` (`s > d / 2`). -/
def halfDampMul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u v : realSubmodule L s) : realSubmodule L s :=
  ⟨⟨fun k ↦ ∑' m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
      u.1.coeff m * v.1.coeff (k - m), by
    refine (mul hs (absSobolev u.1) (absSobolev v.1)).memℓp.mono' fun k ↦ ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (normWeight_nonneg L s k)]
    exact mul_le_mul_of_nonneg_left (halfDampMul_coeff_le hs t u v k) (normWeight_nonneg L s k)⟩,
  by
    rw [mem_realSubmodule]; ext k
    simp only [conj_coeff]
    rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, map_mul, Complex.conj_ofReal]
    have hkm : -k - -m = -(k - m) := by abel
    have hu : starRingEnd ℂ (u.1.coeff (-m)) = u.1.coeff m := by
      rw [← conj_coeff, mem_realSubmodule.1 u.2]
    have hv : starRingEnd ℂ (v.1.coeff (-(k - m))) = v.1.coeff (k - m) := by
      rw [← conj_coeff, mem_realSubmodule.1 v.2]
    rw [hkm, hu, hv, freqSq_neg, freqSq_neg, freqSq_neg]⟩

@[simp] theorem halfDampMul_coeff {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u v : realSubmodule L s) (k : Fin d → ℤ) :
    (halfDampMul hs t u v).1.coeff k =
      ∑' m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u.1.coeff m * v.1.coeff (k - m) := by rfl

/-- Banach-algebra bound `‖halfDampMul hs t u v‖ ≤ algConst L s * ‖u‖ * ‖v‖`. -/
theorem norm_halfDampMul_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u v : realSubmodule L s) :
    ‖halfDampMul hs t u v‖ ≤ algConst L s * ‖u‖ * ‖v‖ := by
  have hsq : ‖(halfDampMul hs t u v : PeriodicBoxSobolev L s)‖ ^ 2 ≤
      ‖mul hs (absSobolev u.1) (absSobolev v.1)‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq _)
      (hasSum_norm_sq (mul hs (absSobolev u.1) (absSobolev v.1)))
    have hbd := halfDampMul_coeff_le hs t u v k
    have hnn : 0 ≤ boxVol L * (1 + freqSq L k) ^ s :=
      mul_nonneg (boxVol_pos L).le (Real.rpow_nonneg (one_add_freqSq_pos L k).le s)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) hnn
  have hn : ‖halfDampMul hs t u v‖ ≤ ‖mul hs (absSobolev u.1) (absSobolev v.1)‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  exact hn.trans ((norm_mul_le hs (absSobolev u.1) (absSobolev v.1)).trans_eq
    (by rw [norm_absSobolev, norm_absSobolev]; rfl))

private lemma summable_halfDampMul_term {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u v : realSubmodule L s) (k : Fin d → ℤ) :
    Summable fun m ↦
      (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u.1.coeff m * v.1.coeff (k - m) := by
  refine (summable_norm_coeff_mul hs u.1 v.1 k).of_norm_bounded fun m ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    _root_.mul_assoc]
  exact mul_le_of_le_one_left
    (mul_nonneg (norm_nonneg (u.1.coeff m)) (norm_nonneg (v.1.coeff (k - m))))
    (halfDampMul_exp_le_one L t k m)

/-- Additivity of `halfDampMul` in its first (left) argument. -/
theorem add_halfDampMul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u₁ u₂ v : realSubmodule L s) :
    halfDampMul hs t (u₁ + u₂) v = halfDampMul hs t u₁ v + halfDampMul hs t u₂ v := by
  apply Subtype.ext; ext k; simp only [Submodule.coe_add, add_coeff, halfDampMul_coeff]
  have h1 : ∀ m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
      (u₁.1.coeff m + u₂.1.coeff m) * v.1.coeff (k - m) =
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u₁.1.coeff m * v.1.coeff (k - m)) +
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u₂.1.coeff m * v.1.coeff (k - m)) := fun m ↦ by ring
  simp_rw [h1]
  exact (summable_halfDampMul_term hs t u₁ v k).tsum_add (summable_halfDampMul_term hs t u₂ v k)

/-- Additivity of `halfDampMul` in its second (right) argument. -/
theorem halfDampMul_add {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u v₁ v₂ : realSubmodule L s) :
    halfDampMul hs t u (v₁ + v₂) = halfDampMul hs t u v₁ + halfDampMul hs t u v₂ := by
  apply Subtype.ext; ext k; simp only [Submodule.coe_add, add_coeff, halfDampMul_coeff]
  have h1 : ∀ m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
      u.1.coeff m * (v₁.1.coeff (k - m) + v₂.1.coeff (k - m)) =
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u.1.coeff m * v₁.1.coeff (k - m)) +
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u.1.coeff m * v₂.1.coeff (k - m)) := fun m ↦ by ring
  simp_rw [h1]
  exact (summable_halfDampMul_term hs t u v₁ k).tsum_add (summable_halfDampMul_term hs t u v₂ k)

/-- Subtractivity of `halfDampMul` in its first (left) argument. -/
theorem sub_halfDampMul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u₁ u₂ v : realSubmodule L s) :
    halfDampMul hs t (u₁ - u₂) v = halfDampMul hs t u₁ v - halfDampMul hs t u₂ v := by
  apply Subtype.ext; ext k; simp only [Submodule.coe_sub, sub_coeff, halfDampMul_coeff]
  have h1 : ∀ m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
      (u₁.1.coeff m - u₂.1.coeff m) * v.1.coeff (k - m) =
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u₁.1.coeff m * v.1.coeff (k - m)) -
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u₂.1.coeff m * v.1.coeff (k - m)) := fun m ↦ by ring
  simp_rw [h1]
  exact (summable_halfDampMul_term hs t u₁ v k).tsum_sub (summable_halfDampMul_term hs t u₂ v k)

/-- Subtractivity of `halfDampMul` in its second (right) argument. -/
theorem halfDampMul_sub {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (u v₁ v₂ : realSubmodule L s) :
    halfDampMul hs t u (v₁ - v₂) = halfDampMul hs t u v₁ - halfDampMul hs t u v₂ := by
  apply Subtype.ext; ext k; simp only [Submodule.coe_sub, sub_coeff, halfDampMul_coeff]
  have h1 : ∀ m, (Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
      u.1.coeff m * (v₁.1.coeff (k - m) - v₂.1.coeff (k - m)) =
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u.1.coeff m * v₁.1.coeff (k - m)) -
      ((Real.exp (max t 0 * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
        ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)))) : ℂ) *
        u.1.coeff m * v₂.1.coeff (k - m)) := fun m ↦ by ring
  simp_rw [h1]
  exact (summable_halfDampMul_term hs t u v₁ k).tsum_sub (summable_halfDampMul_term hs t u v₂ k)

/-- Strong continuity of `t ↦ halfDampMul hs t u v` on `ℝ`. -/
theorem continuous_halfDampMul_apply {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u v : realSubmodule L s) : Continuous fun t : ℝ ↦ halfDampMul hs t u v := by
  let p := mul hs (absSobolev u.1) (absSobolev v.1)
  rw [continuous_induced_rng, continuous_iff_continuousAt]
  intro t₀
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ 4 * (normWeight L s k * ‖p.coeff k‖) ^ 2)
    ((hasSum_norm_sq p).summable.mul_left 4 |>.congr fun k ↦ by
      rw [mul_pow, normWeight_sq]) (fun k ↦ ?_) (Eventually.of_forall fun t k ↦ ?_)
  · refine continuous_tsum (fun m ↦ ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_id.max continuous_const).mul continuous_const))).mul continuous_const).mul
        continuous_const) (summable_norm_coeff_mul hs u.1 v.1 k) (fun m t ↦ ?_) |>.continuousAt
    dsimp only [Function.comp_def, Pi.mul_apply, id_eq]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      _root_.mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (halfDampMul_exp_le_one L t k m)
  · have hdiff : ‖(halfDampMul hs t u v).1.coeff k - (halfDampMul hs t₀ u v).1.coeff k‖ ≤
        2 * ‖p.coeff k‖ := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := halfDampMul_coeff_le hs t u v k
      have h2 := halfDampMul_coeff_le hs t₀ u v k
      rw [halfDampMul_coeff, halfDampMul_coeff]
      exact (add_le_add h1 h2).trans_eq (two_mul _).symm
    have hmul : normWeight L s k * ‖(halfDampMul hs t u v).1.coeff k -
        (halfDampMul hs t₀ u v).1.coeff k‖ ≤ 2 * (normWeight L s k * ‖p.coeff k‖) :=
      (mul_le_mul_of_nonneg_left hdiff (normWeight_nonneg L s k)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) hmul 2).trans_eq
      (by ring)

/-- Exact half-Gevrey conjugation law `gevreyDampReal t (halfDampMul t u v) = mulReal
(gevreyDampReal t u) (gevreyDampReal t v)` for `t ≥ 0`. -/
theorem gevreyDampReal_comp_halfDampMul {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {t : ℝ} (ht : 0 ≤ t) (u v : realSubmodule L s) :
    gevreyDampReal L s t (1 / 2) (halfDampMul hs t u v) =
      mulReal hs (gevreyDampReal L s t (1 / 2) u) (gevreyDampReal L s t (1 / 2) v) := by
  apply Subtype.ext; ext k
  rw [coe_gevreyDampReal, gevreyDamp_coeff ht, halfDampMul_coeff, coe_mulReal, mul_coeff,
    ← (summable_halfDampMul_term hs t u v k).tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [coe_gevreyDampReal, coe_gevreyDampReal, gevreyDamp_coeff ht, gevreyDamp_coeff ht,
    max_eq_left ht, ← _root_.mul_assoc, ← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have heq : -t * (1 + freqSq L k) ^ (1 / 2 : ℝ) + t * ((1 + freqSq L k) ^ (1 / 2 : ℝ) -
      ((1 + freqSq L m) ^ (1 / 2 : ℝ) + (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ))) =
      (-t * (1 + freqSq L m) ^ (1 / 2 : ℝ)) + (-t * (1 + freqSq L (k - m)) ^ (1 / 2 : ℝ)) := by
    ring
  rw [heq, Real.exp_add, Complex.ofReal_mul]; ring

end HalfGevreyOperators

/-! ### 2. Forward Mild Uniqueness and Half-Gevrey Local Existence (`s > d / 2`) -/

section ForwardHalfGevrey

variable {d : ℕ}

private def dampedUnit (L : Fin d → ℝ) (s t : ℝ) : realSubmodule L s :=
  Real.exp (max t 0) • unitReal L s

private lemma gevreyDampReal_dampedUnit (L : Fin d → ℝ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    gevreyDampReal L s t (1 / 2) (dampedUnit L s t) = unitReal L s := by
  apply Subtype.ext; ext k
  rw [coe_gevreyDampReal, gevreyDamp_coeff ht, dampedUnit, SetLike.val_smul, real_smul_coeff,
    coe_unitReal, single_coeff]
  split_ifs with hk
  · subst hk
    simp only [freqSq_zero, add_zero, Real.one_rpow, mul_one]
    rw [max_eq_left ht, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one]
  · simp

private def dampedPowSucc {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (w : realSubmodule L s) : ℕ → realSubmodule L s
  | 0 => w
  | n + 1 => halfDampMul hs t w (dampedPowSucc hs t w n)

private lemma continuousOn_halfDampMul_comp {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {a b : ℝ} {u v : ℝ → realSubmodule L s} (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) :
    ContinuousOn (fun t ↦ halfDampMul hs t (u t) (v t)) (Icc a b) := by
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hC : 0 ≤ algConst L s := algConst_nonneg L s
  let K : ℝ := algConst L s * (max Mu 0 + max Mv 0) + 1
  have hK : 0 < K := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1
    ((continuous_halfDampMul_apply hs (u t₀) (v t₀)).continuousAt.continuousWithinAt)
    (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hu t₀ ht₀) (ε / (4 * K)) (by positivity)
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.1 (hv t₀ ht₀) (ε / (4 * K)) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have h1' : ‖halfDampMul hs t (u t₀) (v t₀) - halfDampMul hs t₀ (u t₀) (v t₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact h1 ht (hdist.trans_le (min_le_left _ _))
  have hdu : ‖u t - u t₀‖ < ε / (4 * K) := by
    rw [← dist_eq_norm]; exact h2 ht (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdv : ‖v t - v t₀‖ < ε / (4 * K) := by
    rw [← dist_eq_norm]; exact h3 ht (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsplit : halfDampMul hs t (u t) (v t) - halfDampMul hs t₀ (u t₀) (v t₀) =
      halfDampMul hs t (u t - u t₀) (v t) + halfDampMul hs t (u t₀) (v t - v t₀) +
        (halfDampMul hs t (u t₀) (v t₀) - halfDampMul hs t₀ (u t₀) (v t₀)) := by
    rw [sub_halfDampMul, halfDampMul_sub]; abel
  have ha : ‖halfDampMul hs t (u t - u t₀) (v t)‖ < ε / 4 := by
    have hv_le : algConst L s * ‖v t‖ ≤ K := by
      calc
        algConst L s * ‖v t‖ ≤ algConst L s * max Mv 0 :=
          mul_le_mul_of_nonneg_left ((hMv t ht).trans (le_max_left Mv 0)) hC
        _ ≤ K := by dsimp only [K]; nlinarith [le_max_right Mu 0]
    calc
      ‖halfDampMul hs t (u t - u t₀) (v t)‖ ≤ algConst L s * ‖u t - u t₀‖ * ‖v t‖ :=
        norm_halfDampMul_le hs t _ _
      _ = (algConst L s * ‖v t‖) * ‖u t - u t₀‖ := by ring
      _ ≤ K * ‖u t - u t₀‖ := mul_le_mul_of_nonneg_right hv_le (norm_nonneg _)
      _ < K * (ε / (4 * K)) := mul_lt_mul_of_pos_left hdu hK
      _ = ε / 4 := by field_simp [hK.ne']
  have hb : ‖halfDampMul hs t (u t₀) (v t - v t₀)‖ < ε / 4 := by
    have hu_le : algConst L s * ‖u t₀‖ ≤ K := by
      calc
        algConst L s * ‖u t₀‖ ≤ algConst L s * max Mu 0 :=
          mul_le_mul_of_nonneg_left ((hMu t₀ ht₀).trans (le_max_left Mu 0)) hC
        _ ≤ K := by dsimp only [K]; nlinarith [le_max_right Mv 0]
    calc
      ‖halfDampMul hs t (u t₀) (v t - v t₀)‖ ≤ algConst L s * ‖u t₀‖ * ‖v t - v t₀‖ :=
        norm_halfDampMul_le hs t _ _
      _ ≤ K * ‖v t - v t₀‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
      _ < K * (ε / (4 * K)) := mul_lt_mul_of_pos_left hdv hK
      _ = ε / 4 := by field_simp [hK.ne']
  rw [hsplit]
  have htri : ‖halfDampMul hs t (u t - u t₀) (v t) + halfDampMul hs t (u t₀) (v t - v t₀) +
      (halfDampMul hs t (u t₀) (v t₀) - halfDampMul hs t₀ (u t₀) (v t₀))‖ ≤
      ‖halfDampMul hs t (u t - u t₀) (v t)‖ + ‖halfDampMul hs t (u t₀) (v t - v t₀)‖ +
        ‖halfDampMul hs t (u t₀) (v t₀) - halfDampMul hs t₀ (u t₀) (v t₀)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma gevreyDampReal_dampedPowSucc {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {t : ℝ} (ht : 0 ≤ t) (w : realSubmodule L s) (n : ℕ) :
    gevreyDampReal L s t (1 / 2) (dampedPowSucc hs t w n) =
      powRealSucc hs (gevreyDampReal L s t (1 / 2) w) n := by
  induction n with
  | zero => simp [dampedPowSucc]
  | succ n ih =>
    rw [dampedPowSucc, powRealSucc_succ, gevreyDampReal_comp_halfDampMul hs ht, ih]

private lemma norm_dampedPowSucc_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (w : realSubmodule L s) (n : ℕ) :
    ‖dampedPowSucc hs t w n‖ ≤ (algConst L s * ‖w‖) ^ n * ‖w‖ := by
  induction n with
  | zero => simp [dampedPowSucc]
  | succ n ih =>
    calc
      ‖dampedPowSucc hs t w (n + 1)‖ = ‖halfDampMul hs t w (dampedPowSucc hs t w n)‖ := rfl
      _ ≤ algConst L s * ‖w‖ * ‖dampedPowSucc hs t w n‖ := norm_halfDampMul_le hs t _ _
      _ ≤ algConst L s * ‖w‖ * ((algConst L s * ‖w‖) ^ n * ‖w‖) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg (algConst_nonneg L s) (norm_nonneg w))
      _ = (algConst L s * ‖w‖) ^ (n + 1) * ‖w‖ := by ring

private lemma norm_dampedPowSucc_sub_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s) (t : ℝ)
    (w₁ w₂ : realSubmodule L s) (n : ℕ) :
    ‖dampedPowSucc hs t w₁ n - dampedPowSucc hs t w₂ n‖ ≤
      ((n : ℝ) + 1) * (algConst L s * max ‖w₁‖ ‖w₂‖) ^ n * ‖w₁ - w₂‖ := by
  let M : ℝ := max ‖w₁‖ ‖w₂‖
  have hC : 0 ≤ algConst L s := algConst_nonneg L s
  have h1M : ‖w₁‖ ≤ M := le_max_left _ _
  have h2M : ‖w₂‖ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (norm_nonneg w₁).trans h1M
  induction n with
  | zero => simp [dampedPowSucc]
  | succ n ih =>
    have hsplit : dampedPowSucc hs t w₁ (n + 1) - dampedPowSucc hs t w₂ (n + 1) =
        halfDampMul hs t (w₁ - w₂) (dampedPowSucc hs t w₁ n) +
          halfDampMul hs t w₂ (dampedPowSucc hs t w₁ n - dampedPowSucc hs t w₂ n) := by
      change halfDampMul hs t w₁ _ - halfDampMul hs t w₂ _ = _
      rw [sub_halfDampMul, halfDampMul_sub]; abel
    have ha : ‖halfDampMul hs t (w₁ - w₂) (dampedPowSucc hs t w₁ n)‖ ≤
        (algConst L s * M) ^ (n + 1) * ‖w₁ - w₂‖ := by
      calc
        ‖halfDampMul hs t (w₁ - w₂) (dampedPowSucc hs t w₁ n)‖
          ≤ algConst L s * ‖w₁ - w₂‖ * ‖dampedPowSucc hs t w₁ n‖ := norm_halfDampMul_le hs t _ _
        _ ≤ algConst L s * ‖w₁ - w₂‖ * ((algConst L s * M) ^ n * M) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (norm_nonneg _))
            exact (norm_dampedPowSucc_le hs t w₁ n).trans (mul_le_mul (pow_le_pow_left₀
              (mul_nonneg hC (norm_nonneg w₁)) (mul_le_mul_of_nonneg_left h1M hC) n)
              h1M (norm_nonneg w₁) (by positivity))
        _ = (algConst L s * M) ^ (n + 1) * ‖w₁ - w₂‖ := by ring
    have hb : ‖halfDampMul hs t w₂ (dampedPowSucc hs t w₁ n - dampedPowSucc hs t w₂ n)‖ ≤
        ((n : ℝ) + 1) * (algConst L s * M) ^ (n + 1) * ‖w₁ - w₂‖ := by
      calc
        ‖halfDampMul hs t w₂ (dampedPowSucc hs t w₁ n - dampedPowSucc hs t w₂ n)‖
          ≤ algConst L s * ‖w₂‖ * ‖dampedPowSucc hs t w₁ n - dampedPowSucc hs t w₂ n‖ :=
            norm_halfDampMul_le hs t _ _
        _ ≤ algConst L s * M * (((n : ℝ) + 1) * (algConst L s * M) ^ n * ‖w₁ - w₂‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2M hC) ih (norm_nonneg _) (by positivity)
        _ = ((n : ℝ) + 1) * (algConst L s * M) ^ (n + 1) * ‖w₁ - w₂‖ := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by push_cast; ring))

private def dampedSeries {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (c : ℕ → ℝ) (t : ℝ) (w : realSubmodule L s) : realSubmodule L s :=
  c 0 • dampedUnit L s t + ∑' n, c (n + 1) • dampedPowSucc hs t w n

private lemma summable_dampedSeries_terms {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : ℕ → ℝ} (hc : IsEntireRealSeries c) (t : ℝ) (w : realSubmodule L s) :
    Summable fun n ↦ c (n + 1) • dampedPowSucc hs t w n := by
  let r : ℝ := max (algConst L s * ‖w‖) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hbd : Summable fun n ↦ |c (n + 1)| * r ^ (n + 1) * ‖w‖ :=
    (((isEntireRealSeries_iff.mp hc) r (by positivity)).comp_injective Nat.succ_injective).mul_right
      ‖w‖
  refine Summable.of_norm_bounded hbd fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_dampedPowSucc_le hs t w n) (abs_nonneg _)).trans ?_
  have hrn : (algConst L s * ‖w‖) ^ n ≤ r ^ (n + 1) :=
    (pow_le_pow_left₀ (mul_nonneg (algConst_nonneg L s) (norm_nonneg w)) (le_max_left _ _) n).trans
      (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hr1)
  calc
    |c (n + 1)| * ((algConst L s * ‖w‖) ^ n * ‖w‖) ≤
        |c (n + 1)| * (r ^ (n + 1) * ‖w‖) := by gcongr
    _ = |c (n + 1)| * r ^ (n + 1) * ‖w‖ := by ring

private lemma gevreyDampReal_dampedSeries {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : ℕ → ℝ} (hc : IsEntireRealSeries c) {t : ℝ} (ht : 0 ≤ t) (w : realSubmodule L s) :
    gevreyDampReal L s t (1 / 2) (dampedSeries hs c t w) =
      powerSeriesReal hs c (gevreyDampReal L s t (1 / 2) w) := by
  let Φ := gevreyDampReal L s t (1 / 2)
  change Φ (c 0 • dampedUnit L s t + ∑' n, c (n + 1) • dampedPowSucc hs t w n) = _
  rw [map_add, map_smul, Φ.map_tsum (summable_dampedSeries_terms hs hc t w),
    gevreyDampReal_dampedUnit L s ht, powerSeriesReal_def]
  congr 1; refine tsum_congr fun n ↦ ?_
  rw [map_smul, gevreyDampReal_dampedPowSucc hs ht]

private lemma norm_dampedSeries_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : ℕ → ℝ} (hc : IsEntireRealSeries c) {R : ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {w : realSubmodule L s} (hw : ‖w‖ ≤ R) :
    ‖dampedSeries hs c t w‖ ≤ |c 0| * Real.exp 1 * ‖unitReal L s‖ +
      ∑' n : ℕ, |c (n + 1)| * (max (algConst L s * R) 1) ^ (n + 1) * R := by
  let r : ℝ := max (algConst L s * R) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hsum : Summable fun n : ℕ ↦ |c (n + 1)| * r ^ (n + 1) * R :=
    (((isEntireRealSeries_iff.mp hc) r (by positivity)).comp_injective Nat.succ_injective).mul_right
      R
  have h1 : ‖c 0 • dampedUnit L s t‖ ≤ |c 0| * Real.exp 1 * ‖unitReal L s‖ := by
    rw [dampedUnit, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), max_eq_left ht0]
    gcongr
  have h2 : ‖∑' n, c (n + 1) • dampedPowSucc hs t w n‖ ≤
      ∑' n : ℕ, |c (n + 1)| * r ^ (n + 1) * R := by
    have hterm (n : ℕ) :
        ‖c (n + 1) • dampedPowSucc hs t w n‖ ≤ |c (n + 1)| * r ^ (n + 1) * R := by
      rw [norm_smul, Real.norm_eq_abs]
      have hp : (algConst L s * ‖w‖) ^ n * ‖w‖ ≤ r ^ (n + 1) * R := by
        have hle : algConst L s * ‖w‖ ≤ r :=
          (mul_le_mul_of_nonneg_left hw (algConst_nonneg L s)).trans (le_max_left _ _)
        have hpow : (algConst L s * ‖w‖) ^ n ≤ r ^ (n + 1) :=
          (pow_le_pow_left₀ (mul_nonneg (algConst_nonneg L s) (norm_nonneg w)) hle n).trans
            (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hr1)
        exact mul_le_mul hpow hw (norm_nonneg w) (by positivity)
      exact (mul_le_mul_of_nonneg_left ((norm_dampedPowSucc_le hs t w n).trans hp)
        (abs_nonneg _)).trans_eq (by ring)
    have hsn : Summable fun n ↦ ‖c (n + 1) • dampedPowSucc hs t w n‖ :=
      hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hterm hsn hsum)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma norm_dampedSeries_sub_le {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : ℕ → ℝ} (hc : IsEntireRealSeries c) {R : ℝ} (hR : 0 ≤ R) (t : ℝ)
    {w₁ w₂ : realSubmodule L s} (hw₁ : ‖w₁‖ ≤ R) (hw₂ : ‖w₂‖ ≤ R) :
    ‖dampedSeries hs c t w₁ - dampedSeries hs c t w₂‖ ≤
      (∑' n : ℕ, ((n : ℝ) + 1) * |c (n + 1)| * (algConst L s * R) ^ n) * ‖w₁ - w₂‖ := by
  have hs1 := summable_dampedSeries_terms hs hc t w₁
  have hs2 := summable_dampedSeries_terms hs hc t w₂
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * |c (n + 1)| * (algConst L s * R) ^ n *
      ‖w₁ - w₂‖ :=
    (summable_succ_mul_abs_mul_pow hc (mul_nonneg (algConst_nonneg L s) hR)).mul_right _
  rw [dampedSeries, dampedSeries, add_sub_add_left_eq_sub, ← hs1.tsum_sub hs2]
  have hle : ∀ n, ‖c (n + 1) • dampedPowSucc hs t w₁ n - c (n + 1) • dampedPowSucc hs t w₂ n‖ ≤
      ((n : ℝ) + 1) * |c (n + 1)| * (algConst L s * R) ^ n * ‖w₁ - w₂‖ := fun n ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hC_alg : 0 ≤ algConst L s := algConst_nonneg L s
    have hbd := (norm_dampedPowSucc_sub_le hs t w₁ w₂ n).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (max_le hw₁ hw₂)
          hC_alg) n) (by positivity)) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)
  refine (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle)).trans ?_
  rw [← tsum_mul_right]
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle) hsum

private lemma continuousOn_dampedSeries {L : Fin d → ℝ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {c : ℕ → ℝ} (hc : IsEntireRealSeries c) {T : ℝ} {w : ℝ → realSubmodule L s}
    (hw : ContinuousOn w (Icc 0 T)) :
    ContinuousOn (fun t ↦ dampedSeries hs c t (w t)) (Icc 0 T) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let M : ℝ := max M₀ 0
  let r : ℝ := max (algConst L s * M) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hcont_pow : ∀ n : ℕ, ContinuousOn (fun t ↦ dampedPowSucc hs t (w t) n) (Icc 0 T) := by
    intro n; induction n with
    | zero => exact hw
    | succ n ih => exact continuousOn_halfDampMul_comp hs hw ih
  have hsum : Summable fun n : ℕ ↦ |c (n + 1)| * r ^ (n + 1) * M :=
    (((isEntireRealSeries_iff.mp hc) r (by positivity)).comp_injective Nat.succ_injective).mul_right
      M
  have h1 : ContinuousOn (fun t ↦ c 0 • dampedUnit L s t) (Icc 0 T) := by
    refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c 0) (Icc 0 T)).smul ?_
    exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (max t 0)).continuousOn).smul
      continuousOn_const
  refine h1.add (continuousOn_tsum (fun n ↦
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c (n + 1)) (Icc 0 T)).smul (hcont_pow n)) hsum
    fun n t ht ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hwt : ‖w t‖ ≤ M := (hM₀ t ht).trans (le_max_left _ _)
  have hp : (algConst L s * ‖w t‖) ^ n * ‖w t‖ ≤ r ^ (n + 1) * M := by
    have hpow : (algConst L s * ‖w t‖) ^ n ≤ r ^ (n + 1) :=
      (pow_le_pow_left₀ (mul_nonneg (algConst_nonneg L s) (norm_nonneg _))
        ((mul_le_mul_of_nonneg_left hwt (algConst_nonneg L s)).trans (le_max_left _ _)) n).trans
        (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hr1)
    exact mul_le_mul hpow hwt (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((norm_dampedPowSucc_le hs t (w t) n).trans hp)
    (abs_nonneg _)).trans_eq (by ring)

private lemma intervalIntegrable_halfDampHeatReal_dampedSeries {L : Fin d → ℝ} {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {c : ℕ → ℝ} (hc : IsEntireRealSeries c) {T : ℝ}
    {w : ℝ → realSubmodule L s} (hw : ContinuousOn w (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun τ ↦ halfDampHeatReal L s (t - τ) (dampedSeries hs c τ (w τ)))
      volume 0 t := by
  have hjoint : ContinuousOn (fun p : ℝ × realSubmodule L s ↦ halfDampHeatReal L s p.1 p.2)
      (Icc 0 T ×ˢ univ) := continuousOn_uncurry_of_stronglyContinuous_bdd
    (fun y ↦ (continuous_halfDampHeatReal_apply L s y).continuousOn)
    (fun τ _ y ↦ (norm_halfDampHeatReal_le L s τ y).trans_eq (one_mul _).symm)
  refine (hjoint.comp ((continuousOn_const.sub continuousOn_id).prodMk
    ((continuousOn_dampedSeries hs hc hw).mono ?_)) ?_).intervalIntegrable
  · rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  · intro τ hτ
    rw [uIcc_of_le ht.1] at hτ
    dsimp only [Pi.sub_apply, id_eq]
    exact ⟨⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩, mem_univ _⟩

/-- **Global `L²` stability and uniqueness for forward mild solutions** with locally Lipschitz `F`
on `[-M_emb, M_emb]`. -/
theorem norm_forwardHeatMild_sub_le {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {F : ℝ → ℝ} {hFc : Continuous F} {t₀ T M L_F : ℝ} (hLF : 0 ≤ L_F)
    (hF_lip : ∀ ξ₁ ξ₂,
      |ξ₁| ≤ embeddingConst (fun j ↦ b j - a j) s * M →
      |ξ₂| ≤ embeddingConst (fun j ↦ b j - a j) s * M →
      |F ξ₁ - F ξ₂| ≤ L_F * |ξ₁ - ξ₂|)
    {u v : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u)
    (hv : IsForwardHeatMild a b hab hs F hFc t₀ T v)
    (hu_bd : ∀ t ∈ Icc t₀ T, ‖u t‖ ≤ M) (hv_bd : ∀ t ∈ Icc t₀ T, ‖v t‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u t - v t)‖ ≤
      ‖inclusionReal (fun j ↦ b j - a j) (nonneg_of_div_two_lt hs) (u t₀ - v t₀)‖ *
        Real.exp (L_F * (t - t₀)) := by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  let ι := inclusionReal L hs0
  rw [isForwardHeatMild_def] at hu hv
  have hcomp_lip : ∀ τ ∈ Icc t₀ T,
      ‖realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs F hFc (v τ)‖ ≤
        L_F * ‖ι (u τ - v τ)‖ := fun τ hτ ↦ by
    refine norm_L2_le_of_ae_bound (hab := hab) hLF ?_
    filter_upwards [Lp.coeFn_sub (toL2 a b hab (realComposeReal a b hab hs F hFc (u τ)).1)
        (toL2 a b hab (realComposeReal a b hab hs F hFc (v τ)).1),
      toL2_realCompose_ae_eq a b hab hs F hFc (u τ).1,
      toL2_realCompose_ae_eq a b hab hs F hFc (v τ).1,
      toL2_inclusion_ae_eq_eval a b hab hs (u τ - v τ).1] with x hsub h1 h2 h3
    change ‖(toL2 a b hab ((realComposeReal a b hab hs F hFc (u τ) -
        realComposeReal a b hab hs F hFc (v τ) : realSubmodule (fun j ↦ b j - a j) 0) :
          PeriodicBoxSobolev (fun j ↦ b j - a j) 0)) x‖ ≤
      L_F * ‖(toL2 a b hab ((ι (u τ - v τ) : realSubmodule L 0) : PeriodicBoxSobolev L 0)) x‖
    rw [Submodule.coe_sub, map_sub, hsub, Pi.sub_apply, coe_realComposeReal,
      coe_realComposeReal, h1, h2, coe_inclusionReal, h3, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, ← realEval_def a b (u τ), ← realEval_def a b (v τ),
      eval_coe_realSubmodule a b (u τ - v τ), Complex.norm_real, Real.norm_eq_abs]
    have hux := (abs_realEval_le a b hs (u τ) x).trans
      (mul_le_mul_of_nonneg_left (hu_bd τ hτ) (embeddingConst_nonneg L s))
    have hvx := (abs_realEval_le a b hs (v τ) x).trans
      (mul_le_mul_of_nonneg_left (hv_bd τ hτ) (embeddingConst_nonneg L s))
    refine (hF_lip _ _ hux hvx).trans_eq (congrArg (L_F * ·) ?_)
    simp [realEval_def, eval_sub a b hs]
  have ht₀ : t₀ ∈ Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  let φ : ℝ → ℝ := fun r ↦ ‖ι (u (t₀ + r) - v (t₀ + r))‖
  have hφ_cont : ContinuousOn φ (Icc 0 (T - t₀)) := by
    refine (ι.continuous.comp_continuousOn ?_).norm
    exact (hu.1.sub hv.1).comp (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hineq : ∀ r ∈ Icc 0 (T - t₀),
      φ r ≤ ‖ι (u t₀ - v t₀)‖ + L_F * ∫ σ in (0 : ℝ)..r, φ σ := fun r hr ↦ by
    have htr : t₀ + r ∈ Icc t₀ T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hi1 := intervalIntegrable_heatSemigroupReal_realCompose (hab := hab) hs hFc ht₀ htr
      (by linarith [hr.1]) hu.1
    have hi2 := intervalIntegrable_heatSemigroupReal_realCompose (hab := hab) hs hFc ht₀ htr
      (by linarith [hr.1]) hv.1
    have hdu := hu.2 t₀ (t₀ + r) ht₀ htr (by linarith [hr.1])
    have hdv := hv.2 t₀ (t₀ + r) ht₀ htr (by linarith [hr.1])
    have hsub : ι (u (t₀ + r) - v (t₀ + r)) =
        heatSemigroupReal L 0 r (ι (u t₀ - v t₀)) +
          ∫ τ in t₀..(t₀ + r), heatSemigroupReal L 0 (t₀ + r - τ)
            (realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs F hFc (v τ)) := by
      rw [map_sub, hdu, hdv, add_sub_add_comm, add_sub_cancel_left, ← map_sub, ← map_sub ι,
        ← intervalIntegral.integral_sub hi1 hi2]
      congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; rw [← map_sub]
    have h1 : ‖heatSemigroupReal L 0 r (ι (u t₀ - v t₀))‖ ≤ ‖ι (u t₀ - v t₀)‖ :=
      norm_heatSemigroupReal_le_self hr.1 _
    have hcov : (∫ τ in t₀..(t₀ + r), ‖ι (u τ - v τ)‖) = ∫ σ in (0 : ℝ)..r, φ σ := by
      simpa only [φ, add_zero] using
        (intervalIntegral.integral_comp_add_left (f := fun τ ↦ ‖ι (u τ - v τ)‖) t₀
          (a := 0) (b := r)).symm
    have hsub_I : uIcc t₀ (t₀ + r) ⊆ Icc t₀ T := by
      rw [uIcc_of_le (by linarith [hr.1])]; exact Icc_subset_Icc_right (by linarith [hr.2])
    have hint_norm : ‖∫ τ in t₀..(t₀ + r), heatSemigroupReal L 0 (t₀ + r - τ)
        (realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs F hFc (v τ))‖ ≤
        L_F * ∫ σ in (0 : ℝ)..r, φ σ := by
      have hi_diff : IntervalIntegrable (fun τ ↦ heatSemigroupReal L 0 (t₀ + r - τ)
          (realComposeReal a b hab hs F hFc (u τ) - realComposeReal a b hab hs F hFc (v τ)))
          volume t₀ (t₀ + r) := by
        simpa only [map_sub] using hi1.sub hi2
      have hi_rhs : IntervalIntegrable (fun τ ↦ L_F * ‖ι (u τ - v τ)‖) volume t₀ (t₀ + r) :=
        ((ι.continuous.comp_continuousOn (hu.1.sub hv.1)).norm.mono hsub_I).const_mul L_F
          |>.intervalIntegrable
      calc
        ‖∫ τ in t₀..(t₀ + r), heatSemigroupReal L 0 (t₀ + r - τ) _‖
          ≤ ∫ τ in t₀..(t₀ + r), ‖heatSemigroupReal L 0 (t₀ + r - τ) _‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith [hr.1])
        _ ≤ ∫ τ in t₀..(t₀ + r), L_F * ‖ι (u τ - v τ)‖ := by
            refine intervalIntegral.integral_mono_on (by linarith [hr.1]) hi_diff.norm hi_rhs
              fun τ hτ ↦ ?_
            have hτT : τ ∈ Icc t₀ T := ⟨hτ.1, hτ.2.trans (by linarith [hr.2])⟩
            exact (norm_heatSemigroupReal_le_self (sub_nonneg.2 hτ.2) _).trans (hcomp_lip τ hτT)
        _ = L_F * ∫ τ in t₀..(t₀ + r), ‖ι (u τ - v τ)‖ := intervalIntegral.integral_const_mul _ _
        _ = L_F * ∫ σ in (0 : ℝ)..r, φ σ := by rw [hcov]
    dsimp only [φ]
    rw [hsub]
    exact (norm_add_le _ _).trans (add_le_add h1 hint_norm)
  have hres := norm_le_exp_of_volterra_ineq hLF hφ_cont hineq
    ⟨sub_nonneg.2 ht.1, sub_le_sub_right ht.2 t₀⟩
  simpa only [φ, add_sub_cancel] using hres

/-- Uniqueness of forward mild solutions matching at `t₀` for locally Lipschitz `F`. -/
theorem eqOn_of_isForwardHeatMild {a b : Fin d → ℝ} {hab : ∀ j, a j < b j} {s : ℝ}
    {hs : (d : ℝ) / 2 < s} {F : ℝ → ℝ} {hFc : Continuous F} {t₀ T : ℝ}
    (hF_loc : ∀ R ≥ 0, ∃ L_R ≥ 0, ∀ ξ₁ ξ₂, |ξ₁| ≤ R → |ξ₂| ≤ R →
      |F ξ₁ - F ξ₂| ≤ L_R * |ξ₁ - ξ₂|)
    {u v : ℝ → realSubmodule (fun j ↦ b j - a j) s}
    (hu : IsForwardHeatMild a b hab hs F hFc t₀ T u)
    (hv : IsForwardHeatMild a b hab hs F hFc t₀ T v)
    (ht₀ : u t₀ = v t₀) :
    EqOn u v (Icc t₀ T) := fun t ht ↦ by
  let L := fun j ↦ b j - a j
  have hs0 := nonneg_of_div_two_lt hs
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((isForwardHeatMild_def a b hab hs F hFc t₀ T u).1 hu).1
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((isForwardHeatMild_def a b hab hs F hFc t₀ T v).1 hv).1
  let M : ℝ := max (max Mu Mv) 0
  have hM : 0 ≤ M := le_max_right _ _
  let R : ℝ := embeddingConst L s * M
  obtain ⟨L_R, hLR, hFlip⟩ := hF_loc R (mul_nonneg (embeddingConst_nonneg L s) hM)
  have hbd := norm_forwardHeatMild_sub_le (hs := hs) hLR hFlip hu hv
    (fun τ hτ ↦ (hMu τ hτ).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun τ hτ ↦ (hMv τ hτ).trans ((le_max_right _ _).trans (le_max_left _ _))) ht
  rw [ht₀, sub_self, map_zero, norm_zero, MulZeroClass.zero_mul] at hbd
  exact sub_eq_zero.1
    (inclusionReal_injective hs0 ((norm_le_zero_iff.1 hbd).trans (map_zero _).symm))

/-- **Local forward well-posedness and half-Gevrey analyticity (`θ = 1 / 2`)** for any entire
nonlinearity `F = entireEval c` and initial data `g₀ ∈ Hˢ` (`s > d / 2`). -/
theorem exists_local_halfGevrey_forwardHeatMild {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (c : ℕ → ℝ) (hc : IsEntireRealSeries c)
    (g₀ : realSubmodule (fun j ↦ b j - a j) s) :
    ∃ T_star > 0, ∃ u : ℝ → realSubmodule (fun j ↦ b j - a j) s,
      u 0 = g₀ ∧
      IsForwardHeatMild a b hab hs (entireEval c) (continuous_entireEval c hc) 0 T_star u ∧
      (∀ t ∈ Icc 0 T_star,
        MemGevrey (fun j ↦ b j - a j) s t (1 / 2) (u t).1 ∧
          gevreyNorm (fun j ↦ b j - a j) s t (1 / 2) (u t).1 ≤ ‖g₀‖ + 1) ∧
      (∀ v : ℝ → realSubmodule (fun j ↦ b j - a j) s,
        IsForwardHeatMild a b hab hs (entireEval c) (continuous_entireEval c hc) 0 T_star v →
        v 0 = g₀ → ∀ t ∈ Icc 0 T_star, v t = u t) := by
  let L := fun j ↦ b j - a j
  let R : ℝ := ‖g₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let r : ℝ := max (algConst L s * R) 1
  let C_ser : ℝ := |c 0| * Real.exp 1 * ‖unitReal L s‖ +
    ∑' n : ℕ, |c (n + 1)| * r ^ (n + 1) * R
  let L_ser : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * |c (n + 1)| * (algConst L s * R) ^ n
  have hC_alg : 0 ≤ algConst L s := algConst_nonneg L s
  have hC_nn : 0 ≤ C_ser :=
    add_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hL_nn : 0 ≤ L_ser := tsum_nonneg fun _ ↦ by positivity
  let T_star : ℝ := min 1 (min (1 / (C_ser + 1)) (1 / (2 * (L_ser + 1))))
  have hT_pos : 0 < T_star := by positivity
  have hT1 : T_star ≤ 1 := min_le_left _ _
  have hTC : T_star * C_ser ≤ 1 := by
    have h1 : T_star ≤ 1 / (C_ser + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc
      T_star * C_ser ≤ (1 / (C_ser + 1)) * (C_ser + 1) :=
        mul_le_mul h1 (by linarith) hC_nn (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
  have hTL : T_star * L_ser ≤ 1 / 2 := by
    have h1 : T_star ≤ 1 / (2 * (L_ser + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      T_star * L_ser ≤ (1 / (2 * (L_ser + 1))) * (L_ser + 1) :=
        mul_le_mul h1 (by linarith) hL_nn (by positivity)
      _ = 1 / 2 := by field_simp
  let X := C(Icc 0 T_star, realSubmodule L s)
  let ext (w : X) (t : ℝ) : realSubmodule L s := w (projIcc 0 T_star hT_pos.le t)
  have hext_cont (w : X) : ContinuousOn (ext w) (Icc 0 T_star) :=
    (w.continuous.comp continuous_projIcc).continuousOn
  have hext_eq (w : X) {t : ℝ} (ht : t ∈ Icc 0 T_star) : ext w t = w ⟨t, ht⟩ := by
    simp [ext, projIcc_of_mem hT_pos.le ht]
  let S (τ : ℝ) : realSubmodule L s →L[ℝ] realSubmodule L s := halfDampHeatReal L s τ
  have hS_cont : ∀ y, ContinuousOn (fun τ ↦ S τ y) (Icc 0 T_star) := fun y ↦
    (continuous_halfDampHeatReal_apply L s y).continuousOn
  have hS_norm : ∀ τ ∈ Icc 0 T_star, ∀ y, ‖S τ y‖ ≤ 1 * ‖y‖ := fun τ _ y ↦ by
    simpa only [one_mul] using norm_halfDampHeatReal_le L s τ y
  let Ψ : X → X := fun w ↦
    { toFun := fun t ↦ S t.1 g₀ +
        ∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (dampedSeries hs c τ (ext w τ))
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 <|
        (hS_cont g₀).add (continuousOn_twoSpace_volterraIntegral hT_pos.le hS_cont hS_norm
          (continuousOn_dampedSeries hs hc (hext_cont w))) }
  let Kset : Set X := Metric.closedBall 0 R
  have hK_complete : IsComplete Kset := Metric.isClosed_closedBall.isComplete
  have hK_mem (w : X) : w ∈ Kset ↔ ∀ t : Icc 0 T_star, ‖w t‖ ≤ R := by
    simp only [Kset, Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hR]
  have hK_maps : MapsTo Ψ Kset Kset := fun w hw ↦ by
    rw [hK_mem] at hw ⊢
    intro t
    have h_int_le : ‖∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (dampedSeries hs c τ (ext w τ))‖ ≤
        T_star * C_ser := by
      have h1 : ‖∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (dampedSeries hs c τ (ext w τ))‖ ≤
          C_ser * |t.1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le t.2.1] at hτ
        have hτT : τ ∈ Icc 0 T_star := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
        refine (norm_halfDampHeatReal_le L s (t.1 - τ) _).trans ?_
        rw [hext_eq w hτT]
        exact norm_dampedSeries_le hs hc hτ.1.le (hτ.2.trans (t.2.2.trans hT1)) (hw ⟨τ, hτT⟩)
      rw [sub_zero, abs_of_nonneg t.2.1] at h1
      exact h1.trans
        ((mul_le_mul_of_nonneg_left t.2.2 hC_nn).trans_eq (_root_.mul_comm C_ser T_star))
    calc
      ‖Ψ w t‖ ≤ ‖S t.1 g₀‖ + ‖∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) _‖ := norm_add_le _ _
      _ ≤ ‖g₀‖ + T_star * C_ser := add_le_add (norm_halfDampHeatReal_le L s t.1 g₀) h_int_le
      _ ≤ ‖g₀‖ + 1 := add_le_add le_rfl hTC
  have hK_contr : ContractingWith (1 / 2 : ℝ≥0) (hK_maps.restrict Ψ Kset Kset) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, ContinuousMap.dist_le
      (by positivity : (0 : ℝ) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist w₁.1 w₂.1)]
    intro t
    have hint_fn (w : Kset) := intervalIntegrable_halfDampHeatReal_dampedSeries hs hc
      (hext_cont w.1) t.2
    have hdiff : (hK_maps.restrict Ψ Kset Kset w₁).1 t - (hK_maps.restrict Ψ Kset Kset w₂).1 t =
        ∫ τ in (0 : ℝ)..t.1, (S (t.1 - τ) (dampedSeries hs c τ (ext w₁.1 τ)) -
          S (t.1 - τ) (dampedSeries hs c τ (ext w₂.1 τ))) := by
      change (S t.1 g₀ + ∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (dampedSeries hs c τ (ext w₁.1 τ))) -
        (S t.1 g₀ + ∫ τ in (0 : ℝ)..t.1, S (t.1 - τ) (dampedSeries hs c τ (ext w₂.1 τ))) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint_fn w₁) (hint_fn w₂)]
    rw [dist_eq_norm, hdiff]
    have h_le : ‖∫ τ in (0 : ℝ)..t.1, (S (t.1 - τ) (dampedSeries hs c τ (ext w₁.1 τ)) -
        S (t.1 - τ) (dampedSeries hs c τ (ext w₂.1 τ)))‖ ≤
        (L_ser * dist w₁.1 w₂.1) * |t.1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le t.2.1] at hτ
        have hτT : τ ∈ Icc 0 T_star := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
        rw [← map_sub]
        refine (norm_halfDampHeatReal_le L s (t.1 - τ) _).trans ?_
        rw [hext_eq w₁.1 hτT, hext_eq w₂.1 hτT]
        have hd : ‖w₁.1 ⟨τ, hτT⟩ - w₂.1 ⟨τ, hτT⟩‖ ≤ dist w₁.1 w₂.1 := by
          rw [dist_eq_norm]; exact ContinuousMap.norm_coe_le_norm (w₁.1 - w₂.1) ⟨τ, hτT⟩
        exact (norm_dampedSeries_sub_le hs hc hR τ ((hK_mem w₁.1).1 w₁.2 ⟨τ, hτT⟩)
          ((hK_mem w₂.1).1 w₂.2 ⟨τ, hτT⟩)).trans (mul_le_mul_of_nonneg_left hd hL_nn)
    rw [sub_zero, abs_of_nonneg t.2.1] at h_le
    calc
      ‖∫ τ in (0 : ℝ)..t.1, _‖ ≤ (L_ser * dist w₁.1 w₂.1) * t.1 := h_le
      _ ≤ (L_ser * dist w₁.1 w₂.1) * T_star := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
      _ = (T_star * L_ser) * dist w₁.1 w₂.1 := by ring
      _ ≤ (1 / 2 : ℝ) * dist w₁.1 w₂.1 := mul_le_mul_of_nonneg_right hTL dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist w₁.1 w₂.1 := by norm_num
  have h0_mem : (0 : X) ∈ Kset := by
    rw [hK_mem]; intro _; change ‖(0 : realSubmodule L s)‖ ≤ R; rw [norm_zero]; exact hR
  obtain ⟨w_fix, hw_mem, hw_fix, _, _⟩ := hK_contr.exists_fixedPoint' hK_complete hK_maps h0_mem
    (edist_ne_top _ _)
  let u : ℝ → realSubmodule L s := fun t ↦ gevreyDampReal L s t (1 / 2) (ext w_fix t)
  have hu0 : u 0 = g₀ := by
    have hpt := DFunLike.congr_fun hw_fix ⟨0, le_rfl, hT_pos.le⟩
    have h0' : w_fix ⟨0, le_rfl, hT_pos.le⟩ = g₀ := by
      change S 0 g₀ + ∫ τ in (0 : ℝ)..0, _ = w_fix _ at hpt
      rw [intervalIntegral.integral_same, add_zero] at hpt
      have hS0 : S 0 g₀ = g₀ := by
        apply Subtype.ext; ext k; dsimp only [S]
        change (halfDampHeatReal L s 0 g₀).1.coeff k = g₀.1.coeff k
        rw [halfDampHeatReal_coeff]; simp
      rw [hS0] at hpt; exact hpt.symm
    change gevreyDampReal L s 0 (1 / 2) (ext w_fix 0) = g₀
    rw [hext_eq w_fix ⟨le_rfl, hT_pos.le⟩, h0']
    exact gevreyDampReal_zero L s (1 / 2) g₀
  have hu_cont : ContinuousOn u (Icc 0 T_star) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1
      ((continuous_gevreyDampReal_apply L s (1 / 2) (ext w_fix t₀)).continuousAt.continuousWithinAt)
      (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hext_cont w_fix t₀ ht₀) (ε / 2)
      (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have ha : ‖gevreyDampReal L s t (1 / 2) (ext w_fix t - ext w_fix t₀)‖ < ε / 2 :=
      (norm_gevreyDampReal_le L s t (1 / 2) _).trans_lt <| by
        rw [← dist_eq_norm]; exact h2 ht (hdist.trans_le (min_le_right _ _))
    have hb : ‖gevreyDampReal L s t (1 / 2) (ext w_fix t₀) -
        gevreyDampReal L s t₀ (1 / 2) (ext w_fix t₀)‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact h1 ht (hdist.trans_le (min_le_left _ _))
    change ‖gevreyDampReal L s t (1 / 2) (ext w_fix t) -
      gevreyDampReal L s t₀ (1 / 2) (ext w_fix t₀)‖ < ε
    rw [show gevreyDampReal L s t (1 / 2) (ext w_fix t) -
        gevreyDampReal L s t₀ (1 / 2) (ext w_fix t₀) =
        gevreyDampReal L s t (1 / 2) (ext w_fix t - ext w_fix t₀) +
        (gevreyDampReal L s t (1 / 2) (ext w_fix t₀) -
          gevreyDampReal L s t₀ (1 / 2) (ext w_fix t₀)) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hS_mild : ∀ t ∈ Icc 0 T_star, u t = heatSemigroupReal L s t g₀ +
      ∫ τ in (0 : ℝ)..t, heatSemigroupReal L s (t - τ) (powerSeriesReal hs c (u τ)) := by
    intro t ht
    have hpt := DFunLike.congr_fun hw_fix ⟨t, ht⟩
    change S t g₀ + ∫ τ in (0 : ℝ)..t, S (t - τ) (dampedSeries hs c τ (ext w_fix τ)) =
      w_fix ⟨t, ht⟩ at hpt
    have hint_w := intervalIntegrable_halfDampHeatReal_dampedSeries hs hc (hext_cont w_fix) ht
    have hmap := congrArg (gevreyDampReal L s t (1 / 2)) hpt
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_w] at hmap
    have hleft : gevreyDampReal L s t (1 / 2) (S t g₀) = heatSemigroupReal L s t g₀ := by
      simpa only [zero_add, gevreyDampReal_zero] using
        gevreyDampReal_comp_halfDampHeatReal L s (σ := 0) le_rfl ht.1 g₀
    have hint_eq : (∫ τ in (0 : ℝ)..t, gevreyDampReal L s t (1 / 2) (S (t - τ)
        (dampedSeries hs c τ (ext w_fix τ)))) =
        ∫ τ in (0 : ℝ)..t, heatSemigroupReal L s (t - τ) (powerSeriesReal hs c (u τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ
      have hcomm := gevreyDampReal_comp_halfDampHeatReal L s (σ := τ) hτ.1 (sub_nonneg.2 hτ.2)
        (dampedSeries hs c τ (ext w_fix τ))
      rw [show τ + (t - τ) = t by ring] at hcomm
      rw [hcomm, gevreyDampReal_dampedSeries hs hc hτ.1 (ext w_fix τ)]
    dsimp only [u]
    rw [hext_eq w_fix ht, ← hmap, hleft, hint_eq]
  have hs0 := nonneg_of_div_two_lt hs
  let ι := inclusionReal L hs0
  have hu_mild : IsForwardHeatMild a b hab hs (entireEval c) (continuous_entireEval c hc)
      0 T_star u := by
    rw [isForwardHeatMild_def]
    refine ⟨hu_cont, fun t₁ t₂ ht₁ ht₂ ht₁₂ ↦ ?_⟩
    have hint_Hs (t : ℝ) (ht : t ∈ Icc 0 T_star) :
        IntervalIntegrable (fun τ ↦ heatSemigroupReal L s (t - τ) (powerSeriesReal hs c (u τ)))
          volume 0 t := by
      have hjoint : ContinuousOn (fun p : ℝ × realSubmodule L s ↦ heatSemigroupReal L s p.1 p.2)
          (Icc 0 t ×ˢ univ) := continuousOn_uncurry_of_stronglyContinuous_bdd
        (fun y ↦ (continuous_heatSemigroupReal_apply L s y).continuousOn) fun τ hτ y ↦
          (norm_heatSemigroupReal_le_self hτ.1 y).trans_eq (one_mul _).symm
      have hcomp_cont : ContinuousOn (fun τ ↦ powerSeriesReal hs c (u τ)) (Icc 0 T_star) := by
        intro τ₀ hτ₀
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have heq_p (τ : ℝ) (hτ : τ ∈ Icc 0 T_star) :
            powerSeriesReal hs c (u τ) =
              gevreyDampReal L s τ (1 / 2) (dampedSeries hs c τ (ext w_fix τ)) :=
          (gevreyDampReal_dampedSeries hs hc hτ.1 (ext w_fix τ)).symm
        obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousWithinAt_iff.1
          ((continuousOn_dampedSeries hs hc (hext_cont w_fix)) τ₀ hτ₀) (ε / 2) (half_pos hε)
        obtain ⟨δ₂, hδ₂, hc2⟩ := Metric.continuousWithinAt_iff.1
          ((continuous_gevreyDampReal_apply L s (1 / 2)
            (dampedSeries hs c τ₀ (ext w_fix τ₀))).continuousAt.continuousWithinAt)
          (ε / 2) (half_pos hε)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist ↦ ?_⟩
        rw [dist_eq_norm, heq_p τ hτ, heq_p τ₀ hτ₀]
        have ha : ‖gevreyDampReal L s τ (1 / 2)
            (dampedSeries hs c τ (ext w_fix τ) - dampedSeries hs c τ₀ (ext w_fix τ₀))‖ <
            ε / 2 :=
          (norm_gevreyDampReal_le L s τ (1 / 2) _).trans_lt <| by
            rw [← dist_eq_norm]; exact hc1 hτ (hdist.trans_le (min_le_left _ _))
        have hb : ‖gevreyDampReal L s τ (1 / 2) (dampedSeries hs c τ₀ (ext w_fix τ₀)) -
            gevreyDampReal L s τ₀ (1 / 2) (dampedSeries hs c τ₀ (ext w_fix τ₀))‖ < ε / 2 := by
          rw [← dist_eq_norm]; exact hc2 hτ (hdist.trans_le (min_le_right _ _))
        rw [show gevreyDampReal L s τ (1 / 2) (dampedSeries hs c τ (ext w_fix τ)) -
            gevreyDampReal L s τ₀ (1 / 2) (dampedSeries hs c τ₀ (ext w_fix τ₀)) =
            gevreyDampReal L s τ (1 / 2)
              (dampedSeries hs c τ (ext w_fix τ) - dampedSeries hs c τ₀ (ext w_fix τ₀)) +
            (gevreyDampReal L s τ (1 / 2) (dampedSeries hs c τ₀ (ext w_fix τ₀)) -
              gevreyDampReal L s τ₀ (1 / 2) (dampedSeries hs c τ₀ (ext w_fix τ₀))) by
            rw [map_sub]; abel]
        exact (norm_add_le _ _).trans_lt (by linarith)
      refine (hjoint.comp ((continuousOn_const.sub continuousOn_id).prodMk
        (hcomp_cont.mono ?_)) ?_).intervalIntegrable
      · rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      · intro τ hτ
        rw [uIcc_of_le ht.1] at hτ
        exact ⟨⟨by dsimp; linarith [hτ.2], by dsimp; linarith [hτ.1]⟩, mem_univ _⟩
    have hL2 (t : ℝ) (ht : t ∈ Icc 0 T_star) : ι (u t) = heatSemigroupReal L 0 t (ι g₀) +
        ∫ τ in (0 : ℝ)..t, heatSemigroupReal L 0 (t - τ)
          (realComposeReal a b hab hs (entireEval c) (continuous_entireEval c hc) (u τ)) := by
      have hm := congrArg ι (hS_mild t ht)
      rw [map_add, heatSemigroupReal_comm_inclusionReal,
        ← ContinuousLinearMap.intervalIntegral_comp_comm ι (hint_Hs t ht)] at hm
      rw [hm]; congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [heatSemigroupReal_comm_inclusionReal, inclusionReal_powerSeriesReal a b hab hs c hc]
    have h1 := congrArg (heatSemigroupReal L 0 (t₂ - t₁)) (hL2 t₁ ht₁)
    rw [map_add, ← heatSemigroupReal_add (sub_nonneg.2 ht₁₂) ht₁.1,
      show t₂ - t₁ + t₁ = t₂ by ring,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _
        (intervalIntegrable_heatSemigroupReal_realCompose (hab := hab) hs
          (continuous_entireEval c hc) ⟨le_rfl, ht₁.1.trans ht₁.2⟩ ht₁ ht₁.1 hu_cont)] at h1
    have h2 := hL2 t₂ ht₂
    have hi02 := intervalIntegrable_heatSemigroupReal_realCompose (hab := hab) hs
      (continuous_entireEval c hc) ⟨le_rfl, ht₁.1.trans ht₁.2⟩ ht₂ ht₂.1 hu_cont
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hi02.mono_set (by
        rw [uIcc_of_le ht₁.1, uIcc_of_le ht₂.1]; exact Icc_subset_Icc_right ht₁₂))
      (intervalIntegrable_heatSemigroupReal_realCompose (hab := hab) hs
        (continuous_entireEval c hc) ht₁ ht₂ ht₁₂ hu_cont)
    have hconv1 : (∫ τ in (0 : ℝ)..t₁, heatSemigroupReal L 0 (t₂ - t₁)
        (heatSemigroupReal L 0 (t₁ - τ)
          (realComposeReal a b hab hs (entireEval c) (continuous_entireEval c hc) (u τ)))) =
        ∫ τ in (0 : ℝ)..t₁, heatSemigroupReal L 0 (t₂ - τ)
          (realComposeReal a b hab hs (entireEval c) (continuous_entireEval c hc) (u τ)) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht₁.1] at hτ
      rw [← heatSemigroupReal_add (sub_nonneg.2 ht₁₂) (sub_nonneg.2 hτ.2),
        show t₂ - t₁ + (t₁ - τ) = t₂ - τ by ring]
    dsimp only [L] at h1 h2 hconv1
    rw [hconv1] at h1
    rw [h2, ← hsplit, h1]; abel
  refine ⟨T_star, hT_pos, u, hu0, hu_mild, fun t ht ↦ ?_, fun v hv hv0 t ht ↦ ?_⟩
  · have hmem := memGevrey_gevreyDamp (L := L) (s := s) (θ := 1 / 2) ht.1 (ext w_fix t).1
    have hgn := gevreyNorm_gevreyDamp (L := L) (s := s) (θ := 1 / 2) ht.1 (ext w_fix t).1
    refine ⟨hmem, hgn.le.trans ?_⟩
    rw [hext_eq w_fix ht]
    exact (hK_mem w_fix).1 hw_mem ⟨t, ht⟩
  · refine eqOn_of_isForwardHeatMild (hs := hs) (fun R' hR' ↦ ?_) hv hu_mild (hv0.trans hu0.symm) ht
    exact ⟨_, tsum_nonneg fun _ ↦ by positivity, fun ξ₁ ξ₂ h1 h2 ↦
      abs_entireEval_sub_le hc hR' h1 h2⟩

end ForwardHalfGevrey

end PeriodicBox
