module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real-Valued Subspaces, Heat Semigroup, and Spectral Eigenvalue Cutoffs

This module extends `PeriodicBox.Basic` and `PeriodicBox.Embedding` with three analytical
components on `PeriodicBoxSobolev L s`:

1. **Real-valued Sobolev subspace, real evaluation, and `L²` nonlinear composition**:
   the closed real Hilbert subspace `realSubmodule L s` (`conj u = u`), real pointwise synthesis
   `realEval` for `s > d / 2`, and `L²(Ω)` nonlinear composition `realCompose` preserving
   conjugation with linear-growth and Lipschitz bounds.
2. **Heat semigroup and parabolic smoothing**: `heatSemigroup L s t` (`e^{-t(I - Δ)}`, `t ≥ 0`),
   its `H^{s+2} → H^s` generator `hasDerivAt_inclusion_heatSemigroup`, and sharp parabolic
   smoothing `heatSmooth : H^r → H^s` (`t > 0`, `r ≤ s`) with operator norm bound
   `((s - r) / (2 e t)) ^ ((s - r) / 2)`.
3. **Spectral eigenvalue cutoff and backward regularized propagator**: the orthogonal spectral
   projection `spectralCutProj L s C` onto modes with `1 + freqSq L k ≤ C`, its regularity lift
   `spectralCutLift`, and the backward regularized heat propagator `backwardHeatCut` /
   `backwardHeatCutLift`.

## Main declarations

* Real subspace & composition: `PeriodicBox.realSubmodule`, `PeriodicBox.isClosed_realSubmodule`,
  `PeriodicBox.real_inner_coe_eq`, `PeriodicBox.realEval`, `PeriodicBox.continuous_realEval`,
  `PeriodicBox.realEval_periodic`, `PeriodicBox.abs_realEval_le`, `PeriodicBox.realCompose`,
  `PeriodicBox.norm_realCompose_le`, `PeriodicBox.norm_realCompose_sub_le`.
* Heat semigroup & smoothing: `PeriodicBox.heatSemigroup`, `PeriodicBox.norm_heatSemigroup_le`,
  `PeriodicBox.heatSemigroup_add`, `PeriodicBox.continuous_heatSemigroup_apply`,
  `PeriodicBox.hasDerivAt_inclusion_heatSemigroup`, `PeriodicBox.heatSmooth`,
  `PeriodicBox.norm_heatSmooth_le`, `PeriodicBox.inclusion_heatSmooth`.
* Spectral cutoff & backward propagator: `PeriodicBox.spectralCutProj`,
  `PeriodicBox.spectralCutProj_idem`, `PeriodicBox.inner_spectralCutProj_left`,
  `PeriodicBox.tendsto_spectralCutProj_atTop`, `PeriodicBox.spectralCutLift`,
  `PeriodicBox.norm_spectralCutLift_le`, `PeriodicBox.backwardHeatCut`,
  `PeriodicBox.backwardHeatCut_comp_heatSemigroup`, `PeriodicBox.norm_backwardHeatCut_le`,
  `PeriodicBox.continuous_backwardHeatCut_apply`, `PeriodicBox.backwardHeatCutLift`,
  `PeriodicBox.norm_backwardHeatCutLift_le`, `PeriodicBox.hasDerivAt_backwardHeatCut`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PeriodicBox

section PrivateHelpers

variable {d : ℕ} {L : Fin d → ℝ}

private lemma one_le_one_add_freqSq (L : Fin d → ℝ) (k : Fin d → ℤ) : 1 ≤ 1 + freqSq L k :=
  le_add_of_nonneg_right (freqSq_nonneg L k)

private lemma one_add_freqSq_pos (L : Fin d → ℝ) (k : Fin d → ℤ) : 0 < 1 + freqSq L k :=
  zero_lt_one.trans_le (one_le_one_add_freqSq L k)

private lemma hasSum_sq_normWeight_mul_norm_coeff {s : ℝ} (u : PeriodicBoxSobolev L s) :
    HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]

private lemma norm_le_of_forall_le {r s C : ℝ} {u : PeriodicBoxSobolev L r}
    {v : PeriodicBoxSobolev L s} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L s k * ‖v.coeff k‖ ≤ C * (normWeight L r k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hle : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) (hasSum_sq_normWeight_mul_norm_coeff v)
      ((hasSum_sq_normWeight_mul_norm_coeff u).mul_left (C ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)) (h k) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

private lemma memℓp_of_forall_le {r s C : ℝ} {u : PeriodicBoxSobolev L r}
    {c : (Fin d → ℤ) → ℂ} (hC : 0 ≤ C)
    (h : ∀ k, normWeight L s k * ‖c k‖ ≤ C * (normWeight L r k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ normWeight L s k • c k) 2 := by
  refine (u.memℓp.const_smul C).mono' fun k ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (normWeight_nonneg L s k),
    Real.norm_of_nonneg (normWeight_nonneg L r k), Real.norm_of_nonneg hC]
  exact h k

private lemma sobolevWeight_sub_mul (L : Fin d → ℝ) (r s : ℝ) (k : Fin d → ℤ) :
    normWeight L s k = normWeight L r k * sobolevWeight L (s - r) k := by
  rw [normWeight_def, normWeight_def, _root_.mul_assoc (Real.sqrt _), ← sobolevWeight_add]
  congr 2; ring

private lemma norm_mul_real_le_of_bound {r s C : ℝ} {m : (Fin d → ℤ) → ℝ}
    (hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ C)
    (u : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    normWeight L s k * ‖(m k : ℂ) * u.coeff k‖ ≤ C * (normWeight L r k * ‖u.coeff k‖) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, sobolevWeight_sub_mul L r s k,
    show normWeight L r k * sobolevWeight L (s - r) k * (|m k| * ‖u.coeff k‖) =
      (sobolevWeight L (s - r) k * |m k|) * (normWeight L r k * ‖u.coeff k‖) by ring]
  exact mul_le_mul_of_nonneg_right (hm k) (mul_nonneg (normWeight_nonneg L r k) (norm_nonneg _))

private def realMultiplierCLM (L : Fin d → ℝ) (r s : ℝ) (m : (Fin d → ℤ) → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ C) :
    PeriodicBoxSobolev L r →L[ℂ] PeriodicBoxSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ (m k : ℂ) * u.coeff k,
        memℓp_of_forall_le hC (fun k ↦ norm_mul_real_le_of_bound hm u k)⟩
      map_add' := fun u v ↦ by ext k; simp only [add_coeff]; ring
      map_smul' := fun c u ↦ by ext k; simp only [smul_coeff, RingHom.id_apply]; ring }
    C fun u ↦ norm_le_of_forall_le hC (fun k ↦ norm_mul_real_le_of_bound hm u k)

private lemma realMultiplierCLM_coeff {r s : ℝ} {m : (Fin d → ℤ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ C)
    (u : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    (realMultiplierCLM L r s m C hC hm u).coeff k = (m k : ℂ) * u.coeff k := rfl

private lemma realMultiplierCLM_conj {r s : ℝ} {m : (Fin d → ℤ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hm : ∀ k, sobolevWeight L (s - r) k * |m k| ≤ C)
    (heven : ∀ k, m (-k) = m k) (u : PeriodicBoxSobolev L r) :
    realMultiplierCLM L r s m C hC hm (conj u) = conj (realMultiplierCLM L r s m C hC hm u) := by
  ext k; rw [realMultiplierCLM_coeff, conj_coeff, conj_coeff, realMultiplierCLM_coeff, heven k,
    map_mul, Complex.conj_ofReal]

private lemma norm_L2_le_of_ae_bound {a b : Fin d → ℝ} {hab : ∀ j, a j < b j}
    {u v : PeriodicBoxSobolev (fun j ↦ b j - a j) 0} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ᵐ x ∂volume.restrict (boxDomain a b),
      ‖(toL2 a b hab u) x‖ ≤ M * ‖(toL2 a b hab v) x‖) : ‖u‖ ≤ M * ‖v‖ := by
  let μ := volume.restrict (boxDomain a b)
  have he : eLpNorm (toL2 a b hab u) 2 μ ≤ ENNReal.ofReal M * eLpNorm (toL2 a b hab v) 2 μ := by
    have h1 := eLpNorm_mono_ae (p := 2) (g := M • (toL2 a b hab v : (Fin d → ℝ) → ℂ))
      (Lp.aestronglyMeasurable _) <| hle.mono fun x hx ↦ by
        rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
    rwa [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM] at h1
  rw [← norm_toL2 a b hab u, ← norm_toL2 a b hab v, Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

private lemma rpow_sub_half_mul_exp_neg_le {α t x : ℝ} (hα : 0 ≤ α) (ht : 0 < t) (hx : 0 < x) :
    x ^ α * Real.exp (-t * x) ≤ (α / (Real.exp 1 * t)) ^ α := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [Real.rpow_zero, one_mul, zero_div, Real.rpow_zero, Real.exp_le_one_iff]; nlinarith
  · let y := t * x / α
    have hy : 0 < y := by positivity
    have hstep : y * Real.exp (-y) ≤ (Real.exp 1)⁻¹ := by
      have h1 : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, show y - 1 + -y = -1 by ring, Real.exp_neg 1])
    have hx_eq : x = (α / t) * y := by dsimp only [y]; field_simp [ht.ne', hα_pos.ne']
    have hexp : Real.exp (-t * x) = (Real.exp (-y)) ^ α := by
      rw [← Real.exp_mul]; congr 1; dsimp only [y]; field_simp [hα_pos.ne']
    have hmul : x ^ α * Real.exp (-t * x) = ((α / t) * (y * Real.exp (-y))) ^ α := by
      conv_lhs => rw [hexp, hx_eq]
      rw [Real.mul_rpow (by positivity) hy.le, _root_.mul_assoc,
        ← Real.mul_rpow hy.le (Real.exp_nonneg _), ← Real.mul_rpow (by positivity) (by positivity)]
    rw [hmul]
    exact (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hstep (by positivity))
      hα_pos.le).trans_eq (by congr 1; ring)

private lemma abs_exp_mul_sub_le {c B τ₁ τ₂ : ℝ} (hbd : ∀ τ ∈ Set.uIcc τ₁ τ₂,
    |c * Real.exp (τ * c)| ≤ B) :
    |Real.exp (τ₂ * c) - Real.exp (τ₁ * c)| ≤ B * |τ₂ - τ₁| := by
  have hder : ∀ τ ∈ Set.uIcc τ₁ τ₂,
      HasDerivAt (fun x : ℝ ↦ Real.exp (x * c)) (c * Real.exp (τ * c)) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * c) c τ := by simpa using (hasDerivAt_id τ).mul_const c
    simpa [_root_.mul_comm] using hlin.exp
  have hm := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun τ hτ ↦ (hder τ hτ).differentiableAt)
    (fun τ hτ ↦ by rw [(hder τ hτ).deriv, Real.norm_eq_abs]; exact hbd τ hτ)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs] using hm

private lemma hasDerivAt_ofReal_exp_mul (c t : ℝ) (z : ℂ) :
    HasDerivAt (fun τ : ℝ ↦ (Real.exp (τ * c) : ℂ) * z)
      ((c : ℂ) * (Real.exp (t * c) : ℂ) * z) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ * c) c t := by simpa using (hasDerivAt_id t).mul_const c
  have hexp : HasDerivAt (fun τ : ℝ ↦ (Real.exp (τ * c) : ℂ))
      ((Real.exp (t * c) * c : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlin.exp
  convert hexp.mul_const z using 1; push_cast; ring

private lemma sq_normWeight_slope_exp_le {L : Fin d → ℝ} {s c B t h : ℝ} (hh : h ≠ 0)
    (hbd : ∀ τ ∈ Set.uIcc t (t + h), |c * Real.exp (τ * c)| ≤ B)
    (ht_bd : |c * Real.exp (t * c)| ≤ B) (z : ℂ) (k : Fin d → ℤ) :
    (normWeight L s k * ‖(h : ℂ)⁻¹ * ((Real.exp ((t + h) * c) : ℂ) * z -
        (Real.exp (t * c) : ℂ) * z) - (c : ℂ) * (Real.exp (t * c) : ℂ) * z‖) ^ 2 ≤
      (2 * B * (normWeight L s k * ‖z‖)) ^ 2 := by
  have hmvt := abs_exp_mul_sub_le hbd; rw [add_sub_cancel_left] at hmvt
  have hq1 : ‖(h : ℂ)⁻¹ * ((Real.exp ((t + h) * c) : ℂ) * z -
      (Real.exp (t * c) : ℂ) * z)‖ ≤ B * ‖z‖ := by
    rw [← _root_.sub_mul, ← Complex.ofReal_sub, ← _root_.mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt (by positivity))
      (norm_nonneg _)).trans_eq (by field_simp [abs_ne_zero.mpr hh])
  have hq2 : ‖(c : ℂ) * (Real.exp (t * c) : ℂ) * z‖ ≤ B * ‖z‖ := by
    rw [← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht_bd (norm_nonneg z)
  have hdiff : ‖(h : ℂ)⁻¹ * ((Real.exp ((t + h) * c) : ℂ) * z - (Real.exp (t * c) : ℂ) * z) -
      (c : ℂ) * (Real.exp (t * c) : ℂ) * z‖ ≤ 2 * B * ‖z‖ :=
    (norm_sub_le _ _).trans ((add_le_add hq1 hq2).trans_eq (by ring))
  exact pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left hdiff (normWeight_nonneg L s k)).trans_eq (by ring)) 2

private lemma sq_normWeight_exp_diff_le {L : Fin d → ℝ} {s B a b : ℝ}
    (ha : |Real.exp a| ≤ B) (hb : |Real.exp b| ≤ B) (z : ℂ) (k : Fin d → ℤ) :
    (normWeight L s k * ‖(Real.exp a : ℂ) * z - (Real.exp b : ℂ) * z‖) ^ 2 ≤
      (2 * B) ^ 2 * (normWeight L s k * ‖z‖) ^ 2 := by
  rw [← _root_.sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff : |Real.exp a - Real.exp b| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
  have hle : normWeight L s k * (|Real.exp a - Real.exp b| * ‖z‖) ≤
      2 * B * (normWeight L s k * ‖z‖) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg z))
      (normWeight_nonneg L s k)).trans_eq (by ring)
  exact (pow_le_pow_left₀ (mul_nonneg (normWeight_nonneg L s k) (by positivity)) hle 2).trans_eq
    (by ring)

end PrivateHelpers

/-! ### 1. Real-Valued Subspace, Real Evaluation, and `L²` Nonlinear Composition -/

section RealSubspace

variable {d : ℕ} {L : Fin d → ℝ} {s : ℝ}

/-- Sobolev inclusion commutes with Fourier conjugation. -/
theorem inclusion_conj {r : ℝ} (h : r ≤ s) (u : PeriodicBoxSobolev L s) :
    inclusion h (conj u) = conj (inclusion h u) := by ext k; simp

/-- Fourier conjugation is an isometry on `PeriodicBoxSobolev L s`. -/
theorem isometry_conj (L : Fin d → ℝ) (s : ℝ) : Isometry (conj (L := L) (s := s)) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, show conj u - conj v = conj (u - v) by ext k; simp, norm_conj]

/-- Fourier conjugation is continuous on `PeriodicBoxSobolev L s`. -/
theorem continuous_conj (L : Fin d → ℝ) (s : ℝ) : Continuous (conj (L := L) (s := s)) :=
  (isometry_conj L s).continuous

/-- Conjugation reverses the complex inner product on `PeriodicBoxSobolev L s`. -/
theorem inner_conj_conj (u v : PeriodicBoxSobolev L s) :
    ⟪conj u, conj v⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := by
  have h1 := hasSum_inner (conj u) (conj v)
  have h2 : HasSum (fun k ↦ starRingEnd ℂ (((boxVol L * (1 + freqSq L k) ^ s : ℝ) : ℂ) *
      starRingEnd ℂ (u.coeff k) * v.coeff k)) (starRingEnd ℂ ⟪u, v⟫_ℂ) :=
    (hasSum_inner u v).mapL Complex.conjCLE.toContinuousLinearMap
  refine h1.unique ?_
  convert (Equiv.neg (Fin d → ℤ)).hasSum_iff.2 h2 using 2 with k
  simp only [Function.comp_def, Equiv.neg_apply, conj_coeff, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply, freqSq_neg]

/-- The closed real Hilbert subspace `{u | conj u = u}` of real-valued elements in
`PeriodicBoxSobolev L s`. -/
def realSubmodule (L : Fin d → ℝ) (s : ℝ) : Submodule ℝ (PeriodicBoxSobolev L s) where
  carrier := {u | conj u = u}
  zero_mem' := by ext k; simp
  add_mem' {u v} hu hv := by change conj (u + v) = u + v; rw [conj_add, hu, hv]
  smul_mem' c {u} hu := by
    change conj (c • u) = c • u
    have hsm : conj ((c : ℂ) • u) = (c : ℂ) • u := by rw [conj_smul, Complex.conj_ofReal, hu]
    simpa [Complex.coe_smul] using hsm

theorem coe_realSubmodule (L : Fin d → ℝ) (s : ℝ) :
    (realSubmodule L s : Set (PeriodicBoxSobolev L s)) = {u | conj u = u} := by rfl

@[simp] theorem mem_realSubmodule {u : PeriodicBoxSobolev L s} :
    u ∈ realSubmodule L s ↔ conj u = u := Iff.rfl

/-- `realSubmodule L s` is closed in `PeriodicBoxSobolev L s`. -/
theorem isClosed_realSubmodule (L : Fin d → ℝ) (s : ℝ) :
    IsClosed (realSubmodule L s : Set (PeriodicBoxSobolev L s)) := by
  rw [coe_realSubmodule]; exact isClosed_eq (continuous_conj L s) continuous_id

instance (L : Fin d → ℝ) (s : ℝ) : CompleteSpace (realSubmodule L s) :=
  (isClosed_realSubmodule L s).completeSpace_coe

instance (L : Fin d → ℝ) (s : ℝ) : InnerProductSpace ℝ (realSubmodule L s) where
  inner x y := (⟪(x : PeriodicBoxSobolev L s), (y : PeriodicBoxSobolev L s)⟫_ℂ).re
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) (x : PeriodicBoxSobolev L s)
  conj_inner_symm x y := inner_re_symm (𝕜 := ℂ) (y : PeriodicBoxSobolev L s) x
  add_left x y z := by
    change (⟪(x : PeriodicBoxSobolev L s) + y, z⟫_ℂ).re = _; simp [inner_add_left]
  smul_left x y r := by
    change (⟪r • (x : PeriodicBoxSobolev L s), (y : PeriodicBoxSobolev L s)⟫_ℂ).re =
      r * (⟪(x : PeriodicBoxSobolev L s), (y : PeriodicBoxSobolev L s)⟫_ℂ).re
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- The complex inner product on `realSubmodule L s` is real and equals the coercion of the
real inner product. -/
theorem real_inner_coe_eq (u v : realSubmodule L s) :
    ⟪(u : PeriodicBoxSobolev L s), (v : PeriodicBoxSobolev L s)⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  have him : (⟪(u : PeriodicBoxSobolev L s), (v : PeriodicBoxSobolev L s)⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.1
    calc
      starRingEnd ℂ ⟪(u : PeriodicBoxSobolev L s), (v : PeriodicBoxSobolev L s)⟫_ℂ =
          ⟪conj (u : PeriodicBoxSobolev L s), conj (v : PeriodicBoxSobolev L s)⟫_ℂ :=
        (inner_conj_conj _ _).symm
      _ = ⟪(u : PeriodicBoxSobolev L s), (v : PeriodicBoxSobolev L s)⟫_ℂ := by
        rw [mem_realSubmodule.1 u.2, mem_realSubmodule.1 v.2]
  exact Complex.ext rfl (by simpa using him)

/-- The real inner product on `realSubmodule L s` equals the real part of the complex inner
product. -/
theorem real_inner_eq_re (u v : realSubmodule L s) :
    ⟪u, v⟫_ℝ = (⟪(u : PeriodicBoxSobolev L s), (v : PeriodicBoxSobolev L s)⟫_ℂ).re := by rfl

/-- Real-valued pointwise evaluation `(eval a b u x).re` on `realSubmodule (b - a) s`. -/
def realEval (a b : Fin d → ℝ) {s : ℝ} (u : realSubmodule (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : ℝ :=
  (eval a b (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) x).re

theorem realEval_def (a b : Fin d → ℝ) {s : ℝ} (u : realSubmodule (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) :
    realEval a b u x = (eval a b (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) x).re := by rfl

/-- Complex evaluation of a real-valued Sobolev function equals its coerced `realEval`. -/
theorem eval_coe_realSubmodule (a b : Fin d → ℝ) {s : ℝ}
    (u : realSubmodule (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    eval a b (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) x = (realEval a b u x : ℂ) := by
  have him : (eval a b (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) x).im = 0 := by
    apply Complex.conj_eq_iff_im.1; rw [← eval_conj, mem_realSubmodule.1 u.2]
  exact Complex.ext rfl (by simpa using him)

/-- For `s > d / 2`, `realEval a b u` is continuous on `ℝᵈ`. -/
theorem continuous_realEval (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule (fun j ↦ b j - a j) s) : Continuous (realEval a b u) :=
  Complex.continuous_re.comp (continuous_eval a b hs (u : _))

/-- `realEval a b u` is periodic with period lattice `∏ j, (b j - a j) ℤ`. -/
theorem realEval_periodic {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (u : realSubmodule (fun j ↦ b j - a j) s) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    realEval a b u (fun j ↦ x j + (n j : ℝ) * (b j - a j)) = realEval a b u x := by
  simp only [realEval_def, eval_periodic hab]

/-- Uniform supremum bound `|realEval a b u x| ≤ embeddingConst (b - a) s * ‖u‖` for
`s > d / 2`. -/
theorem abs_realEval_le (a b : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : realSubmodule (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    |realEval a b u x| ≤ embeddingConst (fun j ↦ b j - a j) s * ‖u‖ :=
  (Complex.abs_re_le_norm _).trans (norm_eval_le a b hs (u : _) x)

/-- Square-integrability of `x ↦ (F (eval a b u x).re : ℂ)` on `boxDomain a b`. -/
theorem memLp_realCompose (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    MemLp (fun x ↦ (F (eval a b u x).re : ℂ)) 2 (volume.restrict (boxDomain a b)) := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) := isFiniteMeasure_boxDomain hab
  let R := embeddingConst (fun j ↦ b j - a j) s * ‖u‖
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hFc.continuousOn (s := Set.Icc (-R) R))
  refine MemLp.of_bound ?_ C (Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.continuous_ofReal.comp
      (hFc.comp (Complex.continuous_re.comp (continuous_eval a b hs u)))).aestronglyMeasurable
  · have hmem : (eval a b u x).re ∈ Set.Icc (-R) R :=
      abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_eval_le a b hs u x))
    simpa only [Complex.norm_real] using hC _ hmem

/-- `L²` nonlinear composition `u ↦ F(Re u)` on `boxDomain a b` for continuous `F : ℝ → ℝ` and
`s > d / 2`, realized in `PeriodicBoxSobolev (b - a) 0`. -/
def realCompose (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (F : ℝ → ℝ) (hFc : Continuous F) (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    PeriodicBoxSobolev (fun j ↦ b j - a j) 0 :=
  (toL2 a b hab).symm ((memLp_realCompose a b hab hs F hFc u).toLp _)

theorem realCompose_def (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    realCompose a b hab hs F hFc u =
      (toL2 a b hab).symm ((memLp_realCompose a b hab hs F hFc u).toLp _) := by rfl

/-- Almost-everywhere identification of `toL2 a b hab (realCompose ... u)` on `boxDomain a b`. -/
theorem toL2_realCompose_ae_eq (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    (toL2 a b hab (realCompose a b hab hs F hFc u) : (Fin d → ℝ) → ℂ) =ᵐ[
      volume.restrict (boxDomain a b)] fun x ↦ (F (eval a b u x).re : ℂ) := by
  rw [realCompose_def, LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_realCompose a b hab hs F hFc u).coeFn_toLp

/-- `realCompose` always produces a conjugation-invariant (`realSubmodule`) element. -/
@[simp] theorem conj_realCompose (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    conj (realCompose a b hab hs F hFc u) = realCompose a b hab hs F hFc u := by
  apply (toL2 a b hab).injective; apply Lp.ext
  filter_upwards [toL2_conj a b hab (realCompose a b hab hs F hFc u),
    toL2_realCompose_ae_eq a b hab hs F hFc u] with x h1 h2
  rw [h1, h2, Complex.conj_ofReal]

/-- Membership of `realCompose` in `realSubmodule (b - a) 0`. -/
theorem realCompose_mem_realSubmodule (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    realCompose a b hab hs F hFc u ∈ realSubmodule (fun j ↦ b j - a j) 0 :=
  conj_realCompose a b hab hs F hFc u

/-- `L²` growth bound for `realCompose` under linear growth `|F t| ≤ M * |t| + B`. -/
theorem norm_realCompose_le (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u : PeriodicBoxSobolev (fun j ↦ b j - a j) s) {M B : ℝ}
    (hF : ∀ t, |F t| ≤ M * |t| + B) :
    ‖realCompose a b hab hs F hFc u‖ ≤
      M * ‖inclusion (nonneg_of_div_two_lt hs) u‖ +
        Real.sqrt (boxVol fun j ↦ b j - a j) * B := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg (F 0)).trans (hF 0)
  have hM : 0 ≤ M := by
    by_contra hlt
    push Not at hlt
    have ht : 0 < (B + 1) / (-M) := div_pos (by linarith) (neg_pos.2 hlt)
    have h1 := (abs_nonneg (F ((B + 1) / (-M)))).trans (hF ((B + 1) / (-M)))
    rw [abs_of_pos ht, show M * ((B + 1) / (-M)) = -(B + 1) by field_simp [hlt.ne]] at h1
    linarith
  let μ := volume.restrict (boxDomain a b)
  let g : (Fin d → ℝ) → ℂ := toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u)
  have hbound : ∀ᵐ x ∂μ,
      ‖toL2 a b hab (realCompose a b hab hs F hFc u) x‖ ≤ M * ‖g x‖ + B := by
    filter_upwards [toL2_realCompose_ae_eq a b hab hs F hFc u,
      toL2_inclusion_ae_eq_eval a b hab hs u] with x h1 h2
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have hge : |(eval a b u x).re| ≤ ‖g x‖ := by
      change _ ≤ ‖(toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u)) x‖
      rw [h2]; exact Complex.abs_re_le_norm _
    exact (hF _).trans (by nlinarith)
  have he_all : eLpNorm (toL2 a b hab (realCompose a b hab hs F hFc u)) 2 μ ≤
      ENNReal.ofReal M * eLpNorm g 2 μ +
        ENNReal.ofReal (Real.sqrt (boxVol fun j ↦ b j - a j) * B) := by
    have he1 := eLpNorm_mono_ae_real (p := 2) (μ := μ)
      (g := fun x ↦ M * ‖g x‖ + B) (Lp.aestronglyMeasurable _) hbound
    have he2 := eLpNorm_add_le (μ := μ) (f := fun x ↦ M * ‖g x‖) (g := fun _ : Fin d → ℝ ↦ B)
      (p := 2) one_le_two
    have he_mul : eLpNorm (fun x ↦ M * ‖g x‖) 2 μ = ENNReal.ofReal M * eLpNorm g 2 μ := by
      change eLpNorm (M • fun x ↦ ‖g x‖) 2 μ = _
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM, eLpNorm_norm g (Lp.aestronglyMeasurable _)]
    have he_const : eLpNorm (fun _ : Fin d → ℝ ↦ B) 2 μ =
        ENNReal.ofReal (Real.sqrt (boxVol fun j ↦ b j - a j) * B) := by
      have hvol : ENNReal.ofReal (boxVol fun j ↦ b j - a j) ^ (1 / ENNReal.toReal 2) =
          ENNReal.ofReal (Real.sqrt (boxVol fun j ↦ b j - a j)) := by
        rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_nonneg (boxVol_pos _).le (by norm_num)]
      rw [eLpNorm_const' B (by norm_num) (by norm_num), Real.eNorm_eq_ofReal hB,
        Measure.restrict_apply_univ, volume_boxDomain hab,
        ← boxVol_eq_prod fun j ↦ sub_pos.2 (hab j), hvol, ← ENNReal.ofReal_mul hB, _root_.mul_comm]
    exact he1.trans (he2.trans_eq (by rw [he_mul, he_const]))
  rw [← norm_toL2 a b hab (realCompose a b hab hs F hFc u),
    ← norm_toL2 a b hab (inclusion (nonneg_of_div_two_lt hs) u), Lp.norm_def, Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _), ENNReal.ofReal_ne_top⟩)
    he_all).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hB)]

/-- Global `L²` Lipschitz bound for `realCompose` when `F` is `L_F`-Lipschitz. -/
theorem norm_realCompose_sub_le (a b : Fin d → ℝ) (hab : ∀ j, a j < b j) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (F : ℝ → ℝ) (hFc : Continuous F)
    (u v : PeriodicBoxSobolev (fun j ↦ b j - a j) s) {L_F : ℝ} (hLF : 0 ≤ L_F)
    (hF : ∀ t₁ t₂, |F t₁ - F t₂| ≤ L_F * |t₁ - t₂|) :
    ‖realCompose a b hab hs F hFc u - realCompose a b hab hs F hFc v‖ ≤
      L_F * ‖inclusion (nonneg_of_div_two_lt hs) (u - v)‖ := by
  refine norm_L2_le_of_ae_bound (hab := hab) hLF ?_
  filter_upwards [Lp.coeFn_sub (toL2 a b hab (realCompose a b hab hs F hFc u))
      (toL2 a b hab (realCompose a b hab hs F hFc v)), toL2_realCompose_ae_eq a b hab hs F hFc u,
    toL2_realCompose_ae_eq a b hab hs F hFc v, toL2_inclusion_ae_eq_eval a b hab hs (u - v)] with
    x hsub hu hv hev
  rw [map_sub, hsub, Pi.sub_apply, hu, hv, hev, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  refine (hF _ _).trans (mul_le_mul_of_nonneg_left ?_ hLF)
  rw [← Complex.sub_re, ← eval_sub a b hs]; exact Complex.abs_re_le_norm _

end RealSubspace

/-! ### 2. Heat Semigroup `heatSemigroup` and Parabolic Smoothing `heatSmooth` -/

section HeatSemigroup

variable {d : ℕ} {L : Fin d → ℝ} {r s t : ℝ}

private lemma exp_neg_max_mul_le_one (L : Fin d → ℝ) (t : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L (s - s) k * |Real.exp (-max t 0 * (1 + freqSq L k))| ≤ 1 := by
  rw [sub_self, sobolevWeight_zero_left, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_right _ _))
    (one_add_freqSq_pos L k).le

/-- The heat semigroup `e^{-t(I - Δ)}` (`t ≥ 0`) on `PeriodicBoxSobolev L s`, defined for
general `t : ℝ` via the multiplier `exp(-max t 0 * (1 + freqSq L k))`. -/
def heatSemigroup (L : Fin d → ℝ) (s t : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierCLM L s s (fun k ↦ Real.exp (-max t 0 * (1 + freqSq L k))) 1 zero_le_one
    (exp_neg_max_mul_le_one L t)

theorem heatSemigroup_def (L : Fin d → ℝ) (s t : ℝ) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (heatSemigroup L s t u).coeff k =
      (Real.exp (-max t 0 * (1 + freqSq L k)) : ℂ) * u.coeff k := by rfl

@[simp] theorem heatSemigroup_coeff (ht : 0 ≤ t) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (heatSemigroup L s t u).coeff k = (Real.exp (-t * (1 + freqSq L k)) : ℂ) * u.coeff k := by
  rw [heatSemigroup_def, max_eq_left ht]

/-- Exponential decay bound `‖heatSemigroup L s t u‖ ≤ exp(-t) * ‖u‖` for `t ≥ 0`. -/
theorem norm_heatSemigroup_le (ht : 0 ≤ t) (u : PeriodicBoxSobolev L s) :
    ‖heatSemigroup L s t u‖ ≤ Real.exp (-t) * ‖u‖ := by
  refine norm_le_of_forall_le (Real.exp_pos _).le fun k ↦ ?_
  rw [heatSemigroup_coeff ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← _root_.mul_assoc, _root_.mul_comm (normWeight L s k), _root_.mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [freqSq_nonneg L k]))
    (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))

/-- Contraction bound `‖heatSemigroup L s t u‖ ≤ ‖u‖` for `t ≥ 0`. -/
theorem norm_heatSemigroup_le_self (ht : 0 ≤ t) (u : PeriodicBoxSobolev L s) :
    ‖heatSemigroup L s t u‖ ≤ ‖u‖ :=
  (norm_heatSemigroup_le ht u).trans <|
    mul_le_of_le_one_left (norm_nonneg u) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))

@[simp] theorem heatSemigroup_zero (u : PeriodicBoxSobolev L s) :
    heatSemigroup L s 0 u = u := by ext k; simp

/-- Semigroup composition law `e^{-(t₁ + t₂)(I - Δ)} u = e^{-t₁(I - Δ)} (e^{-t₂(I - Δ)} u)`
for `t₁, t₂ ≥ 0`. -/
theorem heatSemigroup_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (u : PeriodicBoxSobolev L s) :
    heatSemigroup L s (t₁ + t₂) u = heatSemigroup L s t₁ (heatSemigroup L s t₂ u) := by
  ext k; rw [heatSemigroup_coeff (add_nonneg ht₁ ht₂), heatSemigroup_coeff ht₁,
    heatSemigroup_coeff ht₂, ← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

/-- `heatSemigroup` commutes with canonical Sobolev inclusions `Hˢ → Hʳ` (`r ≤ s`). -/
theorem heatSemigroup_comm_inclusion (hrs : r ≤ s) (t : ℝ) (u : PeriodicBoxSobolev L s) :
    inclusion hrs (heatSemigroup L s t u) = heatSemigroup L r t (inclusion hrs u) := by
  ext k; simp [heatSemigroup_def]

/-- `heatSemigroup` commutes with Fourier conjugation for `t ≥ 0`. -/
theorem heatSemigroup_conj (ht : 0 ≤ t) (u : PeriodicBoxSobolev L s) :
    heatSemigroup L s t (conj u) = conj (heatSemigroup L s t u) := by
  ext k; simp only [heatSemigroup_coeff ht, conj_coeff, _root_.map_mul, Complex.conj_ofReal,
    freqSq_neg]

/-- `heatSemigroup` commutes with `-Δ : Hˢ⁺² → Hˢ` for `t ≥ 0`. -/
theorem heatSemigroup_comm_negLaplacian (ht : 0 ≤ t) (u : PeriodicBoxSobolev L (s + 2)) :
    negLaplacian L s (heatSemigroup L (s + 2) t u) = heatSemigroup L s t (negLaplacian L s u) := by
  ext k; simp [heatSemigroup_coeff ht, mul_left_comm]

/-- Strong continuity of `t ↦ heatSemigroup L s t u` on `ℝ`. -/
theorem continuous_heatSemigroup_apply (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    Continuous fun t : ℝ ↦ heatSemigroup L s t u := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ (2 * 1) ^ 2 * (normWeight L s k * ‖u.coeff k‖) ^ 2)
    ((hasSum_sq_normWeight_mul_norm_coeff u).summable.mul_left ((2 * 1) ^ 2))
    (fun k ↦ ?_) (Eventually.of_forall fun t k ↦ ?_)
  · simp only [heatSemigroup_def]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_id.max continuous_const).neg.mul continuous_const))).mul
      continuous_const).continuousAt
  · simp only [heatSemigroup_def]
    have hbd (τ : ℝ) : |Real.exp (-max τ 0 * (1 + freqSq L k))| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (le_max_right _ _))
        (one_add_freqSq_pos L k).le
    exact sq_normWeight_exp_diff_le (hbd t) (hbd t₀) (u.coeff k) k

/-- Strong continuity of `t ↦ heatSemigroup L s t u` on `[0, ∞)`. -/
theorem continuousOn_heatSemigroup_apply (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    ContinuousOn (fun t : ℝ ↦ heatSemigroup L s t u) (Ici 0) :=
  (continuous_heatSemigroup_apply L s u).continuousOn

/-- Differentiability of `t ↦ heatSemigroup L (s + 2) t u` in `Hˢ` for `t > 0`:
its derivative equals `-(I - Δ) (heatSemigroup L (s + 2) t u)`. -/
theorem hasDerivAt_inclusion_heatSemigroup (ht : 0 < t) (u : PeriodicBoxSobolev L (s + 2)) :
    HasDerivAt
      (fun τ : ℝ ↦ inclusion (by linarith : s ≤ s + 2) (heatSemigroup L (s + 2) τ u))
      (-(inclusion (by linarith : s ≤ s + 2) (heatSemigroup L (s + 2) t u) +
        negLaplacian L s (heatSemigroup L (s + 2) t u))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set v := heatSemigroup L (s + 2) t u
  have hcoeff_rhs (k : Fin d → ℤ) :
      (-(inclusion (by linarith : s ≤ s + 2) v + negLaplacian L s v)).coeff k =
        (-(1 + freqSq L k : ℝ) : ℂ) * v.coeff k := by
    simp only [neg_coeff, add_coeff, inclusion_coeff, negLaplacian_coeff]; push_cast; ring
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ 4 * (normWeight L (s + 2) k * ‖u.coeff k‖) ^ 2)
    ((hasSum_sq_normWeight_mul_norm_coeff u).summable.mul_left 4) (fun k ↦ ?_) ?_
  · have heq : (fun τ : ℝ ↦ (inclusion (by linarith : s ≤ s + 2)
        (heatSemigroup L (s + 2) τ u)).coeff k) =ᶠ[𝓝 t]
        fun τ : ℝ ↦ (Real.exp (τ * -(1 + freqSq L k)) : ℂ) * u.coeff k := by
      filter_upwards [eventually_gt_nhds ht] with τ hτ
      rw [inclusion_coeff, heatSemigroup_coeff hτ.le, neg_mul, mul_neg]
    have hder := (hasDerivAt_ofReal_exp_mul (-(1 + freqSq L k)) t (u.coeff k)).congr_of_eventuallyEq
      heq
    have hrhs : ((-(1 + freqSq L k) : ℝ) : ℂ) * (Real.exp (t * -(1 + freqSq L k)) : ℂ) *
        u.coeff k = (-(1 + freqSq L k : ℝ) : ℂ) * v.coeff k := by
      simp only [v, heatSemigroup_coeff ht.le, mul_neg, neg_mul, Complex.ofReal_neg,
        _root_.mul_assoc]
    rw [hcoeff_rhs k, ← hrhs]
    exact (hasDerivAt_iff_tendsto_slope_zero.1 hder).congr fun h ↦ by
      simp only [real_smul_coeff, sub_coeff, inclusion_coeff]; rfl
  · have hopen : {h : ℝ | -t < h} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const continuous_id).mem_nhds (by linarith : -t < 0)
    have hmem : {h : ℝ | h ≠ 0 ∧ 0 ≤ t + h} ∈ 𝓝[≠] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hopen] with h hh1 hh2
      exact ⟨hh1, by linarith⟩
    filter_upwards [hmem] with h ⟨hh, hth⟩ k
    rw [real_smul_coeff, sub_coeff, inclusion_coeff, inclusion_coeff,
      heatSemigroup_coeff hth, heatSemigroup_coeff ht.le, hcoeff_rhs k, heatSemigroup_coeff ht.le]
    have hbd : ∀ τ ∈ Set.uIcc t (t + h),
        |-(1 + freqSq L k) * Real.exp (τ * -(1 + freqSq L k))| ≤ 1 + freqSq L k := fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := by rcases Set.mem_uIcc.1 hτ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      rw [abs_mul, abs_neg, abs_of_pos (one_add_freqSq_pos L k), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (one_add_freqSq_pos L k).le (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonneg_of_nonpos hτ0 (neg_nonpos.2 (one_add_freqSq_pos L k).le)))
    have hsq := sq_normWeight_slope_exp_le (L := L) (s := s) hh hbd (hbd t Set.left_mem_uIcc)
      (u.coeff k) k
    have hrewrite : ((h⁻¹ : ℝ) : ℂ) * ((Real.exp (-(t + h) * (1 + freqSq L k)) : ℂ) * u.coeff k -
        (Real.exp (-t * (1 + freqSq L k)) : ℂ) * u.coeff k) -
        (-(1 + freqSq L k : ℝ) : ℂ) * ((Real.exp (-t * (1 + freqSq L k)) : ℂ) * u.coeff k) =
        (h : ℂ)⁻¹ * ((Real.exp ((t + h) * -(1 + freqSq L k)) : ℂ) * u.coeff k -
          (Real.exp (t * -(1 + freqSq L k)) : ℂ) * u.coeff k) -
        ((-(1 + freqSq L k) : ℝ) : ℂ) * (Real.exp (t * -(1 + freqSq L k)) : ℂ) * u.coeff k := by
      simp only [neg_mul, mul_neg]; push_cast; ring
    have hw2 : normWeight L s k * (1 + freqSq L k) = normWeight L (s + 2) k := by
      rw [normWeight_def, normWeight_def, sobolevWeight_add, _root_.mul_assoc]
      congr 1; rw [sobolevWeight_def L 2 k, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
    rw [hrewrite]
    exact hsq.trans_eq (by
      rw [show 2 * (1 + freqSq L k) * (normWeight L s k * ‖u.coeff k‖) =
        2 * (normWeight L (s + 2) k * ‖u.coeff k‖) by rw [← hw2]; ring]; ring)

private lemma heatSmooth_multiplier_bound {r s t : ℝ} (ht : 0 < t) (hrs : r ≤ s) (k : Fin d → ℤ) :
    sobolevWeight L (s - r) k * |Real.exp (-t * (1 + freqSq L k))| ≤
      ((s - r) / (2 * Real.exp 1 * t)) ^ ((s - r) / 2) := by
  rw [sobolevWeight_def, abs_of_pos (Real.exp_pos _)]
  exact (rpow_sub_half_mul_exp_neg_le (div_nonneg (sub_nonneg.2 hrs) zero_le_two) ht
    (one_add_freqSq_pos L k)).trans_eq (by congr 1; ring)

/-- Parabolic smoothing operator `e^{-t(I - Δ)} : PeriodicBoxSobolev L r →L[ℂ]
PeriodicBoxSobolev L s` for `t > 0` and `r ≤ s`. -/
def heatSmooth (L : Fin d → ℝ) (r s t : ℝ) (ht : 0 < t) (hrs : r ≤ s) :
    PeriodicBoxSobolev L r →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierCLM L r s (fun k ↦ Real.exp (-t * (1 + freqSq L k)))
    (((s - r) / (2 * Real.exp 1 * t)) ^ ((s - r) / 2)) (by positivity)
    (heatSmooth_multiplier_bound ht hrs)

theorem heatSmooth_def (L : Fin d → ℝ) (r s t : ℝ) (ht : 0 < t) (hrs : r ≤ s)
    (u : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    (heatSmooth L r s t ht hrs u).coeff k = (Real.exp (-t * (1 + freqSq L k)) : ℂ) * u.coeff k := by
  rw [heatSmooth, realMultiplierCLM_coeff]

@[simp] theorem heatSmooth_coeff (ht : 0 < t) (hrs : r ≤ s) (u : PeriodicBoxSobolev L r)
    (k : Fin d → ℤ) :
    (heatSmooth L r s t ht hrs u).coeff k = (Real.exp (-t * (1 + freqSq L k)) : ℂ) * u.coeff k :=
  heatSmooth_def L r s t ht hrs u k

/-- Sharp parabolic smoothing bound `‖e^{-t(I - Δ)} u‖_{Hˢ} ≤ ((s - r) / (2 e t)) ^ ((s - r) / 2)
‖u‖_{Hʳ}` for `t > 0` and `r ≤ s`. -/
theorem norm_heatSmooth_le (ht : 0 < t) (hrs : r ≤ s) (u : PeriodicBoxSobolev L r) :
    ‖heatSmooth L r s t ht hrs u‖ ≤ ((s - r) / (2 * Real.exp 1 * t)) ^ ((s - r) / 2) * ‖u‖ :=
  norm_le_of_forall_le (by positivity) fun k ↦
    norm_mul_real_le_of_bound (heatSmooth_multiplier_bound ht hrs) u k

/-- Compatibility of `heatSmooth` with Sobolev inclusion `Hˢ → Hʳ`. -/
theorem inclusion_heatSmooth (ht : 0 < t) (hrs : r ≤ s) (u : PeriodicBoxSobolev L r) :
    inclusion hrs (heatSmooth L r s t ht hrs u) = heatSemigroup L r t u := by
  ext k; simp [heatSemigroup_coeff ht.le]

/-- At equal regularity `r = s`, `heatSmooth` coincides with `heatSemigroup`. -/
theorem heatSmooth_eq_heatSemigroup (ht : 0 < t) (u : PeriodicBoxSobolev L s) :
    heatSmooth L s s t ht le_rfl u = heatSemigroup L s t u := by
  ext k; simp [heatSemigroup_coeff ht.le]

/-- `heatSmooth` commutes with Fourier conjugation. -/
theorem heatSmooth_conj (ht : 0 < t) (hrs : r ≤ s) (u : PeriodicBoxSobolev L r) :
    heatSmooth L r s t ht hrs (conj u) = conj (heatSmooth L r s t ht hrs u) :=
  realMultiplierCLM_conj (by positivity) (heatSmooth_multiplier_bound ht hrs) (fun _ ↦ by simp) u

end HeatSemigroup

/-! ### 3. Spectral Eigenvalue Cutoff and Backward Regularized Propagator -/

section SpectralCutoff

variable {d : ℕ} {L : Fin d → ℝ} {r s t C : ℝ}

private lemma spectralCut_multiplier_le_one (L : Fin d → ℝ) (C : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L (s - s) k * |if 1 + freqSq L k ≤ C then (1 : ℝ) else 0| ≤ 1 := by
  rw [sub_self, sobolevWeight_zero_left, one_mul]; split_ifs <;> norm_num

/-- Orthogonal spectral projection onto eigenmodes `1 + freqSq L k ≤ C`. -/
def spectralCutProj (L : Fin d → ℝ) (s C : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierCLM L s s (fun k ↦ if 1 + freqSq L k ≤ C then (1 : ℝ) else 0) 1 zero_le_one
    (spectralCut_multiplier_le_one L C)

theorem spectralCutProj_def (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s) (k : Fin d → ℤ) :
    (spectralCutProj L s C u).coeff k = if 1 + freqSq L k ≤ C then u.coeff k else 0 := by
  rw [spectralCutProj, realMultiplierCLM_coeff]; split_ifs <;> simp

@[simp] theorem spectralCutProj_coeff (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (spectralCutProj L s C u).coeff k = if 1 + freqSq L k ≤ C then u.coeff k else 0 :=
  spectralCutProj_def L s C u k

@[simp] theorem spectralCutProj_idem (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s) :
    spectralCutProj L s C (spectralCutProj L s C u) = spectralCutProj L s C u := by
  ext k; simp only [spectralCutProj_coeff]; split_ifs <;> rfl

/-- `spectralCutProj` is self-adjoint on `PeriodicBoxSobolev L s`. -/
theorem inner_spectralCutProj_left (L : Fin d → ℝ) (s C : ℝ) (u v : PeriodicBoxSobolev L s) :
    ⟪spectralCutProj L s C u, v⟫_ℂ = ⟪u, spectralCutProj L s C v⟫_ℂ := by
  refine (hasSum_inner (spectralCutProj L s C u) v).unique ?_
  convert hasSum_inner u (spectralCutProj L s C v) using 2 with k
  simp only [spectralCutProj_coeff]; split_ifs <;> simp

/-- `spectralCutProj` is non-expansive on `PeriodicBoxSobolev L s`. -/
theorem norm_spectralCutProj_le (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖spectralCutProj L s C u‖ ≤ ‖u‖ := by
  refine (norm_le_of_forall_le zero_le_one fun k ↦ ?_).trans_eq (one_mul _)
  rw [spectralCutProj_coeff, one_mul]
  split_ifs <;> simp [mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)]

/-- Tail contraction `‖u - spectralCutProj L s C u‖ ≤ ‖u‖`. -/
theorem norm_sub_spectralCutProj_le (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖u - spectralCutProj L s C u‖ ≤ ‖u‖ := by
  refine (norm_le_of_forall_le zero_le_one fun k ↦ ?_).trans_eq (one_mul _)
  rw [sub_coeff, spectralCutProj_coeff, one_mul]
  split_ifs <;> simp [mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)]

/-- `spectralCutProj` commutes with Fourier conjugation. -/
theorem spectralCutProj_conj (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s) :
    spectralCutProj L s C (conj u) = conj (spectralCutProj L s C u) := by
  ext k; simp only [spectralCutProj_coeff, conj_coeff, freqSq_neg]; split_ifs <;> simp

/-- `spectralCutProj` commutes with Sobolev inclusions `Hˢ → Hʳ` (`r ≤ s`). -/
theorem spectralCutProj_comm_inclusion (hrs : r ≤ s) (C : ℝ) (u : PeriodicBoxSobolev L s) :
    inclusion hrs (spectralCutProj L s C u) = spectralCutProj L r C (inclusion hrs u) := by
  ext k; simp

/-- Strong convergence `spectralCutProj L s C u → u` as `C → ∞`. -/
theorem tendsto_spectralCutProj_atTop (L : Fin d → ℝ) (s : ℝ) (u : PeriodicBoxSobolev L s) :
    Tendsto (fun C ↦ spectralCutProj L s C u) atTop (𝓝 u) := by
  refine tendsto_of_tendsto_coeff (hasSum_sq_normWeight_mul_norm_coeff u).summable
    (fun k ↦ ?_) (Eventually.of_forall fun C k ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 + freqSq L k)] with C hC
    simp [spectralCutProj_coeff, hC]
  · simp only [spectralCutProj_coeff]; split_ifs <;> simp [sq_nonneg]

private lemma spectralCutLift_multiplier_bound (L : Fin d → ℝ) (r s C : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L (s - r) k * |if 1 + freqSq L k ≤ C then (1 : ℝ) else 0| ≤
      max C 1 ^ (max (s - r) 0 / 2) := by
  split_ifs with hk
  · rw [abs_one, mul_one, sobolevWeight_def]
    rcases le_total r s with hrs | hsr
    · have hC : 1 ≤ C := (one_le_one_add_freqSq L k).trans hk
      rw [max_eq_left (sub_nonneg.2 hrs), max_eq_left hC]
      exact Real.rpow_le_rpow (one_add_freqSq_pos L k).le hk (by linarith)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_freqSq L k)
        (by linarith)).trans (Real.one_le_rpow (le_max_right C 1) (by positivity))
  · simp [Real.rpow_nonneg (by positivity : 0 ≤ max C 1)]

/-- Spectral cutoff regularity lift `Hʳ →L[ℂ] Hˢ` onto eigenmodes `1 + freqSq L k ≤ C`. -/
def spectralCutLift (L : Fin d → ℝ) (r s C : ℝ) :
    PeriodicBoxSobolev L r →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierCLM L r s (fun k ↦ if 1 + freqSq L k ≤ C then (1 : ℝ) else 0)
    (max C 1 ^ (max (s - r) 0 / 2)) (Real.rpow_nonneg (by positivity) _)
    (spectralCutLift_multiplier_bound L r s C)

theorem spectralCutLift_def (L : Fin d → ℝ) (r s C : ℝ) (u : PeriodicBoxSobolev L r)
    (k : Fin d → ℤ) :
    (spectralCutLift L r s C u).coeff k = if 1 + freqSq L k ≤ C then u.coeff k else 0 := by
  rw [spectralCutLift, realMultiplierCLM_coeff]; split_ifs <;> simp

@[simp] theorem spectralCutLift_coeff (L : Fin d → ℝ) (r s C : ℝ) (u : PeriodicBoxSobolev L r)
    (k : Fin d → ℤ) :
    (spectralCutLift L r s C u).coeff k = if 1 + freqSq L k ≤ C then u.coeff k else 0 :=
  spectralCutLift_def L r s C u k

/-- Operator norm bound `‖spectralCutLift L r s C u‖ ≤ C ^ ((s - r) / 2) * ‖u‖` for `r ≤ s`
and `1 ≤ C`. -/
theorem norm_spectralCutLift_le (hrs : r ≤ s) (hC : 1 ≤ C) (u : PeriodicBoxSobolev L r) :
    ‖spectralCutLift L r s C u‖ ≤ C ^ ((s - r) / 2) * ‖u‖ := by
  refine norm_le_of_forall_le (Real.rpow_nonneg (by linarith) _) fun k ↦ ?_
  simpa only [spectralCutLift, realMultiplierCLM_coeff] using norm_mul_real_le_of_bound (fun m ↦ by
    have hm := spectralCutLift_multiplier_bound L r s C m
    rwa [max_eq_left hC, max_eq_left (sub_nonneg.2 hrs)] at hm) u k

/-- For `C < 1`, `spectralCutLift L r s C` vanishes identically. -/
theorem spectralCutLift_eq_zero_of_lt_one (hC : C < 1) : spectralCutLift L r s C = 0 := by
  ext1 u; ext k; have hk : ¬ 1 + freqSq L k ≤ C := by linarith [one_le_one_add_freqSq L k]
  simp [hk]

/-- `inclusion hrs (spectralCutLift L r s C u) = spectralCutProj L r C u` for `r ≤ s`. -/
theorem inclusion_spectralCutLift (hrs : r ≤ s) (C : ℝ) (u : PeriodicBoxSobolev L r) :
    inclusion hrs (spectralCutLift L r s C u) = spectralCutProj L r C u := by ext k; simp

/-- `spectralCutLift` commutes with Fourier conjugation. -/
theorem spectralCutLift_conj (L : Fin d → ℝ) (r s C : ℝ) (u : PeriodicBoxSobolev L r) :
    spectralCutLift L r s C (conj u) = conj (spectralCutLift L r s C u) := by
  ext k; simp only [spectralCutLift_coeff, conj_coeff, freqSq_neg]; split_ifs <;> simp

private lemma backwardHeatCut_multiplier_bound (L : Fin d → ℝ) (r s t C : ℝ) (k : Fin d → ℤ) :
    sobolevWeight L (s - r) k *
        |if 1 + freqSq L k ≤ C then Real.exp (t * (1 + freqSq L k)) else 0| ≤
      max C 1 ^ (max (s - r) 0 / 2) * Real.exp (max t 0 * max C 0) := by
  split_ifs with hk
  · rw [abs_of_pos (Real.exp_pos _)]
    have hsw : sobolevWeight L (s - r) k ≤ max C 1 ^ (max (s - r) 0 / 2) := by
      simpa [hk] using spectralCutLift_multiplier_bound L r s C k
    have hexp : Real.exp (t * (1 + freqSq L k)) ≤ Real.exp (max t 0 * max C 0) := by
      apply Real.exp_le_exp.2
      have hk_nn : 0 ≤ 1 + freqSq L k := (one_add_freqSq_pos L k).le
      exact (mul_le_mul_of_nonneg_right (le_max_left t 0) hk_nn).trans
        (mul_le_mul_of_nonneg_left (hk.trans (le_max_left C 0)) (le_max_right t 0))
    exact mul_le_mul hsw hexp (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)
  · simp [mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ max C 1) _) (Real.exp_nonneg _)]

/-- Backward regularized heat propagator `e^{t(I - Δ)} spectralCutProj` on
`PeriodicBoxSobolev L s`. -/
def backwardHeatCut (L : Fin d → ℝ) (s t C : ℝ) :
    PeriodicBoxSobolev L s →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierCLM L s s
    (fun k ↦ if 1 + freqSq L k ≤ C then Real.exp (t * (1 + freqSq L k)) else 0)
    (max C 1 ^ (max (s - s) 0 / 2) * Real.exp (max t 0 * max C 0)) (by positivity)
    (backwardHeatCut_multiplier_bound L s s t C)

theorem backwardHeatCut_def (L : Fin d → ℝ) (s t C : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (backwardHeatCut L s t C u).coeff k =
      if 1 + freqSq L k ≤ C then (Real.exp (t * (1 + freqSq L k)) : ℂ) * u.coeff k else 0 := by
  rw [backwardHeatCut, realMultiplierCLM_coeff]; split_ifs <;> simp

@[simp] theorem backwardHeatCut_coeff (L : Fin d → ℝ) (s t C : ℝ) (u : PeriodicBoxSobolev L s)
    (k : Fin d → ℤ) :
    (backwardHeatCut L s t C u).coeff k =
      if 1 + freqSq L k ≤ C then (Real.exp (t * (1 + freqSq L k)) : ℂ) * u.coeff k else 0 :=
  backwardHeatCut_def L s t C u k

@[simp] theorem backwardHeatCut_zero (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s) :
    backwardHeatCut L s 0 C u = spectralCutProj L s C u := by ext k; simp

/-- Composition law `backwardHeatCut L s (t₁ + t₂) C u = backwardHeatCut L s t₁ C
(backwardHeatCut L s t₂ C u)`. -/
theorem backwardHeatCut_add (L : Fin d → ℝ) (s t₁ t₂ C : ℝ) (u : PeriodicBoxSobolev L s) :
    backwardHeatCut L s (t₁ + t₂) C u =
      backwardHeatCut L s t₁ C (backwardHeatCut L s t₂ C u) := by
  ext k; simp only [backwardHeatCut_coeff]; split_ifs
  · rw [← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  · simp

/-- Forward-backward cancellation `backwardHeatCut L s t C (heatSemigroup L s t u) =
spectralCutProj L s C u` for `t ≥ 0`. -/
theorem backwardHeatCut_comp_heatSemigroup (ht : 0 ≤ t) (C : ℝ) (u : PeriodicBoxSobolev L s) :
    backwardHeatCut L s t C (heatSemigroup L s t u) = spectralCutProj L s C u := by
  ext k; simp only [backwardHeatCut_coeff, heatSemigroup_coeff ht, spectralCutProj_coeff]
  split_ifs <;> [ (rw [← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp); rfl ]

/-- Backward-forward cancellation `heatSemigroup L s t (backwardHeatCut L s t C u) =
spectralCutProj L s C u` for `t ≥ 0`. -/
theorem heatSemigroup_comp_backwardHeatCut (ht : 0 ≤ t) (C : ℝ) (u : PeriodicBoxSobolev L s) :
    heatSemigroup L s t (backwardHeatCut L s t C u) = spectralCutProj L s C u := by
  ext k; simp only [heatSemigroup_coeff ht, backwardHeatCut_coeff, spectralCutProj_coeff]
  split_ifs <;> [ (rw [← _root_.mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp); simp ]

/-- Norm bound `‖backwardHeatCut L s t C u‖ ≤ exp(t * C) * ‖u‖` for `t ≥ 0`. -/
theorem norm_backwardHeatCut_le (ht : 0 ≤ t) (C : ℝ) (u : PeriodicBoxSobolev L s) :
    ‖backwardHeatCut L s t C u‖ ≤ Real.exp (t * C) * ‖u‖ := by
  refine norm_le_of_forall_le (Real.exp_pos _).le fun k ↦ ?_
  rw [backwardHeatCut_coeff]; split_ifs with hk
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← _root_.mul_assoc, _root_.mul_comm (normWeight L s k), _root_.mul_assoc]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk ht))
      (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))
  · simp [mul_nonneg (Real.exp_pos _).le (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _))]

/-- `backwardHeatCut` commutes with Fourier conjugation. -/
theorem backwardHeatCut_conj (L : Fin d → ℝ) (s t C : ℝ) (u : PeriodicBoxSobolev L s) :
    backwardHeatCut L s t C (conj u) = conj (backwardHeatCut L s t C u) := by
  ext k; simp only [backwardHeatCut_coeff, conj_coeff, freqSq_neg]
  split_ifs <;> simp only [_root_.map_mul, Complex.conj_ofReal, map_zero]

/-- Strong continuity of `t ↦ backwardHeatCut L s t C u` on `ℝ`. -/
theorem continuous_backwardHeatCut_apply (L : Fin d → ℝ) (s C : ℝ) (u : PeriodicBoxSobolev L s) :
    Continuous fun t : ℝ ↦ backwardHeatCut L s t C u := by
  rw [continuous_iff_continuousAt]; intro t₀
  let B : ℝ := Real.exp ((|t₀| + 1) * max C 0)
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ (2 * B) ^ 2 * (normWeight L s k * ‖u.coeff k‖) ^ 2)
    ((hasSum_sq_normWeight_mul_norm_coeff u).summable.mul_left ((2 * B) ^ 2)) (fun k ↦ ?_) ?_
  · simp only [backwardHeatCut_coeff]; split_ifs
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).mul
        continuous_const).continuousAt
    · exact continuousAt_const
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht_ball k
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have h1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht_ball
      exact abs_le.2 ⟨by linarith [neg_abs_le t₀, abs_lt.1 h1],
        by linarith [le_abs_self t₀, abs_lt.1 h1]⟩
    simp only [backwardHeatCut_coeff]; split_ifs with hk
    · have hbd (τ : ℝ) (hτ : |τ| ≤ |t₀| + 1) : |Real.exp (τ * (1 + freqSq L k))| ≤ B := by
        rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.2
        have hk0 : 0 ≤ 1 + freqSq L k := (one_add_freqSq_pos L k).le
        exact (mul_le_mul_of_nonneg_right (le_abs_self τ) hk0).trans
          (mul_le_mul hτ (hk.trans (le_max_left C 0)) hk0 (by positivity))
      exact sq_normWeight_exp_diff_le (hbd t ht_abs)
        (hbd t₀ (by linarith [abs_nonneg t₀])) (u.coeff k) k
    · rw [sub_self, norm_zero, MulZeroClass.mul_zero, zero_pow (by norm_num : 2 ≠ 0)]; positivity

/-- Backward regularized heat lift `Hʳ →L[ℂ] Hˢ` onto eigenmodes `1 + freqSq L k ≤ C`. -/
def backwardHeatCutLift (L : Fin d → ℝ) (r s t C : ℝ) :
    PeriodicBoxSobolev L r →L[ℂ] PeriodicBoxSobolev L s :=
  realMultiplierCLM L r s
    (fun k ↦ if 1 + freqSq L k ≤ C then Real.exp (t * (1 + freqSq L k)) else 0)
    (max C 1 ^ (max (s - r) 0 / 2) * Real.exp (max t 0 * max C 0)) (by positivity)
    (backwardHeatCut_multiplier_bound L r s t C)

theorem backwardHeatCutLift_def (L : Fin d → ℝ) (r s t C : ℝ) (u : PeriodicBoxSobolev L r)
    (k : Fin d → ℤ) :
    (backwardHeatCutLift L r s t C u).coeff k =
      if 1 + freqSq L k ≤ C then (Real.exp (t * (1 + freqSq L k)) : ℂ) * u.coeff k else 0 := by
  rw [backwardHeatCutLift, realMultiplierCLM_coeff]; split_ifs <;> simp

@[simp] theorem backwardHeatCutLift_coeff (L : Fin d → ℝ) (r s t C : ℝ)
    (u : PeriodicBoxSobolev L r) (k : Fin d → ℤ) :
    (backwardHeatCutLift L r s t C u).coeff k =
      if 1 + freqSq L k ≤ C then (Real.exp (t * (1 + freqSq L k)) : ℂ) * u.coeff k else 0 :=
  backwardHeatCutLift_def L r s t C u k

/-- Compatibility of `backwardHeatCutLift` with Sobolev inclusion `Hˢ → Hʳ` (`r ≤ s`). -/
theorem inclusion_backwardHeatCutLift (hrs : r ≤ s) (t C : ℝ) (u : PeriodicBoxSobolev L r) :
    inclusion hrs (backwardHeatCutLift L r s t C u) = backwardHeatCut L r t C u := by ext k; simp

/-- Operator norm bound `‖backwardHeatCutLift L r s t C u‖ ≤ C ^ ((s - r) / 2) * exp(t * C) *
‖u‖` for `t ≥ 0`, `1 ≤ C`, and `r ≤ s`. -/
theorem norm_backwardHeatCutLift_le (ht : 0 ≤ t) (hC : 1 ≤ C) (hrs : r ≤ s)
    (u : PeriodicBoxSobolev L r) :
    ‖backwardHeatCutLift L r s t C u‖ ≤ C ^ ((s - r) / 2) * Real.exp (t * C) * ‖u‖ := by
  refine norm_le_of_forall_le (by positivity) fun k ↦ ?_
  simpa only [backwardHeatCutLift, realMultiplierCLM_coeff] using norm_mul_real_le_of_bound (fun m ↦
    by have hm := backwardHeatCut_multiplier_bound L r s t C m
       rwa [max_eq_left hC, max_eq_left (sub_nonneg.2 hrs), max_eq_left ht,
         max_eq_left (zero_le_one.trans hC)] at hm) u k

/-- Time differentiability of `τ ↦ backwardHeatCut L s τ C u` in `PeriodicBoxSobolev L s`. -/
theorem hasDerivAt_backwardHeatCut (L : Fin d → ℝ) (s t C : ℝ) (u : PeriodicBoxSobolev L s) :
    HasDerivAt (fun τ : ℝ ↦ backwardHeatCut L s τ C u)
      (backwardHeatCut L s t C u + negLaplacian L s (backwardHeatCutLift L s (s + 2) t C u)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let B : ℝ := max C 0 * Real.exp ((|t| + 1) * max C 0)
  have hB : 0 ≤ B := by positivity
  have hcoeff_rhs (k : Fin d → ℤ) : (backwardHeatCut L s t C u +
      negLaplacian L s (backwardHeatCutLift L s (s + 2) t C u)).coeff k =
      if 1 + freqSq L k ≤ C then
        ((1 + freqSq L k : ℝ) : ℂ) * (Real.exp (t * (1 + freqSq L k)) : ℂ) * u.coeff k
      else 0 := by
    simp only [add_coeff, backwardHeatCut_coeff, negLaplacian_coeff, backwardHeatCutLift_coeff]
    split_ifs <;> [ (push_cast; ring); simp ]
  refine tendsto_of_tendsto_coeff
    (bound := fun k ↦ (2 * B) ^ 2 * (normWeight L s k * ‖u.coeff k‖) ^ 2)
    ((hasSum_sq_normWeight_mul_norm_coeff u).summable.mul_left ((2 * B) ^ 2)) (fun k ↦ ?_) ?_
  · rw [hcoeff_rhs k]; by_cases hk : 1 + freqSq L k ≤ C <;> simp only [hk, ↓reduceIte]
    · exact (hasDerivAt_iff_tendsto_slope_zero.1
        (hasDerivAt_ofReal_exp_mul (1 + freqSq L k) t (u.coeff k))).congr fun h ↦ by
        simp [real_smul_coeff, sub_coeff, backwardHeatCut_coeff, hk]
    · exact tendsto_const_nhds.congr fun h ↦ by
        simp [real_smul_coeff, sub_coeff, backwardHeatCut_coeff, hk]
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh0 hh_ball k
    have hh_abs : |h| < 1 := by simpa [Real.dist_eq] using hh_ball
    rw [real_smul_coeff, sub_coeff, backwardHeatCut_coeff, backwardHeatCut_coeff, hcoeff_rhs k]
    split_ifs with hk
    · have hk0 : 0 ≤ 1 + freqSq L k := (one_add_freqSq_pos L k).le
      have hkC : 1 + freqSq L k ≤ max C 0 := hk.trans (le_max_left C 0)
      have hbd_deriv : ∀ τ ∈ Set.uIcc t (t + h),
          |(1 + freqSq L k) * Real.exp (τ * (1 + freqSq L k))| ≤ B := fun τ hτ ↦ by
        have hτ_le : |τ| ≤ |t| + 1 := by
          rcases Set.mem_uIcc.1 hτ with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_lt.1 hh_abs],
              by linarith [le_abs_self t, abs_lt.1 hh_abs]⟩
        rw [abs_mul, abs_of_nonneg hk0, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hkC (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self τ)
          hk0).trans (mul_le_mul hτ_le hkC hk0 (by positivity)))) (Real.exp_nonneg _)
          (le_max_right C 0)
      rw [Complex.ofReal_inv]
      exact (sq_normWeight_slope_exp_le (L := L) (s := s) hh0 hbd_deriv
        (hbd_deriv t Set.left_mem_uIcc) (u.coeff k) k).trans_eq (by ring)
    · rw [sub_self, MulZeroClass.mul_zero, sub_self, norm_zero, MulZeroClass.mul_zero,
        zero_pow (by norm_num : 2 ≠ 0)]; positivity

end SpectralCutoff

end PeriodicBox
