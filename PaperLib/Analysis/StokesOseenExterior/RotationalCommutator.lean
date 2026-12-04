/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import PaperLib.Analysis.StokesOseenExterior.SobolevBridge
public import PaperLib.Analysis.StokesOseenExterior.StokesWeak

import PaperLib.Analysis.PDE.StokesOseenExterior.StokesTransfer
import PaperLib.Analysis.StokesOseenExterior.AxialRotation
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.W1p.Localization

/-!
# Generalized Rotational Drift Generator and Localized Commutator Estimate

This module develops the real rotational drift generator for $W^{1,p}$ vector fields on open
domains in $\mathbb{R}^3$, canonical real/imaginary $L^2$ and $W^{1,2}$ splitting and
constant-shifted pressure-lifting lemmas, and the localized three-term boundary-cutoff rotational
commutator estimate for weak Stokes solutions on open subsets of a ball $B(0, R)$:

* `PaperLib.Analysis.StokesOseenExterior.rotationalDriftFn`,
  `PaperLib.Analysis.StokesOseenExterior.realRotDriftFn`,
  `PaperLib.Analysis.StokesOseenExterior.abs_rotationalDriftFn_le`,
  `PaperLib.Analysis.StokesOseenExterior.memLp_and_lpNorm_rotationalDriftFn_on_subset`:
  pointwise rotational drift generator $(\omega \times u)_j - \langle \omega \times x,
  \nabla u_j(x) \rangle$ for arbitrary angular velocity $\omega \in \mathbb{R}^3$ and
  $u \in W^{1,p}(D)^3$, its $e_1$ specialization, pointwise bounds, and $L^2$ estimates on bounded
  measurable subsets.
* `PaperLib.Analysis.StokesOseenExterior.complexVecOfLp`,
  `PaperLib.Analysis.StokesOseenExterior.complexVecOfW1p`,
  `PaperLib.Analysis.StokesOseenExterior.complexGradOfW1p`,
  `PaperLib.Analysis.StokesOseenExterior.ae_eq_complexVecOfLp_iff`,
  `PaperLib.Analysis.StokesOseenExterior.ae_eq_complexVecOfW1p_iff`,
  `PaperLib.Analysis.StokesOseenExterior.ae_eq_complexGradOfW1p_iff`,
  `PaperLib.Analysis.StokesOseenExterior.exists_lp_re_im_of_memLp_vec3C`,
  `PaperLib.Analysis.StokesOseenExterior.exists_w1p_re_im_of_hasWeakSpatialGradVec`,
  `PaperLib.Analysis.StokesOseenExterior.hasWeakGradScalarOn_sub_const`,
  `PaperLib.Analysis.StokesOseenExterior.exists_w1p_of_hasMultiIndexWeakDeriv_sub_const`,
  `PaperLib.Analysis.StokesOseenExterior.exists_w1p_re_im_of_hasWeakGradScalarOn`:
  canonical real/imaginary $L^2$ and $W^{1,2}$ splitting and constant-shifted weak-gradient
  lifting lemmas.
* `PaperLib.Analysis.StokesOseenExterior.rotationalDriftVal_re_im_ae_eq`,
  `PaperLib.Analysis.StokesOseenExterior.integral_rotationalDrift_re_eq_real_sum`:
  real/imaginary decomposition of the complex rotational drift pairing
  $\mathrm{Re}\int_D T^{\mathrm{rot}}(v, Dv) \cdot \overline{F}$.
* `PaperLib.Analysis.StokesOseenExterior.real_rotational_commutator_bound`:
  transfers a divergence-free weak Stokes solution from an open subset $D \subseteq B(0, R)$ to
  $B(0, R)$ via a smooth outer cutoff $\psi$ (with $\nabla\psi$ supported in a fixed open set
  $A \subseteq D$), invokes the exact ball Stokes-rotation identity from `AxialRotation`, cancels
  the outer region $B(0, R) \setminus K$, and bounds the remaining three localized terms.
-/

namespace PaperLib.Analysis.StokesOseenExterior

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Generalized Rotational Drift Generator and $L^2$ Bounds -/

private lemma crossProduct_zero (a b : Fin 3 → ℝ) :
    crossProduct a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

private lemma crossProduct_one (a b : Fin 3 → ℝ) :
    crossProduct a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

private lemma crossProduct_two (a b : Fin 3 → ℝ) :
    crossProduct a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- Pointwise real rotational drift generator
$(\omega \times u(x))_j - \langle \omega \times x, \nabla u_j(x) \rangle$ for angular velocity
$\omega \in \mathbb{R}^3$ and $u \in W^{1,p}(D)^3$. -/
@[expose] public noncomputable def rotationalDriftFn {D : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (omega : Euclid3) (u : Fin 3 → W1p volume D p) (j : Fin 3) (x : Euclid3) : ℝ :=
  (crossProduct omega.ofLp (fun l : Fin 3 ↦ (W1p.value (u l) : Euclid3 → ℝ) x)) j -
    ⟪WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp), W1p.gradient (u j) x⟫_ℝ

/-- Definitional unfolding of `rotationalDriftFn`. -/
public lemma rotationalDriftFn_def {D : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (omega : Euclid3) (u : Fin 3 → W1p volume D p) (j : Fin 3) (x : Euclid3) :
    rotationalDriftFn omega u j x =
      (crossProduct omega.ofLp (fun l : Fin 3 ↦ (W1p.value (u l) : Euclid3 → ℝ) x)) j -
        ⟪WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp), W1p.gradient (u j) x⟫_ℝ := rfl

/-- Rotational drift with zero angular velocity vanishes identically. -/
@[simp] public lemma rotationalDriftFn_zero_omega {D : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Fin 3 → W1p volume D p) (j : Fin 3) (x : Euclid3) :
    rotationalDriftFn 0 u j x = 0 := by
  have hcross : WithLp.toLp 2 (crossProduct (0 : Euclid3).ofLp x.ofLp) = 0 := by
    ext k; fin_cases k <;> simp
  rw [rotationalDriftFn, hcross, inner_zero_left, sub_zero]
  fin_cases j <;> simp

/-- Scalar homogeneity of `rotationalDriftFn` in the angular velocity $\omega$. -/
public lemma rotationalDriftFn_smul_omega {D : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (omega : Euclid3) (u : Fin 3 → W1p volume D p) (j : Fin 3) (x : Euclid3) :
    rotationalDriftFn (c • omega) u j x = c * rotationalDriftFn omega u j x := by
  have hcross : WithLp.toLp 2 (crossProduct (c • omega).ofLp x.ofLp) =
      c • WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp) := by
    ext k; fin_cases k <;>
      simp [crossProduct_zero, crossProduct_one, crossProduct_two]
  rw [rotationalDriftFn, rotationalDriftFn, hcross, inner_smul_left, conj_trivial]
  fin_cases j
  · simp [crossProduct_zero]; ring
  · simp [crossProduct_one]; ring
  · simp [crossProduct_two]; ring

/-- Specialization of `rotationalDriftFn` to $\omega = e_1$ in componentwise form. -/
public lemma rotationalDriftFn_e1_eq {D : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Fin 3 → W1p volume D p) (j : Fin 3) (x : Euclid3) :
    rotationalDriftFn (EuclideanSpace.single 0 (1 : ℝ)) u j x =
      match j with
      | 0 => -⟪crossE1Euclid3 x, W1p.gradient (u 0) x⟫_ℝ
      | 1 => -W1p.value (u 2) x - ⟪crossE1Euclid3 x, W1p.gradient (u 1) x⟫_ℝ
      | 2 => W1p.value (u 1) x - ⟪crossE1Euclid3 x, W1p.gradient (u 2) x⟫_ℝ := by
  have hcross :
      WithLp.toLp 2 (crossProduct (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp x.ofLp) =
        crossE1Euclid3 x := by
    ext k; fin_cases k <;>
      simp [crossProduct_zero, crossProduct_one, crossProduct_two]
  rw [rotationalDriftFn, hcross]
  fin_cases j
  · simp [crossProduct_zero]
  · simp [crossProduct_one]
  · simp [crossProduct_two]

/-- Pointwise real axial rotational drift generator
$(e_1 \times u)_j - \langle e_1 \times x, \nabla u_j(x) \rangle$ for $u \in W^{1,2}(D)^3$,
obtained by specializing `rotationalDriftFn` to $\omega = e_1$. -/
@[expose] public noncomputable def realRotDriftFn {D : Opens Euclid3} (u : Fin 3 → W1p volume D 2)
    (j : Fin 3) (x : Euclid3) : ℝ :=
  rotationalDriftFn (EuclideanSpace.single 0 (1 : ℝ)) u j x

/-- Componentwise characterization of `realRotDriftFn`. -/
public lemma realRotDriftFn_eq_match {D : Opens Euclid3} (u : Fin 3 → W1p volume D 2)
    (j : Fin 3) (x : Euclid3) :
    realRotDriftFn u j x =
      match j with
      | 0 => -⟪crossE1Euclid3 x, W1p.gradient (u 0) x⟫_ℝ
      | 1 => -W1p.value (u 2) x - ⟪crossE1Euclid3 x, W1p.gradient (u 1) x⟫_ℝ
      | 2 => W1p.value (u 1) x - ⟪crossE1Euclid3 x, W1p.gradient (u 2) x⟫_ℝ :=
  rotationalDriftFn_e1_eq u j x

private lemma norm_crossProduct_euclid3_le (a b : Euclid3) :
    ‖WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossProduct_zero, crossProduct_one, crossProduct_two, Real.norm_eq_abs, sq_abs]
  have hlag :
      (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 =
      (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by ring
  linarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

/-- Pointwise bound on `rotationalDriftFn omega u j x` in terms of `‖omega‖`, `‖x‖`, `u`,
and `∇u`. -/
public theorem abs_rotationalDriftFn_le {D : Opens Euclid3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (omega : Euclid3) (u : Fin 3 → W1p volume D p) (j : Fin 3) (x : Euclid3) :
    |rotationalDriftFn omega u j x| ≤
      ‖omega‖ * ((∑ l : Fin 3, |(W1p.value (u l) : Euclid3 → ℝ) x|) +
        ‖x‖ * ‖W1p.gradient (u j) x‖) := by
  let ux : Euclid3 := WithLp.toLp 2 fun l : Fin 3 ↦ (W1p.value (u l) : Euclid3 → ℝ) x
  have hux_norm : ‖ux‖ ≤ ∑ l : Fin 3, |(W1p.value (u l) : Euclid3 → ℝ) x| := by
    have hsq : ‖ux‖ ^ 2 ≤ (∑ l : Fin 3, |(W1p.value (u l) : Euclid3 → ℝ) x|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [ux, Real.norm_eq_abs]
      nlinarith [abs_nonneg ((W1p.value (u 0) : Euclid3 → ℝ) x),
        abs_nonneg ((W1p.value (u 1) : Euclid3 → ℝ) x),
        abs_nonneg ((W1p.value (u 2) : Euclid3 → ℝ) x)]
    exact (sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
  have h1 : |(crossProduct omega.ofLp (fun l : Fin 3 ↦ (W1p.value (u l) : Euclid3 → ℝ) x)) j| ≤
      ‖omega‖ * ∑ l : Fin 3, |(W1p.value (u l) : Euclid3 → ℝ) x| := by
    have hcomp :
        |(crossProduct omega.ofLp (fun l : Fin 3 ↦ (W1p.value (u l) : Euclid3 → ℝ) x)) j| ≤
          ‖WithLp.toLp 2 (crossProduct omega.ofLp ux.ofLp)‖ := by
      simpa only [ux, Real.norm_eq_abs] using
        PiLp.norm_apply_le (WithLp.toLp 2 (crossProduct omega.ofLp ux.ofLp)) j
    exact hcomp.trans ((norm_crossProduct_euclid3_le omega ux).trans
      (mul_le_mul_of_nonneg_left hux_norm (norm_nonneg _)))
  have h2 : |⟪WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp), W1p.gradient (u j) x⟫_ℝ| ≤
      ‖omega‖ * (‖x‖ * ‖W1p.gradient (u j) x‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hcx : ‖WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp)‖ ≤ ‖omega‖ * ‖x‖ :=
      norm_crossProduct_euclid3_le omega x
    calc ‖WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp)‖ * ‖W1p.gradient (u j) x‖
        ≤ (‖omega‖ * ‖x‖) * ‖W1p.gradient (u j) x‖ :=
          mul_le_mul_of_nonneg_right hcx (norm_nonneg _)
      _ = ‖omega‖ * (‖x‖ * ‖W1p.gradient (u j) x‖) := by ring
  rw [rotationalDriftFn_def]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (mul_add _ _ _).symm)

private lemma norm_euclid3_single_zero : ‖(EuclideanSpace.single 0 (1 : ℝ) : Euclid3)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

private lemma abs_realRotDriftFn_le {D : Opens Euclid3} (u : Fin 3 → W1p volume D 2) (j : Fin 3)
    {r : ℝ} {x : Euclid3} (hx : ‖x‖ ≤ r) :
    |realRotDriftFn u j x| ≤
      (∑ l : Fin 3, |(W1p.value (u l) : Euclid3 → ℝ) x|) + r * ‖W1p.gradient (u j) x‖ := by
  have h := abs_rotationalDriftFn_le (EuclideanSpace.single 0 (1 : ℝ)) u j x
  rw [norm_euclid3_single_zero, one_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

private lemma abs_integral_mul_le_lpNorm {μ : Measure Euclid3} {f g : Euclid3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have h1 : |∫ x, f x * g x ∂μ| = |⟪hf.toLp f, hg.toLp g⟫_ℝ| := by
    congr 1; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1]
  refine (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)).trans_eq ?_
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_congr_ae hg.coeFn_toLp,
    lpNorm, lpNorm]

private lemma lpNorm_le_of_ae_abs_le_sum_add_mul {μ : Measure Euclid3} {r c : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) {f : Euclid3 → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    {U : Fin 3 → Euclid3 → ℝ} (hU : ∀ l : Fin 3, MemLp (U l) 2 μ)
    {G : Euclid3 → Euclid3} (hG : MemLp G 2 μ)
    (hpt : ∀ᵐ x ∂μ, |f x| ≤ c * ((∑ l : Fin 3, |U l x|) + r * ‖G x‖)) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ c * ((∑ l : Fin 3, lpNorm (U l) 2 μ) + r * lpNorm G 2 μ) := by
  let H : Euclid3 → ℝ := fun x ↦ c * ((∑ l : Fin 3, |U l x|) + r * ‖G x‖)
  have hUn : ∀ l : Fin 3, MemLp (fun x ↦ |U l x|) 2 μ := fun l ↦ by
    simpa only [Real.norm_eq_abs] using (hU l).norm
  have hSum : MemLp (fun x ↦ ∑ l : Fin 3, |U l x|) 2 μ :=
    (((hUn 0).add (hUn 1)).add (hUn 2)).ae_eq (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Fin.sum_univ_three])
  have hH : MemLp H 2 μ := (hSum.add (hG.norm.const_mul r)).const_mul c
  refine ⟨hH.mono' hf_meas (hpt.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx), ?_⟩
  have hle_e : eLpNorm f 2 μ ≤ eLpNorm H 2 μ :=
    eLpNorm_mono_ae hf_meas (hpt.mono fun x hx ↦ by
      have hH_nn : 0 ≤ H x := mul_nonneg hc
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mul_nonneg hr (norm_nonneg _)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hH_nn]; exact hx)
  have hH_smul : eLpNorm H 2 μ =
      ENNReal.ofReal c * eLpNorm (fun x ↦ (∑ l : Fin 3, |U l x|) + r * ‖G x‖) 2 μ := by
    change eLpNorm (c • fun x ↦ (∑ l : Fin 3, |U l x|) + r * ‖G x‖) 2 μ = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]
  have hSum_e : eLpNorm (fun x ↦ ∑ l : Fin 3, |U l x|) 2 μ ≤
      (eLpNorm (U 0) 2 μ + eLpNorm (U 1) 2 μ) + eLpNorm (U 2) 2 μ := by
    have hrew : (fun x ↦ ∑ l : Fin 3, |U l x|) = fun x ↦ (|U 0 x| + |U 1 x|) + |U 2 x| :=
      funext fun x ↦ Fin.sum_univ_three _
    have hn : ∀ l : Fin 3, eLpNorm (fun x ↦ |U l x|) 2 μ = eLpNorm (U l) 2 μ := fun l ↦
      eLpNorm_congr_norm_ae (hUn l).aestronglyMeasurable (hU l).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
    rw [hrew]
    exact (eLpNorm_add_le one_le_two).trans
      (add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add (hn 0).le (hn 1).le)) (hn 2).le)
  have hGm_e : eLpNorm (fun x ↦ r * ‖G x‖) 2 μ = ENNReal.ofReal r * eLpNorm G 2 μ := by
    change eLpNorm (r • fun x ↦ ‖G x‖) 2 μ = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hr, eLpNorm_norm]; exact hG.aestronglyMeasurable
  have htot : eLpNorm f 2 μ ≤ ENNReal.ofReal c *
      (((eLpNorm (U 0) 2 μ + eLpNorm (U 1) 2 μ) + eLpNorm (U 2) 2 μ) +
        ENNReal.ofReal r * eLpNorm G 2 μ) :=
    hle_e.trans (hH_smul.le.trans (mul_le_mul_of_nonneg_left
      ((eLpNorm_add_le one_le_two).trans (add_le_add hSum_e hGm_e.le)) bot_le))
  have h01 : eLpNorm (U 0) 2 μ + eLpNorm (U 1) 2 μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(hU 0).eLpNorm_ne_top, (hU 1).eLpNorm_ne_top⟩
  have h012 : (eLpNorm (U 0) 2 μ + eLpNorm (U 1) 2 μ) + eLpNorm (U 2) 2 μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h01, (hU 2).eLpNorm_ne_top⟩
  have hGne : ENNReal.ofReal r * eLpNorm G 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨h012, hGne⟩)) htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_add h012 hGne,
    ENNReal.toReal_add h01 (hU 2).eLpNorm_ne_top,
    ENNReal.toReal_add (hU 0).eLpNorm_ne_top (hU 1).eLpNorm_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at hreal
  simpa only [lpNorm, Fin.sum_univ_three] using hreal

private lemma aestronglyMeasurable_rotationalDriftFn {D : Opens Euclid3} (omega : Euclid3)
    (u : Fin 3 → W1p volume D 2) (j : Fin 3) {S : Set Euclid3} (hSD : S ⊆ (D : Set Euclid3)) :
    AEStronglyMeasurable (rotationalDriftFn omega u j) (volume.restrict S) := by
  have hcross :
      Continuous (fun x : Euclid3 ↦ WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
    fin_cases k
    · change Continuous (fun x : Euclid3 ↦ omega 1 * x 2 - omega 2 * x 1); fun_prop
    · change Continuous (fun x : Euclid3 ↦ omega 2 * x 0 - omega 0 * x 2); fun_prop
    · change Continuous (fun x : Euclid3 ↦ omega 0 * x 1 - omega 1 * x 0); fun_prop
  have hinner : AEStronglyMeasurable
      (fun x ↦ ⟪WithLp.toLp 2 (crossProduct omega.ofLp x.ofLp), W1p.gradient (u j) x⟫_ℝ)
      (volume.restrict S) :=
    hcross.aestronglyMeasurable.inner
      ((Lp.aestronglyMeasurable (W1p.gradient (u j))).mono_measure
        (Measure.restrict_mono hSD le_rfl))
  have hval : ∀ l : Fin 3,
      AEStronglyMeasurable (W1p.value (u l) : Euclid3 → ℝ) (volume.restrict S) := fun l ↦
    (Lp.aestronglyMeasurable (W1p.value (u l))).mono_measure (Measure.restrict_mono hSD le_rfl)
  have hfirst : AEStronglyMeasurable
      (fun x ↦ (crossProduct omega.ofLp (fun l : Fin 3 ↦ (W1p.value (u l) : Euclid3 → ℝ) x)) j)
      (volume.restrict S) := by
    fin_cases j
    · change AEStronglyMeasurable
        (fun x ↦ omega 1 * (W1p.value (u 2) : Euclid3 → ℝ) x -
          omega 2 * (W1p.value (u 1) : Euclid3 → ℝ) x) (volume.restrict S)
      exact ((hval 2).const_mul (omega 1)).sub ((hval 1).const_mul (omega 2))
    · change AEStronglyMeasurable
        (fun x ↦ omega 2 * (W1p.value (u 0) : Euclid3 → ℝ) x -
          omega 0 * (W1p.value (u 2) : Euclid3 → ℝ) x) (volume.restrict S)
      exact ((hval 0).const_mul (omega 2)).sub ((hval 2).const_mul (omega 0))
    · change AEStronglyMeasurable
        (fun x ↦ omega 0 * (W1p.value (u 1) : Euclid3 → ℝ) x -
          omega 1 * (W1p.value (u 0) : Euclid3 → ℝ) x) (volume.restrict S)
      exact ((hval 1).const_mul (omega 0)).sub ((hval 0).const_mul (omega 1))
  exact hfirst.sub hinner

/-- $L^2$ membership and norm bound for `rotationalDriftFn omega u j` on any bounded measurable
subset `S ⊆ D ∩ closedBall 0 r`. -/
public theorem memLp_and_lpNorm_rotationalDriftFn_on_subset {D : Opens Euclid3} (omega : Euclid3)
    (u : Fin 3 → W1p volume D 2) (j : Fin 3) {S : Set Euclid3} (hSD : S ⊆ (D : Set Euclid3))
    (hSm : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r) (hSr : S ⊆ closedBall (0 : Euclid3) r) :
    MemLp (rotationalDriftFn omega u j) 2 (volume.restrict S) ∧
    lpNorm (rotationalDriftFn omega u j) 2 (volume.restrict S) ≤
      ‖omega‖ * ((∑ l : Fin 3, lpNorm (W1p.value (u l) : Euclid3 → ℝ) 2 (volume.restrict S)) +
        r * ‖W1p.gradient (u j)‖) := by
  have hU : ∀ l : Fin 3, MemLp (W1p.value (u l) : Euclid3 → ℝ) 2 (volume.restrict S) := fun l ↦
    (Lp.memLp (W1p.value (u l))).mono_measure (Measure.restrict_mono hSD le_rfl)
  have hG : MemLp (W1p.gradient (u j) : Euclid3 → Euclid3) 2 (volume.restrict S) :=
    (Lp.memLp (W1p.gradient (u j))).mono_measure (Measure.restrict_mono hSD le_rfl)
  have hpt : ∀ᵐ x ∂volume.restrict S,
      |rotationalDriftFn omega u j x| ≤
        ‖omega‖ * ((∑ l : Fin 3, |(W1p.value (u l) : Euclid3 → ℝ) x|) +
          r * ‖W1p.gradient (u j) x‖) := by
    rw [ae_restrict_iff' hSm]
    exact Eventually.of_forall fun x hx ↦
      (abs_rotationalDriftFn_le omega u j x).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hSr hx)) (norm_nonneg _)))
          (norm_nonneg _))
  obtain ⟨hm, hle⟩ := lpNorm_le_of_ae_abs_le_sum_add_mul (norm_nonneg omega) hr
    (aestronglyMeasurable_rotationalDriftFn omega u j hSD) hU hG hpt
  have hG_le : lpNorm (W1p.gradient (u j) : Euclid3 → Euclid3) 2 (volume.restrict S) ≤
      ‖W1p.gradient (u j)‖ := by
    rw [lpNorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp (W1p.gradient (u j))).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hSD le_rfl))
  exact ⟨hm, hle.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG_le hr)) (norm_nonneg omega))⟩

private lemma memLp_and_lpNorm_realRotDriftFn_on_subset {D : Opens Euclid3}
    (u : Fin 3 → W1p volume D 2) (j : Fin 3) {S : Set Euclid3} (hSD : S ⊆ (D : Set Euclid3))
    (hSm : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r) (hSr : S ⊆ closedBall (0 : Euclid3) r) :
    MemLp (realRotDriftFn u j) 2 (volume.restrict S) ∧
    lpNorm (realRotDriftFn u j) 2 (volume.restrict S) ≤
      (∑ l : Fin 3, lpNorm (W1p.value (u l) : Euclid3 → ℝ) 2 (volume.restrict S)) +
        r * ‖W1p.gradient (u j)‖ := by
  have h := memLp_and_lpNorm_rotationalDriftFn_on_subset
    (EuclideanSpace.single 0 (1 : ℝ)) u j hSD hSm hr hSr
  rw [norm_euclid3_single_zero, one_mul] at h
  exact h

/-! ### Section 2: Canonical Real/Complex $L^2$/$W^{1,2}$ Splitting and Drift Pairing -/

/-- Complex vector field assembled from real and imaginary `Lp` component representatives. -/
public noncomputable def complexVecOfLp {S : Set Euclid3}
    (fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict S)) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    ((fRe j : Euclid3 → ℝ) x : ℂ) + Complex.I * ((fIm j : Euclid3 → ℝ) x : ℂ)

/-- Complex vector field assembled from real and imaginary `W1p` component representatives. -/
public noncomputable def complexVecOfW1p {D : Opens Euclid3}
    (uRe uIm : Fin 3 → W1p volume D 2) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    ((W1p.value (uRe j) : Euclid3 → ℝ) x : ℂ) +
      Complex.I * ((W1p.value (uIm j) : Euclid3 → ℝ) x : ℂ)

/-- Complex spatial gradient matrix assembled from real and imaginary `W1p` gradient
representatives. -/
public noncomputable def complexGradOfW1p {D : Opens Euclid3}
    (uRe uIm : Fin 3 → W1p volume D 2) (x : Euclid3) : Mat3C :=
  WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
    (W1p.gradient (uRe jk.1) x jk.2 : ℂ) + Complex.I * (W1p.gradient (uIm jk.1) x jk.2 : ℂ)

/-- Almost-everywhere equivalence between a complex vector field and `complexVecOfLp fRe fIm`
characterizes real and imaginary components coordinatewise. -/
public theorem ae_eq_complexVecOfLp_iff {S : Set Euclid3} {F : Euclid3 → Vec3C}
    {fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict S)} :
    F =ᵐ[volume.restrict S] complexVecOfLp fRe fIm ↔
      ∀ j : Fin 3,
        (fRe j : Euclid3 → ℝ) =ᵐ[volume.restrict S] (fun x ↦ (F x j).re) ∧
        (fIm j : Euclid3 → ℝ) =ᵐ[volume.restrict S] (fun x ↦ (F x j).im) := by
  constructor
  · intro h j
    refine ⟨?_, ?_⟩ <;> filter_upwards [h] with x hx <;> rw [hx] <;> simp [complexVecOfLp]
  · intro h
    filter_upwards [ae_all_iff.mpr fun j ↦ (h j).1,
      ae_all_iff.mpr fun j ↦ (h j).2] with x hre him
    ext j
    apply Complex.ext
    · simpa [complexVecOfLp] using (hre j).symm
    · simpa [complexVecOfLp] using (him j).symm

/-- Almost-everywhere equivalence between a complex vector field and `complexVecOfW1p uRe uIm`
characterizes real and imaginary components coordinatewise. -/
public theorem ae_eq_complexVecOfW1p_iff {D : Opens Euclid3} {v : Euclid3 → Vec3C}
    {uRe uIm : Fin 3 → W1p volume D 2} :
    v =ᵐ[volume.restrict (D : Set Euclid3)] complexVecOfW1p uRe uIm ↔
      ∀ j : Fin 3,
        (W1p.value (uRe j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
          (fun x ↦ (v x j).re) ∧
        (W1p.value (uIm j) : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)]
          (fun x ↦ (v x j).im) := by
  constructor
  · intro h j
    refine ⟨?_, ?_⟩ <;> filter_upwards [h] with x hx <;> rw [hx] <;> simp [complexVecOfW1p]
  · intro h
    filter_upwards [ae_all_iff.mpr fun j ↦ (h j).1,
      ae_all_iff.mpr fun j ↦ (h j).2] with x hre him
    ext j
    apply Complex.ext
    · simpa [complexVecOfW1p] using (hre j).symm
    · simpa [complexVecOfW1p] using (him j).symm

/-- Almost-everywhere equivalence between a complex gradient tensor and `complexGradOfW1p uRe uIm`
characterizes real and imaginary row gradients coordinatewise. -/
public theorem ae_eq_complexGradOfW1p_iff {D : Opens Euclid3} {Dv : Euclid3 → Mat3C}
    {uRe uIm : Fin 3 → W1p volume D 2} :
    Dv =ᵐ[volume.restrict (D : Set Euclid3)] complexGradOfW1p uRe uIm ↔
      ∀ j : Fin 3,
        (W1p.gradient (uRe j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) ∧
        (W1p.gradient (uIm j) : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
          (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) := by
  constructor
  · intro h j
    refine ⟨?_, ?_⟩ <;>
      filter_upwards [h] with x hx <;> ext k <;> rw [hx] <;> simp [complexGradOfW1p]
  · intro h
    filter_upwards [ae_all_iff.mpr fun j ↦ (h j).1,
      ae_all_iff.mpr fun j ↦ (h j).2] with x hre him
    ext ⟨j, k⟩
    apply Complex.ext
    · have := congrArg (fun z : Euclid3 ↦ z k) (hre j)
      simpa [complexGradOfW1p] using this.symm
    · have := congrArg (fun z : Euclid3 ↦ z k) (him j)
      simpa [complexGradOfW1p] using this.symm

private lemma memLp_re_vec3C {μ : Measure Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 μ) (j : Fin 3) : MemLp (fun x ↦ (F x j).re) 2 μ :=
  hF.norm.mono'
    ((Complex.continuous_re.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j)).comp_aestronglyMeasurable
      hF.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm (F x j)).trans (PiLp.norm_apply_le _ j))

private lemma memLp_im_vec3C {μ : Measure Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 μ) (j : Fin 3) : MemLp (fun x ↦ (F x j).im) 2 μ :=
  hF.norm.mono'
    ((Complex.continuous_im.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j)).comp_aestronglyMeasurable
      hF.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm (F x j)).trans (PiLp.norm_apply_le _ j))

private lemma memLp_re_euclid3_vec3C {μ : Measure Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 μ) : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (F x k).re) 2 μ := by
  have hc : Continuous (fun w : Vec3C ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (w k).re) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦ Complex.continuous_re.comp (PiLp.continuous_apply 2 _ k))
  refine hF.norm.mono' (hc.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)

private lemma memLp_im_euclid3_vec3C {μ : Measure Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 μ) : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (F x k).im) 2 μ := by
  have hc : Continuous (fun w : Vec3C ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (w k).im) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦ Complex.continuous_im.comp (PiLp.continuous_apply 2 _ k))
  refine hF.norm.mono' (hc.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_im_le_norm _)

/-- Splits an $L^2(S; \mathbb{C}^3)$ vector field into real and imaginary `Lp` components. -/
public theorem exists_lp_re_im_of_memLp_vec3C {S : Set Euclid3} {F : Euclid3 → Vec3C}
    (hF : MemLp F 2 (volume.restrict S)) :
    ∃ fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict S),
      F =ᵐ[volume.restrict S] complexVecOfLp fRe fIm :=
  ⟨fun j ↦ (memLp_re_vec3C hF j).toLp _, fun j ↦ (memLp_im_vec3C hF j).toLp _,
    ae_eq_complexVecOfLp_iff.mpr fun j ↦
      ⟨(memLp_re_vec3C hF j).coeFn_toLp, (memLp_im_vec3C hF j).coeFn_toLp⟩⟩

/-- Splits a complex vector field $(v, Dv) \in H^1(D; \mathbb{C}^3)$ with `HasWeakSpatialGradVec`
into real and imaginary `W1p volume D 2` component vectors. -/
public theorem exists_w1p_re_im_of_hasWeakSpatialGradVec {D : Opens Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hgrad : HasWeakSpatialGradVec (D : Set Euclid3) v Dv)
    (hv : MemLp v 2 (volume.restrict (D : Set Euclid3)))
    (hDv : MemLp Dv 2 (volume.restrict (D : Set Euclid3))) :
    ∃ uRe uIm : Fin 3 → W1p volume D 2,
      v =ᵐ[volume.restrict (D : Set Euclid3)] complexVecOfW1p uRe uIm ∧
      Dv =ᵐ[volume.restrict (D : Set Euclid3)] complexGradOfW1p uRe uIm := by
  let μD := volume.restrict (D : Set Euclid3)
  have hre_cont : ∀ j : Fin 3,
      Continuous (fun A : Mat3C ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (A (j, k)).re) := fun j ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦
        Complex.continuous_re.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) (j, k)))
  have him_cont : ∀ j : Fin 3,
      Continuous (fun A : Mat3C ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (A (j, k)).im) := fun j ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦
        Complex.continuous_im.comp (PiLp.continuous_apply 2 (fun _ ↦ ℂ) (j, k)))
  have hrow : ∀ (j : Fin 3) (A : Mat3C) (g : Fin 3 → ℝ),
      (∀ k, |g k| ≤ ‖A (j, k)‖) → ‖WithLp.toLp 2 g‖ ≤ ‖A‖ := fun j A g hg ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
      (Finset.single_le_sum (f := fun i : Fin 3 ↦ ∑ k : Fin 3, ‖A (i, k)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [Real.norm_eq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hg k)
  have hDv_re : ∀ j : Fin 3,
      MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).re) 2 μD := fun j ↦
    hDv.norm.mono' ((hre_cont j).comp_aestronglyMeasurable hDv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ hrow j (Dv x) _ fun k ↦ Complex.abs_re_le_norm _)
  have hDv_im : ∀ j : Fin 3,
      MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dv x (j, k)).im) 2 μD := fun j ↦
    hDv.norm.mono' ((him_cont j).comp_aestronglyMeasurable hDv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ hrow j (Dv x) _ fun k ↦ Complex.abs_im_le_norm _)
  choose uRe huRe_v huRe_g using fun j : Fin 3 ↦
    exists_w1p_of_hasMultiIndexWeakDeriv (memLp_re_vec3C hv j) (hDv_re j) fun k ↦
      ((hgrad j k).1).congr_ae (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun x ↦ by simp)
  choose uIm huIm_v huIm_g using fun j : Fin 3 ↦
    exists_w1p_of_hasMultiIndexWeakDeriv (memLp_im_vec3C hv j) (hDv_im j) fun k ↦
      ((hgrad j k).2).congr_ae (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun x ↦ by simp)
  refine ⟨uRe, uIm, ?_, ?_⟩
  · exact ae_eq_complexVecOfW1p_iff.mpr fun j ↦ ⟨huRe_v j, huIm_v j⟩
  · exact ae_eq_complexGradOfW1p_iff.mpr fun j ↦ ⟨huRe_g j, huIm_g j⟩

/-- Shifting a complex scalar field by a constant preserves `HasWeakGradScalarOn` with the same
weak gradient. -/
public theorem hasWeakGradScalarOn_sub_const {D : Set Euclid3} {pi : Euclid3 → ℂ}
    {Dpi : Euclid3 → Vec3C} (hgrad : HasWeakGradScalarOn D pi Dpi) (c : ℂ) :
    HasWeakGradScalarOn D (fun x ↦ pi x - c) Dpi := fun k ↦ by
  have hconst : ∀ (a : ℝ),
      HasMultiIndexWeakDeriv D (unitMultiIndex k) (fun _ ↦ a) (fun _ ↦ 0) := fun a ↦ by
    have h0 := hasMultiIndexWeakDeriv_of_contDiff
      (Ω := D) (unitMultiIndex k) (contDiff_const (c := a))
    rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const] at h0
    exact h0
  refine ⟨?_, ?_⟩
  · exact ((hgrad k).1.sub (hconst c.re)).congr_ae
      (Eventually.of_forall fun x ↦ by simp) (Eventually.of_forall fun x ↦ by simp)
  · exact ((hgrad k).2.sub (hconst c.im)).congr_ae
      (Eventually.of_forall fun x ↦ by simp) (Eventually.of_forall fun x ↦ by simp)

/-- Lifts a real `L²(D)` function agreeing almost everywhere with `u - c` into `W^{1,2}(D)`
whenever `u` admits an `L²(D)` weak gradient `g`. -/
public theorem exists_w1p_of_hasMultiIndexWeakDeriv_sub_const {D : Opens Euclid3}
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hg : MemLp g 2 (volume.restrict (D : Set Euclid3)))
    (hwd : ∀ k : Fin 3, HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k)
      u (fun x ↦ g x k))
    {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))} (c : ℝ)
    (hp : (p : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ u x - c)) :
    ∃ q : W1p volume D 2,
      W1p.value q = p ∧
      (W1p.gradient q : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)] g := by
  have hconst_wd : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k) (fun _ ↦ c) (fun _ ↦ 0) :=
    fun k ↦ by
      have h0 := hasMultiIndexWeakDeriv_of_contDiff (Ω := (D : Set Euclid3)) (unitMultiIndex k)
        (contDiff_const (c := c))
      rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_const] at h0
      exact h0
  have hwd_sub : ∀ k : Fin 3, HasMultiIndexWeakDeriv (D : Set Euclid3) (unitMultiIndex k)
      (fun x ↦ u x - c) (fun x ↦ g x k) := fun k ↦
    ((hwd k).sub (hconst_wd k)).congr_ae (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun x ↦ by simp)
  obtain ⟨q, hqv, hqg⟩ := exists_w1p_of_hasMultiIndexWeakDeriv ((Lp.memLp p).ae_eq hp) hg hwd_sub
  exact ⟨q, Lp.ext (hqv.trans hp.symm), hqg⟩

/-- Splits a complex scalar field $\pi \in H^1(D; \mathbb{C})$ with `HasWeakGradScalarOn` into
real and imaginary `W1p volume D 2` elements. -/
public theorem exists_w1p_re_im_of_hasWeakGradScalarOn {D : Opens Euclid3} {pi : Euclid3 → ℂ}
    {Dpi : Euclid3 → Vec3C} (hgrad : HasWeakGradScalarOn (D : Set Euclid3) pi Dpi)
    (hpi : MemLp pi 2 (volume.restrict (D : Set Euclid3)))
    (hDpi : MemLp Dpi 2 (volume.restrict (D : Set Euclid3))) :
    ∃ qRe qIm : W1p volume D 2,
      (W1p.value qRe : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (pi x).re) ∧
      (W1p.value qIm : Euclid3 → ℝ) =ᵐ[volume.restrict (D : Set Euclid3)] (fun x ↦ (pi x).im) ∧
      (W1p.gradient qRe : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dpi x k).re) ∧
      (W1p.gradient qIm : Euclid3 → Euclid3) =ᵐ[volume.restrict (D : Set Euclid3)]
        (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (Dpi x k).im) := by
  let μD := volume.restrict (D : Set Euclid3)
  have hpi_re : MemLp (fun x ↦ (pi x).re) 2 μD :=
    hpi.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable hpi.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _)
  have hpi_im : MemLp (fun x ↦ (pi x).im) 2 μD :=
    hpi.norm.mono' (Complex.continuous_im.comp_aestronglyMeasurable hpi.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm _)
  obtain ⟨qRe, hqRe_v, hqRe_g⟩ := exists_w1p_of_hasMultiIndexWeakDeriv
    hpi_re (memLp_re_euclid3_vec3C hDpi) fun k ↦
      (hgrad k).1.congr_ae (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp)
  obtain ⟨qIm, hqIm_v, hqIm_g⟩ := exists_w1p_of_hasMultiIndexWeakDeriv
    hpi_im (memLp_im_euclid3_vec3C hDpi) fun k ↦
      (hgrad k).2.congr_ae (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp)
  exact ⟨qRe, qIm, hqRe_v, hqIm_v, hqRe_g, hqIm_g⟩

/-- Splits `rotationalDriftVal x (v x) (Dv x)` into real and imaginary `realRotDriftFn`
components whenever `(v, Dv)` is represented almost everywhere by `(uRe, uIm)`. -/
public theorem rotationalDriftVal_re_im_ae_eq {D : Opens Euclid3}
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {uRe uIm : Fin 3 → W1p volume D 2}
    (hv : v =ᵐ[volume.restrict (D : Set Euclid3)] complexVecOfW1p uRe uIm)
    (hDv : Dv =ᵐ[volume.restrict (D : Set Euclid3)] complexGradOfW1p uRe uIm) (j : Fin 3) :
    ∀ᵐ x ∂volume.restrict (D : Set Euclid3),
      (rotationalDriftVal x (v x) (Dv x) j).re = realRotDriftFn uRe j x ∧
      (rotationalDriftVal x (v x) (Dv x) j).im = realRotDriftFn uIm j x := by
  have hv_ae := ae_eq_complexVecOfW1p_iff.mp hv
  have hDv_ae := ae_eq_complexGradOfW1p_iff.mp hDv
  filter_upwards [ae_all_iff.mpr fun l : Fin 3 ↦ (hv_ae l).1,
    ae_all_iff.mpr fun l : Fin 3 ↦ (hv_ae l).2,
    ae_all_iff.mpr fun l : Fin 3 ↦ (hDv_ae l).1,
    ae_all_iff.mpr fun l : Fin 3 ↦ (hDv_ae l).2] with x hvr hvi hgr hgi
  have hconv_re : ∀ l : Fin 3, (directionalConvect (crossE1Euclid3 x) (Dv x) l).re =
      ⟪crossE1Euclid3 x, W1p.gradient (uRe l) x⟫_ℝ := fun l ↦ by
    rw [directionalConvect_apply, Complex.re_sum, hgr l, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hconv_im : ∀ l : Fin 3, (directionalConvect (crossE1Euclid3 x) (Dv x) l).im =
      ⟪crossE1Euclid3 x, W1p.gradient (uIm l) x⟫_ℝ := fun l ↦ by
    rw [directionalConvect_apply, Complex.im_sum, hgi l, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  fin_cases j
  · change (rotationalDriftVal x (v x) (Dv x) 0).re = realRotDriftFn uRe 0 x ∧
      (rotationalDriftVal x (v x) (Dv x) 0).im = realRotDriftFn uIm 0 x
    rw [realRotDriftFn_eq_match, realRotDriftFn_eq_match]
    simp only [rotationalDriftVal_apply, crossE1Vec3C_zero, zero_sub, Complex.neg_re,
      Complex.neg_im, hconv_re 0, hconv_im 0, and_self]
  · change (rotationalDriftVal x (v x) (Dv x) 1).re = realRotDriftFn uRe 1 x ∧
      (rotationalDriftVal x (v x) (Dv x) 1).im = realRotDriftFn uIm 1 x
    rw [realRotDriftFn_eq_match, realRotDriftFn_eq_match]
    simp only [rotationalDriftVal_apply, Complex.sub_re, Complex.sub_im, crossE1Vec3C_one,
      Complex.neg_re, Complex.neg_im, hvr 2, hvi 2, hconv_re 1, hconv_im 1, and_self]
  · change (rotationalDriftVal x (v x) (Dv x) 2).re = realRotDriftFn uRe 2 x ∧
      (rotationalDriftVal x (v x) (Dv x) 2).im = realRotDriftFn uIm 2 x
    rw [realRotDriftFn_eq_match, realRotDriftFn_eq_match]
    simp only [rotationalDriftVal_apply, Complex.sub_re, Complex.sub_im, crossE1Vec3C_two,
      hvr 1, hvi 1, hconv_re 2, hconv_im 2, and_self]

/-- Reduces the complex rotational drift pairing $\mathrm{Re}\int_D T^{\mathrm{rot}}(v, Dv) \cdot
\overline{F}$ to the sum of its real and imaginary $L^2(D)$ pairings against `realRotDriftFn`. -/
public theorem integral_rotationalDrift_re_eq_real_sum {D : Opens Euclid3} {R : ℝ}
    (hR : 0 ≤ R) (hDB : (D : Set Euclid3) ⊆ closedBall (0 : Euclid3) R)
    {v F : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    {fRe fIm : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    {uRe uIm : Fin 3 → W1p volume D 2}
    (hF : F =ᵐ[volume.restrict (D : Set Euclid3)] complexVecOfLp fRe fIm)
    (hv : v =ᵐ[volume.restrict (D : Set Euclid3)] complexVecOfW1p uRe uIm)
    (hDv : Dv =ᵐ[volume.restrict (D : Set Euclid3)] complexGradOfW1p uRe uIm) :
    ∫ x in (D : Set Euclid3), (∑ j : Fin 3,
        rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (F x j)).re =
      (∑ j : Fin 3, ∫ x in (D : Set Euclid3), (fRe j : Euclid3 → ℝ) x * realRotDriftFn uRe j x) +
      (∑ j : Fin 3, ∫ x in (D : Set Euclid3),
        (fIm j : Euclid3 → ℝ) x * realRotDriftFn uIm j x) := by
  let μD := volume.restrict (D : Set Euclid3)
  have hf_ae := ae_eq_complexVecOfLp_iff.mp hF
  have hint_re : ∀ j : Fin 3,
      Integrable (fun x ↦ (fRe j : Euclid3 → ℝ) x * realRotDriftFn uRe j x) μD := fun j ↦
    (Lp.memLp (fRe j)).integrable_mul
      (memLp_and_lpNorm_realRotDriftFn_on_subset uRe j subset_rfl D.isOpen.measurableSet hR hDB).1
  have hint_im : ∀ j : Fin 3,
      Integrable (fun x ↦ (fIm j : Euclid3 → ℝ) x * realRotDriftFn uIm j x) μD := fun j ↦
    (Lp.memLp (fIm j)).integrable_mul
      (memLp_and_lpNorm_realRotDriftFn_on_subset uIm j subset_rfl D.isOpen.measurableSet hR hDB).1
  have hint_sum : ∀ (g : Fin 3 → Euclid3 → ℝ), (∀ j, Integrable (g j) μD) →
      ∫ x, (∑ j : Fin 3, g j x) ∂μD = ∑ j : Fin 3, ∫ x, g j x ∂μD := fun g hg ↦ by
    have h01 : Integrable (fun x ↦ g 0 x + g 1 x) μD := (hg 0).add (hg 1)
    simp_rw [Fin.sum_univ_three]
    rw [integral_add h01 (hg 2), integral_add (hg 0) (hg 1)]
  have hsum_re : Integrable
      (fun x ↦ ∑ j : Fin 3, (fRe j : Euclid3 → ℝ) x * realRotDriftFn uRe j x) μD := by
    have h012 := ((hint_re 0).add (hint_re 1)).add (hint_re 2)
    refine h012.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Fin.sum_univ_three]
  have hsum_im : Integrable
      (fun x ↦ ∑ j : Fin 3, (fIm j : Euclid3 → ℝ) x * realRotDriftFn uIm j x) μD := by
    have h012 := ((hint_im 0).add (hint_im 1)).add (hint_im 2)
    refine h012.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Fin.sum_univ_three]
  have hae : (fun x ↦ (∑ j : Fin 3,
        rotationalDriftVal x (v x) (Dv x) j * starRingEnd ℂ (F x j)).re) =ᵐ[μD]
      fun x ↦ (∑ j : Fin 3, (fRe j : Euclid3 → ℝ) x * realRotDriftFn uRe j x) +
        (∑ j : Fin 3, (fIm j : Euclid3 → ℝ) x * realRotDriftFn uIm j x) := by
    filter_upwards [ae_all_iff.mpr fun j : Fin 3 ↦
        rotationalDriftVal_re_im_ae_eq hv hDv j,
      ae_all_iff.mpr fun j : Fin 3 ↦ (hf_ae j).1,
      ae_all_iff.mpr fun j : Fin 3 ↦ (hf_ae j).2] with x hrot hfr hfi
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfr' : (fRe j : Euclid3 → ℝ) x = (F x j).re := hfr j
    have hfi' : (fIm j : Euclid3 → ℝ) x = (F x j).im := hfi j
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, (hrot j).1, (hrot j).2, hfr', hfi']
    ring
  rw [integral_congr_ae hae, integral_add hsum_re hsum_im, hint_sum _ hint_re, hint_sum _ hint_im]

/-! ### Section 3: Cutoff Identification, Outer Agreement, and Stokes-Rotation Identity -/

private lemma transfer_uV_eq_localizeL {A ΩR B : Opens Euclid3} (hAΩ : A ≤ ΩR) (hΩB : ΩR ≤ B)
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {N₀ : ℝ} (hN₀ : 0 ≤ N₀)
    (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hψN : ∀ x, |ψ x| ≤ N₀) (hgψN : ∀ x, ‖∇ ψ x‖ ≤ N₀)
    (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3)) (hBψ : (B : Set Euclid3) ∩ tsupport ψ ⊆ ΩR)
    {u : W1p volume ΩR 2} {uV : W1p volume B 2}
    (huV : (W1p.value uV : Euclid3 → ℝ) =ᵐ[volume.restrict (B : Set Euclid3)]
      ((ΩR ⊓ B : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ ψ x * (W1p.value u : Euclid3 → ℝ) x)) :
    uV = W1p.localizeL hΩB ψ hψ hN₀ (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ u ∧
    ‖W1p.gradient uV‖ ≤ ‖W1p.gradient u‖ + N₀ * ‖W1p.value (W1p.restrictL hAΩ u)‖ := by
  let uLoc : W1p volume B 2 :=
    W1p.localizeL hΩB ψ hψ hN₀ (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ u
  have hinf : ((ΩR ⊓ B : Opens Euclid3) : Set Euclid3) = (ΩR : Set Euclid3) :=
    inter_eq_left.mpr hΩB
  have heq : uV = uLoc := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [huV, W1p.value_localizeL_ae hΩB hψ hN₀
      (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ u] with x h1 h2
    rw [hinf] at h1
    simpa only [smul_eq_mul] using h1.trans h2.symm
  refine ⟨heq, ?_⟩
  rw [heq]
  let μB := volume.restrict (B : Set Euclid3)
  let g1 : Euclid3 → ℝ := (ΩR : Set Euclid3).indicator (fun x ↦ ‖W1p.gradient u x‖)
  let g2 : Euclid3 → ℝ :=
    (A : Set Euclid3).indicator (fun x ↦ N₀ * |(W1p.value (W1p.restrictL hAΩ u) : Euclid3 → ℝ) x|)
  have hAB : A ≤ B := hAΩ.trans hΩB
  have hrestA : ∀ᵐ x ∂μB, x ∈ (A : Set Euclid3) →
      (W1p.value (W1p.restrictL hAΩ u) : Euclid3 → ℝ) x = (W1p.value u : Euclid3 → ℝ) x := by
    have h0 := (ae_restrict_iff' A.isOpen.measurableSet).mp (W1p.value_restrictL_ae hAΩ u)
    exact ae_restrict_of_ae h0
  have hpt : ∀ᵐ x ∂μB, ‖W1p.gradient uLoc x‖ ≤ ‖g1 x + g2 x‖ := by
    filter_upwards [W1p.gradient_localizeL_ae hΩB hψ hN₀
      (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ u, hrestA] with x hgl hAeq
    rw [hgl, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
      (indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
      (indicator_nonneg (fun _ _ ↦ mul_nonneg hN₀ (abs_nonneg _)) x))]
    by_cases hxΩ : x ∈ (ΩR : Set Euclid3)
    · rw [indicator_of_mem hxΩ]
      have h1 : ‖ψ x • W1p.gradient u x‖ ≤ ‖W1p.gradient u x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ01 x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ01 x).2
      have h2 : ‖(W1p.value u : Euclid3 → ℝ) x • ∇ ψ x‖ ≤ g2 x := by
        by_cases hxA : x ∈ (A : Set Euclid3)
        · dsimp only [g2]
          rw [indicator_of_mem hxA, norm_smul, Real.norm_eq_abs, hAeq hxA, mul_comm]
          exact mul_le_mul_of_nonneg_right (hgψN x) (abs_nonneg _)
        · have hnx : x ∉ tsupport (∇ ψ) := fun h ↦ hxA (hgs h)
          rw [image_eq_zero_of_notMem_tsupport hnx, smul_zero, norm_zero]
          exact indicator_nonneg (fun _ _ ↦ mul_nonneg hN₀ (abs_nonneg _)) x
      calc ‖ψ x • W1p.gradient u x + (W1p.value u : Euclid3 → ℝ) x • ∇ ψ x‖
          ≤ ‖ψ x • W1p.gradient u x‖ + ‖(W1p.value u : Euclid3 → ℝ) x • ∇ ψ x‖ :=
            norm_add_le _ _
        _ ≤ g1 x + g2 x := by
            dsimp only [g1]; rw [indicator_of_mem hxΩ]; exact add_le_add h1 h2
    · rw [indicator_of_notMem hxΩ, norm_zero]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) x)
        (indicator_nonneg (fun _ _ ↦ mul_nonneg hN₀ (abs_nonneg _)) x)
  have hg1_e : eLpNorm g1 2 μB =
      eLpNorm (W1p.gradient u) 2 (volume.restrict (ΩR : Set Euclid3)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict ΩR.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict ΩR.isOpen.measurableSet, inter_eq_left.mpr hΩB, eLpNorm_norm]
    exact Lp.aestronglyMeasurable _
  have hg2_e : eLpNorm g2 2 μB =
      ENNReal.ofReal N₀ * eLpNorm (W1p.value (W1p.restrictL hAΩ u)) 2
        (volume.restrict (A : Set Euclid3)) := by
    let vA : Lp ℝ 2 (volume.restrict (A : Set Euclid3)) := W1p.value (W1p.restrictL hAΩ u)
    have hvA_m : AEStronglyMeasurable (vA : Euclid3 → ℝ) (volume.restrict (A : Set Euclid3)) :=
      Lp.aestronglyMeasurable vA
    rw [eLpNorm_indicator_eq_eLpNorm_restrict A.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict A.isOpen.measurableSet, inter_eq_left.mpr hAB]
    have hsm : eLpNorm (fun x ↦ N₀ * |(vA : Euclid3 → ℝ) x|) 2 (volume.restrict (A : Set Euclid3)) =
        eLpNorm (N₀ • (vA : Euclid3 → ℝ)) 2 (volume.restrict (A : Set Euclid3)) :=
      eLpNorm_congr_norm_ae (hvA_m.norm.const_mul N₀) (hvA_m.const_smul N₀)
        (Eventually.of_forall fun x ↦ by
          simp [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hN₀])
    change eLpNorm (fun x ↦ N₀ * |(vA : Euclid3 → ℝ) x|) 2 (volume.restrict (A : Set Euclid3)) =
      ENNReal.ofReal N₀ * eLpNorm (vA : Euclid3 → ℝ) 2 (volume.restrict (A : Set Euclid3))
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal hN₀]
  have hle_e : eLpNorm (W1p.gradient uLoc) 2 μB ≤
      eLpNorm (W1p.gradient u) 2 (volume.restrict (ΩR : Set Euclid3)) +
        ENNReal.ofReal N₀ * eLpNorm (W1p.value (W1p.restrictL hAΩ u)) 2
          (volume.restrict (A : Set Euclid3)) :=
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt).trans
      ((eLpNorm_add_le one_le_two).trans (by rw [hg1_e, hg2_e]))
  have hne : eLpNorm (W1p.gradient u) 2 (volume.restrict (ΩR : Set Euclid3)) +
      ENNReal.ofReal N₀ * eLpNorm (W1p.value (W1p.restrictL hAΩ u)) 2
        (volume.restrict (A : Set Euclid3)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨(Lp.memLp _).eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top⟩
  have hreal := ENNReal.toReal_mono hne hle_e
  rw [ENNReal.toReal_add (Lp.memLp _).eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp _).eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hN₀] at hreal
  simpa only [Lp.norm_def] using hreal

private lemma transfer_hV_props {A ΩR B : Opens Euclid3} (hAΩ : A ≤ ΩR) (hΩB : ΩR ≤ B)
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {N₀ M_h : ℝ} (hN₀ : 0 ≤ N₀) (hM_h : 0 ≤ M_h)
    (hψN : ∀ x, |ψ x| ≤ N₀) (hgψN : ∀ x, ‖∇ ψ x‖ ≤ N₀)
    (hgc : HasCompactSupport (∇ ψ)) (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3))
    (hBψ : (B : Set Euclid3) ∩ tsupport ψ ⊆ ΩR)
    (hMh_val : ∀ (j : Fin 3) (x : Euclid3),
      |⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ M_h)
    (hMh_grad : ∀ (j : Fin 3) (x : Euclid3),
      ‖∇ (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) x‖ ≤ M_h)
    {u : Fin 3 → W1p volume ΩR 2} {uV : Fin 3 → W1p volume B 2} {hV : W1p volume B 2}
    (hdiv_u : ∑ j : Fin 3, w1pPartialDerivL (Ω := ΩR) j (u j) = 0)
    (hdiv_uV : ∑ j : Fin 3, w1pPartialDerivL (Ω := B) j (uV j) = W1p.value hV)
    (huV_eq : ∀ j : Fin 3,
      uV j = W1p.localizeL hΩB ψ hψ hN₀ (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ (u j)) :
    hV ∈ w1p0Submodule volume B 2 ∧
    (∀ᵐ x ∂volume.restrict (B : Set Euclid3), x ∉ tsupport (∇ ψ) → W1p.gradient hV x = 0) ∧
    ‖W1p.gradient hV‖ ≤ 2 * M_h * ∑ j : Fin 3,
      (‖W1p.value (W1p.restrictL hAΩ (u j))‖ + ‖W1p.gradient (u j)‖) := by
  let μB := volume.restrict (B : Set Euclid3)
  let e : Fin 3 → Euclid3 := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hAB : A ≤ B := hAΩ.trans hΩB
  have hgradψ : ContDiff ℝ ∞ (∇ ψ) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))
  have hφ_cd : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) := fun j ↦
    ContDiff.inner ℝ hgradψ contDiff_const
  have hφ_ts : ∀ j : Fin 3, tsupport (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) ⊆ tsupport (∇ ψ) := fun j ↦
    closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport _)
  have hBφ : ∀ j : Fin 3, (B : Set Euclid3) ∩ tsupport (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) ⊆ A :=
    fun j _ hx ↦ hgs (hφ_ts j hx.2)
  let hPart : Fin 3 → W1p volume B 2 := fun j ↦
    W1p.localizeL hAB (fun x ↦ ⟪∇ ψ x, e j⟫_ℝ) (hφ_cd j) hM_h
      (fun x _ ↦ hMh_val j x) (fun x _ ↦ hMh_grad j x) (hBφ j) (W1p.restrictL hAΩ (u j))
  let hLoc : W1p volume B 2 := ∑ j : Fin 3, hPart j
  have hdiv_u_ae : ∀ᵐ x ∂μB, x ∈ (ΩR : Set Euclid3) →
      ∑ j : Fin 3, ⟪W1p.gradient (u j) x, e j⟫_ℝ = 0 := by
    have h0 : ((∑ j : Fin 3, w1pPartialDerivL (Ω := ΩR) j (u j) :
        Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))) : Euclid3 → ℝ) =ᵐ[
          volume.restrict (ΩR : Set Euclid3)] 0 := by rw [hdiv_u]; exact Lp.coeFn_zero _ _ _
    have h1 : ∀ᵐ x ∂volume.restrict (ΩR : Set Euclid3),
        ∑ j : Fin 3, ⟪W1p.gradient (u j) x, e j⟫_ℝ = 0 := by
      filter_upwards [h0,
        Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := ΩR) j (u j)),
        ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := ΩR) j (u j)]
        with x hx0 hsum hpd
      rw [Pi.zero_apply] at hx0
      rw [← hx0, hsum]
      exact (Finset.sum_congr rfl fun j _ ↦ hpd j).symm
    exact ae_restrict_of_ae ((ae_restrict_iff' ΩR.isOpen.measurableSet).mp h1)
  have hrestA : ∀ j : Fin 3, ∀ᵐ x ∂μB, x ∈ (A : Set Euclid3) →
      (W1p.value (W1p.restrictL hAΩ (u j)) : Euclid3 → ℝ) x = (W1p.value (u j) : Euclid3 → ℝ) x :=
    fun j ↦ ae_restrict_of_ae ((ae_restrict_iff' A.isOpen.measurableSet).mp
      (W1p.value_restrictL_ae hAΩ (u j)))
  have hval_hLoc : (W1p.value hLoc : Euclid3 → ℝ) =ᵐ[μB]
      fun x ↦ ∑ j : Fin 3, (A : Set Euclid3).indicator
        (fun y ↦ ⟪∇ ψ y, e j⟫_ℝ * (W1p.value (W1p.restrictL hAΩ (u j)) : Euclid3 → ℝ) y) x := by
    have hsum_v : W1p.value hLoc = ∑ j : Fin 3, W1p.value (hPart j) := by
      simp only [hLoc, ← W1p.valueL_apply, map_sum]
    rw [hsum_v]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ W1p.value (hPart j)),
      ae_all_iff.mpr fun j : Fin 3 ↦
        W1p.value_localizeL_ae hAB (hφ_cd j) hM_h
          (fun x _ ↦ hMh_val j x) (fun x _ ↦ hMh_grad j x) (hBφ j)
          (W1p.restrictL hAΩ (u j))] with x hsum hloc
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [smul_eq_mul] using hloc j
  have hgrad_uV_ae : ∀ j : Fin 3, (W1p.gradient (uV j) : Euclid3 → Euclid3) =ᵐ[μB]
      (ΩR : Set Euclid3).indicator
        (fun x ↦ ψ x • W1p.gradient (u j) x + (W1p.value (u j) : Euclid3 → ℝ) x • ∇ ψ x) :=
    fun j ↦ by
      rw [huV_eq j]
      exact W1p.gradient_localizeL_ae hΩB hψ hN₀ (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ (u j)
  have hhV_eq : hV = hLoc := by
    apply W1p.ext_value; apply Lp.ext
    rw [← hdiv_uV]
    filter_upwards [
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := B) j (uV j)),
      ae_all_iff.mpr fun j : Fin 3 ↦ w1pPartialDerivL_apply_ae (Ω := B) j (uV j),
      ae_all_iff.mpr hgrad_uV_ae, hdiv_u_ae, ae_all_iff.mpr hrestA, hval_hLoc]
      with x hsum hpd hgl hdiv0 hAeq hloc
    rw [hsum, hloc]
    by_cases hxΩ : x ∈ (ΩR : Set Euclid3)
    · have hL : ∑ j : Fin 3, (w1pPartialDerivL (Ω := B) j (uV j) : Euclid3 → ℝ) x =
          ψ x * (∑ j : Fin 3, ⟪W1p.gradient (u j) x, e j⟫_ℝ) +
            ∑ j : Fin 3, (W1p.value (u j) : Euclid3 → ℝ) x * ⟪∇ ψ x, e j⟫_ℝ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpd j, hgl j, indicator_of_mem hxΩ, inner_add_left, inner_smul_left, inner_smul_left,
          conj_trivial, conj_trivial]
      rw [hL, hdiv0 hxΩ, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hxA : x ∈ (A : Set Euclid3)
      · rw [indicator_of_mem hxA, hAeq j hxA, mul_comm]
      · have hnx : x ∉ tsupport (∇ ψ) := fun h ↦ hxA (hgs h)
        rw [indicator_of_notMem hxA, image_eq_zero_of_notMem_tsupport hnx, inner_zero_left,
          mul_zero]
    · have hxA : x ∉ (A : Set Euclid3) := fun h ↦ hxΩ (hAΩ h)
      have hL : ∑ j : Fin 3, (w1pPartialDerivL (Ω := B) j (uV j) : Euclid3 → ℝ) x = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hpd j, hgl j, indicator_of_notMem hxΩ, inner_zero_left]
      have hR : ∑ j : Fin 3, (A : Set Euclid3).indicator
          (fun y ↦ ⟪∇ ψ y, e j⟫_ℝ * (W1p.value (W1p.restrictL hAΩ (u j)) : Euclid3 → ℝ) y) x = 0 :=
        Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem hxA _
      rw [hL, hR]
  have hvan : ∀ᵐ x ∂μB, x ∉ tsupport (∇ ψ) → (W1p.value hV : Euclid3 → ℝ) x = 0 := by
    rw [hhV_eq]
    filter_upwards [hval_hLoc] with x hx hnx
    rw [hx]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hxA : x ∈ (A : Set Euclid3)
    · rw [indicator_of_mem hxA, image_eq_zero_of_notMem_tsupport hnx, inner_zero_left, zero_mul]
    · exact indicator_of_notMem hxA _
  have hhV0 : hV ∈ w1p0Submodule volume B 2 :=
    W1p.mem_w1p0Submodule_of_isCompact (by simp) hgc.isCompact (hgs.trans hAB) hvan
  have hhV_g0 : ∀ᵐ x ∂μB, x ∉ tsupport (∇ ψ) → W1p.gradient hV x = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed (isClosed_tsupport _) hvan
  have hgrad_bd : ‖W1p.gradient hV‖ ≤ 2 * M_h * ∑ j : Fin 3,
      (‖W1p.value (W1p.restrictL hAΩ (u j))‖ + ‖W1p.gradient (u j)‖) := by
    rw [hhV_eq]
    calc ‖W1p.gradient hLoc‖
        ≤ ‖hLoc‖ := W1p.norm_gradient_le hLoc
      _ ≤ ∑ j : Fin 3, ‖hPart j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, 2 * M_h * ‖W1p.restrictL hAΩ (u j)‖ :=
          Finset.sum_le_sum fun j _ ↦ W1p.norm_localizeL_le hAB (hφ_cd j) hM_h
            (fun x _ ↦ hMh_val j x) (fun x _ ↦ hMh_grad j x) (hBφ j) (W1p.restrictL hAΩ (u j))
      _ = 2 * M_h * ∑ j : Fin 3, ‖W1p.restrictL hAΩ (u j)‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * M_h * ∑ j : Fin 3,
            (‖W1p.value (W1p.restrictL hAΩ (u j))‖ + ‖W1p.gradient (u j)‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          exact (W1p.norm_le_norm_value_add_norm_gradient _).trans
            (add_le_add le_rfl (lp_norm_restrictL_grad_le hAΩ (u j)))
  exact ⟨hhV0, hhV_g0, hgrad_bd⟩

private lemma transfer_outer_agreement {W ΩR B : Opens Euclid3} (hWΩ : W ≤ ΩR) (hWB : W ≤ B)
    (hΩB : ΩR ≤ B) (hW_bdd : Bornology.IsBounded (W : Set Euclid3))
    {ψ : Euclid3 → ℝ} (hWψ : ∀ x ∈ (W : Set Euclid3), ψ x = 1)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {u : Fin 3 → W1p volume ΩR 2} {p : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {fV : Fin 3 → Lp ℝ 2 (volume.restrict (B : Set Euclid3))} {hV : W1p volume B 2}
    {uV : Fin 3 → W1p volume B 2} {pV : Lp ℝ 2 (volume.restrict (B : Set Euclid3))}
    (hs : IsWeakStokesOn ΩR f 0 u p) (hsV : IsWeakStokesOn B fV (W1p.value hV) uV pV)
    (huV : ∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (B : Set Euclid3)]
      ((ΩR ⊓ B : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ ψ x * (W1p.value (u j) : Euclid3 → ℝ) x))
    (hpV : (pV : Euclid3 → ℝ) =ᵐ[volume.restrict (B : Set Euclid3)]
      ((ΩR ⊓ B : Opens Euclid3) : Set Euclid3).indicator (fun x ↦ ψ x * (p : Euclid3 → ℝ) x)) :
    (∀ j : Fin 3, W1p.restrictL hWB (uV j) = W1p.restrictL hWΩ (u j)) ∧
    (∀ j : Fin 3,
      (fV j : Euclid3 → ℝ) =ᵐ[volume.restrict (W : Set Euclid3)] (f j : Euclid3 → ℝ)) := by
  let μW := volume.restrict (W : Set Euclid3)
  have hinf : ((ΩR ⊓ B : Opens Euclid3) : Set Euclid3) = (ΩR : Set Euclid3) :=
    inter_eq_left.mpr hΩB
  have hu_eq : ∀ j : Fin 3, W1p.restrictL hWB (uV j) = W1p.restrictL hWΩ (u j) := fun j ↦ by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [W1p.value_restrictL_ae hWB (uV j),
      ae_restrict_of_ae_restrict_of_subset hWB (huV j),
      W1p.value_restrictL_ae hWΩ (u j),
      ae_restrict_mem W.isOpen.measurableSet] with x h1 h2 h3 hxW
    rw [hinf, indicator_of_mem (hWΩ hxW), hWψ x hxW, one_mul] at h2
    rw [h1, h2, ← h3]
  have hp_eq : Wkp.restrictL hWB 0 pV = Wkp.restrictL hWΩ 0 p := by
    apply Lp.ext
    filter_upwards [Wkp.value_restrictL_ae hWB 0 pV,
      ae_restrict_of_ae_restrict_of_subset hWB hpV,
      Wkp.value_restrictL_ae hWΩ 0 p,
      ae_restrict_mem W.isOpen.measurableSet] with x h1 h2 h3 hxW
    rw [Wkp.value_zero, Wkp.value_zero] at h1 h3
    rw [hinf, indicator_of_mem (hWΩ hxW), hWψ x hxW, one_mul] at h2
    rw [h1, h2, ← h3]
  have hfin : IsFiniteMeasure μW :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hW_bdd.measure_lt_top⟩
  have hsW := isWeakStokesOn_iff.mp (hs.restrict hWΩ)
  have hsVW := isWeakStokesOn_iff.mp (hsV.restrict hWB)
  refine ⟨hu_eq, fun j ↦ ?_⟩
  let g1 : Lp ℝ 2 μW := Wkp.restrictL hWB 0 (fV j)
  let g2 : Lp ℝ 2 μW := Wkp.restrictL hWΩ 0 (f j)
  have hdiff_int : IntegrableOn (fun x ↦ (g1 : Euclid3 → ℝ) x - (g2 : Euclid3 → ℝ) x)
      (W : Set Euclid3) volume :=
    ((Lp.memLp g1).sub (Lp.memLp g2)).integrable one_le_two
  have hdiff_loc : LocallyIntegrableOn (fun x ↦ (g1 : Euclid3 → ℝ) x - (g2 : Euclid3 → ℝ) x)
      (W : Set Euclid3) volume := hdiff_int.locallyIntegrableOn
  have htest : ∀ φ : 𝓓(W, ℝ),
      ∫ x, (φ : Euclid3 → ℝ) x • ((g1 : Euclid3 → ℝ) x - (g2 : Euclid3 → ℝ) x) = 0 := fun φ ↦ by
    have h1 := hsVW.2 j φ
    have h2 := hsW.2 j φ
    rw [hu_eq j, hp_eq] at h1
    have hin : ⟪g1, W1p.value (W1p.ofTestFunctionₗ volume W 2 φ)⟫_ℝ =
        ⟪g2, W1p.value (W1p.ofTestFunctionₗ volume W 2 φ)⟫_ℝ := h1.symm.trans h2
    have hsub : ⟪g1 - g2, W1p.value (W1p.ofTestFunctionₗ volume W 2 φ)⟫_ℝ = 0 := by
      rw [inner_sub_left, hin, sub_self]
    rw [inner_lp_eq_setIntegral_real] at hsub
    rw [← TauCeti.setIntegral_smul_eq_integral_smul, ← hsub]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g1 g2,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := W) (p := 2) φ] with x hxsub hφ
    rw [hxsub, Pi.sub_apply, hφ, smul_eq_mul, mul_comm]
  have hzero := W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc
    fun g hg hgc hgs ↦ htest ⟨g, hg, hgc, hgs⟩
  have hgf : (g1 : Euclid3 → ℝ) =ᵐ[μW] (g2 : Euclid3 → ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' W.isOpen.measurableSet]
    filter_upwards [hzero] with x hx hxW
    exact sub_eq_zero.mp (hx hxW)
  filter_upwards [Wkp.value_restrictL_ae hWB 0 (fV j),
    Wkp.value_restrictL_ae hWΩ 0 (f j), hgf] with x h1 h2 h3
  rw [Wkp.value_zero, Wkp.value_zero] at h1 h2
  rw [← h1, h3, h2]

private lemma sum_inner_fV_rotVecDrift_eq_inner_div {R : ℝ} (hR : 0 < R)
    {fV : Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    {hV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    {uV : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    {pV : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    {qV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hsV : IsWeakStokesOn ⟨ball (0 : Euclid3) R, isOpen_ball⟩ fV (W1p.value hV) uV pV)
    (huV0 : ∀ j : Fin 3, uV j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (hhV0 : hV ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (hqV : W1p.value qV = pV) :
    ∑ j : Fin 3, ⟪fV j, rotVecDriftL uV j⟫_ℝ = ⟪rotScalarDerivL hV, pV⟫_ℝ := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  have hsV' := isWeakStokesOn_iff.mp hsV
  have hlap : ∀ (j : Fin 3) (φ : 𝓓(B, ℝ)),
      ⟪W1p.gradient (uV j), W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ)⟫_ℝ =
      -⟪w1pPartialDerivL (Ω := B) j qV - fV j,
        W1p.value (W1p.ofTestFunctionₗ volume B 2 φ)⟫_ℝ := fun j φ ↦ by
    have h1 := hsV'.2 j φ
    have hibp := inner_value_w1pPartialDerivL_eq_neg (D := B) j
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ) qV
    rw [hqV, real_inner_comm (w1pPartialDerivL (Ω := B) j qV) (W1p.value _),
      real_inner_comm pV (w1pPartialDerivL (Ω := B) j _)] at hibp
    rw [inner_sub_left, hibp]
    linarith
  have horth := sum_inner_weakLaplacian_rotVecDrift_eq_zero hR huV0 hlap
  have hcomm := sum_inner_rotVecDrift_grad_eq_inner_div hR huV0 hhV0 hsV'.1 qV
  have hsplit : ∑ j : Fin 3, ⟪w1pPartialDerivL (Ω := B) j qV - fV j, rotVecDriftL uV j⟫_ℝ =
      (∑ j : Fin 3, ⟪rotVecDriftL uV j, w1pPartialDerivL (Ω := B) j qV⟫_ℝ) -
        ∑ j : Fin 3, ⟪fV j, rotVecDriftL uV j⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sub_left, real_inner_comm (w1pPartialDerivL (Ω := B) j qV)]
  rw [hsplit, hcomm, hqV] at horth
  linarith

/-! ### Section 4: Three-Term Localized Rotational Commutator Estimate -/

private lemma abs_inner_rotScalarDerivL_pV_le {A ΩR : Opens Euclid3} {R r_A : ℝ}
    (hAΩ : A ≤ ΩR) (hΩB : ΩR ≤ ⟨ball (0 : Euclid3) R, isOpen_ball⟩) (hr_A : 0 ≤ r_A)
    (hAr : (A : Set Euclid3) ⊆ closedBall (0 : Euclid3) r_A)
    {ψ : Euclid3 → ℝ} (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3))
    {p : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {hV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    {pV : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    (hhV_g0 : ∀ᵐ x ∂volume.restrict (ball (0 : Euclid3) R),
      x ∉ tsupport (∇ ψ) → W1p.gradient hV x = 0)
    (hpV : (pV : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ ψ x * (p : Euclid3 → ℝ) x)) :
    |⟪rotScalarDerivL hV, pV⟫_ℝ| ≤ r_A * ‖W1p.gradient hV‖ * ‖Wkp.restrictL hAΩ 0 p‖ := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let μB := volume.restrict (ball (0 : Euclid3) R)
  let μA := volume.restrict (A : Set Euclid3)
  have hAB : A ≤ B := hAΩ.trans hΩB
  have hinf : ((ΩR ⊓ B : Opens Euclid3) : Set Euclid3) = (ΩR : Set Euclid3) := inter_eq_left.mpr hΩB
  have hvan : ∀ᵐ x ∂μB, x ∉ (A : Set Euclid3) → (rotScalarDerivL hV : Euclid3 → ℝ) x = 0 := by
    filter_upwards [rotScalarDerivL_apply_ae hV, hhV_g0] with x hx hg hxA
    rw [hx, hg (fun h ↦ hxA (hgs h)), inner_zero_right]
  have hind_eq : ∫ x in ball (0 : Euclid3) R, (rotScalarDerivL hV : Euclid3 → ℝ) x *
      (pV : Euclid3 → ℝ) x =
      ∫ x in (A : Set Euclid3), (rotScalarDerivL hV : Euclid3 → ℝ) x * (pV : Euclid3 → ℝ) x := by
    have hae : (fun x ↦ (rotScalarDerivL hV : Euclid3 → ℝ) x * (pV : Euclid3 → ℝ) x) =ᵐ[μB]
        (A : Set Euclid3).indicator
          (fun x ↦ (rotScalarDerivL hV : Euclid3 → ℝ) x * (pV : Euclid3 → ℝ) x) := by
      filter_upwards [hvan] with x hx
      by_cases hxA : x ∈ (A : Set Euclid3)
      · rw [indicator_of_mem hxA]
      · rw [indicator_of_notMem hxA, hx hxA, zero_mul]
    rw [integral_congr_ae hae, integral_indicator A.isOpen.measurableSet,
      Measure.restrict_restrict A.isOpen.measurableSet,
      inter_eq_left.mpr (show (A : Set Euclid3) ⊆ ball (0 : Euclid3) R from hAB)]
  rw [inner_lp_eq_setIntegral_real, hind_eq]
  have hrot_mem : MemLp (rotScalarDerivL hV : Euclid3 → ℝ) 2 μA :=
    (Lp.memLp (rotScalarDerivL hV)).mono_measure (Measure.restrict_mono hAB le_rfl)
  have hpV_mem : MemLp (pV : Euclid3 → ℝ) 2 μA :=
    (Lp.memLp pV).mono_measure (Measure.restrict_mono hAB le_rfl)
  have hrot_le : lpNorm (rotScalarDerivL hV : Euclid3 → ℝ) 2 μA ≤ r_A * ‖W1p.gradient hV‖ := by
    have hpt : ∀ᵐ x ∂μA, ‖(rotScalarDerivL hV : Euclid3 → ℝ) x‖ ≤ ‖r_A * ‖W1p.gradient hV x‖‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hAB (rotScalarDerivL_apply_ae hV),
        ae_restrict_mem A.isOpen.measurableSet] with x hx hxA
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr_A (norm_nonneg _))]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_crossE1Euclid3_le x).trans (mem_closedBall_zero_iff.mp (hAr hxA))) (norm_nonneg _))
    have hle_e : eLpNorm (rotScalarDerivL hV : Euclid3 → ℝ) 2 μA ≤
        ENNReal.ofReal r_A * eLpNorm (W1p.gradient hV) 2 μB := by
      refine (eLpNorm_mono_ae hrot_mem.aestronglyMeasurable hpt).trans ?_
      have hsm : (fun x ↦ r_A * ‖W1p.gradient hV x‖) = r_A • fun x ↦ ‖W1p.gradient hV x‖ := rfl
      rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal hr_A, eLpNorm_norm]
      · exact mul_le_mul_of_nonneg_left
          (eLpNorm_mono_measure _ (Measure.restrict_mono hAB le_rfl)) bot_le
      · exact (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hAB le_rfl)
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (W1p.gradient hV)).eLpNorm_ne_top) hle_e
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_A] at hreal
    simpa only [lpNorm, Lp.norm_def] using hreal
  have hpV_le : lpNorm (pV : Euclid3 → ℝ) 2 μA ≤ ‖Wkp.restrictL hAΩ 0 p‖ := by
    have hpt : ∀ᵐ x ∂μA, ‖(pV : Euclid3 → ℝ) x‖ ≤ ‖(Wkp.restrictL hAΩ 0 p : Euclid3 → ℝ) x‖ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hAB hpV,
        Wkp.value_restrictL_ae hAΩ 0 p, ae_restrict_mem A.isOpen.measurableSet] with x h1 h2 hxA
      rw [Wkp.value_zero, Wkp.value_zero] at h2
      rw [hinf, indicator_of_mem (hAΩ hxA)] at h1
      rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ01 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ01 x).2
    rw [lpNorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
      (eLpNorm_mono_ae hpV_mem.aestronglyMeasurable hpt)
  exact (abs_integral_mul_le_lpNorm hrot_mem hpV_mem).trans
    (mul_le_mul hrot_le hpV_le lpNorm_nonneg (by positivity))

private lemma lpNorm_uV_on_compact_le {ΩR : Opens Euclid3} {R : ℝ}
    (hΩB : ΩR ≤ ⟨ball (0 : Euclid3) R, isOpen_ball⟩)
    {K : Set Euclid3} (hKB : K ⊆ ball (0 : Euclid3) R)
    {ψ : Euclid3 → ℝ} (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    {u : W1p volume ΩR 2} {uV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (huV : (W1p.value uV : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ ψ x * (W1p.value u : Euclid3 → ℝ) x)) :
    lpNorm (W1p.value uV : Euclid3 → ℝ) 2 (volume.restrict K) ≤
      lpNorm (W1p.value u : Euclid3 → ℝ) 2 (volume.restrict ((ΩR : Set Euclid3) ∩ K)) := by
  have hinf : ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3) =
      (ΩR : Set Euclid3) := inter_eq_left.mpr hΩB
  have hpt : ∀ᵐ x ∂volume.restrict K,
      ‖(W1p.value uV : Euclid3 → ℝ) x‖ ≤
        ‖(ΩR : Set Euclid3).indicator (W1p.value u : Euclid3 → ℝ) x‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKB huV] with x hx
    rw [hinf] at hx
    rw [hx]
    by_cases hxΩ : x ∈ (ΩR : Set Euclid3)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (hψ01 x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ01 x).2
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]
  have hle_e : eLpNorm (W1p.value uV : Euclid3 → ℝ) 2 (volume.restrict K) ≤
      eLpNorm (W1p.value u : Euclid3 → ℝ) 2 (volume.restrict ((ΩR : Set Euclid3) ∩ K)) := by
    refine (eLpNorm_mono_ae ((Lp.aestronglyMeasurable _).mono_measure
      (Measure.restrict_mono hKB le_rfl)) hpt).trans_eq ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict ΩR.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict ΩR.isOpen.measurableSet]
  have hmem : MemLp (W1p.value u : Euclid3 → ℝ) 2 (volume.restrict ((ΩR : Set Euclid3) ∩ K)) :=
    (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  exact ENNReal.toReal_mono hmem.eLpNorm_ne_top hle_e

private lemma lpNorm_rotVecDriftL_on_compact_le {ΩR : Opens Euclid3} {R r_K : ℝ}
    (hΩB : ΩR ≤ ⟨ball (0 : Euclid3) R, isOpen_ball⟩) (hr_K : 0 ≤ r_K)
    (hKB : closedBall (0 : Euclid3) r_K ⊆ ball (0 : Euclid3) R)
    {ψ : Euclid3 → ℝ} (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    {u : Fin 3 → W1p volume ΩR 2}
    {uV : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (huV : ∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ ψ x * (W1p.value (u j) : Euclid3 → ℝ) x)) (j : Fin 3) :
    lpNorm (rotVecDriftL uV j : Euclid3 → ℝ) 2 (volume.restrict (closedBall (0 : Euclid3) r_K)) ≤
      (∑ l : Fin 3, lpNorm (W1p.value (u l) : Euclid3 → ℝ) 2
        (volume.restrict ((ΩR : Set Euclid3) ∩ closedBall (0 : Euclid3) r_K))) +
        r_K * ‖W1p.gradient (uV j)‖ := by
  let K : Set Euclid3 := closedBall (0 : Euclid3) r_K
  let μK := volume.restrict K
  have hU : ∀ l : Fin 3, MemLp (W1p.value (uV l) : Euclid3 → ℝ) 2 μK := fun l ↦
    (Lp.memLp (W1p.value (uV l))).mono_measure (Measure.restrict_mono hKB le_rfl)
  have hG : MemLp (W1p.gradient (uV j) : Euclid3 → Euclid3) 2 μK :=
    (Lp.memLp (W1p.gradient (uV j))).mono_measure (Measure.restrict_mono hKB le_rfl)
  have hrot_ae := rotVecDriftL_apply_ae uV
  have hpt : ∀ᵐ x ∂μK, |(rotVecDriftL uV j : Euclid3 → ℝ) x| ≤
      1 * ((∑ l : Fin 3, |(W1p.value (uV l) : Euclid3 → ℝ) x|) +
        r_K * ‖W1p.gradient (uV j) x‖) := by
    have hcomp : (rotVecDriftL uV j : Euclid3 → ℝ) =ᵐ[μK] realRotDriftFn uV j := by
      fin_cases j
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hKB hrot_ae.1] with x hx
        change (rotVecDriftL uV 0 : Euclid3 → ℝ) x = realRotDriftFn uV 0 x
        rw [hx, realRotDriftFn_eq_match]
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hKB hrot_ae.2.1] with x hx
        change (rotVecDriftL uV 1 : Euclid3 → ℝ) x = realRotDriftFn uV 1 x
        rw [hx, realRotDriftFn_eq_match]
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hKB hrot_ae.2.2] with x hx
        change (rotVecDriftL uV 2 : Euclid3 → ℝ) x = realRotDriftFn uV 2 x
        rw [hx, realRotDriftFn_eq_match]
    filter_upwards [hcomp, ae_restrict_mem isClosed_closedBall.measurableSet] with x hx hxK
    rw [hx, one_mul]
    exact abs_realRotDriftFn_le uV j (mem_closedBall_zero_iff.mp hxK)
  have hbd := (lpNorm_le_of_ae_abs_le_sum_add_mul zero_le_one hr_K
    ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hKB le_rfl)) hU hG hpt).2
  rw [one_mul] at hbd
  have hG_le : lpNorm (W1p.gradient (uV j) : Euclid3 → Euclid3) 2 μK ≤ ‖W1p.gradient (uV j)‖ := by
    rw [lpNorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hKB le_rfl))
  refine hbd.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hG_le hr_K))
  exact Finset.sum_le_sum fun l _ ↦ lpNorm_uV_on_compact_le hΩB hKB hψ01 (huV l)

private lemma real_rotational_commutator_identity {ΩR : Opens Euclid3} {R r_K : ℝ}
    (hR : 0 < R) (hΩB : ΩR ≤ ⟨ball (0 : Euclid3) R, isOpen_ball⟩)
    (hKB : closedBall (0 : Euclid3) r_K ⊆ ball (0 : Euclid3) R)
    (hWΩ : ball (0 : Euclid3) R \ closedBall (0 : Euclid3) r_K ⊆ (ΩR : Set Euclid3))
    {ψ : Euclid3 → ℝ} (hWψ : ∀ x ∈ ball (0 : Euclid3) R \ closedBall (0 : Euclid3) r_K, ψ x = 1)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {u : Fin 3 → W1p volume ΩR 2} {p : Lp ℝ 2 (volume.restrict (ΩR : Set Euclid3))}
    {fV : Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    {hV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    {uV : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    {pV : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))}
    {qV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2}
    (hs : IsWeakStokesOn ΩR f 0 u p)
    (hsV : IsWeakStokesOn ⟨ball (0 : Euclid3) R, isOpen_ball⟩ fV (W1p.value hV) uV pV)
    (huV0 : ∀ j : Fin 3, uV j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (hhV0 : hV ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
    (hqV : W1p.value qV = pV)
    (huV : ∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ ψ x * (W1p.value (u j) : Euclid3 → ℝ) x))
    (hpV : (pV : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
      ((ΩR ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
        (fun x ↦ ψ x * (p : Euclid3 → ℝ) x)) :
    ∑ j : Fin 3, ∫ x in (ΩR : Set Euclid3), (f j : Euclid3 → ℝ) x * realRotDriftFn u j x =
      ⟪rotScalarDerivL hV, pV⟫_ℝ +
        (∑ j : Fin 3, ∫ x in ((ΩR : Set Euclid3) ∩ closedBall (0 : Euclid3) r_K),
          (f j : Euclid3 → ℝ) x * realRotDriftFn u j x) -
        (∑ j : Fin 3, ∫ x in closedBall (0 : Euclid3) r_K,
          (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x) := by
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  let K : Set Euclid3 := closedBall (0 : Euclid3) r_K
  let W : Opens Euclid3 := ⟨ball (0 : Euclid3) R \ K, isOpen_ball.sdiff isClosed_closedBall⟩
  have hWB : W ≤ B := sdiff_subset
  obtain ⟨hu_eqW, hf_eqW⟩ := transfer_outer_agreement hWΩ hWB hΩB
    (isBounded_ball.subset sdiff_subset) hWψ hs hsV huV hpV
  have hΩ_split : (ΩR : Set Euclid3) = ((ΩR : Set Euclid3) ∩ K) ∪ (W : Set Euclid3) := by
    ext x; constructor
    · intro hx; by_cases hxK : x ∈ K <;> [exact Or.inl ⟨hx, hxK⟩; exact Or.inr ⟨hΩB hx, hxK⟩]
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hWΩ hx
  have hB_split : (B : Set Euclid3) = K ∪ (W : Set Euclid3) := (union_sdiff_cancel hKB).symm
  have hval_W : ∀ l : Fin 3, (W1p.value (uV l) : Euclid3 → ℝ) =ᵐ[volume.restrict (W : Set Euclid3)]
      (W1p.value (u l) : Euclid3 → ℝ) := fun l ↦ by
    have h0 := congrArg W1p.value (hu_eqW l)
    filter_upwards [W1p.value_restrictL_ae hWB (uV l), W1p.value_restrictL_ae hWΩ (u l),
      (show (W1p.value (W1p.restrictL hWB (uV l)) : Euclid3 → ℝ) =ᵐ[
        volume.restrict (W : Set Euclid3)]
        (W1p.value (W1p.restrictL hWΩ (u l)) : Euclid3 → ℝ) by rw [h0])] with x h1 h2 h3
    rw [← h1, h3, h2]
  have hgrad_W : ∀ l : Fin 3,
      (W1p.gradient (uV l) : Euclid3 → Euclid3) =ᵐ[volume.restrict (W : Set Euclid3)]
        (W1p.gradient (u l) : Euclid3 → Euclid3) := fun l ↦ by
    have h0 := congrArg W1p.gradient (hu_eqW l)
    filter_upwards [W1p.gradient_restrictL_ae hWB (uV l), W1p.gradient_restrictL_ae hWΩ (u l),
      (show (W1p.gradient (W1p.restrictL hWB (uV l)) : Euclid3 → Euclid3) =ᵐ[
        volume.restrict (W : Set Euclid3)]
        (W1p.gradient (W1p.restrictL hWΩ (u l)) : Euclid3 → Euclid3) by rw [h0])]
      with x h1 h2 h3
    rw [← h1, h3, h2]
  have hrot_eqW : ∀ j : Fin 3,
      (rotVecDriftL uV j : Euclid3 → ℝ) =ᵐ[volume.restrict (W : Set Euclid3)]
        realRotDriftFn u j := fun j ↦ by
    have hrot_ae := rotVecDriftL_apply_ae uV
    fin_cases j
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB hrot_ae.1, hgrad_W 0] with x hx hg
      change (rotVecDriftL uV 0 : Euclid3 → ℝ) x = realRotDriftFn u 0 x
      rw [hx, hg, realRotDriftFn_eq_match]
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB hrot_ae.2.1,
        hval_W 2, hgrad_W 1] with x hx hv hg
      change (rotVecDriftL uV 1 : Euclid3 → ℝ) x = realRotDriftFn u 1 x
      rw [hx, hv, hg, realRotDriftFn_eq_match]
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB hrot_ae.2.2,
        hval_W 1, hgrad_W 2] with x hx hv hg
      change (rotVecDriftL uV 2 : Euclid3 → ℝ) x = realRotDriftFn u 2 x
      rw [hx, hv, hg, realRotDriftFn_eq_match]
  have hW_int : ∀ j : Fin 3,
      ∫ x in (W : Set Euclid3), (f j : Euclid3 → ℝ) x * realRotDriftFn u j x =
      ∫ x in (W : Set Euclid3), (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x :=
    fun j ↦ integral_congr_ae (by filter_upwards [hf_eqW j, hrot_eqW j] with x h1 h2; rw [h1, h2])
  have hΩ_cb : (ΩR : Set Euclid3) ⊆ closedBall (0 : Euclid3) R :=
    (show (ΩR : Set Euclid3) ⊆ ball (0 : Euclid3) R from hΩB).trans ball_subset_closedBall
  have hsplit_Ω : ∀ j : Fin 3,
      ∫ x in (ΩR : Set Euclid3), (f j : Euclid3 → ℝ) x * realRotDriftFn u j x =
        (∫ x in ((ΩR : Set Euclid3) ∩ K), (f j : Euclid3 → ℝ) x * realRotDriftFn u j x) +
        (∫ x in (W : Set Euclid3), (f j : Euclid3 → ℝ) x * realRotDriftFn u j x) := fun j ↦ by
    have hint : Integrable (fun x ↦ (f j : Euclid3 → ℝ) x * realRotDriftFn u j x)
        (volume.restrict (ΩR : Set Euclid3)) := (Lp.memLp (f j)).integrable_mul
      (memLp_and_lpNorm_realRotDriftFn_on_subset u j subset_rfl
        ΩR.isOpen.measurableSet hR.le hΩ_cb).1
    have hdisj : Disjoint ((ΩR : Set Euclid3) ∩ K) (W : Set Euclid3) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
    have hu := setIntegral_union hdisj W.isOpen.measurableSet
      (hint.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (hint.mono_measure (Measure.restrict_mono hWΩ le_rfl))
    rwa [← hΩ_split] at hu
  have hsplit_B : ∀ j : Fin 3, ⟪fV j, rotVecDriftL uV j⟫_ℝ =
      (∫ x in K, (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x) +
      (∫ x in (W : Set Euclid3), (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x) :=
    fun j ↦ by
      have hint : Integrable (fun x ↦ (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x)
          (volume.restrict (B : Set Euclid3)) :=
        (Lp.memLp (fV j)).integrable_mul (Lp.memLp (rotVecDriftL uV j))
      rw [inner_lp_eq_setIntegral_real]
      have hu := setIntegral_union disjoint_sdiff_self_right W.isOpen.measurableSet
        (hint.mono_measure (Measure.restrict_mono hKB le_rfl))
        (hint.mono_measure (Measure.restrict_mono hWB le_rfl))
      rw [← show (W : Set Euclid3) = ball (0 : Euclid3) R \ K from rfl, ← hB_split] at hu
      exact hu
  have hB_sum := sum_inner_fV_rotVecDrift_eq_inner_div hR hsV huV0 hhV0 hqV
  simp_rw [hsplit_Ω, hW_int]; rw [Finset.sum_add_distrib]
  simp_rw [hsplit_B] at hB_sum; rw [Finset.sum_add_distrib] at hB_sum
  linarith

/-- Three-term localized rotational commutator bound for a real weak Stokes solution `(f, u, p)`
on an open set `D ⊆ B(0, R)` admitting a weak-gradient lift `q ∈ W^{1,2}(D)` and a smooth outer
cutoff transfer `htr` supported away from `Dᶜ`. -/
public theorem real_rotational_commutator_bound {A D : Opens Euclid3} {R r_A r_K : ℝ}
    (hR : 0 < R) (hAD : A ≤ D) (hDB : D ≤ ⟨ball (0 : Euclid3) R, isOpen_ball⟩)
    (hr_A : 0 ≤ r_A) (hr_K : 0 ≤ r_K)
    (hAr : (A : Set Euclid3) ⊆ closedBall (0 : Euclid3) r_A)
    (hKB : closedBall (0 : Euclid3) r_K ⊆ ball (0 : Euclid3) R)
    (hWD : ball (0 : Euclid3) R \ closedBall (0 : Euclid3) r_K ⊆ (D : Set Euclid3))
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {N₀ M_h C_ψ : ℝ}
    (hN₀ : 0 ≤ N₀) (hM_h : 0 ≤ M_h) (_hC_ψ : 0 ≤ C_ψ)
    (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hψN : ∀ x, |ψ x| ≤ N₀) (hgψN : ∀ x, ‖∇ ψ x‖ ≤ N₀)
    (hgc : HasCompactSupport (∇ ψ)) (hgs : tsupport (∇ ψ) ⊆ (A : Set Euclid3))
    (hBψ : ball (0 : Euclid3) R ∩ tsupport ψ ⊆ D)
    (hWψ : ∀ x ∈ ball (0 : Euclid3) R \ closedBall (0 : Euclid3) r_K, ψ x = 1)
    (hMh_val : ∀ (j : Fin 3) (x : Euclid3),
      |⟪∇ ψ x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ M_h)
    (hMh_grad : ∀ (j : Fin 3) (x : Euclid3),
      ‖∇ (fun y ↦ ⟪∇ ψ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) x‖ ≤ M_h)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    {u : Fin 3 → W1p volume D 2} {p : Lp ℝ 2 (volume.restrict (D : Set Euclid3))}
    {q : W1p volume D 2} (hq : W1p.value q = p)
    (hs : IsWeakStokesOn D f 0 u p)
    (htr : ∃ (fV : Fin 3 → Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R)))
      (hV : W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
      (uV : Fin 3 → W1p volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2)
      (pV : Lp ℝ 2 (volume.restrict (ball (0 : Euclid3) R))),
      IsWeakStokesOn ⟨ball (0 : Euclid3) R, isOpen_ball⟩ fV (W1p.value hV) uV pV ∧
      (∀ j : Fin 3, uV j ∈ w1p0Submodule volume ⟨ball (0 : Euclid3) R, isOpen_ball⟩ 2) ∧
      (∀ j : Fin 3, (W1p.value (uV j) : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
        ((D ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
          (fun x ↦ ψ x * (W1p.value (u j) : Euclid3 → ℝ) x)) ∧
      ((pV : Euclid3 → ℝ) =ᵐ[volume.restrict (ball (0 : Euclid3) R)]
        ((D ⊓ ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3).indicator
          (fun x ↦ ψ x * (p : Euclid3 → ℝ) x)) ∧
      (∑ l : Fin 3, ‖fV l‖ + ‖W1p.gradient hV‖ + ‖W1p.value hV‖ +
          ∑ l : Fin 3, ‖W1p.gradient (uV l)‖) ≤
        C_ψ * (∑ l : Fin 3, ‖f l‖ + ∑ l : Fin 3, ‖W1p.gradient (u l)‖ +
          ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAD (u l))‖ +
          ‖Wkp.restrictL hAD 0 p‖)) :
    let K := closedBall (0 : Euclid3) r_K
    let S_uA := ∑ l : Fin 3, ‖W1p.value (W1p.restrictL hAD (u l))‖
    let S_uK := ∑ l : Fin 3, lpNorm (W1p.value (u l) : Euclid3 → ℝ) 2
      (volume.restrict ((D : Set Euclid3) ∩ K))
    let S_g := ∑ l : Fin 3, ‖W1p.gradient (u l)‖
    let S_f := ∑ l : Fin 3, ‖f l‖
    let P_A := ‖Wkp.restrictL hAD 0 p‖
    |∑ j : Fin 3, ∫ x in (D : Set Euclid3), (f j : Euclid3 → ℝ) x * realRotDriftFn u j x| ≤
      2 * r_A * M_h * (S_uA + S_g) * P_A +
      S_f * (S_uK + r_K * S_g) +
      C_ψ * (S_f + S_g + S_uA + P_A) * (S_uK + r_K * (S_g + N₀ * S_uA)) := by
  intro K S_uA S_uK S_g S_f P_A
  let B : Opens Euclid3 := ⟨ball (0 : Euclid3) R, isOpen_ball⟩
  refine htr.elim fun fV h1 ↦ h1.elim fun hV h2 ↦ h2.elim fun uV h3 ↦ h3.elim fun pV h4 ↦ ?_
  rcases h4 with ⟨hsV, huV0, huV_ae, hpV_ae, hnorm_bd⟩
  have huV_props : ∀ j : Fin 3,
      uV j = W1p.localizeL hDB ψ hψ hN₀ (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ (u j) ∧
      ‖W1p.gradient (uV j)‖ ≤ ‖W1p.gradient (u j)‖ + N₀ * ‖W1p.value (W1p.restrictL hAD (u j))‖ :=
    fun j ↦ transfer_uV_eq_localizeL hAD hDB hψ hN₀ hψ01 hψN hgψN hgs hBψ (huV_ae j)
  have hdiv_u : ∑ j : Fin 3, w1pPartialDerivL (Ω := D) j (u j) = 0 :=
    (isWeakStokesOn_iff.mp hs).1
  obtain ⟨hhV0, hhV_g0, hhV_grad⟩ := transfer_hV_props hAD hDB hψ hN₀ hM_h hψN hgψN hgc hgs hBψ
    hMh_val hMh_grad hdiv_u (isWeakStokesOn_iff.mp hsV).1 (fun j ↦ (huV_props j).1)
  let qV : W1p volume B 2 :=
    W1p.localizeL hDB ψ hψ hN₀ (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ q
  have hqV : W1p.value qV = pV := by
    apply Lp.ext
    have hinf : ((D ⊓ B : Opens Euclid3) : Set Euclid3) = (D : Set Euclid3) :=
      inter_eq_left.mpr hDB
    filter_upwards [W1p.value_localizeL_ae hDB hψ hN₀
      (fun x _ ↦ hψN x) (fun x _ ↦ hgψN x) hBψ q, hpV_ae] with x h1 h2
    rw [hinf, ← hq] at h2
    simpa only [smul_eq_mul] using h1.trans h2.symm
  have hid := real_rotational_commutator_identity hR hDB hKB hWD hWψ hs hsV huV0 hhV0 hqV
    huV_ae hpV_ae
  have hS_uA_nn : 0 ≤ S_uA := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_uK_nn : 0 ≤ S_uK := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
  have hS_g_nn : 0 ≤ S_g := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_f_nn : 0 ≤ S_f := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hP_A_nn : 0 ≤ P_A := norm_nonneg _
  have hT1 : |⟪rotScalarDerivL hV, pV⟫_ℝ| ≤ 2 * r_A * M_h * (S_uA + S_g) * P_A := by
    have h1 := abs_inner_rotScalarDerivL_pV_le hAD hDB hr_A hAr hψ01 hgs hhV_g0 hpV_ae
    have hhV' : ‖W1p.gradient hV‖ ≤ 2 * M_h * (S_uA + S_g) := by
      simpa only [S_uA, S_g, Finset.sum_add_distrib] using hhV_grad
    calc |⟪rotScalarDerivL hV, pV⟫_ℝ|
        ≤ r_A * ‖W1p.gradient hV‖ * P_A := h1
      _ ≤ r_A * (2 * M_h * (S_uA + S_g)) * P_A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhV' hr_A) hP_A_nn
      _ = 2 * r_A * M_h * (S_uA + S_g) * P_A := by ring
  have hT2 : |∑ j : Fin 3, ∫ x in ((D : Set Euclid3) ∩ K),
      (f j : Euclid3 → ℝ) x * realRotDriftFn u j x| ≤ S_f * (S_uK + r_K * S_g) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj : ∀ j : Fin 3, |∫ x in ((D : Set Euclid3) ∩ K),
        (f j : Euclid3 → ℝ) x * realRotDriftFn u j x| ≤ ‖f j‖ * (S_uK + r_K * S_g) := fun j ↦ by
      have hf_m : MemLp (f j : Euclid3 → ℝ) 2 (volume.restrict ((D : Set Euclid3) ∩ K)) :=
        (Lp.memLp (f j)).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
      have hrot := memLp_and_lpNorm_realRotDriftFn_on_subset u j inter_subset_left
        (D.isOpen.measurableSet.inter isClosed_closedBall.measurableSet) hr_K inter_subset_right
      have hf_le : lpNorm (f j : Euclid3 → ℝ) 2 (volume.restrict ((D : Set Euclid3) ∩ K)) ≤
          ‖f j‖ := by
        rw [lpNorm, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
          (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
      have hg_le : ‖W1p.gradient (u j)‖ ≤ S_g :=
        Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖W1p.gradient (u l)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      exact (abs_integral_mul_le_lpNorm hf_m hrot.1).trans
        (mul_le_mul hf_le (hrot.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg_le hr_K)))
          lpNorm_nonneg (norm_nonneg _))
    exact (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq (Finset.sum_mul _ _ _).symm
  have hT3 : |∑ j : Fin 3, ∫ x in K,
      (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x| ≤
      C_ψ * (S_f + S_g + S_uA + P_A) * (S_uK + r_K * (S_g + N₀ * S_uA)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj : ∀ j : Fin 3, |∫ x in K,
        (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x| ≤
        ‖fV j‖ * (S_uK + r_K * (S_g + N₀ * S_uA)) := fun j ↦ by
      have hfV_m : MemLp (fV j : Euclid3 → ℝ) 2 (volume.restrict K) :=
        (Lp.memLp (fV j)).mono_measure (Measure.restrict_mono hKB le_rfl)
      have hrot_m : MemLp (rotVecDriftL uV j : Euclid3 → ℝ) 2 (volume.restrict K) :=
        (Lp.memLp (rotVecDriftL uV j)).mono_measure (Measure.restrict_mono hKB le_rfl)
      have hfV_le : lpNorm (fV j : Euclid3 → ℝ) 2 (volume.restrict K) ≤ ‖fV j‖ := by
        rw [lpNorm, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
          (eLpNorm_mono_measure _ (Measure.restrict_mono hKB le_rfl))
      have hrot_le := lpNorm_rotVecDriftL_on_compact_le hDB hr_K hKB hψ01 huV_ae j
      have hguV_le : ‖W1p.gradient (uV j)‖ ≤ S_g + N₀ * S_uA :=
        (huV_props j).2.trans (add_le_add
          (Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖W1p.gradient (u l)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun l : Fin 3 ↦ ‖W1p.value (W1p.restrictL hAD (u l))‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) hN₀))
      exact (abs_integral_mul_le_lpNorm hfV_m hrot_m).trans
        (mul_le_mul hfV_le
          (hrot_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hguV_le hr_K)))
          lpNorm_nonneg (norm_nonneg _))
    have hfV_sum : ∑ j : Fin 3, ‖fV j‖ ≤ C_ψ * (S_f + S_g + S_uA + P_A) := by
      have h0 : 0 ≤ ‖W1p.gradient hV‖ + ‖W1p.value hV‖ + ∑ l : Fin 3, ‖W1p.gradient (uV l)‖ :=
        add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      dsimp only [S_f, S_g, S_uA, P_A]; linarith [hnorm_bd]
    exact ((Finset.sum_le_sum fun j _ ↦ hj j).trans_eq (Finset.sum_mul _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hfV_sum (by positivity))
  rw [hid]
  have htri : |⟪rotScalarDerivL hV, pV⟫_ℝ +
      (∑ j : Fin 3, ∫ x in ((D : Set Euclid3) ∩ K),
        (f j : Euclid3 → ℝ) x * realRotDriftFn u j x) -
      (∑ j : Fin 3, ∫ x in K,
        (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x)| ≤
      |⟪rotScalarDerivL hV, pV⟫_ℝ| +
      |∑ j : Fin 3, ∫ x in ((D : Set Euclid3) ∩ K),
        (f j : Euclid3 → ℝ) x * realRotDriftFn u j x| +
      |∑ j : Fin 3, ∫ x in K,
        (fV j : Euclid3 → ℝ) x * (rotVecDriftL uV j : Euclid3 → ℝ) x| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [htri, hT1, hT2, hT3]

end PaperLib.Analysis.StokesOseenExterior
