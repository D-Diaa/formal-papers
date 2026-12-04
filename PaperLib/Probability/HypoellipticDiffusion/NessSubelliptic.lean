/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.KohnFourier

/-!
# Global Kohn Subelliptic Sobolev Gain

This file runs the global Kohn commutator induction on the formal $L^2$-adjoint
$P = -2 L_0^*$ (`ProbabilityTheory.fpOp`) of the unscaled Langevin generator over
$\mathcal{S}(\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota, \mathbb{C})$.

Starting from the base energy estimate for the diffusion fields $V_j$ (`diffOp`), we establish
closure of the subelliptic directional gain property under bulk diffusion brackets
($\varepsilon \mapsto \varepsilon / 2$) and the drift bracket
($\varepsilon \mapsto \varepsilon / 4$), close the controllable subspace via
`BoundaryLangevinDiffusion.controllable_subspace_eq_top`, and shift to arbitrary Sobolev order
$s \in \mathbb{R}$ via `fpOp_nessBsOp_comm`.

## Main statements

* `ProbabilityTheory.BoundaryLangevinDiffusion.exists_kohn_sobolev_gain`: Under parabolic
  Hörmander hypoellipticity and linearity of $A_0, X_k$, there exists $\varepsilon > 0$ such
  that for every $s \in \mathbb{R}$,
  $\|J^{s+\varepsilon} u\|_{L^2} \le C_s (\|J^s P u\|_{L^2} + \|J^s u\|_{L^2})$.
-/

@[expose] public section

open Set Filter Topology MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped ContDiff NNReal ENNReal RealInnerProductSpace ComplexConjugate

namespace ProbabilityTheory

section KohnInduction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma base_energy_identity (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (inner ℂ (u.toLp 2 volume) ((fpOp B hA₀ hX u).toLp 2 volume)).re =
      (∑ j : κ ⊕ Bool, ‖(diffOp B hX j u).toLp 2 volume‖ ^ 2) -
        B.γTilde * ‖u.toLp 2 volume‖ ^ 2 := by
  have hdiff : inner ℂ (u.toLp 2 volume)
      ((-(∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j u))).toLp 2 volume) =
      ∑ j : κ ⊕ Bool, ((‖(diffOp B hX j u).toLp 2 volume‖ ^ 2 : ℝ) : ℂ) := by
    rw [schwartz_toLp_neg, inner_neg_right, schwartz_toLp_sum, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_diffOp_right, neg_neg, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hdrift : (inner ℂ (u.toLp 2 volume) (((2 : ℂ) • driftOp B hA₀ u).toLp 2 volume)).re =
      -B.γTilde * ‖u.toLp 2 volume‖ ^ 2 := by
    have h := inner_driftOp_right B hA₀ u u
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, schwartz_re_inner_toLp_self] at hre
    have hre_sym : (inner ℂ ((driftOp B hA₀ u).toLp 2 volume) (u.toLp 2 volume)).re =
        (inner ℂ (u.toLp 2 volume) ((driftOp B hA₀ u).toLp 2 volume)).re := by
      rw [← inner_conj_symm]; simp
    rw [hre_sym] at hre
    rw [schwartz_toLp_smul, inner_smul_right]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hconst : (inner ℂ (u.toLp 2 volume)
      (((2 * (B.γTilde : ℂ)) • u).toLp 2 volume)).re =
      2 * B.γTilde * ‖u.toLp 2 volume‖ ^ 2 := by
    rw [schwartz_toLp_smul, inner_smul_right,
      show (2 : ℂ) * (B.γTilde : ℂ) = ((2 * B.γTilde : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      schwartz_re_inner_toLp_self]
  rw [fpOp_eq_neg_sum_sub, schwartz_toLp_sub, schwartz_toLp_sub, inner_sub_right,
    inner_sub_right, hdiff, Complex.sub_re, Complex.sub_re, hdrift, hconst, Complex.re_sum]
  simp only [Complex.ofReal_re]
  ring

private lemma diffOp_l2_bound (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (j : κ ⊕ Bool) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖(diffOp B hX j u).toLp 2 volume‖ ≤
      Real.sqrt (1 + B.γTilde) * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) := by
  have hE := base_energy_identity B hA₀ hX u
  have hj : ‖(diffOp B hX j u).toLp 2 volume‖ ^ 2 ≤
      ∑ i : κ ⊕ Bool, ‖(diffOp B hX i u).toLp 2 volume‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ‖(diffOp B hX i u).toLp 2 volume‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hcs := schwartz_re_inner_toLp_le u (fpOp B hA₀ hX u)
  have hsq : ‖(diffOp B hX j u).toLp 2 volume‖ ^ 2 ≤
      (Real.sqrt (1 + B.γTilde) *
        (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [B.γTilde_pos])]
    have hu_le : ‖u.toLp 2 volume‖ ≤
        ‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    have h1 : ‖(diffOp B hX j u).toLp 2 volume‖ ^ 2 ≤
        ‖u.toLp 2 volume‖ * ‖(fpOp B hA₀ hX u).toLp 2 volume‖ +
          B.γTilde * ‖u.toLp 2 volume‖ ^ 2 := by linarith
    have h2 : ‖u.toLp 2 volume‖ * ‖(fpOp B hA₀ hX u).toLp 2 volume‖ ≤
        (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) ^ 2 := by
      nlinarith [norm_nonneg (u.toLp 2 volume), norm_nonneg ((fpOp B hA₀ hX u).toLp 2 volume)]
    have h3 : B.γTilde * ‖u.toLp 2 volume‖ ^ 2 ≤
        B.γTilde * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) B.γTilde_pos.le
    linarith
  nlinarith [norm_nonneg ((diffOp B hX j u).toLp 2 volume),
    mul_nonneg (Real.sqrt_nonneg (1 + B.γTilde))
      (add_nonneg (norm_nonneg ((fpOp B hA₀ hX u).toLp 2 volume))
        (norm_nonneg (u.toLp 2 volume)))]

/-- Subelliptic gain predicate for a constant direction `v : EuclideanSpace ℝ ι`. -/
private def HasDirGain (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (v : EuclideanSpace ℝ ι) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume‖ ≤
        C * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖)

private lemma hasDirGain_zero (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    HasDirGain B hA₀ hX 0 := by
  refine ⟨1, zero_lt_one, le_rfl, 0, le_rfl, fun u ↦ ?_⟩
  have h0 : ∂_{(0 : EuclideanSpace ℝ ι)} u = 0 := by
    ext x; simp
  have htoLp0 : ((0 : 𝓢(EuclideanSpace ℝ ι, ℂ)).toLp 2 volume) = 0 :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))).map_zero
  rw [h0, sub_self, nessBsOp_zero, htoLp0, norm_zero, zero_mul]

private lemma hasDirGain_add (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {v w : EuclideanSpace ℝ ι} (hv : HasDirGain B hA₀ hX v) (hw : HasDirGain B hA₀ hX w) :
    HasDirGain B hA₀ hX (v + w) := by
  rcases hv with ⟨ε₁, hε₁, hε₁1, C₁, hC₁, hbv⟩
  rcases hw with ⟨ε₂, hε₂, hε₂1, C₂, hC₂, hbw⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans hε₁1, C₁ + C₂, add_nonneg hC₁ hC₂,
    fun u ↦ ?_⟩
  rw [lineDerivOp_left_add, nessBsOp_add, schwartz_toLp_add]
  calc ‖(nessBsOp (min ε₁ ε₂ - 1) (∂_{v} u)).toLp 2 volume +
          (nessBsOp (min ε₁ ε₂ - 1) (∂_{w} u)).toLp 2 volume‖
      ≤ ‖(nessBsOp (min ε₁ ε₂ - 1) (∂_{v} u)).toLp 2 volume‖ +
          ‖(nessBsOp (min ε₁ ε₂ - 1) (∂_{w} u)).toLp 2 volume‖ := norm_add_le _ _
    _ ≤ ‖(nessBsOp (ε₁ - 1) (∂_{v} u)).toLp 2 volume‖ +
          ‖(nessBsOp (ε₂ - 1) (∂_{w} u)).toLp 2 volume‖ :=
        add_le_add (norm_nessBsOp_mono (sub_le_sub_right (min_le_left _ _) 1) _)
          (norm_nessBsOp_mono (sub_le_sub_right (min_le_right _ _) 1) _)
    _ ≤ C₁ * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) +
          C₂ * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) :=
        add_le_add (hbv u) (hbw u)
    _ = (C₁ + C₂) * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) := by ring

private lemma hasDirGain_smul (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (c : ℝ) {v : EuclideanSpace ℝ ι} (hv : HasDirGain B hA₀ hX v) :
    HasDirGain B hA₀ hX (c • v) := by
  rcases hv with ⟨ε, hε, hε1, C, hC, hbv⟩
  refine ⟨ε, hε, hε1, |c| * C, mul_nonneg (abs_nonneg c) hC, fun u ↦ ?_⟩
  have hsm : ∂_{c • v} u = (c : ℂ) • ∂_{v} u := by
    ext x
    simp [lineDerivOp_apply_eq_fderiv, Complex.real_smul]
  rw [hsm, nessBsOp_smul, schwartz_toLp_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbv u) (abs_nonneg c)

private lemma hasDirGain_iMinus (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    HasDirGain B hA₀ hX (EuclideanSpace.single B.iMinus (1 : ℝ)) := by
  have hTpos : 0 < (B.TMinus : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TMinus_ne_zero)
  have hα : 0 < Real.sqrt (B.γTilde * (B.TMinus : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos B.γTilde_pos hTpos)
  refine ⟨1, zero_lt_one, le_rfl,
    Real.sqrt (1 + B.γTilde) / Real.sqrt (B.γTilde * (B.TMinus : ℝ)), by positivity, fun u ↦ ?_⟩
  rw [sub_self, nessBsOp_zero]
  have h := diffOp_l2_bound B hA₀ hX (Sum.inr false) u
  simp only [diffOp_inr_false, schwartz_toLp_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hα.le] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' hα]
  exact h

private lemma hasDirGain_iPlus (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    HasDirGain B hA₀ hX (EuclideanSpace.single B.iPlus (1 : ℝ)) := by
  have hTpos : 0 < (B.TPlus : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr B.TPlus_ne_zero)
  have hα : 0 < Real.sqrt (B.γTilde * (B.TPlus : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos B.γTilde_pos hTpos)
  refine ⟨1, zero_lt_one, le_rfl,
    Real.sqrt (1 + B.γTilde) / Real.sqrt (B.γTilde * (B.TPlus : ℝ)), by positivity, fun u ↦ ?_⟩
  rw [sub_self, nessBsOp_zero]
  have h := diffOp_l2_bound B hA₀ hX (Sum.inr true) u
  simp only [diffOp_inr_true, schwartz_toLp_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hα.le] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' hα]
  exact h

private lemma hasDirGain_diffLin_fixed (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (j : κ ⊕ Bool) {v : EuclideanSpace ℝ ι} {ε C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume‖ ≤
        C * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp (ε / 2 - 1) (∂_{diffLin B hX j v} u)).toLp 2 volume‖ ≤
        C' * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) := by
  set w := diffLin B hX j v
  set C₀ := Real.sqrt (1 + B.γTilde)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  set K :=
    (2 * Real.pi * ‖w‖ * C₀ + 2 * Real.pi * ‖w‖ * C₀ + 2 * Real.pi * ‖diffLin B hX j w‖) * C
  have hK : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, fun u ↦ ?_⟩
  set M := ‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set q := nessBsOp (ε - 2) (∂_{w} u)
  have hnorm_sq : ‖(nessBsOp (ε / 2 - 1) (∂_{w} u)).toLp 2 volume‖ ^ 2 =
      (inner ℂ (q.toLp 2 volume) ((∂_{w} u).toLp 2 volume)).re := by
    rw [← schwartz_re_inner_toLp_self, inner_nessBsOp_right, nessBsOp_nessBsOp]
    have hexp : ε / 2 - 1 + (ε / 2 - 1) = ε - 2 := by ring
    rw [hexp]
  have hw_comm : ∂_{w} u = ∂_{v} (diffOp B hX j u) - diffOp B hX j (∂_{v} u) :=
    (lineDerivOp_diffOp_comm B hX j v u).symm
  have hsplit : (inner ℂ (q.toLp 2 volume) ((∂_{w} u).toLp 2 volume)).re =
      (inner ℂ (q.toLp 2 volume) ((∂_{v} (diffOp B hX j u)).toLp 2 volume)).re -
      (inner ℂ (q.toLp 2 volume) ((diffOp B hX j (∂_{v} u)).toLp 2 volume)).re := by
    rw [hw_comm, schwartz_toLp_sub, inner_sub_right, Complex.sub_re]
  have ht1 : (inner ℂ (q.toLp 2 volume) ((∂_{v} (diffOp B hX j u)).toLp 2 volume)).re ≤
      (2 * Real.pi * ‖w‖ * C₀ * C) * M ^ 2 := by
    rw [inner_lineDerivOp_right, Complex.neg_re]
    have hdvq : ∂_{v} q = nessBsOp (-1) (∂_{w} (nessBsOp (ε - 1) (∂_{v} u))) := by
      simp only [q, lineDerivOp_nessBsOp_comm, lineDerivOp_comm v w u, nessBsOp_nessBsOp]
      have hexp : (-1 : ℝ) + (ε - 1) = ε - 2 := by ring
      rw [hexp]
    have hbd1 : ‖(∂_{v} q).toLp 2 volume‖ ≤ 2 * Real.pi * ‖w‖ * (C * M) := by
      rw [hdvq]
      exact (norm_nessBsOp_neg_one_lineDerivOp_le w _).trans
        (mul_le_mul_of_nonneg_left (hv u) (by positivity))
    have hbd2 : ‖(diffOp B hX j u).toLp 2 volume‖ ≤ C₀ * M := diffOp_l2_bound B hA₀ hX j u
    calc -(inner ℂ ((∂_{v} q).toLp 2 volume) ((diffOp B hX j u).toLp 2 volume)).re
        ≤ |(inner ℂ ((∂_{v} q).toLp 2 volume) ((diffOp B hX j u).toLp 2 volume)).re| :=
          neg_le_abs _
      _ ≤ ‖(∂_{v} q).toLp 2 volume‖ * ‖(diffOp B hX j u).toLp 2 volume‖ :=
          schwartz_abs_re_inner_toLp_le _ _
      _ ≤ (2 * Real.pi * ‖w‖ * (C * M)) * (C₀ * M) :=
          mul_le_mul hbd1 hbd2 (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi * ‖w‖ * C₀ * C) * M ^ 2 := by ring
  have ht2 : -(inner ℂ (q.toLp 2 volume) ((diffOp B hX j (∂_{v} u)).toLp 2 volume)).re ≤
      ((2 * Real.pi * ‖w‖ * C₀ + 2 * Real.pi * ‖diffLin B hX j w‖) * C) * M ^ 2 := by
    rw [inner_diffOp_right, Complex.neg_re, neg_neg]
    have hshift : inner ℂ ((diffOp B hX j q).toLp 2 volume) ((∂_{v} u).toLp 2 volume) =
        inner ℂ ((nessBsOp (1 - ε) (diffOp B hX j q)).toLp 2 volume)
          ((nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume) := by
      rw [inner_nessBsOp_right, nessBsOp_nessBsOp]
      have hexp : (ε - 1) + (1 - ε) = 0 := by ring
      rw [hexp, nessBsOp_zero]
    rw [hshift]
    have hrew : nessBsOp (1 - ε) (diffOp B hX j q) =
        nessBsOp (-1) (∂_{w} (diffOp B hX j u)) -
        nessBsOp (-1) (∂_{diffLin B hX j w} u) := by
      have hc : diffOp B hX j (∂_{w} u) =
          ∂_{w} (diffOp B hX j u) - ∂_{diffLin B hX j w} u := by
        rw [← lineDerivOp_diffOp_comm B hX j w u]
        abel
      simp only [q, diffOp_nessBsOp_comm, nessBsOp_nessBsOp]
      have hexp : (1 - ε) + (ε - 2) = -1 := by ring
      rw [hexp, hc, nessBsOp_sub]
    have hbd1 : ‖(nessBsOp (1 - ε) (diffOp B hX j q)).toLp 2 volume‖ ≤
        (2 * Real.pi * ‖w‖ * C₀ + 2 * Real.pi * ‖diffLin B hX j w‖) * M := by
      rw [hrew, schwartz_toLp_sub]
      have hsub1 : ‖(nessBsOp (-1) (∂_{w} (diffOp B hX j u))).toLp 2 volume‖ ≤
          (2 * Real.pi * ‖w‖) * (C₀ * M) :=
        (norm_nessBsOp_neg_one_lineDerivOp_le w _).trans
          (mul_le_mul_of_nonneg_left (diffOp_l2_bound B hA₀ hX j u) (by positivity))
      have hsub2 : ‖(nessBsOp (-1) (∂_{diffLin B hX j w} u)).toLp 2 volume‖ ≤
          (2 * Real.pi * ‖diffLin B hX j w‖) * M :=
        (norm_nessBsOp_neg_one_lineDerivOp_le _ u).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
      calc ‖(nessBsOp (-1) (∂_{w} (diffOp B hX j u))).toLp 2 volume -
              (nessBsOp (-1) (∂_{diffLin B hX j w} u)).toLp 2 volume‖
          ≤ ‖(nessBsOp (-1) (∂_{w} (diffOp B hX j u))).toLp 2 volume‖ +
              ‖(nessBsOp (-1) (∂_{diffLin B hX j w} u)).toLp 2 volume‖ := norm_sub_le _ _
        _ ≤ (2 * Real.pi * ‖w‖) * (C₀ * M) + (2 * Real.pi * ‖diffLin B hX j w‖) * M :=
            add_le_add hsub1 hsub2
        _ = (2 * Real.pi * ‖w‖ * C₀ + 2 * Real.pi * ‖diffLin B hX j w‖) * M := by ring
    calc (inner ℂ ((nessBsOp (1 - ε) (diffOp B hX j q)).toLp 2 volume)
            ((nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume)).re
        ≤ ‖(nessBsOp (1 - ε) (diffOp B hX j q)).toLp 2 volume‖ *
            ‖(nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume‖ := schwartz_re_inner_toLp_le _ _
      _ ≤ ((2 * Real.pi * ‖w‖ * C₀ + 2 * Real.pi * ‖diffLin B hX j w‖) * M) * (C * M) :=
          mul_le_mul hbd1 (hv u) (norm_nonneg _) (by positivity)
      _ = ((2 * Real.pi * ‖w‖ * C₀ + 2 * Real.pi * ‖diffLin B hX j w‖) * C) * M ^ 2 := by ring
  have hsq : ‖(nessBsOp (ε / 2 - 1) (∂_{w} u)).toLp 2 volume‖ ^ 2 ≤ (Real.sqrt K * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK, hnorm_sq, hsplit]
    have := add_le_add ht1 ht2
    linarith
  nlinarith [norm_nonneg ((nessBsOp (ε / 2 - 1) (∂_{w} u)).toLp 2 volume),
    mul_nonneg (Real.sqrt_nonneg K) hM]

private lemma hasDirGain_diffLin (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (j : κ ⊕ Bool) {v : EuclideanSpace ℝ ι} (hv : HasDirGain B hA₀ hX v) :
    HasDirGain B hA₀ hX (diffLin B hX j v) := by
  rcases hv with ⟨ε, hε, hε1, C, hC, hbv⟩
  rcases hasDirGain_diffLin_fixed B hA₀ hX j hC hbv with ⟨C', hC', hbw⟩
  exact ⟨ε / 2, half_pos hε, by linarith, C', hC', hbw⟩

private lemma intermediate_diffOp_gain (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {v : EuclideanSpace ℝ ι} {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hv : ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume‖ ≤
        C * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : κ ⊕ Bool) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)),
      ‖(diffOp B hX j (nessBsOp (ε / 2 - 1) (∂_{v} u))).toLp 2 volume‖ ≤
        K * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) := by
  set σ := ε / 2 - 1
  set C₀ := Real.sqrt (1 + B.γTilde)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  have hcl : ∀ j : κ ⊕ Bool, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp σ (∂_{diffLin B hX j v} u)).toLp 2 volume‖ ≤
        Cj * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) := fun j ↦
    hasDirGain_diffLin_fixed B hA₀ hX j hC hv
  choose Cj hCj_nonneg hCj using hcl
  set Btot : ℝ :=
    2 * Real.pi * ‖v‖ * C +
    (∑ j : κ ⊕ Bool, Cj j ^ 2) +
    (∑ j : κ ⊕ Bool, 2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀) +
    2 * B.γTilde * |σ| * C ^ 2 +
    4 * Real.pi * ‖driftLin B hA₀ v‖ * C +
    B.γTilde * C ^ 2
  have hBtot : 0 ≤ Btot := by
    have h1 : 0 ≤ ∑ j : κ ⊕ Bool, Cj j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ j : κ ⊕ Bool, 2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀ :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    have hγ := B.γTilde_pos.le
    positivity
  refine ⟨Real.sqrt ((4 / 3 : ℝ) * Btot), Real.sqrt_nonneg _, fun j₀ u ↦ ?_⟩
  set M := ‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set z := nessBsOp σ (∂_{v} u)
  have hσ_le : σ ≤ ε - 1 := by dsimp only [σ]; linarith
  have hz_le : ‖z.toLp 2 volume‖ ≤ C * M :=
    (norm_nessBsOp_mono hσ_le (∂_{v} u)).trans (hv u)
  have hE := base_energy_identity B hA₀ hX z
  have hPz : fpOp B hA₀ hX z =
      nessBsOp σ (∂_{v} (fpOp B hA₀ hX u)) +
      (∑ j : κ ⊕ Bool,
        (diffOp B hX j (nessBsOp σ (∂_{diffLin B hX j v} u)) +
          nessBsOp σ (∂_{diffLin B hX j v} (diffOp B hX j u)))) -
      (B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) z - nessBsOp σ (linVecFieldOp (bdryProjOp B) (∂_{v} u))) +
      (2 : ℂ) • nessBsOp σ (∂_{driftLin B hA₀ v} u) := by
    have hcomm := fpOp_nessBsOp_lineDerivOp_comm B hA₀ hX σ v u
    rw [eq_add_of_sub_eq hcomm]
    abel
  have hterm1 :
      (inner ℂ (z.toLp 2 volume) ((nessBsOp σ (∂_{v} (fpOp B hA₀ hX u))).toLp 2 volume)).re ≤
        (2 * Real.pi * ‖v‖ * C) * M ^ 2 := by
    have hrew : inner ℂ (z.toLp 2 volume) ((nessBsOp σ (∂_{v} (fpOp B hA₀ hX u))).toLp 2 volume) =
        -inner ℂ ((nessBsOp (-1) (∂_{v} (nessBsOp (ε - 1) (∂_{v} u)))).toLp 2 volume)
          ((fpOp B hA₀ hX u).toLp 2 volume) := by
      rw [inner_nessBsOp_right, inner_lineDerivOp_right]
      congr 2
      simp only [z, nessBsOp_nessBsOp, lineDerivOp_nessBsOp_comm]
      have hexp : σ + σ = (-1 : ℝ) + (ε - 1) := by dsimp only [σ]; ring
      rw [hexp]
    rw [hrew, Complex.neg_re]
    have hbd : ‖(nessBsOp (-1) (∂_{v} (nessBsOp (ε - 1) (∂_{v} u)))).toLp 2 volume‖ ≤
        (2 * Real.pi * ‖v‖) * (C * M) :=
      (norm_nessBsOp_neg_one_lineDerivOp_le v _).trans
        (mul_le_mul_of_nonneg_left (hv u) (by positivity))
    calc -(inner ℂ ((nessBsOp (-1) (∂_{v} (nessBsOp (ε - 1) (∂_{v} u)))).toLp 2 volume)
            ((fpOp B hA₀ hX u).toLp 2 volume)).re
        ≤ |(inner ℂ _ _).re| := neg_le_abs _
      _ ≤ ‖(nessBsOp (-1) (∂_{v} (nessBsOp (ε - 1) (∂_{v} u)))).toLp 2 volume‖ *
            ‖(fpOp B hA₀ hX u).toLp 2 volume‖ := schwartz_abs_re_inner_toLp_le _ _
      _ ≤ ((2 * Real.pi * ‖v‖) * (C * M)) * M :=
          mul_le_mul hbd (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi * ‖v‖ * C) * M ^ 2 := by ring
  have hterm2 : ∀ j : κ ⊕ Bool,
      (inner ℂ (z.toLp 2 volume)
          ((diffOp B hX j (nessBsOp σ (∂_{diffLin B hX j v} u))).toLp 2 volume)).re ≤
        (1 / 4 : ℝ) * ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2 + (Cj j ^ 2) * M ^ 2 := fun j ↦ by
    rw [inner_diffOp_right, Complex.neg_re]
    have hcs : -(inner ℂ ((diffOp B hX j z).toLp 2 volume)
        ((nessBsOp σ (∂_{diffLin B hX j v} u)).toLp 2 volume)).re ≤
        ‖(diffOp B hX j z).toLp 2 volume‖ *
          ‖(nessBsOp σ (∂_{diffLin B hX j v} u)).toLp 2 volume‖ :=
      (neg_le_abs _).trans (schwartz_abs_re_inner_toLp_le _ _)
    have hbd := hCj j u
    have hyoung : ‖(diffOp B hX j z).toLp 2 volume‖ *
        ‖(nessBsOp σ (∂_{diffLin B hX j v} u)).toLp 2 volume‖ ≤
        (1 / 4 : ℝ) * ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2 +
          ‖(nessBsOp σ (∂_{diffLin B hX j v} u)).toLp 2 volume‖ ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖(diffOp B hX j z).toLp 2 volume‖ -
        ‖(nessBsOp σ (∂_{diffLin B hX j v} u)).toLp 2 volume‖)]
    have hsq : ‖(nessBsOp σ (∂_{diffLin B hX j v} u)).toLp 2 volume‖ ^ 2 ≤ (Cj j * M) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    nlinarith [mul_pow (Cj j) M 2]
  have hterm3 : ∀ j : κ ⊕ Bool,
      (inner ℂ (z.toLp 2 volume)
          ((nessBsOp σ (∂_{diffLin B hX j v} (diffOp B hX j u))).toLp 2 volume)).re ≤
        (2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀) * M ^ 2 := fun j ↦ by
    have hrew : inner ℂ (z.toLp 2 volume)
        ((nessBsOp σ (∂_{diffLin B hX j v} (diffOp B hX j u))).toLp 2 volume) =
        -inner ℂ ((nessBsOp (-1) (∂_{diffLin B hX j v} (nessBsOp (ε - 1) (∂_{v} u)))).toLp 2 volume)
          ((diffOp B hX j u).toLp 2 volume) := by
      rw [inner_nessBsOp_right, inner_lineDerivOp_right]
      congr 2
      simp only [z, nessBsOp_nessBsOp, lineDerivOp_nessBsOp_comm]
      have hexp : σ + σ = (-1 : ℝ) + (ε - 1) := by dsimp only [σ]; ring
      rw [hexp]
    rw [hrew, Complex.neg_re]
    have hbd1 : ‖(nessBsOp (-1) (∂_{diffLin B hX j v} (nessBsOp (ε - 1) (∂_{v} u)))).toLp 2 volume‖
        ≤ (2 * Real.pi * ‖diffLin B hX j v‖) * (C * M) :=
      (norm_nessBsOp_neg_one_lineDerivOp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hv u) (by positivity))
    calc -(inner ℂ _ _).re ≤ |(inner ℂ _ _).re| := neg_le_abs _
      _ ≤ ‖(nessBsOp (-1) (∂_{diffLin B hX j v} (nessBsOp (ε - 1) (∂_{v} u)))).toLp 2 volume‖ *
            ‖(diffOp B hX j u).toLp 2 volume‖ := schwartz_abs_re_inner_toLp_le _ _
      _ ≤ ((2 * Real.pi * ‖diffLin B hX j v‖) * (C * M)) * (C₀ * M) :=
          mul_le_mul hbd1 (diffOp_l2_bound B hA₀ hX j u) (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀) * M ^ 2 := by ring
  have hterm4 : -(inner ℂ (z.toLp 2 volume)
        (((B.γTilde : ℂ) • (linVecFieldOp (bdryProjOp B) z -
          nessBsOp σ (linVecFieldOp (bdryProjOp B) (∂_{v} u)))).toLp 2 volume)).re ≤
      (2 * B.γTilde * |σ| * C ^ 2) * M ^ 2 := by
    rw [schwartz_toLp_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hcm := norm_nessBsOp_comm_bdryProjOp_le B 0 σ (∂_{v} u)
    rw [nessBsOp_zero, zero_add] at hcm
    have hbd : ‖(linVecFieldOp (bdryProjOp B) z -
        nessBsOp σ (linVecFieldOp (bdryProjOp B) (∂_{v} u))).toLp 2 volume‖ ≤
        (2 * |σ|) * (C * M) :=
      hcm.trans (mul_le_mul_of_nonneg_left hz_le (by positivity))
    have hγ := B.γTilde_pos.le
    calc -(B.γTilde * (inner ℂ (z.toLp 2 volume) _).re)
        = B.γTilde * -(inner ℂ (z.toLp 2 volume) _).re := by ring
      _ ≤ B.γTilde * |(inner ℂ (z.toLp 2 volume) _).re| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hγ
      _ ≤ B.γTilde * (‖z.toLp 2 volume‖ * ‖(linVecFieldOp (bdryProjOp B) z -
            nessBsOp σ (linVecFieldOp (bdryProjOp B) (∂_{v} u))).toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left (schwartz_abs_re_inner_toLp_le _ _) hγ
      _ ≤ B.γTilde * ((C * M) * ((2 * |σ|) * (C * M))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hz_le hbd (norm_nonneg _) (by positivity)) hγ
      _ = (2 * B.γTilde * |σ| * C ^ 2) * M ^ 2 := by ring
  have hterm5 :
      (inner ℂ (z.toLp 2 volume)
          (((2 : ℂ) • nessBsOp σ (∂_{driftLin B hA₀ v} u)).toLp 2 volume)).re ≤
        (4 * Real.pi * ‖driftLin B hA₀ v‖ * C) * M ^ 2 := by
    rw [schwartz_toLp_smul, inner_smul_right, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    have hrew : inner ℂ (z.toLp 2 volume) ((nessBsOp σ (∂_{driftLin B hA₀ v} u)).toLp 2 volume) =
        inner ℂ ((nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume)
          ((nessBsOp (-1) (∂_{driftLin B hA₀ v} u)).toLp 2 volume) := by
      rw [inner_nessBsOp_right, nessBsOp_nessBsOp, inner_nessBsOp_right, nessBsOp_nessBsOp]
      have hexp1 : σ + σ = (-1 : ℝ) + (ε - 1) := by dsimp only [σ]; ring
      rw [hexp1]
    rw [hrew]
    have hbd2 : ‖(nessBsOp (-1) (∂_{driftLin B hA₀ v} u)).toLp 2 volume‖ ≤
        (2 * Real.pi * ‖driftLin B hA₀ v‖) * M :=
      (norm_nessBsOp_neg_one_lineDerivOp_le _ u).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
    calc 2 * (inner ℂ ((nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume)
            ((nessBsOp (-1) (∂_{driftLin B hA₀ v} u)).toLp 2 volume)).re
        ≤ 2 * (‖(nessBsOp (ε - 1) (∂_{v} u)).toLp 2 volume‖ *
            ‖(nessBsOp (-1) (∂_{driftLin B hA₀ v} u)).toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left (schwartz_re_inner_toLp_le _ _) zero_le_two
      _ ≤ 2 * ((C * M) * ((2 * Real.pi * ‖driftLin B hA₀ v‖) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hv u) hbd2 (norm_nonneg _) (by positivity))
            zero_le_two
      _ = (4 * Real.pi * ‖driftLin B hA₀ v‖ * C) * M ^ 2 := by ring
  have hre_Pz : (inner ℂ (z.toLp 2 volume) ((fpOp B hA₀ hX z).toLp 2 volume)).re ≤
      (1 / 4 : ℝ) * (∑ j : κ ⊕ Bool, ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2) +
      (2 * Real.pi * ‖v‖ * C +
        (∑ j : κ ⊕ Bool, Cj j ^ 2) +
        (∑ j : κ ⊕ Bool, 2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀) +
        2 * B.γTilde * |σ| * C ^ 2 +
        4 * Real.pi * ‖driftLin B hA₀ v‖ * C) * M ^ 2 := by
    rw [hPz, schwartz_toLp_add, schwartz_toLp_sub, schwartz_toLp_add, schwartz_toLp_sum,
      inner_add_right, inner_sub_right, inner_add_right, inner_sum]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_sum]
    have hsum_bd :
        (∑ j : κ ⊕ Bool, (inner ℂ (z.toLp 2 volume)
          ((diffOp B hX j (nessBsOp σ (∂_{diffLin B hX j v} u)) +
            nessBsOp σ (∂_{diffLin B hX j v} (diffOp B hX j u))).toLp 2 volume)).re) ≤
        (1 / 4 : ℝ) * (∑ j : κ ⊕ Bool, ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2) +
        (∑ j : κ ⊕ Bool, Cj j ^ 2) * M ^ 2 +
        (∑ j : κ ⊕ Bool, 2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀) * M ^ 2 := by
      have hterm_j : ∀ j : κ ⊕ Bool,
          (inner ℂ (z.toLp 2 volume)
            ((diffOp B hX j (nessBsOp σ (∂_{diffLin B hX j v} u)) +
              nessBsOp σ (∂_{diffLin B hX j v} (diffOp B hX j u))).toLp 2 volume)).re ≤
          (1 / 4 : ℝ) * ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2 + (Cj j ^ 2) * M ^ 2 +
            (2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀) * M ^ 2 := fun j ↦ by
        rw [schwartz_toLp_add, inner_add_right, Complex.add_re]
        linarith [hterm2 j, hterm3 j]
      calc ∑ j : κ ⊕ Bool, _ ≤ ∑ j : κ ⊕ Bool,
            ((1 / 4 : ℝ) * ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2 + (Cj j ^ 2) * M ^ 2 +
              (2 * Real.pi * ‖diffLin B hX j v‖ * C * C₀) * M ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm_j j
        _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    linarith
  have hz_sq : B.γTilde * ‖z.toLp 2 volume‖ ^ 2 ≤ (B.γTilde * C ^ 2) * M ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hz_le 2
    rw [mul_pow] at this
    nlinarith [B.γTilde_pos]
  have htot : (3 / 4 : ℝ) * (∑ j : κ ⊕ Bool, ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2) ≤
      Btot * M ^ 2 := by
    linarith
  have hj₀ : ‖(diffOp B hX j₀ z).toLp 2 volume‖ ^ 2 ≤
      ∑ j : κ ⊕ Bool, ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖(diffOp B hX j z).toLp 2 volume‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  have hsq : ‖(diffOp B hX j₀ z).toLp 2 volume‖ ^ 2 ≤
      (Real.sqrt ((4 / 3 : ℝ) * Btot) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [norm_nonneg ((diffOp B hX j₀ z).toLp 2 volume),
    mul_nonneg (Real.sqrt_nonneg ((4 / 3 : ℝ) * Btot)) hM]

private lemma hasDirGain_driftLin_partA (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {v : EuclideanSpace ℝ ι} {ε C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hz_le : ‖(nessBsOp (ε / 2 - 1) (∂_{v} u)).toLp 2 volume‖ ≤
      C * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖))
    (hKz : ∀ j : κ ⊕ Bool,
      ‖(diffOp B hX j (nessBsOp (ε / 2 - 1) (∂_{v} u))).toLp 2 volume‖ ≤
        K * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖)) :
    ‖inner ℂ ((nessBsOp (ε / 2 - 2) (∂_{driftLin B hA₀ v} u)).toLp 2 volume)
      ((∂_{v} ((2 : ℂ) • driftOp B hA₀ u)).toLp 2 volume)‖ ≤
      (2 * Real.pi * ‖driftLin B hA₀ v‖ * C + 4 * B.γTilde * Real.pi * ‖driftLin B hA₀ v‖ * C +
        ∑ j : κ ⊕ Bool,
          (2 * Real.pi * ‖driftLin B hA₀ v‖ * K +
            2 * Real.pi * ‖diffLin B hX j (driftLin B hA₀ v)‖ * C) *
            Real.sqrt (1 + B.γTilde)) *
        (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) ^ 2 := by
  set w := driftLin B hA₀ v
  set C₀ := Real.sqrt (1 + B.γTilde)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  set M := ‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set z := nessBsOp (ε / 2 - 1) (∂_{v} u)
  set q := nessBsOp (ε / 2 - 2) (∂_{w} u)
  have hdvq : ∂_{v} q = nessBsOp (-1) (∂_{w} z) := by
    simp only [q, z, lineDerivOp_nessBsOp_comm, lineDerivOp_comm v w u, nessBsOp_nessBsOp]
    have hexp : (-1 : ℝ) + (ε / 2 - 1) = ε / 2 - 2 := by ring
    rw [hexp]
  have hdvq_norm : ‖(∂_{v} q).toLp 2 volume‖ ≤ (2 * Real.pi * ‖w‖ * C) * M := by
    rw [hdvq]
    have hmul : 2 * Real.pi * ‖w‖ * ‖z.toLp 2 volume‖ ≤ 2 * Real.pi * ‖w‖ * (C * M) :=
      mul_le_mul_of_nonneg_left hz_le (by positivity)
    exact (norm_nessBsOp_neg_one_lineDerivOp_le w z).trans (by linarith)
  rw [inner_lineDerivOp_right, norm_neg]
  have h2W : (2 : ℂ) • driftOp B hA₀ u =
      -fpOp B hA₀ hX u - (∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j u)) -
        (2 * B.γTilde : ℂ) • u := by
    rw [fpOp_eq_neg_sum_sub]
    abel
  rw [h2W, schwartz_toLp_sub, schwartz_toLp_sub, schwartz_toLp_neg, schwartz_toLp_sum,
    schwartz_toLp_smul, inner_sub_right, inner_sub_right, inner_neg_right, inner_sum,
    inner_smul_right]
  have hsum_bd : ‖∑ j : κ ⊕ Bool,
      inner ℂ ((∂_{v} q).toLp 2 volume) ((diffOp B hX j (diffOp B hX j u)).toLp 2 volume)‖ ≤
      (∑ j : κ ⊕ Bool,
        (2 * Real.pi * ‖w‖ * K + 2 * Real.pi * ‖diffLin B hX j w‖ * C) * C₀) * M ^ 2 := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [inner_diffOp_right, norm_neg]
    have hcomm : diffOp B hX j (∂_{v} q) =
        nessBsOp (-1) (∂_{w} (diffOp B hX j z)) -
        nessBsOp (-1) (∂_{diffLin B hX j w} z) := by
      have hc : diffOp B hX j (∂_{w} z) =
          ∂_{w} (diffOp B hX j z) - ∂_{diffLin B hX j w} z := by
        rw [← lineDerivOp_diffOp_comm B hX j w z]
        abel
      rw [hdvq, diffOp_nessBsOp_comm, hc, nessBsOp_sub]
    have hbd1 : ‖(diffOp B hX j (∂_{v} q)).toLp 2 volume‖ ≤
        (2 * Real.pi * ‖w‖ * K + 2 * Real.pi * ‖diffLin B hX j w‖ * C) * M := by
      rw [hcomm, schwartz_toLp_sub]
      have hs1 : ‖(nessBsOp (-1) (∂_{w} (diffOp B hX j z))).toLp 2 volume‖ ≤
          (2 * Real.pi * ‖w‖) * (K * M) :=
        (norm_nessBsOp_neg_one_lineDerivOp_le w _).trans
          (mul_le_mul_of_nonneg_left (hKz j) (by positivity))
      have hs2 : ‖(nessBsOp (-1) (∂_{diffLin B hX j w} z)).toLp 2 volume‖ ≤
          (2 * Real.pi * ‖diffLin B hX j w‖) * (C * M) :=
        (norm_nessBsOp_neg_one_lineDerivOp_le _ z).trans
          (mul_le_mul_of_nonneg_left hz_le (by positivity))
      calc ‖(nessBsOp (-1) (∂_{w} (diffOp B hX j z))).toLp 2 volume -
              (nessBsOp (-1) (∂_{diffLin B hX j w} z)).toLp 2 volume‖
          ≤ ‖(nessBsOp (-1) (∂_{w} (diffOp B hX j z))).toLp 2 volume‖ +
              ‖(nessBsOp (-1) (∂_{diffLin B hX j w} z)).toLp 2 volume‖ := norm_sub_le _ _
        _ ≤ (2 * Real.pi * ‖w‖) * (K * M) + (2 * Real.pi * ‖diffLin B hX j w‖) * (C * M) :=
            add_le_add hs1 hs2
        _ = (2 * Real.pi * ‖w‖ * K + 2 * Real.pi * ‖diffLin B hX j w‖ * C) * M := by ring
    calc ‖inner ℂ ((diffOp B hX j (∂_{v} q)).toLp 2 volume) ((diffOp B hX j u).toLp 2 volume)‖
        ≤ ‖(diffOp B hX j (∂_{v} q)).toLp 2 volume‖ * ‖(diffOp B hX j u).toLp 2 volume‖ :=
          norm_inner_le_norm _ _
      _ ≤ ((2 * Real.pi * ‖w‖ * K + 2 * Real.pi * ‖diffLin B hX j w‖ * C) * M) * (C₀ * M) :=
          mul_le_mul hbd1 (diffOp_l2_bound B hA₀ hX j u) (norm_nonneg _) (by positivity)
      _ = (2 * Real.pi * ‖w‖ * K + 2 * Real.pi * ‖diffLin B hX j w‖ * C) * C₀ * M ^ 2 := by ring
  have h1 : ‖-inner ℂ ((∂_{v} q).toLp 2 volume) ((fpOp B hA₀ hX u).toLp 2 volume)‖ ≤
      (2 * Real.pi * ‖w‖ * C) * M ^ 2 := by
    rw [norm_neg]
    calc ‖inner ℂ ((∂_{v} q).toLp 2 volume) ((fpOp B hA₀ hX u).toLp 2 volume)‖
        ≤ ‖(∂_{v} q).toLp 2 volume‖ * ‖(fpOp B hA₀ hX u).toLp 2 volume‖ :=
          norm_inner_le_norm _ _
      _ ≤ ((2 * Real.pi * ‖w‖ * C) * M) * M :=
          mul_le_mul hdvq_norm (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
            (by positivity)
      _ = (2 * Real.pi * ‖w‖ * C) * M ^ 2 := by ring
  have h3 : ‖(2 * B.γTilde : ℂ) * inner ℂ ((∂_{v} q).toLp 2 volume) (u.toLp 2 volume)‖ ≤
      (4 * B.γTilde * Real.pi * ‖w‖ * C) * M ^ 2 := by
    rw [norm_mul, show (2 * B.γTilde : ℂ) = ((2 * B.γTilde : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [B.γTilde_pos])]
    calc (2 * B.γTilde) * ‖inner ℂ ((∂_{v} q).toLp 2 volume) (u.toLp 2 volume)‖
        ≤ (2 * B.γTilde) * (‖(∂_{v} q).toLp 2 volume‖ * ‖u.toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by linarith [B.γTilde_pos])
      _ ≤ (2 * B.γTilde) * (((2 * Real.pi * ‖w‖ * C) * M) * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hdvq_norm (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
              (by positivity)) (by linarith [B.γTilde_pos])
      _ = (4 * B.γTilde * Real.pi * ‖w‖ * C) * M ^ 2 := by ring
  have htri := (norm_sub_le
      (-inner ℂ ((∂_{v} q).toLp 2 volume) ((fpOp B hA₀ hX u).toLp 2 volume) -
        ∑ j : κ ⊕ Bool,
          inner ℂ ((∂_{v} q).toLp 2 volume)
            ((diffOp B hX j (diffOp B hX j u)).toLp 2 volume))
      ((2 * B.γTilde : ℂ) * inner ℂ ((∂_{v} q).toLp 2 volume) (u.toLp 2 volume))).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

private lemma hasDirGain_driftLin_partB (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {v : EuclideanSpace ℝ ι} {ε C KA : ℝ}
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hz_le : ‖(nessBsOp (ε / 2 - 1) (∂_{v} u)).toLp 2 volume‖ ≤
      C * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖))
    (hIA : ‖inner ℂ ((nessBsOp (ε / 2 - 2) (∂_{driftLin B hA₀ v} u)).toLp 2 volume)
        ((∂_{v} ((2 : ℂ) • driftOp B hA₀ u)).toLp 2 volume)‖ ≤
      KA * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) ^ 2) :
    -(inner ℂ ((nessBsOp (ε / 2 - 2) (∂_{driftLin B hA₀ v} u)).toLp 2 volume)
      (((2 : ℂ) • driftOp B hA₀ (∂_{v} u)).toLp 2 volume)).re ≤
      (KA + 2 * B.γTilde * |ε / 2 - 2| * (2 * Real.pi * ‖driftLin B hA₀ v‖) * C +
        4 * Real.pi * ‖driftLin B hA₀ (driftLin B hA₀ v)‖ * C +
        4 * B.γTilde * Real.pi * ‖driftLin B hA₀ v‖ * C) *
        (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) ^ 2 := by
  set w := driftLin B hA₀ v
  set σ := ε / 2 - 1
  set M := ‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set z := nessBsOp σ (∂_{v} u)
  set q := nessBsOp (ε / 2 - 2) (∂_{w} u)
  have hibp : -inner ℂ (q.toLp 2 volume) (((2 : ℂ) • driftOp B hA₀ (∂_{v} u)).toLp 2 volume) =
      inner ℂ (((2 : ℂ) • driftOp B hA₀ q).toLp 2 volume) ((∂_{v} u).toLp 2 volume) +
      (2 * B.γTilde : ℂ) * inner ℂ (q.toLp 2 volume) ((∂_{v} u).toLp 2 volume) := by
    rw [schwartz_toLp_smul, schwartz_toLp_smul, inner_smul_right, inner_smul_left,
      inner_driftOp_right]
    simp only [map_ofNat]
    ring
  have h2Wq : (2 : ℂ) • driftOp B hA₀ q =
      nessBsOp (ε / 2 - 2) (∂_{w} ((2 : ℂ) • driftOp B hA₀ u)) +
      (B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) q -
          nessBsOp (ε / 2 - 2) (linVecFieldOp (bdryProjOp B) (∂_{w} u))) -
      (2 : ℂ) • nessBsOp (ε / 2 - 2) (∂_{driftLin B hA₀ w} u) := by
    have hdb := driftOp_nessBsOp_comm B hA₀ (ε / 2 - 2) (∂_{w} u)
    have hdl : driftOp B hA₀ (∂_{w} u) = ∂_{w} (driftOp B hA₀ u) - ∂_{driftLin B hA₀ w} u := by
      rw [← lineDerivOp_driftOp_comm B hA₀ w u]
      abel
    have hcomb : driftOp B hA₀ q =
        nessBsOp (ε / 2 - 2) (∂_{w} (driftOp B hA₀ u)) +
        ((B.γTilde / 2 : ℝ) : ℂ) •
          (linVecFieldOp (bdryProjOp B) q -
            nessBsOp (ε / 2 - 2) (linVecFieldOp (bdryProjOp B) (∂_{w} u))) -
        nessBsOp (ε / 2 - 2) (∂_{driftLin B hA₀ w} u) := by
      calc driftOp B hA₀ q
          = (driftOp B hA₀ q - nessBsOp (ε / 2 - 2) (driftOp B hA₀ (∂_{w} u))) +
            nessBsOp (ε / 2 - 2) (driftOp B hA₀ (∂_{w} u)) := by abel
        _ = _ := by rw [hdb, hdl, nessBsOp_sub]; abel
    rw [hcomb, smul_sub, smul_add, smul_smul,
      show (2 : ℂ) * ((B.γTilde / 2 : ℝ) : ℂ) = (B.γTilde : ℂ) by push_cast; ring,
      ← nessBsOp_smul, ← lineDerivOp_smul]
  have hB1 :
      (inner ℂ ((nessBsOp (ε / 2 - 2) (∂_{w} ((2 : ℂ) • driftOp B hA₀ u))).toLp 2 volume)
        ((∂_{v} u).toLp 2 volume)).re ≤ KA * M ^ 2 := by
    have hrew :
        inner ℂ ((nessBsOp (ε / 2 - 2) (∂_{w} ((2 : ℂ) • driftOp B hA₀ u))).toLp 2 volume)
          ((∂_{v} u).toLp 2 volume) =
        conj (inner ℂ (q.toLp 2 volume) ((∂_{v} ((2 : ℂ) • driftOp B hA₀ u)).toLp 2 volume)) := by
      rw [← inner_nessBsOp_right, inner_conj_symm]
      set f := (2 : ℂ) • driftOp B hA₀ u
      have hswap : ∀ (a : EuclideanSpace ℝ ι) (g h : 𝓢(EuclideanSpace ℝ ι, ℂ)),
          inner ℂ ((∂_{a} g).toLp 2 volume) (h.toLp 2 volume) =
            -inner ℂ (g.toLp 2 volume) ((∂_{a} h).toLp 2 volume) := fun a g h ↦ by
        calc inner ℂ ((∂_{a} g).toLp 2 volume) (h.toLp 2 volume)
            = conj (inner ℂ (h.toLp 2 volume) ((∂_{a} g).toLp 2 volume)) :=
              (inner_conj_symm _ _).symm
          _ = conj (-inner ℂ ((∂_{a} h).toLp 2 volume) (g.toLp 2 volume)) := by
              rw [inner_lineDerivOp_right]
          _ = -inner ℂ (g.toLp 2 volume) ((∂_{a} h).toLp 2 volume) := by
              rw [map_neg, inner_conj_symm]
      rw [hswap w f (nessBsOp (ε / 2 - 2) (∂_{v} u)), lineDerivOp_nessBsOp_comm,
        lineDerivOp_comm w v u, ← lineDerivOp_nessBsOp_comm, inner_lineDerivOp_right, neg_neg]
    rw [hrew, Complex.conj_re]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hIA)
  have hB2 : (inner ℂ (((B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) q -
          nessBsOp (ε / 2 - 2) (linVecFieldOp (bdryProjOp B) (∂_{w} u)))).toLp 2 volume)
      ((∂_{v} u).toLp 2 volume)).re ≤
      (2 * B.γTilde * |ε / 2 - 2| * (2 * Real.pi * ‖w‖) * C) * M ^ 2 := by
    rw [schwartz_toLp_smul, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hshift : inner ℂ ((linVecFieldOp (bdryProjOp B) q -
          nessBsOp (ε / 2 - 2) (linVecFieldOp (bdryProjOp B) (∂_{w} u))).toLp 2 volume)
        ((∂_{v} u).toLp 2 volume) =
        inner ℂ ((nessBsOp (1 - ε / 2) (linVecFieldOp (bdryProjOp B) q -
          nessBsOp (ε / 2 - 2) (linVecFieldOp (bdryProjOp B) (∂_{w} u)))).toLp 2 volume)
        (z.toLp 2 volume) := by
      rw [inner_nessBsOp_right, nessBsOp_nessBsOp]
      have hexp : σ + (1 - ε / 2) = 0 := by dsimp only [σ]; ring
      rw [hexp, nessBsOp_zero]
    rw [hshift]
    have hcm := norm_nessBsOp_comm_bdryProjOp_le B (1 - ε / 2) (ε / 2 - 2) (∂_{w} u)
    have hexp : (1 - ε / 2) + (ε / 2 - 2) = -1 := by ring
    rw [hexp] at hcm
    have hbd : ‖(nessBsOp (1 - ε / 2) (linVecFieldOp (bdryProjOp B) q -
          nessBsOp (ε / 2 - 2) (linVecFieldOp (bdryProjOp B) (∂_{w} u)))).toLp 2 volume‖ ≤
        2 * |ε / 2 - 2| * ((2 * Real.pi * ‖w‖) * M) :=
      hcm.trans (mul_le_mul_of_nonneg_left
        ((norm_nessBsOp_neg_one_lineDerivOp_le w u).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)))
        (by positivity))
    have hγ := B.γTilde_pos.le
    calc B.γTilde * (inner ℂ _ (z.toLp 2 volume)).re
        ≤ B.γTilde * (‖(nessBsOp (1 - ε / 2) (linVecFieldOp (bdryProjOp B) q -
            nessBsOp (ε / 2 - 2) (linVecFieldOp (bdryProjOp B) (∂_{w} u)))).toLp 2 volume‖ *
            ‖z.toLp 2 volume‖) := mul_le_mul_of_nonneg_left (schwartz_re_inner_toLp_le _ _) hγ
      _ ≤ B.γTilde * ((2 * |ε / 2 - 2| * ((2 * Real.pi * ‖w‖) * M)) * (C * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hbd hz_le (norm_nonneg _) (by positivity)) hγ
      _ = (2 * B.γTilde * |ε / 2 - 2| * (2 * Real.pi * ‖w‖) * C) * M ^ 2 := by ring
  have hB3 : -(inner ℂ (((2 : ℂ) • nessBsOp (ε / 2 - 2) (∂_{driftLin B hA₀ w} u)).toLp 2 volume)
      ((∂_{v} u).toLp 2 volume)).re ≤ (4 * Real.pi * ‖driftLin B hA₀ w‖ * C) * M ^ 2 := by
    rw [schwartz_toLp_smul, inner_smul_left, map_ofNat, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    have hshift : inner ℂ ((nessBsOp (ε / 2 - 2) (∂_{driftLin B hA₀ w} u)).toLp 2 volume)
        ((∂_{v} u).toLp 2 volume) =
        inner ℂ ((nessBsOp (-1) (∂_{driftLin B hA₀ w} u)).toLp 2 volume) (z.toLp 2 volume) := by
      rw [inner_nessBsOp_right, nessBsOp_nessBsOp]
      have hexp : σ + (-1 : ℝ) = ε / 2 - 2 := by dsimp only [σ]; ring
      rw [hexp]
    rw [hshift]
    have hbd : ‖(nessBsOp (-1) (∂_{driftLin B hA₀ w} u)).toLp 2 volume‖ ≤
        (2 * Real.pi * ‖driftLin B hA₀ w‖) * M :=
      (norm_nessBsOp_neg_one_lineDerivOp_le _ u).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
    calc -(2 * (inner ℂ ((nessBsOp (-1) (∂_{driftLin B hA₀ w} u)).toLp 2 volume)
            (z.toLp 2 volume)).re)
        = 2 * -(inner ℂ _ _).re := by ring
      _ ≤ 2 * |(inner ℂ _ _).re| := mul_le_mul_of_nonneg_left (neg_le_abs _) zero_le_two
      _ ≤ 2 * (‖(nessBsOp (-1) (∂_{driftLin B hA₀ w} u)).toLp 2 volume‖ * ‖z.toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left (schwartz_abs_re_inner_toLp_le _ _) zero_le_two
      _ ≤ 2 * (((2 * Real.pi * ‖driftLin B hA₀ w‖) * M) * (C * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hbd hz_le (norm_nonneg _) (by positivity))
            zero_le_two
      _ = (4 * Real.pi * ‖driftLin B hA₀ w‖ * C) * M ^ 2 := by ring
  have hB4 : ((2 * B.γTilde : ℂ) * inner ℂ (q.toLp 2 volume) ((∂_{v} u).toLp 2 volume)).re ≤
      (4 * B.γTilde * Real.pi * ‖w‖ * C) * M ^ 2 := by
    rw [show (2 * B.γTilde : ℂ) = ((2 * B.γTilde : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hshift : inner ℂ (q.toLp 2 volume) ((∂_{v} u).toLp 2 volume) =
        inner ℂ ((nessBsOp (-1) (∂_{w} u)).toLp 2 volume) (z.toLp 2 volume) := by
      rw [inner_nessBsOp_right, nessBsOp_nessBsOp]
      have hexp : σ + (-1 : ℝ) = ε / 2 - 2 := by dsimp only [σ]; ring
      rw [hexp]
    rw [hshift]
    have hbd : ‖(nessBsOp (-1) (∂_{w} u)).toLp 2 volume‖ ≤ (2 * Real.pi * ‖w‖) * M :=
      (norm_nessBsOp_neg_one_lineDerivOp_le w u).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
    calc (2 * B.γTilde) * (inner ℂ ((nessBsOp (-1) (∂_{w} u)).toLp 2 volume) (z.toLp 2 volume)).re
        ≤ (2 * B.γTilde) * (‖(nessBsOp (-1) (∂_{w} u)).toLp 2 volume‖ * ‖z.toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left (schwartz_re_inner_toLp_le _ _) (by linarith [B.γTilde_pos])
      _ ≤ (2 * B.γTilde) * (((2 * Real.pi * ‖w‖) * M) * (C * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hbd hz_le (norm_nonneg _) (by positivity))
            (by linarith [B.γTilde_pos])
      _ = (4 * B.γTilde * Real.pi * ‖w‖ * C) * M ^ 2 := by ring
  rw [← Complex.neg_re, hibp, h2Wq, schwartz_toLp_sub, schwartz_toLp_add, inner_sub_left,
    inner_add_left]
  simp only [Complex.add_re, Complex.sub_re]
  linarith

private lemma hasDirGain_driftLin (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {v : EuclideanSpace ℝ ι} (hv : HasDirGain B hA₀ hX v) :
    HasDirGain B hA₀ hX (driftLin B hA₀ v) := by
  rcases hv with ⟨ε, hε, hε1, C, hC, hbv⟩
  rcases intermediate_diffOp_gain B hA₀ hX hε hC hbv with ⟨K, hK, hKz⟩
  set w := driftLin B hA₀ v
  set C₀ := Real.sqrt (1 + B.γTilde)
  have hC₀ : 0 ≤ C₀ := Real.sqrt_nonneg _
  set KA : ℝ := 2 * Real.pi * ‖w‖ * C + 4 * B.γTilde * Real.pi * ‖w‖ * C +
    ∑ j : κ ⊕ Bool, (2 * Real.pi * ‖w‖ * K + 2 * Real.pi * ‖diffLin B hX j w‖ * C) * C₀
  have hKA : 0 ≤ KA := by
    have hsum : 0 ≤ ∑ j : κ ⊕ Bool,
        (2 * Real.pi * ‖w‖ * K + 2 * Real.pi * ‖diffLin B hX j w‖ * C) * C₀ :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    have hγ := B.γTilde_pos.le
    positivity
  set KB : ℝ := KA +
    2 * B.γTilde * |ε / 2 - 2| * (2 * Real.pi * ‖w‖) * C +
    4 * Real.pi * ‖driftLin B hA₀ w‖ * C +
    4 * B.γTilde * Real.pi * ‖w‖ * C
  have hKB : 0 ≤ KB := by
    have hγ := B.γTilde_pos.le
    positivity
  refine ⟨ε / 4, by linarith, by linarith, Real.sqrt ((KA + KB) / 2), Real.sqrt_nonneg _,
    fun u ↦ ?_⟩
  set M := ‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hz_le : ‖(nessBsOp (ε / 2 - 1) (∂_{v} u)).toLp 2 volume‖ ≤ C * M :=
    (norm_nessBsOp_mono (by linarith : ε / 2 - 1 ≤ ε - 1) (∂_{v} u)).trans (hbv u)
  set q := nessBsOp (ε / 2 - 2) (∂_{w} u)
  have hnorm_sq : 2 * ‖(nessBsOp (ε / 4 - 1) (∂_{w} u)).toLp 2 volume‖ ^ 2 =
      (inner ℂ (q.toLp 2 volume) (((2 : ℂ) • ∂_{w} u).toLp 2 volume)).re := by
    rw [schwartz_toLp_smul, inner_smul_right, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    congr 1
    rw [← schwartz_re_inner_toLp_self, inner_nessBsOp_right, nessBsOp_nessBsOp]
    have hexp : ε / 4 - 1 + (ε / 4 - 1) = ε / 2 - 2 := by ring
    rw [hexp]
  have hw2 : (2 : ℂ) • ∂_{w} u =
      ∂_{v} ((2 : ℂ) • driftOp B hA₀ u) - (2 : ℂ) • driftOp B hA₀ (∂_{v} u) := by
    rw [lineDerivOp_smul, ← smul_sub, lineDerivOp_driftOp_comm]
  have hIA : ‖inner ℂ (q.toLp 2 volume) ((∂_{v} ((2 : ℂ) • driftOp B hA₀ u)).toLp 2 volume)‖ ≤
      KA * M ^ 2 :=
    hasDirGain_driftLin_partA B hA₀ hX hC hK u hz_le (fun j ↦ hKz j u)
  have hIB : -(inner ℂ (q.toLp 2 volume) (((2 : ℂ) • driftOp B hA₀ (∂_{v} u)).toLp 2 volume)).re ≤
      KB * M ^ 2 :=
    hasDirGain_driftLin_partB B hA₀ hX u hz_le hIA
  have hsq : ‖(nessBsOp (ε / 4 - 1) (∂_{w} u)).toLp 2 volume‖ ^ 2 ≤
      (Real.sqrt ((KA + KB) / 2) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsplit : 2 * ‖(nessBsOp (ε / 4 - 1) (∂_{w} u)).toLp 2 volume‖ ^ 2 =
        (inner ℂ (q.toLp 2 volume) ((∂_{v} ((2 : ℂ) • driftOp B hA₀ u)).toLp 2 volume)).re -
        (inner ℂ (q.toLp 2 volume) (((2 : ℂ) • driftOp B hA₀ (∂_{v} u)).toLp 2 volume)).re := by
      rw [hnorm_sq, hw2, schwartz_toLp_sub, inner_sub_right, Complex.sub_re]
    have hIA_re :
        (inner ℂ (q.toLp 2 volume) ((∂_{v} ((2 : ℂ) • driftOp B hA₀ u)).toLp 2 volume)).re ≤
        KA * M ^ 2 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hIA)
    linarith
  nlinarith [norm_nonneg ((nessBsOp (ε / 4 - 1) (∂_{w} u)).toLp 2 volume),
    mul_nonneg (Real.sqrt_nonneg ((KA + KB) / 2)) hM]

private lemma hasDirGain_all (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (v : EuclideanSpace ℝ ι) : HasDirGain B hA₀ hX v := by
  let U : Submodule ℝ (ι → ℝ) :=
    { carrier := {x : ι → ℝ | HasDirGain B hA₀ hX ((EuclideanSpace.equiv ι ℝ).symm x)}
      add_mem' := fun hx hy ↦ by
        simpa [map_add] using hasDirGain_add B hA₀ hX hx hy
      zero_mem' := by
        simpa [map_zero] using hasDirGain_zero B hA₀ hX
      smul_mem' := fun c _ hx ↦ by
        simpa [map_smul] using hasDirGain_smul B hA₀ hX c hx }
  have hsingle : ∀ i : ι,
      (EuclideanSpace.equiv ι ℝ).symm (Pi.single i (1 : ℝ)) =
        EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    ext j
    simp [EuclideanSpace.single]
  have hm : Pi.single B.iMinus (1 : ℝ) ∈ U := by
    change HasDirGain B hA₀ hX ((EuclideanSpace.equiv ι ℝ).symm (Pi.single B.iMinus (1 : ℝ)))
    rw [hsingle]
    exact hasDirGain_iMinus B hA₀ hX
  have hp : Pi.single B.iPlus (1 : ℝ) ∈ U := by
    change HasDirGain B hA₀ hX ((EuclideanSpace.equiv ι ℝ).symm (Pi.single B.iPlus (1 : ℝ)))
    rw [hsingle]
    exact hasDirGain_iPlus B hA₀ hX
  have hU₀ : ∀ x ∈ U, B.A₀ x ∈ U := fun x hx ↦ by
    set w := (EuclideanSpace.equiv ι ℝ).symm x
    have hdw : HasDirGain B hA₀ hX (driftLin B hA₀ w) := hasDirGain_driftLin B hA₀ hX hx
    have hbm : HasDirGain B hA₀ hX
        ((B.γTilde / 2 * w B.iMinus) • EuclideanSpace.single B.iMinus (1 : ℝ)) :=
      hasDirGain_smul B hA₀ hX _ (hasDirGain_iMinus B hA₀ hX)
    have hbp : HasDirGain B hA₀ hX
        ((B.γTilde / 2 * w B.iPlus) • EuclideanSpace.single B.iPlus (1 : ℝ)) :=
      hasDirGain_smul B hA₀ hX _ (hasDirGain_iPlus B hA₀ hX)
    have hneg : HasDirGain B hA₀ hX (-driftLin B hA₀ w) := by
      have h1 := hasDirGain_smul B hA₀ hX (-1) hdw
      rwa [neg_one_smul] at h1
    have heq : (EuclideanSpace.equiv ι ℝ).symm (B.A₀ x) =
        -driftLin B hA₀ w +
          ((B.γTilde / 2 * w B.iMinus) • EuclideanSpace.single B.iMinus (1 : ℝ) +
            (B.γTilde / 2 * w B.iPlus) • EuclideanSpace.single B.iPlus (1 : ℝ)) := by
      have h1 : eucLinOf hA₀ w = (EuclideanSpace.equiv ι ℝ).symm (B.A₀ x) := rfl
      rw [← h1]
      simp only [driftLin_def, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        bdryProjOp_apply, smul_add, mul_smul]
      abel
    change HasDirGain B hA₀ hX ((EuclideanSpace.equiv ι ℝ).symm (B.A₀ x))
    rw [heq]
    exact hasDirGain_add B hA₀ hX hneg (hasDirGain_add B hA₀ hX hbm hbp)
  have hUX : ∀ (k : κ) (x : ι → ℝ), x ∈ U → Real.sqrt B.γ • B.X k x ∈ U := fun k x hx ↦ by
    have heq : (EuclideanSpace.equiv ι ℝ).symm (Real.sqrt B.γ • B.X k x) =
        diffLin B hX (Sum.inl k) ((EuclideanSpace.equiv ι ℝ).symm x) := by
      rw [diffLin_inl, LinearMap.smul_apply, eucLinOf_apply,
        ContinuousLinearEquiv.apply_symm_apply, map_smul]
    change HasDirGain B hA₀ hX ((EuclideanSpace.equiv ι ℝ).symm (Real.sqrt B.γ • B.X k x))
    rw [heq]
    exact hasDirGain_diffLin B hA₀ hX (Sum.inl k) hx
  have htop : U = ⊤ := B.controllable_subspace_eq_top hA₀ hX U hm hp hU₀ hUX
  have hmem : EuclideanSpace.equiv ι ℝ v ∈ U := by rw [htop]; trivial
  have hmem' : HasDirGain B hA₀ hX ((EuclideanSpace.equiv ι ℝ).symm (EuclideanSpace.equiv ι ℝ v)) :=
    hmem
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hmem'

/-- Global Kohn subelliptic Sobolev gain for the formal adjoint `fpOp B hA₀ hX = -2 L_0^*`:
under parabolic Hörmander hypoellipticity and linearity of `A₀, X_k`, there exists `ε > 0`
such that `‖J^{s+ε} u‖_{L²} ≤ C_s (‖J^s P u‖_{L²} + ‖J^s u‖_{L²})` for every `s ∈ ℝ` and
every Schwartz function `u`. -/
theorem BoundaryLangevinDiffusion.exists_kohn_sobolev_gain
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
        ‖(nessBsOp (s + ε) u).toLp 2 volume‖ ≤
          C * (‖(nessBsOp s (fpOp B hA₀ hX u)).toLp 2 volume‖ +
            ‖(nessBsOp s u).toLp 2 volume‖) := by
  have hall : ∀ i : ι, ∃ εi : ℝ, 0 < εi ∧ εi ≤ 1 ∧ ∃ Ci : ℝ, 0 ≤ Ci ∧
      ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
        ‖(nessBsOp (εi - 1) (∂_{EuclideanSpace.single i (1 : ℝ)} u)).toLp 2 volume‖ ≤
          Ci * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) := fun i ↦
    hasDirGain_all B hA₀ hX (EuclideanSpace.single i (1 : ℝ))
  choose εi hεi_pos hεi_le Ci hCi_nonneg hCi using hall
  have hne : (Finset.univ.image εi).Nonempty :=
    ⟨εi B.iMinus, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  set ε := (Finset.univ.image εi).min' hne
  have hε_pos : 0 < ε := by
    rcases Finset.mem_image.mp (Finset.min'_mem _ hne) with ⟨i, _, hi⟩
    dsimp only [ε]
    rw [← hi]
    exact hεi_pos i
  have hε_le : ∀ i : ι, ε ≤ εi i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hε_le1 : ε ≤ 1 := (hε_le B.iMinus).trans (hεi_le B.iMinus)
  set C₀ : ℝ := 1 + (1 / (2 * Real.pi)) * ∑ i : ι, Ci i
  have hC₀ : 0 ≤ C₀ := by
    have hsum : 0 ≤ ∑ i : ι, Ci i := Finset.sum_nonneg fun i _ ↦ hCi_nonneg i
    positivity
  have hbase : ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp ε u).toLp 2 volume‖ ≤
        C₀ * (‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖) := fun u ↦ by
    set M := ‖(fpOp B hA₀ hX u).toLp 2 volume‖ + ‖u.toLp 2 volume‖
    have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hpt : ∀ ζ : EuclideanSpace ℝ ι,
        (1 + ‖ζ‖ ^ 2) ^ ε * ‖(𝓕 u) ζ‖ ^ 2 ≤
          ‖(𝓕 u) ζ‖ ^ 2 +
          (1 / (4 * Real.pi ^ 2)) * ∑ i : ι,
            (1 + ‖ζ‖ ^ 2) ^ (ε - 1) * ‖(𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} u)) ζ‖ ^ 2 :=
      fun ζ ↦ by
      have hpos : (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by positivity
      have hpow : (1 + ‖ζ‖ ^ 2) ^ ε = (1 + ‖ζ‖ ^ 2) ^ (ε - 1) * (1 + ‖ζ‖ ^ 2) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (1 + ‖ζ‖ ^ 2)]
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hle1 : (1 + ‖ζ‖ ^ 2) ^ (ε - 1) ≤ 1 := by
        calc (1 + ‖ζ‖ ^ 2) ^ (ε - 1) ≤ (1 + ‖ζ‖ ^ 2) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ζ‖]) (by linarith)
          _ = 1 := Real.rpow_zero _
      have hdi : ∀ i : ι,
          ‖(𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} u)) ζ‖ ^ 2 =
            (4 * Real.pi ^ 2) * (ζ i) ^ 2 * ‖(𝓕 u) ζ‖ ^ 2 := fun i ↦ by
        rw [fourier_lineDerivOp_apply,
          show inner ℝ ζ (EuclideanSpace.single i (1 : ℝ)) = ζ i by simp [PiLp.inner_apply]]
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
          Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp_rw [hdi]
      have hsum_norm : (1 / (4 * Real.pi ^ 2)) *
          ∑ i : ι, (1 + ‖ζ‖ ^ 2) ^ (ε - 1) * (4 * Real.pi ^ 2 * (ζ i) ^ 2 * ‖(𝓕 u) ζ‖ ^ 2) =
          (1 + ‖ζ‖ ^ 2) ^ (ε - 1) * ‖ζ‖ ^ 2 * ‖(𝓕 u) ζ‖ ^ 2 := by
        have hpi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
        have hpull : ∑ i : ι, (1 + ‖ζ‖ ^ 2) ^ (ε - 1) *
            (4 * Real.pi ^ 2 * (ζ i) ^ 2 * ‖(𝓕 u) ζ‖ ^ 2) =
            (4 * Real.pi ^ 2 * (1 + ‖ζ‖ ^ 2) ^ (ε - 1) * ‖(𝓕 u) ζ‖ ^ 2) * ∑ i : ι, (ζ i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hpull, ← euc_norm_sq_eq_sum]
        field_simp [hpi]
      rw [hsum_norm, hpow]
      nlinarith [sq_nonneg ‖(𝓕 u) ζ‖]
    have hint_i : ∀ i : ι, Integrable (fun ζ : EuclideanSpace ℝ ι ↦
        (1 + ‖ζ‖ ^ 2) ^ (ε - 1) * ‖(𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} u)) ζ‖ ^ 2) volume :=
      fun i ↦ by
      have hi := schwartz_integrable_norm_sq
        (𝓕 (nessBsOp (ε - 1) (∂_{EuclideanSpace.single i (1 : ℝ)} u)))
      refine hi.congr (ae_of_all _ fun ζ ↦ ?_)
      dsimp only
      rw [fourier_nessBsOp_apply, norm_mul, mul_pow, nessBsWeight_apply, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf
    have hint_r : Integrable (fun ζ : EuclideanSpace ℝ ι ↦
        ‖(𝓕 u) ζ‖ ^ 2 + (1 / (4 * Real.pi ^ 2)) * ∑ i : ι,
          (1 + ‖ζ‖ ^ 2) ^ (ε - 1) * ‖(𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)} u)) ζ‖ ^ 2)
        volume :=
      (schwartz_integrable_norm_sq (𝓕 u)).add
        ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _)
    have hsq_int : ‖(nessBsOp ε u).toLp 2 volume‖ ^ 2 ≤
        ‖u.toLp 2 volume‖ ^ 2 + (1 / (4 * Real.pi ^ 2)) * ∑ i : ι,
          ‖(nessBsOp (ε - 1) (∂_{EuclideanSpace.single i (1 : ℝ)} u)).toLp 2 volume‖ ^ 2 := by
      rw [norm_nessBsOp_toLp_sq, ← SchwartzMap.norm_fourier_toL2_eq u, schwartz_norm_toLp_sq]
      simp_rw [norm_nessBsOp_toLp_sq]
      rw [← integral_finsetSum _ fun i _ ↦ hint_i i, ← integral_const_mul,
        ← integral_add (schwartz_integrable_norm_sq (𝓕 u))
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _)]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hint_r (ae_of_all _ hpt)
    have hsum_sq_le : ∑ i : ι,
        ‖(nessBsOp (ε - 1) (∂_{EuclideanSpace.single i (1 : ℝ)} u)).toLp 2 volume‖ ^ 2 ≤
        ((∑ i : ι, Ci i) * M) ^ 2 := by
      have hterm_le : ∀ i : ι,
          ‖(nessBsOp (ε - 1) (∂_{EuclideanSpace.single i (1 : ℝ)} u)).toLp 2 volume‖ ≤ Ci i * M :=
        fun i ↦ (norm_nessBsOp_mono (sub_le_sub_right (hε_le i) 1) _).trans (hCi i u)
      calc ∑ i : ι,
            ‖(nessBsOp (ε - 1) (∂_{EuclideanSpace.single i (1 : ℝ)} u)).toLp 2 volume‖ ^ 2
          ≤ ∑ i : ι, (Ci i * M) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hterm_le i) 2
        _ ≤ (∑ i : ι, Ci i * M) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ mul_nonneg (hCi_nonneg i) hM
        _ = ((∑ i : ι, Ci i) * M) ^ 2 := by rw [← Finset.sum_mul]
    have hsq_final : ‖(nessBsOp ε u).toLp 2 volume‖ ^ 2 ≤ (C₀ * M) ^ 2 := by
      have hu_le : ‖u.toLp 2 volume‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) 2
      have hsum_nn : 0 ≤ (1 / (2 * Real.pi)) * (∑ i : ι, Ci i) * M := by
        have : 0 ≤ ∑ i : ι, Ci i := Finset.sum_nonneg fun i _ ↦ hCi_nonneg i
        positivity
      have h4pi : (1 / (4 * Real.pi ^ 2)) * ((∑ i : ι, Ci i) * M) ^ 2 =
          ((1 / (2 * Real.pi)) * (∑ i : ι, Ci i) * M) ^ 2 := by ring
      have h1 : ‖(nessBsOp ε u).toLp 2 volume‖ ^ 2 ≤
          M ^ 2 + ((1 / (2 * Real.pi)) * (∑ i : ι, Ci i) * M) ^ 2 := by
        calc ‖(nessBsOp ε u).toLp 2 volume‖ ^ 2
            ≤ ‖u.toLp 2 volume‖ ^ 2 + (1 / (4 * Real.pi ^ 2)) * ((∑ i : ι, Ci i) * M) ^ 2 :=
              hsq_int.trans (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)))
          _ ≤ M ^ 2 + ((1 / (2 * Real.pi)) * (∑ i : ι, Ci i) * M) ^ 2 := by
              rw [h4pi]; linarith
      have h2 : C₀ * M = M + (1 / (2 * Real.pi)) * (∑ i : ι, Ci i) * M := by
        simp only [C₀]; ring
      rw [h2]
      nlinarith
    nlinarith [norm_nonneg ((nessBsOp ε u).toLp 2 volume), mul_nonneg hC₀ hM]
  refine ⟨ε, hε_pos, fun s ↦ ⟨C₀ * (1 + 2 * B.γTilde * |s|), by
    have hγ := B.γTilde_pos.le; positivity, fun u ↦ ?_⟩⟩
  have h1 := hbase (nessBsOp s u)
  rw [nessBsOp_nessBsOp, add_comm ε s] at h1
  have hcomm : fpOp B hA₀ hX (nessBsOp s u) =
      nessBsOp s (fpOp B hA₀ hX u) -
      (B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) (nessBsOp s u) -
          nessBsOp s (linVecFieldOp (bdryProjOp B) u)) := by
    have hc := fpOp_nessBsOp_comm B hA₀ hX s u
    rw [neg_smul] at hc
    rw [eq_add_of_sub_eq hc]
    abel
  have hnorm_P : ‖(fpOp B hA₀ hX (nessBsOp s u)).toLp 2 volume‖ ≤
      ‖(nessBsOp s (fpOp B hA₀ hX u)).toLp 2 volume‖ +
      (2 * B.γTilde * |s|) * ‖(nessBsOp s u).toLp 2 volume‖ := by
    rw [hcomm, schwartz_toLp_sub, schwartz_toLp_smul]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg B.γTilde_pos.le]
    have hcm := norm_nessBsOp_comm_bdryProjOp_le B 0 s u
    rw [nessBsOp_zero, zero_add] at hcm
    calc B.γTilde * ‖(linVecFieldOp (bdryProjOp B) (nessBsOp s u) -
            nessBsOp s (linVecFieldOp (bdryProjOp B) u)).toLp 2 volume‖
        ≤ B.γTilde * ((2 * |s|) * ‖(nessBsOp s u).toLp 2 volume‖) :=
          mul_le_mul_of_nonneg_left hcm B.γTilde_pos.le
      _ = (2 * B.γTilde * |s|) * ‖(nessBsOp s u).toLp 2 volume‖ := by ring
  calc ‖(nessBsOp (s + ε) u).toLp 2 volume‖
      ≤ C₀ * (‖(fpOp B hA₀ hX (nessBsOp s u)).toLp 2 volume‖ +
          ‖(nessBsOp s u).toLp 2 volume‖) := h1
    _ ≤ C₀ * ((‖(nessBsOp s (fpOp B hA₀ hX u)).toLp 2 volume‖ +
          (2 * B.γTilde * |s|) * ‖(nessBsOp s u).toLp 2 volume‖) +
          ‖(nessBsOp s u).toLp 2 volume‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hnorm_P le_rfl) hC₀
    _ ≤ C₀ * (1 + 2 * B.γTilde * |s|) *
          (‖(nessBsOp s (fpOp B hA₀ hX u)).toLp 2 volume‖ +
            ‖(nessBsOp s u).toLp 2 volume‖) := by
        rw [mul_assoc C₀]
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        have h2γs : 0 ≤ 2 * B.γTilde * |s| := by
          have := B.γTilde_pos.le; positivity
        nlinarith [norm_nonneg ((nessBsOp s (fpOp B hA₀ hX u)).toLp 2 volume),
          norm_nonneg ((nessBsOp s u).toLp 2 volume), h2γs]

end KohnInduction

end ProbabilityTheory
