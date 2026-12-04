/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.LinearLyapunov
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fourier Multiplier Algebra for the Langevin Fokker–Planck Adjoint

This file builds the Schwartz-space Fourier multiplier calculus and commutator identities for
the formal $L^2$-adjoint $P = -2 L_0^*$ of the unscaled Langevin generator on
$\mathcal{S}(\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota, \mathbb{C})$.

Because the conservative drift $A_0$ and bulk noise vector fields $X_k$ are linear and
skew-symmetric, their associated linear vector field operators commute identically with the
Bessel potential operators $J^s = \mathcal{F}^{-1} \langle\zeta\rangle^s \mathcal{F}$, while
the boundary damping projection $P_{\mathrm{bdry}}$ has an exact Fourier-multiplier commutator
$[X_{P_{\mathrm{bdry}}}, J^s]$ bounded by $2|s| J^s$.

## Main definitions

* `ProbabilityTheory.eucLinOf`: Transport of a linear map on $\iota \to \mathbb{R}$ to
  $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$.
* `ProbabilityTheory.bdryProjOp`: Boundary coordinate projection
  $x \mapsto x_{i_-} e_{i_-} + x_{i_+} e_{i_+}$.
* `ProbabilityTheory.nessBsWeight`: Bessel symbol $\zeta \mapsto (1 + \|\zeta\|^2)^{s/2}$.
* `ProbabilityTheory.nessBsOp`: Fourier multiplier $J^s = \mathcal{F}^{-1} \langle\zeta\rangle^s
  \mathcal{F}$ on $\mathcal{S}(\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota, \mathbb{C})$.
* `ProbabilityTheory.linVecFieldOp`: Linear vector field differential operator
  $(X_A u)(x) = D u(x)(A x)$ on Schwartz space.
* `ProbabilityTheory.linTrace`: Coordinate trace of a linear endomorphism on
  $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$.
* `ProbabilityTheory.diffOp`, `ProbabilityTheory.diffLin`: Diffusion vector field operators
  and their linear parts.
* `ProbabilityTheory.driftLin`, `ProbabilityTheory.driftOp`: Drift vector field operator and
  its linear part.
* `ProbabilityTheory.fpOp`: Formal adjoint operator $P = -2 L_0^*$ on Schwartz space.

## Main statements

* `ProbabilityTheory.fourier_linVecFieldOp`: Exact Fourier transform
  $\mathcal{F}(X_A u) = -X_{A^\dagger}(\mathcal{F} u) - \mathrm{tr}(A)\,\mathcal{F} u$.
* `ProbabilityTheory.fourier_fpOp_apply`: Pointwise Fourier-space formula for $P = -2 L_0^*$.
* `ProbabilityTheory.fpOp_nessBsOp_comm`, `ProbabilityTheory.fpOp_nessBsOp_lineDerivOp_comm`:
  Exact commutators of $P$ with $J^s$ and $J^s \partial_v$.
-/

@[expose] public section

open Set Filter Topology MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped ContDiff NNReal ENNReal RealInnerProductSpace ComplexConjugate

namespace ProbabilityTheory

section EuclideanHelpers

private lemma euc_single_apply {ι : Type*} [DecidableEq ι] (i j : ι) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then (1 : ℝ) else 0 := by
  simp [EuclideanSpace.single]

private lemma euc_inner_single_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (i : ι) :
    inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
  simp [PiLp.inner_apply]

private lemma euc_inner_single_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : EuclideanSpace ℝ ι) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x i := by
  rw [real_inner_comm, euc_inner_single_right]

lemma euc_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    x = ∑ i : ι, (x i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp

lemma euc_norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma euc_coord_sq_le_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [euc_norm_sq_eq_sum]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

/-- Transport of a linear map `M` on `ι → ℝ` to an endomorphism of `EuclideanSpace ℝ ι`. -/
noncomputable def eucLinOf {ι : Type*} {M : (ι → ℝ) → (ι → ℝ)} (hM : IsLinearMap ℝ M) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  ((EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv.toLinearMap.comp (hM.mk' M)).comp
    (EuclideanSpace.equiv ι ℝ).toLinearEquiv.toLinearMap

/-- Pointwise evaluation of `ProbabilityTheory.eucLinOf`. -/
@[simp] lemma eucLinOf_apply {ι : Type*} {M : (ι → ℝ) → (ι → ℝ)} (hM : IsLinearMap ℝ M)
    (x : EuclideanSpace ℝ ι) :
    eucLinOf hM x = (EuclideanSpace.equiv ι ℝ).symm (M (EuclideanSpace.equiv ι ℝ x)) := rfl

/-- Coordinate projection `x ↦ x iMinus • e_{iMinus} + x iPlus • e_{iPlus}` on
`EuclideanSpace ℝ ι`. -/
noncomputable def bdryProjOp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := (x B.iMinus) • EuclideanSpace.single B.iMinus (1 : ℝ) +
    (x B.iPlus) • EuclideanSpace.single B.iPlus (1 : ℝ)
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

/-- Pointwise evaluation of `ProbabilityTheory.bdryProjOp`. -/
@[simp] lemma bdryProjOp_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (x : EuclideanSpace ℝ ι) :
    bdryProjOp B x = (x B.iMinus) • EuclideanSpace.single B.iMinus (1 : ℝ) +
      (x B.iPlus) • EuclideanSpace.single B.iPlus (1 : ℝ) := rfl

lemma bdryProjOp_adjoint {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) :
    LinearMap.adjoint (bdryProjOp B) = bdryProjOp B := by
  refine LinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  simp only [bdryProjOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    euc_inner_single_left, euc_inner_single_right, conj_trivial]
  ring

lemma inner_bdryProjOp_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) (x : EuclideanSpace ℝ ι) :
    inner ℝ x (bdryProjOp B x) = (x B.iMinus) ^ 2 + (x B.iPlus) ^ 2 := by
  simp only [bdryProjOp_apply, inner_add_right, inner_smul_right, euc_inner_single_right]
  ring

lemma eucLinOf_skew {ι : Type*} [Fintype ι] {M : (ι → ℝ) → (ι → ℝ)}
    (hM : IsLinearMap ℝ M) (hskew : ∀ x : ι → ℝ, ∑ i : ι, x i * M x i = 0) :
    LinearMap.adjoint (eucLinOf hM) = -(eucLinOf hM) := by
  have hzero : ∀ x : EuclideanSpace ℝ ι, inner ℝ x (eucLinOf hM x) = 0 := fun x ↦ by
    simpa [PiLp.inner_apply, mul_comm] using hskew (EuclideanSpace.equiv ι ℝ x)
  refine LinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.neg_apply, inner_neg_left]
  have hxy := hzero (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hzero x, hzero y,
    zero_add, add_zero] at hxy
  rw [real_inner_comm (x := x) (y := eucLinOf hM y)]
  linarith

end EuclideanHelpers

section BesselAndSchwartzOps

variable {ι : Type*} [Fintype ι]

lemma schwartz_fourier_injective {u v : 𝓢(EuclideanSpace ℝ ι, ℂ)}
    (h : 𝓕 u = 𝓕 v) : u = v := by
  have hinv := congrArg (𝓕⁻) h
  simpa using hinv

lemma schwartz_toLp_add (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (u + v).toLp 2 volume = u.toLp 2 volume + v.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))).map_add u v

lemma schwartz_toLp_neg (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (-u).toLp 2 volume = -(u.toLp 2 volume) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))).map_neg u

lemma schwartz_toLp_sub (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (u - v).toLp 2 volume = u.toLp 2 volume - v.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))).map_sub u v

lemma schwartz_toLp_smul (c : ℂ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (c • u).toLp 2 volume = c • u.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))).map_smul c u

lemma schwartz_toLp_sum {α : Type*} (s : Finset α) (f : α → 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (∑ a ∈ s, f a).toLp 2 volume = ∑ a ∈ s, (f a).toLp 2 volume :=
  map_sum (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) f s

lemma schwartz_integrable_norm_sq (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖f x‖ ^ 2) volume :=
  ((f.memLp 2 volume).norm).integrable_sq

lemma schwartz_norm_toLp_sq (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖u.toLp 2 volume‖ ^ 2 = ∫ x : EuclideanSpace ℝ ι, ‖u x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : ((‖u.toLp 2 volume‖ ^ 2 : ℝ) : ℂ) = inner ℂ (u.toLp 2 volume) (u.toLp 2 volume) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [h1, SchwartzMap.inner_toL2_toL2_eq u u volume]
  have h2 : (fun x : EuclideanSpace ℝ ι ↦ inner ℂ (u x) (u x)) =
      fun x ↦ Complex.ofRealCLM (‖u x‖ ^ 2) := by
    ext x
    rw [inner_self_eq_norm_sq_to_K, Complex.ofRealCLM_apply]
    norm_cast
  rw [h2, Complex.ofRealCLM.integral_comp_comm (schwartz_integrable_norm_sq u)]
  rfl

lemma schwartz_re_inner_toLp_self (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (inner ℂ (u.toLp 2 volume) (u.toLp 2 volume)).re = ‖u.toLp 2 volume‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma schwartz_abs_re_inner_toLp_le (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    |(inner ℂ (u.toLp 2 volume) (v.toLp 2 volume)).re| ≤
      ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

lemma schwartz_re_inner_toLp_le (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    (inner ℂ (u.toLp 2 volume) (v.toLp 2 volume)).re ≤
      ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ :=
  (le_abs_self _).trans (schwartz_abs_re_inner_toLp_le u v)

lemma schwartz_norm_toLp_le_of_fourier_bound {u v : 𝓢(EuclideanSpace ℝ ι, ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ζ : EuclideanSpace ℝ ι, ‖(𝓕 u) ζ‖ ≤ C * ‖(𝓕 v) ζ‖) :
    ‖u.toLp 2 volume‖ ≤ C * ‖v.toLp 2 volume‖ := by
  have hsq : ‖u.toLp 2 volume‖ ^ 2 ≤ (C * ‖v.toLp 2 volume‖) ^ 2 := by
    rw [← SchwartzMap.norm_fourier_toL2_eq u, ← SchwartzMap.norm_fourier_toL2_eq v,
      mul_pow, schwartz_norm_toLp_sq, schwartz_norm_toLp_sq, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((schwartz_integrable_norm_sq (𝓕 v)).const_mul (C ^ 2)) (ae_of_all _ fun ζ ↦ ?_)
    calc ‖(𝓕 u) ζ‖ ^ 2 ≤ (C * ‖(𝓕 v) ζ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h ζ) 2
      _ = C ^ 2 * ‖(𝓕 v) ζ‖ ^ 2 := mul_pow _ _ _
  nlinarith [norm_nonneg (u.toLp 2 volume), mul_nonneg hC (norm_nonneg (v.toLp 2 volume))]

/-- Bessel potential Fourier symbol `ζ ↦ (1 + ‖ζ‖^2)^(s/2)` valued in `ℂ`. -/
noncomputable def nessBsWeight (s : ℝ) (ζ : EuclideanSpace ℝ ι) : ℂ :=
  (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

/-- Pointwise evaluation of `ProbabilityTheory.nessBsWeight`. -/
@[simp] lemma nessBsWeight_apply (s : ℝ) (ζ : EuclideanSpace ℝ ι) :
    nessBsWeight s ζ = (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := rfl

lemma hasTemperateGrowth_nessBsWeight (s : ℝ) :
    (nessBsWeight (ι := ι) s).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ ι) (s / 2))

private lemma hasFDerivAt_nessBsWeight (s : ℝ) (ζ : EuclideanSpace ℝ ι) :
    HasFDerivAt (nessBsWeight s)
      (Complex.ofRealCLM.comp
        ((s * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1)) • (innerSL ℝ ζ))) ζ := by
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) (2 • innerSL ℝ ζ) ζ := by
    have hinner : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x x)
        (fderivInnerCLM ℝ (ζ, ζ) ∘L
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))) ζ :=
      HasFDerivAt.inner ℝ (hasFDerivAt_id ζ) (hasFDerivAt_id ζ)
    have hfun : (fun x : EuclideanSpace ℝ ι ↦ inner ℝ x x) = fun x ↦ ‖x‖ ^ 2 := by
      ext x
      exact real_inner_self_eq_norm_sq x
    rw [hfun] at hinner
    convert hinner using 1
    ext w
    simp [two_smul, real_inner_comm]
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ 1 + ‖x‖ ^ 2) (2 • innerSL ℝ ζ) ζ := by
    convert (hasFDerivAt_const (1 : ℝ) ζ).add hnorm using 1
    rw [zero_add]
  have hpos : (1 : ℝ) + ‖ζ‖ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (s / 2)) ((s / 2) * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1))
      (1 + ‖ζ‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos)
  have h3 := h2.comp_hasFDerivAt ζ h1
  have h4 : HasFDerivAt (nessBsWeight s)
      (Complex.ofRealCLM.comp
        (((s / 2) * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1)) • (2 • innerSL ℝ ζ))) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ h3
  have hL : Complex.ofRealCLM.comp
        (((s / 2) * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1)) • (2 • innerSL ℝ ζ)) =
      Complex.ofRealCLM.comp
        ((s * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1)) • (innerSL ℝ ζ)) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, innerSL_apply_apply, ofNat_smul_eq_nsmul, nsmul_eq_mul,
      Nat.cast_ofNat]
    congr 1
    ring
  rwa [hL] at h4

/-- Bessel potential operator `J^s u = 𝓕⁻ (nessBsWeight s • 𝓕 u)` on Schwartz space. -/
noncomputable def nessBsOp (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    𝓢(EuclideanSpace ℝ ι, ℂ) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (nessBsWeight s) (𝓕 u))

/-- Fourier transform of `ProbabilityTheory.nessBsOp`. -/
@[simp] lemma fourier_nessBsOp (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    𝓕 (nessBsOp s u) = SchwartzMap.smulLeftCLM ℂ (nessBsWeight s) (𝓕 u) :=
  FourierTransform.fourier_fourierInv_eq _

/-- Pointwise Fourier transform of `ProbabilityTheory.nessBsOp`. -/
lemma fourier_nessBsOp_apply (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) (ζ : EuclideanSpace ℝ ι) :
    (𝓕 (nessBsOp s u)) ζ = nessBsWeight s ζ * (𝓕 u) ζ := by
  rw [fourier_nessBsOp, smulLeftCLM_apply_apply (hasTemperateGrowth_nessBsWeight s), smul_eq_mul]

lemma nessBsOp_add (s : ℝ) (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    nessBsOp s (u + v) = nessBsOp s u + nessBsOp s v := by
  simp [nessBsOp, FourierTransform.fourier_add, map_add, FourierTransform.fourierInv_add]

lemma nessBsOp_neg (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    nessBsOp s (-u) = -nessBsOp s u := by
  have h := nessBsOp_add s u (-u)
  rw [add_neg_cancel] at h
  have h0 : nessBsOp s (0 : 𝓢(EuclideanSpace ℝ ι, ℂ)) = 0 := by
    simp [nessBsOp]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma nessBsOp_sub (s : ℝ) (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    nessBsOp s (u - v) = nessBsOp s u - nessBsOp s v := by
  rw [sub_eq_add_neg, nessBsOp_add, nessBsOp_neg, ← sub_eq_add_neg]

lemma nessBsOp_smul (s : ℝ) (c : ℂ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    nessBsOp s (c • u) = c • nessBsOp s u := by
  simp [nessBsOp, FourierTransform.fourier_smul, map_smul, FourierTransform.fourierInv_smul]

lemma nessBsOp_zero (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) : nessBsOp 0 u = u := by
  apply schwartz_fourier_injective
  ext ζ
  rw [fourier_nessBsOp_apply, nessBsWeight_apply]
  simp

lemma nessBsOp_nessBsOp (s t : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    nessBsOp s (nessBsOp t u) = nessBsOp (s + t) u := by
  apply schwartz_fourier_injective
  ext ζ
  rw [fourier_nessBsOp_apply, fourier_nessBsOp_apply, fourier_nessBsOp_apply]
  simp only [nessBsWeight_apply, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2), add_div]

lemma norm_nessBsOp_toLp_sq (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖(nessBsOp s u).toLp 2 volume‖ ^ 2 =
      ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖(𝓕 u) ζ‖ ^ 2 := by
  rw [← SchwartzMap.norm_fourier_toL2_eq, schwartz_norm_toLp_sq]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [fourier_nessBsOp_apply, norm_mul, mul_pow, nessBsWeight_apply, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

lemma inner_nessBsOp_right (s : ℝ) (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    inner ℂ (u.toLp 2 volume) ((nessBsOp s v).toLp 2 volume) =
      inner ℂ ((nessBsOp s u).toLp 2 volume) (v.toLp 2 volume) := by
  rw [← SchwartzMap.inner_fourier_toL2_eq u (nessBsOp s v),
    ← SchwartzMap.inner_fourier_toL2_eq (nessBsOp s u) v,
    SchwartzMap.inner_toL2_toL2_eq (𝓕 u) (𝓕 (nessBsOp s v)) volume,
    SchwartzMap.inner_toL2_toL2_eq (𝓕 (nessBsOp s u)) (𝓕 v) volume]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  rw [fourier_nessBsOp_apply, fourier_nessBsOp_apply, nessBsWeight_apply,
    ← smul_eq_mul, ← smul_eq_mul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]

lemma norm_nessBsOp_mono {s t : ℝ} (hst : s ≤ t) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖(nessBsOp s u).toLp 2 volume‖ ≤ ‖(nessBsOp t u).toLp 2 volume‖ := by
  have h1 : ‖(nessBsOp s u).toLp 2 volume‖ ≤ 1 * ‖(nessBsOp t u).toLp 2 volume‖ := by
    refine schwartz_norm_toLp_le_of_fourier_bound zero_le_one fun ζ ↦ ?_
    rw [one_mul, fourier_nessBsOp_apply, fourier_nessBsOp_apply, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [nessBsWeight_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ζ‖ ^ 2) _)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ζ‖]) (by linarith)
  simpa using h1

private lemma hasTemperateGrowth_inner_complex (v : EuclideanSpace ℝ ι) :
    (fun x : EuclideanSpace ℝ ι ↦ ((inner ℝ x v : ℝ) : ℂ)).HasTemperateGrowth :=
  (Complex.ofRealCLM.comp ((innerSL ℝ).flip v)).hasTemperateGrowth

lemma fourier_lineDerivOp_apply (v : EuclideanSpace ℝ ι) (u : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (ζ : EuclideanSpace ℝ ι) :
    (𝓕 (∂_{v} u)) ζ = (2 * Real.pi * Complex.I) * ((inner ℝ ζ v : ℝ) : ℂ) * (𝓕 u) ζ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have htg : (inner ℝ · v).HasTemperateGrowth := Function.hasTemperateGrowth_inner_left v
  change ((2 * Real.pi * Complex.I) • smulLeftCLM ℂ (inner ℝ · v) (𝓕 u)) ζ = _
  rw [smul_apply, smulLeftCLM_apply_apply htg, Complex.real_smul, smul_eq_mul]
  ring

lemma lineDerivOp_sub_schwartz (v : EuclideanSpace ℝ ι) (u w : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∂_{v} (u - w) = ∂_{v} u - ∂_{v} w :=
  (lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ ι, ℂ) v).map_sub u w

lemma lineDerivOp_comm (v w : EuclideanSpace ℝ ι) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∂_{v} (∂_{w} u) = ∂_{w} (∂_{v} u) := by
  apply schwartz_fourier_injective
  ext ζ
  rw [fourier_lineDerivOp_apply, fourier_lineDerivOp_apply,
    fourier_lineDerivOp_apply, fourier_lineDerivOp_apply]
  ring

lemma lineDerivOp_nessBsOp_comm (v : EuclideanSpace ℝ ι) (s : ℝ)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∂_{v} (nessBsOp s u) = nessBsOp s (∂_{v} u) := by
  apply schwartz_fourier_injective
  ext ζ
  rw [fourier_lineDerivOp_apply, fourier_nessBsOp_apply,
    fourier_nessBsOp_apply, fourier_lineDerivOp_apply]
  ring

lemma norm_nessBsOp_neg_one_lineDerivOp_le (v : EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖(nessBsOp (-1) (∂_{v} u)).toLp 2 volume‖ ≤ (2 * Real.pi * ‖v‖) * ‖u.toLp 2 volume‖ := by
  refine schwartz_norm_toLp_le_of_fourier_bound (by positivity) fun ζ ↦ ?_
  rw [fourier_nessBsOp_apply, fourier_lineDerivOp_apply, nessBsWeight_apply]
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) / 2)),
    Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs]
  have hcs : |inner ℝ ζ v| ≤ ‖ζ‖ * ‖v‖ := abs_real_inner_le_norm ζ v
  have h1 : (1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) / 2) * ‖ζ‖ ≤ 1 := by
    have hsq : ‖ζ‖ ≤ Real.sqrt (1 + ‖ζ‖ ^ 2) :=
      calc ‖ζ‖ = Real.sqrt (‖ζ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ζ)).symm
        _ ≤ Real.sqrt (1 + ‖ζ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hpow : (1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) / 2) = (Real.sqrt (1 + ‖ζ‖ ^ 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    rw [hpow]
    exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by simpa using hsq)
  calc (1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) / 2) * (2 * Real.pi * |inner ℝ ζ v| * ‖(𝓕 u) ζ‖)
      ≤ (1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) / 2) * (2 * Real.pi * (‖ζ‖ * ‖v‖) * ‖(𝓕 u) ζ‖) := by
        gcongr
    _ = ((1 + ‖ζ‖ ^ 2) ^ ((-1 : ℝ) / 2) * ‖ζ‖) * (2 * Real.pi * ‖v‖ * ‖(𝓕 u) ζ‖) := by ring
    _ ≤ 1 * (2 * Real.pi * ‖v‖ * ‖(𝓕 u) ζ‖) := by gcongr
    _ = 2 * Real.pi * ‖v‖ * ‖(𝓕 u) ζ‖ := one_mul _

lemma inner_lineDerivOp_right (v : EuclideanSpace ℝ ι) (u w : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    inner ℂ (u.toLp 2 volume) ((∂_{v} w).toLp 2 volume) =
      -inner ℂ ((∂_{v} u).toLp 2 volume) (w.toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq u (∂_{v} w) volume,
    SchwartzMap.inner_toL2_toL2_eq (∂_{v} u) w volume]
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have h := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) u w L v
  simpa [L, Complex.inner, mul_comm] using h

private lemma lineDerivOp_smulLeft_lin (L : EuclideanSpace ℝ ι →L[ℝ] ℂ)
    (v : EuclideanSpace ℝ ι) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∂_{v} (SchwartzMap.smulLeftCLM ℂ (fun x ↦ L x) u) =
      L v • u + SchwartzMap.smulLeftCLM ℂ (fun x ↦ L x) (∂_{v} u) := by
  ext x
  have hf : HasFDerivAt (fun y ↦ L y * u y)
      ((L x) • fderiv ℝ u x + (u x) • L) x :=
    (L.hasFDerivAt (x := x)).mul (u.hasFDerivAt x)
  have hfun : (SchwartzMap.smulLeftCLM ℂ (fun y ↦ L y) u : EuclideanSpace ℝ ι → ℂ) =
      fun y ↦ L y * u y := by
    ext y
    rw [smulLeftCLM_apply_apply L.hasTemperateGrowth, smul_eq_mul]
  rw [lineDerivOp_apply_eq_fderiv, hfun, hf.fderiv]
  simp [smulLeftCLM_apply_apply L.hasTemperateGrowth, lineDerivOp_apply_eq_fderiv, mul_comm,
    add_comm]

end BesselAndSchwartzOps

section LinVecFieldOps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasTemperateGrowth_linCoord (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (i : ι) :
    (fun x : EuclideanSpace ℝ ι ↦
      ((inner ℝ (A x) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp
      (((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).comp A.toContinuousLinearMap)
  exact L.hasTemperateGrowth

/-- Linear vector field differential operator `(X_A u)(x) = D u(x) (A x)` on Schwartz space. -/
noncomputable def linVecFieldOp (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  ∑ i : ι, SchwartzMap.smulLeftCLM ℂ
    (fun x : EuclideanSpace ℝ ι ↦
      ((inner ℝ (A x) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
    (∂_{EuclideanSpace.single i (1 : ℝ)} u)

/-- Pointwise evaluation of `ProbabilityTheory.linVecFieldOp`. -/
@[simp] lemma linVecFieldOp_apply (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι) :
    linVecFieldOp A u x = fderiv ℝ u x (A x) := by
  simp only [linVecFieldOp, sum_apply]
  have hterm : ∀ i : ι,
      (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u)) x =
      (A x i) • fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    rw [smulLeftCLM_apply_apply (hasTemperateGrowth_linCoord A i),
      lineDerivOp_apply_eq_fderiv, euc_inner_single_right, smul_eq_mul, Complex.real_smul]
  simp_rw [hterm, ← map_smul, ← map_sum, ← euc_eq_sum_single (A x)]

lemma linVecFieldOp_add (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp A (u + v) = linVecFieldOp A u + linVecFieldOp A v := by
  ext x
  simp only [linVecFieldOp_apply, add_apply]
  exact congrFun (congrArg DFunLike.coe (fderiv_add u.differentiableAt v.differentiableAt)) (A x)

lemma linVecFieldOp_neg (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp A (-u) = -linVecFieldOp A u := by
  ext x
  simp only [linVecFieldOp_apply, neg_apply]
  exact congrFun (congrArg DFunLike.coe (fderiv_neg (f := (u : _ → ℂ)) (x := x))) (A x)

lemma linVecFieldOp_sub (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp A (u - v) = linVecFieldOp A u - linVecFieldOp A v := by
  rw [sub_eq_add_neg, linVecFieldOp_add, linVecFieldOp_neg, ← sub_eq_add_neg]

lemma linVecFieldOp_smul (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (c : ℂ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp A (c • u) = c • linVecFieldOp A u := by
  ext x
  simp only [linVecFieldOp_apply, smul_apply]
  exact congrFun (congrArg DFunLike.coe (fderiv_const_smul u.differentiableAt c)) (A x)

lemma linVecFieldOp_add_left (A₁ A₂ : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp (A₁ + A₂) u = linVecFieldOp A₁ u + linVecFieldOp A₂ u := by
  ext x
  simp [linVecFieldOp_apply]

lemma linVecFieldOp_neg_left (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp (-A) u = -linVecFieldOp A u := by
  ext x
  simp [linVecFieldOp_apply]

lemma linVecFieldOp_smul_left (c : ℝ) (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp (c • A) u = (c : ℂ) • linVecFieldOp A u := by
  ext x
  simp [linVecFieldOp_apply, Complex.real_smul]

/-- Coordinate trace of a linear endomorphism on `EuclideanSpace ℝ ι`. -/
noncomputable def linTrace (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, inner ℝ (A (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ))

/-- Definitional expansion of `ProbabilityTheory.linTrace`. -/
@[simp] lemma linTrace_def (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    linTrace A =
      ∑ i : ι, inner ℝ (A (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) :=
  rfl

lemma linTrace_skew {A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hA : LinearMap.adjoint A = -A) : linTrace A = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := LinearMap.adjoint_inner_right A (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single i (1 : ℝ))
  rw [hA, LinearMap.neg_apply, inner_neg_right, real_inner_comm] at h
  linarith

lemma linTrace_bdryProjOp {κ : Type*} (B : BoundaryLangevinDiffusion ι κ) :
    linTrace (bdryProjOp B) = 2 := by
  rw [linTrace_def]
  have hterm : ∀ i : ι,
      inner ℝ (bdryProjOp B (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) =
      (if i = B.iMinus then (1 : ℝ) else 0) + (if i = B.iPlus then (1 : ℝ) else 0) := fun i ↦ by
    simp only [bdryProjOp_apply, inner_add_left, inner_smul_left, euc_inner_single_left,
      euc_single_apply, conj_trivial]
    by_cases h1 : i = B.iMinus <;> by_cases h2 : i = B.iPlus <;> simp [h1, h2, eq_comm]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp
  norm_num

lemma lineDerivOp_linVecFieldOp_comm (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∂_{v} (linVecFieldOp A u) - linVecFieldOp A (∂_{v} u) = ∂_{A v} u := by
  have hsum : ∂_{v} (linVecFieldOp A u) =
      ∑ i : ι, ∂_{v} (SchwartzMap.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A x) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u)) := by
    unfold linVecFieldOp
    exact map_sum (lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ ι, ℂ) v) _ _
  ext x
  rw [sub_apply, hsum, sum_apply]
  have hterm : ∀ i : ι,
      (∂_{v} (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u))) x =
      ((inner ℝ (A v) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
        (∂_{EuclideanSpace.single i (1 : ℝ)} u) x +
      (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{v} u))) x := fun i ↦ by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        (((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).comp A.toContinuousLinearMap)
    have hLfun : (fun y : EuclideanSpace ℝ ι ↦ L y) =
        fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) := by
      ext y; rfl
    have hL := congrArg (fun f : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ f x)
      (lineDerivOp_smulLeft_lin L v (∂_{EuclideanSpace.single i (1 : ℝ)} u))
    rw [lineDerivOp_comm v (EuclideanSpace.single i (1 : ℝ)) u, hLfun] at hL
    have hLv : L v = ((inner ℝ (A v) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) := rfl
    rw [hLv] at hL
    simpa [add_apply, smul_apply, smul_eq_mul] using hL
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : ι, ((inner ℝ (A v) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single i (1 : ℝ)} u) x) = (∂_{A v} u) x := by
    simp only [lineDerivOp_apply_eq_fderiv, euc_inner_single_right]
    have hterm' : ∀ i : ι,
        ((A v i : ℝ) : ℂ) * fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ u x ((A v i) • EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
      rw [map_smul, Complex.real_smul]
    simp_rw [hterm', ← map_sum, ← euc_eq_sum_single (A v)]
  have h2 : (∑ i : ι, (SchwartzMap.smulLeftCLM ℂ
      (fun y : EuclideanSpace ℝ ι ↦
        ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
      (∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{v} u))) x) =
      linVecFieldOp A (∂_{v} u) x := by
    simp [linVecFieldOp]
  rw [h1, h2, add_sub_cancel_right]

lemma inner_linVecFieldOp_right (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u w : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    inner ℂ (u.toLp 2 volume) ((linVecFieldOp A w).toLp 2 volume) =
      -inner ℂ ((linVecFieldOp A u).toLp 2 volume) (w.toLp 2 volume) -
        (linTrace A : ℂ) * inner ℂ (u.toLp 2 volume) (w.toLp 2 volume) := by
  have hstep : ∀ i : ι,
      inner ℂ (u.toLp 2 volume)
        ((SchwartzMap.smulLeftCLM ℂ
          (fun y : EuclideanSpace ℝ ι ↦
            ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
          (∂_{EuclideanSpace.single i (1 : ℝ)} w)).toLp 2 volume) =
      -inner ℂ
        ((SchwartzMap.smulLeftCLM ℂ
          (fun y : EuclideanSpace ℝ ι ↦
            ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
          (∂_{EuclideanSpace.single i (1 : ℝ)} u)).toLp 2 volume) (w.toLp 2 volume) -
      ((inner ℝ (A (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) *
        inner ℂ (u.toLp 2 volume) (w.toLp 2 volume) := fun i ↦ by
    let L : EuclideanSpace ℝ ι →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp
        (((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).comp A.toContinuousLinearMap)
    have hLfun : (fun y : EuclideanSpace ℝ ι ↦ L y) =
        fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) := by
      ext y; rfl
    let g : 𝓢(EuclideanSpace ℝ ι, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun y ↦ L y) u
    have hmove : inner ℂ (u.toLp 2 volume)
        ((SchwartzMap.smulLeftCLM ℂ (fun y ↦ L y)
          (∂_{EuclideanSpace.single i (1 : ℝ)} w)).toLp 2 volume) =
        inner ℂ (g.toLp 2 volume) ((∂_{EuclideanSpace.single i (1 : ℝ)} w).toLp 2 volume) := by
      rw [SchwartzMap.inner_toL2_toL2_eq u _ volume,
        SchwartzMap.inner_toL2_toL2_eq g _ volume]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      simp only [g, smulLeftCLM_apply_apply L.hasTemperateGrowth]
      have hLx : L x = ((inner ℝ (A x) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) := rfl
      rw [hLx, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
    have hibp := inner_lineDerivOp_right (EuclideanSpace.single i (1 : ℝ)) g w
    have hderiv := lineDerivOp_smulLeft_lin L (EuclideanSpace.single i (1 : ℝ)) u
    rw [← hLfun, hmove, hibp, hderiv, schwartz_toLp_add, schwartz_toLp_smul, inner_add_left,
      inner_smul_left]
    have hLei : L (EuclideanSpace.single i (1 : ℝ)) =
        ((inner ℝ (A (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) := rfl
    rw [hLei, Complex.conj_ofReal]
    ring
  have hlin : (linVecFieldOp A w).toLp 2 volume =
      ∑ i : ι, (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} w)).toLp 2 volume := schwartz_toLp_sum Finset.univ _
  have hlinU : (linVecFieldOp A u).toLp 2 volume =
      ∑ i : ι, (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A y) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u)).toLp 2 volume := schwartz_toLp_sum Finset.univ _
  rw [hlin, inner_sum]
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    ← sum_inner, ← hlinU, linTrace_def, Complex.ofReal_sum]

/-- Fourier transform of a linear vector field operator:
`𝓕 (X_A u) = -X_{A†} (𝓕 u) - tr(A) • (𝓕 u)`. -/
lemma fourier_linVecFieldOp (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    𝓕 (linVecFieldOp A u) =
      -linVecFieldOp (LinearMap.adjoint A) (𝓕 u) - (linTrace A : ℂ) • (𝓕 u) := by
  have hc0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hterm : ∀ i : ι,
      𝓕 (SchwartzMap.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A x) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u)) =
      -((inner ℝ (LinearMap.adjoint A (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) • (𝓕 u) -
      SchwartzMap.smulLeftCLM ℂ
        (fun ζ : EuclideanSpace ℝ ι ↦
          ((inner ℝ ζ (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{LinearMap.adjoint A (EuclideanSpace.single i (1 : ℝ))} (𝓕 u)) := fun i ↦ by
    set ei := EuclideanSpace.single i (1 : ℝ)
    set wi := LinearMap.adjoint A ei
    have h1 := SchwartzMap.lineDerivOp_fourier_eq (∂_{ei} u) wi
    have h2 : SchwartzMap.smulLeftCLM ℂ (inner ℝ · wi) (∂_{ei} u) =
        SchwartzMap.smulLeftCLM ℂ
          (fun x : EuclideanSpace ℝ ι ↦ ((inner ℝ (A x) ei : ℝ) : ℂ)) (∂_{ei} u) := by
      ext x
      have htg : (inner ℝ · wi).HasTemperateGrowth := Function.hasTemperateGrowth_inner_left wi
      rw [smulLeftCLM_apply_apply htg, smulLeftCLM_apply_apply (hasTemperateGrowth_linCoord A i),
        Complex.real_smul, smul_eq_mul, LinearMap.adjoint_inner_right]
    rw [h2, FourierTransform.fourier_smul] at h1
    have h3 : 𝓕 (∂_{ei} u) = (2 * Real.pi * Complex.I) •
        SchwartzMap.smulLeftCLM ℂ
          (fun ζ : EuclideanSpace ℝ ι ↦ ((inner ℝ ζ ei : ℝ) : ℂ)) (𝓕 u) := by
      ext ζ
      rw [fourier_lineDerivOp_apply, smul_apply,
        smulLeftCLM_apply_apply (hasTemperateGrowth_inner_complex ei), smul_eq_mul, smul_eq_mul,
        mul_assoc]
    let Li : EuclideanSpace ℝ ι →L[ℝ] ℂ := Complex.ofRealCLM.comp ((innerSL ℝ).flip ei)
    have h4 : ∂_{wi} (𝓕 (∂_{ei} u)) =
        (2 * Real.pi * Complex.I) •
          (Li wi • (𝓕 u) + SchwartzMap.smulLeftCLM ℂ (fun ζ ↦ Li ζ) (∂_{wi} (𝓕 u))) := by
      rw [h3, lineDerivOp_smul]
      congr 1
      exact lineDerivOp_smulLeft_lin Li wi (𝓕 u)
    rw [h4] at h1
    ext ζ
    have hζ := congrArg (fun f : 𝓢(EuclideanSpace ℝ ι, ℂ) ↦ f ζ) h1
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, neg_mul] at hζ ⊢
    have hcancel : -(𝓕 (SchwartzMap.smulLeftCLM ℂ
        (fun x ↦ ((inner ℝ (A x) ei : ℝ) : ℂ)) (∂_{ei} u))) ζ =
        Li wi * (𝓕 u) ζ +
          (SchwartzMap.smulLeftCLM ℂ (fun ζ ↦ Li ζ) (∂_{wi} (𝓕 u))) ζ :=
      mul_left_cancel₀ hc0 (by linear_combination -hζ)
    have hLi : (fun ζ ↦ Li ζ) = fun ζ ↦ ((inner ℝ ζ ei : ℝ) : ℂ) := rfl
    rw [hLi] at hcancel
    have hLiwi : Li wi = ((inner ℝ wi ei : ℝ) : ℂ) := rfl
    rw [hLiwi] at hcancel
    linear_combination -hcancel
  have hsum : 𝓕 (linVecFieldOp A u) =
      ∑ i : ι, 𝓕 (SchwartzMap.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ ι ↦
          ((inner ℝ (A x) (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u)) := by
    unfold linVecFieldOp
    exact map_sum (SchwartzMap.fourierTransformCLM ℂ) _ _
  ext ζ
  rw [hsum, sum_apply]
  simp_rw [hterm, sub_apply, neg_apply, smul_apply, smul_eq_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have htr : ∑ i : ι,
      ((inner ℝ (LinearMap.adjoint A (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ) = (linTrace A : ℂ) := by
    rw [linTrace_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [LinearMap.adjoint_inner_left, real_inner_comm]
  have hv : ∑ i : ι,
      (SchwartzMap.smulLeftCLM ℂ
        (fun y : EuclideanSpace ℝ ι ↦
          ((inner ℝ y (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
        (∂_{LinearMap.adjoint A (EuclideanSpace.single i (1 : ℝ))} (𝓕 u))) ζ =
      linVecFieldOp (LinearMap.adjoint A) (𝓕 u) ζ := by
    let fu : 𝓢(EuclideanSpace ℝ ι, ℂ) := 𝓕 u
    change ∑ i : ι,
        (SchwartzMap.smulLeftCLM ℂ
          (fun y : EuclideanSpace ℝ ι ↦
            ((inner ℝ y (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
          (∂_{LinearMap.adjoint A (EuclideanSpace.single i (1 : ℝ))} fu)) ζ =
      linVecFieldOp (LinearMap.adjoint A) fu ζ
    rw [linVecFieldOp_apply]
    have hpt : ∀ i : ι,
        (SchwartzMap.smulLeftCLM ℂ
          (fun y : EuclideanSpace ℝ ι ↦
            ((inner ℝ y (EuclideanSpace.single i (1 : ℝ)) : ℝ) : ℂ))
          (∂_{LinearMap.adjoint A (EuclideanSpace.single i (1 : ℝ))} fu)) ζ =
        fderiv ℝ (fu : EuclideanSpace ℝ ι → ℂ) ζ
          (LinearMap.adjoint A ((ζ i) • EuclideanSpace.single i (1 : ℝ))) := fun i ↦ by
      rw [smulLeftCLM_apply_apply (hasTemperateGrowth_inner_complex _),
        lineDerivOp_apply_eq_fderiv, euc_inner_single_right, map_smul, map_smul,
        Complex.real_smul, smul_eq_mul]
    simp_rw [hpt, ← map_sum, ← euc_eq_sum_single ζ]
  rw [htr, hv]
  ring

private lemma fourier_comm_linVecFieldOp_nessBsOp
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (s : ℝ)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) (ζ : EuclideanSpace ℝ ι) :
    (𝓕 (linVecFieldOp A (nessBsOp s u) - nessBsOp s (linVecFieldOp A u))) ζ =
      -(((s * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1) *
          inner ℝ ζ (LinearMap.adjoint A ζ) : ℝ) : ℂ)) * (𝓕 u) ζ := by
  have hsub : 𝓕 (linVecFieldOp A (nessBsOp s u) - nessBsOp s (linVecFieldOp A u)) =
      𝓕 (linVecFieldOp A (nessBsOp s u)) - 𝓕 (nessBsOp s (linVecFieldOp A u)) :=
    (SchwartzMap.fourierTransformCLM ℂ).map_sub _ _
  rw [hsub, sub_apply, fourier_linVecFieldOp, fourier_nessBsOp_apply,
    fourier_linVecFieldOp]
  simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]
  have hprod : linVecFieldOp (LinearMap.adjoint A) (𝓕 (nessBsOp s u)) ζ =
      (((s * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1) *
          inner ℝ ζ (LinearMap.adjoint A ζ) : ℝ) : ℂ)) * (𝓕 u) ζ +
      nessBsWeight s ζ * linVecFieldOp (LinearMap.adjoint A) (𝓕 u) ζ := by
    let fu : 𝓢(EuclideanSpace ℝ ι, ℂ) := 𝓕 u
    let fbu : 𝓢(EuclideanSpace ℝ ι, ℂ) := 𝓕 (nessBsOp s u)
    change linVecFieldOp (LinearMap.adjoint A) fbu ζ =
      (((s * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1) *
          inner ℝ ζ (LinearMap.adjoint A ζ) : ℝ) : ℂ)) * fu ζ +
      nessBsWeight s ζ * linVecFieldOp (LinearMap.adjoint A) fu ζ
    rw [linVecFieldOp_apply, linVecFieldOp_apply]
    have hfun : (fbu : EuclideanSpace ℝ ι → ℂ) = fun y ↦ nessBsWeight s y * fu y := by
      ext y
      exact fourier_nessBsOp_apply s u y
    have hf : HasFDerivAt (fun y ↦ nessBsWeight s y * fu y)
        ((nessBsWeight s ζ) • fderiv ℝ fu ζ +
          (fu ζ) •
            (Complex.ofRealCLM.comp ((s * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1)) • innerSL ℝ ζ))) ζ :=
      (hasFDerivAt_nessBsWeight s ζ).mul (fu.hasFDerivAt ζ)
    rw [hfun, hf.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hprod, fourier_nessBsOp_apply]
  ring

lemma linVecFieldOp_nessBsOp_comm_of_skew
    {A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hA : LinearMap.adjoint A = -A) (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    linVecFieldOp A (nessBsOp s u) = nessBsOp s (linVecFieldOp A u) := by
  apply sub_eq_zero.mp
  apply schwartz_fourier_injective
  ext ζ
  rw [fourier_comm_linVecFieldOp_nessBsOp]
  have hzero : inner ℝ ζ (LinearMap.adjoint A ζ) = 0 := by
    have h := LinearMap.adjoint_inner_right A ζ ζ
    rw [hA, LinearMap.neg_apply, inner_neg_right, real_inner_comm] at h
    rw [hA, LinearMap.neg_apply, inner_neg_right, real_inner_comm]
    linarith
  simp [hzero]

lemma norm_nessBsOp_comm_bdryProjOp_le {κ : Type*} (B : BoundaryLangevinDiffusion ι κ)
    (r s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ‖(nessBsOp r (linVecFieldOp (bdryProjOp B) (nessBsOp s u) -
        nessBsOp s (linVecFieldOp (bdryProjOp B) u))).toLp 2 volume‖ ≤
      (2 * |s|) * ‖(nessBsOp (r + s) u).toLp 2 volume‖ := by
  refine schwartz_norm_toLp_le_of_fourier_bound (by positivity) fun ζ ↦ ?_
  rw [fourier_nessBsOp_apply, fourier_comm_linVecFieldOp_nessBsOp, fourier_nessBsOp_apply,
    bdryProjOp_adjoint, inner_bdryProjOp_self, nessBsWeight_apply, nessBsWeight_apply]
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ (r / 2)),
    abs_of_nonneg (by positivity : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ ((r + s) / 2)),
    abs_of_nonneg (by positivity : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1)),
    abs_of_nonneg (by positivity : 0 ≤ (ζ B.iMinus) ^ 2 + (ζ B.iPlus) ^ 2)]
  have hbd : (ζ B.iMinus) ^ 2 + (ζ B.iPlus) ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ 2) := by
    linarith [euc_coord_sq_le_norm_sq ζ B.iMinus, euc_coord_sq_le_norm_sq ζ B.iPlus]
  have hpow : (1 + ‖ζ‖ ^ 2) ^ (r / 2) * ((1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1) * (1 + ‖ζ‖ ^ 2)) =
      (1 + ‖ζ‖ ^ 2) ^ ((r + s) / 2) := by
    have hpos : (0 : ℝ) < 1 + ‖ζ‖ ^ 2 := by positivity
    conv_lhs =>
      arg 2; arg 2
      rw [← Real.rpow_one (1 + ‖ζ‖ ^ 2)]
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1; ring
  calc (1 + ‖ζ‖ ^ 2) ^ (r / 2) *
        (|s| * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1) * ((ζ B.iMinus) ^ 2 + (ζ B.iPlus) ^ 2) * ‖(𝓕 u) ζ‖)
      ≤ (1 + ‖ζ‖ ^ 2) ^ (r / 2) *
        (|s| * (1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1) * (2 * (1 + ‖ζ‖ ^ 2)) * ‖(𝓕 u) ζ‖) := by gcongr
    _ = 2 * |s| * ((1 + ‖ζ‖ ^ 2) ^ (r / 2) *
        ((1 + ‖ζ‖ ^ 2) ^ (s / 2 - 1) * (1 + ‖ζ‖ ^ 2))) * ‖(𝓕 u) ζ‖ := by ring
    _ = 2 * |s| * ((1 + ‖ζ‖ ^ 2) ^ ((r + s) / 2) * ‖(𝓕 u) ζ‖) := by rw [hpow]; ring

end LinVecFieldOps

section DiffusionAndDriftOps

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Individual diffusion vector field operators `V_j` (bulk `√γ X_k` and boundary
`√(γ̃ T_±) ∂_{i_±}`) acting on Schwartz space. -/
noncomputable def diffOp (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    κ ⊕ Bool → 𝓢(EuclideanSpace ℝ ι, ℂ) → 𝓢(EuclideanSpace ℝ ι, ℂ)
  | Sum.inl k => fun u ↦ (Real.sqrt B.γ : ℂ) • linVecFieldOp (eucLinOf (hX k)) u
  | Sum.inr false => fun u ↦
      (Real.sqrt (B.γTilde * (B.TMinus : ℝ)) : ℂ) • (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} u)
  | Sum.inr true => fun u ↦
      (Real.sqrt (B.γTilde * (B.TPlus : ℝ)) : ℂ) • (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u)

/-- Evaluation of `ProbabilityTheory.diffOp` on a bulk noise index. -/
@[simp] lemma diffOp_inl (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (k : κ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    diffOp B hX (Sum.inl k) u = (Real.sqrt B.γ : ℂ) • linVecFieldOp (eucLinOf (hX k)) u := rfl

/-- Evaluation of `ProbabilityTheory.diffOp` on the left boundary index. -/
@[simp] lemma diffOp_inr_false (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    diffOp B hX (Sum.inr false) u =
      (Real.sqrt (B.γTilde * (B.TMinus : ℝ)) : ℂ) •
        (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} u) := rfl

/-- Evaluation of `ProbabilityTheory.diffOp` on the right boundary index. -/
@[simp] lemma diffOp_inr_true (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    diffOp B hX (Sum.inr true) u =
      (Real.sqrt (B.γTilde * (B.TPlus : ℝ)) : ℂ) •
        (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u) := rfl

/-- Linear part of the diffusion vector field `V_j` (zero for the constant boundary fields). -/
noncomputable def diffLin (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) :
    κ ⊕ Bool → (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
  | Sum.inl k => Real.sqrt B.γ • eucLinOf (hX k)
  | Sum.inr _ => 0

/-- Evaluation of `ProbabilityTheory.diffLin` on a bulk noise index. -/
@[simp] lemma diffLin_inl (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (k : κ) :
    diffLin B hX (Sum.inl k) = Real.sqrt B.γ • eucLinOf (hX k) := rfl

/-- Evaluation of `ProbabilityTheory.diffLin` on a boundary noise index. -/
@[simp] lemma diffLin_inr (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (b : Bool) :
    diffLin B hX (Sum.inr b) = 0 := rfl

/-- Linear part `-A₀ + (γ̃ / 2) P_bdry` of the adjoint drift vector field. -/
noncomputable def driftLin (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  -eucLinOf hA₀ + (B.γTilde / 2) • bdryProjOp B

/-- Definitional expansion of `ProbabilityTheory.driftLin`. -/
@[simp] lemma driftLin_def (B : BoundaryLangevinDiffusion ι κ) (hA₀ : IsLinearMap ℝ B.A₀) :
    driftLin B hA₀ = -eucLinOf hA₀ + (B.γTilde / 2) • bdryProjOp B := rfl

/-- Adjoint drift vector field operator `W₀ = X_{-A₀ + (γ̃/2) P_bdry} - τ_ext(0) ∂_{i_+}`
on Schwartz space. -/
noncomputable def driftOp (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    𝓢(EuclideanSpace ℝ ι, ℂ) :=
  linVecFieldOp (driftLin B hA₀) u -
    (B.τExt 0 : ℂ) • (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u)

/-- Definitional expansion of `ProbabilityTheory.driftOp`. -/
@[simp] lemma driftOp_def (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    driftOp B hA₀ u =
      linVecFieldOp (driftLin B hA₀) u -
        (B.τExt 0 : ℂ) • (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u) := rfl

lemma diffOp_add (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (j : κ ⊕ Bool) (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    diffOp B hX j (u + v) = diffOp B hX j u + diffOp B hX j v := by
  cases j with
  | inl k => simp [linVecFieldOp_add, smul_add]
  | inr b => cases b <;> simp [lineDerivOp_add, smul_add]

lemma diffOp_neg (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (j : κ ⊕ Bool) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    diffOp B hX j (-u) = -diffOp B hX j u := by
  cases j with
  | inl k => simp [linVecFieldOp_neg]
  | inr b => cases b <;> simp [lineDerivOp_neg]

lemma diffOp_sub (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (j : κ ⊕ Bool) (u v : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    diffOp B hX j (u - v) = diffOp B hX j u - diffOp B hX j v := by
  rw [sub_eq_add_neg, diffOp_add, diffOp_neg, ← sub_eq_add_neg]

lemma inner_diffOp_right (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (j : κ ⊕ Bool) (u w : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    inner ℂ (u.toLp 2 volume) ((diffOp B hX j w).toLp 2 volume) =
      -inner ℂ ((diffOp B hX j u).toLp 2 volume) (w.toLp 2 volume) := by
  cases j with
  | inl k =>
    have hsk := eucLinOf_skew (hX k) (B.sum_mul_X_eq_zero k)
    simp only [diffOp_inl, schwartz_toLp_smul, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal]
    rw [inner_linVecFieldOp_right, linTrace_skew hsk]
    simp
  | inr b =>
    cases b <;>
    · simp only [diffOp_inr_false, diffOp_inr_true, schwartz_toLp_smul, inner_smul_right,
        inner_smul_left, Complex.conj_ofReal]
      rw [inner_lineDerivOp_right]
      ring

lemma diffOp_nessBsOp_comm (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (j : κ ⊕ Bool) (s : ℝ)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    diffOp B hX j (nessBsOp s u) = nessBsOp s (diffOp B hX j u) := by
  cases j with
  | inl k =>
    have hsk := eucLinOf_skew (hX k) (B.sum_mul_X_eq_zero k)
    simp only [diffOp_inl, nessBsOp_smul, linVecFieldOp_nessBsOp_comm_of_skew hsk]
  | inr b =>
    cases b <;> simp only [diffOp_inr_false, diffOp_inr_true, nessBsOp_smul,
      lineDerivOp_nessBsOp_comm]

lemma lineDerivOp_diffOp_comm (B : BoundaryLangevinDiffusion ι κ)
    (hX : ∀ k : κ, IsLinearMap ℝ (B.X k)) (j : κ ⊕ Bool) (v : EuclideanSpace ℝ ι)
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∂_{v} (diffOp B hX j u) - diffOp B hX j (∂_{v} u) = ∂_{diffLin B hX j v} u := by
  cases j with
  | inl k =>
    simp only [diffOp_inl, diffLin_inl, LinearMap.smul_apply, lineDerivOp_smul,
      lineDerivOp_left_smul]
    rw [← smul_sub, lineDerivOp_linVecFieldOp_comm]
    ext x
    simp [lineDerivOp_apply_eq_fderiv, Complex.real_smul]
  | inr b =>
    cases b <;>
    · simp only [diffOp_inr_false, diffOp_inr_true, diffLin_inr, LinearMap.zero_apply,
        lineDerivOp_smul, lineDerivOp_comm]
      ext x
      simp

lemma inner_driftOp_right (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (u w : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    inner ℂ (u.toLp 2 volume) ((driftOp B hA₀ w).toLp 2 volume) =
      -inner ℂ ((driftOp B hA₀ u).toLp 2 volume) (w.toLp 2 volume) -
        (B.γTilde : ℂ) * inner ℂ (u.toLp 2 volume) (w.toLp 2 volume) := by
  have htr : linTrace (driftLin B hA₀) = B.γTilde := by
    have hsk := eucLinOf_skew hA₀ B.sum_mul_A₀_eq_zero
    have h1 : linTrace (driftLin B hA₀) =
        -linTrace (eucLinOf hA₀) + (B.γTilde / 2) * linTrace (bdryProjOp B) := by
      simp only [linTrace_def, driftLin_def, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, inner_add_left, inner_neg_left, inner_smul_left, conj_trivial,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [h1, linTrace_skew hsk, linTrace_bdryProjOp B]
    ring
  simp only [driftOp_def, schwartz_toLp_sub, schwartz_toLp_smul, inner_sub_right, inner_sub_left,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  rw [inner_linVecFieldOp_right, inner_lineDerivOp_right, htr]
  ring

lemma lineDerivOp_driftOp_comm (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (v : EuclideanSpace ℝ ι) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∂_{v} (driftOp B hA₀ u) - driftOp B hA₀ (∂_{v} u) = ∂_{driftLin B hA₀ v} u := by
  simp only [driftOp_def, lineDerivOp_sub_schwartz, lineDerivOp_smul]
  rw [lineDerivOp_comm v (EuclideanSpace.single B.iPlus (1 : ℝ)) u]
  rw [← lineDerivOp_linVecFieldOp_comm (driftLin B hA₀) v u]
  abel

lemma driftOp_nessBsOp_comm (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    driftOp B hA₀ (nessBsOp s u) - nessBsOp s (driftOp B hA₀ u) =
      ((B.γTilde / 2 : ℝ) : ℂ) •
        (linVecFieldOp (bdryProjOp B) (nessBsOp s u) -
          nessBsOp s (linVecFieldOp (bdryProjOp B) u)) := by
  have hsk := eucLinOf_skew hA₀ B.sum_mul_A₀_eq_zero
  simp only [driftOp_def, driftLin_def, linVecFieldOp_add_left, linVecFieldOp_neg_left,
    linVecFieldOp_smul_left, nessBsOp_sub, nessBsOp_add, nessBsOp_neg, nessBsOp_smul]
  rw [linVecFieldOp_nessBsOp_comm_of_skew hsk, lineDerivOp_nessBsOp_comm, smul_sub]
  abel

end DiffusionAndDriftOps

section FokkerPlanckOperator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Formal adjoint operator `P = -2 L_0^*` on Schwartz space over `EuclideanSpace ℝ ι`. -/
noncomputable def fpOp (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  -(∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j u)) -
    (2 : ℂ) • driftOp B hA₀ u - (2 * B.γTilde : ℂ) • u

/-- Sum-of-squares expansion of `ProbabilityTheory.fpOp`. -/
lemma fpOp_eq_neg_sum_sub (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    fpOp B hA₀ hX u =
      -(∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j u)) -
        (2 : ℂ) • driftOp B hA₀ u - (2 * B.γTilde : ℂ) • u := rfl

/-- Explicit expansion of `ProbabilityTheory.fpOp` into bulk, boundary, drift, and damping terms. -/
lemma fpOp_def (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    fpOp B hA₀ hX u =
      -(B.γ : ℂ) • (∑ k : κ,
          linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u)) -
      (B.γTilde * (B.TMinus : ℝ) : ℂ) •
        (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
          (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} u)) -
      (B.γTilde * (B.TPlus : ℝ) : ℂ) •
        (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
          (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u)) +
      (2 : ℂ) • linVecFieldOp (eucLinOf hA₀) u -
      (B.γTilde : ℂ) • linVecFieldOp (bdryProjOp B) u +
      (2 * B.τExt 0 : ℂ) • (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u) -
      (2 * B.γTilde : ℂ) • u := by
  have hsum : (∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j u)) =
      (B.γ : ℂ) • (∑ k : κ,
          linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u)) +
      (B.γTilde * (B.TMinus : ℝ) : ℂ) •
        (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
          (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} u)) +
      (B.γTilde * (B.TPlus : ℝ) : ℂ) •
        (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
          (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have hbulk : ∑ k : κ, diffOp B hX (Sum.inl k) (diffOp B hX (Sum.inl k) u) =
        (B.γ : ℂ) • (∑ k : κ,
          linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [diffOp_inl, linVecFieldOp_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt B.γ_nonneg]
    have hm : diffOp B hX (Sum.inr false) (diffOp B hX (Sum.inr false) u) =
        (B.γTilde * (B.TMinus : ℝ) : ℂ) •
          (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
            (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} u)) := by
      simp only [diffOp_inr_false, lineDerivOp_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg B.γTilde_pos.le B.TMinus.coe_nonneg)]
    have hp : diffOp B hX (Sum.inr true) (diffOp B hX (Sum.inr true) u) =
        (B.γTilde * (B.TPlus : ℝ) : ℂ) •
          (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
            (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u)) := by
      simp only [diffOp_inr_true, lineDerivOp_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg B.γTilde_pos.le B.TPlus.coe_nonneg)]
    rw [hbulk, hm, hp]
    abel
  have hdrift : (2 : ℂ) • driftOp B hA₀ u =
      -(2 : ℂ) • linVecFieldOp (eucLinOf hA₀) u +
      (B.γTilde : ℂ) • linVecFieldOp (bdryProjOp B) u -
      (2 * B.τExt 0 : ℂ) • (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u) := by
    rw [driftOp_def, driftLin_def, linVecFieldOp_add_left, linVecFieldOp_neg_left,
      linVecFieldOp_smul_left, smul_sub, smul_add, smul_neg, smul_smul, smul_smul]
    have hc : (2 : ℂ) * ((B.γTilde / 2 : ℝ) : ℂ) = (B.γTilde : ℂ) := by
      push_cast; ring
    rw [hc, neg_smul]
  rw [fpOp_eq_neg_sum_sub, hsum, hdrift]
  module

/-- Pointwise Fourier-space formula for `ProbabilityTheory.fpOp`. -/
lemma fourier_fpOp_apply (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) (ζ : EuclideanSpace ℝ ι) :
    (𝓕 (fpOp B hA₀ hX u)) ζ =
      -(B.γ : ℂ) * (∑ k : κ,
          linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) (𝓕 u)) ζ) +
      ((4 * Real.pi ^ 2 * B.γTilde *
          ((B.TMinus : ℝ) * (ζ B.iMinus) ^ 2 + (B.TPlus : ℝ) * (ζ B.iPlus) ^ 2) : ℝ) : ℂ) *
        (𝓕 u) ζ +
      (2 : ℂ) * linVecFieldOp (eucLinOf hA₀) (𝓕 u) ζ +
      (B.γTilde : ℂ) * linVecFieldOp (bdryProjOp B) (𝓕 u) ζ +
      (4 * Real.pi * Complex.I * (B.τExt 0 : ℂ) * (ζ B.iPlus : ℂ)) * (𝓕 u) ζ := by
  have hskewA : LinearMap.adjoint (eucLinOf hA₀) = -eucLinOf hA₀ :=
    eucLinOf_skew hA₀ B.sum_mul_A₀_eq_zero
  have htrA : linTrace (eucLinOf hA₀) = 0 := linTrace_skew hskewA
  have hFA : 𝓕 (linVecFieldOp (eucLinOf hA₀) u) = linVecFieldOp (eucLinOf hA₀) (𝓕 u) := by
    rw [fourier_linVecFieldOp, hskewA, htrA, linVecFieldOp_neg_left, neg_neg]
    simp
  have hFX : ∀ (k : κ) (v : 𝓢(EuclideanSpace ℝ ι, ℂ)),
      𝓕 (linVecFieldOp (eucLinOf (hX k)) v) = linVecFieldOp (eucLinOf (hX k)) (𝓕 v) := fun k v ↦ by
    have hsk := eucLinOf_skew (hX k) (B.sum_mul_X_eq_zero k)
    rw [fourier_linVecFieldOp, hsk, linTrace_skew hsk, linVecFieldOp_neg_left, neg_neg]
    simp
  have hFbdry : 𝓕 (linVecFieldOp (bdryProjOp B) u) =
      -linVecFieldOp (bdryProjOp B) (𝓕 u) - (2 : ℂ) • (𝓕 u) := by
    rw [fourier_linVecFieldOp, bdryProjOp_adjoint, linTrace_bdryProjOp B]
    norm_cast
  have hFsum : 𝓕 (∑ k : κ, linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u)) =
      ∑ k : κ, linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) (𝓕 u)) := by
    rw [show 𝓕 (∑ k : κ, linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u)) =
        (SchwartzMap.fourierTransformCLM ℂ) _ from rfl, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change 𝓕 (linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u)) = _
    rw [hFX, hFX]
  have hF2 : ∀ i : ι, (𝓕 (∂_{EuclideanSpace.single i (1 : ℝ)}
      (∂_{EuclideanSpace.single i (1 : ℝ)} u))) ζ =
      -((4 * Real.pi ^ 2 * (ζ i) ^ 2 : ℝ) : ℂ) * (𝓕 u) ζ := fun i ↦ by
    rw [fourier_lineDerivOp_apply, fourier_lineDerivOp_apply, euc_inner_single_right]
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (ζ i : ℂ) ^ 2 * (𝓕 u) ζ) * Complex.I_sq
  have hFfp : 𝓕 (fpOp B hA₀ hX u) =
      -(B.γ : ℂ) • 𝓕 (∑ k : κ,
          linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) u)) -
      (B.γTilde * (B.TMinus : ℝ) : ℂ) •
        𝓕 (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)}
          (∂_{EuclideanSpace.single B.iMinus (1 : ℝ)} u)) -
      (B.γTilde * (B.TPlus : ℝ) : ℂ) •
        𝓕 (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)}
          (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u)) +
      (2 : ℂ) • 𝓕 (linVecFieldOp (eucLinOf hA₀) u) -
      (B.γTilde : ℂ) • 𝓕 (linVecFieldOp (bdryProjOp B) u) +
      (2 * B.τExt 0 : ℂ) • 𝓕 (∂_{EuclideanSpace.single B.iPlus (1 : ℝ)} u) -
      (2 * B.γTilde : ℂ) • (𝓕 u) := by
    rw [fpOp_def]
    simp only [show ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), 𝓕 f = SchwartzMap.fourierTransformCLM ℂ f
      from fun _ ↦ rfl, map_sub, map_add, map_smul]
  rw [hFfp, hFsum, hFA, hFbdry]
  simp only [sub_apply, add_apply, neg_apply, smul_apply, sum_apply, smul_eq_mul]
  rw [hF2 B.iMinus, hF2 B.iPlus, fourier_lineDerivOp_apply, euc_inner_single_right]
  push_cast
  ring

lemma fpOp_nessBsOp_comm (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    fpOp B hA₀ hX (nessBsOp s u) - nessBsOp s (fpOp B hA₀ hX u) =
      -(B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) (nessBsOp s u) -
          nessBsOp s (linVecFieldOp (bdryProjOp B) u)) := by
  have hdiff_sum : (∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j (nessBsOp s u))) =
      nessBsOp s (∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j u)) := by
    have hsum_b : ∀ (t : Finset (κ ⊕ Bool)) (f : κ ⊕ Bool → 𝓢(EuclideanSpace ℝ ι, ℂ)),
        nessBsOp s (∑ j ∈ t, f j) = ∑ j ∈ t, nessBsOp s (f j) := fun t f ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp [nessBsOp]
      | insert a t ha ih => rw [Finset.sum_insert ha, nessBsOp_add, ih, Finset.sum_insert ha]
    rw [hsum_b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diffOp_nessBsOp_comm, diffOp_nessBsOp_comm]
  have h2d : (2 : ℂ) • driftOp B hA₀ (nessBsOp s u) - (2 : ℂ) • nessBsOp s (driftOp B hA₀ u) =
      (B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) (nessBsOp s u) -
          nessBsOp s (linVecFieldOp (bdryProjOp B) u)) := by
    rw [← smul_sub, driftOp_nessBsOp_comm B hA₀ s u, smul_smul,
      show (2 : ℂ) * ((B.γTilde / 2 : ℝ) : ℂ) = (B.γTilde : ℂ) by push_cast; ring]
  simp only [fpOp_eq_neg_sum_sub, nessBsOp_sub, nessBsOp_neg, nessBsOp_smul]
  rw [hdiff_sum, neg_smul, ← h2d]
  abel

lemma fpOp_nessBsOp_lineDerivOp_comm (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    (s : ℝ) (v : EuclideanSpace ℝ ι) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    fpOp B hA₀ hX (nessBsOp s (∂_{v} u)) - nessBsOp s (∂_{v} (fpOp B hA₀ hX u)) =
      (∑ j : κ ⊕ Bool,
        (diffOp B hX j (nessBsOp s (∂_{diffLin B hX j v} u)) +
          nessBsOp s (∂_{diffLin B hX j v} (diffOp B hX j u)))) -
      (B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) (nessBsOp s (∂_{v} u)) -
          nessBsOp s (linVecFieldOp (bdryProjOp B) (∂_{v} u))) +
      (2 : ℂ) • nessBsOp s (∂_{driftLin B hA₀ v} u) := by
  have hsum_d : ∀ (t : Finset (κ ⊕ Bool)) (f : κ ⊕ Bool → 𝓢(EuclideanSpace ℝ ι, ℂ)),
      nessBsOp s (∂_{v} (∑ j ∈ t, f j)) = ∑ j ∈ t, nessBsOp s (∂_{v} (f j)) := fun t f ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp [nessBsOp]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, lineDerivOp_add, nessBsOp_add, ih, Finset.sum_insert ha]
  have h1 : ∀ j : κ ⊕ Bool,
      nessBsOp s (∂_{v} (diffOp B hX j (diffOp B hX j u))) -
        diffOp B hX j (diffOp B hX j (nessBsOp s (∂_{v} u))) =
      diffOp B hX j (nessBsOp s (∂_{diffLin B hX j v} u)) +
        nessBsOp s (∂_{diffLin B hX j v} (diffOp B hX j u)) := fun j ↦ by
    have hc1 : diffOp B hX j (∂_{v} u) = ∂_{v} (diffOp B hX j u) - ∂_{diffLin B hX j v} u := by
      rw [← lineDerivOp_diffOp_comm B hX j v u]
      abel
    have hc2 : diffOp B hX j (∂_{v} (diffOp B hX j u)) =
        ∂_{v} (diffOp B hX j (diffOp B hX j u)) - ∂_{diffLin B hX j v} (diffOp B hX j u) := by
      rw [← lineDerivOp_diffOp_comm B hX j v (diffOp B hX j u)]
      abel
    rw [diffOp_nessBsOp_comm, diffOp_nessBsOp_comm, hc1, diffOp_sub, hc2,
      nessBsOp_sub, nessBsOp_sub, diffOp_nessBsOp_comm]
    abel
  have h2 : (2 : ℂ) • driftOp B hA₀ (nessBsOp s (∂_{v} u)) -
      (2 : ℂ) • nessBsOp s (∂_{v} (driftOp B hA₀ u)) =
      (B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) (nessBsOp s (∂_{v} u)) -
          nessBsOp s (linVecFieldOp (bdryProjOp B) (∂_{v} u))) -
      (2 : ℂ) • nessBsOp s (∂_{driftLin B hA₀ v} u) := by
    have hdb := driftOp_nessBsOp_comm B hA₀ s (∂_{v} u)
    have hdl : driftOp B hA₀ (∂_{v} u) - ∂_{v} (driftOp B hA₀ u) = -∂_{driftLin B hA₀ v} u := by
      rw [← lineDerivOp_driftOp_comm B hA₀ v u]
      abel
    have hcomb : driftOp B hA₀ (nessBsOp s (∂_{v} u)) - nessBsOp s (∂_{v} (driftOp B hA₀ u)) =
        ((B.γTilde / 2 : ℝ) : ℂ) •
          (linVecFieldOp (bdryProjOp B) (nessBsOp s (∂_{v} u)) -
            nessBsOp s (linVecFieldOp (bdryProjOp B) (∂_{v} u))) -
        nessBsOp s (∂_{driftLin B hA₀ v} u) := by
      calc driftOp B hA₀ (nessBsOp s (∂_{v} u)) - nessBsOp s (∂_{v} (driftOp B hA₀ u))
          = (driftOp B hA₀ (nessBsOp s (∂_{v} u)) - nessBsOp s (driftOp B hA₀ (∂_{v} u))) +
            nessBsOp s (driftOp B hA₀ (∂_{v} u) - ∂_{v} (driftOp B hA₀ u)) := by
              rw [nessBsOp_sub]; abel
        _ = _ := by rw [hdb, hdl, nessBsOp_neg]; abel
    rw [← smul_sub, hcomb, smul_sub, smul_smul,
      show (2 : ℂ) * ((B.γTilde / 2 : ℝ) : ℂ) = (B.γTilde : ℂ) by push_cast; ring]
  have hsum_eq : (∑ j : κ ⊕ Bool, nessBsOp s (∂_{v} (diffOp B hX j (diffOp B hX j u)))) -
      (∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j (nessBsOp s (∂_{v} u)))) =
      ∑ j : κ ⊕ Bool,
        (diffOp B hX j (nessBsOp s (∂_{diffLin B hX j v} u)) +
          nessBsOp s (∂_{diffLin B hX j v} (diffOp B hX j u))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ h1 j
  simp only [fpOp_eq_neg_sum_sub, lineDerivOp_sub_schwartz, lineDerivOp_neg, lineDerivOp_smul,
    nessBsOp_sub, nessBsOp_neg, nessBsOp_smul, hsum_d]
  rw [← hsum_eq]
  have h2' :
      -(2 : ℂ) • driftOp B hA₀ (nessBsOp s (∂_{v} u)) +
        (2 : ℂ) • nessBsOp s (∂_{v} (driftOp B hA₀ u)) =
      -(B.γTilde : ℂ) •
        (linVecFieldOp (bdryProjOp B) (nessBsOp s (∂_{v} u)) -
          nessBsOp s (linVecFieldOp (bdryProjOp B) (∂_{v} u))) +
      (2 : ℂ) • nessBsOp s (∂_{driftLin B hA₀ v} u) := by
    have hneg := congrArg Neg.neg h2
    rw [neg_sub, neg_sub] at hneg
    calc -(2 : ℂ) • driftOp B hA₀ (nessBsOp s (∂_{v} u)) +
            (2 : ℂ) • nessBsOp s (∂_{v} (driftOp B hA₀ u))
        = (2 : ℂ) • nessBsOp s (∂_{v} (driftOp B hA₀ u)) -
            (2 : ℂ) • driftOp B hA₀ (nessBsOp s (∂_{v} u)) := by module
      _ = (2 : ℂ) • nessBsOp s (∂_{driftLin B hA₀ v} u) -
            (B.γTilde : ℂ) •
              (linVecFieldOp (bdryProjOp B) (nessBsOp s (∂_{v} u)) -
                nessBsOp s (linVecFieldOp (bdryProjOp B) (∂_{v} u))) := hneg
      _ = _ := by module
  calc -∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j (nessBsOp s (∂_{v} u))) -
          (2 : ℂ) • driftOp B hA₀ (nessBsOp s (∂_{v} u)) -
          (2 * B.γTilde : ℂ) • nessBsOp s (∂_{v} u) -
          (-∑ j : κ ⊕ Bool, nessBsOp s (∂_{v} (diffOp B hX j (diffOp B hX j u))) -
            (2 : ℂ) • nessBsOp s (∂_{v} (driftOp B hA₀ u)) -
            (2 * B.γTilde : ℂ) • nessBsOp s (∂_{v} u))
      = (∑ j : κ ⊕ Bool, nessBsOp s (∂_{v} (diffOp B hX j (diffOp B hX j u))) -
          ∑ j : κ ⊕ Bool, diffOp B hX j (diffOp B hX j (nessBsOp s (∂_{v} u)))) +
          (-(2 : ℂ) • driftOp B hA₀ (nessBsOp s (∂_{v} u)) +
            (2 : ℂ) • nessBsOp s (∂_{v} (driftOp B hA₀ u))) := by module
    _ = _ := by rw [h2']; module

end FokkerPlanckOperator

end ProbabilityTheory
