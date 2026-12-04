/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.BoundaryFlattening
public import TauCeti.Analysis.Fourier.HessianMultiplier
public import TauCeti.Analysis.Fourier.RieszTransform.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Half-Space Extension Operators and $L^p$ Multiplier Extensions

This module provides the foundational $L^p$-bounded linear operators on the split half-space
$H = \{(y_0, y') \in \mathbb{R} \times \mathbb{R}^2 : y_0 > 0\}$ used to construct the explicit
half-space Stokes solution operator:

1. Orthonormal bases on `Euclid2` and `Half3`, together with the half-space restriction,
   zero-extension, and odd-reflection operators `restrictH`, `extZeroH`, and `extOddH` on
   $L^p$ ($1 \le p \le \infty$).
2. A general $L^2 \to L^p$ extension operator `extendL2ToLp` built from ball-and-height
   truncation, with universal sequence convergence and cross-exponent consistency on
   $L^{p_1} \cap L^{p_2}$.
3. The $L^p$-extended whole-space Hessian multipliers `hessianMultLp` ($1 < p < \infty$)
   on any nontrivial finite-dimensional real inner product space.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace TauCeti.PDE

/-! ### Section 1: Half-Space Geometry, Bases, and Reflection Operators -/

section HalfSpaceGeometry

/-- The open upper half-space $H = \{y \in \mathbb{R} \times \mathbb{R}^2 : y_0 > 0\}$
inside `Half3`. -/
def halfSpaceSet : Set Half3 :=
  (normalHalfSpace (E := Euclid2) 0 : Set Half3)

@[simp]
theorem mem_halfSpaceSet (y : Half3) : y ∈ halfSpaceSet ↔ 0 < y.fst := by
  rw [halfSpaceSet, SetLike.mem_coe, mem_normalHalfSpace]

theorem isOpen_halfSpaceSet : IsOpen halfSpaceSet :=
  (normalHalfSpace (E := Euclid2) 0).isOpen

theorem measurableSet_halfSpaceSet : MeasurableSet halfSpaceSet :=
  isOpen_halfSpaceSet.measurableSet

/-- Standard orthonormal basis of the tangential plane $\mathbb{R}^2$. -/
def euclid2Basis : OrthonormalBasis (Fin 2) ℝ Euclid2 :=
  EuclideanSpace.basisFun (Fin 2) ℝ

@[simp]
theorem euclid2Basis_apply (i : Fin 2) :
    euclid2Basis i = EuclideanSpace.single i 1 := by
  simp [euclid2Basis]

/-- Standard orthonormal basis of `Euclid3`. -/
def euclid3Basis : OrthonormalBasis (Fin 3) ℝ Euclid3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

@[simp]
theorem euclid3Basis_apply (a : Fin 3) :
    euclid3Basis a = EuclideanSpace.single a 1 := by
  simp [euclid3Basis]

theorem inner_euclid3Basis (x : Euclid3) (a : Fin 3) :
    ⟪x, euclid3Basis a⟫_ℝ = x a := by
  rw [euclid3Basis_apply, EuclideanSpace.inner_single_right]
  simp

/-- Linear isometry equivalence sending $x \in \mathbb{R}^3$ to
$(x_0, (x_1, x_2)) \in \mathrm{Half3}$, so coordinate $0$ is normal and $1, 2$ are tangential. -/
def half3Perm : Euclid3 ≃ₗᵢ[ℝ] Half3 where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])
  invFun y := WithLp.toLp 2 ![y.fst, y.snd 0, y.snd 1]
  left_inv x := by
    ext i; fin_cases i <;> rfl
  right_inv y := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])‖ = ‖x‖
    have h1 : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])‖ ^ 2 =
        ‖x 0‖ ^ 2 + (‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
    have h2 : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three]
    have hsq : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])‖ ^ 2 = ‖x‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (x 0, WithLp.toLp 2 ![x 1, x 2])), norm_nonneg x]

/-- Orthonormal basis of `Half3` with index $0$ normal and indices $1, 2$ tangential. -/
def half3Basis : OrthonormalBasis (Fin 3) ℝ Half3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).map half3Perm

@[simp]
theorem half3Basis_zero : half3Basis 0 = WithLp.toLp 2 (1, (0 : Euclid2)) := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [half3Basis, half3Perm]
  · ext i; fin_cases i <;> simp [half3Basis, half3Perm]

@[simp]
theorem half3Basis_one : half3Basis 1 = WithLp.toLp 2 (0, euclid2Basis 0) := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [half3Basis, half3Perm]
  · ext i; fin_cases i <;> simp [half3Basis, half3Perm, euclid2Basis]

@[simp]
theorem half3Basis_two : half3Basis 2 = WithLp.toLp 2 (0, euclid2Basis 1) := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [half3Basis, half3Perm]
  · ext i; fin_cases i <;> simp [half3Basis, half3Perm, euclid2Basis]

theorem inner_half3Basis_zero (y : Half3) : ⟪y, half3Basis 0⟫_ℝ = y.fst := by
  rw [half3Basis_zero, WithLp.prod_inner_apply]
  simp

theorem inner_half3Basis_one (y : Half3) : ⟪y, half3Basis 1⟫_ℝ = y.snd 0 := by
  rw [half3Basis_one, WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_right]

theorem inner_half3Basis_two (y : Half3) : ⟪y, half3Basis 2⟫_ℝ = y.snd 1 := by
  rw [half3Basis_two, WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_right]

theorem norm_half3Basis (a : Fin 3) : ‖half3Basis a‖ = 1 :=
  half3Basis.orthonormal.1 a

/-- Restriction from $L^p(\mathrm{Half3}; \mathbb{C})$ to $L^p(H; \mathbb{C})$. -/
def restrictH (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume : Measure Half3) →L[ℂ] Lp ℂ p (volume.restrict halfSpaceSet) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).restrict halfSpaceSet).toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        have h1 := ((Lp.memLp (f + g)).restrict halfSpaceSet).coeFn_toLp
        have h2 := ((Lp.memLp f).restrict halfSpaceSet).coeFn_toLp
        have h3 := ((Lp.memLp g).restrict halfSpaceSet).coeFn_toLp
        have hadd := Lp.coeFn_add f g
        have hadd' := Lp.coeFn_add (((Lp.memLp f).restrict halfSpaceSet).toLp f)
          (((Lp.memLp g).restrict halfSpaceSet).toLp g)
        filter_upwards [h1, h2, h3, ae_restrict_of_ae hadd, hadd'] with x hx1 hx2 hx3 hxa hxa'
        rw [hx1, hxa, hxa', Pi.add_apply, Pi.add_apply, hx2, hx3]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have h1 := ((Lp.memLp (c • f)).restrict halfSpaceSet).coeFn_toLp
        have h2 := ((Lp.memLp f).restrict halfSpaceSet).coeFn_toLp
        have hsm := Lp.coeFn_smul c f
        have hsm' := Lp.coeFn_smul c (((Lp.memLp f).restrict halfSpaceSet).toLp f)
        filter_upwards [h1, h2, ae_restrict_of_ae hsm, hsm'] with x hx1 hx2 hxs hxs'
        simp only [RingHom.id_apply] at hxs' ⊢
        rw [hx1, hxs, hxs', Pi.smul_apply, Pi.smul_apply, hx2] }
    1
    (fun f ↦ by
      change ‖((Lp.memLp f).restrict halfSpaceSet).toLp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      rw [eLpNorm_congr_ae (((Lp.memLp f).restrict halfSpaceSet).coeFn_toLp)]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem coeFn_restrictH {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p (volume : Measure Half3)) :
    (restrictH p f : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] (f : Half3 → ℂ) :=
  ((Lp.memLp f).restrict halfSpaceSet).coeFn_toLp

theorem norm_restrictH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖restrictH p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Extension by zero from $L^p(H; \mathbb{C})$ to $L^p(\mathrm{Half3}; \mathbb{C})$. -/
def extZeroH (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume.restrict halfSpaceSet) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
          (Lp.memLp f)).toLp (halfSpaceSet.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hfg := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1
          (Lp.coeFn_add f g)
        have h1 := ((memLp_indicator_iff_restrict
          measurableSet_halfSpaceSet.nullMeasurableSet).2 (Lp.memLp (f + g))).coeFn_toLp
        have h2 := ((memLp_indicator_iff_restrict
          measurableSet_halfSpaceSet.nullMeasurableSet).2 (Lp.memLp f)).coeFn_toLp
        have h3 := ((memLp_indicator_iff_restrict
          measurableSet_halfSpaceSet.nullMeasurableSet).2 (Lp.memLp g)).coeFn_toLp
        have hadd := Lp.coeFn_add
          (((memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
            (Lp.memLp f)).toLp (halfSpaceSet.indicator f))
          (((memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
            (Lp.memLp g)).toLp (halfSpaceSet.indicator g))
        filter_upwards [h1, h2, h3, hfg, hadd] with x hx1 hx2 hx3 hxg hxa
        rw [hx1, hxg, hxa, Pi.add_apply, hx2, hx3]
        by_cases hx : x ∈ halfSpaceSet <;> simp [hx]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have hcf := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1
          (Lp.coeFn_smul c f)
        have h1 := ((memLp_indicator_iff_restrict
          measurableSet_halfSpaceSet.nullMeasurableSet).2 (Lp.memLp (c • f))).coeFn_toLp
        have h2 := ((memLp_indicator_iff_restrict
          measurableSet_halfSpaceSet.nullMeasurableSet).2 (Lp.memLp f)).coeFn_toLp
        have hsm := Lp.coeFn_smul c
          (((memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
            (Lp.memLp f)).toLp (halfSpaceSet.indicator f))
        filter_upwards [h1, h2, hcf, hsm] with x hx1 hx2 hxc hxs
        simp only [RingHom.id_apply] at hxs ⊢
        rw [hx1, hxc, hxs, Pi.smul_apply, hx2]
        by_cases hx : x ∈ halfSpaceSet <;> simp [hx] }
    1
    (fun f ↦ by
      change ‖((memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
        (Lp.memLp f)).toLp (halfSpaceSet.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      have h1 := ((memLp_indicator_iff_restrict
        measurableSet_halfSpaceSet.nullMeasurableSet).2 (Lp.memLp f)).coeFn_toLp
      rw [eLpNorm_congr_ae h1,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpaceSet.nullMeasurableSet])

theorem coeFn_extZeroH {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict halfSpaceSet)) :
    (extZeroH p f : Half3 → ℂ) =ᵐ[volume] halfSpaceSet.indicator (f : Half3 → ℂ) :=
  ((memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
    (Lp.memLp f)).coeFn_toLp

theorem norm_extZeroH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖extZeroH p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Odd reflection extension from $L^p(H; \mathbb{C})$ to $L^p(\mathrm{Half3}; \mathbb{C})$ across
the hyperplane $\{y_0 = 0\}$. -/
def extOddH (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (volume.restrict halfSpaceSet) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
  (ContinuousLinearMap.id ℂ _ -
    (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0)).toContinuousLinearMap).comp
    (extZeroH p)

theorem coeFn_extOddH {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict halfSpaceSet)) :
    (extOddH p f : Half3 → ℂ) =ᵐ[volume] fun y ↦
      halfSpaceSet.indicator (f : Half3 → ℂ) y -
        halfSpaceSet.indicator (f : Half3 → ℂ) (normalReflection Euclid2 0 y) := by
  let g := extZeroH p f
  have hsub := Lp.coeFn_sub g
    (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0) g)
  have hcomp :
      (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
        (measurePreserving_normalReflection (E := Euclid2) 0) g : Half3 → ℂ) =ᵐ[volume]
        (g : Half3 → ℂ) ∘ (normalReflection Euclid2 0) :=
    Lp.coeFn_compMeasurePreserving g (measurePreserving_normalReflection (E := Euclid2) 0)
  have hg := coeFn_extZeroH f
  have hgρ :=
    (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [hsub, hcomp, hg, hgρ] with y h1 h2 h3 h4
  change (g - Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
    (measurePreserving_normalReflection (E := Euclid2) 0) g) y = _
  rw [h1, Pi.sub_apply, h2, Function.comp_apply, h3]
  simp only [Function.comp_apply] at h4
  rw [h4]

theorem norm_extOddH_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖extOddH p‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let g := extZeroH p f
  let R : Lp ℂ p (volume : Measure Half3) →ₗᵢ[ℂ] Lp ℂ p (volume : Measure Half3) :=
    Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0)
  have h1 : ‖g - R g‖ ≤ ‖g‖ + ‖R g‖ := norm_sub_le _ _
  have h2 : ‖R g‖ = ‖g‖ := R.norm_map g
  have h3 : ‖g‖ ≤ ‖f‖ :=
    ((extZeroH p).le_opNorm f).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_extZeroH_le p) (norm_nonneg f))
  change ‖g - R g‖ ≤ 2 * ‖f‖
  linarith

end HalfSpaceGeometry

/-! ### Section 2: General $L^2 \to L^p$ Extension via Ball-and-Height Truncation -/

section ExtendL2ToLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- Truncate $f : E \to \mathbb{C}$ to the closed ball $\overline{B(0, n)}$ and height
$\|f(x)\| \le n$. -/
def truncBall (n : ℕ) (f : E → ℂ) (x : E) : ℂ :=
  (closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}).indicator f x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncBall_apply (n : ℕ) (f : E → ℂ) (x : E) :
    truncBall n f x =
      (closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}).indicator f x := by rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] in
theorem aestronglyMeasurable_truncBall {f : E → ℂ} (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    AEStronglyMeasurable (truncBall n f) μ := by
  let g : E → ℂ := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hmeas_set : MeasurableSet (closedBall (0 : E) (n : ℝ) ∩ {x | ‖g x‖ ≤ (n : ℝ)}) :=
    isClosed_closedBall.measurableSet.inter (measurableSet_le hg.norm.measurable measurable_const)
  have hg_trunc : StronglyMeasurable (truncBall n g) := hg.indicator hmeas_set
  refine hg_trunc.aestronglyMeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  have hgx : g x = f x := hx.symm
  have hmem : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖g y‖ ≤ (n : ℝ)} ↔
      x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)} := by
    simp [hgx]
  by_cases h : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}
  · rw [truncBall, truncBall, Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h, hgx]
  · rw [truncBall, truncBall, Set.indicator_of_notMem (mt hmem.1 h), Set.indicator_of_notMem h]

theorem memLp_truncBall {f : E → ℂ} (hf : AEStronglyMeasurable f μ) (n : ℕ)
    (r : ℝ≥0∞) : MemLp (truncBall n f) r μ := by
  have hfin : μ (closedBall (0 : E) (n : ℝ)) ≠ ∞ :=
    (isCompact_closedBall (0 : E) (n : ℝ)).measure_lt_top.ne
  have hmeas_ball : MeasurableSet (closedBall (0 : E) (n : ℝ)) :=
    isClosed_closedBall.measurableSet
  have hbound : MemLp ((closedBall (0 : E) (n : ℝ)).indicator (fun _ : E ↦ (n : ℝ))) r μ :=
    memLp_indicator_const r hmeas_ball.nullMeasurableSet (n : ℝ) (Or.inr hfin)
  refine hbound.mono (aestronglyMeasurable_truncBall hf n) (ae_of_all _ fun x ↦ ?_)
  by_cases h : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}
  · simp only [truncBall, Set.indicator_of_mem h, Set.indicator_of_mem h.1,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact h.2
  · by_cases hx : x ∈ closedBall (0 : E) (n : ℝ)
    · simp [truncBall, h, hx]
    · simp [truncBall, h, hx]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] in
theorem tendsto_eLpNorm_truncBall {p : ℝ≥0∞} (hpt : p ≠ ∞) {f : E → ℂ}
    (hf : MemLp f p μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (truncBall n f - f) p μ) atTop (𝓝 0) := by
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hpt
    (Eventually.of_forall fun n ↦ aestronglyMeasurable_truncBall hf.aestronglyMeasurable n)
    hf (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · rw [ENNReal.coe_one, one_mul]
    by_cases h : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)}
    · simp [truncBall, h]
    · simp [truncBall, h]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max ‖x‖ ‖f x‖))] with n hn
    have hnx : ‖x‖ ≤ (n : ℝ) := (le_max_left _ _).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast hn))
    have hnf : ‖f x‖ ≤ (n : ℝ) := (le_max_right _ _).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast hn))
    have hmem : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)} :=
      ⟨by simpa [mem_closedBall_zero_iff] using hnx, hnf⟩
    simp [truncBall, hmem]

/-- For a bounded operator $T_2$ on $L^2(\mu)$ satisfying an $L^p$ bound
$\|T_2 g\|_p \le C \|g\|_p$, the canonical limit of $T_2(\mathrm{truncBall}_n f)$ in
$L^p(\mu)$. -/
private def extendL2ToLpFun (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ)
    (f : Lp ℂ p μ) : Lp ℂ p μ :=
  let seq : ℕ → Lp ℂ p μ := fun n ↦
    let g₂ : Lp ℂ 2 μ := (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).toLp (truncBall n f)
    have hgp : MemLp (g₂ : E → ℂ) p μ :=
      (memLp_truncBall (Lp.aestronglyMeasurable f) n p).ae_eq
        (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).coeFn_toLp.symm
    have hTg : MemLp (T₂ g₂ : E → ℂ) p μ :=
      (hbd g₂).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgp.eLpNorm_lt_top)
    hTg.toLp (T₂ g₂)
  limUnder atTop seq

private theorem tendsto_extendL2ToLpFun_of_tendsto (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ)
    (f : Lp ℂ p μ) (g : ℕ → Lp ℂ 2 μ) (_hgp : ∀ n, MemLp (g n : E → ℂ) p μ)
    (hg_lim : Tendsto
      (fun n ↦ eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦
        eLpNorm ((T₂ (g n) : E → ℂ) - (extendL2ToLpFun T₂ hbd f : E → ℂ)) p μ)
      atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let t₂ : ℕ → Lp ℂ 2 μ := fun n ↦
    (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).toLp (truncBall n f)
  have ht₂_ae : ∀ n, (t₂ n : E → ℂ) =ᵐ[μ] truncBall n f := fun n ↦
    (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).coeFn_toLp
  have ht₂_p : ∀ n, MemLp (t₂ n : E → ℂ) p μ := fun n ↦
    (memLp_truncBall (Lp.aestronglyMeasurable f) n p).ae_eq (ht₂_ae n).symm
  have hTt₂_p : ∀ n, MemLp (T₂ (t₂ n) : E → ℂ) p μ := fun n ↦
    (hbd (t₂ n)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ht₂_p n).eLpNorm_lt_top)
  let seq : ℕ → Lp ℂ p μ := fun n ↦ (hTt₂_p n).toLp (T₂ (t₂ n))
  have hseq_ae : ∀ n, (seq n : E → ℂ) =ᵐ[μ] (T₂ (t₂ n) : E → ℂ) := fun n ↦
    (hTt₂_p n).coeFn_toLp
  have hseq_sub_le : ∀ n m, ‖seq n - seq m‖ ≤
      (C : ℝ) * (eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
        eLpNorm (truncBall m f - (f : E → ℂ)) p μ).toReal := by
    intro n m
    have hdiff_ae : ((seq n - seq m : Lp ℂ p μ) : E → ℂ) =ᵐ[μ]
        (T₂ (t₂ n - t₂ m) : E → ℂ) := by
      filter_upwards [Lp.coeFn_sub (seq n) (seq m), hseq_ae n, hseq_ae m,
        Lp.coeFn_sub (T₂ (t₂ n)) (T₂ (t₂ m))] with x h1 h2 h3 h4
      rw [map_sub, h1, Pi.sub_apply, h2, h3, ← Pi.sub_apply, ← h4]
    have ht_diff_ae : ((t₂ n - t₂ m : Lp ℂ 2 μ) : E → ℂ) =ᵐ[μ]
        (truncBall n f - (f : E → ℂ)) - (truncBall m f - (f : E → ℂ)) := by
      filter_upwards [Lp.coeFn_sub (t₂ n) (t₂ m), ht₂_ae n, ht₂_ae m] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      simp [sub_sub_sub_cancel_right]
    have he1 : eLpNorm (seq n - seq m) p μ ≤
        (C : ℝ≥0∞) * (eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
          eLpNorm (truncBall m f - (f : E → ℂ)) p μ) := by
      calc eLpNorm (seq n - seq m) p μ
          = eLpNorm (T₂ (t₂ n - t₂ m)) p μ := eLpNorm_congr_ae hdiff_ae
        _ ≤ (C : ℝ≥0∞) * eLpNorm (t₂ n - t₂ m) p μ := hbd (t₂ n - t₂ m)
        _ = (C : ℝ≥0∞) *
              eLpNorm ((truncBall n f - (f : E → ℂ)) -
                (truncBall m f - (f : E → ℂ))) p μ := by
            rw [eLpNorm_congr_ae ht_diff_ae]
        _ ≤ (C : ℝ≥0∞) * (eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
              eLpNorm (truncBall m f - (f : E → ℂ)) p μ) := by
            gcongr
            exact eLpNorm_sub_le hp1
    have hfin_sum : eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
        eLpNorm (truncBall m f - (f : E → ℂ)) p μ ≠ ∞ := by
      have h1 := ((memLp_truncBall (Lp.aestronglyMeasurable f) n p).sub (Lp.memLp f)).eLpNorm_lt_top
      have h2 := ((memLp_truncBall (Lp.aestronglyMeasurable f) m p).sub (Lp.memLp f)).eLpNorm_lt_top
      exact ENNReal.add_ne_top.2 ⟨h1.ne, h2.ne⟩
    rw [Lp.norm_def]
    calc (eLpNorm (seq n - seq m) p μ).toReal
        ≤ ((C : ℝ≥0∞) *
            (eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
              eLpNorm (truncBall m f - (f : E → ℂ)) p μ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_sum) he1
      _ = (C : ℝ) * (eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
            eLpNorm (truncBall m f - (f : E → ℂ)) p μ).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  have ht_lim : Tendsto (fun n ↦ eLpNorm (truncBall n f - (f : E → ℂ)) p μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_truncBall hpt (Lp.memLp f)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ≥0∞ := ENNReal.ofReal (ε / (2 * ((C : ℝ) + 1)))
    have hδ : 0 < δ := ENNReal.ofReal_pos.2 (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 ht_lim) δ hδ)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hn' := hN n hn
    have hm' := hN m hm
    have hsum_le : eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
        eLpNorm (truncBall m f - (f : E → ℂ)) p μ ≤ δ + δ :=
      add_le_add hn' hm'
    have hsum_real : (eLpNorm (truncBall n f - (f : E → ℂ)) p μ +
        eLpNorm (truncBall m f - (f : E → ℂ)) p μ).toReal ≤
        2 * (ε / (2 * ((C : ℝ) + 1))) := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.ofReal_ne_top⟩) hsum_le
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (div_pos hε (by positivity)).le] at h1
      linarith
    calc ‖seq n - seq m‖
        ≤ (C : ℝ) * (2 * (ε / (2 * ((C : ℝ) + 1)))) :=
          (hseq_sub_le n m).trans (mul_le_mul_of_nonneg_left hsum_real (NNReal.coe_nonneg C))
      _ = ((C : ℝ) / ((C : ℝ) + 1)) * ε := by field_simp
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) hε
      _ = ε := one_mul ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_eq : extendL2ToLpFun T₂ hbd f = L := hL.limUnder_eq
  rw [hL_eq]
  have hL_eLp : Tendsto
      (fun n ↦ eLpNorm ((seq n : E → ℂ) - (L : E → ℂ)) p μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' seq L).1 hL
  have hstep : ∀ n, eLpNorm ((T₂ (g n) : E → ℂ) - (L : E → ℂ)) p μ ≤
      (C : ℝ≥0∞) * (eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ +
          eLpNorm (truncBall n f - (f : E → ℂ)) p μ) +
        eLpNorm ((seq n : E → ℂ) - (L : E → ℂ)) p μ := fun n ↦ by
    have hsplit : ((T₂ (g n) : E → ℂ) - (L : E → ℂ)) =ᵐ[μ]
        (T₂ (g n - t₂ n) : E → ℂ) + ((seq n : E → ℂ) - (L : E → ℂ)) := by
      filter_upwards [Lp.coeFn_sub (T₂ (g n)) (T₂ (t₂ n)), hseq_ae n] with x h1 h2
      simp only [Pi.sub_apply, Pi.add_apply, map_sub]
      rw [h1, Pi.sub_apply, h2]
      ring
    have hgt : ((g n - t₂ n : Lp ℂ 2 μ) : E → ℂ) =ᵐ[μ]
        ((g n : E → ℂ) - (f : E → ℂ)) - (truncBall n f - (f : E → ℂ)) := by
      filter_upwards [Lp.coeFn_sub (g n) (t₂ n), ht₂_ae n] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
      simp [sub_sub_sub_cancel_right]
    calc eLpNorm ((T₂ (g n) : E → ℂ) - (L : E → ℂ)) p μ
        = eLpNorm ((T₂ (g n - t₂ n) : E → ℂ) +
            ((seq n : E → ℂ) - (L : E → ℂ))) p μ :=
          eLpNorm_congr_ae hsplit
      _ ≤ eLpNorm (T₂ (g n - t₂ n)) p μ +
            eLpNorm ((seq n : E → ℂ) - (L : E → ℂ)) p μ :=
          eLpNorm_add_le hp1
      _ ≤ (C : ℝ≥0∞) * eLpNorm (g n - t₂ n) p μ +
            eLpNorm ((seq n : E → ℂ) - (L : E → ℂ)) p μ := by
          gcongr; exact hbd _
      _ = (C : ℝ≥0∞) * eLpNorm (((g n : E → ℂ) - (f : E → ℂ)) -
              (truncBall n f - (f : E → ℂ))) p μ +
            eLpNorm ((seq n : E → ℂ) - (L : E → ℂ)) p μ := by rw [eLpNorm_congr_ae hgt]
      _ ≤ (C : ℝ≥0∞) * (eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ +
              eLpNorm (truncBall n f - (f : E → ℂ)) p μ) +
            eLpNorm ((seq n : E → ℂ) - (L : E → ℂ)) p μ := by
          gcongr
          exact eLpNorm_sub_le hp1
  have hrhs : Tendsto (fun n ↦
      (C : ℝ≥0∞) * (eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ +
          eLpNorm (truncBall n f - (f : E → ℂ)) p μ) +
        eLpNorm ((seq n : E → ℂ) - (L : E → ℂ)) p μ) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ +
        eLpNorm (truncBall n f - (f : E → ℂ)) p μ) atTop (𝓝 (0 + 0)) := hg_lim.add ht_lim
    rw [add_zero] at hsum
    have hmul : Tendsto (fun n ↦ (C : ℝ≥0∞) *
        (eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ +
          eLpNorm (truncBall n f - (f : E → ℂ)) p μ)) atTop (𝓝 ((C : ℝ≥0∞) * 0)) :=
      ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hmul
    simpa only [add_zero] using hmul.add hL_eLp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le) hstep

/-- Extension of an $L^2(\mu)$ bounded operator $T_2$ satisfying an $L^p$ bound
$\|T_2 g\|_p \le C \|g\|_p$ ($1 \le p < \infty$) to a bounded linear operator on $L^p(\mu)$. -/
def extendL2ToLp (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  LinearMap.mkContinuous
    { toFun := extendL2ToLpFun T₂ hbd
      map_add' := fun f₁ f₂ ↦ by
        have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
        let g₁ : ℕ → Lp ℂ 2 μ := fun n ↦
          (memLp_truncBall (Lp.aestronglyMeasurable f₁) n 2).toLp (truncBall n f₁)
        let g₂ : ℕ → Lp ℂ 2 μ := fun n ↦
          (memLp_truncBall (Lp.aestronglyMeasurable f₂) n 2).toLp (truncBall n f₂)
        have hg₁_lim : Tendsto
            (fun n ↦ eLpNorm ((g₁ n : E → ℂ) - (f₁ : E → ℂ)) p μ)
            atTop (𝓝 0) := by
          refine (tendsto_eLpNorm_truncBall hpt (Lp.memLp f₁)).congr fun n ↦ ?_
          exact eLpNorm_congr_ae
            (((memLp_truncBall (Lp.aestronglyMeasurable f₁) n 2).coeFn_toLp.symm).sub
              EventuallyEq.rfl)
        have hg₂_lim : Tendsto
            (fun n ↦ eLpNorm ((g₂ n : E → ℂ) - (f₂ : E → ℂ)) p μ)
            atTop (𝓝 0) := by
          refine (tendsto_eLpNorm_truncBall hpt (Lp.memLp f₂)).congr fun n ↦ ?_
          exact eLpNorm_congr_ae
            (((memLp_truncBall (Lp.aestronglyMeasurable f₂) n 2).coeFn_toLp.symm).sub
              EventuallyEq.rfl)
        have hsum_lim : Tendsto (fun n ↦ eLpNorm (((g₁ n + g₂ n : Lp ℂ 2 μ) : E → ℂ) -
            ((f₁ + f₂ : Lp ℂ p μ) : E → ℂ)) p μ) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa only [add_zero] using hg₁_lim.add hg₂_lim) (fun _ ↦ zero_le)
            fun n ↦ ?_
          have hae : (((g₁ n + g₂ n : Lp ℂ 2 μ) : E → ℂ) -
                ((f₁ + f₂ : Lp ℂ p μ) : E → ℂ)) =ᵐ[μ]
              ((g₁ n : E → ℂ) - (f₁ : E → ℂ)) +
                ((g₂ n : E → ℂ) - (f₂ : E → ℂ)) := by
            filter_upwards [Lp.coeFn_add (g₁ n) (g₂ n), Lp.coeFn_add f₁ f₂] with x h1 h2
            simp only [Pi.sub_apply, Pi.add_apply]
            rw [h1, h2, Pi.add_apply, Pi.add_apply]; ring
          rw [eLpNorm_congr_ae hae]
          exact eLpNorm_add_le hp1
        have hgp₁ : ∀ n, MemLp (g₁ n : E → ℂ) p μ := fun n ↦
          (memLp_truncBall (Lp.aestronglyMeasurable f₁) n p).ae_eq
            (memLp_truncBall (Lp.aestronglyMeasurable f₁) n 2).coeFn_toLp.symm
        have hgp₂ : ∀ n, MemLp (g₂ n : E → ℂ) p μ := fun n ↦
          (memLp_truncBall (Lp.aestronglyMeasurable f₂) n p).ae_eq
            (memLp_truncBall (Lp.aestronglyMeasurable f₂) n 2).coeFn_toLp.symm
        have hgp12 : ∀ n, MemLp ((g₁ n + g₂ n : Lp ℂ 2 μ) : E → ℂ) p μ := fun n ↦
          ((hgp₁ n).add (hgp₂ n)).ae_eq (Lp.coeFn_add (g₁ n) (g₂ n)).symm
        have hL1 := tendsto_extendL2ToLpFun_of_tendsto T₂ hpt hbd f₁ g₁ hgp₁ hg₁_lim
        have hL2 := tendsto_extendL2ToLpFun_of_tendsto T₂ hpt hbd f₂ g₂ hgp₂ hg₂_lim
        have hL12 := tendsto_extendL2ToLpFun_of_tendsto T₂ hpt hbd (f₁ + f₂)
          (fun n ↦ g₁ n + g₂ n) hgp12 hsum_lim
        have hLadd : Tendsto (fun n ↦ eLpNorm ((T₂ (g₁ n + g₂ n) : E → ℂ) -
            ((extendL2ToLpFun T₂ hbd f₁ + extendL2ToLpFun T₂ hbd f₂ : Lp ℂ p μ) :
              E → ℂ)) p μ) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa only [add_zero] using hL1.add hL2) (fun _ ↦ zero_le) fun n ↦ ?_
          have hae : ((T₂ (g₁ n + g₂ n) : E → ℂ) -
              ((extendL2ToLpFun T₂ hbd f₁ + extendL2ToLpFun T₂ hbd f₂ : Lp ℂ p μ) :
                E → ℂ)) =ᵐ[μ]
              ((T₂ (g₁ n) : E → ℂ) - (extendL2ToLpFun T₂ hbd f₁ : E → ℂ)) +
                ((T₂ (g₂ n) : E → ℂ) - (extendL2ToLpFun T₂ hbd f₂ : E → ℂ)) := by
            filter_upwards [Lp.coeFn_add (T₂ (g₁ n)) (T₂ (g₂ n)),
              Lp.coeFn_add (extendL2ToLpFun T₂ hbd f₁) (extendL2ToLpFun T₂ hbd f₂)]
              with x h1 h2
            simp only [Pi.sub_apply, Pi.add_apply, map_add]
            rw [h1, h2, Pi.add_apply, Pi.add_apply]; ring
          rw [eLpNorm_congr_ae hae]
          exact eLpNorm_add_le hp1
        exact Lp.ext (tendstoInMeasure_ae_unique
          (tendstoInMeasure_of_tendsto_eLpNorm hp0 hL12)
          (tendstoInMeasure_of_tendsto_eLpNorm hp0 hLadd))
      map_smul' := fun c f ↦ by
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
        let g : ℕ → Lp ℂ 2 μ := fun n ↦
          (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).toLp (truncBall n f)
        have hgp : ∀ n, MemLp (g n : E → ℂ) p μ := fun n ↦
          (memLp_truncBall (Lp.aestronglyMeasurable f) n p).ae_eq
            (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).coeFn_toLp.symm
        have hg_lim : Tendsto
            (fun n ↦ eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ) atTop (𝓝 0) := by
          refine (tendsto_eLpNorm_truncBall hpt (Lp.memLp f)).congr fun n ↦ ?_
          exact eLpNorm_congr_ae
            (((memLp_truncBall (Lp.aestronglyMeasurable f) n 2).coeFn_toLp.symm).sub
              EventuallyEq.rfl)
        have hcg_lim : Tendsto (fun n ↦ eLpNorm (((c • g n : Lp ℂ 2 μ) : E → ℂ) -
            ((c • f : Lp ℂ p μ) : E → ℂ)) p μ) atTop (𝓝 0) := by
          have heq : ∀ n, eLpNorm (((c • g n : Lp ℂ 2 μ) : E → ℂ) -
              ((c • f : Lp ℂ p μ) : E → ℂ)) p μ =
              ‖c‖ₑ * eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ := by
            intro n
            have hae : (((c • g n : Lp ℂ 2 μ) : E → ℂ) -
                  ((c • f : Lp ℂ p μ) : E → ℂ)) =ᵐ[μ]
                c • ((g n : E → ℂ) - (f : E → ℂ)) := by
              filter_upwards [Lp.coeFn_smul c (g n), Lp.coeFn_smul c f] with x h1 h2
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
              rw [h1, h2]; ring
            rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
          simp_rw [heq]
          simpa only [mul_zero] using ENNReal.Tendsto.const_mul hg_lim (Or.inr eNorm_ne_top)
        have hcgp : ∀ n, MemLp ((c • g n : Lp ℂ 2 μ) : E → ℂ) p μ := fun n ↦
          ((hgp n).const_smul c).ae_eq (Lp.coeFn_smul c (g n)).symm
        have hL1 := tendsto_extendL2ToLpFun_of_tendsto T₂ hpt hbd f g hgp hg_lim
        have hL2 := tendsto_extendL2ToLpFun_of_tendsto T₂ hpt hbd (c • f) (fun n ↦ c • g n)
          hcgp hcg_lim
        have hLsm : Tendsto (fun n ↦ eLpNorm ((T₂ (c • g n) : E → ℂ) -
            ((c • extendL2ToLpFun T₂ hbd f : Lp ℂ p μ) : E → ℂ)) p μ)
            atTop (𝓝 0) := by
          have heq : ∀ n, eLpNorm ((T₂ (c • g n) : E → ℂ) -
              ((c • extendL2ToLpFun T₂ hbd f : Lp ℂ p μ) : E → ℂ)) p μ =
              ‖c‖ₑ *
                eLpNorm ((T₂ (g n) : E → ℂ) -
                  (extendL2ToLpFun T₂ hbd f : E → ℂ)) p μ := by
            intro n
            have hae : ((T₂ (c • g n) : E → ℂ) -
                ((c • extendL2ToLpFun T₂ hbd f : Lp ℂ p μ) : E → ℂ)) =ᵐ[μ]
                c • ((T₂ (g n) : E → ℂ) - (extendL2ToLpFun T₂ hbd f : E → ℂ)) := by
              filter_upwards [Lp.coeFn_smul c (T₂ (g n)),
                Lp.coeFn_smul c (extendL2ToLpFun T₂ hbd f)] with x h1 h2
              simp only [map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
              rw [h1, h2]; ring
            rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]
          simp_rw [heq]
          simpa only [mul_zero] using ENNReal.Tendsto.const_mul hL1 (Or.inr eNorm_ne_top)
        exact Lp.ext (tendstoInMeasure_ae_unique
          (tendstoInMeasure_of_tendsto_eLpNorm hp0 hL2)
          (tendstoInMeasure_of_tendsto_eLpNorm hp0 hLsm)) }
    (C : ℝ)
    (fun f ↦ by
      change ‖extendL2ToLpFun T₂ hbd f‖ ≤ (C : ℝ) * ‖f‖
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
      let g : ℕ → Lp ℂ 2 μ := fun n ↦
        (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).toLp (truncBall n f)
      have hgp : ∀ n, MemLp (g n : E → ℂ) p μ := fun n ↦
        (memLp_truncBall (Lp.aestronglyMeasurable f) n p).ae_eq
          (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).coeFn_toLp.symm
      have hg_lim : Tendsto
          (fun n ↦ eLpNorm ((g n : E → ℂ) - (f : E → ℂ)) p μ) atTop (𝓝 0) := by
        refine (tendsto_eLpNorm_truncBall hpt (Lp.memLp f)).congr fun n ↦ ?_
        exact eLpNorm_congr_ae
          (((memLp_truncBall (Lp.aestronglyMeasurable f) n 2).coeFn_toLp.symm).sub
            EventuallyEq.rfl)
      have hlim := tendsto_extendL2ToLpFun_of_tendsto T₂ hpt hbd f g hgp hg_lim
      have hbound : ∀ n,
          eLpNorm (T₂ (g n)) p μ ≤ (C : ℝ≥0∞) * eLpNorm f p μ := fun n ↦ by
        refine (hbd (g n)).trans (mul_le_mul_of_nonneg_left ?_ (zero_le))
        rw [eLpNorm_congr_ae (memLp_truncBall (Lp.aestronglyMeasurable f) n 2).coeFn_toLp]
        refine eLpNorm_mono (aestronglyMeasurable_truncBall (Lp.aestronglyMeasurable f) n)
          fun x ↦ ?_
        by_cases h : x ∈ closedBall (0 : E) (n : ℝ) ∩ {y | ‖f y‖ ≤ (n : ℝ)} <;>
          simp [truncBall, h]
      have hle : eLpNorm (extendL2ToLpFun T₂ hbd f) p μ ≤
          (C : ℝ≥0∞) * eLpNorm f p μ :=
        eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound)
          (tendstoInMeasure_of_tendsto_eLpNorm hp0 hlim)
          (fun n ↦ Lp.aestronglyMeasurable (T₂ (g n)))
      rw [Lp.norm_def, Lp.norm_def]
      calc (eLpNorm (extendL2ToLpFun T₂ hbd f) p μ).toReal
          ≤ ((C : ℝ≥0∞) * eLpNorm f p μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f)) hle
        _ = (C : ℝ) * (eLpNorm f p μ).toReal := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])

theorem norm_extendL2ToLp_le (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ∞) {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ) :
    ‖extendL2ToLp T₂ hpt hbd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ (NNReal.coe_nonneg C) _

theorem extendL2ToLp_coeFn_of_memLp_two (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ∞) {C : ℝ≥0}
    (hbd : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p μ ≤ C * eLpNorm g p μ)
    (g : Lp ℂ 2 μ) (hgp : MemLp (g : E → ℂ) p μ) :
    (extendL2ToLp T₂ hpt hbd (hgp.toLp g) : E → ℂ) =ᵐ[μ] (T₂ g : E → ℂ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hconst : Tendsto
      (fun _ : ℕ ↦ eLpNorm ((g : E → ℂ) - (hgp.toLp g : E → ℂ)) p μ)
      atTop (𝓝 0) := by
    have hz : eLpNorm ((g : E → ℂ) - (hgp.toLp g : E → ℂ)) p μ = 0 := by
      have hae : ((g : E → ℂ) - (hgp.toLp g : E → ℂ)) =ᵐ[μ] 0 := by
        filter_upwards [hgp.coeFn_toLp] with x hx; simp [hx]
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    simp [hz]
  have hlim := tendsto_extendL2ToLpFun_of_tendsto T₂ hpt hbd (hgp.toLp g) (fun _ ↦ g)
    (fun _ ↦ hgp) hconst
  have htim1 := tendstoInMeasure_of_tendsto_eLpNorm hp0 hlim
  have htim2 : TendstoInMeasure μ (fun _ : ℕ ↦ (T₂ g : E → ℂ))
      atTop (T₂ g : E → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm hp0 ?_
    simp
  exact tendstoInMeasure_ae_unique htim1 htim2

theorem extendL2ToLp_consistent (T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁t : p₁ ≠ ∞) (hp₂t : p₂ ≠ ∞) {C₁ C₂ : ℝ≥0}
    (hbd₁ : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p₁ μ ≤ C₁ * eLpNorm g p₁ μ)
    (hbd₂ : ∀ g : Lp ℂ 2 μ, eLpNorm (T₂ g) p₂ μ ≤ C₂ * eLpNorm g p₂ μ)
    {f : E → ℂ} (hf₁ : MemLp f p₁ μ) (hf₂ : MemLp f p₂ μ) :
    (extendL2ToLp T₂ hp₁t hbd₁ (hf₁.toLp f) : E → ℂ) =ᵐ[μ]
      (extendL2ToLp T₂ hp₂t hbd₂ (hf₂.toLp f) : E → ℂ) := by
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p₁)).ne'
  have hp₂0 : p₂ ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p₂)).ne'
  let g : ℕ → Lp ℂ 2 μ := fun n ↦
    (memLp_truncBall hf₁.aestronglyMeasurable n 2).toLp (truncBall n f)
  have hg_ae : ∀ n, (g n : E → ℂ) =ᵐ[μ] truncBall n f := fun n ↦
    (memLp_truncBall hf₁.aestronglyMeasurable n 2).coeFn_toLp
  have hlim₁ : Tendsto
      (fun n ↦ eLpNorm ((g n : E → ℂ) - (hf₁.toLp f : E → ℂ)) p₁ μ)
      atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_truncBall hp₁t hf₁).congr fun n ↦ ?_
    exact eLpNorm_congr_ae ((hg_ae n).symm.sub hf₁.coeFn_toLp.symm)
  have hlim₂ : Tendsto
      (fun n ↦ eLpNorm ((g n : E → ℂ) - (hf₂.toLp f : E → ℂ)) p₂ μ)
      atTop (𝓝 0) := by
    refine (tendsto_eLpNorm_truncBall hp₂t hf₂).congr fun n ↦ ?_
    exact eLpNorm_congr_ae ((hg_ae n).symm.sub hf₂.coeFn_toLp.symm)
  have hT₁ := tendsto_extendL2ToLpFun_of_tendsto T₂ hp₁t hbd₁ (hf₁.toLp f) g
    (fun n ↦ (memLp_truncBall hf₁.aestronglyMeasurable n p₁).ae_eq (hg_ae n).symm) hlim₁
  have hT₂ := tendsto_extendL2ToLpFun_of_tendsto T₂ hp₂t hbd₂ (hf₂.toLp f) g
    (fun n ↦ (memLp_truncBall hf₁.aestronglyMeasurable n p₂).ae_eq (hg_ae n).symm) hlim₂
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm hp₁0 hT₁)
    (tendstoInMeasure_of_tendsto_eLpNorm hp₂0 hT₂)

end ExtendL2ToLp

/-! ### Section 3: Whole-Space Hessian Multipliers on $L^p(E; \mathbb{C})$ -/

section HessianMultiplierLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The $L^2$ Hessian Fourier multiplier $T_{m_{v,w}} = \partial_v \partial_w \Delta^{-1}$
on $E$. -/
def hessianMultL2 (v w : E) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w)

omit [Nontrivial E] in
theorem hessianMultL2_eq (v w : E) :
    hessianMultL2 v w = Lp.fourierMultiplierCLM ℂ (hessianSymbolLp v w) := by rfl

/-- Mihlin–Hörmander $L^p$ bound for the Hessian multiplier ($1 < p < \infty$), obtained by
factoring $T_{m_{v,w}} = -R_v R_w$ into two Riesz transforms. -/
theorem exists_eLpNorm_hessianMultL2_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (v w : E) (f : Lp ℂ 2 (volume : Measure E)),
      eLpNorm (hessianMultL2 v w f) p volume ≤
        C * ‖v‖₊ * ‖w‖₊ * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) hp hpt
  refine ⟨C * C, fun v w f ↦ ?_⟩
  have hfac : hessianMultL2 v w f = -rieszTransform ℂ v (rieszTransform ℂ w f) := by
    rw [rieszTransform_rieszTransform_apply, neg_neg, hessianMultL2]
  have hae : (hessianMultL2 v w f : E → ℂ) =ᵐ[volume]
      -⇑(rieszTransform ℂ v (rieszTransform ℂ w f)) := by
    rw [hfac]; exact Lp.coeFn_neg _
  rw [eLpNorm_congr_ae hae, eLpNorm_neg]
  calc eLpNorm (rieszTransform ℂ v (rieszTransform ℂ w f)) p volume
      ≤ C * ‖v‖₊ * eLpNorm (rieszTransform ℂ w f) p volume :=
        hC v (rieszTransform ℂ w f)
    _ ≤ C * ‖v‖₊ * (C * ‖w‖₊ * eLpNorm f p volume) := by gcongr; exact hC w f
    _ = ↑(C * C) * ↑‖v‖₊ * ↑‖w‖₊ * eLpNorm f p volume := by push_cast; ring

/-- The $L^p$-extended Hessian multiplier $T_{m_{v,w}}$ ($1 < p < \infty$) on $E$. -/
def hessianMultLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞) (v w : E) :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ p (volume : Measure E) :=
  extendL2ToLp (hessianMultL2 v w) hpt
    (C := (exists_eLpNorm_hessianMultL2_le (E := E) hp hpt).choose * ‖v‖₊ * ‖w‖₊)
    (fun f ↦ by
      have h := (exists_eLpNorm_hessianMultL2_le (E := E) hp hpt).choose_spec v w f
      simpa only [ENNReal.coe_mul] using h)

theorem hessianMultLp_coeFn_of_memLp_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ∞) (v w : E) (g : Lp ℂ 2 (volume : Measure E))
    (hgp : MemLp (g : E → ℂ) p volume) :
    (hessianMultLp hp hpt v w (hgp.toLp g) : E → ℂ) =ᵐ[volume]
      (hessianMultL2 v w g : E → ℂ) :=
  extendL2ToLp_coeFn_of_memLp_two _ _ _ g hgp

theorem hessianMultLp_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    (v w : E) {f : E → ℂ} (hf₁ : MemLp f p₁ volume) (hf₂ : MemLp f p₂ volume) :
    (hessianMultLp hp₁ hp₁t v w (hf₁.toLp f) : E → ℂ) =ᵐ[volume]
      (hessianMultLp hp₂ hp₂t v w (hf₂.toLp f) : E → ℂ) :=
  extendL2ToLp_consistent (hessianMultL2 v w) hp₁t hp₂t _ _ hf₁ hf₂

theorem hessianMultLp_two (v w : E) (u : Lp ℂ 2 (volume : Measure E)) :
    hessianMultLp (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top v w u =
      hessianMultL2 v w u := by
  have heq : u = (Lp.memLp u).toLp u := Lp.ext (Lp.memLp u).coeFn_toLp.symm
  conv_lhs => rw [heq]
  exact Lp.ext (hessianMultLp_coeFn_of_memLp_two
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top v w u (Lp.memLp u))

end HessianMultiplierLp

end TauCeti.PDE
