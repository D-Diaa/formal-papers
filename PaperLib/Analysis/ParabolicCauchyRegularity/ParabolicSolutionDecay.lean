module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicCalculus

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.PDE.Parabolic.Holder.Trace

/-!
# Decay and Growth Regularity for Classical Parabolic Solutions

Uniform `O(⟨x⟩^{-(d+3)})` decay, spatial smoothness, temporal differentiability and continuity,
`X_d` membership, and time-space integration by parts for `DecayingForwardSolution`, together with
uniform `O(⟨x⟩)` growth and temporal regularity for `BracketBackwardSolution`.

## Main declarations

* `PaperLib.Analysis.ParabolicCauchyRegularity.abs_dLogJapaneseBracket_le`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.abs_d2LogJapaneseBracket_le`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.contDiff_japaneseBracket_rpow`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.partialDeriv_japaneseBracket_rpow`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.norm_spatialFDerivL_le`: derivative bounds and
  smoothness of Japanese-bracket powers and the first-derivative norm bound on
  `ParabolicC2HolderSpace`.
* `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.ut`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.dkt`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.contDiff_u`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.partialDeriv_u_eq`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.contDiff_partialDeriv_u`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.hasDerivWithinAt_u`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.hasDerivAt_u`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.hasDerivAt_partialDeriv_u`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.ut_eq_pde`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.ut_eq_div`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.exists_decay_bound`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.continuous_time_fields`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.memParabolicInitialSpace_u`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.integral_mul_dkt_eq_neg`:
  regularity, divergence-form evolution, uniform `O(⟨x⟩^{-(d+3)})` decay, `X_d` membership, and
  time-space integration by parts for decaying forward solutions.
* `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.psit`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.contDiff_psi`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.hasDerivWithinAt_psi`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.hasDerivAt_psi`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.psit_eq_neg_div`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.exists_growth_bound`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.continuous_time_fields`:
  regularity, divergence-form evolution, and uniform `O(⟨x⟩)` growth bounds for bracket-growing
  backward solutions.
-/

public section
noncomputable section

namespace PaperLib.Analysis.ParabolicCauchyRegularity

open Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.SpecialFunctions PaperLib.PDE
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal InnerProductSpace NNReal

/-! ### 3. Decay, growth, and calculus lemmas for forward and backward solutions -/

section SolutionRegularityAndDecay

/-- Uniform bound `|dLogJapaneseBracketHolder hα r i x| ≤ |r|` on the first partial derivatives of
`r * log ⟨·⟩`. -/
theorem abs_dLogJapaneseBracket_le {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |dLogJapaneseBracketHolder hα r i x| ≤ |r| := by
  simpa using PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le r i x

/-- Uniform bound `|d2LogJapaneseBracketHolder hα r i j x| ≤ 2 * |r|` on the second partial
derivatives of `r * log ⟨·⟩`. -/
theorem abs_d2LogJapaneseBracket_le {d : ℕ} {α : ℝ≥0} (hα : α ≤ 1) (r : ℝ)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |d2LogJapaneseBracketHolder hα r i j x| ≤ 2 * |r| := by
  simpa using PaperLib.Analysis.SpecialFunctions.abs_d2LogJapaneseBracket_le r i j x

/-- Smoothness of the Japanese-bracket power `x ↦ ⟨x⟩^r` for any real exponent `r`. -/
theorem contDiff_japaneseBracket_rpow {d : ℕ} (r : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x ^ r) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket x ^ r) =
      fun x ↦ Real.exp (logJapaneseBracket r x) :=
    funext fun x ↦ (exp_logJapaneseBracket r x).symm
  rw [heq]
  exact (contDiff_logJapaneseBracket r).exp

/-- Coordinate partial derivative formula `∂_k (⟨·⟩^r)(x) = ∂_k (r log ⟨·⟩)(x) · ⟨x⟩^r`. -/
theorem partialDeriv_japaneseBracket_rpow {d : ℕ} (r : ℝ) (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (fun w : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket w ^ r) x =
      dLogJapaneseBracket r k x * japaneseBracket x ^ r := by
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket w ^ r) =
      fun w ↦ Real.exp (logJapaneseBracket r w) :=
    funext fun w ↦ (exp_logJapaneseBracket r w).symm
  rw [heq]
  have hd : HasFDerivAt (fun w ↦ Real.exp (logJapaneseBracket r w))
      (Real.exp (logJapaneseBracket r x) •
        fderiv ℝ (logJapaneseBracket r) x) x :=
    ((contDiff_logJapaneseBracket r).differentiable (by simp) x).hasFDerivAt.exp
  rw [partialDeriv_apply, hd.fderiv, _root_.smul_apply, smul_eq_mul,
    exp_logJapaneseBracket, fderiv_logJapaneseBracket_single r k x, mul_comm,
    japaneseBracket_apply]

/-- First spatial derivative norm bound `‖spatialFDerivL f‖ ≤ ‖f‖` on `ParabolicC2HolderSpace`. -/
theorem norm_spatialFDerivL_le {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}
    (f : ParabolicC2HolderSpace α E F hab) :
    ‖spatialFDerivL f‖ ≤ ‖f‖ := by
  rw [ParabolicC2HolderSpace.norm_eq]
  linarith [norm_nonneg (valueL f), norm_nonneg (spatialSecondFDerivL f),
    norm_nonneg (timeDerivL f)]

/-- Time derivative of a decaying forward solution `sol.u`. -/
def DecayingForwardSolution.ut {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  japaneseBracket x ^ (-((d : ℝ) + 3)) * timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le t))

/-- Time derivative of the spatial partial `∂_k (sol.u)`. -/
def DecayingForwardSolution.dkt {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (k : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
      japaneseBracket x ^ (-((d : ℝ) + 3)) *
      timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) +
    japaneseBracket x ^ (-((d : ℝ) + 3)) *
      timeDerivL (sol.dv k) (slabMk x (projIcc t₀ t₁ ht.le t))

/-- Spatial `C²` regularity of each time slice `sol.u t` of a decaying forward solution. -/
theorem DecayingForwardSolution.contDiff_u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (t : ℝ) :
    ContDiff ℝ 2 (sol.u t) := by
  have heq : sol.u t = fun x ↦
      japaneseBracket x ^ (-((d : ℝ) + 3)) * sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) :=
    funext fun x ↦ sol.u_apply t x
  rw [heq]
  exact ((contDiff_japaneseBracket_rpow (-((d : ℝ) + 3))).of_le (by simp)).mul
    (sol.v.contDiff_spatialSlice (projIcc t₀ t₁ ht.le t))

/-- Product-rule formula expressing `∂_k (sol.u t)` in terms of `sol.v` and `sol.dv k`. -/
theorem DecayingForwardSolution.partialDeriv_u_eq {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (k : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (sol.u t) x =
      dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
        japaneseBracket x ^ (-((d : ℝ) + 3)) *
        sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) +
      japaneseBracket x ^ (-((d : ℝ) + 3)) *
        sol.dv k (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  let s : Icc t₀ t₁ := projIcc t₀ t₁ ht.le t
  have h1 : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket w ^ (-((d : ℝ) + 3))) x :=
    ((contDiff_japaneseBracket_rpow _).differentiable (by simp)) x
  have h2 : DifferentiableAt ℝ (fun w ↦ sol.v (slabMk w s)) x :=
    (sol.v.hasSpatialFDerivAt s x).differentiableAt
  have hm := partialDeriv_mul k h1 h2
  have heq : sol.u t = fun w ↦ japaneseBracket w ^ (-((d : ℝ) + 3)) * sol.v (slabMk w s) :=
    funext fun w ↦ sol.u_apply t w
  rw [heq, hm, partialDeriv_japaneseBracket_rpow]
  have hdv : partialDeriv k (fun w ↦ sol.v (slabMk w s)) x = sol.dv k (slabMk x s) := by
    rw [partialDeriv_apply, sol.v.fderiv_eq s x, sol.dv_eq]
  rw [hdv]; ring

/-- Spatial `C²` regularity of each first spatial partial derivative `∂_k (sol.u t)`. -/
theorem DecayingForwardSolution.contDiff_partialDeriv_u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (k : Fin d) (t : ℝ) :
    ContDiff ℝ 2 (partialDeriv k (sol.u t)) := by
  have heq : partialDeriv k (sol.u t) = fun x ↦
      (dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
        japaneseBracket x ^ (-((d : ℝ) + 3))) *
        sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) +
      japaneseBracket x ^ (-((d : ℝ) + 3)) *
        sol.dv k (slabMk x (projIcc t₀ t₁ ht.le t)) :=
    funext fun x ↦ sol.partialDeriv_u_eq k t x
  rw [heq]
  have hdlog : ContDiff ℝ 2
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        dLogJapaneseBracket (-((d : ℝ) + 3)) k x) := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
        dLogJapaneseBracket (-((d : ℝ) + 3)) k x) =
        fun x ↦ fderiv ℝ (logJapaneseBracket (-((d : ℝ) + 3))) x (EuclideanSpace.single k 1) :=
      funext fun x ↦ (fderiv_logJapaneseBracket_single _ k x).symm
    rw [hfn]
    exact ((contDiff_logJapaneseBracket _).fderiv_right (m := 2) (by simp)).clm_apply contDiff_const
  exact ((hdlog.mul ((contDiff_japaneseBracket_rpow _).of_le (by simp))).mul
      (sol.v.contDiff_spatialSlice _)).add
    (((contDiff_japaneseBracket_rpow _).of_le (by simp)).mul
      ((sol.dv k).contDiff_spatialSlice _))

/-- Time differentiability of `s ↦ sol.u s x` within `[t₀, t₁]` with derivative `sol.ut t x`. -/
theorem DecayingForwardSolution.hasDerivWithinAt_u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    HasDerivWithinAt (fun s ↦ sol.u s x) (sol.ut t x) (Icc t₀ t₁) t := by
  have hv := sol.v.hasTimeDerivWithinAt x ⟨t, htmem⟩
  have h1 := hv.const_mul (japaneseBracket x ^ (-((d : ℝ) + 3)))
  rw [DecayingForwardSolution.ut, projIcc_of_mem ht.le htmem]
  refine h1.congr (fun s hs ↦ ?_) ?_
  · simp [timeExtension_def]
  · simp [timeExtension_def]

/-- Two-sided time differentiability of `s ↦ sol.u s x` at interior times `t ∈ (t₀, t₁)`. -/
theorem DecayingForwardSolution.hasDerivAt_u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (htmem : t ∈ Ioo t₀ t₁) :
    HasDerivAt (fun s ↦ sol.u s x) (sol.ut t x) t :=
  (sol.hasDerivWithinAt_u x (Ioo_subset_Icc_self htmem)).hasDerivAt (Icc_mem_nhds htmem.1 htmem.2)

/-- Two-sided time differentiability of `s ↦ ∂_k (sol.u s) x` at interior times `t ∈ (t₀, t₁)`
with derivative `sol.dkt k t x`. -/
theorem DecayingForwardSolution.hasDerivAt_partialDeriv_u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (k : Fin d) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (htmem : t ∈ Ioo t₀ t₁) :
    HasDerivAt (fun s ↦ partialDeriv k (sol.u s) x) (sol.dkt k t x) t := by
  have hIcc : Icc t₀ t₁ ∈ 𝓝 t := Icc_mem_nhds htmem.1 htmem.2
  have hv : HasDerivAt (fun s ↦ sol.v (slabMk x (projIcc t₀ t₁ ht.le s)))
      (timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le t))) t := by
    have h1 := (sol.v.hasTimeDerivWithinAt x ⟨t, Ioo_subset_Icc_self htmem⟩).hasDerivAt hIcc
    rw [timeExtension_def] at h1
    simpa [projIcc_of_mem ht.le (Ioo_subset_Icc_self htmem)] using h1
  have hdv : HasDerivAt (fun s ↦ sol.dv k (slabMk x (projIcc t₀ t₁ ht.le s)))
      (timeDerivL (sol.dv k) (slabMk x (projIcc t₀ t₁ ht.le t))) t := by
    have h1 := ((sol.dv k).hasTimeDerivWithinAt x ⟨t, Ioo_subset_Icc_self htmem⟩).hasDerivAt hIcc
    rw [timeExtension_def] at h1
    simpa [projIcc_of_mem ht.le (Ioo_subset_Icc_self htmem)] using h1
  have hsum := (hv.const_mul (dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
      japaneseBracket x ^ (-((d : ℝ) + 3)))).add
    (hdv.const_mul (japaneseBracket x ^ (-((d : ℝ) + 3))))
  have heq : (fun s ↦ partialDeriv k (sol.u s) x) = fun s ↦
      dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
        japaneseBracket x ^ (-((d : ℝ) + 3)) *
        sol.v (slabMk x (projIcc t₀ t₁ ht.le s)) +
      japaneseBracket x ^ (-((d : ℝ) + 3)) *
        sol.dv k (slabMk x (projIcc t₀ t₁ ht.le s)) :=
    funext fun s ↦ sol.partialDeriv_u_eq k s x
  rw [heq]
  exact hsum

/-- Pointwise non-divergence parabolic equation for `sol.ut t x` in coordinate partials. -/
theorem DecayingForwardSolution.ut_eq_pde {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) {t : ℝ} (htmem : t ∈ Icc t₀ t₁)
    (x : EuclideanSpace ℝ (Fin d)) :
    sol.ut t x =
      ∑ i : Fin d, ∑ j : Fin d,
          mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x *
            partialDeriv i (partialDeriv j (sol.u t)) x +
        ∑ j : Fin d,
          (∑ i : Fin d,
            partialDeriv i (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x) *
          partialDeriv j (sol.u t) x := by
  have hd : derivWithin (fun s ↦ sol.u s x) (Icc t₀ t₁) t = sol.ut t x :=
    (sol.hasDerivWithinAt_u x htmem).derivWithin (uniqueDiffOn_Icc ht t htmem)
  rw [← hd]
  have hpde := sol.u_pde ⟨t, htmem⟩ x
  refine hpde.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_eq_fderiv_fderiv (sol.contDiff_u t) i j x]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [partialDeriv_apply]

/-- Divergence-form parabolic equation `sol.ut t x = div(A_ε(t) ∇(sol.u t))(x)` on `[t₀, t₁]`. -/
theorem DecayingForwardSolution.ut_eq_div {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) {t : ℝ} (htmem : t ∈ Icc t₀ t₁)
    (hyt : y t ∈ K) (x : EuclideanSpace ℝ (Fin d)) :
    sol.ut t x =
      ∑ i : Fin d, partialDeriv i
        (fun w ↦ ∑ j : Fin d, mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j w *
          partialDeriv j (sol.u t) w) x := by
  rw [sol.ut_eq_pde htmem x]
  have hrhs : ∀ i : Fin d,
      partialDeriv i (fun w ↦ ∑ j : Fin d,
        mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j w *
          partialDeriv j (sol.u t) w) x =
      ∑ j : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x *
          partialDeriv i (partialDeriv j (sol.u t)) x +
        partialDeriv i (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x *
          partialDeriv j (sol.u t) x) := fun i ↦ by
    have hprod : ∀ j : Fin d, DifferentiableAt ℝ
        (fun w ↦ mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j w *
          partialDeriv j (sol.u t) w) x := fun j ↦
      ((hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hyt i j).differentiable
          (by simp) x).mul
        (((sol.contDiff_partialDeriv_u j t).differentiable (by simp)) x)
    rw [partialDeriv_sum Finset.univ i fun j _ ↦ hprod j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact partialDeriv_mul i
      ((hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hyt i j).differentiable (by simp) x)
      (((sol.contDiff_partialDeriv_u j t).differentiable (by simp)) x)
  simp_rw [hrhs, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

private theorem differentiableAt_dLogJapaneseBracket {d : ℕ} (r : ℝ) (k : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun z ↦ dLogJapaneseBracket r k z) w := by
  have hfn : (fun z ↦ dLogJapaneseBracket r k z) =
      fun z ↦ fderiv ℝ (logJapaneseBracket r) z (EuclideanSpace.single k 1) :=
    funext fun z ↦ (fderiv_logJapaneseBracket_single r k z).symm
  rw [hfn]
  exact (((contDiff_logJapaneseBracket r).fderiv_right (m := 1) (by simp)).clm_apply
    contDiff_const).differentiable one_ne_zero w

private theorem differentiableAt_d2LogJapaneseBracket {d : ℕ} (r : ℝ) (j k : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun z ↦ d2LogJapaneseBracket r j k z) w := by
  have hfn : (fun z ↦ d2LogJapaneseBracket r j k z) =
      fun z ↦ fderiv ℝ (fderiv ℝ (logJapaneseBracket r)) z
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) :=
    funext fun z ↦ (fderiv_fderiv_logJapaneseBracket_single r j k z).symm
  rw [hfn]
  exact ((((contDiff_logJapaneseBracket r).fderiv_right (m := 2) (by simp)).fderiv_right
    (m := 1) (by norm_num)).clm_apply contDiff_const |>.clm_apply
    contDiff_const).differentiable one_ne_zero w

private theorem partialDeriv_dLogJapaneseBracket_eq {d : ℕ} (r : ℝ) (i k : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun z ↦ dLogJapaneseBracket r k z) w =
      d2LogJapaneseBracket r i k w := by
  have hd := hasDerivAt_dLogJapaneseBracket r i k w
  have hf := differentiableAt_dLogJapaneseBracket r k w
  have hline : HasDerivAt (fun τ : ℝ ↦ dLogJapaneseBracket r k
      (w + τ • EuclideanSpace.single i 1))
      (partialDeriv i (fun z ↦ dLogJapaneseBracket r k z) w) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ w + τ • EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1) |>.const_add w
    have hf' : HasFDerivAt (fun z ↦ dLogJapaneseBracket r k z)
        (fderiv ℝ (fun z ↦ dLogJapaneseBracket r k z) w)
        (w + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf.hasFDerivAt
    simpa only [Function.comp_def, partialDeriv_apply] using hf'.comp_hasDerivAt 0 h1
  exact hline.unique hd

private theorem partialDeriv_d2LogJapaneseBracket_eq {d : ℕ} (r : ℝ) (i j k : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun z ↦ d2LogJapaneseBracket r j k z) w =
      d3LogJapaneseBracket r i j k w := by
  have hd := hasDerivAt_d2LogJapaneseBracket r i j k w
  have hf := differentiableAt_d2LogJapaneseBracket r j k w
  have hline : HasDerivAt (fun τ : ℝ ↦ d2LogJapaneseBracket r j k
      (w + τ • EuclideanSpace.single i 1))
      (partialDeriv i (fun z ↦ d2LogJapaneseBracket r j k z) w) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ w + τ • EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1) |>.const_add w
    have hf' : HasFDerivAt (fun z ↦ d2LogJapaneseBracket r j k z)
        (fderiv ℝ (fun z ↦ d2LogJapaneseBracket r j k z) w)
        (w + (0 : ℝ) • EuclideanSpace.single i 1) := by simpa using hf.hasFDerivAt
    simpa only [Function.comp_def, partialDeriv_apply] using hf'.comp_hasDerivAt 0 h1
  exact hline.unique hd

private theorem partialDeriv_partialDeriv_u_eq {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (t : ℝ) (j k : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    partialDeriv j (partialDeriv k (sol.u t)) w =
      ((d2LogJapaneseBracket (-((d : ℝ) + 3)) j k w +
          dLogJapaneseBracket (-((d : ℝ) + 3)) j w *
            dLogJapaneseBracket (-((d : ℝ) + 3)) k w) *
          sol.v (slabMk w (projIcc t₀ t₁ ht.le t)) +
        dLogJapaneseBracket (-((d : ℝ) + 3)) k w *
          spatialFDerivL sol.v (slabMk w (projIcc t₀ t₁ ht.le t)) (EuclideanSpace.single j 1) +
        dLogJapaneseBracket (-((d : ℝ) + 3)) j w *
          sol.dv k (slabMk w (projIcc t₀ t₁ ht.le t)) +
        spatialFDerivL (sol.dv k) (slabMk w (projIcc t₀ t₁ ht.le t))
          (EuclideanSpace.single j 1)) * japaneseBracket w ^ (-((d : ℝ) + 3)) := by
  set r : ℝ := -((d : ℝ) + 3)
  set s : Icc t₀ t₁ := projIcc t₀ t₁ ht.le t
  have hfun : partialDeriv k (sol.u t) = fun z ↦
      (dLogJapaneseBracket r k z * japaneseBracket z ^ r) *
        sol.v (slabMk z s) +
      japaneseBracket z ^ r * sol.dv k (slabMk z s) :=
    funext fun z ↦ sol.partialDeriv_u_eq k t z
  rw [hfun]
  have hd1_diff := differentiableAt_dLogJapaneseBracket r k w
  have hW_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket z ^ r) w :=
    ((contDiff_japaneseBracket_rpow r).differentiable (by simp)) w
  have hv_diff : DifferentiableAt ℝ (fun z ↦ sol.v (slabMk z s)) w :=
    (sol.v.hasSpatialFDerivAt s w).differentiableAt
  have hdv_diff : DifferentiableAt ℝ (fun z ↦ sol.dv k (slabMk z s)) w :=
    ((sol.dv k).hasSpatialFDerivAt s w).differentiableAt
  have h1W : DifferentiableAt ℝ (fun z ↦
      dLogJapaneseBracket r k z * japaneseBracket z ^ r) w := hd1_diff.mul hW_diff
  have h1Wv : DifferentiableAt ℝ (fun z ↦
      dLogJapaneseBracket r k z * japaneseBracket z ^ r *
        sol.v (slabMk z s)) w := h1W.mul hv_diff
  have hWdv : DifferentiableAt ℝ (fun z ↦
      japaneseBracket z ^ r * sol.dv k (slabMk z s)) w := hW_diff.mul hdv_diff
  rw [partialDeriv_add j h1Wv hWdv, partialDeriv_mul j h1W hv_diff,
    partialDeriv_mul j hd1_diff hW_diff, partialDeriv_mul j hW_diff hdv_diff,
    partialDeriv_dLogJapaneseBracket_eq r j k w, partialDeriv_japaneseBracket_rpow r j w,
    partialDeriv_apply, sol.v.fderiv_eq s w, partialDeriv_apply, (sol.dv k).fderiv_eq s w]
  ring

private theorem abs_partialDeriv3_u_le {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hv_val : ∀ p, |sol.v p| ≤ M₀)
    (hv_dx : ∀ p (k : Fin d), |spatialFDerivL sol.v p (EuclideanSpace.single k 1)| ≤ M₀)
    (hv_dxx : ∀ p (i j : Fin d),
      |spatialSecondFDerivL sol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M₀)
    (hdv_val : ∀ k p, |sol.dv k p| ≤ M₀)
    (hdv_dx : ∀ k p (i : Fin d), |spatialFDerivL (sol.dv k) p (EuclideanSpace.single i 1)| ≤ M₀)
    (hdv_dxx : ∀ k p (i j : Fin d),
      |spatialSecondFDerivL (sol.dv k) p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ M₀)
    (t : ℝ) (i j k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv i (partialDeriv j (partialDeriv k (sol.u t))) x| ≤
      (|(-((d : ℝ) + 3))| ^ 3 + 10 * |(-((d : ℝ) + 3))| ^ 2 + 24 * |(-((d : ℝ) + 3))| + 2) *
        M₀ * japaneseBracket x ^ (-((d : ℝ) + 3)) := by
  set r : ℝ := -((d : ℝ) + 3)
  set s : Icc t₀ t₁ := projIcc t₀ t₁ ht.le t
  set p := slabMk x s
  set W : ℝ := japaneseBracket x ^ r
  have hW : 0 ≤ W := Real.rpow_nonneg (japaneseBracket_nonneg x) r
  have hd1_le : ∀ (l : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |dLogJapaneseBracket r l z| ≤ |r| :=
    PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le r
  have hd2_le : ∀ (a b : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |d2LogJapaneseBracket r a b z| ≤ 2 * |r| :=
    PaperLib.Analysis.SpecialFunctions.abs_d2LogJapaneseBracket_le r
  have hd3_le : ∀ (a b c : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |d3LogJapaneseBracket r a b c z| ≤ 14 * |r| :=
    abs_d3LogJapaneseBracket_le r
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    (d2LogJapaneseBracket r j k w +
        dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) *
        sol.v (slabMk w s) +
      dLogJapaneseBracket r k w *
        spatialFDerivL sol.v (slabMk w s) (EuclideanSpace.single j 1) +
      dLogJapaneseBracket r j w * sol.dv k (slabMk w s) +
      spatialFDerivL (sol.dv k) (slabMk w s) (EuclideanSpace.single j 1)
  have hfun : partialDeriv j (partialDeriv k (sol.u t)) = fun w ↦ P w * japaneseBracket w ^ r :=
    funext fun w ↦ partialDeriv_partialDeriv_u_eq sol t j k w
  rw [hfun]
  have hd1_diff : ∀ l, DifferentiableAt ℝ (fun z ↦ dLogJapaneseBracket r l z) x :=
    fun l ↦ differentiableAt_dLogJapaneseBracket r l x
  have hd2_diff := differentiableAt_d2LogJapaneseBracket r j k x
  have hv_diff : DifferentiableAt ℝ (fun z ↦ sol.v (slabMk z s)) x :=
    (sol.v.hasSpatialFDerivAt s x).differentiableAt
  have hvx_has : HasFDerivAt (fun z ↦ spatialFDerivL sol.v (slabMk z s)
      (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (spatialSecondFDerivL sol.v p)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
        (sol.v.hasSpatialSecondFDerivAt s x)
  have hdv_diff : DifferentiableAt ℝ (fun z ↦ sol.dv k (slabMk z s)) x :=
    ((sol.dv k).hasSpatialFDerivAt s x).differentiableAt
  have hdvx_has : HasFDerivAt (fun z ↦ spatialFDerivL (sol.dv k) (slabMk z s)
      (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (spatialSecondFDerivL (sol.dv k) p)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
        ((sol.dv k).hasSpatialSecondFDerivAt s x)
  have hjk : DifferentiableAt ℝ (fun w ↦
      dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) x :=
    (hd1_diff j).mul (hd1_diff k)
  have hq1d : DifferentiableAt ℝ (fun w ↦
      d2LogJapaneseBracket r j k w +
        dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) x :=
    hd2_diff.add hjk
  have ht1d : DifferentiableAt ℝ (fun w ↦
      (d2LogJapaneseBracket r j k w +
        dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) *
        sol.v (slabMk w s)) x := hq1d.mul hv_diff
  have ht2d : DifferentiableAt ℝ (fun w ↦
      dLogJapaneseBracket r k w *
        spatialFDerivL sol.v (slabMk w s) (EuclideanSpace.single j 1)) x :=
    (hd1_diff k).mul hvx_has.differentiableAt
  have ht3d : DifferentiableAt ℝ (fun w ↦
      dLogJapaneseBracket r j w * sol.dv k (slabMk w s)) x :=
    (hd1_diff j).mul hdv_diff
  have ht12d : DifferentiableAt ℝ (fun w ↦
      (d2LogJapaneseBracket r j k w +
        dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) *
        sol.v (slabMk w s) +
      dLogJapaneseBracket r k w *
        spatialFDerivL sol.v (slabMk w s) (EuclideanSpace.single j 1)) x := ht1d.add ht2d
  have ht123d : DifferentiableAt ℝ (fun w ↦
      (d2LogJapaneseBracket r j k w +
        dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) *
        sol.v (slabMk w s) +
      dLogJapaneseBracket r k w *
        spatialFDerivL sol.v (slabMk w s) (EuclideanSpace.single j 1) +
      dLogJapaneseBracket r j w * sol.dv k (slabMk w s)) x := ht12d.add ht3d
  have hP_diff : DifferentiableAt ℝ P x := ht123d.add hdvx_has.differentiableAt
  have hW_diff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
      japaneseBracket z ^ r) x := ((contDiff_japaneseBracket_rpow r).differentiable (by simp)) x
  rw [partialDeriv_mul i hP_diff hW_diff, partialDeriv_japaneseBracket_rpow r i x]
  have hq0_abs : |d2LogJapaneseBracket r j k x +
      dLogJapaneseBracket r j x * dLogJapaneseBracket r k x| ≤
      2 * |r| + |r| ^ 2 := by
    calc _ ≤ |d2LogJapaneseBracket r j k x| +
            |dLogJapaneseBracket r j x| *
              |dLogJapaneseBracket r k x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * |r| + |r| * |r| := add_le_add (hd2_le j k x)
          (mul_le_mul (hd1_le j x) (hd1_le k x) (abs_nonneg _) (abs_nonneg r))
      _ = 2 * |r| + |r| ^ 2 := by ring
  have hP_abs : |P x| ≤ (4 * |r| + |r| ^ 2 + 1) * M₀ := by
    have h1 : |(d2LogJapaneseBracket r j k x +
        dLogJapaneseBracket r j x * dLogJapaneseBracket r k x) *
        sol.v p| ≤ (2 * |r| + |r| ^ 2) * M₀ := by
      rw [abs_mul]; exact mul_le_mul hq0_abs (hv_val p) (abs_nonneg _) (by positivity)
    have h2 : |dLogJapaneseBracket r k x *
        spatialFDerivL sol.v p (EuclideanSpace.single j 1)| ≤ |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd1_le k x) (hv_dx p j) (abs_nonneg _) (abs_nonneg r)
    have h3 : |dLogJapaneseBracket r j x * sol.dv k p| ≤ |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd1_le j x) (hdv_val k p) (abs_nonneg _) (abs_nonneg r)
    have h4 : |spatialFDerivL (sol.dv k) p (EuclideanSpace.single j 1)| ≤ M₀ := hdv_dx k p j
    dsimp only [P]
    have htri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    exact (htri _ _ _ _).trans (by linarith)
  have hq1_abs : |partialDeriv i (fun w ↦ d2LogJapaneseBracket r j k w +
      dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) x| ≤
      14 * |r| + 4 * |r| ^ 2 := by
    rw [partialDeriv_add i hd2_diff hjk, partialDeriv_mul i (hd1_diff j) (hd1_diff k),
      partialDeriv_d2LogJapaneseBracket_eq r i j k x,
      partialDeriv_dLogJapaneseBracket_eq r i k x, partialDeriv_dLogJapaneseBracket_eq r i j x]
    have ha : |dLogJapaneseBracket r j x *
        d2LogJapaneseBracket r i k x| ≤ 2 * |r| ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul (hd1_le j x) (hd2_le i k x) (abs_nonneg _) (abs_nonneg r)
      nlinarith
    have hb : |d2LogJapaneseBracket r i j x *
        dLogJapaneseBracket r k x| ≤ 2 * |r| ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul (hd2_le i j x) (hd1_le k x) (abs_nonneg _) (by positivity)
      nlinarith
    calc _ ≤ |d3LogJapaneseBracket r i j k x| +
            |dLogJapaneseBracket r j x * d2LogJapaneseBracket r i k x +
              d2LogJapaneseBracket r i j x *
                dLogJapaneseBracket r k x| := abs_add_le _ _
      _ ≤ 14 * |r| + (2 * |r| ^ 2 + 2 * |r| ^ 2) :=
          add_le_add (hd3_le i j k x) ((abs_add_le _ _).trans (add_le_add ha hb))
      _ = 14 * |r| + 4 * |r| ^ 2 := by ring
  have hvx_pd : partialDeriv i (fun w ↦ spatialFDerivL sol.v (slabMk w s)
      (EuclideanSpace.single j 1)) x =
      spatialSecondFDerivL sol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [partialDeriv_apply, hvx_has.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have hdvx_pd : partialDeriv i (fun w ↦ spatialFDerivL (sol.dv k) (slabMk w s)
      (EuclideanSpace.single j 1)) x =
      spatialSecondFDerivL (sol.dv k) p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    rw [partialDeriv_apply, hdvx_has.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
  have hdP_abs : |partialDeriv i P x| ≤ (5 * |r| ^ 2 + 22 * |r| + 1) * M₀ := by
    dsimp only [P]
    rw [partialDeriv_add i ht123d hdvx_has.differentiableAt,
      partialDeriv_add i ht12d ht3d, partialDeriv_add i ht1d ht2d,
      partialDeriv_mul i hq1d hv_diff, partialDeriv_mul i (hd1_diff k) hvx_has.differentiableAt,
      partialDeriv_mul i (hd1_diff j) hdv_diff, partialDeriv_dLogJapaneseBracket_eq r i k x,
      partialDeriv_dLogJapaneseBracket_eq r i j x, hvx_pd, hdvx_pd]
    simp only [partialDeriv_apply, sol.v.fderiv_eq s x, (sol.dv k).fderiv_eq s x]
    have ha1 : |(d2LogJapaneseBracket r j k x +
        dLogJapaneseBracket r j x * dLogJapaneseBracket r k x) *
        spatialFDerivL sol.v p (EuclideanSpace.single i 1)| ≤ (2 * |r| + |r| ^ 2) * M₀ := by
      rw [abs_mul]; exact mul_le_mul hq0_abs (hv_dx p i) (abs_nonneg _) (by positivity)
    have ha2 : |partialDeriv i (fun w ↦ d2LogJapaneseBracket r j k w +
        dLogJapaneseBracket r j w * dLogJapaneseBracket r k w) x *
        sol.v p| ≤ (14 * |r| + 4 * |r| ^ 2) * M₀ := by
      rw [abs_mul]; exact mul_le_mul hq1_abs (hv_val p) (abs_nonneg _) (by positivity)
    have ha3 : |dLogJapaneseBracket r k x *
        spatialSecondFDerivL sol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd1_le k x) (hv_dxx p i j) (abs_nonneg _) (abs_nonneg r)
    have ha4 : |d2LogJapaneseBracket r i k x *
        spatialFDerivL sol.v p (EuclideanSpace.single j 1)| ≤ 2 * |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd2_le i k x) (hv_dx p j) (abs_nonneg _) (by positivity)
    have ha5 : |dLogJapaneseBracket r j x *
        spatialFDerivL (sol.dv k) p (EuclideanSpace.single i 1)| ≤ |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd1_le j x) (hdv_dx k p i) (abs_nonneg _) (abs_nonneg r)
    have ha6 : |d2LogJapaneseBracket r i j x * sol.dv k p| ≤ 2 * |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd2_le i j x) (hdv_val k p) (abs_nonneg _) (by positivity)
    have ha7 : |spatialSecondFDerivL (sol.dv k) p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ M₀ := hdv_dxx k p i j
    have htri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    calc _ ≤ _ := htri _ _ _ _
      _ ≤ ((2 * |r| + |r| ^ 2) * M₀ + (14 * |r| + 4 * |r| ^ 2) * M₀) +
          (|r| * M₀ + 2 * |r| * M₀) + (|r| * M₀ + 2 * |r| * M₀) + M₀ := by
          gcongr
          · exact (abs_add_le _ _).trans
              (add_le_add ha1 (by simpa only [partialDeriv_apply] using ha2))
          · exact (abs_add_le _ _).trans (add_le_add ha3 ha4)
          · exact (abs_add_le _ _).trans (add_le_add ha5 ha6)
      _ = (5 * |r| ^ 2 + 22 * |r| + 1) * M₀ := by ring
  have hprod1 : |P x * (dLogJapaneseBracket r i x * W)| ≤
      (4 * |r| + |r| ^ 2 + 1) * M₀ * |r| * W := by
    rw [abs_mul, abs_mul, abs_of_nonneg hW]
    have htmp := mul_le_mul hP_abs (hd1_le i x) (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right htmp hW
    linarith
  have hprod2 : |partialDeriv i P x * W| ≤ (5 * |r| ^ 2 + 22 * |r| + 1) * M₀ * W := by
    rw [abs_mul, abs_of_nonneg hW]
    exact mul_le_mul_of_nonneg_right hdP_abs hW
  have hfinal : ((4 * |r| + |r| ^ 2 + 1) * |r| + (5 * |r| ^ 2 + 22 * |r| + 1)) * M₀ ≤
      (|r| ^ 3 + 10 * |r| ^ 2 + 24 * |r| + 2) * M₀ := by
    have : (4 * |r| + |r| ^ 2 + 1) * |r| + (5 * |r| ^ 2 + 22 * |r| + 1) ≤
        |r| ^ 3 + 10 * |r| ^ 2 + 24 * |r| + 2 := by nlinarith [abs_nonneg r]
    exact mul_le_mul_of_nonneg_right this hM₀
  calc _ ≤ |P x * (dLogJapaneseBracket r i x * W)| + |partialDeriv i P x * W| :=
        abs_add_le _ _
    _ ≤ ((4 * |r| + |r| ^ 2 + 1) * |r| + (5 * |r| ^ 2 + 22 * |r| + 1)) * M₀ * W := by linarith
    _ ≤ (|r| ^ 3 + 10 * |r| ^ 2 + 24 * |r| + 2) * M₀ * W := mul_le_mul_of_nonneg_right hfinal hW

/-- Uniform `O(⟨x⟩^{-(d+3)})` decay bound for `sol.u`, its time derivative, and its spatial
derivatives up to third order (and `dkt`) on `[t₀, t₁]`. -/
theorem DecayingForwardSolution.exists_decay_bound {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) :
    ∃ C ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin d),
      |sol.u t x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      |sol.ut t x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ k : Fin d, |partialDeriv k (sol.u t) x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ k : Fin d, |sol.dkt k t x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ i j : Fin d,
        |partialDeriv i (partialDeriv j (sol.u t)) x| ≤
          C * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ i j k : Fin d,
        |partialDeriv i (partialDeriv j (partialDeriv k (sol.u t))) x| ≤
          C * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
  set r : ℝ := -((d : ℝ) + 3)
  set M₀ : ℝ := ‖sol.v‖ + ∑ k : Fin d, ‖sol.dv k‖
  have hM₀ : 0 ≤ M₀ := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  have hv_le : ‖sol.v‖ ≤ M₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
  have hdv_le : ∀ k : Fin d, ‖sol.dv k‖ ≤ M₀ := fun k ↦
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (sol.dv j)) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (norm_nonneg sol.v))
  have hv_val : ∀ p, |sol.v p| ≤ M₀ := fun p ↦
    ((valueL sol.v).norm_coe_le_norm p).trans ((norm_valueL_le sol.v).trans hv_le)
  have hv_t : ∀ p, |timeDerivL sol.v p| ≤ M₀ := fun p ↦
    (HolderSpace.norm_apply_le (timeDerivL sol.v) p).trans ((norm_timeDerivL_le sol.v).trans hv_le)
  have hv_dx : ∀ p (k : Fin d), |spatialFDerivL sol.v p (EuclideanSpace.single k 1)| ≤ M₀ :=
    fun p k ↦ by
      have h1 := (spatialFDerivL sol.v p).le_opNorm (EuclideanSpace.single k 1)
      have h2 : ‖spatialFDerivL sol.v p‖ ≤ M₀ :=
        ((spatialFDerivL sol.v).norm_coe_le_norm p).trans
          ((norm_spatialFDerivL_le sol.v).trans hv_le)
      simpa [Real.norm_eq_abs] using h1.trans (by simpa using h2)
  have hv_dxx : ∀ p (i j : Fin d),
      |spatialSecondFDerivL sol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        M₀ := fun p i j ↦ by
    have h1 := (spatialSecondFDerivL sol.v p).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have h2 : ‖spatialSecondFDerivL sol.v p‖ ≤ M₀ :=
      (HolderSpace.norm_apply_le (spatialSecondFDerivL sol.v) p).trans
        ((norm_spatialSecondFDerivL_le sol.v).trans hv_le)
    simpa [Real.norm_eq_abs] using h1.trans (by simpa using h2)
  have hdv_val : ∀ k p, |sol.dv k p| ≤ M₀ := fun k p ↦
    ((valueL (sol.dv k)).norm_coe_le_norm p).trans ((norm_valueL_le _).trans (hdv_le k))
  have hdv_t : ∀ k p, |timeDerivL (sol.dv k) p| ≤ M₀ := fun k p ↦
    (HolderSpace.norm_apply_le (timeDerivL (sol.dv k)) p).trans
      ((norm_timeDerivL_le _).trans (hdv_le k))
  have hdv_dx : ∀ k p (i : Fin d), |spatialFDerivL (sol.dv k) p (EuclideanSpace.single i 1)| ≤
      M₀ := fun k p i ↦ by
    have h1 := (spatialFDerivL (sol.dv k) p).le_opNorm (EuclideanSpace.single i 1)
    have h2 : ‖spatialFDerivL (sol.dv k) p‖ ≤ M₀ :=
      ((spatialFDerivL (sol.dv k)).norm_coe_le_norm p).trans
        ((norm_spatialFDerivL_le _).trans (hdv_le k))
    simpa [Real.norm_eq_abs] using h1.trans (by simpa using h2)
  have hdv_dxx : ∀ k p (i j : Fin d),
      |spatialSecondFDerivL (sol.dv k) p (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)| ≤ M₀ := fun k p i j ↦ by
    have h1 := (spatialSecondFDerivL (sol.dv k) p).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have h2 : ‖spatialSecondFDerivL (sol.dv k) p‖ ≤ M₀ :=
      (HolderSpace.norm_apply_le (spatialSecondFDerivL (sol.dv k)) p).trans
        ((norm_spatialSecondFDerivL_le _).trans (hdv_le k))
    simpa [Real.norm_eq_abs] using h1.trans (by simpa using h2)
  have hd1_le : ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      |dLogJapaneseBracket r k x| ≤ |r| :=
    PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le r
  have hd2_le : ∀ (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      |d2LogJapaneseBracket r i j x| ≤ 2 * |r| :=
    PaperLib.Analysis.SpecialFunctions.abs_d2LogJapaneseBracket_le r
  set C : ℝ := (|r| ^ 3 + 10 * |r| ^ 2 + 24 * |r| + 2) * M₀
  have hC : 0 ≤ C := mul_nonneg (by positivity) hM₀
  refine ⟨C, hC, fun t _ x ↦ ?_⟩
  set s : Icc t₀ t₁ := projIcc t₀ t₁ ht.le t
  set p := slabMk x s
  set W : ℝ := japaneseBracket x ^ r
  have hW : 0 ≤ W := Real.rpow_nonneg (japaneseBracket_nonneg x) r
  have hCM : M₀ ≤ C := by
    dsimp only [C]
    nlinarith [abs_nonneg r, sq_nonneg |r|, pow_nonneg (abs_nonneg r) 3, hM₀]
  have hC1 : (|r| + 1) * M₀ ≤ C := by
    dsimp only [C]
    nlinarith [abs_nonneg r, sq_nonneg |r|, pow_nonneg (abs_nonneg r) 3, hM₀]
  have hu_bd : |sol.u t x| ≤ C * W := by
    rw [sol.u_apply, abs_mul, abs_of_nonneg hW, mul_comm W]
    exact mul_le_mul_of_nonneg_right ((hv_val p).trans hCM) hW
  have hut_bd : |sol.ut t x| ≤ C * W := by
    change |W * timeDerivL sol.v p| ≤ C * W
    rw [abs_mul, abs_of_nonneg hW, mul_comm W]
    exact mul_le_mul_of_nonneg_right ((hv_t p).trans hCM) hW
  have hdu_bd : ∀ k, |partialDeriv k (sol.u t) x| ≤ C * W := fun k ↦ by
    rw [sol.partialDeriv_u_eq k t x]
    have h1 : |dLogJapaneseBracket r k x * W * sol.v p| ≤ |r| * M₀ * W := by
      rw [abs_mul, abs_mul, abs_of_nonneg hW]
      have := mul_le_mul (hd1_le k x) (hv_val p) (abs_nonneg _) (abs_nonneg r); nlinarith
    have h2 : |W * sol.dv k p| ≤ M₀ * W := by
      rw [abs_mul, abs_of_nonneg hW]; nlinarith [hdv_val k p]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (|r| + 1) * M₀ * W := by linarith
      _ ≤ C * W := mul_le_mul_of_nonneg_right hC1 hW
  have hdkt_bd : ∀ k, |sol.dkt k t x| ≤ C * W := fun k ↦ by
    change |dLogJapaneseBracket r k x * W * timeDerivL sol.v p +
        W * timeDerivL (sol.dv k) p| ≤ C * W
    have h1 : |dLogJapaneseBracket r k x * W * timeDerivL sol.v p| ≤
        |r| * M₀ * W := by
      rw [abs_mul, abs_mul, abs_of_nonneg hW]
      have := mul_le_mul (hd1_le k x) (hv_t p) (abs_nonneg _) (abs_nonneg r); nlinarith
    have h2 : |W * timeDerivL (sol.dv k) p| ≤ M₀ * W := by
      rw [abs_mul, abs_of_nonneg hW]; nlinarith [hdv_t k p]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (|r| + 1) * M₀ * W := by linarith
      _ ≤ C * W := mul_le_mul_of_nonneg_right hC1 hW
  have hddu_bd : ∀ j k, |partialDeriv j (partialDeriv k (sol.u t)) x| ≤ C * W := fun j k ↦ by
    rw [partialDeriv_partialDeriv_u_eq sol t j k x, abs_mul, abs_of_nonneg hW]
    refine mul_le_mul_of_nonneg_right ?_ hW
    have t1 : |(d2LogJapaneseBracket r j k x +
        dLogJapaneseBracket r j x * dLogJapaneseBracket r k x) *
        sol.v p| ≤ (2 * |r| + |r| ^ 2) * M₀ := by
      rw [abs_mul]
      refine mul_le_mul ?_ (hv_val p) (abs_nonneg _) (by positivity)
      calc _ ≤ |d2LogJapaneseBracket r j k x| +
              |dLogJapaneseBracket r j x| *
                |dLogJapaneseBracket r k x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 2 * |r| + |r| * |r| := add_le_add (hd2_le j k x)
            (mul_le_mul (hd1_le j x) (hd1_le k x) (abs_nonneg _) (abs_nonneg r))
        _ = 2 * |r| + |r| ^ 2 := by ring
    have t2 : |dLogJapaneseBracket r k x *
        spatialFDerivL sol.v p (EuclideanSpace.single j 1)| ≤ |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd1_le k x) (hv_dx p j) (abs_nonneg _) (abs_nonneg r)
    have t3 : |dLogJapaneseBracket r j x * sol.dv k p| ≤ |r| * M₀ := by
      rw [abs_mul]; exact mul_le_mul (hd1_le j x) (hdv_val k p) (abs_nonneg _) (abs_nonneg r)
    have t4 : |spatialFDerivL (sol.dv k) p (EuclideanSpace.single j 1)| ≤ M₀ := hdv_dx k p j
    have hsum_le : (4 * |r| + |r| ^ 2 + 1) * M₀ ≤ C := by
      have : 4 * |r| + |r| ^ 2 + 1 ≤ |r| ^ 3 + 10 * |r| ^ 2 + 24 * |r| + 2 := by
        nlinarith [abs_nonneg r, sq_nonneg |r|, pow_nonneg (abs_nonneg r) 3]
      exact mul_le_mul_of_nonneg_right this hM₀
    have htri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    calc _ ≤ _ := htri _ _ _ _
      _ ≤ (2 * |r| + |r| ^ 2) * M₀ + |r| * M₀ + |r| * M₀ + M₀ := by linarith
      _ = (4 * |r| + |r| ^ 2 + 1) * M₀ := by ring
      _ ≤ C := hsum_le
  have hdddu_bd : ∀ i j k,
      |partialDeriv i (partialDeriv j (partialDeriv k (sol.u t))) x| ≤ C * W := fun i j k ↦
    abs_partialDeriv3_u_le sol hM₀ hv_val hv_dx hv_dxx hdv_val hdv_dx hdv_dxx t i j k x
  exact ⟨hu_bd, hut_bd, hdu_bd, hdkt_bd, hddu_bd, hdddu_bd⟩

/-- Continuity in time of `sol.u`, `sol.ut`, `∂_k u`, `sol.dkt k`, and `∂_j ∂_k u` at each `x`. -/
theorem DecayingForwardSolution.continuous_time_fields {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t ↦ sol.u t x) ∧
    Continuous (fun t ↦ sol.ut t x) ∧
    (∀ k, Continuous (fun t ↦ partialDeriv k (sol.u t) x)) ∧
    (∀ k, Continuous (fun t ↦ sol.dkt k t x)) ∧
    (∀ j k, Continuous (fun t ↦ partialDeriv j (partialDeriv k (sol.u t)) x)) := by
  have hproj : Continuous (projIcc t₀ t₁ ht.le) := continuous_projIcc
  have hslab : Continuous (fun t : ℝ ↦ slabMk x (projIcc t₀ t₁ ht.le t)) :=
    continuous_slabMk.comp (continuous_const.prodMk hproj)
  have h1 : Continuous (fun t ↦ sol.u t x) := by
    have heq : (fun t ↦ sol.u t x) =
        fun t ↦ japaneseBracket x ^ (-((d : ℝ) + 3)) * sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) :=
      funext fun t ↦ sol.u_apply t x
    rw [heq]
    exact continuous_const.mul ((valueL sol.v).continuous.comp hslab)
  have h2 : Continuous (fun t ↦ sol.ut t x) :=
    continuous_const.mul ((timeDerivL sol.v).continuous.comp hslab)
  have h3 : ∀ k, Continuous (fun t ↦ partialDeriv k (sol.u t) x) := fun k ↦ by
    have heq : (fun t ↦ partialDeriv k (sol.u t) x) = fun t ↦
        dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
          japaneseBracket x ^ (-((d : ℝ) + 3)) * sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) +
        japaneseBracket x ^ (-((d : ℝ) + 3)) * sol.dv k (slabMk x (projIcc t₀ t₁ ht.le t)) :=
      funext fun t ↦ sol.partialDeriv_u_eq k t x
    rw [heq]
    exact (continuous_const.mul ((valueL sol.v).continuous.comp hslab)).add
      (continuous_const.mul ((valueL (sol.dv k)).continuous.comp hslab))
  have h4 : ∀ k, Continuous (fun t ↦ sol.dkt k t x) := fun k ↦
    (continuous_const.mul ((timeDerivL sol.v).continuous.comp hslab)).add
      (continuous_const.mul ((timeDerivL (sol.dv k)).continuous.comp hslab))
  have h5 : ∀ j k, Continuous (fun t ↦ partialDeriv j (partialDeriv k (sol.u t)) x) := fun j k ↦ by
    have heq : (fun t ↦ partialDeriv j (partialDeriv k (sol.u t)) x) = fun t ↦
        ((d2LogJapaneseBracket (-((d : ℝ) + 3)) j k x +
            dLogJapaneseBracket (-((d : ℝ) + 3)) j x *
              dLogJapaneseBracket (-((d : ℝ) + 3)) k x) *
            sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) +
          dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
            spatialFDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) (EuclideanSpace.single j 1) +
          dLogJapaneseBracket (-((d : ℝ) + 3)) j x *
            sol.dv k (slabMk x (projIcc t₀ t₁ ht.le t)) +
          spatialFDerivL (sol.dv k) (slabMk x (projIcc t₀ t₁ ht.le t))
            (EuclideanSpace.single j 1)) * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
      funext fun t ↦ partialDeriv_partialDeriv_u_eq sol t j k x
    rw [heq]
    have hcv := (valueL sol.v).continuous.comp hslab
    have hcdv := (valueL (sol.dv k)).continuous.comp hslab
    have hcvx := ((spatialFDerivL sol.v).continuous.comp hslab).clm_apply
      (continuous_const (y := EuclideanSpace.single j 1))
    have hcdvx := ((spatialFDerivL (sol.dv k)).continuous.comp hslab).clm_apply
      (continuous_const (y := EuclideanSpace.single j 1))
    exact ((((continuous_const.mul hcv).add (continuous_const.mul hcvx)).add
      (continuous_const.mul hcdv)).add hcdvx).mul continuous_const
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Every time slice `sol.u t` (`t ∈ [t₀, t₁]`) belongs to the initial space `X_d`. -/
theorem DecayingForwardSolution.memParabolicInitialSpace_u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    MemParabolicInitialSpace (sol.u t) := by
  obtain ⟨C, hC, hbd⟩ := sol.exists_decay_bound
  have hcd : ContDiff ℝ 2 (sol.u t) := sol.contDiff_u t
  have hL1 : MemWeightedL1 1 (sol.u t) := by
    refine integrable_of_abs_le_japaneseBracket_neg (C := C) (r := (d : ℝ) + 2) (by linarith)
      ((continuous_japaneseBracket_rpow 1).aestronglyMeasurable.mul
        hcd.continuous.aestronglyMeasurable) fun x ↦ ?_
    rw [Real.rpow_one, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
    have hu := (hbd t htmem x).1
    have hpow : japaneseBracket x * japaneseBracket x ^ (-((d : ℝ) + 3)) =
        japaneseBracket x ^ (-((d : ℝ) + 2)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (japaneseBracket x)]
      rw [← Real.rpow_add (japaneseBracket_pos x)]; congr 1; ring
    calc japaneseBracket x * |sol.u t x|
        ≤ japaneseBracket x * (C * japaneseBracket x ^ (-((d : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hu (japaneseBracket_nonneg x)
      _ = C * japaneseBracket x ^ (-((d : ℝ) + 2)) := by rw [← hpow]; ring
  have hL2 : MemLp (sol.u t) 2 volume := by
    rw [memLp_two_iff_integrable_sq hcd.continuous.aestronglyMeasurable]
    refine integrable_of_abs_le_japaneseBracket_neg (C := C ^ 2) (r := (d : ℝ) + 3) (by linarith)
      (hcd.continuous.pow 2).aestronglyMeasurable fun x ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have hu := (hbd t htmem x).1
    have hW1 : japaneseBracket x ^ (-((d : ℝ) + 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by linarith)
    have hW0 : 0 ≤ japaneseBracket x ^ (-((d : ℝ) + 3)) :=
      Real.rpow_nonneg (japaneseBracket_nonneg x) _
    have hsq : (sol.u t x) ^ 2 ≤ (C * japaneseBracket x ^ (-((d : ℝ) + 3))) ^ 2 := by
      rw [← sq_abs (sol.u t x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    nlinarith [sq_nonneg C, mul_le_of_le_one_right hW0 hW1]
  have hgrad_L2 : MemLp (gradient (sol.u t)) 2 volume := by
    have hg_cont : Continuous (gradient (sol.u t)) :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hcd.continuous_fderiv (by simp)))
    rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
    refine integrable_of_abs_le_japaneseBracket_neg (C := (d : ℝ) * C ^ 2) (r := (d : ℝ) + 3)
      (by linarith) (hg_cont.norm.pow 2).aestronglyMeasurable fun x ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sum_partialDeriv_sq_eq_norm_gradient_sq
      (hcd.differentiable (by simp) x)]
    have hW1 : japaneseBracket x ^ (-((d : ℝ) + 3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by linarith)
    have hW0 : 0 ≤ japaneseBracket x ^ (-((d : ℝ) + 3)) :=
      Real.rpow_nonneg (japaneseBracket_nonneg x) _
    calc ∑ k : Fin d, (partialDeriv k (sol.u t) x) ^ 2
        ≤ ∑ _k : Fin d, C ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk := (hbd t htmem x).2.2.1 k
          have hsq : (partialDeriv k (sol.u t) x) ^ 2 ≤
              (C * japaneseBracket x ^ (-((d : ℝ) + 3))) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
          nlinarith [sq_nonneg C, mul_le_of_le_one_right hW0 hW1]
      _ = (d : ℝ) * C ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3)) := by
          simp [Finset.sum_const, mul_assoc]
  exact ⟨⟨hL1, hL2⟩, ⟨hL2, gradient (sol.u t),
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hcd.of_le (by simp)).contDiffOn, hgrad_L2⟩⟩

/-- Time-space integration by parts identity `∫ φ * ∂_t(∂_k u) = -∫ (∂_k φ) * ∂_t u` via
uniqueness of 1D time derivatives, avoiding any mixed-partial commutation theorem. -/
theorem DecayingForwardSolution.integral_mul_dkt_eq_neg {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (k : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) {M : ℝ} (hM : 0 ≤ M)
    (hφ_bd : ∀ x, |φ x| ≤ M * japaneseBracket x)
    (hdφ_bd : ∀ x, |partialDeriv k φ x| ≤ M * japaneseBracket x)
    {t : ℝ} (htmem : t ∈ Ioo t₀ t₁) :
    ∫ x, φ x * sol.dkt k t x = -∫ x, partialDeriv k φ x * sol.ut t x := by
  obtain ⟨C, hC, hbd⟩ := sol.exists_decay_bound
  have hbr_mul : ∀ x : EuclideanSpace ℝ (Fin d),
      japaneseBracket x * japaneseBracket x ^ (-((d : ℝ) + 3)) =
        japaneseBracket x ^ (-((d : ℝ) + 2)) := fun x ↦ by
    conv_lhs => arg 1; rw [← Real.rpow_one (japaneseBracket x)]
    rw [← Real.rpow_add (japaneseBracket_pos x)]; congr 1; ring
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      M * C * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (M * C)
  have hdφ_cont : Continuous (partialDeriv k φ) := by
    have hfn : partialDeriv k φ = fun x ↦ fderiv ℝ φ x (EuclideanSpace.single k 1) :=
      funext fun x ↦ partialDeriv_apply k φ x
    rw [hfn]
    exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdkt_cont : Continuous (sol.dkt k t) := by
    have h1 : Continuous (fun x ↦ dLogJapaneseBracket (-((d : ℝ) + 3)) k x) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (differentiableAt_dLogJapaneseBracket (-((d : ℝ) + 3)) k x).continuousAt
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        japaneseBracket x ^ (-((d : ℝ) + 3))) := continuous_japaneseBracket_rpow _
    have hsl : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        slabMk x (projIcc t₀ t₁ ht.le t)) :=
      continuous_slabMk.comp (continuous_id.prodMk continuous_const)
    exact ((h1.mul h2).mul ((timeDerivL sol.v).continuous.comp hsl)).add
      (h2.mul ((timeDerivL (sol.dv k)).continuous.comp hsl))
  have hprod_le : ∀ (a b : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      |a| ≤ M * japaneseBracket x → |b| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) →
      ‖a * b‖ ≤ M * C * japaneseBracket x ^ (-((d : ℝ) + 2)) := fun a b x ha hb ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hM (japaneseBracket_nonneg x))
    have h2 : M * japaneseBracket x * (C * japaneseBracket x ^ (-((d : ℝ) + 3))) =
        M * C * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
      rw [← hbr_mul x]; ring
    linarith
  have hd1 : HasDerivAt (fun s ↦ ∫ x, φ x * partialDeriv k (sol.u s) x)
      (∫ x, φ x * sol.dkt k t x) t := by
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds htmem.1 htmem.2)
      (Eventually.of_forall fun s ↦ hφ.continuous.aestronglyMeasurable.mul
        ((sol.contDiff_partialDeriv_u k s).continuous.aestronglyMeasurable))
      (hdom.mono' (hφ.continuous.aestronglyMeasurable.mul
        ((sol.contDiff_partialDeriv_u k t).continuous.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦
          hprod_le _ _ x (hφ_bd x) ((hbd t (Ioo_subset_Icc_self htmem) x).2.2.1 k)))
      (hφ.continuous.aestronglyMeasurable.mul hdkt_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x s hs ↦
        hprod_le _ _ x (hφ_bd x) ((hbd s (Ioo_subset_Icc_self hs) x).2.2.2.1 k))
      hdom
      (Eventually.of_forall fun x s hs ↦ (sol.hasDerivAt_partialDeriv_u k x hs).const_mul (φ x))
    exact h1.2
  have hd2 : HasDerivAt (fun s ↦ -∫ x, partialDeriv k φ x * sol.u s x)
      (-∫ x, partialDeriv k φ x * sol.ut t x) t := by
    have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds htmem.1 htmem.2)
      (Eventually.of_forall fun s ↦ hdφ_cont.aestronglyMeasurable.mul
        ((sol.contDiff_u s).continuous.aestronglyMeasurable))
      (hdom.mono' (hdφ_cont.aestronglyMeasurable.mul
        ((sol.contDiff_u t).continuous.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦
          hprod_le _ _ x (hdφ_bd x) ((hbd t (Ioo_subset_Icc_self htmem) x).1)))
      (hdφ_cont.aestronglyMeasurable.mul
        ((continuous_japaneseBracket_rpow _).mul
          ((timeDerivL sol.v).continuous.comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      (Eventually.of_forall fun x s hs ↦
        hprod_le _ _ x (hdφ_bd x) ((hbd s (Ioo_subset_Icc_self hs) x).2.1))
      hdom
      (Eventually.of_forall fun x s hs ↦ (sol.hasDerivAt_u x hs).const_mul (partialDeriv k φ x))
    exact h2.2.neg
  have heq : (fun s ↦ ∫ x, φ x * partialDeriv k (sol.u s) x) =ᶠ[𝓝 t]
      fun s ↦ -∫ x, partialDeriv k φ x * sol.u s x := by
    filter_upwards [Ioo_mem_nhds htmem.1 htmem.2] with s hs
    have hs_icc := Ioo_subset_Icc_self hs
    exact integral_mul_partialDeriv_eq_neg k
      (hdom.mono' (hdφ_cont.aestronglyMeasurable.mul
        ((sol.contDiff_u s).continuous.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ hprod_le _ _ x (hdφ_bd x) (hbd s hs_icc x).1))
      (hdom.mono' (hφ.continuous.aestronglyMeasurable.mul
        ((sol.contDiff_partialDeriv_u k s).continuous.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ hprod_le _ _ x (hφ_bd x) ((hbd s hs_icc x).2.2.1 k)))
      (hdom.mono' (hφ.continuous.aestronglyMeasurable.mul
        ((sol.contDiff_u s).continuous.aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ hprod_le _ _ x (hφ_bd x) (hbd s hs_icc x).1))
      (fun x ↦ hφ.differentiable one_ne_zero x)
      (fun x ↦ (sol.contDiff_u s).differentiable (by simp) x)
  exact (hd1.congr_of_eventuallyEq heq.symm).unique hd2

/-- Time derivative of a bracket-growing backward solution `bsol.psi`. -/
def BracketBackwardSolution.psit {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  japaneseBracket x * timeDerivL bsol.v (slabMk x (projIcc t₀ t₁ ht.le t))

/-- Spatial `C²` regularity of each time slice `bsol.psi t` of a backward solution. -/
theorem BracketBackwardSolution.contDiff_psi {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) (t : ℝ) :
    ContDiff ℝ 2 (bsol.psi t) := by
  have heq : bsol.psi t = fun x ↦ japaneseBracket x * bsol.v (slabMk x (projIcc t₀ t₁ ht.le t)) :=
    funext fun x ↦ bsol.psi_apply t x
  rw [heq]
  have hbr : ContDiff ℝ 2 (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) := by
    have heq2 : (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) =
        fun x ↦ japaneseBracket x ^ (1 : ℝ) := funext fun x ↦ (Real.rpow_one _).symm
    rw [heq2]; exact (contDiff_japaneseBracket_rpow 1).of_le (by simp)
  exact hbr.mul (bsol.v.contDiff_spatialSlice (projIcc t₀ t₁ ht.le t))

/-- Time differentiability of `s ↦ bsol.psi s x` within `[t₀, t₁]` with derivative
`bsol.psit t x`. -/
theorem BracketBackwardSolution.hasDerivWithinAt_psi {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    HasDerivWithinAt (fun s ↦ bsol.psi s x) (bsol.psit t x) (Icc t₀ t₁) t := by
  have hv := (bsol.v.hasTimeDerivWithinAt x ⟨t, htmem⟩).const_mul (japaneseBracket x)
  rw [BracketBackwardSolution.psit, projIcc_of_mem ht.le htmem]
  refine hv.congr (fun s hs ↦ ?_) ?_
  · simp [timeExtension_def]
  · simp [timeExtension_def]

/-- Two-sided time differentiability of `s ↦ bsol.psi s x` at interior times `t ∈ (t₀, t₁)`. -/
theorem BracketBackwardSolution.hasDerivAt_psi {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (htmem : t ∈ Ioo t₀ t₁) :
    HasDerivAt (fun s ↦ bsol.psi s x) (bsol.psit t x) t :=
  (bsol.hasDerivWithinAt_psi x (Ioo_subset_Icc_self htmem)).hasDerivAt
    (Icc_mem_nhds htmem.1 htmem.2)

/-- Divergence-form backward PDE `bsol.psit t x = -div(A_ε(t) ∇(bsol.psi t))(x)` on `[t₀, t₁]`. -/
theorem BracketBackwardSolution.psit_eq_neg_div {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) {t : ℝ} (htmem : t ∈ Icc t₀ t₁)
    (hyt : y t ∈ K) (x : EuclideanSpace ℝ (Fin d)) :
    bsol.psit t x =
      -∑ i : Fin d, partialDeriv i
        (fun w ↦ ∑ j : Fin d, mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j w *
          partialDeriv j (bsol.psi t) w) x := by
  have hd : derivWithin (fun s ↦ bsol.psi s x) (Icc t₀ t₁) t = bsol.psit t x :=
    (bsol.hasDerivWithinAt_psi x htmem).derivWithin (uniqueDiffOn_Icc ht t htmem)
  have hpde := bsol.psi_pde ⟨t, htmem⟩ x
  rw [hd] at hpde
  have hdiv : ∑ i : Fin d, partialDeriv i
      (fun w ↦ ∑ j : Fin d, mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j w *
        partialDeriv j (bsol.psi t) w) x =
      ∑ i : Fin d, ∑ j : Fin d, mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x *
          fderiv ℝ (fderiv ℝ (bsol.psi t)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) +
        ∑ j : Fin d, (∑ i : Fin d,
            fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
              (EuclideanSpace.single i 1)) *
          fderiv ℝ (bsol.psi t) x (EuclideanSpace.single j 1) := by
    have hpd_j : ∀ j, DifferentiableAt ℝ (partialDeriv j (bsol.psi t)) x := fun j ↦ by
      have hfn : partialDeriv j (bsol.psi t) =
          fun w ↦ fderiv ℝ (bsol.psi t) w (EuclideanSpace.single j 1) :=
        funext fun w ↦ partialDeriv_apply j (bsol.psi t) w
      rw [hfn]
      exact (((bsol.contDiff_psi t).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).differentiable one_ne_zero x
    have hrhs : ∀ i : Fin d,
        partialDeriv i (fun w ↦ ∑ j : Fin d,
          mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j w *
            partialDeriv j (bsol.psi t) w) x =
        ∑ j : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j x *
            fderiv ℝ (fderiv ℝ (bsol.psi t)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
          fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
              (EuclideanSpace.single i 1) *
            fderiv ℝ (bsol.psi t) x (EuclideanSpace.single j 1)) := fun i ↦ by
      have hprod : ∀ j : Fin d, DifferentiableAt ℝ
          (fun w ↦ mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j w *
            partialDeriv j (bsol.psi t) w) x :=
        fun j ↦
          ((hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hyt i j).differentiable
            (by simp) x).mul (hpd_j j)
      rw [partialDeriv_sum Finset.univ i fun j _ ↦ hprod j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [partialDeriv_mul i
        ((hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hyt i j).differentiable
          (by simp) x)
        (hpd_j j), partialDeriv_eq_fderiv_fderiv (bsol.contDiff_psi t) i j x]
      simp only [partialDeriv_apply]
    simp_rw [hrhs, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  linarith

/-- Uniform `O(⟨x⟩)` growth bound for `bsol.psi`, `bsol.psit`, and spatial derivatives up to order
2 on `[t₀, t₁]`. -/
theorem BracketBackwardSolution.exists_growth_bound {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) :
    ∃ C ≥ 0, ∀ t ∈ Icc t₀ t₁, ∀ x : EuclideanSpace ℝ (Fin d),
      |bsol.psi t x| ≤ C * japaneseBracket x ∧
      |bsol.psit t x| ≤ C * japaneseBracket x ∧
      (∀ i : Fin d, |partialDeriv i (bsol.psi t) x| ≤ C * japaneseBracket x) ∧
      (∀ i j : Fin d, |partialDeriv i (partialDeriv j (bsol.psi t)) x| ≤
        C * japaneseBracket x) := by
  set M := ‖bsol.v‖
  have hM : 0 ≤ M := norm_nonneg _
  have hv_val : ∀ p, |bsol.v p| ≤ M := fun p ↦
    ((valueL bsol.v).norm_coe_le_norm p).trans (norm_valueL_le bsol.v)
  have hv_t : ∀ p, |timeDerivL bsol.v p| ≤ M := fun p ↦
    (HolderSpace.norm_apply_le (timeDerivL bsol.v) p).trans (norm_timeDerivL_le bsol.v)
  have hv_dx : ∀ p (k : Fin d), |spatialFDerivL bsol.v p (EuclideanSpace.single k 1)| ≤ M :=
    fun p k ↦ by
      have h1 := (spatialFDerivL bsol.v p).le_opNorm (EuclideanSpace.single k 1)
      have h2 : ‖spatialFDerivL bsol.v p‖ ≤ M :=
        ((spatialFDerivL bsol.v).norm_coe_le_norm p).trans (norm_spatialFDerivL_le bsol.v)
      simpa [Real.norm_eq_abs] using h1.trans (by simpa using h2)
  have hv_dxx : ∀ p (i j : Fin d),
      |spatialSecondFDerivL bsol.v p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        M := fun p i j ↦ by
    have h1 := (spatialSecondFDerivL bsol.v p).le_opNorm₂
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have h2 : ‖spatialSecondFDerivL bsol.v p‖ ≤ M :=
      (HolderSpace.norm_apply_le (spatialSecondFDerivL bsol.v) p).trans
        (norm_spatialSecondFDerivL_le bsol.v)
    simpa [Real.norm_eq_abs] using h1.trans (by simpa using h2)
  refine ⟨6 * M, by positivity, fun t _ x ↦ ?_⟩
  set s : Icc t₀ t₁ := projIcc t₀ t₁ ht.le t
  set p := slabMk x s
  have hbr0 : 0 ≤ japaneseBracket x := japaneseBracket_nonneg x
  have hbr_eq : (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) =
      fun w ↦ japaneseBracket w ^ (1 : ℝ) := funext fun w ↦ (Real.rpow_one _).symm
  have hbr_pd : ∀ k w, partialDeriv k (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) w =
      dLogJapaneseBracket 1 k w * japaneseBracket w := fun k w ↦ by
    conv_lhs => rw [hbr_eq]
    rw [partialDeriv_japaneseBracket_rpow 1 k w, Real.rpow_one]
  have hd1_le : ∀ (k : Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |dLogJapaneseBracket 1 k w| ≤ 1 := fun k w ↦ by
    simpa using PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le 1 k w
  have hd2_le : ∀ (i j : Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |d2LogJapaneseBracket 1 i j w| ≤ 2 := fun i j w ↦ by
    simpa using PaperLib.Analysis.SpecialFunctions.abs_d2LogJapaneseBracket_le 1 i j w
  have h1 : |bsol.psi t x| ≤ 6 * M * japaneseBracket x := by
    rw [bsol.psi_apply, abs_mul, abs_of_nonneg hbr0]; nlinarith [hv_val p]
  have h2 : |bsol.psit t x| ≤ 6 * M * japaneseBracket x := by
    change |japaneseBracket x * timeDerivL bsol.v p| ≤ _
    rw [abs_mul, abs_of_nonneg hbr0]; nlinarith [hv_t p]
  have hd_eq : ∀ j w, partialDeriv j (bsol.psi t) w =
      (dLogJapaneseBracket 1 j w * bsol.v (slabMk w s) +
        spatialFDerivL bsol.v (slabMk w s) (EuclideanSpace.single j 1)) * japaneseBracket w :=
    fun j w ↦ by
      have hb : DifferentiableAt ℝ (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) w := by
        rw [hbr_eq]; exact ((contDiff_japaneseBracket_rpow 1).differentiable (by simp)) w
      have hv : DifferentiableAt ℝ (fun z ↦ bsol.v (slabMk z s)) w :=
        (bsol.v.hasSpatialFDerivAt s w).differentiableAt
      have hpsi_eq : bsol.psi t = fun z ↦ japaneseBracket z * bsol.v (slabMk z s) :=
        funext fun z ↦ bsol.psi_apply t z
      rw [hpsi_eq, partialDeriv_mul j hb hv, hbr_pd j w, partialDeriv_apply, bsol.v.fderiv_eq s w]
      ring
  have h3 : ∀ i, |partialDeriv i (bsol.psi t) x| ≤ 6 * M * japaneseBracket x := fun i ↦ by
    rw [hd_eq i x, abs_mul, abs_of_nonneg hbr0]
    refine mul_le_mul_of_nonneg_right ?_ hbr0
    have ha : |dLogJapaneseBracket 1 i x * bsol.v p| ≤ M := by
      rw [abs_mul]
      simpa using mul_le_mul (hd1_le i x) (hv_val p) (abs_nonneg _) zero_le_one
    calc _ ≤ |dLogJapaneseBracket 1 i x * bsol.v p| +
            |spatialFDerivL bsol.v p (EuclideanSpace.single i 1)| := abs_add_le _ _
      _ ≤ M + M := add_le_add ha (hv_dx p i)
      _ ≤ 6 * M := by linarith
  have h4 : ∀ i j, |partialDeriv i (partialDeriv j (bsol.psi t)) x| ≤
      6 * M * japaneseBracket x := fun i j ↦ by
    have hfun : partialDeriv j (bsol.psi t) = fun w ↦
        (dLogJapaneseBracket 1 j w * bsol.v (slabMk w s) +
          spatialFDerivL bsol.v (slabMk w s) (EuclideanSpace.single j 1)) * japaneseBracket w :=
      funext fun w ↦ hd_eq j w
    rw [hfun]
    have hd1 : DifferentiableAt ℝ (fun w ↦ dLogJapaneseBracket 1 j w) x :=
      differentiableAt_dLogJapaneseBracket 1 j x
    have hd1_pd : partialDeriv i (fun w ↦ dLogJapaneseBracket 1 j w) x =
        d2LogJapaneseBracket 1 i j x :=
      partialDeriv_dLogJapaneseBracket_eq 1 i j x
    have hv : DifferentiableAt ℝ (fun w ↦ bsol.v (slabMk w s)) x :=
      (bsol.v.hasSpatialFDerivAt s x).differentiableAt
    have hvx : HasFDerivAt (fun w ↦ spatialFDerivL bsol.v (slabMk w s)
        (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (spatialSecondFDerivL bsol.v p)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
          (bsol.v.hasSpatialSecondFDerivAt s x)
    have hb : DifferentiableAt ℝ (japaneseBracket (E := EuclideanSpace ℝ (Fin d))) x := by
      rw [hbr_eq]; exact ((contDiff_japaneseBracket_rpow 1).differentiable (by simp)) x
    have hd1v : DifferentiableAt ℝ (fun w ↦
        dLogJapaneseBracket 1 j w * bsol.v (slabMk w s)) x := hd1.mul hv
    have hsum_d : DifferentiableAt ℝ (fun w ↦
        dLogJapaneseBracket 1 j w * bsol.v (slabMk w s) +
          spatialFDerivL bsol.v (slabMk w s) (EuclideanSpace.single j 1)) x :=
      hd1v.add hvx.differentiableAt
    rw [partialDeriv_mul i hsum_d hb,
      partialDeriv_add i hd1v hvx.differentiableAt,
      partialDeriv_mul i hd1 hv, hd1_pd, hbr_pd i x,
      partialDeriv_apply, partialDeriv_apply, bsol.v.fderiv_eq s x,
      hvx.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hq_eq : (dLogJapaneseBracket 1 j x * bsol.v p +
          spatialFDerivL bsol.v p (EuclideanSpace.single j 1)) *
        (dLogJapaneseBracket 1 i x * japaneseBracket x) +
        (dLogJapaneseBracket 1 j x *
            spatialFDerivL bsol.v p (EuclideanSpace.single i 1) +
          d2LogJapaneseBracket 1 i j x * bsol.v p +
          spatialSecondFDerivL bsol.v p (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) * japaneseBracket x =
        ((dLogJapaneseBracket 1 j x * bsol.v p +
            spatialFDerivL bsol.v p (EuclideanSpace.single j 1)) *
          dLogJapaneseBracket 1 i x +
          (dLogJapaneseBracket 1 j x *
            spatialFDerivL bsol.v p (EuclideanSpace.single i 1) +
          d2LogJapaneseBracket 1 i j x * bsol.v p +
          spatialSecondFDerivL bsol.v p (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1))) * japaneseBracket x := by ring
    rw [hq_eq, abs_mul, abs_of_nonneg hbr0]
    refine mul_le_mul_of_nonneg_right ?_ hbr0
    have t1 : |(dLogJapaneseBracket 1 j x * bsol.v p +
        spatialFDerivL bsol.v p (EuclideanSpace.single j 1)) *
        dLogJapaneseBracket 1 i x| ≤ 2 * M := by
      rw [abs_mul]
      have ha : |dLogJapaneseBracket 1 j x * bsol.v p| ≤ M := by
        rw [abs_mul]; simpa using mul_le_mul (hd1_le j x) (hv_val p) (abs_nonneg _) zero_le_one
      have hs : |dLogJapaneseBracket 1 j x * bsol.v p +
          spatialFDerivL bsol.v p (EuclideanSpace.single j 1)| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hv_dx p j])
      simpa using mul_le_mul hs (hd1_le i x) (abs_nonneg _) (by positivity)
    have t2 : |dLogJapaneseBracket 1 j x *
        spatialFDerivL bsol.v p (EuclideanSpace.single i 1)| ≤ M := by
      rw [abs_mul]; simpa using mul_le_mul (hd1_le j x) (hv_dx p i) (abs_nonneg _) zero_le_one
    have t3 : |d2LogJapaneseBracket 1 i j x * bsol.v p| ≤ 2 * M := by
      rw [abs_mul]
      exact mul_le_mul (hd2_le i j x) (hv_val p) (abs_nonneg _) (by positivity)
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ 2 * M + (|dLogJapaneseBracket 1 j x *
            spatialFDerivL bsol.v p (EuclideanSpace.single i 1) +
          d2LogJapaneseBracket 1 i j x * bsol.v p| +
          |spatialSecondFDerivL bsol.v p (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)|) := add_le_add t1 (abs_add_le _ _)
      _ ≤ 2 * M + ((M + 2 * M) + M) := by
          linarith [abs_add_le
            (dLogJapaneseBracket 1 j x *
              spatialFDerivL bsol.v p (EuclideanSpace.single i 1))
            (d2LogJapaneseBracket 1 i j x * bsol.v p), hv_dxx p i j]
      _ = 6 * M := by ring
  exact ⟨h1, h2, h3, h4⟩

/-- Continuity in time of `bsol.psi` and `bsol.psit` at each spatial point `x`. -/
theorem BracketBackwardSolution.continuous_time_fields {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t ↦ bsol.psi t x) ∧
    Continuous (fun t ↦ bsol.psit t x) := by
  have hproj : Continuous (projIcc t₀ t₁ ht.le) := continuous_projIcc
  have hslab : Continuous (fun t : ℝ ↦ slabMk x (projIcc t₀ t₁ ht.le t)) :=
    continuous_slabMk.comp (continuous_const.prodMk hproj)
  have h1 : Continuous (fun t ↦ bsol.psi t x) := by
    have heq : (fun t ↦ bsol.psi t x) =
        fun t ↦ japaneseBracket x * bsol.v (slabMk x (projIcc t₀ t₁ ht.le t)) :=
      funext fun t ↦ bsol.psi_apply t x
    rw [heq]
    exact continuous_const.mul ((valueL bsol.v).continuous.comp hslab)
  exact ⟨h1, continuous_const.mul ((timeDerivL bsol.v).continuous.comp hslab)⟩

/-- Pointwise evaluation formula for `DecayingForwardSolution.ut`. -/
@[simp]
theorem DecayingForwardSolution.ut_apply {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sol.ut t x =
      japaneseBracket x ^ (-((d : ℝ) + 3)) *
        timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  simp [DecayingForwardSolution.ut]

/-- Pointwise evaluation formula for `BracketBackwardSolution.psit`. -/
@[simp]
theorem BracketBackwardSolution.psit_apply {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (bsol : BracketBackwardSolution A y hε ht F) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bsol.psit t x =
      japaneseBracket x * timeDerivL bsol.v (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  simp [BracketBackwardSolution.psit]

/-- Pointwise evaluation formula for `DecayingForwardSolution.dkt`. -/
@[simp]
theorem DecayingForwardSolution.dkt_apply {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (k : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sol.dkt k t x =
      dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
          japaneseBracket x ^ (-((d : ℝ) + 3)) *
          timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le t)) +
        japaneseBracket x ^ (-((d : ℝ) + 3)) *
          timeDerivL (sol.dv k) (slabMk x (projIcc t₀ t₁ ht.le t)) := by
  simp [DecayingForwardSolution.dkt]

end SolutionRegularityAndDecay

end PaperLib.Analysis.ParabolicCauchyRegularity
