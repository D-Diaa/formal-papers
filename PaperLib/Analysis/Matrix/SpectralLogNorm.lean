/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.Analysis.ODE.RiemannianContraction.Basic
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Probability.LogSobolev.HolleyStroock
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spectral Logarithmic Norms, Matrix Coppel Inequalities, and Symmetric Gershgorin Bounds

Bridges the Euclidean logarithmic norm `Matrix.lpLogNorm 2 A` with the spectral theory of the
symmetric part `Matrix.symmPart A = (1 / 2 : ℝ) • (A + Aᵀ)`, establishes operator-valued and
matrix-valued $L^1$-Carathéodory Coppel inequalities, proves the symmetric Gershgorin upper bound
on `λ_max` and `lpLogNorm 2 A`, and provides explicit `Fin 2` non-normal contraction and
symmetrization-sharpness witnesses.

## Main declarations

* `PaperLib.Matrix.inner_toEuclideanLin_eq_symmPart`,
  `PaperLib.Matrix.IsHermitian.eigenvalues₀_zero_eq_sSup_inner_sphere`,
  `PaperLib.Matrix.lpLogNorm_two_eq_eigenvalues₀_zero_symmPart`,
  `PaperLib.Matrix.inner_toEuclideanLin_le_lpLogNorm_two_mul_norm_sq`,
  `PaperLib.Matrix.eigenvalues₀_zero_symmPart_eq_sSup`.
* `PaperLib.ODE.norm_clm_le_mul_exp_integral_logNorm`,
  `PaperLib.ODE.norm_clm_le_mul_exp_integral_logNorm_of_continuousOn`,
  `PaperLib.Matrix.norm_toLpCLM_two_le_mul_exp_integral_lpLogNorm`,
  `PaperLib.Matrix.norm_toLpCLM_two_le_mul_exp_integral_lpLogNorm_of_continuousOn`,
  `PaperLib.Matrix.norm_toLpCLM_two_le_mul_exp_integral_eigenvalues₀_symmPart`.
* `PaperLib.Matrix.IsHermitian.eigenvalues₀_zero_le_rowSum`,
  `PaperLib.Matrix.lpLogNorm_two_le_symm_rowSum`.
-/

public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

/-! ### Symmetric part and Euclidean spectral logarithmic norm identity -/

namespace PaperLib.Matrix

open _root_.Matrix

section EuclideanSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toLpCLM_two_apply_eq_toEuclideanLin (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    toLpCLM 2 A x = A.toEuclideanLin x := by
  rw [toLpCLM_apply]; rfl

/-- The quadratic form of `A` on `EuclideanSpace ℝ ι` coincides with that of `Matrix.symmPart A`.
-/
theorem inner_toEuclideanLin_eq_symmPart (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = ⟪x, (symmPart A).toEuclideanLin x⟫_ℝ := by
  have hadj : ⟪x, Aᵀ.toEuclideanLin x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
    rw [← conjTranspose_eq_transpose_of_trivial A, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, real_inner_comm]
  have hlin : (symmPart A).toEuclideanLin x =
      (1 / 2 : ℝ) • (A.toEuclideanLin x + Aᵀ.toEuclideanLin x) := by
    rw [symmPart_def, map_smul, map_add]; rfl
  rw [hlin, real_inner_smul_right, inner_add_right, hadj]
  ring

/-- Pointwise Rayleigh-quotient upper bound for `Matrix.lpLogNorm 2 A`. -/
theorem inner_toEuclideanLin_le_lpLogNorm_two_mul_norm_sq (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ ≤ lpLogNorm 2 A * ‖x‖ ^ 2 := by
  rw [lpLogNorm_def, ← toLpCLM_two_apply_eq_toEuclideanLin]
  exact ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (toLpCLM 2 A) x

private lemma nontrivial_euclideanSpace_of_nonempty' {κ : Type*} [Nonempty κ] :
    Nontrivial (EuclideanSpace ℝ κ) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  exact ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : EuclideanSpace ℝ κ ↦ x.ofLp i₀) h)⟩

variable [Nonempty ι]

/-- For any real symmetric matrix `B` on a nonempty finite index type, its largest eigenvalue
equals the supremum of its Rayleigh quotient over the Euclidean unit sphere. -/
theorem IsHermitian.eigenvalues₀_zero_eq_sSup_inner_sphere {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      sSup ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set u : EuclideanSpace ℝ ι := b ⟨0, Fintype.card_pos⟩
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨0, Fintype.card_pos⟩
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by simpa using hu_norm
  have hu_eig : B.toEuclideanLin u = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  have hu_inner : ⟪u, B.toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hbdd : BddAbove
      ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1) :=
    ⟨hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩, by
      rintro _ ⟨x, hx, rfl⟩
      have hx1 : ‖x‖ = 1 := by simpa using hx
      simpa [hx1] using hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x⟩
  refine le_antisymm ?_ (csSup_le ⟨_, u, hu_mem, rfl⟩ ?_)
  · rw [← hu_inner]
    exact le_csSup hbdd ⟨u, hu_mem, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    simpa [hx1] using hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x

/-- **Symmetric-part spectral logarithmic norm identity**: on a nonempty finite index type,
`Matrix.lpLogNorm 2 A` equals the largest eigenvalue of `Matrix.symmPart A`. -/
theorem lpLogNorm_two_eq_eigenvalues₀_zero_symmPart (A : Matrix ι ι ℝ) :
    lpLogNorm 2 A = (isHermitian_symmPart A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace_of_nonempty'
  rw [lpLogNorm_def, ContinuousLinearMap.logNorm_eq_sSup_inner_sphere,
    IsHermitian.eigenvalues₀_zero_eq_sSup_inner_sphere (isHermitian_symmPart A), ← symmPart_def]
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, toLpCLM 2 A x⟫_ℝ) =
      fun x : EuclideanSpace ℝ ι ↦ ⟪x, (symmPart A).toEuclideanLin x⟫_ℝ :=
    funext fun x ↦ by
      rw [toLpCLM_two_apply_eq_toEuclideanLin, inner_toEuclideanLin_eq_symmPart]
  rw [hfun]

/-- **Rayleigh characterization of `λ_max (symmPart A)`**: the largest eigenvalue of
`Matrix.symmPart A` equals the supremum of `⟪x, A.toEuclideanLin x⟫_ℝ` over the unit sphere. -/
theorem eigenvalues₀_zero_symmPart_eq_sSup (A : Matrix ι ι ℝ) :
    (isHermitian_symmPart A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      sSup ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫_ℝ) '' Metric.sphere 0 1) := by
  rw [IsHermitian.eigenvalues₀_zero_eq_sSup_inner_sphere (isHermitian_symmPart A), ← symmPart_def]
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ ⟪x, (symmPart A).toEuclideanLin x⟫_ℝ) =
      fun x : EuclideanSpace ℝ ι ↦ ⟪x, A.toEuclideanLin x⟫_ℝ :=
    funext fun x ↦ (inner_toEuclideanLin_eq_symmPart A x).symm
  rw [hfun]

end EuclideanSpectral

end PaperLib.Matrix

/-! ### Operator-valued and matrix Coppel inequalities -/

namespace PaperLib.ODE

open _root_.ODE

/-- **Operator-valued $L^1$-Carathéodory Coppel inequality**: if `Λ : ℝ → E →L[ℝ] F` is
absolutely continuous on `[a, b]` and satisfies `HasDerivAt Λ (A t ∘L Λ t) t` almost everywhere
on `[a, b]` for `A ∈ L¹([a, b], F →L[ℝ] F)`, then
`‖Λ t‖ ≤ ‖Λ a‖ * Real.exp (∫ s in a..t, (A s).logNorm)` for every `t ∈ [a, b]`. -/
theorem norm_clm_le_mul_exp_integral_logNorm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} {Λ : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hΛ_ac : AbsolutelyContinuousOnInterval Λ a b)
    (hΛ_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Λ (A t ∘L Λ t) t) :
    ∀ t ∈ Icc a b, ‖Λ t‖ ≤ ‖Λ a‖ * Real.exp (∫ s in a..t, (A s).logNorm) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F x
  have hz_ac : AbsolutelyContinuousOnInterval (fun s ↦ Λ s x) a b :=
    ev.lipschitzWith.comp_absolutelyContinuousOnInterval hΛ_ac
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt (fun r ↦ Λ r x) (A s (Λ s x)) s :=
    hΛ_deriv.mono fun s hs ↦ ev.hasFDerivAt.comp_hasDerivAt s hs
  have hcop := norm_le_mul_exp_integral_logNorm hab hA hAnorm hz_ac hz_deriv t ht
  have hax : ‖Λ a x‖ ≤ ‖Λ a‖ * ‖x‖ := (Λ a).le_opNorm x
  calc ‖Λ t x‖
    _ ≤ ‖Λ a x‖ * Real.exp (∫ s in a..t, (A s).logNorm) := hcop
    _ ≤ (‖Λ a‖ * ‖x‖) * Real.exp (∫ s in a..t, (A s).logNorm) :=
        mul_le_mul_of_nonneg_right hax (Real.exp_nonneg _)
    _ = (‖Λ a‖ * Real.exp (∫ s in a..t, (A s).logNorm)) * ‖x‖ := by ring

/-- **Continuous-coefficient operator Coppel inequality**: convenience corollary of
`PaperLib.ODE.norm_clm_le_mul_exp_integral_logNorm` when `A` is `ContinuousOn (Icc a b)` and
`HasDerivAt Λ (A t ∘L Λ t) t` holds at every `t ∈ [a, b]`. -/
theorem norm_clm_le_mul_exp_integral_logNorm_of_continuousOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} {Λ : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hA : ContinuousOn A (Icc a b))
    (hΛ_deriv : ∀ t ∈ Icc a b, HasDerivAt Λ (A t ∘L Λ t) t) :
    ∀ t ∈ Icc a b, ‖Λ t‖ ≤ ‖Λ a‖ * Real.exp (∫ s in a..t, (A s).logNorm) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hΛ_cont : ContinuousOn Λ (Icc a b) := fun s hs ↦
    (hΛ_deriv s hs).continuousAt.continuousWithinAt
  have hcomp_cont : ContinuousOn (fun s ↦ A s ∘L Λ s) (Icc a b) :=
    hA.clm_comp hΛ_cont
  have hΛ_ac : AbsolutelyContinuousOnInterval Λ a b :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := (∅ : Set ℝ)) (uIcc_of_le hab ▸ hΛ_cont) countable_empty
      (fun s hs ↦ hΛ_deriv s (Ioo_subset_Icc_self
        (by simpa [min_eq_left hab, max_eq_right hab] using hs.1)))
      (hcomp_cont.intervalIntegrable_of_Icc hab)
  exact norm_clm_le_mul_exp_integral_logNorm
    (hA.aestronglyMeasurable measurableSet_Icc)
    hA.norm.integrableOn_Icc hΛ_ac
    (ae_restrict_of_forall_mem measurableSet_Icc hΛ_deriv) t ht

end PaperLib.ODE

namespace PaperLib.Matrix

open _root_.Matrix

section MatrixCoppel

open scoped Matrix.Norms.L2Operator

private noncomputable def toLpCLMTwoLME {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →L[ℝ] (WithLp 2 (ι → ℝ) →L[ℝ] WithLp 2 (ι → ℝ)) :=
  { toFun := toLpCLM 2
    map_add' := toLpCLM_add 2
    map_smul' := toLpCLM_smul 2
    cont := continuous_toLpCLM 2 }

/-- **Matrix-valued $L^1$-Carathéodory Coppel inequality**: if `Λ : ℝ → Matrix ι ι ℝ` is
absolutely continuous on `[a, b]` and solves `HasDerivAt Λ (A t * Λ t) t` almost everywhere on
`[a, b]`, then `‖toLpCLM 2 (Λ t)‖ ≤ ‖toLpCLM 2 (Λ a)‖ * Real.exp (∫ s in a..t, lpLogNorm 2 (A s))`
for all `t ∈ [a, b]`. -/
theorem norm_toLpCLM_two_le_mul_exp_integral_lpLogNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Λ : ℝ → Matrix ι ι ℝ} {a b : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hΛ_ac : AbsolutelyContinuousOnInterval Λ a b)
    (hΛ_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Λ (A t * Λ t) t) :
    ∀ t ∈ Icc a b,
      ‖toLpCLM 2 (Λ t)‖ ≤ ‖toLpCLM 2 (Λ a)‖ * Real.exp (∫ s in a..t, lpLogNorm 2 (A s)) := by
  let Φ := toLpCLMTwoLME (ι := ι)
  have hΦ_meas : AEStronglyMeasurable (fun t ↦ toLpCLM 2 (A t)) (volume.restrict (Icc a b)) :=
    Φ.continuous.comp_aestronglyMeasurable hA
  have hΦ_norm : IntegrableOn (fun t ↦ ‖toLpCLM 2 (A t)‖) (Icc a b) :=
    hAnorm.congr_fun (fun t _ ↦ (norm_toLpCLM_two (A t)).trans (l2_opNorm_toEuclideanCLM (A t))
      |>.symm) measurableSet_Icc
  have hΦΛ_ac : AbsolutelyContinuousOnInterval (fun t ↦ toLpCLM 2 (Λ t)) a b :=
    Φ.lipschitzWith.comp_absolutelyContinuousOnInterval hΛ_ac
  have hΦΛ_deriv : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (fun s ↦ toLpCLM 2 (Λ s)) (toLpCLM 2 (A t) ∘L toLpCLM 2 (Λ t)) t :=
    hΛ_deriv.mono fun t ht ↦ (Φ.hasFDerivAt.comp_hasDerivAt t ht).congr_deriv (toLpCLM_mul 2 _ _)
  intro t ht
  simpa only [lpLogNorm_def] using
    PaperLib.ODE.norm_clm_le_mul_exp_integral_logNorm hΦ_meas hΦ_norm hΦΛ_ac hΦΛ_deriv t ht

/-- **Continuous-coefficient matrix Coppel inequality**: if `A` is `ContinuousOn (Icc a b)` and
`HasDerivAt Λ (A t * Λ t) t` holds for every `t ∈ [a, b]`, then
`‖toLpCLM 2 (Λ t)‖ ≤ ‖toLpCLM 2 (Λ a)‖ * Real.exp (∫ s in a..t, lpLogNorm 2 (A s))`. -/
theorem norm_toLpCLM_two_le_mul_exp_integral_lpLogNorm_of_continuousOn
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Λ : ℝ → Matrix ι ι ℝ} {a b : ℝ}
    (hA : ContinuousOn A (Icc a b))
    (hΛ_deriv : ∀ t ∈ Icc a b, HasDerivAt Λ (A t * Λ t) t) :
    ∀ t ∈ Icc a b,
      ‖toLpCLM 2 (Λ t)‖ ≤ ‖toLpCLM 2 (Λ a)‖ * Real.exp (∫ s in a..t, lpLogNorm 2 (A s)) := by
  let Φ := toLpCLMTwoLME (ι := ι)
  have hΦ_cont : ContinuousOn (fun t ↦ toLpCLM 2 (A t)) (Icc a b) :=
    Φ.continuous.comp_continuousOn hA
  have hΦΛ_deriv : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ toLpCLM 2 (Λ s)) (toLpCLM 2 (A t) ∘L toLpCLM 2 (Λ t)) t :=
    fun t ht ↦ (Φ.hasFDerivAt.comp_hasDerivAt t (hΛ_deriv t ht)).congr_deriv (toLpCLM_mul 2 _ _)
  intro t ht
  simpa only [lpLogNorm_def] using
    PaperLib.ODE.norm_clm_le_mul_exp_integral_logNorm_of_continuousOn hΦ_cont hΦΛ_deriv t ht

/-- **Spectral matrix Coppel inequality**: rewriting `lpLogNorm 2 (A s)` as the largest
eigenvalue of `Matrix.symmPart (A s)` when `[Nonempty ι]`. -/
theorem norm_toLpCLM_two_le_mul_exp_integral_eigenvalues₀_symmPart
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A Λ : ℝ → Matrix ι ι ℝ} {a b : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    (hΛ_ac : AbsolutelyContinuousOnInterval Λ a b)
    (hΛ_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Λ (A t * Λ t) t) :
    ∀ t ∈ Icc a b,
      ‖toLpCLM 2 (Λ t)‖ ≤
        ‖toLpCLM 2 (Λ a)‖ *
          Real.exp (∫ s in a..t,
            (isHermitian_symmPart (A s)).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  intro t ht
  simpa only [lpLogNorm_two_eq_eigenvalues₀_zero_symmPart] using
    norm_toLpCLM_two_le_mul_exp_integral_lpLogNorm hA hAnorm hΛ_ac hΛ_deriv t ht

end MatrixCoppel

/-! ### Symmetric Gershgorin upper bounds -/

section SymmetricGershgorin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Symmetric Gershgorin upper bound on `λ_max`**: for a real symmetric (`IsHermitian`) matrix
`B`, its largest eigenvalue is bounded above by the maximum over `i` of
`B i i + ∑ j ∈ Finset.univ.erase i, |B i j|`. -/
theorem IsHermitian.eigenvalues₀_zero_le_rowSum {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ B i i + ∑ j ∈ Finset.univ.erase i, |B i j|) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ B i i + ∑ j ∈ Finset.univ.erase i, |B i j|)
  have hneg : (-B).IsHermitian := hB.neg
  have hrow : ∀ i, (-M) + ∑ j ∈ Finset.univ.erase i, |(-B) i j| ≤ (-B) i i := by
    intro i
    have hle : B i i + ∑ j ∈ Finset.univ.erase i, |B i j| ≤ M :=
      Finset.le_sup' (fun k ↦ B k k + ∑ j ∈ Finset.univ.erase k, |B k j|) (Finset.mem_univ i)
    simp only [Matrix.neg_apply, abs_neg]
    linarith
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set u : EuclideanSpace ℝ ι := b ⟨0, Fintype.card_pos⟩
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 ⟨0, Fintype.card_pos⟩
  have hu_eig : B.toEuclideanLin u = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace ⟨0, Fintype.card_pos⟩
  have hu_inner : ⟪u, B.toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hquad := hneg.le_dotProduct_mulVec_of_rowSum_le hrow u.ofLp
  have hdot_u : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hsq : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hsq, hu_norm, one_pow]
  have hdot_Bu : u.ofLp ⬝ᵥ (-B) *ᵥ u.ofLp = -⟪u, B.toEuclideanLin u⟫_ℝ := by
    rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.inner_toEuclideanCLM]
    rfl
  rw [hdot_u, mul_one, hdot_Bu, hu_inner] at hquad
  linarith

/-- **Symmetric Gershgorin bound on `Matrix.lpLogNorm 2 A`**:
`lpLogNorm 2 A ≤ max_i (A i i + (1 / 2) * ∑ j ≠ i, |A i j + A j i|)`. -/
theorem lpLogNorm_two_le_symm_rowSum (A : Matrix ι ι ℝ) :
    lpLogNorm 2 A ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ A i i + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i|) := by
  rw [lpLogNorm_two_eq_eigenvalues₀_zero_symmPart]
  refine (IsHermitian.eigenvalues₀_zero_le_rowSum (isHermitian_symmPart A)).trans_eq ?_
  congr 1
  ext i
  rw [← symmPart_def]
  have hdiag : symmPart A i i = A i i := by simp [symmPart_apply]; ring
  have hoff : ∑ j ∈ Finset.univ.erase i, |symmPart A i j| =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [symmPart_apply, abs_mul, abs_of_nonneg (by positivity)]
  rw [hdiag, hoff]

end SymmetricGershgorin

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- **Damped non-normal contraction witness on `Fin 2`**: for the upper-triangular non-normal
matrix `A = [[-2, 2], [0, -2]]`, `A * Aᵀ ≠ Aᵀ * A`, the symmetric Gershgorin bound evaluates to
`-1`, `lpLogNorm 2 A = -1 < 0 < 2 ≤ ‖toLpCLM 2 A‖`, and Coppel's inequality gives
`‖toLpCLM 2 (NormedSpace.exp (t • A))‖ ≤ Real.exp (-t)` for all `t ≥ 0`. -/
private theorem spectralLogNorm_dampedShear_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -2 else if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 1 then -2 else 0
    A * Aᵀ ≠ Aᵀ * A ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ A i i + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i|) = -1 ∧
      lpLogNorm 2 A = -1 ∧
      lpLogNorm 2 A < 0 ∧
      (2 : ℝ) ≤ ‖toLpCLM 2 A‖ ∧
      0 < ‖toLpCLM 2 A‖ ∧
      ∀ t : ℝ, 0 ≤ t → ‖toLpCLM 2 (NormedSpace.exp (t • A))‖ ≤ Real.exp (-t) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -2 else if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 1 then -2 else 0
  have hnonnorm : A * Aᵀ ≠ Aᵀ * A := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hgersh : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ A i i + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i|) = -1 := by
    have h0 : A 0 0 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 0, |A 0 j + A j 0| = -1 := by
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton]
      simp [A]; norm_num
    have h1 : A 1 1 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 1, |A 1 j + A j 1| = -1 := by
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [herase, Finset.sum_singleton]
      simp [A]; norm_num
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact h0.le
      · exact h1.le
    · calc (-1 : ℝ)
        _ = A 0 0 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 0, |A 0 j + A j 0| := h0.symm
        _ ≤ _ := Finset.le_sup'
          (fun i ↦ A i i + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i|)
          (Finset.mem_univ (0 : Fin 2))
  have hlog_le : lpLogNorm 2 A ≤ -1 := (lpLogNorm_two_le_symm_rowSum A).trans_eq hgersh
  have hlog_ge : -1 ≤ lpLogNorm 2 A := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hnorm : ‖v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v]; norm_num
    have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = -2 := by
      rw [← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simp [v, A, dotProduct, mulVec, Fin.sum_univ_two]
    have hle := inner_toEuclideanLin_le_lpLogNorm_two_mul_norm_sq A v
    rw [hinner, hnorm] at hle
    linarith
  have hlog : lpLogNorm 2 A = -1 := le_antisymm hlog_le hlog_ge
  have hnorm_ge : (2 : ℝ) ≤ ‖toLpCLM 2 A‖ := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hAe₀ : ‖toLpCLM 2 A e₀‖ = 2 := by
      have hc0 : (toLpCLM 2 A e₀).ofLp 0 = -2 := by
        simp [toLpCLM_apply, e₀, A]
      have hc1 : (toLpCLM 2 A e₀).ofLp 1 = 0 := by
        simp [toLpCLM_apply, e₀, A, Function.swap]
      have hsq : ‖toLpCLM 2 A e₀‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hc0, hc1]
        norm_num
      nlinarith [norm_nonneg (toLpCLM 2 A e₀)]
    have hle := (toLpCLM 2 A).le_opNorm e₀
    rwa [hAe₀, he₀, mul_one] at hle
  have hexp : ∀ t : ℝ, 0 ≤ t → ‖toLpCLM 2 (NormedSpace.exp (t • A))‖ ≤ Real.exp (-t) := by
    intro t ht
    open scoped Matrix.Norms.L2Operator in
    have hcont : ContinuousOn (fun _ : ℝ ↦ A) (Icc 0 t) := continuousOn_const
    open scoped Matrix.Norms.L2Operator in
    have hderiv : ∀ s ∈ Icc 0 t,
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
          (A * NormedSpace.exp (s • A)) s := fun s _ ↦ by
      let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' A s
    open scoped Matrix.Norms.L2Operator in
    have hcop := norm_toLpCLM_two_le_mul_exp_integral_lpLogNorm_of_continuousOn
      hcont hderiv t (right_mem_Icc.mpr ht)
    have h0 : ‖toLpCLM 2 (NormedSpace.exp ((0 : ℝ) • A))‖ = 1 := by
      rw [zero_smul, NormedSpace.exp_zero, toLpCLM_one]
      exact ContinuousLinearMap.norm_id
    have hint : ∫ _s in (0 : ℝ)..t, lpLogNorm 2 A = -t := by
      rw [hlog, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rwa [h0, one_mul, hint] at hcop
  exact ⟨hnonnorm, hgersh, hlog, by linarith, hnorm_ge, by linarith, hexp⟩

/-- **Symmetrization-necessity sharpness counterexample on `Fin 2`**: for
`A = [[-1, 0], [12, -17]]`, `A` is not symmetric (`¬ A.IsHermitian`), both eigenvalues (diagonal
entries) and both unsymmetrized Gershgorin row sums are `≤ -1 < 0`, yet `lpLogNorm 2 A = 1 > 0`
(attained on `(3, 1)`), while the symmetrized Gershgorin bound is `5 ≥ 1`. This proves that
symmetrization `Matrix.symmPart A` cannot be omitted from either the spectral identity or the
Gershgorin upper bound. -/
private theorem spectralLogNorm_symmPart_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 0 then 12 else if i = 1 ∧ j = 1 then -17 else 0
    ¬ A.IsHermitian ∧
      (∀ i : Fin 2, A i i < 0) ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) = -1 ∧
      lpLogNorm 2 A = 1 ∧
      (isHermitian_symmPart A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ A i i + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i|) = 5 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) < lpLogNorm 2 A := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 0 then 12 else if i = 1 ∧ j = 1 then -17 else 0
  have hnot_herm : ¬ A.IsHermitian := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h.eq
    simp [A, conjTranspose_apply] at h01
  have hdiag : ∀ i : Fin 2, A i i < 0 := fun i ↦ by
    fin_cases i <;> simp [A]
  have hunsymm : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|) = -1 := by
    have h0 : A 0 0 + ∑ j ∈ Finset.univ.erase 0, |A 0 j| = -1 := by
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton]; simp [A]
    have h1 : A 1 1 + ∑ j ∈ Finset.univ.erase 1, |A 1 j| = -5 := by
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [herase, Finset.sum_singleton]; simp [A]; norm_num
    have h1' : A 1 1 + ∑ j ∈ Finset.univ.erase 1, |A 1 j| ≤ -1 := by linarith
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact h0.le
      · simpa using h1'
    · calc (-1 : ℝ)
        _ = A 0 0 + ∑ j ∈ Finset.univ.erase 0, |A 0 j| := h0.symm
        _ ≤ _ := Finset.le_sup' (fun i ↦ A i i + ∑ j ∈ Finset.univ.erase i, |A i j|)
          (Finset.mem_univ (0 : Fin 2))
  have hlog_le : lpLogNorm 2 A ≤ 1 := by
    rw [lpLogNorm_two_eq_eigenvalues₀_zero_symmPart, eigenvalues₀_zero_symmPart_eq_sSup]
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    have hv₀_mem : ‖v₀‖⁻¹ • v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    refine csSup_le ⟨_, ‖v₀‖⁻¹ • v₀, hv₀_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hsq : ‖x‖ ^ 2 - ⟪x, A.toEuclideanLin x⟫_ℝ = 2 * (x.ofLp 0 - 3 * x.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
        Fin.sum_univ_two]
      simp [A, dotProduct, mulVec, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
    have hnonneg : 0 ≤ 2 * (x.ofLp 0 - 3 * x.ofLp 1) ^ 2 := by positivity
    rw [← hsq, hx1, one_pow] at hnonneg
    linarith
  have hlog_ge : 1 ≤ lpLogNorm 2 A := by
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
    have hnorm : ‖v‖ ^ 2 = 10 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v]; norm_num
    have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = 10 := by
      rw [← toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simp [v, A, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    have hle := inner_toEuclideanLin_le_lpLogNorm_two_mul_norm_sq A v
    rw [hinner, hnorm] at hle
    linarith
  have hlog : lpLogNorm 2 A = 1 := le_antisymm hlog_le hlog_ge
  have heig : (isHermitian_symmPart A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
    rw [← lpLogNorm_two_eq_eigenvalues₀_zero_symmPart, hlog]
  have hgersh : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ A i i + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i|) = 5 := by
    have h0 : A 0 0 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 0, |A 0 j + A j 0| = 5 := by
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton]; simp [A]; norm_num
    have h1 : A 1 1 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 1, |A 1 j + A j 1| = -11 := by
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [herase, Finset.sum_singleton]; simp [A]; norm_num
    have h1' : A 1 1 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 1, |A 1 j + A j 1| ≤ 5 := by
      linarith
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact h0.le
      · simpa using h1'
    · calc (5 : ℝ)
        _ = A 0 0 + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase 0, |A 0 j + A j 0| := h0.symm
        _ ≤ _ := Finset.le_sup'
          (fun i ↦ A i i + (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, |A i j + A j i|)
          (Finset.mem_univ (0 : Fin 2))
  exact ⟨hnot_herm, hdiag, hunsymm, hlog, heig, hgersh, by rw [hunsymm, hlog]; norm_num⟩

end Witnesses

end PaperLib.Matrix
