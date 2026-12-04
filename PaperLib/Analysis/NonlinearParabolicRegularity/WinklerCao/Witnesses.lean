/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.WinklerCao.Defs

import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple

/-!
# Base-Case Witnesses and Sharpness Counterexamples for Winkler–Cao Estimates

This module establishes base cases under standard Lean axioms and hypothesis-sharpness
counterexamples for homogeneous Neumann heat solutions
(`PaperLib.Analysis.NonlinearParabolicRegularity.IsClassicalNeumannHeatSolution`) and the
Winkler–Cao dispersive family predicate
(`PaperLib.Analysis.NonlinearParabolicRegularity.IsNeumannDispersiveFamily`):

1. Constant functions `(x, t) ↦ c` solve the homogeneous Neumann heat IBVP on any set `Ω ⊆ ℝⁿ`.
2. On the open coordinate cube `(0, π)ⁿ` (`n ≥ 2`), the explicit Fourier–Neumann cosine mode
   `u(x, t) = c₀ + c₁ * exp (-t) * cos (x 0)` is a classical solution with globally continuous
   gradient and zero spatial mean on the decaying mode.
3. On the open unit disk `B(0, 1) ⊂ ℝ²`, the harmonic coordinate `u(x, t) = x 0` violates the
   homogeneous Neumann boundary condition.
4. On the disconnected union of two disjoint open unit disks `B(0, 1) ∪ B(4 e₀, 1) ⊂ ℝ²`, no
   operator family satisfies `IsNeumannDispersiveFamily`, showing that connectedness is essential
   for a positive spectral gap `λ₁ > 0`.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.isClassicalNeumannHeatSolution_const`:
  constant classical solution witness.
* `PaperLib.Analysis.NonlinearParabolicRegularity.isClassicalNeumannHeatSolution_cube_cosineMode`:
  two-mode Fourier–Neumann cosine solution on `(0, π)ⁿ`.
* `PaperLib.Analysis.NonlinearParabolicRegularity`
  `.not_isClassicalNeumannHeatSolution_coord_unitBall_fin2`: boundary-condition sharpness
  counterexample on `B(0, 1) ⊂ ℝ²`.
* `PaperLib.Analysis.NonlinearParabolicRegularity`
  `.not_isNeumannDispersiveFamily_twoDisjointBalls_fin2`: connectedness sharpness counterexample
  on `B(0, 1) ∪ B(4 e₀, 1) ⊂ ℝ²`.

## References

* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press (1989),
  DOI:10.1017/CBO9780511566158.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, American Mathematical Society (1968), DOI:10.1090/mmono/023.
* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller-Segel
  model*, J. Differential Equations 248 (2010), 2889–2905, DOI:10.1016/j.jde.2010.02.008.
* X. Cao, *Global bounded solutions of the higher-dimensional Keller-Segel system under smallness
  conditions in optimal spaces*, Discrete Contin. Dyn. Syst. 35 (2015), 1891–1904,
  DOI:10.3934/dcds.2015.35.1891.
-/

public section

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Filter MeasureTheory Set Topology
open TauCeti.PDE (HasInwardUnitNormalAt hasInwardUnitNormalAt_iff
  hasInwardUnitNormalAt_unitBall_basis hessianMatrix hessianMatrix_apply hessianMatrix_neg
  sum_diag_hessianMatrix_eq_laplacian)
open scoped ContDiff ENNReal InnerProductSpace

/-! ### Base-Case (under standard Lean axioms) Witnesses & Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- Base case 1: every spatially and temporally constant function `(x, t) ↦ c` is a classical
homogeneous Neumann heat solution on any set `Ω ⊆ ℝⁿ`. -/
theorem isClassicalNeumannHeatSolution_const {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ) :
    IsClassicalNeumannHeatSolution Ω (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine isClassicalNeumannHeatSolution_iff.mpr
    ⟨continuousOn_const, fun _ _ ↦ contDiffWithinAt_const, fun x _ t _ ↦ ?_,
      fun x _ t _ ν _ ↦ hasDerivWithinAt_const _ _ _, fun _ _ ↦ rfl⟩
  rw [deriv_const, ← sum_diag_hessianMatrix_eq_laplacian]; simp

private lemma isOpen_openPiCube (n : ℕ) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y i ∧ y i < Real.pi} := by
  rw [show {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y i ∧ y i < Real.pi} =
      ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | 0 < y i ∧ y i < Real.pi} by ext; simp]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)

private lemma normal_zero_mul_sin_eq_zero_cube {n : ℕ} (hn : 0 < n)
    {x ν : EuclideanSpace ℝ (Fin n)}
    (hν : HasInwardUnitNormalAt
      {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y i ∧ y i < Real.pi} ν x) :
    ν ⟨0, hn⟩ * Real.sin (x ⟨0, hn⟩) = 0 := by
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ i, 0 < y i ∧ y i < Real.pi}
  let i0 : Fin n := ⟨0, hn⟩
  have hQcl : IsClosed {z : EuclideanSpace ℝ (Fin n) | ∀ j, z j ∈ Icc 0 Real.pi} := by
    rw [show {z : EuclideanSpace ℝ (Fin n) | ∀ j, z j ∈ Icc 0 Real.pi} =
        ⋂ j : Fin n, {z : EuclideanSpace ℝ (Fin n) | 0 ≤ z j ∧ z j ≤ Real.pi} by
      ext; simp [Icc]]
    exact isClosed_iInter fun j ↦
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const)
  have hcl : closure Q ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ j, z j ∈ Icc 0 Real.pi} :=
    closure_minimal (fun z hz j ↦ ⟨(hz j).1.le, (hz j).2.le⟩) hQcl
  have hx : x ∈ frontier Q := (hasInwardUnitNormalAt_iff.mp hν).1
  by_cases h0 : x i0 = 0
  · change x ⟨0, hn⟩ = 0 at h0; rw [h0, Real.sin_zero, mul_zero]
  · by_cases hpi : x i0 = Real.pi
    · change x ⟨0, hn⟩ = Real.pi at hpi; rw [hpi, Real.sin_pi, mul_zero]
    · have hnot : ¬ ∀ j, 0 < x j ∧ x j < Real.pi := by
        have hx2 := hx.2; rw [(isOpen_openPiCube n).interior_eq] at hx2; exact hx2
      push Not at hnot; obtain ⟨j, hj_not⟩ := hnot
      have hxj : x j ∈ Icc 0 Real.pi := hcl hx.1 j
      have hj_end : x j = 0 ∨ x j = Real.pi := by
        by_contra hne; push Not at hne
        exact absurd (lt_of_le_of_ne hxj.2 hne.2)
          (not_lt.mpr (hj_not (lt_of_le_of_ne hxj.1 (Ne.symm hne.1))))
      have hj_ne_i0 : j ≠ i0 := by rintro rfl; rcases hj_end with h | h <;> contradiction
      let τ : EuclideanSpace ℝ (Fin n) :=
        ν j • EuclideanSpace.single i0 1 - ν i0 • EuclideanSpace.single j 1
      obtain ⟨γ, hγ0, hγ_d, hγ_fr⟩ := (hasInwardUnitNormalAt_iff.mp hν).2.2.2 τ (by
        simp [τ, inner_sub_left, inner_smul_left, PiLp.inner_apply]; ring)
      let L_j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
      have hγ_j_d := L_j.hasFDerivAt.comp_hasDerivAt 0 hγ_d
      rw [show L_j τ = -ν i0 by simp [L_j, τ, hj_ne_i0]] at hγ_j_d
      have hν_i0 : -ν i0 = 0 := by
        rcases hj_end with hj0 | hjpi
        · exact (show IsLocalMin (L_j ∘ γ) 0 by
            filter_upwards [hγ_fr] with s hs
            simp only [Function.comp_apply, L_j, EuclideanSpace.proj, PiLp.proj_apply, hγ0, hj0]
            exact (hcl hs.1 j).1).hasDerivAt_eq_zero hγ_j_d
        · exact (show IsLocalMax (L_j ∘ γ) 0 by
            filter_upwards [hγ_fr] with s hs
            simp only [Function.comp_apply, L_j, EuclideanSpace.proj, PiLp.proj_apply, hγ0, hjpi]
            exact (hcl hs.1 j).2).hasDerivAt_eq_zero hγ_j_d
      rw [show ν ⟨0, hn⟩ = 0 from neg_eq_zero.mp hν_i0, zero_mul]

private lemma hasFDerivAt_add_mul_cos_coord {n : ℕ} (i0 : Fin n) (c₀ a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ c₀ + a * Real.cos (y i0))
      ((-a * Real.sin (x i0)) • EuclideanSpace.proj (𝕜 := ℝ) i0) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i0
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.cos (y i0))
      ((-Real.sin (x i0)) • L) x :=
    (Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt
  simpa [smul_smul, neg_mul] using (hcos.const_mul a).const_add c₀

private lemma gradient_add_mul_cos_coord {n : ℕ} (i0 : Fin n) (c₀ a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ c₀ + a * Real.cos (y i0)) x =
      (-a * Real.sin (x i0)) • EuclideanSpace.single i0 1 := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply,
    (hasFDerivAt_add_mul_cos_coord i0 c₀ a x).fderiv, smul_apply, inner_smul_left]
  simp [EuclideanSpace.proj, EuclideanSpace.inner_single_left]

/-- Base case 2: on the open coordinate cube `Q_π^n = (0, π)^n` (`n ≥ 2`), the two-mode
Fourier–Neumann solution `u(x, t) = c₀ + c₁ * exp (-t) * cos (x 0)` solves the classical
homogeneous Neumann heat IBVP, with globally continuous gradient and zero spatial mean on the
decaying cosine mode (`c₀ = 0`, spectral gap `λ₁ = 1`). -/
theorem isClassicalNeumannHeatSolution_cube_cosineMode {n : ℕ} (hn : 2 ≤ n) (c₀ c₁ : ℝ) :
    IsClassicalNeumannHeatSolution
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i ∧ x i < Real.pi}
        (fun x ↦ c₀ + c₁ * Real.cos (x ⟨0, by omega⟩))
        (fun x t ↦ c₀ + c₁ * Real.exp (-t) * Real.cos (x ⟨0, by omega⟩)) ∧
      ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gradient (fun y ↦ c₀ + c₁ * Real.exp (-z.2) * Real.cos (y ⟨0, by omega⟩)) z.1)
        (closure {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i ∧ x i < Real.pi} ×ˢ
          Ici (0 : ℝ)) ∧
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i ∧ x i < Real.pi},
        c₁ * Real.cos (x ⟨0, by omega⟩) = 0 := by
  have hn0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn0⟩
  let Q : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 < x i ∧ x i < Real.pi}
  let u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ c₀ + c₁ * Real.exp (-t) * Real.cos (x i0)
  let L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i0
  have hU_smooth : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_const.add ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg)).mul
      (Real.contDiff_cos.comp (L₀.contDiff.comp contDiff_fst)))
  have hgrad_formula : ∀ x t,
      gradient (fun y ↦ u y t) x =
        (-(c₁ * Real.exp (-t)) * Real.sin (x i0)) • EuclideanSpace.single i0 1 :=
    fun x t ↦ gradient_add_mul_cos_coord i0 c₀ (c₁ * Real.exp (-t)) x
  refine ⟨isClassicalNeumannHeatSolution_iff.mpr
    ⟨hU_smooth.continuous.continuousOn, fun _ _ ↦ hU_smooth.contDiffAt.contDiffWithinAt,
      fun x _ t _ ↦ ?_, fun x _ t _ ν hν ↦ ?_, fun x _ ↦ by simp⟩, ?_, ?_⟩
  · have hdt : HasDerivAt (u x) (-(c₁ * Real.exp (-t) * Real.cos (x i0))) t := by
      simpa [u, zero_add, neg_mul, mul_assoc] using
        ((((show HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t by
          simpa using (hasDerivAt_id t).neg.exp).const_mul c₁).mul_const
            (Real.cos (x i0))).const_add c₀)
    rw [hdt.deriv, ← sum_diag_hessianMatrix_eq_laplacian]
    have hfderiv_eq : fderiv ℝ (fun y ↦ u y t) =
        fun y ↦ (-(c₁ * Real.exp (-t)) * Real.sin (y i0)) • L₀ := funext fun y ↦
      (hasFDerivAt_add_mul_cos_coord i0 c₀ (c₁ * Real.exp (-t)) y).fderiv
    have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sin (y i0))
        ((Real.cos (x i0)) • L₀) x :=
      (Real.hasDerivAt_sin (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt
    have h2 : HasFDerivAt (fderiv ℝ (fun y ↦ u y t))
        (((-(c₁ * Real.exp (-t)) * Real.cos (x i0)) • L₀).smulRight L₀) x := by
      rw [hfderiv_eq]
      exact (by simpa only [smul_smul] using hsin.const_mul (-(c₁ * Real.exp (-t))) :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -(c₁ * Real.exp (-t)) * Real.sin (y i0))
          ((-(c₁ * Real.exp (-t)) * Real.cos (x i0)) • L₀) x).smul_const L₀
    have hdiag : ∀ i : Fin n, hessianMatrix (fun y ↦ u y t) x i i =
        if i = i0 then -(c₁ * Real.exp (-t) * Real.cos (x i0)) else 0 := fun i ↦ by
      rw [hessianMatrix_apply, h2.fderiv]
      by_cases hi : i = i0
      · subst hi
        simp only [↓reduceIte, ContinuousLinearMap.smulRight_apply, smul_apply,
          L₀, EuclideanSpace.proj, PiLp.proj_apply, PiLp.ofLp_single, Pi.single_eq_same,
          smul_eq_mul, mul_one]; ring
      · simp [hi, L₀, EuclideanSpace.proj, Ne.symm hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hdiag i]; simp [i0]
  · have hray : HasDerivAt (fun r : ℝ ↦ x + r • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add x
    have hfd_at : HasFDerivAt (fun y ↦ u y t)
        ((-(c₁ * Real.exp (-t)) * Real.sin (x i0)) • L₀) (x + (0 : ℝ) • ν) := by
      rw [zero_smul, add_zero]
      exact hasFDerivAt_add_mul_cos_coord i0 c₀ (c₁ * Real.exp (-t)) x
    have hfd := hfd_at.comp_hasDerivAt 0 hray
    have hderiv0 : ((-(c₁ * Real.exp (-t)) * Real.sin (x i0)) • L₀) ν = 0 := by
      rw [smul_apply, smul_eq_mul,
        show L₀ ν = ν i0 from rfl,
        show -(c₁ * Real.exp (-t)) * Real.sin (x i0) * ν i0 =
          -(c₁ * Real.exp (-t)) * (ν i0 * Real.sin (x i0)) by ring,
        normal_zero_mul_sin_eq_zero_cube hn0 hν, mul_zero]
    exact (hfd.congr_deriv hderiv0).hasDerivWithinAt
  · rw [show (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u y z.2) z.1) =
        fun z ↦ (-(c₁ * Real.exp (-z.2)) * Real.sin (z.1 i0)) • EuclideanSpace.single i0 1 from
      funext fun z ↦ hgrad_formula z.1 z.2]
    exact (((continuous_const.mul (Real.continuous_exp.comp continuous_snd.neg)).neg.mul
      (Real.continuous_sin.comp (L₀.continuous.comp continuous_fst))).smul
      continuous_const).continuousOn
  · let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ Real.pi)
    have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ p - x) ⁻¹' Q = Q := by
      ext x; simp only [mem_preimage, Q, Set.mem_ofPred_eq, PiLp.sub_apply, p]
      constructor <;> intro hx i <;> constructor <;> linarith [(hx i).1, (hx i).2]
    have hch := (volume.measurePreserving_sub_left p).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft p).measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin n) ↦ c₁ * Real.cos (x i0)) Q
    rw [hpre] at hch
    have hneg : ∫ x in Q, c₁ * Real.cos ((p - x) i0) = -∫ x in Q, c₁ * Real.cos (x i0) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun (isOpen_openPiCube n).measurableSet fun x _ ↦ ?_
      change c₁ * Real.cos (Real.pi - x i0) = -(c₁ * Real.cos (x i0))
      rw [Real.cos_pi_sub, mul_neg]
    linarith

/-- Sharpness counterexample 1: on the open unit disk `B(0, 1) ⊂ ℝ²`, the stationary harmonic
coordinate function `u(x, t) = x 0` violates the homogeneous Neumann boundary condition at
`e₀ ∈ frontier B(0, 1)`. -/
theorem not_isClassicalNeumannHeatSolution_coord_unitBall_fin2 :
    ¬ IsClassicalNeumannHeatSolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun x ↦ x 0) (fun x _ ↦ x 0) := by
  intro hsol
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hν := hasInwardUnitNormalAt_unitBall_basis (n := 2) (by decide)
  have heval := (isClassicalNeumannHeatSolution_iff.mp hsol).2.2.2.1
    e₀ (hasInwardUnitNormalAt_iff.mp hν).1 1 zero_lt_one (-e₀) hν
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hray : HasDerivAt (fun r : ℝ ↦ e₀ + r • (-e₀)) (-e₀) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-e₀)).const_add e₀
  have hderiv : HasDerivWithinAt (fun r : ℝ ↦ (e₀ + r • (-e₀)) 0) (-1) (Ici (0 : ℝ)) 0 := by
    refine ((L.hasFDerivAt.comp_hasDerivAt 0 hray).congr_deriv ?_).hasDerivWithinAt
    simp [L, e₀, EuclideanSpace.proj]
  have h0 : (-1 : ℝ) = 0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hderiv heval
  norm_num at h0

private lemma hasInwardUnitNormalAt_twoDisjointBalls_sphere {c c' x : EuclideanSpace ℝ (Fin 2)}
    (hdist : 4 ≤ dist c c') (hx : ‖x - c‖ = 1) :
    HasInwardUnitNormalAt (Metric.ball c 1 ∪ Metric.ball c' 1) (-(x - c)) x := by
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c 1 ∪ Metric.ball c' 1
  have hfront : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y - c‖ = 1 → y ∈ frontier Ω₂ := fun y hy ↦ by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
    · let t : ℝ := max 0 (1 - ε / 2)
      refine ⟨c + t • (y - c), Or.inl ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (le_max_left _ _), hy, mul_one]
        exact max_lt zero_lt_one (by linarith)
      · rw [dist_eq_norm, show y - (c + t • (y - c)) = (1 - t) • (y - c) by
            rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs, hy, mul_one,
          abs_of_nonneg (sub_nonneg.mpr (max_le zero_le_one (by linarith)))]
        linarith [le_max_right (0 : ℝ) (1 - ε / 2)]
    · rw [(Metric.isOpen_ball.union Metric.isOpen_ball).interior_eq]
      rintro (hy1 | hy2)
      · rw [Metric.mem_ball, dist_eq_norm, hy] at hy1; exact lt_irrefl 1 hy1
      · have h1 : dist y c = 1 := by rw [dist_eq_norm, hy]
        have htri := dist_triangle c y c'; rw [dist_comm c y] at htri
        linarith [Metric.mem_ball.mp hy2]
  refine hasInwardUnitNormalAt_iff.mpr ⟨hfront x hx, by rw [norm_neg, hx], ?_, ?_⟩
  · refine ⟨1, zero_lt_one, fun r hr ↦ Or.inl ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, show x + r • (-(x - c)) - c = (1 - r) • (x - c) by
        rw [smul_neg, sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr.2), hx, mul_one]; linarith [hr.1]
  · intro τ hτ
    have horth : inner ℝ τ (x - c) = 0 := by rw [inner_neg_right] at hτ; linarith
    let s : ℝ → ℝ := fun r ↦ (Real.sqrt (1 + (r * ‖τ‖) ^ 2))⁻¹
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ c + s r • ((x - c) + r • τ)
    have hsderiv : HasDerivAt s 0 0 := by
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + (r * ‖τ‖) ^ 2)) 0 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const ‖τ‖).pow 2).const_add 1).sqrt
          (by norm_num)
      exact ((hasDerivAt_inv (by norm_num : Real.sqrt (1 + ((0 : ℝ) * ‖τ‖) ^ 2) ≠ 0)).comp 0
        h2).congr_deriv (by norm_num)
    have hvec : HasDerivAt (fun r : ℝ ↦ (x - c) + r • τ) τ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const τ).const_add (x - c)
    refine ⟨γ, by simp [γ, s], ((hsderiv.smul hvec).const_add c).congr_deriv (by simp [s]),
      Eventually.of_forall fun r ↦ hfront (γ r) ?_⟩
    have hsq : ‖(x - c) + r • τ‖ ^ 2 = 1 + (r * ‖τ‖) ^ 2 := by
      rw [norm_add_sq_real, hx, inner_smul_right, real_inner_comm, horth, norm_smul,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]; ring
    have hsqrt_pos : 0 < Real.sqrt (1 + (r * ‖τ‖) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [γ, add_sub_cancel_left]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos),
      ← Real.sqrt_sq (norm_nonneg ((x - c) + r • τ)), hsq, inv_mul_cancel₀ hsqrt_pos.ne']

private lemma contDiff_norm_sq_sub (c : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2) := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2) =
      fun y ↦ inner ℝ (y - c) (y - c) := by
    funext y; exact (real_inner_self_eq_norm_sq (y - c)).symm
  rw [hfn]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

private lemma laplacian_norm_sq_sub (c x₀ : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2) x₀ = 4 := by
  rw [← sum_diag_hessianMatrix_eq_laplacian]
  have hfd1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2) =
      fun y ↦ innerSL ℝ ((2 : ℝ) • (y - c)) := by
    funext y; ext h
    rw [← InnerProductSpace.toDual_symm_apply, ← gradient, TauCeti.gradient_norm_sq_sub,
      innerSL_apply_apply]
  have hfd2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ innerSL ℝ ((2 : ℝ) • (y - c)))
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).comp
        ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x₀ := by
    have hlin := (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt
      (x := (2 : ℝ) • (x₀ - c))
    exact hlin.comp x₀ (((hasFDerivAt_id x₀).sub_const c).const_smul (2 : ℝ))
  have hdiag : ∀ i : Fin 2,
      hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2) x₀ i i = 2 := by
    intro i
    rw [hessianMatrix_apply, hfd1, hfd2.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
    simp
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i]; norm_num

private lemma le_const_on_ball_of_isClassicalNeumannHeatSolution
    {c c' : EuclideanSpace ℝ (Fin 2)} (hdist : 4 ≤ dist c c')
    {v₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (m : ℝ)
    (hv : IsClassicalNeumannHeatSolution (Metric.ball c 1 ∪ Metric.ball c' 1) v₀ v)
    (hv0 : ∀ x ∈ Metric.closedBall c 1, v₀ x ≤ m) :
    ∀ x ∈ Metric.ball c 1, ∀ T : ℝ, 0 < T → v x T ≤ m := by
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c 1 ∪ Metric.ball c' 1
  intro x hx T hT
  obtain ⟨hv_cont, hv_smooth, hv_pde, hv_bc, hv_init⟩ :=
    isClassicalNeumannHeatSolution_iff.mp hv
  have hcb_sub : Metric.closedBall c 1 ⊆ closure Ω₂ :=
    closure_ball c one_ne_zero ▸ closure_mono Set.subset_union_left
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (1 + 5 * T)
  have hδ : 0 < δ := by positivity
  let w : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun z ↦ v z.1 z.2 - δ * ‖z.1 - c‖ ^ 2 - 5 * δ * z.2
  have hw_cont : ContinuousOn w (Metric.closedBall c 1 ×ˢ Icc (0 : ℝ) T) :=
    ((hv_cont.mono (prod_mono hcb_sub Icc_subset_Ici_self)).sub
      (continuousOn_const.mul
        (((continuous_fst.sub continuous_const).norm.pow 2).continuousOn))).sub
      (continuousOn_const.mul continuousOn_snd)
  obtain ⟨⟨x₀, t₀⟩, ⟨hx₀_cb, ht₀_Icc⟩, hmax⟩ :=
    ((isCompact_closedBall c 1).prod isCompact_Icc).exists_isMaxOn
      ⟨(x, T), Metric.ball_subset_closedBall hx, hT.le, le_rfl⟩ hw_cont
  dsimp only at hx₀_cb ht₀_Icc
  have hmax_le : w (x, T) ≤ w (x₀, t₀) :=
    isMaxOn_iff.mp hmax (x, T) ⟨Metric.ball_subset_closedBall hx, hT.le, le_rfl⟩
  have hw_max_le : w (x₀, t₀) ≤ m := by
    rcases ht₀_Icc.1.eq_or_lt with h0 | ht₀_pos
    · rw [← h0]; dsimp only [w]
      rw [hv_init x₀ (hcb_sub hx₀_cb), mul_zero, sub_zero]
      nlinarith [hv0 x₀ hx₀_cb, sq_nonneg ‖x₀ - c‖]
    · have hdist_le : ‖x₀ - c‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀_cb
      rcases hdist_le.eq_or_lt with hsph | hint
      · exfalso
        let ν : EuclideanSpace ℝ (Fin 2) := -(x₀ - c)
        have hν := hasInwardUnitNormalAt_twoDisjointBalls_sphere hdist hsph
        have hv_ray : HasDerivWithinAt (fun r : ℝ ↦ v (x₀ + r • ν) t₀) 0 (Ici (0 : ℝ)) 0 :=
          hv_bc x₀ (hasInwardUnitNormalAt_iff.mp hν).1 t₀ ht₀_pos ν hν
        let g : ℝ → ℝ := fun r ↦ w (x₀ + r • ν, t₀)
        have hnorm_ray : ∀ r : ℝ, ‖x₀ + r • ν - c‖ ^ 2 = (1 - r) ^ 2 := fun r ↦ by
          have hsub : x₀ + r • ν - c = (1 - r) • (x₀ - c) := by
            simp only [ν, smul_neg]; rw [sub_smul, one_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, hsph, mul_one, sq_abs]
        have hpoly : HasDerivAt (fun r : ℝ ↦ δ * (1 - r) ^ 2) (-2 * δ) 0 := by
          have hsq : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 2) (-2) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).fun_pow 2)
          simpa [mul_comm, neg_mul] using hsq.const_mul δ
        have hg_deriv : HasDerivWithinAt g (2 * δ) (Ici (0 : ℝ)) 0 := by
          have hsub : HasDerivWithinAt
              (fun r : ℝ ↦ v (x₀ + r • ν) t₀ - δ * (1 - r) ^ 2 - 5 * δ * t₀)
              (0 - (-2 * δ) - 0) (Ici (0 : ℝ)) 0 :=
            (hv_ray.sub hpoly.hasDerivWithinAt).sub (hasDerivWithinAt_const 0 _ (5 * δ * t₀))
          have hfun : g = fun r : ℝ ↦ v (x₀ + r • ν) t₀ - δ * (1 - r) ^ 2 - 5 * δ * t₀ := by
            funext r; simp only [g, w, hnorm_ray r]
          rw [hfun]
          exact hsub.congr_deriv (by ring)
        have hderiv_pos : 0 < 2 * δ := by linarith
        have hslope : Filter.Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (2 * δ)) := by
          have hset : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
            ext y; simp [lt_iff_le_and_ne, ne_comm]
          simpa [hset] using hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv
        have hev_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
        have hev_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
        obtain ⟨r, ⟨hr_pos, hr_lt⟩, hr_slope⟩ := ((hev_pos.and hev_lt).and
          (hslope.eventually (lt_mem_nhds hderiv_pos))).exists
        have hr_gt : g 0 < g r := by
          rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hr_pos] at hr_slope
          linarith
        have hray_mem : x₀ + r • ν ∈ Metric.closedBall c 1 := by
          have hsum : x₀ + r • ν - c = (1 - r) • (x₀ - c) := by
            simp only [ν, smul_neg]; rw [sub_smul, one_smul]; abel
          rw [Metric.mem_closedBall, dist_eq_norm, hsum, norm_smul, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr hr_lt), hsph, mul_one]; linarith
        have hle_ray : g r ≤ g 0 := by
          simpa [g] using isMaxOn_iff.mp hmax (x₀ + r • ν, t₀) ⟨hray_mem, ht₀_Icc⟩
        linarith
      · exfalso
        have hx₀_ball : x₀ ∈ Metric.ball c 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hint
        have hv_at : ContDiffAt ℝ ∞ (Function.uncurry v) (x₀, t₀) :=
          (hv_smooth (x₀, t₀) ⟨hcb_sub hx₀_cb, ht₀_pos⟩).contDiffAt <|
            Filter.mem_of_superset
              ((Metric.isOpen_ball.prod isOpen_Ioi).mem_nhds ⟨hx₀_ball, ht₀_pos⟩)
              (prod_mono (Set.subset_union_left.trans subset_closure) Subset.rfl)
        have hv_t : DifferentiableAt ℝ (v x₀) t₀ :=
          (hv_at.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        have hwt : HasDerivAt (fun s ↦ w (x₀, s)) (deriv (v x₀) t₀ - 5 * δ) t₀ := by
          simpa [w] using (hv_t.hasDerivAt.sub_const (δ * ‖x₀ - c‖ ^ 2)).fun_sub
            ((hasDerivAt_id t₀).const_mul (5 * δ))
        have hleft : IsLocalMaxOn (fun s ↦ w (x₀, s)) (Iic t₀) t₀ :=
          Filter.mem_of_superset (Icc_mem_nhdsLE ht₀_pos) fun s hs ↦
            isMaxOn_iff.mp hmax (x₀, s) ⟨hx₀_cb, hs.1, hs.2.trans ht₀_Icc.2⟩
        have hdt_nonneg : 0 ≤ deriv (v x₀) t₀ - 5 * δ :=
          hleft.hasDerivWithinAt_Iic_nonneg hwt.hasDerivWithinAt
        have hv_sp : ContDiffAt ℝ 2 (fun y ↦ v y t₀) x₀ :=
          (hv_at.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
        have hnsq_c2 : ContDiffAt ℝ 2 (fun y ↦ ‖y - c‖ ^ 2) x₀ :=
          ((contDiff_norm_sq_sub c).of_le (by simp)).contDiffAt
        have hw_sp : ContDiffAt ℝ 2 (fun y ↦ w (y, t₀)) x₀ := by
          change ContDiffAt ℝ 2 (fun y ↦ v y t₀ - δ * ‖y - c‖ ^ 2 - 5 * δ * t₀) x₀
          exact (hv_sp.sub (contDiffAt_const.mul hnsq_c2)).sub contDiffAt_const
        have hlap_nonpos : Laplacian.laplacian (fun y ↦ w (y, t₀)) x₀ ≤ 0 :=
          TauCeti.laplacian_nonpos_of_isLocalMax hw_sp
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₀_ball) fun y hy ↦
              isMaxOn_iff.mp hmax (y, t₀) ⟨Metric.ball_subset_closedBall hy, ht₀_Icc⟩)
        have hlap_w : Laplacian.laplacian (fun y ↦ w (y, t₀)) x₀ =
            Laplacian.laplacian (fun y ↦ v y t₀) x₀ - 4 * δ := by
          have hsub1 := (hv_sp.sub ((contDiffAt_const (c := δ)).mul hnsq_c2)).laplacian_sub
            (contDiffAt_const (c := 5 * δ * t₀))
          have hsub2 := hv_sp.laplacian_sub ((contDiffAt_const (c := δ)).mul hnsq_c2)
          have hsmul := InnerProductSpace.laplacian_smul δ hnsq_c2
          rw [show (fun y ↦ w (y, t₀)) =
              (fun y ↦ v y t₀ - δ * ‖y - c‖ ^ 2) - fun _ ↦ 5 * δ * t₀ from rfl,
            hsub1, InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero,
            show (fun y ↦ v y t₀ - δ * ‖y - c‖ ^ 2) =
              (fun y ↦ v y t₀) - fun y ↦ δ * ‖y - c‖ ^ 2 from rfl,
            hsub2, show (fun y ↦ δ * ‖y - c‖ ^ 2) = δ • fun y ↦ ‖y - c‖ ^ 2 from rfl,
            hsmul, smul_eq_mul, laplacian_norm_sq_sub]; ring
        have hpde := hv_pde x₀ (Or.inl hx₀_ball) t₀ ht₀_pos
        linarith
  have hx_le : ‖x - c‖ ^ 2 ≤ 1 := by
    have h1 : ‖x - c‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    nlinarith [norm_nonneg (x - c)]
  have hε_eq : δ * (1 + 5 * T) = ε := by
    dsimp only [δ]; field_simp [(by positivity : 0 < 1 + 5 * T).ne']
  have h1 : v x T - δ * ‖x - c‖ ^ 2 - 5 * δ * T ≤ m := hmax_le.trans hw_max_le
  nlinarith

private lemma eq_const_on_ball_of_isClassicalNeumannHeatSolution
    {c c' : EuclideanSpace ℝ (Fin 2)} (hdist : 4 ≤ dist c c')
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (val : ℝ)
    (hsol : IsClassicalNeumannHeatSolution (Metric.ball c 1 ∪ Metric.ball c' 1) u₀ u)
    (hinit : ∀ x ∈ Metric.closedBall c 1, u₀ x = val) :
    ∀ x ∈ Metric.ball c 1, ∀ t : ℝ, 0 < t → u x t = val := by
  intro x hx t ht
  have hup := le_const_on_ball_of_isClassicalNeumannHeatSolution hdist val hsol
    (fun y hy ↦ (hinit y hy).le) x hx t ht
  have hneg : IsClassicalNeumannHeatSolution (Metric.ball c 1 ∪ Metric.ball c' 1)
      (fun y ↦ -u₀ y) (fun y s ↦ -u y s) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := isClassicalNeumannHeatSolution_iff.mp hsol
    refine isClassicalNeumannHeatSolution_iff.mpr
      ⟨h1.neg, fun z hz ↦ (h2 z hz).neg, fun y hy s hs ↦ ?_,
        fun y hy s hs ν hν ↦ by simpa using (h4 y hy s hs ν hν).fun_neg,
        fun y hy ↦ by simp [h5 y hy]⟩
    rw [deriv.fun_neg, h3 y hy s hs, ← sum_diag_hessianMatrix_eq_laplacian,
      ← sum_diag_hessianMatrix_eq_laplacian,
      show (fun z ↦ -u z s) = -(fun z ↦ u z s) from rfl, hessianMatrix_neg]
    simp [Finset.sum_neg_distrib]
  have hlow := le_const_on_ball_of_isClassicalNeumannHeatSolution hdist (-val) hneg
    (fun y hy ↦ by simp [hinit y hy]) x hx t ht
  linarith

/-- Sharpness counterexample 2 (connectedness is essential for spectral gap `λ₁ > 0`): on the
smooth bounded disconnected domain `Ω = B(0, 1) ∪ B(4 e₀, 1) ⊂ ℝ²`, no operator family can
satisfy `IsNeumannDispersiveFamily`, because the locally constant zero-mean datum `+1` on
`B(0, 1)` and `-1` on `B(4 e₀, 1)` uniquely solves the homogeneous Neumann heat IBVP as a
stationary nonzero state, refuting exponential decay for every `lam₁ > 0` and `k₁ > 0`. -/
theorem not_isNeumannDispersiveFamily_twoDisjointBalls_fin2
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
      Metric.ball (EuclideanSpace.single (0 : Fin 2) 4) 1)
    {lam₁ k₁ k₂ k₃ k₄ : ℝ}
    {heatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ p (volume.restrict Ω)}
    {gradHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp ℝ q (volume.restrict Ω) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 2)) p (volume.restrict Ω)}
    {gradPropOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp (EuclideanSpace ℝ (Fin 2)) q (volume.restrict Ω) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 2)) p (volume.restrict Ω)}
    {divHeatOp : (q p : ℝ≥0∞) → [Fact (1 ≤ q)] → [Fact (1 ≤ p)] → ℝ →
      Lp (EuclideanSpace ℝ (Fin 2)) q (volume.restrict Ω) →L[ℝ]
        Lp ℝ p (volume.restrict Ω)} :
    ¬ IsNeumannDispersiveFamily Ω lam₁ k₁ k₂ k₃ k₄
        heatOp gradHeatOp gradPropOp divHeatOp := by
  subst hΩ; intro hfam
  let c₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 4
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c₂ 1
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := B₁ ∪ B₂
  have hdist02 : dist (0 : EuclideanSpace ℝ (Fin 2)) c₂ = 4 := by rw [dist_zero_left]; simp [c₂]
  have hdist20 : dist c₂ (0 : EuclideanSpace ℝ (Fin 2)) = 4 := by rw [dist_comm, hdist02]
  have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) x c₂
    rw [dist_comm (0 : EuclideanSpace ℝ (Fin 2)) x] at htri
    exact absurd htri (by linarith [Metric.mem_ball.mp hx1, Metric.mem_ball.mp hx2])
  have hΩm : MeasurableSet Ω₂ := (Metric.isOpen_ball.union Metric.isOpen_ball).measurableSet
  have hΩb : Bornology.IsBounded Ω₂ := Metric.isBounded_ball.union Metric.isBounded_ball
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if ‖x‖ < 2 then 1 else -1
  have hu₀_B1 : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, u₀ x = 1 :=
    fun x hx ↦ by
      have : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      simp [u₀, (by linarith : ‖x‖ < 2)]
  have hu₀_B2 : ∀ x ∈ Metric.closedBall c₂ 1, u₀ x = -1 := fun x hx ↦ by
    have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) x c₂
    rw [dist_comm (0 : EuclideanSpace ℝ (Fin 2)) x, dist_zero_right] at htri
    simp [u₀, (by linarith [Metric.mem_closedBall.mp hx] : ¬ ‖x‖ < 2)]
  have hu₀_cont : ContinuousOn u₀ (closure Ω₂) := by
    rw [show closure Ω₂ = Metric.closedBall 0 1 ∪ Metric.closedBall c₂ 1 by
      simp [Ω₂, B₁, B₂, closure_union, closure_ball _ one_ne_zero]]
    rintro x (hx1 | hx2)
    · have hlt : ‖x‖ < 2 := by
        linarith [show ‖x‖ ≤ 1 by simpa [Metric.mem_closedBall, dist_zero_right] using hx1]
      have hev : u₀ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt)
          fun y hy ↦ by simp only [u₀, mem_ofPred_eq.mp hy, ↓reduceIte]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hgt : 2 < ‖x‖ := by
        have htri := dist_triangle (0 : EuclideanSpace ℝ (Fin 2)) x c₂
        rw [dist_comm (0 : EuclideanSpace ℝ (Fin 2)) x, dist_zero_right] at htri
        linarith [Metric.mem_closedBall.mp hx2]
      have hev : u₀ =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
          fun y hy ↦ by simp only [u₀, not_lt.mpr (mem_ofPred_eq.mp hy).le, ↓reduceIte]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hlam : 0 < lam₁ := hfam.spectralGap_pos
  have hk₁ : 0 < k₁ := hfam.k₁_pos
  obtain ⟨u, hu_sol, hu_op⟩ := hfam.classical_compat hu₀_cont
  have hu_eq_B1 := eq_const_on_ball_of_isClassicalNeumannHeatSolution hdist02.ge 1 hu_sol hu₀_B1
  have hu_eq_B2 := eq_const_on_ball_of_isClassicalNeumannHeatSolution hdist20.ge (-1)
    (by rwa [Set.union_comm]) hu₀_B2
  let w : Lp ℝ 2 (volume.restrict Ω₂) := continuousOnClosureToLp Ω₂ 2 u₀
  have hw_ae := coeFn_continuousOnClosureToLp hΩm hΩb 2 hu₀_cont
  have hmean : ∫ x in Ω₂, w x = 0 := by
    rw [integral_congr_ae hw_ae]
    have hvol_eq : volume B₂ = volume B₁ := by
      have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ c₂ + x) ⁻¹' B₂ = B₁ := by
        ext x; simp [B₁, B₂, Metric.mem_ball, dist_eq_norm]
      rw [← hpre, (measurePreserving_add_left volume c₂).measure_preimage
        Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    have hfin1 : volume B₁ < ⊤ := Metric.isBounded_ball.measure_lt_top
    rw [setIntegral_union hdisj Metric.isOpen_ball.measurableSet
      ((integrableOn_const (C := (1 : ℝ)) hfin1.ne).congr_fun
        (fun x hx ↦ (hu₀_B1 x (Metric.ball_subset_closedBall hx)).symm)
        Metric.isOpen_ball.measurableSet)
      ((integrableOn_const (C := (-1 : ℝ)) (hvol_eq ▸ hfin1).ne).congr_fun
        (fun x hx ↦ (hu₀_B2 x (Metric.ball_subset_closedBall hx)).symm)
        Metric.isOpen_ball.measurableSet),
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        (fun x hx ↦ hu₀_B1 x (Metric.ball_subset_closedBall hx)),
      setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        (fun x hx ↦ hu₀_B2 x (Metric.ball_subset_closedBall hx)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_neg_one,
      measureReal_def, measureReal_def, hvol_eq, add_neg_cancel]
  have hw_fixed : ∀ t : ℝ, 0 < t → heatOp 2 2 t w = w := fun t ht ↦ by
    rw [Lp.ext_iff]
    refine (hu_op 2 2 le_rfl ht).1.trans ?_
    filter_upwards [hw_ae, ae_restrict_mem hΩm] with x hwx hxΩ
    rw [hwx]
    rcases hxΩ with hx1 | hx2
    · rw [hu_eq_B1 x hx1 t ht, hu₀_B1 x (Metric.ball_subset_closedBall hx1)]
    · rw [hu_eq_B2 x hx2 t ht, hu₀_B2 x (Metric.ball_subset_closedBall hx2)]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hae0 : (w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω₂] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω₂)
    have hvol0 : volume.restrict Ω₂ {x | u₀ x ≠ 0} = 0 := by
      simpa [ae_iff] using (hw_ae.and hae0).mono fun x ⟨hx1, hx2⟩ ↦ hx1.symm.trans hx2
    have hle : volume B₁ ≤ volume.restrict Ω₂ {x | u₀ x ≠ 0} := by
      rw [Measure.restrict_apply' hΩm]
      exact measure_mono fun x hx ↦
        ⟨by rw [mem_ofPred_eq, hu₀_B1 x (Metric.ball_subset_closedBall hx)]; exact one_ne_zero,
          Or.inl hx⟩
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      (le_antisymm (hle.trans hvol0.le) bot_le)
  let t : ℝ := max 1 (Real.log (2 * k₁) / lam₁)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound := hfam.norm_heatOp_self_le ht.le hmean
  rw [hw_fixed t ht] at hbound
  have hlog_le : Real.log (2 * k₁) ≤ lam₁ * t := by
    linarith [(div_le_iff₀ hlam).mp (le_max_right (1 : ℝ) (Real.log (2 * k₁) / lam₁))]
  have hexp_le : 2 * k₁ ≤ Real.exp (lam₁ * t) := by
    rw [← Real.exp_log (by positivity : 0 < 2 * k₁)]; exact Real.exp_le_exp.mpr hlog_le
  have hlt : k₁ * Real.exp (-lam₁ * t) ≤ 1 / 2 := by
    rw [show -lam₁ * t = -(lam₁ * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]; linarith
  nlinarith

end BaseCasesAndSharpness

end PaperLib.Analysis.NonlinearParabolicRegularity

end
