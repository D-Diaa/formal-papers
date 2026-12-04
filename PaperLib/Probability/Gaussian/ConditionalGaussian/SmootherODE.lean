module

public import PaperLib.Probability.Gaussian.ConditionalGaussian.ContinuousEquations
public import PaperLib.Probability.Gaussian.ConditionalGaussian.FilterStep

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Continuous-Time CGNS Backward RTS Smoother Equations, Loewner Bounds, and Euler Limits

Continuous-time backward Rauch–Tung–Striebel (RTS) smoother covariance and mean ODEs,
time-reversal duality with forward-in-lag affine/Lyapunov ODEs, Loewner covariance monotonicity
$0 \prec R_s(t) \preceq R_f(t)$, strict variance reduction under nontrivial observation $A_1$,
first-order discrete-to-continuous correspondence with
`PaperLib.Probability.Gaussian.ConditionalGaussian.FilterStep`, and a concrete $2 \times 2$
coupled non-diagonal witness.

## Main definitions

- `PaperLib.ProbabilityTheory.cgnsSmootherCovRHS`,
  `PaperLib.ProbabilityTheory.IsCGNSSmootherCovOn`: right-hand side and solution predicate for the
  continuous-time backward RTS smoother covariance ODE.
- `PaperLib.ProbabilityTheory.cgnsSmootherMeanRHS`,
  `PaperLib.ProbabilityTheory.IsCGNSSmootherMeanOn`: right-hand side and solution predicate for the
  continuous-time backward RTS smoother mean ODE.

## Main results

- `PaperLib.ProbabilityTheory.IsCGNSSmootherCovOn.continuousOn`,
  `PaperLib.ProbabilityTheory.isCGNSSmootherCovOn_iff_timeReversed`,
  `PaperLib.ProbabilityTheory.eqOn_Icc_of_isCGNSSmootherCovOn`,
  `PaperLib.ProbabilityTheory.exists_isCGNSSmootherCovOn_Icc`,
  `PaperLib.ProbabilityTheory.isSymm_of_isCGNSSmootherCovOn`,
  `PaperLib.ProbabilityTheory.posSemidef_of_isCGNSSmootherCovOn`,
  `PaperLib.ProbabilityTheory.posDef_of_isCGNSSmootherCovOn`,
  `PaperLib.ProbabilityTheory.posSemidef_sub_of_isCGNSSmootherCovOn`,
  `PaperLib.ProbabilityTheory.trace_sub_pos_of_isCGNSSmootherCovOn`,
  `PaperLib.ProbabilityTheory.isCGNSSmootherMeanOn_iff_timeReversed`,
  `PaperLib.ProbabilityTheory.eqOn_Icc_of_isCGNSSmootherMeanOn`,
  `PaperLib.ProbabilityTheory.exists_isCGNSSmootherMeanOn_Icc`.
- `PaperLib.ProbabilityTheory.hasDerivAt_cgnsStepFilterCov_zero`,
  `PaperLib.ProbabilityTheory.hasDerivAt_cgnsStepSmootherGain_zero`,
  `PaperLib.ProbabilityTheory.hasDerivAt_cgnsStepSmootherCov_add_zero`.

## References

- H. E. Rauch, F. Tung, and C. T. Striebel, *Maximum likelihood estimates of linear dynamic
  systems*, AIAA Journal 3 (1965), no. 8, 1445–1450. DOI: 10.2514/3.3166
- R. S. Liptser and A. N. Shiryayev, *Statistics of Random Processes II*, Applications of
  Mathematics, Vol. 6, Springer, New York, 1978. DOI: 10.1007/978-1-4757-4293-0
- B. Øksendal, *Stochastic Differential Equations*, 6th ed., Springer, Berlin, 2003.
  DOI: 10.1007/978-3-642-14394-6
-/

public section

open Filter Matrix Set Topology
open scoped NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section Helpers

private noncomputable abbrev toCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A

private noncomputable abbrev ofCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm T

private lemma continuousOn_toCLM_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ → Matrix ι ι ℝ} {s : Set ℝ} :
    ContinuousOn (fun u ↦ toCLM (R u)) s ↔ ContinuousOn R s :=
  ⟨fun h ↦ by
    simpa only [Function.comp_def, StarAlgEquiv.symm_apply_apply] using
      Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn h,
   fun h ↦ Matrix.continuous_toEuclideanCLM.comp_continuousOn h⟩

private lemma continuousOn_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℝ → Matrix ι ι ℝ} {s : Set ℝ} (hQ : ContinuousOn Q s) (hdet : ∀ t ∈ s, (Q t).det ≠ 0) :
    ContinuousOn (fun t ↦ (Q t)⁻¹) s := fun t ht ↦
  ((continuousAt_matrix_inv (Q t) (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet t ht))).continuousWithinAt).comp
    (hQ t ht) (Set.mapsTo_univ _ _)

private lemma posSemidef_obsGram' {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Finite ιY]
    {A₁ : Matrix ιX ιY ℝ} {Q_X : Matrix ιX ιX ℝ} (hQX : Q_X.PosDef) :
    (A₁ᵀ * Q_X⁻¹ * A₁).PosSemidef := by
  let _ := Fintype.ofFinite ιY
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hQX.inv.posSemidef.mul_mul_conjTranspose_same A₁ᵀ

private lemma hasDerivWithinAt_clm_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : ℝ → (H →L[ℝ] H)} {U' : H →L[ℝ] H} {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) (x : H) :
    HasDerivWithinAt (fun u ↦ ⟪x, U u x⟫) ⟪x, U' x⟫ s t :=
  ((innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ H x)).hasFDerivAt.comp_hasDerivWithinAt t hU

private lemma monotoneOn_of_hasDerivWithinAt_nonneg {s : Set ℝ} (hs : Convex ℝ s)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ s, HasDerivWithinAt g (g' t) s t)
    (hg' : ∀ t ∈ interior s, 0 ≤ g' t) : MonotoneOn g s :=
  monotoneOn_of_deriv_nonneg hs (fun t ht ↦ (hg t ht).continuousWithinAt)
    (fun t ht ↦ ((hg t (interior_subset ht)).mono interior_subset).differentiableWithinAt)
    fun t ht ↦ by
      rw [(((hg t (interior_subset ht)).mono interior_subset).hasDerivAt
        (isOpen_interior.mem_nhds ht)).deriv]
      exact hg' t ht

end Helpers

/-! ### 1. Continuous-Time Backward RTS Smoother Equations and Loewner Covariance Dominance -/

section BackwardSmoother

variable {ιX ιY : Type*} [Fintype ιY]

/-- Forward-time right-hand side of the continuous-time backward RTS smoother covariance ODE. -/
noncomputable def cgnsSmootherCovRHS [DecidableEq ιY] (a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ) (t : ℝ)
    (R_s : Matrix ιY ιY ℝ) : Matrix ιY ιY ℝ :=
  (a₁ t + Q_Y t * (R_f t)⁻¹) * R_s + R_s * (a₁ t + Q_Y t * (R_f t)⁻¹)ᵀ - Q_Y t

lemma cgnsSmootherCovRHS_def [DecidableEq ιY] (a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ) (t : ℝ)
    (R_s : Matrix ιY ιY ℝ) : cgnsSmootherCovRHS a₁ Q_Y R_f t R_s =
      (a₁ t + Q_Y t * (R_f t)⁻¹) * R_s + R_s * (a₁ t + Q_Y t * (R_f t)⁻¹)ᵀ - Q_Y t := by rfl

@[grind =] lemma cgnsSmootherCovRHS_apply [DecidableEq ιY]
    (a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ) (t : ℝ) (R_s : Matrix ιY ιY ℝ) (i j : ιY) :
    cgnsSmootherCovRHS a₁ Q_Y R_f t R_s i j =
      ((a₁ t + Q_Y t * (R_f t)⁻¹) * R_s + R_s * (a₁ t + Q_Y t * (R_f t)⁻¹)ᵀ - Q_Y t) i j := by rfl

/-- Predicate expressing that `R_s` solves the continuous-time CGNS smoother covariance ODE on
`s`. -/
@[expose] def IsCGNSSmootherCovOn [DecidableEq ιY] (a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ i j,
    HasDerivWithinAt (fun u ↦ R_s u i j) (cgnsSmootherCovRHS a₁ Q_Y R_f t (R_s t) i j) s t

/-- Any solution of the continuous-time CGNS smoother covariance ODE on `s` is continuous on `s`. -/
theorem IsCGNSSmootherCovOn.continuousOn [DecidableEq ιY] {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ}
    {s : Set ℝ} (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s s) : ContinuousOn R_s s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j t ht ↦ (hRs t ht i j).continuousWithinAt

/-- Forward-time right-hand side of the continuous-time backward RTS smoother mean ODE. -/
noncomputable def cgnsSmootherMeanRHS [DecidableEq ιY] (a₀ μ_f : ℝ → EuclideanSpace ℝ ιY)
    (a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ) (t : ℝ) (μ_s : EuclideanSpace ℝ ιY) :
    EuclideanSpace ℝ ιY :=
  a₀ t + (a₁ t).toEuclideanLin μ_s - (Q_Y t * (R_f t)⁻¹).toEuclideanLin (μ_f t - μ_s)

@[grind =] lemma cgnsSmootherMeanRHS_apply [DecidableEq ιY]
    (a₀ μ_f : ℝ → EuclideanSpace ℝ ιY) (a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ) (t : ℝ)
    (μ_s : EuclideanSpace ℝ ιY) (i : ιY) : cgnsSmootherMeanRHS a₀ μ_f a₁ Q_Y R_f t μ_s i =
      a₀ t i + (a₁ t *ᵥ μ_s.ofLp) i -
        ((Q_Y t * (R_f t)⁻¹) *ᵥ ((μ_f t).ofLp - μ_s.ofLp)) i := by
  simp only [cgnsSmootherMeanRHS, PiLp.sub_apply, PiLp.add_apply, Matrix.toLpLin_apply]; rfl

/-- Predicate expressing that `μ_s` solves the continuous-time CGNS smoother mean ODE on `s`. -/
@[expose] def IsCGNSSmootherMeanOn [DecidableEq ιY] (a₀ μ_f : ℝ → EuclideanSpace ℝ ιY)
    (a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ) (μ_s : ℝ → EuclideanSpace ℝ ιY) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt μ_s (cgnsSmootherMeanRHS a₀ μ_f a₁ Q_Y R_f t (μ_s t)) s t

private lemma hasDerivWithinAt_timeRev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ T : ℝ} {f f' : ℝ → E} :
    (∀ t ∈ Icc t₀ T, HasDerivWithinAt f (f' t) (Icc t₀ T) t) ↔
      (∀ τ ∈ Icc 0 (T - t₀),
        HasDerivWithinAt (fun u ↦ f (T - u)) (-f' (T - τ)) (Icc 0 (T - t₀)) τ) := by
  have himg1 : Set.MapsTo (fun u : ℝ ↦ T - u) (Icc 0 (T - t₀)) (Icc t₀ T) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have himg2 : Set.MapsTo (fun u : ℝ ↦ T - u) (Icc t₀ T) (Icc 0 (T - t₀)) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  constructor
  · intro hf τ hτ; simpa only [Function.comp_def, neg_smul, one_smul] using
      (hf (T - τ) (himg1 hτ)).scomp τ ((hasDerivAt_id' τ).const_sub T).hasDerivWithinAt himg1
  · intro h t ht
    simpa only [Function.comp_def, sub_sub_cancel, neg_smul, one_smul, neg_neg] using
      (h (T - t) (himg2 ht)).scomp t ((hasDerivAt_id' t).const_sub T).hasDerivWithinAt himg2

private noncomputable def lyapunovNegCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : H →L[ℝ] H) : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
  -(ContinuousLinearMap.compL ℝ H H H M + (ContinuousLinearMap.compL ℝ H H H).flip M.adjoint)

private lemma continuous_lyapunovNegCLM :
    Continuous (lyapunovNegCLM (H := EuclideanSpace ℝ ιY)) := by
  let X := EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιY
  have hLip : LipschitzWith 2 (lyapunovNegCLM (H := EuclideanSpace ℝ ιY)) := by
    refine LipschitzWith.of_dist_le_mul fun (M₁ M₂ : X) ↦ ?_
    rw [dist_eq_norm (a := lyapunovNegCLM M₁), dist_eq_norm (a := M₁)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ ?_
    have hsub : (lyapunovNegCLM M₁ - lyapunovNegCLM M₂) Y =
        -((M₁ - M₂) ∘L Y + Y ∘L (M₁ - M₂).adjoint) := by
      ext x
      simp [lyapunovNegCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint.map_sub]
      abel_nf
    rw [hsub, norm_neg]
    have h1 := ContinuousLinearMap.opNorm_comp_le (M₁ - M₂) Y
    have h2 := ContinuousLinearMap.opNorm_comp_le Y (M₁ - M₂).adjoint
    rw [ContinuousLinearMap.adjoint.norm_map] at h2
    calc ‖(M₁ - M₂) ∘L Y + Y ∘L (M₁ - M₂).adjoint‖
        ≤ ‖(M₁ - M₂) ∘L Y‖ + ‖Y ∘L (M₁ - M₂).adjoint‖ := norm_add_le _ _
      _ ≤ ‖M₁ - M₂‖ * ‖Y‖ + ‖Y‖ * ‖M₁ - M₂‖ := add_le_add h1 h2
      _ = ((2 : ℝ≥0) : ℝ) * ‖M₁ - M₂‖ * ‖Y‖ := by norm_num; ring
  exact hLip.continuous

/-- Exact equivalence between `IsCGNSSmootherCovOn` on `[t₀, T]` and the forward-in-lag Lyapunov
linear ODE for $\widetilde{R}_s(\tau) = R_s(T - \tau)$ on `[0, T - t₀]`. -/
theorem isCGNSSmootherCovOn_iff_timeReversed [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} :
    IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T) ↔ ∀ τ ∈ Icc 0 (T - t₀), ∀ i j,
      HasDerivWithinAt (fun u ↦ R_s (T - u) i j)
        ((-(a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹) * R_s (T - τ) +
          R_s (T - τ) * (-(a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹))ᵀ +
          Q_Y (T - τ)) i j) (Icc 0 (T - t₀)) τ := by
  have h1 : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T) ↔ ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (fun u ↦ toCLM (R_s u))
        (toCLM (cgnsSmootherCovRHS a₁ Q_Y R_f t (R_s t))) (Icc t₀ T) t :=
    forall₂_congr fun _ _ ↦ hasDerivWithinAt_toEuclideanCLM_iff.symm
  rw [h1, hasDerivWithinAt_timeRev]; refine forall₂_congr fun τ _ ↦ ?_
  have hEq : -toCLM (cgnsSmootherCovRHS a₁ Q_Y R_f (T - τ) (R_s (T - τ))) =
      toCLM (-(a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹) * R_s (T - τ) +
        R_s (T - τ) * (-(a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹))ᵀ + Q_Y (T - τ)) := by
    rw [← map_neg]; congr 1
    simp only [cgnsSmootherCovRHS_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg]
    abel_nf
  rw [hEq, hasDerivWithinAt_toEuclideanCLM_iff]

private lemma isCGNSSmootherCovOn_iff_timeReversed_clm [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} :
    IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T) ↔
      ∀ τ ∈ Icc 0 (T - t₀), HasDerivWithinAt (fun u ↦ toCLM (R_s (T - u)))
        (lyapunovNegCLM (toCLM (a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹))
            (toCLM (R_s (T - τ))) + toCLM (Q_Y (T - τ))) (Icc 0 (T - t₀)) τ := by
  rw [isCGNSSmootherCovOn_iff_timeReversed]; refine forall₂_congr fun τ _ ↦ ?_
  rw [← hasDerivWithinAt_toEuclideanCLM_iff]
  let M : Matrix ιY ιY ℝ := a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹
  have hEq : toCLM (-M * R_s (T - τ) + R_s (T - τ) * (-M)ᵀ + Q_Y (T - τ)) =
      lyapunovNegCLM (toCLM M) (toCLM (R_s (T - τ))) + toCLM (Q_Y (T - τ)) := by
    ext x; simp only [lyapunovNegCLM, neg_apply, add_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, toCLM,
      Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, map_add, map_neg, map_mul,
      ContinuousLinearMap.mul_def]; abel_nf
  exact congrArg (HasDerivWithinAt (fun u ↦ toCLM (R_s (T - u))) · (Icc 0 (T - t₀)) τ) hEq
    |>.to_iff

private lemma continuousOn_smootherDriftCoeff [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0) :
    ContinuousOn (fun u ↦ a₁ (T - u) + Q_Y (T - u) * (R_f (T - u))⁻¹) (Icc 0 (T - t₀)) := by
  have hφ_maps : Set.MapsTo (fun u : ℝ ↦ T - u) (Icc 0 (T - t₀)) (Icc t₀ T) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hφ : Continuous (fun u : ℝ ↦ T - u) := continuous_const.sub continuous_id
  exact (ha₁.comp hφ.continuousOn hφ_maps).add
    ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      ((hQY.comp hφ.continuousOn hφ_maps).prodMk
        ((continuousOn_matrix_inv hRf hRf_det).comp hφ.continuousOn hφ_maps)))

/-- Uniqueness of continuous-time CGNS backward RTS smoother covariance solutions on `[t₀, T]`. -/
theorem eqOn_Icc_of_isCGNSSmootherCovOn [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f R_s₁ R_s₂ : ℝ → Matrix ιY ιY ℝ} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0)
    (h1 : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s₁ (Icc t₀ T))
    (h2 : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s₂ (Icc t₀ T)) (hT : R_s₁ T = R_s₂ T) :
    EqOn R_s₁ R_s₂ (Icc t₀ T) := by
  have hL : ContinuousOn
      (fun u ↦ lyapunovNegCLM (toCLM (a₁ (T - u) + Q_Y (T - u) * (R_f (T - u))⁻¹)))
      (Icc 0 (T - t₀)) := continuous_lyapunovNegCLM.comp_continuousOn
    (continuousOn_toCLM_iff.mpr (continuousOn_smootherDriftCoeff ha₁ hQY hRf hRf_det))
  have heq := eqOn_Icc_of_hasDerivWithinAt_linearCLM hL
    (isCGNSSmootherCovOn_iff_timeReversed_clm.mp h1)
    (isCGNSSmootherCovOn_iff_timeReversed_clm.mp h2) (by simp [hT])
  intro t ht
  have hclm :=
    heq (show T - t ∈ Icc 0 (T - t₀) from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  simp only [sub_sub_cancel] at hclm
  exact (Matrix.toEuclideanCLM (n := ιY) (𝕜 := ℝ)).injective hclm

/-- Existence of a continuously differentiable CGNS backward RTS smoother covariance solution. -/
theorem exists_isCGNSSmootherCovOn_Icc [DecidableEq ιY] {t₀ T : ℝ} (ht : t₀ ≤ T)
    {a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0) (R_T : Matrix ιY ιY ℝ) :
    ∃ R_s : ℝ → Matrix ιY ιY ℝ, R_s T = R_T ∧ IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T) := by
  have hφ_maps : Set.MapsTo (fun u : ℝ ↦ T - u) (Icc 0 (T - t₀)) (Icc t₀ T) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hL : ContinuousOn
      (fun u ↦ lyapunovNegCLM (toCLM (a₁ (T - u) + Q_Y (T - u) * (R_f (T - u))⁻¹)))
      (Icc 0 (T - t₀)) := continuous_lyapunovNegCLM.comp_continuousOn
    (continuousOn_toCLM_iff.mpr (continuousOn_smootherDriftCoeff ha₁ hQY hRf hRf_det))
  have hQrev : ContinuousOn (fun u ↦ toCLM (Q_Y (T - u))) (Icc 0 (T - t₀)) :=
    continuousOn_toCLM_iff.mpr (hQY.comp (continuous_const.sub continuous_id).continuousOn hφ_maps)
  obtain ⟨Y, hY0, hY⟩ :=
    exists_hasDerivWithinAt_linearCLM_Icc (sub_nonneg.mpr ht) hL hQrev (toCLM R_T)
  let R_s : ℝ → Matrix ιY ιY ℝ := fun t ↦ ofCLM (Y (T - t))
  have hRY : ∀ u, toCLM (R_s (T - u)) = Y u := fun u ↦ by
    simp only [R_s, ofCLM, toCLM, sub_sub_cancel, StarAlgEquiv.apply_symm_apply]
  exact ⟨R_s, by simp [R_s, ofCLM, toCLM, hY0],
    isCGNSSmootherCovOn_iff_timeReversed_clm.mpr fun τ hτ ↦ by simpa only [hRY] using hY τ hτ⟩

/-- Symmetry propagates backward along any CGNS smoother covariance solution on `[t₀, T]`. -/
theorem isSymm_of_isCGNSSmootherCovOn [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0) (hQY_symm : ∀ t ∈ Icc t₀ T, (Q_Y t).IsSymm)
    (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T)) (hT : (R_s T).IsSymm) :
    ∀ t ∈ Icc t₀ T, (R_s t).IsSymm := by
  have hRsT : IsCGNSSmootherCovOn a₁ Q_Y R_f (fun t ↦ (R_s t)ᵀ) (Icc t₀ T) :=
    fun t ht i j ↦ by
      refine (hRs t ht j i).congr_deriv ?_
      have hAlg : (cgnsSmootherCovRHS a₁ Q_Y R_f t (R_s t))ᵀ =
          cgnsSmootherCovRHS a₁ Q_Y R_f t (R_s t)ᵀ := by
        rw [cgnsSmootherCovRHS_def, cgnsSmootherCovRHS_def, Matrix.transpose_sub,
          Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, (hQY_symm t ht).eq,
          add_comm ((R_s t)ᵀ * (a₁ t + Q_Y t * (R_f t)⁻¹)ᵀ) _]
      exact congrArg (fun M : Matrix ιY ιY ℝ ↦ M i j) hAlg
  have heq := eqOn_Icc_of_isCGNSSmootherCovOn ha₁ hQY hRf hRf_det hRsT hRs hT.eq
  exact fun t ht ↦ Matrix.IsSymm.ext_iff.mpr fun i j ↦
    congrArg (fun M : Matrix ιY ιY ℝ ↦ M i j) (heq ht)

private theorem posSemidef_and_posDef_of_isCGNSSmootherCovOn [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0) (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef)
    (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T)) (hT : (R_s T).PosSemidef) :
    (∀ t ∈ Icc t₀ T, (R_s t).PosSemidef) ∧ ((R_s T).PosDef → ∀ t ∈ Icc t₀ T, (R_s t).PosDef) := by
  by_cases ht : t₀ ≤ T
  · have hM_cont := (continuousOn_smootherDriftCoeff ha₁ hQY hRf hRf_det).neg
    have hD := isCGNSSmootherCovOn_iff_timeReversed.mp hRs
    have hφ_maps : Set.MapsTo (fun u : ℝ ↦ T - u) (Icc 0 (T - t₀)) (Icc t₀ T) :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨_, _, _, _, _, hpsd, hpd⟩ := exists_lyapunovCongruence_Icc (sub_nonneg.mpr ht) hM_cont
      (fun u hu ↦ hQY_psd _ (hφ_maps hu)) hD (by simpa using hT)
    refine ⟨fun t ht' ↦ ?_, fun hTpd t ht' ↦ ?_⟩
    · simpa only [sub_sub_cancel] using hpsd (T - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    · have hT0 : (R_s (T - 0)).PosDef := by simpa only [sub_zero] using hTpd
      simpa only [sub_sub_cancel] using hpd hT0 (T - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  · exact ⟨fun _ ht' ↦ False.elim (ht (ht'.1.trans ht'.2)),
      fun _ _ ht' ↦ False.elim (ht (ht'.1.trans ht'.2))⟩

/-- Positive semidefiniteness propagates backward along any CGNS smoother covariance solution on
`[t₀, T]`. -/
theorem posSemidef_of_isCGNSSmootherCovOn [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0) (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef)
    (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T)) (hT : (R_s T).PosSemidef) :
    ∀ t ∈ Icc t₀ T, (R_s t).PosSemidef :=
  (posSemidef_and_posDef_of_isCGNSSmootherCovOn ha₁ hQY hRf hRf_det hQY_psd hRs hT).1

/-- Strict positive definiteness propagates backward along any CGNS smoother covariance solution on
`[t₀, T]`. -/
theorem posDef_of_isCGNSSmootherCovOn [DecidableEq ιY] {t₀ T : ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0) (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef)
    (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T)) (hT : (R_s T).PosDef) :
    ∀ t ∈ Icc t₀ T, (R_s t).PosDef :=
  (posSemidef_and_posDef_of_isCGNSSmootherCovOn ha₁ hQY hRf hRf_det hQY_psd hRs hT.posSemidef).2 hT

private lemma diff_lyapunov_deriv_rev [Fintype ιX] [DecidableEq ιX] [DecidableEq ιY] {t₀ T : ℝ}
    {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ} {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ}
    (hQX_pd : ∀ t ∈ Icc t₀ T, (Q_X t).PosDef) (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef)
    (hRf_pd : ∀ t ∈ Icc t₀ T, (R_f t).PosDef)
    (hRf : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R_f (Icc t₀ T))
    (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T)) :
    let M := fun u ↦ -(a₁ (T - u) + Q_Y (T - u) * (R_f (T - u))⁻¹)
    let S_src := fun u ↦
      R_f (T - u) * (A₁ (T - u))ᵀ * (Q_X (T - u))⁻¹ * A₁ (T - u) * R_f (T - u)
    (∀ u ∈ Icc 0 (T - t₀), (S_src u).PosSemidef) ∧ (∀ u ∈ Icc 0 (T - t₀), ∀ i j,
      HasDerivWithinAt (fun r ↦ (R_f (T - r) - R_s (T - r)) i j)
        ((M u * (R_f (T - u) - R_s (T - u)) +
          (R_f (T - u) - R_s (T - u)) * (M u)ᵀ + S_src u) i j)
        (Icc 0 (T - t₀)) u) := by
  intro M S_src
  have hφ_maps : Set.MapsTo (fun u : ℝ ↦ T - u) (Icc 0 (T - t₀)) (Icc t₀ T) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hT_mem := hφ_maps hu
    rw [show S_src u = R_f (T - u) * ((A₁ (T - u))ᵀ * (Q_X (T - u))⁻¹ * A₁ (T - u)) *
        (R_f (T - u))ᵀ by
      simp only [S_src, (hRf_pd _ hT_mem).isHermitian.isSymm.eq, Matrix.mul_assoc]]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_obsGram' (A₁ := A₁ (T - u)) (hQX_pd _ hT_mem)).mul_mul_conjTranspose_same
        (R_f (T - u))
  · have hrev_f := hasDerivWithinAt_timeRev.mp
      fun t ht' ↦ hasDerivWithinAt_toEuclideanCLM_iff.mpr ((isCGNSFilterRiccatiOn_iff.mp hRf) t ht')
    have hrev_s := hasDerivWithinAt_timeRev.mp
      fun t ht' ↦ hasDerivWithinAt_toEuclideanCLM_iff.mpr (hRs t ht')
    intro u hu i j
    have hf' : HasDerivWithinAt (fun r ↦ toCLM (R_f (T - r)))
        (toCLM (-(cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y (T - u) (R_f (T - u)))))
        (Icc 0 (T - t₀)) u := by
      simpa only [map_neg] using hrev_f u hu
    have hs' : HasDerivWithinAt (fun r ↦ toCLM (R_s (T - r)))
        (toCLM (-(cgnsSmootherCovRHS a₁ Q_Y R_f (T - u) (R_s (T - u)))))
        (Icc 0 (T - t₀)) u := by
      simpa only [map_neg] using hrev_s u hu
    refine ((hasDerivWithinAt_toEuclideanCLM_iff.mp hf' i j).sub
      (hasDerivWithinAt_toEuclideanCLM_iff.mp hs' i j)).congr_deriv ?_
    have hT_mem := hφ_maps hu
    have hRdet : IsUnit (R_f (T - u)).det :=
      isUnit_iff_ne_zero.mpr (hRf_pd _ hT_mem).det_pos.ne'
    have hQ_mul_inv : Q_Y (T - u) * (R_f (T - u))⁻¹ * R_f (T - u) = Q_Y (T - u) := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRdet, Matrix.mul_one]
    have hR_mul_invQ : R_f (T - u) * ((R_f (T - u))⁻¹ * Q_Y (T - u)) = Q_Y (T - u) := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
    have hAlg : -(cgnsFilterRiccatiRHS A₁ Q_X a₁ Q_Y (T - u) (R_f (T - u))) -
        -(cgnsSmootherCovRHS a₁ Q_Y R_f (T - u) (R_s (T - u))) =
        M u * (R_f (T - u) - R_s (T - u)) + (R_f (T - u) - R_s (T - u)) * (M u)ᵀ + S_src u := by
      simp only [M, S_src, cgnsFilterRiccatiRHS_def, cgnsSmootherCovRHS_def, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul,
        (hQY_psd _ hT_mem).isHermitian.isSymm.eq, (hRf_pd _ hT_mem).inv.isHermitian.isSymm.eq,
        hQ_mul_inv, hR_mul_invQ]
      ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
    simpa only [← Matrix.sub_apply] using congrArg (fun Z ↦ Z i j) hAlg

/-- **Fundamental Smoother-vs-Filter Loewner Covariance Dominance**: $0 \prec R_s(t) \preceq R_f(t)$
on $[t_0, T]$ when $R_s(T) = R_f(T)$. -/
theorem posSemidef_sub_of_isCGNSSmootherCovOn [Fintype ιX] [DecidableEq ιX] [DecidableEq ιY]
    {t₀ T : ℝ} {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} (hA₁ : ContinuousOn A₁ (Icc t₀ T))
    (hQX : ContinuousOn Q_X (Icc t₀ T)) (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hQX_pd : ∀ t ∈ Icc t₀ T, (Q_X t).PosDef)
    (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef)
    (hRf : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R_f (Icc t₀ T)) (hRf0 : (R_f t₀).PosDef)
    (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T)) (hTerm : R_s T = R_f T) :
    ∀ t ∈ Icc t₀ T, (R_f t - R_s t).PosSemidef := by
  by_cases ht : t₀ ≤ T
  · have hRf_pd := posDef_of_isCGNSFilterRiccatiOn hA₁ hQX ha₁ hQX_pd hQY_psd hRf hRf0
    have hM_cont := (continuousOn_smootherDriftCoeff ha₁ hQY hRf.continuousOn
      fun t ht' ↦ (hRf_pd t ht').det_pos.ne').neg
    obtain ⟨hS_psd, hDiff_rev⟩ := diff_lyapunov_deriv_rev hQX_pd hQY_psd hRf_pd hRf hRs
    obtain ⟨_, _, _, _, _, hpsd, _⟩ := exists_lyapunovCongruence_Icc (sub_nonneg.mpr ht) hM_cont
      hS_psd hDiff_rev (by simp only [sub_zero, hTerm, sub_self]; exact Matrix.PosSemidef.zero)
    exact fun t ht' ↦ by
      simpa only [sub_sub_cancel] using hpsd (T - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  · exact fun _ ht' ↦ False.elim (ht (ht'.1.trans ht'.2))

private lemma congruence_inner_eq_zero_of_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {V W Z : H →L[ℝ] H}
    (hV : IsUnit V) (hW : W = Ring.inverse V)
    (hD : (0 : H →L[ℝ] H) = V ∘L Z ∘L V.adjoint) (x : H) : ⟪x, Z x⟫ = 0 := by
  have hVinv : W ∘L V = 1 := hW ▸ Ring.inverse_mul_cancel V hV
  have hVinv_adj : V.adjoint ∘L W.adjoint = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp]; change (W ∘L V).adjoint = 1
    rw [hVinv, ContinuousLinearMap.adjoint_one]
  have hZ : Z = 0 := by
    ext y; have h1 : V.adjoint (W.adjoint y) = y := DFunLike.congr_fun hVinv_adj y
    have h2 : W (V (Z (V.adjoint (W.adjoint y)))) = Z (V.adjoint (W.adjoint y)) :=
      DFunLike.congr_fun hVinv (Z (V.adjoint (W.adjoint y)))
    have h3 : (0 : H) = V (Z (V.adjoint (W.adjoint y))) := DFunLike.congr_fun hD (W.adjoint y)
    conv_lhs => rw [← h1]
    rw [← h2, ← h3, map_zero]; rfl
  simp [hZ]

/-- **Strict variance reduction under nontrivial observation**: if $A_1(s) \neq 0$ at some
$s \in (t, T)$, then $0 < \mathrm{tr}(R_f(t) - R_s(t))$ (so $R_s(t) \neq R_f(t)$). -/
theorem trace_sub_pos_of_isCGNSSmootherCovOn [Fintype ιX] [DecidableEq ιX] [DecidableEq ιY]
    {t₀ T : ℝ} {A₁ : ℝ → Matrix ιX ιY ℝ} {Q_X : ℝ → Matrix ιX ιX ℝ}
    {a₁ Q_Y R_f R_s : ℝ → Matrix ιY ιY ℝ} (hA₁ : ContinuousOn A₁ (Icc t₀ T))
    (hQX : ContinuousOn Q_X (Icc t₀ T)) (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hQX_pd : ∀ t ∈ Icc t₀ T, (Q_X t).PosDef)
    (hQY_psd : ∀ t ∈ Icc t₀ T, (Q_Y t).PosSemidef)
    (hRf : IsCGNSFilterRiccatiOn A₁ Q_X a₁ Q_Y R_f (Icc t₀ T)) (hRf0 : (R_f t₀).PosDef)
    (hRs : IsCGNSSmootherCovOn a₁ Q_Y R_f R_s (Icc t₀ T)) (hTerm : R_s T = R_f T)
    {t s : ℝ} (ht : t ∈ Icc t₀ T) (hs : s ∈ Ioo t T) (hA₁s : A₁ s ≠ 0) :
    0 < (R_f t - R_s t).trace := by
  have hs_mem : s ∈ Icc t₀ T := ⟨ht.1.trans hs.1.le, hs.2.le⟩
  have hDiff_psd :=
    posSemidef_sub_of_isCGNSSmootherCovOn hA₁ hQX ha₁ hQY hQX_pd hQY_psd hRf hRf0 hRs hTerm
  by_contra! hle
  have hEq_t : R_f t = R_s t := sub_eq_zero.mp
    ((hDiff_psd t ht).trace_eq_zero_iff.mp (le_antisymm hle (hDiff_psd t ht).trace_nonneg))
  have hRf_pd := posDef_of_isCGNSFilterRiccatiOn hA₁ hQX ha₁ hQX_pd hQY_psd hRf hRf0
  have hM_cont := (continuousOn_smootherDriftCoeff ha₁ hQY hRf.continuousOn
    fun u hu ↦ (hRf_pd u hu).det_pos.ne').neg
  obtain ⟨hS_psd, hDiff_rev⟩ := diff_lyapunov_deriv_rev hQX_pd hQY_psd hRf_pd hRf hRs
  have htT : 0 ≤ T - t₀ := sub_nonneg.mpr (ht.1.trans ht.2)
  obtain ⟨V, W, Z, hVW, hZ_deriv, _, _⟩ := exists_lyapunovCongruence_Icc htT hM_cont hS_psd
    hDiff_rev (by simp only [sub_zero, hTerm, sub_self]; exact Matrix.PosSemidef.zero)
  have hA₁s_vec : ∃ v₀ : ιY → ℝ, A₁ s *ᵥ v₀ ≠ 0 := by
    by_contra! hzero; apply hA₁s; ext i j
    simpa [Matrix.mulVec_single] using congrFun (hzero (Pi.single j 1)) i
  obtain ⟨v₀, hv₀⟩ := hA₁s_vec; let u₀ : ℝ := T - s
  have hu₀ : u₀ ∈ interior (Icc 0 (T - t₀)) := by
    rw [interior_Icc]; exact ⟨by linarith [hs.2], by linarith [hs.1, ht.1]⟩
  have hS_pos_at : ∃ x : EuclideanSpace ℝ ιY, 0 < ⟪x, (W u₀ ∘L toCLM (R_f (T - u₀) *
      (A₁ (T - u₀))ᵀ * (Q_X (T - u₀))⁻¹ * A₁ (T - u₀) * R_f (T - u₀)) ∘L
        (W u₀).adjoint) x⟫ := by
    have hRs_pd : (R_f s).PosDef := hRf_pd s hs_mem
    let y_e : EuclideanSpace ℝ ιY := toCLM (R_f s)⁻¹ (WithLp.toLp 2 v₀)
    let x : EuclideanSpace ℝ ιY := (V u₀).adjoint y_e; have hVW_u₀ := hVW u₀ (interior_subset hu₀)
    have hWadj_x : (W u₀).adjoint x = y_e := by
      have hVWadj : (W u₀).adjoint ∘L (V u₀).adjoint = 1 := by
        rw [← ContinuousLinearMap.adjoint_comp, hVW_u₀.2.1]
        change (V u₀ * Ring.inverse (V u₀)).adjoint = 1
        rw [Ring.mul_inverse_cancel (V u₀) hVW_u₀.1, ContinuousLinearMap.adjoint_one]
      exact DFunLike.congr_fun hVWadj y_e
    have hRf_ye : toCLM (R_f s) y_e = WithLp.toLp 2 v₀ := by
      ext i; simp [y_e, toCLM, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRs_pd.det_pos.ne')]
    refine ⟨x, ?_⟩
    have hinner : ⟪x, (W u₀ ∘L toCLM (R_f (T - u₀) * (A₁ (T - u₀))ᵀ * (Q_X (T - u₀))⁻¹ *
        A₁ (T - u₀) * R_f (T - u₀)) ∘L (W u₀).adjoint) x⟫ =
        (A₁ s *ᵥ v₀) ⬝ᵥ ((Q_X s)⁻¹ *ᵥ (A₁ s *ᵥ v₀)) := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.adjoint_inner_left, hWadj_x]
      have hS_eq : toCLM (R_f (T - u₀) * (A₁ (T - u₀))ᵀ * (Q_X (T - u₀))⁻¹ *
          A₁ (T - u₀) * R_f (T - u₀)) y_e =
          toCLM (R_f s * ((A₁ s)ᵀ * (Q_X s)⁻¹ * A₁ s)) (WithLp.toLp 2 v₀) := by
        have hu0_eq : T - u₀ = s := sub_sub_cancel T s
        rw [hu0_eq, show R_f s * (A₁ s)ᵀ * (Q_X s)⁻¹ * A₁ s * R_f s =
          (R_f s * ((A₁ s)ᵀ * (Q_X s)⁻¹ * A₁ s)) * R_f s by simp only [Matrix.mul_assoc]]
        dsimp only [toCLM]
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hRf_ye]
      rw [hS_eq, toCLM, Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
      change y_e.ofLp ⬝ᵥ ((R_f s * ((A₁ s)ᵀ * (Q_X s)⁻¹ * A₁ s)) *ᵥ v₀) = _
      have hy_rf : R_f s *ᵥ y_e.ofLp = v₀ := by
        simpa only [toCLM, Matrix.ofLp_toEuclideanCLM] using congrArg WithLp.ofLp hRf_ye
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hRs_pd.isHermitian.isSymm.eq, hy_rf]
      rw [Matrix.dotProduct_mulVec, Matrix.mul_assoc ((A₁ s)ᵀ), ← Matrix.vecMul_vecMul,
        Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    rw [hinner]; simpa only [star_trivial] using (hQX_pd s hs_mem).inv.dotProduct_mulVec_pos hv₀
  obtain ⟨x, hx_pos⟩ := hS_pos_at; let g := fun u ↦ ⟪x, Z u x⟫
  let g' := fun u ↦ ⟪x, (W u ∘L toCLM (R_f (T - u) * (A₁ (T - u))ᵀ * (Q_X (T - u))⁻¹ *
    A₁ (T - u) * R_f (T - u)) ∘L (W u).adjoint) x⟫
  have hg_deriv : ∀ u ∈ Icc 0 (T - t₀), HasDerivWithinAt g (g' u) (Icc 0 (T - t₀)) u :=
    fun u hu ↦ hasDerivWithinAt_clm_inner_self (hZ_deriv u hu) x
  have hg_mono : MonotoneOn g (Icc 0 (T - t₀)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (T - t₀)) hg_deriv fun u hu ↦ by
      have hSnn : (0 : EuclideanSpace ℝ ιY →L[ℝ] EuclideanSpace ℝ ιY) ≤ toCLM (R_f (T - u) *
          (A₁ (T - u))ᵀ * (Q_X (T - u))⁻¹ * A₁ (T - u) * R_f (T - u)) :=
        (nonneg_toEuclideanCLM_iff_posSemidef _).mpr (hS_psd u (interior_subset hu))
      simp only [g', ContinuousLinearMap.comp_apply]; rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hSnn).inner_nonneg_right _
  have hTt_mem : T - t ∈ Icc 0 (T - t₀) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg0 : g 0 = 0 := congruence_inner_eq_zero_of_zero (hVW 0 ⟨le_rfl, htT⟩).1
    (hVW 0 ⟨le_rfl, htT⟩).2.1 (by
      rw [← (hVW 0 ⟨le_rfl, htT⟩).2.2, show R_f (T - 0) - R_s (T - 0) = 0 by simp [hTerm]]
      symm; exact map_zero _) x
  have hgT : g (T - t) = 0 := congruence_inner_eq_zero_of_zero (hVW (T - t) hTt_mem).1
    (hVW (T - t) hTt_mem).2.1 (by
      rw [← (hVW (T - t) hTt_mem).2.2, show R_f (T - (T - t)) - R_s (T - (T - t)) = 0 by
        simp [hEq_t]]
      symm; exact map_zero _) x
  have hg_const : ∀ u ∈ Icc 0 (T - t), g u = 0 := fun u hu ↦
    le_antisymm (hgT ▸ hg_mono ⟨hu.1, hu.2.trans hTt_mem.2⟩ hTt_mem hu.2)
      (hg0 ▸ hg_mono ⟨le_rfl, htT⟩ ⟨hu.1, hu.2.trans hTt_mem.2⟩ hu.1)
  have hu₀_sub : u₀ ∈ interior (Icc 0 (T - t)) := by
    rw [interior_Icc]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg'_u0 : g' u₀ = 0 :=
    (((hg_deriv u₀ (interior_subset hu₀)).mono interior_subset).hasDerivAt
      (isOpen_interior.mem_nhds hu₀) |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hu₀_sub)
        fun r hr ↦ (hg_const r (interior_subset hr)).symm)).unique (hasDerivAt_const u₀ 0)
  change g' u₀ = 0 at hg'_u0; change 0 < g' u₀ at hx_pos; linarith

/-- Exact equivalence between `IsCGNSSmootherMeanOn` on `[t₀, T]` and a forward-in-lag linear
ODE for $\widetilde{\mu}_s(\tau) = \mu_s(T - \tau)$ on `[0, T - t₀]`. -/
theorem isCGNSSmootherMeanOn_iff_timeReversed [DecidableEq ιY] {t₀ T : ℝ}
    {a₀ μ_f : ℝ → EuclideanSpace ℝ ιY} {a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ}
    {μ_s : ℝ → EuclideanSpace ℝ ιY} : IsCGNSSmootherMeanOn a₀ μ_f a₁ Q_Y R_f μ_s (Icc t₀ T) ↔
      ∀ τ ∈ Icc 0 (T - t₀), HasDerivWithinAt (fun u ↦ μ_s (T - u))
        ((-(a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹)).toEuclideanLin (μ_s (T - τ)) +
          ((Q_Y (T - τ) * (R_f (T - τ))⁻¹).toEuclideanLin (μ_f (T - τ)) - a₀ (T - τ)))
        (Icc 0 (T - t₀)) τ := by
  rw [IsCGNSSmootherMeanOn, hasDerivWithinAt_timeRev]; refine forall₂_congr fun τ _ ↦ ?_
  have hEq : -(cgnsSmootherMeanRHS a₀ μ_f a₁ Q_Y R_f (T - τ) (μ_s (T - τ))) =
      (-(a₁ (T - τ) + Q_Y (T - τ) * (R_f (T - τ))⁻¹)).toEuclideanLin (μ_s (T - τ)) +
        ((Q_Y (T - τ) * (R_f (T - τ))⁻¹).toEuclideanLin (μ_f (T - τ)) - a₀ (T - τ)) := by
    ext i; simp only [cgnsSmootherMeanRHS_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply,
      Matrix.toLpLin_apply, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]; ring
  rw [hEq]

/-- Uniqueness of continuous-time CGNS backward RTS smoother mean solutions on `[t₀, T]`. -/
theorem eqOn_Icc_of_isCGNSSmootherMeanOn [DecidableEq ιY] {t₀ T : ℝ}
    {a₀ μ_f : ℝ → EuclideanSpace ℝ ιY} {a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ}
    {μ_s₁ μ_s₂ : ℝ → EuclideanSpace ℝ ιY} (ha₁ : ContinuousOn a₁ (Icc t₀ T))
    (hQY : ContinuousOn Q_Y (Icc t₀ T)) (hRf : ContinuousOn R_f (Icc t₀ T))
    (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0)
    (h1 : IsCGNSSmootherMeanOn a₀ μ_f a₁ Q_Y R_f μ_s₁ (Icc t₀ T))
    (h2 : IsCGNSSmootherMeanOn a₀ μ_f a₁ Q_Y R_f μ_s₂ (Icc t₀ T)) (hT : μ_s₁ T = μ_s₂ T) :
    EqOn μ_s₁ μ_s₂ (Icc t₀ T) := by
  have hLin : ContinuousOn (fun u ↦ toCLM (-(a₁ (T - u) + Q_Y (T - u) * (R_f (T - u))⁻¹)))
      (Icc 0 (T - t₀)) :=
    continuousOn_toCLM_iff.mpr (continuousOn_smootherDriftCoeff ha₁ hQY hRf hRf_det).neg
  have heq := eqOn_Icc_of_hasDerivWithinAt_linearCLM hLin
    (by simpa only [toCLM, Matrix.toEuclideanCLM_apply] using
      isCGNSSmootherMeanOn_iff_timeReversed.mp h1)
    (by simpa only [toCLM, Matrix.toEuclideanCLM_apply] using
      isCGNSSmootherMeanOn_iff_timeReversed.mp h2)
    (by simp [hT])
  intro t ht
  have hmem : T - t ∈ Icc 0 (T - t₀) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [sub_sub_cancel] using heq hmem

/-- Existence of a continuously differentiable CGNS backward RTS smoother mean solution on
`[t₀, T]`. -/
theorem exists_isCGNSSmootherMeanOn_Icc [DecidableEq ιY] {t₀ T : ℝ} (ht : t₀ ≤ T)
    {a₀ μ_f : ℝ → EuclideanSpace ℝ ιY} {a₁ Q_Y R_f : ℝ → Matrix ιY ιY ℝ}
    (ha₀ : ContinuousOn a₀ (Icc t₀ T)) (hμf : ContinuousOn μ_f (Icc t₀ T))
    (ha₁ : ContinuousOn a₁ (Icc t₀ T)) (hQY : ContinuousOn Q_Y (Icc t₀ T))
    (hRf : ContinuousOn R_f (Icc t₀ T)) (hRf_det : ∀ t ∈ Icc t₀ T, (R_f t).det ≠ 0)
    (μ_T : EuclideanSpace ℝ ιY) : ∃ μ_s : ℝ → EuclideanSpace ℝ ιY, μ_s T = μ_T ∧
      IsCGNSSmootherMeanOn a₀ μ_f a₁ Q_Y R_f μ_s (Icc t₀ T) := by
  have hφ_cont : Continuous (fun u : ℝ ↦ T - u) := continuous_const.sub continuous_id
  have hφ_maps : Set.MapsTo (fun u : ℝ ↦ T - u) (Icc 0 (T - t₀)) (Icc t₀ T) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hLin : ContinuousOn (fun u ↦ toCLM (-(a₁ (T - u) + Q_Y (T - u) * (R_f (T - u))⁻¹)))
      (Icc 0 (T - t₀)) :=
    continuousOn_toCLM_iff.mpr (continuousOn_smootherDriftCoeff ha₁ hQY hRf hRf_det).neg
  have hK_clm : ContinuousOn (fun u ↦ toCLM (Q_Y (T - u) * (R_f (T - u))⁻¹)) (Icc 0 (T - t₀)) :=
    continuousOn_toCLM_iff.mpr ((continuous_fst.matrix_mul continuous_snd).comp_continuousOn
      ((hQY.comp hφ_cont.continuousOn hφ_maps).prodMk
        ((continuousOn_matrix_inv hRf hRf_det).comp hφ_cont.continuousOn hφ_maps)))
  have hDrift : ContinuousOn
      (fun u ↦ toCLM (Q_Y (T - u) * (R_f (T - u))⁻¹) (μ_f (T - u)) - a₀ (T - u))
      (Icc 0 (T - t₀)) :=
    (hK_clm.clm_apply (fun u hu ↦ (hμf.comp hφ_cont.continuousOn hφ_maps) u hu)).sub
      (ha₀.comp hφ_cont.continuousOn hφ_maps)
  obtain ⟨y, hy0, hy⟩ := exists_hasDerivWithinAt_linearCLM_Icc (sub_nonneg.mpr ht) hLin hDrift μ_T
  refine ⟨fun t ↦ y (T - t), by simp [hy0], isCGNSSmootherMeanOn_iff_timeReversed.mpr fun τ hτ ↦ ?_⟩
  simpa only [toCLM, Matrix.toEuclideanCLM_apply, sub_sub_cancel] using hy τ hτ

end BackwardSmoother

/-! ### 2. First-Order Discrete-to-Continuous Correspondence with `FilterStep` -/

section DiscreteToContinuous

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

private lemma inv_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {h : ℝ} (hh : h ≠ 0) {M : Matrix n n ℝ} (hM : IsUnit M.det) : (h • M)⁻¹ = h⁻¹ • M⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hh, one_smul,
      Matrix.mul_nonsing_inv _ hM]

private lemma hasDerivAt_mul_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun h ↦ h * f h) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0); simp [slope_def_field, hh]

private lemma hasDerivAt_matrix_mul_zero {n : Type*} [Fintype n]
    {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ}
    (hA : ∀ p q, HasDerivAt (fun h ↦ A h p q) (A' p q) 0)
    (hB : ∀ p q, HasDerivAt (fun h ↦ B h p q) (B' p q) 0) :
    ∀ p q, HasDerivAt (fun h ↦ (A h * B h) p q) ((A' * B 0 + A 0 * B') p q) 0 := fun p q ↦ by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact (HasDerivAt.fun_sum fun k _ ↦ (hA p k).mul (hB k q)).congr_deriv
    (Finset.sum_congr rfl fun k _ ↦ by ring)

private lemma hasDerivAt_matrix_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℝ} {F' : Matrix n n ℝ} {t₀ : ℝ}
    (hF : ∀ i j, HasDerivAt (fun t ↦ F t i j) (F' i j) t₀) (hdet : (F t₀).det ≠ 0) :
    ∀ i j, HasDerivAt (fun t ↦ (F t)⁻¹ i j) ((-( (F t₀)⁻¹ * F' * (F t₀)⁻¹ )) i j) t₀ := by
  let mkUnit (A : Matrix n n ℝ) (hA : A.det ≠ 0) :
      (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)ˣ :=
    ⟨toCLM A, toCLM A⁻¹,
      by rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), map_one],
      by rw [← map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), map_one]⟩
  have hF_clm : HasDerivAt (fun t ↦ toCLM (F t)) (toCLM F') t₀ := by
    rw [← hasDerivWithinAt_univ, hasDerivWithinAt_toEuclideanCLM_iff]
    exact fun i j ↦ (hF i j).hasDerivWithinAt
  have hF_cont : ContinuousAt F t₀ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hF i j).continuousAt
  have hev : (fun t ↦ Ring.inverse (toCLM (F t))) =ᶠ[𝓝 t₀] fun t ↦ toCLM (F t)⁻¹ := by
    filter_upwards [(continuous_id.matrix_det.continuousAt.comp hF_cont).eventually_ne hdet]
      with t ht
    simpa [mkUnit] using Ring.inverse_unit (mkUnit (F t) ht)
  have hclm_deriv :
      HasDerivWithinAt (fun t ↦ toCLM (F t)⁻¹) (toCLM (-((F t₀)⁻¹ * F' * (F t₀)⁻¹))) univ t₀ := by
    have hd := ((hasFDerivAt_ringInverse (mkUnit (F t₀) hdet)).comp_hasDerivAt t₀
      hF_clm).congr_of_eventuallyEq hev.symm
    rw [← hasDerivWithinAt_univ] at hd; refine hd.congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, mkUnit, Units.inv_mk,
      map_neg, map_mul, ContinuousLinearMap.mul_def]
  rw [hasDerivWithinAt_toEuclideanCLM_iff] at hclm_deriv
  exact fun i j ↦ (hclm_deriv i j).hasDerivAt Filter.univ_mem

private lemma hasDerivAt_linearEuler_gram (a₁ Q_Y R : Matrix ιY ιY ℝ) :
    (∀ p q, HasDerivAt (fun h : ℝ ↦ ((1 : Matrix ιY ιY ℝ) + h • a₁) p q) (a₁ p q) 0) ∧
    (∀ p q, HasDerivAt (fun h : ℝ ↦ (((1 : Matrix ιY ιY ℝ) + h • a₁) * R *
        ((1 : Matrix ιY ιY ℝ) + h • a₁)ᵀ + h • Q_Y) p q) ((a₁ * R + R * a₁ᵀ + Q_Y) p q) 0) := by
  let a₁h : ℝ → Matrix ιY ιY ℝ := fun h ↦ 1 + h • a₁
  have ha₁h_d : ∀ p q, HasDerivAt (fun h : ℝ ↦ a₁h h p q) (a₁ p q) 0 := fun p q ↦ by
    simpa only [a₁h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (a₁ p q)).const_add ((1 : Matrix ιY ιY ℝ) p q)
  have ha₁h0 : a₁h 0 = 1 := by simp [a₁h]
  have h1 : ∀ p q, HasDerivAt (fun h ↦ (a₁h h * R) p q) ((a₁ * R) p q) 0 := fun p q ↦ by
    simpa only [Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul_zero ha₁h_d
      (B' := (0 : Matrix ιY ιY ℝ)) (fun a b ↦ hasDerivAt_const (0 : ℝ) (R a b)) p q
  have hprod : ∀ p q, HasDerivAt (fun h ↦ (a₁h h * R * (a₁h h)ᵀ) p q) ((a₁ * R + R * a₁ᵀ) p q) 0 :=
    fun p q ↦ by
      have hT : ∀ a b, HasDerivAt (fun h ↦ (a₁h h)ᵀ a b) (a₁ᵀ a b) 0 := fun a b ↦ ha₁h_d b a
      simpa only [ha₁h0, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using
        hasDerivAt_matrix_mul_zero h1 hT p q
  refine ⟨ha₁h_d, fun p q ↦ ?_⟩
  have h2 : HasDerivAt (fun h : ℝ ↦ (h • Q_Y) p q) (Q_Y p q) 0 := by
    simpa only [Matrix.smul_apply, smul_eq_mul, one_mul] using
      (hasDerivAt_id' (0 : ℝ)).mul_const (Q_Y p q)
  exact ((hprod p q).add h2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)

/-- **Discrete-to-continuous filter Riccati limit** at step size `h = 0`. -/
theorem hasDerivAt_cgnsStepFilterCov_zero (A₁ : Matrix ιX ιY ℝ) {Q_X : Matrix ιX ιX ℝ}
    (hQX : Q_X.PosDef) (a₁ Q_Y R : Matrix ιY ιY ℝ) (i j : ιY) :
    HasDerivAt (fun h : ℝ ↦ cgnsStepFilterCov (h • A₁) (h • Q_X) (1 + h • a₁) (h • Q_Y) R i j)
      (cgnsFilterRiccatiRHS (fun _ ↦ A₁) (fun _ ↦ Q_X) (fun _ ↦ a₁) (fun _ ↦ Q_Y) 0 R i j) 0 := by
  let a₁h : ℝ → Matrix ιY ιY ℝ := fun h ↦ 1 + h • a₁
  let Mh : ℝ → Matrix ιX ιX ℝ := fun h ↦ Q_X + h • (A₁ * R * A₁ᵀ)
  let g : ℝ → Matrix ιY ιY ℝ := fun h ↦
    a₁h h * R * (a₁h h)ᵀ + h • Q_Y - h • (a₁h h * R * A₁ᵀ * (Mh h)⁻¹ * A₁ * R * (a₁h h)ᵀ)
  have hev : (fun h : ℝ ↦
      cgnsStepFilterCov (h • A₁) (h • Q_X) (1 + h • a₁) (h • Q_Y) R i j) =ᶠ[𝓝 0]
      fun h ↦ g h i j := by
    have hMh_cont : Continuous Mh := continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(continuous_id.matrix_det.comp hMh_cont).continuousAt.eventually_ne
      (by simpa [Mh] using hQX.det_pos.ne')] with h hdet
    change (Mh h).det ≠ 0 at hdet; by_cases hh : h = 0
    · subst hh; rw [cgnsStepFilterCov_def]; simp [g, a₁h, cgnsStepFilterGain_def]
    · have hS_eq : (h • A₁) * R * (h • A₁)ᵀ + h • Q_X = h • Mh h := by
        simp only [Mh, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
        ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hK_eq : cgnsStepFilterGain (h • A₁) (h • Q_X) (1 + h • a₁) R =
          a₁h h * R * A₁ᵀ * (Mh h)⁻¹ := by
        rw [cgnsStepFilterGain_def, cgnsStepInnovCov_def, hS_eq,
          inv_smul_matrix hh (isUnit_iff_ne_zero.mpr hdet)]
        simp only [a₁h, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          inv_mul_cancel₀ hh, one_smul]
      rw [cgnsStepFilterCov_def, hK_eq]
      simp only [g, a₁h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have ha_cont : ContinuousAt a₁h 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hMh_inv_cont : ContinuousAt (fun h ↦ (Mh h)⁻¹) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.matrix_inv
      (by simpa [Mh] using hQX.det_pos.ne')
  have hQuad_cont :
      ContinuousAt (fun h ↦ (a₁h h * R * A₁ᵀ * (Mh h)⁻¹ * A₁ * R * (a₁h h)ᵀ) i j) 0 :=
    (continuous_apply_apply i j).continuousAt.comp <|
      (continuous_fst.matrix_mul continuous_snd).continuousAt.comp <|
      ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp <|
        ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp <|
        ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp <|
        ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp <|
        ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
          (ha_cont.prodMk continuousAt_const)).prodMk continuousAt_const).prodMk
          hMh_inv_cont).prodMk continuousAt_const).prodMk continuousAt_const).prodMk
        (continuous_id.matrix_transpose.continuousAt.comp ha_cont)
  rw [cgnsFilterRiccatiRHS_def]
  exact ((hasDerivAt_linearEuler_gram a₁ Q_Y R).2 i j).sub <|
    (hasDerivAt_mul_continuousAt_zero hQuad_cont).congr_deriv (by simp [a₁h, Mh])

/-- **Discrete-to-continuous RTS smoother gain derivative** at `h = 0`. -/
theorem hasDerivAt_cgnsStepSmootherGain_zero (a₁ Q_Y : Matrix ιY ιY ℝ) {R : Matrix ιY ιY ℝ}
    (hR : R.PosDef) (i j : ιY) :
    HasDerivAt (fun h : ℝ ↦ cgnsStepSmootherGain (1 + h • a₁) (h • Q_Y) R i j)
      (-(a₁ + Q_Y * R⁻¹) i j) 0 := by
  simp only [cgnsStepSmootherGain_apply]
  let a₁h : ℝ → Matrix ιY ιY ℝ := fun h ↦ 1 + h • a₁
  let F : ℝ → Matrix ιY ιY ℝ := fun h ↦ a₁h h * R * (a₁h h)ᵀ + h • Q_Y
  obtain ⟨ha₁h_d, hF_d⟩ := hasDerivAt_linearEuler_gram a₁ Q_Y R
  have hF0 : F 0 = R := by simp [F, a₁h]
  have hFinv_d :=
    hasDerivAt_matrix_inv_of_isUnit hF_d (show (F 0).det ≠ 0 by rw [hF0]; exact hR.det_pos.ne')
  have hL_d : ∀ p q, HasDerivAt (fun h : ℝ ↦ (R * (a₁h h)ᵀ) p q) ((R * a₁ᵀ) p q) 0 := fun p q ↦ by
    have hT : ∀ a b, HasDerivAt (fun h ↦ (a₁h h)ᵀ a b) (a₁ᵀ a b) 0 := fun a b ↦ ha₁h_d b a
    simpa only [Matrix.zero_mul, zero_add] using hasDerivAt_matrix_mul_zero
      (A' := (0 : Matrix ιY ιY ℝ)) (fun a b ↦ hasDerivAt_const (0 : ℝ) (R a b)) hT p q
  have hG_d := hasDerivAt_matrix_mul_zero hL_d hFinv_d i j
  have hF0' : ((1 + (0 : ℝ) • a₁) * R * (1 + (0 : ℝ) • a₁)ᵀ + (0 : ℝ) • Q_Y) = R := by simp
  have hG0 : R * (a₁h 0)ᵀ = R := by simp [a₁h]
  rw [hF0', hG0] at hG_d; refine hG_d.congr_deriv ?_
  have hRdet : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hAlg : (R * a₁ᵀ) * R⁻¹ + R * (-(R⁻¹ * (a₁ * R + R * a₁ᵀ + Q_Y) * R⁻¹)) =
      -(a₁ + Q_Y * R⁻¹) := by
    simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hRdet, Matrix.mul_one, ← Matrix.mul_assoc R R⁻¹ a₁,
      Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul, ← Matrix.mul_assoc R R⁻¹ (R * (a₁ᵀ * R⁻¹)),
      Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul, ← Matrix.mul_assoc R R⁻¹ (Q_Y * R⁻¹),
      Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
    abel_nf
  exact congrArg (fun M : Matrix ιY ιY ℝ ↦ M i j) hAlg

/-- **Discrete-to-continuous RTS smoother covariance equation** at `h = 0`. -/
theorem hasDerivAt_cgnsStepSmootherCov_add_zero (a₁ : Matrix ιY ιY ℝ) {Q_Y R : Matrix ιY ιY ℝ}
    (hQY : Q_Y.PosSemidef) (hR : R.PosDef) {R_s : ℝ → Matrix ιY ιY ℝ} {R_s' : Matrix ιY ιY ℝ}
    (hRs' : ∀ p q, HasDerivAt (fun h ↦ R_s h p q) (R_s' p q) 0) (i j : ιY) :
    HasDerivAt (fun h : ℝ ↦ (cgnsStepSmootherCov (1 + h • a₁) (h • Q_Y) R +
        cgnsStepSmootherGain (1 + h • a₁) (h • Q_Y) R * R_s h *
          (cgnsStepSmootherGain (1 + h • a₁) (h • Q_Y) R)ᵀ) i j)
      ((R_s' - cgnsSmootherCovRHS (fun _ ↦ a₁) (fun _ ↦ Q_Y) (fun _ ↦ R) 0 (R_s 0)) i j) 0 := by
  let a₁h : ℝ → Matrix ιY ιY ℝ := fun h ↦ 1 + h • a₁
  let F : ℝ → Matrix ιY ιY ℝ := fun h ↦ a₁h h * R * (a₁h h)ᵀ + h • Q_Y
  let K : ℝ → Matrix ιY ιY ℝ := fun h ↦ cgnsStepSmootherGain (a₁h h) (h • Q_Y) R
  have ha₁h_cont : Continuous a₁h := continuous_const.add (continuous_id.smul continuous_const)
  have hF_cont : Continuous F := ((ha₁h_cont.matrix_mul continuous_const).matrix_mul
    (continuous_id.matrix_transpose.comp ha₁h_cont)).add (continuous_id.smul continuous_const)
  have hev : (fun h ↦ (cgnsStepSmootherCov (1 + h • a₁) (h • Q_Y) R +
      K h * R_s h * (K h)ᵀ) i j) =ᶠ[𝓝 0] fun h ↦ (R + K h * (R_s h - F h) * (K h)ᵀ) i j := by
    filter_upwards [(continuous_id.matrix_det.comp hF_cont).continuousAt.eventually_ne
      (by simpa [F, a₁h] using hR.det_pos.ne')] with h hdet
    change (F h).det ≠ 0 at hdet
    exact congrArg (fun M ↦ M i j) (cgnsStepSmootherCov_add_congr (a₁h h) (R_s h)
      hR.isHermitian.isSymm (hQY.isHermitian.isSymm.smul h)
      (Matrix.isUnit_iff_isUnit_det (F h) |>.mpr (isUnit_iff_ne_zero.mpr hdet)))
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hK_d := hasDerivAt_cgnsStepSmootherGain_zero a₁ Q_Y hR
  have hDiff_d : ∀ p q,
      HasDerivAt (fun h ↦ (R_s h - F h) p q) ((R_s' - (a₁ * R + R * a₁ᵀ + Q_Y)) p q) 0 :=
    fun p q ↦ (hRs' p q).sub ((hasDerivAt_linearEuler_gram a₁ Q_Y R).2 p q)
  have hRdet : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hK0 : K 0 = 1 := by simp [K, a₁h, cgnsStepSmootherGain_def, Matrix.mul_nonsing_inv _ hRdet]
  have hF0 : F 0 = R := by simp [F, a₁h]
  have hKD_d := hasDerivAt_matrix_mul_zero (A' := -(a₁ + Q_Y * R⁻¹)) hK_d hDiff_d
  have hKT_d : ∀ p q, HasDerivAt (fun h ↦ (K h)ᵀ p q) ((-(a₁ + Q_Y * R⁻¹))ᵀ p q) 0 :=
    fun p q ↦ hK_d q p
  have hKDK_d := hasDerivAt_matrix_mul_zero hKD_d hKT_d i j
  refine ((hasDerivAt_const (0 : ℝ) (R i j)).add hKDK_d).congr_deriv ?_
  have hK0' : cgnsStepSmootherGain (1 + (0 : ℝ) • a₁) ((0 : ℝ) • Q_Y) R = 1 := by
    simpa [K, a₁h] using hK0
  change (0 + ((-(a₁ + Q_Y * R⁻¹) * (R_s 0 - F 0) +
    cgnsStepSmootherGain (1 + (0 : ℝ) • a₁) ((0 : ℝ) • Q_Y) R *
      (R_s' - (a₁ * R + R * a₁ᵀ + Q_Y))) * (K 0)ᵀ +
    (cgnsStepSmootherGain (1 + (0 : ℝ) • a₁) ((0 : ℝ) • Q_Y) R * (R_s 0 - F 0)) *
      (-(a₁ + Q_Y * R⁻¹))ᵀ)) i j = _
  rw [hK0, hK0', hF0]
  have hAlg : 0 + ((-(a₁ + Q_Y * R⁻¹) * (R_s 0 - R) +
      1 * (R_s' - (a₁ * R + R * a₁ᵀ + Q_Y))) * (1 : Matrix ιY ιY ℝ)ᵀ +
      (1 * (R_s 0 - R)) * (-(a₁ + Q_Y * R⁻¹))ᵀ) =
      R_s' - cgnsSmootherCovRHS (fun _ ↦ a₁) (fun _ ↦ Q_Y) (fun _ ↦ R) 0 (R_s 0) := by
    simp only [zero_add, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      cgnsSmootherCovRHS_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg,
      Matrix.transpose_add, Matrix.transpose_mul, hQY.isHermitian.isSymm.eq,
      hR.inv.isHermitian.isSymm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRdet]
    rw [← Matrix.mul_assoc R R⁻¹ Q_Y, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]; ring
  exact congrArg (fun M : Matrix ιY ιY ℝ ↦ M i j) hAlg

end DiscreteToContinuous

/-! ### 3. Concrete Nontrivial $2 \times 2$ Witness -/

section ConcreteWitness

private lemma posDef_witnessQY :
    (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
      x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue]
    norm_num; ring
  rw [hquad]; rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

/-- Concrete nontrivial $2 \times 2$ coupled non-diagonal continuous-time CGNS witness on
`[0, 1]`. -/
private theorem exists_cgnsContinuousRiccati_witness_fin_two :
    ∃ (R_f R_s : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (μ_f μ_s : ℝ → EuclideanSpace ℝ (Fin 2)),
      R_f 0 = 1 ∧
      IsCGNSFilterRiccatiOn (fun _ ↦ Matrix.of ![![1, 1], ![0, 1]]) (fun _ ↦ 1)
        (fun _ ↦ Matrix.of ![![-1, 1], ![0, -2]]) (fun _ ↦ Matrix.of ![![2, 1], ![1, 2]])
        R_f (Icc 0 1) ∧
      IsCGNSFilterMeanOn (fun _ ↦ 0) (fun _ ↦ Matrix.of ![![1, 1], ![0, 1]]) (fun _ ↦ 1)
        (fun _ ↦ 0) (fun _ ↦ Matrix.of ![![-1, 1], ![0, -2]]) R_f (fun _ ↦ 0) μ_f (Icc 0 1) ∧
      R_s 1 = R_f 1 ∧ μ_s 1 = μ_f 1 ∧
      IsCGNSSmootherCovOn (fun _ ↦ Matrix.of ![![-1, 1], ![0, -2]])
        (fun _ ↦ Matrix.of ![![2, 1], ![1, 2]]) R_f R_s (Icc 0 1) ∧
      IsCGNSSmootherMeanOn (fun _ ↦ 0) μ_f (fun _ ↦ Matrix.of ![![-1, 1], ![0, -2]])
        (fun _ ↦ Matrix.of ![![2, 1], ![1, 2]]) R_f μ_s (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (R_s t).PosDef ∧ (R_f t).PosDef ∧ (R_f t - R_s t).PosSemidef) ∧
      0 < (R_f 0 - R_s 0).trace ∧ R_s 0 ≠ R_f 0 := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let a₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, -2]]
  let QY : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  obtain ⟨R_f, hRf0, hRf, _⟩ := exists_posSemidef_cgnsFilterRiccati_Icc (t₀ := 0) (T := 1)
    zero_le_one (A₁ := fun _ ↦ A₁) (Q_X := fun _ ↦ 1) (a₁ := fun _ ↦ a₁) (Q_Y := fun _ ↦ QY)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ ↦ Matrix.PosDef.one) (fun _ _ ↦ posDef_witnessQY.posSemidef)
    (R₀ := 1) Matrix.PosDef.one.posSemidef
  have hRf_pd := posDef_of_isCGNSFilterRiccatiOn continuousOn_const continuousOn_const
    continuousOn_const (fun _ _ ↦ Matrix.PosDef.one) (fun _ _ ↦ posDef_witnessQY.posSemidef) hRf
    (hRf0 ▸ Matrix.PosDef.one)
  obtain ⟨μ_f, _, hμf⟩ := exists_isCGNSFilterMeanOn_Icc (t₀ := 0) (t₁ := 1) zero_le_one
    (A₀ := fun _ ↦ 0) (A₁ := fun _ ↦ A₁) (Q_X := fun _ ↦ 1) (a₀ := fun _ ↦ 0) (a₁ := fun _ ↦ a₁)
    (R := R_f) (v := fun _ ↦ 0) continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const hRf.continuousOn continuousOn_const
    (fun _ _ ↦ Matrix.PosDef.one) 0
  have hRf_det : ∀ t ∈ Icc (0 : ℝ) 1, (R_f t).det ≠ 0 := fun t ht ↦ (hRf_pd t ht).det_pos.ne'
  obtain ⟨R_s, hRs1, hRs⟩ := exists_isCGNSSmootherCovOn_Icc (t₀ := 0) (T := 1) zero_le_one
    (a₁ := fun _ ↦ a₁) (Q_Y := fun _ ↦ QY) (R_f := R_f) continuousOn_const continuousOn_const
    hRf.continuousOn hRf_det (R_f 1)
  obtain ⟨μ_s, hμs1, hμs⟩ := exists_isCGNSSmootherMeanOn_Icc (t₀ := 0) (T := 1) zero_le_one
    (a₀ := fun _ ↦ 0) (μ_f := μ_f) (a₁ := fun _ ↦ a₁) (Q_Y := fun _ ↦ QY) (R_f := R_f)
    continuousOn_const (fun t ht ↦ (hμf t ht).continuousWithinAt) continuousOn_const
    continuousOn_const hRf.continuousOn hRf_det (μ_f 1)
  have hRs_pd := posDef_of_isCGNSSmootherCovOn continuousOn_const continuousOn_const
    hRf.continuousOn hRf_det (fun _ _ ↦ posDef_witnessQY.posSemidef) hRs
    (hRs1 ▸ hRf_pd 1 ⟨zero_le_one, le_rfl⟩)
  have hDiff := posSemidef_sub_of_isCGNSSmootherCovOn continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const (fun _ _ ↦ Matrix.PosDef.one)
    (fun _ _ ↦ posDef_witnessQY.posSemidef) hRf (hRf0 ▸ Matrix.PosDef.one) hRs hRs1
  have htr := trace_sub_pos_of_isCGNSSmootherCovOn (s := (1 / 2 : ℝ)) continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ Matrix.PosDef.one)
    (fun _ _ ↦ posDef_witnessQY.posSemidef) hRf (hRf0 ▸ Matrix.PosDef.one) hRs hRs1
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [A₁] at h00
  exact ⟨R_f, R_s, μ_f, μ_s, hRf0, hRf, hμf, hRs1, hμs1, hRs, hμs,
    fun t ht ↦ ⟨hRs_pd t ht, hRf_pd t ht, hDiff t ht⟩, htr, fun h0 ↦ by simp [h0] at htr⟩

end ConcreteWitness

end PaperLib.ProbabilityTheory
