module

public import PaperLib.Analysis.StokesOseenExterior.OseenSmoothModes
public import PaperLib.Analysis.Sobolev.SobolevPoincare
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Derivatives, Distributional Oseen PDE, and Weighted Averages of Smooth Solutions

This module establishes the weak-derivative, distributional-PDE, and weighted-average properties of
the smooth mode-wise Oseen solution constructed in `OseenSmoothModes`:

1. Slicewise $C^\infty$ smoothness, directional `fderiv` identities, and operator-norm bounds
   `opNorm_fderiv_smooth{P,U,Du}_slice_le`.
2. Slicewise and space-time weak spatial Hessian / gradient and weak time derivative identities.
3. General bridge `isDistributionalModifiedTimePeriodicOseen_of_weak_eq` from weak derivatives plus
   a.e. pointwise divergence-free and momentum identities to
   `IsDistributionalModifiedTimePeriodicOseen T lam 0`, specialized to the smooth solution.
4. Smooth 1-periodic weighted ball averages `smoothUAvg` and `smoothDuAvg` with exact $C^1$ time
   derivatives (including spatial integration by parts for `smoothDuAvg`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior
open Filter MeasureTheory Set
open scoped ContDiff ENNReal LineDeriv NNReal SchwartzMap Topology

section WeakAndDistributional

private lemma piLp_finset_sum_apply {ι κ : Type*}
    (s : Finset ι) (f : ι → EuclideanSpace ℂ κ) (a : κ) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [Finset.sum_cons, PiLp.add_apply, ih]

private lemma contDiff_trigPoly_slice (I : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ))
    (t : AddCircle (1 : ℝ)) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ trigPolyEval 1 I φ (t, x)) := by
  have hfn : (fun x : Euclid3 ↦ trigPolyEval 1 I φ (t, x)) =
      fun x : Euclid3 ↦ ∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) * φ k x := by
    ext x; rw [trigPolyEval_def]
  rw [hfn]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul ((φ k).smooth ⊤)

private lemma fderiv_trigPoly_slice_single (I : Finset ℤ) (φ : ℤ → 𝓢(Euclid3, ℂ))
    (t : AddCircle (1 : ℝ)) (a : Fin 3) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ trigPolyEval 1 I φ (t, y)) x (EuclideanSpace.single a (1 : ℝ)) =
      trigPolyEval 1 I (fun k ↦ ∂_{EuclideanSpace.single a (1 : ℝ)} (φ k)) (t, x) := by
  let ψ : 𝓢(Euclid3, ℂ) := ∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) • φ k
  have hfn : (fun y : Euclid3 ↦ trigPolyEval 1 I φ (t, y)) = (ψ : Euclid3 → ℂ) := by
    ext y
    simp [ψ, trigPolyEval_def, sum_apply, smul_apply, smul_eq_mul]
  rw [hfn, ← lineDerivOp_single_apply]
  have hlin : ∂_{EuclideanSpace.single a (1 : ℝ)} ψ =
      ∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) •
        ∂_{EuclideanSpace.single a (1 : ℝ)} (φ k) :=
    lineDerivOp_single_finset_sum_smul I (fun k ↦ (fourier (T := (1 : ℝ)) k t : ℂ)) φ a
  rw [hlin]
  simp [trigPolyEval_def, sum_apply, smul_apply, smul_eq_mul]

/-- Continuity of `smoothP`. -/
lemma continuous_smoothP (F : AnnulusTrigPoly) : Continuous (smoothP F) := by
  have heq : smoothP F = trigPolyEval 1 F.I (pMode F) := funext (smoothP_apply F)
  rw [heq]
  exact continuous_trigPolyEval 1 F.I (pMode F)

/-- Continuity of each coordinate of `smoothDp`. -/
lemma continuous_smoothDp_coord (F : AnnulusTrigPoly) (a : Fin 3) :
    Continuous (fun z ↦ smoothDp F z a) := by
  simp_rw [smoothDp_apply]
  exact continuous_trigPolyEval 1 F.I (fun k ↦ dpMode F k a)

/-- Continuity of each coordinate of `smoothU`. -/
lemma continuous_smoothU_coord (lam : ℝ) (F : AnnulusTrigPoly) (j : Fin 3) :
    Continuous (fun z ↦ smoothU lam F z j) := by
  simp_rw [smoothU_apply]
  exact continuous_trigPolyEval 1 F.I (fun k ↦ uMode lam F k j)

/-- Continuity of each coordinate of `smoothDu`. -/
lemma continuous_smoothDu_coord (lam : ℝ) (F : AnnulusTrigPoly) (p : Fin 3 × Fin 3) :
    Continuous (fun z ↦ smoothDu lam F z p) := by
  simp_rw [smoothDu_apply]
  exact continuous_trigPolyEval 1 F.I (fun k ↦ duMode lam F k p.1 p.2)

/-- Continuity of each coordinate of `smoothD2u`. -/
lemma continuous_smoothD2u_coord (lam : ℝ) (F : AnnulusTrigPoly) (p : Fin 3 × Fin 3 × Fin 3) :
    Continuous (fun z ↦ smoothD2u lam F z p) := by
  simp_rw [smoothD2u_apply]
  exact continuous_trigPolyEval 1 F.I (fun k ↦ d2uMode lam F k p.1 p.2.1 p.2.2)

/-- Continuity of each coordinate of `smoothWt`. -/
lemma continuous_smoothWt_coord (lam : ℝ) (F : AnnulusTrigPoly) (j : Fin 3) :
    Continuous (fun z ↦ smoothWt lam F z j) := by
  simp_rw [smoothWt_apply]
  exact continuous_trigPolyEval 1 F.I (fun k ↦ wtMode lam F k j)

/-- Continuity of `smoothU`. -/
lemma continuous_smoothU (lam : ℝ) (F : AnnulusTrigPoly) : Continuous (smoothU lam F) := by
  have heq : smoothU lam F = fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦ smoothU lam F z j := by
    ext z j; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
    (continuous_pi fun j ↦ continuous_smoothU_coord lam F j)

/-- Continuity of `smoothDu`. -/
lemma continuous_smoothDu (lam : ℝ) (F : AnnulusTrigPoly) : Continuous (smoothDu lam F) := by
  have heq : smoothDu lam F = fun z ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ smoothDu lam F z p := by
    ext z p; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 ↦ ℂ)).comp
    (continuous_pi fun p ↦ continuous_smoothDu_coord lam F p)

/-- Continuity of `smoothWt`. -/
lemma continuous_smoothWt (lam : ℝ) (F : AnnulusTrigPoly) : Continuous (smoothWt lam F) := by
  have heq : smoothWt lam F = fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦ smoothWt lam F z j := by
    ext z j; rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
    (continuous_pi fun j ↦ continuous_smoothWt_coord lam F j)

/-- Slicewise $C^\infty$ smoothness of `smoothP`. -/
lemma contDiff_smoothP_slice (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ smoothP F (t, x)) := by
  simp_rw [smoothP_apply]
  exact contDiff_trigPoly_slice F.I (pMode F) t

/-- Slicewise $C^\infty$ smoothness of `smoothU`. -/
lemma contDiff_smoothU_slice (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ smoothU lam F (t, x)) := by
  have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : Euclid3 ↦ smoothU lam F (t, x) j) := fun j ↦ by
    simp_rw [smoothU_apply]
    exact contDiff_trigPoly_slice F.I (fun k ↦ uMode lam F k j) t
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℂ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.2 hcoord)

/-- Slicewise $C^\infty$ smoothness of `smoothDu`. -/
lemma contDiff_smoothDu_slice (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) :
    ContDiff ℝ ∞ (fun x : Euclid3 ↦ smoothDu lam F (t, x)) := by
  have hcoord : ∀ p : Fin 3 × Fin 3,
      ContDiff ℝ ∞ (fun x : Euclid3 ↦ smoothDu lam F (t, x) p) := fun p ↦ by
    simp_rw [smoothDu_apply]
    exact contDiff_trigPoly_slice F.I (fun k ↦ duMode lam F k p.1 p.2) t
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 × Fin 3 → ℂ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.2 hcoord)

/-- Slicewise Fréchet derivative of `smoothP` along $e_a$ equals `smoothDp`. -/
lemma fderiv_smoothP_slice_single (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    (a : Fin 3) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ smoothP F (t, y)) x (EuclideanSpace.single a (1 : ℝ)) =
      smoothDp F (t, x) a := by
  simp_rw [smoothP_apply]
  rw [fderiv_trigPoly_slice_single, smoothDp_apply, trigPolyEval_def, trigPolyEval_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [dpMode_eq_lineDerivOp_pMode F hk a]

/-- Slicewise Fréchet derivative of `smoothU` along $e_a$ equals `smoothDu`. -/
lemma fderiv_smoothU_slice_single (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    (a : Fin 3) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ smoothU lam F (t, y)) x (EuclideanSpace.single a (1 : ℝ)) =
      WithLp.toLp 2 (fun j : Fin 3 ↦ smoothDu lam F (t, x) (j, a)) := by
  ext j
  have hcomp := ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp x
    ((contDiff_smoothU_slice lam F t).differentiable (by simp) x).hasFDerivAt).fderiv
  have heval : (fderiv ℝ (fun y : Euclid3 ↦ smoothU lam F (t, y)) x
      (EuclideanSpace.single a (1 : ℝ))) j =
      fderiv ℝ (fun y : Euclid3 ↦ smoothU lam F (t, y) j) x (EuclideanSpace.single a (1 : ℝ)) := by
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j)
      (fderiv ℝ (fun y ↦ smoothU lam F (t, y)) x (EuclideanSpace.single a (1 : ℝ))) = _
    rw [← ContinuousLinearMap.comp_apply, ← hcomp]
    rfl
  rw [heval]
  simpa only [smoothU_apply, smoothDu_apply, duMode_def] using
    fderiv_trigPoly_slice_single F.I (fun k ↦ uMode lam F k j) t a x

/-- Slicewise Fréchet derivative of `smoothDu` along $e_b$ equals `smoothD2u`. -/
lemma fderiv_smoothDu_slice_single (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    (b : Fin 3) (x : Euclid3) :
    fderiv ℝ (fun y : Euclid3 ↦ smoothDu lam F (t, y)) x (EuclideanSpace.single b (1 : ℝ)) =
      WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦ smoothD2u lam F (t, x) (p.1, p.2, b)) := by
  ext ⟨j, a⟩
  have hcomp :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, a)).hasFDerivAt.comp x
      ((contDiff_smoothDu_slice lam F t).differentiable (by simp) x).hasFDerivAt).fderiv
  have heval : (fderiv ℝ (fun y : Euclid3 ↦ smoothDu lam F (t, y)) x
      (EuclideanSpace.single b (1 : ℝ))) (j, a) =
      fderiv ℝ (fun y : Euclid3 ↦ smoothDu lam F (t, y) (j, a)) x
        (EuclideanSpace.single b (1 : ℝ)) := by
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, a))
      (fderiv ℝ (fun y ↦ smoothDu lam F (t, y)) x (EuclideanSpace.single b (1 : ℝ))) = _
    rw [← ContinuousLinearMap.comp_apply, ← hcomp]
    rfl
  rw [heval]
  simpa only [smoothDu_apply, smoothD2u_apply, d2uMode_def] using
    fderiv_trigPoly_slice_single F.I (fun k ↦ duMode lam F k j a) t b x

/-- Slicewise operator norm bound `‖fderiv (smoothP (t, ·)) x‖ ≤ ‖smoothDp (t, x)‖`. -/
lemma opNorm_fderiv_smoothP_slice_le (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) (x : Euclid3) :
    ‖fderiv ℝ (fun y : Euclid3 ↦ smoothP F (t, y)) x‖ ≤ ‖smoothDp F (t, x)‖ :=
  PaperLib.Analysis.Sobolev.opNorm_fderiv_scalar_le
    (p := fun y ↦ smoothP F (t, y)) (g := smoothDp F (t, x))
    (fun k ↦ fderiv_smoothP_slice_single F t k x)

/-- Slicewise operator norm bound `‖fderiv (smoothU (t, ·)) x‖ ≤ ‖smoothDu (t, x)‖`. -/
lemma opNorm_fderiv_smoothU_slice_le (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    (x : Euclid3) :
    ‖fderiv ℝ (fun y : Euclid3 ↦ smoothU lam F (t, y)) x‖ ≤ ‖smoothDu lam F (t, x)‖ :=
  PaperLib.Analysis.Sobolev.opNorm_fderiv_euclideanSpace_le (Equiv.refl _)
    (u := fun y ↦ smoothU lam F (t, y)) (A := smoothDu lam F (t, x)) fun j k ↦ by
      rw [fderiv_smoothU_slice_single lam F t k x]; rfl

/-- Slicewise operator norm bound `‖fderiv (smoothDu (t, ·)) x‖ ≤ ‖smoothD2u (t, x)‖`. -/
lemma opNorm_fderiv_smoothDu_slice_le (lam : ℝ) (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ))
    (x : Euclid3) :
    ‖fderiv ℝ (fun y : Euclid3 ↦ smoothDu lam F (t, y)) x‖ ≤ ‖smoothD2u lam F (t, x)‖ :=
  PaperLib.Analysis.Sobolev.opNorm_fderiv_euclideanSpace_le
    (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3))
    (u := fun y ↦ smoothDu lam F (t, y)) (A := smoothD2u lam F (t, x)) fun ⟨j, k⟩ l ↦ by
      rw [fderiv_smoothDu_slice_single lam F t l x]; rfl

private lemma hasComplexWeakDeriv_unit_of_fderiv {u w : Euclid3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (a : Fin 3) (heq : ∀ x : Euclid3, fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ)) = w x) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex a) u w := by
  have h1 := hasComplexMultiIndexWeakDeriv_of_contDiffOn isOpen_univ (unitMultiIndex a)
    (hu.of_le (by simp)).contDiffOn
  refine h1.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x ↦ ?_))
  simp only [multiIndexPartialDeriv_unitMultiIndex]
  rw [partialDerivReal_re_im_eq_fderiv (hu.differentiable (by simp)) a x, heq x]

private lemma hasComplexWeakDeriv_pair_of_fderiv {u v w : Euclid3 → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a b : Fin 3)
    (huv : ∀ x : Euclid3, fderiv ℝ u x (EuclideanSpace.single a (1 : ℝ)) = v x)
    (hvw : ∀ x : Euclid3, fderiv ℝ v x (EuclideanSpace.single b (1 : ℝ)) = w x) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex a + unitMultiIndex b) u w := by
  have h1 := hasComplexMultiIndexWeakDeriv_of_contDiffOn isOpen_univ
    (unitMultiIndex a + unitMultiIndex b) (hu.of_le (by simp)).contDiffOn
  refine h1.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x ↦ ?_))
  have hre_u : ContDiff ℝ ∞ (fun y : Euclid3 ↦ (u y).re) := Complex.reCLM.contDiff.comp hu
  have him_u : ContDiff ℝ ∞ (fun y : Euclid3 ↦ (u y).im) := Complex.imCLM.contDiff.comp hu
  have hre_eq : partialDerivReal a (fun y ↦ (u y).re) = fun y ↦ (v y).re := funext fun y ↦ by
    have hc := congrArg Complex.re
      ((partialDerivReal_re_im_eq_fderiv (hu.differentiable (by simp)) a y).trans (huv y))
    simpa using hc
  have him_eq : partialDerivReal a (fun y ↦ (u y).im) = fun y ↦ (v y).im := funext fun y ↦ by
    have hc := congrArg Complex.im
      ((partialDerivReal_re_im_eq_fderiv (hu.differentiable (by simp)) a y).trans (huv y))
    simpa using hc
  rw [add_comm (unitMultiIndex a) (unitMultiIndex b),
    multiIndexPartialDeriv_add (unitMultiIndex b) (unitMultiIndex a) hre_u,
    multiIndexPartialDeriv_add (unitMultiIndex b) (unitMultiIndex a) him_u,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    hre_eq, him_eq, partialDerivReal_re_im_eq_fderiv (hv.differentiable (by simp)) b x, hvw x]

/-- Pointwise-in-$t$ weak spatial Hessian on $\mathbb{R}^3$ for `smoothU`, `smoothDu`,
`smoothD2u`. -/
theorem hasWeakSpatialHessVec_smooth_slice (lam : ℝ) (F : AnnulusTrigPoly)
    (t : AddCircle (1 : ℝ)) :
    HasWeakSpatialHessVec Set.univ (fun x ↦ smoothU lam F (t, x))
      (fun x ↦ smoothDu lam F (t, x)) (fun x ↦ smoothD2u lam F (t, x)) := by
  refine ⟨fun j a ↦ ?_, fun j a b ↦ ⟨?_, ?_⟩⟩
  · simp_rw [smoothU_apply, smoothDu_apply]
    exact hasComplexWeakDeriv_unit_of_fderiv
      (contDiff_trigPoly_slice F.I (fun k ↦ uMode lam F k j) t) a
      (fun x ↦ by
        simpa only [duMode_def] using
          fderiv_trigPoly_slice_single F.I (fun k ↦ uMode lam F k j) t a x)
  · simp_rw [smoothU_apply, smoothD2u_apply]
    exact hasComplexWeakDeriv_pair_of_fderiv
      (contDiff_trigPoly_slice F.I (fun k ↦ uMode lam F k j) t)
      (contDiff_trigPoly_slice F.I (fun k ↦ duMode lam F k j a) t) a b
      (fun x ↦ by
        simpa only [duMode_def] using
          fderiv_trigPoly_slice_single F.I (fun k ↦ uMode lam F k j) t a x)
      (fun x ↦ by
        simpa only [d2uMode_def] using
          fderiv_trigPoly_slice_single F.I (fun k ↦ duMode lam F k j a) t b x)
  · simp_rw [smoothDu_apply, smoothD2u_apply]
    exact hasComplexWeakDeriv_unit_of_fderiv
      (contDiff_trigPoly_slice F.I (fun k ↦ duMode lam F k j a) t) b
      (fun x ↦ by
        simpa only [d2uMode_def] using
          fderiv_trigPoly_slice_single F.I (fun k ↦ duMode lam F k j a) t b x)

/-- Pointwise-in-$t$ weak spatial gradient on $\mathbb{R}^3$ for `smoothP`, `smoothDp`. -/
theorem hasWeakGradScalarOn_smooth_slice (F : AnnulusTrigPoly) (t : AddCircle (1 : ℝ)) :
    HasWeakGradScalarOn Set.univ (fun x ↦ smoothP F (t, x)) (fun x ↦ smoothDp F (t, x)) :=
  fun a ↦ hasComplexWeakDeriv_unit_of_fderiv (contDiff_smoothP_slice F t) a
    (fderiv_smoothP_slice_single F t a)

private lemma integrable_continuous_mul_periodic_test {u : AddCircle (1 : ℝ) × Euclid3 → ℂ}
    (hu : Continuous u) {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest 1 φ) :
    Integrable (fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      u p * (liftPeriodicSpaceTime 1 φ hφ.2.1 p : ℂ))
      ((@AddCircle.haarAddCircle 1 _).prod volume) := by
  obtain ⟨R, _, hR⟩ := hφ.2.2
  have hcont : Continuous fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      (liftPeriodicSpaceTime 1 φ hφ.2.1 p : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime 1 hφ.1.continuous _)
  have hsupp : HasCompactSupport fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      (liftPeriodicSpaceTime 1 φ hφ.2.1 p : ℂ) :=
    (hasCompactSupport_liftPeriodicSpaceTime _ hR).comp_left Complex.ofReal_zero
  exact (hu.mul hcont).integrable_of_hasCompactSupport hsupp.mul_left

private lemma hasSpaceTimeSpatialWeakDeriv_of_slice {α : Fin 3 → ℕ}
    {u w : AddCircle (1 : ℝ) × Euclid3 → ℂ}
    (hu : Continuous u) (hw : Continuous w)
    (hslice : ∀ t : AddCircle (1 : ℝ),
      HasComplexMultiIndexWeakDeriv Set.univ α (fun x ↦ u (t, x)) (fun x ↦ w (t, x))) :
    HasSpaceTimeSpatialWeakDeriv 1 α u w := by
  refine ⟨hu.locallyIntegrable, hw.locallyIntegrable, fun φ hφ ↦ ?_⟩
  have h1_int := integrable_continuous_mul_periodic_test hu (hφ.spaceMultiPartial α)
  have h2_int := integrable_continuous_mul_periodic_test hw hφ
  rw [torusSpaceMeasure_def, integral_prod _ h1_int, integral_prod _ h2_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp_rw [liftPeriodicSpaceTime_coe, spaceMultiPartialSpaceTime_apply]
  simpa [Measure.restrict_univ] using
    (hslice (τ : AddCircle (1 : ℝ))).setIntegral_mul_eq (isSmoothCompactSupportedOn_univ_slice hφ τ)

/-- Space-time weak spatial Hessian for `smoothU`, `smoothDu`, `smoothD2u`. -/
theorem hasSpaceTimeSpatialHessVec_smooth (lam : ℝ) (F : AnnulusTrigPoly) :
    HasSpaceTimeSpatialHessVec 1 (smoothU lam F) (smoothDu lam F) (smoothD2u lam F) := by
  refine ⟨fun j a ↦ hasSpaceTimeSpatialWeakDeriv_of_slice
      (continuous_smoothU_coord lam F j) (continuous_smoothDu_coord lam F (j, a))
      (fun t ↦ (hasWeakSpatialHessVec_smooth_slice lam F t).1 j a),
    fun j a b ↦ ⟨hasSpaceTimeSpatialWeakDeriv_of_slice
        (continuous_smoothU_coord lam F j) (continuous_smoothD2u_coord lam F (j, a, b))
        (fun t ↦ ((hasWeakSpatialHessVec_smooth_slice lam F t).2 j a b).1),
      hasSpaceTimeSpatialWeakDeriv_of_slice
        (continuous_smoothDu_coord lam F (j, a)) (continuous_smoothD2u_coord lam F (j, a, b))
        (fun t ↦ ((hasWeakSpatialHessVec_smooth_slice lam F t).2 j a b).2)⟩⟩

/-- Space-time weak spatial gradient for `smoothP`, `smoothDp`. -/
theorem hasSpaceTimeSpatialGradScalar_smooth (F : AnnulusTrigPoly) :
    HasSpaceTimeSpatialGradScalar 1 (smoothP F) (smoothDp F) :=
  fun a ↦ hasSpaceTimeSpatialWeakDeriv_of_slice
    (continuous_smoothP F) (continuous_smoothDp_coord F a)
    (fun t ↦ hasWeakGradScalarOn_smooth_slice F t a)

/-- Space-time weak time derivative ($s = 0$) for `smoothU` and `smoothWt`. -/
theorem hasWeakShiftedTimeDerivVec_smooth (lam : ℝ) (F : AnnulusTrigPoly) :
    HasWeakShiftedTimeDerivVec 1 0 (smoothU lam F) (smoothWt lam F) := by
  refine ⟨(continuous_smoothU lam F).locallyIntegrable,
    (continuous_smoothWt lam F).locallyIntegrable, fun j φ hφ ↦ ?_⟩
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, mul_neg]
  have h1_int : Integrable (fun p : AddCircle (1 : ℝ) × Euclid3 ↦
      -(smoothU lam F p j * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) p : ℂ)))
      ((@AddCircle.haarAddCircle 1 _).prod volume) :=
    (integrable_continuous_mul_periodic_test
      (continuous_smoothU_coord lam F j) hφ.timePartial).neg
  have h2_int := integrable_continuous_mul_periodic_test (continuous_smoothWt_coord lam F j) hφ
  rw [torusSpaceMeasure_def, integral_prod_symm _ h1_int, integral_prod_symm _ h2_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  let g : AddCircle (1 : ℝ) → ℂ := fun t ↦
    smoothWt lam F (t, x) j * (liftPeriodicSpaceTime 1 φ hφ.2.1 (t, x) : ℂ) +
      smoothU lam F (t, x) j * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) (t, x) : ℂ)
  have hg_zero : ∫ t : AddCircle (1 : ℝ), g t ∂(@AddCircle.haarAddCircle 1 _) = 0 := by
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 g]
    let f_t : ℝ → ℂ := fun τ ↦
      smoothU lam F ((τ : AddCircle (1 : ℝ)), x) j * (φ (τ, x) : ℂ)
    have hφ_cd : ContDiff ℝ ∞ (fun τ : ℝ ↦ φ (τ, x)) :=
      hφ.1.comp (contDiff_id.prodMk contDiff_const)
    have hderiv_u : ∀ τ : ℝ,
        HasDerivAt (fun s : ℝ ↦ smoothU lam F ((s : AddCircle (1 : ℝ)), x) j)
          (smoothWt lam F ((τ : AddCircle (1 : ℝ)), x) j) τ := fun τ ↦ by
      simp only [smoothU_apply, smoothWt_apply, trigPolyEval_def]
      have hterm : ∀ k ∈ F.I,
          HasDerivAt (fun s : ℝ ↦ (fourier (T := (1 : ℝ)) k (s : AddCircle (1 : ℝ)) : ℂ) *
              uMode lam F k j x)
            ((fourier (T := (1 : ℝ)) k (τ : AddCircle (1 : ℝ)) : ℂ) * wtMode lam F k j x) τ :=
        fun k _ ↦ by
          have hd := (hasDerivAt_fourier (1 : ℝ) k τ).mul_const (uMode lam F k j x)
          refine hd.congr_deriv ?_
          simp only [wtMode_apply, Complex.ofReal_one, div_one]
          push_cast
          ring
      exact HasDerivAt.fun_sum hterm
    have hderiv_f : ∀ τ : ℝ, HasDerivAt f_t (g (τ : AddCircle (1 : ℝ))) τ := fun τ ↦ by
      have hdφ : HasDerivAt (fun s : ℝ ↦ (φ (s, x) : ℂ))
          ((timePartialSpaceTime φ (τ, x) : ℝ) : ℂ) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
          (hφ_cd.differentiable (by simp) τ).hasDerivAt
      have hprod := (hderiv_u τ).mul hdφ
      refine hprod.congr_deriv ?_
      dsimp only [g]
      rw [liftPeriodicSpaceTime_coe, liftPeriodicSpaceTime_coe]
    have hg_cont : Continuous (fun τ : ℝ ↦ g (τ : AddCircle (1 : ℝ))) := by
      have hg_all : Continuous g := by
        dsimp only [g]
        exact (((continuous_smoothWt_coord lam F j).comp
            (continuous_id.prodMk continuous_const)).mul
          (Complex.continuous_ofReal.comp ((continuous_liftPeriodicSpaceTime 1
            hφ.1.continuous _).comp (continuous_id.prodMk continuous_const)))).add
          (((continuous_smoothU_coord lam F j).comp
            (continuous_id.prodMk continuous_const)).mul
          (Complex.continuous_ofReal.comp ((continuous_liftPeriodicSpaceTime 1
            hφ.timePartial.1.continuous _).comp (continuous_id.prodMk continuous_const))))
      exact hg_all.comp continuous_quotient_mk'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv_f τ) (hg_cont.intervalIntegrable 0 1)
    have hf10 : f_t (0 + 1) = f_t 0 := by
      dsimp only [f_t]
      have h1 : (((0 + 1 : ℝ) : AddCircle (1 : ℝ))) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
      rw [h1, hφ.2.1 0 x]
    rw [zero_add] at hf10 ⊢
    rw [hftc, hf10, sub_self, smul_zero]
  have hint_a : Integrable (fun t : AddCircle (1 : ℝ) ↦
      smoothWt lam F (t, x) j * (liftPeriodicSpaceTime 1 φ hφ.2.1 (t, x) : ℂ))
      (@AddCircle.haarAddCircle 1 _) :=
    (((continuous_smoothWt_coord lam F j).comp
        (continuous_id.prodMk continuous_const)).mul
      (Complex.continuous_ofReal.comp ((continuous_liftPeriodicSpaceTime 1
        hφ.1.continuous _).comp
        (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_b : Integrable (fun t : AddCircle (1 : ℝ) ↦
      smoothU lam F (t, x) j * (liftPeriodicSpaceTime 1 (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) (t, x) : ℂ))
      (@AddCircle.haarAddCircle 1 _) :=
    (((continuous_smoothU_coord lam F j).comp
        (continuous_id.prodMk continuous_const)).mul
      (Complex.continuous_ofReal.comp ((continuous_liftPeriodicSpaceTime 1
        hφ.timePartial.1.continuous _).comp
        (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  dsimp only [g] at hg_zero ⊢
  rw [integral_add hint_a hint_b] at hg_zero
  rw [integral_neg]
  exact eq_of_sub_eq_zero (by linear_combination -hg_zero)

private lemma integrable_loc_mul_periodic_test {T : ℝ} [Fact (0 < T)]
    {v : AddCircle T × Euclid3 → ℂ} (hv : LocallyIntegrable v (torusSpaceMeasure T))
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun p : AddCircle T × Euclid3 ↦
      v p * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ)) (torusSpaceMeasure T) := by
  obtain ⟨R, _, hR⟩ := hφ.2.2
  simpa only [smul_eq_mul, Function.comp_def] using hv.integrable_smul_right_of_hasCompactSupport
    (Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T hφ.1.continuous hφ.2.1))
    ((hasCompactSupport_liftPeriodicSpaceTime hφ.2.1 hR).comp_left Complex.ofReal_zero)

/-- General bridge from space-time weak derivatives plus a.e. pointwise divergence-free and
momentum identities to `IsDistributionalModifiedTimePeriodicOseen T lam 0 f u p`. -/
theorem isDistributionalModifiedTimePeriodicOseen_of_weak_eq {T lam : ℝ} [Fact (0 < T)]
    {f u Wt Dp : AddCircle T × Euclid3 → Vec3C} {Du : AddCircle T × Euclid3 → Mat3C}
    {D2u : AddCircle T × Euclid3 → Hess3C} {p : AddCircle T × Euclid3 → ℂ}
    (hf : LocallyIntegrable f (torusSpaceMeasure T))
    (hhess : HasSpaceTimeSpatialHessVec T u Du D2u)
    (hgradp : HasSpaceTimeSpatialGradScalar T p Dp)
    (hwt : HasWeakShiftedTimeDerivVec T 0 u Wt)
    (hdiv : ∀ᵐ q ∂(torusSpaceMeasure T), divOfGrad (Du q) = 0)
    (hmom : ∀ᵐ q ∂(torusSpaceMeasure T), ∀ j : Fin 3,
      Wt q j - (∑ k : Fin 3, D2u q (j, k, k)) - (lam : ℂ) * Du q (j, 0) + Dp q j = f q j) :
    IsDistributionalModifiedTimePeriodicOseen T lam 0 f u p := by
  have hp_loc : LocallyIntegrable p (torusSpaceMeasure T) := (hgradp 0).1
  refine ⟨hwt.1, hp_loc, hf, fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · have hint : ∀ k : Fin 3, Integrable (fun q : AddCircle T × Euclid3 ↦
        u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) φ)
          (spaceMultiPartialSpaceTime_periodic _ hφ.2.1) q : ℂ)) (torusSpaceMeasure T) :=
      fun k ↦ integrable_loc_mul_periodic_test (hhess.1 k k).1 (hφ.spaceMultiPartial _)
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
    have hstep : ∀ k : Fin 3,
        ∫ q, u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) φ)
          (spaceMultiPartialSpaceTime_periodic _ hφ.2.1) q : ℂ) ∂(torusSpaceMeasure T) =
        -∫ q, Du q (k, k) * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ)
          ∂(torusSpaceMeasure T) := fun k ↦ by
      have hwd := (hhess.1 k k).2.2 φ hφ
      rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at hwd
      exact hwd
    rw [Finset.sum_congr rfl fun k _ ↦ hstep k, Finset.sum_neg_distrib]
    have hint_du : ∀ k : Fin 3, Integrable (fun q : AddCircle T × Euclid3 ↦
        Du q (k, k) * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ)) (torusSpaceMeasure T) :=
      fun k ↦ integrable_loc_mul_periodic_test (hhess.1 k k).2.1 hφ
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_du k]
    have hae0 : (fun q : AddCircle T × Euclid3 ↦
        ∑ k : Fin 3, Du q (k, k) * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ)) =ᵐ[
          torusSpaceMeasure T] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hdiv] with q hq
      rw [← Finset.sum_mul, ← divOfGrad_def, hq, zero_mul]
    rw [integral_congr_ae hae0, integral_zero, neg_zero]
  · let lΦ (j : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ)
    let lDt (j : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
        (timePartialSpaceTime_periodic (hΦ j).2.1) q : ℂ)
    let lD2 (j k : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime
        (unitMultiIndex k + unitMultiIndex k) (fun r ↦ Φ r j))
        (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)
    let lD1 (j k : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) (fun r ↦ Φ r j))
        (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)
    have hint_t : ∀ j : Fin 3, Integrable (fun q ↦ -(u q j * lDt j q)) (torusSpaceMeasure T) :=
      fun j ↦ (integrable_loc_mul_periodic_test (hhess.1 j 0).1 (hΦ j).timePartial).neg
    have hint_lap : ∀ j k : Fin 3,
        Integrable (fun q ↦ -(u q j * lD2 j k q)) (torusSpaceMeasure T) :=
      fun j k ↦ (integrable_loc_mul_periodic_test (hhess.1 j 0).1
        ((hΦ j).spaceMultiPartial _)).neg
    have hint_dr : ∀ j : Fin 3,
        Integrable (fun q ↦ (lam : ℂ) * (u q j * lD1 j 0 q)) (torusSpaceMeasure T) :=
      fun j ↦ (integrable_loc_mul_periodic_test (hhess.1 j 0).1
        ((hΦ j).spaceMultiPartial _)).const_mul _
    have hint_p : ∀ k : Fin 3,
        Integrable (fun q ↦ -(p q * lD1 k k q)) (torusSpaceMeasure T) :=
      fun k ↦ (integrable_loc_mul_periodic_test hp_loc ((hΦ k).spaceMultiPartial _)).neg
    have hlhs_eq : (fun q : AddCircle T × Euclid3 ↦
        ((∑ j : Fin 3, u q j *
          ((Complex.I * ((0 : ℝ) : ℂ)) * lΦ j q - lDt j q - (∑ k : Fin 3, lD2 j k q) +
            (lam : ℂ) * lD1 j 0 q)) - p q * (∑ k : Fin 3, lD1 k k q))) =
        fun q ↦ (∑ j : Fin 3, -(u q j * lDt j q)) +
          (∑ j : Fin 3, ∑ k : Fin 3, -(u q j * lD2 j k q)) +
          (∑ j : Fin 3, (lam : ℂ) * (u q j * lD1 j 0 q)) +
          (∑ k : Fin 3, -(p q * lD1 k k q)) := by
      ext q
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Fin.sum_univ_three]
      ring
    change ∫ q, ((∑ j : Fin 3, u q j *
        ((Complex.I * ((0 : ℝ) : ℂ)) * lΦ j q - lDt j q - (∑ k : Fin 3, lD2 j k q) +
          (lam : ℂ) * lD1 j 0 q)) - p q * (∑ k : Fin 3, lD1 k k q))
        ∂(torusSpaceMeasure T) =
      ∫ q, ∑ j : Fin 3, f q j * lΦ j q ∂(torusSpaceMeasure T)
    rw [hlhs_eq]
    have hi1 : Integrable (fun q ↦ ∑ j : Fin 3, -(u q j * lDt j q)) (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun j _ ↦ hint_t j
    have hi2 : Integrable (fun q ↦ ∑ j : Fin 3, ∑ k : Fin 3, -(u q j * lD2 j k q))
        (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_lap j k
    have hi3 : Integrable (fun q ↦ ∑ j : Fin 3, (lam : ℂ) * (u q j * lD1 j 0 q))
        (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun j _ ↦ hint_dr j
    have hi4 : Integrable (fun q ↦ ∑ k : Fin 3, -(p q * lD1 k k q)) (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun k _ ↦ hint_p k
    have hi12 : Integrable (fun q ↦ (∑ j : Fin 3, -(u q j * lDt j q)) +
        ∑ j : Fin 3, ∑ k : Fin 3, -(u q j * lD2 j k q)) (torusSpaceMeasure T) := hi1.add hi2
    have hi123 : Integrable (fun q ↦ ((∑ j : Fin 3, -(u q j * lDt j q)) +
        ∑ j : Fin 3, ∑ k : Fin 3, -(u q j * lD2 j k q)) +
        ∑ j : Fin 3, (lam : ℂ) * (u q j * lD1 j 0 q)) (torusSpaceMeasure T) := hi12.add hi3
    rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_finsetSum _ fun j _ ↦ hint_t j,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_lap j k,
      integral_finsetSum _ fun j _ ↦ hint_dr j,
      integral_finsetSum _ fun k _ ↦ hint_p k]
    have ht_eq : ∀ j : Fin 3,
        ∫ q, -(u q j * lDt j q) ∂(torusSpaceMeasure T) =
          ∫ q, Wt q j * lΦ j q ∂(torusSpaceMeasure T) := fun j ↦ by
      have hw := hwt.2.2 j (fun r ↦ Φ r j) (hΦ j)
      simpa [lΦ, lDt] using hw
    have hlap_eq : ∀ j : Fin 3,
        ∫ q, (∑ k : Fin 3, -(u q j * lD2 j k q)) ∂(torusSpaceMeasure T) =
          ∑ k : Fin 3, ∫ q, -(D2u q (j, k, k) * lΦ j q) ∂(torusSpaceMeasure T) := fun j ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hint_lap j k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw := (hhess.2 j k k).1.2.2 (fun r ↦ Φ r j) (hΦ j)
      have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
        fin_cases k <;> decide
      rw [habs] at hw
      norm_num at hw
      rw [integral_neg, integral_neg, hw]
    have hdr_eq : ∀ j : Fin 3,
        ∫ q, (lam : ℂ) * (u q j * lD1 j 0 q) ∂(torusSpaceMeasure T) =
          ∫ q, -((lam : ℂ) * Du q (j, 0)) * lΦ j q ∂(torusSpaceMeasure T) := fun j ↦ by
      have hw := (hhess.1 j 0).2.2 (fun r ↦ Φ r j) (hΦ j)
      rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at hw
      rw [integral_const_mul, hw]
      have hmul : (lam : ℂ) * -∫ q, Du q (j, 0) * lΦ j q ∂(torusSpaceMeasure T) =
          (-(lam : ℂ)) * ∫ q, Du q (j, 0) * lΦ j q ∂(torusSpaceMeasure T) := by ring
      rw [hmul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ by ring)
    have hp_eq : ∀ k : Fin 3,
        ∫ q, -(p q * lD1 k k q) ∂(torusSpaceMeasure T) =
          ∫ q, Dp q k * lΦ k q ∂(torusSpaceMeasure T) := fun k ↦ by
      have hw := (hgradp k).2.2 (fun r ↦ Φ r k) (hΦ k)
      rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at hw
      rw [integral_neg, hw, neg_neg]
    simp_rw [ht_eq, hlap_eq, hdr_eq, hp_eq]
    have hi_wt : ∀ j : Fin 3, Integrable (fun q ↦ Wt q j * lΦ j q) (torusSpaceMeasure T) :=
      fun j ↦ integrable_loc_mul_periodic_test
        (hwt.2.1.mono ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
          hwt.2.1.aestronglyMeasurable) (Eventually.of_forall fun q ↦ PiLp.norm_apply_le _ j))
        (hΦ j)
    have hi_d2 : ∀ j k : Fin 3,
        Integrable (fun q ↦ -(D2u q (j, k, k) * lΦ j q)) (torusSpaceMeasure T) :=
      fun j k ↦ (integrable_loc_mul_periodic_test (hhess.2 j k k).1.2.1 (hΦ j)).neg
    have hi_dr2 : ∀ j : Fin 3,
        Integrable (fun q ↦ -((lam : ℂ) * Du q (j, 0)) * lΦ j q) (torusSpaceMeasure T) :=
      fun j ↦ by
        have h := (integrable_loc_mul_periodic_test (hhess.1 j 0).2.1 (hΦ j)).const_mul (-(lam : ℂ))
        refine h.congr (Eventually.of_forall fun q ↦ by ring)
    have hi_dp : ∀ j : Fin 3, Integrable (fun q ↦ Dp q j * lΦ j q) (torusSpaceMeasure T) :=
      fun j ↦ integrable_loc_mul_periodic_test (hgradp j).2.1 (hΦ j)
    have hsum_d2 : (∑ j : Fin 3, ∑ k : Fin 3,
        ∫ q, -(D2u q (j, k, k) * lΦ j q) ∂(torusSpaceMeasure T)) =
        ∫ q, ∑ j : Fin 3, ∑ k : Fin 3, -(D2u q (j, k, k) * lΦ j q) ∂(torusSpaceMeasure T) := by
      rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi_d2 j k]
      refine Finset.sum_congr rfl fun j _ ↦
        (integral_finsetSum _ fun k _ ↦ hi_d2 j k).symm
    rw [← integral_finsetSum _ fun j _ ↦ hi_wt j, hsum_d2,
      ← integral_finsetSum _ fun j _ ↦ hi_dr2 j, ← integral_finsetSum _ fun j _ ↦ hi_dp j]
    have hA : Integrable (fun q ↦ ∑ j : Fin 3, Wt q j * lΦ j q) (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun j _ ↦ hi_wt j
    have hB : Integrable (fun q ↦ ∑ j : Fin 3, ∑ k : Fin 3, -(D2u q (j, k, k) * lΦ j q))
        (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi_d2 j k
    have hC : Integrable (fun q ↦ ∑ j : Fin 3, -((lam : ℂ) * Du q (j, 0)) * lΦ j q)
        (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun j _ ↦ hi_dr2 j
    have hD : Integrable (fun q ↦ ∑ j : Fin 3, Dp q j * lΦ j q) (torusSpaceMeasure T) :=
      integrable_finsetSum _ fun j _ ↦ hi_dp j
    have hAB : Integrable (fun q ↦ (∑ j : Fin 3, Wt q j * lΦ j q) +
        ∑ j : Fin 3, ∑ k : Fin 3, -(D2u q (j, k, k) * lΦ j q)) (torusSpaceMeasure T) := hA.add hB
    have hABC : Integrable (fun q ↦ ((∑ j : Fin 3, Wt q j * lΦ j q) +
        ∑ j : Fin 3, ∑ k : Fin 3, -(D2u q (j, k, k) * lΦ j q)) +
        ∑ j : Fin 3, -((lam : ℂ) * Du q (j, 0)) * lΦ j q) (torusSpaceMeasure T) := hAB.add hC
    rw [← integral_add hA hB, ← integral_add hAB hC, ← integral_add hABC hD]
    refine integral_congr_ae ?_
    filter_upwards [hmom] with q hq
    have hrew : (∑ j : Fin 3, Wt q j * lΦ j q) +
        (∑ j : Fin 3, ∑ k : Fin 3, -(D2u q (j, k, k) * lΦ j q)) +
        (∑ j : Fin 3, -((lam : ℂ) * Du q (j, 0)) * lΦ j q) +
        (∑ j : Fin 3, Dp q j * lΦ j q) =
        ∑ j : Fin 3, (Wt q j - (∑ k : Fin 3, D2u q (j, k, k)) -
          (lam : ℂ) * Du q (j, 0) + Dp q j) * lΦ j q := by
      simp only [Fin.sum_univ_three]; ring
    rw [hrew]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hq j]

/-- The smooth solution satisfies `IsDistributionalModifiedTimePeriodicOseen 1 lam 0`. -/
theorem isDistributionalModifiedTimePeriodicOseen_smooth (lam : ℝ) (F : AnnulusTrigPoly) :
    IsDistributionalModifiedTimePeriodicOseen 1 lam 0 F.eval (smoothU lam F) (smoothP F) := by
  have hf_cont : Continuous F.eval := by
    have hfn : F.eval = fun z ↦ WithLp.toLp 2 fun j : Fin 3 ↦
        trigPolyEval 1 F.I (fun k ↦ F.φ k j) z := by
      ext z j; exact AnnulusTrigPoly.eval_apply F z j
    rw [hfn]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
      (continuous_pi fun j ↦ continuous_trigPolyEval 1 F.I (fun k ↦ F.φ k j))
  exact isDistributionalModifiedTimePeriodicOseen_of_weak_eq hf_cont.locallyIntegrable
    (hasSpaceTimeSpatialHessVec_smooth lam F) (hasSpaceTimeSpatialGradScalar_smooth F)
    (hasWeakShiftedTimeDerivVec_smooth lam F)
    (Eventually.of_forall (divOfGrad_smoothDu lam F))
    (Eventually.of_forall (smooth_oseen_pde_pointwise lam F))

/-- Smooth radial bump function on $\mathbb{R}^3$ equal to $1$ on $\overline{B_{1/2}(0)}$ and
supported in $B_1(0)$, used for the unit-ball weighted averages of smooth Oseen solutions. -/
@[expose] def oseenUnitBallBump : ContDiffBump (0 : Euclid3) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Smooth 1-periodic weighted ball average of `smoothU` over $B_1$ with weight
`oseenUnitBallBump.normed volume`. -/
def smoothUAvg (lam : ℝ) (F : AnnulusTrigPoly) (t : ℝ) : Vec3C :=
  ∫ y : Euclid3,
    oseenUnitBallBump.normed volume y • smoothU lam F ((t : AddCircle (1 : ℝ)), y)

/-- Definitional unfolding of `smoothUAvg`. -/
lemma smoothUAvg_def (lam : ℝ) (F : AnnulusTrigPoly) (t : ℝ) :
    smoothUAvg lam F t =
      ∫ y : Euclid3,
        oseenUnitBallBump.normed volume y • smoothU lam F ((t : AddCircle (1 : ℝ)), y) := by rfl

/-- Smooth 1-periodic weighted ball average of `smoothDu` over $B_1$ with weight
`oseenUnitBallBump.normed volume`. -/
def smoothDuAvg (lam : ℝ) (F : AnnulusTrigPoly) (t : ℝ) : Mat3C :=
  ∫ y : Euclid3,
    oseenUnitBallBump.normed volume y • smoothDu lam F ((t : AddCircle (1 : ℝ)), y)

/-- Definitional unfolding of `smoothDuAvg`. -/
lemma smoothDuAvg_def (lam : ℝ) (F : AnnulusTrigPoly) (t : ℝ) :
    smoothDuAvg lam F t =
      ∫ y : Euclid3,
        oseenUnitBallBump.normed volume y • smoothDu lam F ((t : AddCircle (1 : ℝ)), y) := by rfl

/-- Periodicity of `smoothUAvg`. -/
lemma periodic_smoothUAvg (lam : ℝ) (F : AnnulusTrigPoly) :
    Function.Periodic (smoothUAvg lam F) 1 := fun t ↦ by
  simp only [smoothUAvg]
  have h1 : ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) :=
    AddCircle.coe_add_period (1 : ℝ) t
  rw [h1]

/-- Periodicity of `smoothDuAvg`. -/
lemma periodic_smoothDuAvg (lam : ℝ) (F : AnnulusTrigPoly) :
    Function.Periodic (smoothDuAvg lam F) 1 := fun t ↦ by
  simp only [smoothDuAvg]
  have h1 : ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) :=
    AddCircle.coe_add_period (1 : ℝ) t
  rw [h1]

private lemma contDiff_fourier_real (k : ℤ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ)) := by
  have heq : (fun t : ℝ ↦ (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (1 : ℂ)) :=
    funext fun t ↦ by simp
  rw [heq]
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _)

private lemma integral_unitBallWeight_smul_trigPoly {I : Finset ℤ} {φ : ℤ → 𝓢(Euclid3, ℂ)}
    (t : AddCircle (1 : ℝ)) :
    ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * trigPolyEval 1 I φ (t, y) =
      ∑ k ∈ I, (fourier (T := (1 : ℝ)) k t : ℂ) *
        ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * φ k y := by
  have hterm : ∀ k ∈ I, Integrable (fun y : Euclid3 ↦
      (fourier (T := (1 : ℝ)) k t : ℂ) *
        ((oseenUnitBallBump.normed volume y : ℂ) * φ k y)) volume := fun k _ ↦
    (continuous_const.mul ((Complex.continuous_ofReal.comp
      (oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous).mul
        (φ k).continuous)).integrable_of_hasCompactSupport
      (((oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).comp_left
        Complex.ofReal_zero).mul_right.mul_left)
  have heq : (fun y : Euclid3 ↦
        (oseenUnitBallBump.normed volume y : ℂ) * trigPolyEval 1 I φ (t, y)) =
      fun y : Euclid3 ↦ ∑ k ∈ I,
        (fourier (T := (1 : ℝ)) k t : ℂ) *
          ((oseenUnitBallBump.normed volume y : ℂ) * φ k y) := by
    ext y
    rw [trigPolyEval_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, integral_finsetSum I hterm]
  refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- $C^1$ smoothness and exact time derivative of `smoothUAvg`:
$\frac{d}{dt} \int \eta(y) u(t, y)\,dy = \int \eta(y) W_t(t, y)\,dy$. -/
theorem smoothUAvg_contDiff_and_deriv (lam : ℝ) (F : AnnulusTrigPoly) :
    ContDiff ℝ 1 (smoothUAvg lam F) ∧
      ∀ t : ℝ, deriv (smoothUAvg lam F) t =
        ∫ y : Euclid3,
          oseenUnitBallBump.normed volume y • smoothWt lam F ((t : AddCircle (1 : ℝ)), y) := by
  let c : ℤ → Vec3C := fun k ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * uMode lam F k j y
  have heq : smoothUAvg lam F = fun t : ℝ ↦
      ∑ k ∈ F.I, (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ) • c k := by
    ext t j
    have hint : Integrable (fun y : Euclid3 ↦
        oseenUnitBallBump.normed volume y •
          smoothU lam F ((t : AddCircle (1 : ℝ)), y)) volume :=
      ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
        (contDiff_smoothU_slice lam F
          (t : AddCircle (1 : ℝ))).continuous).integrable_of_hasCompactSupport
        (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right
    have hproj := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).integral_comp_comm hint
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) (smoothUAvg lam F t) = _
    rw [smoothUAvg, ← hproj]
    have hfun : (fun y : Euclid3 ↦
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j)
          (oseenUnitBallBump.normed volume y • smoothU lam F ((t : AddCircle (1 : ℝ)), y))) =
        fun y : Euclid3 ↦ (oseenUnitBallBump.normed volume y : ℂ) *
          trigPolyEval 1 F.I (fun k ↦ uMode lam F k j) ((t : AddCircle (1 : ℝ)), y) := by
      ext y; simp [Complex.real_smul]
    rw [hfun, integral_unitBallWeight_smul_trigPoly, piLp_finset_sum_apply]
    simp [c]
  have hcd : ContDiff ℝ 1 (smoothUAvg lam F) := by
    rw [heq]
    exact ContDiff.sum fun k _ ↦
      (contDiff_fourier_real k).smul (contDiff_const (c := c k))
  refine ⟨hcd, fun t ↦ ?_⟩
  have hderiv : HasDerivAt (smoothUAvg lam F)
      (∑ k ∈ F.I, (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
        (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ)) • c k) t := by
    rw [heq]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 := ((hasDerivAt_fourier (1 : ℝ) k t).smul_const (c k))
    refine h1.congr_deriv ?_
    congr 1
    simp only [Complex.ofReal_one, div_one]
    push_cast
    ring
  rw [hderiv.deriv]
  ext j
  have hint_wt : Integrable (fun y : Euclid3 ↦
      oseenUnitBallBump.normed volume y •
        smoothWt lam F ((t : AddCircle (1 : ℝ)), y)) volume :=
    ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
      ((continuous_smoothWt lam F).comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right
  have hproj := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).integral_comp_comm hint_wt
  change _ = (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j) _
  rw [← hproj]
  have hfun : (fun y : Euclid3 ↦
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j)
        (oseenUnitBallBump.normed volume y • smoothWt lam F ((t : AddCircle (1 : ℝ)), y))) =
      fun y : Euclid3 ↦ (oseenUnitBallBump.normed volume y : ℂ) *
        trigPolyEval 1 F.I (fun k ↦ wtMode lam F k j) ((t : AddCircle (1 : ℝ)), y) := by
    ext y; simp [Complex.real_smul]
  rw [hfun, integral_unitBallWeight_smul_trigPoly, piLp_finset_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, c]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwt_int : (∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * wtMode lam F k j y) =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) *
        ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * uMode lam F k j y := by
    rw [← integral_const_mul]
    congr 1; ext y
    rw [wtMode_apply]
    ring
  rw [hwt_int]
  ring

/-- $C^1$ smoothness and exact spatial-IBP time derivative of `smoothDuAvg`:
$(\frac{d}{dt} \int \eta(y) Du(t, y)\,dy)_{j,a} =
-\int (\partial_{x_a} \eta)(y) W_{t,j}(t, y)\,dy$. -/
theorem smoothDuAvg_contDiff_and_deriv (lam : ℝ) (F : AnnulusTrigPoly) :
    ContDiff ℝ 1 (smoothDuAvg lam F) ∧
      ∀ (t : ℝ) (j a : Fin 3),
        (deriv (smoothDuAvg lam F) t) (j, a) =
          -∫ y : Euclid3, (partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) *
            smoothWt lam F ((t : AddCircle (1 : ℝ)), y) j := by
  let c : ℤ → Mat3C := fun k ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * duMode lam F k p.1 p.2 y
  have heq : smoothDuAvg lam F = fun t : ℝ ↦
      ∑ k ∈ F.I, (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ) • c k := by
    ext t ⟨j, a⟩
    have hint : Integrable (fun y : Euclid3 ↦
        oseenUnitBallBump.normed volume y •
          smoothDu lam F ((t : AddCircle (1 : ℝ)), y)) volume :=
      ((oseenUnitBallBump.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.smul
        (contDiff_smoothDu_slice lam F
          (t : AddCircle (1 : ℝ))).continuous).integrable_of_hasCompactSupport
        (oseenUnitBallBump.hasCompactSupport_normed (μ := volume)).smul_right
    have hproj :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, a)).integral_comp_comm hint
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, a))
      (smoothDuAvg lam F t) = _
    rw [smoothDuAvg, ← hproj]
    have hfun : (fun y : Euclid3 ↦
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 × Fin 3 ↦ ℂ) (j, a))
          (oseenUnitBallBump.normed volume y • smoothDu lam F ((t : AddCircle (1 : ℝ)), y))) =
        fun y : Euclid3 ↦ (oseenUnitBallBump.normed volume y : ℂ) *
          trigPolyEval 1 F.I (fun k ↦ duMode lam F k j a) ((t : AddCircle (1 : ℝ)), y) := by
      ext y; simp [Complex.real_smul]
    rw [hfun, integral_unitBallWeight_smul_trigPoly, piLp_finset_sum_apply]
    simp [c]
  have hcd : ContDiff ℝ 1 (smoothDuAvg lam F) := by
    rw [heq]
    exact ContDiff.sum fun k _ ↦
      (contDiff_fourier_real k).smul (contDiff_const (c := c k))
  refine ⟨hcd, fun t j a ↦ ?_⟩
  have hderiv : HasDerivAt (smoothDuAvg lam F)
      (∑ k ∈ F.I, (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) *
        (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ)) • c k) t := by
    rw [heq]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 := (hasDerivAt_fourier (1 : ℝ) k t).smul_const (c k)
    refine h1.congr_deriv ?_
    congr 1
    simp only [Complex.ofReal_one, div_one]
    push_cast
    ring
  rw [hderiv.deriv, piLp_finset_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, c]
  have hibp : ∀ k : ℤ,
      (∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * duMode lam F k j a y) =
        -∫ y : Euclid3, (partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) *
          uMode lam F k j y := fun k ↦ by
    have hwd : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex a)
        (uMode lam F k j : Euclid3 → ℂ) (duMode lam F k j a : Euclid3 → ℂ) :=
      hasComplexWeakDeriv_unit_of_fderiv ((uMode lam F k j).smooth ⊤) a
        (fun x ↦ by
          rw [duMode_def]
          exact (lineDerivOp_single_apply a (uMode lam F k j) x).symm)
    have hη : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3)
        (oseenUnitBallBump.normed volume) :=
      ⟨oseenUnitBallBump.hasCompactSupport_normed (μ := volume),
        oseenUnitBallBump.contDiff_normed (μ := volume), Set.subset_univ _⟩
    have hres := hwd.setIntegral_mul_eq hη
    rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul, Measure.restrict_univ,
      multiIndexPartialDeriv_unitMultiIndex] at hres
    have hl : (∫ y : Euclid3, (uMode lam F k j y) *
          (partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ)) =
        ∫ y : Euclid3,
          (partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) * uMode lam F k j y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
    have hr : (∫ y : Euclid3,
          (duMode lam F k j a y) * (oseenUnitBallBump.normed volume y : ℂ)) =
        ∫ y : Euclid3, (oseenUnitBallBump.normed volume y : ℂ) * duMode lam F k j a y :=
      integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [hl, hr] at hres
    exact eq_of_sub_eq_zero (by linear_combination hres)
  simp_rw [hibp]
  have hwt_expand :
      (∫ y : Euclid3, (partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) *
          smoothWt lam F ((t : AddCircle (1 : ℝ)), y) j) =
        ∑ k ∈ F.I, (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ) *
          (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) *
            ∫ y : Euclid3,
              (partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) *
                uMode lam F k j y := by
    have hsupp_dη : HasCompactSupport (partialDerivReal a (oseenUnitBallBump.normed volume)) :=
      hasCompactSupport_partialDerivReal a
        (oseenUnitBallBump.hasCompactSupport_normed (μ := volume))
    have hcont_dη : Continuous (partialDerivReal a (oseenUnitBallBump.normed volume)) :=
      (contDiff_partialDerivReal a (oseenUnitBallBump.contDiff_normed (μ := volume))).continuous
    have hterm_int : ∀ k ∈ F.I, Integrable (fun y : Euclid3 ↦
        (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ) *
          (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) *
            ((partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) *
              uMode lam F k j y)) volume :=
      fun k _ ↦ (continuous_const.mul ((Complex.continuous_ofReal.comp hcont_dη).mul
        (uMode lam F k j).continuous)).integrable_of_hasCompactSupport
        ((hsupp_dη.comp_left Complex.ofReal_zero).mul_right.mul_left)
    have hfun : (fun y : Euclid3 ↦
          (partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) *
            smoothWt lam F ((t : AddCircle (1 : ℝ)), y) j) =
        fun y : Euclid3 ↦ ∑ k ∈ F.I,
          (fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) : ℂ) *
            (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) *
              ((partialDerivReal a (oseenUnitBallBump.normed volume) y : ℂ) *
                uMode lam F k j y) := by
      ext y
      simp only [smoothWt_apply, trigPolyEval_def, wtMode_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, integral_finsetSum F.I hterm_int]
    refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hwt_expand, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end WeakAndDistributional

end TauCeti.PDE
