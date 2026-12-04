/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.CasimirOperator.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic

import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Translation Invariance, Coincidence, and Commutation of Casimir Differential Operators

Let `G` be a finite-dimensional real smooth Lie group modeled on `(E, H, I)` with tangent Lie
algebra `GroupLieAlgebra I G = TangentSpace I (1 : G)`, and let
`B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)` be a nondegenerate bilinear form
(`hB : B.Nondegenerate`). Building on `PaperLib.Geometry.Lie.CasimirOperator.Basic`, this module
establishes under standard Lean axioms:

1. **One-sided translation invariance** (`leftCasimirOp_comp_mul_left`,
   `rightCasimirOp_comp_mul_right`) on local `C²` functions for arbitrary nondegenerate `B`.
2. **Local `C²` Clairaut identities** along multiplied exponential curves: commutation of left- and
   right-invariant directional derivatives and conjugation along `tangentAd g⁻¹`.
3. **Coincidence `rightCasimirOp = leftCasimirOp`** on local `C²` functions for symmetric
   `Ad(G)`-invariant forms, and on `[PreconnectedSpace G]` for symmetric `lieInvariant` forms.
4. **Bi-invariance and commutation** with all left- and right-invariant vector fields on local
   `C³` functions, together with an explicit witness on the disconnected group
   `GL₂(ℝ) = (Matrix (Fin 2) (Fin 2) ℝ)ˣ`.

## Main declarations

* `LieGroup.leftCasimirOp_comp_mul_left`, `LieGroup.rightCasimirOp_comp_mul_right`
* `LieGroup.mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute_at`,
  `LieGroup.mvfderiv_mulRightInvariantVectorField_eq_mulInvariantVectorField_tangentAd`
* `LieGroup.rightCasimirOp_eq_leftCasimirOp`,
  `LieGroup.bilinForm_lieInvariant_iff_tangentAd_invariant`,
  `LieGroup.rightCasimirOp_eq_leftCasimirOp_of_lieInvariant`
* `LieGroup.leftCasimirOp_comp_mul_right`, `LieGroup.rightCasimirOp_comp_mul_left`,
  `LieGroup.leftCasimirOp_comp_mul_right_of_lieInvariant`,
  `LieGroup.rightCasimirOp_comp_mul_left_of_lieInvariant`
* `LieGroup.mvfderiv_leftCasimirOp_mulRightInvariantVectorField`,
  `LieGroup.mvfderiv_rightCasimirOp_mulInvariantVectorField`,
  `LieGroup.mvfderiv_rightCasimirOp_mulRightInvariantVectorField`,
  `LieGroup.mvfderiv_leftCasimirOp_mulInvariantVectorField`,
  `LieGroup.mvfderiv_rightCasimirOp_mulRightInvariantVectorField_of_lieInvariant`,
  `LieGroup.mvfderiv_leftCasimirOp_mulInvariantVectorField_of_lieInvariant`
* `LieGroup.traceBilinForm_tangentAd_glTwo_invariant`,
  `LieGroup.leftCasimirOp_glTwo_trace_one_witness`
-/

public section

namespace LieGroup

open Bundle Filter Finset Function Manifold TauCeti TauCeti.Lie VectorField
open scoped ContDiff LieGroup Manifold Topology

noncomputable section

/-! ### One-Sided Invariance, Clairaut Identities, Coincidence, Bi-Invariance, and Commutation -/

section InvarianceAndClairaut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] in
private theorem mvfderiv_apply_congr_of_eventuallyEq {f₁ f₂ : G → ℝ}
    (V : ∀ x : G, TangentSpace I x) {g : G} (h : f₁ =ᶠ[𝓝 g] f₂) :
    mvfderiv I f₁ g (V g) = mvfderiv I f₂ g (V g) :=
  congrArg (fun L ↦ L (V g)) (h.mvfderiv_eq (I := I))

omit [FiniteDimensional ℝ E] in
private theorem contMDiffAt_mvfderiv_vf {n m : ℕ∞ω} {f : G → ℝ} {g : G}
    (hf : ContMDiffAt I 𝓘(ℝ) n f g) (hmn : m + 1 ≤ n) (hm : m ≤ ∞)
    (V : ∀ x : G, TangentSpace I x)
    (hV : ContMDiff I I.tangent ∞ fun x ↦ (V x : TangentBundle I G)) :
    ContMDiffAt I 𝓘(ℝ) m (fun x ↦ mvfderiv I f x (V x)) g :=
  (hf.contMDiffAt_mvfderiv_apply hmn).comp g (hV.contMDiffAt.of_le hm)

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_comp_mul_left_mulInvariantVectorField {h : G → ℝ} {a y : G}
    (hh : MDifferentiableAt I 𝓘(ℝ) h (a * y)) (v : GroupLieAlgebra I G) :
    mvfderiv I (fun x ↦ h (a * x)) y (mulInvariantVectorField v y) =
      mvfderiv I h (a * y) (mulInvariantVectorField v (a * y)) := by
  have hcomp := mfderiv_comp_apply y hh
    ((contMDiff_mul_left (I := I) (n := ∞) (a := a)).mdifferentiable (by simp) y)
    (mulInvariantVectorField v y)
  rw [mfderiv_mul_left_mulInvariantVectorField] at hcomp
  exact hcomp

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_mul_right_mulRightInvariantVectorField (a y : G)
    (v : GroupLieAlgebra I G) :
    mfderiv I I (fun x : G ↦ x * a) y (mulRightInvariantVectorField v y) =
      mulRightInvariantVectorField v (y * a) := by
  rw [mulRightInvariantVectorField_apply, mulRightInvariantVectorField_apply]
  rw [← mfderiv_comp_apply_of_eq (I' := I) (f := fun x : G ↦ x * y)
    (g := fun x : G ↦ x * a) (y := y) (1 : G)
    ((contMDiff_mul_right (I := I) (n := ∞)).mdifferentiable (by simp) _)
    ((contMDiff_mul_right (I := I) (n := ∞)).mdifferentiable (by simp) _) (by simp)]
  rw [show (fun x : G ↦ x * a) ∘ (fun x : G ↦ x * y) = (fun x : G ↦ x * (y * a)) from
    funext fun x ↦ by simp [mul_assoc]]

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_comp_mul_right_mulRightInvariantVectorField {h : G → ℝ} {a y : G}
    (hh : MDifferentiableAt I 𝓘(ℝ) h (y * a)) (v : GroupLieAlgebra I G) :
    mvfderiv I (fun x ↦ h (x * a)) y (mulRightInvariantVectorField v y) =
      mvfderiv I h (y * a) (mulRightInvariantVectorField v (y * a)) := by
  have hcomp := mfderiv_comp_apply y hh
    ((contMDiff_mul_right (I := I) (n := ∞) (a := a)).mdifferentiable (by simp) y)
    (mulRightInvariantVectorField v y)
  rw [mvfderiv_mul_right_mulRightInvariantVectorField] at hcomp
  exact hcomp

/-- Left-invariance of `leftCasimirOp` on functions `C²` at `a * g`. -/
theorem leftCasimirOp_comp_mul_left (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : B.Nondegenerate) {f : G → ℝ} {a g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (a * g)) :
    leftCasimirOp I B hB (fun x ↦ f (a * x)) g = leftCasimirOp I B hB f (a * g) := by
  rw [leftCasimirOp_def, leftCasimirOp_def]
  have hdiff_nhds : ∀ᶠ x in 𝓝 g, MDifferentiableAt I 𝓘(ℝ) f (a * x) :=
    ((contMDiff_mul_left (I := I) (n := ∞) (a := a)).continuous.continuousAt).eventually
      (hf.eventually_mdifferentiableAt two_ne_zero)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun x ↦ mvfderiv I (fun z ↦ f (a * z)) x
        (mulInvariantVectorField (Module.finBasis ℝ (GroupLieAlgebra I G) i) x)) =ᶠ[𝓝 g]
      fun x ↦ mvfderiv I f (a * x)
        (mulInvariantVectorField (Module.finBasis ℝ (GroupLieAlgebra I G) i) (a * x)) :=
    hdiff_nhds.mono fun x hx ↦ mvfderiv_comp_mul_left_mulInvariantVectorField hx _
  rw [mvfderiv_apply_congr_of_eventuallyEq _ hev]
  have hd := (contMDiffAt_mvfderiv_vf hf (m := 1) (by norm_num) (by simp)
    (mulInvariantVectorField (Module.finBasis ℝ (GroupLieAlgebra I G) i))
    (contMDiff_mulInvariantVectorField_infty _)).mdifferentiableAt one_ne_zero
  exact mvfderiv_comp_mul_left_mulInvariantVectorField hd _

/-- Right-invariance of `rightCasimirOp` on functions `C²` at `g * a`. -/
theorem rightCasimirOp_comp_mul_right (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : B.Nondegenerate) {f : G → ℝ} {a g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (g * a)) :
    rightCasimirOp I B hB (fun x ↦ f (x * a)) g = rightCasimirOp I B hB f (g * a) := by
  rw [rightCasimirOp_def, rightCasimirOp_def]
  have hdiff_nhds : ∀ᶠ x in 𝓝 g, MDifferentiableAt I 𝓘(ℝ) f (x * a) :=
    ((contMDiff_mul_right (I := I) (n := ∞) (a := a)).continuous.continuousAt).eventually
      (hf.eventually_mdifferentiableAt two_ne_zero)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun x ↦ mvfderiv I (fun z ↦ f (z * a)) x
        (mulRightInvariantVectorField (Module.finBasis ℝ (GroupLieAlgebra I G) i) x)) =ᶠ[𝓝 g]
      fun x ↦ mvfderiv I f (x * a)
        (mulRightInvariantVectorField (Module.finBasis ℝ (GroupLieAlgebra I G) i) (x * a)) :=
    hdiff_nhds.mono fun x hx ↦ mvfderiv_comp_mul_right_mulRightInvariantVectorField hx _
  rw [mvfderiv_apply_congr_of_eventuallyEq _ hev]
  have hd := (contMDiffAt_mvfderiv_vf hf (m := 1) (by norm_num) (by simp)
    (mulRightInvariantVectorField (Module.finBasis ℝ (GroupLieAlgebra I G) i))
    (contMDiff_mulRightInvariantVectorField_infty _)).mdifferentiableAt one_ne_zero
  exact mvfderiv_comp_mul_right_mulRightInvariantVectorField hd _

/-- Local `C²` commutation of left- and right-invariant vector fields at `g`. -/
theorem mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute_at
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f g) (X Y : GroupLieAlgebra I G) :
    mvfderiv I (fun x ↦ mvfderiv I f x (mulInvariantVectorField Y x)) g
        (mulRightInvariantVectorField X g) =
      mvfderiv I (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField X x)) g
        (mulInvariantVectorField Y g) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : _root_.IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let γX : ℝ → G := fun s ↦ mulInvariantExp (I := I) (G := G) (s • X)
  let γY : ℝ → G := fun t ↦ mulInvariantExp (I := I) (G := G) (t • Y)
  let F : ℝ × ℝ → ℝ := fun p ↦ f (γX p.1 * g * γY p.2)
  have hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ γX p.1 * g * γY p.2) :=
    contMDiff_mulInvariantExp_smul_mul_mul_mulInvariantExp_smul g X Y
  have hF : ContDiffAt ℝ 2 F (0, 0) := contMDiffAt_iff_contDiffAt.mp
    ((hf.of_le le_rfl).comp_of_eq (hγ.contMDiffAt.of_le (by simp)) (by simp [γX, γY]))
  have hmixed := deriv_spatialFDeriv_apply (F := F) (x := (0 : ℝ)) (w := (1 : ℝ))
    (by simpa [minSmoothness_of_isRCLikeNormedField] using hF)
  have hdiff_nhds := hf.eventually_mdifferentiableAt two_ne_zero
  have hF_diff : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), DifferentiableAt ℝ F p :=
    ((hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero)
  have hspace_ev : (fun s ↦ spatialFDeriv (𝕜 := ℝ) F 0 s 1) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ mvfderiv I f (γX s * g) (mulInvariantVectorField Y (γX s * g)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ γX s * g) 0 :=
      ((contMDiff_mulInvariantExp_smul (I := I) (G := G) X).continuous.mul
        continuous_const).continuousAt
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hF_diff,
      hcont.eventually (by simpa [γX] using hdiff_nhds)] with s hs hfs
    exact (hasFDerivAt_timeSlice hs).hasDerivAt.unique
      (hfs.hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero Y)
  have htime_ev : timeFDeriv F 0 =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ mvfderiv I f (g * γY t) (mulRightInvariantVectorField X (g * γY t)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ g * γY t) 0 :=
      (continuous_const.mul
        (contMDiff_mulInvariantExp_smul (I := I) (G := G) Y).continuous).continuousAt
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hF_diff,
      hcont.eventually (by simpa [γY] using hdiff_nhds)] with t ht hft
    have h2 : HasDerivAt (fun s ↦ F (s, t))
        ((mfderiv I 𝓘(ℝ) f (g * γY t)) (mulRightInvariantVectorField X (g * γY t))) 0 := by
      rw [show (fun s ↦ F (s, t)) = fun s ↦ f (γX s * (g * γY t)) from
        funext fun s ↦ by simp only [F, mul_assoc]]
      exact hft.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_mul_zero X
    exact (hasDerivAt_parameterCurve ht).unique h2
  rw [hspace_ev.deriv_eq, htime_ev.fderiv_eq, fderiv_apply_one_eq_deriv] at hmixed
  have hLY := (contMDiffAt_mvfderiv_vf hf (m := 1) (by norm_num) (by simp)
    (mulInvariantVectorField Y) (contMDiff_mulInvariantVectorField_infty Y)).mdifferentiableAt
    one_ne_zero |>.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_mul_zero X
  have hRX := (contMDiffAt_mvfderiv_vf hf (m := 1) (by norm_num) (by simp)
    (mulRightInvariantVectorField X)
    (contMDiff_mulRightInvariantVectorField_infty X)).mdifferentiableAt
    one_ne_zero |>.hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero Y
  rw [hLY.deriv, hRX.deriv] at hmixed
  exact hmixed

/-- Local `C²` conjugation identity for right- and left-invariant second derivatives. -/
theorem mvfderiv_mulRightInvariantVectorField_eq_mulInvariantVectorField_tangentAd
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f g) (X Z : GroupLieAlgebra I G) :
    mvfderiv I (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField X x)) g
        (mulRightInvariantVectorField Z g) =
      mvfderiv I (fun x ↦ mvfderiv I f x
          (mulInvariantVectorField (tangentAd (I := I) g⁻¹ Z) x)) g
        (mulInvariantVectorField (tangentAd (I := I) g⁻¹ X) g) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : _root_.IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let Y := tangentAd (I := I) g⁻¹ X
  let W := tangentAd (I := I) g⁻¹ Z
  let γX : ℝ → G := fun t ↦ mulInvariantExp (I := I) (G := G) (t • X)
  let γZ : ℝ → G := fun s ↦ mulInvariantExp (I := I) (G := G) (s • Z)
  let γY : ℝ → G := fun t ↦ mulInvariantExp (I := I) (G := G) (t • Y)
  let γW : ℝ → G := fun s ↦ mulInvariantExp (I := I) (G := G) (s • W)
  let F : ℝ × ℝ → ℝ := fun p ↦ f (γX p.2 * γZ p.1 * g)
  have hγX := contMDiff_mulInvariantExp_smul (I := I) (G := G) X
  have hγZ := contMDiff_mulInvariantExp_smul (I := I) (G := G) Z
  have hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ γX p.2 * γZ p.1 * g) :=
    (contMDiff_prod_modelWithCornersSelf_iff (I' := I)).mp
      (((hγX.comp contMDiff_snd).mul (hγZ.comp contMDiff_fst)).mul contMDiff_const)
  have hF : ContDiffAt ℝ 2 F (0, 0) := contMDiffAt_iff_contDiffAt.mp
    ((hf.of_le le_rfl).comp_of_eq (hγ.contMDiffAt.of_le (by simp)) (by simp [γX, γZ]))
  have hconjX : ∀ t : ℝ, g⁻¹ * γX t * g = γY t := fun t ↦ by
    have h := conj_mulInvariantExp (I := I) g⁻¹ (t • X)
    simp only [inv_inv, map_smul] at h; exact h
  have hconjZ : ∀ s : ℝ, g⁻¹ * γZ s * g = γW s := fun s ↦ by
    have h := conj_mulInvariantExp (I := I) g⁻¹ (s • Z)
    simp only [inv_inv, map_smul] at h; exact h
  have hF_eq : ∀ s t : ℝ, F (s, t) = f (g * γY t * γW s) := fun s t ↦ by
    simp only [F, ← hconjX t, ← hconjZ s]; group
  have hmixed := deriv_spatialFDeriv_apply (F := F) (x := (0 : ℝ)) (w := (1 : ℝ))
    (by simpa [minSmoothness_of_isRCLikeNormedField] using hF)
  have hdiff_nhds := hf.eventually_mdifferentiableAt two_ne_zero
  have hF_diff : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), DifferentiableAt ℝ F p :=
    ((hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt two_ne_zero)
  have hspace_ev : (fun s ↦ spatialFDeriv (𝕜 := ℝ) F 0 s 1) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ mvfderiv I f (γZ s * g) (mulRightInvariantVectorField X (γZ s * g)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ γZ s * g) 0 :=
      (hγZ.continuous.mul continuous_const).continuousAt
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hF_diff,
      hcont.eventually (by simpa [γZ] using hdiff_nhds)] with s hs hfs
    have h2 : HasDerivAt (fun t ↦ F (s, t))
        ((mfderiv I 𝓘(ℝ) f (γZ s * g)) (mulRightInvariantVectorField X (γZ s * g))) 0 := by
      rw [show (fun t ↦ F (s, t)) = fun t ↦ f (γX t * (γZ s * g)) from
        funext fun t ↦ by simp only [F, mul_assoc]]
      exact hfs.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_mul_zero X
    exact (hasFDerivAt_timeSlice hs).hasDerivAt.unique h2
  have htime_ev : timeFDeriv F 0 =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ mvfderiv I f (g * γY t) (mulInvariantVectorField W (g * γY t)) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ g * γY t) 0 :=
      (continuous_const.mul
        (contMDiff_mulInvariantExp_smul (I := I) (G := G) Y).continuous).continuousAt
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hF_diff,
      hcont.eventually (by simpa [γY] using hdiff_nhds)] with t ht hft
    have h2 : HasDerivAt (fun s ↦ F (s, t))
        ((mfderiv I 𝓘(ℝ) f (g * γY t)) (mulInvariantVectorField W (g * γY t))) 0 := by
      rw [show (fun s ↦ F (s, t)) = fun s ↦ f ((g * γY t) * γW s) from funext fun s ↦ hF_eq s t]
      exact hft.hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero W
    exact (hasDerivAt_parameterCurve ht).unique h2
  rw [hspace_ev.deriv_eq, htime_ev.fderiv_eq, fderiv_apply_one_eq_deriv] at hmixed
  have hRX := (contMDiffAt_mvfderiv_vf hf (m := 1) (by norm_num) (by simp)
    (mulRightInvariantVectorField X)
    (contMDiff_mulRightInvariantVectorField_infty X)).mdifferentiableAt
    one_ne_zero |>.hasMFDerivAt.hasDerivAt_comp_mulInvariantExp_smul_mul_zero Z
  have hLW := (contMDiffAt_mvfderiv_vf hf (m := 1) (by norm_num) (by simp)
    (mulInvariantVectorField W) (contMDiff_mulInvariantVectorField_infty W)).mdifferentiableAt
    one_ne_zero |>.hasMFDerivAt.hasDerivAt_comp_mul_mulInvariantExp_smul_zero Y
  rw [hRX.deriv, hLW.deriv] at hmixed
  exact hmixed

/-- Coincidence of right- and left-invariant Casimir differential operators: if `B` is
nondegenerate, symmetric, and `Ad(G)`-invariant on `GroupLieAlgebra I G`, then for every `g : G`
and every `f : G → ℝ` of class `C²` at `g`, `rightCasimirOp I B hB f g = leftCasimirOp I B hB f g`.
-/
theorem rightCasimirOp_eq_leftCasimirOp (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_Ad : ∀ (h : G) (X Y : GroupLieAlgebra I G),
      B (tangentAd (I := I) h X) (tangentAd (I := I) h Y) = B X Y)
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f g) :
    rightCasimirOp I B hB f g = leftCasimirOp I B hB f g := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : T2Space G := I.t2Space_of_lieGroup ∞
  set b := Module.finBasis ℝ (GroupLieAlgebra I G)
  let c : Module.Basis (Fin (Module.finrank ℝ (GroupLieAlgebra I G))) ℝ (GroupLieAlgebra I G) :=
    b.map (tangentAd (I := I) g⁻¹).toLinearEquiv
  have hc_dual : ⇑(B.dualBasis hB c) = fun i ↦ tangentAd (I := I) g⁻¹ (B.dualBasis hB b i) := by
    refine (B.dualBasis_eq_iff hB c _).mpr fun i j ↦ ?_
    simp only [c, Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv, hB_Ad g⁻¹]
    exact B.apply_dualBasis_left hB b i j
  rw [rightCasimirOp_def, leftCasimirOp_eq_sum_symm B hB hB_symm hf c]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [congrFun hc_dual i]
  exact mvfderiv_mulRightInvariantVectorField_eq_mulInvariantVectorField_tangentAd hf (b i)
    (B.dualBasis hB b i)

/-- Equivalence of infinitesimal invariance and `Ad(G)`-invariance on a preconnected
finite-dimensional real smooth Lie group for any bilinear form on `GroupLieAlgebra I G`. -/
theorem bilinForm_lieInvariant_iff_tangentAd_invariant [PreconnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) :
    B.lieInvariant (GroupLieAlgebra I G) ↔
      ∀ (g : G) (X Y : GroupLieAlgebra I G),
        B (tangentAd (I := I) g X) (tangentAd (I := I) g Y) = B X Y := by
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  let bc : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ :=
    LinearMap.toContinuousBilinearMap B
  have hbc : bc.toBilinForm = B := LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap B
  have hiff := lieInvariant_iff_adjoint_invariant (I := I) (G := G) (b := bc)
  rw [hbc] at hiff
  refine hiff.trans ⟨fun h g X Y ↦ ?_, fun h g X Y ↦ ?_⟩
  · simpa only [bc, ← tangentAd_apply, LinearMap.toContinuousBilinearMap_apply] using h g X Y
  · simpa only [bc, tangentAd_apply, LinearMap.toContinuousBilinearMap_apply] using h g X Y

/-- Coincidence of right- and left-invariant Casimir differential operators on a preconnected
Lie group for any nondegenerate symmetric `lieInvariant` bilinear form `B`. -/
theorem rightCasimirOp_eq_leftCasimirOp_of_lieInvariant [PreconnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant (GroupLieAlgebra I G))
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f g) :
    rightCasimirOp I B hB f g = leftCasimirOp I B hB f g :=
  rightCasimirOp_eq_leftCasimirOp B hB hB_symm
    ((bilinForm_lieInvariant_iff_tangentAd_invariant B).mp hB_inv) hf

/-- Right-invariance of `leftCasimirOp` (hence bi-invariance) for `B` symmetric and
`Ad(G)`-invariant and `f` of class `C²` at `g * a`. -/
theorem leftCasimirOp_comp_mul_right (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_Ad : ∀ (h : G) (X Y : GroupLieAlgebra I G),
      B (tangentAd (I := I) h X) (tangentAd (I := I) h Y) = B X Y)
    {f : G → ℝ} {a g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (g * a)) :
    leftCasimirOp I B hB (fun x ↦ f (x * a)) g = leftCasimirOp I B hB f (g * a) := by
  have hf_comp : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ f (x * a)) g :=
    hf.comp g ((contMDiff_mul_right (I := I) (n := ∞) (a := a)).contMDiffAt.of_le (by simp))
  rw [← rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hf_comp,
    rightCasimirOp_comp_mul_right B hB hf,
    rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hf]

/-- Left-invariance of `rightCasimirOp` (hence bi-invariance) for `B` symmetric and
`Ad(G)`-invariant and `f` of class `C²` at `a * g`. -/
theorem rightCasimirOp_comp_mul_left (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_Ad : ∀ (h : G) (X Y : GroupLieAlgebra I G),
      B (tangentAd (I := I) h X) (tangentAd (I := I) h Y) = B X Y)
    {f : G → ℝ} {a g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (a * g)) :
    rightCasimirOp I B hB (fun x ↦ f (a * x)) g = rightCasimirOp I B hB f (a * g) := by
  have hf_comp : ContMDiffAt I 𝓘(ℝ) 2 (fun x ↦ f (a * x)) g :=
    hf.comp g ((contMDiff_mul_left (I := I) (n := ∞) (a := a)).contMDiffAt.of_le (by simp))
  rw [rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hf_comp,
    leftCasimirOp_comp_mul_left B hB hf,
    ← rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hf]

/-- Right-invariance of `leftCasimirOp` on a preconnected Lie group for a symmetric
`lieInvariant` bilinear form `B`. -/
theorem leftCasimirOp_comp_mul_right_of_lieInvariant [PreconnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant (GroupLieAlgebra I G))
    {f : G → ℝ} {a g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (g * a)) :
    leftCasimirOp I B hB (fun x ↦ f (x * a)) g = leftCasimirOp I B hB f (g * a) :=
  leftCasimirOp_comp_mul_right B hB hB_symm
    ((bilinForm_lieInvariant_iff_tangentAd_invariant B).mp hB_inv) hf

/-- Left-invariance of `rightCasimirOp` on a preconnected Lie group for a symmetric
`lieInvariant` bilinear form `B`. -/
theorem rightCasimirOp_comp_mul_left_of_lieInvariant [PreconnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant (GroupLieAlgebra I G))
    {f : G → ℝ} {a g : G} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (a * g)) :
    rightCasimirOp I B hB (fun x ↦ f (a * x)) g = rightCasimirOp I B hB f (a * g) :=
  rightCasimirOp_comp_mul_left B hB hB_symm
    ((bilinForm_lieInvariant_iff_tangentAd_invariant B).mp hB_inv) hf

/-- Commutation of `leftCasimirOp` with every right-invariant vector field on functions `C³` at `g`,
without requiring symmetry or invariance of `B`. -/
theorem mvfderiv_leftCasimirOp_mulRightInvariantVectorField
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate)
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 3 f g) (X : GroupLieAlgebra I G) :
    mvfderiv I (leftCasimirOp I B hB f) g (mulRightInvariantVectorField X g) =
      leftCasimirOp I B hB (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField X x)) g := by
  set b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hf_nhds : ∀ᶠ y in 𝓝 g, ContMDiffAt I 𝓘(ℝ) 2 f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (by norm_num)))
  have hsum_diff : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))),
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I (fun x ↦ mvfderiv I f x
          (mulInvariantVectorField (b i) x)) y
        (mulInvariantVectorField (B.dualBasis hB b i) y)) g := fun i _ ↦
    (contMDiffAt_mvfderiv_vf
      (contMDiffAt_mvfderiv_vf hf (m := 2) (by norm_num) (by simp) _
        (contMDiff_mulInvariantVectorField_infty _))
      (m := 1) (by norm_num) (by simp) _
      (contMDiff_mulInvariantVectorField_infty _)).mdifferentiableAt one_ne_zero
  have hfun : leftCasimirOp I B hB f = fun y ↦ ∑ i, mvfderiv I (fun x ↦ mvfderiv I f x
      (mulInvariantVectorField (b i) x)) y (mulInvariantVectorField (B.dualBasis hB b i) y) :=
    funext fun y ↦ leftCasimirOp_def I B hB f y
  rw [hfun, TauCeti.mvfderiv_fun_sum hsum_diff, FunLike.coe_sum, Finset.sum_apply,
    leftCasimirOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute_at
    (contMDiffAt_mvfderiv_vf hf (m := 2) (by norm_num) (by simp) (mulInvariantVectorField (b i))
      (contMDiff_mulInvariantVectorField_infty _)) X (B.dualBasis hB b i)
  have hev : (fun y ↦ mvfderiv I (fun x ↦ mvfderiv I f x (mulInvariantVectorField (b i) x)) y
        (mulRightInvariantVectorField X y)) =ᶠ[𝓝 g]
      fun y ↦ mvfderiv I (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField X x)) y
        (mulInvariantVectorField (b i) y) :=
    hf_nhds.mono fun y hy ↦
      mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute_at hy X (b i)
  exact h1.trans (mvfderiv_apply_congr_of_eventuallyEq (mulInvariantVectorField _) hev)

/-- Commutation of `rightCasimirOp` with every left-invariant vector field on functions `C³` at `g`,
without requiring symmetry or invariance of `B`. -/
theorem mvfderiv_rightCasimirOp_mulInvariantVectorField
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate)
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 3 f g) (Y : GroupLieAlgebra I G) :
    mvfderiv I (rightCasimirOp I B hB f) g (mulInvariantVectorField Y g) =
      rightCasimirOp I B hB (fun x ↦ mvfderiv I f x (mulInvariantVectorField Y x)) g := by
  set b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hf_nhds : ∀ᶠ y in 𝓝 g, ContMDiffAt I 𝓘(ℝ) 2 f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (by norm_num)))
  have hsum_diff : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))),
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I (fun x ↦ mvfderiv I f x
          (mulRightInvariantVectorField (b i) x)) y
        (mulRightInvariantVectorField (B.dualBasis hB b i) y)) g := fun i _ ↦
    (contMDiffAt_mvfderiv_vf
      (contMDiffAt_mvfderiv_vf hf (m := 2) (by norm_num) (by simp) _
        (contMDiff_mulRightInvariantVectorField_infty _))
      (m := 1) (by norm_num) (by simp) _
      (contMDiff_mulRightInvariantVectorField_infty _)).mdifferentiableAt one_ne_zero
  have hfun : rightCasimirOp I B hB f = fun y ↦ ∑ i, mvfderiv I (fun x ↦ mvfderiv I f x
      (mulRightInvariantVectorField (b i) x)) y
      (mulRightInvariantVectorField (B.dualBasis hB b i) y) :=
    funext fun y ↦ rightCasimirOp_def I B hB f y
  rw [hfun, TauCeti.mvfderiv_fun_sum hsum_diff, FunLike.coe_sum, Finset.sum_apply,
    rightCasimirOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := (mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute_at
    (contMDiffAt_mvfderiv_vf hf (m := 2) (by norm_num) (by simp)
      (mulRightInvariantVectorField (b i))
      (contMDiff_mulRightInvariantVectorField_infty _)) (B.dualBasis hB b i) Y).symm
  have hev : (fun y ↦ mvfderiv I (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField (b i) x)) y
        (mulInvariantVectorField Y y)) =ᶠ[𝓝 g]
      fun y ↦ mvfderiv I (fun x ↦ mvfderiv I f x (mulInvariantVectorField Y x)) y
        (mulRightInvariantVectorField (b i) y) :=
    hf_nhds.mono fun y hy ↦
      (mvfderiv_mulRightInvariantVectorField_mulInvariantVectorField_commute_at hy (b i) Y).symm
  exact h1.trans (mvfderiv_apply_congr_of_eventuallyEq (mulRightInvariantVectorField _) hev)

/-- Commutation of `rightCasimirOp` with every right-invariant vector field when `B` is symmetric
and `Ad(G)`-invariant and `f` is `C³` at `g`. -/
theorem mvfderiv_rightCasimirOp_mulRightInvariantVectorField
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_Ad : ∀ (h : G) (X Y : GroupLieAlgebra I G),
      B (tangentAd (I := I) h X) (tangentAd (I := I) h Y) = B X Y)
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 3 f g) (X : GroupLieAlgebra I G) :
    mvfderiv I (rightCasimirOp I B hB f) g (mulRightInvariantVectorField X g) =
      rightCasimirOp I B hB (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField X x)) g := by
  have hf_nhds : ∀ᶠ y in 𝓝 g, ContMDiffAt I 𝓘(ℝ) 2 f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (by norm_num)))
  have hev : rightCasimirOp I B hB f =ᶠ[𝓝 g] leftCasimirOp I B hB f :=
    hf_nhds.mono fun _ hy ↦ rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hy
  have hRX_c2 : ContMDiffAt I 𝓘(ℝ) 2
      (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField X x)) g :=
    contMDiffAt_mvfderiv_vf hf (m := 2) (by norm_num) (by simp) _
      (contMDiff_mulRightInvariantVectorField_infty _)
  rw [mvfderiv_apply_congr_of_eventuallyEq _ hev,
    mvfderiv_leftCasimirOp_mulRightInvariantVectorField B hB hf X,
    rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hRX_c2]

/-- Commutation of `leftCasimirOp` with every left-invariant vector field when `B` is symmetric
and `Ad(G)`-invariant and `f` is `C³` at `g`. -/
theorem mvfderiv_leftCasimirOp_mulInvariantVectorField
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_Ad : ∀ (h : G) (X Y : GroupLieAlgebra I G),
      B (tangentAd (I := I) h X) (tangentAd (I := I) h Y) = B X Y)
    {f : G → ℝ} {g : G} (hf : ContMDiffAt I 𝓘(ℝ) 3 f g) (Y : GroupLieAlgebra I G) :
    mvfderiv I (leftCasimirOp I B hB f) g (mulInvariantVectorField Y g) =
      leftCasimirOp I B hB (fun x ↦ mvfderiv I f x (mulInvariantVectorField Y x)) g := by
  have hf_nhds : ∀ᶠ y in 𝓝 g, ContMDiffAt I 𝓘(ℝ) 2 f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (by norm_num)))
  have hev : leftCasimirOp I B hB f =ᶠ[𝓝 g] rightCasimirOp I B hB f :=
    hf_nhds.mono fun _ hy ↦ (rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hy).symm
  have hLY_c2 : ContMDiffAt I 𝓘(ℝ) 2
      (fun x ↦ mvfderiv I f x (mulInvariantVectorField Y x)) g :=
    contMDiffAt_mvfderiv_vf hf (m := 2) (by norm_num) (by simp) _
      (contMDiff_mulInvariantVectorField_infty _)
  rw [mvfderiv_apply_congr_of_eventuallyEq _ hev,
    mvfderiv_rightCasimirOp_mulInvariantVectorField B hB hf Y,
    ← rightCasimirOp_eq_leftCasimirOp B hB hB_symm hB_Ad hLY_c2]

/-- Commutation of `rightCasimirOp` with right-invariant vector fields on a preconnected Lie
group for a symmetric `lieInvariant` bilinear form `B`. -/
theorem mvfderiv_rightCasimirOp_mulRightInvariantVectorField_of_lieInvariant [PreconnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant (GroupLieAlgebra I G)) {f : G → ℝ} {g : G}
    (hf : ContMDiffAt I 𝓘(ℝ) 3 f g) (X : GroupLieAlgebra I G) :
    mvfderiv I (rightCasimirOp I B hB f) g (mulRightInvariantVectorField X g) =
      rightCasimirOp I B hB (fun x ↦ mvfderiv I f x (mulRightInvariantVectorField X x)) g :=
  mvfderiv_rightCasimirOp_mulRightInvariantVectorField B hB hB_symm
    ((bilinForm_lieInvariant_iff_tangentAd_invariant B).mp hB_inv) hf X

/-- Commutation of `leftCasimirOp` with left-invariant vector fields on a preconnected Lie
group for a symmetric `lieInvariant` bilinear form `B`. -/
theorem mvfderiv_leftCasimirOp_mulInvariantVectorField_of_lieInvariant [PreconnectedSpace G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant (GroupLieAlgebra I G)) {f : G → ℝ} {g : G}
    (hf : ContMDiffAt I 𝓘(ℝ) 3 f g) (Y : GroupLieAlgebra I G) :
    mvfderiv I (leftCasimirOp I B hB f) g (mulInvariantVectorField Y g) =
      leftCasimirOp I B hB (fun x ↦ mvfderiv I f x (mulInvariantVectorField Y x)) g :=
  mvfderiv_leftCasimirOp_mulInvariantVectorField B hB hB_symm
    ((bilinForm_lieInvariant_iff_tangentAd_invariant B).mp hB_inv) hf Y

end InvarianceAndClairaut

/-! ### Concrete Disconnected Lie-Group Witness on `GL₂(ℝ)` -/

section Witness
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- On `GL₂(ℝ) = (Matrix (Fin 2) (Fin 2) ℝ)ˣ`, the matrix trace form on `GroupLieAlgebra` is
invariant under `tangentAd g` for every `g : GL₂(ℝ)`. -/
theorem traceBilinForm_tangentAd_glTwo_invariant (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
    (X Y : GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :
    TauCeti.traceBilinForm ℝ (Fin 2) (tangentAd (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) g X)
        (tangentAd (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)) g Y) =
      TauCeti.traceBilinForm ℝ (Fin 2) X Y := by
  have : CompleteSpace M₂ := FiniteDimensional.completeSpace ℝ M₂
  let X' : M₂ := X; let Y' : M₂ := Y
  have hX : (tangentAd (I := 𝓘(ℝ, M₂)) g X : M₂) = (g : M₂) * X' * ((g⁻¹ : M₂ˣ) : M₂) :=
    tangentAd_units g X'
  have hY : (tangentAd (I := 𝓘(ℝ, M₂)) g Y : M₂) = (g : M₂) * Y' * ((g⁻¹ : M₂ˣ) : M₂) :=
    tangentAd_units g Y'
  change TauCeti.traceBilinForm ℝ (Fin 2) (tangentAd (I := 𝓘(ℝ, M₂)) g X : M₂)
      (tangentAd (I := 𝓘(ℝ, M₂)) g Y : M₂) = TauCeti.traceBilinForm ℝ (Fin 2) X' Y'
  rw [hX, hY, TauCeti.traceBilinForm_apply, TauCeti.traceBilinForm_apply]
  have hmul : ((g : M₂) * X' * ((g⁻¹ : M₂ˣ) : M₂)) * ((g : M₂) * Y' * ((g⁻¹ : M₂ˣ) : M₂)) =
      (g : M₂) * (X' * Y') * ((g⁻¹ : M₂ˣ) : M₂) := by
    simp only [mul_assoc]; congr 2
    rw [← mul_assoc ((g⁻¹ : M₂ˣ) : M₂), ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hmul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Concrete Lie-group witness on `GL₂(ℝ)`: for the trace bilinear form on
`GL₂(ℝ) = (Matrix (Fin 2) (Fin 2) ℝ)ˣ` and `g ↦ (g : Matrix _ _ ℝ).trace`, both `leftCasimirOp`
and `rightCasimirOp` evaluate to `4` at `1`. -/
theorem leftCasimirOp_glTwo_trace_one_witness :
    let B : LinearMap.BilinForm ℝ
        (GroupLieAlgebra 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :=
      TauCeti.traceBilinForm ℝ (Fin 2)
    let hB : B.Nondegenerate := TauCeti.traceBilinForm_nondegenerate ℝ (Fin 2)
    let f : (Matrix (Fin 2) (Fin 2) ℝ)ˣ → ℝ := fun g ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).trace
    leftCasimirOp 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) B hB f 1 = 4 ∧
      rightCasimirOp 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) B hB f 1 = 4 := by
  have : CompleteSpace M₂ := FiniteDimensional.completeSpace ℝ M₂
  have : T2Space M₂ˣ := ModelWithCorners.t2Space_of_lieGroup 𝓘(ℝ, M₂) ∞
  let B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ) := TauCeti.traceBilinForm ℝ (Fin 2)
  have hB : B.Nondegenerate := TauCeti.traceBilinForm_nondegenerate ℝ (Fin 2)
  let f : M₂ˣ → ℝ := fun g ↦ (g : M₂).trace
  let trCLM : M₂ →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin 2) ℝ ℝ).toContinuousLinearMap
  have hf_smooth : ContMDiff 𝓘(ℝ, M₂) 𝓘(ℝ) ∞ f := trCLM.contMDiff.comp Units.contMDiff_val
  have hexp_eq (Z : M₂) (t : ℝ) :
      mulInvariantExp (I := 𝓘(ℝ, M₂)) (G := M₂ˣ) (t • (Z : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ)) =
        TauCeti.expUnitHom Z (Multiplicative.ofAdd t) := by
    let Zg : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ := Z
    have h1 : mulInvariantExp (I := 𝓘(ℝ, M₂)) (G := M₂ˣ) (t • Zg) =
        mulInvariantOneParameterSubgroup (I := 𝓘(ℝ, M₂)) (G := M₂ˣ) Zg (Multiplicative.ofAdd t) :=
      by rw [mulInvariantOneParameterSubgroup_apply, mulInvariantExp_smul]
    exact h1.trans (DFunLike.congr_fun
      (mulInvariantOneParameterSubgroup_eq_expUnitHom (R := M₂) Z) (Multiplicative.ofAdd t))
  have hfirst (X : M₂) (x : M₂ˣ) :
      mvfderiv 𝓘(ℝ, M₂) f x
          (mulInvariantVectorField (I := 𝓘(ℝ, M₂)) (X : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ) x) =
        ((x : M₂) * X).trace := by
    have hd := (hf_smooth.mdifferentiable (by simp) x).hasMFDerivAt
      |>.hasDerivAt_comp_mul_mulInvariantExp_smul_zero (X : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ)
    have hde : HasDerivAt
        (fun t : ℝ ↦ ((x : M₂) * (TauCeti.expUnitHom X (Multiplicative.ofAdd t) : M₂)).trace)
        ((x : M₂) * X).trace 0 :=
      trCLM.hasFDerivAt.comp_hasDerivAt 0
        ((TauCeti.hasDerivAt_expUnitHom_val_zero X).const_mul (x : M₂))
    have hfg : (fun t : ℝ ↦ f (x * mulInvariantExp (I := 𝓘(ℝ, M₂)) (G := M₂ˣ)
          (t • (X : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ)))) =
        fun t : ℝ ↦ ((x : M₂) * (TauCeti.expUnitHom X (Multiplicative.ofAdd t) : M₂)).trace :=
      funext fun t ↦ by simp only [f, hexp_eq, Units.val_mul]
    exact hd.deriv.symm.trans ((congrArg (fun g ↦ deriv g 0) hfg).trans hde.deriv)
  have hsecond (X Y : M₂) :
      mvfderiv 𝓘(ℝ, M₂) (fun x ↦ mvfderiv 𝓘(ℝ, M₂) f x
          (mulInvariantVectorField (I := 𝓘(ℝ, M₂)) (X : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ) x))
        1 (mulInvariantVectorField (I := 𝓘(ℝ, M₂)) (Y : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ) 1) =
        (Y * X).trace := by
    rw [show (fun x : M₂ˣ ↦ mvfderiv 𝓘(ℝ, M₂) f x
          (mulInvariantVectorField (I := 𝓘(ℝ, M₂)) (X : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ) x)) =
        fun x : M₂ˣ ↦ ((x : M₂) * X).trace from funext (hfirst X)]
    let trXCLM : M₂ →L[ℝ] ℝ :=
      (trCLM.toLinearMap.comp (LinearMap.mulRight ℝ X)).toContinuousLinearMap
    have hsm : ContMDiff 𝓘(ℝ, M₂) 𝓘(ℝ) ∞ (fun x : M₂ˣ ↦ ((x : M₂) * X).trace) :=
      trXCLM.contMDiff.comp Units.contMDiff_val
    have hd := (hsm.mdifferentiable (by simp) 1).hasMFDerivAt
      |>.hasDerivAt_comp_mul_mulInvariantExp_smul_zero (Y : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ)
    have hde := trXCLM.hasFDerivAt.comp_hasDerivAt 0 (TauCeti.hasDerivAt_expUnitHom_val_zero Y)
    have hfg : (fun t : ℝ ↦ (((1 * mulInvariantExp (I := 𝓘(ℝ, M₂)) (G := M₂ˣ)
          (t • (Y : GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ)) : M₂ˣ) : M₂) * X).trace) =
        fun t : ℝ ↦ ((TauCeti.expUnitHom Y (Multiplicative.ofAdd t) : M₂) * X).trace :=
      funext fun t ↦ by simp only [one_mul, hexp_eq]
    exact hd.deriv.symm.trans ((congrArg (fun g ↦ deriv g 0) hfg).trans hde.deriv)
  let b : Module.Basis (Fin 2 × Fin 2) ℝ (GroupLieAlgebra 𝓘(ℝ, M₂) M₂ˣ) :=
    (Matrix.stdBasis ℝ (Fin 2) (Fin 2)).reindex (Equiv.prodComm (Fin 2) (Fin 2))
  have hb : ∀ p : Fin 2 × Fin 2, b p = Matrix.single p.2 p.1 (1 : ℝ) := fun p ↦ by
    change ((Matrix.stdBasis ℝ (Fin 2) (Fin 2)).reindex (Equiv.prodComm (Fin 2) (Fin 2))) p =
      Matrix.single p.2 p.1 (1 : ℝ)
    rw [Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Matrix.stdBasis_eq_single]; rfl
  have hdual : ⇑(B.dualBasis hB b) = fun p : Fin 2 × Fin 2 ↦ Matrix.single p.1 p.2 (1 : ℝ) := by
    refine (B.dualBasis_eq_iff hB b _).mpr fun p q ↦ ?_
    rw [hb q]
    change TauCeti.traceBilinForm ℝ (Fin 2) (Matrix.single p.1 p.2 1)
        (Matrix.single q.2 q.1 1) = if q = p then 1 else 0
    rw [TauCeti.traceBilinForm_single_single, mul_one]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (Prod.ext h1.2 h1.1.symm)).elim
    · rw [h2] at h1; exact (h1 ⟨rfl, rfl⟩).elim
    · rfl
  have hf_c2 : ContMDiffAt 𝓘(ℝ, M₂) 𝓘(ℝ) 2 f 1 := hf_smooth.contMDiffAt.of_le (by simp)
  have hleft : leftCasimirOp 𝓘(ℝ, M₂) B hB f 1 = 4 := by
    rw [leftCasimirOp_eq_sum B hB hf_c2 b]
    have hsum : ∑ p : Fin 2 × Fin 2, mvfderiv 𝓘(ℝ, M₂)
        (fun x ↦ mvfderiv 𝓘(ℝ, M₂) f x (mulInvariantVectorField (b p) x))
        1 (mulInvariantVectorField (B.dualBasis hB b p) 1) = ∑ _p : Fin 2 × Fin 2, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [congrFun hdual p, hb p]
      exact (hsecond (Matrix.single p.2 p.1 1) (Matrix.single p.1 p.2 1)).trans
        (by rw [Matrix.single_mul_single_same, one_mul, Matrix.trace_single_eq_same])
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
  have hright : rightCasimirOp 𝓘(ℝ, M₂) B hB f 1 = leftCasimirOp 𝓘(ℝ, M₂) B hB f 1 :=
    rightCasimirOp_eq_leftCasimirOp B hB (TauCeti.traceBilinForm_isSymm ℝ (Fin 2))
      traceBilinForm_tangentAd_glTwo_invariant hf_c2
  exact ⟨hleft, hright.trans hleft⟩

end Witness
end
end LieGroup
