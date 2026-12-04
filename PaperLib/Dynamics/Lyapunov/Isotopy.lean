module

public import PaperLib.Dynamics.Lyapunov.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Smooth Diffeomorphism Isotopies on $\mathbb{R}^n$ and Paths in $\mathcal{S}^r_0(\mathbb{R}^n)$

This module develops smooth isotopy results on Euclidean space `EuclideanSpace ℝ (Fin n)` and
their applications to spaces of globally asymptotically stable vector fields:

1. **Orientation-reversing hyperplane reflection (`ODE.reflectionDiffeomorph`)**: the involutive
   linear isometry negating the first coordinate, used to orient global quadraticizing
   diffeomorphisms (`ODE.exists_orientationPreserving_quadLyapunov_diffeo`).
2. **Smooth diffeomorphism isotopies (`ODE.SmoothDiffeomorphIsotopy`)**: smooth one-parameter
   families of global $C^\infty$ diffeomorphisms with jointly $C^\infty$ forward and inverse
   evaluation maps, closed under smooth reparameterized concatenation (`trans`).
3. **Smooth isotopy to the identity on $\mathbb{R}^n$ (Milnor 1965, p. 34;
   `ODE.exists_smoothDiffeomorphIsotopy_id_of_pos_det`)**: every orientation-preserving global
   $C^\infty$ diffeomorphism $\varphi : \mathbb{R}^n \to \mathbb{R}^n$ fixing $0$ is smoothly
   isotopic to $\mathrm{id}_{\mathbb{R}^n}$ through diffeomorphisms fixing $0$, constructed via
   Hadamard radial scaling to $D\varphi(0)$ (`ODE.hadamardLinearizationIsotopy`) followed by a
   smooth path in $\mathrm{GL}^+_n(\mathbb{R})$ (`ODE.exists_smoothPath_posDet_matrix`).
4. **Paths in $\mathcal{S}^r_0(\mathbb{R}^n)$ (`ODE.continuous_pushforwardVectorField_isotopy`,
   `ODE.pathConnectedSpace_gasVectorFieldSpace_of_forall_quadLyapunov`)**: pushing forward a
   stable vector field along a smooth isotopy fixing $0$ yields a continuous path in the
   compact-open $C^r$ topology, and straight-line interpolation to $f_c(y) = -y$ proves
   path-connectedness of $\mathcal{S}^r_0(\mathbb{R}^n)$ whenever every system admits a smooth
   Lyapunov function in $\mathscr{V}$.

## Main declarations

- `ODE.reflectionDiffeomorph`, `ODE.exists_orientationPreserving_quadLyapunov_diffeo`: orienting
  global quadraticizing diffeomorphisms by reflection.
- `ODE.SmoothDiffeomorphIsotopy`: bundled smooth isotopy of global $C^\infty$ diffeomorphisms.
- `ODE.hadamardLinearizationIsotopy`: Hadamard radial isotopy from $D\varphi(0)$ to $\varphi$.
- `ODE.exists_smoothPath_posDet_matrix`: smooth path-connectedness of $\mathrm{GL}^+_n(\mathbb{R})$.
- `ODE.exists_smoothDiffeomorphIsotopy_id_of_pos_det`: smooth isotopy from
  $\mathrm{id}_{\mathbb{R}^n}$ to any $\varphi \in \mathrm{Diff}^+(\mathbb{R}^n)$ fixing $0$.
- `ODE.pathConnectedSpace_gasVectorFieldSpace_of_forall_quadLyapunov`: path-connectedness of
  $\mathcal{S}^r_0(\mathbb{R}^n)$ under universal quadraticizable Lyapunov certificates.
-/

@[expose] public section

open Filter Function Matrix Set TopologicalSpace
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace ODE

/-! ### 1. Hyperplane Reflection and Orientation Normalization -/

section Reflection

/-- Continuous linear hyperplane reflection negating coordinate `0` on `EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`). -/
noncomputable def reflectionLinearEquiv (n : ℕ) (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨0, hn⟩ then -x i else x i
  invFun x := WithLp.toLp 2 fun i : Fin n ↦ if i = ⟨0, hn⟩ then -x i else x i
  left_inv x := by
    ext i
    simp only
    split_ifs <;> simp
  right_inv x := by
    ext i
    simp only
    split_ifs <;> simp
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    split_ifs
    · exact (PiLp.continuous_apply 2 _ i).neg
    · exact PiLp.continuous_apply 2 _ i
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    split_ifs
    · exact (PiLp.continuous_apply 2 _ i).neg
    · exact PiLp.continuous_apply 2 _ i

/-- Global `C^∞` diffeomorphism induced by `ODE.reflectionLinearEquiv`. -/
noncomputable def reflectionDiffeomorph (n : ℕ) (hn : 1 ≤ n) :
    ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ContDiffDiffeomorph.ofContinuousLinearEquiv ∞ (reflectionLinearEquiv n hn)

@[simp]
theorem reflectionDiffeomorph_apply {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    reflectionDiffeomorph n hn x i = if i = ⟨0, hn⟩ then -x i else x i := rfl

@[simp]
theorem reflectionDiffeomorph_symm_apply {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (reflectionDiffeomorph n hn).symm y i = if i = ⟨0, hn⟩ then -y i else y i := rfl

@[simp]
theorem reflectionDiffeomorph_zero {n : ℕ} (hn : 1 ≤ n) :
    reflectionDiffeomorph n hn 0 = 0 := by
  ext i
  simp

theorem norm_reflectionDiffeomorph {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖reflectionDiffeomorph n hn y‖ = ‖y‖ := by
  have hsq : ‖reflectionDiffeomorph n hn y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [reflectionDiffeomorph_apply, Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

theorem det_fderiv_reflectionDiffeomorph_zero {n : ℕ} (hn : 1 ≤ n) :
    ((fderiv ℝ (reflectionDiffeomorph n hn) 0 :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det = -1 := by
  have hd : fderiv ℝ (reflectionDiffeomorph n hn) 0 =
      (reflectionLinearEquiv n hn : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (reflectionLinearEquiv n hn).hasFDerivAt.fderiv
  rw [hd]
  let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (reflectionLinearEquiv n hn : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hmat : LinearMap.toMatrix b₀ b₀ L =
      Matrix.diagonal (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (-1 : ℝ) else 1) := by
    ext i j
    by_cases hij : i = j <;> by_cases hj0 : j = ⟨0, hn⟩ <;> subst_vars <;>
      simp [LinearMap.toMatrix_apply, b₀, L, reflectionLinearEquiv, EuclideanSpace.single,
        Matrix.diagonal_apply] <;>
      split_ifs <;> simp_all
  rw [← LinearMap.det_toMatrix b₀ L, hmat, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

/-- Given `V ∈ ODE.quadLyapunovClass n` (`1 ≤ n`) with `V 0 = 0` and `V ≥ 0`, there exists an
orientation-preserving global `C^∞` diffeomorphism `φ` fixing `0` (`det Dφ(0) > 0`) such that
`V (φ.symm y) = ‖y‖ ^ 2` for all `y`. -/
theorem exists_orientationPreserving_quadLyapunov_diffeo {n : ℕ} (hn : 1 ≤ n)
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV0 : V 0 = 0) (hVnonneg : ∀ x, 0 ≤ V x)
    (hV : V ∈ quadLyapunovClass n) :
    ∃ φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      φ 0 = 0 ∧
      0 < ((fderiv ℝ φ 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det ∧
      ∀ y : EuclideanSpace ℝ (Fin n), V (φ.symm y) = ‖y‖ ^ 2 := by
  obtain ⟨_, φ₀, hφ₀0, hφ₀_quad⟩ := (mem_quadLyapunovClass_iff_of_apply_zero hV0 hVnonneg).mp hV
  let L₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ φ₀ 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hdet_ne : L₀.det ≠ 0 := by
    have hdet_unit : IsUnit L₀.det := by
      have heq : L₀ = (φ₀.fderivEquiv (by norm_num) 0).toLinearEquiv.toLinearMap := by
        ext x i
        rfl
      rw [heq]
      let b₀ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      have hmat : IsUnit (LinearMap.toMatrix b₀ b₀
          (φ₀.fderivEquiv (by norm_num) 0).toLinearEquiv.toLinearMap).det :=
        LinearEquiv.isUnit_det (φ₀.fderivEquiv (by norm_num) 0).toLinearEquiv b₀ b₀
      rwa [LinearMap.det_toMatrix] at hmat
    exact hdet_unit.ne_zero
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · let R := reflectionDiffeomorph n hn
    refine ⟨φ₀.trans R, by simp [ContDiffDiffeomorph.trans_apply, hφ₀0, R], ?_, fun y ↦ ?_⟩
    · have hchain : fderiv ℝ (φ₀.trans R) 0 =
          (fderiv ℝ R 0).comp (fderiv ℝ φ₀ 0) := by
        have hcomp : (⇑(φ₀.trans R)) = (⇑R) ∘ (⇑φ₀) := ContDiffDiffeomorph.coe_trans φ₀ R
        rw [hcomp]
        have hdR : DifferentiableAt ℝ R (φ₀ 0) := (R.differentiable (by norm_num)) _
        have hdφ : DifferentiableAt ℝ φ₀ 0 := (φ₀.differentiable (by norm_num)) 0
        have h1 := (hdR.hasFDerivAt.comp 0 hdφ.hasFDerivAt).fderiv
        rwa [hφ₀0] at h1
      have hdet_comp :
          ((fderiv ℝ (φ₀.trans R) 0 :
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det =
            (-1) * L₀.det := by
        rw [hchain]
        change (((fderiv ℝ R 0 : _ →L[ℝ] _) : _ →ₗ[ℝ] _) ∘ₗ L₀).det = (-1) * L₀.det
        rw [LinearMap.det_comp, det_fderiv_reflectionDiffeomorph_zero hn]
      rw [hdet_comp]
      linarith
    · have hsymmR : R.symm y = reflectionDiffeomorph n hn y := rfl
      rw [ContDiffDiffeomorph.symm_trans_apply, hφ₀_quad, hsymmR, norm_reflectionDiffeomorph]
  · exact ⟨φ₀, hφ₀0, hpos, hφ₀_quad⟩

end Reflection

/-! ### 2. Smooth Diffeomorphism Isotopies and Concatenation -/

section SmoothIsotopy

/-- A smooth one-parameter isotopy `ψ : ℝ → ContDiffDiffeomorph ℝ ∞ E E` with jointly `C^∞`
forward and inverse evaluation maps. -/
structure SmoothDiffeomorphIsotopy (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying one-parameter family of `C^∞` diffeomorphisms. -/
  toFun : ℝ → ContDiffDiffeomorph ℝ ∞ E E
  /-- Joint `C^∞` regularity of `(s, x) ↦ toFun s x`. -/
  contDiff_eval : ContDiff ℝ ∞ (fun p : ℝ × E ↦ toFun p.1 p.2)
  /-- Joint `C^∞` regularity of `(s, y) ↦ (toFun s).symm y`. -/
  contDiff_symm_eval : ContDiff ℝ ∞ (fun p : ℝ × E ↦ (toFun p.1).symm p.2)

instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CoeFun (SmoothDiffeomorphIsotopy E) (fun _ ↦ ℝ → ContDiffDiffeomorph ℝ ∞ E E) where
  coe ψ := ψ.toFun

/-- Auxiliary `C^∞` bump function centered at `1` with `rIn = 1 / 2` and `rOut = 1`. -/
noncomputable def unitStepBump : ContDiffBump (1 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth step function `b : ℝ → ℝ` with `b(s) = 0` for `s ≤ 0`, `b(s) = 1` for `1 ≤ s`,
`b(s) ∈ [0, 1]`, and `ContDiff ℝ ∞ b`. -/
noncomputable def smoothUnitStep (s : ℝ) : ℝ :=
  if s ≤ 1 then unitStepBump.toFun s else 1

theorem smoothUnitStep_of_nonpos {s : ℝ} (hs : s ≤ 0) : smoothUnitStep s = 0 := by
  have hs1 : s ≤ 1 := hs.trans zero_le_one
  simp only [smoothUnitStep, hs1, ↓reduceIte]
  by_contra hne
  have hmem : s ∈ Function.support unitStepBump.toFun := hne
  rw [unitStepBump.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  have := abs_lt.mp hmem
  linarith [show unitStepBump.rOut = 1 from rfl]

theorem smoothUnitStep_of_one_le {s : ℝ} (hs : 1 ≤ s) : smoothUnitStep s = 1 := by
  dsimp [smoothUnitStep]
  split_ifs with hs1
  · have heq : s = 1 := le_antisymm hs1 hs
    subst heq
    have hr : unitStepBump.rIn = 1 / 2 := rfl
    exact unitStepBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by linarith))
  · rfl

theorem smoothUnitStep_mem_Icc (s : ℝ) : smoothUnitStep s ∈ Icc (0 : ℝ) 1 := by
  dsimp [smoothUnitStep]
  split_ifs
  · exact ⟨unitStepBump.nonneg, unitStepBump.le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem contDiff_smoothUnitStep : ContDiff ℝ ∞ smoothUnitStep := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s (3 / 4 : ℝ) with hlt | hge
  · have hev : smoothUnitStep =ᶠ[𝓝 s] unitStepBump.toFun := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      have ht1 : t ≤ 1 := by linarith
      simp [smoothUnitStep, ht1]
    exact unitStepBump.contDiff.contDiffAt.congr_of_eventuallyEq hev
  · have hev : smoothUnitStep =ᶠ[𝓝 s] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [eventually_gt_nhds (by linarith : (5 / 8 : ℝ) < s)] with t ht
      dsimp [smoothUnitStep]
      split_ifs with ht1
      · refine unitStepBump.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(1 / 2 : ℝ) ≤ t - 1 ∧ t - 1 ≤ 1 / 2
        constructor <;> linarith
      · rfl
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq hev

/-- Auxiliary piecewise family used to concatenate two smooth diffeomorphism isotopies. -/
noncomputable def concatSmoothDiffeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ₁ ψ₂ : SmoothDiffeomorphIsotopy E) (s : ℝ) : ContDiffDiffeomorph ℝ ∞ E E :=
  if s ≤ 1 / 2 then ψ₁ (smoothUnitStep (4 * s)) else ψ₂ (smoothUnitStep (4 * s - 3))

lemma concatSmoothDiffeo_eq_const_near_half {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ψ₁ ψ₂ : SmoothDiffeomorphIsotopy E) (hmatch : ψ₁ 1 = ψ₂ 0)
    {s : ℝ} (hs1 : 3 / 8 < s) (hs2 : s < 5 / 8) :
    concatSmoothDiffeo ψ₁ ψ₂ s = ψ₁ 1 := by
  dsimp [concatSmoothDiffeo]
  split_ifs with hhalf
  · rw [smoothUnitStep_of_one_le (by linarith)]
  · rw [smoothUnitStep_of_nonpos (by linarith), ← hmatch]

/-- Smooth concatenation of two `SmoothDiffeomorphIsotopy` families `ψ₁` and `ψ₂` matching at
`ψ₁ 1 = ψ₂ 0`, stationary on `(3/8, 5/8)`. -/
noncomputable def SmoothDiffeomorphIsotopy.trans {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ψ₁ ψ₂ : SmoothDiffeomorphIsotopy E) (hmatch : ψ₁ 1 = ψ₂ 0) :
    SmoothDiffeomorphIsotopy E where
  toFun := concatSmoothDiffeo ψ₁ ψ₂
  contDiff_eval := by
    let g₁ : ℝ × E → E := fun p ↦ ψ₁ (smoothUnitStep (4 * p.1)) p.2
    let g₂ : ℝ × E → E := fun p ↦ ψ₂ (smoothUnitStep (4 * p.1 - 3)) p.2
    have hg₁ : ContDiff ℝ ∞ g₁ :=
      ψ₁.contDiff_eval.comp
        ((contDiff_smoothUnitStep.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    have hg₂ : ContDiff ℝ ∞ g₂ :=
      ψ₂.contDiff_eval.comp
        ((contDiff_smoothUnitStep.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases lt_or_ge p.1 (7 / 16 : ℝ) with h1 | h1
    · have hopen : IsOpen {q : ℝ × E | q.1 < 7 / 16} := isOpen_lt continuous_fst continuous_const
      have hev : (fun q : ℝ × E ↦ concatSmoothDiffeo ψ₁ ψ₂ q.1 q.2) =ᶠ[𝓝 p] g₁ := by
        filter_upwards [hopen.mem_nhds h1] with q (hq : q.1 < 7 / 16)
        have hhalf : q.1 ≤ 2⁻¹ := by linarith
        simp [concatSmoothDiffeo, g₁, hhalf]
      exact hg₁.contDiffAt.congr_of_eventuallyEq hev
    · rcases lt_or_ge (9 / 16 : ℝ) p.1 with h2 | h2
      · have hopen : IsOpen {q : ℝ × E | 9 / 16 < q.1} := isOpen_lt continuous_const continuous_fst
        have hev : (fun q : ℝ × E ↦ concatSmoothDiffeo ψ₁ ψ₂ q.1 q.2) =ᶠ[𝓝 p] g₂ := by
          filter_upwards [hopen.mem_nhds h2] with q (hq : 9 / 16 < q.1)
          have hnhalf : ¬ q.1 ≤ 2⁻¹ := by linarith
          simp [concatSmoothDiffeo, g₂, hnhalf]
        exact hg₂.contDiffAt.congr_of_eventuallyEq hev
      · have hev : (fun q : ℝ × E ↦ concatSmoothDiffeo ψ₁ ψ₂ q.1 q.2) =ᶠ[𝓝 p]
            fun q : ℝ × E ↦ ψ₁ 1 q.2 := by
          have hopen : IsOpen {q : ℝ × E | 3 / 8 < q.1 ∧ q.1 < 5 / 8} :=
            (isOpen_lt continuous_const continuous_fst).inter
              (isOpen_lt continuous_fst continuous_const)
          filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with q hq
          rw [concatSmoothDiffeo_eq_const_near_half ψ₁ ψ₂ hmatch hq.1 hq.2]
        exact ((ψ₁ 1).contDiff.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq hev
  contDiff_symm_eval := by
    let g₁ : ℝ × E → E := fun p ↦ (ψ₁ (smoothUnitStep (4 * p.1))).symm p.2
    let g₂ : ℝ × E → E := fun p ↦ (ψ₂ (smoothUnitStep (4 * p.1 - 3))).symm p.2
    have hg₁ : ContDiff ℝ ∞ g₁ :=
      ψ₁.contDiff_symm_eval.comp
        ((contDiff_smoothUnitStep.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    have hg₂ : ContDiff ℝ ∞ g₂ :=
      ψ₂.contDiff_symm_eval.comp
        ((contDiff_smoothUnitStep.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases lt_or_ge p.1 (7 / 16 : ℝ) with h1 | h1
    · have hopen : IsOpen {q : ℝ × E | q.1 < 7 / 16} := isOpen_lt continuous_fst continuous_const
      have hev : (fun q : ℝ × E ↦ (concatSmoothDiffeo ψ₁ ψ₂ q.1).symm q.2) =ᶠ[𝓝 p] g₁ := by
        filter_upwards [hopen.mem_nhds h1] with q (hq : q.1 < 7 / 16)
        have hhalf : q.1 ≤ 2⁻¹ := by linarith
        simp [concatSmoothDiffeo, g₁, hhalf]
      exact hg₁.contDiffAt.congr_of_eventuallyEq hev
    · rcases lt_or_ge (9 / 16 : ℝ) p.1 with h2 | h2
      · have hopen : IsOpen {q : ℝ × E | 9 / 16 < q.1} := isOpen_lt continuous_const continuous_fst
        have hev : (fun q : ℝ × E ↦ (concatSmoothDiffeo ψ₁ ψ₂ q.1).symm q.2) =ᶠ[𝓝 p] g₂ := by
          filter_upwards [hopen.mem_nhds h2] with q (hq : 9 / 16 < q.1)
          have hnhalf : ¬ q.1 ≤ 2⁻¹ := by linarith
          simp [concatSmoothDiffeo, g₂, hnhalf]
        exact hg₂.contDiffAt.congr_of_eventuallyEq hev
      · have hev : (fun q : ℝ × E ↦ (concatSmoothDiffeo ψ₁ ψ₂ q.1).symm q.2) =ᶠ[𝓝 p]
            fun q : ℝ × E ↦ (ψ₁ 1).symm q.2 := by
          have hopen : IsOpen {q : ℝ × E | 3 / 8 < q.1 ∧ q.1 < 5 / 8} :=
            (isOpen_lt continuous_const continuous_fst).inter
              (isOpen_lt continuous_fst continuous_const)
          filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with q hq
          rw [concatSmoothDiffeo_eq_const_near_half ψ₁ ψ₂ hmatch hq.1 hq.2]
        exact ((ψ₁ 1).contDiff_symm.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq hev

lemma SmoothDiffeomorphIsotopy.trans_apply_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ψ₁ ψ₂ : SmoothDiffeomorphIsotopy E) (hmatch : ψ₁ 1 = ψ₂ 0) :
    (ψ₁.trans ψ₂ hmatch) 0 = ψ₁ 0 := by
  change concatSmoothDiffeo ψ₁ ψ₂ 0 = ψ₁ 0
  simp [concatSmoothDiffeo, smoothUnitStep_of_nonpos]

lemma SmoothDiffeomorphIsotopy.trans_apply_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ψ₁ ψ₂ : SmoothDiffeomorphIsotopy E) (hmatch : ψ₁ 1 = ψ₂ 0) :
    (ψ₁.trans ψ₂ hmatch) 1 = ψ₂ 1 := by
  change concatSmoothDiffeo ψ₁ ψ₂ 1 = ψ₂ 1
  dsimp only [concatSmoothDiffeo]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num), smoothUnitStep_of_one_le (by norm_num)]

end SmoothIsotopy

/-! ### 3. Hadamard Radial Isotopy to the Linearization $D\varphi(0)$ -/

section HadamardIsotopy

/-- Hadamard radial map `H_φ(s, x) = ∫_0^1 Dφ(t s x)(x) dt`, equal to `s⁻¹ • φ(s • x)` for
`s ≠ 0` and `Dφ(0)(x)` for `s = 0`. -/
noncomputable def hadamardRadialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → E) (s : ℝ) (x : E) : E :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ φ (t • (s • x)) x

theorem contDiff_hadamardRadialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → E} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : ℝ × E ↦ hadamardRadialMap φ p.1 p.2) := by
  have hdφ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  let F : (ℝ × E) × ℝ → E := fun q ↦ fderiv ℝ φ (q.2 • (q.1.1 • q.1.2)) q.1.2
  have hF : ContDiff ℝ ∞ F := by
    have hs : ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ q.1.1) := contDiff_fst.comp contDiff_fst
    have hx : ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ q.1.2) := contDiff_snd.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ q.2 • (q.1.1 • q.1.2)) :=
      contDiff_snd.smul (hs.smul hx)
    exact (hdφ.comp h1).clm_apply hx
  simpa [hadamardRadialMap, F] using hF.parametric_intervalIntegral

theorem hadamardRadialMap_eq_smul_inv_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : E → E} (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0)
    {s : ℝ} (hs : s ≠ 0) (x : E) :
    hadamardRadialMap φ s x = s⁻¹ • φ (s • x) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hcurve : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ φ (τ • (s • x))) (fderiv ℝ φ (t • (s • x)) (s • x)) t := by
    intro t _
    have hline : HasDerivAt (fun τ : ℝ ↦ τ • (s • x)) (s • x) t := by
      simpa using (hasDerivAt_id t).smul_const (s • x)
    exact (hdiff (t • (s • x))).hasFDerivAt.comp_hasDerivAt t hline
  have hint_cont : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ φ (t • (s • x)) (s • x))
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hdφ_cont : Continuous (fderiv ℝ φ) :=
      (hφ.of_le (by norm_num : (2 : ℕ∞) ≤ ∞)).continuous_fderiv (by norm_num)
    exact (hdφ_cont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hftc : (∫ t in (0 : ℝ)..1, fderiv ℝ φ (t • (s • x)) (s • x)) = φ (s • x) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hcurve hint_cont
    simpa [hφ0] using h1
  have hlin : (∫ t in (0 : ℝ)..1, fderiv ℝ φ (t • (s • x)) (s • x)) =
      s • hadamardRadialMap φ s x := by
    have hmap : (fun t : ℝ ↦ fderiv ℝ φ (t • (s • x)) (s • x)) =
        fun t : ℝ ↦ s • fderiv ℝ φ (t • (s • x)) x := by
      ext t
      exact (fderiv ℝ φ (t • (s • x))).map_smul s x
    rw [hmap, intervalIntegral.integral_smul]
    rfl
  rw [hlin] at hftc
  calc hadamardRadialMap φ s x = s⁻¹ • (s • hadamardRadialMap φ s x) := by
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    _ = s⁻¹ • φ (s • x) := by rw [hftc]

theorem hadamardRadialMap_zero_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : E → E) (x : E) :
    hadamardRadialMap φ 0 x = fderiv ℝ φ 0 x := by
  simp only [hadamardRadialMap, zero_smul, smul_zero]
  rw [intervalIntegral.integral_const, sub_zero, one_smul]

theorem hadamardRadialMap_one_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : E → E} (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (x : E) :
    hadamardRadialMap φ 1 x = φ x := by
  rw [hadamardRadialMap_eq_smul_inv_of_ne hφ hφ0 one_ne_zero x]
  simp

theorem hadamardRadialMap_left_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : ContDiffDiffeomorph ℝ ∞ E E) (hφ0 : φ 0 = 0) (s : ℝ) (x : E) :
    hadamardRadialMap φ.symm s (hadamardRadialMap φ s x) = x := by
  have hsymm0 : φ.symm 0 = 0 := by
    calc φ.symm 0 = φ.symm (φ 0) := by rw [hφ0]
      _ = 0 := φ.symm_apply_apply 0
  rcases eq_or_ne s 0 with rfl | hs
  · rw [hadamardRadialMap_zero_param, hadamardRadialMap_zero_param]
    have h1 := DFunLike.congr_fun (φ.fderiv_symm_comp_fderiv (by norm_num) 0) x
    simpa [hφ0] using h1
  · rw [hadamardRadialMap_eq_smul_inv_of_ne φ.contDiff hφ0 hs,
      hadamardRadialMap_eq_smul_inv_of_ne φ.contDiff_symm hsymm0 hs,
      smul_smul, mul_inv_cancel₀ hs, one_smul, φ.symm_apply_apply,
      smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem hadamardRadialMap_right_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : ContDiffDiffeomorph ℝ ∞ E E) (hφ0 : φ 0 = 0) (s : ℝ) (y : E) :
    hadamardRadialMap φ s (hadamardRadialMap φ.symm s y) = y := by
  have hsymm0 : φ.symm 0 = 0 := by
    calc φ.symm 0 = φ.symm (φ 0) := by rw [hφ0]
      _ = 0 := φ.symm_apply_apply 0
  simpa [φ.symm_symm] using hadamardRadialMap_left_inv φ.symm hsymm0 s y

/-- Hadamard radial smooth isotopy connecting `ContDiffDiffeomorph.ofContinuousLinearEquiv ∞
(φ.fderivEquiv (by norm_num) 0)` at `s = 0` to `φ` at `s = 1`, fixing `0` for all `s`. -/
noncomputable def hadamardLinearizationIsotopy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (φ : ContDiffDiffeomorph ℝ ∞ E E) (hφ0 : φ 0 = 0) :
    SmoothDiffeomorphIsotopy E where
  toFun s :=
    { toFun := hadamardRadialMap φ s
      invFun := hadamardRadialMap φ.symm s
      left_inv := hadamardRadialMap_left_inv φ hφ0 s
      right_inv := hadamardRadialMap_right_inv φ hφ0 s
      continuous_toFun :=
        ((contDiff_hadamardRadialMap φ.contDiff).comp
          (contDiff_const.prodMk contDiff_id)).continuous
      continuous_invFun :=
        ((contDiff_hadamardRadialMap φ.contDiff_symm).comp
          (contDiff_const.prodMk contDiff_id)).continuous
      contDiff_toFun :=
        (contDiff_hadamardRadialMap φ.contDiff).comp (contDiff_const.prodMk contDiff_id)
      contDiff_invFun :=
        (contDiff_hadamardRadialMap φ.contDiff_symm).comp (contDiff_const.prodMk contDiff_id) }
  contDiff_eval := contDiff_hadamardRadialMap φ.contDiff
  contDiff_symm_eval := contDiff_hadamardRadialMap φ.contDiff_symm

lemma hadamardLinearizationIsotopy_apply_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (φ : ContDiffDiffeomorph ℝ ∞ E E) (hφ0 : φ 0 = 0) :
    hadamardLinearizationIsotopy φ hφ0 0 =
      ContDiffDiffeomorph.ofContinuousLinearEquiv ∞ (φ.fderivEquiv (by norm_num) 0) := by
  ext x
  exact hadamardRadialMap_zero_param φ x

lemma hadamardLinearizationIsotopy_apply_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (φ : ContDiffDiffeomorph ℝ ∞ E E) (hφ0 : φ 0 = 0) :
    hadamardLinearizationIsotopy φ hφ0 1 = φ := by
  ext x
  exact hadamardRadialMap_one_param φ.contDiff hφ0 x

lemma hadamardLinearizationIsotopy_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (φ : ContDiffDiffeomorph ℝ ∞ E E) (hφ0 : φ 0 = 0)
    (s : ℝ) :
    hadamardLinearizationIsotopy φ hφ0 s 0 = 0 := by
  change hadamardRadialMap φ s 0 = 0
  simp [hadamardRadialMap]

end HadamardIsotopy

/-! ### 4. Smooth Path-Connectedness of $\mathrm{GL}^+_n(\mathbb{R})$ and Isotopy -/

section PosDetPath

private def SmoothPosDetPath {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ M : ℝ → Matrix (Fin n) (Fin n) ℝ,
    (∀ i j : Fin n, ContDiff ℝ ∞ (fun s : ℝ ↦ M s i j)) ∧
    M 0 = 1 ∧ M 1 = A ∧ ∀ s : ℝ, 0 < (M s).det

private lemma smoothPosDetPath_one (n : ℕ) : SmoothPosDetPath (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun _ ↦ 1, fun _ _ ↦ contDiff_const, rfl, rfl, fun _ ↦ by simp⟩

private lemma smoothPosDetPath_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : SmoothPosDetPath A) (hB : SmoothPosDetPath B) : SmoothPosDetPath (A * B) := by
  obtain ⟨M₁, hM₁_cd, hM₁_0, hM₁_1, hM₁_det⟩ := hA
  obtain ⟨M₂, hM₂_cd, hM₂_0, hM₂_1, hM₂_det⟩ := hB
  refine ⟨fun s ↦ M₁ s * M₂ s, fun i j ↦ ?_, by simp [hM₁_0, hM₂_0],
    by simp [hM₁_1, hM₂_1], fun s ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    exact ContDiff.sum fun k _ ↦ (hM₁_cd i k).mul (hM₂_cd k j)
  · rw [Matrix.det_mul]
    exact mul_pos (hM₁_det s) (hM₂_det s)

private lemma smoothPosDetPath_transvection {n : ℕ} (t : Matrix.TransvectionStruct (Fin n) ℝ) :
    SmoothPosDetPath t.toMatrix := by
  refine ⟨fun s ↦ Matrix.transvection t.i t.j (s * t.c), ?_, ?_, ?_, fun s ↦ ?_⟩
  · intro a b
    dsimp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  · simp [Matrix.transvection_zero]
  · simp [Matrix.TransvectionStruct.toMatrix]
  · have hdet1 := Matrix.det_transvection_of_ne t.i t.j t.hij (s * t.c)
    dsimp only
    rw [hdet1]
    exact zero_lt_one

private noncomputable def twoRotMatrix {n : ℕ} (i j : Fin n) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    if a = i ∧ b = i then Real.cos θ
    else if a = i ∧ b = j then -Real.sin θ
    else if a = j ∧ b = i then Real.sin θ
    else if a = j ∧ b = j then Real.cos θ
    else if a = b then 1
    else 0

private lemma det_twoRotMatrix {n : ℕ} (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    (twoRotMatrix i j θ).det = 1 := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  rw [Matrix.det_apply]
  have hsupp : ∀ τ : Equiv.Perm (Fin n),
      Equiv.Perm.sign τ • ∏ a : Fin n, twoRotMatrix i j θ (τ a) a ≠ 0 →
        τ = 1 ∨ τ = σ := by
    intro τ hne
    have hall : ∀ a : Fin n, twoRotMatrix i j θ (τ a) a ≠ 0 := by
      intro a ha
      apply hne
      have hp0 : ∏ x : Fin n, twoRotMatrix i j θ (τ x) x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) ha
      rw [hp0, smul_zero]
    have hfix : ∀ a : Fin n, a ≠ i → a ≠ j → τ a = a := by
      intro a hai haj
      have h1 := hall a
      simp only [twoRotMatrix, Matrix.of_apply, hai, haj, and_false, ↓reduceIte, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at h1
      exact h1
    have hτi : τ i = i ∨ τ i = j := by
      have h1 := hall i
      simp only [twoRotMatrix, Matrix.of_apply, hij, and_false, ↓reduceIte, ne_eq] at h1
      by_cases hti : τ i = i
      · exact Or.inl hti
      · by_cases htj : τ i = j
        · exact Or.inr htj
        · simp [hti, htj] at h1
    rcases hτi with hti | htj
    · left
      ext a
      by_cases hai : a = i
      · rw [hai]; exact congrArg Fin.val hti
      · by_cases haj : a = j
        · rw [haj]
          have h1 := hall j
          simp only [twoRotMatrix, Matrix.of_apply, hij.symm, and_false, ↓reduceIte, ne_eq] at h1
          have htj' : τ j = j := by
            by_cases htj : τ j = j
            · exact htj
            · by_cases htji : τ j = i
              · exact absurd (τ.injective (htji.trans hti.symm)) hij.symm
              · simp [htj, htji] at h1
          exact congrArg Fin.val htj'
        · exact congrArg Fin.val (hfix a hai haj)
    · right
      ext a
      by_cases hai : a = i
      · rw [hai]; simp [σ, Equiv.swap_apply_left, htj]
      · by_cases haj : a = j
        · rw [haj]
          have h1 := hall j
          simp only [twoRotMatrix, Matrix.of_apply, hij.symm, and_false, ↓reduceIte, ne_eq] at h1
          have htji' : τ j = i := by
            by_cases htji : τ j = i
            · exact htji
            · by_cases htjj : τ j = j
              · exact absurd (τ.injective (htjj.trans htj.symm)) hij.symm
              · simp [htji, htjj] at h1
          simp [σ, Equiv.swap_apply_right, htji']
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hai haj, hfix a hai haj]
  have h1σ : (1 : Equiv.Perm (Fin n)) ≠ σ := by
    intro h1σ
    have h1 : i = j := by
      simpa [σ, Equiv.swap_apply_left] using congrFun (congrArg DFunLike.coe h1σ) i
    exact hij h1
  have hsum : ∑ τ : Equiv.Perm (Fin n),
      Equiv.Perm.sign τ • ∏ a : Fin n, twoRotMatrix i j θ (τ a) a =
      ∑ τ ∈ ({(1 : Equiv.Perm (Fin n)), σ} : Finset (Equiv.Perm (Fin n))),
        Equiv.Perm.sign τ • ∏ a : Fin n, twoRotMatrix i j θ (τ a) a := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot ↦ ?_).symm
    by_contra h0
    rcases hsupp τ h0 with rfl | rfl
    · exact hnot (Finset.mem_insert_self _ _)
    · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [hsum, Finset.sum_pair h1σ]
  have h1_prod : ∏ a : Fin n, twoRotMatrix i j θ a a = Real.cos θ * Real.cos θ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ a ∈ (Finset.univ.erase i).erase j, twoRotMatrix i j θ a a = 1 := by
      refine Finset.prod_eq_one fun a ha ↦ ?_
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      simp [twoRotMatrix, hai, haj]
    rw [hrest, mul_one]
    simp [twoRotMatrix, hij.symm]
  have hσ_prod : ∏ a : Fin n, twoRotMatrix i j θ (σ a) a =
      (-Real.sin θ) * Real.sin θ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ a ∈ (Finset.univ.erase i).erase j, twoRotMatrix i j θ (σ a) a = 1 := by
      refine Finset.prod_eq_one fun a ha ↦ ?_
      have haj : a ≠ j := (Finset.mem_erase.mp ha).1
      have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      simp [twoRotMatrix, σ, Equiv.swap_apply_of_ne_of_ne hai haj, hai, haj]
    rw [hrest, mul_one]
    simp [twoRotMatrix, σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hij, hij.symm]
  have hsignσ : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap hij
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.sign_one, one_smul, h1_prod, hsignσ,
    Units.neg_smul, hσ_prod]
  linarith [Real.sin_sq_add_cos_sq θ, show Real.sin θ ^ 2 = Real.sin θ * Real.sin θ by ring,
    show Real.cos θ ^ 2 = Real.cos θ * Real.cos θ by ring]

private lemma smoothPosDetPath_twoRot_pi {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    SmoothPosDetPath (twoRotMatrix i j Real.pi) := by
  refine ⟨fun s ↦ twoRotMatrix i j (s * Real.pi), ?_, ?_, ?_, fun s ↦ ?_⟩
  · intro a b
    dsimp only [twoRotMatrix, Matrix.of_apply]
    split_ifs <;> fun_prop
  · ext a b
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp [twoRotMatrix, Matrix.one_apply, hai, haj, hbi, hbj, hij, hij.symm]
  · simp
  · dsimp only
    rw [det_twoRotMatrix i j hij]
    exact zero_lt_one

private lemma twoRotMatrix_pi_eq_diagonal {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    twoRotMatrix i j Real.pi =
      Matrix.diagonal (fun a : Fin n ↦ if a = i ∨ a = j then (-1 : ℝ) else 1) := by
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    subst_vars <;>
    simp [twoRotMatrix, Matrix.diagonal_apply, Real.cos_pi, Real.sin_pi, hij, hij.symm] <;>
    split_ifs <;> simp_all

private lemma smoothPosDetPath_diagonal_of_pos_entries {n : ℕ} (D : Fin n → ℝ)
    (hD : ∀ i : Fin n, 0 < D i) :
    SmoothPosDetPath (Matrix.diagonal D) := by
  refine ⟨fun s ↦ Matrix.diagonal (fun i : Fin n ↦ (1 - smoothUnitStep s) + smoothUnitStep s * D i),
    ?_, ?_, ?_, fun s ↦ ?_⟩
  · intro a b
    dsimp only [Matrix.diagonal_apply]
    split_ifs
    · exact (contDiff_const.sub contDiff_smoothUnitStep).add
        (contDiff_smoothUnitStep.mul contDiff_const)
    · exact contDiff_const
  · ext a b
    simp [Matrix.diagonal_apply, Matrix.one_apply, smoothUnitStep_of_nonpos]
  · ext a b
    simp [Matrix.diagonal_apply, smoothUnitStep_of_one_le]
  · rw [Matrix.det_diagonal]
    refine Finset.prod_pos fun i _ ↦ ?_
    obtain ⟨h0, h1⟩ := smoothUnitStep_mem_Icc s
    rcases eq_or_lt_of_le h0 with h0' | h0'
    · rw [← h0']; norm_num
    · nlinarith [hD i]

private lemma smoothPosDetPath_diagonal_of_pos_det :
    ∀ (n : ℕ) (D : Fin n → ℝ), 0 < (Matrix.diagonal D).det → SmoothPosDetPath (Matrix.diagonal D)
  | 0, D, _ => by
    have h1 : Matrix.diagonal D = 1 := by ext i; exact Fin.elim0 i
    rw [h1]
    exact smoothPosDetPath_one 0
  | n + 1, D, hdet => by
    rw [Matrix.det_diagonal] at hdet
    have hne : ∀ i : Fin (n + 1), D i ≠ 0 := fun i hi ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi] at hdet
      exact lt_irrefl 0 hdet
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ D i < 0
    have heven : Even S.card := by
      have hprod_neg : ∀ s : Finset (Fin (n + 1)), (∀ i ∈ s, D i < 0) →
          ((∏ i ∈ s, D i) < 0 ↔ Odd s.card) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hins
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have ha_neg : D a < 0 := hins a (Finset.mem_insert_self a s)
          have hs_sub : ∀ i ∈ s, D i < 0 := fun i hi ↦ hins i (Finset.mem_insert_of_mem hi)
          rcases lt_trichotomy (∏ i ∈ s, D i) 0 with hlt | heq0 | hgt
          · have hodd : Odd s.card := (ih hs_sub).mp hlt
            have hmul_pos : 0 < D a * ∏ i ∈ s, D i := by nlinarith
            have hev_card : Even (s.card + 1) := hodd.add_odd odd_one
            exact ⟨fun h ↦ absurd h (not_lt.mpr hmul_pos.le),
              fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hev_card)⟩
          · exact absurd heq0 (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i)
          · have hnot_odd : ¬ Odd s.card := fun ho ↦ by
              have hcontra : (∏ i ∈ s, D i) < 0 := (ih hs_sub).mpr ho
              linarith
            rw [Nat.not_odd_iff_even] at hnot_odd
            refine ⟨fun _ ↦ hnot_odd.add_odd odd_one, fun _ ↦ mul_neg_of_neg_of_pos ha_neg hgt⟩
      have hrest_pos : 0 < ∏ i ∈ Finset.univ \ S, D i := by
        refine Finset.prod_pos fun i hi ↦ ?_
        have hnot : ¬ D i < 0 := fun hlt ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact lt_of_le_of_ne (not_lt.mp hnot) (hne i).symm
      have hsplit : ∏ i : Fin (n + 1), D i = (∏ i ∈ S, D i) * ∏ i ∈ Finset.univ \ S, D i := by
        rw [mul_comm, Finset.prod_sdiff (Finset.filter_subset _ _)]
      rw [hsplit] at hdet
      have hS_pos : 0 < ∏ i ∈ S, D i := by nlinarith
      rw [← Nat.not_odd_iff_even, ← hprod_neg S (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
      exact not_lt.mpr hS_pos.le
    suffices hgen : ∀ (k : ℕ) (D' : Fin (n + 1) → ℝ),
        (∀ i, D' i ≠ 0) → (Finset.univ.filter fun i ↦ D' i < 0).card = 2 * k →
          SmoothPosDetPath (Matrix.diagonal D') by
      obtain ⟨k, hk⟩ := heven
      exact hgen k D hne (by simpa [S, two_mul] using hk)
    intro k
    induction k with
    | zero =>
      intro D' hne' hcard0
      refine smoothPosDetPath_diagonal_of_pos_entries D' fun i ↦ ?_
      by_contra hle
      have hlt : D' i < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne' i)
      have hmem : i ∈ Finset.univ.filter fun j ↦ D' j < 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hpos_card : 0 < (Finset.univ.filter fun j ↦ D' j < 0).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    | succ k ih =>
      intro D' hne' hcard
      let S' := Finset.univ.filter fun i ↦ D' i < 0
      change S'.card = 2 * (k + 1) at hcard
      have hS'_card : 2 ≤ S'.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
      let sgn : Fin (n + 1) → ℝ := fun a ↦ if a = i ∨ a = j then (-1 : ℝ) else 1
      let D'' : Fin (n + 1) → ℝ := fun a ↦ sgn a * D' a
      have hD'_eq : Matrix.diagonal D' = twoRotMatrix i j Real.pi * Matrix.diagonal D'' := by
        rw [twoRotMatrix_pi_eq_diagonal i j hij, Matrix.diagonal_mul_diagonal]
        congr 1
        ext a
        simp only [D'', sgn]
        split_ifs <;> ring
      rw [hD'_eq]
      refine smoothPosDetPath_mul (smoothPosDetPath_twoRot_pi i j hij) (ih D'' ?_ ?_)
      · intro a
        simp only [D'', sgn, ne_eq, mul_eq_zero]
        rintro (hs | hd)
        · split_ifs at hs <;> norm_num at hs
        · exact hne' a hd
      · have hset_eq : (Finset.univ.filter fun a ↦ D'' a < 0) = (S' \ {i}) \ {j} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_singleton, S', D'', sgn]
          by_cases hai : a = i
          · subst hai
            have hi_lt : D' a < 0 := (Finset.mem_filter.mp hi).2
            simp [hi_lt, not_lt_of_gt hi_lt]
          · by_cases haj : a = j
            · subst haj
              have hj_lt : D' a < 0 := (Finset.mem_filter.mp hj).2
              simp [hj_lt, hij.symm, not_lt_of_gt hj_lt]
            · simp [hai, haj]
        rw [hset_eq, Finset.card_sdiff, Finset.card_sdiff]
        have hi_sub : ({i} : Finset (Fin (n + 1))) ⊆ S' := Finset.singleton_subset_iff.mpr hi
        have hj_sub : ({j} : Finset (Fin (n + 1))) ⊆ S' \ {i} :=
          Finset.singleton_subset_iff.mpr
            (Finset.mem_sdiff.mpr ⟨hj, Finset.notMem_singleton.mpr hij.symm⟩)
        rw [Finset.inter_eq_left.mpr hi_sub, Finset.inter_eq_left.mpr hj_sub]
        simp only [Finset.card_singleton]
        omega

/-- Every real `n × n` matrix `A` with `0 < A.det` is connected to `1` by a `C^∞` path of
positive-determinant matrices. -/
theorem exists_smoothPath_posDet_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : 0 < A.det) :
    ∃ M : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j : Fin n, ContDiff ℝ ∞ (fun s : ℝ ↦ M s i j)) ∧
      M 0 = 1 ∧ M 1 = A ∧ ∀ s : ℝ, 0 < (M s).det := by
  cases n with
  | zero =>
    have hA1 : A = 1 := by ext i; exact Fin.elim0 i
    rw [hA1]
    exact smoothPosDetPath_one 0
  | succ m =>
    let R₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.diagonal fun i : Fin (m + 1) ↦ if i = 0 then (-1 : ℝ) else 1
    have hR₀_sq : R₀ * R₀ = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> ring
    have hR₀_det : R₀.det = -1 := by
      simp [R₀, Matrix.det_diagonal]
    have hgen : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (E₁ E₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
        (E₁ = 1 ∨ E₁ = R₀) → (E₂ = 1 ∨ E₂ = R₀) →
        0 < (E₁ * M * E₂).det → SmoothPosDetPath (E₁ * M * E₂) := by
      intro M
      induction M using Matrix.diagonal_transvection_induction with
      | hdiag D _ =>
        intro E₁ E₂ hE₁ hE₂ hdet
        have hR₀_ne_one : R₀ ≠ 1 := by
          intro h
          have h00 := congr_fun (congr_fun h 0) 0
          simp [R₀] at h00
          norm_num at h00
        let d₁ : Fin (m + 1) → ℝ := fun i ↦ if E₁ = 1 then 1 else if i = 0 then -1 else 1
        let d₂ : Fin (m + 1) → ℝ := fun i ↦ if E₂ = 1 then 1 else if i = 0 then -1 else 1
        have hE₁_eq : E₁ = Matrix.diagonal d₁ := by
          dsimp only [d₁]
          rcases hE₁ with rfl | rfl <;> ext a b <;>
            simp [R₀, hR₀_ne_one, Matrix.one_apply, Matrix.diagonal_apply]
        have hE₂_eq : E₂ = Matrix.diagonal d₂ := by
          dsimp only [d₂]
          rcases hE₂ with rfl | rfl <;> ext a b <;>
            simp [R₀, hR₀_ne_one, Matrix.one_apply, Matrix.diagonal_apply]
        have hprod_eq : E₁ * Matrix.diagonal D * E₂ =
            Matrix.diagonal (fun i ↦ d₁ i * D i * d₂ i) := by
          rw [hE₁_eq, hE₂_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        rw [hprod_eq] at hdet ⊢
        exact smoothPosDetPath_diagonal_of_pos_det (m + 1) _ hdet
      | htransvec t =>
        intro E₁ E₂ hE₁ hE₂ hdet
        rcases hE₁ with rfl | rfl <;> rcases hE₂ with rfl | rfl
        · simpa using smoothPosDetPath_transvection t
        · simp only [Matrix.one_mul, Matrix.det_mul, Matrix.TransvectionStruct.toMatrix,
            Matrix.det_transvection_of_ne t.i t.j t.hij t.c, hR₀_det] at hdet
          linarith
        · simp only [Matrix.mul_one, Matrix.det_mul, hR₀_det, Matrix.TransvectionStruct.toMatrix,
            Matrix.det_transvection_of_ne t.i t.j t.hij t.c] at hdet
          linarith
        · let sgn₀ : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then (-1 : ℝ) else 1
          let t' : Matrix.TransvectionStruct (Fin (m + 1)) ℝ :=
            { i := t.i, j := t.j, hij := t.hij, c := sgn₀ t.i * t.c * sgn₀ t.j }
          have hconj : R₀ * t.toMatrix * R₀ = t'.toMatrix := by
            ext a b
            simp only [R₀, t', Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
              Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply,
              Matrix.single_apply, sgn₀]
            by_cases ha : a = t.i <;> by_cases hb : b = t.j <;>
              by_cases hab : a = b <;> by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;>
              subst_vars <;> simp_all <;> split_ifs <;> ring
          rw [hconj]
          exact smoothPosDetPath_transvection t'
      | hmul M₁ M₂ ih₁ ih₂ =>
        intro E₁ E₂ hE₁ hE₂ hdet
        let Emid : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
          if 0 < (E₁ * M₁).det then 1 else R₀
        have hEmid_mem : Emid = 1 ∨ Emid = R₀ := by
          dsimp [Emid]; split_ifs <;> simp
        have hEmid_sq : Emid * Emid = 1 := by
          rcases hEmid_mem with h | h <;> simp [h, hR₀_sq]
        have hsplit : E₁ * (M₁ * M₂) * E₂ = (E₁ * M₁ * Emid) * (Emid * M₂ * E₂) := by
          calc E₁ * (M₁ * M₂) * E₂ = (E₁ * M₁) * (1 * (M₂ * E₂)) := by simp [Matrix.mul_assoc]
            _ = (E₁ * M₁) * ((Emid * Emid) * (M₂ * E₂)) := by rw [hEmid_sq]
            _ = (E₁ * M₁ * Emid) * (Emid * M₂ * E₂) := by simp [Matrix.mul_assoc]
        have hdet1 : 0 < (E₁ * M₁ * Emid).det := by
          dsimp [Emid]
          split_ifs with hp
          · simpa using hp
          · rw [Matrix.det_mul, hR₀_det]
            have hne : (E₁ * M₁).det ≠ 0 := by
              intro hz
              rw [hsplit, Matrix.det_mul, Matrix.det_mul, hz] at hdet
              simp at hdet
            have hlt : (E₁ * M₁).det < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
            linarith
        have hdet2 : 0 < (Emid * M₂ * E₂).det := by
          rw [hsplit, Matrix.det_mul] at hdet
          exact pos_of_mul_pos_right hdet hdet1.le
        rw [hsplit]
        exact smoothPosDetPath_mul (ih₁ E₁ Emid hE₁ hEmid_mem hdet1)
          (ih₂ Emid E₂ hEmid_mem hE₂ hdet2)
    have hmain := hgen A 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using hA)
    rw [Matrix.one_mul, Matrix.mul_one] at hmain
    exact hmain

private noncomputable def matrixToEuclideanCLE {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : 0 < M.det) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let leq : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (by
        rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet.ne'),
          Matrix.toLin'_one])
      (by
        rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet.ne'),
          Matrix.toLin'_one])
  e.symm.trans (leq.toContinuousLinearEquiv.trans e)

private lemma matrixToEuclideanCLE_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hdet : 0 < M.det)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixToEuclideanCLE M hdet x =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
        (M *ᵥ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) x) := by
  simp [matrixToEuclideanCLE]

private lemma matrixToEuclideanCLE_symm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hdet : 0 < M.det) (y : EuclideanSpace ℝ (Fin n)) :
    (matrixToEuclideanCLE M hdet).symm y =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
        ((M.det⁻¹ • M.adjugate) *ᵥ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) y) := by
  have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : (matrixToEuclideanCLE M hdet).symm y =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
        (M⁻¹ *ᵥ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) y) := by
    simp [matrixToEuclideanCLE]
  rw [h1, hinv]

private lemma contDiff_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert a s ha ih =>
    have heq : (fun x : ℝ ↦ ∏ i ∈ insert a s, f i x) =
        fun x : ℝ ↦ f a x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_det_of_entries {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, ContDiff ℝ ∞ (fun s : ℝ ↦ M s i j)) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ (M s).det) := by
  have heq : (fun s : ℝ ↦ (M s).det) =
      fun s : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin n, M s (σ a) a := by
    ext s
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun σ _ ↦
    contDiff_const.mul (contDiff_finset_prod_real Finset.univ fun a _ ↦ hM (σ a) a)

private lemma contDiff_adjugate_of_entries {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, ContDiff ℝ ∞ (fun s : ℝ ↦ M s i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ (M s).adjugate i j) := by
  have heq : (fun s : ℝ ↦ (M s).adjugate i j) =
      fun s : ℝ ↦ ((M s).updateRow j (Pi.single i 1)).det := by
    ext s
    rw [Matrix.adjugate_apply]
  rw [heq]
  refine contDiff_det_of_entries fun a b ↦ ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact hM a b

/-- Smooth isotopy from `ContDiffDiffeomorph.refl ℝ ∞ (EuclideanSpace ℝ (Fin n))` at `s = 0` to
`ContDiffDiffeomorph.ofContinuousLinearEquiv ∞ L` at `s = 1` for any orientation-preserving
continuous linear automorphism `L` (`0 < L.toLinearMap.det`), fixing `0` for all `s`. -/
theorem exists_smoothDiffeomorphIsotopy_cle_of_pos_det {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : 0 < (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det) :
    ∃ ψ : SmoothDiffeomorphIsotopy (EuclideanSpace ℝ (Fin n)),
      ψ 0 = ContDiffDiffeomorph.refl ℝ ∞ (EuclideanSpace ℝ (Fin n)) ∧
      ψ 1 = ContDiffDiffeomorph.ofContinuousLinearEquiv ∞ L ∧
      ∀ s : ℝ, ψ s 0 = 0 := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let Lcoord : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := e.trans (L.trans e.symm)
  let A : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (Lcoord : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hAdet : 0 < A.det := by
    have h1 : A.det = (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det := by
      rw [LinearMap.det_toMatrix]
      exact LinearMap.det_conj (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        e.symm.toLinearEquiv
    rwa [h1]
  obtain ⟨M, hM_cd, hM_0, hM_1, hM_det⟩ := exists_smoothPath_posDet_matrix A hAdet
  have hxj_cd : ∀ j : Fin n,
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ e.symm p.2 j) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))))).contDiff
  refine ⟨
    { toFun := fun s ↦ ContDiffDiffeomorph.ofContinuousLinearEquiv ∞
        (matrixToEuclideanCLE (M s) (hM_det s))
      contDiff_eval := by
        have h_eval : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            ContDiffDiffeomorph.ofContinuousLinearEquiv ∞
              (matrixToEuclideanCLE (M p.1) (hM_det p.1)) p.2) =
            fun p ↦ e (M p.1 *ᵥ e.symm p.2) := by
          ext p i
          exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
            (matrixToEuclideanCLE_apply (M p.1) (hM_det p.1) p.2)
        rw [h_eval]
        refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
        simp only [Matrix.mulVec, dotProduct]
        refine ContDiff.sum fun j _ ↦ ?_
        exact ((hM_cd i j).comp contDiff_fst).mul (hxj_cd j)
      contDiff_symm_eval := by
        have h_symm : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            (ContDiffDiffeomorph.ofContinuousLinearEquiv ∞
              (matrixToEuclideanCLE (M p.1) (hM_det p.1))).symm p.2) =
            fun p ↦ e (((M p.1).det⁻¹ • (M p.1).adjugate) *ᵥ e.symm p.2) := by
          ext p i
          exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
            (matrixToEuclideanCLE_symm_apply (M p.1) (hM_det p.1) p.2)
        rw [h_symm]
        refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        refine ContDiff.sum fun j _ ↦ ?_
        have hdet_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (M s).det) :=
          contDiff_det_of_entries hM_cd
        have hadj_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (M s).adjugate i j) :=
          contDiff_adjugate_of_entries hM_cd i j
        have hinv_ij : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            (M p.1).det⁻¹ * (M p.1).adjugate i j) :=
          ((hdet_cd.inv fun s ↦ (hM_det s).ne').mul hadj_cd).comp contDiff_fst
        exact hinv_ij.mul (hxj_cd j) },
    ?_, ?_, ?_⟩
  · ext x i
    simp [matrixToEuclideanCLE_apply, hM_0]
  · ext x i
    have h1 : ContDiffDiffeomorph.ofContinuousLinearEquiv ∞
        (matrixToEuclideanCLE (M 1) (hM_det 1)) x = e (A *ᵥ e.symm x) := by
      rw [ContDiffDiffeomorph.ofContinuousLinearEquiv_apply, matrixToEuclideanCLE_apply, hM_1]
      rfl
    have hAx : A *ᵥ e.symm x = e.symm (L x) := by
      have h2 := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        (Lcoord : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (e.symm x)
      have hLcoord : (Lcoord : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (e.symm x) = e.symm (L x) := by
        simp [Lcoord]
      simp [A, hLcoord]
    have hfull : ContDiffDiffeomorph.ofContinuousLinearEquiv ∞
        (matrixToEuclideanCLE (M 1) (hM_det 1)) x =
        ContDiffDiffeomorph.ofContinuousLinearEquiv ∞ L x := by
      rw [h1, hAx, e.apply_symm_apply]
      rfl
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hfull
  · intro s
    simp [matrixToEuclideanCLE_apply]

/-- **Smooth Isotopy on $\mathbb{R}^n$** (Milnor 1965, *Topology from the Differentiable Viewpoint*,
p. 34): every orientation-preserving global `C^∞` diffeomorphism
`φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))` fixing `0` is
smoothly isotopic to `ContDiffDiffeomorph.refl ℝ ∞ (EuclideanSpace ℝ (Fin n))` through
diffeomorphisms fixing `0`. -/
theorem exists_smoothDiffeomorphIsotopy_id_of_pos_det {n : ℕ}
    (φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hφ0 : φ 0 = 0)
    (hdet : 0 < ((fderiv ℝ φ 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det) :
    ∃ ψ : SmoothDiffeomorphIsotopy (EuclideanSpace ℝ (Fin n)),
      ψ 0 = ContDiffDiffeomorph.refl ℝ ∞ (EuclideanSpace ℝ (Fin n)) ∧
      ψ 1 = φ ∧
      ∀ s : ℝ, ψ s 0 = 0 := by
  let L := φ.fderivEquiv (by norm_num) 0
  have hLdet : 0 < (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).det := by
    have heq : (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        (fderiv ℝ φ 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
      ext x i
      rfl
    rwa [heq]
  obtain ⟨ψ₁, hψ₁_0, hψ₁_1, hψ₁_fix⟩ := exists_smoothDiffeomorphIsotopy_cle_of_pos_det L hLdet
  let ψ₂ := hadamardLinearizationIsotopy φ hφ0
  have hmatch : ψ₁ 1 = ψ₂ 0 := hψ₁_1.trans (hadamardLinearizationIsotopy_apply_zero φ hφ0).symm
  refine ⟨ψ₁.trans ψ₂ hmatch,
    (ψ₁.trans_apply_zero ψ₂ hmatch).trans hψ₁_0,
    (ψ₁.trans_apply_one ψ₂ hmatch).trans (hadamardLinearizationIsotopy_apply_one φ hφ0),
    fun s ↦ ?_⟩
  change concatSmoothDiffeo ψ₁ ψ₂ s 0 = 0
  dsimp [concatSmoothDiffeo]
  split_ifs
  · exact hψ₁_fix _
  · exact hadamardLinearizationIsotopy_zero φ hφ0 _

end PosDetPath

/-! ### 5. Continuity of Pushforwards and Path-Connectedness of $\mathcal{S}^r_0(\mathbb{R}^n)$ -/

section GasPathConnected

/-- Pushing forward an autonomous vector field `f` by a global `C^∞` diffeomorphism `φ` with
`φ x₀ = y₀` preserves forward-complete global asymptotic stability (`ODE.IsForwardCompleteGAS`). -/
theorem IsForwardCompleteGAS.pushforward {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} (hf : IsForwardCompleteGAS f x₀)
    (φ : ContDiffDiffeomorph ℝ ∞ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hφ0 : φ x₀ = y₀) :
    IsForwardCompleteGAS (pushforwardVectorField φ f) y₀ := by
  have hsymm0 : φ.symm y₀ = x₀ := by rw [← hφ0, φ.symm_apply_apply]
  have hφ_diff : Differentiable ℝ φ := φ.differentiable (by norm_num)
  have hsymm_diff : Differentiable ℝ φ.symm := φ.contDiff_symm.differentiable (by simp)
  have hglobal : ∀ z₀ : EuclideanSpace ℝ (Fin n),
      ∃ η : ℝ → EuclideanSpace ℝ (Fin n),
        IsGlobalForwardODESol (pushforwardVectorField φ f) univ z₀ η := by
    intro z₀
    obtain ⟨γ, hγ⟩ := hf.exists_globalForwardODESol (φ.symm z₀)
    refine ⟨fun t ↦ φ (γ t), ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · simp [hγ.1]
    · have hchain : HasDerivWithinAt (fun s ↦ φ (γ s))
          (fderiv ℝ φ (γ t) (f (γ t))) (Ici 0) t :=
        (hφ_diff (γ t)).hasFDerivAt.comp_hasDerivWithinAt t (hγ.2.2 t ht)
      simpa only [pushforwardVectorField_apply, φ.symm_apply_apply] using hchain
  have hstab : IsLyapunovStable (pushforwardVectorField φ f) y₀ := by
    refine ⟨?_, fun ε hε ↦ ?_⟩
    · simp [pushforwardVectorField_apply, hsymm0, hf.apply_eq_zero]
    · obtain ⟨ε', hε', hball_φ⟩ := Metric.continuousAt_iff.mp
        (φ.continuous_toFun.continuousAt (x := x₀)) ε hε
      obtain ⟨δ', hδ', hstab_f⟩ := hf.isLyapunovStable.2 ε' hε'
      obtain ⟨δ, hδ, hball_symm⟩ := Metric.continuousAt_iff.mp
        (φ.contDiff_symm.continuous.continuousAt (x := y₀)) δ' hδ'
      refine ⟨δ, hδ, fun T hT η hη hη0 t ht ↦ ?_⟩
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ φ.symm (η s)
      have hγ : IsLocalForwardODESol f univ (γ 0) T γ := by
        refine ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
        have hchain : HasDerivWithinAt γ
            (fderiv ℝ φ.symm (η s) (pushforwardVectorField φ f (η s))) (Icc 0 T) s :=
          (hsymm_diff (η s)).hasFDerivAt.comp_hasDerivWithinAt s (hη.hasDerivWithinAt hs)
        have hinv : fderiv ℝ φ.symm (η s) (pushforwardVectorField φ f (η s)) = f (γ s) := by
          rw [pushforwardVectorField_apply]
          have hid := DFunLike.congr_fun
            (φ.fderiv_symm_comp_fderiv (by norm_num) (φ.symm (η s))) (f (φ.symm (η s)))
          simpa only [φ.apply_symm_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, γ] using hid
        rwa [hinv] at hchain
      have hγ0 : dist (γ 0) x₀ < δ' := by
        have h1 : dist (η 0) y₀ < δ := by rwa [dist_eq_norm]
        simpa only [γ, hsymm0] using hball_symm h1
      have hγt : dist (γ t) x₀ < ε' := hstab_f T hT γ hγ hγ0 t ht
      have hηt : dist (η t) y₀ < ε := by
        simpa [γ, hφ0] using hball_φ hγt
      rwa [dist_eq_norm] at hηt
  refine ⟨hglobal, mem_univ y₀, hstab, fun η hη _ ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ φ.symm (η s)
  have hγ : IsGlobalForwardODESol f univ (γ 0) γ := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hchain : HasDerivWithinAt γ
        (fderiv ℝ φ.symm (η s) (pushforwardVectorField φ f (η s))) (Ici 0) s :=
      (hsymm_diff (η s)).hasFDerivAt.comp_hasDerivWithinAt s (hη.hasDerivWithinAt hs)
    have hinv : fderiv ℝ φ.symm (η s) (pushforwardVectorField φ f (η s)) = f (γ s) := by
      rw [pushforwardVectorField_apply]
      have hid := DFunLike.congr_fun
        (φ.fderiv_symm_comp_fderiv (by norm_num) (φ.symm (η s))) (f (φ.symm (η s)))
      simpa only [φ.apply_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, γ] using hid
    rwa [hinv] at hchain
  have htend : Tendsto γ atTop (𝓝 x₀) := hf.tendsto_atTop hγ
  have hphi_tend : Tendsto (fun s ↦ φ (γ s)) atTop (𝓝 (φ x₀)) :=
    (φ.continuous_toFun.continuousAt.tendsto).comp htend
  simpa [γ, hφ0] using hphi_tend

/-- Pushing forward a vector field `f : GasVectorFieldSpace r n` along a smooth isotopy
`ψ` fixing `0` yields a continuous curve `ℝ → GasVectorFieldSpace r n` in the compact-open `C^r`
topology. -/
theorem continuous_pushforwardVectorField_isotopy {r : ℕ∞} {n : ℕ}
    (ψ : SmoothDiffeomorphIsotopy (EuclideanSpace ℝ (Fin n))) (hψ0 : ∀ s : ℝ, ψ s 0 = 0)
    (f : GasVectorFieldSpace r n) :
    ∃ γ : ℝ → GasVectorFieldSpace r n,
      (∀ s : ℝ, (γ s).1 = pushforwardVectorField (ψ s) f.1) ∧ Continuous γ := by
  let γ : ℝ → GasVectorFieldSpace r n := fun s ↦
    ⟨pushforwardVectorField (ψ s) f.1,
      pushforwardVectorField_contDiff (ψ s) f.2.1,
      f.2.2.pushforward (ψ s) (hψ0 s)⟩
  refine ⟨γ, fun _ ↦ rfl, ?_⟩
  rw [GasVectorFieldSpace.continuous_iff]
  intro k hk
  let H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s y ↦
    pushforwardVectorField (ψ s) f.1 y
  have hH_cd : ContDiff ℝ r (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ H p.1 p.2) := by
    let inrCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))
    have h_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ H p.1 p.2) =
        fun p ↦
          ((fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ q.1 q.2)
            (p.1, (ψ p.1).symm p.2)).comp inrCLM) (f.1 ((ψ p.1).symm p.2)) := by
      ext p
      have hcomp : (⇑(ψ p.1)) =
          (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ q.1 q.2) ∘
            (fun y : EuclideanSpace ℝ (Fin n) ↦ (p.1, y)) := rfl
      have hd1 : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ q.1 q.2)
          (p.1, (ψ p.1).symm p.2) :=
        (ψ.contDiff_eval.differentiable (by simp)) _
      have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (p.1, y)) inrCLM
          ((ψ p.1).symm p.2) :=
        (hasFDerivAt_const p.1 ((ψ p.1).symm p.2)).prodMk (hasFDerivAt_id ((ψ p.1).symm p.2))
      have hfd : fderiv ℝ (⇑(ψ p.1)) ((ψ p.1).symm p.2) =
          (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ q.1 q.2)
            (p.1, (ψ p.1).symm p.2)).comp inrCLM := by
        rw [hcomp]
        exact (hd1.hasFDerivAt.comp ((ψ p.1).symm p.2) hd2).fderiv
      simp only [H, pushforwardVectorField_apply, hfd, ContinuousLinearMap.comp_apply]
    rw [h_eq]
    have hd_eval_inf :
        ContDiff ℝ ∞ (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ q.1 q.2)) :=
      ψ.contDiff_eval.fderiv_right (by simp)
    have hd_eval : ContDiff ℝ r (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ q.1 q.2)) :=
      hd_eval_inf.of_le (by simp)
    have hsymm_r : ContDiff ℝ r (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (ψ p.1).symm p.2) :=
      ψ.contDiff_symm_eval.of_le (by simp)
    have harg : ContDiff ℝ r (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.1, (ψ p.1).symm p.2)) :=
      contDiff_fst.prodMk hsymm_r
    have hclm : ContDiff ℝ r (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ψ q.1 q.2)
          (p.1, (ψ p.1).symm p.2)).comp inrCLM) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (ℝ × EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).flip inrCLM).contDiff.comp
        (hd_eval.comp harg)
    exact hclm.clm_apply (f.2.1.comp hsymm_r)
  exact continuous_iteratedFDeriv_snd_of_contDiff hH_cd hk

/-- Straight-line homotopy `τ ↦ (1 - τ) • f₁ + τ • (-id)` inside `ODE.GasVectorFieldSpace r n`
(`1 ≤ r`) when `f₁` admits `y ↦ ‖y‖ ^ 2` as a smooth Lyapunov function. -/
theorem joined_canonicalSink_of_norm_sq_lyapunov {r : ℕ∞} {n : ℕ} (hr : 1 ≤ r)
    (f₁ f_c : GasVectorFieldSpace r n)
    (hV₁ : IsSmoothLyapunovFor f₁.1 0 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2))
    (hfc : f_c.1 = fun y : EuclideanSpace ℝ (Fin n) ↦ -y) :
    Joined f₁ f_c := by
  let V₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hneg_lyap : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsSmoothLyapunovFor
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - τ) • f₁.1 y + τ • (-y)) 0 V₁ := by
    intro τ hτ
    refine ⟨hV₁.contDiff, hV₁.apply_zero, fun y hy ↦ hV₁.pos_of_ne hy,
      fun c hc ↦ hV₁.isCompact_sublevel hc, fun y hy ↦ ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : ⟪gradient V₁ y, f₁.1 y⟫_ℝ < 0 := hV₁.inner_gradient_neg hy
    have h2 : ⟪gradient V₁ y, -y⟫_ℝ = -2 * ‖y‖ ^ 2 := by
      rw [inner_gradient_left]
      have hd : HasFDerivAt V₁ ((2 : ℕ) • (innerSL ℝ y) ∘SL
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
        (hasFDerivAt_id y).norm_sq
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
    rw [h2]
    have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simpa using h1
    · rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt1
      · simp; linarith
      · have h1_nonpos : (1 - τ) * ⟪gradient V₁ y, f₁.1 y⟫_ℝ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) h1.le
        have h2_neg : τ * (-2 * ‖y‖ ^ 2) < 0 := by nlinarith
        linarith
  have h_mem : ∀ s : ℝ,
      ContDiff ℝ r (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 - smoothUnitStep s) • f₁.1 y + smoothUnitStep s • (-y)) ∧
      IsForwardCompleteGAS (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 - smoothUnitStep s) • f₁.1 y + smoothUnitStep s • (-y)) 0 := by
    intro s
    have hcd : ContDiff ℝ r (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 - smoothUnitStep s) • f₁.1 y + smoothUnitStep s • (-y)) :=
      ((contDiff_const (c := 1 - smoothUnitStep s)).smul f₁.2.1).add
        ((contDiff_const (c := smoothUnitStep s)).smul contDiff_id.neg)
    refine ⟨hcd, IsForwardCompleteGAS.of_isSmoothLyapunovFor
      (hcd.of_le (by exact_mod_cast hr)) (hneg_lyap (smoothUnitStep s) (smoothUnitStep_mem_Icc s))⟩
  let γ : ℝ → GasVectorFieldSpace r n := fun s ↦ ⟨_, (h_mem s).1, (h_mem s).2⟩
  have hγ_cont : Continuous γ := by
    rw [GasVectorFieldSpace.continuous_iff]
    intro k hk
    let H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun s y ↦ (1 - smoothUnitStep s) • f₁.1 y + smoothUnitStep s • (-y)
    have hH_cd : ContDiff ℝ r (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ H p.1 p.2) :=
      (((contDiff_const.sub (contDiff_smoothUnitStep.comp contDiff_fst)).of_le (by simp)).smul
        (f₁.2.1.comp contDiff_snd)).add
        (((contDiff_smoothUnitStep.comp contDiff_fst).of_le (by simp)).smul contDiff_snd.neg)
    exact continuous_iteratedFDeriv_snd_of_contDiff hH_cd hk
  refine ⟨⟨⟨γ ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ), hγ_cont.comp continuous_subtype_val⟩, ?_, ?_⟩⟩
  · ext y
    simp [γ, smoothUnitStep_of_nonpos]
  · ext y
    simp [γ, smoothUnitStep_of_one_le, hfc]

/-- **Path-Connectedness of $\mathcal{S}^r_0(\mathbb{R}^n)$ under Universal Quadraticizable
Lyapunov Certificates**: for `1 ≤ r` and `1 ≤ n`, if every vector field
`f ∈ GasVectorFieldSpace r n` admits a smooth Lyapunov function `V ∈ quadLyapunovClass n`, then
`GasVectorFieldSpace r n` is path-connected. -/
theorem pathConnectedSpace_gasVectorFieldSpace_of_forall_quadLyapunov {r : ℕ∞} {n : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hquad : ∀ f : GasVectorFieldSpace r n,
      ∃ V : EuclideanSpace ℝ (Fin n) → ℝ, IsSmoothLyapunovFor f.1 0 V ∧ V ∈ quadLyapunovClass n) :
    PathConnectedSpace (GasVectorFieldSpace r n) := by
  have hV_neg : IsSmoothLyapunovFor (fun y : EuclideanSpace ℝ (Fin n) ↦ -y) 0
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
    refine ⟨contDiff_id.norm_sq ℝ, by simp, fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx),
      fun c _ ↦ ?_, fun x hx ↦ ?_⟩
    · have hsub : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 ≤ c} ⊆
          Metric.closedBall 0 (Real.sqrt c + 1) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : ‖x‖ ≤ Real.sqrt c := by
          rw [← Real.sqrt_sq (norm_nonneg x)]
          exact Real.sqrt_le_sqrt hx
        linarith
      have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 ≤ c} :=
        isClosed_le (continuous_norm.pow 2) continuous_const
      exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
        (Real.sqrt c + 1)).of_isClosed_subset hclosed hsub
    · rw [inner_gradient_left]
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
          ((2 : ℕ) • (innerSL ℝ x) ∘SL ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
        (hasFDerivAt_id x).norm_sq
      rw [hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith
  let f_c : GasVectorFieldSpace r n :=
    ⟨fun y : EuclideanSpace ℝ (Fin n) ↦ -y, contDiff_id.neg,
      IsForwardCompleteGAS.of_isSmoothLyapunovFor contDiff_id.neg hV_neg⟩
  refine ⟨⟨f_c⟩, fun f g ↦ ?_⟩
  suffices hjoin : ∀ h : GasVectorFieldSpace r n, Joined h f_c from
    (hjoin f).trans (hjoin g).symm
  intro h
  obtain ⟨V, hV, hV_quad⟩ := hquad h
  obtain ⟨φ, hφ0, hdet, hφ_quad⟩ :=
    exists_orientationPreserving_quadLyapunov_diffeo hn hV.apply_zero hV.nonneg hV_quad
  obtain ⟨ψ, hψ_0, hψ_1, hψ_fix⟩ := exists_smoothDiffeomorphIsotopy_id_of_pos_det φ hφ0 hdet
  obtain ⟨γ, hγ_eq, hγ_cont⟩ := continuous_pushforwardVectorField_isotopy ψ hψ_fix h
  have hjoin1 : Joined h (γ 1) := by
    refine ⟨⟨⟨γ ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ), hγ_cont.comp continuous_subtype_val⟩, ?_, ?_⟩⟩
    · ext y i
      have h0 : (γ 0).1 = pushforwardVectorField (ψ 0) h.1 := hγ_eq 0
      rw [hψ_0] at h0
      have h0y : (γ 0).1 y = h.1 y := by
        simpa [pushforwardVectorField_apply] using congrFun h0 y
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h0y
    · rfl
  have hV₁ : IsSmoothLyapunovFor (γ 1).1 0 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
    have h1 := hV.pushforward φ hφ0
    have heq_f : pushforwardVectorField φ h.1 = (γ 1).1 := by
      rw [hγ_eq 1, hψ_1]
    have heq_V : (fun y : EuclideanSpace ℝ (Fin n) ↦ V (φ.symm y)) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 := funext hφ_quad
    rwa [heq_f, heq_V] at h1
  exact hjoin1.trans (joined_canonicalSink_of_norm_sq_lyapunov hr (γ 1) f_c hV₁ rfl)

end GasPathConnected

end ODE
