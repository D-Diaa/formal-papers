module

public import PaperLib.Geometry.HypersurfaceRigidity.ImmersedCMC

import PaperLib.Geometry.HypersurfaceRigidity.ImmersionPartition
import PaperLib.Geometry.MinimalSurface.WenteParametrization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wente's Immersed Constant-Mean-Curvature Torus via Abresch's Explicit Construction

Constructs an explicit `C^2` oriented immersion `(ι, N) : S¹ × S¹ → ℝ³` of the two-torus with
constant unnormalized mean curvature `H ≡ 1` and non-spherical image, discharging
`HypersurfaceRigidity.wente_immersed_torus` unconditionally under standard Lean axioms.

Given the doubly-periodic `C^2` planar curvature-line parametrization `(Xr, Nr)` from
`PaperLib.MinimalSurface.exists_wente_planar_parametrization` (Abresch 1987, *J. Reine Angew. Math.*
374, 169–192; Wente 1986, *Pacific J. Math.* 121, 193–243):
1. Proves an atlas-transfer lemma `hasImmersionCurvature_of_atlas` reducing `HasImmersionCurvature`
   to an open cover of `IsC2ImmersionChart`s via `contDiffOn_chart_transition`.
2. Builds a two-chart smooth atlas on `S¹ = Metric.sphere (0 : ℝ²) 1` and descends `(Xr, Nr)` to
   `S¹ × S¹` on the resulting four-chart product atlas.
3. Verifies the diagonal Weingarten identity in the product charts, establishes
   `HasImmersionMeanCurvature 2 ι N (fun _ ↦ 1)`, and transfers `¬ IsSphere (Set.range ι)`.

## Main declarations

* `PaperLib.MinimalSurface.wente_immersed_torus_core`: existence of a `C^2` oriented immersion
  `(ι, N) : S¹ × S¹ → ℝ³` with constant unnormalized mean curvature `H ≡ 1` whose image is not a
  round Euclidean sphere.

## References

* H. C. Wente, *Counterexample to a conjecture of H. Hopf*, Pacific J. Math. **121** (1986),
  193–243. DOI: `10.2140/pjm.1986.121.193`.
* U. Abresch, *Constant mean curvature tori in terms of elliptic functions*, J. Reine Angew. Math.
  **374** (1987), 169–192. DOI: `10.1515/crll.1987.374.169`.
-/

public section

namespace PaperLib.MinimalSurface

open HypersurfaceRigidity

open MeasureTheory Metric Set Topology
open scoped Real

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Section 1: Atlas Transfer for `HasImmersionCurvature` -/

private lemma trace_conj_clm {n : ℕ} (D E S : Euc[n] →L[ℝ] Euc[n])
    (hDE : D.comp E = ContinuousLinearMap.id ℝ Euc[n]) :
    LinearMap.trace ℝ Euc[n] ((E.comp (S.comp D)).toLinearMap) =
      LinearMap.trace ℝ Euc[n] S.toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hDE_lin : D.toLinearMap.comp E.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ congrArg (fun L : Euc[n] →L[ℝ] Euc[n] ↦ L v) hDE
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ b]
  change Matrix.trace
      (LinearMap.toMatrix b b (E.toLinearMap.comp (S.toLinearMap.comp D.toLinearMap))) =
    Matrix.trace (LinearMap.toMatrix b b S.toLinearMap)
  rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← LinearMap.toMatrix_comp b b b, hDE_lin,
    LinearMap.toMatrix_id, Matrix.one_mul]

private lemma hasImmersionCurvature_of_atlas {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {H A2 : M → ℝ}
    (himm : IsC2OrientedImmersion n ι N)
    (hatlas : ∀ p : M, ∃ U V φ ψ, p ∈ V ∧ IsC2ImmersionChart n ι N U V φ ψ ∧
      ∀ u ∈ U, ∃ S : Euc[n] →L[ℝ] Euc[n],
        (∀ v, fderiv ℝ (N ∘ φ) u v = fderiv ℝ (ι ∘ φ) u (S v)) ∧
        H (φ u) = LinearMap.trace ℝ _ S.toLinearMap ∧
        A2 (φ u) = LinearMap.trace ℝ _ (S.toLinearMap.comp S.toLinearMap)) :
    HasImmersionCurvature n ι N H A2 := by
  refine ⟨himm, fun U₁ V₁ φ₁ ψ₁ h₁ u₁ hu₁ ↦ ?_⟩
  let p : M := φ₁ u₁
  have hp₁ : p ∈ V₁ := h₁.2.2.1 hu₁
  obtain ⟨U₂, V₂, φ₂, ψ₂, hp₂, h₂, hS₂_all⟩ := hatlas p
  let u₂ : Euc[n] := ψ₂ p
  have hu₂ : u₂ ∈ U₂ := h₂.2.2.2.1 hp₂
  have hφ₂u₂ : φ₂ u₂ = p := h₂.2.2.2.2.2.1 hp₂
  obtain ⟨S₂, hS₂_weing, hH₂, hA₂⟩ := hS₂_all u₂ hu₂
  obtain ⟨hW₁₂_open, hτ₁₂_cd⟩ := contDiffOn_chart_transition h₁ h₂
  obtain ⟨hW₂₁_open, hτ₂₁_cd⟩ := contDiffOn_chart_transition h₂ h₁
  have hu₁_W : u₁ ∈ U₁ ∩ φ₁ ⁻¹' V₂ := ⟨hu₁, hp₂⟩
  have hu₂_W : u₂ ∈ U₂ ∩ φ₂ ⁻¹' V₁ := ⟨hu₂, by change φ₂ u₂ ∈ V₁; rw [hφ₂u₂]; exact hp₁⟩
  have hτ₁₂_diff : DifferentiableAt ℝ (ψ₂ ∘ φ₁) u₁ :=
    (hτ₁₂_cd.contDiffAt (hW₁₂_open.mem_nhds hu₁_W)).differentiableAt (by norm_num)
  have hτ₂₁_diff : DifferentiableAt ℝ (ψ₁ ∘ φ₂) u₂ :=
    (hτ₂₁_cd.contDiffAt (hW₂₁_open.mem_nhds hu₂_W)).differentiableAt (by norm_num)
  let D : Euc[n] →L[ℝ] Euc[n] := fderiv ℝ (ψ₂ ∘ φ₁) u₁
  let E : Euc[n] →L[ℝ] Euc[n] := fderiv ℝ (ψ₁ ∘ φ₂) u₂
  have hDE : D.comp E = ContinuousLinearMap.id ℝ Euc[n] := by
    have hev : ((ψ₂ ∘ φ₁) ∘ (ψ₁ ∘ φ₂)) =ᶠ[𝓝 u₂] id := by
      filter_upwards [hW₂₁_open.mem_nhds hu₂_W] with u ⟨huU₂, huV₁⟩
      change ψ₂ (φ₁ (ψ₁ (φ₂ u))) = u
      rw [h₁.2.2.2.2.2.1 huV₁, h₂.2.2.2.2.1 huU₂]
    have hcomp := (show DifferentiableAt ℝ (ψ₂ ∘ φ₁) (ψ₁ (φ₂ u₂)) by
      rw [hφ₂u₂, h₁.2.2.2.2.1 hu₁]; exact hτ₁₂_diff).hasFDerivAt.comp u₂ hτ₂₁_diff.hasFDerivAt
    have hD_eq : fderiv ℝ (ψ₂ ∘ φ₁) (ψ₁ (φ₂ u₂)) = D := by
      rw [hφ₂u₂, h₁.2.2.2.2.1 hu₁]
    rw [hD_eq] at hcomp
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id u₂)
  have hι₂_diff : DifferentiableAt ℝ (ι ∘ φ₂) u₂ :=
    (h₂.2.2.2.2.2.2.2.2.1.contDiffAt (h₂.1.mem_nhds hu₂)).differentiableAt (by norm_num)
  have hN₂_diff : DifferentiableAt ℝ (N ∘ φ₂) u₂ :=
    (h₂.2.2.2.2.2.2.2.2.2.1.contDiffAt (h₂.1.mem_nhds hu₂)).differentiableAt (by norm_num)
  have hι₁_fd : fderiv ℝ (ι ∘ φ₁) u₁ = (fderiv ℝ (ι ∘ φ₂) u₂).comp D := by
    have hev : (ι ∘ φ₁) =ᶠ[𝓝 u₁] ((ι ∘ φ₂) ∘ (ψ₂ ∘ φ₁)) := by
      filter_upwards [hW₁₂_open.mem_nhds hu₁_W] with u ⟨_, huV₂⟩
      change ι (φ₁ u) = ι (φ₂ (ψ₂ (φ₁ u)))
      rw [h₂.2.2.2.2.2.1 huV₂]
    exact ((hι₂_diff.hasFDerivAt.comp u₁ hτ₁₂_diff.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  have hN₁_fd : fderiv ℝ (N ∘ φ₁) u₁ = (fderiv ℝ (N ∘ φ₂) u₂).comp D := by
    have hev : (N ∘ φ₁) =ᶠ[𝓝 u₁] ((N ∘ φ₂) ∘ (ψ₂ ∘ φ₁)) := by
      filter_upwards [hW₁₂_open.mem_nhds hu₁_W] with u ⟨_, huV₂⟩
      change N (φ₁ u) = N (φ₂ (ψ₂ (φ₁ u)))
      rw [h₂.2.2.2.2.2.1 huV₂]
    exact ((hN₂_diff.hasFDerivAt.comp u₁ hτ₁₂_diff.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  let S₁ : Euc[n] →L[ℝ] Euc[n] := E.comp (S₂.comp D)
  refine ⟨S₁, fun v ↦ ?_, ?_, ?_⟩
  · rw [hN₁_fd, hι₁_fd]
    change fderiv ℝ (N ∘ φ₂) u₂ (D v) = fderiv ℝ (ι ∘ φ₂) u₂ (D (E (S₂ (D v))))
    have hDEv : D (E (S₂ (D v))) = S₂ (D v) :=
      congrArg (fun L : Euc[n] →L[ℝ] Euc[n] ↦ L (S₂ (D v))) hDE
    rw [hDEv, hS₂_weing]
  · change H p = _
    rw [← hφ₂u₂, hH₂]
    exact (trace_conj_clm D E S₂ hDE).symm
  · have hS₁_sq : S₁.toLinearMap.comp S₁.toLinearMap =
        (E.comp ((S₂.comp S₂).comp D)).toLinearMap :=
      LinearMap.ext fun v ↦ by
        change E (S₂ (D (E (S₂ (D v))))) = E (S₂ (S₂ (D v)))
        have hDEv : D (E (S₂ (D v))) = S₂ (D v) :=
          congrArg (fun L : Euc[n] →L[ℝ] Euc[n] ↦ L (S₂ (D v))) hDE
        rw [hDEv]
    change A2 p = _
    rw [← hφ₂u₂, hA₂, hS₁_sq]
    exact (trace_conj_clm D E (S₂.comp S₂) hDE).symm

/-! ### Section 2: Coordinate Partial Derivatives and Diagonal Shape Operators on `Euc[2]` -/

private lemma fderiv_euc2_e0 {F : ℝ → ℝ → Euc[3]} {u : Euc[2]} {w : Euc[3]}
    (hd : DifferentiableAt ℝ (fun p : Euc[2] ↦ F (p 0) (p 1)) u)
    (h0 : HasDerivAt (fun θ ↦ F θ (u 1)) w (u 0)) :
    fderiv ℝ (fun p : Euc[2] ↦ F (p 0) (p 1)) u e[(0 : Fin 2)] = w := by
  let γ : ℝ → Euc[2] := fun t ↦ t • e[(0 : Fin 2)] + (u 1) • e[(1 : Fin 2)]
  have hγ : HasDerivAt γ e[(0 : Fin 2)] (u 0) :=
    (((hasDerivAt_id (u 0)).smul_const e[(0 : Fin 2)]).congr_deriv (one_smul ℝ _)).add_const
      ((u 1) • e[(1 : Fin 2)])
  have hγu : γ (u 0) = u := by
    ext i; fin_cases i <;> simp [γ]
  have hcomp : HasDerivAt ((fun p : Euc[2] ↦ F (p 0) (p 1)) ∘ γ)
      (fderiv ℝ (fun p : Euc[2] ↦ F (p 0) (p 1)) u e[(0 : Fin 2)]) (u 0) := by
    have hfd := hd.hasFDerivAt
    rw [← hγu] at hfd
    have := hfd.comp_hasDerivAt (u 0) hγ
    rwa [hγu] at this
  have heq : ((fun p : Euc[2] ↦ F (p 0) (p 1)) ∘ γ) = fun θ ↦ F θ (u 1) := by
    ext θ i; simp [γ]
  rw [heq] at hcomp
  exact hcomp.unique h0

private lemma fderiv_euc2_e1 {F : ℝ → ℝ → Euc[3]} {u : Euc[2]} {w : Euc[3]}
    (hd : DifferentiableAt ℝ (fun p : Euc[2] ↦ F (p 0) (p 1)) u)
    (h1 : HasDerivAt (fun σ ↦ F (u 0) σ) w (u 1)) :
    fderiv ℝ (fun p : Euc[2] ↦ F (p 0) (p 1)) u e[(1 : Fin 2)] = w := by
  let γ : ℝ → Euc[2] := fun t ↦ (u 0) • e[(0 : Fin 2)] + t • e[(1 : Fin 2)]
  have hγ : HasDerivAt γ e[(1 : Fin 2)] (u 1) :=
    (((hasDerivAt_id (u 1)).smul_const e[(1 : Fin 2)]).congr_deriv (one_smul ℝ _)).const_add
      ((u 0) • e[(0 : Fin 2)])
  have hγu : γ (u 1) = u := by
    ext i; fin_cases i <;> simp [γ]
  have hcomp : HasDerivAt ((fun p : Euc[2] ↦ F (p 0) (p 1)) ∘ γ)
      (fderiv ℝ (fun p : Euc[2] ↦ F (p 0) (p 1)) u e[(1 : Fin 2)]) (u 1) := by
    have hfd := hd.hasFDerivAt
    rw [← hγu] at hfd
    have := hfd.comp_hasDerivAt (u 1) hγ
    rwa [hγu] at this
  have heq : ((fun p : Euc[2] ↦ F (p 0) (p 1)) ∘ γ) = fun σ ↦ F (u 0) σ := by
    ext σ i; simp [γ]
  rw [heq] at hcomp
  exact hcomp.unique h1

private lemma euc2_eq_lincomb (v : Euc[2]) :
    v = (v 0) • e[(0 : Fin 2)] + (v 1) • e[(1 : Fin 2)] := by
  ext i; fin_cases i <;> simp

private lemma diagCLM_apply (κ₁ κ₂ : ℝ) (v : Euc[2]) :
    let S : Euc[2] →L[ℝ] Euc[2] :=
      (κ₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e[(0 : Fin 2)] +
      (κ₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e[(1 : Fin 2)]
    S v = (κ₁ * v 0) • e[(0 : Fin 2)] + (κ₂ * v 1) • e[(1 : Fin 2)] := by
  intro S
  ext i; fin_cases i <;> simp [S]

private lemma trace_diagCLM (κ₁ κ₂ : ℝ) :
    let S : Euc[2] →L[ℝ] Euc[2] :=
      (κ₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e[(0 : Fin 2)] +
      (κ₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e[(1 : Fin 2)]
    LinearMap.trace ℝ Euc[2] S.toLinearMap = κ₁ + κ₂ ∧
    LinearMap.trace ℝ Euc[2] (S.toLinearMap.comp S.toLinearMap) = κ₁ ^ 2 + κ₂ ^ 2 := by
  intro S
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hS0 : S e[(0 : Fin 2)] = κ₁ • e[(0 : Fin 2)] := by
    ext i; fin_cases i <;> simp [S]
  have hS1 : S e[(1 : Fin 2)] = κ₂ • e[(1 : Fin 2)] := by
    ext i; fin_cases i <;> simp [S]
  constructor
  · rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, hS0, hS1]
  · rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, hS0, hS1, sq]

/-! ### Section 3: Two-Chart Atlas on `S¹` and Periodic Descent -/

private lemma norm_sq_euc2_w (x : Euc[2]) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private noncomputable def circlePoint (θ : ℝ) : sphere (0 : Euc[2]) 1 :=
  ⟨Real.cos θ • e[(0 : Fin 2)] + Real.sin θ • e[(1 : Fin 2)], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖Real.cos θ • e[(0 : Fin 2)] + Real.sin θ • e[(1 : Fin 2)]‖ ^ 2 = 1 := by
      rw [norm_sq_euc2_w]; simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos θ • e[(0 : Fin 2)] + Real.sin θ • e[(1 : Fin 2)])]⟩

private lemma continuous_circlePoint : Continuous circlePoint :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))

private def euc2C (x : Euc[2]) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

private lemma continuous_euc2C : Continuous euc2C :=
  (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)

private lemma norm_euc2C (p : sphere (0 : Euc[2]) 1) : ‖euc2C p.1‖ = 1 := by
  have hp : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euc2_w, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : (euc2C p.1).re = p.1 0 := by simp [euc2C]
  have him : (euc2C p.1).im = p.1 1 := by simp [euc2C]
  rw [hre, him, show p.1 0 * p.1 0 + p.1 1 * p.1 1 = 1 by linear_combination hp, Real.sqrt_one]

private noncomputable def s1West : sphere (0 : Euc[2]) 1 :=
  ⟨-e[(0 : Fin 2)], by rw [mem_sphere_zero_iff_norm, norm_neg]; simp [PiLp.norm_single]⟩

private noncomputable def s1East : sphere (0 : Euc[2]) 1 :=
  ⟨e[(0 : Fin 2)], by rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]⟩

private noncomputable def circleAngle (p : sphere (0 : Euc[2]) 1) : ℝ :=
  Complex.arg (euc2C p.1)

private lemma circlePoint_circleAngle (p : sphere (0 : Euc[2]) 1) :
    circlePoint (circleAngle p) = p := by
  have hnorm := norm_euc2C p
  apply Subtype.ext; ext i; fin_cases i
  · have hc := Complex.norm_mul_cos_arg (euc2C p.1)
    have hre : (euc2C p.1).re = p.1 0 := by simp [euc2C]
    rw [hnorm, one_mul, hre] at hc
    simp [circlePoint, circleAngle, hc]
  · have hs := Complex.norm_mul_sin_arg (euc2C p.1)
    have him : (euc2C p.1).im = p.1 1 := by simp [euc2C]
    rw [hnorm, one_mul, him] at hs
    simp [circlePoint, circleAngle, hs]

private lemma circleAngle_circlePoint_sub_int (θ : ℝ) :
    ∃ n : ℤ, circleAngle (circlePoint θ) = θ + (n : ℝ) * (2 * Real.pi) := by
  have hp := circlePoint_circleAngle (circlePoint θ)
  have hc : Real.cos (circleAngle (circlePoint θ)) = Real.cos θ := by
    simpa [circlePoint] using congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 0) hp
  have hs : Real.sin (circleAngle (circlePoint θ)) = Real.sin θ := by
    simpa [circlePoint] using congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 1) hp
  have hexp : Complex.exp ((circleAngle (circlePoint θ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul] at him
  linarith

private lemma periodic_two_pi_int {α : Type*} {f : ℝ → α} (hf : ∀ t, f (t + 2 * Real.pi) = f t)
    (t : ℝ) (n : ℤ) :
    f (t + (n : ℝ) * (2 * Real.pi)) = f t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hf, ih]
  | pred k ih =>
    have hprev := hf (t + (-(k : ℤ) - 1 : ℤ) * (2 * Real.pi))
    have hsimp : t + (-(k : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
        t + (-(k : ℤ) : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hsimp, ih] at hprev
    exact hprev.symm

private lemma mem_compl_s1West_iff (p : sphere (0 : Euc[2]) 1) :
    p ∈ ({s1West}ᶜ : Set (sphere (0 : Euc[2]) 1)) ↔ euc2C p.1 ∈ Complex.slitPlane := by
  rw [mem_compl_singleton_iff, Complex.mem_slitPlane_iff]
  have hre : (euc2C p.1).re = p.1 0 := by simp [euc2C]
  have him : (euc2C p.1).im = p.1 1 := by simp [euc2C]
  rw [hre, him]
  refine ⟨fun hne ↦ ?_, fun h heq ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    have hp : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
      rw [← norm_sq_euc2_w, mem_sphere_zero_iff_norm.mp p.2, one_pow]
    have hx0 : p.1 0 = -1 := by nlinarith [hnot.1, hnot.2]
    apply hne; apply Subtype.ext; ext i; fin_cases i <;> simp [s1West, hx0, hnot.2]
  · subst heq
    rcases h with h0 | h1
    · have h0' : (s1West.1 0 : ℝ) = -1 := by simp [s1West]
      linarith
    · have h1' : (s1West.1 1 : ℝ) = 0 := by simp [s1West]
      exact h1 h1'

private noncomputable def s1Dom (b : Bool) : Set ℝ :=
  if b then Ioo 0 (2 * Real.pi) else Ioo (-Real.pi) Real.pi

private noncomputable def s1Target (b : Bool) : Set (sphere (0 : Euc[2]) 1) :=
  if b then {s1East}ᶜ else {s1West}ᶜ

private noncomputable def s1Psi (b : Bool) (p : sphere (0 : Euc[2]) 1) : ℝ :=
  if b then Complex.arg (euc2C (-p.1)) + Real.pi else Complex.arg (euc2C p.1)

private lemma s1Chart_props (b : Bool) :
    IsOpen (s1Dom b) ∧ IsOpen (s1Target b) ∧
    MapsTo circlePoint (s1Dom b) (s1Target b) ∧
    MapsTo (s1Psi b) (s1Target b) (s1Dom b) ∧
    LeftInvOn (s1Psi b) circlePoint (s1Dom b) ∧
    RightInvOn (s1Psi b) circlePoint (s1Target b) ∧
    ContinuousOn (s1Psi b) (s1Target b) := by
  have hfalse :
      IsOpen (Ioo (-Real.pi) Real.pi) ∧
      IsOpen ({s1West}ᶜ : Set (sphere (0 : Euc[2]) 1)) ∧
      MapsTo circlePoint (Ioo (-Real.pi) Real.pi) ({s1West}ᶜ) ∧
      MapsTo circleAngle ({s1West}ᶜ) (Ioo (-Real.pi) Real.pi) ∧
      LeftInvOn circleAngle circlePoint (Ioo (-Real.pi) Real.pi) ∧
      RightInvOn circleAngle circlePoint ({s1West}ᶜ) ∧
      ContinuousOn circleAngle ({s1West}ᶜ) := by
    have hright : RightInvOn circleAngle circlePoint ({s1West}ᶜ) :=
      fun p _ ↦ circlePoint_circleAngle p
    refine ⟨isOpen_Ioo, isClosed_singleton.isOpen_compl, fun θ hθ heq ↦ ?_, fun p hp ↦ ?_,
      fun θ hθ ↦ ?_, hright, ?_⟩
    · rw [mem_singleton_iff] at heq
      have hc : Real.cos θ = -1 := by
        simpa [circlePoint, s1West] using congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 0) heq
      have hs : Real.sin θ = 0 := by
        simpa [circlePoint, s1West] using congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 1) heq
      have harg := Complex.arg_cos_add_sin_mul_I (θ := θ) ⟨hθ.1, hθ.2.le⟩
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, Complex.arg_neg_one] at harg
      exact hθ.2.ne harg.symm
    · refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ hp ?_⟩
      rw [mem_singleton_iff, ← hright hp]
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [circlePoint, hpi, s1West]
    · have heuc : euc2C (circlePoint θ).1 =
          Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I := by
        simp [circlePoint, euc2C, Complex.ofReal_cos, Complex.ofReal_sin]
      unfold circleAngle
      rw [heuc]
      exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
    · exact Complex.continuousOn_arg.comp
        (continuous_euc2C.comp continuous_subtype_val).continuousOn
        fun p hp ↦ (mem_compl_s1West_iff p).mp hp
  cases b
  · exact hfalse
  · let negS : sphere (0 : Euc[2]) 1 → sphere (0 : Euc[2]) 1 :=
      fun p ↦ ⟨-p.1, by rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp p.2]⟩
    have hneg_cont : Continuous negS :=
      Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val.neg
    have hneg_mem : ∀ p : sphere (0 : Euc[2]) 1,
        p ∈ ({s1East}ᶜ : Set _) → negS p ∈ ({s1West}ᶜ : Set _) := by
      intro p hp heq
      apply hp; rw [mem_singleton_iff] at heq ⊢
      apply Subtype.ext; ext i
      have hi := congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 i) heq
      have hneg : (-p.1) i = -e[(0 : Fin 2)] i := hi
      simp only [PiLp.neg_apply] at hneg
      change p.1 i = e[(0 : Fin 2)] i
      linarith
    have hcp_shift : ∀ θ : ℝ, circlePoint (θ + Real.pi) = negS (circlePoint θ) := fun θ ↦ by
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [circlePoint, negS, Real.cos_add_pi, Real.sin_add_pi]
    have hcp_sub : ∀ θ : ℝ, negS (circlePoint θ) = circlePoint (θ - Real.pi) := fun θ ↦ by
      apply Subtype.ext; ext i; fin_cases i <;>
        simp [circlePoint, negS, Real.cos_sub_pi, Real.sin_sub_pi]
    refine ⟨isOpen_Ioo, isClosed_singleton.isOpen_compl, fun θ hθ heq ↦ ?_, fun p hp ↦ ?_,
      fun θ hθ ↦ ?_, fun p hp ↦ ?_, ?_⟩
    · have hsub : θ - Real.pi ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hne := hfalse.2.2.1 hsub
      apply hne
      rw [mem_singleton_iff] at heq ⊢
      rw [← hcp_sub, heq]
      apply Subtype.ext; ext i; dsimp only [negS]; simp [s1East, s1West]
    · have hmem := hfalse.2.2.2.1 (hneg_mem p hp)
      change circleAngle (negS p) + Real.pi ∈ Ioo 0 (2 * Real.pi)
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    · have hsub : θ - Real.pi ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      change Complex.arg (euc2C (-(circlePoint θ).1)) + Real.pi = θ
      have harg : Complex.arg (euc2C (-(circlePoint θ).1)) =
          circleAngle (circlePoint (θ - Real.pi)) := by
        change circleAngle (negS (circlePoint θ)) = _; rw [hcp_sub]
      rw [harg, hfalse.2.2.2.2.1 hsub]; ring
    · change circlePoint (circleAngle (negS p) + Real.pi) = p
      rw [hcp_shift, hfalse.2.2.2.2.2.1 (hneg_mem p hp)]
      apply Subtype.ext; ext i; dsimp only [negS]; simp
    · change ContinuousOn (fun p ↦ circleAngle (negS p) + Real.pi) ({s1East}ᶜ)
      exact (hfalse.2.2.2.2.2.2.comp hneg_cont.continuousOn fun p hp ↦ hneg_mem p hp).add
        continuousOn_const

private lemma s1Target_cover (p : sphere (0 : Euc[2]) 1) : ∃ b : Bool, p ∈ s1Target b := by
  by_cases hp : p = s1West
  · refine ⟨true, ?_⟩
    change p ≠ s1East
    intro h; rw [hp] at h
    have h0 := congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 0) h
    have hW : (s1West.1 0 : ℝ) = -1 := by simp [s1West]
    have hE : (s1East.1 0 : ℝ) = 1 := by simp [s1East]
    linarith
  · exact ⟨false, hp⟩

/-! ### Section 4: Main Theorem `wente_immersed_torus_core` -/

/-- Explicit `C^2` oriented immersion `(ι, N) : S¹ × S¹ → ℝ³` of the two-torus with constant
unnormalized mean curvature `H ≡ 1` whose image is not a round Euclidean sphere, proved
unconditionally under standard Lean axioms via Abresch's planar curvature-line family of Wente
tori (Abresch 1987, *J. Reine Angew. Math.* 374, 169–192; Wente 1986, *Pacific J. Math.* 121,
193–243). -/
theorem wente_immersed_torus_core :
    ∃ (ι N : sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1 → Euc[3]),
      HasImmersionMeanCurvature 2 ι N (fun _ ↦ 1) ∧ ¬ IsSphere (Set.range ι) := by
  obtain ⟨Xr, Nr, E1r, E2r, a1, a2, K1r, K2r, hX_cd, hN_cd, ha_pos, hfr, hderiv, hHsum,
    hper_all, hnotSphere⟩ := exists_wente_planar_parametrization
  let A2r : ℝ → ℝ → ℝ := fun θ σ ↦ K1r θ σ ^ 2 + K2r θ σ ^ 2
  let ι : sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1 → Euc[3] :=
    fun q ↦ Xr (circleAngle q.1) (circleAngle q.2)
  let N : sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1 → Euc[3] :=
    fun q ↦ Nr (circleAngle q.1) (circleAngle q.2)
  let A2 : sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1 → ℝ :=
    fun q ↦ A2r (circleAngle q.1) (circleAngle q.2)
  have hXr_eq : ∀ θ σ : ℝ, ι (circlePoint θ, circlePoint σ) = Xr θ σ := fun θ σ ↦ by
    obtain ⟨n₁, hn₁⟩ := circleAngle_circlePoint_sub_int θ
    obtain ⟨n₂, hn₂⟩ := circleAngle_circlePoint_sub_int σ
    change Xr (circleAngle (circlePoint θ)) (circleAngle (circlePoint σ)) = Xr θ σ
    rw [hn₁, hn₂]
    have h1 := periodic_two_pi_int (f := fun t ↦ Xr t (σ + (n₂ : ℝ) * (2 * Real.pi)))
      (fun t ↦ (hper_all t (σ + (n₂ : ℝ) * (2 * Real.pi))).1) θ n₁
    have h2 := periodic_two_pi_int (f := fun s ↦ Xr θ s) (fun s ↦ (hper_all θ s).2.1) σ n₂
    exact h1.trans h2
  have hNr_eq : ∀ θ σ : ℝ, N (circlePoint θ, circlePoint σ) = Nr θ σ := fun θ σ ↦ by
    obtain ⟨n₁, hn₁⟩ := circleAngle_circlePoint_sub_int θ
    obtain ⟨n₂, hn₂⟩ := circleAngle_circlePoint_sub_int σ
    change Nr (circleAngle (circlePoint θ)) (circleAngle (circlePoint σ)) = Nr θ σ
    rw [hn₁, hn₂]
    have h1 := periodic_two_pi_int (f := fun t ↦ Nr t (σ + (n₂ : ℝ) * (2 * Real.pi)))
      (fun t ↦ (hper_all t (σ + (n₂ : ℝ) * (2 * Real.pi))).2.2.1) θ n₁
    have h2 := periodic_two_pi_int (f := fun s ↦ Nr θ s) (fun s ↦ (hper_all θ s).2.2.2.1) σ n₂
    exact h1.trans h2
  have hA2_per : ∀ θ σ : ℝ,
      A2r (θ + 2 * Real.pi) σ = A2r θ σ ∧ A2r θ (σ + 2 * Real.pi) = A2r θ σ := fun θ σ ↦ by
    have hp := hper_all θ σ
    exact ⟨by simp only [A2r, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1],
      by simp only [A2r, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]⟩
  have hA2r_eq : ∀ θ σ : ℝ, A2 (circlePoint θ, circlePoint σ) = A2r θ σ := fun θ σ ↦ by
    obtain ⟨n₁, hn₁⟩ := circleAngle_circlePoint_sub_int θ
    obtain ⟨n₂, hn₂⟩ := circleAngle_circlePoint_sub_int σ
    change A2r (circleAngle (circlePoint θ)) (circleAngle (circlePoint σ)) = A2r θ σ
    rw [hn₁, hn₂]
    have h1 := periodic_two_pi_int (f := fun t ↦ A2r t (σ + (n₂ : ℝ) * (2 * Real.pi)))
      (fun t ↦ (hA2_per t (σ + (n₂ : ℝ) * (2 * Real.pi))).1) θ n₁
    have h2 := periodic_two_pi_int (f := fun s ↦ A2r θ s) (fun s ↦ (hA2_per θ s).2) σ n₂
    exact h1.trans h2
  have hX_fd0 : ∀ u : Euc[2], fderiv ℝ (fun p : Euc[2] ↦ Xr (p 0) (p 1)) u e[(0 : Fin 2)] =
      a1 (u 0) (u 1) • E1r (u 0) (u 1) := fun u ↦
    fderiv_euc2_e0 (hX_cd.differentiable (by norm_num) u) (hderiv (u 0) (u 1)).1
  have hX_fd1 : ∀ u : Euc[2], fderiv ℝ (fun p : Euc[2] ↦ Xr (p 0) (p 1)) u e[(1 : Fin 2)] =
      a2 (u 0) (u 1) • E2r (u 0) (u 1) := fun u ↦
    fderiv_euc2_e1 (hX_cd.differentiable (by norm_num) u) (hderiv (u 0) (u 1)).2.1
  have hN_fd0 : ∀ u : Euc[2], fderiv ℝ (fun p : Euc[2] ↦ Nr (p 0) (p 1)) u e[(0 : Fin 2)] =
      (K1r (u 0) (u 1) * a1 (u 0) (u 1)) • E1r (u 0) (u 1) := fun u ↦
    fderiv_euc2_e0 (hN_cd.differentiable one_ne_zero u) (hderiv (u 0) (u 1)).2.2.1
  have hN_fd1 : ∀ u : Euc[2], fderiv ℝ (fun p : Euc[2] ↦ Nr (p 0) (p 1)) u e[(1 : Fin 2)] =
      (K2r (u 0) (u 1) * a2 (u 0) (u 1)) • E2r (u 0) (u 1) := fun u ↦
    fderiv_euc2_e1 (hN_cd.differentiable one_ne_zero u) (hderiv (u 0) (u 1)).2.2.2
  let φ : Euc[2] → sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1 :=
    fun u ↦ (circlePoint (u 0), circlePoint (u 1))
  have hι_comp : ι ∘ φ = fun u : Euc[2] ↦ Xr (u 0) (u 1) := funext fun u ↦ hXr_eq (u 0) (u 1)
  have hN_comp : N ∘ φ = fun u : Euc[2] ↦ Nr (u 0) (u 1) := funext fun u ↦ hNr_eq (u 0) (u 1)
  let chartU : Bool → Bool → Set Euc[2] := fun b₁ b₂ ↦
    {u : Euc[2] | u 0 ∈ s1Dom b₁ ∧ u 1 ∈ s1Dom b₂}
  let chartV : Bool → Bool → Set (sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1) := fun b₁ b₂ ↦
    s1Target b₁ ×ˢ s1Target b₂
  let chartPsi : Bool → Bool → sphere (0 : Euc[2]) 1 × sphere (0 : Euc[2]) 1 → Euc[2] :=
    fun b₁ b₂ q ↦ s1Psi b₁ q.1 • e[(0 : Fin 2)] + s1Psi b₂ q.2 • e[(1 : Fin 2)]
  have hchart : ∀ b₁ b₂ : Bool,
      IsC2ImmersionChart 2 ι N (chartU b₁ b₂) (chartV b₁ b₂) φ (chartPsi b₁ b₂) := fun b₁ b₂ ↦ by
    have h1 := s1Chart_props b₁
    have h2 := s1Chart_props b₂
    let π₀ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 0
    let π₁ : Euc[2] →L[ℝ] ℝ := EuclideanSpace.proj 1
    rw [isC2ImmersionChart_iff]
    refine ⟨(h1.1.preimage π₀.continuous).inter (h2.1.preimage π₁.continuous),
      h1.2.1.prod h2.2.1,
      fun u hu ↦ ⟨h1.2.2.1 hu.1, h2.2.2.1 hu.2⟩,
      fun q hq ↦ ⟨by simpa [chartPsi] using h1.2.2.2.1 hq.1,
        by simpa [chartPsi] using h2.2.2.2.1 hq.2⟩,
      fun u hu ↦ by
        ext i; fin_cases i
        · simpa [chartPsi, φ] using h1.2.2.2.2.1 hu.1
        · simpa [chartPsi, φ] using h2.2.2.2.2.1 hu.2,
      fun q hq ↦ by
        apply Prod.ext
        · simpa [chartPsi, φ] using h1.2.2.2.2.2.1 hq.1
        · simpa [chartPsi, φ] using h2.2.2.2.2.2.1 hq.2,
      ((continuous_circlePoint.comp π₀.continuous).prodMk
        (continuous_circlePoint.comp π₁.continuous)).continuousOn,
      ((h1.2.2.2.2.2.2.comp continuousOn_fst (fun q (hq : q ∈ chartV b₁ b₂) ↦ hq.1)).smul
        continuousOn_const).add
        ((h2.2.2.2.2.2.2.comp continuousOn_snd (fun q (hq : q ∈ chartV b₁ b₂) ↦ hq.2)).smul
          continuousOn_const),
      by rw [hι_comp]; exact hX_cd.contDiffOn,
      by rw [hN_comp]; exact hN_cd.contDiffOn,
      fun u _ v₁ v₂ hv ↦ ?_,
      fun u _ v ↦ ?_⟩
    · have hsub : fderiv ℝ (ι ∘ φ) u (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      rw [hι_comp, euc2_eq_lincomb (v₁ - v₂), map_add, map_smul, map_smul,
        hX_fd0 u, hX_fd1 u, smul_smul, smul_smul] at hsub
      have hfu := hfr (u 0) (u 1)
      have ha1 : (v₁ - v₂) 0 * a1 (u 0) (u 1) = 0 := by
        have hi := congrArg (fun z : Euc[3] ↦ inner ℝ (E1r (u 0) (u 1)) z) hsub
        rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hfu.2.2.2.1, mul_zero, add_zero, real_inner_self_eq_norm_sq, hfu.2.2.2.2.1, one_pow,
          mul_one] at hi
        exact hi
      have ha2 : (v₁ - v₂) 1 * a2 (u 0) (u 1) = 0 := by
        have hi := congrArg (fun z : Euc[3] ↦ inner ℝ (E2r (u 0) (u 1)) z) hsub
        rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm (E1r (u 0) (u 1)) (E2r (u 0) (u 1)), hfu.2.2.2.1, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, hfu.2.2.2.2.2, one_pow, mul_one] at hi
        exact hi
      have hc1 : (v₁ - v₂) 0 = 0 := (mul_eq_zero.mp ha1).resolve_right (ha_pos (u 0) (u 1)).1.ne'
      have hc2 : (v₁ - v₂) 1 = 0 := (mul_eq_zero.mp ha2).resolve_right (ha_pos (u 0) (u 1)).2.ne'
      ext i; fin_cases i
      · exact sub_eq_zero.mp hc1
      · exact sub_eq_zero.mp hc2
    · have hfu := hfr (u 0) (u 1)
      have hNu : N (φ u) = Nr (u 0) (u 1) := hNr_eq (u 0) (u 1)
      rw [hNu, hι_comp, euc2_eq_lincomb v, map_add, map_smul, map_smul, hX_fd0 u, hX_fd1 u,
        inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hfu.2.1, hfu.2.2.1]
      ring
  have hcont_ι : Continuous ι := continuous_iff_continuousAt.mpr fun q ↦ by
    obtain ⟨b₁, hb₁⟩ := s1Target_cover q.1
    obtain ⟨b₂, hb₂⟩ := s1Target_cover q.2
    have hc := hchart b₁ b₂
    have hqV : q ∈ chartV b₁ b₂ := ⟨hb₁, hb₂⟩
    have hcomp_c : ContinuousOn ((ι ∘ φ) ∘ chartPsi b₁ b₂) (chartV b₁ b₂) :=
      (hc.2.2.2.2.2.2.2.2.1.continuousOn).comp hc.2.2.2.2.2.2.2.1 hc.2.2.2.1
    have hev : ι =ᶠ[𝓝 q] ((ι ∘ φ) ∘ chartPsi b₁ b₂) := by
      filter_upwards [hc.2.1.mem_nhds hqV] with r hr
      change ι r = ι (φ (chartPsi b₁ b₂ r))
      rw [hc.2.2.2.2.2.1 hr]
    exact (hcomp_c.continuousAt (hc.2.1.mem_nhds hqV)).congr hev.symm
  have hcont_N : Continuous N := continuous_iff_continuousAt.mpr fun q ↦ by
    obtain ⟨b₁, hb₁⟩ := s1Target_cover q.1
    obtain ⟨b₂, hb₂⟩ := s1Target_cover q.2
    have hc := hchart b₁ b₂
    have hqV : q ∈ chartV b₁ b₂ := ⟨hb₁, hb₂⟩
    have hcomp_c : ContinuousOn ((N ∘ φ) ∘ chartPsi b₁ b₂) (chartV b₁ b₂) :=
      (hc.2.2.2.2.2.2.2.2.2.1.continuousOn).comp hc.2.2.2.2.2.2.2.1 hc.2.2.2.1
    have hev : N =ᶠ[𝓝 q] ((N ∘ φ) ∘ chartPsi b₁ b₂) := by
      filter_upwards [hc.2.1.mem_nhds hqV] with r hr
      change N r = N (φ (chartPsi b₁ b₂ r))
      rw [hc.2.2.2.2.2.1 hr]
    exact (hcomp_c.continuousAt (hc.2.1.mem_nhds hqV)).congr hev.symm
  have himm : IsC2OrientedImmersion 2 ι N := by
    refine ⟨hcont_ι, hcont_N, fun q ↦ (hfr (circleAngle q.1) (circleAngle q.2)).1, fun q ↦ ?_⟩
    obtain ⟨b₁, hb₁⟩ := s1Target_cover q.1
    obtain ⟨b₂, hb₂⟩ := s1Target_cover q.2
    exact ⟨chartU b₁ b₂, chartV b₁ b₂, φ, chartPsi b₁ b₂, ⟨hb₁, hb₂⟩, hchart b₁ b₂⟩
  have hcurv : HasImmersionCurvature 2 ι N (fun _ ↦ 1) A2 := by
    refine hasImmersionCurvature_of_atlas himm fun q ↦ ?_
    obtain ⟨b₁, hb₁⟩ := s1Target_cover q.1
    obtain ⟨b₂, hb₂⟩ := s1Target_cover q.2
    refine ⟨chartU b₁ b₂, chartV b₁ b₂, φ, chartPsi b₁ b₂, ⟨hb₁, hb₂⟩, hchart b₁ b₂, fun u _ ↦ ?_⟩
    let κ₁ := K1r (u 0) (u 1)
    let κ₂ := K2r (u 0) (u 1)
    let S : Euc[2] →L[ℝ] Euc[2] :=
      (κ₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e[(0 : Fin 2)] +
      (κ₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e[(1 : Fin 2)]
    have htr := trace_diagCLM κ₁ κ₂
    refine ⟨S, fun v ↦ ?_, ?_, ?_⟩
    · rw [hN_comp, hι_comp, diagCLM_apply κ₁ κ₂ v]
      conv_lhs => rw [euc2_eq_lincomb v]
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hN_fd0 u, hN_fd1 u, hX_fd0 u, hX_fd1 u, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> dsimp [κ₁, κ₂] <;> ring
    · rw [htr.1, hHsum (u 0) (u 1)]
    · rw [htr.2, hA2r_eq (u 0) (u 1)]
  have hrange_eq : Set.range ι = Set.range (fun p : ℝ × ℝ ↦ Xr p.1 p.2) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨(circleAngle q.1, circleAngle q.2), rfl⟩
    · rintro ⟨⟨θ, σ⟩, rfl⟩; exact ⟨(circlePoint θ, circlePoint σ), hXr_eq θ σ⟩
  exact ⟨ι, N, ⟨A2, hcurv⟩, hrange_eq ▸ hnotSphere⟩

end PaperLib.MinimalSurface
