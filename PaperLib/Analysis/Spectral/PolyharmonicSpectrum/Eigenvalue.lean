module

public import PaperLib.Analysis.Spectral.PolyharmonicSpectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Spectral.CompactCoercive
import PaperLib.Analysis.Spectral.FormPerturbation
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional

/-!
# Higher-Order Buckling Spectrum and Compact Dirichlet Embeddings

Constructs the homogeneous Dirichlet Hilbert space $H^1_{0,D}(\Omega)$
(`PaperLib.PDE.DirichletH10`) with inner product
$B_1(\varphi, \psi) = \int_E \langle \nabla \varphi, \nabla \psi \rangle$, its isometric gradient
map into $L^2(\Omega; E)$, the dense-range forgetful embedding
$J_p : H^p_0(\Omega) \to H^1_{0,D}(\Omega)$ (`p ≥ 1`), Rellich--Kondrachov compactness of $J_p$
for $p \ge 2$ on bounded open sets, infinite-dimensionality of $H^1_{0,D}(\Omega)$ on nonempty
bounded open sets in positive dimension, the Courant--Fischer higher-order buckling eigenvalues
$\Lambda_{k+1}(\Omega, p)$ (`PaperLib.PDE.bucklingEigenvalue`), the complete variational spectral
theorem (`PaperLib.PDE.exists_bucklingEigenbasis`), and the classical-to-weak bridge for
$(-\Delta)^p u = \Lambda (-\Delta u)$.

## Main definitions

* `PaperLib.PDE.PreDirichletH10`, `PaperLib.PDE.DirichletH10`,
  `PaperLib.PDE.DirichletH10.ofTestFunctionₗ`, `PaperLib.PDE.DirichletH10.gradToLpₗᵢ`.
* `PaperLib.PDE.PolySobolevH0.toDirichletH10L`, `PaperLib.PDE.PolySobolevH0.equivDirichletH10`.
* `PaperLib.PDE.bucklingEigenvalue`, `PaperLib.PDE.IsClassicalBucklingEigenpair`.

## Main results

* `PaperLib.PDE.DirichletH10.denseRange_ofTestFunctionₗ`,
  `PaperLib.PDE.DirichletH10.induction_on`,
  `PaperLib.PDE.PolySobolevH0.denseRange_toDirichletH10L`,
  `PaperLib.PDE.PolySobolevH0.inner_toDirichletH10L`,
  `PaperLib.PDE.PolySobolevH0.isCompactOperator_toDirichletH10L`,
  `PaperLib.PDE.not_finiteDimensional_dirichletH10`.
* `PaperLib.PDE.bucklingEigenvalue_eq_courantFischer`, `PaperLib.PDE.bucklingEigenvalue_nonneg`,
  `PaperLib.PDE.exists_bucklingEigenbasis`, `PaperLib.PDE.bucklingEigenvalue_one`,
  `PaperLib.PDE.bucklingEigenvalue_pos`, `PaperLib.PDE.bucklingEigenvalue_mono`,
  `PaperLib.PDE.tendsto_bucklingEigenvalue`.
* `PaperLib.PDE.PolySobolevH0.energyForm_ofTestFunctionₗ_right_of_contDiffOn`,
  `PaperLib.PDE.energyForm_eq_mul_of_negIteratedLaplacian_eq`,
  `PaperLib.PDE.IsClassicalBucklingEigenpair.weak_eq`,
  `PaperLib.PDE.not_isClassicalBucklingEigenpair_of_nonpos`,
  `PaperLib.PDE.not_isClassicalBucklingEigenpair_zero`,
  `PaperLib.PDE.exists_bucklingEigenbasis_unitBall_fin2`,
  `PaperLib.PDE.bucklingEigenvalue_unitBall_fin2_pos`.

## References

* Vladimir G. Maz'ja, *Sobolev Spaces*, Springer, 1985, DOI `10.1007/978-3-662-09922-3`.
* Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI `10.1007/978-0-387-70914-7`.
* Qing-Ming Cheng and Hongcang Yang, "Universal Bounds for Eigenvalues of a Buckling Problem",
  *Communications in Mathematical Physics*, 262(3), 663--675, 2005,
  DOI `10.1007/s00220-005-1480-9`.
* Qiaoling Wang and Changyu Xia, "Universal Inequalities for Eigenvalues of the Buckling Problem
  of Arbitrary Order", *Communications in Mathematical Physics*, 2007,
  DOI `10.1007/s00220-006-0170-6`.
* Bernhard Kawohl, Howard A. Levine, and Waldemar Velte, "Buckling Eigenvalues for a Clamped
  Plate Embedded in an Elastic Medium and Related Questions", *SIAM Journal on Mathematical
  Analysis*, 24(2), 327--340, 1993, DOI `10.1137/0524022`.
-/

public section
noncomputable section

namespace PaperLib.PDE

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open TopologicalSpace UniformSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Dirichlet Hilbert Space `PreDirichletH10` and `DirichletH10` -/

section PreDirichletBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pre-completion inner product space for `H^1_{0,D}(Ω)`, carrying `𝓓(Ω, ℝ)`. -/
def PreDirichletH10 (Ω : Opens E) : Type _ := 𝓓(Ω, ℝ)

/-- Pointwise addition group structure on `PreDirichletH10 Ω` inherited from `𝓓(Ω, ℝ)`. -/
instance (Ω : Opens E) : AddCommGroup (PreDirichletH10 Ω) :=
  inferInstanceAs (AddCommGroup 𝓓(Ω, ℝ))

/-- Real scalar multiplication on `PreDirichletH10 Ω` inherited from `𝓓(Ω, ℝ)`. -/
instance (Ω : Opens E) : Module ℝ (PreDirichletH10 Ω) :=
  inferInstanceAs (Module ℝ 𝓓(Ω, ℝ))

namespace PreDirichletH10
variable {Ω : Opens E}

/-- Identification of `𝓓(Ω, ℝ)` with `PreDirichletH10 Ω`. -/
def toPre : 𝓓(Ω, ℝ) ≃ₗ[ℝ] PreDirichletH10 Ω := LinearEquiv.refl ℝ _

/-- Identification of `PreDirichletH10 Ω` with `𝓓(Ω, ℝ)`. -/
def ofPre : PreDirichletH10 Ω ≃ₗ[ℝ] 𝓓(Ω, ℝ) := toPre.symm

@[simp] lemma toPre_ofPre (u : PreDirichletH10 Ω) : toPre (ofPre u) = u := by
  exact toPre.apply_symm_apply u

@[simp] lemma ofPre_toPre (φ : 𝓓(Ω, ℝ)) : ofPre (toPre φ) = φ := by
  exact toPre.symm_apply_apply φ

end PreDirichletH10
end PreDirichletBase

section DirichletH10Space
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace PreDirichletH10
variable {Ω : Opens E}

/-- The Dirichlet pre-inner product `B₁(φ, ψ) = ∫ ⟨∇φ, ∇ψ⟩ dx` on `PreDirichletH10 Ω`. -/
abbrev preInner : PreInnerProductSpace.Core ℝ (PreDirichletH10 Ω) where
  inner u v := polyharmonicTestForm Ω 1 (ofPre u) (ofPre v)
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact polyharmonicTestForm_comm Ω 1 _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact polyharmonicTestForm_self_nonneg Ω 1 _
  add_left u v w := by simp only [map_add, LinearMap.add_apply]
  smul_left u v c := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]

/-- Seminormed additive group structure on `PreDirichletH10 Ω` induced by `preInner`. -/
instance : SeminormedAddCommGroup (PreDirichletH10 Ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)

/-- Real inner product space structure on `PreDirichletH10 Ω` induced by `preInner`. -/
instance : InnerProductSpace ℝ (PreDirichletH10 Ω) := InnerProductSpace.ofCore preInner

/-- Evaluation of the inner product on `PreDirichletH10 Ω`. -/
theorem inner_toPre (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪toPre φ, toPre ψ⟫_ℝ = polyharmonicTestForm Ω 1 φ ψ := by
  change polyharmonicTestForm Ω 1 (ofPre (toPre φ)) (ofPre (toPre ψ)) = _
  simp only [ofPre_toPre]

private lemma norm_toPre_sq (φ : 𝓓(Ω, ℝ)) :
    ‖toPre φ‖ ^ 2 = polyharmonicTestForm Ω 1 φ φ := by
  rw [← real_inner_self_eq_norm_sq, inner_toPre]

end PreDirichletH10

/-- Homogeneous Dirichlet Hilbert space `H^1_{0,D}(Ω)` as the completion of `PreDirichletH10 Ω`
with respect to the Dirichlet inner product `B₁(φ, ψ) = ∫ ⟨∇φ, ∇ψ⟩ dx`. -/
abbrev DirichletH10 (Ω : Opens E) := UniformSpace.Completion (PreDirichletH10 Ω)

namespace DirichletH10
variable {Ω : Opens E}

/-- Canonical dense linear map `𝓓(Ω, ℝ) →ₗ[ℝ] DirichletH10 Ω`. -/
def ofTestFunctionₗ : 𝓓(Ω, ℝ) →ₗ[ℝ] DirichletH10 Ω :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (PreDirichletH10.toPre (Ω := Ω)).toLinearMap

theorem ofTestFunctionₗ_apply (φ : 𝓓(Ω, ℝ)) :
    ofTestFunctionₗ φ = (PreDirichletH10.toPre φ : DirichletH10 Ω) := by
  rw [ofTestFunctionₗ]; rfl

/-- Inner product of two test functions embedded in `DirichletH10 Ω`. -/
@[simp] theorem inner_ofTestFunctionₗ (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪ofTestFunctionₗ φ, ofTestFunctionₗ ψ⟫_ℝ = polyharmonicTestForm Ω 1 φ ψ := by
  rw [ofTestFunctionₗ_apply, ofTestFunctionₗ_apply, UniformSpace.Completion.inner_coe,
    PreDirichletH10.inner_toPre]

/-- Squared `DirichletH10 Ω` norm of an embedded test function. -/
theorem norm_ofTestFunctionₗ_sq (φ : 𝓓(Ω, ℝ)) :
    ‖ofTestFunctionₗ φ‖ ^ 2 = polyharmonicTestForm Ω 1 φ φ := by
  rw [← real_inner_self_eq_norm_sq, inner_ofTestFunctionₗ]

/-- Test functions have dense range in `DirichletH10 Ω`. -/
theorem denseRange_ofTestFunctionₗ (Ω : Opens E) :
    DenseRange (ofTestFunctionₗ (Ω := Ω)) :=
  UniformSpace.Completion.denseRange_coe.comp
    (PreDirichletH10.toPre (Ω := Ω)).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- Topological induction principle on `DirichletH10 Ω` from `𝓓(Ω, ℝ)`. -/
@[elab_as_elim] theorem induction_on {P : DirichletH10 Ω → Prop} (w : DirichletH10 Ω)
    (hp : IsClosed {w | P w}) (h : ∀ φ : 𝓓(Ω, ℝ), P (ofTestFunctionₗ φ)) : P w :=
  (denseRange_ofTestFunctionₗ Ω).induction_on w hp h

/-- In positive ambient dimension, `ofTestFunctionₗ` is injective into `DirichletH10 Ω`. -/
theorem ofTestFunctionₗ_injective (hdim : 1 ≤ Module.finrank ℝ E) :
    Function.Injective (ofTestFunctionₗ (Ω := Ω)) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have h0 : polyharmonicTestForm Ω 1 φ φ = 0 := by
    rw [← norm_ofTestFunctionₗ_sq, hφ, norm_zero, sq, mul_zero]
  by_contra hne
  exact (polyharmonicTestForm_isPosDefOn hdim Ω 1 φ trivial hne).ne' h0

private lemma inner_gradientTestFunctionLp_two (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ,
      gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 ψ⟫_ℝ =
      polyharmonicTestForm Ω 1 φ ψ := by
  rw [L2.inner_def, polyharmonicTestForm_apply]
  refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by
      rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, polyharmonicGradInner_two_mul_add_one,
        iteratedLaplacian_zero, iteratedLaplacian_zero,
        _root_.TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h),
        inner_zero_left])
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx hy
  rw [hx, hy, show (1 : ℕ) = 2 * 0 + 1 from rfl, polyharmonicGradInner_two_mul_add_one,
    iteratedLaplacian_zero, iteratedLaplacian_zero, real_inner_comm]

/-- Isometric gradient map `∇ : DirichletH10 Ω →ₗᵢ[ℝ] L²(Ω; E)` extending `φ ↦ ∇φ|_{Ω}`. -/
def gradToLpₗᵢ : DirichletH10 Ω →ₗᵢ[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) :=
  ({ toLinearMap := (gradientTestFunctionLpₗ (volume : Measure E) Ω 2).comp
       PreDirichletH10.ofPre.toLinearMap
     norm_map' := fun u ↦ by
       obtain ⟨φ, rfl⟩ := PreDirichletH10.toPre.surjective u
       rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply,
         LinearEquiv.coe_toLinearMap, PreDirichletH10.ofPre_toPre, gradientTestFunctionLpₗ_apply,
         ← real_inner_self_eq_norm_sq, inner_gradientTestFunctionLp_two,
         PreDirichletH10.norm_toPre_sq] } :
    PreDirichletH10 Ω →ₗᵢ[ℝ] Lp E 2 (volume.restrict (Ω : Set E))).fromCompletion

@[simp] theorem gradToLpₗᵢ_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    gradToLpₗᵢ (ofTestFunctionₗ φ) = gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ := by
  simp [gradToLpₗᵢ, ofTestFunctionₗ_apply, LinearIsometry.fromCompletion_apply_coe]

/-- Squared `L²(Ω; E)` norm of `gradToLpₗᵢ` on an embedded test function equals `B₁(φ, φ)`. -/
theorem norm_gradToLpₗᵢ_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    ‖gradToLpₗᵢ (ofTestFunctionₗ φ)‖ ^ 2 = polyharmonicTestForm Ω 1 φ φ := by
  rw [LinearIsometry.norm_map, norm_ofTestFunctionₗ_sq]

end DirichletH10

/-! ### 2. Forgetful Embeddings into `DirichletH10`, Compactness, and Infinite Dimensionality -/

namespace PolySobolevH0
variable {Ω : Opens E}

/-- Continuous contractive forgetful map `J_p : H^p_0(Ω) →L[ℝ] DirichletH10 Ω` for `1 ≤ p`. -/
def toDirichletH10L {p : ℕ} (hp : 1 ≤ p) : PolySobolevH0 Ω p →L[ℝ] DirichletH10 Ω :=
  (LinearMap.mkContinuous
    ((DirichletH10.ofTestFunctionₗ (Ω := Ω)).comp (PrePolySobolev.ofPre p).toLinearMap) 1
    fun u ↦ by
      obtain ⟨φ, rfl⟩ := (PrePolySobolev.toPre p).surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, PrePolySobolev.ofPre_toPre,
        DirichletH10.norm_ofTestFunctionₗ_sq, ← real_inner_self_eq_norm_sq,
        PrePolySobolev.inner_toPre]
      exact Finset.single_le_sum (fun r _ ↦ polyharmonicTestForm_self_nonneg Ω r φ)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).fromCompletion

@[simp] theorem toDirichletH10L_ofTestFunctionₗ {p : ℕ} (hp : 1 ≤ p) (φ : 𝓓(Ω, ℝ)) :
    toDirichletH10L hp (ofTestFunctionₗ p φ) = DirichletH10.ofTestFunctionₗ φ := by
  simp only [toDirichletH10L, ofTestFunctionₗ_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PrePolySobolev.ofPre_toPre]

/-- Contractivity of `toDirichletH10L`: `‖J_p u‖ ≤ ‖u‖`. -/
theorem norm_toDirichletH10L_le {p : ℕ} (hp : 1 ≤ p) (u : PolySobolevH0 Ω p) :
    ‖toDirichletH10L hp u‖ ≤ ‖u‖ := by
  refine u.induction_on (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  rw [toDirichletH10L_ofTestFunctionₗ, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    DirichletH10.norm_ofTestFunctionₗ_sq, norm_ofTestFunctionₗ_sq]
  exact Finset.single_le_sum (fun r _ ↦ polyharmonicTestForm_self_nonneg Ω r φ)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))

/-- For `1 ≤ p`, `toDirichletH10L hp` has dense range in `DirichletH10 Ω`. -/
theorem denseRange_toDirichletH10L {p : ℕ} (hp : 1 ≤ p) :
    DenseRange (toDirichletH10L (Ω := Ω) hp) :=
  (DirichletH10.denseRange_ofTestFunctionₗ Ω).mono <| by
    rintro _ ⟨φ, rfl⟩
    exact ⟨ofTestFunctionₗ p φ, toDirichletH10L_ofTestFunctionₗ hp φ⟩

/-- The `DirichletH10 Ω` inner product along `toDirichletH10L hp` recovers `energyForm hp`. -/
theorem inner_toDirichletH10L {p : ℕ} (hp : 1 ≤ p) (u v : PolySobolevH0 Ω p) :
    ⟪toDirichletH10L hp u, toDirichletH10L hp v⟫_ℝ = energyForm hp u v :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦
    v.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ by simp

/-- Squared `DirichletH10 Ω` norm of `toDirichletH10L hp u` equals `energyForm hp u u`. -/
theorem norm_toDirichletH10L_sq {p : ℕ} (hp : 1 ≤ p) (u : PolySobolevH0 Ω p) :
    ‖toDirichletH10L hp u‖ ^ 2 = energyForm hp u u := by
  rw [← real_inner_self_eq_norm_sq, inner_toDirichletH10L]

/-- Compatibility of `toDirichletH10L` with `toLowerLeL`. -/
theorem toDirichletH10L_toLowerLeL {r p : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p)
    (u : PolySobolevH0 Ω p) :
    toDirichletH10L hr (toLowerLeL hrp u) = toDirichletH10L (hr.trans hrp) u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by simp

/-- Continuous linear equivalence `H^1_0(Ω) ≃L[ℝ] DirichletH10 Ω` on bounded open sets in positive
dimension, constructed via Poincaré coercivity. -/
def equivDirichletH10 (hdim : 1 ≤ Module.finrank ℝ E) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    PolySobolevH0 Ω 1 ≃L[ℝ] DirichletH10 Ω :=
  let R : ℝ := (hΩ.subset_ball (0 : E)).choose
  have hR : (Ω : Set E) ⊆ Metric.ball 0 R := (hΩ.subset_ball (0 : E)).choose_spec
  let C : ℝ := Real.sqrt (1 + (2 * R) ^ 2)
  let invL : DirichletH10 Ω →L[ℝ] PolySobolevH0 Ω 1 :=
    (LinearMap.mkContinuous
      ((ofTestFunctionₗ (Ω := Ω) 1).comp PreDirichletH10.ofPre.toLinearMap) C
      fun u ↦ by
        obtain ⟨φ, rfl⟩ := PreDirichletH10.toPre.surjective u
        have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)),
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PreDirichletH10.ofPre_toPre,
          norm_ofTestFunctionₗ_sq, Finset.sum_range_succ, Finset.sum_range_one, mul_pow,
          Real.sq_sqrt (by positivity), PreDirichletH10.norm_toPre_sq]
        have hpoinc := energyForm_zero_le_mul_one_of_subset_ball hdim hR (le_refl 1)
          (ofTestFunctionₗ 1 φ)
        simp only [energyForm_ofTestFunctionₗ] at hpoinc
        linarith).fromCompletion
  have hinv_test (φ : 𝓓(Ω, ℝ)) : invL (DirichletH10.ofTestFunctionₗ φ) = ofTestFunctionₗ 1 φ := by
    rw [DirichletH10.ofTestFunctionₗ_apply, ContinuousLinearMap.fromCompletion_apply_coe]
    rfl
  have hleft (w : PolySobolevH0 Ω 1) : invL (toDirichletH10L (le_refl 1) w) = w :=
    w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
      rw [toDirichletH10L_ofTestFunctionₗ, hinv_test]
  have hright (y : DirichletH10 Ω) : toDirichletH10L (le_refl 1) (invL y) = y :=
    y.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
      rw [hinv_test, toDirichletH10L_ofTestFunctionₗ]
  { toLinearEquiv := LinearEquiv.ofLinearMap
      (toDirichletH10L (le_refl 1)).toLinearMap invL.toLinearMap
      (LinearMap.ext hright) (LinearMap.ext hleft)
    continuous_toFun := (toDirichletH10L (le_refl 1)).continuous
    continuous_invFun := invL.continuous }

@[simp] theorem equivDirichletH10_apply (hdim : 1 ≤ Module.finrank ℝ E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (u : PolySobolevH0 Ω 1) :
    equivDirichletH10 hdim hΩ u = toDirichletH10L (le_refl 1) u := by
  rw [equivDirichletH10]; rfl

@[simp] theorem equivDirichletH10_symm_ofTestFunctionₗ (hdim : 1 ≤ Module.finrank ℝ E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (φ : 𝓓(Ω, ℝ)) :
    (equivDirichletH10 hdim hΩ).symm (DirichletH10.ofTestFunctionₗ φ) =
      ofTestFunctionₗ 1 φ := by
  apply (equivDirichletH10 hdim hΩ).injective
  simp

/-- On bounded domains in positive dimension, `toDirichletH10L hp` is injective for `1 ≤ p`. -/
theorem toDirichletH10L_injective {p : ℕ} (hp : 1 ≤ p) (hdim : 1 ≤ Module.finrank ℝ E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) :
    Function.Injective (toDirichletH10L (Ω := Ω) hp) := fun u v huv ↦ by
  apply toLowerLeL_injective hp
  apply (equivDirichletH10 hdim hΩ).injective
  simpa only [equivDirichletH10_apply, toDirichletH10L_toLowerLeL] using huv

section Compactness
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Compactness of `toDirichletH10L` for `2 ≤ p` on bounded domains**: for `2 ≤ p` and bounded
`Ω`, the forgetful map `J_p : H^p_0(Ω) →L[ℝ] DirichletH10 Ω` is a compact linear operator. -/
theorem isCompactOperator_toDirichletH10L {p : ℕ} (hp : 2 ≤ p)
    (hΩ : Bornology.IsBounded (Ω : Set E)) :
    IsCompactOperator (toDirichletH10L (Ω := Ω) (by omega : 1 ≤ p)) := by
  set J := toDirichletH10L (Ω := Ω) (by omega : 1 ≤ p)
  set G := (DirichletH10.gradToLpₗᵢ (Ω := Ω)).toContinuousLinearMap.comp J
  have hG : IsCompactOperator G := by
    refine _root_.TauCeti.isCompactOperator_of_forall_isCompactOperator_compLpL_comp ℝ fun ℓ ↦ ?_
    let v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    let Tv : PolySobolevH0 Ω p →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
      (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        ((toW1p0L (le_refl 1)).comp (partialDerivLeL (by omega : 1 + 1 ≤ p) v))
    have hTv_eq : (ℓ.compLpL 2 (volume.restrict (Ω : Set E))).comp G = Tv := by
      ext u : 1
      refine u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
      apply Lp.ext
      have h1 : (ℓ.compLpL 2 (volume.restrict (Ω : Set E))).comp G (ofTestFunctionₗ p φ) =
          ℓ.compLpL 2 (volume.restrict (Ω : Set E))
            (gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ) := by
        simp [G, J]
      have h2 : Tv (ofTestFunctionₗ p φ) =
          toLpL (ofTestFunctionₗ 1 (TestFunction.lineDerivCLM ℝ v φ)) := by
        dsimp only [Tv]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          partialDerivLeL_ofTestFunctionₗ, valueL_toW1p0L]
      rw [h1, h2]
      filter_upwards [ℓ.coeFn_compLpL (gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 φ),
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
        toLpL_ofTestFunctionₗ_ae_eq 1 (TestFunction.lineDerivCLM ℝ v φ)] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, congrFun (TestFunction.coe_lineDerivCLM φ v) x,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      have hv : ℓ = InnerProductSpace.toDual ℝ E v :=
        ((InnerProductSpace.toDual ℝ E).apply_symm_apply ℓ).symm
      rw [hv, toDual_apply_apply, real_inner_comm, inner_gradient_left]
    change IsCompactOperator ⇑((ℓ.compLpL 2 (volume.restrict (Ω : Set E))).comp G)
    rw [hTv_eq]
    exact (W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) hΩ).comp_clm
      ((toW1p0L (le_refl 1)).comp (partialDerivLeL (by omega : 1 + 1 ≤ p) v))
  obtain ⟨K, hK, hK0⟩ := hG
  exact ⟨DirichletH10.gradToLpₗᵢ ⁻¹' K,
    DirichletH10.gradToLpₗᵢ.isometry.isClosedEmbedding.isCompact_preimage hK, hK0⟩

end Compactness
end PolySobolevH0

section InfiniteDimensional
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- On a nonempty bounded open subset `Ω` of a positive-dimensional inner product space `E`,
`DirichletH10 Ω` is infinite-dimensional. -/
theorem not_finiteDimensional_dirichletH10 {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E)
    (hne : (Ω : Set E).Nonempty) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ¬ FiniteDimensional ℝ (DirichletH10 Ω) := by
  intro hfin
  have : FiniteDimensional ℝ (PolySobolevH0 Ω 1) :=
    Module.Finite.equiv (PolySobolevH0.equivDirichletH10 hdim hΩ).symm.toLinearEquiv
  have : FiniteDimensional ℝ (W1p0 (volume : Measure E) Ω 2) :=
    Module.Finite.equiv PolySobolevH0.equivW1p0.toLinearEquiv
  let L := W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  let R : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))) := LinearMap.range L.toLinearMap
  have : FiniteDimensional ℝ R := LinearMap.finiteDimensional_range L.toLinearMap
  have hcl : IsClosed (R : Set (Lp ℝ 2 (volume.restrict (Ω : Set E)))) :=
    R.isClosed_of_finiteDimensional
  have htop : (R : Set (Lp ℝ 2 (volume.restrict (Ω : Set E)))) = Set.univ := by
    rw [← hcl.closure_eq, LinearMap.coe_range, ContinuousLinearMap.coe_coe,
      W1p0.denseRange_valueL_two.closure_eq]
  have hsurj : Function.Surjective L.toLinearMap := fun y ↦ Set.eq_univ_iff_forall.mp htop y
  have hfinL2 : FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))) :=
    Module.Finite.of_surjective L.toLinearMap hsurj
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le zero_lt_one hdim)
  exact MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) (volume : Measure E)
    Ω.isOpen hne hfinL2

end InfiniteDimensional

/-! ### 3. Variational Buckling Eigenvalues and Spectral Sequence -/

/-- The `k`-th higher-order polyharmonic buckling eigenvalue `Λ_{k+1}(Ω, p)` (`0`-indexed), defined
for `1 ≤ p` as the Courant--Fischer min-max eigenvalue of `(B_p, B_1)` on `H^p_0(Ω)` and `0` for
`p = 0`. -/
def bucklingEigenvalue (Ω : Opens E) (p k : ℕ) : ℝ :=
  if hp : 1 ≤ p then
    (PolySobolevH0.energyForm (Ω := Ω) (le_refl p)).toBilinForm.courantFischer
      (PolySobolevH0.energyForm (Ω := Ω) hp).toBilinForm ⊤ k
  else 0

/-- Definitional expansion of `bucklingEigenvalue`. -/
theorem bucklingEigenvalue_def (Ω : Opens E) (p k : ℕ) :
    bucklingEigenvalue Ω p k =
      if hp : 1 ≤ p then
        (PolySobolevH0.energyForm (Ω := Ω) (le_refl p)).toBilinForm.courantFischer
          (PolySobolevH0.energyForm (Ω := Ω) hp).toBilinForm ⊤ k
      else 0 := by
  rw [bucklingEigenvalue]

@[simp] theorem bucklingEigenvalue_zero (Ω : Opens E) (k : ℕ) :
    bucklingEigenvalue Ω 0 k = 0 := by simp [bucklingEigenvalue]

/-- Courant--Fischer min-max formula for `bucklingEigenvalue Ω p k` when `1 ≤ p`. -/
theorem bucklingEigenvalue_eq_courantFischer {Ω : Opens E} {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    bucklingEigenvalue Ω p k =
      (PolySobolevH0.energyForm (Ω := Ω) (le_refl p)).toBilinForm.courantFischer
        (PolySobolevH0.energyForm (Ω := Ω) hp).toBilinForm ⊤ k := by
  simp only [bucklingEigenvalue, hp, ↓reduceDIte]

/-- Nonnegativity of `bucklingEigenvalue Ω p k` on bounded domains in positive dimension. -/
theorem bucklingEigenvalue_nonneg {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) (p k : ℕ) :
    0 ≤ bucklingEigenvalue Ω p k := by
  by_cases hp : 1 ≤ p
  · rw [bucklingEigenvalue_eq_courantFischer hp]
    exact LinearMap.BilinForm.courantFischer_nonneg
      (PolySobolevH0.energyForm_isNonnegOn (le_refl p))
      (PolySobolevH0.isPosDefOn_energyForm_of_isBounded hp hdim hΩ) k
  · rw [show p = 0 by omega, bucklingEigenvalue_zero]

private lemma le_apply_self_of_forall_lt_inner_eq_zero {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (hsymm : ∀ u v : V, B u v = B v u)
    {J : V →L[ℝ] H} {basis : HilbertBasis ℕ ℝ H} {eigval : ℕ → ℝ} {eigvec : ℕ → V}
    (hpos : ∀ n, 0 < eigval n) (hmono : Monotone eigval)
    (hJeq : ∀ n, J (eigvec n) = basis n)
    (hsum : ∀ x : H, HasSum (fun n ↦ (eigval n)⁻¹ • basis.repr x n • basis n)
      (hB.formSolutionOperator J x))
    (k : ℕ) (v : V) (horth : ∀ j < k, ⟪J (eigvec j), J v⟫_ℝ = 0) :
    eigval k * ⟪J v, J v⟫_ℝ ≤ B v v := by
  let x : H := J v
  let w : V := hB.formSolutionMap J x
  have hrepr_zero : ∀ j < k, basis.repr x j = 0 := fun j hj ↦ by
    rw [HilbertBasis.repr_apply_apply, ← hJeq j]
    exact horth j hj
  have hsum_S : HasSum (fun n ↦ (eigval n)⁻¹ * (basis.repr x n) ^ 2)
      ⟪x, hB.formSolutionOperator J x⟫_ℝ := by
    rw [← innerSL_apply_apply ℝ]
    convert (hsum x).mapL (innerSL ℝ x) using 1
    ext n
    simp only [innerSL_apply_apply, inner_smul_right,
      real_inner_comm (basis n) x, ← HilbertBasis.repr_apply_apply]
    ring
  have hsum_x : HasSum (fun n ↦ (eigval k)⁻¹ * (basis.repr x n) ^ 2)
      ((eigval k)⁻¹ * ⟪x, x⟫_ℝ) := by
    refine HasSum.mul_left (eigval k)⁻¹ ?_
    rw [← innerSL_apply_apply ℝ]
    convert (basis.hasSum_repr x).mapL (innerSL ℝ x) using 1
    ext n
    simp only [innerSL_apply_apply, inner_smul_right,
      real_inner_comm (basis n) x, ← HilbertBasis.repr_apply_apply]
    ring
  have hS_le : ⟪x, hB.formSolutionOperator J x⟫_ℝ ≤ (eigval k)⁻¹ * ⟪x, x⟫_ℝ := by
    refine hasSum_le (fun n ↦ ?_) hsum_S hsum_x
    rcases lt_or_ge n k with hnk | hkn
    · rw [hrepr_zero n hnk, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (inv_anti₀ (hpos k) (hmono hkn)) (sq_nonneg _)
  have hpos_k : 0 < eigval k := hpos k
  have hquad : 0 ≤ B (eigval k • w - v) (eigval k • w - v) := hB.apply_self_nonneg _
  have hexp : B (eigval k • w - v) (eigval k • w - v) =
      (eigval k) ^ 2 * ⟪x, hB.formSolutionOperator J x⟫_ℝ -
        2 * eigval k * ⟪x, x⟫_ℝ + B v v := by
    have hww : B w w = ⟪x, hB.formSolutionOperator J x⟫_ℝ :=
      (hB.inner_formSolutionOperator_self J x).symm
    have hwv : B w v = ⟪x, x⟫_ℝ := hB.apply_formSolutionMap J x v
    have hvw : B v w = ⟪x, x⟫_ℝ := (hsymm v w).trans hwv
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hww, hwv, hvw]
    ring
  have hmul : (eigval k) ^ 2 * ⟪x, hB.formSolutionOperator J x⟫_ℝ ≤ eigval k * ⟪x, x⟫_ℝ := by
    calc (eigval k) ^ 2 * ⟪x, hB.formSolutionOperator J x⟫_ℝ
        ≤ (eigval k) ^ 2 * ((eigval k)⁻¹ * ⟪x, x⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hS_le (sq_nonneg _)
      _ = eigval k * (eigval k * (eigval k)⁻¹) * ⟪x, x⟫_ℝ := by ring
      _ = eigval k * ⟪x, x⟫_ℝ := by rw [mul_inv_cancel₀ hpos_k.ne', mul_one]
  linarith

/-- **Spectral sequence and variational characterization for higher-order polyharmonic buckling**:
for `1 ≤ dim E`, `2 ≤ p`, and nonempty bounded open `Ω ⊆ E`, there exist a Hilbert basis `basis`
of `DirichletH10 Ω`, a positive nondecreasing divergent sequence `eigval` equal to
`bucklingEigenvalue Ω p`, and `B₁`-orthonormal eigenfunctions `eigvec : ℕ → H^p_0(Ω)` satisfying
the weak buckling equation and the orthogonal-complement Rayleigh inequality. -/
theorem exists_bucklingEigenbasis {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E) {p : ℕ}
    (hp : 2 ≤ p) (hne : (Ω : Set E).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set E)) :
    ∃ (basis : HilbertBasis ℕ ℝ (DirichletH10 Ω)) (eigval : ℕ → ℝ)
      (eigvec : ℕ → PolySobolevH0 Ω p),
      (∀ k, 0 < eigval k) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ k, PolySobolevH0.toDirichletH10L (by omega : 1 ≤ p) (eigvec k) = basis k) ∧
      (∀ i j, PolySobolevH0.energyForm (by omega : 1 ≤ p) (eigvec i) (eigvec j) =
        if i = j then 1 else 0) ∧
      (∀ k v, PolySobolevH0.energyForm (le_refl p) (eigvec k) v =
        eigval k * PolySobolevH0.energyForm (by omega : 1 ≤ p) (eigvec k) v) ∧
      (∀ k, eigval k = bucklingEigenvalue Ω p k) ∧
      (∀ k v, (∀ j < k, PolySobolevH0.energyForm (by omega : 1 ≤ p) (eigvec j) v = 0) →
        bucklingEigenvalue Ω p k * PolySobolevH0.energyForm (by omega : 1 ≤ p) v v ≤
          PolySobolevH0.energyForm (le_refl p) v v) := by
  have hp1 : 1 ≤ p := by omega
  have hB : IsCoercive (PolySobolevH0.energyForm (Ω := Ω) (le_refl p)) :=
    PolySobolevH0.isCoercive_energyForm_top hp1 hdim hbdd
  have hJ : IsCompactOperator (PolySobolevH0.toDirichletH10L (Ω := Ω) hp1) :=
    PolySobolevH0.isCompactOperator_toDirichletH10L hp hbdd
  have hdense : DenseRange (PolySobolevH0.toDirichletH10L (Ω := Ω) hp1) :=
    PolySobolevH0.denseRange_toDirichletH10L hp1
  have hsymm : ∀ u v : PolySobolevH0 Ω p,
      PolySobolevH0.energyForm (le_refl p) u v = PolySobolevH0.energyForm (le_refl p) v u :=
    PolySobolevH0.energyForm_comm (le_refl p)
  have hinf : ¬ FiniteDimensional ℝ (DirichletH10 Ω) :=
    not_finiteDimensional_dirichletH10 hdim hne hbdd
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, hsum⟩ :=
    hB.exists_hilbertBasis_nat_forall_apply_eq_smul_inner hJ hdense hsymm hinf
  have hortho : ∀ i j, PolySobolevH0.energyForm hp1 (eigvec i) (eigvec j) =
      if i = j then 1 else 0 := fun i j ↦ by
    rw [← PolySobolevH0.inner_toDirichletH10L hp1, hJeq i, hJeq j]
    by_cases hij : i = j
    · subst hij
      simp [basis.orthonormal.1 i]
    · simp [hij, basis.orthonormal.2 hij]
  have heig' : ∀ k v, PolySobolevH0.energyForm (le_refl p) (eigvec k) v =
      eigval k * PolySobolevH0.energyForm hp1 (eigvec k) v := fun k v ↦ by
    rw [heig k v, PolySobolevH0.inner_toDirichletH10L hp1]
  have hcomp : ∀ k v, (∀ j < k, PolySobolevH0.energyForm hp1 (eigvec j) v = 0) →
      eigval k * PolySobolevH0.energyForm hp1 v v ≤
        PolySobolevH0.energyForm (le_refl p) v v := fun k v horth ↦ by
    rw [← PolySobolevH0.inner_toDirichletH10L hp1]
    exact le_apply_self_of_forall_lt_inner_eq_zero hB hsymm hpos hmono hJeq hsum k v
      fun j hj ↦ by rw [PolySobolevH0.inner_toDirichletH10L hp1]; exact horth j hj
  have heq_cf : ∀ k, eigval k = bucklingEigenvalue Ω p k := fun k ↦ by
    rw [bucklingEigenvalue_eq_courantFischer hp1]
    symm
    let a := (PolySobolevH0.energyForm (Ω := Ω) (le_refl p)).toBilinForm
    let b := (PolySobolevH0.energyForm (Ω := Ω) hp1).toBilinForm
    exact LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
      (a := a) (b := b) (V := ⊤)
      (PolySobolevH0.isPosDefOn_energyForm_of_isBounded hp1 hdim hbdd)
      (e := fun i : Fin (k + 1) ↦ eigvec i.1)
      (μ := fun i : Fin (k + 1) ↦ eigval i.1)
      (fun i j hij ↦ hmono hij)
      (fun i ↦ ⟨trivial, fun v _ ↦ heig' i.1 v⟩)
      (fun i j ↦ by
        change PolySobolevH0.energyForm hp1 (eigvec i.1) (eigvec j.1) = _
        rw [hortho]
        simp [Fin.ext_iff])
      (fun v _ hv ↦ hcomp k v fun j hj ↦ hv ⟨j, hj⟩)
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, hortho, heig', heq_cf,
    fun k v hv ↦ by rw [← heq_cf k]; exact hcomp k v hv⟩

/-- At order `p = 1`, every buckling eigenvalue on a nonempty bounded open domain in positive
dimension equals `1`. -/
theorem bucklingEigenvalue_one {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E)
    (hne : (Ω : Set E).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set E)) (k : ℕ) :
    bucklingEigenvalue Ω 1 k = 1 := by
  obtain ⟨_, _, eigvec, -, -, -, -, hortho, -, -, -⟩ :=
    exists_bucklingEigenbasis hdim (le_refl 2) hne hbdd
  rw [bucklingEigenvalue_eq_courantFischer (le_refl 1)]
  let b := (PolySobolevH0.energyForm (Ω := Ω) (le_refl 1)).toBilinForm
  let e : Fin (k + 1) → PolySobolevH0 Ω 1 :=
    fun i ↦ PolySobolevH0.toLowerLeL (by omega : 1 ≤ 2) (eigvec i.1)
  exact LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    (a := b) (b := b) (V := ⊤)
    (PolySobolevH0.isPosDefOn_energyForm_of_isBounded (le_refl 1) hdim hbdd)
    (e := e) (μ := fun _ ↦ 1) monotone_const
    (fun i ↦ ⟨trivial, fun v _ ↦ (one_mul (b (e i) v)).symm⟩)
    (fun i j ↦ by
      change PolySobolevH0.energyForm (le_refl 1) (e i) (e j) = _
      rw [PolySobolevH0.energyForm_toLowerLeL, hortho]
      simp [Fin.ext_iff])
    (fun v _ _ ↦ le_of_eq (one_mul (b v v)))

/-- Strict positivity of `bucklingEigenvalue Ω p k` for `1 ≤ p` on nonempty bounded open domains in
positive dimension. -/
theorem bucklingEigenvalue_pos {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E) {p : ℕ}
    (hp : 1 ≤ p) (hne : (Ω : Set E).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set E)) (k : ℕ) :
    0 < bucklingEigenvalue Ω p k := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [bucklingEigenvalue_one hdim hne hbdd k]
    exact zero_lt_one
  · obtain ⟨_, eigval, _, hpos, -, -, -, -, -, heq, -⟩ :=
      exists_bucklingEigenbasis hdim hp2 hne hbdd
    rw [← heq k]
    exact hpos k

/-- Index monotonicity `k ↦ bucklingEigenvalue Ω p k` on nonempty bounded open domains in positive
dimension. -/
theorem bucklingEigenvalue_mono {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E)
    (hne : (Ω : Set E).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set E)) (p : ℕ) :
    Monotone (bucklingEigenvalue Ω p) := by
  rcases lt_trichotomy p 1 with hp0 | rfl | hp2
  · rw [show p = 0 by omega]
    intro i j _
    simp
  · intro i j _
    rw [bucklingEigenvalue_one hdim hne hbdd i, bucklingEigenvalue_one hdim hne hbdd j]
  · obtain ⟨_, eigval, _, -, hmono, -, -, -, -, heq, -⟩ :=
      exists_bucklingEigenbasis hdim hp2 hne hbdd
    intro i j hij
    rw [← heq i, ← heq j]
    exact hmono hij

/-- Divergence `bucklingEigenvalue Ω p k → +∞` as `k → ∞` for `2 ≤ p` on nonempty bounded open
domains in positive dimension. -/
theorem tendsto_bucklingEigenvalue {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E) {p : ℕ}
    (hp : 2 ≤ p) (hne : (Ω : Set E).Nonempty) (hbdd : Bornology.IsBounded (Ω : Set E)) :
    Tendsto (bucklingEigenvalue Ω p) atTop atTop := by
  obtain ⟨_, eigval, _, -, -, htend, -, -, -, heq, -⟩ :=
    exists_bucklingEigenbasis hdim hp hne hbdd
  exact htend.congr heq

/-! ### 4. Classical PDE Bridge and Concrete Domain Witnesses -/

private lemma integral_negIteratedLaplacian_test_mul {Ω : Opens E} (k : ℕ) {u : E → ℝ}
    (hu : ContDiffOn ℝ (2 * k : ℕ) u Ω) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, negIteratedLaplacian k (φ : E → ℝ) x * u x ∂volume =
      ∫ x, (φ : E → ℝ) x * negIteratedLaplacian k u x ∂volume := by
  induction k generalizing u φ with
  | zero =>
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  | succ k ih =>
    let ψ : 𝓓(Ω, ℝ) := negIteratedLaplacianTest k φ
    have hu2 : ContDiffOn ℝ 2 u Ω :=
      hu.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * (k + 1)))
    have hgreen := hu2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    simp only [smul_eq_mul] at hgreen
    have hstep1 : ∫ x, negIteratedLaplacian (k + 1) (φ : E → ℝ) x * u x ∂volume =
        ∫ x, negIteratedLaplacian k (φ : E → ℝ) x * (-Δ u) x ∂volume := by
      have hlhs : (fun x ↦ negIteratedLaplacian (k + 1) (φ : E → ℝ) x * u x) =
          fun x ↦ -(Δ (ψ : E → ℝ) x * u x) := funext fun x ↦ by
        rw [negIteratedLaplacian_succ, ← coe_negIteratedLaplacianTest, neg_mul]
      have hrhs : (fun x ↦ negIteratedLaplacian k (φ : E → ℝ) x * (-Δ u) x) =
          fun x ↦ -((ψ : E → ℝ) x * Δ u x) := funext fun x ↦ by
        rw [← negIteratedLaplacianTest_apply, Pi.neg_apply, mul_neg]
      rw [hlhs, hrhs, integral_neg, integral_neg, hgreen]
    have hΔu : ContDiffOn ℝ (2 * k : ℕ) (-Δ u) Ω := by
      have h1 : ContDiffOn ℝ (2 * k : ℕ) (iteratedLaplacian 1 u) Ω :=
        hu.iteratedLaplacian Ω.isOpen (by
          rw [show ((2 * k : ℕ) : WithTop ℕ∞) + (2 * 1 : ℕ) = ((2 * k + 2 : ℕ) : WithTop ℕ∞) by
            push_cast; rfl]
          exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * (k + 1)))
      rw [iteratedLaplacian_one] at h1
      exact h1.neg
    rw [hstep1, ih hΔu φ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← negIteratedLaplacian_succ']

/-- For `u ∈ C^{2k}(Ω)` represented a.e. on `Ω` by `w ∈ H^p_0(Ω)` (`k ≤ p`), pairing `w` against an
embedded test function `φ` in `energyForm hk` equals `∫ φ (-Δ)^k u`. -/
theorem PolySobolevH0.energyForm_ofTestFunctionₗ_right_of_contDiffOn {Ω : Opens E} {k p : ℕ}
    (hk : k ≤ p) {u : E → ℝ} (hu : ContDiffOn ℝ (2 * k : ℕ) u Ω) {w : PolySobolevH0 Ω p}
    (hw : (PolySobolevH0.toLpL w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u) (φ : 𝓓(Ω, ℝ)) :
    PolySobolevH0.energyForm hk w (PolySobolevH0.ofTestFunctionₗ p φ) =
      ∫ x, (φ : E → ℝ) x * negIteratedLaplacian k u x ∂volume := by
  have hpair : PolySobolevH0.energyForm hk w (PolySobolevH0.ofTestFunctionₗ p φ) =
      ⟪PolySobolevH0.toLpL w,
        PolySobolevH0.toLpL (PolySobolevH0.ofTestFunctionₗ p (negIteratedLaplacianTest k φ))⟫_ℝ :=
    w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ by
      rw [PolySobolevH0.energyForm_ofTestFunctionₗ, PolySobolevH0.inner_toLpL_ofTestFunctionₗ,
        polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian,
        polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp
  rw [hpair, L2.inner_def, ← integral_negIteratedLaplacian_test_mul k hu φ]
  refine (integral_congr_ae ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [← negIteratedLaplacianTest_apply]
      simp [(negIteratedLaplacianTest k φ).zero_on_compl hx])
  filter_upwards [hw, PolySobolevH0.toLpL_ofTestFunctionₗ_ae_eq p (negIteratedLaplacianTest k φ)]
    with x hwx hφx
  rw [hwx, hφx, RCLike.inner_apply, conj_trivial, negIteratedLaplacianTest_apply]

/-- Any classical `C^{2p}(Ω)` solution of `(-Δ)^p u = Λ (-Δ u)` on `Ω` represented a.e. on `Ω` by
`w ∈ H^p_0(Ω)` (`1 ≤ p`) satisfies the weak buckling equation `B_p(w, v) = Λ B_1(w, v)` for all
`v ∈ H^p_0(Ω)`. -/
theorem energyForm_eq_mul_of_negIteratedLaplacian_eq {Ω : Opens E} {p : ℕ} (hp : 1 ≤ p)
    {Λ : ℝ} {u : E → ℝ} (hu : ContDiffOn ℝ (2 * p : ℕ) u Ω)
    (hpde : ∀ x ∈ (Ω : Set E), negIteratedLaplacian p u x = Λ * negIteratedLaplacian 1 u x)
    {w : PolySobolevH0 Ω p}
    (hw : (PolySobolevH0.toLpL w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u)
    (v : PolySobolevH0 Ω p) :
    PolySobolevH0.energyForm (le_refl p) w v = Λ * PolySobolevH0.energyForm hp w v := by
  refine v.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  have hu1 : ContDiffOn ℝ (2 * 1 : ℕ) u Ω :=
    hu.of_le (by exact_mod_cast (by omega : 2 * 1 ≤ 2 * p))
  rw [PolySobolevH0.energyForm_ofTestFunctionₗ_right_of_contDiffOn (le_refl p) hu hw φ,
    PolySobolevH0.energyForm_ofTestFunctionₗ_right_of_contDiffOn hp hu1 hw φ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ (Ω : Set E)
  · rw [hpde x hx]
    ring
  · simp [φ.zero_on_compl hx]

/-- Predicate stating that `(Λ, u)` is a classical higher-order buckling eigenpair on `Ω` at order
`p`: `u ∈ C^{2p}(Ω)` satisfies `(-Δ)^p u = Λ (-Δ u)` pointwise on `Ω` and is represented a.e. on
`Ω` by a nonzero `w ∈ H^p_0(Ω)`. -/
def IsClassicalBucklingEigenpair (Ω : Opens E) (p : ℕ) (Λ : ℝ) (u : E → ℝ) : Prop :=
  ContDiffOn ℝ (2 * p : ℕ) u Ω ∧
    (∀ x ∈ (Ω : Set E), negIteratedLaplacian p u x = Λ * negIteratedLaplacian 1 u x) ∧
    ∃ w : PolySobolevH0 Ω p,
      w ≠ 0 ∧ (PolySobolevH0.toLpL w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u

@[grind =] theorem isClassicalBucklingEigenpair_iff (Ω : Opens E) (p : ℕ) (Λ : ℝ)
    (u : E → ℝ) :
    IsClassicalBucklingEigenpair Ω p Λ u ↔
      ContDiffOn ℝ (2 * p : ℕ) u Ω ∧
        (∀ x ∈ (Ω : Set E), negIteratedLaplacian p u x = Λ * negIteratedLaplacian 1 u x) ∧
        ∃ w : PolySobolevH0 Ω p,
          w ≠ 0 ∧ (PolySobolevH0.toLpL w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u := by
  rw [IsClassicalBucklingEigenpair]

/-- Every classical buckling eigenpair `(Λ, u)` on a bounded open domain in positive dimension
(`1 ≤ p`) has strictly positive eigenvalue `0 < Λ` and solves the weak buckling equation
`B_p(w, v) = Λ B_1(w, v)` for all `v ∈ H^p_0(Ω)`. -/
theorem IsClassicalBucklingEigenpair.weak_eq {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E)
    {p : ℕ} (hp : 1 ≤ p) (hΩ : Bornology.IsBounded (Ω : Set E)) {Λ : ℝ} {u : E → ℝ}
    (h : IsClassicalBucklingEigenpair Ω p Λ u) :
    0 < Λ ∧ ∃ w : PolySobolevH0 Ω p, w ≠ 0 ∧
      (PolySobolevH0.toLpL w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u ∧
      ∀ v : PolySobolevH0 Ω p,
        PolySobolevH0.energyForm (le_refl p) w v = Λ * PolySobolevH0.energyForm hp w v := by
  rcases h with ⟨hu, hpde, w, hwne, hwae⟩
  have hweak : ∀ v : PolySobolevH0 Ω p,
      PolySobolevH0.energyForm (le_refl p) w v = Λ * PolySobolevH0.energyForm hp w v :=
    energyForm_eq_mul_of_negIteratedLaplacian_eq hp hu hpde hwae
  have hpos_p : 0 < PolySobolevH0.energyForm (le_refl p) w w :=
    PolySobolevH0.isPosDefOn_energyForm_of_isBounded (le_refl p) hdim hΩ w trivial hwne
  have hpos_1 : 0 < PolySobolevH0.energyForm hp w w :=
    PolySobolevH0.isPosDefOn_energyForm_of_isBounded hp hdim hΩ w trivial hwne
  rw [hweak w] at hpos_p
  exact ⟨pos_of_mul_pos_left hpos_p hpos_1.le, w, hwne, hwae, hweak⟩

/-- On a bounded open domain in positive dimension (`1 ≤ p`), no nonpositive scalar `Λ ≤ 0` can be
a classical buckling eigenvalue. -/
theorem not_isClassicalBucklingEigenpair_of_nonpos {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E)
    {p : ℕ} (hp : 1 ≤ p) (hΩ : Bornology.IsBounded (Ω : Set E)) {Λ : ℝ} (hΛ : Λ ≤ 0)
    (u : E → ℝ) : ¬ IsClassicalBucklingEigenpair Ω p Λ u := fun h ↦
  not_lt_of_ge hΛ (h.weak_eq hdim hp hΩ).1

/-- Negative witness: `Λ = 0` is never a classical buckling eigenvalue on a bounded open domain in
positive dimension (`1 ≤ p`). -/
theorem not_isClassicalBucklingEigenpair_zero {Ω : Opens E} (hdim : 1 ≤ Module.finrank ℝ E)
    {p : ℕ} (hp : 1 ≤ p) (hΩ : Bornology.IsBounded (Ω : Set E)) (u : E → ℝ) :
    ¬ IsClassicalBucklingEigenpair Ω p 0 u :=
  not_isClassicalBucklingEigenpair_of_nonpos hdim hp hΩ le_rfl u

end DirichletH10Space

section UnitBallWitnesses

/-- Concrete intended-domain non-vacuity witness: complete higher-order buckling eigenbasis and
divergent positive spectrum on the planar Euclidean unit disk
`Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` for every `2 ≤ p`. -/
theorem exists_bucklingEigenbasis_unitBall_fin2 {p : ℕ} (hp : 2 ≤ p) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    ∃ (basis : HilbertBasis ℕ ℝ (DirichletH10 Ω)) (eigval : ℕ → ℝ)
      (eigvec : ℕ → PolySobolevH0 Ω p),
      (∀ k, 0 < eigval k) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ k, PolySobolevH0.toDirichletH10L (by omega : 1 ≤ p) (eigvec k) = basis k) ∧
      (∀ i j, PolySobolevH0.energyForm (by omega : 1 ≤ p) (eigvec i) (eigvec j) =
        if i = j then 1 else 0) ∧
      (∀ k v, PolySobolevH0.energyForm (le_refl p) (eigvec k) v =
        eigval k * PolySobolevH0.energyForm (by omega : 1 ≤ p) (eigvec k) v) ∧
      (∀ k, eigval k = bucklingEigenvalue Ω p k) ∧
      (∀ k v, (∀ j < k, PolySobolevH0.energyForm (by omega : 1 ≤ p) (eigvec j) v = 0) →
        bucklingEigenvalue Ω p k * PolySobolevH0.energyForm (by omega : 1 ≤ p) v v ≤
          PolySobolevH0.energyForm (le_refl p) v v) :=
  exists_bucklingEigenbasis (by simp) hp
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ Metric.isBounded_ball

/-- Strict positivity of every higher-order buckling eigenvalue (`1 ≤ p`) on the planar Euclidean
unit disk `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem bucklingEigenvalue_unitBall_fin2_pos {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    0 < bucklingEigenvalue
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ p k :=
  bucklingEigenvalue_pos (by simp) hp
    ⟨0, Metric.mem_ball_self zero_lt_one⟩ Metric.isBounded_ball k

end UnitBallWitnesses

end PaperLib.PDE
