module

public import PaperLib.Analysis.Bifurcation.LyapunovSchmidt
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Sotomayor Saddle-Node Bifurcation on Banach Spaces and Finite-Dimensional Systems

Full $C^k$ ($2 \le k$) Sotomayor saddle-node (fold) bifurcation theorem on real Banach spaces $E$
and $Y$, together with finite-dimensional matrix specializations on $\mathbb{R}^\iota$ via left and
right zero eigenvectors and non-vacuity/sharpness witnesses.

## Main declarations
- `Bifurcation.IsSotomayorSaddleNodeAt`, `Bifurcation.isSotomayorSaddleNodeAt_def`,
  `Bifurcation.isSotomayorSaddleNodeAt_iff`, `Bifurcation.isSotomayorSaddleNodeAt_smul_iff`.
- `Bifurcation.fderiv_paramSlice_apply`, `Bifurcation.fderiv_fderiv_spatialDir_apply`,
  `Bifurcation.deriv_deriv_pi_apply`.
- `Bifurcation.exists_sotomayor_saddleNode_curve`,
  `Bifurcation.exists_sotomayor_saddleNode_supercritical`,
  `Bifurcation.exists_sotomayor_saddleNode_subcritical`,
  `Bifurcation.exists_sotomayor_saddleNode_trichotomy`.
- `Bifurcation.dotProductCLM`, `Bifurcation.range_mulVecLin_eq_ker_dotProduct`,
  `Bifurcation.ker_mulVecLin_eq_span_of_charpoly_simple_zero`,
  `Bifurcation.isSotomayorSaddleNodeAt_of_matrix`,
  `Bifurcation.isSotomayorSaddleNodeAt_of_simple_zero`,
  `Bifurcation.exists_matrix_sotomayor_saddleNode`.
- `Bifurcation.coupledPlanarSaddleNodeMap`, `Bifurcation.exists_coupledPlanarSaddleNode_witness`,
  `Bifurcation.cubicInflectionPlanarMap`,
  `Bifurcation.not_isSotomayorSaddleNodeAt_cubicInflectionPlanarMap`.
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. The Sotomayor Saddle-Node Condition and Directional Jet Bridges -/

section ConditionAndJets
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The **Sotomayor saddle-node condition** for $F : \mathbb{R} \times E \to Y$ at $(\mu_0, x_0)$
with kernel generator $v_0 \in E$ and cokernel functional $\ell_0 \in Y^*$: $C^2$ regularity at
$(\mu_0, x_0)$, $F(\mu_0, x_0) = 0$, $\ker D_x F(\mu_0, x_0) = \mathbb{R} v_0$ ($v_0 \ne 0$),
$\mathrm{ran}\, D_x F(\mu_0, x_0) = \ker \ell_0$ ($\ell_0 \ne 0$), parameter transversality
$\ell_0(DF(\mu_0, x_0)(1, 0)) \ne 0$, and quadratic nondegeneracy
$\ell_0(D^2 F(\mu_0, x_0)((0, v_0), (0, v_0))) \ne 0$. -/
def IsSotomayorSaddleNodeAt (F : ℝ × E → Y) (μ₀ : ℝ) (x₀ v₀ : E) (ℓ₀ : Y →L[ℝ] ℝ) : Prop :=
  ContDiffAt ℝ 2 F (μ₀, x₀) ∧ F (μ₀, x₀) = 0 ∧ v₀ ≠ 0 ∧
    (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker = Submodule.span ℝ {v₀} ∧
    ℓ₀ ≠ 0 ∧ (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).range = ℓ₀.ker ∧
    ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) ≠ 0 ∧
    ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) ≠ 0

/-- Definitional unfolding of `Bifurcation.IsSotomayorSaddleNodeAt`. -/
theorem isSotomayorSaddleNodeAt_def (F : ℝ × E → Y) (μ₀ : ℝ) (x₀ v₀ : E) (ℓ₀ : Y →L[ℝ] ℝ) :
    IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀ =
      (ContDiffAt ℝ 2 F (μ₀, x₀) ∧ F (μ₀, x₀) = 0 ∧ v₀ ≠ 0 ∧
        (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker = Submodule.span ℝ {v₀} ∧
        ℓ₀ ≠ 0 ∧ (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).range = ℓ₀.ker ∧
        ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) ≠ 0 ∧
        ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) ≠ 0) := by rfl

@[simp, grind =] theorem isSotomayorSaddleNodeAt_iff {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ v₀ : E}
    {ℓ₀ : Y →L[ℝ] ℝ} :
    IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀ ↔
      ContDiffAt ℝ 2 F (μ₀, x₀) ∧ F (μ₀, x₀) = 0 ∧ v₀ ≠ 0 ∧
        (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker = Submodule.span ℝ {v₀} ∧
        ℓ₀ ≠ 0 ∧ (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).range = ℓ₀.ker ∧
        ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) ≠ 0 ∧
        ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) ≠ 0 := by
  rw [isSotomayorSaddleNodeAt_def]

namespace IsSotomayorSaddleNodeAt
variable {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ v₀ : E} {ℓ₀ : Y →L[ℝ] ℝ}

/-- Pointwise $C^2$ regularity at $(\mu_0, x_0)$. -/
theorem contDiffAt (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) : ContDiffAt ℝ 2 F (μ₀, x₀) := h.1

/-- Equilibrium condition $F(\mu_0, x_0) = 0$. -/
theorem apply_eq_zero (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) : F (μ₀, x₀) = 0 := h.2.1

/-- Non-vanishing of the kernel generator $v_0$. -/
theorem ne_zero (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) : v₀ ≠ 0 := h.2.2.1

/-- Identification $\ker D_x F(\mu_0, x_0) = \mathrm{span}_{\mathbb{R}}\{v_0\}$. -/
theorem ker_eq (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker = Submodule.span ℝ {v₀} := h.2.2.2.1

/-- Membership $v_0 \in \ker D_x F(\mu_0, x_0)$. -/
theorem mem_ker (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    v₀ ∈ (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker := h.ker_eq ▸ Submodule.mem_span_singleton_self v₀

/-- Non-vanishing of the cokernel functional $\ell_0$. -/
theorem dual_ne_zero (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) : ℓ₀ ≠ 0 := h.2.2.2.2.1

/-- Identification $\mathrm{ran}\, D_x F(\mu_0, x_0) = \ker \ell_0$. -/
theorem range_eq (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).range = ℓ₀.ker := h.2.2.2.2.2.1

/-- Parameter transversality $\ell_0(DF(\mu_0, x_0)(1, 0)) \ne 0$. -/
theorem param_transversal (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) ≠ 0 := h.2.2.2.2.2.2.1

/-- Quadratic nondegeneracy $\ell_0(D^2 F(\mu_0, x_0)((0, v_0), (0, v_0))) \ne 0$. -/
theorem quad_nondeg (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) ≠ 0 := h.2.2.2.2.2.2.2
end IsSotomayorSaddleNodeAt

/-- Invariance of `IsSotomayorSaddleNodeAt` under nonzero rescalings $v_0 \mapsto c v_0$ and
$\ell_0 \mapsto d \ell_0$. -/
theorem isSotomayorSaddleNodeAt_smul_iff {F : ℝ × E → Y} {μ₀ c d : ℝ} {x₀ v₀ : E}
    {ℓ₀ : Y →L[ℝ] ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    IsSotomayorSaddleNodeAt F μ₀ x₀ (c • v₀) (d • ℓ₀) ↔
      IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀ := by
  have hspan : Submodule.span ℝ {c • v₀} = Submodule.span ℝ {v₀} := by
    ext x; simp only [Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a * c, by rw [← ha, mul_smul]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a / c, by rw [← ha, smul_smul, div_mul_cancel₀ _ hc]⟩⟩
  have hker : (d • ℓ₀).ker = ℓ₀.ker := by
    ext y; change (d • ℓ₀) y = 0 ↔ ℓ₀ y = 0; simp [hd]
  have hquad : (d • ℓ₀) (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, c • v₀) (0, c • v₀)) =
      (d * (c * c)) * ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) := by
    let B := fderiv ℝ (fderiv ℝ F) (μ₀, x₀)
    have hB : B (0, c • v₀) (0, c • v₀) = (c * c) • B (0, v₀) (0, v₀) := by
      rw [show ((0 : ℝ), c • v₀) = c • ((0 : ℝ), v₀) by simp,
        B.map_smul, FunLike.coe_smul, Pi.smul_apply, (B (0, v₀)).map_smul, smul_smul]
    change d * ℓ₀ (B (0, c • v₀) (0, c • v₀)) = (d * (c * c)) * ℓ₀ (B (0, v₀) (0, v₀))
    rw [hB, ℓ₀.map_smul, smul_eq_mul]
    ring
  have hdcc : d * (c * c) ≠ 0 := mul_ne_zero hd (mul_ne_zero hc hc)
  have hpar : (d • ℓ₀) (fderiv ℝ F (μ₀, x₀) (1, 0)) = d * ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) := rfl
  rw [isSotomayorSaddleNodeAt_iff, isSotomayorSaddleNodeAt_iff, hspan, hker, hquad, hpar,
    smul_ne_zero_iff, smul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff]
  tauto

/-- Parameter-slice representation $DF(\mu_0, x_0)(1, 0) = \partial_\mu F(\mu_0, x_0)$. -/
theorem fderiv_paramSlice_apply {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ : E}
    (hF : DifferentiableAt ℝ F (μ₀, x₀)) :
    fderiv ℝ F (μ₀, x₀) (1, 0) = _root_.deriv (fun μ ↦ F (μ, x₀)) μ₀ :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun μ x ↦ F (μ, x)) hF).deriv.symm

/-- Spatial directional-curve representation
$D^2 F(\mu_0, x_0)((0, v), (0, v)) = \left.\frac{d^2}{ds^2}\right|_{s = 0} F(\mu_0, x_0 + s v)$. -/
theorem fderiv_fderiv_spatialDir_apply {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ : E}
    (hF : ContDiffAt ℝ 2 F (μ₀, x₀)) (v : E) :
    fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v) (0, v) =
      _root_.deriv (_root_.deriv (fun s : ℝ ↦ F (μ₀, x₀ + s • v))) 0 := by
  let γ : ℝ → ℝ × E := fun s ↦ (μ₀, x₀ + s • v)
  have hγ0 : γ 0 = (μ₀, x₀) := by simp [γ]
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hdγ : ∀ s : ℝ, HasDerivAt γ (0, v) s := fun s ↦
    (hasDerivAt_const s μ₀).prodMk (((hasDerivAt_id s).smul_const v).const_add x₀ |>.congr_deriv
      (by simp))
  have hdγ0 : _root_.deriv γ 0 = (0, v) := (hdγ 0).deriv
  have hd2γ : iteratedDeriv 2 γ 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show _root_.deriv γ = fun _ ↦ ((0 : ℝ), v) from funext fun s ↦ (hdγ s).deriv, deriv_const]
  have hcomp := TauCeti.iteratedDeriv_two_comp (f := F) (γ := γ) (t := 0)
    (by simpa [hγ0] using hF) hγ
  rw [hγ0, hdγ0, hd2γ, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_one] at hcomp
  exact hcomp.symm

end ConditionAndJets

section PiSecondDeriv
/-- Coordinatewise evaluation of the second derivative of a $C^2$ curve into $\iota \to \mathbb{R}$:
$(g''(s_0))_i = (g_i)''(s_0)$. -/
theorem deriv_deriv_pi_apply {ι : Type*} [Fintype ι] {g : ℝ → (ι → ℝ)} {s₀ : ℝ}
    (hg : ContDiffAt ℝ 2 g s₀) (i : ι) :
    (_root_.deriv (_root_.deriv g) s₀) i = _root_.deriv (_root_.deriv (fun s ↦ g s i)) s₀ := by
  let π : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h1 : (fun s ↦ _root_.deriv (fun t ↦ g t i) s) =ᶠ[𝓝 s₀] fun s ↦ (_root_.deriv g s) i := by
    filter_upwards [(hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with s hs
    exact (HasFDerivAt.comp_hasDerivAt s π.hasFDerivAt
      (hs.differentiableAt one_ne_zero).hasDerivAt).deriv
  have hdg : DifferentiableAt ℝ (_root_.deriv g) s₀ :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [h1.deriv_eq]
  exact ((HasFDerivAt.comp_hasDerivAt s₀ π.hasFDerivAt hdg.hasDerivAt).deriv).symm
end PiSecondDeriv

/-! ### 2. Banach-Space Sotomayor Saddle-Node Bifurcation Theorem -/

section DualSelections
private noncomputable def sotomayorDomDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₀ : E} (hv₀ : v₀ ≠ 0) : E →L[ℝ] ℝ :=
  (‖v₀‖⁻¹ : ℝ) • (exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)).choose

private lemma sotomayorDomDual_apply_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₀ : E} (hv₀ : v₀ ≠ 0) : sotomayorDomDual hv₀ v₀ = 1 := by
  have hg := (exists_dual_vector ℝ v₀ (norm_ne_zero_iff.mpr hv₀)).choose_spec.2
  simp [sotomayorDomDual, hg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]

private noncomputable def sotomayorCodomVec {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ₀ : Y →L[ℝ] ℝ} (hℓ₀ : ℓ₀ ≠ 0) : Y :=
  let h : ∃ y : Y, ℓ₀ y ≠ 0 := by
    by_contra h0; push Not at h0; exact hℓ₀ (ContinuousLinearMap.ext h0)
  (ℓ₀ h.choose)⁻¹ • h.choose

private lemma apply_sotomayorCodomVec {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℓ₀ : Y →L[ℝ] ℝ} (hℓ₀ : ℓ₀ ≠ 0) : ℓ₀ (sotomayorCodomVec hℓ₀) = 1 := by
  have h : ∃ y : Y, ℓ₀ y ≠ 0 := by
    by_contra h0; push Not at h0; exact hℓ₀ (ContinuousLinearMap.ext h0)
  dsimp [sotomayorCodomVec]
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h.choose_spec]
end DualSelections

section BanachSaddleNode
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private noncomputable def sotomayorSplitting {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ v₀ : E}
    {ℓ₀ : Y →L[ℝ] ℝ} (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀) :=
  LyapunovSchmidtSplitting.ofRankOne (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀)
    v₀ (sotomayorDomDual h.ne_zero) (sotomayorDomDual_apply_self h.ne_zero) h.ker_eq
    (sotomayorCodomVec h.dual_ne_zero) ℓ₀ (apply_sotomayorCodomVec h.dual_ne_zero) h.range_eq

private lemma domCompl_sotomayorSplitting {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ v₀ : E}
    {ℓ₀ : Y →L[ℝ] ℝ} (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    (sotomayorSplitting h).domCompl = (sotomayorDomDual h.ne_zero).ker := by
  rw [sotomayorSplitting, LyapunovSchmidtSplitting.domCompl_ofRankOne]

private lemma projKer_sotomayorSplitting {F : ℝ × E → Y} {μ₀ : ℝ} {x₀ v₀ : E}
    {ℓ₀ : Y →L[ℝ] ℝ} (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) (z : E) :
    ((sotomayorSplitting h).projKer z : E) = sotomayorDomDual h.ne_zero z • v₀ := by
  let S := sotomayorSplitting h
  let φ₀ := sotomayorDomDual h.ne_zero
  have hφv : φ₀ v₀ = 1 := sotomayorDomDual_apply_self h.ne_zero
  have hz_sub : z - φ₀ z • v₀ ∈ S.domCompl := by
    rw [domCompl_sotomayorSplitting]
    change φ₀ (z - φ₀ z • v₀) = 0
    simp [hφv]
  have hz_ker : φ₀ z • v₀ ∈ (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker :=
    Submodule.smul_mem _ _ h.mem_ker
  conv_lhs => rw [← add_sub_cancel (φ₀ z • v₀) z]
  rw [map_add, Submodule.coe_add,
    congrArg Subtype.val (S.projKer_apply_ker ⟨φ₀ z • v₀, hz_ker⟩),
    congrArg Subtype.val (S.projKer_apply_domCompl ⟨z - φ₀ z • v₀, hz_sub⟩),
    Submodule.coe_zero, add_zero]

private lemma exists_sotomayor_reduced_setup {F : ℝ × E → Y} {Ω : Set (ℝ × E)} {μ₀ : ℝ}
    {x₀ v₀ : E} {ℓ₀ : Y →L[ℝ] ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω)
    (hk : 2 ≤ k) (hF : ContDiffOn ℝ k F Ω) (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    ∃ (U' : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (xLift : ℝ × ℝ → E),
      IsOpen U' ∧ (μ₀, (0 : ℝ)) ∈ U' ∧
      ContDiffOn ℝ k g U' ∧ ContDiffOn ℝ k xLift U' ∧
      g (μ₀, 0) = 0 ∧ xLift (μ₀, 0) = x₀ ∧
      _root_.deriv (fun μ ↦ g (μ, 0)) μ₀ = ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) ∧
      _root_.deriv (fun s ↦ g (μ₀, s)) 0 = 0 ∧
      _root_.deriv (_root_.deriv (fun s ↦ g (μ₀, s))) 0 =
        ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) ∧
      (∀ μCurve : ℝ → ℝ, DifferentiableAt ℝ μCurve 0 → μCurve 0 = μ₀ →
        _root_.deriv μCurve 0 = 0 → HasDerivAt (fun s ↦ xLift (μCurve s, s)) v₀ 0) ∧
      (∀ q₁ q₂, xLift q₁ = xLift q₂ → q₁.2 = q₂.2) ∧
      ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
        Ioo (μ₀ - η) (μ₀ + η) ×ˢ Ioo (-ε) ε ⊆ U' →
        ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧
          Ioo (μ₀ - η) (μ₀ + η) ×ˢ V ⊆ Ω ∧
          (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε, xLift (μ, s) ∈ V) ∧
          (∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε,
            F (μ, xLift (μ, s)) = 0 ↔ g (μ, s) = 0) ∧
          ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ x ∈ V,
            F (μ, x) = 0 ↔ ∃ s ∈ Ioo (-ε) ε, g (μ, s) = 0 ∧ x = xLift (μ, s) := by
  let S := sotomayorSplitting h
  let φ₀ := sotomayorDomDual h.ne_zero
  have hφv : φ₀ v₀ = 1 := sotomayorDomDual_apply_self h.ne_zero
  have hn0 : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
    WithTop.coe_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 2) hk))
  have hk2 : (2 : WithTop ℕ∞) ≤ k := WithTop.coe_le_coe.mpr hk
  obtain ⟨U, V₁, hU_open, hμU, hV₁_open, h0V₁, hψ_cd, _, hmemUV, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ hmem hF hn0 h.apply_eq_zero
  let emb : (ℝ × ℝ) →L[ℝ] ℝ × (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ ⟨v₀, h.mem_ker⟩).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hemb0 : emb (μ₀, 0) = (μ₀, 0) := by ext <;> simp [emb]
  let U₀ : Set (ℝ × ℝ) := emb ⁻¹' U
  have hU₀_open : IsOpen U₀ := hU_open.preimage emb.continuous
  have hμU₀ : (μ₀, (0 : ℝ)) ∈ U₀ := by simpa [U₀, hemb0] using hμU
  let ψe : ℝ × ℝ → S.domCompl := fun q ↦ S.complementMap hΩ hmem hF hn0 (emb q)
  have hψe_sub_cd : ContDiffOn ℝ k ψe U₀ :=
    hψ_cd.comp emb.contDiff.contDiffOn fun _ hq ↦ hq
  have hψe_cd : ContDiffOn ℝ k (fun q ↦ (ψe q : E)) U₀ :=
    S.domCompl.subtypeL.contDiff.comp_contDiffOn hψe_sub_cd
  let xLift : ℝ × ℝ → E := fun q ↦ x₀ + q.2 • v₀ + (ψe q : E)
  have hxLift_cd : ContDiffOn ℝ k xLift U₀ :=
    (contDiffOn_const.add (contDiffOn_snd.smul contDiffOn_const)).add hψe_cd
  let g : ℝ × ℝ → ℝ := fun q ↦ ℓ₀ (F (q.1, xLift q))
  have hg_cd : ContDiffOn ℝ k g U₀ :=
    ℓ₀.contDiff.comp_contDiffOn
      (hF.comp (contDiffOn_fst.prodMk hxLift_cd) fun q hq ↦ (hmemUV (emb q) hq).1)
  have hψ0 : ψe (μ₀, 0) = 0 := by
    dsimp [ψe]; rw [hemb0]; exact S.complementMap_base hΩ hmem hF hn0
  have hxLift0 : xLift (μ₀, 0) = x₀ := by simp [xLift, hψ0]
  have hg0 : g (μ₀, 0) = 0 := by simp [g, hxLift0, h.apply_eq_zero]
  -- Choose a product neighborhood Ioo (μ₀ - ηΩ, μ₀ + ηΩ) ×ˢ BΩ' ⊆ Ω around (μ₀, x₀).
  have hΩ_nhds : Ω ∈ 𝓝 (μ₀, x₀) := hΩ.mem_nhds hmem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hΩ_nhds
  obtain ⟨AΩ, hAΩ, BΩ, hBΩ, hABΩ⟩ := hΩ_nhds
  obtain ⟨ηΩ, hηΩ, hηΩ_sub⟩ := Metric.mem_nhds_iff.mp hAΩ
  obtain ⟨BΩ', hBΩ'_sub, hBΩ'_open, hx₀_BΩ'⟩ := mem_nhds_iff.mp hBΩ
  let U' : Set (ℝ × ℝ) :=
    (U₀ ∩ (Ioo (μ₀ - ηΩ) (μ₀ + ηΩ) ×ˢ univ)) ∩ (U₀ ∩ xLift ⁻¹' BΩ')
  have hU'_open : IsOpen U' :=
    (hU₀_open.inter (isOpen_Ioo.prod isOpen_univ)).inter
      (hxLift_cd.continuousOn.isOpen_inter_preimage hU₀_open hBΩ'_open)
  have hμU' : (μ₀, (0 : ℝ)) ∈ U' :=
    ⟨⟨hμU₀, ⟨by linarith, by linarith⟩, trivial⟩, hμU₀, by simpa [hxLift0] using hx₀_BΩ'⟩
  -- Equivalence with S.reducedMap on U₀.
  have hzero_iff : ∀ q ∈ U₀, ∀ w ∈ V₁,
      F (q.1, x₀ + q.2 • v₀ + (w : E)) = 0 ↔ w = ψe q ∧ g q = 0 := by
    intro q hq w hw
    have h1 := (hUV (emb q) hq w hw).2
    have hcoker : S.reducedMap hΩ hmem hF hn0 (emb q) = 0 ↔ g q = 0 := by
      rw [LyapunovSchmidtSplitting.reducedMap_def]
      exact LyapunovSchmidtSplitting.projCoker_ofRankOne_eq_zero_iff
        (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀) v₀ (sotomayorDomDual h.ne_zero)
        (sotomayorDomDual_apply_self h.ne_zero) h.ker_eq (sotomayorCodomVec h.dual_ne_zero)
        ℓ₀ (apply_sotomayorCodomVec h.dual_ne_zero) h.range_eq _
    have hemb2 : ((emb q).2 : E) = q.2 • v₀ := rfl
    have hemb1 : (emb q).1 = q.1 := rfl
    rw [hemb1, hemb2] at h1
    exact h1.trans (and_congr_right fun _ ↦ hcoker)
  have hℓ_comp_L : ∀ z : E, ℓ₀ (fderiv ℝ F (μ₀, x₀) (0, z)) = 0 := fun z ↦ by
    rw [← spatialFDeriv_apply (𝕜 := ℝ) F x₀ μ₀ z]
    have hz : spatialFDeriv (𝕜 := ℝ) F x₀ μ₀ z ∈ ℓ₀.ker :=
      h.range_eq ▸ LinearMap.mem_range_self _ z
    exact hz
  have hψe_at : ContDiffAt ℝ 2 ψe (μ₀, 0) :=
    (hψe_sub_cd.contDiffAt (hU₀_open.mem_nhds hμU₀)).of_le hk2
  have hψc_at2 : ContDiffAt ℝ 2 (fun q ↦ (ψe q : E)) (μ₀, 0) :=
    (hψe_cd.contDiffAt (hU₀_open.mem_nhds hμU₀)).of_le hk2
  have hF_diff : DifferentiableAt ℝ F (μ₀, x₀) :=
    h.contDiffAt.differentiableAt (by norm_num)
  have hdψ_s : _root_.deriv (fun s ↦ (ψe (μ₀, s) : E)) 0 = 0 := by
    let ws : ℝ → S.domCompl := fun s ↦ ψe (μ₀, s)
    have hws_diff : DifferentiableAt ℝ ws 0 :=
      (hψe_at.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    let w' : S.domCompl := _root_.deriv ws 0
    have hw'_coe : HasDerivAt (fun s ↦ (ws s : E)) (w' : E) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 S.domCompl.subtypeL.hasFDerivAt hws_diff.hasDerivAt
    have hrange_ev : ∀ᶠ s in 𝓝 (0 : ℝ),
        S.projRange (F (μ₀, x₀ + s • v₀ + (ws s : E))) = 0 := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
        (hU₀_open.mem_nhds hμU₀)] with s hs
      exact (hUV (emb (μ₀, s)) hs (ws s) (hmemUV (emb (μ₀, s)) hs).2).1.mpr rfl
    have hβ_deriv : HasDerivAt (fun s : ℝ ↦ (μ₀, x₀ + s • v₀ + (ws s : E)))
        (0, v₀ + (w' : E)) 0 :=
      (hasDerivAt_const (0 : ℝ) μ₀).prodMk
        ((((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x₀).fun_add hw'_coe |>.congr_deriv
          (by simp))
    have hd_zero : HasDerivAt (fun s : ℝ ↦ S.projRange (F (μ₀, x₀ + s • v₀ + (ws s : E))))
        (S.projRange (fderiv ℝ F (μ₀, x₀) (0, v₀ + (w' : E)))) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 S.projRange.hasFDerivAt
        (HasFDerivAt.comp_hasDerivAt 0 (by simpa [ws, hψ0] using hF_diff.hasFDerivAt) hβ_deriv)
    have heq0 : S.projRange (fderiv ℝ F (μ₀, x₀) (0, v₀ + (w' : E))) = 0 :=
      hd_zero.unique ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hrange_ev)
    have hv_ker : spatialFDeriv (𝕜 := ℝ) F x₀ μ₀ v₀ = 0 := h.mem_ker
    rw [← spatialFDeriv_apply (𝕜 := ℝ) F x₀ μ₀ (v₀ + (w' : E)), map_add,
      hv_ker, zero_add, S.projRange_apply_domCompl w',
      ContinuousLinearEquiv.map_eq_zero_iff] at heq0
    rw [hw'_coe.deriv, heq0]; rfl
  have hdg_μ : _root_.deriv (fun μ ↦ g (μ, 0)) μ₀ = ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) := by
    let wμ : ℝ → E := fun μ ↦ (ψe (μ, 0) : E)
    have hwμ_diff : DifferentiableAt ℝ wμ μ₀ :=
      (hψc_at2.comp μ₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
    let uμ : E := _root_.deriv wμ μ₀
    have hα : HasDerivAt (fun μ : ℝ ↦ (μ, x₀ + (0 : ℝ) • v₀ + wμ μ)) (1, uμ) μ₀ :=
      (hasDerivAt_id μ₀).prodMk
        ((hwμ_diff.hasDerivAt.const_add (x₀ + (0 : ℝ) • v₀)).congr_deriv (by simp [uμ]))
    have hdg : HasDerivAt (fun μ ↦ g (μ, 0)) (ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, uμ))) μ₀ := by
      have hpt : x₀ + (0 : ℝ) • v₀ + wμ μ₀ = x₀ := by simp [wμ, hψ0]
      exact HasFDerivAt.comp_hasDerivAt μ₀ ℓ₀.hasFDerivAt
        (HasFDerivAt.comp_hasDerivAt μ₀ (hpt.symm ▸ hF_diff.hasFDerivAt) hα)
    rw [hdg.deriv, show ((1 : ℝ), uμ) = (1, 0) + (0, uμ) by simp, map_add, map_add,
      hℓ_comp_L uμ, add_zero]
  let H : E → ℝ := fun x ↦ ℓ₀ (F (μ₀, x))
  have hH_c2 : ContDiffAt ℝ 2 H x₀ :=
    ℓ₀.contDiff.contDiffAt.comp x₀ (h.contDiffAt.comp x₀ (contDiffAt_const.prodMk contDiffAt_id))
  have hfderiv_H : fderiv ℝ H x₀ = 0 := by
    have hdH : HasFDerivAt H
        (ℓ₀.comp ((fderiv ℝ F (μ₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x₀ :=
      ℓ₀.hasFDerivAt.comp x₀ (hF_diff.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right μ₀ x₀))
    rw [hdH.fderiv]
    ext z; exact hℓ_comp_L z
  let β : ℝ → E := fun s ↦ xLift (μ₀, s)
  have hβ0 : β 0 = x₀ := hxLift0
  have hβ_c2 : ContDiffAt ℝ 2 β 0 :=
    ((hxLift_cd.contDiffAt (hU₀_open.mem_nhds hμU₀)).of_le hk2).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hdβ0 : _root_.deriv β 0 = v₀ := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v₀) v₀ 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x₀).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (ψe (μ₀, s) : E)) 0 0 := by
      rw [← hdψ_s]
      exact ((hψc_at2.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by norm_num)).hasDerivAt
    simpa [β, xLift] using (hd1.fun_add hd2).deriv
  have hdg_s : _root_.deriv (fun s ↦ g (μ₀, s)) 0 = 0 := by
    have hd : HasDerivAt (H ∘ β) ((fderiv ℝ H x₀) (_root_.deriv β 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0
        (by simpa [hβ0] using (hH_c2.differentiableAt (by norm_num)).hasFDerivAt)
        (hβ_c2.differentiableAt (by norm_num)).hasDerivAt
    simpa [Function.comp_def, H, β, g, hfderiv_H] using hd.deriv
  have hd2g_s : _root_.deriv (_root_.deriv (fun s ↦ g (μ₀, s))) 0 =
      ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) := by
    have hcomp := TauCeti.iteratedDeriv_two_comp (f := H) (γ := β) (t := 0)
      (by simpa [hβ0] using hH_c2) hβ_c2
    rw [hβ0, hdβ0, hfderiv_H, zero_apply, add_zero,
      iteratedDeriv_succ, iteratedDeriv_one] at hcomp
    have hH2 : fderiv ℝ (fderiv ℝ H) x₀ v₀ v₀ =
        ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) := by
      let γ₀ : ℝ → E := fun s ↦ x₀ + s • v₀
      have hγ₀0 : γ₀ 0 = x₀ := by simp [γ₀]
      have hγ₀ : ContDiffAt ℝ 2 γ₀ 0 :=
        contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
      have hdγ₀ : ∀ s : ℝ, HasDerivAt γ₀ v₀ s := fun s ↦
        (((hasDerivAt_id s).smul_const v₀).const_add x₀).congr_deriv (by simp)
      have hdγ₀0 : _root_.deriv γ₀ 0 = v₀ := (hdγ₀ 0).deriv
      have hd2γ₀ : iteratedDeriv 2 γ₀ 0 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          show _root_.deriv γ₀ = fun _ ↦ v₀ from funext fun s ↦ (hdγ₀ s).deriv, deriv_const]
      have hcompH := TauCeti.iteratedDeriv_two_comp (f := H) (γ := γ₀) (t := 0)
        (hγ₀0.symm ▸ hH_c2) hγ₀
      rw [hγ₀0, hdγ₀0, hd2γ₀, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_one] at hcompH
      rw [← hcompH, fderiv_fderiv_spatialDir_apply h.contDiffAt v₀]
      let γF : ℝ → ℝ × E := fun s ↦ (μ₀, x₀ + s • v₀)
      have hγF0 : γF 0 = (μ₀, x₀) := by simp [γF]
      have hFc2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ F (μ₀, x₀ + s • v₀)) 0 :=
        ContDiffAt.comp (g := F) (f := γF) 0 (hγF0.symm ▸ h.contDiffAt)
          (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
      have h1 : (fun s ↦ _root_.deriv (fun t : ℝ ↦ ℓ₀ (F (μ₀, x₀ + t • v₀))) s) =ᶠ[𝓝 (0 : ℝ)]
          fun s ↦ ℓ₀ (_root_.deriv (fun t : ℝ ↦ F (μ₀, x₀ + t • v₀)) s) := by
        filter_upwards [(hFc2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with s hs
        exact (HasFDerivAt.comp_hasDerivAt s ℓ₀.hasFDerivAt
          (hs.differentiableAt one_ne_zero).hasDerivAt).deriv
      have hdF : DifferentiableAt ℝ (_root_.deriv fun t : ℝ ↦ F (μ₀, x₀ + t • v₀)) 0 :=
        (hFc2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
      change _root_.deriv (_root_.deriv fun t : ℝ ↦ ℓ₀ (F (μ₀, x₀ + t • v₀))) 0 = _
      rw [h1.deriv_eq]
      exact (HasFDerivAt.comp_hasDerivAt 0 ℓ₀.hasFDerivAt hdF.hasDerivAt).deriv
    simpa [Function.comp_def, H, β, g, hH2] using hcomp
  have hφ_ψ : ∀ q, φ₀ (ψe q : E) = 0 := fun q ↦ by
    let z : E := (ψe q : E)
    have hm : z ∈ S.domCompl := (ψe q).2
    rw [domCompl_sotomayorSplitting] at hm
    exact hm
  have hxLift_inj_snd : ∀ q₁ q₂, xLift q₁ = xLift q₂ → q₁.2 = q₂.2 := by
    intro q₁ q₂ heq
    have hsub : φ₀ (xLift q₁ - x₀) = φ₀ (xLift q₂ - x₀) := by rw [heq]
    simpa [xLift, add_assoc, hφv, hφ_ψ] using hsub
  have hxLift_deriv : ∀ μCurve : ℝ → ℝ, DifferentiableAt ℝ μCurve 0 → μCurve 0 = μ₀ →
      _root_.deriv μCurve 0 = 0 → HasDerivAt (fun s ↦ xLift (μCurve s, s)) v₀ 0 := by
    intro μCurve hμ_d hμ0 hdμ0
    have hψc_at : DifferentiableAt ℝ (fun q ↦ (ψe q : E)) (μ₀, 0) :=
      hψc_at2.differentiableAt (by norm_num)
    have hpair : HasDerivAt (fun s : ℝ ↦ (μCurve s, s)) (0, 1) 0 :=
      (hdμ0 ▸ hμ_d.hasDerivAt).prodMk (hasDerivAt_id 0)
    have hψ_comp : HasDerivAt (fun s ↦ (ψe (μCurve s, s) : E))
        (fderiv ℝ (fun q ↦ (ψe q : E)) (μ₀, 0) (0, 1)) 0 := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt 0 (by simpa [hμ0] using hψc_at.hasFDerivAt) hpair
    have hψ_s : HasDerivAt (fun s ↦ (ψe (μ₀, s) : E))
        (fderiv ℝ (fun q ↦ (ψe q : E)) (μ₀, 0) (0, 1)) 0 := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt 0 hψc_at.hasFDerivAt
          ((hasDerivAt_const (0 : ℝ) μ₀).prodMk (hasDerivAt_id 0))
    rw [hψ_s.deriv.symm.trans hdψ_s] at hψ_comp
    have hd1 : HasDerivAt (fun s : ℝ ↦ x₀ + s • v₀) v₀ 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x₀).congr_deriv (by simp)
    simpa [xLift] using hd1.fun_add hψ_comp
  refine ⟨U', g, xLift, hU'_open, hμU', hg_cd.mono (fun _ hq ↦ hq.1.1),
    hxLift_cd.mono (fun _ hq ↦ hq.1.1), hg0, hxLift0, hdg_μ, hdg_s, hd2g_s,
    hxLift_deriv, hxLift_inj_snd, ?_⟩
  intro ε hε η hη hrect
  let V : Set E :=
    BΩ' ∩ {x : E | φ₀ (x - x₀) ∈ Ioo (-ε) ε ∧ S.projDomCompl (x - x₀) ∈ V₁}
  have hV_open : IsOpen V :=
    hBΩ'_open.inter
      ((isOpen_Ioo.preimage (φ₀.continuous.comp (continuous_id.sub continuous_const))).inter
        (hV₁_open.preimage (S.projDomCompl.continuous.comp (continuous_id.sub continuous_const))))
  have hx₀V : x₀ ∈ V := ⟨hx₀_BΩ', ⟨by simp [hε], by simp [hε]⟩, by simp [h0V₁]⟩
  have hprod_Ω : Ioo (μ₀ - η) (μ₀ + η) ×ˢ V ⊆ Ω := by
    rintro ⟨μ, x⟩ ⟨hμ, hx⟩
    have hμ_in : (μ, (0 : ℝ)) ∈ U' := hrect ⟨hμ, by linarith, by linarith⟩
    have hμ_ball : μ ∈ Metric.ball μ₀ ηΩ := by
      rw [Real.ball_eq_Ioo]; exact hμ_in.1.2.1
    exact hABΩ ⟨hηΩ_sub hμ_ball, hBΩ'_sub hx.1⟩
  have hxLift_mem : ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε, xLift (μ, s) ∈ V := by
    intro μ hμ s hs
    have hqU' : (μ, s) ∈ U' := hrect ⟨hμ, hs⟩
    have hsub : xLift (μ, s) - x₀ = (⟨s • v₀, Submodule.smul_mem _ _ h.mem_ker⟩ :
        (spatialFDeriv (𝕜 := ℝ) F x₀ μ₀).ker) + (ψe (μ, s) : E) := by
      simp [xLift, add_assoc]
    have hpd : S.projDomCompl (xLift (μ, s) - x₀) = ψe (μ, s) := by
      rw [hsub, map_add, S.projDomCompl_apply_ker, S.projDomCompl_apply_domCompl, zero_add]
    refine ⟨hqU'.2.2, ?_, ?_⟩
    · simpa [xLift, add_assoc, hφv, hφ_ψ] using hs
    · rw [hpd]; exact (hmemUV (emb (μ, s)) hqU'.1.1).2
  have hxLift_F_iff : ∀ μ ∈ Ioo (μ₀ - η) (μ₀ + η), ∀ s ∈ Ioo (-ε) ε,
      F (μ, xLift (μ, s)) = 0 ↔ g (μ, s) = 0 := by
    intro μ hμ s hs
    have hqU₀ : (μ, s) ∈ U₀ := (hrect ⟨hμ, hs⟩).1.1
    simpa [xLift] using (hzero_iff (μ, s) hqU₀ (ψe (μ, s)) (hmemUV (emb (μ, s)) hqU₀).2)
  refine ⟨V, hV_open, hx₀V, hprod_Ω, hxLift_mem, hxLift_F_iff, ?_⟩
  intro μ hμ x hx
  constructor
  · intro hFx
    let s : ℝ := φ₀ (x - x₀)
    have hs : s ∈ Ioo (-ε) ε := hx.2.1
    let w : S.domCompl := S.projDomCompl (x - x₀)
    have hw : w ∈ V₁ := hx.2.2
    have hx_decomp : x₀ + s • v₀ + (w : E) = x := by
      have hpk := projKer_sotomayorSplitting h (x - x₀)
      calc x₀ + s • v₀ + (w : E)
          = x₀ + ((S.projKer (x - x₀) : E) + (S.projDomCompl (x - x₀) : E)) := by
            rw [hpk, add_assoc]
        _ = x := by rw [S.projKer_add_projDomCompl (x - x₀), add_sub_cancel]
    have hqU₀ : (μ, s) ∈ U₀ := (hrect ⟨hμ, hs⟩).1.1
    rw [← hx_decomp] at hFx
    obtain ⟨hw_eq, hg_eq⟩ := (hzero_iff (μ, s) hqU₀ w hw).mp hFx
    refine ⟨s, hs, hg_eq, ?_⟩
    rw [← hx_decomp, hw_eq]
  · rintro ⟨s, hs, hg_eq, rfl⟩
    exact (hxLift_F_iff μ hμ s hs).mpr hg_eq

/-- **Sotomayor saddle-node fold curve on Banach spaces ($C^k$, $2 \le k$)**: produces open
$W \subseteq \Omega$ around $(\mu_0, x_0)$ and $C^k$ curves $(\mu_{\mathrm{sn}}, x_{\mathrm{sn}})$
parametrizing all local zeros of $F$ in $W$, with $\mu_{\mathrm{sn}}(0) = \mu_0$,
$\mu_{\mathrm{sn}}'(0) = 0$, nonzero fold curvature $\mu_{\mathrm{sn}}''(0)$,
$x_{\mathrm{sn}}(0) = x_0$, and $x_{\mathrm{sn}}'(0) = v_0$. -/
theorem exists_sotomayor_saddleNode_curve {F : ℝ × E → Y} {Ω : Set (ℝ × E)} {μ₀ : ℝ}
    {x₀ v₀ : E} {ℓ₀ : Y →L[ℝ] ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω)
    (hk : 2 ≤ k) (hF : ContDiffOn ℝ k F Ω) (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    ∃ ε > (0 : ℝ), ∃ W : Set (ℝ × E), IsOpen W ∧ (μ₀, x₀) ∈ W ∧ W ⊆ Ω ∧
      ∃ (μCurve : ℝ → ℝ) (xCurve : ℝ → E),
        ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧ ContDiffOn ℝ k xCurve (Ioo (-ε) ε) ∧
        μCurve 0 = μ₀ ∧ _root_.deriv μCurve 0 = 0 ∧
        _root_.deriv (_root_.deriv μCurve) 0 =
          -ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) /
            ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) ∧
        _root_.deriv (_root_.deriv μCurve) 0 ≠ 0 ∧
        xCurve 0 = x₀ ∧ HasDerivAt xCurve v₀ 0 ∧ InjOn xCurve (Ioo (-ε) ε) ∧
        (∀ s ∈ Ioo (-ε) ε, (μCurve s, xCurve s) ∈ W ∧ F (μCurve s, xCurve s) = 0) ∧
        ∀ p ∈ W, F p = 0 ↔ ∃ s ∈ Ioo (-ε) ε, p = (μCurve s, xCurve s) := by
  obtain ⟨U', g, xLift, hU'_open, hμU', hg_cd, hxLift_cd, hg0, hxLift0,
      hdg_μ, hdg_s, hd2g_s, hxLift_deriv, hxLift_inj_snd, hbox⟩ :=
    exists_sotomayor_reduced_setup hΩ hmem hk hF h
  obtain ⟨ε, hε, η, hη, hsub, μCurve, hμC, hμC0, hμC_mem, hiff, hd1, hd2, hd2_ne, -⟩ :=
    exists_saddleNode_branch hU'_open hμU' hk hg_cd hg0 hdg_s
      (hdg_μ ▸ h.param_transversal) (hd2g_s ▸ h.quad_nondeg)
  simp only [zero_sub, zero_add] at hsub hμC hμC_mem hiff
  obtain ⟨V, hV_open, hx₀V, hprod_Ω, hxLift_mem, hxLift_F_iff, hV_iff⟩ := hbox ε hε η hη hsub
  let W : Set (ℝ × E) := Ioo (μ₀ - η) (μ₀ + η) ×ˢ V
  let xCurve : ℝ → E := fun s ↦ xLift (μCurve s, s)
  have hxC_cd : ContDiffOn ℝ k xCurve (Ioo (-ε) ε) :=
    hxLift_cd.comp (hμC.prodMk contDiffOn_id) fun s hs ↦ hsub ⟨hμC_mem s hs, hs⟩
  have hμC_diff0 : DifferentiableAt ℝ μCurve 0 :=
    ((hμC.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).differentiableAt
      (WithTop.coe_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 2) hk))))
  refine ⟨ε, hε, W, isOpen_Ioo.prod hV_open, ⟨⟨by linarith, by linarith⟩, hx₀V⟩, hprod_Ω,
    μCurve, xCurve, hμC, hxC_cd, hμC0, hd1, by rw [hd2, hdg_μ, hd2g_s], hd2_ne,
    by simp [xCurve, hμC0, hxLift0], hxLift_deriv μCurve hμC_diff0 hμC0 hd1,
    fun s₁ _ s₂ _ heq ↦ hxLift_inj_snd _ _ heq, ?_, ?_⟩
  · intro s hs
    exact ⟨⟨hμC_mem s hs, hxLift_mem (μCurve s) (hμC_mem s hs) s hs⟩,
      (hxLift_F_iff (μCurve s) (hμC_mem s hs) s hs).mpr ((hiff (μCurve s) (hμC_mem s hs) s hs).mpr
        rfl)⟩
  · rintro ⟨μ, x⟩ ⟨hμ, hx⟩
    rw [hV_iff μ hμ x hx]
    constructor
    · rintro ⟨s, hs, hgs, rfl⟩
      have hμ_eq : μ = μCurve s := (hiff μ hμ s hs).mp hgs
      subst hμ_eq
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨s, hs, (hiff (μCurve s) (hμC_mem s hs) s hs).mpr rfl, rfl⟩

/-- **Supercritical (right-opening) Sotomayor saddle-node bifurcation on Banach spaces**: when
$-\ell_0(D_x^2 F(v_0, v_0)) / \ell_0(D_\mu F) > 0$, no equilibria exist in $V$ for
$\mu \in (\mu_0 - \eta, \mu_0)$, $x_0$ is unique at $\mu_0$, and two distinct equilibria coexist in
$V$ for $\mu \in (\mu_0, \mu_0 + \eta_0)$. -/
theorem exists_sotomayor_saddleNode_supercritical {F : ℝ × E → Y} {Ω : Set (ℝ × E)} {μ₀ : ℝ}
    {x₀ v₀ : E} {ℓ₀ : Y →L[ℝ] ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω)
    (hk : 2 ≤ k) (hF : ContDiffOn ℝ k F Ω) (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀)
    (hturn : 0 < -ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) /
      ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0))) :
    ∃ (V : Set E) (η : ℝ), IsOpen V ∧ x₀ ∈ V ∧ 0 < η ∧
      Ioo (μ₀ - η) (μ₀ + η) ×ˢ V ⊆ Ω ∧
      (∀ μ ∈ Ioo (μ₀ - η) μ₀, ∀ x ∈ V, F (μ, x) ≠ 0) ∧
      {x ∈ V | F (μ₀, x) = 0} = {x₀} ∧
      ∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo μ₀ (μ₀ + η₀),
        ∃ x₁ ∈ V, ∃ x₂ ∈ V, x₁ ≠ x₂ ∧ {x ∈ V | F (μ, x) = 0} = {x₁, x₂} := by
  obtain ⟨U', g, xLift, hU'_open, hμU', hg_cd, -, hg0, hxLift0,
      hdg_μ, hdg_s, hd2g_s, -, hxLift_inj_snd, hbox⟩ :=
    exists_sotomayor_reduced_setup hΩ hmem hk hF h
  obtain ⟨ε, hε, η, hη, hsub, _, -, -, -, -, -, hno, huniq0, ⟨η₀, hη₀, htwo⟩, -⟩ :=
    exists_saddleNode_supercritical hU'_open hμU' hk hg_cd hg0 hdg_s
      (hdg_μ ▸ h.param_transversal) (by rwa [hd2g_s, hdg_μ])
  simp only [zero_sub, zero_add] at hsub hno huniq0 htwo
  obtain ⟨V, hV_open, hx₀V, hprod_Ω, hxLift_mem, hxLift_F_iff, hV_iff⟩ := hbox ε hε η hη hsub
  refine ⟨V, η, hV_open, hx₀V, hη, hprod_Ω, ?_, ?_, ⟨η₀, hη₀, ?_⟩⟩
  · intro μ hμ x hx hFx
    obtain ⟨s, hs, hgs, -⟩ := (hV_iff μ ⟨hμ.1, by linarith [hμ.2]⟩ x hx).mp hFx
    exact hno μ hμ s hs hgs
  · ext x; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hxV, hFx⟩ ↦ ?_, fun hx_eq ↦ hx_eq ▸ ⟨hx₀V, h.apply_eq_zero⟩⟩
    obtain ⟨s, hs, hgs, rfl⟩ := (hV_iff μ₀ ⟨by linarith, by linarith⟩ x hxV).mp hFx
    have hs0 : s = 0 := by
      have hm : s ∈ ({0} : Set ℝ) := huniq0 ▸ ⟨hs, hgs⟩
      simpa using hm
    simp [hs0, hxLift0]
  · intro μ hμ
    obtain ⟨s₁, hs₁, s₂, hs₂, hset⟩ := htwo μ hμ
    have hμ_in : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := ⟨by linarith [hμ.1], by linarith [hμ.2, hη₀.2]⟩
    have hs₁_in : s₁ ∈ Ioo (-ε) ε := ⟨hs₁.1, by linarith [hs₁.2]⟩
    have hs₂_in : s₂ ∈ Ioo (-ε) ε := ⟨by linarith [hs₂.1], hs₂.2⟩
    refine ⟨xLift (μ, s₁), hxLift_mem μ hμ_in s₁ hs₁_in,
      xLift (μ, s₂), hxLift_mem μ hμ_in s₂ hs₂_in,
      fun heq ↦ (lt_trans hs₁.2 hs₂.1).ne (hxLift_inj_snd _ _ heq), ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxV, hFx⟩
      obtain ⟨s, hs, hgs, rfl⟩ := (hV_iff μ hμ_in x hxV).mp hFx
      have hs_mem : s ∈ ({s₁, s₂} : Set ℝ) := hset ▸ ⟨hs, hgs⟩
      rcases hs_mem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · have hs₁_g : g (μ, s₁) = 0 := by
          have hm : s₁ ∈ {s ∈ Ioo (-ε) ε | g (μ, s) = 0} := hset.symm ▸ Or.inl rfl
          exact hm.2
        exact ⟨hxLift_mem μ hμ_in s₁ hs₁_in, (hxLift_F_iff μ hμ_in s₁ hs₁_in).mpr hs₁_g⟩
      · have hs₂_g : g (μ, s₂) = 0 := by
          have hm : s₂ ∈ {s ∈ Ioo (-ε) ε | g (μ, s) = 0} := hset.symm ▸ Or.inr rfl
          exact hm.2
        exact ⟨hxLift_mem μ hμ_in s₂ hs₂_in, (hxLift_F_iff μ hμ_in s₂ hs₂_in).mpr hs₂_g⟩

/-- **Subcritical (left-opening) Sotomayor saddle-node bifurcation on Banach spaces**: when
$-\ell_0(D_x^2 F(v_0, v_0)) / \ell_0(D_\mu F) < 0$, no equilibria exist in $V$ for
$\mu \in (\mu_0, \mu_0 + \eta)$, $x_0$ is unique at $\mu_0$, and two distinct equilibria coexist in
$V$ for $\mu \in (\mu_0 - \eta_0, \mu_0)$. -/
theorem exists_sotomayor_saddleNode_subcritical {F : ℝ × E → Y} {Ω : Set (ℝ × E)} {μ₀ : ℝ}
    {x₀ v₀ : E} {ℓ₀ : Y →L[ℝ] ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω)
    (hk : 2 ≤ k) (hF : ContDiffOn ℝ k F Ω) (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀)
    (hturn : -ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) /
      ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) < 0) :
    ∃ (V : Set E) (η : ℝ), IsOpen V ∧ x₀ ∈ V ∧ 0 < η ∧
      Ioo (μ₀ - η) (μ₀ + η) ×ˢ V ⊆ Ω ∧
      (∀ μ ∈ Ioo μ₀ (μ₀ + η), ∀ x ∈ V, F (μ, x) ≠ 0) ∧
      {x ∈ V | F (μ₀, x) = 0} = {x₀} ∧
      ∃ η₀ ∈ Ioo 0 η, ∀ μ ∈ Ioo (μ₀ - η₀) μ₀,
        ∃ x₁ ∈ V, ∃ x₂ ∈ V, x₁ ≠ x₂ ∧ {x ∈ V | F (μ, x) = 0} = {x₁, x₂} := by
  obtain ⟨U', g, xLift, hU'_open, hμU', hg_cd, -, hg0, hxLift0,
      hdg_μ, hdg_s, hd2g_s, -, hxLift_inj_snd, hbox⟩ :=
    exists_sotomayor_reduced_setup hΩ hmem hk hF h
  obtain ⟨ε, hε, η, hη, hsub, _, -, -, -, -, -, hno, huniq0, ⟨η₀, hη₀, htwo⟩, -⟩ :=
    exists_saddleNode_subcritical hU'_open hμU' hk hg_cd hg0 hdg_s
      (hdg_μ ▸ h.param_transversal) (by rwa [hd2g_s, hdg_μ])
  simp only [zero_sub, zero_add] at hsub hno huniq0 htwo
  obtain ⟨V, hV_open, hx₀V, hprod_Ω, hxLift_mem, hxLift_F_iff, hV_iff⟩ := hbox ε hε η hη hsub
  refine ⟨V, η, hV_open, hx₀V, hη, hprod_Ω, ?_, ?_, ⟨η₀, hη₀, ?_⟩⟩
  · intro μ hμ x hx hFx
    obtain ⟨s, hs, hgs, -⟩ := (hV_iff μ ⟨by linarith [hμ.1], hμ.2⟩ x hx).mp hFx
    exact hno μ hμ s hs hgs
  · ext x; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hxV, hFx⟩ ↦ ?_, fun hx_eq ↦ hx_eq ▸ ⟨hx₀V, h.apply_eq_zero⟩⟩
    obtain ⟨s, hs, hgs, rfl⟩ := (hV_iff μ₀ ⟨by linarith, by linarith⟩ x hxV).mp hFx
    have hs0 : s = 0 := by
      have hm : s ∈ ({0} : Set ℝ) := huniq0 ▸ ⟨hs, hgs⟩
      simpa using hm
    simp [hs0, hxLift0]
  · intro μ hμ
    obtain ⟨s₁, hs₁, s₂, hs₂, hset⟩ := htwo μ hμ
    have hμ_in : μ ∈ Ioo (μ₀ - η) (μ₀ + η) := ⟨by linarith [hμ.1, hη₀.2], by linarith [hμ.2]⟩
    have hs₁_in : s₁ ∈ Ioo (-ε) ε := ⟨hs₁.1, by linarith [hs₁.2]⟩
    have hs₂_in : s₂ ∈ Ioo (-ε) ε := ⟨by linarith [hs₂.1], hs₂.2⟩
    refine ⟨xLift (μ, s₁), hxLift_mem μ hμ_in s₁ hs₁_in,
      xLift (μ, s₂), hxLift_mem μ hμ_in s₂ hs₂_in,
      fun heq ↦ (lt_trans hs₁.2 hs₂.1).ne (hxLift_inj_snd _ _ heq), ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxV, hFx⟩
      obtain ⟨s, hs, hgs, rfl⟩ := (hV_iff μ hμ_in x hxV).mp hFx
      have hs_mem : s ∈ ({s₁, s₂} : Set ℝ) := hset ▸ ⟨hs, hgs⟩
      rcases hs_mem with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · have hs₁_g : g (μ, s₁) = 0 := by
          have hm : s₁ ∈ {s ∈ Ioo (-ε) ε | g (μ, s) = 0} := hset.symm ▸ Or.inl rfl
          exact hm.2
        exact ⟨hxLift_mem μ hμ_in s₁ hs₁_in, (hxLift_F_iff μ hμ_in s₁ hs₁_in).mpr hs₁_g⟩
      · have hs₂_g : g (μ, s₂) = 0 := by
          have hm : s₂ ∈ {s ∈ Ioo (-ε) ε | g (μ, s) = 0} := hset.symm ▸ Or.inr rfl
          exact hm.2
        exact ⟨hxLift_mem μ hμ_in s₂ hs₂_in, (hxLift_F_iff μ hμ_in s₂ hs₂_in).mpr hs₂_g⟩

/-- **Unified Sotomayor disappearance–collision–coexistence trichotomy** on Banach spaces, covering
both fold orientations according to the sign of
$-\ell_0(D_x^2 F(v_0, v_0)) / \ell_0(D_\mu F) \ne 0$. -/
theorem exists_sotomayor_saddleNode_trichotomy {F : ℝ × E → Y} {Ω : Set (ℝ × E)} {μ₀ : ℝ}
    {x₀ v₀ : E} {ℓ₀ : Y →L[ℝ] ℝ} {k : ℕ∞} (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω)
    (hk : 2 ≤ k) (hF : ContDiffOn ℝ k F Ω) (h : IsSotomayorSaddleNodeAt F μ₀ x₀ v₀ ℓ₀) :
    ∃ (V : Set E) (η : ℝ), IsOpen V ∧ x₀ ∈ V ∧ 0 < η ∧
      Ioo (μ₀ - η) (μ₀ + η) ×ˢ V ⊆ Ω ∧
      {x ∈ V | F (μ₀, x) = 0} = {x₀} ∧
      ∃ η₀ ∈ Ioo 0 η,
        ((∀ μ ∈ Ioo (μ₀ - η) μ₀, ∀ x ∈ V, F (μ, x) ≠ 0) ∧
          ∀ μ ∈ Ioo μ₀ (μ₀ + η₀),
            ∃ x₁ ∈ V, ∃ x₂ ∈ V, x₁ ≠ x₂ ∧ {x ∈ V | F (μ, x) = 0} = {x₁, x₂}) ∨
        ((∀ μ ∈ Ioo μ₀ (μ₀ + η), ∀ x ∈ V, F (μ, x) ≠ 0) ∧
          ∀ μ ∈ Ioo (μ₀ - η₀) μ₀,
            ∃ x₁ ∈ V, ∃ x₂ ∈ V, x₁ ≠ x₂ ∧ {x ∈ V | F (μ, x) = 0} = {x₁, x₂}) := by
  have hκ_ne : -ℓ₀ (fderiv ℝ (fderiv ℝ F) (μ₀, x₀) (0, v₀) (0, v₀)) /
      ℓ₀ (fderiv ℝ F (μ₀, x₀) (1, 0)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr h.quad_nondeg) h.param_transversal
  rcases lt_or_gt_of_ne hκ_ne with hlt | hgt
  · obtain ⟨V, η, hVo, hx₀V, hη, hsub, hno, huniq, η₀, hη₀, htwo⟩ :=
      exists_sotomayor_saddleNode_subcritical hΩ hmem hk hF h hlt
    exact ⟨V, η, hVo, hx₀V, hη, hsub, huniq, η₀, hη₀, Or.inr ⟨hno, htwo⟩⟩
  · obtain ⟨V, η, hVo, hx₀V, hη, hsub, hno, huniq, η₀, hη₀, htwo⟩ :=
      exists_sotomayor_saddleNode_supercritical hΩ hmem hk hF h hgt
    exact ⟨V, η, hVo, hx₀V, hη, hsub, huniq, η₀, hη₀, Or.inl ⟨hno, htwo⟩⟩

end BanachSaddleNode

/-! ### 3. Finite-Dimensional Matrix Sotomayor Theorem on $\mathbb{R}^\iota$ -/

section MatrixSotomayor
variable {ι : Type*} [Fintype ι]

/-- Continuous linear functional $y \mapsto w \cdot y = \sum_{i \in \iota} w_i y_i$ on
$\iota \to \mathbb{R}$. -/
def dotProductCLM (w : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, w i • ContinuousLinearMap.proj i

/-- Definitional unfolding of `Bifurcation.dotProductCLM`. -/
theorem dotProductCLM_def (w : ι → ℝ) :
    dotProductCLM w = ∑ i : ι, w i • ContinuousLinearMap.proj i := by rfl

/-- Pointwise evaluation `dotProductCLM w y = w ⬝ᵥ y`. -/
@[simp, grind =] theorem dotProductCLM_apply (w y : ι → ℝ) :
    dotProductCLM w y = w ⬝ᵥ y := by
  simp [dotProductCLM_def, dotProduct]

/-- **Fredholm transpose range annihilator**: if $\ker J = \mathrm{span}_{\mathbb{R}}\{v\}$
($v \ne 0$) and $J^T w = 0$ ($w \ne 0$), then `dotProductCLM w ≠ 0` and
$\mathrm{ran}\, J = \ker(\text{dotProductCLM } w)$. -/
theorem range_mulVecLin_eq_ker_dotProduct {J : Matrix ι ι ℝ} {v w : ι → ℝ}
    (hv : v ≠ 0) (hker : LinearMap.ker J.mulVecLin = Submodule.span ℝ {v})
    (hw : w ≠ 0) (hJw : Jᵀ *ᵥ w = 0) :
    dotProductCLM w ≠ 0 ∧
      LinearMap.range J.mulVecLin = LinearMap.ker (dotProductCLM w : (ι → ℝ) →ₗ[ℝ] ℝ) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hww_pos : 0 < w ⬝ᵥ w :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hℓ_ne : dotProductCLM w ≠ 0 := fun h0 ↦ by
    have h1 : dotProductCLM w w = 0 := by simp [h0]
    rw [dotProductCLM_apply] at h1
    linarith
  have hℓ_surj : LinearMap.range (dotProductCLM w : (ι → ℝ) →ₗ[ℝ] ℝ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨(c / (w ⬝ᵥ w)) • w, ?_⟩
    change dotProductCLM w ((c / (w ⬝ᵥ w)) • w) = c
    rw [map_smul, dotProductCLM_apply, smul_eq_mul, div_mul_cancel₀ c hww_pos.ne']
  have hdim_ker_ℓ :
      Module.finrank ℝ (LinearMap.ker (dotProductCLM w : (ι → ℝ) →ₗ[ℝ] ℝ)) + 1 =
        Fintype.card ι := by
    have hr := LinearMap.finrank_range_add_finrank_ker (dotProductCLM w : (ι → ℝ) →ₗ[ℝ] ℝ)
    rw [hℓ_surj, finrank_top, Module.finrank_self, Module.finrank_pi (R := ℝ)] at hr
    omega
  have hdim_ran_J : Module.finrank ℝ (LinearMap.range J.mulVecLin) + 1 = Fintype.card ι := by
    have hr := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
    rw [hker, finrank_span_singleton hv, Module.finrank_pi (R := ℝ)] at hr
    omega
  have hle : LinearMap.range J.mulVecLin ≤ LinearMap.ker (dotProductCLM w : (ι → ℝ) →ₗ[ℝ] ℝ) := by
    rintro _ ⟨u, rfl⟩
    change dotProductCLM w (J *ᵥ u) = 0
    rw [dotProductCLM_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJw,
      zero_dotProduct]
  exact ⟨hℓ_ne, Submodule.eq_of_le_of_finrank_eq hle (by omega)⟩

/-- **Simple zero characteristic root implies one-dimensional kernel**: if $\chi_J(0) = 0$,
$\mathrm{coeff}_1(\chi_J) \ne 0$, $v \ne 0$, and $J v = 0$, then
$\ker J = \mathrm{span}_{\mathbb{R}}\{v\}$. -/
theorem ker_mulVecLin_eq_span_of_charpoly_simple_zero [DecidableEq ι]
    {J : Matrix ι ι ℝ} {v : ι → ℝ}
    (hroot0 : J.charpoly.IsRoot 0) (hcoeff1 : J.charpoly.coeff 1 ≠ 0)
    (hv : v ≠ 0) (hJv : J *ᵥ v = 0) :
    LinearMap.ker J.mulVecLin = Submodule.span ℝ {v} := by
  let φ : Module.End ℝ (ι → ℝ) := J.mulVecLin
  have hc0 : J.charpoly.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact hroot0
  have hp_ne : J.charpoly ≠ 0 := fun hp0 ↦ hcoeff1 (by simp [hp0])
  have hntd_le : J.charpoly.natTrailingDegree ≤ 1 :=
    Polynomial.natTrailingDegree_le_of_ne_zero hcoeff1
  have hntd_ne0 : J.charpoly.natTrailingDegree ≠ 0 := fun h0 ↦ by
    have hne := Polynomial.trailingCoeff_ne_zero.mpr hp_ne
    rw [Polynomial.trailingCoeff, h0] at hne
    exact hne hc0
  have hntd : J.charpoly.natTrailingDegree = 1 := by omega
  have hmax : Module.finrank ℝ (φ.maxGenEigenspace 0) = 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq, Matrix.charpoly_mulVecLin, hntd]
  have hker_le_max : LinearMap.ker φ ≤ φ.maxGenEigenspace 0 := fun u hu ↦ by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa using hu⟩
  have hspan_le_ker : Submodule.span ℝ {v} ≤ LinearMap.ker φ := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact hJv
  have hdim_span : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv
  have hdim_le1 : Module.finrank ℝ (LinearMap.ker φ) ≤ 1 :=
    hmax ▸ Submodule.finrank_mono hker_le_max
  have hdim_ge1 : 1 ≤ Module.finrank ℝ (LinearMap.ker φ) :=
    hdim_span ▸ Submodule.finrank_mono hspan_le_ker
  exact (Submodule.eq_of_le_of_finrank_eq hspan_le_ker (by omega)).symm

/-- Constructs `IsSotomayorSaddleNodeAt` on $\iota \to \mathbb{R}$ from Jacobian matrix $J$, right
kernel generator $v$, left zero eigenvector $w$ ($J^T w = 0$), and Sotomayor's scalar dot-product
transversality conditions. -/
theorem isSotomayorSaddleNodeAt_of_matrix {f : ℝ × (ι → ℝ) → (ι → ℝ)} {μ₀ : ℝ}
    {x₀ v w : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf_c2 : ContDiffAt ℝ 2 f (μ₀, x₀)) (hf0 : f (μ₀, x₀) = 0)
    (hJ : HasFDerivAt (fun x ↦ f (μ₀, x)) (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hv : v ≠ 0) (hker : LinearMap.ker J.mulVecLin = Submodule.span ℝ {v})
    (hw : w ≠ 0) (hJw : Jᵀ *ᵥ w = 0)
    (hparam : w ⬝ᵥ _root_.deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0)
    (hquad : w ⬝ᵥ _root_.deriv (_root_.deriv (fun s : ℝ ↦ f (μ₀, x₀ + s • v))) 0 ≠ 0) :
    IsSotomayorSaddleNodeAt f μ₀ x₀ v (dotProductCLM w) := by
  have hf_diff : DifferentiableAt ℝ f (μ₀, x₀) := hf_c2.differentiableAt (by norm_num)
  have hsp : spatialFDeriv (𝕜 := ℝ) f x₀ μ₀ = LinearMap.toContinuousLinearMap J.mulVecLin := by
    have hd1 : HasFDerivAt (fun x ↦ f (μ₀, x))
        ((fderiv ℝ f (μ₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))) x₀ :=
      hf_diff.hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right μ₀ x₀)
    have heq := hd1.unique hJ
    ext u i
    rw [spatialFDeriv_apply]
    exact congrFun (DFunLike.congr_fun heq u) i
  obtain ⟨hℓ_ne, hran⟩ := range_mulVecLin_eq_ker_dotProduct hv hker hw hJw
  refine ⟨hf_c2, hf0, hv, ?_, hℓ_ne, ?_, ?_, ?_⟩
  · rw [hsp]; exact hker
  · rw [hsp]; exact hran
  · rw [fderiv_paramSlice_apply hf_diff, dotProductCLM_apply]; exact hparam
  · rw [fderiv_fderiv_spatialDir_apply hf_c2 v, dotProductCLM_apply]; exact hquad

/-- Simple-zero-eigenvalue specialization of `isSotomayorSaddleNodeAt_of_matrix` assuming
$\chi_J(0) = 0$, $\mathrm{coeff}_1(\chi_J) \ne 0$, $J v = 0$ ($v \ne 0$), and $J^T w = 0$
($w \ne 0$). -/
theorem isSotomayorSaddleNodeAt_of_simple_zero [DecidableEq ι]
    {f : ℝ × (ι → ℝ) → (ι → ℝ)} {μ₀ : ℝ}
    {x₀ v w : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf_c2 : ContDiffAt ℝ 2 f (μ₀, x₀)) (hf0 : f (μ₀, x₀) = 0)
    (hJ : HasFDerivAt (fun x ↦ f (μ₀, x)) (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hroot0 : J.charpoly.IsRoot 0) (hcoeff1 : J.charpoly.coeff 1 ≠ 0)
    (hv : v ≠ 0) (hJv : J *ᵥ v = 0) (hw : w ≠ 0) (hJw : Jᵀ *ᵥ w = 0)
    (hparam : w ⬝ᵥ _root_.deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0)
    (hquad : w ⬝ᵥ _root_.deriv (_root_.deriv (fun s : ℝ ↦ f (μ₀, x₀ + s • v))) 0 ≠ 0) :
    IsSotomayorSaddleNodeAt f μ₀ x₀ v (dotProductCLM w) :=
  isSotomayorSaddleNodeAt_of_matrix hf_c2 hf0 hJ hv
    (ker_mulVecLin_eq_span_of_charpoly_simple_zero hroot0 hcoeff1 hv hJv) hw hJw hparam hquad

/-- **Finite-dimensional Matrix Sotomayor Saddle-Node Bifurcation Theorem** on
$\iota \to \mathbb{R}$: yields both the $C^k$ fold parameterization
$(\mu_{\mathrm{sn}}, x_{\mathrm{sn}})$ with explicit fold curvature and the
disappearance–collision–coexistence trichotomy. -/
theorem exists_matrix_sotomayor_saddleNode {f : ℝ × (ι → ℝ) → (ι → ℝ)}
    {Ω : Set (ℝ × (ι → ℝ))} {μ₀ : ℝ} {x₀ v w : ι → ℝ} {J : Matrix ι ι ℝ} {k : ℕ∞}
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hk : 2 ≤ k) (hf : ContDiffOn ℝ k f Ω)
    (hf0 : f (μ₀, x₀) = 0)
    (hJ : HasFDerivAt (fun x ↦ f (μ₀, x)) (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hv : v ≠ 0) (hker : LinearMap.ker J.mulVecLin = Submodule.span ℝ {v})
    (hw : w ≠ 0) (hJw : Jᵀ *ᵥ w = 0)
    (hparam : w ⬝ᵥ _root_.deriv (fun μ ↦ f (μ, x₀)) μ₀ ≠ 0)
    (hquad : w ⬝ᵥ _root_.deriv (_root_.deriv (fun s : ℝ ↦ f (μ₀, x₀ + s • v))) 0 ≠ 0) :
    (∃ ε > (0 : ℝ), ∃ W : Set (ℝ × (ι → ℝ)), IsOpen W ∧ (μ₀, x₀) ∈ W ∧ W ⊆ Ω ∧
      ∃ (μCurve : ℝ → ℝ) (xCurve : ℝ → (ι → ℝ)),
        ContDiffOn ℝ k μCurve (Ioo (-ε) ε) ∧ ContDiffOn ℝ k xCurve (Ioo (-ε) ε) ∧
        μCurve 0 = μ₀ ∧ _root_.deriv μCurve 0 = 0 ∧
        _root_.deriv (_root_.deriv μCurve) 0 =
          -(w ⬝ᵥ _root_.deriv (_root_.deriv (fun s : ℝ ↦ f (μ₀, x₀ + s • v))) 0) /
            (w ⬝ᵥ _root_.deriv (fun μ ↦ f (μ, x₀)) μ₀) ∧
        _root_.deriv (_root_.deriv μCurve) 0 ≠ 0 ∧
        xCurve 0 = x₀ ∧ HasDerivAt xCurve v 0 ∧ InjOn xCurve (Ioo (-ε) ε) ∧
        (∀ s ∈ Ioo (-ε) ε, (μCurve s, xCurve s) ∈ W ∧ f (μCurve s, xCurve s) = 0) ∧
        ∀ p ∈ W, f p = 0 ↔ ∃ s ∈ Ioo (-ε) ε, p = (μCurve s, xCurve s)) ∧
    (∃ (V : Set (ι → ℝ)) (η : ℝ), IsOpen V ∧ x₀ ∈ V ∧ 0 < η ∧
      Ioo (μ₀ - η) (μ₀ + η) ×ˢ V ⊆ Ω ∧
      {x ∈ V | f (μ₀, x) = 0} = {x₀} ∧
      ∃ η₀ ∈ Ioo 0 η,
        ((∀ μ ∈ Ioo (μ₀ - η) μ₀, ∀ x ∈ V, f (μ, x) ≠ 0) ∧
          ∀ μ ∈ Ioo μ₀ (μ₀ + η₀),
            ∃ x₁ ∈ V, ∃ x₂ ∈ V, x₁ ≠ x₂ ∧ {x ∈ V | f (μ, x) = 0} = {x₁, x₂}) ∨
        ((∀ μ ∈ Ioo μ₀ (μ₀ + η), ∀ x ∈ V, f (μ, x) ≠ 0) ∧
          ∀ μ ∈ Ioo (μ₀ - η₀) μ₀,
            ∃ x₁ ∈ V, ∃ x₂ ∈ V, x₁ ≠ x₂ ∧ {x ∈ V | f (μ, x) = 0} = {x₁, x₂})) := by
  have hf_c2 : ContDiffAt ℝ 2 f (μ₀, x₀) :=
    (hf.contDiffAt (hΩ.mem_nhds hmem)).of_le (WithTop.coe_le_coe.mpr hk)
  have hsn := isSotomayorSaddleNodeAt_of_matrix hf_c2 hf0 hJ hv hker hw hJw hparam hquad
  obtain ⟨ε, hε, W, hWo, hmW, hWΩ, μC, xC, hμC, hxC, hμ0, hd1, hd2, hd2_ne, hx0, hdx0, hinj,
      hsol, hiff⟩ := exists_sotomayor_saddleNode_curve hΩ hmem hk hf hsn
  rw [fderiv_paramSlice_apply (hf_c2.differentiableAt (by norm_num)),
    fderiv_fderiv_spatialDir_apply hf_c2 v, dotProductCLM_apply, dotProductCLM_apply] at hd2
  exact ⟨⟨ε, hε, W, hWo, hmW, hWΩ, μC, xC, hμC, hxC, hμ0, hd1, hd2, hd2_ne, hx0, hdx0, hinj,
    hsol, hiff⟩, exists_sotomayor_saddleNode_trichotomy hΩ hmem hk hf hsn⟩

end MatrixSotomayor

/-! ### 4. Coupled Planar Saddle-Node Witness and Cubic Inflection Sharpness -/

section Witnesses

/-- Coupled planar smooth family $f(\mu, x) = (-x_0 + x_1 + \mu + x_0^2,\, x_0 - x_1 + x_1^2)$ on
$\mathbb{R} \times (\mathrm{Fin}\, 2 \to \mathbb{R})$ exhibiting a non-diagonal Sotomayor
saddle-node fold at $(0, 0)$. -/
def coupledPlanarSaddleNodeMap (p : ℝ × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![-p.2 0 + p.2 1 + p.1 + (p.2 0) ^ 2, p.2 0 - p.2 1 + (p.2 1) ^ 2]

/-- Definitional unfolding of `Bifurcation.coupledPlanarSaddleNodeMap`. -/
theorem coupledPlanarSaddleNodeMap_def (p : ℝ × (Fin 2 → ℝ)) :
    coupledPlanarSaddleNodeMap p =
      ![-p.2 0 + p.2 1 + p.1 + (p.2 0) ^ 2, p.2 0 - p.2 1 + (p.2 1) ^ 2] := by rfl

/-- Smooth cubic-inflection planar family $h(\mu, x) = (-x_0 + x_1 + \mu,\, x_0 - x_1 + x_0^3)$
violating Sotomayor's quadratic nondegeneracy condition at $(0, 0)$. -/
def cubicInflectionPlanarMap (p : ℝ × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![-p.2 0 + p.2 1 + p.1, p.2 0 - p.2 1 + (p.2 0) ^ 3]

/-- Definitional unfolding of `Bifurcation.cubicInflectionPlanarMap`. -/
theorem cubicInflectionPlanarMap_def (p : ℝ × (Fin 2 → ℝ)) :
    cubicInflectionPlanarMap p =
      ![-p.2 0 + p.2 1 + p.1, p.2 0 - p.2 1 + (p.2 0) ^ 3] := by rfl

private def planarCoupledJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1

private lemma planarCoupledJ_ker_and_transpose :
    let ones : Fin 2 → ℝ := fun _ ↦ 1
    ones ≠ 0 ∧ planarCoupledJ *ᵥ ones = 0 ∧ planarCoupledJᵀ *ᵥ ones = 0 ∧
      LinearMap.ker planarCoupledJ.mulVecLin = Submodule.span ℝ {ones} := by
  intro ones
  have hne : ones ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [ones] at h0
  have hJv : planarCoupledJ *ᵥ ones = 0 := by
    ext i; fin_cases i <;> simp [planarCoupledJ, ones, Matrix.mulVec, dotProduct]
  have hJw : planarCoupledJᵀ *ᵥ ones = 0 := by
    ext i; fin_cases i <;> simp [planarCoupledJ, ones, Matrix.mulVec, dotProduct]
  refine ⟨hne, hJv, hJw, ?_⟩
  ext u
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h0 : -u 0 + u 1 = 0 := by
      simpa [planarCoupledJ, Matrix.mulVec, dotProduct] using congrFun hu 0
    refine ⟨u 0, ?_⟩
    ext i; fin_cases i <;> simp [ones]
    linarith
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hJv, smul_zero]

private lemma contDiff_coupledPlanarSaddleNodeMap :
    ContDiff ℝ (⊤ : ℕ∞ω) coupledPlanarSaddleNodeMap := by
  rw [contDiff_pi]
  intro i; fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : ℝ × (Fin 2 → ℝ) ↦ -p.2 0 + p.2 1 + p.1 + (p.2 0) ^ 2)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0 - p.2 1 + (p.2 1) ^ 2)
    fun_prop

/-- **Non-vacuity witness**: `coupledPlanarSaddleNodeMap` satisfies `IsSotomayorSaddleNodeAt` at
$(0, 0)$ with non-diagonal Jacobian and undergoes a subcritical fold with $\mu''(0) = -4$. -/
theorem exists_coupledPlanarSaddleNode_witness :
    let ones : Fin 2 → ℝ := fun _ ↦ 1
    IsSotomayorSaddleNodeAt coupledPlanarSaddleNodeMap 0 0 ones (dotProductCLM ones) ∧
      ∃ ε > (0 : ℝ), ∃ (μCurve : ℝ → ℝ) (xCurve : ℝ → (Fin 2 → ℝ)),
        ContDiffOn ℝ (⊤ : ℕ∞) μCurve (Ioo (-ε) ε) ∧
        μCurve 0 = 0 ∧ _root_.deriv μCurve 0 = 0 ∧
        _root_.deriv (_root_.deriv μCurve) 0 = -4 ∧
        xCurve 0 = 0 ∧ HasDerivAt xCurve ones 0 ∧
        ∀ s ∈ Ioo (-ε) ε, coupledPlanarSaddleNodeMap (μCurve s, xCurve s) = 0 := by
  intro ones
  obtain ⟨hne, _, hJw, hker⟩ := planarCoupledJ_ker_and_transpose
  have hJ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ coupledPlanarSaddleNodeMap (0, x))
      (LinearMap.toContinuousLinearMap planarCoupledJ.mulVecLin) 0 := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
    have hd : HasFDerivAt (fun x : Fin 2 → ℝ ↦ coupledPlanarSaddleNodeMap ((0 : ℝ), x))
        (ContinuousLinearMap.pi fun i ↦ ![-p0 + p1, p0 - p1] i) 0 := by
      rw [hasFDerivAt_pi]
      intro i; fin_cases i
      · have hsq : HasFDerivAt (𝕜 := ℝ) (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2) 0 0 := by
          simp_rw [pow_two]
          exact ((p0.hasFDerivAt (x := 0)).mul (p0.hasFDerivAt (x := 0))).congr_fderiv
            (by ext u; simp [p0])
        exact (((p0.hasFDerivAt.fun_neg.fun_add p1.hasFDerivAt).add_const (0 : ℝ)).fun_add
          hsq).congr_fderiv (by simp)
      · have hsq : HasFDerivAt (𝕜 := ℝ) (fun x : Fin 2 → ℝ ↦ (x 1) ^ 2) 0 0 := by
          simp_rw [pow_two]
          exact ((p1.hasFDerivAt (x := 0)).mul (p1.hasFDerivAt (x := 0))).congr_fderiv
            (by ext u; simp [p1])
        exact ((p0.hasFDerivAt.fun_sub p1.hasFDerivAt).fun_add hsq).congr_fderiv (by simp)
    refine hd.congr_fderiv ?_
    ext u i; fin_cases i
    · simp [p0, p1, planarCoupledJ, Matrix.mulVec, dotProduct]
    · simp [p0, p1, planarCoupledJ, Matrix.mulVec, dotProduct]; ring
  have hparam_val : ones ⬝ᵥ _root_.deriv (fun μ ↦ coupledPlanarSaddleNodeMap (μ, 0)) 0 = 1 := by
    have hd : HasDerivAt (fun μ : ℝ ↦ coupledPlanarSaddleNodeMap (μ, 0)) ![1, 0] 0 := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [coupledPlanarSaddleNodeMap] using hasDerivAt_id' (0 : ℝ)
      · simpa [coupledPlanarSaddleNodeMap] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    rw [hd.deriv]
    simp [ones, dotProduct]
  have hquad_val :
      ones ⬝ᵥ _root_.deriv
        (_root_.deriv (fun s : ℝ ↦ coupledPlanarSaddleNodeMap (0, 0 + s • ones))) 0 = 4 := by
    let g : ℝ → (Fin 2 → ℝ) := fun s ↦ coupledPlanarSaddleNodeMap (0, 0 + s • ones)
    have hg_c2 : ContDiffAt ℝ 2 g 0 :=
      (contDiff_coupledPlanarSaddleNodeMap.contDiffAt.of_le le_top).comp 0
        (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
    have hg_eq : ∀ s : ℝ, g s = ![s ^ 2, s ^ 2] := fun s ↦ by
      ext i; fin_cases i <;> simp [g, coupledPlanarSaddleNodeMap, ones]
    have hd2_sq : _root_.deriv (_root_.deriv (fun s : ℝ ↦ s ^ 2)) 0 = 2 := by
      have hd1 : _root_.deriv (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ 2 * s :=
        funext fun s ↦ by simp
      rw [hd1]
      simp
    have hi0 : (_root_.deriv (_root_.deriv g) 0) 0 = 2 := by
      rw [deriv_deriv_pi_apply hg_c2 0, show (fun s ↦ g s 0) = fun s ↦ s ^ 2 from
        funext fun s ↦ by simp [hg_eq s], hd2_sq]
    have hi1 : (_root_.deriv (_root_.deriv g) 0) 1 = 2 := by
      rw [deriv_deriv_pi_apply hg_c2 1, show (fun s ↦ g s 1) = fun s ↦ s ^ 2 from
        funext fun s ↦ by simp [hg_eq s], hd2_sq]
    change ones ⬝ᵥ _root_.deriv (_root_.deriv g) 0 = 4
    simp [ones, dotProduct, hi0, hi1]
    norm_num
  have hf0 : coupledPlanarSaddleNodeMap (0, 0) = 0 := by
    ext i; fin_cases i <;> simp [coupledPlanarSaddleNodeMap]
  have hsn : IsSotomayorSaddleNodeAt coupledPlanarSaddleNodeMap 0 0 ones (dotProductCLM ones) :=
    isSotomayorSaddleNodeAt_of_matrix
      (contDiff_coupledPlanarSaddleNodeMap.contDiffAt.of_le le_top)
      hf0 hJ hne hker hne hJw (by linarith) (by linarith)
  obtain ⟨⟨ε, hε, _, _, _, _, μCurve, xCurve, hμC, _, hμ0, hd1, hd2, _, hx0, hdx0, _, hsol, -⟩,
      -⟩ := exists_matrix_sotomayor_saddleNode isOpen_univ (mem_univ (0, 0))
      (by simp : (2 : ℕ∞) ≤ ⊤) (contDiff_coupledPlanarSaddleNodeMap.contDiffOn.of_le le_top)
      hf0 hJ hne hker hne hJw (by linarith) (by linarith)
  rw [hquad_val, hparam_val] at hd2
  refine ⟨hsn, ε, hε, μCurve, xCurve, hμC, hμ0, hd1, by linarith, hx0, hdx0,
    fun s hs ↦ (hsol s hs).2⟩

/-- **Sharpness witness**: `cubicInflectionPlanarMap` fails `IsSotomayorSaddleNodeAt` at $(0, 0)$
for $v = w = (1, 1)$ because the projected quadratic jet vanishes, and instead possesses a unique
global equilibrium for every $\mu \in \mathbb{R}$ (no fold annihilation or coexistence). -/
theorem not_isSotomayorSaddleNodeAt_cubicInflectionPlanarMap :
    let ones : Fin 2 → ℝ := fun _ ↦ 1
    ¬ IsSotomayorSaddleNodeAt cubicInflectionPlanarMap 0 0 ones (dotProductCLM ones) ∧
      ∀ μ : ℝ, ∀ x₁ x₂ : Fin 2 → ℝ,
        cubicInflectionPlanarMap (μ, x₁) = 0 →
        cubicInflectionPlanarMap (μ, x₂) = 0 → x₁ = x₂ := by
  intro ones
  have hcont : ContDiff ℝ (⊤ : ℕ∞ω) cubicInflectionPlanarMap := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × (Fin 2 → ℝ) ↦ -p.2 0 + p.2 1 + p.1)
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × (Fin 2 → ℝ) ↦ p.2 0 - p.2 1 + (p.2 0) ^ 3)
      fun_prop
  refine ⟨fun hsn ↦ ?_, fun μ x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  · have hq := hsn.quad_nondeg
    rw [fderiv_fderiv_spatialDir_apply (hcont.contDiffAt.of_le le_top) ones,
      dotProductCLM_apply] at hq
    let g : ℝ → (Fin 2 → ℝ) := fun s ↦ cubicInflectionPlanarMap (0, 0 + s • ones)
    have hg_c2 : ContDiffAt ℝ 2 g 0 :=
      (hcont.contDiffAt.of_le le_top).comp 0
        (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)))
    have hg_eq : ∀ s : ℝ, g s = ![0, s ^ 3] := fun s ↦ by
      ext i; fin_cases i <;> simp [g, cubicInflectionPlanarMap, ones]
    have hi0 : (_root_.deriv (_root_.deriv g) 0) 0 = 0 := by
      rw [deriv_deriv_pi_apply hg_c2 0, show (fun s ↦ g s 0) = fun _ ↦ (0 : ℝ) from
        funext fun s ↦ by simp [hg_eq s], deriv_const', deriv_const]
    have hi1 : (_root_.deriv (_root_.deriv g) 0) 1 = 0 := by
      rw [deriv_deriv_pi_apply hg_c2 1, show (fun s ↦ g s 1) = fun s ↦ s ^ 3 from
        funext fun s ↦ by simp [hg_eq s]]
      have hd1 : _root_.deriv (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ 3 * s ^ 2 :=
        funext fun s ↦ by simp
      rw [hd1]
      have hd2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul 3
      exact hd2.deriv
    apply hq
    change ones ⬝ᵥ _root_.deriv (_root_.deriv g) 0 = 0
    simp [ones, dotProduct, hi0, hi1]
  · have h10 : -x₁ 0 + x₁ 1 + μ = 0 := by simpa [cubicInflectionPlanarMap] using congrFun hx₁ 0
    have h11 : x₁ 0 - x₁ 1 + (x₁ 0) ^ 3 = 0 := by
      simpa [cubicInflectionPlanarMap] using congrFun hx₁ 1
    have h20 : -x₂ 0 + x₂ 1 + μ = 0 := by simpa [cubicInflectionPlanarMap] using congrFun hx₂ 0
    have h21 : x₂ 0 - x₂ 1 + (x₂ 0) ^ 3 = 0 := by
      simpa [cubicInflectionPlanarMap] using congrFun hx₂ 1
    have hcube : (x₁ 0) ^ 3 = (x₂ 0) ^ 3 := by linarith
    have hx0_eq : x₁ 0 = x₂ 0 := (Odd.strictMono_pow (by decide : Odd 3)).injective hcube
    ext i; fin_cases i
    · exact hx0_eq
    · change x₁ 1 = x₂ 1; linarith

end Witnesses

end Bifurcation
end
