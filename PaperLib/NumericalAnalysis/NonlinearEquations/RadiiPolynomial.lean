module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Radii Polynomial Theorem for Nonlinear Equations

Computer-assisted existence, local uniqueness, and sharp *a posteriori* error bounds for zeros of
nonlinear maps via the first-order Radii Polynomial Theorem in real Banach spaces and
finite-dimensional $\ell^\infty$ spaces (`Fin n → ℝ` and `PiLp ⊤`), in
`namespace NumericalAnalysis.NonlinearEquations`:

1. **Finite-dimensional operator invertibility via Neumann perturbation**:
   if $E$ is a finite-dimensional real normed space and $A, B \in \mathcal{L}(E)$ satisfy
   $\|\mathrm{id}_E - A \circ B\| < 1$, then $A \circ B$ is a unit in $\mathcal{L}(E)$, hence
   $A$ is surjective and therefore bijective and injective
   (`bijective_of_finiteDimensional_of_opNorm_id_sub_lt_one`,
   `injective_of_finiteDimensional_of_opNorm_id_sub_lt_one`).
2. **General Banach-space Radii Polynomial Theorem**:
   for $G : E \to F$ Fr\'echet differentiable on an open set $U \supseteq \overline{B}(\bar{x},
   r^*)$ (or directly on $\overline{B}(\bar{x}, r^*)$) and an injective bounded linear operator
   $A : F \to_L E$ satisfying $\|A G(\bar{x})\| \le Y$,
   $\|\mathrm{id}_E - A \circ DG(\bar{x})\| \le Z_0$,
   $\sup_{\|\delta\| \le r^*} \|A \circ (DG(\bar{x} + \delta) - DG(\bar{x}))\| \le Z_2$,
   $Z_0 + Z_2 < 1$, and $Y / (1 - Z_0 - Z_2) \le r^*$, the quasi-Newton map
   `quasiNewtonMap A G x = x - A (G x)` is a $(Z_0 + Z_2)$-contraction mapping every closed ball
   $\overline{B}(\bar{x}, r)$ with $Y / (1 - Z_0 - Z_2) \le r \le r^*$ into itself. This yields
   a unique zero $x^* \in \overline{B}(\bar{x}, r^*)$ of $G$ (`radiiPolynomial_existsUnique_zero`,
   `radiiPolynomial_existsUnique_zero_of_closedBall`) satisfying the sharp *a posteriori* error
   bound $\|x^* - \bar{x}\| \le Y / (1 - Z_0 - Z_2)$ (`norm_sub_le_of_radiiPolynomial`,
   `norm_sub_le_of_radiiPolynomial_of_le`, `norm_sub_le_of_radiiPolynomial_of_mem_Ioc`).
3. **Finite-dimensional $\ell^\infty$ and matrix specializations**:
   operator norm bound from maximum absolute row sums (`linfty_opNorm_mulVec_le_of_rowSum_le`),
   coordinatewise box validation on `Fin n → ℝ` (`radiiPolynomial_piInf`,
   `norm_sub_le_of_radiiPolynomial_piInf`) discharging injectivity of $A$ automatically from
   $Z_0 + Z_2 < 1$, and isometric transfer to `PiLp ⊤ (fun _ : Fin n ↦ ℝ)` via
   `PiLp.continuousLinearEquiv` (`piLpTopMulVecCLM`, `radiiPolynomial_piLpTop`,
   `norm_sub_le_of_radiiPolynomial_piLpTop`).
4. **Planar nonlinear witness and hypothesis-sharpness counterexamples**:
   explicit 2D validation certifying the unique root $(\sqrt{2}, \sqrt{3})$ of
   $G(x_0, x_1) = (x_0^2 - 2, x_1^2 - 3)$ near $\bar{x} = (1414/1000, 1732/1000)$ with explicit
   rational approximate inverse Jacobian (`exists_planar_radiiPolynomial_witness`), alongside three
   counterexamples showing sharpness of closed-ball containment in the open domain
   (`radiiPolynomial_openDomain_sharpness`), the strict contraction bound $Z_0 + Z_2 < 1$
   (`radiiPolynomial_contraction_sharpness`), and injectivity of $A$ in Banach spaces
   (`radiiPolynomial_injectivity_sharpness`).

## Main declarations

- **Neumann-perturbation invertibility**:
  `NumericalAnalysis.NonlinearEquations.bijective_of_finiteDimensional_of_opNorm_id_sub_lt_one`,
  `NumericalAnalysis.NonlinearEquations.injective_of_finiteDimensional_of_opNorm_id_sub_lt_one`.
- **Banach-space Radii Polynomial Theorem**:
  `NumericalAnalysis.NonlinearEquations.quasiNewtonMap`,
  `NumericalAnalysis.NonlinearEquations.quasiNewtonMap_def`,
  `NumericalAnalysis.NonlinearEquations.quasiNewtonMap_apply`,
  `NumericalAnalysis.NonlinearEquations.quasiNewtonMap_eq_self_iff`,
  `NumericalAnalysis.NonlinearEquations.lipschitzOnWith_quasiNewtonMap_closedBall`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_existsUnique_zero_of_closedBall`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_existsUnique_zero`,
  `NumericalAnalysis.NonlinearEquations.norm_sub_le_of_radiiPolynomial_of_closedBall`,
  `NumericalAnalysis.NonlinearEquations.norm_sub_le_of_radiiPolynomial`,
  `NumericalAnalysis.NonlinearEquations.norm_sub_le_of_radiiPolynomial_of_le`,
  `NumericalAnalysis.NonlinearEquations.norm_sub_le_of_radiiPolynomial_of_mem_Ioc`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_existsUnique_zero_of_le`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_existsUnique_zero_of_mem_Ioc`.
- **Finite-dimensional $\ell^\infty$ specializations**:
  `NumericalAnalysis.NonlinearEquations.linfty_opNorm_mulVec_le_of_rowSum_le`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_piInf`,
  `NumericalAnalysis.NonlinearEquations.norm_sub_le_of_radiiPolynomial_piInf`,
  `NumericalAnalysis.NonlinearEquations.piLpTopMulVecCLM`,
  `NumericalAnalysis.NonlinearEquations.piLpTopMulVecCLM_def`,
  `NumericalAnalysis.NonlinearEquations.piLpTopMulVecCLM_apply`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_piLpTop`,
  `NumericalAnalysis.NonlinearEquations.norm_sub_le_of_radiiPolynomial_piLpTop`.
- **Witnesses and sharpness counterexamples**:
  `NumericalAnalysis.NonlinearEquations.exists_planar_radiiPolynomial_witness`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_openDomain_sharpness`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_contraction_sharpness`,
  `NumericalAnalysis.NonlinearEquations.radiiPolynomial_injectivity_sharpness`.
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace NumericalAnalysis.NonlinearEquations

/-! ### 1. Operator Invertibility via Neumann Perturbation -/

section NeumannInvertibility

/-- Neumann-series invertibility on finite-dimensional real normed spaces: if
$\|\mathrm{id}_E - A \circ B\| < 1$ for $A, B \in \mathcal{L}(E)$, then $A \circ B$ is a unit
and $A$ is bijective. -/
theorem bijective_of_finiteDimensional_of_opNorm_id_sub_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : E →L[ℝ] E} (h : ‖ContinuousLinearMap.id ℝ E - A.comp B‖ < 1) :
    Function.Bijective A := by
  have hu : IsUnit (A.comp B) := by
    have h1 : IsUnit (1 - (ContinuousLinearMap.id ℝ E - A.comp B)) :=
      isUnit_one_sub_of_norm_lt_one h
    have hEq : (1 : E →L[ℝ] E) - (ContinuousLinearMap.id ℝ E - A.comp B) = A.comp B := by
      ext v
      simp
    rwa [hEq] at h1
  rcases hu with ⟨u, hu⟩
  have hSurjComp : Function.Surjective (A.comp B) := fun y ↦ by
    have hMul : ((u : E →L[ℝ] E) * (u⁻¹ : (E →L[ℝ] E)ˣ).val) y = y := by simp
    rw [hu] at hMul
    exact ⟨(u⁻¹ : (E →L[ℝ] E)ˣ).val y, hMul⟩
  have hSurj : Function.Surjective A := Function.Surjective.of_comp hSurjComp
  have hInj : Function.Injective A := LinearMap.injective_iff_surjective.mpr hSurj
  exact ⟨hInj, hSurj⟩

/-- Neumann-series injectivity on finite-dimensional real normed spaces: if
$\|\mathrm{id}_E - A \circ B\| < 1$ for $A, B \in \mathcal{L}(E)$, then $A$ is injective. -/
theorem injective_of_finiteDimensional_of_opNorm_id_sub_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : E →L[ℝ] E} (h : ‖ContinuousLinearMap.id ℝ E - A.comp B‖ < 1) :
    Function.Injective A :=
  (bijective_of_finiteDimensional_of_opNorm_id_sub_lt_one h).injective

end NeumannInvertibility

/-! ### 2. General Banach-Space Radii Polynomial Theorem -/

section BanachRadiiPolynomial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quasi-Newton fixed-point operator $T(x) = x - A G(x)$ associated with a bounded linear
approximate inverse $A : F \to_L E$ and a nonlinear map $G : E \to F$. -/
def quasiNewtonMap (A : F →L[ℝ] E) (G : E → F) (x : E) : E :=
  x - A (G x)

/-- Function-level unfolding of `quasiNewtonMap`. -/
lemma quasiNewtonMap_def (A : F →L[ℝ] E) (G : E → F) :
    quasiNewtonMap A G = fun x ↦ x - A (G x) :=
  rfl

/-- Pointwise evaluation formula for `quasiNewtonMap`. -/
@[simp, grind =]
lemma quasiNewtonMap_apply (A : F →L[ℝ] E) (G : E → F) (x : E) :
    quasiNewtonMap A G x = x - A (G x) :=
  rfl

/-- When $A$ is injective, fixed points of `quasiNewtonMap A G` coincide with zeros of $G$. -/
lemma quasiNewtonMap_eq_self_iff {A : F →L[ℝ] E} (hA : Function.Injective A)
    (G : E → F) (x : E) :
    quasiNewtonMap A G x = x ↔ G x = 0 := by
  rw [quasiNewtonMap_apply, sub_eq_self, hA.eq_iff' A.map_zero]

/-- Lipschitz estimate for `quasiNewtonMap A G` on $\overline{B}(\bar{x}, r^*)$ with Lipschitz
constant $Z_0 + Z_2$ derived from the center defect bound $Z_0$ and ball variation bound $Z_2$. -/
theorem lipschitzOnWith_quasiNewtonMap_closedBall
    {G : E → F} {xBar : E} {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} {DG : E → (E →L[ℝ] F)} {Z₀ Z₂ : ℝ}
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivWithinAt G (DG x) (Metric.closedBall xBar rStar) x)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂) :
    LipschitzOnWith (Real.toNNReal (Z₀ + Z₂))
      (quasiNewtonMap A G) (Metric.closedBall xBar rStar) := by
  have hZ_nn : 0 ≤ Z₀ + Z₂ := add_nonneg ((norm_nonneg _).trans hZ₀)
    ((norm_nonneg (A.comp (DG (xBar + 0) - DG xBar))).trans (hZ₂ 0 (by simpa using hrStar)))
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hDeriv : ∀ z ∈ Metric.closedBall xBar rStar,
      HasFDerivWithinAt (quasiNewtonMap A G) (ContinuousLinearMap.id ℝ E - A.comp (DG z))
        (Metric.closedBall xBar rStar) z := fun z hz ↦
    (hasFDerivWithinAt_id z _).sub (A.hasFDerivAt.comp_hasFDerivWithinAt z (hG_diff z hz))
  have hNorm : ∀ z ∈ Metric.closedBall xBar rStar,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DG z)‖ ≤ Z₀ + Z₂ := fun z hz ↦ by
    have hδ : ‖z - xBar‖ ≤ rStar := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hEq : ContinuousLinearMap.id ℝ E - A.comp (DG z) =
        (ContinuousLinearMap.id ℝ E - A.comp (DG xBar)) -
          A.comp (DG (xBar + (z - xBar)) - DG xBar) := by
      ext v
      simp [add_sub_cancel]
    rw [hEq]
    exact (norm_sub_le _ _).trans (add_le_add hZ₀ (hZ₂ (z - xBar) hδ))
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (Z₀ + Z₂) hZ_nn]
  exact (convex_closedBall xBar rStar).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hDeriv hNorm hy hx

private lemma exists_zero_closedBall_within [CompleteSpace E]
    {G : E → F} {xBar : E} {rStar r : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivWithinAt G (DG x) (Metric.closedBall xBar rStar) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_lo : Y / (1 - Z₀ - Z₂) ≤ r) (hr_hi : r ≤ rStar) :
    ∃ x ∈ Metric.closedBall xBar r, G x = 0 := by
  have hZ0_nn : 0 ≤ Z₀ := (norm_nonneg _).trans hZ₀
  have hZ2_nn : 0 ≤ Z₂ :=
    (norm_nonneg (A.comp (DG (xBar + 0) - DG xBar))).trans (hZ₂ 0 (by simpa using hrStar))
  have hZ_nn : 0 ≤ Z₀ + Z₂ := add_nonneg hZ0_nn hZ2_nn
  have hOneSub_pos : 0 < 1 - Z₀ - Z₂ := by linarith
  have hY_nn : 0 ≤ Y := (norm_nonneg _).trans hY
  have hr_nn : 0 ≤ r := (div_nonneg hY_nn hOneSub_pos.le).trans hr_lo
  have hLip := lipschitzOnWith_quasiNewtonMap_closedBall hrStar hG_diff hZ₀ hZ₂
  have hSub : Metric.closedBall xBar r ⊆ Metric.closedBall xBar rStar :=
    Metric.closedBall_subset_closedBall hr_hi
  have hMaps : Set.MapsTo (quasiNewtonMap A G)
      (Metric.closedBall xBar r) (Metric.closedBall xBar r) := fun x hx ↦ by
    have hx_norm : ‖x - xBar‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hDist_x : ‖quasiNewtonMap A G x - quasiNewtonMap A G xBar‖ ≤ (Z₀ + Z₂) * ‖x - xBar‖ := by
      simpa [dist_eq_norm, Real.coe_toNNReal (Z₀ + Z₂) hZ_nn] using
        hLip.dist_le_mul x (hSub hx) xBar (Metric.mem_closedBall_self hrStar)
    have hCenter : ‖quasiNewtonMap A G xBar - xBar‖ ≤ Y := by
      simpa [quasiNewtonMap_apply] using hY
    have hMul : Y ≤ r * (1 - Z₀ - Z₂) := (div_le_iff₀ hOneSub_pos).mp hr_lo
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖quasiNewtonMap A G x - xBar‖
          = ‖(quasiNewtonMap A G x - quasiNewtonMap A G xBar) +
              (quasiNewtonMap A G xBar - xBar)‖ := by abel_nf
      _ ≤ ‖quasiNewtonMap A G x - quasiNewtonMap A G xBar‖ +
            ‖quasiNewtonMap A G xBar - xBar‖ := norm_add_le _ _
      _ ≤ (Z₀ + Z₂) * ‖x - xBar‖ + Y := add_le_add hDist_x hCenter
      _ ≤ (Z₀ + Z₂) * r + Y :=
            add_le_add (mul_le_mul_of_nonneg_left hx_norm hZ_nn) le_rfl
      _ ≤ r := by linarith
  have hContr : ContractingWith (Real.toNNReal (Z₀ + Z₂))
      (hMaps.restrict (quasiNewtonMap A G) _ _) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦
      hLip.dist_le_mul x.1 (hSub x.2) y.1 (hSub y.2)⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal (Z₀ + Z₂) hZ_nn]
    exact_mod_cast hZ_lt
  rcases hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps
      (Metric.mem_closedBall_self hr_nn) (edist_ne_top _ _) with ⟨x, hxMem, hxFix, _, _⟩
  exact ⟨x, hxMem, (quasiNewtonMap_eq_self_iff hA_inj G x).mp hxFix⟩

private lemma eq_of_mem_closedBall_of_eq_zero_within
    {G : E → F} {xBar : E} {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Z₀ Z₂ : ℝ}
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivWithinAt G (DG x) (Metric.closedBall xBar rStar) x)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    {x y : E} (hx : x ∈ Metric.closedBall xBar rStar) (hx0 : G x = 0)
    (hy : y ∈ Metric.closedBall xBar rStar) (hy0 : G y = 0) :
    x = y := by
  have hZ_nn : 0 ≤ Z₀ + Z₂ := add_nonneg ((norm_nonneg _).trans hZ₀)
    ((norm_nonneg (A.comp (DG (xBar + 0) - DG xBar))).trans (hZ₂ 0 (by simpa using hrStar)))
  have hLip := lipschitzOnWith_quasiNewtonMap_closedBall hrStar hG_diff hZ₀ hZ₂
  have hxFix : quasiNewtonMap A G x = x := (quasiNewtonMap_eq_self_iff hA_inj G x).mpr hx0
  have hyFix : quasiNewtonMap A G y = y := (quasiNewtonMap_eq_self_iff hA_inj G y).mpr hy0
  have hDist : ‖x - y‖ ≤ (Z₀ + Z₂) * ‖x - y‖ := by
    have hLipDist := hLip.dist_le_mul x hx y hy
    rw [hxFix, hyFix, dist_eq_norm, Real.coe_toNNReal (Z₀ + Z₂) hZ_nn] at hLipDist
    exact hLipDist
  have hZero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hZero)

/-- **Banach-Space Radii Polynomial Theorem (Closed-Ball Form)**: in a real Banach space $E$,
let $G : E \to F$ be Fr\'echet differentiable at every point of $\overline{B}(\bar{x}, r^*)$
($r^* \ge 0$), let $A : F \to_L E$ be injective, and assume $\|A G(\bar{x})\| \le Y$,
$\|\mathrm{id}_E - A \circ DG(\bar{x})\| \le Z_0$,
$\|A \circ (DG(\bar{x} + \delta) - DG(\bar{x}))\| \le Z_2$ for all $\|\delta\| \le r^*$,
$Z_0 + Z_2 < 1$, and $Y / (1 - Z_0 - Z_2) \le r^*$. Then $G$ has a unique zero in
$\overline{B}(\bar{x}, r^*)$. -/
theorem radiiPolynomial_existsUnique_zero_of_closedBall [CompleteSpace E]
    {G : E → F} {xBar : E} {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar) :
    ∃! x : E, x ∈ Metric.closedBall xBar rStar ∧ G x = 0 := by
  have hWithin : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivWithinAt G (DG x) (Metric.closedBall xBar rStar) x :=
    fun x hx ↦ (hG_diff x hx).hasFDerivWithinAt
  obtain ⟨x, hxMem, hxZero⟩ :=
    exists_zero_closedBall_within hrStar hA_inj hWithin hY hZ₀ hZ₂ hZ_lt hr_le le_rfl
  exact ⟨x, ⟨hxMem, hxZero⟩, fun y ⟨hyMem, hyZero⟩ ↦
    eq_of_mem_closedBall_of_eq_zero_within hrStar hA_inj hWithin hZ₀ hZ₂ hZ_lt
      hyMem hyZero hxMem hxZero⟩

/-- **Banach-Space Radii Polynomial Theorem**: in a real Banach space $E$, let $U \subseteq E$
be open with $\overline{B}(\bar{x}, r^*) \subseteq U$ ($r^* \ge 0$), let $G : E \to F$ be
Fr\'echet differentiable on $U$, let $A : F \to_L E$ be injective, and assume
$\|A G(\bar{x})\| \le Y$, $\|\mathrm{id}_E - A \circ DG(\bar{x})\| \le Z_0$,
$\|A \circ (DG(\bar{x} + \delta) - DG(\bar{x}))\| \le Z_2$ for all $\|\delta\| \le r^*$,
$Z_0 + Z_2 < 1$, and $Y / (1 - Z_0 - Z_2) \le r^*$. Then $G$ has a unique zero in
$\overline{B}(\bar{x}, r^*)$. -/
theorem radiiPolynomial_existsUnique_zero [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {G : E → F} {xBar : E} {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hBall : Metric.closedBall xBar rStar ⊆ U)
    (hG_diff : ∀ x ∈ U, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar) :
    ∃! x : E, x ∈ Metric.closedBall xBar rStar ∧ G x = 0 := by
  have hDiffBall : ∀ x ∈ Metric.closedBall xBar rStar, HasFDerivAt G (DG x) x :=
    fun x hx ↦ (hasFDerivWithinAt_of_isOpen hU (hBall hx)).mp
      (hG_diff x (hBall hx)).hasFDerivWithinAt
  exact radiiPolynomial_existsUnique_zero_of_closedBall
    hrStar hA_inj hDiffBall hY hZ₀ hZ₂ hZ_lt hr_le

/-- Sharp *a posteriori* error bound (closed-ball form): under the hypotheses of
`radiiPolynomial_existsUnique_zero_of_closedBall`, any zero $x \in \overline{B}(\bar{x}, r^*)$ of
$G$ satisfies $\|x - \bar{x}\| \le Y / (1 - Z_0 - Z_2)$. -/
theorem norm_sub_le_of_radiiPolynomial_of_closedBall [CompleteSpace E]
    {G : E → F} {xBar : E} {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar)
    {x : E} (hx_mem : x ∈ Metric.closedBall xBar rStar) (hx_zero : G x = 0) :
    ‖x - xBar‖ ≤ Y / (1 - Z₀ - Z₂) := by
  have hWithin : ∀ z ∈ Metric.closedBall xBar rStar,
      HasFDerivWithinAt G (DG z) (Metric.closedBall xBar rStar) z :=
    fun z hz ↦ (hG_diff z hz).hasFDerivWithinAt
  obtain ⟨x₀, hx₀Mem, hx₀Zero⟩ :=
    exists_zero_closedBall_within hrStar hA_inj hWithin hY hZ₀ hZ₂ hZ_lt le_rfl hr_le
  have hx₀Star : x₀ ∈ Metric.closedBall xBar rStar :=
    Metric.closedBall_subset_closedBall hr_le hx₀Mem
  have hEq : x = x₀ :=
    eq_of_mem_closedBall_of_eq_zero_within hrStar hA_inj hWithin hZ₀ hZ₂ hZ_lt
      hx_mem hx_zero hx₀Star hx₀Zero
  rw [hEq]
  simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀Mem

/-- Sharp *a posteriori* error bound: under the hypotheses of `radiiPolynomial_existsUnique_zero`,
any zero $x \in \overline{B}(\bar{x}, r^*)$ of $G$ satisfies
$\|x - \bar{x}\| \le Y / (1 - Z_0 - Z_2)$. -/
theorem norm_sub_le_of_radiiPolynomial [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {G : E → F} {xBar : E} {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hBall : Metric.closedBall xBar rStar ⊆ U)
    (hG_diff : ∀ x ∈ U, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar)
    {x : E} (hx_mem : x ∈ Metric.closedBall xBar rStar) (hx_zero : G x = 0) :
    ‖x - xBar‖ ≤ Y / (1 - Z₀ - Z₂) := by
  have hDiffBall : ∀ z ∈ Metric.closedBall xBar rStar, HasFDerivAt G (DG z) z :=
    fun z hz ↦ (hasFDerivWithinAt_of_isOpen hU (hBall hz)).mp
      (hG_diff z (hBall hz)).hasFDerivWithinAt
  exact norm_sub_le_of_radiiPolynomial_of_closedBall
    hrStar hA_inj hDiffBall hY hZ₀ hZ₂ hZ_lt hr_le hx_mem hx_zero

/-- *A posteriori* error bound across the entire closed validation interval: for any radius $r$
satisfying $Y / (1 - Z_0 - Z_2) \le r \le r^*$, the unique zero $x \in \overline{B}(\bar{x}, r^*)$
satisfies $\|x - \bar{x}\| \le r$. -/
theorem norm_sub_le_of_radiiPolynomial_of_le [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {G : E → F} {xBar : E} {rStar r : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hBall : Metric.closedBall xBar rStar ⊆ U)
    (hG_diff : ∀ x ∈ U, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_lo : Y / (1 - Z₀ - Z₂) ≤ r) (hr_hi : r ≤ rStar)
    {x : E} (hx_mem : x ∈ Metric.closedBall xBar rStar) (hx_zero : G x = 0) :
    ‖x - xBar‖ ≤ r :=
  (norm_sub_le_of_radiiPolynomial hU hrStar hA_inj hBall hG_diff hY hZ₀ hZ₂ hZ_lt
    (hr_lo.trans hr_hi) hx_mem hx_zero).trans hr_lo

/-- *A posteriori* error bound on the half-open validation interval
$\bigl(Y / (1 - Z_0 - Z_2),\, r^*\bigr]$: for every $r \in \mathrm{Ioc}(Y / (1 - Z_0 - Z_2),
r^*)$, any zero $x \in \overline{B}(\bar{x}, r^*)$ satisfies $\|x - \bar{x}\| \le r$. -/
theorem norm_sub_le_of_radiiPolynomial_of_mem_Ioc [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {G : E → F} {xBar : E} {rStar r : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hBall : Metric.closedBall xBar rStar ⊆ U)
    (hG_diff : ∀ x ∈ U, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr : r ∈ Set.Ioc (Y / (1 - Z₀ - Z₂)) rStar)
    {x : E} (hx_mem : x ∈ Metric.closedBall xBar rStar) (hx_zero : G x = 0) :
    ‖x - xBar‖ ≤ r :=
  norm_sub_le_of_radiiPolynomial_of_le hU hrStar hA_inj hBall hG_diff hY hZ₀ hZ₂ hZ_lt
    hr.1.le hr.2 hx_mem hx_zero

/-- Existence and uniqueness of a zero in every closed ball $\overline{B}(\bar{x}, r)$ with
$Y / (1 - Z_0 - Z_2) \le r \le r^*$. -/
theorem radiiPolynomial_existsUnique_zero_of_le [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {G : E → F} {xBar : E} {rStar r : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hBall : Metric.closedBall xBar rStar ⊆ U)
    (hG_diff : ∀ x ∈ U, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_lo : Y / (1 - Z₀ - Z₂) ≤ r) (hr_hi : r ≤ rStar) :
    ∃! x : E, x ∈ Metric.closedBall xBar r ∧ G x = 0 := by
  obtain ⟨x, ⟨hxStar, hxZero⟩, hxUniq⟩ := radiiPolynomial_existsUnique_zero
    hU hrStar hA_inj hBall hG_diff hY hZ₀ hZ₂ hZ_lt (hr_lo.trans hr_hi)
  have hxNorm : ‖x - xBar‖ ≤ r := norm_sub_le_of_radiiPolynomial_of_le
    hU hrStar hA_inj hBall hG_diff hY hZ₀ hZ₂ hZ_lt hr_lo hr_hi hxStar hxZero
  have hxMem : x ∈ Metric.closedBall xBar r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxNorm
  exact ⟨x, ⟨hxMem, hxZero⟩, fun y ⟨hyMem, hyZero⟩ ↦
    hxUniq y ⟨Metric.closedBall_subset_closedBall hr_hi hyMem, hyZero⟩⟩

/-- Existence and uniqueness of a zero in every closed ball $\overline{B}(\bar{x}, r)$ for
$r \in \mathrm{Ioc}(Y / (1 - Z_0 - Z_2), r^*)$. -/
theorem radiiPolynomial_existsUnique_zero_of_mem_Ioc [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {G : E → F} {xBar : E} {rStar r : ℝ} (hrStar : 0 ≤ rStar)
    {A : F →L[ℝ] E} (hA_inj : Function.Injective A) {DG : E → (E →L[ℝ] F)}
    {Y Z₀ Z₂ : ℝ}
    (hBall : Metric.closedBall xBar rStar ⊆ U)
    (hG_diff : ∀ x ∈ U, HasFDerivAt G (DG x) x)
    (hY : ‖A (G xBar)‖ ≤ Y)
    (hZ₀ : ‖ContinuousLinearMap.id ℝ E - A.comp (DG xBar)‖ ≤ Z₀)
    (hZ₂ : ∀ δ : E, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr : r ∈ Set.Ioc (Y / (1 - Z₀ - Z₂)) rStar) :
    ∃! x : E, x ∈ Metric.closedBall xBar r ∧ G x = 0 :=
  radiiPolynomial_existsUnique_zero_of_le hU hrStar hA_inj hBall hG_diff hY hZ₀ hZ₂ hZ_lt
    hr.1.le hr.2

end BanachRadiiPolynomial

/-! ### 3. Finite-Dimensional `ℓ^∞` and Matrix Specializations -/

section FiniteDimLInfty

open scoped Matrix.Norms.Operator

/-- Matrix $\ell^\infty$ operator-norm bound from maximum absolute row sums: if every row $i$ of
$M \in M_{m \times n}(\mathbb{R})$ satisfies $\sum_{j=0}^{n-1} |M_{ij}| \le C$ ($C \ge 0$),
then the induced continuous linear map on $\ell^\infty$ has operator norm at most $C$. -/
theorem linfty_opNorm_mulVec_le_of_rowSum_le {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hRow : ∀ i : Fin m, ∑ j : Fin n, |M i j| ≤ C) :
    ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)‖ ≤ C := by
  have hOp : ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)‖ = ‖M‖ := by
    rw [Matrix.linfty_opNorm_eq_opNorm M]
    rfl
  rw [hOp, Matrix.linfty_opNorm_def]
  have hSup : ((Finset.univ : Finset (Fin m)).sup fun i : Fin m ↦ ∑ j : Fin n, ‖M i j‖₊) ≤
      Real.toNNReal C := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC, NNReal.coe_sum]
    simpa [Real.norm_eq_abs] using hRow i
  calc
    (((Finset.univ : Finset (Fin m)).sup fun i : Fin m ↦ ∑ j : Fin n, ‖M i j‖₊ : ℝ≥0) : ℝ)
        ≤ (Real.toNNReal C : ℝ) := NNReal.coe_le_coe.mpr hSup
    _ = C := Real.coe_toNNReal C hC

private lemma mem_closedBall_pi_iff {n : ℕ} {x xBar : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall xBar r ↔ ∀ i : Fin n, |x i - xBar i| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm, Pi.norm_def]
  constructor
  · intro h i
    have hi : (‖(x - xBar) i‖₊ : ℝ) ≤
        ((Finset.univ : Finset (Fin n)).sup fun k : Fin n ↦ ‖(x - xBar) k‖₊ : ℝ≥0) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : Fin n ↦ ‖(x - xBar) k‖₊)
        (Finset.mem_univ i))
    simpa [Real.norm_eq_abs] using hi.trans h
  · intro h
    have hSup : ((Finset.univ : Finset (Fin n)).sup fun k : Fin n ↦ ‖(x - xBar) k‖₊) ≤
        Real.toNNReal r := by
      refine Finset.sup_le fun k _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr]
      simpa [Real.norm_eq_abs] using h k
    calc
      (((Finset.univ : Finset (Fin n)).sup fun k : Fin n ↦ ‖(x - xBar) k‖₊ : ℝ≥0) : ℝ)
          ≤ (Real.toNNReal r : ℝ) := NNReal.coe_le_coe.mpr hSup
      _ = r := Real.coe_toNNReal r hr

private lemma pi_norm_le_of_coord_abs_le {n : ℕ} {v : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i : Fin n, |v i| ≤ C) : ‖v‖ ≤ C := by
  have hv' : ∀ i : Fin n, |v i - (0 : Fin n → ℝ) i| ≤ C := by simpa using hv
  simpa [Metric.mem_closedBall, dist_eq_norm] using (mem_closedBall_pi_iff hC).mpr hv'

private lemma piInf_opNorm_bounds {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {xBar : Fin n → ℝ} {rStar : ℝ}
    (hrStar : 0 ≤ rStar)
    {A : Matrix (Fin n) (Fin n) ℝ} {DG : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Y Z₀ Z₂ : ℝ}
    (hY0 : 0 ≤ Y) (hZ0_nonneg : 0 ≤ Z₀) (hZ2_nonneg : 0 ≤ Z₂)
    (hY : ∀ i : Fin n, |(A *ᵥ G xBar) i| ≤ Y)
    (hZ₀ : ∀ i : Fin n, ∑ j : Fin n, |(1 - A * DG xBar) i j| ≤ Z₀)
    (hZ₂ : ∀ δ : Fin n → ℝ, (∀ k, |δ k| ≤ rStar) →
      ∀ i : Fin n, ∑ j : Fin n, |(A * (DG (xBar + δ) - DG xBar)) i j| ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1) :
    Function.Injective (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) ∧
    ‖(LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) (G xBar)‖ ≤ Y ∧
    ‖ContinuousLinearMap.id ℝ (Fin n → ℝ) -
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG xBar)))‖ ≤ Z₀ ∧
    (∀ δ : Fin n → ℝ, ‖δ‖ ≤ rStar →
      ‖(LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).comp
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG (xBar + δ))) -
          LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG xBar)))‖ ≤ Z₂) := by
  let Aop : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  let DGop : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    fun x ↦ LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG x))
  have hYop : ‖Aop (G xBar)‖ ≤ Y := by
    apply pi_norm_le_of_coord_abs_le hY0
    simpa [Aop] using hY
  have hZ0_eq : ContinuousLinearMap.id ℝ (Fin n → ℝ) - Aop.comp (DGop xBar) =
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - A * DG xBar)) := by
    ext v
    simp [Aop, DGop, Matrix.mulVec_mulVec]
  have hZ0op : ‖ContinuousLinearMap.id ℝ (Fin n → ℝ) - Aop.comp (DGop xBar)‖ ≤ Z₀ := by
    rw [hZ0_eq]
    exact linfty_opNorm_mulVec_le_of_rowSum_le (1 - A * DG xBar) hZ0_nonneg hZ₀
  have hZ2op : ∀ δ : Fin n → ℝ, ‖δ‖ ≤ rStar →
      ‖Aop.comp (DGop (xBar + δ) - DGop xBar)‖ ≤ Z₂ := fun δ hδ ↦ by
    have hδ_coord : ∀ k : Fin n, |δ k| ≤ rStar := by
      have hmem : δ ∈ Metric.closedBall (0 : Fin n → ℝ) rStar := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hδ
      simpa using (mem_closedBall_pi_iff hrStar).mp hmem
    have hEq : Aop.comp (DGop (xBar + δ) - DGop xBar) =
        LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (A * (DG (xBar + δ) - DG xBar))) := by
      ext v
      simp [Aop, DGop, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hEq]
    exact linfty_opNorm_mulVec_le_of_rowSum_le (A * (DG (xBar + δ) - DG xBar)) hZ2_nonneg
      (hZ₂ δ hδ_coord)
  have hZ0_lt : ‖ContinuousLinearMap.id ℝ (Fin n → ℝ) - Aop.comp (DGop xBar)‖ < 1 :=
    lt_of_le_of_lt (hZ0op.trans (le_add_of_nonneg_right hZ2_nonneg)) hZ_lt
  exact ⟨injective_of_finiteDimensional_of_opNorm_id_sub_lt_one hZ0_lt, hYop, hZ0op, hZ2op⟩

/-- **Finite-Dimensional $\ell^\infty$ Radii Polynomial Theorem**: for a differentiable map
$G : \mathbb{R}^n \to \mathbb{R}^n$ with Jacobian matrix $DG(x)$ on the $\ell^\infty$-box
$\max_i |x_i - \bar{x}_i| \le r^*$ and an approximate inverse matrix $A \in M_n(\mathbb{R})$
satisfying $|(A G(\bar{x}))_i| \le Y$, $\sum_j |(I - A\, DG(\bar{x}))_{ij}| \le Z_0$,
$\sum_j |(A (DG(\bar{x} + \delta) - DG(\bar{x})))_{ij}| \le Z_2$ whenever
$\max_k |\delta_k| \le r^*$, $Z_0 + Z_2 < 1$, and $Y / (1 - Z_0 - Z_2) \le r^*$, $A$ is
automatically invertible and $G$ has a unique zero in the box. -/
theorem radiiPolynomial_piInf {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {xBar : Fin n → ℝ} {rStar : ℝ}
    (hrStar : 0 ≤ rStar)
    {A : Matrix (Fin n) (Fin n) ℝ} {DG : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Y Z₀ Z₂ : ℝ}
    (hY0 : 0 ≤ Y) (hZ0_nonneg : 0 ≤ Z₀) (hZ2_nonneg : 0 ≤ Z₂)
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG x))) x)
    (hY : ∀ i : Fin n, |(A *ᵥ G xBar) i| ≤ Y)
    (hZ₀ : ∀ i : Fin n, ∑ j : Fin n, |(1 - A * DG xBar) i j| ≤ Z₀)
    (hZ₂ : ∀ δ : Fin n → ℝ, (∀ k, |δ k| ≤ rStar) →
      ∀ i : Fin n, ∑ j : Fin n, |(A * (DG (xBar + δ) - DG xBar)) i j| ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar) :
    ∃! x : Fin n → ℝ, (∀ i : Fin n, |x i - xBar i| ≤ rStar) ∧ G x = 0 := by
  obtain ⟨hA_inj, hYop, hZ0op, hZ2op⟩ :=
    piInf_opNorm_bounds hrStar hY0 hZ0_nonneg hZ2_nonneg hY hZ₀ hZ₂ hZ_lt
  have hUniq := radiiPolynomial_existsUnique_zero_of_closedBall
    hrStar hA_inj hG_diff hYop hZ0op hZ2op hZ_lt hr_le
  simpa only [mem_closedBall_pi_iff hrStar] using hUniq

/-- Componentwise *a posteriori* error bound on `Fin n → ℝ`: under the hypotheses of
`radiiPolynomial_piInf`, any zero $x$ in the $\ell^\infty$-box around $\bar{x}$ satisfies
$|x_i - \bar{x}_i| \le Y / (1 - Z_0 - Z_2)$ for every coordinate $i$. -/
theorem norm_sub_le_of_radiiPolynomial_piInf {n : ℕ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {xBar : Fin n → ℝ} {rStar : ℝ}
    (hrStar : 0 ≤ rStar)
    {A : Matrix (Fin n) (Fin n) ℝ} {DG : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Y Z₀ Z₂ : ℝ}
    (hY0 : 0 ≤ Y) (hZ0_nonneg : 0 ≤ Z₀) (hZ2_nonneg : 0 ≤ Z₂)
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG x))) x)
    (hY : ∀ i : Fin n, |(A *ᵥ G xBar) i| ≤ Y)
    (hZ₀ : ∀ i : Fin n, ∑ j : Fin n, |(1 - A * DG xBar) i j| ≤ Z₀)
    (hZ₂ : ∀ δ : Fin n → ℝ, (∀ k, |δ k| ≤ rStar) →
      ∀ i : Fin n, ∑ j : Fin n, |(A * (DG (xBar + δ) - DG xBar)) i j| ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar)
    {x : Fin n → ℝ} (hx_mem : ∀ i : Fin n, |x i - xBar i| ≤ rStar) (hx_zero : G x = 0) :
    ∀ i : Fin n, |x i - xBar i| ≤ Y / (1 - Z₀ - Z₂) := by
  obtain ⟨hA_inj, hYop, hZ0op, hZ2op⟩ :=
    piInf_opNorm_bounds hrStar hY0 hZ0_nonneg hZ2_nonneg hY hZ₀ hZ₂ hZ_lt
  have hNorm := norm_sub_le_of_radiiPolynomial_of_closedBall
    hrStar hA_inj hG_diff hYop hZ0op hZ2op hZ_lt hr_le
    ((mem_closedBall_pi_iff hrStar).mpr hx_mem) hx_zero
  have hRatio_nn : 0 ≤ Y / (1 - Z₀ - Z₂) := div_nonneg hY0 (by linarith)
  exact (mem_closedBall_pi_iff hRatio_nn).mp
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hNorm)

/-- Continuous linear map on `PiLp ⊤` induced by left multiplication by an $m \times n$ real
matrix $M$ via `PiLp.continuousLinearEquiv ⊤ ℝ`. -/
noncomputable def piLpTopMulVecCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    PiLp ⊤ (fun _ : Fin n ↦ ℝ) →L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ) :=
  (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).comp
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap)

/-- Unfolding lemma for `piLpTopMulVecCLM`. -/
lemma piLpTopMulVecCLM_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    piLpTopMulVecCLM M =
      (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).comp
          (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap) :=
  rfl

/-- Pointwise evaluation formula for `piLpTopMulVecCLM`. -/
@[simp, grind =]
lemma piLpTopMulVecCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    piLpTopMulVecCLM M x = WithLp.toLp ⊤ (M *ᵥ x.ofLp) :=
  rfl

private lemma piLpTop_dist_symm_eq {n : ℕ}
    (v : Fin n → ℝ) (xBar : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    dist ((PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)).symm v) xBar =
      dist v (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ) xBar) := by
  let e := PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)
  have hSub : e.symm v - xBar = e.symm (v - e xBar) := by
    rw [map_sub, e.symm_apply_apply]
  rw [dist_eq_norm, dist_eq_norm, hSub]
  exact PiLp.norm_toLp (v - e xBar)

private lemma piLpTop_transferred_bounds {n : ℕ}
    {G : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    {xBar : PiLp ⊤ (fun _ : Fin n ↦ ℝ)} {rStar : ℝ} (hrStar : 0 ≤ rStar)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {DG : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Y Z₀ Z₂ : ℝ}
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivAt G (piLpTopMulVecCLM (DG x)) x)
    (hY : ∀ i : Fin n, |(A *ᵥ (G xBar).ofLp) i| ≤ Y)
    (hZ₀ : ∀ i : Fin n, ∑ j : Fin n, |(1 - A * DG xBar) i j| ≤ Z₀)
    (hZ₂ : ∀ δ : PiLp ⊤ (fun _ : Fin n ↦ ℝ), ‖δ‖ ≤ rStar →
      ∀ i : Fin n, ∑ j : Fin n, |(A * (DG (xBar + δ) - DG xBar)) i j| ≤ Z₂) :
    let e := PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)
    let G' : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ e (G (e.symm v))
    let DG' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun v ↦ DG (e.symm v)
    (∀ v ∈ Metric.closedBall (e xBar) rStar,
      HasFDerivAt G' (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG' v))) v) ∧
    (∀ i : Fin n, |(A *ᵥ G' (e xBar)) i| ≤ Y) ∧
    (∀ i : Fin n, ∑ j : Fin n, |(1 - A * DG' (e xBar)) i j| ≤ Z₀) ∧
    (∀ δ : Fin n → ℝ, (∀ k, |δ k| ≤ rStar) → ∀ i : Fin n,
      ∑ j : Fin n, |(A * (DG' (e xBar + δ) - DG' (e xBar))) i j| ≤ Z₂) := by
  intro e G' DG'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : e.symm v ∈ Metric.closedBall xBar rStar := by
      rw [Metric.mem_closedBall, piLpTop_dist_symm_eq]
      exact hv
    have hComp : HasFDerivAt G'
        (e.toContinuousLinearMap.comp
          ((piLpTopMulVecCLM (DG (e.symm v))).comp e.symm.toContinuousLinearMap)) v :=
      e.hasFDerivAt.comp v ((hG_diff (e.symm v) hv').comp v e.symm.hasFDerivAt)
    have hLin : e.toContinuousLinearMap.comp
          ((piLpTopMulVecCLM (DG (e.symm v))).comp e.symm.toContinuousLinearMap) =
        LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG' v)) := by
      ext w
      simp [e, DG', piLpTopMulVecCLM_apply]
    rwa [hLin] at hComp
  · have hEq : G' (e xBar) = (G xBar).ofLp := by
      dsimp [G']
      rw [e.symm_apply_apply]
      rfl
    simpa [hEq] using hY
  · have hEq : DG' (e xBar) = DG xBar := by
      dsimp [DG']
      rw [e.symm_apply_apply]
    simpa [hEq] using hZ₀
  · intro δ hδ i
    have hδ_norm : ‖e.symm δ‖ ≤ rStar := by
      have hNorm : ‖δ‖ ≤ rStar := pi_norm_le_of_coord_abs_le hrStar hδ
      simpa [e] using hNorm
    have hEq1 : DG' (e xBar + δ) = DG (xBar + e.symm δ) := by
      dsimp [DG']
      rw [map_add, e.symm_apply_apply]
    have hEq2 : DG' (e xBar) = DG xBar := by
      dsimp [DG']
      rw [e.symm_apply_apply]
    rw [hEq1, hEq2]
    exact hZ₂ (e.symm δ) hδ_norm i

/-- **Radii Polynomial Theorem on `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`**: isometric transfer of
`radiiPolynomial_piInf` along `PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)`. -/
theorem radiiPolynomial_piLpTop {n : ℕ}
    {G : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    {xBar : PiLp ⊤ (fun _ : Fin n ↦ ℝ)} {rStar : ℝ}
    (hrStar : 0 ≤ rStar)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {DG : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Y Z₀ Z₂ : ℝ}
    (hY0 : 0 ≤ Y) (hZ0_nonneg : 0 ≤ Z₀) (hZ2_nonneg : 0 ≤ Z₂)
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivAt G (piLpTopMulVecCLM (DG x)) x)
    (hY : ∀ i : Fin n, |(A *ᵥ (G xBar).ofLp) i| ≤ Y)
    (hZ₀ : ∀ i : Fin n, ∑ j : Fin n, |(1 - A * DG xBar) i j| ≤ Z₀)
    (hZ₂ : ∀ δ : PiLp ⊤ (fun _ : Fin n ↦ ℝ), ‖δ‖ ≤ rStar →
      ∀ i : Fin n, ∑ j : Fin n, |(A * (DG (xBar + δ) - DG xBar)) i j| ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar) :
    ∃! x : PiLp ⊤ (fun _ : Fin n ↦ ℝ), x ∈ Metric.closedBall xBar rStar ∧ G x = 0 := by
  let e := PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)
  let G' : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ e (G (e.symm v))
  obtain ⟨hDiff', hY', hZ₀', hZ₂'⟩ :=
    piLpTop_transferred_bounds hrStar hG_diff hY hZ₀ hZ₂
  obtain ⟨v, ⟨hvMem, hvZero⟩, hvUniq⟩ :=
    radiiPolynomial_piInf hrStar hY0 hZ0_nonneg hZ2_nonneg hDiff' hY' hZ₀' hZ₂' hZ_lt hr_le
  refine ⟨e.symm v, ⟨?_, ?_⟩, fun y ⟨hyMem, hyZero⟩ ↦ ?_⟩
  · have hvBall : v ∈ Metric.closedBall (e xBar) rStar := (mem_closedBall_pi_iff hrStar).mpr hvMem
    rw [Metric.mem_closedBall, piLpTop_dist_symm_eq]
    exact hvBall
  · have hEq : G' v = 0 := hvZero
    dsimp [G'] at hEq
    exact e.injective (by simpa using hEq)
  · have hyBall : e y ∈ Metric.closedBall (e xBar) rStar := by
      have hDist : dist (e y) (e xBar) = dist y xBar := by
        simpa [e, e.symm_apply_apply] using (piLpTop_dist_symm_eq (e y) xBar).symm
      simpa [Metric.mem_closedBall, hDist] using hyMem
    have hyMem' : ∀ i : Fin n, |(e y) i - (e xBar) i| ≤ rStar :=
      (mem_closedBall_pi_iff hrStar).mp hyBall
    have hyZero' : G' (e y) = 0 := by
      dsimp [G']
      rw [e.symm_apply_apply, hyZero, map_zero]
    have hyEq : e y = v := hvUniq (e y) ⟨hyMem', hyZero'⟩
    calc
      y = e.symm (e y) := (e.symm_apply_apply y).symm
      _ = e.symm v := congrArg e.symm hyEq

/-- *A posteriori* norm error bound on `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`: under the hypotheses of
`radiiPolynomial_piLpTop`, any zero $x \in \overline{B}(\bar{x}, r^*)$ of $G$ satisfies
$\|x - \bar{x}\| \le Y / (1 - Z_0 - Z_2)$. -/
theorem norm_sub_le_of_radiiPolynomial_piLpTop {n : ℕ}
    {G : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → PiLp ⊤ (fun _ : Fin n ↦ ℝ)}
    {xBar : PiLp ⊤ (fun _ : Fin n ↦ ℝ)} {rStar : ℝ}
    (hrStar : 0 ≤ rStar)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {DG : PiLp ⊤ (fun _ : Fin n ↦ ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Y Z₀ Z₂ : ℝ}
    (hY0 : 0 ≤ Y) (hZ0_nonneg : 0 ≤ Z₀) (hZ2_nonneg : 0 ≤ Z₂)
    (hG_diff : ∀ x ∈ Metric.closedBall xBar rStar,
      HasFDerivAt G (piLpTopMulVecCLM (DG x)) x)
    (hY : ∀ i : Fin n, |(A *ᵥ (G xBar).ofLp) i| ≤ Y)
    (hZ₀ : ∀ i : Fin n, ∑ j : Fin n, |(1 - A * DG xBar) i j| ≤ Z₀)
    (hZ₂ : ∀ δ : PiLp ⊤ (fun _ : Fin n ↦ ℝ), ‖δ‖ ≤ rStar →
      ∀ i : Fin n, ∑ j : Fin n, |(A * (DG (xBar + δ) - DG xBar)) i j| ≤ Z₂)
    (hZ_lt : Z₀ + Z₂ < 1)
    (hr_le : Y / (1 - Z₀ - Z₂) ≤ rStar)
    {x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)} (hx_mem : x ∈ Metric.closedBall xBar rStar)
    (hx_zero : G x = 0) :
    ‖x - xBar‖ ≤ Y / (1 - Z₀ - Z₂) := by
  let e := PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)
  let G' : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ e (G (e.symm v))
  obtain ⟨hDiff', hY', hZ₀', hZ₂'⟩ :=
    piLpTop_transferred_bounds hrStar hG_diff hY hZ₀ hZ₂
  have hxBall : e x ∈ Metric.closedBall (e xBar) rStar := by
    have hDist : dist (e x) (e xBar) = dist x xBar := by
      simpa [e, e.symm_apply_apply] using (piLpTop_dist_symm_eq (e x) xBar).symm
    simpa [Metric.mem_closedBall, hDist] using hx_mem
  have hxZero' : G' (e x) = 0 := by
    dsimp [G']
    rw [e.symm_apply_apply, hx_zero, map_zero]
  have hCoord := norm_sub_le_of_radiiPolynomial_piInf hrStar hY0 hZ0_nonneg hZ2_nonneg hDiff'
    hY' hZ₀' hZ₂' hZ_lt hr_le ((mem_closedBall_pi_iff hrStar).mp hxBall) hxZero'
  have hRatio_nn : 0 ≤ Y / (1 - Z₀ - Z₂) := div_nonneg hY0 (by linarith)
  have hPi : ‖e x - e xBar‖ ≤ Y / (1 - Z₀ - Z₂) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (mem_closedBall_pi_iff hRatio_nn).mpr hCoord
  have hIso : ‖e x - e xBar‖ = ‖x - xBar‖ := by
    simpa [e, e.symm_apply_apply, dist_eq_norm] using (piLpTop_dist_symm_eq (e x) xBar).symm
  rwa [hIso] at hPi

end FiniteDimLInfty

/-! ### 4. Planar Nonlinear Witness and Hypothesis-Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Planar Nonlinear Radii-Polynomial Witness**: on `Fin 2 → ℝ`, the quadratic system
$G(x_0, x_1) = (x_0^2 - 2,\, x_1^2 - 3)$ near $\bar{x} = (1414/1000,\, 1732/1000)$ with
diagonal rational approximate inverse $A = \mathrm{diag}(3536/10000,\, 2887/10000)$,
$Y = 1/4000$, $Z_0 = 1/10000$, $Z_2 = 1/1000$, and $r^* = 1/1000$ satisfies
`radiiPolynomial_piInf`, certifying the unique root $(\sqrt{2}, \sqrt{3})$ in the box
$\max_i |x_i - \bar{x}_i| \le 1/1000$ together with the sharp error bound
$|x_i - \bar{x}_i| \le (1/4000) / (1 - 1/10000 - 1/1000)$. -/
theorem exists_planar_radiiPolynomial_witness :
    let xBar : Fin 2 → ℝ := fun i ↦ if i = 0 then 1414 / 1000 else 1732 / 1000
    (∃! x : Fin 2 → ℝ,
      (∀ i : Fin 2, |x i - xBar i| ≤ 1 / 1000) ∧
        x 0 = Real.sqrt 2 ∧ x 1 = Real.sqrt 3) ∧
    (∀ x : Fin 2 → ℝ,
      (∀ i : Fin 2, |x i - xBar i| ≤ 1 / 1000) →
      x 0 ^ 2 - 2 = 0 → x 1 ^ 2 - 3 = 0 →
      ∀ i : Fin 2, |x i - xBar i| ≤ (1 / 4000) / (1 - 1 / 10000 - 1 / 1000)) := by
  intro xBar
  let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x i ↦ x i ^ 2 - (if i = 0 then 2 else 3)
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then (if i = 0 then 3536 / 10000 else 2887 / 10000) else 0
  let DG : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ Matrix.of fun i j ↦
    if i = j then 2 * x i else 0
  have hG_diff : ∀ x ∈ Metric.closedBall xBar (1 / 1000),
      HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG x))) x :=
    fun x _ ↦ by
      let proj : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) := fun i ↦ ContinuousLinearMap.proj i
      have hPi : HasFDerivAt G
          (ContinuousLinearMap.pi fun i : Fin 2 ↦ (2 • x i ^ (2 - 1)) • proj i) x :=
        hasFDerivAt_pi.mpr fun i ↦ ((proj i).hasFDerivAt.pow 2).sub_const _
      have hEq : (ContinuousLinearMap.pi fun i : Fin 2 ↦ (2 • x i ^ (2 - 1)) • proj i) =
          LinearMap.toContinuousLinearMap (Matrix.mulVecLin (DG x)) := by
        ext v i
        fin_cases i <;>
          simp [proj, DG, Matrix.mulVec, dotProduct]
      rwa [hEq] at hPi
  have hY : ∀ i : Fin 2, |(A *ᵥ G xBar) i| ≤ 1 / 4000 := fun i ↦ by
    fin_cases i <;>
      simp [A, G, xBar, Matrix.mulVec, dotProduct] <;>
      norm_num
  have hZ₀ : ∀ i : Fin 2, ∑ j : Fin 2, |(1 - A * DG xBar) i j| ≤ 1 / 10000 := fun i ↦ by
    fin_cases i <;>
      simp [A, DG, xBar, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hZ₂ : ∀ δ : Fin 2 → ℝ, (∀ k, |δ k| ≤ 1 / 1000) →
      ∀ i : Fin 2, ∑ j : Fin 2, |(A * (DG (xBar + δ) - DG xBar)) i j| ≤ 1 / 1000 := by
    intro δ hδ i
    have h0 : |δ 0| ≤ 1 / 1000 := hδ 0
    have h1 : |δ 1| ≤ 1 / 1000 := hδ 1
    fin_cases i
    · suffices hBound : |(3536 / 10000 : ℝ) * (2 * (xBar 0 + δ 0) - 2 * xBar 0)| ≤ 1 / 1000 by
        simpa [A, DG, Matrix.mul_apply, Fin.sum_univ_two] using hBound
      have hEq : (3536 / 10000 : ℝ) * (2 * (xBar 0 + δ 0) - 2 * xBar 0) =
          (7072 / 10000 : ℝ) * δ 0 := by ring
      rw [hEq, abs_mul, abs_of_nonneg (by norm_num)]
      linarith
    · suffices hBound : |(2887 / 10000 : ℝ) * (2 * (xBar 1 + δ 1) - 2 * xBar 1)| ≤ 1 / 1000 by
        simpa [A, DG, Matrix.mul_apply, Fin.sum_univ_two] using hBound
      have hEq : (2887 / 10000 : ℝ) * (2 * (xBar 1 + δ 1) - 2 * xBar 1) =
          (5774 / 10000 : ℝ) * δ 1 := by ring
      rw [hEq, abs_mul, abs_of_nonneg (by norm_num)]
      linarith
  have hZ_lt : (1 / 10000 : ℝ) + 1 / 1000 < 1 := by norm_num
  have hr_le : (1 / 4000 : ℝ) / (1 - 1 / 10000 - 1 / 1000) ≤ 1 / 1000 := by norm_num
  obtain ⟨x, ⟨hxMem, hxZero⟩, hxUniq⟩ := radiiPolynomial_piInf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hG_diff hY hZ₀ hZ₂ hZ_lt hr_le
  have hG_iff : ∀ y : Fin 2 → ℝ, G y = 0 ↔ y 0 ^ 2 - 2 = 0 ∧ y 1 ^ 2 - 3 = 0 := fun y ↦ by
    simp only [funext_iff, Fin.forall_fin_two, G]
    simp
  have hRoot_iff : ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, |y i - xBar i| ≤ 1 / 1000) →
      (G y = 0 ↔ y 0 = Real.sqrt 2 ∧ y 1 = Real.sqrt 3) := fun y hy ↦ by
    rw [hG_iff]
    constructor
    · rintro ⟨hy0, hy1⟩
      have hy0_nn : 0 ≤ y 0 := by
        have h := (abs_le.mp (hy 0)).1
        have hx0 : xBar 0 = 1414 / 1000 := rfl
        linarith
      have hy1_nn : 0 ≤ y 1 := by
        have h := (abs_le.mp (hy 1)).1
        have hx1 : xBar 1 = 1732 / 1000 := by simp [xBar]
        linarith
      refine ⟨?_, ?_⟩
      · rw [← Real.sqrt_sq hy0_nn]
        have hsq : y 0 ^ 2 = 2 := by linarith
        rw [hsq]
      · rw [← Real.sqrt_sq hy1_nn]
        have hsq : y 1 ^ 2 = 3 := by linarith
        rw [hsq]
    · rintro ⟨hy0, hy1⟩
      rw [hy0, hy1]
      norm_num
  refine ⟨⟨x, ⟨hxMem, (hRoot_iff x hxMem).mp hxZero⟩, fun y ⟨hyMem, hySqrt⟩ ↦
    hxUniq y ⟨hyMem, (hRoot_iff y hyMem).mpr hySqrt⟩⟩, ?_⟩
  intro y hyMem hy0 hy1
  exact norm_sub_le_of_radiiPolynomial_piInf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hG_diff hY hZ₀ hZ₂ hZ_lt hr_le hyMem ((hG_iff y).mpr ⟨hy0, hy1⟩)

/-- **Sharpness of Closed-Ball Inclusion in the Open Domain**: on $\mathbb{R}$ with
$U = (-1, 1)$, $G(x) = x - 2$, $\bar{x} = 0$, $A = \mathrm{id}$, $Y = 2$, $Z_0 = Z_2 = 0$, and
$r^* = 3$, every hypothesis of `radiiPolynomial_existsUnique_zero` holds except
$\overline{B}(0, 3) \subseteq (-1, 1)$, and $G$ has no zero in $U$. -/
theorem radiiPolynomial_openDomain_sharpness :
    ∃ (U : Set ℝ) (G : ℝ → ℝ) (DG : ℝ → (ℝ →L[ℝ] ℝ)) (A : ℝ →L[ℝ] ℝ)
      (xBar rStar Y Z₀ Z₂ : ℝ),
      IsOpen U ∧ 0 ≤ rStar ∧ Function.Injective A ∧
      (∀ x ∈ U, HasFDerivAt G (DG x) x) ∧
      ‖A (G xBar)‖ ≤ Y ∧
      ‖ContinuousLinearMap.id ℝ ℝ - A.comp (DG xBar)‖ ≤ Z₀ ∧
      (∀ δ : ℝ, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂) ∧
      Z₀ + Z₂ < 1 ∧
      Y / (1 - Z₀ - Z₂) ≤ rStar ∧
      ¬ (Metric.closedBall xBar rStar ⊆ U) ∧
      ¬ ∃ x ∈ U, G x = 0 := by
  refine ⟨Set.Ioo (-1) 1, fun x ↦ x - 2, fun _ ↦ ContinuousLinearMap.id ℝ ℝ,
    ContinuousLinearMap.id ℝ ℝ, 0, 3, 2, 0, 0, isOpen_Ioo, by norm_num,
    Function.injective_id, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro x _
    simpa using (hasFDerivAt_id x).sub_const (2 : ℝ)
  · simp
  · simp
  · intro δ _
    simp
  · intro hSub
    have h3 : (3 : ℝ) ∈ Metric.closedBall (0 : ℝ) 3 := by
      simp [Metric.mem_closedBall]
    have hIoo := hSub h3
    norm_num at hIoo
  · rintro ⟨x, hxU, hx0⟩
    have hx2 : x = 2 := sub_eq_zero.mp hx0
    rw [hx2] at hxU
    norm_num at hxU

/-- **Sharpness of the Strict Contraction Condition $Z_0 + Z_2 < 1$**: on $\mathbb{R}$ with
$G(x) = x^2 + 1/100$, $\bar{x} = 1/2$, $A = \mathrm{id}$, $Y = 26/100$, $Z_0 = 0$, $Z_2 = 1$,
and $r^* = 1/2$, every norm and differentiability bound of `radiiPolynomial_existsUnique_zero`
holds while $Z_0 + Z_2 = 1$ (failing $Z_0 + Z_2 < 1$), and $G$ has no zero in
$\overline{B}(\bar{x}, r^*)$. -/
theorem radiiPolynomial_contraction_sharpness :
    ∃ (G : ℝ → ℝ) (DG : ℝ → (ℝ →L[ℝ] ℝ)) (A : ℝ →L[ℝ] ℝ)
      (xBar rStar Y Z₀ Z₂ : ℝ),
      0 ≤ rStar ∧ Function.Injective A ∧
      (∀ x ∈ Metric.closedBall xBar rStar, HasFDerivAt G (DG x) x) ∧
      ‖A (G xBar)‖ ≤ Y ∧
      ‖ContinuousLinearMap.id ℝ ℝ - A.comp (DG xBar)‖ ≤ Z₀ ∧
      (∀ δ : ℝ, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂) ∧
      Z₀ + Z₂ = 1 ∧
      ¬ ∃ x ∈ Metric.closedBall xBar rStar, G x = 0 := by
  let G : ℝ → ℝ := fun x ↦ x ^ 2 + 1 / 100
  let DG : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨G, DG, ContinuousLinearMap.id ℝ ℝ, 1 / 2, 1 / 2, 26 / 100, 0, 1,
    by norm_num, Function.injective_id, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · intro x _
    have hd : HasDerivAt G (2 * x) x := by
      simpa [G] using (hasDerivAt_pow 2 x).add_const (1 / 100 : ℝ)
    convert hd.hasFDerivAt using 1
    ext
    simp [DG]
  · simp only [G, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
    norm_num
  · have hEq : ContinuousLinearMap.id ℝ ℝ -
        (ContinuousLinearMap.id ℝ ℝ).comp (DG (1 / 2)) = 0 := by
      ext
      simp [DG]
    rw [hEq, norm_zero]
  · intro δ hδ
    have hEq : (ContinuousLinearMap.id ℝ ℝ).comp (DG (1 / 2 + δ) - DG (1 / 2)) =
        (2 * δ) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [DG]
      ring
    rw [hEq, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num)]
    have hδ' : |δ| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hδ
    linarith
  · rintro ⟨x, _, hx⟩
    have hx' : x ^ 2 + 1 / 100 = 0 := hx
    nlinarith [sq_nonneg x]

/-- **Sharpness of Injectivity of $A$ in Banach Spaces**: taking $E = \mathbb{R}$,
$F = \mathbb{R} \times \mathbb{R}$, $A(y_1, y_2) = y_1$ (which is surjective with right inverse
$DG(\bar{x})$ so $\|\mathrm{id}_{\mathbb{R}} - A \circ DG(\bar{x})\| = 0$, yet not injective),
$G(x) = (x, 1)$, $\bar{x} = 0$, $Y = Z_0 = Z_2 = 0$, and $r^* = 1$, every hypothesis of
`radiiPolynomial_existsUnique_zero` holds except `Function.Injective A`, and $G$ has no zero. -/
theorem radiiPolynomial_injectivity_sharpness :
    ∃ (G : ℝ → ℝ × ℝ) (DG : ℝ → (ℝ →L[ℝ] ℝ × ℝ)) (A : (ℝ × ℝ) →L[ℝ] ℝ)
      (xBar rStar Y Z₀ Z₂ : ℝ),
      0 ≤ rStar ∧
      (∀ x ∈ Metric.closedBall xBar rStar, HasFDerivAt G (DG x) x) ∧
      ‖A (G xBar)‖ ≤ Y ∧
      ‖ContinuousLinearMap.id ℝ ℝ - A.comp (DG xBar)‖ ≤ Z₀ ∧
      (∀ δ : ℝ, ‖δ‖ ≤ rStar → ‖A.comp (DG (xBar + δ) - DG xBar)‖ ≤ Z₂) ∧
      Z₀ + Z₂ < 1 ∧
      Y / (1 - Z₀ - Z₂) ≤ rStar ∧
      ¬ Function.Injective A ∧
      ¬ ∃ x : ℝ, G x = 0 := by
  let G : ℝ → ℝ × ℝ := fun x ↦ (x, 1)
  let DG : ℝ → (ℝ →L[ℝ] ℝ × ℝ) := fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).prod 0
  let A : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨G, DG, A, 0, 1, 0, 0, 0, by norm_num, ?_, ?_, ?_, ?_, by norm_num, by norm_num,
    ?_, ?_⟩
  · intro x _
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const (1 : ℝ) x)
  · simp [G, A]
  · have hEq : ContinuousLinearMap.id ℝ ℝ - A.comp (DG 0) = 0 := by
      ext
      simp [A, DG]
    rw [hEq, norm_zero]
  · intro δ _
    simp [DG]
  · intro hInj
    have hEq : A (0, 0) = A (0, 1) := by simp [A]
    have hPair : ((0 : ℝ), (0 : ℝ)) = (0, 1) := hInj hEq
    have hSnd : (0 : ℝ) = 1 := congrArg Prod.snd hPair
    norm_num at hSnd
  · rintro ⟨x, hx⟩
    have hSnd : (1 : ℝ) = 0 := congrArg Prod.snd hx
    norm_num at hSnd

end WitnessesAndSharpness

end NumericalAnalysis.NonlinearEquations
