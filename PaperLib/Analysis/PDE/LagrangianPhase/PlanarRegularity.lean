/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LagrangianPhase.Basic

import PaperLib.Analysis.PDE.LagrangianPhase.DirichletInterfaces
import PaperLib.Analysis.PDE.LagrangianPhase.Regularity
import PaperLib.Analysis.PolyhedralSteklovRegularity.DivergenceRegularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Instances.Matrix

/-!
# Planar Nirenberg $C^{2,\gamma}$ Interior Regularity for the Lagrangian Phase Equation

Proves Nirenberg's two-dimensional interior $C^{2,\gamma}$ regularity theorem for classical
solutions of `lagrangianPhase (coordHessianMatrix u x) = ψ x` on balls in `ℝ²`, and combines it
with the `n = 0`, `n = 1`, and critical Evans–Krylov (`n ≥ 3`) estimates to establish
scale-invariant critical interior $C^{2,\gamma}$ regularity across all dimensions `n : ℕ`:

1. **Test-function characterization of divergence-rhs weak equations**
   (`forall_energyFormH1_eq_neg_setIntegral_inner_of_testFunction`) and **curl-free mixed-partial
   integration by parts** (`integral_lineDeriv_fderiv_comm_of_contDiffOn_two`).
2. **Nirenberg's 2D curl-free divergence reduction**
   (`exists_planar_lagrangianPhase_c2Holder_bound`): differentiating
   `lagrangianPhase (coordHessianMatrix U y) = Ψ y` in direction `e_k` (`k ∈ Fin 2`) produces a
   non-divergence planar elliptic equation `a₀₀ ∂₀ w₀ + 2 a₀₁ ∂₁ w₀ + a₁₁ ∂₁ w₁ = ∂_k Ψ` for the
   curl-free gradient `(w₀, w₁) = (∂₀ ∂_k U, ∂₁ ∂_k U)` (`∂₁ w₀ = ∂₀ w₁`). Dividing by `a₁₁ ≥ λ₀`
   (resp. `a₀₀ ≥ λ₀`) and exchanging `∂₁ w₀ = ∂₀ w₁` via integration by parts converts the equation
   into divergence form `-div(B₀ ∇w₀) = div(-(∂_k Ψ / a₁₁) e₀)` (resp. for `w₁`), where De Giorgi's
   interior $C^{0,\alpha}$ theorem (`exists_holderOnWith_preciseRepresentative_of_divergence_memLp`
   at exponent `q = 4 > 2`) yields scale-invariant interior $C^{2,\gamma}$ bounds without concavity
   or sign restrictions on `ψ`.
3. **Critical interior $C^{2,\gamma}$ regularity across all dimensions**
   (`exists_critical_lagrangianPhase_c2Holder_bound`): combines `n = 0` subsingleton triviality,
   `n = 1` (`critical_c2Holder_dim_one`), `n = 2` (`exists_planar_lagrangianPhase_c2Holder_bound`),
   and `n ≥ 3` (`critical_c2Holder_of_three_le`).

## Main declarations

- `PaperLib.PDE.exists_planar_lagrangianPhase_c2Holder_bound`
- `PaperLib.PDE.exists_critical_lagrangianPhase_c2Holder_bound`

## References

- L. Nirenberg, *On nonlinear elliptic partial differential equations and Hölder continuity*,
  Comm. Pure Appl. Math. **6** (1953), 103–156, `doi:10.1002/cpa.3160060105`.
- D. Wang and Y. Yuan, *Hessian estimates for special Lagrangian equations with critical and
  supercritical phases in general dimensions*, Amer. J. Math. **136** (2014), 481–499,
  `doi:10.1353/ajm.2014.0009`.
- L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloq. Publ. **43**, Amer.
  Math. Soc., 1995, `doi:10.1090/coll/043`.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE
open PaperLib.Analysis.PDE.LagrangianPhase
open Filter InnerProductSpace Matrix _root_.MeasureTheory TauCeti.MeasureTheory Metric Set
open TopologicalSpace
open TauCeti (HasWeakFDerivOn W1p W1p0 gradientTestFunctionLp_apply_ae
  hasWeakFDerivOn_of_differentiableOn w1p0Submodule_subset_of_isClosed)
open TauCeti.PDE (UniformlyEllipticOn energyFormH1 energyFormH1L energyFormH1L_apply
  energyFormH1_zero_zero_eq_setIntegral
  exists_holderOnWith_preciseRepresentative_of_divergence_memLp matrixBilinearForm
  matrixBilinearForm_apply memLp_energyIntegrand_of_bounds)
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal
open scoped RealInnerProductSpace Topology

/-! ### 1. Test-Function Density for Divergence Forcing and Curl-Free Integration by Parts -/

section WeakDivergenceHelpers

private lemma forall_energyFormH1_eq_neg_setIntegral_inner_of_testFunction
    {ι : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {Lam : ℝ} (hLam : 0 ≤ Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hupper : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ∀ η ξ : EuclideanSpace ℝ ι, |η ⬝ᵥ (a x *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F 2 (volume.restrict Omega))
    (u : W1p volume Omega 2)
    (htest : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in Omega,
          matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ) :
    ∀ v : W1p0 volume Omega 2,
      energyFormH1 a 0 0 u (v : W1p volume Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ := by
  have hcoeff := memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0)
    hLam ha aestronglyMeasurable_const aestronglyMeasurable_const hupper
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let FLp : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict Omega) := hF.toLp F
  have hforce : ∀ w : W1p volume Omega 2,
      -⟪FLp, W1p.gradientL w⟫_ℝ = -∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ := fun w ↦ by
    rw [W1p.gradientL_apply, MeasureTheory.L2.inner_def, neg_inj]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  have hclosed : IsClosed {w : W1p volume Omega 2 |
      energyFormH1L hcoeff u w = -⟪FLp, W1p.gradientL w⟫_ℝ} :=
    isClosed_eq (energyFormH1L hcoeff u).continuous
      (((innerSL ℝ FLp).continuous.comp W1p.gradientL.continuous).neg)
  intro v
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ by
    change energyFormH1L hcoeff u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      -⟪FLp, W1p.gradientL (W1p.ofTestFunctionₗ volume Omega 2 φ)⟫_ℝ
    rw [energyFormH1L_apply hcoeff, hforce, energyFormH1_zero_zero_eq_setIntegral]
    have hgrad_ae : ∀ᵐ x ∂volume.restrict Omega,
        W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x =
          ∇ (φ : EuclideanSpace ℝ ι → ℝ) x := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx]
    have hL : ∫ x in Omega,
        matrixBilinearForm (a x) (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x)
          (W1p.gradient u x) =
        ∫ x in Omega,
          matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) :=
      integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hR : ∫ x in Omega,
        ⟪F x, W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x⟫_ℝ =
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ :=
      integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hL, hR]
    exact htest φ) v.2
  change energyFormH1L hcoeff u (v : W1p volume Omega 2) =
    -⟪FLp, W1p.gradientL (v : W1p volume Omega 2)⟫_ℝ at hmem
  rwa [energyFormH1L_apply hcoeff, hforce] at hmem

private lemma integral_lineDeriv_fderiv_comm_of_contDiffOn_two
    {ι : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiffOn ℝ 2 f Omega) (v₀ v₁ : EuclideanSpace ℝ ι) (φ : 𝓓(Omega, ℝ)) :
    ∫ x in Omega,
        lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v₁ * fderiv ℝ f x v₀ =
      ∫ x in Omega,
        lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v₀ * fderiv ℝ f x v₁ := by
  have hO : IsOpen (Omega : Set (EuclideanSpace ℝ ι)) := Omega.isOpen
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) Omega :=
    hf.fderiv_of_isOpen hO (m := 1) (by norm_num)
  have hibp : ∀ (u w : EuclideanSpace ℝ ι),
      ∫ x in Omega, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x w * fderiv ℝ f x u =
        -∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x *
          fderiv ℝ (fun y ↦ fderiv ℝ f y u) x w := fun u w ↦ by
    let g : EuclideanSpace ℝ ι → ℝ := fun y ↦ fderiv ℝ f y u
    have hg1 : ContDiffOn ℝ 1 g Omega := hf1.clm_apply contDiffOn_const
    have hDg : ContinuousOn (fderiv ℝ g) Omega := hg1.continuousOn_fderiv_of_isOpen hO le_rfl
    have hw : HasWeakFDerivOn volume Omega g (fderiv ℝ g) :=
      hasWeakFDerivOn_of_differentiableOn (hDg.locallyIntegrableOn hO.measurableSet) fun x hx ↦
        (hg1.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
    have hset : ∫ x in Omega, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x w * g x =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x w • g x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans rfl
      have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun hx' ↦ hx (φ.tsupport_subset hx')
      rw [φ.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv,
        hfd0, zero_apply, zero_mul]
    rw [hset, (hw.hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul φ]
    simp only [smul_eq_mul, g]
  rw [hibp v₀ v₁, hibp v₁ v₀, neg_inj]
  refine congrArg (integral volume) (funext fun x ↦ ?_)
  by_cases hx : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
  · have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf1.contDiffAt (hO.mem_nhds hx)).differentiableAt one_ne_zero
    have h0 : fderiv ℝ (fun y ↦ fderiv ℝ f y v₀) x v₁ = fderiv ℝ (fderiv ℝ f) x v₁ v₀ := by
      have hc := (ContinuousLinearMap.apply ℝ ℝ v₀).hasFDerivAt.comp x hd.hasFDerivAt
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ v₀) ∘ fderiv ℝ f) x v₁ = _
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y v₁) x v₀ = fderiv ℝ (fderiv ℝ f) x v₀ v₁ := by
      have hc := (ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp x hd.hasFDerivAt
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ v₁) ∘ fderiv ℝ f) x v₀ = _
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hsymm : fderiv ℝ (fderiv ℝ f) x v₁ v₀ = fderiv ℝ (fderiv ℝ f) x v₀ v₁ :=
      (hf.contDiffAt (hO.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) v₁ v₀
    rw [h0, h1, hsymm]
  · simp [φ.zero_on_compl hx]

end WeakDivergenceHelpers

/-! ### 2. Linearized Coefficient Bounds and Nirenberg's Planar Divergence Reduction -/

section PlanarNirenberg

open scoped Matrix.Norms.Elementwise

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma lagrangianPhase_linearized_bounds {M₂ : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (hM_norm : ‖M‖ ≤ M₂) :
    let a : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ lagrangianPhase M (Matrix.single i j 1)
    let lam₀ : ℝ := 1 / (1 + (2 * M₂) ^ 2)
    a 0 1 = a 1 0 ∧
      (∀ i j : Fin 2, |a i j| ≤ 1) ∧
      lam₀ ≤ a 0 0 ∧ a 0 0 ≤ 1 ∧
      lam₀ ≤ a 1 1 ∧ a 1 1 ≤ 1 ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), lam₀ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a *ᵥ ξ)) := by
  intro a lam₀
  set U : Matrix (Fin 2) (Fin 2) ℝ := ↑hM.eigenvectorUnitary
  have hU_def : (↑hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) = U := rfl
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have hentry : ∀ i j : Fin 2,
      a i j = ∑ m : Fin 2, U i m * U j m / (1 + hM.eigenvalues m ^ 2) := fun i j ↦ by
    dsimp only [a]
    rw [Matrix.of_apply, fderiv_lagrangianPhase_isHermitian hM, hU_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [Matrix.mul_apply]
    have hleft : ∀ q : Fin 2, (Uᵀ * Matrix.single i j (1 : ℝ)) m q =
        if q = j then U i m else 0 := fun q ↦ by
      rw [Matrix.mul_apply]
      have hterm : ∀ p : Fin 2, Uᵀ m p * Matrix.single i j (1 : ℝ) p q =
          if p = i then (if q = j then U i m else 0) else 0 := fun p ↦ by
        rw [Matrix.transpose_apply, Matrix.single_apply]
        by_cases hpi : p = i <;> by_cases hqj : q = j
        · subst hpi hqj; simp
        · have hjq : j ≠ q := Ne.symm hqj; simp [hpi, hqj, hjq]
        · have hip : i ≠ p := Ne.symm hpi; simp [hpi, hqj, hip]
        · have hip : i ≠ p := Ne.symm hpi; simp [hpi, hip]
      simp_rw [hterm]; simp
    simp_rw [hleft, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrow : ∀ i j : Fin 2, ∑ m : Fin 2, U i m * U j m = if i = j then 1 else 0 := fun i j ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUU i) j
  have heig_le : ∀ m : Fin 2, |hM.eigenvalues m| ≤ 2 * M₂ := fun m ↦ by
    have hent : ∀ p q : Fin 2, ‖M p q‖ ≤ M₂ := fun p q ↦
      (Matrix.norm_apply_le_norm M).trans hM_norm
    have h0 := hM.abs_eigenvalues₀_le_of_entry_le hent
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm m)
    simpa [Matrix.IsHermitian.eigenvalues, Fintype.card_fin] using h0
  have hquad_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ξ ⬝ᵥ (a *ᵥ ξ) = ∑ m : Fin 2,
        (∑ i : Fin 2, ξ i * U i m) ^ 2 / (1 + hM.eigenvalues m ^ 2) := fun ξ ↦ by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, hentry]
    ring
  have horth_norm : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ∑ m : Fin 2, (∑ i : Fin 2, ξ i * U i m) ^ 2 = ‖ξ‖ ^ 2 := fun ξ ↦ by
    have hnsq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have h00 := hrow 0 0; simp only [↓reduceIte, Fin.sum_univ_two] at h00
    have h11 := hrow 1 1; simp only [↓reduceIte, Fin.sum_univ_two] at h11
    have h01 := hrow 0 1; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      Fin.sum_univ_two] at h01
    rw [hnsq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    calc (ξ 0 * U 0 0 + ξ 1 * U 1 0) ^ 2 + (ξ 0 * U 0 1 + ξ 1 * U 1 1) ^ 2
        = ξ 0 ^ 2 * (U 0 0 * U 0 0 + U 0 1 * U 0 1) +
            ξ 1 ^ 2 * (U 1 0 * U 1 0 + U 1 1 * U 1 1) +
            2 * ξ 0 * ξ 1 * (U 0 0 * U 1 0 + U 0 1 * U 1 1) := by ring
      _ = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [h00, h11, h01]; ring
  have hquad_lo : ∀ ξ : EuclideanSpace ℝ (Fin 2), lam₀ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a *ᵥ ξ) := fun ξ ↦ by
    rw [hquad_eq ξ, ← horth_norm ξ]
    dsimp only [lam₀]
    rw [one_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hsq : hM.eigenvalues m ^ 2 ≤ (2 * M₂) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (heig_le m) 2
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hsymm : a 0 1 = a 1 0 := by
    rw [hentry 0 1, hentry 1 0]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have habs : ∀ i j : Fin 2, |a i j| ≤ 1 := fun i j ↦ by
    rw [hentry i j]
    have h1 : |∑ m : Fin 2, U i m * U j m / (1 + hM.eigenvalues m ^ 2)| ≤
        ∑ m : Fin 2, |U i m * U j m| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + hM.eigenvalues m ^ 2)]
      exact div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg (hM.eigenvalues m)])
    have h2 : ∑ m : Fin 2, |U i m * U j m| ≤
        (1 / 2 : ℝ) * (∑ m : Fin 2, U i m ^ 2 + ∑ m : Fin 2, U j m ^ 2) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, abs_mul, abs_mul]
      nlinarith [sq_nonneg (|U i 0| - |U j 0|), sq_nonneg (|U i 1| - |U j 1|),
        sq_abs (U i 0), sq_abs (U i 1), sq_abs (U j 0), sq_abs (U j 1)]
    have hii : ∑ m : Fin 2, U i m ^ 2 = 1 := by simpa [sq] using hrow i i
    have hjj : ∑ m : Fin 2, U j m ^ 2 = 1 := by simpa [sq] using hrow j j
    linarith
  have he0_norm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = 1 := by
    simp [PiLp.norm_single]
  have he1_norm : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ ^ 2 = 1 := by
    simp [PiLp.norm_single]
  have ha00_lo : lam₀ ≤ a 0 0 := by
    have h := hquad_lo (EuclideanSpace.single 0 1)
    rw [he0_norm, mul_one] at h
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using h
  have ha11_lo : lam₀ ≤ a 1 1 := by
    have h := hquad_lo (EuclideanSpace.single 1 1)
    rw [he1_norm, mul_one] at h
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using h
  exact ⟨hsymm, habs, ha00_lo, (le_abs_self _).trans (habs 0 0),
    ha11_lo, (le_abs_self _).trans (habs 1 1), hquad_lo⟩

private lemma dotProduct_mulVec_fin_two_le {B : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ i j : Fin 2, |B i j| ≤ K) (η ξ : EuclideanSpace ℝ (Fin 2)) :
    |η ⬝ᵥ (B *ᵥ ξ)| ≤ (2 * K) * ‖η‖ * ‖ξ‖ := by
  have hsum : ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| + |v 1| ≤ Real.sqrt 2 * ‖v‖ := fun v ↦ by
    have hnsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hsq : (|v 0| + |v 1|) ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnsq]
      nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hexp : η ⬝ᵥ (B *ᵥ ξ) =
      η 0 * B 0 0 * ξ 0 + η 0 * B 0 1 * ξ 1 + η 1 * B 1 0 * ξ 0 + η 1 * B 1 1 * ξ 1 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hexp]
  have hterm : ∀ i j : Fin 2, |η i * B i j * ξ j| ≤ K * |η i| * |ξ j| := fun i j ↦ by
    rw [abs_mul, abs_mul]
    have h1 : |η i| * |B i j| ≤ |η i| * K := mul_le_mul_of_nonneg_left (hB i j) (abs_nonneg _)
    nlinarith [abs_nonneg (ξ j)]
  have htri : |η 0 * B 0 0 * ξ 0 + η 0 * B 0 1 * ξ 1 + η 1 * B 1 0 * ξ 0 + η 1 * B 1 1 * ξ 1| ≤
      K * (|η 0| + |η 1|) * (|ξ 0| + |ξ 1|) := by
    have t00 := hterm 0 0; have t01 := hterm 0 1; have t10 := hterm 1 0; have t11 := hterm 1 1
    have h1 := abs_add_le (η 0 * B 0 0 * ξ 0 + η 0 * B 0 1 * ξ 1 + η 1 * B 1 0 * ξ 0)
      (η 1 * B 1 1 * ξ 1)
    have h2 := abs_add_le (η 0 * B 0 0 * ξ 0 + η 0 * B 0 1 * ξ 1) (η 1 * B 1 0 * ξ 0)
    have h3 := abs_add_le (η 0 * B 0 0 * ξ 0) (η 0 * B 0 1 * ξ 1)
    linarith [show K * |η 0| * |ξ 0| + K * |η 0| * |ξ 1| + K * |η 1| * |ξ 0| +
        K * |η 1| * |ξ 1| = K * (|η 0| + |η 1|) * (|ξ 0| + |ξ 1|) by ring]
  calc |η 0 * B 0 0 * ξ 0 + η 0 * B 0 1 * ξ 1 + η 1 * B 1 0 * ξ 0 + η 1 * B 1 1 * ξ 1|
      ≤ K * (|η 0| + |η 1|) * (|ξ 0| + |ξ 1|) := htri
    _ ≤ K * (Real.sqrt 2 * ‖η‖) * (Real.sqrt 2 * ‖ξ‖) := by
        have h1 : (|η 0| + |η 1|) * (|ξ 0| + |ξ 1|) ≤
            (Real.sqrt 2 * ‖η‖) * (Real.sqrt 2 * ‖ξ‖) :=
          mul_le_mul (hsum η) (hsum ξ) (by positivity) (by positivity)
        nlinarith
    _ = (2 * K) * ‖η‖ * ‖ξ‖ := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc K * (Real.sqrt 2 * ‖η‖) * (Real.sqrt 2 * ‖ξ‖)
            = K * (Real.sqrt 2 * Real.sqrt 2) * ‖η‖ * ‖ξ‖ := by ring
          _ = (2 * K) * ‖η‖ * ‖ξ‖ := by rw [hsq2]; ring

private lemma partialDeriv_three_comm_hessian {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hU : ContDiffOn ℝ 4 U (ball 0 1))
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (k i j : Fin 2) :
    fderiv ℝ (partialDeriv i (partialDeriv j U)) x (EuclideanSpace.single k 1) =
      partialDeriv i (partialDeriv j (partialDeriv k U)) x := by
  rw [← partialDeriv_apply]
  have hU3 : ContDiffOn ℝ 3 U (ball 0 1) := hU.of_le (by norm_num)
  have h1 : partialDeriv k (partialDeriv i (partialDeriv j U)) x =
      partialDeriv i (partialDeriv k (partialDeriv j U)) x := by
    have hcd : ContDiffAt ℝ 2 (partialDeriv j U) x :=
      ContDiffAt.partialDeriv (hU3.contDiffAt (isOpen_ball.mem_nhds hx)) (m := 2) (by norm_num) j
    have hsym := (congr_fun (congr_fun (hessianMatrix_isHermitian hcd) k) i).symm
    simpa [coordHessianMatrix_apply] using hsym
  have hev : partialDeriv k (partialDeriv j U) =ᶠ[𝓝 x] partialDeriv j (partialDeriv k U) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hcd : ContDiffAt ℝ 2 U y :=
      (hU.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hy)
    have hsym := (congr_fun (congr_fun (hessianMatrix_isHermitian hcd) k) j).symm
    simpa [coordHessianMatrix_apply] using hsym
  rw [h1, partialDeriv_congr_nhds i hev]

private lemma differentiated_planar_lagrangianPhase_pde
    {U Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : ContDiffOn ℝ 4 U (ball 0 1))
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lagrangianPhase (coordHessianMatrix U x) = Ψ x)
    (k : Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let a : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ lagrangianPhase (coordHessianMatrix U x) (Matrix.single i j 1)
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := partialDeriv k U
    a 0 0 * partialDeriv 0 (partialDeriv 0 w) x +
      2 * a 0 1 * partialDeriv 1 (partialDeriv 0 w) x +
      a 1 1 * partialDeriv 1 (partialDeriv 1 w) x = partialDeriv k Ψ x := by
  intro a w
  let ek : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single k 1
  have hU3 : ContDiffAt ℝ 3 U x :=
    (hU.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
  have hev : (fun y ↦ lagrangianPhase (coordHessianMatrix U y)) =ᶠ[𝓝 x] Ψ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hpde
  have hchain :
      fderiv ℝ lagrangianPhase (coordHessianMatrix U x) (fderiv ℝ (coordHessianMatrix U) x ek) =
        partialDeriv k Ψ x := by
    rw [← fderiv_lagrangianPhase_hessianMatrix_apply hU3 ek, hev.fderiv_eq, partialDeriv_apply]
  have hH_decomp : fderiv ℝ (coordHessianMatrix U) x ek =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (fderiv ℝ (coordHessianMatrix U) x ek i j) • Matrix.single i j (1 : ℝ) := by
    ext p q
    revert p q
    refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_) <;> simp [Fin.sum_univ_two]
  have hdH : DifferentiableAt ℝ (coordHessianMatrix U) x :=
    differentiableAt_pi'' fun i ↦ differentiableAt_pi'' fun j ↦ by
      have hc1 : ContDiffAt ℝ 1 (partialDeriv i (partialDeriv j U)) x :=
        ContDiffAt.partialDeriv (ContDiffAt.partialDeriv hU3 (m := 2) (by norm_num) j)
          (m := 1) (by norm_num) i
      simpa only [coordHessianMatrix_apply] using hc1.differentiableAt one_ne_zero
  have hentry_H : ∀ i j : Fin 2,
      fderiv ℝ (coordHessianMatrix U) x ek i j = partialDeriv i (partialDeriv j w) x := fun i j ↦ by
    have hrow := hasFDerivAt_pi'.1 hdH.hasFDerivAt i
    have hent := hasFDerivAt_pi'.1 hrow j
    have happ := DFunLike.congr_fun hent.fderiv ek
    have hfun : (fun y ↦ coordHessianMatrix U y i j) = partialDeriv i (partialDeriv j U) :=
      funext fun y ↦ coordHessianMatrix_apply U y i j
    change fderiv ℝ (fun y ↦ coordHessianMatrix U y i j) x ek =
      fderiv ℝ (coordHessianMatrix U) x ek i j at happ
    rw [← happ, hfun]
    exact partialDeriv_three_comm_hessian hU hx k i j
  rw [hH_decomp, map_sum] at hchain
  simp_rw [map_sum, map_smul, smul_eq_mul, hentry_H] at hchain
  have hU2 : ContDiffAt ℝ 2 U x := hU3.of_le (by norm_num)
  obtain ⟨ha_symm, _⟩ := lagrangianPhase_linearized_bounds (M₂ := ‖coordHessianMatrix U x‖)
    (hessianMatrix_isHermitian hU2) le_rfl
  have hw2 : ContDiffAt ℝ 2 w x := ContDiffAt.partialDeriv hU3 (m := 2) (by norm_num) k
  have hw_comm : partialDeriv 0 (partialDeriv 1 w) x = partialDeriv 1 (partialDeriv 0 w) x := by
    simpa [coordHessianMatrix_apply] using
      (congr_fun (congr_fun (hessianMatrix_isHermitian hw2) 0) 1).symm
  simp only [Fin.sum_univ_two] at hchain
  dsimp only [a, Matrix.of_apply] at ha_symm ⊢
  rw [hw_comm] at hchain
  rw [ha_symm] at hchain ⊢
  linarith [hchain]

private lemma cthickening_closedBall_half_subset_ball_three_fourths :
    cthickening (1 / 8 : ℝ) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) ⊆
      ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) := by
  refine (cthickening_subset_thickening' (δ₂ := 3 / 16) (by norm_num) (by norm_num) _).trans ?_
  intro z hz
  rw [mem_thickening_iff] at hz
  rcases hz with ⟨y, hy, hzy⟩
  rw [mem_ball]
  linarith [dist_triangle z y 0, mem_closedBall.mp hy]

private lemma gradient_coord_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∇ f z) j = partialDeriv j f z := by
  rw [← spatialGrad_eq_gradient, spatialGrad_apply]

private lemma gradient_ofLp_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∇ f z).ofLp j = partialDeriv j f z :=
  gradient_coord_apply f z j

private lemma planar_divergence_entry_holder {M₂ Mψ₁ lam₀ Lam₀ : ℝ} {α : ℝ≥0} {C_DG C₀ γ : ℝ}
    (hlam₀_pos : 0 < lam₀) (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁)
    (hα_pos : 0 < α) (hC_DG_pos : 0 < C_DG) (hγ_pos : 0 < γ) (hγ_le : γ ≤ (α : ℝ))
    (hDG : ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
      {a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
      {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      {u : W1p volume Omega 2} {K : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin 2))) a lam₀ Lam₀ →
      AEStronglyMeasurable a (volume.restrict Omega) →
      MemLp F (4 : ℝ≥0) (volume.restrict Omega) →
      (∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 u (v : W1p volume Omega 2) =
        -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 2))) →
      HolderOnWith (C_DG * R ^ (-(α : ℝ)) *
        (R ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2) +
          R ^ (1 - (Fintype.card (Fin 2) : ℝ) / (4 : ℝ≥0)) *
            (eLpNorm F (4 : ℝ≥0) (volume.restrict Omega)).toReal / lam₀)).toNNReal α
        (preciseRepresentative volume (W1p.value u)) K)
    (hC₀_ge : C_DG * (1 / 8 : ℝ) ^ (-(α : ℝ)) *
      ((1 / 8 : ℝ) ^ (-(2 : ℝ) / 2) *
          (M₂ * Real.sqrt (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4))).toReal) +
        (1 / 8 : ℝ) ^ (1 - (2 : ℝ) / 4) *
          ((Mψ₁ / lam₀) *
            (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4))).toReal ^ (1 / 4 : ℝ)) /
          lam₀) ≤ C₀)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {B : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg_c2 : ContDiffOn ℝ 2 g (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hg_bd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |g z| ≤ M₂)
    (hB_cont : ContinuousOn B (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)))
    (hB_ell : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) B lam₀ Lam₀)
    (hF_cont : ContinuousOn F (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)))
    (hF_bd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), ‖F z‖ ≤ Mψ₁ / lam₀)
    (htest_g : ∀ φ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
          matrixBilinearForm (B z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (∇ g z) =
        -∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
          ⟪F z, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z⟫_ℝ)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    ‖g x - g y‖ ≤ C₀ * ‖x - y‖ ^ γ := by
  let Ω₃₄ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 (3 / 4), isOpen_ball⟩
  have hsub_cl₁₂_Ω₃₄ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ (Ω₃₄ : Set _) :=
    closedBall_subset_ball (by norm_num)
  have hsub_cl₃₄ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hsub_Ω₃₄ : (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball 0 1 :=
    ball_subset_closedBall.trans hsub_cl₃₄
  let vol₃₄ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4))).toReal
  have hvol_nn : 0 ≤ vol₃₄ := ENNReal.toReal_nonneg
  let R₀ : ℝ := 1 / 8
  have hR₀ : 0 < R₀ := by norm_num
  let B_N : ℝ := R₀ ^ (-(2 : ℝ) / 2) * (M₂ * Real.sqrt vol₃₄) +
    R₀ ^ (1 - (2 : ℝ) / 4) * ((Mψ₁ / lam₀) * vol₃₄ ^ (1 / 4 : ℝ)) / lam₀
  have hfin_Ω₃₄ : IsFiniteMeasure (volume.restrict (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨ug, hug_val, hug_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω₃₄) (p := 2) isOpen_ball (hg_c2.of_le (by norm_num))
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) ball_subset_closedBall hsub_cl₃₄
  have hF_meas : AEStronglyMeasurable F (volume.restrict (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hF_cont.aestronglyMeasurable isOpen_ball.measurableSet
  have hF_bd_ae : ∀ᵐ z ∂volume.restrict (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2))),
      ‖F z‖ ≤ Mψ₁ / lam₀ :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono hF_bd
  have hF_lp4 : MemLp F (4 : ℝ≥0) (volume.restrict (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound hF_meas (Mψ₁ / lam₀) hF_bd_ae
  have hF_lp2 : MemLp F 2 (volume.restrict (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound hF_meas (Mψ₁ / lam₀) hF_bd_ae
  have hweak : ∀ v : W1p0 volume Ω₃₄ 2,
      energyFormH1 B 0 0 ug (v : W1p volume Ω₃₄ 2) =
        -∫ z in Ω₃₄, ⟪F z, W1p.gradient (v : W1p volume Ω₃₄ 2) z⟫_ℝ :=
    forall_energyFormH1_eq_neg_setIntegral_inner_of_testFunction hB_ell.upper_nonneg
      (hB_cont.aestronglyMeasurable isOpen_ball.measurableSet)
      (fun z hz η ξ ↦ hB_ell.upper_bound hz η ξ) hF_lp2 ug fun φ ↦ by
        have heq : ∫ z in Ω₃₄, matrixBilinearForm (B z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z)
              (W1p.gradient ug z) =
            ∫ z in Ω₃₄, matrixBilinearForm (B z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z)
              (∇ g z) :=
          integral_congr_ae (hug_grad.mono fun z hz ↦ by dsimp only; rw [hz])
        rw [heq]; exact htest_g φ
  have hhol := hDG (Omega := Ω₃₄) (a := B) (F := F) (u := ug)
    (K := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) (R := R₀) hB_ell
    (hB_cont.aestronglyMeasurable isOpen_ball.measurableSet) hF_lp4 hweak hR₀
    cthickening_closedBall_half_subset_ball_three_fourths
  have hpr : EqOn (preciseRepresentative volume (W1p.value ug)) g (Ω₃₄ : Set _) :=
    eqOn_preciseRepresentative_of_continuousOn Ω₃₄.isOpen
      (W1p.hasWeakFDerivOn ug).locallyIntegrableOn hug_val (hg_c2.continuousOn.mono hsub_Ω₃₄)
  have hL2_le : Real.sqrt (∫ z in Ω₃₄, W1p.value ug z ^ 2) ≤ M₂ * Real.sqrt vol₃₄ := by
    have hint_le : ∫ z in Ω₃₄, W1p.value ug z ^ 2 ≤ vol₃₄ * M₂ ^ 2 := by
      have hle_ae : ∀ᵐ z ∂volume.restrict (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2))),
          W1p.value ug z ^ 2 ≤ M₂ ^ 2 := by
        filter_upwards [hug_val, ae_restrict_mem isOpen_ball.measurableSet] with z hzv hzΩ
        rw [hzv, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd z (hsub_Ω₃₄ hzΩ)) 2
      calc ∫ z in Ω₃₄, W1p.value ug z ^ 2
          ≤ ∫ _z in Ω₃₄, M₂ ^ 2 :=
            integral_mono_ae (Lp.memLp (W1p.value ug)).integrable_sq (integrable_const _) hle_ae
        _ = vol₃₄ * M₂ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]; rfl
    calc Real.sqrt (∫ z in Ω₃₄, W1p.value ug z ^ 2)
        ≤ Real.sqrt ((M₂ * Real.sqrt vol₃₄) ^ 2) :=
          Real.sqrt_le_sqrt (hint_le.trans_eq (by rw [mul_pow, Real.sq_sqrt hvol_nn]; ring))
      _ = M₂ * Real.sqrt vol₃₄ := Real.sqrt_sq (mul_nonneg hM₂ (Real.sqrt_nonneg _))
  have hMψ₁_div_nn : 0 ≤ Mψ₁ / lam₀ := div_nonneg hMψ₁ hlam₀_pos.le
  have hLq_le : (eLpNorm F (4 : ℝ≥0) (volume.restrict (Ω₃₄ : Set _))).toReal ≤
      (Mψ₁ / lam₀) * vol₃₄ ^ (1 / 4 : ℝ) := by
    have he := eLpNorm_le_of_ae_bound hF_meas hF_bd_ae (p := ((4 : ℝ≥0) : ℝ≥0∞))
    have htop : (volume.restrict (Ω₃₄ : Set (EuclideanSpace ℝ (Fin 2)))) Set.univ ^
          (((4 : ℝ≥0) : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal (Mψ₁ / lam₀) ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        measure_ball_lt_top.ne) ENNReal.ofReal_ne_top
    have htr := ENNReal.toReal_mono htop he
    rw [ENNReal.toReal_mul, Measure.restrict_apply_univ,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hMψ₁_div_nn] at htr
    have hexp : (((4 : ℝ≥0) : ℝ≥0∞).toReal)⁻¹ = (1 / 4 : ℝ) := by norm_num
    rw [hexp, mul_comm] at htr
    exact htr
  have hC_DG_R_nn : 0 ≤ C_DG * R₀ ^ (-(α : ℝ)) :=
    mul_nonneg hC_DG_pos.le (Real.rpow_nonneg hR₀.le _)
  have hR_pow1_nn : 0 ≤ R₀ ^ (-(2 : ℝ) / 2) := Real.rpow_nonneg hR₀.le _
  have hR_pow2_nn : 0 ≤ R₀ ^ (1 - (2 : ℝ) / 4) := Real.rpow_nonneg hR₀.le _
  let K_dg : ℝ := C_DG * R₀ ^ (-(α : ℝ)) *
    (R₀ ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * Real.sqrt (∫ z in Ω₃₄, W1p.value ug z ^ 2) +
      R₀ ^ (1 - (Fintype.card (Fin 2) : ℝ) / (4 : ℝ≥0)) *
        (eLpNorm F (4 : ℝ≥0) (volume.restrict (Ω₃₄ : Set _))).toReal / lam₀)
  have hK_nn : 0 ≤ K_dg := by
    refine mul_nonneg hC_DG_R_nn (add_nonneg ?_ ?_)
    · exact mul_nonneg (Real.rpow_nonneg hR₀.le _) (Real.sqrt_nonneg _)
    · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hR₀.le _) ENNReal.toReal_nonneg) hlam₀_pos.le
  have hK_le : K_dg ≤ C_DG * R₀ ^ (-(α : ℝ)) * B_N := by
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    dsimp only [K_dg, B_N]
    rw [hcard, NNReal.coe_ofNat]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_DG_R_nn
    · exact mul_le_mul_of_nonneg_left hL2_le hR_pow1_nn
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLq_le hR_pow2_nn) hlam₀_pos.le
  have hB_N_nn : 0 ≤ B_N := add_nonneg
    (mul_nonneg hR_pow1_nn (mul_nonneg hM₂ (Real.sqrt_nonneg _)))
    (div_nonneg (mul_nonneg hR_pow2_nn (mul_nonneg hMψ₁_div_nn (Real.rpow_nonneg hvol_nn _)))
      hlam₀_pos.le)
  have hstep := hhol x hx y hy
  have hxy_rpow_α_nn : 0 ≤ ‖x - y‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hxy_rpow_γ_nn : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  rw [hpr (hsub_cl₁₂_Ω₃₄ hx), hpr (hsub_cl₁₂_Ω₃₄ hy), edist_dist, edist_dist,
    Real.dist_eq, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hstep
  have hreal : |g x - g y| ≤ (K_dg.toNNReal : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) hxy_rpow_α_nn)).mp hstep
  rw [Real.coe_toNNReal K_dg hK_nn] at hreal
  have hxy_le1 : ‖x - y‖ ≤ 1 := by
    have hx' : ‖x‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hx
    have hy' : ‖y‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hy
    linarith [norm_sub_le x y]
  have hrpow_le : ‖x - y‖ ^ (α : ℝ) ≤ ‖x - y‖ ^ γ := by
    by_cases h0 : ‖x - y‖ = 0
    · rw [h0, Real.zero_rpow (NNReal.coe_pos.mpr hα_pos).ne', Real.zero_rpow hγ_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
        hxy_le1 hγ_le
  rw [Real.norm_eq_abs]
  calc |g x - g y|
      ≤ (C_DG * R₀ ^ (-(α : ℝ)) * B_N) * ‖x - y‖ ^ (α : ℝ) :=
        hreal.trans (mul_le_mul_of_nonneg_right hK_le hxy_rpow_α_nn)
    _ ≤ (C_DG * R₀ ^ (-(α : ℝ)) * B_N) * ‖x - y‖ ^ γ :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hC_DG_R_nn hB_N_nn)
    _ ≤ C₀ * ‖x - y‖ ^ γ :=
        mul_le_mul_of_nonneg_right hC₀_ge hxy_rpow_γ_nn

private lemma integrableOn_grad_test_mul {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (φ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (j : Fin 2) (hf : ContinuousOn f (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4))) :
    IntegrableOn (fun z ↦ (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) j * f z)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) volume := by
  have hgrad_j : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) j) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) j) =
        fun z ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z (EuclideanSpace.single j 1) :=
      funext fun z ↦ by rw [gradient_coord_apply, partialDeriv_apply]
    rw [heq]
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((hgrad_j.continuousOn.mul hf).integrableOn_compact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4))).mono_set ball_subset_closedBall

private lemma continuousOn_linearized_lagrangianPhase {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : ContDiffOn ℝ 4 U (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ContinuousOn (fun z ↦ Matrix.of fun p q : Fin 2 ↦
      fderiv ℝ lagrangianPhase (coordHessianMatrix U z) (Matrix.single p q 1))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine continuousOn_pi.mpr fun p ↦ continuousOn_pi.mpr fun q ↦ ?_
  have hH_cont : ContinuousOn (coordHessianMatrix U) (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun s ↦ by
      have hc : ContDiffOn ℝ 2 U (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := hU.of_le (by norm_num)
      simpa only [coordHessianMatrix_apply] using
        (ContDiffOn.partialDeriv
          (ContDiffOn.partialDeriv hc isOpen_ball (m := 1) (by norm_num) s)
          isOpen_ball (m := 0) (by norm_num) r).continuousOn
  have hDF_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      fderiv ℝ lagrangianPhase M (Matrix.single p q 1)) :=
    (contDiff_lagrangianPhase.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hDF_cont.comp_continuousOn hH_cont

private lemma planar_divergence_reduction_zero {M₂ Mψ₁ : ℝ}
    {U Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : ContDiffOn ℝ 4 U (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hM₂_U : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖coordHessianMatrix U x‖ ≤ M₂)
    (hΨ : ContDiffOn ℝ 2 Ψ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hMψ₁_Ψ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖∇ Ψ x‖ ≤ Mψ₁)
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lagrangianPhase (coordHessianMatrix U x) = Ψ x)
    (k : Fin 2) :
    let lam₀ : ℝ := 1 / (1 + (2 * M₂) ^ 2)
    let Lam₀ : ℝ := 4 / lam₀
    let w₀ : EuclideanSpace ℝ (Fin 2) → ℝ := partialDeriv 0 (partialDeriv k U)
    ∃ (B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (F₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContinuousOn B₀ (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) ∧
      UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) B₀ lam₀ Lam₀ ∧
      ContinuousOn F₀ (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), ‖F₀ z‖ ≤ Mψ₁ / lam₀) ∧
      (∀ φ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
            matrixBilinearForm (B₀ z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (∇ w₀ z) =
          -∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
            ⟪F₀ z, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z⟫_ℝ) := by
  intro lam₀ Lam₀ w₀
  let Ω₃₄ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 (3 / 4), isOpen_ball⟩
  have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
  have hlam₀_le1 : lam₀ ≤ 1 := div_le_self zero_le_one (by nlinarith [sq_nonneg (2 * M₂)])
  have hlam_le_Lam : lam₀ ≤ Lam₀ := hlam₀_le1.trans ((le_div_iff₀ hlam₀_pos).mpr (by linarith))
  have hsub_cl₃₄ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hsub_Ω₃₄ : ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) ⊆ ball 0 1 :=
    ball_subset_closedBall.trans hsub_cl₃₄
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let aRaw : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun p q ↦ fderiv ℝ lagrangianPhase (coordHessianMatrix U z) (Matrix.single p q 1)
  have haRaw_cont : ContinuousOn aRaw (ball 0 1) := continuousOn_linearized_lagrangianPhase hU
  have haRaw_props : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      aRaw z 0 1 = aRaw z 1 0 ∧ (∀ p q : Fin 2, |aRaw z p q| ≤ 1) ∧
      lam₀ ≤ aRaw z 0 0 ∧ aRaw z 0 0 ≤ 1 ∧ lam₀ ≤ aRaw z 1 1 ∧ aRaw z 1 1 ≤ 1 ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), lam₀ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (aRaw z *ᵥ ξ)) := fun z hz ↦
    lagrangianPhase_linearized_bounds
      (hessianMatrix_isHermitian ((hU.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hz)))
      (hM₂_U z hz)
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := partialDeriv k U
  let w₁ : EuclideanSpace ℝ (Fin 2) → ℝ := partialDeriv 1 w
  have hw_c3 : ContDiffOn ℝ 3 w (ball 0 1) :=
    ContDiffOn.partialDeriv hU isOpen_ball (m := 3) (by norm_num) k
  have hw₀_c2 : ContDiffOn ℝ 2 w₀ (ball 0 1) :=
    ContDiffOn.partialDeriv hw_c3 isOpen_ball (m := 2) (by norm_num) 0
  have hw₁_c2 : ContDiffOn ℝ 2 w₁ (ball 0 1) :=
    ContDiffOn.partialDeriv hw_c3 isOpen_ball (m := 2) (by norm_num) 1
  have hw_comm_on : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      partialDeriv 1 w₀ z = partialDeriv 0 w₁ z := fun z hz ↦ by
    have hw2 : ContDiffAt ℝ 2 w z :=
      (hw_c3.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hz)
    simpa [w₀, w₁, w, coordHessianMatrix_apply] using
      (congr_fun (congr_fun (hessianMatrix_isHermitian hw2) 1) 0).symm
  have hpdΨ_cont : ContinuousOn (partialDeriv k Ψ) (ball 0 1) :=
    (ContDiffOn.partialDeriv hΨ isOpen_ball (m := 1) (by norm_num) k).continuousOn
  have hpdΨ_bd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |partialDeriv k Ψ z| ≤ Mψ₁ :=
    fun z hz ↦ by
      rw [← gradient_coord_apply, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (∇ Ψ z) k).trans (hMψ₁_Ψ z hz)
  let B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦ Matrix.of fun p q ↦
    if p = 0 then (if q = 0 then aRaw z 0 0 / aRaw z 1 1 else 2 * aRaw z 0 1 / aRaw z 1 1)
    else (if q = 0 then 0 else 1)
  let F₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (-(partialDeriv k Ψ z / aRaw z 1 1)) • e0
  have ha11_ne_cl : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), aRaw z 1 1 ≠ 0 :=
    fun z hz ↦ (lt_of_lt_of_le hlam₀_pos (haRaw_props z (hsub_cl₃₄ hz)).2.2.2.2.1).ne'
  have hB₀_cont_cl : ContinuousOn B₀ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) := by
    have hc : ∀ r s : Fin 2,
        ContinuousOn (fun z ↦ aRaw z r s) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) :=
      fun r s ↦ ((continuousOn_pi.mp (continuousOn_pi.mp haRaw_cont r)) s).mono hsub_cl₃₄
    refine continuousOn_pi.mpr (forall_fin_two (continuousOn_pi.mpr (forall_fin_two ?_ ?_))
      (continuousOn_pi.mpr (forall_fin_two ?_ ?_)))
    · exact (hc 0 0).div (hc 1 1) ha11_ne_cl
    · exact (continuousOn_const.mul (hc 0 1)).div (hc 1 1) ha11_ne_cl
    · exact continuousOn_const
    · exact continuousOn_const
  refine ⟨B₀, F₀, hB₀_cont_cl.mono ball_subset_closedBall, ?_, ?_, ?_, ?_⟩
  · refine UniformlyEllipticOn.of_bounds hlam₀_pos hlam_le_Lam (fun {z} hz ξ ↦ ?_)
      (fun {z} hz η ξ ↦ ?_)
    · obtain ⟨hsym, _, _, _, ha11_lo, ha11_hi, hq_lo⟩ := haRaw_props z (hsub_Ω₃₄ hz)
      have ha11_pos : 0 < aRaw z 1 1 := lt_of_lt_of_le hlam₀_pos ha11_lo
      have hq_eq : (B₀ z).toQuadraticForm' ξ = (ξ ⬝ᵥ (aRaw z *ᵥ ξ)) / aRaw z 1 1 := by
        rw [Matrix.toQuadraticForm'_apply]
        simp only [B₀, Matrix.of_apply, dotProduct, mulVec, Fin.sum_univ_two,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        rw [← hsym]
        field_simp [ha11_pos.ne']
        ring
      rw [hq_eq]
      calc lam₀ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (aRaw z *ᵥ ξ) := hq_lo ξ
        _ ≤ (ξ ⬝ᵥ (aRaw z *ᵥ ξ)) / aRaw z 1 1 :=
            le_div_self (le_trans (by positivity) (hq_lo ξ)) ha11_pos ha11_hi
    · obtain ⟨_, habs, _, _, ha11_lo, _, _⟩ := haRaw_props z (hsub_Ω₃₄ hz)
      have ha11_pos : 0 < aRaw z 1 1 := lt_of_lt_of_le hlam₀_pos ha11_lo
      have hent : ∀ p q : Fin 2, |B₀ z p q| ≤ 2 / lam₀ := by
        refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
        · simp only [B₀, Matrix.of_apply, ↓reduceIte]
          rw [abs_div, abs_of_pos ha11_pos]
          exact (div_le_div_of_nonneg_left (abs_nonneg _) hlam₀_pos ha11_lo).trans
            (div_le_div_of_nonneg_right ((habs 0 0).trans (by norm_num)) hlam₀_pos.le)
        · simp only [B₀, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos ha11_pos]
          exact (div_le_div_of_nonneg_left (by positivity) hlam₀_pos ha11_lo).trans
            (div_le_div_of_nonneg_right (by linarith [habs 0 1]) hlam₀_pos.le)
        · simp only [B₀, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          rw [abs_zero]; positivity
        · simp only [B₀, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          rw [abs_one]; exact (le_div_iff₀ hlam₀_pos).mpr (by linarith)
      simpa [Lam₀, show 2 * (2 / lam₀) = 4 / lam₀ by ring] using
        dotProduct_mulVec_fin_two_le (by positivity) hent η ξ
  · exact (((hpdΨ_cont.mono hsub_Ω₃₄).div
      (((continuousOn_pi.mp (continuousOn_pi.mp haRaw_cont 1)) 1).mono hsub_Ω₃₄)
      (fun z hz ↦ ha11_ne_cl z (ball_subset_closedBall hz))).neg).smul continuousOn_const
  · intro z hz
    have ha11_lo := (haRaw_props z (hsub_Ω₃₄ hz)).2.2.2.2.1
    have ha11_pos : 0 < aRaw z 1 1 := lt_of_lt_of_le hlam₀_pos ha11_lo
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos ha11_pos]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hlam₀_pos ha11_lo).trans
      (div_le_div_of_nonneg_right (hpdΨ_bd z (hsub_Ω₃₄ hz)) hlam₀_pos.le)
  · intro φ
    let term0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 0 *
        ((aRaw z 0 0 / aRaw z 1 1) * partialDeriv 0 w₀ z +
          (2 * aRaw z 0 1 / aRaw z 1 1) * partialDeriv 1 w₀ z)
    let term1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 1 * partialDeriv 1 w₀ z
    have hct0 : ContinuousOn
        (fun z ↦ (aRaw z 0 0 / aRaw z 1 1) * partialDeriv 0 w₀ z +
          (2 * aRaw z 0 1 / aRaw z 1 1) * partialDeriv 1 w₀ z)
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) :=
      (((continuousOn_pi.mp (continuousOn_pi.mp hB₀_cont_cl 0)) 0).mul
        ((ContDiffOn.partialDeriv hw₀_c2 isOpen_ball (m := 1) (by norm_num) 0).continuousOn.mono
          hsub_cl₃₄)).add
        (((continuousOn_pi.mp (continuousOn_pi.mp hB₀_cont_cl 0)) 1).mul
          ((ContDiffOn.partialDeriv hw₀_c2 isOpen_ball (m := 1) (by norm_num) 1).continuousOn.mono
            hsub_cl₃₄))
    have hsplit : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
          matrixBilinearForm (B₀ z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (∇ w₀ z) =
        (∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), term0 z) +
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), term1 z := by
      have hpt : ∀ z, matrixBilinearForm (B₀ z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (∇ w₀ z) =
          term0 z + term1 z := fun z ↦ by
        dsimp only [term0, term1]
        rw [matrixBilinearForm_apply]
        simp only [B₀, Matrix.of_apply, dotProduct, mulVec, Fin.sum_univ_two,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, gradient_coord_apply]
        ring
      simp_rw [hpt]
      exact integral_add (integrableOn_grad_test_mul φ 0 hct0)
        (integrableOn_grad_test_mul φ 1 ((ContDiffOn.partialDeriv hw₀_c2 isOpen_ball (m := 1)
          (by norm_num) 1).continuousOn.mono hsub_cl₃₄))
    have hswap : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), term1 z =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
          (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 0 * partialDeriv 1 w₁ z := by
      have h1 : EqOn term1 (fun z ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z e1 *
          fderiv ℝ w₁ z e0) (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) := fun z hz ↦ by
        dsimp only [term1]
        rw [φ.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv,
          ← partialDeriv_apply, gradient_ofLp_apply, ← partialDeriv_apply,
          ← hw_comm_on z (hsub_Ω₃₄ hz)]
      have h2 : EqOn (fun z ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z e0 *
          fderiv ℝ w₁ z e1) (fun z ↦ (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 0 *
          partialDeriv 1 w₁ z) (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) := fun z _ ↦ by
        dsimp only
        rw [φ.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv,
          ← partialDeriv_apply, gradient_ofLp_apply, ← partialDeriv_apply]
      exact (setIntegral_congr_fun isOpen_ball.measurableSet h1).trans
        ((integral_lineDeriv_fderiv_comm_of_contDiffOn_two (Omega := Ω₃₄)
          (hw₁_c2.mono hsub_Ω₃₄) e0 e1 φ).trans
          (setIntegral_congr_fun isOpen_ball.measurableSet h2))
    rw [hsplit, hswap, ← integral_add (integrableOn_grad_test_mul φ 0 hct0)
      (integrableOn_grad_test_mul φ 0
        ((ContDiffOn.partialDeriv hw₁_c2 isOpen_ball (m := 1) (by norm_num) 1).continuousOn.mono
          hsub_cl₃₄)), ← integral_neg]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    have ha11_ne_z : aRaw z 1 1 ≠ 0 := ha11_ne_cl z (ball_subset_closedBall hz)
    have hpde_z := differentiated_planar_lagrangianPhase_pde hU hpde k (hsub_Ω₃₄ hz)
    have hcomb : term0 z + (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 0 * partialDeriv 1 w₁ z =
        (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 0 * (partialDeriv k Ψ z / aRaw z 1 1) := by
      dsimp only [term0]
      rw [← hpde_z]
      field_simp [ha11_ne_z]
      ring
    rw [hcomb]
    dsimp only [F₀, e0]
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one]
    ring

private lemma planar_divergence_reduction_one {M₂ Mψ₁ : ℝ}
    {U Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : ContDiffOn ℝ 4 U (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hM₂_U : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖coordHessianMatrix U x‖ ≤ M₂)
    (hΨ : ContDiffOn ℝ 2 Ψ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hMψ₁_Ψ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖∇ Ψ x‖ ≤ Mψ₁)
    (hpde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lagrangianPhase (coordHessianMatrix U x) = Ψ x)
    (k : Fin 2) :
    let lam₀ : ℝ := 1 / (1 + (2 * M₂) ^ 2)
    let Lam₀ : ℝ := 4 / lam₀
    let w₁ : EuclideanSpace ℝ (Fin 2) → ℝ := partialDeriv 1 (partialDeriv k U)
    ∃ (B₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (F₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContinuousOn B₁ (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) ∧
      UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) B₁ lam₀ Lam₀ ∧
      ContinuousOn F₁ (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), ‖F₁ z‖ ≤ Mψ₁ / lam₀) ∧
      (∀ φ : 𝓓((⟨ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
            matrixBilinearForm (B₁ z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (∇ w₁ z) =
          -∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
            ⟪F₁ z, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z⟫_ℝ) := by
  intro lam₀ Lam₀ w₁
  let Ω₃₄ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 (3 / 4), isOpen_ball⟩
  have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
  have hlam₀_le1 : lam₀ ≤ 1 := div_le_self zero_le_one (by nlinarith [sq_nonneg (2 * M₂)])
  have hlam_le_Lam : lam₀ ≤ Lam₀ := hlam₀_le1.trans ((le_div_iff₀ hlam₀_pos).mpr (by linarith))
  have hsub_cl₃₄ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hsub_Ω₃₄ : ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) ⊆ ball 0 1 :=
    ball_subset_closedBall.trans hsub_cl₃₄
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let aRaw : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    Matrix.of fun p q ↦ fderiv ℝ lagrangianPhase (coordHessianMatrix U z) (Matrix.single p q 1)
  have haRaw_cont : ContinuousOn aRaw (ball 0 1) := continuousOn_linearized_lagrangianPhase hU
  have haRaw_props : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      aRaw z 0 1 = aRaw z 1 0 ∧ (∀ p q : Fin 2, |aRaw z p q| ≤ 1) ∧
      lam₀ ≤ aRaw z 0 0 ∧ aRaw z 0 0 ≤ 1 ∧ lam₀ ≤ aRaw z 1 1 ∧ aRaw z 1 1 ≤ 1 ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), lam₀ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (aRaw z *ᵥ ξ)) := fun z hz ↦
    lagrangianPhase_linearized_bounds
      (hessianMatrix_isHermitian ((hU.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hz)))
      (hM₂_U z hz)
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := partialDeriv k U
  let w₀ : EuclideanSpace ℝ (Fin 2) → ℝ := partialDeriv 0 w
  have hw_c3 : ContDiffOn ℝ 3 w (ball 0 1) :=
    ContDiffOn.partialDeriv hU isOpen_ball (m := 3) (by norm_num) k
  have hw₀_c2 : ContDiffOn ℝ 2 w₀ (ball 0 1) :=
    ContDiffOn.partialDeriv hw_c3 isOpen_ball (m := 2) (by norm_num) 0
  have hw₁_c2 : ContDiffOn ℝ 2 w₁ (ball 0 1) :=
    ContDiffOn.partialDeriv hw_c3 isOpen_ball (m := 2) (by norm_num) 1
  have hw_comm_on : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      partialDeriv 1 w₀ z = partialDeriv 0 w₁ z := fun z hz ↦ by
    have hw2 : ContDiffAt ℝ 2 w z :=
      (hw_c3.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hz)
    simpa [w₀, w₁, w, coordHessianMatrix_apply] using
      (congr_fun (congr_fun (hessianMatrix_isHermitian hw2) 1) 0).symm
  have hpdΨ_cont : ContinuousOn (partialDeriv k Ψ) (ball 0 1) :=
    (ContDiffOn.partialDeriv hΨ isOpen_ball (m := 1) (by norm_num) k).continuousOn
  have hpdΨ_bd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |partialDeriv k Ψ z| ≤ Mψ₁ :=
    fun z hz ↦ by
      rw [← gradient_coord_apply, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (∇ Ψ z) k).trans (hMψ₁_Ψ z hz)
  let B₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦ Matrix.of fun p q ↦
    if p = 0 then (if q = 0 then 1 else 0)
    else (if q = 0 then 2 * aRaw z 0 1 / aRaw z 0 0 else aRaw z 1 1 / aRaw z 0 0)
  let F₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (-(partialDeriv k Ψ z / aRaw z 0 0)) • e1
  have ha00_ne_cl : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), aRaw z 0 0 ≠ 0 :=
    fun z hz ↦ (lt_of_lt_of_le hlam₀_pos (haRaw_props z (hsub_cl₃₄ hz)).2.2.1).ne'
  have hB₁_cont_cl : ContinuousOn B₁ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) := by
    have hc : ∀ r s : Fin 2,
        ContinuousOn (fun z ↦ aRaw z r s) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) :=
      fun r s ↦ ((continuousOn_pi.mp (continuousOn_pi.mp haRaw_cont r)) s).mono hsub_cl₃₄
    refine continuousOn_pi.mpr (forall_fin_two (continuousOn_pi.mpr (forall_fin_two ?_ ?_))
      (continuousOn_pi.mpr (forall_fin_two ?_ ?_)))
    · exact continuousOn_const
    · exact continuousOn_const
    · exact (continuousOn_const.mul (hc 0 1)).div (hc 0 0) ha00_ne_cl
    · exact (hc 1 1).div (hc 0 0) ha00_ne_cl
  refine ⟨B₁, F₁, hB₁_cont_cl.mono ball_subset_closedBall, ?_, ?_, ?_, ?_⟩
  · refine UniformlyEllipticOn.of_bounds hlam₀_pos hlam_le_Lam (fun {z} hz ξ ↦ ?_)
      (fun {z} hz η ξ ↦ ?_)
    · obtain ⟨hsym, _, ha00_lo, ha00_hi, _, _, hq_lo⟩ := haRaw_props z (hsub_Ω₃₄ hz)
      have ha00_pos : 0 < aRaw z 0 0 := lt_of_lt_of_le hlam₀_pos ha00_lo
      have hq_eq : (B₁ z).toQuadraticForm' ξ = (ξ ⬝ᵥ (aRaw z *ᵥ ξ)) / aRaw z 0 0 := by
        rw [Matrix.toQuadraticForm'_apply]
        simp only [B₁, Matrix.of_apply, dotProduct, mulVec, Fin.sum_univ_two,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        rw [← hsym]
        field_simp [ha00_pos.ne']
        ring
      rw [hq_eq]
      calc lam₀ * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (aRaw z *ᵥ ξ) := hq_lo ξ
        _ ≤ (ξ ⬝ᵥ (aRaw z *ᵥ ξ)) / aRaw z 0 0 :=
            le_div_self (le_trans (by positivity) (hq_lo ξ)) ha00_pos ha00_hi
    · obtain ⟨_, habs, ha00_lo, _, _, _, _⟩ := haRaw_props z (hsub_Ω₃₄ hz)
      have ha00_pos : 0 < aRaw z 0 0 := lt_of_lt_of_le hlam₀_pos ha00_lo
      have hent : ∀ p q : Fin 2, |B₁ z p q| ≤ 2 / lam₀ := by
        refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
        · simp only [B₁, Matrix.of_apply, ↓reduceIte]
          rw [abs_one]; exact (le_div_iff₀ hlam₀_pos).mpr (by linarith)
        · simp only [B₁, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          rw [abs_zero]; positivity
        · simp only [B₁, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos ha00_pos]
          exact (div_le_div_of_nonneg_left (by positivity) hlam₀_pos ha00_lo).trans
            (div_le_div_of_nonneg_right (by linarith [habs 0 1]) hlam₀_pos.le)
        · simp only [B₁, Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
          rw [abs_div, abs_of_pos ha00_pos]
          exact (div_le_div_of_nonneg_left (abs_nonneg _) hlam₀_pos ha00_lo).trans
            (div_le_div_of_nonneg_right ((habs 1 1).trans (by norm_num)) hlam₀_pos.le)
      simpa [Lam₀, show 2 * (2 / lam₀) = 4 / lam₀ by ring] using
        dotProduct_mulVec_fin_two_le (by positivity) hent η ξ
  · exact (((hpdΨ_cont.mono hsub_Ω₃₄).div
      (((continuousOn_pi.mp (continuousOn_pi.mp haRaw_cont 0)) 0).mono hsub_Ω₃₄)
      (fun z hz ↦ ha00_ne_cl z (ball_subset_closedBall hz))).neg).smul continuousOn_const
  · intro z hz
    have ha00_lo := (haRaw_props z (hsub_Ω₃₄ hz)).2.2.1
    have ha00_pos : 0 < aRaw z 0 0 := lt_of_lt_of_le hlam₀_pos ha00_lo
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos ha00_pos]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hlam₀_pos ha00_lo).trans
      (div_le_div_of_nonneg_right (hpdΨ_bd z (hsub_Ω₃₄ hz)) hlam₀_pos.le)
  · intro φ
    let term0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 0 * partialDeriv 0 w₁ z
    let term1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 1 *
        ((2 * aRaw z 0 1 / aRaw z 0 0) * partialDeriv 0 w₁ z +
          (aRaw z 1 1 / aRaw z 0 0) * partialDeriv 1 w₁ z)
    have hct1 : ContinuousOn
        (fun z ↦ (2 * aRaw z 0 1 / aRaw z 0 0) * partialDeriv 0 w₁ z +
          (aRaw z 1 1 / aRaw z 0 0) * partialDeriv 1 w₁ z)
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) :=
      (((continuousOn_pi.mp (continuousOn_pi.mp hB₁_cont_cl 1)) 0).mul
        ((ContDiffOn.partialDeriv hw₁_c2 isOpen_ball (m := 1) (by norm_num) 0).continuousOn.mono
          hsub_cl₃₄)).add
        (((continuousOn_pi.mp (continuousOn_pi.mp hB₁_cont_cl 1)) 1).mul
          ((ContDiffOn.partialDeriv hw₁_c2 isOpen_ball (m := 1) (by norm_num) 1).continuousOn.mono
            hsub_cl₃₄))
    have hsplit : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
          matrixBilinearForm (B₁ z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (∇ w₁ z) =
        (∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), term0 z) +
          ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), term1 z := by
      have hpt : ∀ z, matrixBilinearForm (B₁ z) (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) (∇ w₁ z) =
          term0 z + term1 z := fun z ↦ by
        dsimp only [term0, term1]
        rw [matrixBilinearForm_apply]
        simp only [B₁, Matrix.of_apply, dotProduct, mulVec, Fin.sum_univ_two,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, gradient_coord_apply]
        ring
      simp_rw [hpt]
      exact integral_add
        (integrableOn_grad_test_mul φ 0 ((ContDiffOn.partialDeriv hw₁_c2 isOpen_ball (m := 1)
          (by norm_num) 0).continuousOn.mono hsub_cl₃₄))
        (integrableOn_grad_test_mul φ 1 hct1)
    have hswap : ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4), term0 z =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4),
          (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 1 * partialDeriv 0 w₀ z := by
      have h1 : EqOn term0 (fun z ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z e0 *
          fderiv ℝ w₀ z e1) (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) := fun z hz ↦ by
        dsimp only [term0]
        rw [φ.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv,
          ← partialDeriv_apply, gradient_ofLp_apply, ← partialDeriv_apply,
          hw_comm_on z (hsub_Ω₃₄ hz)]
      have h2 : EqOn (fun z ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z e1 *
          fderiv ℝ w₀ z e0) (fun z ↦ (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 1 *
          partialDeriv 0 w₀ z) (ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) := fun z _ ↦ by
        dsimp only
        rw [φ.contDiff.differentiable (by simp) |>.differentiableAt.lineDeriv_eq_fderiv,
          ← partialDeriv_apply, gradient_ofLp_apply, ← partialDeriv_apply]
      exact (setIntegral_congr_fun isOpen_ball.measurableSet h1).trans
        ((integral_lineDeriv_fderiv_comm_of_contDiffOn_two (Omega := Ω₃₄)
          (hw₀_c2.mono hsub_Ω₃₄) e1 e0 φ).trans
          (setIntegral_congr_fun isOpen_ball.measurableSet h2))
    rw [hsplit, hswap, ← integral_add
      (integrableOn_grad_test_mul φ 1 ((ContDiffOn.partialDeriv hw₀_c2 isOpen_ball (m := 1)
        (by norm_num) 0).continuousOn.mono hsub_cl₃₄))
      (integrableOn_grad_test_mul φ 1 hct1), ← integral_neg]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    have ha00_ne_z : aRaw z 0 0 ≠ 0 := ha00_ne_cl z (ball_subset_closedBall hz)
    have hpde_z := differentiated_planar_lagrangianPhase_pde hU hpde k (hsub_Ω₃₄ hz)
    have hcomm_z := hw_comm_on z (hsub_Ω₃₄ hz)
    have hcomb : (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 1 * partialDeriv 0 w₀ z + term1 z =
        (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) z) 1 * (partialDeriv k Ψ z / aRaw z 0 0) := by
      dsimp only [term1]
      rw [← hcomm_z, ← hpde_z]
      field_simp [ha00_ne_z]
      ring
    rw [hcomb]
    dsimp only [F₁, e1]
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one]
    ring

private lemma unitBall_planar_hessian_holder {M₂ Mψ₁ : ℝ} (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁) :
    ∃ (γ C₀ : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C₀ ∧
      ∀ ⦃U Ψ : EuclideanSpace ℝ (Fin 2) → ℝ⦄,
        ContDiffOn ℝ 4 U (ball 0 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖coordHessianMatrix U x‖ ≤ M₂) →
        ContDiffOn ℝ 2 Ψ (ball 0 1) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖∇ Ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          lagrangianPhase (coordHessianMatrix U x) = Ψ x) →
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
            ‖coordHessianMatrix U x - coordHessianMatrix U y‖ ≤ C₀ * ‖x - y‖ ^ γ := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  set lam₀ : ℝ := 1 / (1 + (2 * M₂) ^ 2)
  have hlam₀_pos : 0 < lam₀ := by dsimp only [lam₀]; positivity
  set Lam₀ : ℝ := 4 / lam₀
  obtain ⟨α, C_DG, hα_pos, _, hC_DG_pos, hDG⟩ :=
    exists_holderOnWith_preciseRepresentative_of_divergence_memLp (mu := volume) (ι := Fin 2)
      (lam := lam₀) (Lam := Lam₀) (q := 4) (by norm_num)
      (by simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num)
  set vol₃₄ : ℝ := (volume (ball (0 : E₂) (3 / 4))).toReal
  have _hvol_nn : 0 ≤ vol₃₄ := ENNReal.toReal_nonneg
  set B_N : ℝ := (1 / 8 : ℝ) ^ (-(2 : ℝ) / 2) * (M₂ * Real.sqrt vol₃₄) +
    (1 / 8 : ℝ) ^ (1 - (2 : ℝ) / 4) * ((Mψ₁ / lam₀) * vol₃₄ ^ (1 / 4 : ℝ)) / lam₀
  set C₀ : ℝ := C_DG * (1 / 8 : ℝ) ^ (-(α : ℝ)) * B_N + 1
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀, B_N]; positivity
  set γ : ℝ := min (α : ℝ) (1 / 2)
  have hγ_pos : 0 < γ := lt_min (NNReal.coe_pos.mpr hα_pos) (by norm_num)
  have hγ_lt1 : γ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hC₀_ge : C_DG * (1 / 8 : ℝ) ^ (-(α : ℝ)) * B_N ≤ C₀ := by dsimp only [C₀]; linarith
  refine ⟨γ, C₀, hγ_pos, hγ_lt1, hC₀_pos, ?_⟩
  intro U Ψ hU hM₂_U hΨ hMψ₁_Ψ hpde x hx y hy
  rw [Matrix.norm_le_iff (by positivity)]
  intro i k
  have hw_c3 : ContDiffOn ℝ 3 (partialDeriv k U) (ball 0 1) :=
    ContDiffOn.partialDeriv hU isOpen_ball (m := 3) (by norm_num) k
  revert i
  refine forall_fin_two ?_ ?_
  · obtain ⟨B₀, F₀, hB₀_cont, hB₀_ell, hF₀_cont, hF₀_bd, htest₀⟩ :=
      planar_divergence_reduction_zero hU hM₂_U hΨ hMψ₁_Ψ hpde k
    simpa [Matrix.sub_apply, coordHessianMatrix_apply] using
      planar_divergence_entry_holder hlam₀_pos hM₂ hMψ₁ hα_pos hC_DG_pos hγ_pos (min_le_left _ _)
        hDG hC₀_ge (ContDiffOn.partialDeriv hw_c3 isOpen_ball (m := 2) (by norm_num) 0)
        (fun z hz ↦ by
          simpa [← coordHessianMatrix_apply, Real.norm_eq_abs] using
            (Matrix.norm_apply_le_norm (coordHessianMatrix U z)).trans (hM₂_U z hz))
        hB₀_cont hB₀_ell hF₀_cont hF₀_bd htest₀ hx hy
  · obtain ⟨B₁, F₁, hB₁_cont, hB₁_ell, hF₁_cont, hF₁_bd, htest₁⟩ :=
      planar_divergence_reduction_one hU hM₂_U hΨ hMψ₁_Ψ hpde k
    simpa [Matrix.sub_apply, coordHessianMatrix_apply] using
      planar_divergence_entry_holder hlam₀_pos hM₂ hMψ₁ hα_pos hC_DG_pos hγ_pos (min_le_left _ _)
        hDG hC₀_ge (ContDiffOn.partialDeriv hw_c3 isOpen_ball (m := 2) (by norm_num) 1)
        (fun z hz ↦ by
          simpa [← coordHessianMatrix_apply, Real.norm_eq_abs] using
            (Matrix.norm_apply_le_norm (coordHessianMatrix U z)).trans (hM₂_U z hz))
        hB₁_cont hB₁_ell hF₁_cont hF₁_bd htest₁ hx hy

private lemma hessianMatrix_comp_add_smul_inv_sq {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 2 u (ball x₀ r))
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    coordHessianMatrix (fun z ↦ r⁻¹ ^ 2 * u (x₀ + r • z)) y =
      coordHessianMatrix u (x₀ + r • y) := by
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ x₀ + r • z
  let s : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hmap : ∀ {z}, z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 → T z ∈ ball x₀ r := fun {z} hz ↦ by
    rw [mem_ball, dist_zero_right] at hz
    rw [mem_ball, dist_eq_norm, show T z - x₀ = r • z by simp [T], norm_smul,
      Real.norm_of_nonneg hr.le]
    nlinarith
  have hpd1 : ∀ (j : Fin n) z, z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      partialDeriv j (fun w ↦ r⁻¹ ^ 2 * u (T w)) z = r⁻¹ * partialDeriv j u (T z) :=
    fun j z hz ↦ by
      have hd : DifferentiableAt ℝ u (T z) :=
        (hu.contDiffAt (isOpen_ball.mem_nhds (hmap hz))).differentiableAt (by norm_num)
      have hT : HasFDerivAt T s z := (s.hasFDerivAt (x := z)).const_add x₀
      have hc := (hd.hasFDerivAt.comp z hT).const_mul (r⁻¹ ^ 2)
      rw [partialDeriv_apply]
      change fderiv ℝ (fun y ↦ r⁻¹ ^ 2 * (u ∘ T) y) z (EuclideanSpace.single j 1) = _
      rw [hc.fderiv, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      change r⁻¹ ^ 2 * (fderiv ℝ u (T z) (r • EuclideanSpace.single j 1)) =
        r⁻¹ * partialDeriv j u (T z)
      rw [map_smul, smul_eq_mul, partialDeriv_apply]
      field_simp [hr.ne']
  ext i j
  have hev : partialDeriv j (fun w ↦ r⁻¹ ^ 2 * u (T w)) =ᶠ[𝓝 y]
      fun z ↦ r⁻¹ * partialDeriv j u (T z) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hpd1 j z hz
  have hd_pd : DifferentiableAt ℝ (partialDeriv j u) (T y) :=
    (ContDiffAt.partialDeriv (hu.contDiffAt (isOpen_ball.mem_nhds (hmap hy)))
      (m := 1) (by norm_num) j).differentiableAt one_ne_zero
  have hT : HasFDerivAt T s y := (s.hasFDerivAt (x := y)).const_add x₀
  have hc2 := (hd_pd.hasFDerivAt.comp y hT).const_mul r⁻¹
  rw [coordHessianMatrix_apply, partialDeriv_congr_nhds i hev, partialDeriv_apply]
  change fderiv ℝ (fun z ↦ r⁻¹ * (partialDeriv j u ∘ T) z) y (EuclideanSpace.single i 1) =
    coordHessianMatrix u (T y) i j
  rw [hc2.fderiv, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change r⁻¹ * (fderiv ℝ (partialDeriv j u) (T y) (r • EuclideanSpace.single i 1)) =
    coordHessianMatrix u (T y) i j
  rw [map_smul, smul_eq_mul, ← partialDeriv_apply, ← coordHessianMatrix_apply]
  field_simp [hr.ne']

/-- **Nirenberg's two-dimensional interior $C^{2,\gamma}$ theorem for the Lagrangian phase
equation**: for any uniform Hessian bound `M₂ ≥ 0` and scale-invariant gradient phase bound
`Mψ₁ ≥ 0` (with **no** sign, supercriticality, concavity, or second-derivative hypothesis on `ψ`),
there exist universal constants `γ ∈ (0, 1)` and `C_EK > 0` such that every `C⁴` solution `u` of
`lagrangianPhase (coordHessianMatrix u x) = ψ x` on `ball x₀ r ⊆ ℝ²` (`r > 0`) with
`‖coordHessianMatrix u x‖ ≤ M₂` and `r * ‖∇ ψ x‖ ≤ Mψ₁` satisfies
`‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ C_EK * (‖x - y‖ / r) ^ γ` on
`closedBall x₀ (r / 2)`. -/
theorem exists_planar_lagrangianPhase_c2Holder_bound {M₂ Mψ₁ : ℝ}
    (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁) :
    ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin 2)⦄ ⦃r : ℝ⦄
        ⦃u ψ : EuclideanSpace ℝ (Fin 2) → ℝ⦄,
        0 < r → ContDiffOn ℝ 4 u (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ‖coordHessianMatrix u x‖ ≤ M₂) →
        ContDiffOn ℝ 2 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, r * ‖∇ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ C_EK * (‖x - y‖ / r) ^ γ := by
  obtain ⟨γ, C₀, hγ0, hγ1, hC₀, hUnit⟩ := unitBall_planar_hessian_holder hM₂ hMψ₁
  refine ⟨γ, 4 * C₀, hγ0, hγ1, by positivity, ?_⟩
  intro x₀ r u ψ hr hu hM₂_u hψ hMψ₁_ψ hpde x hx y hy
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ x₀ + r • z
  have hT_cd : ContDiff ℝ ⊤ T :=
    contDiff_const.add (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  have hT_maps : MapsTo T (ball 0 1) (ball x₀ r) := fun z hz ↦ by
    rw [mem_ball, dist_zero_right] at hz
    rw [mem_ball, dist_eq_norm, show T z - x₀ = r • z by simp [T], norm_smul,
      Real.norm_of_nonneg hr.le]
    nlinarith
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ r⁻¹ ^ 2 * u (T z)
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ψ (T z)
  have hU_c4 : ContDiffOn ℝ 4 U (ball 0 1) :=
    contDiffOn_const.mul (hu.comp (hT_cd.of_le le_top).contDiffOn hT_maps)
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ (ball 0 1) :=
    hψ.comp (hT_cd.of_le le_top).contDiffOn hT_maps
  have hΨ_grad : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖∇ Ψ z‖ ≤ Mψ₁ := fun z hz ↦ by
    have hd : DifferentiableAt ℝ ψ (T z) :=
      (hψ.contDiffAt (isOpen_ball.mem_nhds (hT_maps hz))).differentiableAt (by norm_num)
    let s : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have hT_fd : HasFDerivAt T s z := (s.hasFDerivAt (x := z)).const_add x₀
    have hgrad_eq : ∇ Ψ z = r • ∇ ψ (T z) := by
      ext j
      rw [PiLp.smul_apply, smul_eq_mul, gradient_coord_apply, gradient_coord_apply,
        partialDeriv_apply]
      change fderiv ℝ (ψ ∘ T) z (EuclideanSpace.single j 1) = r * partialDeriv j ψ (T z)
      rw [(hd.hasFDerivAt.comp z hT_fd).fderiv, ContinuousLinearMap.comp_apply]
      change fderiv ℝ ψ (T z) (r • EuclideanSpace.single j 1) = r * partialDeriv j ψ (T z)
      rw [map_smul, smul_eq_mul, partialDeriv_apply]
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg hr.le]
    exact hMψ₁_ψ (T z) (hT_maps hz)
  have hH_eq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      coordHessianMatrix U z = coordHessianMatrix u (T z) := fun z hz ↦
    hessianMatrix_comp_add_smul_inv_sq hr (hu.of_le (by norm_num)) hz
  let x' : EuclideanSpace ℝ (Fin 2) := r⁻¹ • (x - x₀)
  let y' : EuclideanSpace ℝ (Fin 2) := r⁻¹ • (y - x₀)
  have hx'_mem : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hx_d : ‖x - x₀‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
    exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  have hy'_mem : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hy_d : ‖y - x₀‖ ≤ r / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
    exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  have hTx' : T x' = x := by simp [T, x', smul_smul, mul_inv_cancel₀ hr.ne']
  have hTy' : T y' = y := by simp [T, y', smul_smul, mul_inv_cancel₀ hr.ne']
  have hsub_cl : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hH_bound := hUnit hU_c4 (fun z hz ↦ by rw [hH_eq z hz]; exact hM₂_u (T z) (hT_maps hz))
    hΨ_c2 hΨ_grad (fun z hz ↦ by rw [hH_eq z hz]; exact hpde (T z) (hT_maps hz))
    x' hx'_mem y' hy'_mem
  rw [hH_eq x' (hsub_cl hx'_mem), hH_eq y' (hsub_cl hy'_mem), hTx', hTy'] at hH_bound
  have hx'_sub_y' : ‖x' - y'‖ = ‖x - y‖ / r := by
    rw [show x' - y' = r⁻¹ • (x - y) by simp [x', y', ← smul_sub],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]
  rw [hx'_sub_y'] at hH_bound
  rw [← TauCeti.norm_fderiv_fderiv_sub]
  let D := fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y
  have hD_mat : bilinToMatrix D = coordHessianMatrix u x - coordHessianMatrix u y := by
    have hsub_r : closedBall x₀ (r / 2) ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
    have hx_mat := bilinToMatrix_fderiv_fderiv_eq_hessianMatrix
      ((hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds (hsub_r hx)))
    have hy_mat := bilinToMatrix_fderiv_fderiv_eq_hessianMatrix
      ((hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds (hsub_r hy)))
    ext p q
    rw [Matrix.sub_apply, ← hx_mat, ← hy_mat]
    simp [D, bilinToMatrix_apply]
  have hD_le : ‖D‖ ≤ 4 * ‖coordHessianMatrix u x - coordHessianMatrix u y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hv : v = v 0 • e0 + v 1 • e1 := by
      ext j; revert j; exact forall_fin_two (by simp [e0, e1]) (by simp [e0, e1])
    have hw : w = w 0 • e0 + w 1 • e1 := by
      ext j; revert j; exact forall_fin_two (by simp [e0, e1]) (by simp [e0, e1])
    have hD_ent : ∀ p q : Fin 2,
        D (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
          (coordHessianMatrix u x - coordHessianMatrix u y) p q := fun p q ↦ by
      rw [← bilinToMatrix_apply D p q, hD_mat]
    have hbilin : D v w = ∑ p : Fin 2, ∑ q : Fin 2,
        v p * (coordHessianMatrix u x - coordHessianMatrix u y) p q * w q := by
      conv_lhs => rw [hv, hw]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two]
      dsimp only [e0, e1]
      rw [hD_ent 0 0, hD_ent 0 1, hD_ent 1 0, hD_ent 1 1]
      ring
    rw [hbilin, Real.norm_eq_abs]
    have hpq : ∀ p q : Fin 2,
        |v p * (coordHessianMatrix u x - coordHessianMatrix u y) p q * w q| ≤
          ‖coordHessianMatrix u x - coordHessianMatrix u y‖ * ‖v‖ * ‖w‖ := fun p q ↦ by
      rw [abs_mul, abs_mul]
      have hv_p : |v p| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p
      have hw_q : |w q| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w q
      have hm_pq : |(coordHessianMatrix u x - coordHessianMatrix u y) p q| ≤
          ‖coordHessianMatrix u x - coordHessianMatrix u y‖ := by
        simpa [Real.norm_eq_abs] using
          Matrix.norm_apply_le_norm (coordHessianMatrix u x - coordHessianMatrix u y)
      calc |v p| * |(coordHessianMatrix u x - coordHessianMatrix u y) p q| * |w q|
          ≤ (‖v‖ * ‖coordHessianMatrix u x - coordHessianMatrix u y‖) * ‖w‖ :=
            mul_le_mul (mul_le_mul hv_p hm_pq (abs_nonneg _) (norm_nonneg _)) hw_q
              (abs_nonneg _) (by positivity)
        _ = ‖coordHessianMatrix u x - coordHessianMatrix u y‖ * ‖v‖ * ‖w‖ := by ring
    calc |∑ p : Fin 2, ∑ q : Fin 2,
            v p * (coordHessianMatrix u x - coordHessianMatrix u y) p q * w q|
        ≤ ∑ p : Fin 2, ∑ q : Fin 2,
            |v p * (coordHessianMatrix u x - coordHessianMatrix u y) p q * w q| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _p : Fin 2, ∑ _q : Fin 2,
            ‖coordHessianMatrix u x - coordHessianMatrix u y‖ * ‖v‖ * ‖w‖ :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpq p q
      _ = 4 * ‖coordHessianMatrix u x - coordHessianMatrix u y‖ * ‖v‖ * ‖w‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  calc ‖D‖ ≤ 4 * ‖coordHessianMatrix u x - coordHessianMatrix u y‖ := hD_le
    _ ≤ 4 * (C₀ * (‖x - y‖ / r) ^ γ) := mul_le_mul_of_nonneg_left hH_bound (by norm_num)
    _ = (4 * C₀) * (‖x - y‖ / r) ^ γ := by ring

/-- **Critical interior $C^{2,\gamma}$ regularity across all dimensions `n : ℕ`**:
combines subsingleton triviality at `n = 0`, the 1D `tan ∘ ψ` estimate at `n = 1`
(`critical_c2Holder_dim_one`), Nirenberg's planar divergence estimate at `n = 2`
(`exists_planar_lagrangianPhase_c2Holder_bound`), and critical Evans–Krylov regularity at `n ≥ 3`
(`critical_c2Holder_of_three_le`). -/
theorem exists_critical_lagrangianPhase_c2Holder_bound (n : ℕ) {M₂ Mψ₁ Mψ₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hMψ₁ : 0 ≤ Mψ₁) (hMψ₂ : 0 ≤ Mψ₂) :
    ∃ (γ C_EK : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < C_EK ∧
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin n)⦄ ⦃r : ℝ⦄ ⦃u ψ : EuclideanSpace ℝ (Fin n) → ℝ⦄,
        0 < r → ContDiffOn ℝ 4 u (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ‖coordHessianMatrix u x‖ ≤ M₂) → ContDiffOn ℝ 2 ψ (ball x₀ r) →
        (∀ x ∈ ball x₀ r, ((n : ℝ) - 2) * (Real.pi / 2) ≤ ψ x) →
        (∀ x ∈ ball x₀ r, r * ‖∇ ψ x‖ ≤ Mψ₁) →
        (∀ x ∈ ball x₀ r, r ^ 2 * ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ Mψ₂) →
        (∀ x ∈ ball x₀ r, lagrangianPhase (coordHessianMatrix u x) = ψ x) →
        ∀ x ∈ closedBall x₀ (r / 2), ∀ y ∈ closedBall x₀ (r / 2),
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤ C_EK * (‖x - y‖ / r) ^ γ := by
  match n with
  | 0 =>
    refine ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ x _ y _
    rw [Subsingleton.elim x y, sub_self, norm_zero]
    positivity
  | 1 =>
    obtain ⟨γ, C_EK, hγ0, hγ1, hC_EK, hbd⟩ := critical_c2Holder_dim_one hM₂ hMψ₁
    exact ⟨γ, C_EK, hγ0, hγ1, hC_EK, fun _ _ _ _ hr hu hM₂_u hψ _ hMψ₁_ψ _ hpde ↦
      hbd hr (hu.of_le (by norm_num)) hM₂_u (hψ.of_le (by norm_num)) hMψ₁_ψ hpde⟩
  | 2 =>
    obtain ⟨γ, C_EK, hγ0, hγ1, hC_EK, hbd⟩ :=
      exists_planar_lagrangianPhase_c2Holder_bound hM₂ hMψ₁
    exact ⟨γ, C_EK, hγ0, hγ1, hC_EK, fun _ _ _ _ hr hu hM₂_u hψ _ hMψ₁_ψ _ hpde ↦
      hbd hr hu hM₂_u hψ hMψ₁_ψ hpde⟩
  | m + 3 => exact critical_c2Holder_of_three_le m hM₂ hMψ₁ hMψ₂

/-- Concrete non-harmonic variable-phase planar benchmark witness on `ball 0 1 ⊆ ℝ²`:
`u(x) = (1 / 6) x₀³ + (1 / 2) x₁²` has non-constant Hessian `diag(x₀, 1)`, solves
`lagrangianPhase (coordHessianMatrix u x) = arctan(x₀) + π / 4 > 0` on `ball 0 1`, satisfies
`‖coordHessianMatrix u x‖ = 1` and `‖∇ ψ x‖ ≤ 1`, and obeys the uniform $C^{2,\gamma}$ bound of
`exists_planar_lagrangianPhase_c2Holder_bound`. -/
private theorem planar_lagrangianPhase_c2Holder_witness :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 6 : ℝ) * (x 0) ^ 3 + (1 / 2 : ℝ) * (x 1) ^ 2
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.arctan (x 0) + Real.pi / 4
    ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ ψ ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        0 < ψ x ∧ ‖coordHessianMatrix u x‖ = 1 ∧ ‖∇ ψ x‖ ≤ 1 ∧
          lagrangianPhase (coordHessianMatrix u x) = ψ x) ∧
      coordHessianMatrix u 0 ≠ coordHessianMatrix u (EuclideanSpace.single 0 (1 / 2 : ℝ)) := by
  intro u ψ
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hu_cd : ContDiff ℝ ⊤ u :=
    (contDiff_const.mul (p0.contDiff.pow 3)).add (contDiff_const.mul (p1.contDiff.pow 2))
  have hψ_cd : ContDiff ℝ ⊤ ψ := (Real.contDiff_arctan.comp p0.contDiff).add contDiff_const
  have hfd_u : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ u x = ((1 / 2 : ℝ) * (x 0) ^ 2) • p0 + (x 1) • p1 := fun x ↦ by
    have h : HasFDerivAt u _ x :=
      (((p0.hasFDerivAt (x := x)).pow 3).const_mul (1 / 6 : ℝ)).add
        (((p1.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ))
    rw [h.fderiv]; ext v
    simp only [p0, p1, PiLp.proj_apply, add_apply, smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul]
    ring
  have hpd0 : ∀ x, partialDeriv 0 u x = (1 / 2 : ℝ) * (p0 x) ^ 2 := fun x ↦ by
    rw [partialDeriv_apply, hfd_u x]; simp [p0, p1]
  have hpd1 : ∀ x, partialDeriv 1 u x = p1 x := fun x ↦ by
    rw [partialDeriv_apply, hfd_u x]; simp [p0, p1]
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2),
      coordHessianMatrix u x = Matrix.diagonal ![x 0, 1] := fun x ↦ by
    have hd0 : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * (p0 y) ^ 2) ((x 0) • p0) x := by
      refine (((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [p0, PiLp.proj_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      ring
    ext i j
    revert i j
    refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
    · rw [coordHessianMatrix_apply, partialDeriv_congr_nhds 0 (Eventually.of_forall hpd0),
        partialDeriv_apply, hd0.fderiv]
      simp [p0]
    · rw [coordHessianMatrix_apply, partialDeriv_congr_nhds 0 (Eventually.of_forall hpd1),
        partialDeriv_apply, (p1.hasFDerivAt (x := x)).fderiv]
      simp [p1]
    · rw [coordHessianMatrix_apply, partialDeriv_congr_nhds 1 (Eventually.of_forall hpd0),
        partialDeriv_apply, hd0.fderiv]
      simp [p0]
    · rw [coordHessianMatrix_apply, partialDeriv_congr_nhds 1 (Eventually.of_forall hpd1),
        partialDeriv_apply, (p1.hasFDerivAt (x := x)).fderiv]
      simp [p1]
  refine ⟨hu_cd, hψ_cd, fun x hx ↦ ?_, ?_⟩
  · have hx0_le : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hx0_lt : |x 0| < 1 := hx0_le.trans_lt (mem_ball_zero_iff.mp hx)
    have hψ_pos : 0 < ψ x := by
      have hgt : -(Real.pi / 4) < Real.arctan (x 0) := by
        rw [← Real.arctan_one, ← Real.arctan_neg]
        exact Real.arctan_strictMono (neg_lt_of_abs_lt hx0_lt)
      dsimp only [ψ]; linarith
    have hH_norm : ‖coordHessianMatrix u x‖ = 1 := by
      rw [hhess x]
      refine le_antisymm ?_ ?_
      · rw [Matrix.norm_le_iff zero_le_one]
        exact forall_fin_two
          (forall_fin_two (by simp [Real.norm_eq_abs, hx0_lt.le]) (by simp))
          (forall_fin_two (by simp) (by simp))
      · simpa using Matrix.norm_apply_le_norm (Matrix.diagonal ![x 0, (1 : ℝ)]) (i := 1) (j := 1)
    have hgrad_ψ : ‖∇ ψ x‖ ≤ 1 := by
      have hfd_ψ : HasFDerivAt ψ ((1 / (1 + (x 0) ^ 2)) • p0) x := by
        refine (((Real.hasDerivAt_arctan (x 0)).hasFDerivAt.comp x
          (p0.hasFDerivAt (x := x))).add_const (Real.pi / 4)).congr_fderiv ?_
        ext v; simp [p0, smul_eq_mul, mul_comm]
      rw [TauCeti.norm_gradient_eq_norm_fderiv, hfd_ψ.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + x 0 ^ 2))]
      exact mul_le_mul (div_le_self zero_le_one (by nlinarith [sq_nonneg (x 0)]))
        (by simpa [p0, Real.norm_eq_abs] using PiLp.norm_apply_le v 0) (abs_nonneg _)
        zero_le_one
    have hpde_x : lagrangianPhase (coordHessianMatrix u x) = ψ x := by
      rw [hhess x, lagrangianPhase_diagonal, Fin.sum_univ_two]
      simp [ψ, Real.arctan_one]
    exact ⟨hψ_pos, hH_norm, hgrad_ψ, hpde_x⟩
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    rw [hhess, hhess] at h00
    simp at h00

end PlanarNirenberg

end PaperLib.PDE
