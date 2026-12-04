module

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.Analysis.PDE.TuringInstability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Planar Poincaré–Andronov–Hopf Bifurcation

Domain-agnostic infrastructure under standard Lean axioms for planar Poincaré–Andronov–Hopf
bifurcations of one-parameter autonomous planar differential systems `x'(t) = F(μ, x(t))`:
planar `2 × 2` matrix equivalences, complex-conjugate focus eigenvalues, implicit equilibrium
continuation and stability exchange, smooth parameter dependence for nonautonomous Picard equations
on `C(Icc (0 : ℝ) 1, E)`, planar Poincaré–Andronov–Hopf periodic-orbit bifurcation theorems, and
supercritical normal-form and transversality-sharpness witnesses.

## Main declarations
- `ODE.prodMatrixCLM_comp`, `ODE.prodMatrixCLE`, `ODE.isInvertible_prodMatrixCLM`,
  `ODE.isInvertible_prodMatrixCLM_iff`, `ODE.planarFocusEigenvaluePlus`,
  `ODE.planarFocusEigenvalueMinus`, `ODE.charpoly_eval_eq_zero_iff_planarFocusEigenvalue`.
- `ODE.planarEquilibriumBranch`, `ODE.exists_planarHopf_equilibrium_branch`,
  `ODE.eventuallyEq_planarEquilibriumBranch_of_continuousAt`,
  `ODE.exists_planarHopf_stability_exchange_of_pos`,
  `ODE.exists_planarHopf_stability_exchange_of_neg`, `ODE.exists_contDiffOn_nonaut_picard_solution`.
- `ODE.exists_planarHopf_periodic_family_along_of_add_two`,
  `ODE.exists_planarHopf_periodic_family_along`,
  `ODE.exists_planarHopf_periodic_family_of_add_two`,
  `ODE.exists_planarHopf_periodic_family`, `ODE.exists_planarHopf_periodic_family_const`.
- `ODE.planarHopfNormalFormField`, `ODE.planarHopfNormalFormJacobian`,
  `ODE.exists_planarHopf_normalForm_witness`, `ODE.planarDegenerateFocusField`,
  `ODE.planarDegenerateFocusJacobian`, `ODE.eq_zero_of_periodic_planarDegenerateFocusField`,
  `ODE.not_exists_nonconst_periodic_planarDegenerateFocusField`.
-/

@[expose] public section
noncomputable section
open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff NNReal unitInterval
namespace ODE
/-! ### 1. Planar Matrix Operators, Focus Eigenvalues, Equilibrium Branch, and Stability -/
section MatrixAndEigenvalues

/-- Composition of `ODE.prodMatrixCLM` corresponds to `2 × 2` matrix multiplication. -/
theorem prodMatrixCLM_comp (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    (prodMatrixCLM M).comp (prodMatrixCLM N) = prodMatrixCLM (M * N) := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, prodMatrixCLM_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue]; ext <;> ring

/-- Continuous linear equivalence on `ℝ × ℝ` induced by `M : Matrix (Fin 2) (Fin 2) ℝ` when
`M.det ≠ 0`. -/
def prodMatrixCLE (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (prodMatrixCLM M) (prodMatrixCLM M⁻¹)
    (fun p ↦ by
      have h := DFunLike.congr_fun (prodMatrixCLM_comp M⁻¹ M) p
      rwa [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), prodMatrixCLM_one] at h)
    (fun p ↦ by
      have h := DFunLike.congr_fun (prodMatrixCLM_comp M M⁻¹) p
      rwa [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), prodMatrixCLM_one] at h)
theorem prodMatrixCLE_def (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det ≠ 0) :
    (prodMatrixCLE M hdet : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = prodMatrixCLM M := rfl
@[simp, grind =] theorem prodMatrixCLE_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det ≠ 0)
    (p : ℝ × ℝ) : prodMatrixCLE M hdet p = prodMatrixCLM M p := rfl
@[simp, grind =] theorem prodMatrixCLE_symm_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det ≠ 0)
    (p : ℝ × ℝ) : (prodMatrixCLE M hdet).symm p = prodMatrixCLM M⁻¹ p := rfl

/-- If `M.det ≠ 0`, then `ODE.prodMatrixCLM M` is invertible on `ℝ × ℝ`. -/
theorem isInvertible_prodMatrixCLM {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det ≠ 0) :
    (prodMatrixCLM M).IsInvertible := ⟨prodMatrixCLE M hdet, rfl⟩

/-- `ODE.prodMatrixCLM M` is invertible on `ℝ × ℝ` if and only if `M.det ≠ 0`. -/
theorem isInvertible_prodMatrixCLM_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    (prodMatrixCLM M).IsInvertible ↔ M.det ≠ 0 := by
  refine ⟨fun ⟨e, he⟩ hdet ↦ ?_, isInvertible_prodMatrixCLM⟩
  have hinj : Function.Injective (prodMatrixCLM M) := he ▸ e.injective
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by simpa only [Matrix.det_fin_two] using hdet
  have hkill : ∀ v : ℝ × ℝ, v ≠ 0 → prodMatrixCLM M v = 0 → False := fun v hv hMv ↦
    hv (hinj (hMv.trans (map_zero _).symm))
  by_cases h0 : M 0 0 = 0 ∧ M 0 1 = 0
  · by_cases h1 : M 1 0 = 0 ∧ M 1 1 = 0
    · exact hkill (1, 0) (by simp) (by simp [prodMatrixCLM_apply, h0.1, h0.2, h1.1, h1.2])
    · exact hkill (M 1 1, -M 1 0)
        (fun hc ↦ h1 ⟨neg_eq_zero.mp (congrArg Prod.snd hc), congrArg Prod.fst hc⟩)
        (by ext <;> simp [prodMatrixCLM_apply, h0.1, h0.2]; ring)
  · exact hkill (M 0 1, -M 0 0)
      (fun hc ↦ h0 ⟨neg_eq_zero.mp (congrArg Prod.snd hc), congrArg Prod.fst hc⟩)
      (by ext <;> simp [prodMatrixCLM_apply] <;> [ring; linarith])

/-- Upper complex-conjugate eigenvalue `M.trace / 2 + i * √(M.det - (M.trace / 2) ^ 2)` of `M` in
the subdiscriminant regime `M.trace ^ 2 ≤ 4 * M.det` (outside which `Real.sqrt` returns `0`). -/
def planarFocusEigenvaluePlus (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((M.trace / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt (M.det - (M.trace / 2) ^ 2) : ℂ)
theorem planarFocusEigenvaluePlus_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    planarFocusEigenvaluePlus M =
      ((M.trace / 2 : ℝ) : ℂ) + Complex.I * (Real.sqrt (M.det - (M.trace / 2) ^ 2) : ℂ) := rfl

/-- Lower complex-conjugate eigenvalue `M.trace / 2 - i * √(M.det - (M.trace / 2) ^ 2)` of `M` in
the subdiscriminant regime `M.trace ^ 2 ≤ 4 * M.det` (outside which `Real.sqrt` returns `0`). -/
def planarFocusEigenvalueMinus (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((M.trace / 2 : ℝ) : ℂ) - Complex.I * (Real.sqrt (M.det - (M.trace / 2) ^ 2) : ℂ)
theorem planarFocusEigenvalueMinus_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    planarFocusEigenvalueMinus M =
      ((M.trace / 2 : ℝ) : ℂ) - Complex.I * (Real.sqrt (M.det - (M.trace / 2) ^ 2) : ℂ) := rfl
@[simp, grind =] theorem planarFocusEigenvaluePlus_re (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (planarFocusEigenvaluePlus M).re = M.trace / 2 := by simp [planarFocusEigenvaluePlus_def]
@[simp, grind =] theorem planarFocusEigenvaluePlus_im (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (planarFocusEigenvaluePlus M).im = Real.sqrt (M.det - (M.trace / 2) ^ 2) := by
  simp [planarFocusEigenvaluePlus_def]
@[simp, grind =] theorem planarFocusEigenvalueMinus_re (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (planarFocusEigenvalueMinus M).re = M.trace / 2 := by simp [planarFocusEigenvalueMinus_def]
@[simp, grind =] theorem planarFocusEigenvalueMinus_im (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (planarFocusEigenvalueMinus M).im = -Real.sqrt (M.det - (M.trace / 2) ^ 2) := by
  simp [planarFocusEigenvalueMinus_def]
@[simp, grind =] theorem conj_planarFocusEigenvaluePlus (M : Matrix (Fin 2) (Fin 2) ℝ) :
    starRingEnd ℂ (planarFocusEigenvaluePlus M) = planarFocusEigenvalueMinus M := by
  apply Complex.ext <;> simp

/-- Under `M.trace ^ 2 < 4 * M.det`, the upper focus eigenvalue has positive imaginary part. -/
theorem planarFocusEigenvaluePlus_im_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 < 4 * M.det) : 0 < (planarFocusEigenvaluePlus M).im := by
  rw [planarFocusEigenvaluePlus_im]; exact Real.sqrt_pos.mpr (by linarith)

/-- In the subdiscriminant regime `M.trace ^ 2 ≤ 4 * M.det`, the roots of the complexified
characteristic polynomial of `M` are `planarFocusEigenvaluePlus M` and
`planarFocusEigenvalueMinus M`. -/
theorem charpoly_eval_eq_zero_iff_planarFocusEigenvalue {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : M.trace ^ 2 ≤ 4 * M.det) (z : ℂ) :
    (M.map Complex.ofReal).charpoly.eval z = 0 ↔
      z = planarFocusEigenvaluePlus M ∨ z = planarFocusEigenvalueMinus M := by
  set s : ℝ := Real.sqrt (M.det - (M.trace / 2) ^ 2)
  have hs : (s : ℂ) ^ 2 = (M.det : ℂ) - ((M.trace : ℂ) / 2) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hchar : (M.map Complex.ofReal).charpoly.eval z = z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) :=
    by rw [Matrix.charpoly_fin_two]; simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hprod : (z - planarFocusEigenvaluePlus M) * (z - planarFocusEigenvalueMinus M) =
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) := by
    rw [planarFocusEigenvaluePlus_def, planarFocusEigenvalueMinus_def]
    change (z - (((M.trace / 2 : ℝ) : ℂ) + Complex.I * (s : ℂ))) *
      (z - (((M.trace / 2 : ℝ) : ℂ) - Complex.I * (s : ℂ))) = _
    push_cast; linear_combination hs - (s : ℂ) ^ 2 * Complex.I_sq
  rw [hchar, ← hprod, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- At `M.trace = 0`, `planarFocusEigenvaluePlus M = i * √(M.det)`. -/
theorem planarFocusEigenvaluePlus_of_trace_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) : planarFocusEigenvaluePlus M = Complex.I * (Real.sqrt M.det : ℂ) := by
  simp [planarFocusEigenvaluePlus_def, htr]
/-- At `M.trace = 0`, `planarFocusEigenvalueMinus M = -i * √(M.det)`. -/
theorem planarFocusEigenvalueMinus_of_trace_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace = 0) : planarFocusEigenvalueMinus M = -Complex.I * (Real.sqrt M.det : ℂ) := by
  simp [planarFocusEigenvalueMinus_def, htr]
end MatrixAndEigenvalues
section EquilibriumBranchAndStability

/-- Implicit equilibrium branch `μ ↦ e(μ)` of `F : ℝ × (ℝ × ℝ) → ℝ × ℝ` anchored at `(μ₀, x₀)`:
equals the implicit function solving `F(μ, e(μ)) = F(μ₀, x₀)` with `e(μ₀) = x₀` when `F` is `C¹`
at `(μ₀, x₀)` with invertible spatial derivative, and defaults to `x₀` otherwise. -/
def planarEquilibriumBranch (F : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) (μ : ℝ) : ℝ × ℝ :=
  @dite _ (ContDiffAt ℝ 1 F (μ₀, x₀) ∧
      (fderiv ℝ F (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible)
    (Classical.propDecidable _) (fun h ↦ h.1.implicitFunction one_ne_zero h.2 μ) (fun _ ↦ x₀)
theorem planarEquilibriumBranch_def (F : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ₀ : ℝ) (x₀ : ℝ × ℝ) (μ : ℝ) :
    planarEquilibriumBranch F μ₀ x₀ μ = @dite _ (ContDiffAt ℝ 1 F (μ₀, x₀) ∧
        (fderiv ℝ F (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible)
      (Classical.propDecidable _)
      (fun h ↦ h.1.implicitFunction one_ne_zero h.2 μ) (fun _ ↦ x₀) := rfl
@[simp, grind =] theorem planarEquilibriumBranch_self (F : ℝ × (ℝ × ℝ) → ℝ × ℝ) (μ₀ : ℝ)
    (x₀ : ℝ × ℝ) : planarEquilibriumBranch F μ₀ x₀ μ₀ = x₀ := by
  rw [planarEquilibriumBranch_def]; split_ifs with h <;>
    [exact h.1.implicitFunction_apply_self one_ne_zero h.2; rfl]

private lemma jacobian_entries_eq_fderiv {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {U : Set (ℝ × (ℝ × ℝ))}
    {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    {p : ℝ × (ℝ × ℝ)} (hp : p ∈ U) :
    J p.1 p.2 0 0 = (fderiv ℝ F p (0, (1, 0))).1 ∧ J p.1 p.2 0 1 = (fderiv ℝ F p (0, (0, 1))).1 ∧
    J p.1 p.2 1 0 = (fderiv ℝ F p (0, (1, 0))).2 ∧
    J p.1 p.2 1 1 = (fderiv ℝ F p (0, (0, 1))).2 := by
  have heq := (hJ p hp).unique
    (hasFDerivAt_timeSlice ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero))
  have h10 := DFunLike.congr_fun heq (1, 0); have h01 := DFunLike.congr_fun heq (0, 1)
  simp only [prodMatrixCLM_apply, spatialFDeriv_apply, mul_one, mul_zero, add_zero,
    zero_add] at h10 h01
  exact ⟨congrArg Prod.fst h10, congrArg Prod.fst h01, congrArg Prod.snd h10, congrArg Prod.snd h01⟩

private lemma contDiffOn_jacobian_entry {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {U : Set (ℝ × (ℝ × ℝ))}
    {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {k : ℕ∞} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2) (i j : Fin 2) :
    ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) ↦ J p.1 p.2 i j) U := by
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le (WithTop.coe_le_coe.mpr le_add_self)
  have hdf := hF.fderiv_of_isOpen hU (by rw [WithTop.coe_add, WithTop.coe_one] : _ ≤ _)
  have h10 := hdf.clm_apply (contDiffOn_const (c := ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))))
  have h01 := hdf.clm_apply (contDiffOn_const (c := ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))))
  fin_cases i <;> fin_cases j
  · exact h10.fst.congr fun p hp ↦ (jacobian_entries_eq_fderiv hU hF1 hJ hp).1
  · exact h01.fst.congr fun p hp ↦ (jacobian_entries_eq_fderiv hU hF1 hJ hp).2.1
  · exact h10.snd.congr fun p hp ↦ (jacobian_entries_eq_fderiv hU hF1 hJ hp).2.2.1
  · exact h01.snd.congr fun p hp ↦ (jacobian_entries_eq_fderiv hU hF1 hJ hp).2.2.2

/-- **Implicit equilibrium branch and subdiscriminant eigenvalue crossing**: if `F` is `C^n`
(`1 ≤ n`) on an open neighborhood `U` of `(μ₀, x₀)` with `F(μ₀, x₀) = 0`, spatial Jacobian `J`
satisfying `(J μ₀ x₀).trace = 0` and `0 < (J μ₀ x₀).det`, then `ODE.planarEquilibriumBranch F μ₀ x₀`
is `C^n` on `Ioo (μ₀ - δ) (μ₀ + δ)`, is the unique local zero of `F(μ, ·)` in `ball x₀ η`,
maintains strictly complex-conjugate focus eigenvalues across `Ioo (μ₀ - δ) (μ₀ + δ)` passing
through `± i * √((J μ₀ x₀).det)` at `μ₀`, and has real-part velocity `(1 / 2) * deriv trace`. -/
theorem exists_planarHopf_equilibrium_branch {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {U : Set (ℝ × (ℝ × ℝ))}
    {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} {n : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, x₀) ∈ U) (hn : 1 ≤ n) (hF : ContDiffOn ℝ n F U)
    (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det) :
    let e := planarEquilibriumBranch F μ₀ x₀
    ∃ δ > 0, ∃ η > 0,
      Ioo (μ₀ - δ) (μ₀ + δ) ×ˢ ball x₀ η ⊆ U ∧ ContDiffOn ℝ n e (Ioo (μ₀ - δ) (μ₀ + δ)) ∧
      (∀ μ ∈ Ioo (μ₀ - δ) (μ₀ + δ), e μ ∈ ball x₀ η ∧ (μ, e μ) ∈ U ∧ F (μ, e μ) = 0) ∧
      (∀ μ ∈ Ioo (μ₀ - δ) (μ₀ + δ), ∀ x ∈ ball x₀ η, F (μ, x) = 0 ↔ x = e μ) ∧
      (∀ μ ∈ Ioo (μ₀ - δ) (μ₀ + δ),
        0 < (J μ (e μ)).det ∧ ((J μ (e μ)).trace) ^ 2 < 4 * (J μ (e μ)).det) ∧
      planarFocusEigenvaluePlus (J μ₀ (e μ₀)) = Complex.I * (Real.sqrt (J μ₀ x₀).det : ℂ) ∧
      planarFocusEigenvalueMinus (J μ₀ (e μ₀)) = -Complex.I * (Real.sqrt (J μ₀ x₀).det : ℂ) ∧
      0 < Real.sqrt (J μ₀ x₀).det ∧
      deriv (fun μ ↦ (planarFocusEigenvaluePlus (J μ (e μ))).re) μ₀ =
        (1 / 2) * deriv (fun μ ↦ (J μ (e μ)).trace) μ₀ := by
  classical intro e
  have hn0 : ((n : ℕ∞) : ℕ∞ω) ≠ 0 := fun h0 ↦ absurd (WithTop.coe_inj.mp h0 ▸ hn) (by decide)
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le (WithTop.coe_le_coe.mpr hn)
  have hFat := hF.contDiffAt (hU.mem_nhds hmem); have hFat1 := hF1.contDiffAt (hU.mem_nhds hmem)
  have hsp : fderiv ℝ F (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) = prodMatrixCLM (J μ₀ x₀) :=
    by rw [← spatialFDeriv_def]
       exact (hasFDerivAt_timeSlice (hFat1.differentiableAt one_ne_zero)).unique (hJ (μ₀, x₀) hmem)
  have hinv := hsp ▸ isInvertible_prodMatrixCLM hdet₀.ne'
  have hcond : ContDiffAt ℝ 1 F (μ₀, x₀) ∧
      (fderiv ℝ F (μ₀, x₀) ∘L ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := ⟨hFat1, hinv⟩
  have he_def : ∀ μ, e μ = hcond.1.implicitFunction one_ne_zero hcond.2 μ := fun μ ↦ by
    change planarEquilibriumBranch F μ₀ x₀ μ = _
    rw [planarEquilibriumBranch_def, dite_eq_left_of_eq_true (eq_true hcond)]
  obtain ⟨W_μ, hW_μ, hμ₀W, hψ_c⟩ := hF.exists_isOpen_contDiffOn_implicitFunction hU hmem hn0 hinv
  set ψ := hFat.implicitFunction hn0 hinv
  have hψ0 : ψ μ₀ = x₀ := hFat.implicitFunction_apply_self hn0 hinv
  have he₀ : e μ₀ = x₀ := planarEquilibriumBranch_self F μ₀ x₀
  have hψ_contAt := (hψ_c.contDiffAt (hW_μ.mem_nhds hμ₀W)).continuousAt
  have hev_iff : ∀ᶠ v : ℝ × (ℝ × ℝ) in 𝓝 (μ₀, x₀), F v = 0 ↔ e v.1 = v.2 := by
    filter_upwards [hcond.1.eventually_apply_eq_iff_implicitFunction one_ne_zero hcond.2] with v hv
    rw [hF0, ← he_def v.1] at hv; exact hv
  have he_eq_ψ : e =ᶠ[𝓝 μ₀] ψ := by
    have hψ_ev : ∀ᶠ μ in 𝓝 μ₀, F (μ, ψ μ) = 0 := by
      filter_upwards [hFat.eventually_apply_implicitFunction hn0 hinv] with μ hμ; rwa [hF0] at hμ
    filter_upwards [hψ_ev, (continuousAt_id.prodMk hψ_contAt).eventually
      (by simpa only [hψ0, id_eq] using hev_iff)] with μ h1 h2 using h2.mp h1
  have he_contAt : ContinuousAt e μ₀ := hψ_contAt.congr he_eq_ψ.symm
  have hprod_nhds := Filter.inter_mem (hU.mem_nhds hmem) hev_iff
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hprod_nhds
  obtain ⟨A, hA, B, hB, hAB⟩ := hprod_nhds; obtain ⟨η, hη, hB_sub⟩ := Metric.mem_nhds_iff.mp hB
  have hJ00 := (contDiffOn_jacobian_entry (k := 0) hU hF1 hJ 0 0).continuousOn
  have hJ01 := (contDiffOn_jacobian_entry (k := 0) hU hF1 hJ 0 1).continuousOn
  have hJ10 := (contDiffOn_jacobian_entry (k := 0) hU hF1 hJ 1 0).continuousOn
  have hJ11 := (contDiffOn_jacobian_entry (k := 0) hU hF1 hJ 1 1).continuousOn
  have htr_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ (J p.1 p.2).trace) U := by
    simpa only [Matrix.trace_fin_two, Pi.add_def] using hJ00.add hJ11
  have hdet_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ (J p.1 p.2).det) U := by
    simpa only [Matrix.det_fin_two, Pi.sub_def, Pi.mul_def] using
      (hJ00.mul hJ11).sub (hJ01.mul hJ10)
  have hgraph_cont := continuousAt_id.prodMk he_contAt; have hmem0 : (μ₀, e μ₀) ∈ U := by rwa [he₀]
  have hdet_at := ContinuousAt.comp (f := fun μ : ℝ ↦ (μ, e μ))
    (g := fun p : ℝ × (ℝ × ℝ) ↦ (J p.1 p.2).det)
    (hdet_cont.continuousAt (hU.mem_nhds hmem0)) hgraph_cont
  have htr_at := ContinuousAt.comp (f := fun μ : ℝ ↦ (μ, e μ))
    (g := fun p : ℝ × (ℝ × ℝ) ↦ (J p.1 p.2).trace)
    (htr_cont.continuousAt (hU.mem_nhds hmem0)) hgraph_cont
  have hdet_ev := hdet_at.eventually
    (Ioi_mem_nhds (by simpa only [Function.comp_apply, he₀] using hdet₀))
  have hdisc_ev : ∀ᶠ μ in 𝓝 μ₀, ((J μ (e μ)).trace) ^ 2 < 4 * (J μ (e μ)).det := by
    have hc := ((continuousAt_const (y := (4 : ℝ))).mul hdet_at).sub (htr_at.pow 2)
    have hpos0 : 0 < 4 * (J μ₀ (e μ₀)).det - (J μ₀ (e μ₀)).trace ^ 2 := by rw [he₀, htr₀]; linarith
    filter_upwards [hc.eventually (Ioi_mem_nhds hpos0)] with μ hμ; dsimp at hμ; linarith
  have hball_ev := he_contAt.preimage_mem_nhds (by rw [he₀]; exact ball_mem_nhds x₀ hη)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW_μ.mem_nhds hμ₀W) he_eq_ψ)
      (Filter.inter_mem hA hball_ev)) (Filter.inter_mem hdet_ev hdisc_ev))
  have hIoo : Ioo (μ₀ - δ) (μ₀ + δ) = ball μ₀ δ := (Real.ball_eq_Ioo μ₀ δ).symm
  refine ⟨δ, hδ, η, hη, ?_, ?_, ?_, ?_, ?_,
    by rw [he₀, planarFocusEigenvaluePlus_of_trace_eq_zero htr₀],
    by rw [he₀, planarFocusEigenvalueMinus_of_trace_eq_zero htr₀], Real.sqrt_pos.mpr hdet₀,
    by simp only [planarFocusEigenvaluePlus_re, deriv_div_const, one_div, inv_mul_eq_div]⟩
  · rintro ⟨μ, x⟩ ⟨hμ, hx⟩; rw [hIoo] at hμ; exact (@hAB (μ, x) ⟨(hδ_sub hμ).1.2.1, hB_sub hx⟩).1
  · rw [hIoo]; exact (hψ_c.mono fun μ hμ ↦ (hδ_sub hμ).1.1.1).congr fun μ hμ ↦ (hδ_sub hμ).1.1.2
  · intro μ hμ; rw [hIoo] at hμ; have he_b := (hδ_sub hμ).1.2.2
    have hp := @hAB (μ, e μ) ⟨(hδ_sub hμ).1.2.1, hB_sub he_b⟩; exact ⟨he_b, hp.1, hp.2.mpr rfl⟩
  · intro μ hμ x hx; rw [hIoo] at hμ; have hp := (@hAB (μ, x) ⟨(hδ_sub hμ).1.2.1, hB_sub hx⟩).2
    exact ⟨fun hz ↦ (hp.mp hz).symm, fun heq ↦ hp.mpr heq.symm⟩
  · intro μ hμ; rw [hIoo] at hμ; exact (hδ_sub hμ).2

/-- **Germ uniqueness of continuous local equilibrium branches**: any map `e : ℝ → ℝ × ℝ`
continuous at `μ₀` with `e μ₀ = x₀` and `F(μ, e μ) = 0` near `μ₀` coincides with
`ODE.planarEquilibriumBranch F μ₀ x₀` on a neighborhood of `μ₀`. -/
theorem eventuallyEq_planarEquilibriumBranch_of_continuousAt {F : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {U : Set (ℝ × (ℝ × ℝ))} {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {μ₀ : ℝ} {x₀ : ℝ × ℝ} {e : ℝ → ℝ × ℝ}
    (hU : IsOpen U) (hmem : (μ₀, x₀) ∈ U) (hF : ContDiffOn ℝ 1 F U) (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det)
    (he_cont : ContinuousAt e μ₀) (he₀ : e μ₀ = x₀) (he_zero : ∀ᶠ μ in 𝓝 μ₀, F (μ, e μ) = 0) :
    e =ᶠ[𝓝 μ₀] planarEquilibriumBranch F μ₀ x₀ := by
  obtain ⟨δ, hδ, η, hη, _, _, _, huniq, _⟩ :=
    exists_planarHopf_equilibrium_branch hU hmem le_rfl hF hF0 hJ htr₀ hdet₀
  filter_upwards [Ioo_mem_nhds (sub_lt_self μ₀ hδ) (lt_add_of_pos_right μ₀ hδ),
    he_cont.preimage_mem_nhds (by rw [he₀]; exact ball_mem_nhds x₀ hη), he_zero] with μ hμ hb hz
  exact (huniq μ hμ (e μ) hb).mp hz

/-- **Stability exchange across a Hopf bifurcation point (`0 < deriv trace`)**: `e μ` is locally
asymptotically stable for `μ < μ₀` near `μ₀` and Lyapunov unstable for `μ > μ₀` near `μ₀`. -/
theorem exists_planarHopf_stability_exchange_of_pos {F : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {U : Set (ℝ × (ℝ × ℝ))} {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {μ₀ : ℝ} {x₀ : ℝ × ℝ} {e : ℝ → ℝ × ℝ} {n : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, x₀) ∈ U) (hn : 1 ≤ n) (hF : ContDiffOn ℝ n F U)
    (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det)
    (he_cont : ContinuousAt e μ₀) (he₀ : e μ₀ = x₀) (he_zero : ∀ᶠ μ in 𝓝 μ₀, F (μ, e μ) = 0)
    (htrans : 0 < deriv (fun μ ↦ (J μ (e μ)).trace) μ₀) :
    ∃ δ₁ > 0,
      (∀ μ ∈ Ioo (μ₀ - δ₁) μ₀, IsLocallyAsymptoticallyStable (fun x ↦ F (μ, x)) (e μ)) ∧
      (∀ μ ∈ Ioo μ₀ (μ₀ + δ₁), ¬ IsLyapunovStable (fun x ↦ F (μ, x)) (e μ)) := by
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le (WithTop.coe_le_coe.mpr hn)
  obtain ⟨δ, hδ, _, _, _, _, heB_mem, _, hdetB, _⟩ :=
    exists_planarHopf_equilibrium_branch hU hmem le_rfl hF1 hF0 hJ htr₀ hdet₀
  have he_ev := eventuallyEq_planarEquilibriumBranch_of_continuousAt
    hU hmem hF1 hF0 hJ htr₀ hdet₀ he_cont he₀ he_zero
  set τ : ℝ → ℝ := fun μ ↦ (J μ (e μ)).trace
  have hτ_diff : DifferentiableAt ℝ τ μ₀ := by
    by_contra hnd; rw [deriv_zero_of_not_differentiableAt hnd] at htrans; exact lt_irrefl 0 htrans
  have hτ0 : τ μ₀ = 0 := by simp [τ, he₀, htr₀]
  have hsl : ∀ᶠ μ in 𝓝[≠] μ₀, (deriv τ μ₀) / 2 < (τ μ - τ μ₀) / (μ - μ₀) := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hτ_diff.hasDerivAt).eventually
      (Ioi_mem_nhds (half_lt_self htrans))] with μ hμ using by
      simpa only [mem_Ioi, slope_def_field] using hμ
  rw [eventually_nhdsWithin_iff] at hsl
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (Filter.inter_mem (Ioo_mem_nhds (sub_lt_self μ₀ hδ) (lt_add_of_pos_right μ₀ hδ)) he_ev) hsl)
  refine ⟨δ₁, hδ₁, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · obtain ⟨⟨hIoo, heq⟩, hsl_μ⟩ := @hsub μ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩))
    have hq : 0 < τ μ / (μ - μ₀) := by have h := hsl_μ hμ.2.ne; rw [hτ0, sub_zero] at h; linarith
    have htr_neg := (div_pos_iff.mp hq).resolve_left (by rintro ⟨_, h⟩; linarith [hμ.2]) |>.1
    exact isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (heq ▸ (heB_mem μ hIoo).2.2)
      (hJ (μ, e μ) (heq ▸ (heB_mem μ hIoo).2.1)) htr_neg (heq ▸ (hdetB μ hIoo).1)
  · obtain ⟨⟨hIoo, heq⟩, hsl_μ⟩ := @hsub μ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩))
    have hq : 0 < τ μ / (μ - μ₀) := by have h := hsl_μ hμ.1.ne'; rw [hτ0, sub_zero] at h; linarith
    have htr_pos := (div_pos_iff.mp hq).resolve_right (by rintro ⟨_, h⟩; linarith [hμ.1]) |>.1
    have hmem_μ : (μ, e μ) ∈ U := heq ▸ (heB_mem μ hIoo).2.1
    exact not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos (heq ▸ (heB_mem μ hIoo).2.2)
      ((hF1.contDiffAt (hU.mem_nhds hmem_μ)).comp (e μ) (contDiffAt_const.prodMk contDiffAt_id))
      (hJ (μ, e μ) hmem_μ) htr_pos (heq ▸ (hdetB μ hIoo).1)

/-- **Stability exchange across a Hopf bifurcation point (`deriv trace < 0`)**: `e μ` is Lyapunov
unstable for `μ < μ₀` near `μ₀` and locally asymptotically stable for `μ > μ₀` near `μ₀`. -/
theorem exists_planarHopf_stability_exchange_of_neg {F : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {U : Set (ℝ × (ℝ × ℝ))} {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {μ₀ : ℝ} {x₀ : ℝ × ℝ} {e : ℝ → ℝ × ℝ} {n : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, x₀) ∈ U) (hn : 1 ≤ n) (hF : ContDiffOn ℝ n F U)
    (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det)
    (he_cont : ContinuousAt e μ₀) (he₀ : e μ₀ = x₀) (he_zero : ∀ᶠ μ in 𝓝 μ₀, F (μ, e μ) = 0)
    (htrans : deriv (fun μ ↦ (J μ (e μ)).trace) μ₀ < 0) :
    ∃ δ₁ > 0,
      (∀ μ ∈ Ioo (μ₀ - δ₁) μ₀, ¬ IsLyapunovStable (fun x ↦ F (μ, x)) (e μ)) ∧
      (∀ μ ∈ Ioo μ₀ (μ₀ + δ₁), IsLocallyAsymptoticallyStable (fun x ↦ F (μ, x)) (e μ)) := by
  set F' : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ F (-q.1, q.2)
  set U' : Set (ℝ × (ℝ × ℝ)) := (fun q : ℝ × (ℝ × ℝ) ↦ (-q.1, q.2)) ⁻¹' U
  have htr_neg : 0 < deriv (fun μ ↦ (J (-μ) (e (-μ))).trace) (-μ₀) := by
    have hd := deriv_comp_neg (fun μ ↦ (J μ (e μ)).trace) (-μ₀); rw [neg_neg] at hd; linarith
  have he_c' := (show ContinuousAt e (-(-μ₀)) by rwa [neg_neg]).comp continuousAt_neg
  have he_z' := (continuousAt_neg (x := -μ₀)).eventually (p := fun y ↦ F (y, e y) = 0)
    (by rwa [neg_neg])
  obtain ⟨δ₁, hδ₁, hstab, hunstab⟩ := exists_planarHopf_stability_exchange_of_pos
    (F := F') (U := U') (J := fun μ x ↦ J (-μ) x) (μ₀ := -μ₀) (x₀ := x₀) (e := fun μ ↦ e (-μ))
    (hU.preimage (continuous_fst.neg.prodMk continuous_snd)) (by simpa [U'] using hmem) hn
    (hF.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun _ hq ↦ hq)
    (by simpa [F'] using hF0) (fun p hp ↦ hJ (-p.1, p.2) hp) (by simpa using htr₀)
    (by simpa using hdet₀) he_c' (by simpa using he₀) he_z' htr_neg
  exact ⟨δ₁, hδ₁,
    fun μ hμ ↦ by simpa [F'] using hunstab (-μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩,
    fun μ hμ ↦ by simpa [F'] using hstab (-μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩⟩

end EquilibriumBranchAndStability

/-! ### 2. Smooth Parameter Dependence for Nonautonomous Picard Integral Equations -/

section NonautPicard

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def nonautPicardLinear : P × C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, P × ℝ × E) :=
  (((ContinuousLinearMap.inl ℝ P (ℝ × E)).compLeftContinuous ℝ (Icc (0 : ℝ) 1)).comp
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1))).coprod
      (((ContinuousLinearMap.inr ℝ P (ℝ × E)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)).compLeftContinuous ℝ (Icc (0 : ℝ) 1))
private def nonautTimePath : C(Icc (0 : ℝ) 1, P × ℝ × E) := ⟨fun t ↦ (0, (t : ℝ), 0), by fun_prop⟩
private def nonautPicardInput (x : P × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, P × ℝ × E) :=
  nonautPicardLinear x + nonautTimePath
@[simp] private lemma nonautPicardInput_apply (x : P × C(Icc (0 : ℝ) 1, E)) (t : Icc (0 : ℝ) 1) :
    nonautPicardInput x t = (x.1, (t : ℝ), x.2 t) := by
  simp [nonautPicardInput, nonautPicardLinear, nonautTimePath]
private def nonautPicardResidual (g : P × ℝ × E → E) (x₀ : E)
    (x : P × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, E) :=
  x.2 - ContinuousMap.const _ x₀ - ContinuousMap.unitIntervalIntegral
    (ContinuousMap.mkD (fun t ↦ g (nonautPicardInput x t)) 0)
private lemma nonautPicardResidual_eq_zero_iff (g : P × ℝ × E → E) {S : Set (P × ℝ × E)}
    (hg : ContinuousOn g S) (x₀ : E) (p : P) (q : C(Icc (0 : ℝ) 1, E))
    (hp : ∀ t : Icc (0 : ℝ) 1, (p, (t : ℝ), q t) ∈ S) :
    nonautPicardResidual g x₀ (p, q) = 0 ↔ ∀ t : Icc (0 : ℝ) 1, q t = x₀ + ∫ r in (0 : ℝ)..t,
      g (p, (projIcc 0 1 zero_le_one r : ℝ), q (projIcc 0 1 zero_le_one r)) := by
  have hcomp : ContinuousMap.mkD (fun t ↦ g (nonautPicardInput (p, q) t)) 0 =
      ⟨fun t ↦ g (p, (t : ℝ), q t), hg.comp_continuous (by fun_prop) hp⟩ := by
    simp only [nonautPicardInput_apply]
    exact ContinuousMap.mkD_of_continuous (hg.comp_continuous (by fun_prop) hp)
  rw [nonautPicardResidual, hcomp]; simp [ContinuousMap.ext_iff, sub_sub, sub_eq_zero]
private lemma hasStrictFDerivAt_nonautPicardResidual_path (g : P × ℝ × E → E) (p₀ : P) (x₀ : E)
    (hzero : ∃ V ∈ 𝓝 x₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, g (p₀, t, y) = 0) :
    HasStrictFDerivAt (fun q : C(Icc (0 : ℝ) 1, E) ↦ nonautPicardResidual g x₀ (p₀, q))
      (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, E)) (ContinuousMap.const _ x₀) := by
  obtain ⟨V, hV, hVz⟩ := hzero; obtain ⟨V₀, hV₀sub, hV₀open, hx₀V₀⟩ := _root_.mem_nhds_iff.mp hV
  have heq : (fun q : C(Icc (0 : ℝ) 1, E) ↦ q - ContinuousMap.const _ x₀) =ᶠ[
      𝓝 (ContinuousMap.const _ x₀)] (fun q ↦ nonautPicardResidual g x₀ (p₀, q)) := by
    filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hV₀open
      (fun _ _ ↦ hx₀V₀)] with q hq
    have hz : (fun t ↦ g (nonautPicardInput (p₀, q) t)) = ⇑(0 : C(Icc (0 : ℝ) 1, E)) := by
      funext t; rw [nonautPicardInput_apply, ContinuousMap.zero_apply]
      exact hVz t.1 t.2 (q t) (hV₀sub (hq (mem_univ t)))
    rw [nonautPicardResidual, show ContinuousMap.mkD (fun t ↦ g (nonautPicardInput (p₀, q) t)) 0 = 0
      by rw [hz, ContinuousMap.mkD_eq_self], map_zero, sub_zero]
  exact (hasStrictFDerivAt_sub_const (ContinuousMap.const _ x₀)).congr_of_eventuallyEq heq

/-- **Smooth parameter dependence for nonautonomous Picard integral equations**: if
`g : P × ℝ × E → E` is `C^(n+1)` on an open set `S` containing `{p₀} × [0, 1] × {x₀}` and vanishes
at `p₀` for `t ∈ [0, 1]` and states near `x₀`, then there exists an open neighborhood `W` of `p₀`
and a `C^(n+1)` solution operator `R : P → C(Icc (0 : ℝ) 1, E)` on `W` with
`R p₀ = ContinuousMap.const _ x₀`, solving the Picard integral equation and `ODE.IsNonautODESolOn`
on `Icc (0 : ℝ) 1`, together with first-variation differentiation of `R (c μ) 1 - x₀`. -/
theorem exists_contDiffOn_nonaut_picard_solution [CompleteSpace P] [CompleteSpace E]
    {n : ℕ∞} (g : P × ℝ × E → E) (p₀ : P) (x₀ : E) {S : Set (P × ℝ × E)}
    (hS : IsOpen S) (hbase : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, x₀) ∈ S)
    (hg : ContDiffOn ℝ (n + 1 : ℕ∞) g S)
    (hzero : ∃ V ∈ 𝓝 x₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, g (p₀, t, y) = 0) :
    ∃ (R : P → C(Icc (0 : ℝ) 1, E)) (W : Set P),
      IsOpen W ∧ p₀ ∈ W ∧ ContDiffOn ℝ (n + 1 : ℕ∞) R W ∧ R p₀ = ContinuousMap.const _ x₀ ∧
      (∀ p ∈ W, (∀ t : Icc (0 : ℝ) 1, (p, (t : ℝ), R p t) ∈ S) ∧
        R p ⟨0, left_mem_Icc.mpr zero_le_one⟩ = x₀ ∧
        (∀ t : Icc (0 : ℝ) 1, R p t = x₀ + ∫ r in (0 : ℝ)..t,
          g (p, (projIcc 0 1 zero_le_one r : ℝ), R p (projIcc 0 1 zero_le_one r))) ∧
        IsNonautODESolOn (fun t y ↦ g (p, t, y))
          (fun r ↦ R p (projIcc 0 1 zero_le_one r)) (Icc 0 1)) ∧
      (∀ (c : ℝ → P) (μ₀ : ℝ), ContDiff ℝ 1 c → c μ₀ = p₀ →
        HasDerivAt (fun μ ↦ R (c μ) ⟨1, right_mem_Icc.mpr zero_le_one⟩ - x₀)
          (∫ t in (0 : ℝ)..1, deriv (fun μ ↦ g (c μ, t, x₀)) μ₀) μ₀) := by
  let Res := nonautPicardResidual g x₀
  let u₀ : P × C(Icc (0 : ℝ) 1, E) := (p₀, ContinuousMap.const _ x₀)
  let Dom := {x : P × C(Icc (0 : ℝ) 1, E) | ∀ t : Icc (0 : ℝ) 1, (x.1, (t : ℝ), x.2 t) ∈ S}
  have hDom : IsOpen Dom := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    have hcont : Continuous (nonautPicardInput (P := P) (E := E)) :=
      (nonautPicardLinear (P := P) (E := E)).continuous.add continuous_const
    filter_upwards [hcont.continuousAt.eventually
      (ContinuousMap.eventually_mapsTo isCompact_univ hS (fun t _ ↦ by simpa using hx t))]
      with y hy t using by simpa using hy (mem_univ t)
  have hu₀ : u₀ ∈ Dom := fun t ↦ hbase t.1 t.2
  have hRes_on : ContDiffOn ℝ (n + 1 : ℕ∞) Res Dom := fun x hx ↦ by
    have hinput : ContDiff ℝ (((n + 1 : ℕ∞) : ℕ∞ω)) (nonautPicardInput (P := P) (E := E)) :=
      ((nonautPicardLinear (P := P) (E := E)).contDiff).add contDiff_const
    have hcomp := (ContinuousMap.contDiffAt_mkD_comp (n + 1) hS (by exact_mod_cast hg)
      (by simpa [Dom] using hx) 0).comp x hinput.contDiffAt
    have hI : ContDiff ℝ (((n + 1 : ℕ∞) : ℕ∞ω))
        (ContinuousMap.unitIntervalIntegral : C(Icc (0 : ℝ) 1, E) → C(Icc (0 : ℝ) 1, E)) :=
      ContinuousLinearMap.contDiff _
    exact ((contDiffAt_snd.sub contDiffAt_const).sub (hI.comp_contDiffAt x hcomp)).contDiffWithinAt
  have hRes_at := hRes_on.contDiffAt (hDom.mem_nhds hu₀)
  have hn0 : (((n + 1 : ℕ∞) : ℕ∞ω)) ≠ 0 := by simp
  have hRes_diff := hRes_at.differentiableAt hn0
  have hinv : (fderiv ℝ Res u₀ ∘L ContinuousLinearMap.inr ℝ P C(Icc (0 : ℝ) 1, E)).IsInvertible :=
    by rw [(hRes_diff.hasFDerivAt.comp (ContinuousMap.const _ x₀)
         (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀ (ContinuousMap.const _ x₀))).unique
         (hasStrictFDerivAt_nonautPicardResidual_path g p₀ x₀ hzero).hasFDerivAt]
       exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let R : P → C(Icc (0 : ℝ) 1, E) := hRes_at.implicitFunction hn0 hinv
  obtain ⟨V_z, hV_z, hVz_eq⟩ := hzero
  have hRes_base : Res u₀ = 0 := (nonautPicardResidual_eq_zero_iff g hg.continuousOn x₀ p₀
    (ContinuousMap.const _ x₀) hu₀).2 fun t ↦ by
      simp [hVz_eq _ (projIcc 0 1 zero_le_one _).2 x₀ (mem_of_mem_nhds hV_z)]
  have hReq : ∀ᶠ p in 𝓝 p₀, Res (p, R p) = 0 := by
    filter_upwards [hRes_at.eventually_apply_implicitFunction hn0 hinv] with p hp
    rw [hp, hRes_base]
  obtain ⟨U_p, hU_p, hp₀U, hRU⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hRes_on hDom hu₀ hn0 hinv
  have hp₀U' : p₀ ∈ U_p := hp₀U; have hRat := hRU.contDiffAt (hU_p.mem_nhds hp₀U')
  have hRbase : R p₀ = ContinuousMap.const _ x₀ := hRes_at.implicitFunction_apply_self hn0 hinv
  have hpaths := (continuousAt_id.prodMk hRat.continuousAt).eventually
    (hDom.mem_nhds (by change (p₀, R p₀) ∈ Dom; rwa [hRbase]))
  obtain ⟨V_p, hVsub, hV_p, hp₀V⟩ := _root_.mem_nhds_iff.mp (hReq.and hpaths)
  refine ⟨R, U_p ∩ V_p, hU_p.inter hV_p, ⟨hp₀U', hp₀V⟩, hRU.mono inter_subset_left, hRbase,
    fun p hp ↦ ?_, fun c μ₀ hc hc₀ ↦ ?_⟩
  · have hpath := (hVsub hp.2).2
    have hpic := (nonautPicardResidual_eq_zero_iff g hg.continuousOn x₀ p (R p) hpath).mp
      (hVsub hp.2).1
    refine ⟨hpath, by simpa using hpic ⟨0, left_mem_Icc.mpr zero_le_one⟩, hpic,
      isNonautODESolOn_iff.mpr fun t ht ↦ ?_⟩
    have hcont := hg.continuousOn.comp_continuous (by fun_prop : Continuous fun r : ℝ ↦
      (p, (projIcc 0 1 zero_le_one r : ℝ), R p (projIcc 0 1 zero_le_one r))) (fun _ ↦ hpath _)
    have heq_on : EqOn (fun r ↦ R p (projIcc 0 1 zero_le_one r))
        (fun r ↦ x₀ + ∫ v in (0 : ℝ)..r,
          g (p, (projIcc 0 1 zero_le_one v : ℝ), R p (projIcc 0 1 zero_le_one v)))
        (Icc 0 1) := fun r hr ↦ by simp only [projIcc_of_mem zero_le_one hr]; exact hpic ⟨r, hr⟩
    have hQ : HasDerivAt (fun r ↦ x₀ + ∫ v in (0 : ℝ)..r,
          g (p, (projIcc 0 1 zero_le_one v : ℝ), R p (projIcc 0 1 zero_le_one v)))
        (g (p, t, R p (projIcc 0 1 zero_le_one t))) t := by
      simpa only [Function.comp_def, projIcc_of_mem zero_le_one ht] using
        (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀
    exact hQ.hasDerivWithinAt.congr heq_on (heq_on ht)
  · have hc_diff := (hc.differentiable one_ne_zero μ₀).hasDerivAt
    have hRat_c : HasFDerivAt R (fderiv ℝ R p₀) (c μ₀) := by
      rw [hc₀]; exact (hRat.differentiableAt hn0).hasFDerivAt
    have hRc_diff := HasFDerivAt.comp_hasDerivAt (f := c) μ₀ hRat_c hc_diff
    set R' := fderiv ℝ R p₀ (deriv c μ₀)
    have hzero_curve : (fun μ ↦ Res (c μ, R (c μ))) =ᶠ[𝓝 μ₀] fun _ ↦ 0 := by
      filter_upwards [hc.continuous.continuousAt.eventually ((hU_p.inter hV_p).mem_nhds
        (by rw [hc₀]; exact ⟨hp₀U', hp₀V⟩))] with μ hμ using (hVsub hμ.2).1
    have hRes_fderiv_c : HasFDerivAt Res (fderiv ℝ Res u₀) (c μ₀, R (c μ₀)) := by
      rw [show (c μ₀, R (c μ₀)) = u₀ from Prod.ext hc₀ (by rw [hc₀, hRbase])]
      exact hRes_diff.hasFDerivAt
    have hsum_zero : fderiv ℝ Res u₀ (deriv c μ₀, R') = 0 :=
      (HasFDerivAt.comp_hasDerivAt (f := fun μ ↦ (c μ, R (c μ))) μ₀ hRes_fderiv_c
        (hc_diff.prodMk hRc_diff)).unique
        ((hasDerivAt_const μ₀ (0 : C(Icc (0 : ℝ) 1, E))).congr_of_eventuallyEq hzero_curve)
    have hpath_id : fderiv ℝ Res u₀ (0, R') = R' := by
      have hp :=
        (hasStrictFDerivAt_nonautPicardResidual_path g p₀ x₀ ⟨V_z, hV_z, hVz_eq⟩).hasFDerivAt
      simpa using DFunLike.congr_fun ((hRes_diff.hasFDerivAt.comp (ContinuousMap.const _ x₀)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p₀ (ContinuousMap.const _ x₀))).unique hp) R'
    have hRes_fderiv_const : HasFDerivAt Res (fderiv ℝ Res u₀)
        (c μ₀, ContinuousMap.const (Icc (0 : ℝ) 1) x₀) := by
      rw [show (c μ₀, ContinuousMap.const (Icc (0 : ℝ) 1) x₀) = u₀ from Prod.ext hc₀ rfl]
      exact hRes_diff.hasFDerivAt
    have hc_const := HasFDerivAt.comp_hasDerivAt
      (f := fun μ ↦ (c μ, ContinuousMap.const (Icc (0 : ℝ) 1) x₀)) μ₀ hRes_fderiv_const
      (hc_diff.prodMk (hasDerivAt_const μ₀ (ContinuousMap.const (Icc (0 : ℝ) 1) x₀)))
    have hR'_eq : R' = -fderiv ℝ Res u₀ (deriv c μ₀, 0) := by
      rw [show ((deriv c μ₀, R') : P × C(Icc (0 : ℝ) 1, E)) = (deriv c μ₀, 0) + (0, R') by simp,
        map_add, hpath_id] at hsum_zero; exact eq_neg_of_add_eq_zero_right hsum_zero
    let ev₁ : C(Icc (0 : ℝ) 1, E) →L[ℝ] E :=
      ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)
    have hev_R := (HasFDerivAt.comp_hasDerivAt (f := fun μ ↦ R (c μ)) μ₀
      ev₁.hasFDerivAt hRc_diff).sub_const x₀
    have hev_c : HasDerivAt (fun μ ↦ -ev₁ (Res (c μ, ContinuousMap.const _ x₀))) (ev₁ R') μ₀ := by
      rw [hR'_eq, map_neg]; exact (HasFDerivAt.comp_hasDerivAt
        (f := fun μ ↦ Res (c μ, ContinuousMap.const (Icc (0 : ℝ) 1) x₀))
        μ₀ ev₁.hasFDerivAt hc_const).neg
    have hev_int_eq : (fun μ ↦ -ev₁ (Res (c μ, ContinuousMap.const _ x₀))) =ᶠ[𝓝 μ₀]
        fun μ ↦ ∫ t in (0 : ℝ)..1, g (c μ, t, x₀) := by
      filter_upwards [(hc.continuous.prodMk continuous_const).continuousAt.eventually
        (hDom.mem_nhds (by simpa only [hc₀] using hu₀))] with μ hμ
      have hmk : ContinuousMap.mkD
          (fun t ↦ g (nonautPicardInput (c μ, ContinuousMap.const _ x₀) t)) 0 =
          ⟨fun t ↦ g (c μ, (t : ℝ), x₀), hg.continuousOn.comp_continuous (by fun_prop) hμ⟩ := by
        simp only [nonautPicardInput_apply, ContinuousMap.const_apply]
        exact ContinuousMap.mkD_of_continuous (hg.continuousOn.comp_continuous (by fun_prop) hμ)
      dsimp only [ev₁, Res, nonautPicardResidual]; rw [hmk]
      simp only [ContinuousMap.evalCLM_apply, sub_self, zero_sub, ContinuousMap.neg_apply, neg_neg,
        ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.coe_mk]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht; simp [projIcc_of_mem zero_le_one ht]
    set G₀ : ℝ × ℝ → E := fun q ↦ g (c q.1, q.2, x₀)
    set U₀ : Set (ℝ × ℝ) := (fun q : ℝ × ℝ ↦ (c q.1, q.2, x₀)) ⁻¹' S
    have hU₀ : IsOpen U₀ := hS.preimage (by fun_prop)
    have hG₀ : ContDiffOn ℝ 1 G₀ U₀ := (hg.of_le (WithTop.coe_le_coe.mpr le_add_self)).comp
      (by fun_prop : ContDiff ℝ 1 fun q : ℝ × ℝ ↦ (c q.1, q.2, x₀)).contDiffOn fun _ hq ↦ hq
    have hsub₀ : {μ₀} ×ˢ Set.uIcc (0 : ℝ) 1 ⊆ U₀ := by
      rintro ⟨μ, t⟩ ⟨hμ, ht⟩; dsimp only at hμ ht
      rw [mem_singleton_iff.mp hμ]; rw [uIcc_of_le zero_le_one] at ht
      change (c μ₀, t, x₀) ∈ S; rw [hc₀]; exact hbase t ht
    have hint_d := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU₀ hG₀ hsub₀).2
    have hslice_eq := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
      fun t ht ↦ (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun μ s ↦ G₀ (μ, s))
        ((hG₀.contDiffAt (hU₀.mem_nhds (hsub₀ ⟨mem_singleton μ₀, ht⟩))).differentiableAt
          one_ne_zero)).deriv.symm
    rwa [← ((hev_c.congr_of_eventuallyEq hev_int_eq.symm).unique hint_d).trans hslice_eq]
end NonautPicard

/-! ### 3. Normal-Form Similarity, Polar Blow-Up, and the Planar Hopf Bifurcation Theorem -/
section PlanarHopfTheorem
private def uVec (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)
private def vVec (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)
private def planarDot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2
private lemma uVec_periodic : Function.Periodic uVec (2 * Real.pi) :=
  fun θ ↦ Prod.ext (Real.cos_add_two_pi θ) (Real.sin_add_two_pi θ)
private lemma vVec_periodic : Function.Periodic vVec (2 * Real.pi) :=
  fun θ ↦ Prod.ext (congrArg Neg.neg (Real.sin_add_two_pi θ)) (Real.cos_add_two_pi θ)
private lemma hasDerivAt_uVec (θ : ℝ) : HasDerivAt uVec (vVec θ) θ :=
  (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
private lemma planarDot_uVec_self (θ : ℝ) : planarDot (uVec θ) (uVec θ) = 1 := by
  simpa only [planarDot, uVec, ← sq] using Real.cos_sq_add_sin_sq θ
private lemma planarDot_vVec_self (θ : ℝ) : planarDot (vVec θ) (vVec θ) = 1 := by
  have h := Real.sin_sq_add_cos_sq θ; dsimp [planarDot, vVec]; linarith
private lemma planarDot_vVec_uVec (θ : ℝ) : planarDot (vVec θ) (uVec θ) = 0 := by
  dsimp [planarDot, uVec, vVec]; ring
private lemma ortho_decomp_uVec_vVec (w : ℝ × ℝ) (θ : ℝ) :
    planarDot w (uVec θ) • uVec θ + planarDot w (vVec θ) • vVec θ = w := by
  have h := Real.cos_sq_add_sin_sq θ
  ext <;> dsimp [planarDot, uVec, vVec] <;> [linear_combination w.1 * h; linear_combination w.2 * h]
private lemma norm_smul_uVec_le (r θ : ℝ) : ‖r • uVec θ‖ ≤ |r| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg r)
    (max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ))

private lemma exists_skew_normal_form {A : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : A.trace = 0) (hdet : 0 < A.det) :
    let ω₀ := Real.sqrt A.det
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ P⁻¹ * A * P = Matrix.of ![![0, -ω₀], ![ω₀, 0]] ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (P⁻¹ * M * P).trace = M.trace := by
  intro ω₀; have hω_pos : 0 < ω₀ := Real.sqrt_pos.mpr hdet
  have hω_sq : ω₀ ^ 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    simpa only [ω₀, Matrix.det_fin_two] using Real.sq_sqrt hdet.le
  have htr' : A 0 0 + A 1 1 = 0 := by simpa only [Matrix.trace_fin_two] using htr
  have hA01 : A 0 1 ≠ 0 := fun h0 ↦ by
    rw [h0] at hω_sq; have : ω₀ ^ 2 + A 0 0 ^ 2 = 0 := by linear_combination hω_sq + A 0 0 * htr'
    nlinarith [sq_pos_of_pos hω_pos, sq_nonneg (A 0 0)]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![A 0 1, 0], ![-A 0 0, -ω₀]]
  have hPdet : P.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [P, mul_ne_zero hA01 hω_pos.ne']
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  have hAP : A * P = P * Matrix.of ![![0, -ω₀], ![ω₀, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two] <;>
      [ring; linear_combination hω_sq; linear_combination -ω₀ * htr']
  exact ⟨P, hPdet, by rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hu,
    Matrix.one_mul], fun _ ↦ by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P hu, Matrix.one_mul]⟩

private lemma integral_trig_form (a b c : ℝ) :
    ∫ t in (0 : ℝ)..1, (a * Real.cos (2 * Real.pi * t) ^ 2 +
      b * (Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)) +
      c * Real.sin (2 * Real.pi * t) ^ 2) = (a + c) / 2 := by
  let F : ℝ → ℝ := fun t ↦ (a + c) / 2 * t +
    (a - c) * Real.sin (4 * Real.pi * t) / (8 * Real.pi) +
    b * Real.sin (2 * Real.pi * t) ^ 2 / (4 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
      (a * Real.cos (2 * Real.pi * t) ^ 2 +
        b * (Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)) +
        c * Real.sin (2 * Real.pi * t) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (a + c) / 2 * s) ((a + c) / 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((a + c) / 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ (a - c) * Real.sin (4 * Real.pi * s) / (8 * Real.pi))
        ((a - c) * Real.cos (4 * Real.pi * t) / 2) t :=
      (((((hasDerivAt_id t).const_mul (4 * Real.pi)).sin).const_mul (a - c)).div_const
        (8 * Real.pi)).congr_deriv (by simp only [id_eq]; field_simp [hpi]; ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ b * Real.sin (2 * Real.pi * s) ^ 2 / (4 * Real.pi))
        (b * (Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t))) t :=
      ((((((hasDerivAt_id t).const_mul (2 * Real.pi)).sin).pow 2).const_mul b).div_const
        (4 * Real.pi)).congr_deriv (by simp only [id_eq]; field_simp [hpi]; ring)
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]
    linear_combination -c * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]; dsimp [F]
  simp only [mul_one, mul_zero, Real.sin_zero]
  rw [show 4 * Real.pi = (4 : ℕ) * Real.pi by norm_num, Real.sin_nat_mul_pi,
    show 2 * Real.pi = (2 : ℕ) * Real.pi by norm_num, Real.sin_nat_mul_pi]; ring

private lemma exists_ift_swap_snd {Ψ : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} {μ₀ : ℝ} {m : ℕ∞}
    (hW : IsOpen W) (hmem : (μ₀, (0 : ℝ)) ∈ W) (hm : 1 ≤ m) (hΨ : ContDiffOn ℝ m Ψ W)
    (hΨ0 : Ψ (μ₀, 0) = 0) (hdμ : deriv (fun μ ↦ Ψ (μ, 0)) μ₀ ≠ 0) :
    ∃ ε₁ > 0, ∃ μCurve : ℝ → ℝ, ContDiffOn ℝ m μCurve (Ioo (-ε₁) ε₁) ∧ μCurve 0 = μ₀ ∧
      ∀ ε ∈ Ioo (-ε₁) ε₁, (μCurve ε, ε) ∈ W ∧ Ψ (μCurve ε, ε) = 0 := by
  set g : ℝ × ℝ → ℝ := fun q ↦ Ψ (q.2, q.1); have hS := hW.preimage continuous_swap
  have hg : ContDiffOn ℝ m g (Prod.swap ⁻¹' W) :=
    hΨ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ hq
  have hmemS : ((0 : ℝ), μ₀) ∈ Prod.swap ⁻¹' W := hmem
  have hn : ((m : ℕ∞) : ℕ∞ω) ≠ 0 := fun h0 ↦ absurd (WithTop.coe_inj.mp h0 ▸ hm) (by decide)
  have hgAt := hg.contDiffAt (hS.mem_nhds hmemS)
  have hval : (fderiv ℝ g (0, μ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      deriv (fun μ ↦ Ψ (μ, 0)) μ₀ := by
    simpa [g, spatialFDeriv_apply] using
      (hasFDerivAt_timeSlice (hgAt.differentiableAt hn)).hasDerivAt.deriv.symm
  have hinv : (fderiv ℝ g (0, μ₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    ⟨Units.mk0 _ (hval.symm ▸ hdμ) • ContinuousLinearEquiv.refl ℝ ℝ,
      ContinuousLinearMap.ext_ring (by simp)⟩
  obtain ⟨U_ε, hU_ε, h0U, hμc⟩ := hg.exists_isOpen_contDiffOn_implicitFunction hS hmemS hn hinv
  set μCurve := hgAt.implicitFunction hn hinv
  have hμ0 : μCurve 0 = μ₀ := hgAt.implicitFunction_apply_self hn hinv
  have hev_z : ∀ᶠ ε in 𝓝 (0 : ℝ), Ψ (μCurve ε, ε) = 0 := by
    filter_upwards [hgAt.eventually_apply_implicitFunction hn hinv] with ε hε
    simpa [g, hΨ0] using hε
  have hev_W := ((hgAt.contDiffAt_implicitFunction hn hinv).continuousAt.prodMk
    continuousAt_id).eventually (hW.mem_nhds (by rwa [hμ0] : (μCurve 0, (0 : ℝ)) ∈ W))
  obtain ⟨ε₁, hε₁, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU_ε.mem_nhds h0U) (hev_W.and hev_z))
  have hIoo : Ioo (-ε₁) ε₁ = ball 0 ε₁ := by simpa using (Real.ball_eq_Ioo (0 : ℝ) ε₁).symm
  exact ⟨ε₁, hε₁, μCurve, hIoo ▸ hμc.mono fun _ hε ↦ (hsub hε).1, hμ0,
    fun _ hε ↦ (hsub (hIoo ▸ hε)).2⟩

private lemma angular_clock_invert {ωf : ℝ → ℝ} (hcont : Continuous ωf)
    (hper : Function.Periodic ωf (2 * Real.pi)) (hpos : ∀ θ : ℝ, 0 < ωf θ) :
    let τ : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, (ωf s)⁻¹; let T : ℝ := τ (2 * Real.pi)
    0 < T ∧ StrictMono τ ∧ Function.Surjective τ ∧
      (∀ θ : ℝ, HasDerivAt τ (ωf θ)⁻¹ θ) ∧ (∀ θ : ℝ, τ (θ + 2 * Real.pi) = τ θ + T) ∧
      ∃ θf : ℝ → ℝ, Continuous θf ∧ θf 0 = 0 ∧ θf (τ Real.pi) = Real.pi ∧
        (∀ t : ℝ, τ (θf t) = t) ∧ (∀ t : ℝ, θf (t + T) = θf t + 2 * Real.pi) ∧
        (∀ t : ℝ, HasDerivAt θf (ωf (θf t)) t) := by
  intro τ T
  have hτ_deriv : ∀ θ : ℝ, HasDerivAt τ (ωf θ)⁻¹ θ := fun θ ↦
    ((hcont.inv₀ fun s ↦ (hpos s).ne').integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hτ_mono : StrictMono τ :=
    strictMono_of_deriv_pos fun θ ↦ by rw [(hτ_deriv θ).deriv]; exact inv_pos.mpr (hpos θ)
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hT_pos : 0 < T := by
    simpa only [hτ0, T] using hτ_mono (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hτ_shift : ∀ θ : ℝ, τ (θ + 2 * Real.pi) = τ θ + T := fun θ ↦ by
    let φ : ℝ → ℝ := fun s ↦ τ (s + 2 * Real.pi) - τ s
    have hφ_d : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
      have hd1 : HasDerivAt (τ ∘ fun u : ℝ ↦ u + 2 * Real.pi) (ωf (s + 2 * Real.pi))⁻¹ s :=
        ((hτ_deriv (s + 2 * Real.pi)).scomp s
          ((hasDerivAt_id' s).add_const (2 * Real.pi))).congr_deriv (one_smul ℝ _)
      exact (hd1.sub (hτ_deriv s)).congr_deriv (by rw [hper s, sub_self])
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hφ_d s).differentiableAt) (fun s ↦ (hφ_d s).deriv) θ 0
    dsimp only [φ, T] at hconst ⊢; rw [zero_add, hτ0, sub_zero] at hconst; linarith
  have hτ_int : ∀ k : ℤ, τ ((k : ℝ) * (2 * Real.pi)) = (k : ℝ) * T := fun k ↦ by
    induction k with
    | zero => simp [hτ0]
    | succ n ih => push_cast at ih ⊢; rw [add_one_mul, hτ_shift, ih]; ring
    | pred n ih =>
      push_cast at ih ⊢; have hsh := hτ_shift ((-(n : ℝ) - 1) * (2 * Real.pi))
      rw [show (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = -(n : ℝ) * (2 * Real.pi) by ring,
        ih] at hsh; linarith
  have hτ_surj : Function.Surjective τ := fun t ↦ by
    set k : ℤ := ⌊t / T⌋
    have himg : t ∈ τ '' Icc ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) :=
      intermediate_value_Icc (by push_cast; linarith [Real.pi_pos])
        (continuous_iff_continuousAt.mpr fun s ↦ (hτ_deriv s).continuousAt).continuousOn
        ⟨by rw [hτ_int k]; exact (le_div_iff₀ hT_pos).mp (Int.floor_le _),
          by rw [hτ_int (k + 1)]; push_cast
             exact ((div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one _)).le⟩
    rcases himg with ⟨θ, _, hθ⟩; exact ⟨θ, hθ⟩
  let iso : ℝ ≃o ℝ := hτ_mono.orderIsoOfSurjective τ hτ_surj; let θf : ℝ → ℝ := iso.symm
  have hright : ∀ t : ℝ, τ (θf t) = t := iso.apply_symm_apply
  have hleft : ∀ θ : ℝ, θf (τ θ) = θ := iso.symm_apply_apply
  have hθ_deriv : ∀ t : ℝ, HasDerivAt θf (ωf (θf t)) t := fun t ↦ by
    have hd := HasDerivAt.of_local_left_inverse iso.symm.continuous.continuousAt (hτ_deriv (θf t))
      (inv_ne_zero (hpos (θf t)).ne') (Eventually.of_forall hright)
    rwa [inv_inv] at hd
  exact ⟨hT_pos, hτ_mono, hτ_surj, hτ_deriv, hτ_shift, θf, iso.symm.continuous,
    by simpa only [hτ0] using hleft 0, hleft Real.pi, hright,
    fun t ↦ hτ_mono.injective (by rw [hright, hτ_shift, hright]), hθ_deriv⟩

/-- **Planar Poincaré–Andronov–Hopf Periodic-Orbit Bifurcation Theorem (`C^(k+2)` regularity along
an equilibrium branch)**: if `F` is `C^(k+2)` on an open neighborhood `U` of `(μ₀, x₀)` with
`F(μ₀, x₀) = 0`, spatial Jacobian `J` satisfying `(J μ₀ x₀).trace = 0` and `0 < (J μ₀ x₀).det`, and
`e` is continuous at `μ₀` with `e μ₀ = x₀`, `F(μ, e μ) = 0` near `μ₀`, and nonzero trace
derivative, then there exist `ε₀ > 0`, a `C^(k+1)` curve `μ` on `Ioo (-ε₀) ε₀` (`μ 0 = μ₀`),
periods `T → 2 * π / √((J μ₀ x₀).det)`, and non-constant `T ε`-periodic orbits `γ ε` converging
uniformly to `x₀` as `ε → 0⁺`. -/
theorem exists_planarHopf_periodic_family_along_of_add_two {F : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {U : Set (ℝ × (ℝ × ℝ))} {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ}
    {e : ℝ → ℝ × ℝ} {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, x₀) ∈ U)
    (hF : ContDiffOn ℝ (k + 2 : ℕ∞) F U) (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det) (he_cont : ContinuousAt e μ₀)
    (he₀ : e μ₀ = x₀) (he_zero : ∀ᶠ μ in 𝓝 μ₀, F (μ, e μ) = 0)
    (htrans : deriv (fun μ ↦ (J μ (e μ)).trace) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε₀ ∧ ContDiffOn ℝ (k + 1 : ℕ∞) μ (Ioo (-ε₀) ε₀) ∧ μ 0 = μ₀ ∧
      Tendsto T (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (J μ₀ x₀).det)) ∧
      (∀ ε ∈ Ioo 0 ε₀, 0 < T ε ∧ Function.Periodic (γ ε) (T ε) ∧
        (∀ t : ℝ, HasDerivAt (γ ε) (F (μ ε, γ ε t)) t) ∧ (∀ t : ℝ, γ ε t ≠ e (μ ε)) ∧
        (∃ t₁ t₂ : ℝ, γ ε t₁ ≠ γ ε t₂) ∧ (∀ t : ℝ, (μ ε, γ ε t) ∈ U)) ∧
      (∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, ‖γ ε t - x₀‖ < δ) := by
  have hk1 : (1 : ℕ∞) ≤ k + 2 := le_trans (by norm_num) le_add_self
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le (WithTop.coe_le_coe.mpr hk1)
  obtain ⟨δ_e, hδ_e, _, _, _, heB_c, heB_mem, _⟩ :=
    exists_planarHopf_equilibrium_branch hU hmem hk1 hF hF0 hJ htr₀ hdet₀
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (Ioo_mem_nhds (sub_lt_self μ₀ hδ_e) (lt_add_of_pos_right μ₀ hδ_e))
    (eventuallyEq_planarEquilibriumBranch_of_continuousAt hU hmem hF1 hF0 hJ htr₀ hdet₀
      he_cont he₀ he_zero))
  set I_μ : Set ℝ := Ioo (μ₀ - δ₀) (μ₀ + δ₀); have hI_μ_open : IsOpen I_μ := isOpen_Ioo
  have hμ₀_mem : μ₀ ∈ I_μ := ⟨sub_lt_self μ₀ hδ₀, lt_add_of_pos_right μ₀ hδ₀⟩
  have he_on_eq : EqOn e (planarEquilibriumBranch F μ₀ x₀) I_μ := fun μ hμ ↦
    (hδ₀_sub (by rwa [Real.ball_eq_Ioo])).2
  have he_c := (heB_c.mono fun μ hμ ↦ (hδ₀_sub (by rwa [Real.ball_eq_Ioo])).1).congr he_on_eq
  have he_U : ∀ μ ∈ I_μ, (μ, e μ) ∈ U ∧ F (μ, e μ) = 0 := fun μ hμ ↦ by
    have h1 := (hδ₀_sub (by rwa [Real.ball_eq_Ioo])).1; rw [he_on_eq hμ]; exact (heB_mem μ h1).2
  set ω₀ : ℝ := Real.sqrt (J μ₀ x₀).det; have hω₀ : 0 < ω₀ := Real.sqrt_pos.mpr hdet₀
  obtain ⟨P, hPdet, hPAP, hPtr⟩ := exists_skew_normal_form htr₀ hdet₀
  let P_cle : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := prodMatrixCLE P hPdet
  set W_G : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | q.1 ∈ I_μ ∧ (q.1, e q.1 + P_cle q.2) ∈ U}
  have hW_G : IsOpen W_G := by
    rw [isOpen_iff_mem_nhds]; intro q hq; have hq1 := hI_μ_open.mem_nhds hq.1
    have hmap_c := continuousAt_fst.prodMk (((he_c.continuousOn.continuousAt hq1).comp
      continuousAt_fst).add (P_cle.continuous.continuousAt.comp continuousAt_snd))
    filter_upwards [continuousAt_fst.preimage_mem_nhds hq1,
      hmap_c.preimage_mem_nhds (hU.mem_nhds hq.2)] with z hz1 hz2 using ⟨hz1, hz2⟩
  let Gtilde : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ P_cle.symm (F (q.1, e q.1 + P_cle q.2))
  have hin_G : ContDiffOn ℝ (k + 2 : ℕ∞) (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, e q.1 + P_cle q.2)) W_G :=
    contDiffOn_fst.prodMk ((he_c.comp contDiffOn_fst fun _ hq ↦ And.left hq).add
      (P_cle.contDiff.comp_contDiffOn contDiffOn_snd))
  have hGtilde_c : ContDiffOn ℝ (k + 2 : ℕ∞) Gtilde W_G :=
    P_cle.symm.contDiff.comp_contDiffOn (hF.comp hin_G fun _ hq ↦ And.right hq)
  have hGtilde_zero : ∀ μ ∈ I_μ, Gtilde (μ, 0) = 0 := fun μ hμ ↦ by simp [Gtilde, (he_U μ hμ).2]
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ ↦ P⁻¹ * J μ (e μ) * P
  have hGtilde_dy : ∀ μ ∈ I_μ, HasFDerivAt (fun y ↦ Gtilde (μ, y)) (prodMatrixCLM (B μ)) 0 :=
    fun μ hμ ↦ by
      have hmid := HasFDerivAt.comp (g := fun z ↦ F (μ, z)) (f := fun y ↦ e μ + P_cle y) 0
        (by simpa using hJ (μ, e μ) (he_U μ hμ).1)
        (((prodMatrixCLM P).hasFDerivAt (x := 0)).const_add (e μ))
      refine (HasFDerivAt.comp (g := P_cle.symm) (f := fun y ↦ F (μ, e μ + P_cle y)) 0
        P_cle.symm.hasFDerivAt hmid).congr_fderiv ?_
      change (prodMatrixCLM P⁻¹).comp ((prodMatrixCLM (J μ (e μ))).comp (prodMatrixCLM P)) = _
      rw [prodMatrixCLM_comp, prodMatrixCLM_comp, ← Matrix.mul_assoc]
  have hB0 : B μ₀ = Matrix.of ![![0, -ω₀], ![ω₀, 0]] := by dsimp only [B]; rw [he₀]; exact hPAP
  have hnhds_G := hW_G.mem_nhds (⟨hμ₀_mem, by simpa [he₀] using hmem⟩ : (μ₀, (0 : ℝ × ℝ)) ∈ W_G)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_G; obtain ⟨A_μ, hA_μ, B_y, hB_y, hAB_G⟩ := hnhds_G
  obtain ⟨δ_μ, hδ_μ, hδ_μ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hI_μ_open.mem_nhds hμ₀_mem) hA_μ)
  obtain ⟨δ_r, hδ_r, hδ_r_sub⟩ := Metric.mem_nhds_iff.mp hB_y
  set J_μ : Set ℝ := Ioo (μ₀ - δ_μ) (μ₀ + δ_μ)
  have hJ_μ_sub : J_μ ⊆ I_μ := fun μ hμ ↦ (hδ_μ_sub (by rwa [Real.ball_eq_Ioo])).1
  have hrect_G : J_μ ×ˢ ball (0 : ℝ × ℝ) δ_r ⊆ W_G := fun ⟨μ, y⟩ ⟨hμ, hy⟩ ↦
    @hAB_G (μ, y) ⟨(hδ_μ_sub (by rwa [Real.ball_eq_Ioo])).2, hδ_r_sub hy⟩
  set W_H : Set (ℝ × ℝ × ℝ) := J_μ ×ˢ Ioo (-δ_r) δ_r ×ˢ (univ : Set ℝ)
  have hW_H : IsOpen W_H := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
  have hstar_G : ∀ p ∈ W_H, ∀ s ∈ Icc (0 : ℝ) 1, (p.1, (s * p.2.1) • uVec p.2.2) ∈ W_G := by
    rintro ⟨μ, r, θ⟩ ⟨hμ, hr, _⟩ s hs; refine hrect_G ⟨hμ, mem_ball_zero_iff.mpr ?_⟩
    have habs : |s * r| ≤ |r| := by
      rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_of_le_one_left (abs_nonneg r) hs.2
    exact (norm_smul_uVec_le (s * r) θ).trans_lt (habs.trans_lt (abs_lt.mpr hr))
  let H : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦
    ∫ s in (0 : ℝ)..1, fderiv ℝ (fun y ↦ Gtilde (p.1, y)) ((s * p.2.1) • uVec p.2.2) (uVec p.2.2)
  have hH_c : ContDiffOn ℝ (k + 1 : ℕ∞) H W_H := by
    have hdfG := hGtilde_c.fderiv_of_isOpen hW_G (by
      rw [show (k + 2 : ℕ∞) = k + 1 + 1 from (add_assoc k 1 1).symm]; push_cast; rfl :
        (((k + 1 : ℕ∞) : ℕ∞ω) + 1) ≤ _)
    let φ : (ℝ × ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun q ↦ (q.1.1, (q.2 * q.1.2.1) • uVec q.1.2.2)
    have hφ_c : ContDiff ℝ (k + 1 : ℕ∞) φ := by dsimp [φ, uVec]; fun_prop
    have hψ_c : ContDiffOn ℝ (k + 1 : ℕ∞)
        (fun q ↦ fderiv ℝ Gtilde (φ q) (0, uVec q.1.2.2)) (φ ⁻¹' W_G) :=
      (hdfG.comp hφ_c.contDiffOn fun _ hq ↦ hq).clm_apply (by dsimp [uVec]; fun_prop)
    refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I))
      (integrable_const (1 : ℝ)) continuous_subtype_val (hW_G.preimage hφ_c.continuous) hψ_c
      (fun p hp t ↦ hstar_G p hp t.1 t.2)).congr fun p hp ↦ ?_
    dsimp only [H, φ]; rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
    rw [one_smul, fderiv_timeSlice ((hGtilde_c.contDiffAt
      (hW_G.mem_nhds (hstar_G p hp t.1 t.2))).differentiableAt (by simp)), spatialFDeriv_apply]
  have hH_per : ∀ μ r θ, H (μ, r, θ + 2 * Real.pi) = H (μ, r, θ) := fun μ r θ ↦ by
    dsimp only [H]; rw [uVec_periodic θ]
  have hH_fac : ∀ p ∈ W_H, Gtilde (p.1, p.2.1 • uVec p.2.2) = p.2.1 • H p := by
    rintro ⟨μ, r, θ⟩ hp
    let c_s : ℝ → ℝ × ℝ := fun s ↦ Gtilde (μ, (s * r) • uVec θ)
    let c_s' : ℝ → ℝ × ℝ := fun s ↦
      r • fderiv ℝ (fun y ↦ Gtilde (μ, y)) ((s * r) • uVec θ) (uVec θ)
    have hdc : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt c_s (c_s' s) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hd_slice : DifferentiableAt ℝ (fun y ↦ Gtilde (μ, y)) ((s * r) • uVec θ) :=
        ((hGtilde_c.contDiffAt (hW_G.mem_nhds (hstar_G (μ, r, θ) hp s hs))).differentiableAt
          (by simp)).comp _ (differentiableAt_const μ |>.prodMk differentiableAt_id)
      have hd_ray : HasDerivAt (fun v : ℝ ↦ (v * r) • uVec θ) (r • uVec θ) s := by
        simpa using ((hasDerivAt_id s).mul_const r).smul_const (uVec θ)
      simpa only [c_s, c_s', Function.comp_def, map_smul] using
        hd_slice.hasFDerivAt.comp_hasDerivAt s hd_ray
    have hcont_c' : ContinuousOn c_s' (Set.uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      have hdf_on := (hGtilde_c.of_le (WithTop.coe_le_coe.mpr
        (le_add_self : (2 : ℕ∞) ≤ k + 2))).continuousOn_fderiv_of_isOpen hW_G (by norm_num)
      refine ((continuousOn_const (c := r)).smul ((hdf_on.comp (by fun_prop)
        (fun s hs ↦ hstar_G (μ, r, θ) hp s hs)).clm_apply
          (continuousOn_const (c := ((0 : ℝ), uVec θ))))).congr fun s hs ↦ ?_
      dsimp only [c_s']; rw [fderiv_timeSlice ((hGtilde_c.contDiffAt
        (hW_G.mem_nhds (hstar_G (μ, r, θ) hp s hs))).differentiableAt (by simp)),
        spatialFDeriv_apply]; rfl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdc hcont_c'.intervalIntegrable
    dsimp only [c_s, c_s'] at hftc
    rw [one_mul, zero_mul, zero_smul, hGtilde_zero μ (hJ_μ_sub hp.1), sub_zero,
      intervalIntegral.integral_smul] at hftc; exact hftc.symm
  have hH_r0 : ∀ μ ∈ J_μ, ∀ θ : ℝ, H (μ, 0, θ) = prodMatrixCLM (B μ) (uVec θ) := fun μ hμ θ ↦ by
    dsimp only [H]; simp only [mul_zero, zero_smul, (hGtilde_dy μ (hJ_μ_sub hμ)).fderiv,
      intervalIntegral.integral_const, sub_zero, one_smul]
  have hH_base : ∀ θ : ℝ, H (μ₀, 0, θ) = ω₀ • vVec θ := fun θ ↦ by
    rw [hH_r0 μ₀ ⟨sub_lt_self μ₀ hδ_μ, lt_add_of_pos_right μ₀ hδ_μ⟩ θ, hB0]
    ext <;> simp [prodMatrixCLM_apply, uVec, vVec]
  let numH : ℝ → ℝ → ℝ → ℝ := fun μ r θ ↦ planarDot (H (μ, r, θ)) (uVec θ)
  let denH : ℝ → ℝ → ℝ → ℝ := fun μ r θ ↦ planarDot (H (μ, r, θ)) (vVec θ)
  let g : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun q ↦
    2 * Real.pi * q.2.2 * numH q.1.1 (q.1.2 * q.2.2) (2 * Real.pi * q.2.1) /
      denH q.1.1 (q.1.2 * q.2.2) (2 * Real.pi * q.2.1)
  set W_g0 := {q : (ℝ × ℝ) × ℝ × ℝ | q.1.1 ∈ J_μ ∧ q.1.2 * q.2.2 ∈ Ioo (-δ_r) δ_r}
  have hW_g0 : IsOpen W_g0 := (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    (isOpen_Ioo.preimage
      ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))
  have hH_comp_g0 : ContDiffOn ℝ (k + 1 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ H (q.1.1, q.1.2 * q.2.2, 2 * Real.pi * q.2.1)) W_g0 :=
    hH_c.comp (by fun_prop) fun q hq ↦ ⟨hq.1, hq.2, mem_univ _⟩
  have hnum_c : ContDiffOn ℝ (k + 1 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ numH q.1.1 (q.1.2 * q.2.2) (2 * Real.pi * q.2.1)) W_g0 := by
    dsimp [numH, planarDot, uVec]
    exact (hH_comp_g0.fst.mul (by fun_prop)).add (hH_comp_g0.snd.mul (by fun_prop))
  have hden_c : ContDiffOn ℝ (k + 1 : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ denH q.1.1 (q.1.2 * q.2.2) (2 * Real.pi * q.2.1)) W_g0 := by
    dsimp [denH, planarDot, vVec]
    exact (hH_comp_g0.fst.mul (by fun_prop)).add (hH_comp_g0.snd.mul (by fun_prop))
  set W_g := {q ∈ W_g0 | ω₀ / 2 < denH q.1.1 (q.1.2 * q.2.2) (2 * Real.pi * q.2.1)}
  have hW_g : IsOpen W_g := by
    rw [isOpen_iff_mem_nhds]; intro q hq
    filter_upwards [hW_g0.mem_nhds hq.1, (hden_c.continuousOn.continuousAt
      (hW_g0.mem_nhds hq.1)).eventually (Ioi_mem_nhds hq.2)] with z hz1 hz2 using ⟨hz1, hz2⟩
  have hg_c : ContDiffOn ℝ (k + 1 : ℕ∞) g W_g :=
    ((by fun_prop : ContDiffOn ℝ (k + 1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ 2 * Real.pi * q.2.2)
      W_g).mul (hnum_c.mono fun _ hq ↦ hq.1)).div (hden_c.mono fun _ hq ↦ hq.1)
      fun _ hq ↦ (lt_trans (half_pos hω₀) hq.2).ne'
  have hden_base : ∀ θ : ℝ, denH μ₀ 0 θ = ω₀ := fun θ ↦ by
    dsimp [denH, planarDot]; rw [hH_base θ]; have hv := planarDot_vVec_self θ
    dsimp [planarDot] at hv; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination ω₀ * hv
  have hnum_base : ∀ θ : ℝ, numH μ₀ 0 θ = 0 := fun θ ↦ by
    dsimp [numH]; rw [hH_base θ]
    have h := planarDot_vVec_uVec θ; dsimp [planarDot] at h ⊢; linear_combination ω₀ * h
  obtain ⟨R, W_p0, hW_p0, hp₀_mem0, hR_c0, hR_base, hR_spec, hR_var⟩ :=
    exists_contDiffOn_nonaut_picard_solution g (μ₀, 0) 1 hW_g
      (fun _ _ ↦ ⟨⟨⟨sub_lt_self μ₀ hδ_μ, lt_add_of_pos_right μ₀ hδ_μ⟩, by simp [hδ_r]⟩,
        by simp [hden_base, half_lt_self hω₀]⟩) hg_c
      ⟨univ, univ_mem, fun _ _ _ _ ↦ by simp [g, hnum_base]⟩
  set W_p : Set (ℝ × ℝ) := {p ∈ W_p0 | ‖R p - ContinuousMap.const _ 1‖ < 1 / 2}
  have hW_p : IsOpen W_p := by
    rw [isOpen_iff_mem_nhds]; intro p hp
    filter_upwards [hW_p0.mem_nhds hp.1, (((hR_c0.continuousOn.continuousAt
      (hW_p0.mem_nhds hp.1)).sub continuousAt_const).norm).eventually (Iio_mem_nhds hp.2)]
      with q hq1 hq2 using ⟨hq1, hq2⟩
  have hp₀_mem : (μ₀, (0 : ℝ)) ∈ W_p := ⟨hp₀_mem0, by rw [hR_base, sub_self, norm_zero]; norm_num⟩
  let ev₁ : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
    ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ ev₁ (R p) - 1
  have hΨ_c : ContDiffOn ℝ (k + 1 : ℕ∞) Ψ W_p :=
    (ev₁.contDiff.comp_contDiffOn (hR_c0.mono fun _ hp ↦ And.left hp)).sub contDiffOn_const
  have hΨ0 : Ψ (μ₀, 0) = 0 := by simp [Ψ, ev₁, hR_base]
  have hB_diff : ∀ i j : Fin 2, HasDerivAt (fun μ ↦ B μ i j) (deriv (fun μ ↦ B μ i j) μ₀) μ₀ := by
    have hk_le : ((k + 1 : ℕ∞) : ℕ∞ω) ≤ ((k + 2 : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.mpr
      (by rw [show (k + 2 : ℕ∞) = (k + 1 : ℕ∞) + 1 from (add_assoc k 1 1).symm]; exact le_self_add)
    have hJe_c : ∀ a b : Fin 2, ContDiffAt ℝ (k + 1 : ℕ∞) (fun μ ↦ J μ (e μ) a b) μ₀ :=
      fun a b ↦ ContDiffAt.comp (g := fun p : ℝ × (ℝ × ℝ) ↦ J p.1 p.2 a b)
        (f := fun μ : ℝ ↦ (μ, e μ)) μ₀ ((contDiffOn_jacobian_entry (k := k + 1) hU
          (by rwa [show (k + 1 : ℕ∞) + 1 = k + 2 from add_assoc k 1 1]) hJ a b).contDiffAt
          (hU.mem_nhds (he_U μ₀ hμ₀_mem).1))
        (contDiffAt_fun_id.prodMk ((he_c.contDiffAt (hI_μ_open.mem_nhds hμ₀_mem)).of_le hk_le))
    intro i j
    have hc : ContDiffAt ℝ (k + 1 : ℕ∞) (fun μ ↦ B μ i j) μ₀ := by
      rw [show (fun μ ↦ B μ i j) = fun μ ↦
          (P⁻¹ i 0 * J μ (e μ) 0 0 + P⁻¹ i 1 * J μ (e μ) 1 0) * P 0 j +
          (P⁻¹ i 0 * J μ (e μ) 0 1 + P⁻¹ i 1 * J μ (e μ) 1 1) * P 1 j from
        funext fun μ ↦ by simp [B, Matrix.mul_apply, Fin.sum_univ_two]]
      exact (((contDiffAt_const.mul (hJe_c 0 0)).add
        (contDiffAt_const.mul (hJe_c 1 0))).mul contDiffAt_const).add
        (((contDiffAt_const.mul (hJe_c 0 1)).add
          (contDiffAt_const.mul (hJe_c 1 1))).mul contDiffAt_const)
    exact (hc.differentiableAt (by simp)).hasDerivAt
  have hΨ_deriv : HasDerivAt (fun μ ↦ Ψ (μ, 0))
      ((Real.pi / ω₀) * deriv (fun μ ↦ (J μ (e μ)).trace) μ₀) μ₀ := by
    refine (hR_var (fun μ ↦ (μ, 0)) μ₀ (contDiff_id.prodMk contDiff_const) rfl).congr_deriv ?_
    have hint_eq : (∫ t in (0 : ℝ)..1, deriv (fun μ ↦ g ((μ, 0), t, 1)) μ₀) =
        ∫ t in (0 : ℝ)..1, (2 * Real.pi / ω₀) *
          (deriv (fun μ ↦ B μ 0 0) μ₀ * Real.cos (2 * Real.pi * t) ^ 2 +
            (deriv (fun μ ↦ B μ 0 1) μ₀ + deriv (fun μ ↦ B μ 1 0) μ₀) *
              (Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)) +
            deriv (fun μ ↦ B μ 1 1) μ₀ * Real.sin (2 * Real.pi * t) ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; set θ : ℝ := 2 * Real.pi * t
      let num_t : ℝ → ℝ := fun μ ↦ B μ 0 0 * Real.cos θ ^ 2 +
        (B μ 0 1 + B μ 1 0) * (Real.cos θ * Real.sin θ) + B μ 1 1 * Real.sin θ ^ 2
      let den_t : ℝ → ℝ := fun μ ↦ -B μ 0 0 * (Real.cos θ * Real.sin θ) -
        B μ 0 1 * Real.sin θ ^ 2 + B μ 1 0 * Real.cos θ ^ 2 + B μ 1 1 * (Real.cos θ * Real.sin θ)
      have hgev : (fun μ ↦ g ((μ, 0), t, 1)) =ᶠ[𝓝 μ₀] fun μ ↦ 2 * Real.pi * num_t μ / den_t μ := by
        filter_upwards [Ioo_mem_nhds (sub_lt_self μ₀ hδ_μ) (lt_add_of_pos_right μ₀ hδ_μ)] with μ hμ
        have h1 : numH μ 0 θ = num_t μ := by
          simp [numH, num_t, hH_r0 μ hμ θ, prodMatrixCLM_apply, planarDot, uVec, θ]; ring
        have h2 : denH μ 0 θ = den_t μ := by
          simp [denH, den_t, hH_r0 μ hμ θ, prodMatrixCLM_apply, planarDot, uVec, vVec, θ]; ring
        dsimp only [g]; rw [zero_mul, mul_one, h1, h2]
      have hnum0 : num_t μ₀ = 0 := by dsimp [num_t]; rw [hB0]; simp
      have hden0 : den_t μ₀ = ω₀ := by
        dsimp [den_t]; rw [hB0]; simp; linear_combination ω₀ * Real.sin_sq_add_cos_sq θ
      have hd_num : HasDerivAt num_t _ μ₀ :=
        (((hB_diff 0 0).mul_const _).add (((hB_diff 0 1).add (hB_diff 1 0)).mul_const _)).add
          ((hB_diff 1 1).mul_const _)
      have hd_den : HasDerivAt den_t _ μ₀ :=
        ((((hB_diff 0 0).neg.mul_const _).sub ((hB_diff 0 1).mul_const _)).add
          ((hB_diff 1 0).mul_const _)).add ((hB_diff 1 1).mul_const _)
      have hd_quot := ((hd_num.const_mul (2 * Real.pi)).div hd_den
        (by rw [hden0]; exact hω₀.ne')).congr_of_eventuallyEq hgev
      rw [hd_quot.deriv, hnum0, hden0]
      have hω_ne : ω₀ ≠ 0 := hω₀.ne'; field_simp [hω_ne]; ring
    rw [hint_eq, intervalIntegral.integral_const_mul, integral_trig_form]
    have hd_sum : HasDerivAt (fun μ ↦ B μ 0 0 + B μ 1 1)
        (deriv (fun μ ↦ B μ 0 0) μ₀ + deriv (fun μ ↦ B μ 1 1) μ₀) μ₀ :=
      (hB_diff 0 0).add (hB_diff 1 1)
    rw [show (fun μ ↦ B μ 0 0 + B μ 1 1) = fun μ ↦ (J μ (e μ)).trace from
      funext fun μ ↦ by simpa only [Matrix.trace_fin_two] using hPtr (J μ (e μ))] at hd_sum
    linear_combination (Real.pi / ω₀) * hd_sum.deriv.symm
  obtain ⟨ε₀, hε₀, μCurve, hμ_c, hμ0, hμ_spec⟩ := exists_ift_swap_snd hW_p hp₀_mem le_add_self
    hΨ_c hΨ0 (by
      rw [hΨ_deriv.deriv]; exact mul_ne_zero (div_ne_zero Real.pi_ne_zero hω₀.ne') htrans)
  have hper_g : ∀ p t ρ, g (p, t + 1, ρ) = g (p, t, ρ) := fun p t ρ ↦ by
    dsimp only [g, numH, denH]; rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi
      by ring, hH_per, uVec_periodic, vVec_periodic]
  have h_orbit : ∀ ε ∈ Ioo 0 ε₀, ∃ (T_ε : ℝ) (γ_ε : ℝ → ℝ × ℝ), 0 < T_ε ∧
      |T_ε - 2 * Real.pi / ω₀| ≤ (4 * Real.pi / ω₀ ^ 2) * sSup ((fun θ ↦ |denH (μCurve ε)
        (ε * R (μCurve ε, ε) (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))) θ - ω₀|) ''
        Icc 0 (2 * Real.pi)) ∧
      Function.Periodic γ_ε T_ε ∧ (∀ t : ℝ, HasDerivAt γ_ε (F (μCurve ε, γ_ε t)) t) ∧
      (∀ t : ℝ, γ_ε t ≠ e (μCurve ε)) ∧ (∃ t₁ t₂ : ℝ, γ_ε t₁ ≠ γ_ε t₂) ∧
      (∀ t : ℝ, (μCurve ε, γ_ε t) ∈ U) ∧ (∀ t : ℝ, ‖γ_ε t - e (μCurve ε)‖ ≤
        ‖(P_cle : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ((3 / 2) * ε)) := by
    intro ε hε; set p := (μCurve ε, ε)
    obtain ⟨hpW, hΨp⟩ := hμ_spec ε ⟨by linarith [hε.1, hε.2], hε.2⟩
    obtain ⟨hpath, hinit0, _, hsol0⟩ := hR_spec p hpW.1
    have hR_bounds : ∀ s : Icc (0 : ℝ) 1, 1 / 2 < R p s ∧ R p s < 3 / 2 := fun s ↦ by
      have hn := (ContinuousMap.norm_coe_le_norm (R p - ContinuousMap.const _ 1) s).trans_lt hpW.2
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs,
        abs_lt] at hn; exact ⟨by linarith, by linarith⟩
    let ρ_loc : ℝ → ℝ := fun t ↦ R p (projIcc 0 1 zero_le_one t)
    set K_ρ : Set ℝ := {ρ : ℝ | 1 / 2 < ρ ∧ ρ < 3 / 2 ∧ ε * ρ ∈ Ioo 0 δ_r}
    have hloc_K : ∀ t ∈ Icc (0 : ℝ) (0 + 1), ρ_loc t ∈ K_ρ := fun t ht ↦ by
      rw [zero_add] at ht; have hb := hR_bounds ⟨t, ht⟩; have hw := (hpath ⟨t, ht⟩).1.2
      dsimp only [ρ_loc]; rw [projIcc_of_mem zero_le_one ht]
      exact ⟨hb.1, hb.2, ⟨mul_pos hε.1 (by linarith), hw.2⟩⟩
    have hloc_eq : ρ_loc (0 + 1) = ρ_loc 0 := by
      rw [zero_add]; dsimp only [ρ_loc]
      rw [projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one),
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one),
        (sub_eq_zero.mp hΨp : R p _ = 1), hinit0]
    obtain ⟨ρ_per, ⟨hρ_per, hρ_deriv⟩, hρ_eqOn, hρ_K⟩ :=
      exists_isNonautPeriodicODESol_of_eq_endpoint zero_lt_one (hper_g p) hloc_K
        (by simpa only [zero_add] using hsol0) hloc_eq
    rw [zero_add] at hρ_eqOn; let r_ε : ℝ → ℝ := fun θ ↦ ε * ρ_per (θ / (2 * Real.pi))
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hr_per : Function.Periodic r_ε (2 * Real.pi) := fun θ ↦ by
      dsimp only [r_ε]; rw [show (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 by
        field_simp [h2pi_pos.ne'], hρ_per]
    have hr_bounds : ∀ θ : ℝ, 0 < r_ε θ ∧ r_ε θ < δ_r ∧ r_ε θ < (3 / 2) * ε := fun θ ↦ by
      obtain ⟨_, h2, h3⟩ := hρ_K (θ / (2 * Real.pi))
      exact ⟨h3.1, h3.2, by dsimp [r_ε]; nlinarith [hε.1]⟩
    have hden_low : ∀ θ : ℝ, ω₀ / 2 < denH (μCurve ε) (r_ε θ) θ := fun θ ↦ by
      set s := θ / (2 * Real.pi); set k_z : ℤ := ⌊s⌋; set s₀ : ℝ := s - k_z
      have hs₀_mem : s₀ ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le s), sub_le_iff_le_add'.mpr (Int.lt_floor_add_one s).le⟩
      have hρ_sh : ρ_per s = R p ⟨s₀, hs₀_mem⟩ := by
        rw [show s = s₀ + (k_z : ℝ) * 1 by dsimp [s₀]; ring,
          Function.Periodic.int_mul hρ_per k_z s₀, hρ_eqOn hs₀_mem]
        simp [ρ_loc, projIcc_of_mem zero_le_one hs₀_mem]
      have hden_per : Function.Periodic (fun u ↦ denH (μCurve ε) (r_ε θ) u) (2 * Real.pi) :=
        fun u ↦ by dsimp [denH]; rw [hH_per, vVec_periodic]
      have hd_sh := Function.Periodic.int_mul hden_per k_z (2 * Real.pi * s₀)
      rw [show 2 * Real.pi * s₀ + (k_z : ℝ) * (2 * Real.pi) = θ by
        dsimp [s₀, s]; field_simp [h2pi_pos.ne']; ring] at hd_sh
      rw [hd_sh]; dsimp only [r_ε]; rw [hρ_sh]; exact (hpath ⟨s₀, hs₀_mem⟩).2
    let ω_ε : ℝ → ℝ := fun θ ↦ denH (μCurve ε) (r_ε θ) θ
    have hr_deriv : ∀ θ : ℝ, HasDerivAt r_ε (r_ε θ * numH (μCurve ε) (r_ε θ) θ / ω_ε θ) θ :=
      fun θ ↦ by
        have hd_in : HasDerivAt (fun u : ℝ ↦ u / (2 * Real.pi)) (1 / (2 * Real.pi)) θ := by
          simpa using (hasDerivAt_id θ).div_const (2 * Real.pi)
        refine (((hρ_deriv (θ / (2 * Real.pi))).comp θ hd_in).const_mul ε).congr_deriv ?_
        dsimp only [g, r_ε, ω_ε, p]
        rw [show 2 * Real.pi * (θ / (2 * Real.pi)) = θ by field_simp [h2pi_pos.ne']]
        have hω_ne := (lt_trans (half_pos hω₀) (hden_low θ)).ne'; field_simp [h2pi_pos.ne', hω_ne]
    have hr_cont := continuous_iff_continuousAt.mpr fun θ ↦ (hr_deriv θ).continuousAt
    have hω_cont : Continuous ω_ε := by
      have hH_θ := hH_c.continuousOn.comp_continuous
        (continuous_const.prodMk (hr_cont.prodMk continuous_id))
        fun θ ↦ ⟨(hpath ⟨0, left_mem_Icc.mpr zero_le_one⟩).1.1,
          ⟨by linarith [(hr_bounds θ).1, hδ_r], (hr_bounds θ).2.1⟩, mem_univ _⟩
      dsimp [ω_ε, denH, planarDot, vVec]
      exact (hH_θ.fst.mul (by fun_prop)).add (hH_θ.snd.mul (by fun_prop))
    have hω_per : Function.Periodic ω_ε (2 * Real.pi) := fun θ ↦ by
      dsimp [ω_ε, denH]; rw [hr_per θ, hH_per, vVec_periodic]
    have hω_pos : ∀ θ : ℝ, 0 < ω_ε θ := fun θ ↦ lt_trans (half_pos hω₀) (hden_low θ)
    obtain ⟨hT_pos, _, _, _, _, θ_ε, _, hθ0, hθpi, _, hθ_shift, hθ_deriv⟩ :=
      angular_clock_invert hω_cont hω_per hω_pos
    set τ_ε : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, (ω_ε s)⁻¹; set T_ε : ℝ := τ_ε (2 * Real.pi)
    let y_ε : ℝ → ℝ × ℝ := fun t ↦ r_ε (θ_ε t) • uVec (θ_ε t)
    let γ_ε : ℝ → ℝ × ℝ := fun t ↦ e (μCurve ε) + P_cle (y_ε t)
    have hT_est : |T_ε - 2 * Real.pi / ω₀| ≤ (4 * Real.pi / ω₀ ^ 2) * sSup ((fun θ ↦
        |denH (μCurve ε) (ε * R p (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))) θ - ω₀|) ''
        Icc 0 (2 * Real.pi)) := by
      let errf : ℝ → ℝ := fun θ ↦
        |denH (μCurve ε) (ε * R p (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))) θ - ω₀|
      have herr_eq : EqOn (fun θ ↦ |ω_ε θ - ω₀|) errf (Icc 0 (2 * Real.pi)) := fun θ hθ ↦ by
        dsimp only [ω_ε, errf, r_ε]
        rw [hρ_eqOn ⟨div_nonneg hθ.1 h2pi_pos.le, (div_le_one h2pi_pos).mpr hθ.2⟩]
      have hbdd := (isCompact_Icc.image_of_continuousOn
        (((hω_cont.sub continuous_const).abs.continuousOn).congr herr_eq.symm)).bddAbove
      set M_sup := sSup (errf '' Icc 0 (2 * Real.pi))
      rw [show T_ε - 2 * Real.pi / ω₀ = ∫ s in (0 : ℝ)..(2 * Real.pi), ((ω_ε s)⁻¹ - ω₀⁻¹) by
        dsimp only [T_ε, τ_ε]
        rw [show 2 * Real.pi / ω₀ = ∫ s in (0 : ℝ)..(2 * Real.pi), ω₀⁻¹ by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv],
          ← intervalIntegral.integral_sub (f := fun s ↦ (ω_ε s)⁻¹) (g := fun _ ↦ ω₀⁻¹)
            ((hω_cont.inv₀ fun s ↦ (hω_pos s).ne').intervalIntegrable 0 (2 * Real.pi))
            intervalIntegrable_const], ← Real.norm_eq_abs]
      have hpt_le : ∀ s ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
          ‖(ω_ε s)⁻¹ - ω₀⁻¹‖ ≤ (2 / ω₀ ^ 2) * M_sup := fun s hs ↦ by
        rw [uIoc_of_le h2pi_pos.le] at hs; have hs_Icc : s ∈ Icc 0 (2 * Real.pi) := ⟨hs.1.le, hs.2⟩
        have hle_sup : |ω_ε s - ω₀| ≤ M_sup := by
          rw [show |ω_ε s - ω₀| = errf s from herr_eq hs_Icc]; exact le_csSup hbdd ⟨s, hs_Icc, rfl⟩
        rw [Real.norm_eq_abs, inv_sub_inv (hω_pos s).ne' hω₀.ne', abs_div, abs_mul,
          abs_of_pos (hω_pos s), abs_of_pos hω₀, abs_sub_comm]
        calc |ω_ε s - ω₀| / (ω_ε s * ω₀)
            ≤ |ω_ε s - ω₀| / (ω₀ ^ 2 / 2) := div_le_div_of_nonneg_left (abs_nonneg _)
              (by positivity) (by nlinarith [hden_low s])
          _ = (2 / ω₀ ^ 2) * |ω_ε s - ω₀| := by ring
          _ ≤ (2 / ω₀ ^ 2) * M_sup := mul_le_mul_of_nonneg_left hle_sup (by positivity)
      calc ‖∫ s in (0 : ℝ)..(2 * Real.pi), ((ω_ε s)⁻¹ - ω₀⁻¹)‖
          ≤ (2 / ω₀ ^ 2 * M_sup) * |2 * Real.pi - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
        _ = (4 * Real.pi / ω₀ ^ 2) * M_sup := by rw [sub_zero, abs_of_pos h2pi_pos]; ring
    have hγ_per : Function.Periodic γ_ε T_ε := fun t ↦ by
      dsimp only [γ_ε, y_ε]; rw [hθ_shift t, hr_per (θ_ε t), uVec_periodic (θ_ε t)]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ_ε (F (μCurve ε, γ_ε t)) t := fun t ↦ by
      set θ := θ_ε t
      have hdr_t : HasDerivAt (fun s ↦ r_ε (θ_ε s)) (r_ε θ * numH (μCurve ε) (r_ε θ) θ) t :=
        ((hr_deriv θ).scomp t (hθ_deriv t)).congr_deriv
          (by have hne := (hω_pos θ).ne'; rw [smul_eq_mul]; field_simp [hne]; dsimp only [θ]; ring)
      have hdy : HasDerivAt y_ε (Gtilde (μCurve ε, y_ε t)) t := by
        refine (hdr_t.smul ((hasDerivAt_uVec θ).scomp t (hθ_deriv t))).congr_deriv ?_
        have hortho := ortho_decomp_uVec_vVec (H (μCurve ε, r_ε θ, θ)) θ
        have hfac := hH_fac (μCurve ε, r_ε θ, θ) ⟨(hpath ⟨0, left_mem_Icc.mpr zero_le_one⟩).1.1,
          ⟨by linarith [(hr_bounds θ).1, hδ_r], (hr_bounds θ).2.1⟩, mem_univ _⟩
        have hfac' : Gtilde (μCurve ε, y_ε t) =
            r_ε θ • (numH (μCurve ε) (r_ε θ) θ • uVec θ + ω_ε θ • vVec θ) := by
          dsimp only [y_ε, numH, denH, ω_ε, θ] at hortho hfac ⊢
          rw [hfac]; exact congrArg (r_ε (θ_ε t) • ·) hortho.symm
        rw [hfac']; ext <;> simp <;> ring
      exact ((P_cle.hasFDerivAt.comp_hasDerivAt t hdy).const_add (e (μCurve ε))).congr_deriv
        (by simp [Gtilde, γ_ε])
    have hγ_ne_eq : ∀ t : ℝ, γ_ε t ≠ e (μCurve ε) := fun t h_eq ↦ by
      have hy0 : y_ε t = 0 := P_cle.injective <| by
        simpa [γ_ε] using add_left_cancel (h_eq.trans (add_zero (e (μCurve ε))).symm)
      have hu := planarDot_uVec_self (θ_ε t)
      have hdot : planarDot (y_ε t) (uVec (θ_ε t)) = r_ε (θ_ε t) := by
        dsimp [y_ε, planarDot] at hu ⊢; linear_combination r_ε (θ_ε t) * hu
      rw [hy0] at hdot; dsimp [planarDot] at hdot; linarith [(hr_bounds (θ_ε t)).1]
    have hγ_nonconst : ∃ t₁ t₂ : ℝ, γ_ε t₁ ≠ γ_ε t₂ := by
      refine ⟨0, τ_ε Real.pi, fun h_eq ↦ ?_⟩
      have hy_eq : y_ε 0 = y_ε (τ_ε Real.pi) := P_cle.injective (add_left_cancel h_eq)
      dsimp only [y_ε] at hy_eq; rw [hθ0, hθpi] at hy_eq; have h1 := congrArg Prod.fst hy_eq
      simp only [uVec, Prod.smul_fst, smul_eq_mul, Real.cos_zero, Real.cos_pi, mul_one,
        mul_neg] at h1; linarith [(hr_bounds 0).1, (hr_bounds Real.pi).1]
    have hγ_U : ∀ t : ℝ, (μCurve ε, γ_ε t) ∈ U := fun t ↦
      (@hrect_G (μCurve ε, y_ε t) ⟨(hpath ⟨0, left_mem_Icc.mpr zero_le_one⟩).1.1,
        mem_ball_zero_iff.mpr ((norm_smul_uVec_le _ _).trans_lt
          ((abs_of_pos (hr_bounds (θ_ε t)).1).trans_lt (hr_bounds (θ_ε t)).2.1))⟩).2
    have hγ_bound : ∀ t : ℝ, ‖γ_ε t - e (μCurve ε)‖ ≤
        ‖(P_cle : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ((3 / 2) * ε) := fun t ↦ by
      dsimp only [γ_ε]; rw [add_sub_cancel_left]
      exact ((P_cle : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm (y_ε t)).trans
        (mul_le_mul_of_nonneg_left ((norm_smul_uVec_le _ _).trans
          ((abs_of_pos (hr_bounds (θ_ε t)).1).le.trans (hr_bounds (θ_ε t)).2.2.le))
          (norm_nonneg _))
    exact ⟨T_ε, γ_ε, hT_pos, hT_est, hγ_per, hγ_deriv, hγ_ne_eq, hγ_nonconst, hγ_U, hγ_bound⟩
  classical
  let T : ℝ → ℝ := fun ε ↦ if h : ε ∈ Ioo 0 ε₀ then (h_orbit ε h).choose else 2 * Real.pi / ω₀
  let γ : ℝ → ℝ → ℝ × ℝ := fun ε ↦
    if h : ε ∈ Ioo 0 ε₀ then (h_orbit ε h).choose_spec.choose else fun _ ↦ x₀
  refine ⟨ε₀, μCurve, T, γ, hε₀, hμ_c, hμ0, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]; intro δ hδ
    let η_t : ℝ := δ / (4 * Real.pi / ω₀ ^ 2 + 1); have hη_t : 0 < η_t := div_pos hδ (by positivity)
    have hden_W_H : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ denH q.1 q.2.1 q.2.2) W_H := by
      dsimp [denH, planarDot, vVec]
      exact (hH_c.continuousOn.fst.mul (by fun_prop)).add (hH_c.continuousOn.snd.mul (by fun_prop))
    have hK_seg : IsCompact ({μ₀} ×ˢ {(0 : ℝ)} ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
    obtain ⟨δ_u, hδ_u, huc⟩ := Metric.mem_uniformity_dist.mp <|
      hK_seg.uniformContinuousAt_of_continuousAt (fun q : ℝ × ℝ × ℝ ↦ denH q.1 q.2.1 q.2.2)
        (fun q hq ↦ hden_W_H.continuousAt (hW_H.mem_nhds
          ⟨by rw [mem_singleton_iff.mp hq.1]
              exact ⟨sub_lt_self μ₀ hδ_μ, lt_add_of_pos_right μ₀ hδ_μ⟩,
            by rw [mem_singleton_iff.mp hq.2.1]; exact ⟨neg_lt_zero.mpr hδ_r, hδ_r⟩, mem_univ _⟩))
        (Metric.dist_mem_uniformity (half_pos hη_t))
    have hμ_cont0 := hμ_c.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) hε₀)
    have hμ_near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |μCurve ε - μ₀| < δ_u := by
      filter_upwards [nhdsWithin_le_nhds (hμ_cont0.preimage_mem_nhds
        (by rw [hμ0]; exact Metric.ball_mem_nhds μ₀ hδ_u))] with ε hε
      simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using hε
    filter_upwards [Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT (by positivity : 0 < (2 / 3) * δ_u),
      hμ_near] with ε hε_0 hε_r hε_μ
    dsimp only [T]; rw [dite_eq_left_of_eq_true (eq_true hε_0)]
    have hspec := (h_orbit ε hε_0).choose_spec.choose_spec
    set errf : ℝ → ℝ := fun θ ↦
      |denH (μCurve ε) (ε * R (μCurve ε, ε) (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))) θ - ω₀|
    have hsup_le : sSup (errf '' Icc 0 (2 * Real.pi)) ≤ η_t / 2 := by
      refine csSup_le ⟨errf 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩ ?_; rintro _ ⟨θ, hθ, rfl⟩
      have hpW := (hμ_spec ε ⟨by linarith [hε_0.1, hε_0.2], hε_0.2⟩).1
      set r_val := R (μCurve ε, ε) (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))
      have hn := (ContinuousMap.norm_coe_le_norm (R (μCurve ε, ε) - ContinuousMap.const _ 1)
        (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))).trans_lt hpW.2
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs,
        abs_lt] at hn
      have hr_lt : |ε * r_val - 0| < δ_u := by
        rw [sub_zero, abs_of_pos (mul_pos hε_0.1 (by linarith : 0 < r_val))]
        nlinarith [hε_r.2, hε_0.1]
      have hd_prod : dist (μ₀, (0 : ℝ), θ) (μCurve ε, ε * r_val, θ) < δ_u := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact max_lt (by rwa [Real.dist_eq, abs_sub_comm]) (by rwa [Real.dist_eq, abs_sub_comm])
      have hd_val : dist (denH μ₀ 0 θ) (denH (μCurve ε) (ε * r_val) θ) < η_t / 2 :=
        @huc (μ₀, 0, θ) (μCurve ε, ε * r_val, θ) hd_prod ⟨rfl, rfl, hθ⟩
      rw [Real.dist_eq, hden_base θ, abs_sub_comm] at hd_val; exact hd_val.le
    rw [Real.dist_eq]
    have h1 := hspec.2.1.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
    have h2 : (4 * Real.pi / ω₀ ^ 2 + 1) * η_t = δ := mul_div_cancel₀ δ (by positivity)
    nlinarith [hη_t, show 0 ≤ 4 * Real.pi / ω₀ ^ 2 by positivity]
  · intro ε hε; dsimp only [T, γ]
    rw [dite_eq_left_of_eq_true (eq_true hε), dite_eq_left_of_eq_true (eq_true hε)]
    have hs := (h_orbit ε hε).choose_spec.choose_spec
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
  · intro δ hδ
    have hμ_cont0 := hμ_c.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) hε₀)
    have he_μ_c : ContinuousAt (fun ε ↦ e (μCurve ε)) 0 :=
      ContinuousAt.comp (g := e) (f := μCurve) (by rwa [hμ0]) hμ_cont0
    have he_near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖e (μCurve ε) - x₀‖ < δ / 2 := by
      filter_upwards [nhdsWithin_le_nhds (he_μ_c.preimage_mem_nhds
        (by rw [hμ0, he₀]; exact Metric.ball_mem_nhds x₀ (half_pos hδ)))] with ε hε
      simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm] using hε
    let C_P : ℝ := ‖(P_cle : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1; have hC_P : 0 < C_P := by positivity
    filter_upwards [Ioo_mem_nhdsGT hε₀,
      Ioo_mem_nhdsGT (by positivity : 0 < (δ / 2) / ((3 / 2) * C_P)), he_near]
      with ε hε_0 hε_small he_lt t
    dsimp only [γ]; rw [dite_eq_left_of_eq_true (eq_true hε_0)]
    have hb := (h_orbit ε hε_0).choose_spec.choose_spec.2.2.2.2.2.2.2 t
    have hlt1 := mul_lt_mul_of_pos_left hε_small.2 (by positivity : 0 < (3 / 2) * C_P)
    rw [mul_div_cancel₀ _ (by positivity)] at hlt1
    have hmul : ‖(P_cle : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ((3 / 2) * ε) < δ / 2 := by
      nlinarith [hε_0.1, show ‖(P_cle : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ C_P by dsimp [C_P]; linarith]
    have htri := norm_sub_le_norm_sub_add_norm_sub ((h_orbit ε hε_0).choose_spec.choose t)
      (e (μCurve ε)) x₀
    linarith

/-- **Planar Poincaré–Andronov–Hopf Bifurcation (`C²` along an equilibrium branch)**. -/
theorem exists_planarHopf_periodic_family_along {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {U : Set (ℝ × (ℝ × ℝ))}
    {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} {e : ℝ → ℝ × ℝ}
    (hU : IsOpen U) (hmem : (μ₀, x₀) ∈ U) (hF : ContDiffOn ℝ 2 F U) (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det) (he_cont : ContinuousAt e μ₀)
    (he₀ : e μ₀ = x₀) (he_zero : ∀ᶠ μ in 𝓝 μ₀, F (μ, e μ) = 0)
    (htrans : deriv (fun μ ↦ (J μ (e μ)).trace) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε₀ ∧ ContDiffOn ℝ 1 μ (Ioo (-ε₀) ε₀) ∧ μ 0 = μ₀ ∧
      Tendsto T (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (J μ₀ x₀).det)) ∧
      (∀ ε ∈ Ioo 0 ε₀, 0 < T ε ∧ Function.Periodic (γ ε) (T ε) ∧
        (∀ t : ℝ, HasDerivAt (γ ε) (F (μ ε, γ ε t)) t) ∧ (∀ t : ℝ, γ ε t ≠ e (μ ε)) ∧
        (∃ t₁ t₂ : ℝ, γ ε t₁ ≠ γ ε t₂) ∧ (∀ t : ℝ, (μ ε, γ ε t) ∈ U)) ∧
      (∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, ‖γ ε t - x₀‖ < δ) :=
  exists_planarHopf_periodic_family_along_of_add_two (k := 0) hU hmem hF hF0 hJ htr₀ hdet₀
    he_cont he₀ he_zero htrans

/-- **Planar Poincaré–Andronov–Hopf Bifurcation (`C^(k+2)` via automatic IFT continuation)**. -/
theorem exists_planarHopf_periodic_family_of_add_two {F : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    {U : Set (ℝ × (ℝ × ℝ))} {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ}
    {k : ℕ∞} (hU : IsOpen U) (hmem : (μ₀, x₀) ∈ U) (hF : ContDiffOn ℝ (k + 2 : ℕ∞) F U)
    (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det)
    (htrans : deriv (fun μ ↦ (J μ (planarEquilibriumBranch F μ₀ x₀ μ)).trace) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε₀ ∧ ContDiffOn ℝ (k + 1 : ℕ∞) μ (Ioo (-ε₀) ε₀) ∧ μ 0 = μ₀ ∧
      Tendsto T (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (J μ₀ x₀).det)) ∧
      (∀ ε ∈ Ioo 0 ε₀, 0 < T ε ∧ Function.Periodic (γ ε) (T ε) ∧
        (∀ t : ℝ, HasDerivAt (γ ε) (F (μ ε, γ ε t)) t) ∧
        (∀ t : ℝ, γ ε t ≠ planarEquilibriumBranch F μ₀ x₀ (μ ε)) ∧
        (∃ t₁ t₂ : ℝ, γ ε t₁ ≠ γ ε t₂) ∧ (∀ t : ℝ, (μ ε, γ ε t) ∈ U)) ∧
      (∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, ‖γ ε t - x₀‖ < δ) := by
  obtain ⟨δ, hδ, _, _, _, he_c, he_mem, _⟩ := exists_planarHopf_equilibrium_branch hU hmem
    (le_trans (by norm_num) le_add_self) hF hF0 hJ htr₀ hdet₀
  have hIoo := Ioo_mem_nhds (sub_lt_self μ₀ hδ) (lt_add_of_pos_right μ₀ hδ)
  exact exists_planarHopf_periodic_family_along_of_add_two hU hmem hF hF0 hJ htr₀ hdet₀
    (he_c.continuousOn.continuousAt hIoo) (planarEquilibriumBranch_self F μ₀ x₀)
    (Filter.eventually_of_mem hIoo fun μ hμ ↦ (he_mem μ hμ).2.2) htrans

/-- **Planar Poincaré–Andronov–Hopf Bifurcation (`C²` via automatic IFT continuation)**. -/
theorem exists_planarHopf_periodic_family {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {U : Set (ℝ × (ℝ × ℝ))}
    {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} (hU : IsOpen U)
    (hmem : (μ₀, x₀) ∈ U) (hF : ContDiffOn ℝ 2 F U) (hF0 : F (μ₀, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det)
    (htrans : deriv (fun μ ↦ (J μ (planarEquilibriumBranch F μ₀ x₀ μ)).trace) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε₀ ∧ ContDiffOn ℝ 1 μ (Ioo (-ε₀) ε₀) ∧ μ 0 = μ₀ ∧
      Tendsto T (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (J μ₀ x₀).det)) ∧
      (∀ ε ∈ Ioo 0 ε₀, 0 < T ε ∧ Function.Periodic (γ ε) (T ε) ∧
        (∀ t : ℝ, HasDerivAt (γ ε) (F (μ ε, γ ε t)) t) ∧
        (∀ t : ℝ, γ ε t ≠ planarEquilibriumBranch F μ₀ x₀ (μ ε)) ∧
        (∃ t₁ t₂ : ℝ, γ ε t₁ ≠ γ ε t₂) ∧ (∀ t : ℝ, (μ ε, γ ε t) ∈ U)) ∧
      (∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, ‖γ ε t - x₀‖ < δ) :=
  exists_planarHopf_periodic_family_of_add_two (k := 0) hU hmem hF hF0 hJ htr₀ hdet₀ htrans

/-- **Planar Poincaré–Andronov–Hopf Bifurcation for a Parameter-Independent Equilibrium `x₀`**. -/
theorem exists_planarHopf_periodic_family_const {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} {U : Set (ℝ × (ℝ × ℝ))}
    {J : ℝ → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {μ₀ : ℝ} {x₀ : ℝ × ℝ} {k : ℕ∞} (hU : IsOpen U)
    (hmem : (μ₀, x₀) ∈ U) (hF : ContDiffOn ℝ (k + 2 : ℕ∞) F U)
    (hF_const : ∀ᶠ μ in 𝓝 μ₀, F (μ, x₀) = 0)
    (hJ : ∀ p ∈ U, HasFDerivAt (fun y ↦ F (p.1, y)) (prodMatrixCLM (J p.1 p.2)) p.2)
    (htr₀ : (J μ₀ x₀).trace = 0) (hdet₀ : 0 < (J μ₀ x₀).det)
    (htrans : deriv (fun μ ↦ (J μ x₀).trace) μ₀ ≠ 0) :
    ∃ (ε₀ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε₀ ∧ ContDiffOn ℝ (k + 1 : ℕ∞) μ (Ioo (-ε₀) ε₀) ∧ μ 0 = μ₀ ∧
      Tendsto T (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (J μ₀ x₀).det)) ∧
      (∀ ε ∈ Ioo 0 ε₀, 0 < T ε ∧ Function.Periodic (γ ε) (T ε) ∧
        (∀ t : ℝ, HasDerivAt (γ ε) (F (μ ε, γ ε t)) t) ∧ (∀ t : ℝ, γ ε t ≠ x₀) ∧
        (∃ t₁ t₂ : ℝ, γ ε t₁ ≠ γ ε t₂) ∧ (∀ t : ℝ, (μ ε, γ ε t) ∈ U)) ∧
      (∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, ‖γ ε t - x₀‖ < δ) :=
  exists_planarHopf_periodic_family_along_of_add_two (e := fun _ ↦ x₀) hU hmem hF
    hF_const.self_of_nhds hJ htr₀ hdet₀ continuousAt_const rfl hF_const htrans

end PlanarHopfTheorem
/-! ### 4. Domain-Authentic Supercritical Normal-Form and Transversality-Sharpness Witnesses -/
section Witnesses

/-- Supercritical cubic planar Hopf normal-form vector field
`(μ, (x, y)) ↦ (μ x - y - x (x² + y²), x + μ y - y (x² + y²))`. -/
def planarHopfNormalFormField (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.1 * q.2.1 - q.2.2 - q.2.1 * (q.2.1 ^ 2 + q.2.2 ^ 2),
   q.2.1 + q.1 * q.2.2 - q.2.2 * (q.2.1 ^ 2 + q.2.2 ^ 2))
theorem planarHopfNormalFormField_def (q : ℝ × (ℝ × ℝ)) :
    planarHopfNormalFormField q = (q.1 * q.2.1 - q.2.2 - q.2.1 * (q.2.1 ^ 2 + q.2.2 ^ 2),
      q.2.1 + q.1 * q.2.2 - q.2.2 * (q.2.1 ^ 2 + q.2.2 ^ 2)) := rfl
@[simp, grind =] theorem planarHopfNormalFormField_apply (μ : ℝ) (p : ℝ × ℝ) :
    planarHopfNormalFormField (μ, p) =
      (μ * p.1 - p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 + μ * p.2 - p.2 * (p.1 ^ 2 + p.2 ^ 2)) := rfl

/-- Spatial `2 × 2` Jacobian matrix of `ODE.planarHopfNormalFormField` at `(μ, p)`. -/
def planarHopfNormalFormJacobian (μ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![μ - 3 * p.1 ^ 2 - p.2 ^ 2, -1 - 2 * p.1 * p.2],
              ![1 - 2 * p.1 * p.2, μ - p.1 ^ 2 - 3 * p.2 ^ 2]]
theorem planarHopfNormalFormJacobian_def (μ : ℝ) (p : ℝ × ℝ) :
    planarHopfNormalFormJacobian μ p =
      Matrix.of ![![μ - 3 * p.1 ^ 2 - p.2 ^ 2, -1 - 2 * p.1 * p.2],
                  ![1 - 2 * p.1 * p.2, μ - p.1 ^ 2 - 3 * p.2 ^ 2]] := rfl

/-- **Non-vacuity witness for stability exchange and Hopf periodic bifurcation**:
`ODE.planarHopfNormalFormField` satisfies every hypothesis at `μ₀ = 0`, `x₀ = (0, 0)`, yielding
stability exchange across `μ = 0` and a `C^∞` bifurcating family of non-constant periodic orbits. -/
theorem exists_planarHopf_normalForm_witness :
    (∃ δ₁ > 0, (∀ μ ∈ Ioo (-δ₁) 0,
        IsLocallyAsymptoticallyStable (fun x ↦ planarHopfNormalFormField (μ, x)) (0, 0)) ∧
      (∀ μ ∈ Ioo 0 δ₁, ¬ IsLyapunovStable (fun x ↦ planarHopfNormalFormField (μ, x)) (0, 0))) ∧
    ∃ (ε₀ : ℝ) (μ T : ℝ → ℝ) (γ : ℝ → ℝ → ℝ × ℝ),
      0 < ε₀ ∧ ContDiffOn ℝ ∞ μ (Ioo (-ε₀) ε₀) ∧ μ 0 = 0 ∧ Tendsto T (𝓝[>] 0) (𝓝 (2 * Real.pi)) ∧
      (∀ ε ∈ Ioo 0 ε₀, 0 < T ε ∧ Function.Periodic (γ ε) (T ε) ∧
        (∀ t : ℝ, HasDerivAt (γ ε) (planarHopfNormalFormField (μ ε, γ ε t)) t) ∧
        (∀ t : ℝ, γ ε t ≠ (0, 0)) ∧ (∃ t₁ t₂ : ℝ, γ ε t₁ ≠ γ ε t₂)) ∧
      (∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ t : ℝ, ‖γ ε t‖ < δ) := by
  have hF_c : ContDiff ℝ ∞ planarHopfNormalFormField := by
    rw [funext planarHopfNormalFormField_def]; fun_prop
  have hJ : ∀ p ∈ (univ : Set (ℝ × (ℝ × ℝ))), HasFDerivAt
      (fun y ↦ planarHopfNormalFormField (p.1, y))
      (prodMatrixCLM (planarHopfNormalFormJacobian p.1 p.2)) p.2 := fun ⟨μ, p⟩ _ ↦ by
    have h1 : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have h2 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    have hr2 : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 ^ 2 + y.2 ^ 2) _ p := (h1.pow 2).add (h2.pow 2)
    refine ((((h1.const_mul μ).sub h2).sub (h1.mul hr2)).prodMk
      ((h1.add (h2.const_mul μ)).sub (h2.mul hr2))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, prodMatrixCLM_apply,
      planarHopfNormalFormJacobian_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ext <;> ring
  have htr0 : (planarHopfNormalFormJacobian 0 (0, 0)).trace = 0 := by
    simp [planarHopfNormalFormJacobian_def, Matrix.trace_fin_two]
  have hdet_eq : (planarHopfNormalFormJacobian 0 (0, 0)).det = 1 := by
    simp [planarHopfNormalFormJacobian_def, Matrix.det_fin_two]
  have htr_d : deriv (fun μ ↦ (planarHopfNormalFormJacobian μ (0, 0)).trace) 0 = 2 := by
    rw [show (fun μ ↦ (planarHopfNormalFormJacobian μ (0, 0)).trace) = fun μ ↦ 2 * μ from
      funext fun μ ↦ by simp [planarHopfNormalFormJacobian_def, Matrix.trace_fin_two]; ring]
    exact ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).deriv.trans (mul_one 2)
  obtain ⟨δ₁, hδ₁, hs1, hs2⟩ := exists_planarHopf_stability_exchange_of_pos (U := univ)
    (n := ⊤) (μ₀ := 0) (x₀ := (0, 0)) (e := fun _ ↦ (0, 0)) isOpen_univ (mem_univ _) le_top
    hF_c.contDiffOn (by simp) hJ htr0 (by linarith) continuousAt_const rfl
    (Eventually.of_forall fun _ ↦ by simp) (by linarith)
  obtain ⟨ε₀, μ, T, γ, hε₀, hμ_c, hμ0, hT_lim, horb, hunif⟩ :=
    exists_planarHopf_periodic_family_const (U := univ) (k := ⊤) (μ₀ := 0) (x₀ := (0, 0))
      isOpen_univ (mem_univ _) (by rw [top_add]; exact hF_c.contDiffOn)
      (Eventually.of_forall fun _ ↦ by simp) hJ htr0 (by linarith) (by linarith)
  rw [top_add] at hμ_c; rw [hdet_eq, Real.sqrt_one, div_one] at hT_lim
  exact ⟨⟨δ₁, hδ₁, by simpa only [zero_sub] using hs1, by simpa only [zero_add] using hs2⟩,
    ε₀, μ, T, γ, hε₀, hμ_c, hμ0, hT_lim, fun ε hε ↦ ⟨(horb ε hε).1, (horb ε hε).2.1,
      (horb ε hε).2.2.1, (horb ε hε).2.2.2.1, (horb ε hε).2.2.2.2.1⟩,
    fun δ hδ ↦ (hunif δ hδ).mono fun ε hε t ↦ by
      simpa only [Prod.mk_zero_zero, sub_zero] using hε t⟩

/-- Degenerate cubic focus vector field `(μ, (x, y)) ↦ (-y - x (x² + y²), x - y (x² + y²))` whose
trace at `(0, 0)` vanishes identically in `μ`, violating Hopf transversality. -/
def planarDegenerateFocusField (q : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (-q.2.2 - q.2.1 * (q.2.1 ^ 2 + q.2.2 ^ 2), q.2.1 - q.2.2 * (q.2.1 ^ 2 + q.2.2 ^ 2))
theorem planarDegenerateFocusField_def (q : ℝ × (ℝ × ℝ)) :
    planarDegenerateFocusField q =
      (-q.2.2 - q.2.1 * (q.2.1 ^ 2 + q.2.2 ^ 2), q.2.1 - q.2.2 * (q.2.1 ^ 2 + q.2.2 ^ 2)) := rfl
@[simp, grind =] theorem planarDegenerateFocusField_apply (μ : ℝ) (p : ℝ × ℝ) :
    planarDegenerateFocusField (μ, p) =
      (-p.2 - p.1 * (p.1 ^ 2 + p.2 ^ 2), p.1 - p.2 * (p.1 ^ 2 + p.2 ^ 2)) := rfl

/-- Spatial `2 × 2` Jacobian matrix of `ODE.planarDegenerateFocusField` at `(μ, p)`. -/
def planarDegenerateFocusJacobian (_ : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-3 * p.1 ^ 2 - p.2 ^ 2, -1 - 2 * p.1 * p.2],
              ![1 - 2 * p.1 * p.2, -p.1 ^ 2 - 3 * p.2 ^ 2]]
theorem planarDegenerateFocusJacobian_def (μ : ℝ) (p : ℝ × ℝ) :
    planarDegenerateFocusJacobian μ p =
      Matrix.of ![![-3 * p.1 ^ 2 - p.2 ^ 2, -1 - 2 * p.1 * p.2],
                  ![1 - 2 * p.1 * p.2, -p.1 ^ 2 - 3 * p.2 ^ 2]] := rfl

/-- **Sharpness of Hopf transversality**: every `T`-periodic (`0 < T`) solution `γ` of
`ODE.planarDegenerateFocusField` collapses identically to `(0, 0)`. -/
theorem eq_zero_of_periodic_planarDegenerateFocusField {μ T : ℝ} {γ : ℝ → ℝ × ℝ}
    (hT : 0 < T) (hper : Function.Periodic γ T)
    (hsol : ∀ t : ℝ, HasDerivAt γ (planarDegenerateFocusField (μ, γ t)) t) (t₀ : ℝ) :
    γ t₀ = (0, 0) := by
  let V : ℝ → ℝ := fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2
  have hVd : ∀ t : ℝ, HasDerivAt V (-2 * (V t) ^ 2) t := fun t ↦ by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hsol t)
    refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_; dsimp [planarDegenerateFocusField, V]; ring
  have hanti : Antitone V := antitone_of_deriv_nonpos
    (fun t ↦ (hVd t).differentiableAt) (fun t ↦ by rw [(hVd t).deriv]; nlinarith [sq_nonneg (V t)])
  have hconst_Icc : ∀ s ∈ Icc t₀ (t₀ + T), V s = V t₀ := fun s hs ↦
    le_antisymm (hanti hs.1) ((show V (t₀ + T) = V t₀ by dsimp [V]; rw [hper t₀]) ▸ hanti hs.2)
  set tm := t₀ + T / 2
  have hd0 := (hasDerivAt_const tm (V t₀)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds (by dsimp [tm]; linarith) (by dsimp [tm]; linarith))
      fun s hs ↦ hconst_Icc s hs)
  have hVt₀ : V t₀ = 0 :=
    (hconst_Icc tm ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩).symm.trans
      (sq_eq_zero_iff.mp (by linarith [(hVd tm).unique hd0]))
  dsimp only [V] at hVt₀; exact Prod.ext (by nlinarith [sq_nonneg (γ t₀).1, sq_nonneg (γ t₀).2])
    (by nlinarith [sq_nonneg (γ t₀).1, sq_nonneg (γ t₀).2])

/-- **No non-constant periodic orbits without Hopf transversality**: while
`ODE.planarDegenerateFocusField` satisfies `(planarDegenerateFocusJacobian 0 (0, 0)).trace = 0` and
`0 < (planarDegenerateFocusJacobian 0 (0, 0)).det` with zero trace derivative, no parameter `μ`
admits a non-constant periodic solution of positive period. -/
theorem not_exists_nonconst_periodic_planarDegenerateFocusField :
    (planarDegenerateFocusJacobian 0 (0, 0)).trace = 0 ∧
    0 < (planarDegenerateFocusJacobian 0 (0, 0)).det ∧
    deriv (fun μ ↦ (planarDegenerateFocusJacobian μ (0, 0)).trace) 0 = 0 ∧
    ¬ ∃ (μ T : ℝ) (γ : ℝ → ℝ × ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (∀ t : ℝ, HasDerivAt γ (planarDegenerateFocusField (μ, γ t)) t) ∧
      ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂ := by
  refine ⟨by simp [planarDegenerateFocusJacobian_def, Matrix.trace_fin_two],
    by simp [planarDegenerateFocusJacobian_def, Matrix.det_fin_two],
    by simp [planarDegenerateFocusJacobian_def, Matrix.trace_fin_two],
    fun ⟨_, _, _, hT, hper, hsol, t₁, t₂, hne⟩ ↦ hne
      ((eq_zero_of_periodic_planarDegenerateFocusField hT hper hsol t₁).trans
        (eq_zero_of_periodic_planarDegenerateFocusField hT hper hsol t₂).symm)⟩

end Witnesses

end ODE
