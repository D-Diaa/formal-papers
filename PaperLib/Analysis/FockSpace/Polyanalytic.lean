module

public import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Polyanalytic Functions, Fock Raising Operators, and Planar Landau Eigenspaces

This module develops the one-variable Wirtinger calculus of polyanalytic functions of order $N$,
the Fock raising operator $\mathcal{R}_\alpha = \partial_z - \alpha \bar{z}$, the planar Landau
(magnetic Laplacian) operator $\widetilde{L}_\alpha = -\partial_z \partial_{\bar{z}} +
\alpha \bar{z} \partial_{\bar{z}}$, Weyl phase-translation covariance, and polyanalytic
Bargmann--Fock submodules of $L^2(\mathbb{C}, d\mu_\alpha)$:

1. **Scalar Wirtinger operators and mixed symmetry**: the one-variable operators `Complex.dzScalar`
   ($\partial_z$) and `Complex.dbarScalar` ($\partial_{\bar{z}}$) built on
   `TauCeti.wirtingerDeriv` and `TauCeti.conjWirtingerDeriv`, iterated operators
   `Complex.iteratedDz` and `Complex.iteratedDbar`, Leibniz rules, action on `conj`, smoothness
   preservation on $C^\infty(\mathbb{R}^2, \mathbb{C})$, and mixed second-derivative commutation
   `Complex.dbarScalar_dzScalar_comm`.
2. **Polyanalytic functions of order $N$**: the predicate `Complex.IsPolyanalytic N F`
   ($F \in C^\infty$ and $\partial_{\bar{z}}^N F = 0$), exact characterizations at orders $0$ and
   $1$ (`Complex.isPolyanalytic_one_iff : IsPolyanalytic 1 F ↔ Differentiable ℂ F`), vector-space
   closure, order monotonicity, polynomial expansions $\sum_{k < N} a_k(z) \bar{z}^k$ with entire
   coefficients, and strict order separation witnesses.
3. **Fock raising operator, Landau eigenspaces, and Weyl covariance**: the operators
   `Complex.fockRaisingOp α` and `Complex.landauOp α`, canonical commutation
   $[\partial_{\bar{z}}, \mathcal{R}_\alpha] = -\alpha I$, exact Landau eigenvalue identity
   $\widetilde{L}_\alpha (\mathcal{R}_\alpha^r F_0) = \alpha r \mathcal{R}_\alpha^r F_0$ and sharp
   polyanalytic order $r + 1$ for entire $F_0$, commutation with Weyl phase shifts
   `Complex.weylShiftFun`, and the submodule hierarchy `Complex.polyanalyticFockSubmodule α N` with
   `polyanalyticFockSubmodule α 1 = bargmannFockSubmodule α` and strict inclusion at $N = 2$.

## Main declarations

- Scalar Wirtinger calculus (`Complex`): `dzScalar`, `dbarScalar`, `iteratedDz`, `iteratedDbar`,
  `dbarScalar_eq_zero_of_differentiableAt`, `dzScalar_eq_deriv_of_differentiableAt`,
  `contDiff_dzScalar`, `contDiff_dbarScalar`, `dzScalar_conj`, `dbarScalar_conj`,
  `dbarScalar_dzScalar_comm`.
- Polyanalytic functions (`Complex`): `IsPolyanalytic`, `isPolyanalytic_zero_iff`,
  `isPolyanalytic_one_iff`, `isPolyanalytic_succ_iff`, `IsPolyanalytic.mono`,
  `isPolyanalytic_sum_mul_conj_pow`, `isPolyanalytic_two_conj`, `not_isPolyanalytic_one_conj`.
- Raising operator, Landau operator, Weyl shifts, and Fock submodules (`Complex`):
  `fockRaisingOp`, `landauOp`, `landauOp_eq_neg_fockRaisingOp_dbarScalar`,
  `dbarScalar_fockRaisingOp`, `dbarScalar_iterate_fockRaisingOp_of_differentiable`,
  `landauOp_iterate_fockRaisingOp`, `isPolyanalytic_iterate_fockRaisingOp`,
  `not_isPolyanalytic_iterate_fockRaisingOp_const_one`, `weylShiftFun`,
  `weylShiftFun_eq_weylTranslation`, `dbarScalar_weylShiftFun`, `fockRaisingOp_weylShiftFun`,
  `iterate_fockRaisingOp_weylShiftFun`, `landauOp_weylShiftFun`, `isPolyanalytic_weylShiftFun`,
  `polyanalyticFockSubmodule`, `polyanalyticFockSubmodule_zero`,
  `polyanalyticFockSubmodule_one_eq_bargmannFockSubmodule`, `polyanalyticFockSubmodule_mono`,
  `polyanalyticFockSubmodule_one_lt_two`.

## Source correspondence

- `\label{def:polyanalytic-wirtinger}`: `dzScalar`, `dbarScalar`, `iteratedDz`, `iteratedDbar`,
  `dbarScalar_dzScalar_comm`, `IsPolyanalytic`, `isPolyanalytic_zero_iff`,
  `isPolyanalytic_one_iff`, `isPolyanalytic_succ_iff`, `IsPolyanalytic.mono`,
  `isPolyanalytic_sum_mul_conj_pow`, `isPolyanalytic_two_conj`, `not_isPolyanalytic_one_conj`.
- `\label{thm:fock-raising-landau}`: `fockRaisingOp`, `landauOp`,
  `landauOp_eq_neg_fockRaisingOp_dbarScalar`, `dbarScalar_fockRaisingOp`,
  `dbarScalar_iterate_fockRaisingOp_of_differentiable`, `landauOp_iterate_fockRaisingOp`,
  `isPolyanalytic_iterate_fockRaisingOp`, `not_isPolyanalytic_iterate_fockRaisingOp_const_one`.
- `\label{thm:polyanalytic-weyl-fock}`: `weylShiftFun`, `weylShiftFun_eq_weylTranslation`,
  `dbarScalar_weylShiftFun`, `fockRaisingOp_weylShiftFun`, `iterate_fockRaisingOp_weylShiftFun`,
  `landauOp_weylShiftFun`, `isPolyanalytic_weylShiftFun`, `polyanalyticFockSubmodule`,
  `polyanalyticFockSubmodule_zero`, `polyanalyticFockSubmodule_one_eq_bargmannFockSubmodule`,
  `polyanalyticFockSubmodule_mono`, `polyanalyticFockSubmodule_one_lt_two`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal ComplexConjugate

namespace Complex

/-! ### 1. One-variable scalar Wirtinger operators and mixed symmetry -/

/-- Scalar holomorphic Wirtinger derivative `∂_z F(z) = TauCeti.wirtingerDeriv F z 1`. -/
def dzScalar (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv F z 1

theorem dzScalar_def (F : ℂ → ℂ) (z : ℂ) :
    dzScalar F z = TauCeti.wirtingerDeriv F z 1 := by rfl

theorem dzScalar_apply (F : ℂ → ℂ) (z : ℂ) :
    dzScalar F z = TauCeti.wirtingerDeriv F z 1 := by rfl

/-- Scalar antiholomorphic Wirtinger derivative `∂_{z̄} F(z) = TauCeti.conjWirtingerDeriv F z 1`. -/
def dbarScalar (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv F z 1

theorem dbarScalar_def (F : ℂ → ℂ) (z : ℂ) :
    dbarScalar F z = TauCeti.conjWirtingerDeriv F z 1 := by rfl

theorem dbarScalar_apply (F : ℂ → ℂ) (z : ℂ) :
    dbarScalar F z = TauCeti.conjWirtingerDeriv F z 1 := by rfl

/-- `n`-th iterated scalar Wirtinger derivative `∂_z^n F`. -/
def iteratedDz (n : ℕ) (F : ℂ → ℂ) : ℂ → ℂ :=
  dzScalar^[n] F

/-- `n`-th iterated scalar conjugate Wirtinger derivative `∂_{z̄}^n F`. -/
def iteratedDbar (n : ℕ) (F : ℂ → ℂ) : ℂ → ℂ :=
  dbarScalar^[n] F

@[simp]
theorem iteratedDz_zero (F : ℂ → ℂ) : iteratedDz 0 F = F := by rfl

theorem iteratedDz_succ (n : ℕ) (F : ℂ → ℂ) :
    iteratedDz (n + 1) F = dzScalar (iteratedDz n F) := by
  rw [iteratedDz, iteratedDz, Function.iterate_succ_apply']

@[simp]
theorem iteratedDbar_zero (F : ℂ → ℂ) : iteratedDbar 0 F = F := by rfl

theorem iteratedDbar_succ (n : ℕ) (F : ℂ → ℂ) :
    iteratedDbar (n + 1) F = dbarScalar (iteratedDbar n F) := by
  rw [iteratedDbar, iteratedDbar, Function.iterate_succ_apply']

@[simp]
theorem dzScalar_zero : dzScalar 0 = 0 := by
  ext z; simp [dzScalar_def]

@[simp]
theorem dbarScalar_zero : dbarScalar 0 = 0 := by
  ext z; simp [dbarScalar_def]

/-- Cauchy--Riemann vanishing `∂_{z̄} F(z) = 0` for complex-differentiable `F`. -/
theorem dbarScalar_eq_zero_of_differentiableAt {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) : dbarScalar F z = 0 := by
  rw [dbarScalar_def, hF.conjWirtingerDeriv_eq_zero]
  rfl

/-- Agreement `∂_z F(z) = deriv F z` for complex-differentiable `F`. -/
theorem dzScalar_eq_deriv_of_differentiableAt {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) : dzScalar F z = deriv F z := by
  have hd := hF.hasDerivAt
  rw [dzScalar_def, hF.wirtingerDeriv_eq_fderiv, hd.hasFDerivAt.fderiv]
  simp

/-- Every entire function on `ℂ` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_real_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ContDiff ℝ ⊤ F := by
  have hana : AnalyticOnNhd ℂ F Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  exact (contDiffOn_univ.mp (hana.contDiffOn uniqueDiffOn_univ)).restrict_scalars ℝ

/-- `dzScalar` preserves `ContDiff ℝ ⊤`. -/
theorem contDiff_dzScalar {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (dzScalar F) := by
  have hv : ∀ v : ℂ, ContDiff ℝ ⊤ (fun z : ℂ ↦ fderiv ℝ F z v) := fun v ↦
    (hF.fderiv_right (le_top : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).clm_apply contDiff_const
  have heq : dzScalar F = fun z : ℂ ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ F z 1 - Complex.I • fderiv ℝ F z (Complex.I • (1 : ℂ))) :=
    funext fun z ↦ TauCeti.wirtingerDeriv_apply F z 1
  rw [heq]
  exact ((hv 1).sub ((hv (Complex.I • 1)).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

/-- `dbarScalar` preserves `ContDiff ℝ ⊤`. -/
theorem contDiff_dbarScalar {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (dbarScalar F) := by
  have hv : ∀ v : ℂ, ContDiff ℝ ⊤ (fun z : ℂ ↦ fderiv ℝ F z v) := fun v ↦
    (hF.fderiv_right (le_top : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).clm_apply contDiff_const
  have heq : dbarScalar F = fun z : ℂ ↦
      (2 : ℂ)⁻¹ • (fderiv ℝ F z 1 + Complex.I • fderiv ℝ F z (Complex.I • (1 : ℂ))) :=
    funext fun z ↦ TauCeti.conjWirtingerDeriv_apply F z 1
  rw [heq]
  exact ((hv 1).add ((hv (Complex.I • 1)).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

/-- `iteratedDbar n` preserves `ContDiff ℝ ⊤`. -/
theorem contDiff_iteratedDbar (n : ℕ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (iteratedDbar n F) := by
  induction n with
  | zero => exact hF
  | succ n ih => rw [iteratedDbar_succ]; exact contDiff_dbarScalar ih

/-- Additivity of `dzScalar` on `ℝ`-differentiable functions. -/
theorem dzScalar_add {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dzScalar (fun w ↦ F w + G w) z = dzScalar F z + dzScalar G z := by
  change TauCeti.wirtingerDeriv (F + G) z 1 = _
  rw [TauCeti.wirtingerDeriv_add hF hG]
  rfl

/-- Subtraction linearity of `dzScalar` on `ℝ`-differentiable functions. -/
theorem dzScalar_sub {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dzScalar (fun w ↦ F w - G w) z = dzScalar F z - dzScalar G z := by
  change TauCeti.wirtingerDeriv (F - G) z 1 = _
  rw [TauCeti.wirtingerDeriv_sub hF hG]
  rfl

/-- Scalar-multiplication linearity of `dzScalar`. -/
theorem dzScalar_const_mul (c : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    dzScalar (fun w ↦ c * F w) z = c * dzScalar F z := by
  change TauCeti.wirtingerDeriv (c • F) z 1 = c * TauCeti.wirtingerDeriv F z 1
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, fderiv_const_smul_field c]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

/-- Leibniz product rule for `dzScalar`. -/
theorem dzScalar_mul {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dzScalar (fun w ↦ F w * G w) z = F z * dzScalar G z + dzScalar F z * G z := by
  rw [dzScalar_def, dzScalar_def, dzScalar_def]
  simpa only [smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hF hG 1

/-- Additivity of `dbarScalar` on `ℝ`-differentiable functions. -/
theorem dbarScalar_add {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dbarScalar (fun w ↦ F w + G w) z = dbarScalar F z + dbarScalar G z := by
  change TauCeti.conjWirtingerDeriv (F + G) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_add hF hG]
  rfl

/-- Subtraction linearity of `dbarScalar` on `ℝ`-differentiable functions. -/
theorem dbarScalar_sub {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dbarScalar (fun w ↦ F w - G w) z = dbarScalar F z - dbarScalar G z := by
  change TauCeti.conjWirtingerDeriv (F - G) z 1 = _
  rw [TauCeti.conjWirtingerDeriv_sub hF hG]
  rfl

/-- Scalar-multiplication linearity of `dbarScalar`. -/
theorem dbarScalar_const_mul (c : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    dbarScalar (fun w ↦ c * F w) z = c * dbarScalar F z := by
  change TauCeti.conjWirtingerDeriv (c • F) z 1 = c * TauCeti.conjWirtingerDeriv F z 1
  rw [TauCeti.conjWirtingerDeriv_const_smul]
  rfl

/-- Leibniz product rule for `dbarScalar`. -/
theorem dbarScalar_mul {F G : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hG : DifferentiableAt ℝ G z) :
    dbarScalar (fun w ↦ F w * G w) z = F z * dbarScalar G z + dbarScalar F z * G z := by
  have h := DFunLike.congr_fun (TauCeti.conjWirtingerDeriv_fun_mul hF hG) 1
  simpa only [add_apply, smul_apply, smul_eq_mul, dbarScalar_def, mul_comm (G z)] using h

/-- Exact Wirtinger derivative `∂_z (conj z) = 0`. -/
theorem dzScalar_conj (z : ℂ) : dzScalar (conj : ℂ → ℂ) z = 0 := by
  have hf : fderiv ℝ (conj : ℂ → ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.hasFDerivAt.fderiv
  rw [dzScalar_def, TauCeti.wirtingerDeriv_apply, hf]
  simp [Complex.conj_I]

/-- Exact conjugate Wirtinger derivative `∂_{z̄} (conj z) = 1`. -/
theorem dbarScalar_conj (z : ℂ) : dbarScalar (conj : ℂ → ℂ) z = 1 := by
  have hf : fderiv ℝ (conj : ℂ → ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Complex.conjCLE.hasFDerivAt.fderiv
  rw [dbarScalar_def, TauCeti.conjWirtingerDeriv_apply, hf]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, smul_eq_mul, mul_one,
    Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg]
  norm_num

/-- Power rule `∂_{z̄} (conj z ^ (n + 1)) = (n + 1) * conj z ^ n`. -/
theorem dbarScalar_conj_pow_succ (n : ℕ) (z : ℂ) :
    dbarScalar (fun w : ℂ ↦ conj w ^ (n + 1)) z = ((n + 1 : ℕ) : ℂ) * conj z ^ n := by
  have h := DFunLike.congr_fun
    (TauCeti.conjWirtingerDeriv_fun_pow (f := (conj : ℂ → ℂ)) (x := z)
      (Complex.conjCLE.differentiableAt (x := z)) (n + 1)) 1
  simpa only [Nat.add_sub_cancel, smul_apply, smul_eq_mul, ← dbarScalar_def,
    dbarScalar_conj, mul_one] using h

private lemma hasFDerivAt_dzScalar {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    HasFDerivAt (dzScalar F)
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ F) z).flip 1 -
        Complex.I • (fderiv ℝ (fderiv ℝ F) z).flip (Complex.I • (1 : ℂ)))) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • (1 : ℂ)) z)).const_smul
      Complex.I)).const_smul (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun y ↦ TauCeti.wirtingerDeriv_apply F y 1) |>.congr_fderiv ?_
  ext a
  simp

/-- **Mixed Wirtinger symmetry**: `∂_{z̄} (∂_z F) = ∂_z (∂_{z̄} F)` for every `C²` function
`F : ℂ → ℂ`. -/
theorem dbarScalar_dzScalar_comm {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    dbarScalar (dzScalar F) z = dzScalar (dbarScalar F) z := by
  have hsymm := ContDiffAt.isSymmSndFDerivAt hF (by simp)
  have hd_db : fderiv ℝ (dbarScalar F) z =
      (2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ F) z).flip 1 +
        Complex.I • (fderiv ℝ (fderiv ℝ F) z).flip (Complex.I • (1 : ℂ))) :=
    (hF.hasFDerivAt_conjWirtingerDeriv_apply 1).fderiv
  rw [dbarScalar_def, TauCeti.conjWirtingerDeriv_apply, dzScalar_def,
    TauCeti.wirtingerDeriv_apply, (hasFDerivAt_dzScalar hF).fderiv, hd_db]
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, mul_one]
  rw [hsymm Complex.I 1]
  ring

/-! ### 2. Polyanalytic functions of order `N` -/

/-- A function `F : ℂ → ℂ` is **polyanalytic of order `N`** if `F` is smooth (`ContDiff ℝ ⊤ F`)
and satisfies the generalized Cauchy--Riemann equation `∂_{z̄}^N F(z) = 0` for all `z ∈ ℂ`. -/
def IsPolyanalytic (N : ℕ) (F : ℂ → ℂ) : Prop :=
  ContDiff ℝ ⊤ F ∧ ∀ z : ℂ, iteratedDbar N F z = 0

theorem isPolyanalytic_def (N : ℕ) (F : ℂ → ℂ) :
    IsPolyanalytic N F = (ContDiff ℝ ⊤ F ∧ ∀ z : ℂ, iteratedDbar N F z = 0) := by rfl

theorem isPolyanalytic_iff {N : ℕ} {F : ℂ → ℂ} :
    IsPolyanalytic N F ↔ ContDiff ℝ ⊤ F ∧ ∀ z : ℂ, iteratedDbar N F z = 0 := by rfl

/-- Smoothness of polyanalytic functions. -/
theorem IsPolyanalytic.contDiff {N : ℕ} {F : ℂ → ℂ} (hF : IsPolyanalytic N F) :
    ContDiff ℝ ⊤ F := hF.1

/-- Vanishing of `iteratedDbar N F` for `N`-polyanalytic functions. -/
theorem IsPolyanalytic.iteratedDbar_eq_zero {N : ℕ} {F : ℂ → ℂ} (hF : IsPolyanalytic N F)
    (z : ℂ) : iteratedDbar N F z = 0 := hF.2 z

/-- At order `0`, only the identically zero function is `0`-polyanalytic. -/
theorem isPolyanalytic_zero_iff {F : ℂ → ℂ} : IsPolyanalytic 0 F ↔ F = 0 := by
  constructor
  · intro h; funext z; exact h.2 z
  · rintro rfl; exact ⟨contDiff_const, fun _ ↦ rfl⟩

/-- Recursive step characterization `IsPolyanalytic (N + 1) F ↔ ContDiff ℝ ⊤ F ∧
IsPolyanalytic N (dbarScalar F)`. -/
theorem isPolyanalytic_succ_iff {N : ℕ} {F : ℂ → ℂ} :
    IsPolyanalytic (N + 1) F ↔ ContDiff ℝ ⊤ F ∧ IsPolyanalytic N (dbarScalar F) := by
  have hit : ∀ n : ℕ, ∀ G : ℂ → ℂ, iteratedDbar n (dbarScalar G) = iteratedDbar (n + 1) G := by
    intro n G
    rw [iteratedDbar, iteratedDbar, ← Function.iterate_succ_apply]
  constructor
  · rintro ⟨hsm, hd⟩
    refine ⟨hsm, contDiff_dbarScalar hsm, fun z ↦ ?_⟩
    rw [hit N F]
    exact hd z
  · rintro ⟨hsm, _, hd⟩
    refine ⟨hsm, fun z ↦ ?_⟩
    rw [← hit N F]
    exact hd z

/-- **Exact order-`1` characterization**: `F` is `1`-polyanalytic if and only if `F` is entire
(`Differentiable ℂ F`). -/
theorem isPolyanalytic_one_iff {F : ℂ → ℂ} :
    IsPolyanalytic 1 F ↔ Differentiable ℂ F := by
  constructor
  · rintro ⟨hsm, hd⟩ z
    have hdiffR : DifferentiableAt ℝ F z := (hsm.differentiable (by simp)) z
    exact (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hdiffR).mpr (hd z)
  · intro hF
    exact ⟨contDiff_real_of_differentiable hF,
      fun z ↦ dbarScalar_eq_zero_of_differentiableAt (hF z)⟩

/-- `0` is `N`-polyanalytic for every `N : ℕ`. -/
theorem isPolyanalytic_zero (N : ℕ) : IsPolyanalytic N 0 := by
  induction N with
  | zero => exact isPolyanalytic_zero_iff.mpr rfl
  | succ N ih =>
    rw [isPolyanalytic_succ_iff]
    refine ⟨contDiff_const, ?_⟩
    rwa [dbarScalar_zero]

/-- Monotonicity of polyanalyticity in the order `N`. -/
theorem IsPolyanalytic.mono {m n : ℕ} (hmn : m ≤ n) {F : ℂ → ℂ} (hF : IsPolyanalytic m F) :
    IsPolyanalytic n F := by
  refine ⟨hF.contDiff, fun z ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hzero : iteratedDbar m F = 0 := funext hF.iteratedDbar_eq_zero
  have hadd : iteratedDbar (m + k) F = iteratedDbar k (iteratedDbar m F) := by
    rw [add_comm m k, iteratedDbar, Function.iterate_add_apply]; rfl
  rw [hadd, hzero]
  exact (isPolyanalytic_zero k).iteratedDbar_eq_zero z

/-- `IsPolyanalytic N` is closed under addition. -/
theorem IsPolyanalytic.add {N : ℕ} {F G : ℂ → ℂ} (hF : IsPolyanalytic N F)
    (hG : IsPolyanalytic N G) : IsPolyanalytic N (fun z ↦ F z + G z) := by
  induction N generalizing F G with
  | zero =>
    rw [isPolyanalytic_zero_iff] at hF hG ⊢
    subst hF; subst hG; ext; simp
  | succ N ih =>
    rw [isPolyanalytic_succ_iff] at hF hG ⊢
    refine ⟨hF.1.add hG.1, ?_⟩
    have hd : dbarScalar (fun z ↦ F z + G z) = fun z ↦ dbarScalar F z + dbarScalar G z :=
      funext fun z ↦ dbarScalar_add ((hF.1.differentiable (by simp)) z)
        ((hG.1.differentiable (by simp)) z)
    rw [hd]
    exact ih hF.2 hG.2

/-- `IsPolyanalytic N` is closed under scalar multiplication. -/
theorem IsPolyanalytic.const_mul {N : ℕ} {F : ℂ → ℂ} (hF : IsPolyanalytic N F) (c : ℂ) :
    IsPolyanalytic N (fun z ↦ c * F z) := by
  induction N generalizing F with
  | zero =>
    rw [isPolyanalytic_zero_iff] at hF ⊢
    subst hF; ext; simp
  | succ N ih =>
    rw [isPolyanalytic_succ_iff] at hF ⊢
    refine ⟨contDiff_const.mul hF.1, ?_⟩
    have hd : dbarScalar (fun z ↦ c * F z) = fun z ↦ c * dbarScalar F z :=
      funext (dbarScalar_const_mul c F)
    rw [hd]
    exact ih hF.2

/-- `IsPolyanalytic N` is closed under subtraction. -/
theorem IsPolyanalytic.sub {N : ℕ} {F G : ℂ → ℂ} (hF : IsPolyanalytic N F)
    (hG : IsPolyanalytic N G) : IsPolyanalytic N (fun z ↦ F z - G z) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hF.add (hG.const_mul (-1))

private lemma isPolyanalytic_mul_conj_pow {r N : ℕ} (hr : r < N) {a : ℂ → ℂ}
    (ha : Differentiable ℂ a) : IsPolyanalytic N (fun z : ℂ ↦ a z * conj z ^ r) := by
  induction N generalizing r a with
  | zero => omega
  | succ N ih =>
    rcases r with _ | r
    · simp only [pow_zero, mul_one]
      exact (isPolyanalytic_one_iff.mpr ha).mono (by omega)
    · rw [isPolyanalytic_succ_iff]
      have hsm : ContDiff ℝ ⊤ (fun z : ℂ ↦ a z * conj z ^ (r + 1)) :=
        (contDiff_real_of_differentiable ha).mul (Complex.conjCLE.contDiff.pow (r + 1))
      refine ⟨hsm, ?_⟩
      have hd : dbarScalar (fun z : ℂ ↦ a z * conj z ^ (r + 1)) =
          fun z : ℂ ↦ (((r + 1 : ℕ) : ℂ) * a z) * conj z ^ r := by
        funext z
        have hpow : DifferentiableAt ℝ (fun w : ℂ ↦ conj w ^ (r + 1)) z :=
          (Complex.conjCLE.differentiableAt (x := z)).pow (r + 1)
        rw [dbarScalar_mul ((ha z).restrictScalars ℝ) hpow,
          dbarScalar_eq_zero_of_differentiableAt (ha z), zero_mul, add_zero,
          dbarScalar_conj_pow_succ]
        ring
      rw [hd]
      exact ih (by omega) (ha.const_mul _)

/-- Every polynomial in `conj z` of degree `< N` with entire coefficients `a_k` is polyanalytic of
order `N`. -/
theorem isPolyanalytic_sum_mul_conj_pow (N : ℕ) {a : Fin N → ℂ → ℂ}
    (ha : ∀ k : Fin N, Differentiable ℂ (a k)) :
    IsPolyanalytic N (fun z : ℂ ↦ ∑ k : Fin N, a k z * conj z ^ (k : ℕ)) := by
  classical
  have hfin : ∀ s : Finset (Fin N),
      IsPolyanalytic N (fun z : ℂ ↦ ∑ k ∈ s, a k z * conj z ^ (k : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact isPolyanalytic_zero N
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (isPolyanalytic_mul_conj_pow k.isLt (ha k)).add ih
  exact hfin Finset.univ

/-- Positive order-`2` witness: `conj` is polyanalytic of order `2`. -/
theorem isPolyanalytic_two_conj : IsPolyanalytic 2 (conj : ℂ → ℂ) := by
  simpa using isPolyanalytic_mul_conj_pow (r := 1) (N := 2) (by omega) (differentiable_const 1)

/-- Negative order-`1` witness: `conj` is not `1`-polyanalytic. -/
theorem not_isPolyanalytic_one_conj : ¬ IsPolyanalytic 1 (conj : ℂ → ℂ) := by
  intro h
  have h0 := h.iteratedDbar_eq_zero 0
  rw [iteratedDbar_succ, iteratedDbar_zero, dbarScalar_conj] at h0
  exact one_ne_zero h0

/-! ### 3. Fock raising operator, planar Landau operator, and Weyl shift covariance -/

/-- The Fock raising (creation) operator `(R_α F)(z) = ∂_z F(z) - α * conj z * F(z)`. -/
def fockRaisingOp (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  dzScalar F z - (α : ℂ) * conj z * F z

theorem fockRaisingOp_def (α : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    fockRaisingOp α F z = dzScalar F z - (α : ℂ) * conj z * F z := by rfl

theorem fockRaisingOp_apply (α : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    fockRaisingOp α F z = dzScalar F z - (α : ℂ) * conj z * F z := by rfl

/-- The planar magnetic Laplacian / Landau operator
`(L̃_α F)(z) = -∂_z (∂_{z̄} F)(z) + α * conj z * ∂_{z̄} F(z)`. -/
def landauOp (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  -dzScalar (dbarScalar F) z + (α : ℂ) * conj z * dbarScalar F z

theorem landauOp_def (α : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    landauOp α F z = -dzScalar (dbarScalar F) z + (α : ℂ) * conj z * dbarScalar F z := by rfl

theorem landauOp_apply (α : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    landauOp α F z = -dzScalar (dbarScalar F) z + (α : ℂ) * conj z * dbarScalar F z := by rfl

/-- Exact operator factorization `L̃_α F = -R_α (∂_{z̄} F)`. -/
theorem landauOp_eq_neg_fockRaisingOp_dbarScalar (α : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    landauOp α F z = -fockRaisingOp α (dbarScalar F) z := by
  rw [landauOp_def, fockRaisingOp_def]
  ring

@[simp]
theorem fockRaisingOp_zero (α : ℝ) : fockRaisingOp α 0 = 0 := by
  ext z; simp [fockRaisingOp_def]

/-- Scalar homogeneity of `fockRaisingOp α`. -/
theorem fockRaisingOp_const_mul (α : ℝ) (c : ℂ) (F : ℂ → ℂ) :
    fockRaisingOp α (fun z ↦ c * F z) = fun z ↦ c * fockRaisingOp α F z := by
  ext z
  rw [fockRaisingOp_def, fockRaisingOp_def, dzScalar_const_mul]
  ring

/-- `fockRaisingOp α` preserves `ContDiff ℝ ⊤`. -/
theorem contDiff_fockRaisingOp (α : ℝ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (fockRaisingOp α F) :=
  (contDiff_dzScalar hF).sub ((contDiff_const.mul Complex.conjCLE.contDiff).mul hF)

/-- `(fockRaisingOp α)^[r]` preserves `ContDiff ℝ ⊤`. -/
theorem contDiff_iterate_fockRaisingOp (α : ℝ) (r : ℕ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ ((fockRaisingOp α)^[r] F) := by
  induction r with
  | zero => exact hF
  | succ r ih => rw [Function.iterate_succ']; exact contDiff_fockRaisingOp α ih

/-- **Canonical commutation relation** `∂_{z̄} (R_α F) = R_α (∂_{z̄} F) - α * F` for smooth `F`. -/
theorem dbarScalar_fockRaisingOp (α : ℝ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) (z : ℂ) :
    dbarScalar (fockRaisingOp α F) z =
      fockRaisingOp α (dbarScalar F) z - (α : ℂ) * F z := by
  have hd_dz : DifferentiableAt ℝ (dzScalar F) z :=
    ((contDiff_dzScalar hF).differentiable (by simp)) z
  have hd_F : DifferentiableAt ℝ F z := (hF.differentiable (by simp)) z
  have hd_ac : DifferentiableAt ℝ (fun w : ℂ ↦ (α : ℂ) * conj w) z :=
    (differentiableAt_const (α : ℂ)).mul (Complex.conjCLE.differentiableAt (x := z))
  have hd_mul : DifferentiableAt ℝ (fun w : ℂ ↦ ((α : ℂ) * conj w) * F w) z := hd_ac.mul hd_F
  have hf_eq : fockRaisingOp α F = fun w : ℂ ↦ dzScalar F w - ((α : ℂ) * conj w) * F w := rfl
  rw [hf_eq, dbarScalar_sub hd_dz hd_mul,
    dbarScalar_dzScalar_comm ((hF.of_le (by simp)).contDiffAt),
    dbarScalar_mul hd_ac hd_F, dbarScalar_const_mul, dbarScalar_conj, mul_one,
    fockRaisingOp_def]
  ring

/-- Lowering action of `dbarScalar` on iterated Fock raising states `(R_α)^{r + 1} F₀` of an entire
function `F₀`: `∂_{z̄} ((R_α)^{r + 1} F₀) = -α (r + 1) (R_α)^r F₀`. -/
theorem dbarScalar_iterate_fockRaisingOp_of_differentiable (α : ℝ) (r : ℕ) {F₀ : ℂ → ℂ}
    (hF₀ : Differentiable ℂ F₀) :
    dbarScalar ((fockRaisingOp α)^[r + 1] F₀) =
      fun z : ℂ ↦ -((α : ℂ) * ((r + 1 : ℕ) : ℂ)) * (fockRaisingOp α)^[r] F₀ z := by
  have hsm0 : ContDiff ℝ ⊤ F₀ := contDiff_real_of_differentiable hF₀
  induction r with
  | zero =>
    funext z
    simp only [Function.iterate_one, Function.iterate_zero, id_eq, Nat.zero_add, Nat.cast_one,
      mul_one]
    rw [dbarScalar_fockRaisingOp α hsm0 z]
    have hd0 : dbarScalar F₀ = 0 := funext fun w ↦ dbarScalar_eq_zero_of_differentiableAt (hF₀ w)
    rw [hd0, fockRaisingOp_zero, Pi.zero_apply, zero_sub, neg_mul]
  | succ r ih =>
    funext z
    have hsucc : (fockRaisingOp α)^[r + 1 + 1] F₀ =
        fockRaisingOp α ((fockRaisingOp α)^[r + 1] F₀) :=
      Function.iterate_succ_apply' (fockRaisingOp α) (r + 1) F₀
    rw [hsucc, dbarScalar_fockRaisingOp α (contDiff_iterate_fockRaisingOp α (r + 1) hsm0) z,
      ih, fockRaisingOp_const_mul,
      ← Function.iterate_succ_apply' (fockRaisingOp α) r F₀]
    push_cast
    ring

/-- **Planar Landau eigenvalue theorem**: for every entire `F₀` and `r : ℕ`, `(R_α)^r F₀` is an
eigenfunction of `landauOp α` with eigenvalue `α * r`. -/
theorem landauOp_iterate_fockRaisingOp (α : ℝ) (r : ℕ) {F₀ : ℂ → ℂ}
    (hF₀ : Differentiable ℂ F₀) (z : ℂ) :
    landauOp α ((fockRaisingOp α)^[r] F₀) z =
      (α : ℂ) * (r : ℂ) * (fockRaisingOp α)^[r] F₀ z := by
  rcases r with _ | r
  · simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, zero_mul]
    have hd0 : dbarScalar F₀ = 0 := funext fun w ↦ dbarScalar_eq_zero_of_differentiableAt (hF₀ w)
    rw [landauOp_eq_neg_fockRaisingOp_dbarScalar, hd0, fockRaisingOp_zero, Pi.zero_apply, neg_zero]
  · rw [landauOp_eq_neg_fockRaisingOp_dbarScalar,
      dbarScalar_iterate_fockRaisingOp_of_differentiable α r hF₀,
      fockRaisingOp_const_mul,
      ← Function.iterate_succ_apply' (fockRaisingOp α) r F₀]
    push_cast
    ring

/-- For every entire `F₀` and `r : ℕ`, `(R_α)^r F₀` is polyanalytic of order `r + 1`. -/
theorem isPolyanalytic_iterate_fockRaisingOp (α : ℝ) (r : ℕ) {F₀ : ℂ → ℂ}
    (hF₀ : Differentiable ℂ F₀) :
    IsPolyanalytic (r + 1) ((fockRaisingOp α)^[r] F₀) := by
  induction r with
  | zero =>
    simpa only [Function.iterate_zero, id_eq] using isPolyanalytic_one_iff.mpr hF₀
  | succ r ih =>
    rw [isPolyanalytic_succ_iff]
    refine ⟨contDiff_iterate_fockRaisingOp α (r + 1) (contDiff_real_of_differentiable hF₀), ?_⟩
    rw [dbarScalar_iterate_fockRaisingOp_of_differentiable α r hF₀]
    exact ih.const_mul _

/-- Sharpness of polyanalytic order for Landau levels: when `α ≠ 0`, `(R_α)^r 1` is **not**
polyanalytic of order `r` (`∂_{z̄}^r ((R_α)^r 1) = (-α)^r r! ≠ 0`). -/
theorem not_isPolyanalytic_iterate_fockRaisingOp_const_one {α : ℝ} (hα : α ≠ 0) (r : ℕ) :
    ¬ IsPolyanalytic r ((fockRaisingOp α)^[r] (fun _ : ℂ ↦ (1 : ℂ))) := by
  have hiter : ∀ m : ℕ,
      iteratedDbar m ((fockRaisingOp α)^[m] (fun _ : ℂ ↦ (1 : ℂ))) =
        fun _ : ℂ ↦ (-(α : ℂ)) ^ m * (Nat.factorial m : ℂ) := by
    intro m
    induction m with
    | zero => ext; simp
    | succ m ih =>
      have hit : iteratedDbar (m + 1) ((fockRaisingOp α)^[m + 1] (fun _ : ℂ ↦ (1 : ℂ))) =
          iteratedDbar m (dbarScalar ((fockRaisingOp α)^[m + 1] (fun _ : ℂ ↦ (1 : ℂ)))) := by
        rw [iteratedDbar, iteratedDbar, Function.iterate_succ_apply]
      have hlin : ∀ (n : ℕ) (c : ℂ) (G : ℂ → ℂ),
          iteratedDbar n (fun z ↦ c * G z) = fun z ↦ c * iteratedDbar n G z := by
        intro n c G
        induction n with
        | zero => rfl
        | succ k ihk =>
          rw [iteratedDbar_succ, iteratedDbar_succ, ihk]
          exact funext (dbarScalar_const_mul c (iteratedDbar k G))
      rw [hit, dbarScalar_iterate_fockRaisingOp_of_differentiable α m (differentiable_const 1),
        hlin m _ _, ih]
      ext z
      rw [Nat.factorial_succ]
      push_cast
      ring
  intro hpoly
  have h0 := hpoly.iteratedDbar_eq_zero 0
  rw [hiter r] at h0
  have hne : (-(α : ℂ)) ^ r * (Nat.factorial r : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hα)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  exact hne h0

/-- Pointwise Weyl phase translation
`(W_{α, w} F)(z) = F(z - w) * exp(α * conj w * z - (α / 2) * ‖w‖²)`, extending
`Complex.weylTranslation α w` from `BargmannFockSpace α` to arbitrary functions `ℂ → ℂ`. -/
def weylShiftFun (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F (z - w) * Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))

theorem weylShiftFun_def (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    weylShiftFun α w F z =
      F (z - w) * Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) := by rfl

theorem weylShiftFun_apply (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    weylShiftFun α w F z =
      F (z - w) * Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- On `BargmannFockSpace α`, `weylShiftFun α w` coincides identically with
`Complex.weylTranslation α w`. -/
theorem weylShiftFun_eq_weylTranslation (α : ℝ) [Fact (0 < α)] (w : ℂ)
    (f : BargmannFockSpace α) (z : ℂ) :
    weylShiftFun α w f z = weylTranslation α w f z :=
  (weylTranslation_apply w f z).symm

/-- Gaussian-weighted modulus shift `‖W_{α,w} F(z)‖ exp(-(α/2) ‖z‖²) =
‖F(z - w)‖ exp(-(α/2) ‖z - w‖²)`. -/
theorem norm_weylShiftFun_mul_exp (α : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    ‖weylShiftFun α w F z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      ‖F (z - w)‖ * Real.exp (-(α / 2) * ‖z - w‖ ^ 2) := by
  rw [weylShiftFun_def, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, normSq_apply]
  ring

/-- `weylShiftFun α w` preserves `ContDiff ℝ ⊤`. -/
theorem contDiff_weylShiftFun (α : ℝ) (w : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (weylShiftFun α w F) := by
  have he : Differentiable ℂ (fun z : ℂ ↦
      Complex.exp ((α : ℂ) * conj w * z - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))) := by
    fun_prop
  exact (hF.comp (contDiff_id.sub contDiff_const)).mul (contDiff_real_of_differentiable he)

private lemma fderiv_comp_sub_const {F : ℂ → ℂ} {z w : ℂ} (hF : DifferentiableAt ℝ F (z - w)) :
    fderiv ℝ (fun ζ : ℂ ↦ F (ζ - w)) z = fderiv ℝ F (z - w) := by
  change fderiv ℝ (F ∘ fun ζ : ℂ ↦ ζ - w) z = fderiv ℝ F (z - w)
  exact (hF.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const w)).fderiv

/-- `dbarScalar` commutes with Weyl phase shifts `weylShiftFun α w`. -/
theorem dbarScalar_weylShiftFun (α : ℝ) (w : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) (z : ℂ) :
    dbarScalar (weylShiftFun α w F) z = weylShiftFun α w (dbarScalar F) z := by
  let E : ℂ → ℂ := fun ζ ↦ Complex.exp ((α : ℂ) * conj w * ζ - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
  have hE : Differentiable ℂ E := by unfold E; fun_prop
  have hdF : DifferentiableAt ℝ F (z - w) := (hF.differentiable (by simp)) (z - w)
  have hd_shift : DifferentiableAt ℝ (fun ζ : ℂ ↦ F (ζ - w)) z :=
    hdF.comp z ((differentiableAt_id).sub_const w)
  change dbarScalar (fun ζ ↦ F (ζ - w) * E ζ) z = dbarScalar F (z - w) * E z
  rw [dbarScalar_mul hd_shift ((hE z).restrictScalars ℝ),
    dbarScalar_eq_zero_of_differentiableAt (hE z), mul_zero, zero_add]
  congr 1
  rw [dbarScalar_def, dbarScalar_def, TauCeti.conjWirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, fderiv_comp_sub_const hdF]

/-- `fockRaisingOp α` commutes with Weyl phase shifts `weylShiftFun α w`. -/
theorem fockRaisingOp_weylShiftFun (α : ℝ) (w : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) (z : ℂ) :
    fockRaisingOp α (weylShiftFun α w F) z = weylShiftFun α w (fockRaisingOp α F) z := by
  let E : ℂ → ℂ := fun ζ ↦ Complex.exp ((α : ℂ) * conj w * ζ - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
  have hE_deriv : HasDerivAt E (((α : ℂ) * conj w) * E z) z := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ((α : ℂ) * conj w) * ζ - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
        ((α : ℂ) * conj w) z := by
      simpa using ((hasDerivAt_id z).const_mul ((α : ℂ) * conj w)).sub_const
        ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)
    simpa only [E, mul_comm (E z)] using h1.cexp
  have hdF : DifferentiableAt ℝ F (z - w) := (hF.differentiable (by simp)) (z - w)
  have hd_shift : DifferentiableAt ℝ (fun ζ : ℂ ↦ F (ζ - w)) z :=
    hdF.comp z ((differentiableAt_id).sub_const w)
  have hdz_sub : dzScalar (fun ζ : ℂ ↦ F (ζ - w)) z = dzScalar F (z - w) := by
    rw [dzScalar_def, dzScalar_def, TauCeti.wirtingerDeriv_apply,
      TauCeti.wirtingerDeriv_apply, fderiv_comp_sub_const hdF]
  rw [fockRaisingOp_def]
  change dzScalar (fun ζ ↦ F (ζ - w) * E ζ) z - (α : ℂ) * conj z * (F (z - w) * E z) =
    (dzScalar F (z - w) - (α : ℂ) * conj (z - w) * F (z - w)) * E z
  rw [dzScalar_mul hd_shift (hE_deriv.differentiableAt.restrictScalars ℝ),
    dzScalar_eq_deriv_of_differentiableAt hE_deriv.differentiableAt, hE_deriv.deriv, hdz_sub,
    map_sub]
  ring

/-- `(fockRaisingOp α)^[r]` commutes with Weyl phase shifts `weylShiftFun α w`. -/
theorem iterate_fockRaisingOp_weylShiftFun (α : ℝ) (w : ℂ) (r : ℕ) {F : ℂ → ℂ}
    (hF : ContDiff ℝ ⊤ F) :
    (fockRaisingOp α)^[r] (weylShiftFun α w F) =
      weylShiftFun α w ((fockRaisingOp α)^[r] F) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact funext (fockRaisingOp_weylShiftFun α w (contDiff_iterate_fockRaisingOp α r hF))

/-- `landauOp α` commutes with Weyl phase shifts `weylShiftFun α w`. -/
theorem landauOp_weylShiftFun (α : ℝ) (w : ℂ) {F : ℂ → ℂ} (hF : ContDiff ℝ ⊤ F) (z : ℂ) :
    landauOp α (weylShiftFun α w F) z = weylShiftFun α w (landauOp α F) z := by
  have hneg : ∀ (G : ℂ → ℂ), weylShiftFun α w (fun ζ ↦ -G ζ) z = -weylShiftFun α w G z :=
    fun G ↦ by simp [weylShiftFun_def]
  rw [landauOp_eq_neg_fockRaisingOp_dbarScalar,
    show dbarScalar (weylShiftFun α w F) = weylShiftFun α w (dbarScalar F) from
      funext (dbarScalar_weylShiftFun α w hF),
    fockRaisingOp_weylShiftFun α w (contDiff_dbarScalar hF),
    ← hneg, ← funext (landauOp_eq_neg_fockRaisingOp_dbarScalar α F)]

/-- `IsPolyanalytic N` is preserved under Weyl phase shifts `weylShiftFun α w`. -/
theorem isPolyanalytic_weylShiftFun (α : ℝ) (w : ℂ) {N : ℕ} {F : ℂ → ℂ}
    (hF : IsPolyanalytic N F) : IsPolyanalytic N (weylShiftFun α w F) := by
  induction N generalizing F with
  | zero =>
    rw [isPolyanalytic_zero_iff] at hF ⊢
    subst hF; ext z; simp [weylShiftFun_def]
  | succ N ih =>
    rw [isPolyanalytic_succ_iff] at hF ⊢
    refine ⟨contDiff_weylShiftFun α w hF.1, ?_⟩
    rw [show dbarScalar (weylShiftFun α w F) = weylShiftFun α w (dbarScalar F) from
      funext (dbarScalar_weylShiftFun α w hF.1)]
    exact ih hF.2

/-! ### 4. Polyanalytic Bargmann--Fock submodules of `L²(ℂ, dμ_α)` -/

/-- The `ℂ`-linear submodule `𝐅_α^N(ℂ)` of `Lp ℂ 2 (gaussianPlanarMeasure α)` consisting of
square-integrable equivalence classes admitting a polyanalytic representative of order `N`. -/
def polyanalyticFockSubmodule (α : ℝ) (N : ℕ) :
    Submodule ℂ (Lp ℂ 2 (gaussianPlanarMeasure α)) where
  carrier := {u | ∃ F : ℂ → ℂ, IsPolyanalytic N F ∧ u =ᵐ[gaussianPlanarMeasure α] F}
  zero_mem' := ⟨0, isPolyanalytic_zero N, by simpa using Lp.coeFn_zero ℂ 2 _⟩
  add_mem' := fun {u v} ⟨F, hF, hu⟩ ⟨G, hG, hv⟩ ↦
    ⟨fun z ↦ F z + G z, hF.add hG, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := fun c {u} ⟨F, hF, hu⟩ ↦
    ⟨fun z ↦ c * F z, hF.const_mul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

@[simp, grind =]
theorem mem_polyanalyticFockSubmodule_iff {α : ℝ} {N : ℕ}
    {u : Lp ℂ 2 (gaussianPlanarMeasure α)} :
    u ∈ polyanalyticFockSubmodule α N ↔
      ∃ F : ℂ → ℂ, IsPolyanalytic N F ∧ u =ᵐ[gaussianPlanarMeasure α] F := Iff.rfl

/-- At order `0`, `polyanalyticFockSubmodule α 0 = ⊥`. -/
@[simp]
theorem polyanalyticFockSubmodule_zero (α : ℝ) : polyanalyticFockSubmodule α 0 = ⊥ := by
  ext u
  simp only [mem_polyanalyticFockSubmodule_iff, isPolyanalytic_zero_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨F, rfl, hu⟩
    exact Lp.ext (hu.trans (Lp.coeFn_zero ℂ 2 (gaussianPlanarMeasure α)).symm)
  · rintro rfl
    exact ⟨0, rfl, Lp.coeFn_zero ℂ 2 (gaussianPlanarMeasure α)⟩

/-- At order `1`, `polyanalyticFockSubmodule α 1` coincides identically with the analytic
Bargmann--Fock submodule `bargmannFockSubmodule α`. -/
theorem polyanalyticFockSubmodule_one_eq_bargmannFockSubmodule (α : ℝ) :
    polyanalyticFockSubmodule α 1 = bargmannFockSubmodule α := by
  ext u
  simp only [mem_polyanalyticFockSubmodule_iff, mem_bargmannFockSubmodule_iff,
    isPolyanalytic_one_iff]

/-- Monotonicity `polyanalyticFockSubmodule α m ≤ polyanalyticFockSubmodule α n` for `m ≤ n`. -/
theorem polyanalyticFockSubmodule_mono (α : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    polyanalyticFockSubmodule α m ≤ polyanalyticFockSubmodule α n :=
  fun _ ⟨F, hF, hu⟩ ↦ ⟨F, hF.mono hmn, hu⟩

/-- Strict inclusion `polyanalyticFockSubmodule α 1 < polyanalyticFockSubmodule α 2` for `α > 0`,
witnessed by `conj ∈ 𝐅_α^2(ℂ) \ 𝐅_α^1(ℂ)`. -/
theorem polyanalyticFockSubmodule_one_lt_two {α : ℝ} (hα : 0 < α) :
    polyanalyticFockSubmodule α 1 < polyanalyticFockSubmodule α 2 := by
  refine lt_of_le_of_ne (polyanalyticFockSubmodule_mono α (by omega)) fun heq ↦ ?_
  have hmem2 : (memLp_conj_gaussianPlanarMeasure hα).toLp (conj : ℂ → ℂ) ∈
      polyanalyticFockSubmodule α 2 :=
    ⟨conj, isPolyanalytic_two_conj, (memLp_conj_gaussianPlanarMeasure hα).coeFn_toLp⟩
  rw [← heq, polyanalyticFockSubmodule_one_eq_bargmannFockSubmodule] at hmem2
  exact toLp_conj_notMem_bargmannFockSubmodule hα hmem2

end Complex
