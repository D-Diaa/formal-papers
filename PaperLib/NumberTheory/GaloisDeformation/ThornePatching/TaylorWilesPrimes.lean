/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryInnerRigidity
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.ThorneAdequacy
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.RegularSemisimpleProjector
public import PaperLib.NumberTheory.ModularityLifting.AdequateSubgroup.SelmerAnnihilation
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary Taylor--Wiles--Thorne Prime Sets for Polarized Galois Representations

Constructs auxiliary Taylor--Wiles--Thorne prime sets $Q_N$ of exact cardinality
$q = h^1_{\mathcal{L}^\perp}(G_{E, S}, \mathrm{ad}\,\bar r(1))$ with $q_v \equiv 1 \pmod{\ell^N}$,
simple or distinct eigenvalue splitting of $\bar r(\mathrm{Frob}_v)$, and dual Selmer annihilation
$H^1_{\mathcal{L}_{Q_N}^\perp}(G_{E, S \cup Q_N}, \mathrm{ad}\,\bar r(1)) = 0$:

1. Polarized trace pairing & twisted dual $\mathrm{ad}(r_0)(\chi)$ (`PolarizedDualAdjointModule`,
   `polarizedDualTraceBilin`, `polarizedTracelessSubmodule`).
2. Polarized Frobenius splitting & local evaluation (`IsPolarizedSimpleEigen`,
   `IsPolarizedSplitRegular`, `polarizedFrobEvalH1`, `polarizedFrobEvalH1_conj`).
3. Adequacy to `(H_4)`, Sah/Maschke/index-2 quotient $H^1$ vanishing, and coset-shift avoidance.
4. Number-field Chebotarev supply, dual-subspace & dual-Selmer prime sets $Q_N$, balanced
   Greenberg--Wiles tangent corollary, and pairwise-disjoint towers `(Q_N)_{N : ℕ}`.
5. Closed realizations (`D_8` over `ZMod 5`, `CyclotomicField (5 ^ N) ℚ`, polarized coset-shift
   avoidance) and three sharpness counterexamples.

## References

* L. Clozel, M. Harris, and R. Taylor, Publ. Math. IHÉS **108** (2008), 1–181;
  R. Taylor and A. Wiles, Ann. of Math. (2) **141** (1995), 553–572;
  J. Thorne, J. Inst. Math. Jussieu **11** (2012), 855–920;
  A. Wiles, Ann. of Math. (2) **141** (1995), 443–551;
  J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Springer, 2008.
-/

public section

open Matrix (GeneralLinearGroup)
open NumberTheory GaloisDeformation PaperLib.GaloisDeformation
open NumberTheory.ModularityLifting.ThorneAdequacy
open NumberTheory.ModularityLifting.RegularSemisimpleProjector
open NumberTheory.ModularityLifting.SelmerAnnihilation
open NumberField NumberField.Chebotarev IsDedekindDomain
open scoped Matrix NumberField PaperLib.GaloisDeformation

universe uG

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching

/-! ### Section 1: Polarized Adjoint Trace Pairing and Cyclotomic-Twisted Dual Module -/

section PolarizedTraceAndDual

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- Even elements of `CHTGroup n R` preserve matrix trace; odd elements negate it. -/
theorem trace_chtAdjointAction (x : CHTGroup n R) (X : Matrix n n R) :
    (chtAdjointAction x X).trace = if x.parity then -X.trace else X.trace := by
  cases hx : x.parity
  · rw [chtAdjointAction_of_parity_false hx, Matrix.trace_units_conj x.mat X]; rfl
  · rw [chtAdjointAction_of_parity_true hx, Matrix.trace_neg,
      Matrix.trace_units_conj x.mat Xᵀ, Matrix.trace_transpose]; rfl

/-- Full $\mathcal{G}_n$-invariance (even and odd) of the matrix trace pairing. -/
theorem trace_chtAdjointAction_mul (x : CHTGroup n R) (X Y : Matrix n n R) :
    (chtAdjointAction x X * chtAdjointAction x Y).trace = (X * Y).trace := by
  have hcancel : ∀ A B : Matrix n n R,
      (x.mat.val * A * x.mat⁻¹.val) * (x.mat.val * B * x.mat⁻¹.val) =
        x.mat.val * (A * B) * x.mat⁻¹.val := fun A B ↦ by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc x.mat⁻¹.val x.mat.val, Units.inv_mul, Matrix.one_mul]
  cases hx : x.parity
  · rw [chtAdjointAction_of_parity_false hx, chtAdjointAction_of_parity_false hx, hcancel,
      Matrix.trace_units_conj]
  · rw [chtAdjointAction_of_parity_true hx, chtAdjointAction_of_parity_true hx,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, hcancel, ← Matrix.transpose_mul,
      Matrix.trace_units_conj, Matrix.trace_transpose, Matrix.trace_mul_comm]

/-- Adjoint identity `tr((x • X) * Y) = tr(X * (x⁻¹ • Y))` for every `x : CHTGroup n R`. -/
theorem trace_chtAdjointAction_mul_right (x : CHTGroup n R) (X Y : Matrix n n R) :
    (chtAdjointAction x X * Y).trace = (X * chtAdjointAction x⁻¹ Y).trace := by
  have h := trace_chtAdjointAction_mul x X (chtAdjointAction x⁻¹ Y)
  have hinv : chtAdjointAction x (chtAdjointAction x⁻¹ Y) = Y := by
    change x • (x⁻¹ • Y) = Y; rw [smul_inv_smul]
  rwa [hinv] at h

variable {Γ : Type uG} [Group Γ]

/-- The trace-zero polarized adjoint $R$-submodule $\mathrm{ad}^0(r_0) \le \mathrm{ad}(r_0)$. -/
@[expose] def polarizedTracelessSubmodule (r₀ : Γ →* CHTGroup n R) :
    Submodule R (PolarizedAdjointModule r₀) where
  carrier := {x | x.toMatrix.trace = 0}
  zero_mem' := Matrix.trace_zero n R
  add_mem' {x y} hx hy := by
    change (x + y).toMatrix.trace = 0
    rw [PolarizedAdjointModule.toMatrix_add, Matrix.trace_add, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change (c • x).toMatrix.trace = 0
    rw [PolarizedAdjointModule.toMatrix_smul, Matrix.trace_smul, hx, smul_zero]
/-- Membership in `polarizedTracelessSubmodule r₀`. -/
@[simp] theorem mem_polarizedTracelessSubmodule_iff {r₀ : Γ →* CHTGroup n R}
    {x : PolarizedAdjointModule r₀} :
    x ∈ polarizedTracelessSubmodule r₀ ↔ x.toMatrix.trace = 0 := Iff.rfl
/-- `polarizedTracelessSubmodule r₀` is stable under the full $\Gamma$-action. -/
theorem smul_mem_polarizedTracelessSubmodule {r₀ : Γ →* CHTGroup n R} (γ : Γ)
    {x : PolarizedAdjointModule r₀} (hx : x ∈ polarizedTracelessSubmodule r₀) :
    γ • x ∈ polarizedTracelessSubmodule r₀ := by
  rw [mem_polarizedTracelessSubmodule_iff, PolarizedAdjointModule.smul_toMatrix,
    trace_chtAdjointAction, mem_polarizedTracelessSubmodule_iff.mp hx, neg_zero, ite_self]

/-- The character-twisted dual polarized adjoint $R$-module $\mathrm{ad}(r_0)(\chi)$ with
action `γ • X = (χ γ : R) • chtAdjointAction (r₀ γ) X`. -/
@[ext] structure PolarizedDualAdjointModule (r₀ : Γ →* CHTGroup n R) (χ : Γ →* Rˣ) where
  /-- Construct an element of `PolarizedDualAdjointModule r₀ χ` from an $n \times n$ matrix. -/
  ofMatrix ::
  /-- Underlying matrix in $M_n(R)$. -/
  toMatrix : Matrix n n R

namespace PolarizedDualAdjointModule

variable {r₀ : Γ →* CHTGroup n R} {χ : Γ →* Rˣ}

/-- Underlying matrix of `ofMatrix X`. -/
@[simp] theorem toMatrix_ofMatrix (X : Matrix n n R) :
    (ofMatrix (r₀ := r₀) (χ := χ) X).toMatrix = X := rfl
/-- Eta rule for `PolarizedDualAdjointModule`. -/
@[simp] theorem ofMatrix_toMatrix (x : PolarizedDualAdjointModule r₀ χ) :
    ofMatrix x.toMatrix = x := rfl
/-- Pointwise additive commutative group structure on `PolarizedDualAdjointModule r₀ χ`. -/
instance instAddCommGroup (r₀ : Γ →* CHTGroup n R) (χ : Γ →* Rˣ) :
    AddCommGroup (PolarizedDualAdjointModule r₀ χ) where
  zero := ⟨0⟩; add x y := ⟨x.toMatrix + y.toMatrix⟩; neg x := ⟨-x.toMatrix⟩
  sub x y := ⟨x.toMatrix - y.toMatrix⟩; nsmul m x := ⟨m • x.toMatrix⟩
  zsmul m x := ⟨m • x.toMatrix⟩
  add_assoc _ _ _ := congrArg ofMatrix (add_assoc _ _ _)
  zero_add _ := congrArg ofMatrix (zero_add _); add_zero _ := congrArg ofMatrix (add_zero _)
  nsmul_zero _ := congrArg ofMatrix (zero_smul ℕ _)
  nsmul_succ _ _ := congrArg ofMatrix (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg ofMatrix (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg ofMatrix (zero_zsmul _)
  zsmul_succ' _ _ := congrArg ofMatrix (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg ofMatrix (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg ofMatrix (neg_add_cancel _)
  add_comm _ _ := congrArg ofMatrix (add_comm _ _)
/-- Entrywise $R$-module structure on `PolarizedDualAdjointModule r₀ χ`. -/
instance instModule (r₀ : Γ →* CHTGroup n R) (χ : Γ →* Rˣ) :
    Module R (PolarizedDualAdjointModule r₀ χ) where
  smul c x := ⟨c • x.toMatrix⟩
  one_smul _ := congrArg ofMatrix (one_smul R _)
  mul_smul _ _ _ := congrArg ofMatrix (mul_smul _ _ _)
  smul_zero _ := congrArg ofMatrix (smul_zero _)
  smul_add _ _ _ := congrArg ofMatrix (smul_add _ _ _)
  add_smul _ _ _ := congrArg ofMatrix (add_smul _ _ _)
  zero_smul _ := congrArg ofMatrix (zero_smul R _)
/-- Left distributive $\Gamma$-action on `PolarizedDualAdjointModule r₀ χ`. -/
instance instDistribMulAction (r₀ : Γ →* CHTGroup n R) (χ : Γ →* Rˣ) :
    DistribMulAction Γ (PolarizedDualAdjointModule r₀ χ) where
  smul γ x := ⟨(χ γ : R) • chtAdjointAction (r₀ γ) x.toMatrix⟩
  one_smul x := PolarizedDualAdjointModule.ext <| by
    change (χ 1 : R) • ((r₀ 1) • x.toMatrix) = _; simp
  mul_smul γ₁ γ₂ x := PolarizedDualAdjointModule.ext <| by
    change (χ (γ₁ * γ₂) : R) • ((r₀ (γ₁ * γ₂)) • x.toMatrix) =
      (χ γ₁ : R) • ((r₀ γ₁) • ((χ γ₂ : R) • ((r₀ γ₂) • x.toMatrix)))
    rw [map_mul, map_mul, Units.val_mul, mul_smul, smul_comm (r₀ γ₁) (χ γ₂ : R), mul_smul]
  smul_zero γ := PolarizedDualAdjointModule.ext <| by
    change (χ γ : R) • ((r₀ γ) • (0 : Matrix n n R)) = 0; rw [smul_zero, smul_zero]
  smul_add γ x y := PolarizedDualAdjointModule.ext <| by
    change (χ γ : R) • ((r₀ γ) • (x.toMatrix + y.toMatrix)) =
      (χ γ : R) • ((r₀ γ) • x.toMatrix) + (χ γ : R) • ((r₀ γ) • y.toMatrix)
    rw [smul_add, smul_add]
/-- The $\Gamma$-action on `PolarizedDualAdjointModule r₀ χ` commutes with $R$-scalars. -/
@[expose] instance instSMulCommClass (r₀ : Γ →* CHTGroup n R) (χ : Γ →* Rˣ) :
    SMulCommClass Γ R (PolarizedDualAdjointModule r₀ χ) where
  smul_comm γ c x := PolarizedDualAdjointModule.ext <| by
    change (χ γ : R) • ((r₀ γ) • (c • x.toMatrix)) =
      c • ((χ γ : R) • ((r₀ γ) • x.toMatrix))
    rw [smul_comm (r₀ γ) c, smul_comm (χ γ : R) c]
/-- Underlying matrix of `0`. -/
@[simp] theorem toMatrix_zero : (0 : PolarizedDualAdjointModule r₀ χ).toMatrix = 0 := rfl
/-- Underlying matrix of `x + y`. -/
@[simp] theorem toMatrix_add (x y : PolarizedDualAdjointModule r₀ χ) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl
/-- Underlying matrix of `-x`. -/
@[simp] theorem toMatrix_neg (x : PolarizedDualAdjointModule r₀ χ) :
    (-x).toMatrix = -x.toMatrix := rfl
/-- Underlying matrix of `x - y`. -/
@[simp] theorem toMatrix_sub (x y : PolarizedDualAdjointModule r₀ χ) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl
/-- Underlying matrix of `c • x` (`c : R`). -/
theorem toMatrix_smul (c : R) (x : PolarizedDualAdjointModule r₀ χ) :
    (c • x).toMatrix = c • x.toMatrix := rfl
/-- Underlying matrix of `γ • x` (`γ : Γ`). -/
theorem smul_toMatrix (γ : Γ) (x : PolarizedDualAdjointModule r₀ χ) :
    (γ • x).toMatrix = (χ γ : R) • chtAdjointAction (r₀ γ) x.toMatrix := rfl

end PolarizedDualAdjointModule

section TraceBilin
variable (r₀ : Γ →* CHTGroup n R) (χ : Γ →* Rˣ)
/-- Twisted trace pairing `ad(r₀) × ad(r₀)(χ) → R`. -/
@[expose] def polarizedDualTraceBilin :
    PolarizedAdjointModule r₀ →ₗ[R] PolarizedDualAdjointModule r₀ χ →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y ↦ (x.toMatrix * y.toMatrix).trace)
    (fun _ _ _ ↦ by simp [PolarizedAdjointModule.toMatrix_add, Matrix.add_mul])
    (fun _ _ _ ↦ by simp [PolarizedAdjointModule.toMatrix_smul])
    (fun _ _ _ ↦ by simp [PolarizedDualAdjointModule.toMatrix_add, Matrix.mul_add])
    (fun _ _ _ ↦ by simp [PolarizedDualAdjointModule.toMatrix_smul])
/-- Evaluation formula for `polarizedDualTraceBilin`. -/
@[simp] theorem polarizedDualTraceBilin_apply
    (x : PolarizedAdjointModule r₀) (y : PolarizedDualAdjointModule r₀ χ) :
    polarizedDualTraceBilin r₀ χ x y = (x.toMatrix * y.toMatrix).trace := rfl
/-- Twisted $\Gamma$-equivariance `B (γ • x) (γ • y) = (χ γ : R) * B x y`. -/
theorem polarizedDualTraceBilin_smul (γ : Γ)
    (x : PolarizedAdjointModule r₀) (y : PolarizedDualAdjointModule r₀ χ) :
    polarizedDualTraceBilin r₀ χ (γ • x) (γ • y) =
      (χ γ : R) * polarizedDualTraceBilin r₀ χ x y := by
  simp only [polarizedDualTraceBilin_apply, PolarizedAdjointModule.smul_toMatrix,
    PolarizedDualAdjointModule.smul_toMatrix, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_chtAdjointAction_mul]
/-- Adjoint transfer `B x (γ • y) = (χ γ : R) * B (γ⁻¹ • x) y`. -/
theorem polarizedDualTraceBilin_smul_right (γ : Γ)
    (x : PolarizedAdjointModule r₀) (y : PolarizedDualAdjointModule r₀ χ) :
    polarizedDualTraceBilin r₀ χ x (γ • y) =
      (χ γ : R) * polarizedDualTraceBilin r₀ χ (γ⁻¹ • x) y := by
  have h := polarizedDualTraceBilin_smul r₀ χ γ (γ⁻¹ • x) y; rwa [smul_inv_smul] at h
/-- Left nondegeneracy of `polarizedDualTraceBilin`. -/
theorem polarizedDualTraceBilin_separatingLeft :
    (polarizedDualTraceBilin r₀ χ).SeparatingLeft := fun x hx ↦ by
  apply PolarizedAdjointModule.ext
  rw [PolarizedAdjointModule.toMatrix_zero, Matrix.ext_iff_trace_mul_left]
  intro Y; rw [Matrix.mul_zero, Matrix.trace_zero, Matrix.trace_mul_comm]; exact hx ⟨Y⟩
/-- Right nondegeneracy of `polarizedDualTraceBilin`. -/
theorem polarizedDualTraceBilin_separatingRight :
    (polarizedDualTraceBilin r₀ χ).SeparatingRight := fun y hy ↦ by
  apply PolarizedDualAdjointModule.ext
  rw [PolarizedDualAdjointModule.toMatrix_zero, Matrix.ext_iff_trace_mul_left]
  intro X; rw [Matrix.mul_zero, Matrix.trace_zero]; exact hy ⟨X⟩
end TraceBilin

end PolarizedTraceAndDual

/-! ### Section 2: Simple- and Distinct-Eigenvalue Polarized Frobenius Splitting & Evaluation -/

section PolarizedFrobeniusSplitting

variable {k : Type*} [Field k] {n : ℕ}

variable (k) in
/-- A matrix `A ∈ M_n(k)` has a simple $k$-rational eigenvalue `α` if there exists a rank-one
trace-`1` spectral idempotent `e ∈ k[A]` for `α`. -/
@[expose] def HasSimpleEigenvalue (A : Matrix (Fin n) (Fin n) k) (α : k) : Prop :=
  ∃ e : Matrix (Fin n) (Fin n) k, IsSpectralIdempotentOf A e α ∧ IsRankOneTraceIdempotent e
/-- Every diagonal entry of a split regular semisimple matrix is a simple eigenvalue. -/
theorem hasSimpleEigenvalue_of_splitRegular_eq {A : Matrix (Fin n) (Fin n) k}
    {P : GeneralLinearGroup (Fin n) k} {d : Fin n → k} (hd : Function.Injective d)
    (hA : A = P.val * Matrix.diagonal d * P⁻¹.val) (i : Fin n) :
    HasSimpleEigenvalue k A (d i) :=
  ⟨eigenProjector P i, isSpectralIdempotentOf_eigenProjector P hd hA i,
    isRankOneTraceIdempotent_eigenProjector P i⟩
/-- Every split regular semisimple matrix of positive size `n ≥ 1` admits a simple eigenvalue. -/
theorem exists_hasSimpleEigenvalue_of_splitRegular [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) k} (hA : IsSplitRegularSemisimple k A) :
    ∃ α : k, HasSimpleEigenvalue k A α := by
  obtain ⟨P, d, hd, hEq⟩ := hA; obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  exact ⟨d i₀, hasSimpleEigenvalue_of_splitRegular_eq hd hEq i₀⟩

variable (k) in
/-- Polarized split regular semisimple elements of `CHTGroup (Fin n) k`. -/
@[expose] def IsPolarizedSplitRegular (x : CHTGroup (Fin n) k) : Prop :=
  x.parity = false ∧ IsSplitRegularSemisimple k x.mat.val
variable (k) in
/-- Even elements of `CHTGroup (Fin n) k` admitting a simple $k$-rational eigenvalue `α`. -/
@[expose] def IsPolarizedSimpleEigen (x : CHTGroup (Fin n) k) (α : k) : Prop :=
  x.parity = false ∧ HasSimpleEigenvalue k x.mat.val α
/-- Every polarized split regular element of positive rank admits a polarized simple eigenvalue. -/
theorem IsPolarizedSplitRegular.exists_isPolarizedSimpleEigen [Nonempty (Fin n)]
    {x : CHTGroup (Fin n) k} (hx : IsPolarizedSplitRegular k x) :
    ∃ α : k, IsPolarizedSimpleEigen k x α := by
  obtain ⟨α, hα⟩ := exists_hasSimpleEigenvalue_of_splitRegular hx.2; exact ⟨α, hx.1, hα⟩

/-- Scaling `glInvTranspose` of a split regular semisimple element of `GL_n(k)` by a unit `μ`
remains split regular semisimple. -/
theorem isSplitRegularSemisimple_scalar_mul_glInvTranspose (μ : kˣ)
    {g : GeneralLinearGroup (Fin n) k} (hg : IsSplitRegularSemisimple k g.val) :
    IsSplitRegularSemisimple k
      (GeneralLinearGroup.scalar (Fin n) μ * glInvTranspose (Fin n) k g).val := by
  obtain ⟨P, d, hd, hEq⟩ := hg
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i hi ↦ by
    have hinv : (P⁻¹.val * g⁻¹.val * P.val) * Matrix.diagonal d = 1 := by
      have : P⁻¹.val * (g⁻¹.val * (P.val * Matrix.diagonal d * P⁻¹.val)) * P.val = 1 := by
        rw [← hEq, Units.inv_mul, Matrix.mul_one, Units.inv_mul]
      simpa only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] using this
    have hii := congrFun (congrFun hinv i) i
    simp only [Matrix.mul_diagonal, hi, mul_zero, Matrix.one_apply_eq] at hii
    exact zero_ne_one hii
  have hginv : g⁻¹.val = P.val * Matrix.diagonal (fun i ↦ (d i)⁻¹) * P⁻¹.val := by
    have hdiag : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd_ne i)]
      · simp [hij]
    have hmul : g.val * (P.val * Matrix.diagonal (fun i ↦ (d i)⁻¹) * P⁻¹.val) = 1 := by
      rw [hEq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P⁻¹.val P.val, Units.inv_mul, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal d), hdiag, Matrix.one_mul, Units.mul_inv]
    rw [← Matrix.mul_one g⁻¹.val, ← hmul, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul]
  have htr : (glInvTranspose (Fin n) k g).val =
      (glInvTranspose (Fin n) k P).val * Matrix.diagonal (fun i ↦ (d i)⁻¹) *
        (glInvTranspose (Fin n) k P)⁻¹.val := by
    rw [val_glInvTranspose, hginv, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, val_glInvTranspose, val_inv_glInvTranspose, Matrix.mul_assoc]
  refine ⟨glInvTranspose (Fin n) k P, fun i ↦ (μ : k) * (d i)⁻¹,
    fun _ _ hij ↦ hd (inv_injective (mul_left_cancel₀ μ.ne_zero hij)), ?_⟩
  rw [Units.val_mul, htr, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hsc : ∀ A : Matrix (Fin n) (Fin n) k,
      (Matrix.diagonal fun _ : Fin n ↦ (μ : k)) * A = (μ : k) • A := fun A ↦ by
    ext a b; simp [Matrix.diagonal_mul]
  rw [hsc, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext a b; by_cases hab : a = b <;> simp [hab]

/-- Full $\mathcal{G}_n$-conjugation invariance (even and odd) of `IsPolarizedSplitRegular`. -/
theorem isPolarizedSplitRegular_conjCHT_iff (C x : CHTGroup (Fin n) k) :
    IsPolarizedSplitRegular k (C * x * C⁻¹) ↔ IsPolarizedSplitRegular k x := by
  have hdir : ∀ (D y : CHTGroup (Fin n) k),
      IsPolarizedSplitRegular k y → IsPolarizedSplitRegular k (D * y * D⁻¹) := by
    rintro D y ⟨hp, hs⟩
    refine ⟨by simp only [CHTGroup.mul_parity, CHTGroup.inv_parity, hp, Bool.bne_false]
               exact bne_self_eq_false D.parity, ?_⟩
    cases hD : D.parity
    · simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.inv_mat, hD, hp,
        Bool.false_bne, Bool.false_eq_true, ↓reduceIte, Units.val_mul]
      exact hs.conj D.mat
    · simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.inv_mat, CHTGroup.inv_mult,
        hD, hp, Bool.bne_false, ↓reduceIte]
      have hR : GeneralLinearGroup.scalar (Fin n) D.mult⁻¹ * glInvTranspose (Fin n) k
          (GeneralLinearGroup.scalar (Fin n) D.mult⁻¹ * glInvTranspose (Fin n) k D.mat⁻¹) =
          D.mat⁻¹ := by
        rw [map_mul (glInvTranspose (Fin n) k), glInvTranspose_scalar, inv_inv,
          glInvTranspose_glInvTranspose, ← mul_assoc,
          ← map_mul (GeneralLinearGroup.scalar (Fin n)), inv_mul_cancel, map_one, one_mul]
      rw [hR, Units.val_mul, Units.val_mul]
      exact (isSplitRegularSemisimple_scalar_mul_glInvTranspose y.mult hs).conj D.mat
  exact ⟨fun h ↦ by simpa [mul_assoc] using hdir C⁻¹ (C * x * C⁻¹) h, hdir C x⟩

section LocalFrobEval

variable {Γ : Type uG} [Group Γ]

/-- Coboundary vanishing for commuting projectors at even level-`1` Frobenius elements. -/
theorem trace_mul_coboundary_eq_zero {r₀ : Γ →* CHTGroup (Fin n) k} {χ : Γ →* kˣ}
    {γ : Γ} (hpar : (r₀ γ).parity = false) (hχ : χ γ = 1) {e : Matrix (Fin n) (Fin n) k}
    (hcomm : Commute (r₀ γ).mat.val e) (X : PolarizedDualAdjointModule r₀ χ) :
    (e * (γ • X - X).toMatrix).trace = 0 := by
  rw [PolarizedDualAdjointModule.toMatrix_sub, PolarizedDualAdjointModule.smul_toMatrix,
    hχ, Units.val_one, one_smul, chtAdjointAction_of_parity_false hpar, Matrix.mul_sub,
    Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm.eq,
    Matrix.mul_assoc (r₀ γ).mat.val e X.toMatrix, Matrix.trace_units_conj, sub_self]

/-- Raw cocycle evaluation functional `Z¹(Γ, ad(r₀)(χ)) →ₗ[k] k`. -/
@[expose] def polarizedFrobEvalCocycle (r₀ : Γ →* CHTGroup (Fin n) k) (χ : Γ →* kˣ)
    (γ : Γ) (e : Matrix (Fin n) (Fin n) k) :
    oneCocycleSubmodule k Γ (PolarizedDualAdjointModule r₀ χ) →ₗ[k] k where
  toFun c := (e * (c.1 γ).toMatrix).trace
  map_add' c₁ c₂ := by
    change (e * (c₁.1 γ + c₂.1 γ).toMatrix).trace = _
    rw [PolarizedDualAdjointModule.toMatrix_add, Matrix.mul_add, Matrix.trace_add]
  map_smul' r c := by
    change (e * (r • c.1 γ).toMatrix).trace = _
    rw [PolarizedDualAdjointModule.toMatrix_smul, Matrix.mul_smul, Matrix.trace_smul,
      RingHom.id_apply]

/-- Cohomology-level local Frobenius spectral evaluation functional
`H¹(Γ, ad(r₀)(χ)) →ₗ[k] k`. -/
@[expose] noncomputable def polarizedFrobEvalH1 (r₀ : Γ →* CHTGroup (Fin n) k)
    (χ : Γ →* kˣ) (γ : Γ) (hpar : (r₀ γ).parity = false) (hχ : χ γ = 1)
    (e : Matrix (Fin n) (Fin n) k) (hcomm : Commute (r₀ γ).mat.val e) :
    FirstCohomology Γ (PolarizedDualAdjointModule r₀ χ) →ₗ[k] k :=
  (Submodule.liftQ _ (polarizedFrobEvalCocycle r₀ χ γ e) fun c hc ↦ by
      rw [ker_firstCohomologyLinearMk, Submodule.mem_comap, mem_oneCoboundarySubmodule_iff] at hc
      obtain ⟨X, hX⟩ := hc; rw [LinearMap.mem_ker]
      have hXγ : γ • X - X = c.1 γ := congrFun hX γ
      change (e * (c.1 γ).toMatrix).trace = 0
      rw [← hXγ]; exact trace_mul_coboundary_eq_zero hpar hχ hcomm X).comp
    ((firstCohomologyLinearMk k Γ (PolarizedDualAdjointModule r₀ χ)).quotKerEquivOfSurjective
      firstCohomologyLinearMk_surjective).symm.toLinearMap

/-- Evaluation of `polarizedFrobEvalH1` on a cocycle cohomology class `[c]`. -/
theorem polarizedFrobEvalH1_mk (r₀ : Γ →* CHTGroup (Fin n) k) (χ : Γ →* kˣ) (γ : Γ)
    (hpar : (r₀ γ).parity = false) (hχ : χ γ = 1) (e : Matrix (Fin n) (Fin n) k)
    (hcomm : Commute (r₀ γ).mat.val e)
    (c : oneCocycleSubmodule k Γ (PolarizedDualAdjointModule r₀ χ)) :
    polarizedFrobEvalH1 r₀ χ γ hpar hχ e hcomm
        (firstCohomologyLinearMk k Γ (PolarizedDualAdjointModule r₀ χ) c) =
      (e * (c.1 γ).toMatrix).trace := by
  let eqv := (firstCohomologyLinearMk k Γ
    (PolarizedDualAdjointModule r₀ χ)).quotKerEquivOfSurjective
    firstCohomologyLinearMk_surjective
  have hsymm : eqv.symm (firstCohomologyLinearMk k Γ (PolarizedDualAdjointModule r₀ χ) c) =
      (LinearMap.ker (firstCohomologyLinearMk k Γ (PolarizedDualAdjointModule r₀ χ))).mkQ c :=
    eqv.symm_apply_eq.mpr rfl
  unfold polarizedFrobEvalH1
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, Submodule.mkQ_apply,
    Submodule.liftQ_apply]; rfl

private lemma commute_conj_matrix {A B : Matrix (Fin n) (Fin n) k}
    (hAB : A * B = B * A) (Q : GeneralLinearGroup (Fin n) k) :
    Commute (Q.val * A * Q⁻¹.val) (Q.val * B * Q⁻¹.val) := by
  change (Q.val * A * Q⁻¹.val) * (Q.val * B * Q⁻¹.val) =
    (Q.val * B * Q⁻¹.val) * (Q.val * A * Q⁻¹.val)
  have hinv : ∀ X : Matrix (Fin n) (Fin n) k, Q⁻¹.val * (Q.val * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hinv]; rw [← Matrix.mul_assoc A B, hAB, Matrix.mul_assoc]

/-- Commutation of `(r₀ γ).mat` with `e` transfers to `(r₀ (τ⁻¹ * γ * τ)).mat` and
`chtAdjointAction (r₀ τ)⁻¹ e` for every `τ : Γ` (even or odd). -/
theorem commute_conj_chtAdjointAction {r₀ : Γ →* CHTGroup (Fin n) k} {γ : Γ}
    (hpar : (r₀ γ).parity = false) {e : Matrix (Fin n) (Fin n) k}
    (hcomm : Commute (r₀ γ).mat.val e) (τ : Γ) :
    Commute (r₀ (τ⁻¹ * γ * τ)).mat.val (chtAdjointAction (r₀ τ)⁻¹ e) := by
  rw [map_mul, map_mul, map_inv]
  cases hτ : (r₀ τ).parity
  · rw [chtAdjointAction_of_parity_false (by rw [CHTGroup.inv_parity, hτ])]
    simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.inv_mat, CHTGroup.inv_parity,
      hτ, hpar, Bool.false_bne, Bool.false_eq_true, ↓reduceIte, Units.val_mul, inv_inv]
    simpa only [inv_inv] using commute_conj_matrix hcomm.eq (r₀ τ).mat⁻¹
  · rw [chtAdjointAction_of_parity_true (by rw [CHTGroup.inv_parity, hτ])]
    set G := (r₀ γ).mat; set T := (r₀ τ).mat
    set μγ := (r₀ γ).mult; set μτ := (r₀ τ).mult
    set A : GeneralLinearGroup (Fin n) k :=
      GeneralLinearGroup.scalar (Fin n) μτ⁻¹ * glInvTranspose (Fin n) k T⁻¹
    have hAinv : A⁻¹ = GeneralLinearGroup.scalar (Fin n) μτ * glInvTranspose (Fin n) k T := by
      simp only [A, mul_inv_rev, ← map_inv (glInvTranspose (Fin n) k),
        ← map_inv (GeneralLinearGroup.scalar (Fin n)), inv_inv]
      exact (GeneralLinearGroup.scalar_commute μτ (glInvTranspose (Fin n) k T)).symm
    have hmat : ((r₀ τ)⁻¹ * r₀ γ * r₀ τ).mat =
        A * (GeneralLinearGroup.scalar (Fin n) μγ * glInvTranspose (Fin n) k G) * A⁻¹ := by
      rw [hAinv]; simp only [CHTGroup.mul_mat, CHTGroup.mul_parity, CHTGroup.inv_mat,
        CHTGroup.inv_parity, hτ, hpar, Bool.bne_false, ↓reduceIte, A, T, G, μγ, μτ]
    have hinv_mat : ((r₀ τ)⁻¹).mat = A := by
      simp only [CHTGroup.inv_mat, hτ, ↓reduceIte, A, T, μτ]
    rw [hmat, hinv_mat]
    have hGinv_comm : G⁻¹.val * e = e * G⁻¹.val := by
      calc G⁻¹.val * e = G⁻¹.val * (e * G.val) * G⁻¹.val := by
            simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = G⁻¹.val * (G.val * e) * G⁻¹.val := by rw [hcomm.eq]
        _ = e * G⁻¹.val := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hGT : (glInvTranspose (Fin n) k G).val * eᵀ =
        eᵀ * (glInvTranspose (Fin n) k G).val := by
      rw [val_glInvTranspose, ← Matrix.transpose_mul, ← Matrix.transpose_mul, hGinv_comm]
    have hsc_comm : (GeneralLinearGroup.scalar (Fin n) μγ *
        glInvTranspose (Fin n) k G).val * eᵀ =
        eᵀ * (GeneralLinearGroup.scalar (Fin n) μγ * glInvTranspose (Fin n) k G).val := by
      rw [Units.val_mul, Matrix.mul_assoc, hGT, ← Matrix.mul_assoc,
        GeneralLinearGroup.coe_scalar, Matrix.scalar_comm (μγ : k) (Commute.all _) eᵀ,
        Matrix.mul_assoc]
    simpa only [Units.val_mul] using (commute_conj_matrix hsc_comm A).neg_right

/-- Conjugacy-class invariance of `polarizedFrobEvalH1` up to the unit scalar `(χ τ)⁻¹`. -/
theorem polarizedFrobEvalH1_conj (r₀ : Γ →* CHTGroup (Fin n) k) (χ : Γ →* kˣ) (γ : Γ)
    (hpar : (r₀ γ).parity = false) (hχ : χ γ = 1) (e : Matrix (Fin n) (Fin n) k)
    (hcomm : Commute (r₀ γ).mat.val e) (τ : Γ)
    (ξ : FirstCohomology Γ (PolarizedDualAdjointModule r₀ χ)) :
    let hpar' : (r₀ (τ⁻¹ * γ * τ)).parity = false := by
      rw [map_mul, map_mul, map_inv]; simp only [CHTGroup.mul_parity, CHTGroup.inv_parity, hpar,
        Bool.bne_false]; exact bne_self_eq_false (r₀ τ).parity
    let hχ' : χ (τ⁻¹ * γ * τ) = 1 := by
      rw [map_mul, map_mul, map_inv, hχ, mul_one, inv_mul_cancel]
    (χ τ : k) * polarizedFrobEvalH1 r₀ χ (τ⁻¹ * γ * τ) hpar' hχ'
        (chtAdjointAction (r₀ τ)⁻¹ e) (commute_conj_chtAdjointAction hpar hcomm τ) ξ =
      polarizedFrobEvalH1 r₀ χ γ hpar hχ e hcomm ξ := by
  intro hpar' hχ'
  obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective
    (R := k) (G := Γ) (M := PolarizedDualAdjointModule r₀ χ) ξ
  rw [polarizedFrobEvalH1_mk, polarizedFrobEvalH1_mk]
  have htr0 : (e * (τ • c.1 (τ⁻¹ * γ * τ) - c.1 γ).toMatrix).trace = 0 := by
    rw [isOneCocycle_innerConj_sub_eq_coboundary c.2 τ γ]
    exact trace_mul_coboundary_eq_zero hpar hχ hcomm (c.1 τ)
  rw [PolarizedDualAdjointModule.toMatrix_sub, Matrix.mul_sub, Matrix.trace_sub,
    sub_eq_zero] at htr0
  rw [← htr0, PolarizedDualAdjointModule.smul_toMatrix, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, trace_chtAdjointAction_mul_right (r₀ τ)⁻¹, inv_inv]

end LocalFrobEval

end PolarizedFrobeniusSplitting

/-! ### Section 3: Polarized Adequacy, Quotient $H^1$ Vanishing, and Coset-Shift Avoidance -/

section PolarizedAdequacyAndAvoidance

section AdequacyBridge
variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {Γ : Type uG} [Group Γ] {n : ℕ}
/-- Polarized centralizer triviality from `IsThorneAdequate k (evenRep r₀).range`. -/
theorem polarizedCentralizerTrivial_of_isThorneAdequate_evenRep [Nonempty (Fin n)]
    (h2 : (2 : k) ≠ 0) {r₀ : Γ →* CHTGroup (Fin n) k}
    (hadeq : IsThorneAdequate k (evenRep r₀).range)
    (hodd : ∃ γ₀ : Γ, (r₀ γ₀).parity = true) : PolarizedCentralizerTrivial r₀ :=
  polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2
    (hasScalarCentralizer_of_isThorneAdequate_range hadeq) hodd
/-- Schlessinger's Condition `(H_4)` for polarized deformations from Thorne adequacy. -/
theorem satisfiesH4_polarizedDeformationFunctor_of_isThorneAdequate_evenRep
    (h2 : (2 : k) ≠ 0) {r₀ : Γ →* CHTGroup (Fin n) k} (χMult : Γ →* Λˣ)
    (hadeq : IsThorneAdequate k (evenRep r₀).range) :
    TauCeti.Deformation.SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) r₀ χMult) :=
  satisfiesH4_polarizedDeformationFunctor_of_hasScalarCentralizer_evenRep h2 χMult
    (hasScalarCentralizer_of_isThorneAdequate_range hadeq)
end AdequacyBridge

section QuotientH1Vanishing
variable {k : Type*} [Field k] {Γ : Type uG} [Group Γ] {n : ℕ}
/-- Every element of `r₀.ker ⊓ χ.ker` acts trivially on `PolarizedDualAdjointModule`. -/
theorem smul_polarizedDual_eq_self_of_mem_ker_inf {r₀ : Γ →* CHTGroup (Fin n) k}
    {χ : Γ →* kˣ} {H : Subgroup Γ} (hH : H ≤ r₀.ker ⊓ χ.ker) :
    ∀ h ∈ H, ∀ x : PolarizedDualAdjointModule r₀ χ, h • x = x := fun h hh x ↦ by
  apply PolarizedDualAdjointModule.ext
  rw [PolarizedDualAdjointModule.smul_toMatrix, (hH hh).1, (hH hh).2, Units.val_one, one_smul]
  change (1 : CHTGroup (Fin n) k) • x.toMatrix = x.toMatrix; rw [one_smul]
/-- Quotient $H^1$ vanishing criterion A (Sah's cyclotomic-center lemma). -/
theorem subsingleton_quotient_h1_of_central_cyclotomic {r₀ : Γ →* CHTGroup (Fin n) k}
    {χ : Γ →* kˣ} (H : Subgroup Γ) [H.Normal]
    [DistribMulAction (Γ ⧸ H) (PolarizedDualAdjointModule r₀ χ)]
    [SMulCommClass (Γ ⧸ H) k (PolarizedDualAdjointModule r₀ χ)]
    (z : Γ ⧸ H) (hz : ∀ q : Γ ⧸ H, z * q = q * z)
    {c : k} (hc : c ≠ 1) (hact : ∀ x : PolarizedDualAdjointModule r₀ χ, z • x = c • x) :
    Subsingleton (FirstCohomology (Γ ⧸ H) (PolarizedDualAdjointModule r₀ χ)) := by
  let retr : PolarizedDualAdjointModule r₀ χ →ₗ[k] PolarizedDualAdjointModule r₀ χ :=
    (c - 1)⁻¹ • LinearMap.id
  refine subsingleton_firstCohomology_of_central_sub_one_retract k z hz retr
    (fun q x ↦ (smul_comm q (c - 1)⁻¹ x).symm) fun x ↦ ?_
  have hsub : c • x - x = (c - 1) • x := by rw [sub_smul, one_smul]
  simp only [retr, LinearMap.smul_apply, LinearMap.id_apply, hact x, hsub, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul]
/-- Quotient $H^1$ vanishing criterion B (coprime-order Maschke averaging). -/
theorem subsingleton_quotient_h1_of_card_ne_zero {r₀ : Γ →* CHTGroup (Fin n) k}
    {χ : Γ →* kˣ} (H : Subgroup Γ) [H.Normal] [Fintype (Γ ⧸ H)]
    [DistribMulAction (Γ ⧸ H) (PolarizedDualAdjointModule r₀ χ)]
    [SMulCommClass (Γ ⧸ H) k (PolarizedDualAdjointModule r₀ χ)]
    (hcard : ((Fintype.card (Γ ⧸ H) : ℕ) : k) ≠ 0) :
    Subsingleton (FirstCohomology (Γ ⧸ H) (PolarizedDualAdjointModule r₀ χ)) :=
  subsingleton_firstCohomology_of_card_ne_zero hcard

/-- Quotient $H^1$ vanishing criterion C (index-2 restriction-corestriction on `evenSubgroup rQ`
when `(2 : k) ≠ 0`). -/
theorem subsingleton_h1_of_evenSubgroup_subsingleton {Q M : Type*} [Group Q]
    [AddCommGroup M] [Module k M] [DistribMulAction Q M] [SMulCommClass Q k M]
    (h2 : (2 : k) ≠ 0) (rQ : Q →* CHTGroup (Fin n) k)
    (heven : Subsingleton (FirstCohomology (evenSubgroup rQ) M)) :
    Subsingleton (FirstCohomology Q M) := by
  have hNorm : (evenSubgroup rQ).Normal := MonoidHom.normal_ker (CHTGroup.parityHom.comp rQ)
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := k) (G := Q) (M := M) ξ
  rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
  obtain ⟨m₀, hm₀⟩ := firstCohomologyMk_eq_zero_iff_exists.mp (@Subsingleton.elim _ heven
    (firstCohomologyMk (evenSubgroup rQ) M
      ⟨fun g ↦ c.1 g.1, fun g₁ g₂ ↦ c.2 g₁.1 g₂.1⟩) 0)
  let c' : Q → M := fun q ↦ c.1 q - (q • m₀ - m₀)
  have hc' : IsOneCocycle Q M c' := c.2.sub (isOneCocycle_principalOneCoboundary (G := Q) m₀)
  have hc'pos : ∀ g ∈ evenSubgroup rQ, c' g = 0 := fun g hg ↦
    sub_eq_zero.mpr (hm₀ ⟨g, hg⟩)
  by_cases hall : ∀ q : Q, q ∈ evenSubgroup rQ
  · exact ⟨m₀, fun q ↦ hm₀ ⟨q, hall q⟩⟩
  · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    have hj₀sq : j₀ * j₀ ∈ evenSubgroup rQ := by
      rw [mem_evenSubgroup_iff, map_mul, CHTGroup.mul_parity]
      exact bne_self_eq_false (rQ j₀).parity
    have hj₀_inv : j₀ • c' j₀ = -c' j₀ := eq_neg_of_add_eq_zero_right <| by
      rw [← hc' j₀ j₀]; exact hc'pos _ hj₀sq
    have hpos_fix : ∀ g ∈ evenSubgroup rQ, g • c' j₀ = c' j₀ := fun g hg ↦ by
      have h1 : c' (g * j₀) = g • c' j₀ := by rw [hc' g j₀, hc'pos g hg, zero_add]
      have hconj : j₀⁻¹ * g * j₀ ∈ evenSubgroup rQ := by
        simpa only [inv_inv] using hNorm.conj_mem g hg j₀⁻¹
      exact h1.symm.trans (by
        rw [show g * j₀ = j₀ * (j₀⁻¹ * g * j₀) by simp [mul_assoc],
          hc' j₀ _, hc'pos _ hconj, smul_zero, add_zero])
    let m₁ : M := -((2 : k)⁻¹ • c' j₀)
    have hm₁_pos : ∀ g ∈ evenSubgroup rQ, g • m₁ - m₁ = 0 := fun g hg ↦ by
      dsimp only [m₁]; rw [smul_neg, smul_comm g (2 : k)⁻¹, hpos_fix g hg, sub_self]
    have hm₁_j₀ : j₀ • m₁ - m₁ = c' j₀ := by
      dsimp only [m₁]; rw [smul_neg, smul_comm j₀ (2 : k)⁻¹, hj₀_inv, smul_neg, neg_neg,
        sub_neg_eq_add, ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
    refine ⟨m₀ + m₁, fun q ↦ ?_⟩
    have hc'q : c' q = q • m₁ - m₁ := by
      by_cases hq : q ∈ evenSubgroup rQ
      · rw [hc'pos q hq, hm₁_pos q hq]
      · set g := q * j₀⁻¹
        have hg : g ∈ evenSubgroup rQ := by
          rw [mem_evenSubgroup_iff, map_mul, map_inv, CHTGroup.mul_parity, CHTGroup.inv_parity,
            Bool.eq_true_of_not_eq_false (b := (rQ q).parity) (by rwa [mem_evenSubgroup_iff] at hq),
            Bool.eq_true_of_not_eq_false (b := (rQ j₀).parity)
              (by rwa [mem_evenSubgroup_iff] at hj₀)]; rfl
        rw [← inv_mul_cancel_right q j₀, hc' g j₀, hc'pos g hg, zero_add, hpos_fix g hg,
          mul_smul, eq_add_of_sub_eq' hm₁_j₀, smul_add, hpos_fix g hg,
          sub_eq_zero.mp (hm₁_pos g hg)]; abel
    change c.1 q = q • (m₀ + m₁) - (m₀ + m₁); rw [smul_add]
    exact (eq_add_of_sub_eq hc'q).trans (by abel)

end QuotientH1Vanishing

section CosetShiftAvoidance

variable {k : Type*} [Field k] {Γ : Type uG} [Group Γ] {n : ℕ}

private lemma exists_mem_trace_mul_ne_zero_of_span_top {S : Set (Matrix (Fin n) (Fin n) k)}
    (hspan : Submodule.span k S = ⊤) {M : Matrix (Fin n) (Fin n) k} (hM : M ≠ 0) :
    ∃ E ∈ S, (E * M).trace ≠ 0 := by
  by_contra! hall
  let trM : Matrix (Fin n) (Fin n) k →ₗ[k] k :=
    (Matrix.traceLinearMap (Fin n) k k).comp (LinearMap.mulRight k M)
  have hle : Submodule.span k S ≤ LinearMap.ker trM := Submodule.span_le.mpr hall
  rw [hspan] at hle
  refine hM (Matrix.ext_iff_trace_mul_left.mpr fun X ↦ ?_)
  simpa [trM] using hle (Submodule.mem_top : X ∈ ⊤)

/-- Core polarized coset-shift dichotomy lemma: either `γ₀` or `h * γ₀ ∈ Γ_N` has nonzero
`polarizedFrobEvalH1`. -/
theorem exists_coset_shift_polarizedFrobEvalH1_ne_zero
    {r₀ : Γ →* CHTGroup (Fin n) k} {χ : Γ →* kˣ} {ΓN : Subgroup Γ}
    (hΓN : ΓN ≤ evenSubgroup r₀ ⊓ χ.ker) {γ₀ : Γ} (hγ₀ : γ₀ ∈ ΓN)
    {h : Γ} (hh_ker : h ∈ r₀.ker ⊓ χ.ker) (hhΓN : h ∈ ΓN)
    {e : Matrix (Fin n) (Fin n) k} (hcomm : Commute (r₀ γ₀).mat.val e)
    {c : oneCocycleSubmodule k Γ (PolarizedDualAdjointModule r₀ χ)}
    (hne : (e * (c.1 h).toMatrix).trace ≠ 0) :
    ∃ γ ∈ ΓN, r₀ γ = r₀ γ₀ ∧
      ∃ (hpar : (r₀ γ).parity = false) (hχγ : χ γ = 1)
        (hcomm' : Commute (r₀ γ).mat.val e),
        polarizedFrobEvalH1 r₀ χ γ hpar hχγ e hcomm'
          (firstCohomologyLinearMk k Γ (PolarizedDualAdjointModule r₀ χ) c) ≠ 0 := by
  have hpar₀ : (r₀ γ₀).parity = false := mem_evenSubgroup_iff.mp (hΓN hγ₀).1
  have hχ₀ : χ γ₀ = 1 := (hΓN hγ₀).2
  by_cases hval : (e * (c.1 γ₀).toMatrix).trace ≠ 0
  · exact ⟨γ₀, hγ₀, rfl, hpar₀, hχ₀, hcomm, by rwa [polarizedFrobEvalH1_mk]⟩
  · push Not at hval
    have hr_shift : r₀ (h * γ₀) = r₀ γ₀ := by rw [map_mul, hh_ker.1, one_mul]
    refine ⟨h * γ₀, ΓN.mul_mem hhΓN hγ₀, hr_shift, by rw [hr_shift, hpar₀],
      by rw [map_mul, hh_ker.2, hχ₀, one_mul], by rw [hr_shift]; exact hcomm, ?_⟩
    rw [polarizedFrobEvalH1_mk]
    have hcoc : c.1 (h * γ₀) = c.1 h + c.1 γ₀ := by
      rw [c.2 h γ₀, smul_polarizedDual_eq_self_of_mem_ker_inf (le_refl _) h hh_ker]
    rw [hcoc, PolarizedDualAdjointModule.toMatrix_add, Matrix.mul_add, Matrix.trace_add, hval,
      add_zero]; exact hne

/-- If split regular semisimple matrices in `S` span `M_n(k)`, then their rank-one trace-`1`
spectral idempotents also span `M_n(k)`. -/
theorem span_rankOne_spectralIdempotents_eq_top_of_splitRegular
    {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ A ∈ S, IsSplitRegularSemisimple k A)
    (hspan : Submodule.span k S = ⊤) :
    Submodule.span k {e : Matrix (Fin n) (Fin n) k | ∃ A ∈ S, ∃ α : k,
      IsSpectralIdempotentOf A e α ∧ IsRankOneTraceIdempotent e} = ⊤ := by
  classical
  refine top_unique (hspan ▸ Submodule.span_le.mpr fun A hAS ↦ ?_)
  obtain ⟨P, d, hd, rfl⟩ := hS A hAS
  rw [← sum_smul_isotypicProjector_eq P d]
  refine Submodule.sum_mem _ fun μ hμ ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hμ
  rw [← eigenProjector_eq_isotypicProjector P hd i]
  exact Submodule.smul_mem _ (d i) (Submodule.subset_span ⟨_, hAS, d i,
    isSpectralIdempotentOf_eigenProjector P hd rfl i,
    isRankOneTraceIdempotent_eigenProjector P i⟩)

section AvoidanceTheorems

variable {r₀ : Γ →* CHTGroup (Fin n) k} {χ : Γ →* kˣ}
  (HN : Subgroup Γ) [hHN_norm : HN.Normal] (hHN_ker : HN ≤ r₀.ker ⊓ χ.ker)
  (ΓN : Subgroup Γ) (hΓN : ΓN ≤ evenSubgroup r₀ ⊓ χ.ker) (hHN_le : HN ≤ ΓN)
  [instAct : DistribMulAction (Γ ⧸ HN) (PolarizedDualAdjointModule r₀ χ)]
  [instComm : SMulCommClass (Γ ⧸ HN) k (PolarizedDualAdjointModule r₀ χ)]
  (hquot : ∀ (g : Γ) (X : PolarizedDualAdjointModule r₀ χ),
    (QuotientGroup.mk (s := HN) g) • X = g • X)
  [instSub : Subsingleton (FirstCohomology (Γ ⧸ HN) (PolarizedDualAdjointModule r₀ χ))]

include hHN_norm hHN_ker hΓN hHN_le instAct instComm hquot instSub

/-- Polarized coset-shift Frobenius avoidance (Thorne simple-eigenvalue version). -/
theorem exists_polarized_frob_simpleEigen_eval_ne_zero
    (hspan : Submodule.span k {e : Matrix (Fin n) (Fin n) k | ∃ γ ∈ ΓN, ∃ α : k,
      IsSpectralIdempotentOf (r₀ γ).mat.val e α ∧ IsRankOneTraceIdempotent e} = ⊤)
    {ξ : FirstCohomology Γ (PolarizedDualAdjointModule r₀ χ)} (hξ : ξ ≠ 0) :
    ∃ γ ∈ ΓN, ∃ (hpar : (r₀ γ).parity = false) (hχγ : χ γ = 1) (α : k)
      (e : Matrix (Fin n) (Fin n) k) (he : IsSpectralIdempotentOf (r₀ γ).mat.val e α),
      IsRankOneTraceIdempotent e ∧ IsPolarizedSimpleEigen k (r₀ γ) α ∧
        polarizedFrobEvalH1 r₀ χ γ hpar hχγ e he.commute ξ ≠ 0 := by
  obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective
    (R := k) (G := Γ) (M := PolarizedDualAdjointModule r₀ χ) ξ
  obtain ⟨h, hhHN, hch_ne⟩ := exists_mem_normal_cocycle_ne_zero_of_ne_zero k HN hquot hξ
  obtain ⟨e, ⟨γ₀, hγ₀, α, he, hrank⟩, htr_ne⟩ :=
    exists_mem_trace_mul_ne_zero_of_span_top hspan
      (fun h0 ↦ hch_ne (PolarizedDualAdjointModule.ext h0))
  obtain ⟨γ, hγΓN, hr_eq, hpar, hχγ, _, heval⟩ :=
    exists_coset_shift_polarizedFrobEvalH1_ne_zero hΓN hγ₀ (hHN_ker hhHN) (hHN_le hhHN)
      he.commute htr_ne
  have he' : IsSpectralIdempotentOf (r₀ γ).mat.val e α := by rwa [hr_eq]
  exact ⟨γ, hγΓN, hpar, hχγ, α, e, he', hrank, ⟨hpar, e, he', hrank⟩, heval⟩

/-- Polarized coset-shift Frobenius avoidance (split-regular distinct-eigenvalue version). -/
theorem exists_polarized_frob_splitRegular_eval_ne_zero
    (hspan : Submodule.span k {A : Matrix (Fin n) (Fin n) k |
      ∃ γ ∈ ΓN, A = (r₀ γ).mat.val ∧ IsSplitRegularSemisimple k A} = ⊤)
    {ξ : FirstCohomology Γ (PolarizedDualAdjointModule r₀ χ)} (hξ : ξ ≠ 0) :
    ∃ γ ∈ ΓN, ∃ (hpar : (r₀ γ).parity = false) (hχγ : χ γ = 1) (α : k)
      (e : Matrix (Fin n) (Fin n) k) (he : IsSpectralIdempotentOf (r₀ γ).mat.val e α),
      IsRankOneTraceIdempotent e ∧ IsPolarizedSplitRegular k (r₀ γ) ∧
        IsPolarizedSimpleEigen k (r₀ γ) α ∧
        polarizedFrobEvalH1 r₀ χ γ hpar hχγ e he.commute ξ ≠ 0 := by
  obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective
    (R := k) (G := Γ) (M := PolarizedDualAdjointModule r₀ χ) ξ
  obtain ⟨h, hhHN, hch_ne⟩ := exists_mem_normal_cocycle_ne_zero_of_ne_zero k HN hquot hξ
  have hspanE := span_rankOne_spectralIdempotents_eq_top_of_splitRegular
    (S := {A | ∃ γ ∈ ΓN, A = (r₀ γ).mat.val ∧ IsSplitRegularSemisimple k A})
    (fun _ ⟨_, _, _, hreg⟩ ↦ hreg) hspan
  obtain ⟨e, ⟨_, ⟨γ₀, hγ₀, rfl, hreg₀⟩, α, he, hrank⟩, htr_ne⟩ :=
    exists_mem_trace_mul_ne_zero_of_span_top hspanE
      (fun h0 ↦ hch_ne (PolarizedDualAdjointModule.ext h0))
  obtain ⟨γ, hγΓN, hr_eq, hpar, hχγ, _, heval⟩ :=
    exists_coset_shift_polarizedFrobEvalH1_ne_zero hΓN hγ₀ (hHN_ker hhHN) (hHN_le hhHN)
      he.commute htr_ne
  have he' : IsSpectralIdempotentOf (r₀ γ).mat.val e α := by rwa [hr_eq]
  have hreg' : IsSplitRegularSemisimple k (r₀ γ).mat.val := by rwa [hr_eq]
  exact ⟨γ, hγΓN, hpar, hχγ, α, e, he', hrank, ⟨hpar, hreg'⟩,
    ⟨hpar, e, he', hrank⟩, heval⟩

end AvoidanceTheorems

end CosetShiftAvoidance

end PolarizedAdequacyAndAvoidance

/-! ### Section 4: Number-Field Chebotarev Supply & Taylor--Wiles--Thorne Prime Sets $Q_N$ -/

section ChebotarevPrimeSets

section NumberFieldChebotarevSupply
/-- Only finitely many height-one primes of `𝓞 E` contain a nonzero natural number `m`. -/
theorem finite_heightOneSpectrum_natCast_mem (E : Type*) [Field E] [NumberField E]
    {m : ℕ} (hm : m ≠ 0) :
    {v : HeightOneSpectrum (𝓞 E) | (m : 𝓞 E) ∈ v.asIdeal}.Finite := by
  have hspan : Ideal.span {(m : 𝓞 E)} ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hm
  refine (Ideal.finite_factors hspan).subset fun v hv ↦ ?_
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]; exact hv
/-- Norm congruence `absNorm v ≡ 1 [MOD m]` when an arithmetic Frobenius above `v` fixes a
primitive `m`-th root of unity. -/
theorem absNorm_modEq_one_of_isArithFrobAt_fix_root {E M : Type*} [Field E] [NumberField E]
    [Field M] [Algebra E M] {m : ℕ} (hm0 : m ≠ 0) {ζ : M} (hζ : IsPrimitiveRoot ζ m)
    (v : HeightOneSpectrum (𝓞 E)) (hm : (m : 𝓞 E) ∉ v.asIdeal) (Q : Ideal (𝓞 M))
    [Q.LiesOver v.asIdeal] {σ : M ≃ₐ[E] M} (hσ : IsArithFrobAt (𝓞 E) σ Q)
    (hfix : σ ζ = ζ) :
    Ideal.absNorm v.asIdeal ≡ 1 [MOD m] ∧ m ∣ Ideal.absNorm v.asIdeal - 1 := by
  have hpow := hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one v hm Q
  rw [hfix] at hpow
  have hmod : Ideal.absNorm v.asIdeal ≡ 1 [MOD m] := by
    rw [hζ.eq_orderOf]
    exact (hζ.isOfFinOrder hm0).pow_eq_pow_iff_modEq.mp (by rw [pow_one]; exact hpow.symm)
  have hpos : 1 ≤ Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h0 ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
  exact ⟨hmod, (Nat.modEq_iff_dvd' hpos).mp hmod.symm⟩
/-- Chebotarev level-$\ell^N$ infinite prime supply over any finite Galois extension `M / E`
containing a primitive `ℓ ^ N`-th root of unity `ζ`. -/
theorem infinite_chebotarev_level_primes (E M : Type*) [Field E] [NumberField E] [Field M]
    [NumberField M] [Algebra E M] [IsGalois E M] {ℓ : ℕ} (hℓ : ℓ ≠ 0) (N : ℕ)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (ℓ ^ N)) (σ : M ≃ₐ[E] M) (hfix : σ ζ = ζ) :
    {v : HeightOneSpectrum (𝓞 E) |
      v ∈ frobeniusPrimeSet E M (ConjClasses.mk σ) ∧
      ((ℓ ^ N : ℕ) : 𝓞 E) ∉ v.asIdeal ∧ Ideal.absNorm v.asIdeal ≡ 1 [MOD ℓ ^ N] ∧
      ℓ ^ N ∣ Ideal.absNorm v.asIdeal - 1 ∧
      ∃ Q : v.asIdeal.primesOver (𝓞 M), IsArithFrobAt (𝓞 E) σ Q.1}.Infinite := by
  have hm0 : ℓ ^ N ≠ 0 := pow_ne_zero N hℓ
  have hinf : (frobeniusPrimeSet E M (ConjClasses.mk σ) \
      {v : HeightOneSpectrum (𝓞 E) | ((ℓ ^ N : ℕ) : 𝓞 E) ∈ v.asIdeal}).Infinite :=
    (infinite_frobeniusPrimeSet E M (ConjClasses.mk σ)).sdiff
      (finite_heightOneSpectrum_natCast_mem E hm0)
  refine hinf.mono fun v hv ↦ ?_; rcases hv with ⟨hvFrob, hvNotDiv⟩
  obtain ⟨Q, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hvFrob
  have : Q.1.LiesOver v.asIdeal := Q.2.2
  obtain ⟨hmod, hdvd⟩ :=
    absNorm_modEq_one_of_isArithFrobAt_fix_root hm0 hζ v hvNotDiv Q.1 hQ hfix
  exact ⟨hvFrob, hvNotDiv, hmod, hdvd, ⟨Q, hQ⟩⟩
/-- Chebotarev level-$\ell^N$ prime realization avoiding any finite bad set `S`. -/
theorem exists_chebotarev_level_prime (E M : Type*) [Field E] [NumberField E] [Field M]
    [NumberField M] [Algebra E M] [IsGalois E M] {ℓ : ℕ} (hℓ : ℓ ≠ 0) (N : ℕ)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (ℓ ^ N)) (σ : M ≃ₐ[E] M) (hfix : σ ζ = ζ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ v ∉ S, v ∈ frobeniusPrimeSet E M (ConjClasses.mk σ) ∧
      (∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 E) Q) ∧
      ((ℓ ^ N : ℕ) : 𝓞 E) ∉ v.asIdeal ∧ Ideal.absNorm v.asIdeal ≡ 1 [MOD ℓ ^ N] ∧
      ℓ ^ N ∣ Ideal.absNorm v.asIdeal - 1 ∧
      ∃ Q : v.asIdeal.primesOver (𝓞 M), IsArithFrobAt (𝓞 E) σ Q.1 := by
  obtain ⟨v, ⟨⟨hvFrob, hvNotDiv, hmod, hdvd, hQ⟩, hvNotS⟩⟩ :=
    ((infinite_chebotarev_level_primes E M hℓ N hζ σ hfix).sdiff S.finite_toSet).nonempty
  exact ⟨v, hvNotS, hvFrob, fun Q _ _ ↦ isUnramifiedAt_of_mem_frobeniusPrimeSet hvFrob Q,
    hvNotDiv, hmod, hdvd, hQ⟩
end NumberFieldChebotarevSupply

section PredicateSelmerAnnihilation

variable {k V : Type*} {Hloc HlocDual : V → Type*} {HglobDual : Type*} [Field k]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
  [AddCommGroup HglobDual] [Module k HglobDual]

/-- Predicate-preserving exact-cardinality dual Selmer annihilation. -/
theorem exists_prime_set_annihilating_dualSelmer_with_pred
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v)
    (F : LinearSelmerStructure k Hloc) (twLine : ∀ v : V, Submodule k (Hloc v))
    [FiniteDimensional k (selmerModule locDual (dualSelmerStructure B F))]
    (P : V → Prop)
    (hSupply : ∀ (S_avoid : Finset V) (ψ : HglobDual),
      ψ ∈ selmerModule locDual (dualSelmerStructure B F) → ψ ≠ 0 →
        ∃ q ∉ S_avoid, P q ∧ ∃ x ∈ twLine q, B q x (locDual q ψ) ≠ 0)
    (hfdLine : ∀ q : V, FiniteDimensional k (twLine q))
    (hLine : ∀ q : V, Module.finrank k (twLine q) ≤ 1) (S_bad : Finset V) :
    ∃ Q : Finset V, Disjoint Q S_bad ∧
      Q.card = Module.finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ q ∈ Q, P q) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q)) = ⊥ := by
  classical
  let D (Q₀ : Finset V) :=
    selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q₀))
  have hempty : ∀ Q₀ : Finset V, D Q₀ = ⊥ →
      ∃ Q_ext : Finset V, Disjoint Q_ext (S_bad ∪ Q₀) ∧
        Q_ext.card ≤ Module.finrank k (D Q₀) ∧ (∀ q ∈ Q_ext, P q) ∧
        D (Q_ext ∪ Q₀) = ⊥ :=
    fun Q₀ h ↦ ⟨∅, Finset.disjoint_empty_left _, Nat.zero_le _,
      fun _ hq ↦ False.elim (Finset.notMem_empty _ hq), by simpa [D] using h⟩
  have hind : ∀ (m : ℕ) (Q₀ : Finset V), Module.finrank k (D Q₀) ≤ m →
      ∃ Q_ext : Finset V, Disjoint Q_ext (S_bad ∪ Q₀) ∧
        Q_ext.card ≤ Module.finrank k (D Q₀) ∧ (∀ q ∈ Q_ext, P q) ∧
        D (Q_ext ∪ Q₀) = ⊥ := by
    intro m; induction m with
    | zero =>
      intro Q₀ hm
      have : FiniteDimensional k (D Q₀) :=
        finiteDimensional_dual_twAugmented B locDual twLine F Q₀
      exact hempty Q₀ (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hm))
    | succ m ih =>
      intro Q₀ hm
      by_cases hbot : D Q₀ = ⊥
      · exact hempty Q₀ hbot
      · obtain ⟨ψ, hψS₀, hψNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨q, hqAv, hqP, x, hxLine, hpair⟩ := hSupply (S_bad ∪ Q₀) ψ
          (dual_selmerModule_twAugmented_le B locDual F twLine Q₀ hψS₀) hψNe
        have hlt : Module.finrank k ↥(D (insert q Q₀)) < Module.finrank k ↥(D Q₀) :=
          finrank_dual_twAugmented_insert_lt_of_pairing_ne_zero B locDual twLine F
            hψS₀ hxLine hpair
        obtain ⟨Q', hDisj', hCard', hP', hBot'⟩ := ih (insert q Q₀) (by omega)
        have hqNotQ' : q ∉ Q' := fun hq' ↦ Finset.disjoint_left.mp hDisj' hq'
          (Finset.mem_union_right S_bad (Finset.mem_insert_self q Q₀))
        refine ⟨insert q Q', Finset.disjoint_insert_left.mpr
            ⟨hqAv, hDisj'.mono_right fun v hv ↦ (Finset.mem_union.mp hv).elim
              (Finset.mem_union_left _)
              (fun h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h))⟩,
          by rw [Finset.card_insert_of_notMem hqNotQ']; omega,
          fun v hv ↦ (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ hqP) (hP' v), ?_⟩
        rwa [show insert q Q' ∪ Q₀ = Q' ∪ insert q Q₀ by
          ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto]
  have hD0 : D ∅ = selmerModule locDual (dualSelmerStructure B F) := by
    dsimp only [D]; rw [twAugmentedSelmer_empty]
  obtain ⟨Q, hDisj, hCardLe, hP, hBot⟩ := hind (Module.finrank k ↥(D ∅)) ∅ le_rfl
  rw [Finset.union_empty] at hDisj hBot; rw [hD0] at hCardLe
  have hCardGe : Module.finrank k (selmerModule locDual (dualSelmerStructure B F)) ≤ Q.card := by
    by_contra hlt
    exact dual_selmer_ne_bot_of_card_lt_finrank B locDual twLine F
      (fun q _ ↦ hfdLine q) (fun q _ ↦ hLine q) (not_le.mp hlt) hBot
  exact ⟨Q, hDisj, le_antisymm hCardLe hCardGe, hP, hBot⟩

end PredicateSelmerAnnihilation

section TaylorWilesThornePrimeSets
variable {k : Type*} [Field k] {n : ℕ}
  {E M : Type*} [Field E] [NumberField E] [Field M] [Algebra E M]
variable (E M) in
/-- Level-$\ell^N$ Taylor--Wiles--Thorne prime for `(M, ζ, r₀)`: unramified in `M`,
`v ∤ ℓ ^ N`, `absNorm v ≡ 1 [MOD ℓ ^ N]`, Frobenius fixing `ζ` with simple eigenvalue. -/
@[expose] def IsTaylorWilesThornePrime (ζ : M) (ℓ N : ℕ)
    (r₀ : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k) (v : HeightOneSpectrum (𝓞 E)) : Prop :=
  (∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 E) Q) ∧
  ((ℓ ^ N : ℕ) : 𝓞 E) ∉ v.asIdeal ∧ Ideal.absNorm v.asIdeal ≡ 1 [MOD ℓ ^ N] ∧
  ∃ (Q : v.asIdeal.primesOver (𝓞 M)) (σ : M ≃ₐ[E] M) (α : k)
    (e : Matrix (Fin n) (Fin n) k),
    IsArithFrobAt (𝓞 E) σ Q.1 ∧ σ ζ = ζ ∧ IsPolarizedSimpleEigen k (r₀ σ) α ∧
      IsSpectralIdempotentOf (r₀ σ).mat.val e α ∧ IsRankOneTraceIdempotent e
variable (E M) in
/-- Level-$\ell^N$ split-regular Taylor--Wiles prime for `(M, ζ, r₀)`. -/
@[expose] def IsSplitRegularTaylorWilesPrime (ζ : M) (ℓ N : ℕ)
    (r₀ : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k) (v : HeightOneSpectrum (𝓞 E)) : Prop :=
  (∀ (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
    Algebra.IsUnramifiedAt (𝓞 E) Q) ∧
  ((ℓ ^ N : ℕ) : 𝓞 E) ∉ v.asIdeal ∧ Ideal.absNorm v.asIdeal ≡ 1 [MOD ℓ ^ N] ∧
  ∃ (Q : v.asIdeal.primesOver (𝓞 M)) (σ : M ≃ₐ[E] M),
    IsArithFrobAt (𝓞 E) σ Q.1 ∧ σ ζ = ζ ∧ IsPolarizedSplitRegular k (r₀ σ)
/-- Every split-regular Taylor--Wiles prime of positive rank is a Taylor--Wiles--Thorne prime. -/
theorem IsSplitRegularTaylorWilesPrime.isTaylorWilesThornePrime [Nonempty (Fin n)]
    {ζ : M} {ℓ N : ℕ} {r₀ : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k}
    {v : HeightOneSpectrum (𝓞 E)} (hv : IsSplitRegularTaylorWilesPrime E M ζ ℓ N r₀ v) :
    IsTaylorWilesThornePrime E M ζ ℓ N r₀ v := by
  obtain ⟨hur, hndvd, hmod, Q, σ, hFrob, hfix, hreg⟩ := hv
  obtain ⟨α, hsimp⟩ := hreg.exists_isPolarizedSimpleEigen
  obtain ⟨e, hspec, hrank⟩ := hsimp.2
  exact ⟨hur, hndvd, hmod, Q, σ, α, e, hFrob, hfix, hsimp, hspec, hrank⟩
/-- Full $\mathcal{G}_n$-conjugation invariance of `IsSplitRegularTaylorWilesPrime`. -/
theorem isSplitRegularTaylorWilesPrime_conjCHT_iff (C : CHTGroup (Fin n) k)
    {ζ : M} {ℓ N : ℕ} {r₀ : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k}
    {v : HeightOneSpectrum (𝓞 E)} :
    IsSplitRegularTaylorWilesPrime E M ζ ℓ N (conjCHT C r₀) v ↔
      IsSplitRegularTaylorWilesPrime E M ζ ℓ N r₀ v := by
  have hdir : ∀ (D : CHTGroup (Fin n) k) (r : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k),
      IsSplitRegularTaylorWilesPrime E M ζ ℓ N r v →
        IsSplitRegularTaylorWilesPrime E M ζ ℓ N (conjCHT D r) v := by
    rintro D r ⟨hur, hndvd, hmod, Q, σ, hFrob, hfix, hreg⟩
    exact ⟨hur, hndvd, hmod, Q, σ, hFrob, hfix,
      (isPolarizedSplitRegular_conjCHT_iff D (r σ)).mpr hreg⟩
  refine ⟨fun h ↦ ?_, hdir C r₀⟩
  have heq : conjCHT C⁻¹ (conjCHT C r₀) = r₀ :=
    MonoidHom.ext fun σ ↦ by simp [conjCHT_apply, mul_assoc]
  exact heq ▸ hdir C⁻¹ _ h
omit [NumberField E] in
/-- Level-`N` even cyclotomic-fixing subgroup `{σ ∈ Gal(M/E) | (r₀ σ).parity = false ∧
σ ζ = ζ}`. -/
@[expose] def levelEvenFixSubgroup (ζ : M) (r₀ : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k) :
    Subgroup (M ≃ₐ[E] M) where
  carrier := {σ | (r₀ σ).parity = false ∧ σ ζ = ζ}
  one_mem' := ⟨by rw [map_one]; rfl, rfl⟩
  mul_mem' {σ₁ σ₂} h₁ h₂ := ⟨by rw [map_mul, CHTGroup.mul_parity, h₁.1, h₂.1]; rfl,
    by change σ₁ (σ₂ ζ) = ζ; rw [h₂.2, h₁.2]⟩
  inv_mem' {σ} h := ⟨by rw [map_inv, CHTGroup.inv_parity, h.1], by
    calc σ⁻¹ ζ = σ⁻¹ (σ ζ) := by rw [h.2]
      _ = ζ := σ.symm_apply_apply ζ⟩
omit [NumberField E] in
/-- Membership in `levelEvenFixSubgroup ζ r₀`. -/
@[simp] theorem mem_levelEvenFixSubgroup_iff {ζ : M}
    {r₀ : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k} {σ : M ≃ₐ[E] M} :
    σ ∈ levelEvenFixSubgroup ζ r₀ ↔ (r₀ σ).parity = false ∧ σ ζ = ζ := Iff.rfl

/-- Sharpness lower bound: `< finrank k L` linear functionals cannot annihilate `L`. -/
theorem inf_ker_ne_bot_of_card_lt_finrank {V ι : Type*} [AddCommGroup V] [Module k V]
    (L : Submodule k V) [FiniteDimensional k L] (f : ι → (V →ₗ[k] k))
    {Q : Finset ι} (hcard : Q.card < Module.finrank k L) :
    L ⊓ ⨅ v ∈ Q, LinearMap.ker (f v) ≠ ⊥ := by
  classical
  have hstep : ∀ (W : Submodule k V) [FiniteDimensional k W] (g : V →ₗ[k] k),
      Module.finrank k W ≤ Module.finrank k ↥(W ⊓ LinearMap.ker g) + 1 := fun W _ g ↦ by
    let g' : W →ₗ[k] k := g.comp W.subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker g'
    have hrange : Module.finrank k (LinearMap.range g') ≤ 1 :=
      (Submodule.finrank_le _).trans_eq (CommSemiring.finrank_self k)
    have hker : (LinearMap.ker g').map W.subtype = W ⊓ LinearMap.ker g := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mem_inf, g']
      exact ⟨fun ⟨⟨_, hW⟩, hg, h⟩ ↦ h ▸ ⟨hW, hg⟩,
        fun ⟨hW, hg⟩ ↦ ⟨⟨x, hW⟩, hg, rfl⟩⟩
    have hdim : Module.finrank k (LinearMap.ker g') =
        Module.finrank k ↥(W ⊓ LinearMap.ker g) := by
      rw [← hker, Submodule.finrank_map_subtype_eq]
    omega
  have hle : ∀ S : Finset ι, Module.finrank k L ≤
      Module.finrank k ↥(L ⊓ ⨅ v ∈ S, LinearMap.ker (f v)) + S.card := by
    intro S; induction S using Finset.induction with
    | empty =>
      rw [show (⨅ v ∈ (∅ : Finset ι), LinearMap.ker (f v)) = ⊤ from by simp,
        inf_top_eq, Finset.card_empty, add_zero]
    | @insert q S hqNot ih =>
      have : FiniteDimensional k ↥(L ⊓ ⨅ v ∈ S, LinearMap.ker (f v)) :=
        Submodule.finiteDimensional_of_le inf_le_left
      have h1 := hstep (L ⊓ ⨅ v ∈ S, LinearMap.ker (f v)) (f q)
      have heq : L ⊓ ⨅ v ∈ insert q S, LinearMap.ker (f v) =
          (L ⊓ ⨅ v ∈ S, LinearMap.ker (f v)) ⊓ LinearMap.ker (f q) := by
        rw [Finset.iInf_insert]; ac_rfl
      rw [heq, Finset.card_insert_of_notMem hqNot]; omega
  intro hbot; have h0 := hle Q; rw [hbot, finrank_bot, zero_add] at h0; omega

section GaloisPrimeSelection

variable [hM : NumberField M] [hGal : IsGalois E M]
  {ℓ : ℕ} (hℓ : ℓ ≠ 0) (N : ℕ) {ζ : M} (hζ : IsPrimitiveRoot ζ (ℓ ^ N))
  (r₀ : (M ≃ₐ[E] M) →* CHTGroup (Fin n) k) (χ : (M ≃ₐ[E] M) →* kˣ)
  (hχ_fix : ∀ σ : M ≃ₐ[E] M, σ ζ = ζ → χ σ = 1)
  (HN : Subgroup (M ≃ₐ[E] M)) [hHN_norm : HN.Normal]
  (hHN_ker : HN ≤ r₀.ker ⊓ χ.ker) (hHN_fix : ∀ σ ∈ HN, σ ζ = ζ)
  [instAct : DistribMulAction ((M ≃ₐ[E] M) ⧸ HN) (PolarizedDualAdjointModule r₀ χ)]
  [instComm : SMulCommClass ((M ≃ₐ[E] M) ⧸ HN) k (PolarizedDualAdjointModule r₀ χ)]
  (hquot : ∀ (g : M ≃ₐ[E] M) (X : PolarizedDualAdjointModule r₀ χ),
    (QuotientGroup.mk (s := HN) g) • X = g • X)
  [instSub : Subsingleton
    (FirstCohomology ((M ≃ₐ[E] M) ⧸ HN) (PolarizedDualAdjointModule r₀ χ))]

omit hM hGal hℓ hζ hχ_fix HN hHN_norm hHN_ker hHN_fix instAct instComm hquot instSub in
/-- A functional `fv : H¹(Gal(M/E), ad(r₀)(χ)) →ₗ[k] k` arises as a local Frobenius spectral
evaluation at `v` if it equals `polarizedFrobEvalH1` at some arithmetic Frobenius fixing `ζ`
with a rank-one trace-`1` spectral projector. -/
@[expose] def IsPolarizedFrobEvalAt (v : HeightOneSpectrum (𝓞 E))
    (fv : FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ) →ₗ[k] k) :
    Prop :=
  ∃ (Q : v.asIdeal.primesOver (𝓞 M)) (σ : M ≃ₐ[E] M) (hpar : (r₀ σ).parity = false)
    (hχσ : χ σ = 1) (α : k) (e : Matrix (Fin n) (Fin n) k)
    (he : IsSpectralIdempotentOf (r₀ σ).mat.val e α),
    IsArithFrobAt (𝓞 E) σ Q.1 ∧ σ ζ = ζ ∧ IsRankOneTraceIdempotent e ∧
      fv = polarizedFrobEvalH1 r₀ χ σ hpar hχσ e he.commute

include hM hGal hℓ hζ hχ_fix HN hHN_norm hHN_ker hHN_fix instAct instComm hquot instSub

private lemma exists_chebotarev_subspace_step
    (hspan : Submodule.span k
      {e : Matrix (Fin n) (Fin n) k | ∃ σ ∈ levelEvenFixSubgroup ζ r₀, ∃ α : k,
        IsSpectralIdempotentOf (r₀ σ).mat.val e α ∧ IsRankOneTraceIdempotent e} = ⊤)
    (S_avoid : Finset (HeightOneSpectrum (𝓞 E)))
    {ξ : FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ)} (hξ : ξ ≠ 0) :
    ∃ v ∉ S_avoid, IsTaylorWilesThornePrime E M ζ ℓ N r₀ v ∧
      ∃ (Q : v.asIdeal.primesOver (𝓞 M)) (σ : M ≃ₐ[E] M) (hpar : (r₀ σ).parity = false)
        (hχσ : χ σ = 1) (α : k) (e : Matrix (Fin n) (Fin n) k)
        (he : IsSpectralIdempotentOf (r₀ σ).mat.val e α),
        IsArithFrobAt (𝓞 E) σ Q.1 ∧ σ ζ = ζ ∧ IsRankOneTraceIdempotent e ∧
          polarizedFrobEvalH1 r₀ χ σ hpar hχσ e he.commute ξ ≠ 0 := by
  have hΓN : levelEvenFixSubgroup ζ r₀ ≤ evenSubgroup r₀ ⊓ χ.ker := fun σ hσ ↦
    ⟨mem_evenSubgroup_iff.mpr hσ.1, hχ_fix σ hσ.2⟩
  have hHN_le : HN ≤ levelEvenFixSubgroup ζ r₀ := fun σ hσ ↦
    ⟨by rw [(hHN_ker hσ).1]; rfl, hHN_fix σ hσ⟩
  obtain ⟨σ, hσΓN, hpar, hχσ, α, e, he, hrank, hsimp, heval⟩ :=
    exists_polarized_frob_simpleEigen_eval_ne_zero HN hHN_ker (levelEvenFixSubgroup ζ r₀)
      hΓN hHN_le hquot hspan hξ
  obtain ⟨v, hvS, _, hur, hndvd, hmod, _, ⟨Q, hQ⟩⟩ :=
    exists_chebotarev_level_prime E M hℓ N hζ σ hσΓN.2 S_avoid
  exact ⟨v, hvS, ⟨hur, hndvd, hmod, Q, σ, α, e, hQ, hσΓN.2, hsimp, he, hrank⟩,
    Q, σ, hpar, hχσ, α, e, he, hQ, hσΓN.2, hrank, heval⟩

/-- Master Theorem A (Self-Contained Dual Subspace Killing): produces `Q_N` disjoint from `S_bad`
of exact cardinality `finrank k L_dual`, consisting of level-$\ell^N$ Taylor--Wiles--Thorne primes
whose local Frobenius spectral functionals completely annihilate `L_dual`. -/
theorem exists_taylorWilesThorne_primes_killing_dual_subspace
    (hspan : Submodule.span k
      {e : Matrix (Fin n) (Fin n) k | ∃ σ ∈ levelEvenFixSubgroup ζ r₀, ∃ α : k,
        IsSpectralIdempotentOf (r₀ σ).mat.val e α ∧ IsRankOneTraceIdempotent e} = ⊤)
    (L_dual : Submodule k (FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ)))
    [FiniteDimensional k L_dual] (S_bad : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ (Q_N : Finset (HeightOneSpectrum (𝓞 E)))
      (f : HeightOneSpectrum (𝓞 E) →
        (FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ) →ₗ[k] k)),
      Disjoint Q_N S_bad ∧ Q_N.card = Module.finrank k L_dual ∧
      (∀ v ∈ Q_N, IsTaylorWilesThornePrime E M ζ ℓ N r₀ v) ∧
      (∀ v ∈ Q_N, IsPolarizedFrobEvalAt (ζ := ζ) r₀ χ v (f v)) ∧
      L_dual ⊓ ⨅ v ∈ Q_N, LinearMap.ker (f v) = ⊥ := by
  classical
  let Goal (S_av : Finset (HeightOneSpectrum (𝓞 E)))
      (W : Submodule k (FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ))) :=
    ∃ (Q_N : Finset (HeightOneSpectrum (𝓞 E))) (f : HeightOneSpectrum (𝓞 E) →
        (FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ) →ₗ[k] k)),
      Disjoint Q_N S_av ∧ Q_N.card ≤ Module.finrank k W ∧
      (∀ v ∈ Q_N, IsTaylorWilesThornePrime E M ζ ℓ N r₀ v) ∧
      (∀ v ∈ Q_N, IsPolarizedFrobEvalAt (ζ := ζ) r₀ χ v (f v)) ∧
      W ⊓ ⨅ v ∈ Q_N, LinearMap.ker (f v) = ⊥
  have hempty : ∀ S_av W, W = ⊥ → Goal S_av W := fun _ _ h ↦
    ⟨∅, fun _ ↦ 0, Finset.disjoint_empty_left _, Nat.zero_le _,
      fun _ hv ↦ False.elim (Finset.notMem_empty _ hv),
      fun _ hv ↦ False.elim (Finset.notMem_empty _ hv), by simp [h]⟩
  have hind : ∀ (m : ℕ) S_av
      (W : Submodule k (FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ)))
      [FiniteDimensional k W], Module.finrank k W ≤ m → Goal S_av W := by
    intro m; induction m with
    | zero => intro S_av W _ hm
              exact hempty S_av W (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hm))
    | succ m ih =>
      intro S_av W _ hm; by_cases hbot : W = ⊥
      · exact hempty S_av W hbot
      · obtain ⟨ξ, hξW, hξNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨v₀, hv₀S, hv₀TW, Q₀, σ₀, hpar₀, hχ₀, α₀, e₀, he₀, hFrob₀,
            hfix₀, hrank₀, heval₀⟩ :=
          exists_chebotarev_subspace_step hℓ N hζ r₀ χ hχ_fix HN hHN_ker hHN_fix hquot
            hspan S_av hξNe
        let f₀ := polarizedFrobEvalH1 r₀ χ σ₀ hpar₀ hχ₀ e₀ he₀.commute
        have : FiniteDimensional k ↥(W ⊓ LinearMap.ker f₀) :=
          Submodule.finiteDimensional_of_le inf_le_left
        have hlt : Module.finrank k ↥(W ⊓ LinearMap.ker f₀) < Module.finrank k W :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge inf_le_left fun hle ↦
            heval₀ (LinearMap.mem_ker.mp (hle hξW).2))
        obtain ⟨Q', f', hDisj', hCard', hTW', hVal', hBot'⟩ :=
          ih (insert v₀ S_av) (W ⊓ LinearMap.ker f₀) (by omega)
        have hv₀NotQ' : v₀ ∉ Q' := fun hmem ↦
          Finset.disjoint_left.mp hDisj' hmem (Finset.mem_insert_self v₀ S_av)
        let f := fun v ↦ if v = v₀ then f₀ else f' v
        refine ⟨insert v₀ Q', f, Finset.disjoint_insert_left.mpr
            ⟨hv₀S, hDisj'.mono_right (Finset.subset_insert v₀ S_av)⟩,
          by rw [Finset.card_insert_of_notMem hv₀NotQ']; omega,
          fun v hv ↦ (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ hv₀TW) (hTW' v), ?_, ?_⟩
        · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact ⟨Q₀, σ₀, hpar₀, hχ₀, α₀, e₀, he₀, hFrob₀, hfix₀, hrank₀,
              by simp only [f, ↓reduceIte]; rfl⟩
          · have hne : v ≠ v₀ := fun heq ↦ hv₀NotQ' (heq ▸ hv')
            simpa [f, hne] using hVal' v hv'
        · have hiInf : (⨅ v ∈ Q', LinearMap.ker (f v)) = ⨅ v ∈ Q', LinearMap.ker (f' v) :=
            iInf_congr fun v ↦ iInf_congr fun hv ↦ by
              have hne : v ≠ v₀ := fun heq ↦ hv₀NotQ' (heq ▸ hv); simp [f, hne]
          rw [Finset.iInf_insert, hiInf, show f v₀ = f₀ by simp [f], ← inf_assoc]; exact hBot'
  obtain ⟨Q_N, f, hDisj, hCardLe, hTW, hVal, hBot⟩ := hind _ S_bad L_dual (le_refl _)
  have hCardGe : Module.finrank k L_dual ≤ Q_N.card := by
    by_contra hlt; exact inf_ker_ne_bot_of_card_lt_finrank L_dual f (not_le.mp hlt) hBot
  exact ⟨Q_N, f, hDisj, le_antisymm hCardLe hCardGe, hTW, hVal, hBot⟩

section DualSelmerApplications

variable {Hloc HlocDual : HeightOneSpectrum (𝓞 E) → Type*}
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
  (B : ∀ v : HeightOneSpectrum (𝓞 E), Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
  (locDual : ∀ v : HeightOneSpectrum (𝓞 E),
    FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ) →ₗ[k] HlocDual v)
  (F : LinearSelmerStructure k Hloc)
  (twLine : ∀ v : HeightOneSpectrum (𝓞 E), Submodule k (Hloc v))
  [hfdDual : FiniteDimensional k (selmerModule locDual (dualSelmerStructure B F))]
  (hfdLine : ∀ v : HeightOneSpectrum (𝓞 E), FiniteDimensional k (twLine v))
  (hLine : ∀ v : HeightOneSpectrum (𝓞 E), Module.finrank k (twLine v) ≤ 1)
  (S_bad : Finset (HeightOneSpectrum (𝓞 E)))

omit hM hGal hℓ hζ hχ_fix HN hHN_norm hHN_ker hHN_fix instAct instComm hquot instSub
  hfdDual hfdLine hLine in
/-- Compatibility of local Taylor--Wiles lines `twLine v` with `polarizedFrobEvalH1` at places
satisfying a predicate `P`. -/
@[expose] def LocalFrobDetectsTWLine (P : HeightOneSpectrum (𝓞 E) → Prop) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 E)) (Q : v.asIdeal.primesOver (𝓞 M)) (σ : M ≃ₐ[E] M)
    (hpar : (r₀ σ).parity = false) (hχσ : χ σ = 1) (α : k)
    (e : Matrix (Fin n) (Fin n) k) (he : IsSpectralIdempotentOf (r₀ σ).mat.val e α)
    (ψ : FirstCohomology (M ≃ₐ[E] M) (PolarizedDualAdjointModule r₀ χ)),
    v ∉ S_bad → P v → IsArithFrobAt (𝓞 E) σ Q.1 → σ ζ = ζ →
    IsRankOneTraceIdempotent e → ψ ∈ selmerModule locDual (dualSelmerStructure B F) →
    polarizedFrobEvalH1 r₀ χ σ hpar hχσ e he.commute ψ ≠ 0 →
    ∃ x ∈ twLine v, B v x (locDual v ψ) ≠ 0

include hfdDual hfdLine hLine

/-- Master Theorem B (Dual Polarized Selmer Annihilation by Taylor--Wiles--Thorne Primes):
produces `Q_N` disjoint from `S_bad` of exact cardinality `finrank k H¹_{L*}`, consisting of
level-$\ell^N$ Taylor--Wiles--Thorne primes and killing the dual Selmer group. -/
theorem exists_taylorWilesThorne_prime_set_dualSelmer
    (hspan : Submodule.span k
      {e : Matrix (Fin n) (Fin n) k | ∃ σ ∈ levelEvenFixSubgroup ζ r₀, ∃ α : k,
        IsSpectralIdempotentOf (r₀ σ).mat.val e α ∧ IsRankOneTraceIdempotent e} = ⊤)
    (hCompat : LocalFrobDetectsTWLine (ζ := ζ) r₀ χ B locDual F twLine S_bad
      (IsTaylorWilesThornePrime E M ζ ℓ N r₀)) :
    ∃ Q_N : Finset (HeightOneSpectrum (𝓞 E)), Disjoint Q_N S_bad ∧
      Q_N.card = Module.finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ v ∈ Q_N, IsTaylorWilesThornePrime E M ζ ℓ N r₀ v) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q_N)) = ⊥ := by
  classical
  refine exists_prime_set_annihilating_dualSelmer_with_pred B locDual F twLine
    (IsTaylorWilesThornePrime E M ζ ℓ N r₀) (fun S_av ψ hψS hψNe ↦ ?_) hfdLine hLine S_bad
  obtain ⟨v, hvNot, hvTW, Q, σ, hpar, hχσ, α, e, he, hFrob, hfix, hrank, heval⟩ :=
    exists_chebotarev_subspace_step hℓ N hζ r₀ χ hχ_fix HN hHN_ker hHN_fix hquot hspan
      (S_av ∪ S_bad) hψNe
  exact ⟨v, fun h ↦ hvNot (Finset.mem_union_left S_bad h), hvTW,
    hCompat v Q σ hpar hχσ α e he ψ (fun h ↦ hvNot (Finset.mem_union_right S_av h))
      hvTW hFrob hfix hrank hψS heval⟩
/-- Balanced Greenberg--Wiles tangent rank corollary for polarized Taylor--Wiles--Thorne sets. -/
theorem exists_taylorWilesThorne_prime_set_balanced_tangent
    {Hglob : Type*} [AddCommGroup Hglob] [Module k Hglob]
    (loc : ∀ v : HeightOneSpectrum (𝓞 E), Hglob →ₗ[k] Hloc v)
    (hspan : Submodule.span k
      {e : Matrix (Fin n) (Fin n) k | ∃ σ ∈ levelEvenFixSubgroup ζ r₀, ∃ α : k,
        IsSpectralIdempotentOf (r₀ σ).mat.val e α ∧ IsRankOneTraceIdempotent e} = ⊤)
    (hCompat : LocalFrobDetectsTWLine (ζ := ζ) r₀ χ B locDual F twLine S_bad
      (IsTaylorWilesThornePrime E M ζ ℓ N r₀))
    (hGW : ∀ Q : Finset (HeightOneSpectrum (𝓞 E)), Disjoint Q S_bad →
      (∀ v ∈ Q, IsTaylorWilesThornePrime E M ζ ℓ N r₀ v) →
      Module.finrank k (selmerModule loc (twAugmentedSelmer F twLine Q)) +
        Module.finrank k (selmerModule locDual (dualSelmerStructure B F)) =
      Module.finrank k (selmerModule loc F) +
        Module.finrank k
          (selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q))) +
        Q.card) :
    ∃ Q_N : Finset (HeightOneSpectrum (𝓞 E)), Disjoint Q_N S_bad ∧
      Q_N.card = Module.finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ v ∈ Q_N, IsTaylorWilesThornePrime E M ζ ℓ N r₀ v) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q_N)) = ⊥ ∧
      Module.finrank k (selmerModule loc (twAugmentedSelmer F twLine Q_N)) =
        Module.finrank k (selmerModule loc F) := by
  obtain ⟨Q_N, hDisj, hCard, hTW, hBot⟩ :=
    exists_taylorWilesThorne_prime_set_dualSelmer hℓ N hζ r₀ χ hχ_fix HN hHN_ker hHN_fix
      hquot B locDual F twLine hfdLine hLine S_bad hspan hCompat
  exact ⟨Q_N, hDisj, hCard, hTW, hBot,
    finrank_selmer_twAugmented_eq_of_card_eq_dual_finrank B loc locDual F twLine
      (hGW Q_N hDisj hTW) hCard hBot⟩
/-- Distinct-eigenvalue / split-regular Taylor--Wiles prime set existence theorem. -/
theorem exists_splitRegular_taylorWiles_prime_set_dualSelmer
    (hspan : Submodule.span k
      {A : Matrix (Fin n) (Fin n) k | ∃ σ ∈ levelEvenFixSubgroup ζ r₀,
        A = (r₀ σ).mat.val ∧ IsSplitRegularSemisimple k A} = ⊤)
    (hCompat : LocalFrobDetectsTWLine (ζ := ζ) r₀ χ B locDual F twLine S_bad
      (IsSplitRegularTaylorWilesPrime E M ζ ℓ N r₀)) :
    ∃ Q_N : Finset (HeightOneSpectrum (𝓞 E)), Disjoint Q_N S_bad ∧
      Q_N.card = Module.finrank k (selmerModule locDual (dualSelmerStructure B F)) ∧
      (∀ v ∈ Q_N, IsSplitRegularTaylorWilesPrime E M ζ ℓ N r₀ v) ∧
      selmerModule locDual (dualSelmerStructure B (twAugmentedSelmer F twLine Q_N)) = ⊥ := by
  classical
  have hΓN : levelEvenFixSubgroup ζ r₀ ≤ evenSubgroup r₀ ⊓ χ.ker := fun σ hσ ↦
    ⟨mem_evenSubgroup_iff.mpr hσ.1, hχ_fix σ hσ.2⟩
  have hHN_le : HN ≤ levelEvenFixSubgroup ζ r₀ := fun σ hσ ↦
    ⟨by rw [(hHN_ker hσ).1]; rfl, hHN_fix σ hσ⟩
  refine exists_prime_set_annihilating_dualSelmer_with_pred B locDual F twLine
    (IsSplitRegularTaylorWilesPrime E M ζ ℓ N r₀) (fun S_av ψ hψS hψNe ↦ ?_)
    hfdLine hLine S_bad
  obtain ⟨σ, hσΓN, hpar, hχσ, α, e, he, hrank, hreg, _, heval⟩ :=
    exists_polarized_frob_splitRegular_eval_ne_zero HN hHN_ker (levelEvenFixSubgroup ζ r₀)
      hΓN hHN_le hquot hspan hψNe
  obtain ⟨v, hvNot, _, hur, hndvd, hmod, _, ⟨Q, hQ⟩⟩ :=
    exists_chebotarev_level_prime E M hℓ N hζ σ hσΓN.2 (S_av ∪ S_bad)
  have hvSR : IsSplitRegularTaylorWilesPrime E M ζ ℓ N r₀ v :=
    ⟨hur, hndvd, hmod, Q, σ, hQ, hσΓN.2, hreg⟩
  exact ⟨v, fun h ↦ hvNot (Finset.mem_union_left S_bad h), hvSR,
    hCompat v Q σ hpar hχσ α e he ψ (fun h ↦ hvNot (Finset.mem_union_right S_av h))
      hvSR hQ hσΓN.2 hrank hψS heval⟩

end DualSelmerApplications
end GaloisPrimeSelection

/-- Uniform-cardinality pairwise-disjoint tower `(Q_N)_{N : ℕ}` of Taylor--Wiles--Thorne sets. -/
theorem exists_taylorWilesThorne_prime_tower {V : Type*} (q : ℕ)
    (P : ℕ → Finset V → Prop) (S_bad : Finset V)
    (hstep : ∀ (N : ℕ) (S_av : Finset V),
      ∃ Q : Finset V, Disjoint Q S_av ∧ Q.card = q ∧ P N Q) :
    ∃ Q : ℕ → Finset V, (∀ N, Disjoint (Q N) S_bad) ∧ (∀ N, (Q N).card = q) ∧
      (∀ N, P N (Q N)) ∧ Pairwise fun N₁ N₂ ↦ Disjoint (Q N₁) (Q N₂) := by
  classical
  let step : ℕ → Finset V → Finset V := fun N S_av ↦ Classical.choose (hstep N S_av)
  let acc : ℕ → Finset V × Finset V := Nat.rec (step 0 S_bad, S_bad ∪ step 0 S_bad)
    fun N ih ↦ (step (N + 1) ih.2, ih.2 ∪ step (N + 1) ih.2)
  have hS_sub : ∀ N, S_bad ⊆ (acc N).2 := fun N ↦ by
    induction N with | zero => exact Finset.subset_union_left
                     | succ _ ih => exact ih.trans Finset.subset_union_left
  have hmono : ∀ {a b : ℕ}, a ≤ b → (acc a).2 ⊆ (acc b).2 := fun hab ↦ by
    induction hab with | refl => exact Finset.Subset.refl _
                       | @step _ _ ih => exact ih.trans Finset.subset_union_left
  have hspec : ∀ N,
      Disjoint (acc N).1 S_bad ∧ (acc N).1.card = q ∧ P N (acc N).1 := fun N ↦ by
    cases N with
    | zero => exact Classical.choose_spec (hstep 0 S_bad)
    | succ N =>
      obtain ⟨hd, hc, hp⟩ := Classical.choose_spec (hstep (N + 1) (acc N).2)
      exact ⟨hd.mono_right (hS_sub N), hc, hp⟩
  have hdisj : ∀ {a b : ℕ}, a < b → Disjoint (acc b).1 (acc a).1 := fun {a b} hab ↦ by
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a hab)
    | succ b =>
      have hQa : (acc a).1 ⊆ (acc a).2 := by cases a <;> exact Finset.subset_union_right
      exact (Classical.choose_spec (hstep (b + 1) (acc b).2)).1.mono_right
        (hQa.trans (hmono (Nat.lt_succ_iff.mp hab)))
  exact ⟨fun N ↦ (acc N).1, fun N ↦ (hspec N).1, fun N ↦ (hspec N).2.1,
    fun N ↦ (hspec N).2.2,
    fun _ _ hne ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ (hdisj h).symm) hdisj⟩

end TaylorWilesThornePrimeSets
end ChebotarevPrimeSets

/-! ### Section 5: Closed Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

attribute [local instance] NumberTheory.ModularityLifting.ThorneAdequacy.fact_prime_five

/-- Every matrix in `dihedralEightSubgroup k` is orthogonal, hence fixed by `glInvTranspose`. -/
theorem glInvTranspose_dihedralEightGL (k : Type*) [Field k] (b u v : Bool) :
    glInvTranspose (Fin 2) k (dihedralEightGL k b u v) = dihedralEightGL k b u v := by
  apply Units.ext; rw [val_glInvTranspose]; ext i j
  cases b <;> fin_cases i <;> fin_cases j <;> rfl
/-- Polarized lift `dihedralEightSubgroup k × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) k` of
Thorne's adequate dihedral group `D_8 ≤ GL_2(k)`. -/
@[expose] def dihedralEightPolarizedRep (k : Type*) [Field k] :
    dihedralEightSubgroup k × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) k where
  toFun p := CHTGroup.ofGL p.1.1 * zmodTwoJRep (Fin 2) k p.2
  map_one' := by simp
  map_mul' p₁ p₂ := by
    have horth : glInvTranspose (Fin 2) k p₂.1.1 = p₂.1.1 := by
      obtain ⟨⟨b, u, v⟩, hEq⟩ := p₂.1.2
      rw [← hEq]; exact glInvTranspose_dihedralEightGL k b u v
    have hcomm : zmodTwoJRep (Fin 2) k p₁.2 * CHTGroup.ofGL p₂.1.1 =
        CHTGroup.ofGL p₂.1.1 * zmodTwoJRep (Fin 2) k p₁.2 := by
      rw [zmodTwoJRep_apply]; split_ifs
      · rw [one_mul, mul_one]
      · exact CHTGroup.ext (by simp [horth]) (by simp) rfl
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_assoc]
    rw [← mul_assoc (CHTGroup.ofGL p₂.1.1), ← hcomm, mul_assoc]
/-- The even restriction of `dihedralEightPolarizedRep k` has image `dihedralEightSubgroup k`. -/
theorem evenRep_range_dihedralEightPolarizedRep (k : Type*) [Field k] :
    (evenRep (dihedralEightPolarizedRep k)).range = dihedralEightSubgroup k := by
  ext g; simp only [MonoidHom.mem_range]; constructor
  · rintro ⟨⟨⟨h, ε⟩, hpar⟩, rfl⟩
    have hε : ε = 1 := by
      have hcases : Multiplicative.toAdd ε = 0 ∨ Multiplicative.toAdd ε = 1 := by
        generalize Multiplicative.toAdd ε = a; fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hcases with h0 | h1
      · exact Multiplicative.toAdd.injective h0
      · exfalso; have hε1 : ε = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
        have hp : (dihedralEightPolarizedRep k (h, ε)).parity = true := by
          change (CHTGroup.ofGL h.1 * zmodTwoJRep (Fin 2) k ε).parity = true
          rw [hε1, zmodTwoJRep_ofAdd_one]; rfl
        exact Bool.noConfusion (hp.symm.trans (mem_evenSubgroup_iff.mp hpar))
    have hmat : evenRep (dihedralEightPolarizedRep k) ⟨(h, ε), hpar⟩ = h.1 := by
      rw [evenRep_apply]; change (CHTGroup.ofGL h.1 * zmodTwoJRep (Fin 2) k ε).mat = h.1
      rw [hε, map_one, mul_one, CHTGroup.ofGL_mat]
    exact hmat ▸ h.2
  · intro hg
    refine ⟨⟨(⟨g, hg⟩, 1), by
      rw [mem_evenSubgroup_iff]; change (CHTGroup.ofGL g * zmodTwoJRep (Fin 2) k 1).parity = false
      rw [map_one, mul_one, CHTGroup.ofGL_parity]⟩, ?_⟩
    rw [evenRep_apply]; change (CHTGroup.ofGL g * zmodTwoJRep (Fin 2) k 1).mat = g
    rw [map_one, mul_one, CHTGroup.ofGL_mat]
/-- Closed realization #1: `dihedralEightPolarizedRep (ZMod 5)` has adequate even image, trivial
polarized centralizer, Schlessinger `(H_4)`, and a split-regular reflection with simple eigenvalue
`1`. -/
theorem ground_dihedralEight_adequacy_and_splitRegular_zmodFive :
    let gRefl : dihedralEightSubgroup (ZMod 5) :=
      ⟨NumberTheory.ModularityLifting.ThorneAdequacy.reflGL (ZMod 5),
        reflGL_mem_dihedralEightSubgroup (ZMod 5)⟩
    IsThorneAdequate (ZMod 5) (evenRep (dihedralEightPolarizedRep (ZMod 5))).range ∧
      PolarizedCentralizerTrivial (dihedralEightPolarizedRep (ZMod 5)) ∧
      TauCeti.Deformation.SatisfiesH4
        (polarizedDeformationFunctor (Λ := ZMod 5) (dihedralEightPolarizedRep (ZMod 5))
          (CHTGroup.multiplier.comp (dihedralEightPolarizedRep (ZMod 5)))) ∧
      IsPolarizedSplitRegular (ZMod 5) (dihedralEightPolarizedRep (ZMod 5) (gRefl, 1)) ∧
      IsPolarizedSimpleEigen (ZMod 5) (dihedralEightPolarizedRep (ZMod 5) (gRefl, 1)) 1 := by
  intro gRefl
  have hadeq : IsThorneAdequate (ZMod 5) (evenRep (dihedralEightPolarizedRep (ZMod 5))).range := by
    rw [evenRep_range_dihedralEightPolarizedRep]; exact isThorneAdequate_dihedralEight_zmod_five
  have hodd : ∃ γ₀, (dihedralEightPolarizedRep (ZMod 5) γ₀).parity = true :=
    ⟨(1, Multiplicative.ofAdd 1), by
      change (CHTGroup.ofGL (1 : GeneralLinearGroup (Fin 2) (ZMod 5)) *
        zmodTwoJRep (Fin 2) (ZMod 5) (Multiplicative.ofAdd 1)).parity = true
      rw [zmodTwoJRep_ofAdd_one]; rfl⟩
  have hmat : (dihedralEightPolarizedRep (ZMod 5) (gRefl, 1)).mat.val =
      Matrix.diagonal (![(1 : ZMod 5), -1]) := by
    change (CHTGroup.ofGL gRefl.1 * zmodTwoJRep (Fin 2) (ZMod 5) 1).mat.val = _
    rw [map_one, mul_one, CHTGroup.ofGL_mat]; decide
  have hpar : (dihedralEightPolarizedRep (ZMod 5) (gRefl, 1)).parity = false := by
    change (CHTGroup.ofGL gRefl.1 * zmodTwoJRep (Fin 2) (ZMod 5) 1).parity = false
    rw [map_one, mul_one, CHTGroup.ofGL_parity]
  have hinj : Function.Injective (![(1 : ZMod 5), -1] : Fin 2 → ZMod 5) := by decide
  refine ⟨hadeq, polarizedCentralizerTrivial_of_isThorneAdequate_evenRep (by decide) hadeq hodd,
    satisfiesH4_polarizedDeformationFunctor_of_isThorneAdequate_evenRep (by decide) _ hadeq,
    ⟨hpar, hmat ▸ isSplitRegularSemisimple_diagonal_of_injective hinj⟩, hpar, ?_⟩
  simpa using hasSimpleEigenvalue_of_splitRegular_eq (P := 1) hinj (by rw [hmat]; simp) 0
/-- Closed realization #2: unconditional level-$5^N$ Chebotarev primes over `ℚ` avoiding `S`. -/
theorem ground_chebotarev_level_prime_cyclotomic_five (N : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∃ v ∉ S, ((5 ^ N : ℕ) : 𝓞 ℚ) ∉ v.asIdeal ∧
      Ideal.absNorm v.asIdeal ≡ 1 [MOD 5 ^ N] ∧ 5 ^ N ∣ Ideal.absNorm v.asIdeal - 1 := by
  have : NeZero (5 ^ N) := ⟨pow_ne_zero N (by decide)⟩
  have : NeZero ((5 ^ N : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero N (by decide))⟩
  have : IsCyclotomicExtension {5 ^ N} ℚ (CyclotomicField (5 ^ N) ℚ) :=
    CyclotomicField.isCyclotomicExtension (5 ^ N) ℚ
  have : NumberField (CyclotomicField (5 ^ N) ℚ) :=
    IsCyclotomicExtension.numberField {5 ^ N} ℚ _
  have : IsGalois ℚ (CyclotomicField (5 ^ N) ℚ) := IsCyclotomicExtension.isGalois {5 ^ N} ℚ _
  obtain ⟨v, hvS, _, _, hndvd, hmod, hdvd, _⟩ := exists_chebotarev_level_prime ℚ
    (CyclotomicField (5 ^ N) ℚ) (by decide : (5 : ℕ) ≠ 0) N
    (IsCyclotomicExtension.zeta_spec (5 ^ N) ℚ _)
    (1 : CyclotomicField (5 ^ N) ℚ ≃ₐ[ℚ] _) rfl S
  exact ⟨v, hvS, hndvd, hmod, hdvd⟩
/-- Closed realization #3: concrete split-regular polarized coset-shift Frobenius avoidance over
`ZMod 5` with nontrivial `H¹(Γ, ad(r₀)(χ))` and vanishing quotient cohomology. -/
theorem ground_polarized_coset_shift_avoidance_zmodFive :
    let Γ := Multiplicative (ZMod 5) × Multiplicative (ZMod 2)
    let r₀ : Γ →* CHTGroup (Fin 1) (ZMod 5) :=
      (zmodTwoJRep (Fin 1) (ZMod 5)).comp (MonoidHom.snd _ _)
    let χ : Γ →* (ZMod 5)ˣ :=
      { toFun := fun g ↦ if (r₀ g).parity then -1 else 1, map_one' := rfl
        map_mul' := fun g₁ g₂ ↦ by
          rw [map_mul, CHTGroup.mul_parity]
          cases (r₀ g₁).parity <;> cases (r₀ g₂).parity <;> decide }
    ∃ ξ : FirstCohomology Γ (PolarizedDualAdjointModule r₀ χ), ξ ≠ 0 ∧
      ∃ γ ∈ evenSubgroup r₀, ∃ (hpar : (r₀ γ).parity = false) (hχγ : χ γ = 1)
        (α : ZMod 5) (e : Matrix (Fin 1) (Fin 1) (ZMod 5))
        (he : IsSpectralIdempotentOf (r₀ γ).mat.val e α),
        IsRankOneTraceIdempotent e ∧ IsPolarizedSplitRegular (ZMod 5) (r₀ γ) ∧
          IsPolarizedSimpleEigen (ZMod 5) (r₀ γ) α ∧
          polarizedFrobEvalH1 r₀ χ γ hpar hχγ e he.commute ξ ≠ 0 := by
  intro Γ r₀ χ
  let HN : Subgroup Γ := (MonoidHom.snd (Multiplicative (ZMod 5)) (Multiplicative (ZMod 2))).ker
  have : HN.Normal := MonoidHom.normal_ker _
  have hHN_ker : HN ≤ r₀.ker ⊓ χ.ker := fun g hg ↦ by
    have hr : r₀ g = 1 := by
      change zmodTwoJRep (Fin 1) (ZMod 5) g.2 = 1; rw [show g.2 = 1 from hg, map_one]
    exact ⟨hr, by change (if (r₀ g).parity then (-1 : (ZMod 5)ˣ) else 1) = 1; rw [hr]; rfl⟩
  have htrivN := smul_polarizedDual_eq_self_of_mem_ker_inf hHN_ker
  let : DistribMulAction (Γ ⧸ HN) (PolarizedDualAdjointModule r₀ χ) :=
    quotientDistribMulAction htrivN
  let : SMulCommClass (Γ ⧸ HN) (ZMod 5) (PolarizedDualAdjointModule r₀ χ) :=
    quotientSMulCommClass htrivN
  have hqEquiv : (Γ ⧸ HN) ≃ Multiplicative (ZMod 2) :=
    (QuotientGroup.quotientKerEquivOfSurjective
      (MonoidHom.snd (Multiplicative (ZMod 5)) (Multiplicative (ZMod 2)))
      fun q ↦ ⟨(1, q), rfl⟩).toEquiv
  let : Fintype (Γ ⧸ HN) := Fintype.ofEquiv _ hqEquiv.symm
  have : Subsingleton (FirstCohomology (Γ ⧸ HN) (PolarizedDualAdjointModule r₀ χ)) :=
    subsingleton_quotient_h1_of_card_ne_zero HN (by rw [Fintype.card_congr hqEquiv]; decide)
  have hΓN : evenSubgroup r₀ ≤ evenSubgroup r₀ ⊓ χ.ker := fun g hg ↦
    ⟨hg, by change (if (r₀ g).parity then (-1 : (ZMod 5)ˣ) else 1) = 1
            rw [mem_evenSubgroup_iff.mp hg]; rfl⟩
  have hHN_le : HN ≤ evenSubgroup r₀ := fun g hg ↦ by
    rw [mem_evenSubgroup_iff, (hHN_ker hg).1]; rfl
  have hspan : Submodule.span (ZMod 5) {A : Matrix (Fin 1) (Fin 1) (ZMod 5) |
      ∃ γ ∈ evenSubgroup r₀, A = (r₀ γ).mat.val ∧
        IsSplitRegularSemisimple (ZMod 5) A} = ⊤ := by
    rw [eq_top_iff]; intro A _
    have h1 : (1 : Matrix (Fin 1) (Fin 1) (ZMod 5)) ∈ Submodule.span (ZMod 5)
        {A | ∃ γ ∈ evenSubgroup r₀, A = (r₀ γ).mat.val ∧
          IsSplitRegularSemisimple (ZMod 5) A} :=
      Submodule.subset_span ⟨1, (evenSubgroup r₀).one_mem, by rw [map_one]; rfl,
        1, fun _ ↦ 1, fun i j _ ↦ Subsingleton.elim i j, by simp⟩
    exact (show A = A 0 0 • 1 by ext i j; fin_cases i; fin_cases j; simp) ▸
      Submodule.smul_mem _ (A 0 0) h1
  have htrivAll : ∀ (g : Γ) (X : PolarizedDualAdjointModule r₀ χ),
      g • X = X := fun g X ↦ by
    apply PolarizedDualAdjointModule.ext; rw [PolarizedDualAdjointModule.smul_toMatrix]
    have htr : X.toMatrixᵀ = X.toMatrix := by ext i j; fin_cases i; fin_cases j; rfl
    have hmat : (r₀ g).mat = 1 := by
      change (zmodTwoJRep (Fin 1) (ZMod 5) g.2).mat = 1; rw [zmodTwoJRep_apply]; split_ifs <;> simp
    cases hp : (r₀ g).parity
    · rw [show χ g = 1 by
          change (if (r₀ g).parity then (-1 : (ZMod 5)ˣ) else 1) = 1; rw [hp]; rfl,
        Units.val_one, one_smul, chtAdjointAction_of_parity_false hp, hmat, inv_one,
        GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]
    · rw [show χ g = -1 by
          change (if (r₀ g).parity then (-1 : (ZMod 5)ˣ) else 1) = -1; rw [hp]; rfl,
        Units.val_neg, Units.val_one, chtAdjointAction_of_parity_true hp, htr, hmat, inv_one,
        GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one, smul_neg, neg_one_smul, neg_neg]
  let c : oneCocycleSubmodule (ZMod 5) Γ (PolarizedDualAdjointModule r₀ χ) :=
    ⟨fun g ↦ ⟨Matrix.scalar (Fin 1) (Multiplicative.toAdd g.1)⟩, fun g₁ g₂ ↦ by
      rw [htrivAll g₁]; apply PolarizedDualAdjointModule.ext
      change Matrix.scalar (Fin 1) (Multiplicative.toAdd (g₁.1 * g₂.1)) =
        Matrix.scalar (Fin 1) _ + Matrix.scalar (Fin 1) _; rw [toAdd_mul, map_add]⟩
  let ξ := firstCohomologyLinearMk (ZMod 5) Γ (PolarizedDualAdjointModule r₀ χ) c
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    dsimp only [ξ] at h0
    rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists] at h0
    obtain ⟨X, hX⟩ := h0; have hX1 := hX (Multiplicative.ofAdd (1 : ZMod 5), 1)
    rw [htrivN _ rfl X, sub_self] at hX1
    exact (by decide : (1 : ZMod 5) ≠ 0)
      (congrFun (congrFun (congrArg PolarizedDualAdjointModule.toMatrix hX1) 0) 0)
  obtain ⟨γ, hγ, hpar, hχγ, α, e, he, hrank, hreg, hsimp, heval⟩ :=
    exists_polarized_frob_splitRegular_eval_ne_zero HN hHN_ker (evenSubgroup r₀) hΓN hHN_le
      (fun _ _ ↦ rfl) hspan hξ_ne
  exact ⟨ξ, hξ_ne, γ, hγ, hpar, hχγ, α, e, he, hrank, hreg, hsimp, heval⟩
/-- Sharpness #1: unipotent shear fails `IsPolarizedSimpleEigen` and `IsPolarizedSplitRegular`. -/
theorem sharpness_unipotent_polarized_frob_not_simpleEigen (k : Type*) [Field k] :
    let u : GeneralLinearGroup (Fin 2) k :=
      ⟨shearTwo k, Matrix.of ![![1, -1], ![0, 1]],
        by have hsh : shearTwo k = Matrix.of ![![(1 : k), 1], ![0, 1]] := rfl
           rw [hsh]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
        by have hsh : shearTwo k = Matrix.of ![![(1 : k), 1], ![0, 1]] := rfl
           rw [hsh]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
    (∀ α : k, ¬ IsPolarizedSimpleEigen k (CHTGroup.ofGL u) α) ∧
      ¬ IsPolarizedSplitRegular k (CHTGroup.ofGL u) := by
  intro u
  exact ⟨fun _ ⟨_, e, hspec, hrank⟩ ↦
      not_exists_mem_adjoin_shearTwo_isRankOneTraceIdempotent k ⟨e, hspec.2.2.2, hrank⟩,
    fun ⟨_, hreg⟩ ↦ not_isSplitRegularSemisimple_shearTwo k hreg⟩
/-- Sharpness #2: in char `2`, `zmodTwoJRep (Fin 1) (ZMod 2)` fails `PolarizedCentralizerTrivial`.
-/
theorem sharpness_char_two_polarized_centralizer_nontrivial :
    ¬ PolarizedCentralizerTrivial (zmodTwoJRep (Fin 1) (ZMod 2)) := by
  intro hcent
  have h1 : (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) = 0 := hcent 1 fun g ↦ by
    rw [zmodTwoJRep_apply]; split_ifs
    · rw [chtAdjointAction_of_parity_false rfl, CHTGroup.one_mat, inv_one,
        GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]
    · rw [chtAdjointAction_of_parity_true rfl, CHTGroup.jElem_mat, inv_one,
        GeneralLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_one]; decide
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrFun h1 0) 0)
/-- Sharpness #3: a single linear functional cannot annihilate `ℚ × ℚ`. -/
theorem sharpness_dual_subspace_card_lt_fails_annihilation (f : (ℚ × ℚ) →ₗ[ℚ] ℚ) :
    (⊤ : Submodule ℚ (ℚ × ℚ)) ⊓ ⨅ _ ∈ ({0} : Finset ℕ),
      LinearMap.ker f ≠ ⊥ := by
  refine inf_ker_ne_bot_of_card_lt_finrank (⊤ : Submodule ℚ (ℚ × ℚ)) (fun _ : ℕ ↦ f) ?_
  rw [Finset.card_singleton, finrank_top, Module.finrank_prod, CommSemiring.finrank_self]; decide

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching
