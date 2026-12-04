module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Coleman–Perrin-Riou Big Logarithm and Bloch–Kato Dual Exponential Interpolation

Algebraic and operator-theoretic foundations of the Coleman–Perrin-Riou big logarithm regulator
$\mathcal{L}_{V, h}$ on crystalline filtered $\varphi$-modules and its interpolation of Bloch–Kato
dual exponential specializations across critical cyclotomic twists, following Perrin-Riou (1994,
*Invent. Math.* 115, 81–161) and Kato (2004, *Astérisque* 295, Ch. II, Sec. 16).

## Main declarations

- **Crystalline filtered $\varphi$-modules and duality**: `CrystallinePhiModule`,
  `CrystallinePhiModule.tateTwist`, `CrystallinePhiModule.dualModule`,
  `CrystallinePhiModule.tangentSpace`, `CrystallinePhiModule.tangentProj`,
  `CrystallinePhiModule.tateTwist_zero`, `CrystallinePhiModule.tateTwist_add`,
  `CrystallinePhiModule.dualModule_pairing_invariant`,
  `CrystallinePhiModule.hodgeFil_zero_tateTwist_neg_eq_bot`.
- **Crystalline Euler operators and quadratic resolvents**: `CrystallinePhiModule.forwardEulerOp`,
  `CrystallinePhiModule.dualEulerOp`, `CrystallinePhiModule.geomFrobeniusSum`,
  `CrystallinePhiModule.geomFrobeniusSum_comp_forwardEulerOp`, `QuadraticCrystallineModule`,
  `QuadraticCrystallineModule.adjugateFrobenius`, `QuadraticCrystallineModule.eulerDetScalar`,
  `QuadraticCrystallineModule.dualEulerDetScalar`, `QuadraticCrystallineModule.forwardEulerEquiv`,
  `QuadraticCrystallineModule.forwardEulerOp_comp_adjugateEulerOp`,
  `QuadraticCrystallineModule.eigenfunctional_euler_ratio`,
  `QuadraticCrystallineModule.stabilizedSyntomicOp`,
  `QuadraticCrystallineModule.resolventSyntomicOp`,
  `QuadraticCrystallineModule.forwardEulerOp_comp_resolventSyntomicOp`,
  `QuadraticCrystallineModule.resolventSyntomicOp_eigenvector`.
- **Tempered Iwasawa polynomials and Bernstein derivatives**: `mahlerTwistAlgEquiv`,
  `tensorMahlerTwist`, `cyclotomicEvalHom`, `cyclotomicSpec`, `cyclotomicDeriv`, `bernsteinLogOp`,
  `logPolePoly`, `bernsteinLogOp_eq_one_add_X_pow_mul_iterate_derivative`,
  `bernsteinLogOp_one_add_X_pow`, `bernsteinLogOp_eq_zero_iff_degree_lt`.
- **Big logarithm regulator, rank-two producers, and sharpness**: `BigLogarithmRegulator`,
  `BigLogarithmRegulator.bigLogarithm`, `BigLogarithmRegulator.blochKatoDualExp`,
  `BigLogarithmRegulator.forwardEulerOp_blochKatoDualExp`,
  `BigLogarithmRegulator.blochKatoDualExp_unique`,
  `BigLogarithmRegulator.bigLogarithm_spec_eigenmode_eq`,
  `BigLogarithmRegulator.bigLogarithm_order_one_fundamental`, `ordinaryRankTwoModule3`,
  `supersingularRankTwoModule5`, `ordinaryRankTwoRegulator3`, `supersingularRankTwoRegulator5`,
  `ordinaryRankTwoModule3_eulerDetScalar_pos`, `supersingularRankTwoModule5_eulerDetScalar_pos`,
  `not_nonempty_phiLinearEquiv_ordinary3_supersingular5`,
  `exceptionalRankTwoModule3_not_injective_forwardEulerOp`,
  `ordinaryRankTwoRegulator3_subcritical_bigLogarithm_ker`.
-/

@[expose] public section

open scoped BigOperators Polynomial TensorProduct

namespace PadicHodge.PerrinRiouLogarithm

/-! ### 1. Crystalline Filtered $\varphi$-Modules, Tate Twists, and Contragredient Duality -/

/-- A **crystalline filtered $\varphi$-module** on a $K$-module $D$ consists of a $K$-linear
Frobenius automorphism $\varphi : D \simeq_K D$ together with an antitone $\mathbb{Z}$-indexed
Hodge filtration by $K$-submodules that is exhaustive at a finite lower step and separated at a
finite upper step. -/
@[ext]
structure CrystallinePhiModule (K : Type*) [CommRing K] (D : Type*) [AddCommGroup D]
    [Module K D] where
  /-- The $K$-linear crystalline Frobenius automorphism $\varphi : D \simeq_K D$. -/
  frobenius : D ≃ₗ[K] D
  /-- The decreasing $\mathbb{Z}$-indexed Hodge filtration $\mathrm{Fil}^\bullet D$. -/
  hodgeFil : ℤ → Submodule K D
  /-- Antitonicity of the Hodge filtration ($i \le j$ implies
  $\mathrm{Fil}^j D \le \mathrm{Fil}^i D$). -/
  hodgeFil_antitone : Antitone hodgeFil
  /-- Existence of a finite lower index at which the Hodge filtration exhausts $D$. -/
  exhaustive_step : ∃ a : ℤ, hodgeFil a = ⊤
  /-- Existence of a finite upper index at which the Hodge filtration vanishes. -/
  separated_step : ∃ b : ℤ, hodgeFil b = ⊥

namespace CrystallinePhiModule

section CommRingAPI

variable {K : Type*} [CommRing K] {D : Type*} [AddCommGroup D] [Module K D]

/-- Scaling a $K$-linear automorphism by a unit $u \in K^\times$ produces a $K$-linear
automorphism with inverse scaled by $u^{-1}$. -/
def unitScaleLinearEquiv (e : D ≃ₗ[K] D) (u : Kˣ) : D ≃ₗ[K] D where
  toFun x := (u : K) • e x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' c x := by
    rw [map_smul, smul_comm]
    rfl
  invFun x := ((u⁻¹ : Kˣ) : K) • e.symm x
  left_inv x := by
    dsimp only
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul, Units.inv_mul, one_smul]
  right_inv x := by
    dsimp only
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_smul, Units.mul_inv, one_smul]

@[scoped simp] theorem unitScaleLinearEquiv_apply (e : D ≃ₗ[K] D) (u : Kˣ) (x : D) :
    unitScaleLinearEquiv e u x = (u : K) • e x := rfl

@[scoped simp] theorem unitScaleLinearEquiv_symm_apply (e : D ≃ₗ[K] D) (u : Kˣ) (x : D) :
    (unitScaleLinearEquiv e u).symm x = ((u⁻¹ : Kˣ) : K) • e.symm x := rfl

/-- The $r$-th crystalline Tate twist $M(r)$ relative to a prime unit $p \in K^\times$, with
twisted Frobenius $\varphi_{M(r)} = p^{-r} \varphi$ and shifted filtration
$\mathrm{Fil}^i M(r) = \mathrm{Fil}^{i + r} D$. -/
def tateTwist (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ) : CrystallinePhiModule K D where
  frobenius := unitScaleLinearEquiv M.frobenius (p ^ (-r))
  hodgeFil i := M.hodgeFil (i + r)
  hodgeFil_antitone _ _ hij := M.hodgeFil_antitone (by omega)
  exhaustive_step := let ⟨a, ha⟩ := M.exhaustive_step
    ⟨a - r, by simpa [sub_add_cancel] using ha⟩
  separated_step := let ⟨b, hb⟩ := M.separated_step
    ⟨b - r, by simpa [sub_add_cancel] using hb⟩

@[scoped simp] theorem frobenius_tateTwist_apply (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ)
    (x : D) : (M.tateTwist p r).frobenius x = ((p ^ (-r) : Kˣ) : K) • M.frobenius x := rfl

@[scoped simp] theorem frobenius_symm_tateTwist_apply (M : CrystallinePhiModule K D) (p : Kˣ)
    (r : ℤ) (x : D) :
    (M.tateTwist p r).frobenius.symm x = ((p ^ r : Kˣ) : K) • M.frobenius.symm x := by
  change (((p ^ (-r))⁻¹ : Kˣ) : K) • M.frobenius.symm x = ((p ^ r : Kˣ) : K) • M.frobenius.symm x
  rw [← zpow_neg, neg_neg]

@[scoped simp] theorem hodgeFil_tateTwist_apply (M : CrystallinePhiModule K D) (p : Kˣ) (r i : ℤ) :
    (M.tateTwist p r).hodgeFil i = M.hodgeFil (i + r) := rfl

/-- Twisting a crystalline filtered $\varphi$-module by $0 \in \mathbb{Z}$ acts as the identity. -/
@[scoped simp] theorem tateTwist_zero (M : CrystallinePhiModule K D) (p : Kˣ) :
    M.tateTwist p 0 = M :=
  CrystallinePhiModule.ext (LinearEquiv.ext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- Iterated crystalline Tate twists compose additively: $(M(r))(s) = M(r + s)$. -/
theorem tateTwist_add (M : CrystallinePhiModule K D) (p : Kˣ) (r s : ℤ) :
    (M.tateTwist p r).tateTwist p s = M.tateTwist p (r + s) := by
  apply CrystallinePhiModule.ext
  · ext x
    simp only [frobenius_tateTwist_apply, smul_smul]
    have hexp : -(r + s) = -s + -r := by omega
    rw [hexp, zpow_add, Units.val_mul]
  · funext i
    simp only [hodgeFil_tateTwist_apply]
    have hidx : i + s + r = i + (r + s) := by omega
    rw [hidx]

/-- Contragredient Frobenius automorphism $\varphi^*(f)(x) = f(\varphi^{-1}(x))$ on the linear dual
$D^* = \mathrm{Hom}_K(D, K)$. -/
def dualFrobeniusEquiv (M : CrystallinePhiModule K D) :
    Module.Dual K D ≃ₗ[K] Module.Dual K D where
  toFun f := f.comp M.frobenius.symm.toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
  invFun f := f.comp M.frobenius.toLinearMap
  left_inv f := LinearMap.ext fun x ↦ by simp
  right_inv f := LinearMap.ext fun x ↦ by simp

/-- The contragredient dual crystalline filtered $\varphi$-module $M^*$ on $\mathrm{Hom}_K(D, K)$
with Frobenius $\varphi^*(f)(x) = f(\varphi^{-1}(x))$ and orthogonal filtration
$\mathrm{Fil}^i D^* = (\mathrm{Fil}^{1 - i} D)^\perp$. -/
def dualModule (M : CrystallinePhiModule K D) :
    CrystallinePhiModule K (Module.Dual K D) where
  frobenius := M.dualFrobeniusEquiv
  hodgeFil i := (M.hodgeFil (1 - i)).dualAnnihilator
  hodgeFil_antitone i j hij := Submodule.dualAnnihilator_anti (M.hodgeFil_antitone (by omega))
  exhaustive_step :=
    let ⟨b, hb⟩ := M.separated_step
    ⟨1 - b, by rw [show 1 - (1 - b) = b by omega, hb, Submodule.dualAnnihilator_bot]⟩
  separated_step :=
    let ⟨a, ha⟩ := M.exhaustive_step
    ⟨1 - a, by rw [show 1 - (1 - a) = a by omega, ha, Submodule.dualAnnihilator_top]⟩

@[scoped simp] theorem dualModule_frobenius_apply (M : CrystallinePhiModule K D)
    (f : Module.Dual K D) (x : D) : M.dualModule.frobenius f x = f (M.frobenius.symm x) := rfl

@[scoped simp] theorem dualModule_frobenius_symm_apply (M : CrystallinePhiModule K D)
    (f : Module.Dual K D) (x : D) : M.dualModule.frobenius.symm f x = f (M.frobenius x) := rfl

@[scoped simp] theorem dualModule_hodgeFil_apply (M : CrystallinePhiModule K D) (i : ℤ) :
    M.dualModule.hodgeFil i = (M.hodgeFil (1 - i)).dualAnnihilator := rfl

/-- The canonical evaluation pairing between $D^*$ and $D$ is invariant under simultaneous action
of $\varphi^*$ and $\varphi$. -/
theorem dualModule_pairing_invariant (M : CrystallinePhiModule K D) (f : Module.Dual K D)
    (x : D) : M.dualModule.frobenius f (M.frobenius x) = f x := by
  rw [dualModule_frobenius_apply, LinearEquiv.symm_apply_apply]

/-- The crystalline tangent space $t_M = D / \mathrm{Fil}^0 D$. -/
abbrev tangentSpace (M : CrystallinePhiModule K D) : Type _ :=
  D ⧸ M.hodgeFil 0

/-- Canonical quotient projection $\pi_M : D \to D / \mathrm{Fil}^0 D$ onto the tangent space. -/
def tangentProj (M : CrystallinePhiModule K D) : D →ₗ[K] M.tangentSpace :=
  Submodule.mkQ (M.hodgeFil 0)

/-- The kernel of the tangent projection $\pi_M$ is $\mathrm{Fil}^0 D$. -/
theorem ker_tangentProj (M : CrystallinePhiModule K D) :
    LinearMap.ker M.tangentProj = M.hodgeFil 0 :=
  Submodule.ker_mkQ (M.hodgeFil 0)

/-- If $\mathrm{Fil}^b D = 0$ and $b \le j$, then $\mathrm{Fil}^0 M(j) = 0$. -/
theorem hodgeFil_zero_tateTwist_eq_bot_of_le (M : CrystallinePhiModule K D) (p : Kˣ)
    {b j : ℤ} (hb : M.hodgeFil b = ⊥) (hbj : b ≤ j) :
    (M.tateTwist p j).hodgeFil 0 = ⊥ := by
  rw [hodgeFil_tateTwist_apply, zero_add]
  exact le_bot_iff.mp (hb ▸ M.hodgeFil_antitone hbj)

/-- If $\mathrm{Fil}^b D = 0$ and $b \le -j$, then $\mathrm{Fil}^0 M(-j) = 0$. -/
theorem hodgeFil_zero_tateTwist_neg_eq_bot (M : CrystallinePhiModule K D) (p : Kˣ)
    {b j : ℤ} (hb : M.hodgeFil b = ⊥) (hbj : b ≤ -j) :
    (M.tateTwist p (-j)).hodgeFil 0 = ⊥ :=
  M.hodgeFil_zero_tateTwist_eq_bot_of_le p hb hbj

/-! ### 2. Crystalline Euler Operators and Quadratic Frobenius Resolvents -/

/-- The forward crystalline Euler operator $E^+_{p, r}(\varphi) = \mathrm{id}_D - p^r \varphi$ at
integer twist $r \in \mathbb{Z}$. -/
def forwardEulerOp (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((p ^ r : Kˣ) : K) • M.frobenius.toLinearMap

@[scoped simp] theorem forwardEulerOp_apply (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ)
    (x : D) : M.forwardEulerOp p r x = x - ((p ^ r : Kˣ) : K) • M.frobenius x := rfl

/-- The contragredient crystalline Euler operator
$E^-_{p, r}(\varphi) = \mathrm{id}_D - p^{-1 - r} \varphi^{-1}$ at twist $r \in \mathbb{Z}$. -/
def dualEulerOp (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((p ^ (-1 - r) : Kˣ) : K) • M.frobenius.symm.toLinearMap

@[scoped simp] theorem dualEulerOp_apply (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ) (x : D) :
    M.dualEulerOp p r x = x - ((p ^ (-1 - r) : Kˣ) : K) • M.frobenius.symm x := rfl

/-- The $m$-step truncated geometric Frobenius sum $\sum_{k=0}^{m-1} (p^r \varphi)^k$ on $D$. -/
def geomFrobeniusSum (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ) : ℕ → (D →ₗ[K] D)
  | 0 => 0
  | m + 1 =>
    LinearMap.id +
      (((p ^ r : Kˣ) : K) • M.frobenius.toLinearMap).comp (geomFrobeniusSum M p r m)

/-- Telescoping geometric resolvent identity:
$(\sum_{k=0}^{m-1} (p^r \varphi)^k) \circ (\mathrm{id}_D - p^r \varphi) =
\mathrm{id}_D - (p^r \varphi)^m$. -/
theorem geomFrobeniusSum_comp_forwardEulerOp (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ)
    (m : ℕ) :
    (M.geomFrobeniusSum p r m).comp (M.forwardEulerOp p r) =
      LinearMap.id - (((p ^ r : Kˣ) : K) • M.frobenius.toLinearMap) ^ m := by
  set A : D →ₗ[K] D := ((p ^ r : Kˣ) : K) • M.frobenius.toLinearMap
  induction m with
  | zero => exact LinearMap.ext fun _ ↦ by simp [geomFrobeniusSum]
  | succ k ih =>
    rw [geomFrobeniusSum, LinearMap.add_comp, LinearMap.id_comp, LinearMap.comp_assoc, ih,
      LinearMap.comp_sub, LinearMap.comp_id]
    have hmul : A.comp (A ^ k) = A ^ (k + 1) := by
      rw [pow_succ']
      exact LinearMap.ext fun _ ↦ rfl
    rw [hmul, forwardEulerOp]
    abel

/-- The forward Euler operator commutes with crystalline Frobenius $\varphi$. -/
theorem forwardEulerOp_comm_frobenius (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ)
    (x : D) :
    M.forwardEulerOp p r (M.frobenius x) = M.frobenius (M.forwardEulerOp p r x) := by
  simp only [forwardEulerOp_apply, map_sub, map_smul]

/-- The forward and contragredient crystalline Euler operators $E^+_{p, r}(\varphi)$ and
$E^-_{p, s}(\varphi)$ commute for all $r, s \in \mathbb{Z}$. -/
theorem forwardEulerOp_comm_dualEulerOp (M : CrystallinePhiModule K D) (p : Kˣ) (r s : ℤ) :
    (M.forwardEulerOp p r).comp (M.dualEulerOp p s) =
      (M.dualEulerOp p s).comp (M.forwardEulerOp p r) := by
  ext x
  simp only [LinearMap.comp_apply, forwardEulerOp_apply, dualEulerOp_apply, map_sub, map_smul,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm]
  abel

/-- Tate-twist shift identity for the forward crystalline Euler operator:
$E^+_{p, r}(\varphi_{M(s)}) = E^+_{p, r - s}(\varphi_M)$. -/
theorem forwardEulerOp_tateTwist (M : CrystallinePhiModule K D) (p : Kˣ) (r s : ℤ) :
    (M.tateTwist p s).forwardEulerOp p r = M.forwardEulerOp p (r - s) := by
  ext x
  simp only [forwardEulerOp_apply, frobenius_tateTwist_apply, smul_smul]
  have hexp : r - s = r + -s := by omega
  rw [hexp, zpow_add, Units.val_mul]

/-- Adjointness of forward and contragredient Euler operators under contragredient duality:
$(E^+_{p, r}(\varphi^*)(f))(x) = f(E^-_{p, -1 - r}(\varphi)(x))$. -/
theorem dualModule_forwardEulerOp_apply (M : CrystallinePhiModule K D) (p : Kˣ) (r : ℤ)
    (f : Module.Dual K D) (x : D) :
    (M.dualModule.forwardEulerOp p r f) x = f (M.dualEulerOp p (-1 - r) x) := by
  simp only [forwardEulerOp_apply, dualEulerOp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    dualModule_frobenius_apply, map_sub, map_smul, smul_eq_mul]
  have hexp : -1 - (-1 - r) = r := by omega
  rw [hexp]

end CommRingAPI

end CrystallinePhiModule

/-- A **quadratic crystalline filtered $\varphi$-module** extends `CrystallinePhiModule` with
scalars $t \in K$ and $d \in K^\times$ giving a quadratic annihilating polynomial
$\varphi^2(x) - t \varphi(x) + d x = 0$ for all $x \in D$ (matching the trace and determinant of
$\varphi$ when $D$ has rank two). -/
structure QuadraticCrystallineModule (K : Type*) [CommRing K] (D : Type*) [AddCommGroup D]
    [Module K D] extends CrystallinePhiModule K D where
  /-- The linear coefficient $t \in K$ of the quadratic annihilating polynomial of $\varphi$
  (equal to $\mathrm{tr}(\varphi)$ when $D$ has rank two). -/
  traceScalar : K
  /-- The invertible constant term $d \in K^\times$ of the quadratic annihilating polynomial of
  $\varphi$ (equal to $\det(\varphi)$ when $D$ has rank two). -/
  detUnit : Kˣ
  /-- Quadratic Cayley–Hamilton relation $\varphi(\varphi(x)) - t \varphi(x) + d x = 0$. -/
  cayley_hamilton :
    ∀ x : D, frobenius (frobenius x) - traceScalar • frobenius x + (detUnit : K) • x = 0

namespace QuadraticCrystallineModule

section CommRingResolvent

variable {K : Type*} [CommRing K] {D : Type*} [AddCommGroup D] [Module K D]

/-- Rewritten quadratic Frobenius identity $\varphi(\varphi(x)) = t \varphi(x) - d x$. -/
theorem frobenius_frobenius_eq (Q : QuadraticCrystallineModule K D) (x : D) :
    Q.frobenius (Q.frobenius x) = Q.traceScalar • Q.frobenius x - (Q.detUnit : K) • x := by
  have h := Q.cayley_hamilton x
  calc
    Q.frobenius (Q.frobenius x) =
        (Q.frobenius (Q.frobenius x) - Q.traceScalar • Q.frobenius x + (Q.detUnit : K) • x) +
          (Q.traceScalar • Q.frobenius x - (Q.detUnit : K) • x) := by abel
    _ = Q.traceScalar • Q.frobenius x - (Q.detUnit : K) • x := by rw [h, zero_add]

/-- The adjugate Frobenius endomorphism $\tilde{\varphi}(x) = t x - \varphi(x)$. -/
def adjugateFrobenius (Q : QuadraticCrystallineModule K D) : D →ₗ[K] D :=
  Q.traceScalar • LinearMap.id - Q.frobenius.toLinearMap

@[scoped simp]
theorem adjugateFrobenius_apply (Q : QuadraticCrystallineModule K D) (x : D) :
    Q.adjugateFrobenius x = Q.traceScalar • x - Q.frobenius x := rfl

/-- Composition $\varphi \circ \tilde{\varphi}$ equals scalar multiplication by `detUnit`. -/
theorem frobenius_comp_adjugateFrobenius (Q : QuadraticCrystallineModule K D) (x : D) :
    Q.frobenius (Q.adjugateFrobenius x) = (Q.detUnit : K) • x := by
  rw [adjugateFrobenius_apply, map_sub, map_smul, Q.frobenius_frobenius_eq]
  abel

/-- Composition $\tilde{\varphi} \circ \varphi$ equals scalar multiplication by `detUnit`. -/
theorem adjugateFrobenius_comp_frobenius (Q : QuadraticCrystallineModule K D) (x : D) :
    Q.adjugateFrobenius (Q.frobenius x) = (Q.detUnit : K) • x := by
  rw [adjugateFrobenius_apply, Q.frobenius_frobenius_eq]
  abel

/-- Explicit formula for the inverse Frobenius $\varphi^{-1} = d^{-1} \tilde{\varphi}$ in a
quadratic crystalline module. -/
theorem frobenius_symm_eq_detUnit_inv_smul_adjugate (Q : QuadraticCrystallineModule K D)
    (x : D) : Q.frobenius.symm x = ((Q.detUnit⁻¹ : Kˣ) : K) • Q.adjugateFrobenius x := by
  apply Q.frobenius.injective
  rw [LinearEquiv.apply_symm_apply, map_smul, Q.frobenius_comp_adjugateFrobenius, smul_smul,
    Units.inv_mul, one_smul]

/-- Adjugate Euler endomorphism $\mathrm{id}_D - p^r \tilde{\varphi}$ at $r \in \mathbb{Z}$. -/
def adjugateEulerOp (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((p ^ r : Kˣ) : K) • Q.adjugateFrobenius

@[scoped simp]
theorem adjugateEulerOp_apply (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ) (x : D) :
    Q.adjugateEulerOp p r x = x - ((p ^ r : Kˣ) : K) • Q.adjugateFrobenius x := rfl

/-- The forward quadratic Euler determinant $\Delta^+_{p, r}(Q) = 1 - t p^r + d p^{2r} \in K$. -/
def eulerDetScalar (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ) : K :=
  1 - Q.traceScalar * ((p ^ r : Kˣ) : K) + (Q.detUnit : K) * ((p ^ (2 * r) : Kˣ) : K)

theorem eulerDetScalar_def (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ) :
    Q.eulerDetScalar p r =
      1 - Q.traceScalar * ((p ^ r : Kˣ) : K) + (Q.detUnit : K) * ((p ^ (2 * r) : Kˣ) : K) := rfl

/-- The contragredient quadratic Euler determinant
$\Delta^-_{p, r}(Q) = 1 - t d^{-1} p^{-1 - r} + d^{-1} p^{-2 - 2r} \in K$. -/
def dualEulerDetScalar (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ) : K :=
  1 - Q.traceScalar * ((Q.detUnit⁻¹ : Kˣ) : K) * ((p ^ (-1 - r) : Kˣ) : K) +
    ((Q.detUnit⁻¹ : Kˣ) : K) * ((p ^ (-2 - 2 * r) : Kˣ) : K)

/-- Cayley–Hamilton resolvent identity:
$E^+_{p, r}(\varphi) \circ (\mathrm{id}_D - p^r \tilde{\varphi}) =
\Delta^+_{p, r}(Q) \cdot \mathrm{id}_D$. -/
theorem forwardEulerOp_comp_adjugateEulerOp (Q : QuadraticCrystallineModule K D) (p : Kˣ)
    (r : ℤ) :
    (Q.toCrystallinePhiModule.forwardEulerOp p r).comp (Q.adjugateEulerOp p r) =
      Q.eulerDetScalar p r • LinearMap.id := by
  ext x
  have hr2 : r + r = 2 * r := by omega
  have hp2 : ((p ^ r : Kˣ) : K) * ((p ^ r : Kˣ) : K) = ((p ^ (2 * r) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add, hr2]
  simp only [LinearMap.comp_apply, CrystallinePhiModule.forwardEulerOp_apply,
    adjugateEulerOp_apply, LinearMap.smul_apply, LinearMap.id_apply, eulerDetScalar]
  rw [map_sub, map_smul, Q.frobenius_comp_adjugateFrobenius, adjugateFrobenius_apply]
  rw [smul_sub, smul_sub, smul_smul, smul_smul, hp2]
  rw [add_smul, sub_smul, one_smul, mul_comm Q.traceScalar, mul_smul,
    mul_comm (Q.detUnit : K), mul_smul]
  abel

/-- Commuted Cayley–Hamilton resolvent identity:
$(\mathrm{id}_D - p^r \tilde{\varphi}) \circ E^+_{p, r}(\varphi) =
\Delta^+_{p, r}(Q) \cdot \mathrm{id}_D$. -/
theorem adjugateEulerOp_comp_forwardEulerOp (Q : QuadraticCrystallineModule K D) (p : Kˣ)
    (r : ℤ) :
    (Q.adjugateEulerOp p r).comp (Q.toCrystallinePhiModule.forwardEulerOp p r) =
      Q.eulerDetScalar p r • LinearMap.id := by
  ext x
  have hr2 : r + r = 2 * r := by omega
  have hp2 : ((p ^ r : Kˣ) : K) * ((p ^ r : Kˣ) : K) = ((p ^ (2 * r) : Kˣ) : K) := by
    rw [← Units.val_mul, ← zpow_add, hr2]
  simp only [LinearMap.comp_apply, CrystallinePhiModule.forwardEulerOp_apply,
    adjugateEulerOp_apply, LinearMap.smul_apply, LinearMap.id_apply, eulerDetScalar]
  rw [map_sub, map_smul, Q.adjugateFrobenius_comp_frobenius, adjugateFrobenius_apply]
  rw [smul_sub, smul_sub, smul_smul, smul_smul, hp2]
  rw [add_smul, sub_smul, one_smul, mul_comm Q.traceScalar, mul_smul,
    mul_comm (Q.detUnit : K), mul_smul]
  abel

end CommRingResolvent

section FieldResolvent

variable {K : Type*} [Field K] {D : Type*} [AddCommGroup D] [Module K D]

/-- Candidate resolvent inverse $\Delta^+_{p, r}(Q)^{-1} (\mathrm{id}_D - p^r \tilde{\varphi})$ of
the forward crystalline Euler operator over a field $K$. -/
def forwardEulerInvMap (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ) : D →ₗ[K] D :=
  (Q.eulerDetScalar p r)⁻¹ • Q.adjugateEulerOp p r

theorem forwardEulerOp_forwardEulerInvMap_apply (Q : QuadraticCrystallineModule K D) (p : Kˣ)
    (r : ℤ) (hdet : Q.eulerDetScalar p r ≠ 0) (x : D) :
    Q.toCrystallinePhiModule.forwardEulerOp p r (Q.forwardEulerInvMap p r x) = x := by
  rw [forwardEulerInvMap, LinearMap.smul_apply, map_smul]
  have hcomp := LinearMap.congr_fun (Q.forwardEulerOp_comp_adjugateEulerOp p r) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
  rw [hcomp, smul_smul, inv_mul_cancel₀ hdet, one_smul]

theorem forwardEulerInvMap_forwardEulerOp_apply (Q : QuadraticCrystallineModule K D) (p : Kˣ)
    (r : ℤ) (hdet : Q.eulerDetScalar p r ≠ 0) (x : D) :
    Q.forwardEulerInvMap p r (Q.toCrystallinePhiModule.forwardEulerOp p r x) = x := by
  rw [forwardEulerInvMap, LinearMap.smul_apply]
  have hcomp := LinearMap.congr_fun (Q.adjugateEulerOp_comp_forwardEulerOp p r) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
  rw [hcomp, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Away from exceptional crystalline zeros ($\Delta^+_{p, r}(Q) \ne 0$), the forward Euler
operator $E^+_{p, r}(\varphi) = \mathrm{id}_D - p^r \varphi$ upgrades to a $K$-linear automorphism
$D \simeq_K D$ with inverse $\Delta^+_{p, r}(Q)^{-1} (\mathrm{id}_D - p^r \tilde{\varphi})$. -/
def forwardEulerEquiv (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ)
    (hdet : Q.eulerDetScalar p r ≠ 0) : D ≃ₗ[K] D where
  toLinearMap := Q.toCrystallinePhiModule.forwardEulerOp p r
  invFun := Q.forwardEulerInvMap p r
  left_inv := Q.forwardEulerInvMap_forwardEulerOp_apply p r hdet
  right_inv := Q.forwardEulerOp_forwardEulerInvMap_apply p r hdet

@[scoped simp] theorem forwardEulerEquiv_apply (Q : QuadraticCrystallineModule K D) (p : Kˣ)
    (r : ℤ) (hdet : Q.eulerDetScalar p r ≠ 0) (x : D) :
    Q.forwardEulerEquiv p r hdet x = Q.toCrystallinePhiModule.forwardEulerOp p r x := rfl

@[scoped simp] theorem forwardEulerEquiv_symm_apply (Q : QuadraticCrystallineModule K D) (p : Kˣ)
    (r : ℤ) (hdet : Q.eulerDetScalar p r ≠ 0) (x : D) :
    (Q.forwardEulerEquiv p r hdet).symm x = Q.forwardEulerInvMap p r x := rfl

/-- If $\eta \in D^*$ satisfies $\eta(\varphi(y)) = \alpha \eta(y)$ for all $y \in D$, then
$\eta(\varphi^{-1}(x)) = \alpha^{-1} \eta(x)$. -/
theorem eigenfunctional_frobenius_symm_apply (Q : QuadraticCrystallineModule K D)
    {η : Module.Dual K D} {α : Kˣ} (hη : ∀ y : D, η (Q.frobenius y) = (α : K) * η y) (x : D) :
    η (Q.frobenius.symm x) = ((α⁻¹ : Kˣ) : K) * η x := by
  have hx := hη (Q.frobenius.symm x)
  rw [LinearEquiv.apply_symm_apply] at hx
  calc
    η (Q.frobenius.symm x) = ((α⁻¹ : Kˣ) : K) * ((α : K) * η (Q.frobenius.symm x)) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ((α⁻¹ : Kˣ) : K) * η x := by rw [← hx]

/-- Pairing $E^+_{p, r}(\varphi)^{-1}(E^-_{p, r}(\varphi)(x))$ against a $\varphi$-eigenfunctional
$\eta \in D^*$ with eigenvalue $\alpha \in K^\times$ produces the scalar Euler ratio
$(1 - \alpha p^r)^{-1} (1 - \alpha^{-1} p^{-1 - r}) \eta(x)$. -/
theorem eigenfunctional_euler_ratio (Q : QuadraticCrystallineModule K D) (p : Kˣ) (r : ℤ)
    (hdet : Q.eulerDetScalar p r ≠ 0) {η : Module.Dual K D} {α : Kˣ}
    (hη : ∀ y : D, η (Q.frobenius y) = (α : K) * η y)
    (hα : 1 - (α : K) * ((p ^ r : Kˣ) : K) ≠ 0) (x : D) :
    η ((Q.forwardEulerEquiv p r hdet).symm (Q.toCrystallinePhiModule.dualEulerOp p r x)) =
      (1 - (α : K) * ((p ^ r : Kˣ) : K))⁻¹ *
        (1 - ((α⁻¹ : Kˣ) : K) * ((p ^ (-1 - r) : Kˣ) : K)) * η x := by
  set w := (Q.forwardEulerEquiv p r hdet).symm (Q.toCrystallinePhiModule.dualEulerOp p r x)
  have hw : Q.toCrystallinePhiModule.forwardEulerOp p r w =
      Q.toCrystallinePhiModule.dualEulerOp p r x :=
    Q.forwardEulerOp_forwardEulerInvMap_apply p r hdet _
  have hlhs : η (Q.toCrystallinePhiModule.forwardEulerOp p r w) =
      (1 - (α : K) * ((p ^ r : Kˣ) : K)) * η w := by
    rw [CrystallinePhiModule.forwardEulerOp_apply, map_sub, map_smul, smul_eq_mul, hη w]
    ring
  have hrhs : η (Q.toCrystallinePhiModule.dualEulerOp p r x) =
      (1 - ((α⁻¹ : Kˣ) : K) * ((p ^ (-1 - r) : Kˣ) : K)) * η x := by
    rw [CrystallinePhiModule.dualEulerOp_apply, map_sub, map_smul, smul_eq_mul,
      Q.eigenfunctional_frobenius_symm_apply hη x]
    ring
  have heq : (1 - (α : K) * ((p ^ r : Kˣ) : K)) * η w =
      (1 - ((α⁻¹ : Kˣ) : K) * ((p ^ (-1 - r) : Kˣ) : K)) * η x := by
    rw [← hlhs, hw, hrhs]
  calc
    η w = (1 - (α : K) * ((p ^ r : Kˣ) : K))⁻¹ *
        ((1 - (α : K) * ((p ^ r : Kˣ) : K)) * η w) := by
      rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
    _ = (1 - (α : K) * ((p ^ r : Kˣ) : K))⁻¹ *
        (1 - ((α⁻¹ : Kˣ) : K) * ((p ^ (-1 - r) : Kˣ) : K)) * η x := by
      rw [heq, mul_assoc]

/-- Intrinsic Euler-stabilized syntomic operator
$\mathcal{S}_{Q, p, j} = \Delta^+_{p, -j}(Q)^{-1} E^+_{p, -j}(\varphi) \circ E^-_{p, -j}(\varphi)$
at critical twist $j \in \mathbb{N}$. -/
def stabilizedSyntomicOp (Q : QuadraticCrystallineModule K D) (p : Kˣ) (j : ℕ) : D →ₗ[K] D :=
  (Q.eulerDetScalar p (-(j : ℤ)))⁻¹ •
    ((Q.toCrystallinePhiModule.forwardEulerOp p (-(j : ℤ))).comp
      (Q.toCrystallinePhiModule.dualEulerOp p (-(j : ℤ))))

@[scoped simp]
theorem stabilizedSyntomicOp_apply (Q : QuadraticCrystallineModule K D) (p : Kˣ) (j : ℕ)
    (x : D) :
    Q.stabilizedSyntomicOp p j x =
      (Q.eulerDetScalar p (-(j : ℤ)))⁻¹ •
        Q.toCrystallinePhiModule.forwardEulerOp p (-(j : ℤ))
          (Q.toCrystallinePhiModule.dualEulerOp p (-(j : ℤ)) x) := rfl

private lemma two_factor_smul_sub (c d : K) (v : D) :
    v - c • v - d • (v - c • v) = ((1 - c) * (1 - d)) • v := by
  rw [smul_sub, smul_smul]
  have h1 : v - c • v - (d • v - (d * c) • v) = (1 - c - d + d * c) • v := by
    rw [add_smul, sub_smul, sub_smul, one_smul]
    abel
  rw [h1]
  congr 1
  ring

/-- On any $\varphi$-eigenvector $v \in D$ with unit eigenvalue $\lambda \in K^\times$, the
composite $E^+_{p, -j}(\varphi)(E^-_{p, -j}(\varphi)(v))$ scales $v$ by
$(1 - \lambda p^{-j})(1 - \lambda^{-1} p^{j - 1})$ for every $j \ge 1$. -/
theorem forwardEulerOp_dualEulerOp_eigenvector (Q : QuadraticCrystallineModule K D) (p : Kˣ)
    {j : ℕ} (hj : 1 ≤ j) {v : D} {lam : Kˣ} (hv : Q.frobenius v = (lam : K) • v) :
    Q.toCrystallinePhiModule.forwardEulerOp p (-(j : ℤ))
      (Q.toCrystallinePhiModule.dualEulerOp p (-(j : ℤ)) v) =
      ((1 - (lam : K) * (((p⁻¹ : Kˣ) : K) ^ j)) *
        (1 - ((lam⁻¹ : Kˣ) : K) * ((p : K) ^ (j - 1)))) • v := by
  have hvinv : Q.frobenius.symm v = ((lam⁻¹ : Kˣ) : K) • v := by
    apply Q.frobenius.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hv, smul_smul, Units.inv_mul, one_smul]
  have hexp1 : ((p ^ (-(j : ℤ)) : Kˣ) : K) = ((p⁻¹ : Kˣ) : K) ^ j := by
    rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow,
      Units.val_inv_eq_inv_val]
  have hexp2 : ((p ^ (-1 - -(j : ℤ)) : Kˣ) : K) = (p : K) ^ (j - 1) := by
    have hjz : -1 - -(j : ℤ) = ((j - 1 : ℕ) : ℤ) := by omega
    rw [hjz, zpow_natCast, Units.val_pow_eq_pow_val]
  rw [CrystallinePhiModule.dualEulerOp_apply, hvinv, hexp2, smul_smul]
  rw [map_sub, map_smul, CrystallinePhiModule.forwardEulerOp_apply, hv, hexp1, smul_smul]
  rw [two_factor_smul_sub]
  congr 1
  ring

end FieldResolvent

end QuadraticCrystallineModule

/-! ### 3. Tempered Iwasawa Polynomial Calculus and Bernstein Logarithmic Derivatives -/

section IwasawaPolynomials

variable {K : Type*} [CommRing K] {D : Type*} [AddCommGroup D] [Module K D]

/-- The $K$-algebra endomorphism $\tau_c : K[X] \to K[X]$ sending $X \mapsto c(1 + X) - 1$ for a
unit $c \in K^\times$. -/
noncomputable def mahlerTwistAlgHom (c : Kˣ) : Polynomial K →ₐ[K] Polynomial K :=
  Polynomial.aeval ((c : K) • (1 + Polynomial.X) - 1)

@[scoped simp]
theorem mahlerTwistAlgHom_X (c : Kˣ) :
    mahlerTwistAlgHom c (Polynomial.X : Polynomial K) = (c : K) • (1 + Polynomial.X) - 1 :=
  Polynomial.aeval_X _

theorem mahlerTwistAlgHom_one_add_X (c : Kˣ) :
    mahlerTwistAlgHom c (1 + Polynomial.X : Polynomial K) =
      (c : K) • (1 + Polynomial.X) := by
  rw [map_add, map_one, mahlerTwistAlgHom_X]
  abel

theorem mahlerTwistAlgHom_comp (c₁ c₂ : Kˣ) :
    (mahlerTwistAlgHom c₁).comp (mahlerTwistAlgHom c₂) = mahlerTwistAlgHom (c₁ * c₂) := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, mahlerTwistAlgHom_X, map_sub, map_one,
    AlgHom.map_smul_of_tower, mahlerTwistAlgHom_one_add_X, smul_smul, Units.val_mul]
  rw [mul_comm]

theorem mahlerTwistAlgHom_one :
    mahlerTwistAlgHom (1 : Kˣ) = AlgHom.id K (Polynomial K) := by
  apply Polynomial.algHom_ext
  simp [mahlerTwistAlgHom_X]

/-- The Mahler twist $K$-algebra automorphism $\tau_c : K[X] \simeq_{\mathrm{alg}} K[X]$ sending
$1 + X \mapsto c(1 + X)$ with inverse $\tau_{c^{-1}}$. -/
noncomputable def mahlerTwistAlgEquiv (c : Kˣ) : Polynomial K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom (mahlerTwistAlgHom c) (mahlerTwistAlgHom c⁻¹)
    (by rw [mahlerTwistAlgHom_comp, mul_inv_cancel, mahlerTwistAlgHom_one])
    (by rw [mahlerTwistAlgHom_comp, inv_mul_cancel, mahlerTwistAlgHom_one])

@[scoped simp] theorem mahlerTwistAlgEquiv_apply (c : Kˣ) (F : Polynomial K) :
    mahlerTwistAlgEquiv c F = mahlerTwistAlgHom c F := rfl

@[scoped simp] theorem mahlerTwistAlgEquiv_symm_apply (c : Kˣ) (F : Polynomial K) :
    (mahlerTwistAlgEquiv c).symm F = mahlerTwistAlgHom c⁻¹ F := rfl

theorem mahlerTwistAlgEquiv_one_add_X_pow (c : Kˣ) (m : ℕ) :
    mahlerTwistAlgEquiv c ((1 + Polynomial.X : Polynomial K) ^ m) =
      ((c : K) ^ m) • ((1 + Polynomial.X : Polynomial K) ^ m) := by
  rw [mahlerTwistAlgEquiv_apply, map_pow, mahlerTwistAlgHom_one_add_X, smul_pow]

/-- Tensor-product Mahler twist automorphism $\mathrm{Tw}_c = \mathrm{id}_D \otimes \tau_c$ on
$D \otimes_K K[X]$. -/
noncomputable def tensorMahlerTwist (c : Kˣ) :
    (D ⊗[K] Polynomial K) ≃ₗ[K] (D ⊗[K] Polynomial K) :=
  LinearEquiv.lTensor D (mahlerTwistAlgEquiv c).toLinearEquiv

@[scoped simp] theorem tensorMahlerTwist_tmul (c : Kˣ) (v : D) (F : Polynomial K) :
    tensorMahlerTwist c (v ⊗ₜ[K] F) = v ⊗ₜ[K] mahlerTwistAlgEquiv c F := rfl

/-- The $j$-th cyclotomic character evaluation homomorphism $\mathrm{ev}_{u_0, j} : K[X] \to K$
sending $X \mapsto u_0^j - 1$. -/
noncomputable def cyclotomicEvalHom (u₀ : Kˣ) (j : ℤ) : Polynomial K →ₐ[K] K :=
  Polynomial.aeval (((u₀ ^ j : Kˣ) : K) - 1)

@[scoped simp] theorem cyclotomicEvalHom_apply (u₀ : Kˣ) (j : ℤ) (F : Polynomial K) :
    cyclotomicEvalHom u₀ j F = Polynomial.eval (((u₀ ^ j : Kˣ) : K) - 1) F := by
  rw [cyclotomicEvalHom, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    Algebra.algebraMap_self, Polynomial.map_id]

theorem cyclotomicEvalHom_one_add_X (u₀ : Kˣ) (j : ℤ) :
    cyclotomicEvalHom u₀ j (1 + Polynomial.X) = ((u₀ ^ j : Kˣ) : K) := by
  rw [map_add, map_one, cyclotomicEvalHom, Polynomial.aeval_X]
  ring

theorem cyclotomicEvalHom_mahlerTwistAlgEquiv (u₀ : Kˣ) (j r : ℤ) (F : Polynomial K) :
    cyclotomicEvalHom u₀ j (mahlerTwistAlgEquiv (u₀ ^ r) F) =
      cyclotomicEvalHom u₀ (j + r) F := by
  change ((cyclotomicEvalHom u₀ j).comp (mahlerTwistAlgHom (u₀ ^ r))) F =
    cyclotomicEvalHom u₀ (j + r) F
  congr 1
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply, mahlerTwistAlgHom_X, map_sub, map_one, AlgHom.map_smul_of_tower,
    cyclotomicEvalHom_one_add_X, smul_eq_mul, cyclotomicEvalHom, Polynomial.aeval_X]
  rw [← Units.val_mul, ← zpow_add, add_comm r j]

/-- The $j$-th cyclotomic twist specialization $\mathrm{sp}_{u_0, j} : D \otimes_K K[X] \to D$
sending $v \otimes F(X) \mapsto F(u_0^j - 1) \cdot v$. -/
noncomputable def cyclotomicSpec (u₀ : Kˣ) (j : ℤ) : (D ⊗[K] Polynomial K) →ₗ[K] D :=
  TensorProduct.lift
    { toFun := fun v ↦
        { toFun := fun F ↦ cyclotomicEvalHom u₀ j F • v
          map_add' := fun F G ↦ by rw [map_add, add_smul]
          map_smul' := fun c F ↦ by
            rw [AlgHom.map_smul_of_tower, RingHom.id_apply, smul_assoc] }
      map_add' := fun v w ↦ LinearMap.ext fun F ↦ smul_add (cyclotomicEvalHom u₀ j F) v w
      map_smul' := fun c v ↦ LinearMap.ext fun F ↦ smul_comm (cyclotomicEvalHom u₀ j F) c v }

@[scoped simp] theorem cyclotomicSpec_tmul (u₀ : Kˣ) (j : ℤ) (v : D) (F : Polynomial K) :
    cyclotomicSpec u₀ j (v ⊗ₜ[K] F) = cyclotomicEvalHom u₀ j F • v := rfl

/-- Mahler–Tate twist compatibility for cyclotomic specializations:
$\mathrm{sp}_{u_0, j}(\mathrm{Tw}_{u_0^r}(\xi)) = \mathrm{sp}_{u_0, j + r}(\xi)$. -/
theorem cyclotomicSpec_tensorMahlerTwist (u₀ : Kˣ) (j r : ℤ) (ξ : D ⊗[K] Polynomial K) :
    cyclotomicSpec u₀ j (tensorMahlerTwist (u₀ ^ r) ξ) = cyclotomicSpec u₀ (j + r) ξ := by
  have heq : (cyclotomicSpec u₀ j).comp (tensorMahlerTwist (u₀ ^ r)).toLinearMap =
      (cyclotomicSpec u₀ (j + r) : (D ⊗[K] Polynomial K) →ₗ[K] D) :=
    TensorProduct.ext' fun (v : D) (F : Polynomial K) ↦ by
      change cyclotomicSpec u₀ j (tensorMahlerTwist (u₀ ^ r) (v ⊗ₜ[K] F)) =
        cyclotomicSpec u₀ (j + r) (v ⊗ₜ[K] F)
      rw [tensorMahlerTwist_tmul, cyclotomicSpec_tmul, cyclotomicSpec_tmul,
        cyclotomicEvalHom_mahlerTwistAlgEquiv]
  exact LinearMap.congr_fun heq ξ

/-- The invariant cyclotomic derivation $\Delta_{\mathrm{cyc}}(F) = (1 + X) F'(X)$ on $K[X]$. -/
noncomputable def cyclotomicDeriv : Polynomial K →ₗ[K] Polynomial K :=
  (LinearMap.mulLeft K (1 + Polynomial.X : Polynomial K)).comp Polynomial.derivative

@[scoped simp] theorem cyclotomicDeriv_apply (F : Polynomial K) :
    cyclotomicDeriv F = (1 + Polynomial.X) * Polynomial.derivative F := rfl

/-- Lie invariance of $\Delta_{\mathrm{cyc}}$ under Mahler twists:
$\Delta_{\mathrm{cyc}}(\tau_c(F)) = \tau_c(\Delta_{\mathrm{cyc}}(F))$. -/
theorem cyclotomicDeriv_comm_mahlerTwist (c : Kˣ) (F : Polynomial K) :
    cyclotomicDeriv (mahlerTwistAlgEquiv c F) =
      mahlerTwistAlgEquiv c (cyclotomicDeriv F) := by
  induction F using Polynomial.induction_on with
  | C a => simp [mahlerTwistAlgEquiv_apply, mahlerTwistAlgHom]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a ih =>
    set P : Polynomial K := Polynomial.C a * Polynomial.X ^ n
    have hstep : Polynomial.C a * Polynomial.X ^ (n + 1) = P * Polynomial.X := by ring
    have hderivX : Polynomial.derivative (mahlerTwistAlgEquiv c (Polynomial.X : Polynomial K)) =
        Polynomial.C (c : K) := by
      rw [mahlerTwistAlgEquiv_apply, mahlerTwistAlgHom_X, Polynomial.smul_eq_C_mul,
        Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_add, mul_one]
    have hlhs : cyclotomicDeriv (mahlerTwistAlgEquiv c (P * Polynomial.X)) =
        mahlerTwistAlgEquiv c (cyclotomicDeriv P) * mahlerTwistAlgEquiv c Polynomial.X +
          (1 + Polynomial.X) * (mahlerTwistAlgEquiv c P * Polynomial.C (c : K)) := by
      rw [map_mul, cyclotomicDeriv_apply, Polynomial.derivative_mul, mul_add, ← mul_assoc,
        ← cyclotomicDeriv_apply, ih, hderivX]
    have hrhs : mahlerTwistAlgEquiv c (cyclotomicDeriv (P * Polynomial.X)) =
        mahlerTwistAlgEquiv c (cyclotomicDeriv P) * mahlerTwistAlgEquiv c Polynomial.X +
          mahlerTwistAlgEquiv c ((1 + Polynomial.X) * P) := by
      rw [cyclotomicDeriv_apply, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one,
        mul_add, ← mul_assoc, ← cyclotomicDeriv_apply, map_add, map_mul]
    have hone : mahlerTwistAlgEquiv c (1 + Polynomial.X : Polynomial K) =
        Polynomial.C (c : K) * (1 + Polynomial.X) := by
      rw [mahlerTwistAlgEquiv_apply, mahlerTwistAlgHom_one_add_X, Polynomial.smul_eq_C_mul]
    rw [hstep, hlhs, hrhs]
    congr 1
    rw [map_mul (mahlerTwistAlgEquiv c) (1 + Polynomial.X) P, hone]
    ring

/-- Shifted monomials $(1 + X)^m$ are eigenpolynomials of $\Delta_{\mathrm{cyc}}$ with eigenvalue
$m$. -/
theorem cyclotomicDeriv_one_add_X_pow (m : ℕ) :
    cyclotomicDeriv ((1 + Polynomial.X : Polynomial K) ^ m) =
      (m : K) • ((1 + Polynomial.X : Polynomial K) ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, cyclotomicDeriv_apply, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one]
    have h1 : (1 + Polynomial.X) *
        (Polynomial.derivative ((1 + Polynomial.X : Polynomial K) ^ k) * (1 + Polynomial.X) +
          (1 + Polynomial.X) ^ k) =
        cyclotomicDeriv ((1 + Polynomial.X : Polynomial K) ^ k) * (1 + Polynomial.X) +
          (1 + Polynomial.X) ^ (k + 1) := by
      rw [cyclotomicDeriv_apply]
      ring
    rw [h1, ih, Algebra.smul_mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-- The order-$h$ Bernstein–Perrin-Riou logarithmic differential operator
$B_h = \prod_{r=0}^{h-1} (\Delta_{\mathrm{cyc}} - r \cdot \mathrm{id}_{K[X]})$. -/
noncomputable def bernsteinLogOp : ℕ → (Polynomial K →ₗ[K] Polynomial K)
  | 0 => LinearMap.id
  | h + 1 => (cyclotomicDeriv - (h : K) • LinearMap.id).comp (bernsteinLogOp h)

@[scoped simp]
theorem bernsteinLogOp_zero :
    (bernsteinLogOp 0 : Polynomial K →ₗ[K] Polynomial K) = LinearMap.id := rfl

theorem bernsteinLogOp_succ (h : ℕ) :
    (bernsteinLogOp (h + 1) : Polynomial K →ₗ[K] Polynomial K) =
      (cyclotomicDeriv - (h : K) • LinearMap.id).comp (bernsteinLogOp h) := rfl

/-- **Perrin-Riou's logarithmic derivative polynomial identity** (Perrin-Riou 1994, Lemme 1.2.3):
for every $h \in \mathbb{N}$ and $F(X) \in K[X]$,
$B_h(F)(X) = (1 + X)^h \cdot F^{(h)}(X)$. -/
theorem bernsteinLogOp_eq_one_add_X_pow_mul_iterate_derivative (h : ℕ) (F : Polynomial K) :
    bernsteinLogOp h F = (1 + Polynomial.X) ^ h * (Polynomial.derivative^[h] F) := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [bernsteinLogOp_succ, LinearMap.comp_apply, ih, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, cyclotomicDeriv_apply, Polynomial.derivative_mul]
    rw [Function.iterate_succ_apply' Polynomial.derivative k F, Polynomial.smul_eq_C_mul]
    cases k with
    | zero => simp
    | succ m =>
      have hpow : Polynomial.derivative ((1 + Polynomial.X : Polynomial K) ^ (m + 1)) =
          Polynomial.C ((m + 1 : ℕ) : K) * (1 + Polynomial.X) ^ m := by
        have hcomm : (1 + Polynomial.X : Polynomial K) = Polynomial.X + Polynomial.C 1 := by
          simp [add_comm]
        rw [hcomm, Polynomial.derivative_X_add_C_pow, Nat.add_sub_cancel, ← hcomm]
      rw [hpow, Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

/-- Action of the order-$h$ Bernstein operator on shifted monomials:
$B_h((1 + X)^m) = h! \binom{m}{h} (1 + X)^m$. -/
theorem bernsteinLogOp_one_add_X_pow (h m : ℕ) :
    bernsteinLogOp h ((1 + Polynomial.X : Polynomial K) ^ m) =
      ((Nat.factorial h * m.choose h : ℕ) : K) • ((1 + Polynomial.X : Polynomial K) ^ m) := by
  rw [bernsteinLogOp_eq_one_add_X_pow_mul_iterate_derivative]
  have hcomm : (1 + Polynomial.X : Polynomial K) = Polynomial.X + Polynomial.C 1 := by
    simp [add_comm]
  rw [hcomm, Polynomial.iterate_derivative_X_add_pow, ← hcomm]
  rw [Algebra.mul_smul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  by_cases hle : h ≤ m
  · rw [← pow_add, Nat.add_sub_of_le hle, ← Nat.cast_smul_eq_nsmul K]
  · have hchoose : m.choose h = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hchoose]

/-- The order-$h$ logarithmic-pole polynomial
$\Omega_{u_0, h}(X) = \prod_{r=0}^{h-1} ((1 + X) - u_0^r) \in K[X]$. -/
noncomputable def logPolePoly (u₀ : Kˣ) (h : ℕ) : Polynomial K :=
  ∏ r ∈ Finset.range h, ((1 + Polynomial.X) - Polynomial.C ((u₀ ^ r : Kˣ) : K))

theorem cyclotomicEvalHom_logPolePoly (u₀ : Kˣ) (h : ℕ) (j : ℤ) :
    cyclotomicEvalHom u₀ j (logPolePoly u₀ h) =
      ∏ r ∈ Finset.range h, (((u₀ ^ j : Kˣ) : K) - ((u₀ ^ r : Kˣ) : K)) := by
  rw [logPolePoly, map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [map_sub, cyclotomicEvalHom_one_add_X, cyclotomicEvalHom, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- For $0 \le j < h$, the logarithmic-pole polynomial $\Omega_{u_0, h}$ vanishes under
$\mathrm{ev}_{u_0, j}$. -/
theorem cyclotomicEvalHom_logPolePoly_eq_zero_of_lt (u₀ : Kˣ) {h j : ℕ} (hj : j < h) :
    cyclotomicEvalHom u₀ (j : ℤ) (logPolePoly u₀ h) = 0 := by
  rw [cyclotomicEvalHom_logPolePoly]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hj) ?_
  rw [zpow_natCast, sub_self]

end IwasawaPolynomials

section IwasawaDomainAndField

/-- Over an integral domain $K$, if $u_0 \in K^\times$ has no non-trivial positive power equal to
$1$, then $\mathrm{ev}_{u_0, j}(\Omega_{u_0, h}) \ne 0$ for every integer $j \ge h$. -/
theorem cyclotomicEvalHom_logPolePoly_ne_zero_of_le {K : Type*} [CommRing K] [IsDomain K]
    (u₀ : Kˣ) (hu₀ : ∀ m : ℕ, 1 ≤ m → u₀ ^ m ≠ 1) {h : ℕ} {j : ℤ} (hj : (h : ℤ) ≤ j) :
    cyclotomicEvalHom u₀ j (logPolePoly u₀ h) ≠ 0 := by
  rw [cyclotomicEvalHom_logPolePoly, Finset.prod_ne_zero_iff]
  intro r hr
  have hrlt : r < h := Finset.mem_range.mp hr
  intro hsub
  have heq_val : ((u₀ ^ j : Kˣ) : K) = ((u₀ ^ (r : ℤ) : Kˣ) : K) := by
    rw [zpow_natCast]
    exact sub_eq_zero.mp hsub
  have heq_u : u₀ ^ j = u₀ ^ (r : ℤ) := Units.ext heq_val
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j - (r : ℤ) = (m : ℤ) :=
    Int.eq_ofNat_of_zero_le (by omega)
  have hm1 : 1 ≤ m := by omega
  have hpow : u₀ ^ m = 1 := by
    have hz : (u₀ ^ (m : ℤ) : Kˣ) = 1 := by
      rw [← hm, zpow_sub, heq_u, mul_inv_cancel]
    simpa [zpow_natCast] using hz
  exact hu₀ m hm1 hpow

private lemma iterate_derivative_eq_zero_iff_degree_lt {K : Type*} [Field K] [CharZero K]
    (h : ℕ) (F : Polynomial K) :
    Polynomial.derivative^[h] F = 0 ↔ F.degree < (h : WithBot ℕ) := by
  constructor
  · intro hzero
    by_cases hF : F = 0
    · rw [hF, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe h
    · rw [Polynomial.degree_eq_natDegree hF, Nat.cast_lt]
      by_contra hge
      have hle : h ≤ F.natDegree := by omega
      have hc := congr_arg (fun P : Polynomial K ↦ P.coeff (F.natDegree - h)) hzero
      rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero,
        Nat.sub_add_cancel hle, nsmul_eq_mul] at hc
      have hdesc : (F.natDegree.descFactorial h : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hle))
      have hlead : F.coeff F.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
      exact mul_ne_zero hdesc hlead hc
  · intro hdeg
    ext n
    rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_zero]
    have hlt : F.degree < ((n + h : ℕ) : WithBot ℕ) :=
      lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr (Nat.le_add_left h n))
    rw [Polynomial.coeff_eq_zero_of_degree_lt hlt, smul_zero]

/-- Over a field $K$ of characteristic zero, the order-$h$ Bernstein operator $B_h$ annihilates
$F \in K[X]$ if and only if $\deg(F) < h$ in $\mathbb{N} \cup \{-\infty\}$. -/
theorem bernsteinLogOp_eq_zero_iff_degree_lt {K : Type*} [Field K] [CharZero K] (h : ℕ)
    (F : Polynomial K) :
    bernsteinLogOp h F = 0 ↔ F.degree < (h : WithBot ℕ) := by
  rw [bernsteinLogOp_eq_one_add_X_pow_mul_iterate_derivative]
  have hone_ne : (1 + Polynomial.X : Polynomial K) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial K ↦ P.coeff 1) h0
    simp [Polynomial.coeff_one] at hc
  have hpow_ne : (1 + Polynomial.X : Polynomial K) ^ h ≠ 0 := pow_ne_zero h hone_ne
  rw [mul_eq_zero, or_iff_right hpow_ne]
  exact iterate_derivative_eq_zero_iff_degree_lt h F

end IwasawaDomainAndField

/-! ### 4. The Big Logarithm Regulator and Bloch–Kato Dual Exponential Interpolation -/

/-- A **Coleman–Perrin-Riou big logarithm regulator** from a $K$-vector space $Z$ of Iwasawa
cohomology classes to a quadratic crystalline filtered $\varphi$-module $Q$ on $D$, equipped with
prime scalar $p \in K^\times$, cyclotomic generator scalar $u_0 \in K^\times$, logarithmic growth
order $h \in \mathbb{N}$, and Coleman power-series map $\mathrm{Col} : Z \to D \otimes_K K[X]$. -/
structure BigLogarithmRegulator (K : Type*) [Field K] [CharZero K] (D : Type*) [AddCommGroup D]
    [Module K D] (Z : Type*) [AddCommGroup Z] [Module K Z] where
  /-- The target quadratic crystalline filtered $\varphi$-module $Q$ on $D$. -/
  crystModule : QuadraticCrystallineModule K D
  /-- The crystalline prime scalar $p \in K^\times$. -/
  primeUnit : Kˣ
  /-- The cyclotomic generator image $u_0 = \chi_{\mathrm{cyc}}(\gamma_0) \in K^\times$. -/
  cycGenUnit : Kˣ
  /-- The logarithmic growth / Bernstein differential order $h \in \mathbb{N}$. -/
  logOrder : ℕ
  /-- The $K$-linear Coleman series map $\mathrm{Col} : Z \to D \otimes_K K[X]$. -/
  colemanMap : Z →ₗ[K] D ⊗[K] Polynomial K

namespace BigLogarithmRegulator

variable {K : Type*} [Field K] [CharZero K] {D : Type*} [AddCommGroup D] [Module K D]
  {Z : Type*} [AddCommGroup Z] [Module K Z]

/-- The order-$h$ big logarithm map $\mathcal{L}_{\mathcal{R}} = (\mathrm{id}_D \otimes B_h) \circ
\mathrm{Col} : Z \to D \otimes_K K[X]$. -/
noncomputable def bigLogarithm (R : BigLogarithmRegulator K D Z) :
    Z →ₗ[K] D ⊗[K] Polynomial K :=
  (LinearMap.lTensor D (bernsteinLogOp R.logOrder)).comp R.colemanMap

@[scoped simp]
theorem bigLogarithm_apply (R : BigLogarithmRegulator K D Z) (z : Z) :
    R.bigLogarithm z = LinearMap.lTensor D (bernsteinLogOp R.logOrder) (R.colemanMap z) := rfl

/-- The $j$-th Bloch–Kato dual exponential specialization $\exp^*_{\mathcal{R}, j} : Z \to D$,
defined via the explicit quadratic Frobenius resolvent at integer twist $j \in \mathbb{N}$. -/
noncomputable def blochKatoDualExp (R : BigLogarithmRegulator K D Z) (j : ℕ) : Z →ₗ[K] D :=
  ((Nat.factorial (j - 1) : K)⁻¹) •
    ((R.crystModule.forwardEulerInvMap R.primeUnit (j : ℤ)).comp
      ((R.crystModule.toCrystallinePhiModule.dualEulerOp R.primeUnit (j : ℤ)).comp
        ((cyclotomicSpec R.cycGenUnit (j : ℤ)).comp R.colemanMap)))

theorem blochKatoDualExp_apply (R : BigLogarithmRegulator K D Z) (j : ℕ) (z : Z) :
    R.blochKatoDualExp j z =
      ((Nat.factorial (j - 1) : K)⁻¹) •
        R.crystModule.forwardEulerInvMap R.primeUnit (j : ℤ)
          (R.crystModule.toCrystallinePhiModule.dualEulerOp R.primeUnit (j : ℤ)
            (cyclotomicSpec R.cycGenUnit (j : ℤ) (R.colemanMap z))) := rfl

/-- Away from exceptional crystalline zeros, $\exp^*_{\mathcal{R}, j}(z)$ solves the Bloch–Kato
crystalline Frobenius difference equation against the Mahler-twisted augmentation specialization. -/
theorem forwardEulerOp_blochKatoDualExp (R : BigLogarithmRegulator K D Z) (j : ℕ)
    (hdet : R.crystModule.eulerDetScalar R.primeUnit (j : ℤ) ≠ 0) (z : Z) :
    R.crystModule.toCrystallinePhiModule.forwardEulerOp R.primeUnit (j : ℤ)
      (R.blochKatoDualExp j z) =
      ((Nat.factorial (j - 1) : K)⁻¹) •
        R.crystModule.toCrystallinePhiModule.dualEulerOp R.primeUnit (j : ℤ)
          (cyclotomicSpec R.cycGenUnit 0
            (tensorMahlerTwist (R.cycGenUnit ^ (j : ℤ)) (R.colemanMap z))) := by
  rw [blochKatoDualExp_apply, map_smul,
    R.crystModule.forwardEulerOp_forwardEulerInvMap_apply R.primeUnit (j : ℤ) hdet]
  rw [cyclotomicSpec_tensorMahlerTwist, zero_add]

/-- Uniqueness of the Bloch–Kato dual exponential vector solving the crystalline Frobenius
difference equation when $\Delta^+_{p, j}(Q) \ne 0$. -/
theorem blochKatoDualExp_unique (R : BigLogarithmRegulator K D Z) (j : ℕ)
    (hdet : R.crystModule.eulerDetScalar R.primeUnit (j : ℤ) ≠ 0) (z : Z) {w : D}
    (hw : R.crystModule.toCrystallinePhiModule.forwardEulerOp R.primeUnit (j : ℤ) w =
      ((Nat.factorial (j - 1) : K)⁻¹) •
        R.crystModule.toCrystallinePhiModule.dualEulerOp R.primeUnit (j : ℤ)
          (cyclotomicSpec R.cycGenUnit 0
            (tensorMahlerTwist (R.cycGenUnit ^ (j : ℤ)) (R.colemanMap z)))) :
    w = R.blochKatoDualExp j z := by
  apply (R.crystModule.forwardEulerEquiv R.primeUnit (j : ℤ) hdet).injective
  change R.crystModule.toCrystallinePhiModule.forwardEulerOp R.primeUnit (j : ℤ) w =
    R.crystModule.toCrystallinePhiModule.forwardEulerOp R.primeUnit (j : ℤ)
      (R.blochKatoDualExp j z)
  rw [hw, R.forwardEulerOp_blochKatoDualExp j hdet z]

/-- **Perrin-Riou eigenmode interpolation theorem**: on a cyclotomic Mahler mode
$\mathrm{Col}(z) = v \otimes (1 + X)^m$, applying $E^+_{p, j}(\varphi)^{-1} E^-_{p, j}(\varphi)$
to $\mathrm{sp}_{u_0, j}(\mathcal{L}_{\mathcal{R}}(z))$ recovers
$h! \binom{m}{h} (j - 1)! \cdot \exp^*_{\mathcal{R}, j}(z)$. -/
theorem bigLogarithm_spec_eigenmode_eq (R : BigLogarithmRegulator K D Z) (j m : ℕ)
    (hdet : R.crystModule.eulerDetScalar R.primeUnit (j : ℤ) ≠ 0) {z : Z} {v : D}
    (hz : R.colemanMap z = v ⊗ₜ[K] ((1 + Polynomial.X : Polynomial K) ^ m)) :
    (R.crystModule.forwardEulerEquiv R.primeUnit (j : ℤ) hdet).symm
      (R.crystModule.toCrystallinePhiModule.dualEulerOp R.primeUnit (j : ℤ)
        (cyclotomicSpec R.cycGenUnit (j : ℤ) (R.bigLogarithm z))) =
      ((Nat.factorial R.logOrder * m.choose R.logOrder * Nat.factorial (j - 1) : ℕ) : K) •
        R.blochKatoDualExp j z := by
  have hfac_ne : (Nat.factorial (j - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
  rw [bigLogarithm_apply, blochKatoDualExp_apply, hz, LinearMap.lTensor_tmul,
    bernsteinLogOp_one_add_X_pow, TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
    QuadraticCrystallineModule.forwardEulerEquiv_symm_apply, smul_smul]
  congr 1
  push_cast
  rw [mul_assoc, mul_inv_cancel₀ hfac_ne, mul_one]

/-- At logarithmic order $h = 1$ on the fundamental cyclotomic mode
$\mathrm{Col}(z) = v \otimes (1 + X)$, dividing the Euler-stabilized twist-$j$ specialization of
$\mathcal{L}_{\mathcal{R}}(z)$ by $(j - 1)!$ recovers $\exp^*_{\mathcal{R}, j}(z)$ on the nose. -/
theorem bigLogarithm_order_one_fundamental (R : BigLogarithmRegulator K D Z)
    (hord : R.logOrder = 1) (j : ℕ)
    (hdet : R.crystModule.eulerDetScalar R.primeUnit (j : ℤ) ≠ 0) {z : Z} {v : D}
    (hz : R.colemanMap z = v ⊗ₜ[K] (1 + Polynomial.X : Polynomial K)) :
    ((Nat.factorial (j - 1) : K)⁻¹) •
      (R.crystModule.forwardEulerEquiv R.primeUnit (j : ℤ) hdet).symm
        (R.crystModule.toCrystallinePhiModule.dualEulerOp R.primeUnit (j : ℤ)
          (cyclotomicSpec R.cycGenUnit (j : ℤ) (R.bigLogarithm z))) =
      R.blochKatoDualExp j z := by
  have hz1 : R.colemanMap z = v ⊗ₜ[K] ((1 + Polynomial.X : Polynomial K) ^ 1) := by
    simpa using hz
  have hfac_ne : (Nat.factorial (j - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
  rw [R.bigLogarithm_spec_eigenmode_eq j 1 hdet hz1, hord]
  simp only [Nat.factorial_one, Nat.choose_self, one_mul, smul_smul]
  rw [inv_mul_cancel₀ hfac_ne, one_smul]

end BigLogarithmRegulator

/-! ### 5. Non-Isomorphic Rank-Two Crystalline Producers and Exceptional-Zero Sharpness -/

section RankTwoProducersAndSharpness

/-- Three-step decreasing Hodge filtration on $\mathbb{Q}^2$ with $\mathrm{Fil}^{\le 0} = \top$,
$\mathrm{Fil}^1 = \mathbb{Q} \cdot v$, and $\mathrm{Fil}^{\ge 2} = \bot$. -/
def rankTwoLineFiltration (v : Fin 2 → ℚ) : ℤ → Submodule ℚ (Fin 2 → ℚ) :=
  fun i ↦
    if i ≤ 0 then ⊤
    else if i = 1 then Submodule.span ℚ {v}
    else ⊥

theorem rankTwoLineFiltration_antitone (v : Fin 2 → ℚ) :
    Antitone (rankTwoLineFiltration v) := by
  intro i j hij
  by_cases hj0 : j ≤ 0
  · have hi0 : i ≤ 0 := le_trans hij hj0
    simp [rankTwoLineFiltration, hi0, hj0]
  · by_cases hj1 : j = 1
    · by_cases hi0 : i ≤ 0
      · simp [rankTwoLineFiltration, hi0, hj1]
      · have hi1 : i = 1 := by omega
        simp [rankTwoLineFiltration, hi1, hj1]
    · have hnj0 : ¬ j ≤ 0 := hj0
      have hnj1 : ¬ j = 1 := hj1
      simp [rankTwoLineFiltration, hnj0, hnj1]

/-- Explicit $2 \times 2$ $\mathbb{Q}$-linear endomorphism on $\mathbb{Q}^2$ with row entries
$((m_{00}, m_{01}), (m_{10}, m_{11}))$. -/
def mkRankTwoLinearMap (m00 m01 m10 m11 : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![m00 * x 0 + m01 * x 1, m10 * x 0 + m11 * x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · dsimp
      ring
    · dsimp
      ring
  map_smul' c x := by
    ext i
    fin_cases i
    · dsimp
      ring
    · dsimp
      ring

theorem mkRankTwo_diag_comp (a₁ a₂ b₁ b₂ : ℚ) (ha : a₁ * a₂ = 1) (hb : b₁ * b₂ = 1)
    (x : Fin 2 → ℚ) :
    mkRankTwoLinearMap a₁ 0 0 b₁ (mkRankTwoLinearMap a₂ 0 0 b₂ x) = x := by
  ext i
  fin_cases i
  · dsimp [mkRankTwoLinearMap]
    calc
      a₁ * (a₂ * x 0 + 0 * x 1) + 0 * (0 * x 0 + b₂ * x 1) = (a₁ * a₂) * x 0 := by ring
      _ = x 0 := by rw [ha, one_mul]
  · dsimp [mkRankTwoLinearMap]
    calc
      0 * (a₂ * x 0 + 0 * x 1) + b₁ * (0 * x 0 + b₂ * x 1) = (b₁ * b₂) * x 1 := by ring
      _ = x 1 := by rw [hb, one_mul]

/-- Diagonal rank-two $\mathbb{Q}$-linear Frobenius automorphism
$\varphi(x_0, x_1) = (a x_0, b x_1)$ for units $a, b \in \mathbb{Q}^\times$. -/
def diagRankTwoEquiv (a b : ℚˣ) : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  { mkRankTwoLinearMap (a : ℚ) 0 0 (b : ℚ) with
    invFun := mkRankTwoLinearMap ((a⁻¹ : ℚˣ) : ℚ) 0 0 ((b⁻¹ : ℚˣ) : ℚ)
    left_inv := mkRankTwo_diag_comp _ _ _ _ (Units.inv_mul a) (Units.inv_mul b)
    right_inv := mkRankTwo_diag_comp _ _ _ _ (Units.mul_inv a) (Units.mul_inv b) }

@[scoped simp] theorem diagRankTwoEquiv_apply (a b : ℚˣ) (x : Fin 2 → ℚ) :
    diagRankTwoEquiv a b x = ![(a : ℚ) * x 0, (b : ℚ) * x 1] := by
  ext i
  fin_cases i
  · change (a : ℚ) * x 0 + 0 * x 1 = (a : ℚ) * x 0
    ring
  · change 0 * x 0 + (b : ℚ) * x 1 = (b : ℚ) * x 1
    ring

/-- Constructor for a split rank-two quadratic crystalline filtered $\varphi$-module on
$\mathbb{Q}^2$ with diagonal Frobenius eigenvalues $(a, b)$ and Hodge line $\mathbb{Q} \cdot v$. -/
def mkSplitRankTwoModule (a b : ℚˣ) (v : Fin 2 → ℚ) :
    QuadraticCrystallineModule ℚ (Fin 2 → ℚ) where
  frobenius := diagRankTwoEquiv a b
  hodgeFil := rankTwoLineFiltration v
  hodgeFil_antitone := rankTwoLineFiltration_antitone v
  exhaustive_step := ⟨0, by simp [rankTwoLineFiltration]⟩
  separated_step := ⟨2, by simp [rankTwoLineFiltration]⟩
  traceScalar := (a : ℚ) + (b : ℚ)
  detUnit := a * b
  cayley_hamilton x := by
    rw [diagRankTwoEquiv_apply, diagRankTwoEquiv_apply]
    ext i
    fin_cases i
    · dsimp
      ring
    · dsimp
      ring

/-- Concrete non-zero unit $2 \in \mathbb{Q}^\times$. -/
def ratUnit2 : ℚˣ := Units.mk0 2 (by norm_num)
/-- Concrete non-zero unit $3 \in \mathbb{Q}^\times$. -/
def ratUnit3 : ℚˣ := Units.mk0 3 (by norm_num)
/-- Concrete non-zero unit $4 \in \mathbb{Q}^\times$. -/
def ratUnit4 : ℚˣ := Units.mk0 4 (by norm_num)
/-- Concrete non-zero unit $5 \in \mathbb{Q}^\times$. -/
def ratUnit5 : ℚˣ := Units.mk0 5 (by norm_num)
/-- Concrete non-zero unit $6 \in \mathbb{Q}^\times$. -/
def ratUnit6 : ℚˣ := Units.mk0 6 (by norm_num)
/-- Concrete non-zero unit $1/3 \in \mathbb{Q}^\times$. -/
def ratUnitThird : ℚˣ := Units.mk0 (1 / 3 : ℚ) (by norm_num)

/-- **Concrete Rank-2 Producer #1**: split non-scalar quadratic crystalline filtered
$\varphi$-module $Q_{\mathrm{ord}, 3}$ on $\mathbb{Q}^2$ with $\varphi(x_0, x_1) = (2 x_0, 5 x_1)$,
trace $7$, determinant $10$, and non-$\varphi$-stable 1-dimensional Hodge step
$\mathrm{Fil}^1 = \mathbb{Q} \cdot (1, 1)$. -/
def ordinaryRankTwoModule3 : QuadraticCrystallineModule ℚ (Fin 2 → ℚ) :=
  mkSplitRankTwoModule ratUnit2 ratUnit5 ![1, 1]

/-- Underlying split non-scalar `CrystallinePhiModule` producer on $\mathbb{Q}^2$ at $p = 3$. -/
def ordinaryPhiModule3 : CrystallinePhiModule ℚ (Fin 2 → ℚ) :=
  ordinaryRankTwoModule3.toCrystallinePhiModule

/-- The Frobenius operator on `ordinaryRankTwoModule3` is genuinely non-scalar and its degree-$1$
Hodge filtration line $\mathbb{Q} \cdot (1, 1)$ is not $\varphi$-stable. -/
theorem ordinaryRankTwoModule3_non_scalar :
    (∀ c : ℚ, ordinaryRankTwoModule3.frobenius.toLinearMap ≠ c • LinearMap.id) ∧
      ordinaryRankTwoModule3.frobenius ![1, 1] ∉ ordinaryRankTwoModule3.hodgeFil 1 := by
  constructor
  · intro c hc
    have h0 := congr_fun (LinearMap.congr_fun hc ![1, 1]) 0
    have h1 := congr_fun (LinearMap.congr_fun hc ![1, 1]) 1
    change (2 : ℚ) * 1 + 0 * 1 = c * 1 at h0
    change 0 * 1 + (5 : ℚ) * 1 = c * 1 at h1
    linarith
  · intro hmem
    have hfil : ordinaryRankTwoModule3.hodgeFil 1 = Submodule.span ℚ {(![1, 1] : Fin 2 → ℚ)} :=
      rfl
    rw [hfil, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    change c * 1 = (2 : ℚ) * 1 + 0 * 1 at h0
    change c * 1 = 0 * 1 + (5 : ℚ) * 1 at h1
    linarith

/-- For every integer twist $j \ge 1$, the quadratic Euler determinant $\Delta^+_{3, j}$ of
`ordinaryRankTwoModule3` is strictly positive. -/
theorem ordinaryRankTwoModule3_eulerDetScalar_pos {j : ℕ} (hj : 1 ≤ j) :
    0 < ordinaryRankTwoModule3.eulerDetScalar ratUnit3 (j : ℤ) := by
  have hpj : (3 : ℚ) ≤ (3 : ℚ) ^ j := by
    calc
      (3 : ℚ) = (3 : ℚ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℚ) ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hfac : ordinaryRankTwoModule3.eulerDetScalar ratUnit3 (j : ℤ) =
      (2 * (3 : ℚ) ^ j - 1) * (5 * (3 : ℚ) ^ j - 1) := by
    have hp1 : ((ratUnit3 ^ (j : ℤ) : ℚˣ) : ℚ) = (3 : ℚ) ^ j := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
    have hp2 : ((ratUnit3 ^ (2 * (j : ℤ)) : ℚˣ) : ℚ) = ((3 : ℚ) ^ j) ^ 2 := by
      have hmul : 2 * (j : ℤ) = ((2 * j : ℕ) : ℤ) := by omega
      rw [hmul, zpow_natCast, Units.val_pow_eq_pow_val, mul_comm 2 j, pow_mul]
      rfl
    rw [QuadraticCrystallineModule.eulerDetScalar, hp1, hp2]
    change 1 - ((2 : ℚ) + 5) * (3 : ℚ) ^ j + (2 * 5) * ((3 : ℚ) ^ j) ^ 2 = _
    ring
  rw [hfac]
  exact mul_pos (by linarith) (by linarith)

/-- Irreducible rank-two supersingular Frobenius automorphism
$\varphi(x_0, x_1) = (-5 x_1, x_0 + 2 x_1)$ on $\mathbb{Q}^2$ at $p = 5$. -/
def supersingularFrobeniusEquiv5 : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  { mkRankTwoLinearMap 0 (-5) 1 2 with
    invFun := mkRankTwoLinearMap (2 / 5) 1 (-1 / 5) 0
    left_inv := fun x ↦ by
      ext i
      fin_cases i
      · dsimp [mkRankTwoLinearMap]
        ring
      · dsimp [mkRankTwoLinearMap]
        ring
    right_inv := fun x ↦ by
      ext i
      fin_cases i
      · dsimp [mkRankTwoLinearMap]
        ring
      · dsimp [mkRankTwoLinearMap]
        ring }

@[scoped simp]
theorem supersingularFrobeniusEquiv5_apply (x : Fin 2 → ℚ) :
    supersingularFrobeniusEquiv5 x = ![-5 * x 1, x 0 + 2 * x 1] := by
  ext i
  fin_cases i
  · change 0 * x 0 + (-5) * x 1 = -5 * x 1
    ring
  · change 1 * x 0 + 2 * x 1 = x 0 + 2 * x 1
    ring

/-- **Concrete Rank-2 Producer #2**: irreducible supersingular quadratic crystalline filtered
$\varphi$-module $Q_{\mathrm{ss}, 5}$ on $\mathbb{Q}^2$ with
$\varphi(x_0, x_1) = (-5 x_1, x_0 + 2 x_1)$, trace $2$, determinant $5$, and Hodge line
$\mathrm{Fil}^1 = \mathbb{Q} \cdot (1, 0)$. -/
def supersingularRankTwoModule5 : QuadraticCrystallineModule ℚ (Fin 2 → ℚ) where
  frobenius := supersingularFrobeniusEquiv5
  hodgeFil := rankTwoLineFiltration ![1, 0]
  hodgeFil_antitone := rankTwoLineFiltration_antitone ![1, 0]
  exhaustive_step := ⟨0, by simp [rankTwoLineFiltration]⟩
  separated_step := ⟨2, by simp [rankTwoLineFiltration]⟩
  traceScalar := 2
  detUnit := ratUnit5
  cayley_hamilton x := by
    rw [supersingularFrobeniusEquiv5_apply, supersingularFrobeniusEquiv5_apply]
    ext i
    fin_cases i
    · dsimp [ratUnit5]
      ring
    · dsimp [ratUnit5]
      ring

/-- Underlying irreducible supersingular `CrystallinePhiModule` producer on $\mathbb{Q}^2$ at
$p = 5$. -/
def supersingularPhiModule5 : CrystallinePhiModule ℚ (Fin 2 → ℚ) :=
  supersingularRankTwoModule5.toCrystallinePhiModule

/-- Because $X^2 - 2X + 5 = (X - 1)^2 + 4 > 0$ on $\mathbb{Q}$, `supersingularRankTwoModule5`
admits no non-zero $\mathbb{Q}$-rational Frobenius eigenvector. -/
theorem supersingularRankTwoModule5_no_rational_eigenvector (lam : ℚ) (v : Fin 2 → ℚ)
    (hv : supersingularRankTwoModule5.frobenius v = lam • v) : v = 0 := by
  have h0 := congr_fun hv 0
  have h1 := congr_fun hv 1
  change 0 * v 0 + (-5) * v 1 = lam * v 0 at h0
  change 1 * v 0 + 2 * v 1 = lam * v 1 at h1
  have hquad : ((lam - 1) ^ 2 + 4) * v 1 = 0 := by
    calc
      ((lam - 1) ^ 2 + 4) * v 1 =
          lam * (lam * v 1 - 2 * v 1 - v 0) + (lam * v 0 + 5 * v 1) := by ring
      _ = lam * 0 + 0 := by
        rw [show lam * v 1 - 2 * v 1 - v 0 = 0 by linarith,
          show lam * v 0 + 5 * v 1 = 0 by linarith]
      _ = 0 := by ring
  have hpos : (lam - 1) ^ 2 + 4 > 0 := by positivity
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hquad).resolve_left (ne_of_gt hpos)
  rw [hv1] at h1
  have hv0 : v 0 = 0 := by linarith
  ext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- For every integer twist $j \ge 1$, the quadratic Euler determinant $\Delta^+_{5, j}$ of
`supersingularRankTwoModule5` satisfies $\Delta^+_{5, j} = (1 - 5^j)^2 + 4 \cdot 25^j > 0$. -/
theorem supersingularRankTwoModule5_eulerDetScalar_pos (j : ℕ) :
    0 < supersingularRankTwoModule5.eulerDetScalar ratUnit5 (j : ℤ) := by
  have hsq : supersingularRankTwoModule5.eulerDetScalar ratUnit5 (j : ℤ) =
      (1 - (5 : ℚ) ^ j) ^ 2 + 4 * ((5 : ℚ) ^ j) ^ 2 := by
    have hp1 : ((ratUnit5 ^ (j : ℤ) : ℚˣ) : ℚ) = (5 : ℚ) ^ j := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
    have hp2 : ((ratUnit5 ^ (2 * (j : ℤ)) : ℚˣ) : ℚ) = ((5 : ℚ) ^ j) ^ 2 := by
      have hmul : 2 * (j : ℤ) = ((2 * j : ℕ) : ℤ) := by omega
      rw [hmul, zpow_natCast, Units.val_pow_eq_pow_val, mul_comm 2 j, pow_mul]
      rfl
    rw [QuadraticCrystallineModule.eulerDetScalar, hp1, hp2]
    change 1 - 2 * (5 : ℚ) ^ j + 5 * ((5 : ℚ) ^ j) ^ 2 = _
    ring
  rw [hsq]
  have hp5 : (0 : ℚ) < (5 : ℚ) ^ j := by positivity
  positivity

/-- No $\varphi$-equivariant $\mathbb{Q}$-linear isomorphism exists between
`ordinaryRankTwoModule3` and `supersingularRankTwoModule5`. -/
theorem not_nonempty_phiLinearEquiv_ordinary3_supersingular5 :
    ¬ ∃ e : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ),
      ∀ x : Fin 2 → ℚ,
        e (ordinaryRankTwoModule3.frobenius x) = supersingularRankTwoModule5.frobenius (e x) := by
  rintro ⟨e, he⟩
  have heig : supersingularRankTwoModule5.frobenius (e ![1, 0]) = (2 : ℚ) • e ![1, 0] := by
    rw [← he ![1, 0], ← map_smul]
    congr 1
    ext i
    fin_cases i
    · change (2 : ℚ) * 1 + 0 * 0 = 2 * 1
      norm_num
    · change 0 * 1 + (5 : ℚ) * 0 = 2 * 0
      norm_num
  have hzero := supersingularRankTwoModule5_no_rational_eigenvector 2 (e ![1, 0]) heig
  have hx0 : (![1, 0] : Fin 2 → ℚ) = 0 := e.injective (hzero.trans e.map_zero.symm)
  have h10 : (1 : ℚ) = 0 := congr_fun hx0 0
  norm_num at h10

/-- Rank-two Coleman map on $\mathbb{Q}^2$ sending $(z_0, z_1) \mapsto
(z_0, 0) \otimes (1 + X)^2 + (0, z_1) \otimes (1 + X)^3$. -/
noncomputable def rankTwoModeColemanMap :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) ⊗[ℚ] Polynomial ℚ where
  toFun z :=
    (z 0) • ((![1, 0] : Fin 2 → ℚ) ⊗ₜ[ℚ] ((1 + Polynomial.X : Polynomial ℚ) ^ 2)) +
      (z 1) • ((![0, 1] : Fin 2 → ℚ) ⊗ₜ[ℚ] ((1 + Polynomial.X : Polynomial ℚ) ^ 3))
  map_add' z w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c z := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

/-- **Concrete BigLogarithmRegulator Producer #1** on `ordinaryRankTwoModule3` at $p = 3$,
$u_0 = 4$, and logarithmic order $h = 2$. -/
noncomputable def ordinaryRankTwoRegulator3 :
    BigLogarithmRegulator ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) where
  crystModule := ordinaryRankTwoModule3
  primeUnit := ratUnit3
  cycGenUnit := ratUnit4
  logOrder := 2
  colemanMap := rankTwoModeColemanMap

/-- **Concrete BigLogarithmRegulator Producer #2** on `supersingularRankTwoModule5` at $p = 5$,
$u_0 = 6$, and logarithmic order $h = 2$. -/
noncomputable def supersingularRankTwoRegulator5 :
    BigLogarithmRegulator ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) where
  crystModule := supersingularRankTwoModule5
  primeUnit := ratUnit5
  cycGenUnit := ratUnit6
  logOrder := 2
  colemanMap := rankTwoModeColemanMap

/-- **Sharpness Counterexample #1 (Exceptional Crystalline Eigenvalue)**: rank-two non-scalar
quadratic crystalline module at $p = 3$ with $\varphi(x_0, x_1) = (\frac{1}{3} x_0, 2 x_1)$ where
$\varphi(1, 0) = 3^{-1} (1, 0)$ creates an exceptional zero at twist $j = 1$. -/
def exceptionalRankTwoModule3 : QuadraticCrystallineModule ℚ (Fin 2 → ℚ) :=
  mkSplitRankTwoModule ratUnitThird ratUnit2 ![1, 1]

/-- At twist $j = 1$ and $p = 3$, the Euler determinant $\Delta^+_{3, 1}$ of
`exceptionalRankTwoModule3` vanishes. -/
theorem exceptionalRankTwoModule3_eulerDetScalar_eq_zero :
    exceptionalRankTwoModule3.eulerDetScalar ratUnit3 1 = 0 := by
  simp only [QuadraticCrystallineModule.eulerDetScalar, exceptionalRankTwoModule3,
    mkSplitRankTwoModule, ratUnitThird, ratUnit2, ratUnit3, zpow_one]
  norm_num

/-- At twist $j = 1$ and $p = 3$, the forward Euler operator $1 - 3^1 \varphi$ on
`exceptionalRankTwoModule3` annihilates $(1, 0) \ne 0$ and is therefore not injective. -/
theorem exceptionalRankTwoModule3_not_injective_forwardEulerOp :
    ¬ Function.Injective
      (exceptionalRankTwoModule3.toCrystallinePhiModule.forwardEulerOp ratUnit3 1) := by
  intro hinj
  have hker : exceptionalRankTwoModule3.toCrystallinePhiModule.forwardEulerOp ratUnit3 1
      ![1, 0] = 0 := by
    ext i
    fin_cases i
    · change (1 : ℚ) - (3 : ℚ) * ((1 / 3 : ℚ) * 1 + 0 * 0) = 0
      norm_num
    · change (0 : ℚ) - (3 : ℚ) * (0 * 1 + (2 : ℚ) * 0) = 0
      norm_num
  have hzero : (![1, 0] : Fin 2 → ℚ) = 0 := by
    apply hinj
    rw [hker, map_zero]
  have h10 : (1 : ℚ) = 0 := congr_fun hzero 0
  norm_num at h10

/-- **Sharpness Counterexample #2 (Subcritical Bernstein Degree Kernel)**: at logarithmic order
$h = 2$, the degree-$1$ mode $(1, 2) \otimes (1 + X)$ has twist-$1$ specialization $(4, 8) \ne 0$
yet maps to $0$ under $\mathrm{id}_{\mathbb{Q}^2} \otimes B_2$. -/
theorem ordinaryRankTwoRegulator3_subcritical_bigLogarithm_ker :
    cyclotomicSpec ratUnit4 1
        ((![1, 2] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 + Polynomial.X : Polynomial ℚ)) = ![4, 8] ∧
      cyclotomicSpec ratUnit4 1
          ((![1, 2] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 + Polynomial.X : Polynomial ℚ)) ≠ 0 ∧
      LinearMap.lTensor (Fin 2 → ℚ) (bernsteinLogOp ordinaryRankTwoRegulator3.logOrder)
        ((![1, 2] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 + Polynomial.X : Polynomial ℚ)) = 0 := by
  have heval : cyclotomicSpec ratUnit4 1
      ((![1, 2] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 + Polynomial.X : Polynomial ℚ)) = ![4, 8] := by
    rw [cyclotomicSpec_tmul, cyclotomicEvalHom_one_add_X]
    ext i
    fin_cases i
    · change (4 : ℚ) * 1 = 4
      norm_num
    · change (4 : ℚ) * 2 = 8
      norm_num
  refine ⟨heval, ?_, ?_⟩
  · rw [heval]
    intro hsp
    have h0 : (![4, 8] : Fin 2 → ℚ) 0 = 0 := congr_fun hsp 0
    norm_num at h0
  · rw [LinearMap.lTensor_tmul]
    have hord : ordinaryRankTwoRegulator3.logOrder = 2 := rfl
    have h1 : (1 + Polynomial.X : Polynomial ℚ) = (1 + Polynomial.X : Polynomial ℚ) ^ 1 := by
      rw [pow_one]
    rw [hord, h1, bernsteinLogOp_one_add_X_pow]
    simp

end RankTwoProducersAndSharpness

end PadicHodge.PerrinRiouLogarithm
