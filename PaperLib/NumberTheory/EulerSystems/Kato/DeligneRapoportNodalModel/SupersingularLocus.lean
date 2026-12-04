/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TateNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree

/-!
# Kronecker Mod-$p$ Nodal Transversality, Supersingular $j$-Locus, and Node Thicknesses

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]` only), this module
establishes the characteristic-$p$ algebraic geometry of the Deligne--Rapoport special fiber:

1. **Kronecker Mod-$p$ Nodal Curve & Transversality** (`kroneckerModPPoly`, `kroneckerModPBivar`,
   `kroneckerModP_branch_inter_iff`, `kroneckerModP_jacobian_det_eq_one`,
   `kroneckerModP_local_expansion_at_node`, `kroneckerModP_hessian_det_eq_neg_one`,
   `kroneckerModPBranchIdealQuotientEquiv`): decomposes $\overline{\Phi}_p(X, Y) = (Y - X^p)
   (Y^p - X)$, proves Jacobian det $1$, Hessian det $-1$, and reduced intersection ring
   $k[X, Y]/(Y - X^p, Y^p - X) \simeq_k k[X]/(X^{p^2} - X)$.
2. **Supersingular Locus $\mathrm{SS}_p$ Over $\overline{\mathbb{F}}_p$** (`SupersingularJLocus`,
   `j_pow_sq_eq_of_isSupersingular`, `finite_supersingularJLocus`, `legendreHassePoly`,
   `nonempty_supersingularJLocus`, `supersingularJFrobPerm`): proves $E^{(p^2)} \cong E$ and
   $j(E)^{p^2} = j(E)$, finiteness $|\mathrm{SS}_p| \le p^2$, strict involutivity of Frobenius,
   and nonemptiness for all primes $p$ via $j = 0$ ($p = 2$) and the Legendre Hasse polynomial.
3. **Exact Coarse Node Thicknesses & Fine-Level Rigidity** (`coarseNodeThickness`,
   `coarseNodeThickness_trichotomy`, `coarseNodeThickness_frobPerm`,
   `pointedStabilizer_eq_bot_of_four_le`): proves $e_x = |\mathrm{Aut}(E_x)| / 2 \in \{1, 2, 3\}$
   ($p \ge 5$) with Frobenius invariance, and $\mathrm{Aut}(E, P) = \{1\}$ ($e_x = 1$) for
   $M \ge 4$.
-/

public section
noncomputable section

open Matrix MvPolynomial Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve
open scoped Matrix

namespace PaperLib.NumberTheory.EulerSystems.Kato.DeligneRapoportNodalModel

/-! ### 1. Kronecker Mod-$p$ Nodal Polynomial and Algebraic Transversality -/

section KroneckerTransversality

/-- The Kronecker mod-$p$ nodal polynomial $\overline{\Phi}_p(X, Y) = (Y - X^p)(Y^p - X)$ in
`MvPolynomial (Fin 2) k`, where variable `0` is $X$ and variable `1` is $Y$. -/
@[expose] def kroneckerModPPoly (p : ℕ) (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  (MvPolynomial.X 1 - MvPolynomial.X 0 ^ p) * (MvPolynomial.X 1 ^ p - MvPolynomial.X 0)

/-- The Kronecker mod-$p$ nodal polynomial as a bivariate polynomial `(ZMod p)[X][X]`, matching
Kronecker's congruence $\Phi_p(X, Y) \equiv (Y - X^p)(Y^p - X) \pmod p$. -/
@[expose] def kroneckerModPBivar (p : ℕ) : (ZMod p)[X][X] :=
  (Polynomial.X - Polynomial.C (Polynomial.X ^ p)) *
    (Polynomial.X ^ p - Polynomial.C Polynomial.X)

/-- First branch equation $F_0(X, Y) = Y - X^p$ (Frobenius component $C_0$). -/
@[expose] def kroneckerFrobBranch (p : ℕ) (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 - MvPolynomial.X 0 ^ p

/-- Second branch equation $F_1(X, Y) = Y^p - X$ (Verschiebung component $C_1$). -/
@[expose] def kroneckerVerBranch (p : ℕ) (k : Type*) [CommRing k] : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ p - MvPolynomial.X 0

theorem kroneckerModPPoly_eq_mul (p : ℕ) (k : Type*) [CommRing k] :
    kroneckerModPPoly p k = kroneckerFrobBranch p k * kroneckerVerBranch p k := rfl

/-- Evaluating $\overline{\Phi}_p(X, Y)$ at $(x, y)$ gives $(y - x^p)(y^p - x)$. -/
theorem kroneckerModPPoly_eval (p : ℕ) {k : Type*} [CommRing k] (x y : k) :
    MvPolynomial.eval ![x, y] (kroneckerModPPoly p k) = (y - x ^ p) * (y ^ p - x) := by
  simp [kroneckerModPPoly]

/-- **Irreducible Branch Decomposition**: over any integral domain $k$, $(x, y)$ lies on the
Kronecker mod-$p$ nodal curve iff it lies on the Frobenius branch $y = x^p$ or the Verschiebung
branch $x = y^p$. -/
theorem kroneckerModPPoly_eval_eq_zero_iff (p : ℕ) {k : Type*} [CommRing k] [IsDomain k]
    (x y : k) :
    MvPolynomial.eval ![x, y] (kroneckerModPPoly p k) = 0 ↔ y = x ^ p ∨ x = y ^ p := by
  rw [kroneckerModPPoly_eval, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := x)]

/-- **Exact Crossing Locus and Atkin--Lehner / Frobenius Compatibility**:
$(x, y)$ lies in the intersection of the Frobenius and Verschiebung branches iff $y = x^p$ and
$x^{p^2} = x$ (so every crossing point is $\mathbb{F}_{p^2}$-rational and Atkin--Lehner
$(x, y) \mapsto (y, x)$ restricts to the Frobenius involution $x \mapsto x^p$). -/
theorem kroneckerModP_branch_inter_iff (p : ℕ) {k : Type*} [CommRing k] (x y : k) :
    (MvPolynomial.eval ![x, y] (kroneckerFrobBranch p k) = 0 ∧
      MvPolynomial.eval ![x, y] (kroneckerVerBranch p k) = 0) ↔
      (y = x ^ p ∧ x ^ (p ^ 2) = x) := by
  simp only [kroneckerFrobBranch, kroneckerVerBranch, map_sub, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_eq_zero]
  constructor
  · rintro ⟨hy, hx⟩
    refine ⟨hy, ?_⟩
    rw [sq, pow_mul, ← hy, hx]
  · rintro ⟨hy, hx2⟩
    refine ⟨hy, ?_⟩
    rw [hy, ← pow_mul, ← sq, hx2]

/-- In characteristic $p$, every partial derivative of a $p$-th power vanishes. -/
private theorem pderiv_X_pow_charP (p : ℕ) {k : Type*} [CommRing k] [CharP k p] (i j : Fin 2) :
    MvPolynomial.pderiv i (MvPolynomial.X j ^ p : MvPolynomial (Fin 2) k) = 0 := by
  rw [Derivation.leibniz_pow]
  have hp0 : (p : MvPolynomial (Fin 2) k) = 0 := by
    rw [← map_natCast MvPolynomial.C, CharP.cast_eq_zero k p, map_zero]
  rw [nsmul_eq_mul, hp0, zero_mul]

/-- The $2 \times 2$ Jacobian matrix of the two Kronecker branch equations
$(F_0, F_1) = (Y - X^p, Y^p - X)$. -/
@[expose] def kroneckerBranchJacobian (p : ℕ) (k : Type*) [CommRing k] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  !![MvPolynomial.pderiv 0 (kroneckerFrobBranch p k),
     MvPolynomial.pderiv 1 (kroneckerFrobBranch p k);
     MvPolynomial.pderiv 0 (kroneckerVerBranch p k),
     MvPolynomial.pderiv 1 (kroneckerVerBranch p k)]

/-- **Strict Algebraic Transversality of the Two Kronecker Branches**:
in characteristic $p$, the Jacobian matrix of $(Y - X^p, Y^p - X)$ is identically
$\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ with determinant $1 \in k^\times$. -/
theorem kroneckerModP_jacobian_det_eq_one (p : ℕ) {k : Type*} [CommRing k] [CharP k p] :
    kroneckerBranchJacobian p k = !![(0 : MvPolynomial (Fin 2) k), 1; -1, 0] ∧
      (kroneckerBranchJacobian p k).det = 1 := by
  have hmat : kroneckerBranchJacobian p k = !![(0 : MvPolynomial (Fin 2) k), 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kroneckerBranchJacobian, kroneckerFrobBranch, kroneckerVerBranch,
        pderiv_X_pow_charP p, MvPolynomial.pderiv_X]
  refine ⟨hmat, ?_⟩
  rw [hmat, Matrix.det_fin_two]
  simp

/-- **Local Nodal Taylor Expansion at Every Crossing Point $(x_0, y_0)$**:
in prime characteristic $p$, translating coordinates $(x, y) = (x_0 + u, y_0 + v)$ at any branch
intersection ($y_0 = x_0^p$, $x_0 = y_0^p$) transforms $\overline{\Phi}_p$ into
$$(v - u^p)(v^p - u) = -u v + u^{p+1} + v^{p+1} - u^p v^p,$$
exhibiting the ordinary double-point tangent cone $u v = 0$. -/
theorem kroneckerModP_local_expansion_at_node (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] {x₀ y₀ : k} (hy₀ : y₀ = x₀ ^ p) (hx₀ : x₀ = y₀ ^ p) (u v : k) :
    MvPolynomial.eval ![x₀ + u, y₀ + v] (kroneckerModPPoly p k) =
      -(u * v) + u ^ (p + 1) + v ^ (p + 1) - u ^ p * v ^ p := by
  rw [kroneckerModPPoly_eval, add_pow_char, add_pow_char, ← hy₀, ← hx₀]
  have h1 : y₀ + v - (y₀ + u ^ p) = v - u ^ p := by ring
  have h2 : x₀ + v ^ p - (x₀ + u) = v ^ p - u := by ring
  rw [h1, h2, pow_succ u p, pow_succ v p]
  ring

/-- The $2 \times 2$ Hessian matrix of $\overline{\Phi}_p(X, Y)$ in `MvPolynomial (Fin 2) k`. -/
@[expose] def kroneckerModPHessian (p : ℕ) (k : Type*) [CommRing k] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv i (MvPolynomial.pderiv j (kroneckerModPPoly p k))

/-- **Non-Degenerate Ordinary Double Point (Morse Node) Criterion**:
in characteristic $p$, the Hessian matrix of $\overline{\Phi}_p(X, Y)$ is identically
$\begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$ with determinant $-1$ (invertible in every
characteristic-$p$ field). -/
theorem kroneckerModP_hessian_det_eq_neg_one (p : ℕ) {k : Type*} [CommRing k] [CharP k p] :
    kroneckerModPHessian p k = !![(0 : MvPolynomial (Fin 2) k), -1; -1, 0] ∧
      (kroneckerModPHessian p k).det = -1 := by
  have hd0 : MvPolynomial.pderiv 0 (kroneckerModPPoly p k) = -(kroneckerFrobBranch p k) := by
    rw [kroneckerModPPoly_eq_mul, Derivation.leibniz, kroneckerFrobBranch, kroneckerVerBranch]
    simp [pderiv_X_pow_charP p, MvPolynomial.pderiv_X]
  have hd1 : MvPolynomial.pderiv 1 (kroneckerModPPoly p k) = kroneckerVerBranch p k := by
    rw [kroneckerModPPoly_eq_mul, Derivation.leibniz, kroneckerFrobBranch, kroneckerVerBranch]
    simp [pderiv_X_pow_charP p, MvPolynomial.pderiv_X]
  have hmat : kroneckerModPHessian p k = !![(0 : MvPolynomial (Fin 2) k), -1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kroneckerModPHessian, hd0, hd1, kroneckerFrobBranch, kroneckerVerBranch,
        pderiv_X_pow_charP p, MvPolynomial.pderiv_X]
  refine ⟨hmat, ?_⟩
  rw [hmat, Matrix.det_fin_two]
  simp

/-- **Scheme-Theoretic Transverse Intersection Ring Isomorphism**:
$k[X, Y] / (Y - X^p, Y^p - X) \simeq_k k[X] / (X^{p^2} - X)$, and in characteristic $p$ the
defining polynomial $X^{p^2} - X$ has derivative $-1$ (hence is separable / reduced, certifying
intersection multiplicity $1$ at every crossing point). -/
def kroneckerModPBranchIdealQuotientEquiv (p : ℕ) (k : Type*) [CommRing k] :
    (MvPolynomial (Fin 2) k ⧸
        Ideal.span ({kroneckerFrobBranch p k, kroneckerVerBranch p k} :
          Set (MvPolynomial (Fin 2) k))) ≃ₐ[k]
      (k[X] ⧸ Ideal.span ({Polynomial.X ^ (p ^ 2) - Polynomial.X} : Set k[X])) := by
  let I : Ideal (MvPolynomial (Fin 2) k) :=
    Ideal.span {kroneckerFrobBranch p k, kroneckerVerBranch p k}
  let J : Ideal k[X] := Ideal.span {Polynomial.X ^ (p ^ 2) - Polynomial.X}
  let φ : MvPolynomial (Fin 2) k →ₐ[k] k[X] ⧸ J :=
    (Ideal.Quotient.mkₐ k J).comp (MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ p])
  have hφ_ker : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    have hle : I ≤ RingHom.ker φ.toRingHom := by
      rw [Ideal.span_le]
      intro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hf with rfl | rfl
      · simp [φ, kroneckerFrobBranch]
      · simp only [φ, kroneckerVerBranch, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.comp_apply, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val_zero, Ideal.Quotient.mkₐ_eq_mk]
        rw [← pow_mul, ← sq, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
    exact hle ha
  let ψ : k[X] →ₐ[k] MvPolynomial (Fin 2) k ⧸ I :=
    (Ideal.Quotient.mkₐ k I).comp (Polynomial.aeval (MvPolynomial.X 0))
  have hψ_ker : ∀ a ∈ J, ψ a = 0 := by
    intro a ha
    have hle : J ≤ RingHom.ker ψ.toRingHom := by
      rw [Ideal.span_le]
      intro f hf
      simp only [Set.mem_singleton_iff] at hf
      subst hf
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, map_sub, map_pow,
        Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hf0 : MvPolynomial.X 1 - MvPolynomial.X 0 ^ p ∈ I :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hf1 : MvPolynomial.X 1 ^ p - MvPolynomial.X 0 ∈ I :=
        Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hpow : MvPolynomial.X 1 ^ p - (MvPolynomial.X 0 ^ p) ^ p ∈ I := by
        obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
          (MvPolynomial.X 0 ^ p) p
        rw [hq]
        exact Ideal.mul_mem_right q I hf0
      have hsub :
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ p) ^ p - MvPolynomial.X 0 =
          (MvPolynomial.X 1 ^ p - MvPolynomial.X 0) -
            (MvPolynomial.X 1 ^ p - (MvPolynomial.X 0 ^ p) ^ p) := by ring
      rw [sq, pow_mul, hsub]
      exact I.sub_mem hf1 hpow
    exact hle ha
  have hφ_mk : ∀ x, Ideal.Quotient.liftₐ I φ hφ_ker (Ideal.Quotient.mkₐ k I x) = φ x :=
    fun _ ↦ rfl
  have hψ_mk : ∀ x, Ideal.Quotient.liftₐ J ψ hψ_ker (Ideal.Quotient.mkₐ k J x) = ψ x :=
    fun _ ↦ rfl
  refine AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ I φ hφ_ker)
    (Ideal.Quotient.liftₐ J ψ hψ_ker) ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change Ideal.Quotient.liftₐ I φ hφ_ker
        (Ideal.Quotient.liftₐ J ψ hψ_ker (Ideal.Quotient.mkₐ k J Polynomial.X)) =
      Ideal.Quotient.mkₐ k J Polynomial.X
    rw [hψ_mk]
    simp only [ψ, AlgHom.comp_apply, Polynomial.aeval_X, hφ_mk, φ, MvPolynomial.aeval_X,
      Matrix.cons_val_zero]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change Ideal.Quotient.liftₐ J ψ hψ_ker
          (Ideal.Quotient.liftₐ I φ hφ_ker (Ideal.Quotient.mkₐ k I (MvPolynomial.X 0))) =
        Ideal.Quotient.mkₐ k I (MvPolynomial.X 0)
      rw [hφ_mk]
      simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero, hψ_mk, ψ,
        Polynomial.aeval_X]
    · change Ideal.Quotient.liftₐ J ψ hψ_ker
          (Ideal.Quotient.liftₐ I φ hφ_ker (Ideal.Quotient.mkₐ k I (MvPolynomial.X 1))) =
        Ideal.Quotient.mkₐ k I (MvPolynomial.X 1)
      rw [hφ_mk]
      simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, hψ_mk, ψ, map_pow, Polynomial.aeval_X]
      change Ideal.Quotient.mk I (MvPolynomial.X 0 ^ p) = Ideal.Quotient.mk I (MvPolynomial.X 1)
      symm
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert _ _)

/-- In characteristic $p$, $(X^{p^2} - X)' = -1$, certifying that the scheme-theoretic
intersection $k[X]/(X^{p^2} - X)$ of the two Kronecker branches is étale / reduced. -/
theorem derivative_X_pow_sq_sub_X_charP (p : ℕ) {k : Type*} [CommRing k] [CharP k p] :
    Polynomial.derivative (Polynomial.X ^ (p ^ 2) - Polynomial.X : k[X]) = -1 := by
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
  have hp2 : ((p ^ 2 : ℕ) : k) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow (by decide : 2 ≠ 0)]
  rw [hp2, map_zero, zero_mul, zero_sub]

/-- **Integral Kronecker Lift Compatibility**: any integral polynomial $\Phi \in \mathbb{Z}[X][Y]$
satisfying Kronecker's congruence $\Phi \bmod p = (Y - X^p)(Y^p - X)$ agrees identically with
`kroneckerModPBivar p` modulo $p$. -/
theorem kroneckerModPBivar_eq_of_congruence {p : ℕ} {Φ : ℤ[X][X]}
    (hΦ : Φ.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) =
      (Polynomial.X - Polynomial.C (Polynomial.X ^ p)) *
        (Polynomial.X ^ p - Polynomial.C Polynomial.X)) :
    Φ.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) = kroneckerModPBivar p := hΦ

end KroneckerTransversality

/-! ### 2. Supersingular Locus Over $\overline{\mathbb{F}}_p$: $j^{p^2} = j$, Finiteness,
and Nonemptiness -/

section SupersingularJInvariantLocus

/-- **Deuring's Frobenius-Squared Isomorphism on Supersingular Curves**:
for any prime $p$ and any supersingular elliptic curve $W$ over a field $k$ of characteristic $p$,
$W^{(p^2)} \cong W$ via an admissible change of variables `C : VariableChange k` satisfying
`C • W.map (iterateFrobenius k p 2) = W`. -/
theorem exists_variableChange_iterateFrobenius_two_of_isSupersingular {k : Type*} [Field k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] (W : WeierstrassCurve k) [W.IsElliptic]
    (hss : W.IsSupersingular p) :
    ∃ C : VariableChange k, C • W.map (iterateFrobenius k p 2) = W := by
  have : ExpChar k p := .prime hp.out
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set φ := mulByIntIsogenyOfNeZero W.toAffine hpZ
  have hsep : φ.separableDegree = 1 :=
    (W.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p).mp hss
  have hinsep : φ.inseparableDegree = p ^ 2 := by
    have hmul := φ.separableDegree_mul_inseparableDegree
    rw [hsep, one_mul, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast] at hmul
    exact hmul
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hinsep
  have : Algebra.IsSeparable χ.fieldPullback.fieldRange
      (W.toAffine.map (iterateFrobenius k p 2)).FunctionField :=
    isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hinsep hχ
  have hdegχ : χ.degree = 1 :=
    (degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ).trans hsep
  obtain ⟨C, hC, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hdegχ
  exact ⟨C, hC⟩

/-- **Deuring's Theorem ($j(E) \in \mathbb{F}_{p^2}$)**:
every supersingular elliptic curve $W$ over a field $k$ of prime characteristic $p$ satisfies
$j(W)^{p^2} = j(W)$. -/
theorem j_pow_sq_eq_of_isSupersingular {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (W : WeierstrassCurve k) [W.IsElliptic] (hss : W.IsSupersingular p) :
    W.j ^ (p ^ 2) = W.j := by
  obtain ⟨C, hC⟩ := exists_variableChange_iterateFrobenius_two_of_isSupersingular p W hss
  have hj1 : (C • W.map (iterateFrobenius k p 2)).j = W.j := by
    rw [WeierstrassCurve.j, WeierstrassCurve.j, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', WeierstrassCurve.coe_Δ', hC]
  rw [WeierstrassCurve.variableChange_j, WeierstrassCurve.map_j, iterateFrobenius_def] at hj1
  exact hj1

/-- The concrete supersingular $j$-invariant locus $\mathrm{SS}_p \subseteq \overline{\mathbb{F}}_p$
for a rational prime $p$. -/
@[expose] def SupersingularJLocus (p : ℕ) [Fact p.Prime] : Set (AlgebraicClosure (ZMod p)) :=
  {j | ∃ (W : WeierstrassCurve (AlgebraicClosure (ZMod p))) (_ : W.IsElliptic),
    W.IsSupersingular p ∧ W.j = j}

/-- Every supersingular $j$-invariant lies in $\mathbb{F}_{p^2}$ (i.e., satisfies $j^{p^2} = j$). -/
theorem mem_supersingularJLocus_pow_sq {p : ℕ} [Fact p.Prime]
    {j : AlgebraicClosure (ZMod p)} (hj : j ∈ SupersingularJLocus p) :
    j ^ (p ^ 2) = j := by
  obtain ⟨W, _, hss, rfl⟩ := hj
  exact j_pow_sq_eq_of_isSupersingular p W hss

/-- **Finiteness of $\mathrm{SS}_p$ (and Cardinality Bound $|\mathrm{SS}_p| \le p^2$)**:
every $j \in \mathrm{SS}_p$ is a root of $X^{p^2} - X \in \overline{\mathbb{F}}_p[X]$. -/
theorem finite_supersingularJLocus (p : ℕ) [hp : Fact p.Prime] :
    (SupersingularJLocus p).Finite := by
  let P : (AlgebraicClosure (ZMod p))[X] := Polynomial.X ^ (p ^ 2) - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : (AlgebraicClosure (ZMod p))[X] ↦ q.coeff (p ^ 2)) h0
    have hgt : 1 < p ^ 2 := by nlinarith [hp.out.two_le]
    have hne : 1 ≠ p ^ 2 := by omega
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte, hne, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  refine (Polynomial.finite_setOfPred_isRoot hP_ne).subset fun j hj ↦ ?_
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  exact sub_eq_zero.mpr (mem_supersingularJLocus_pow_sq hj)

/-- Canonical `Fintype` instance on `SupersingularJLocus p`. -/
instance fintypeSupersingularJLocus (p : ℕ) [Fact p.Prime] :
    Fintype (SupersingularJLocus p) :=
  (finite_supersingularJLocus p).fintype

/-- Cardinality upper bound $|\mathrm{SS}_p| \le p^2$. -/
theorem card_supersingularJLocus_le (p : ℕ) [hp : Fact p.Prime] :
    Fintype.card (SupersingularJLocus p) ≤ p ^ 2 := by
  classical
  let P : (AlgebraicClosure (ZMod p))[X] := Polynomial.X ^ (p ^ 2) - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : (AlgebraicClosure (ZMod p))[X] ↦ q.coeff (p ^ 2)) h0
    have hgt : 1 < p ^ 2 := by nlinarith [hp.out.two_le]
    have hne : 1 ≠ p ^ 2 := by omega
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte, hne, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg : P.natDegree ≤ p ^ 2 := by
    have hle1 : (Polynomial.X ^ (p ^ 2) : (AlgebraicClosure (ZMod p))[X]).natDegree ≤ p ^ 2 :=
      Polynomial.natDegree_X_pow_le (p ^ 2)
    have hle2 : (Polynomial.X : (AlgebraicClosure (ZMod p))[X]).natDegree ≤ p ^ 2 := by
      have : 1 ≤ p ^ 2 := by nlinarith [hp.out.two_le]
      exact (Polynomial.natDegree_X_le).trans this
    exact (Polynomial.natDegree_sub_le_of_le hle1 hle2).trans (max_le le_rfl le_rfl)
  have hsub :
      (Finset.univ.image (Subtype.val : SupersingularJLocus p → _)) ⊆ P.roots.toFinset := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨j', hj'⟩, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr (mem_supersingularJLocus_pow_sq hj')
  calc Fintype.card (SupersingularJLocus p)
      = (Finset.univ.image (Subtype.val : SupersingularJLocus p → _)).card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ p ^ 2 := hdeg

/-! #### Elementary Legendre Hasse Polynomial and Nonemptiness at Every Prime $p$ -/

/-- The classical Legendre Hasse polynomial
$$H_p(T) = (-1)^m \sum_{i = 0}^{m} \binom{m}{i}^2 T^i, \qquad m = \frac{p - 1}{2},$$
controlling supersingularity of Legendre curves $E_\lambda : y^2 = x(x - 1)(x - \lambda)$ in odd
prime characteristic $p$. -/
@[expose] def legendreHassePoly (p : ℕ) (k : Type*) [CommRing k] : k[X] :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
    Polynomial.C ((-1 : k) ^ ((p - 1) / 2) * (((p - 1) / 2).choose i : k) ^ 2) *
      Polynomial.X ^ i

private theorem two_mul_half_pred_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) = p - 1 := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two hp2
  omega

private theorem neg_one_pow_ne_zero {k : Type*} [CommRing k] [Nontrivial k] (n : ℕ) :
    (-1 : k) ^ n ≠ 0 := by
  intro h0
  have h1 : ((-1 : k) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at h1
  exact zero_ne_one h1

/-- `legendreHassePoly p k` has exact degree $(p - 1) / 2$ over any nontrivial ring. -/
theorem natDegree_legendreHassePoly (p : ℕ) (k : Type*) [CommRing k] [Nontrivial k] :
    (legendreHassePoly p k).natDegree = (p - 1) / 2 := by
  set m := (p - 1) / 2
  have hcoeff : (legendreHassePoly p k).coeff m ≠ 0 := by
    rw [legendreHassePoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow]
      simp only [↓reduceIte, m, Nat.choose_self, Nat.cast_one, one_pow, mul_one]
      exact neg_one_pow_ne_zero (k := k) ((p - 1) / 2)
    · intro i _ him
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm him)]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  have hle : (legendreHassePoly p k).natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans him
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)

/-- `legendreHassePoly p k` does not vanish at `0`. -/
theorem legendreHassePoly_eval_zero_ne_zero (p : ℕ) {k : Type*} [CommRing k] [Nontrivial k] :
    (legendreHassePoly p k).eval 0 ≠ 0 := by
  rw [legendreHassePoly, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
  · simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, pow_zero]
    exact neg_one_pow_ne_zero _
  · intro i _ hi0; simp [zero_pow hi0]
  · intro h; simp at h

/-- `legendreHassePoly p k` does not vanish at `1` in odd prime characteristic $p$. -/
theorem legendreHassePoly_eval_one_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : Type*} [CommRing k] [IsDomain k] [CharP k p] :
    (legendreHassePoly p k).eval 1 ≠ 0 := by
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := two_mul_half_pred_of_odd_prime hp.out hp2
  rw [legendreHassePoly, ← Polynomial.coe_evalRingHom, map_sum]
  have hsum : (∑ i ∈ Finset.range (m + 1),
      (Polynomial.evalRingHom (1 : k))
        (Polynomial.C ((-1 : k) ^ m * (m.choose i : k) ^ 2) * Polynomial.X ^ i)) =
      (-1 : k) ^ m * ((∑ i ∈ Finset.range (m + 1), m.choose i ^ 2 : ℕ) : k) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum]
  have hvand : ∑ i ∈ Finset.range (m + 1), m.choose i ^ 2 = (2 * m).choose m := by
    rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.choose_symm him, sq]
  rw [hvand, hm2]
  refine mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)) ?_
  intro h0
  have hdvd : p ∣ (p - 1).choose m := (CharP.cast_eq_zero_iff k p _).mp h0
  have hfac := Nat.choose_mul_factorial_mul_factorial (show m ≤ p - 1 by omega)
  have hdvd_fac : p ∣ (p - 1).factorial := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hnot : ¬ p ∣ (p - 1).factorial := by
    rw [Nat.Prime.dvd_factorial hp.out]
    have := hp.out.pos
    omega
  exact hnot hdvd_fac

/-- Exact coefficient identity: the $(p - 1)$-th coefficient of $(X(X - 1)(X - \lambda))^{(p-1)/2}$
equals $H_p(\lambda)$. -/
theorem coeff_legendre_cubic_pow (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {k : Type*}
    [CommRing k] (l : k) :
    ((Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l)) ^ ((p - 1) / 2)).coeff
        (p - 1) =
      (legendreHassePoly p k).eval l := by
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := two_mul_half_pred_of_odd_prime hp.out hp2
  have hfac : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l)) ^ m =
      Polynomial.X ^ m * ((Polynomial.X - 1) ^ m * (Polynomial.X - Polynomial.C l) ^ m) := by
    rw [mul_pow, mul_pow, mul_assoc]
  rw [hfac, ← hm2, two_mul, Polynomial.coeff_X_pow_mul]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsubC (c : k) (a : ℕ) (ha : a ≤ m) :
      ((Polynomial.X - Polynomial.C c) ^ m).coeff a = (-c) ^ (m - a) * (m.choose a : k) := by
    rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
    have hterm (j : ℕ) :
        (Polynomial.X ^ j * (-Polynomial.C c) ^ (m - j) * (m.choose j : k[X])).coeff a =
          (Polynomial.C ((-c) ^ (m - j) * (m.choose j : k)) * Polynomial.X ^ j).coeff a := by
      congr 1
      rw [map_mul, map_pow, map_neg, map_natCast]
      ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single a]
    · rw [Polynomial.coeff_C_mul_X_pow]
      simp
    · intro j _ hja
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hja)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) h
  have hsub1 (a : ℕ) (ha : a ≤ m) :
      ((Polynomial.X - 1 : k[X]) ^ m).coeff a = (-1 : k) ^ (m - a) * (m.choose a : k) := by
    simpa only [map_one] using hsubC (1 : k) a ha
  rw [legendreHassePoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hbm : m - a ≤ m := Nat.sub_le m a
  dsimp only
  rw [hsub1 a ham, hsubC l (m - a) hbm, Nat.sub_sub_self ham, Nat.choose_symm ham]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hneg : (-l) ^ a = (-1 : k) ^ a * l ^ a := by rw [neg_eq_neg_one_mul, mul_pow]
  have hpow : (-1 : k) ^ (m - a) * (-1 : k) ^ a = (-1 : k) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel ham]
  rw [hneg]
  calc (-1 : k) ^ (m - a) * (m.choose a : k) * ((-1 : k) ^ a * l ^ a * (m.choose a : k))
      = ((-1 : k) ^ (m - a) * (-1 : k) ^ a) * (m.choose a : k) ^ 2 * l ^ a := by ring
    _ = (-1 : k) ^ m * (m.choose a : k) ^ 2 * l ^ a := by rw [hpow]

/-- Over a finite field $K$ of odd order $q$ with $2 \neq 0$, the number of solutions $y \in K$ to
$y^2 = a$ equals $1 + a^{(q - 1) / 2}$ in $K$. -/
private theorem card_sq_eq_in_finiteField {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hodd : Odd (Fintype.card K)) (hchar2 : (2 : K) ≠ 0) (a : K) :
    ((Finset.univ.filter fun y : K ↦ y ^ 2 = a).card : K) =
      1 + a ^ ((Fintype.card K - 1) / 2) := by
  set q := Fintype.card K
  have hq2 : 2 * ((q - 1) / 2) = q - 1 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hhalf_pos : 0 < (q - 1) / 2 := by
    have h2 := Fintype.one_lt_card (α := K)
    obtain ⟨t, ht⟩ := hodd
    omega
  by_cases ha : a = 0
  · subst ha
    have hfilt : (Finset.univ.filter fun y : K ↦ y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton, zero_pow hhalf_pos.ne', Nat.cast_one, add_zero]
  · by_cases hsq : IsSquare a
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h ↦ ha (by rw [hr, h, mul_zero])
      have hrneg : r ≠ -r := fun h ↦ hr0 (by
        have : (2 : K) * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left hchar2)
      have hfilt : (Finset.univ.filter fun y : K ↦ y ^ 2 = a) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hrneg]
      have hpow : a ^ ((q - 1) / 2) = 1 := by
        rw [hr, ← sq, ← pow_mul, hq2]
        exact FiniteField.pow_card_sub_one_eq_one r hr0
      rw [hpow, Nat.cast_ofNat]
      ring
    · have hfilt : (Finset.univ.filter fun y : K ↦ y ^ 2 = a) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      have hsq1 : (a ^ ((q - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, hq2]
        exact FiniteField.pow_card_sub_one_eq_one a ha
      have hne1 : a ^ ((q - 1) / 2) ≠ 1 := by
        intro h1
        have : IsCyclic Kˣ := inferInstance
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha))
        have hg_ord : orderOf g = q - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            Fintype.card_units]
        have hgp : g ^ ((((q - 1) / 2 : ℕ) : ℤ) * k) = 1 := by
          have h1' : (Units.mk0 a ha) ^ ((q - 1) / 2) = 1 := Units.ext (by simpa using h1)
          rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm] at h1'
          exact h1'
        have hdvd : ((q - 1 : ℕ) : ℤ) ∣ (((q - 1) / 2 : ℕ) : ℤ) * k := by
          have hdvd' : (orderOf g : ℤ) ∣ (((q - 1) / 2 : ℕ) : ℤ) * k :=
            orderOf_dvd_iff_zpow_eq_one.mpr hgp
          rwa [hg_ord] at hdvd'
        have h2k : (2 : ℤ) ∣ k := by
          obtain ⟨c, hc⟩ := hdvd
          have hq2z : ((q - 1 : ℕ) : ℤ) = 2 * (((q - 1) / 2 : ℕ) : ℤ) := by
            exact_mod_cast hq2.symm
          rw [hq2z] at hc
          have hmne : (((q - 1) / 2 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hhalf_pos.ne'
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ hmne
          linarith
        obtain ⟨m, rfl⟩ := h2k
        refine hsq ⟨(g ^ m : Kˣ), ?_⟩
        have hgk : ((g ^ (2 * m) : Kˣ) : K) = a := by
          simpa using congrArg Units.val hk
        rw [← hgk, mul_comm (2 : ℤ) m, zpow_mul, zpow_two, Units.val_mul]
      have hneg1 : a ^ ((q - 1) / 2) = -1 := by
        have hfac : (a ^ ((q - 1) / 2) - 1) * (a ^ ((q - 1) / 2) + 1) = 0 := by
          linear_combination hsq1
        have hadd := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
        linear_combination hadd
      rw [hneg1, add_neg_cancel]

/-- Finite-field power sum: for $0 \le d < 2(q - 1)$ with $d \neq q - 1$, $\sum_{x \in K} x^d = 0$,
and for $d = q - 1$, $\sum_{x \in K} x^{q - 1} = -1$. -/
private theorem sum_pow_finiteField {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (hd : d < 2 * (Fintype.card K - 1)) :
    (∑ x : K, x ^ d) = if d = Fintype.card K - 1 then -1 else 0 := by
  classical
  set q := Fintype.card K
  have hq0 : (q : K) = 0 := by
    obtain ⟨p, hcp⟩ := CharP.exists K
    obtain ⟨n, -, hn⟩ := FiniteField.card K p
    have hdvd : p ∣ q := by dsimp only [q]; rw [hn]; exact dvd_pow_self p n.ne_zero
    exact (CharP.cast_eq_zero_iff K p q).mpr hdvd
  by_cases hd0 : d = 0
  · subst hd0
    have hne : (0 : ℕ) ≠ q - 1 := by have := Fintype.one_lt_card (α := K); omega
    simp [hne]
  · by_cases hdeq : d = q - 1
    · subst hdeq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hsplit :=
        Finset.add_sum_erase Finset.univ (fun x : K ↦ x ^ (q - 1)) (Finset.mem_univ 0)
      rw [zero_pow hd0, zero_add] at hsplit
      rw [← hsplit]
      have hall : ∀ x ∈ (Finset.univ : Finset K).erase 0, x ^ (q - 1) = 1 := fun x hx ↦
        FiniteField.pow_card_sub_one_eq_one x (Finset.mem_erase.mp hx).1
      rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one, hq0,
        zero_sub]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdeq)]
      have hnotdvd : ¬ (q - 1) ∣ d := by
        rintro ⟨k, hk⟩
        have hk0 : k ≠ 0 := fun h ↦ hd0 (by rw [hk, h, mul_zero])
        have hk1 : k ≠ 1 := fun h ↦ hdeq (by rw [hk, h, mul_one])
        have hk2 : 2 ≤ k := by omega
        nlinarith [Fintype.one_lt_card (α := K)]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hg_ord : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units]
      have hgd_ne : (g : K) ^ d ≠ 1 := by
        intro h1
        have h1' : g ^ d = 1 := Units.ext (by simpa using h1)
        exact hnotdvd (hg_ord ▸ orderOf_dvd_of_pow_eq_one h1')
      have hmul : (g : K) ^ d * ∑ x : K, x ^ d = ∑ x : K, x ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x _ ↦ (g : K) * x) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ mul_left_cancel₀ g.ne_zero h)
          (fun y _ ↦ ⟨(g⁻¹ : Kˣ) * y, Finset.mem_univ _, by simp⟩)
          (fun x _ ↦ by rw [mul_pow])
      have hsub : ((g : K) ^ d - 1) * ∑ x : K, x ^ d = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgd_ne)

/-- Evaluating a polynomial of degree $< 2(q - 1)$ over all elements of $\mathbb{F}_q$ picks out
$-P.\mathrm{coeff}\,(q - 1)$. -/
private theorem sum_eval_eq_neg_coeff_of_natDegree_lt {K : Type*} [Field K] [Fintype K]
    (P : K[X]) (hdeg : P.natDegree < 2 * (Fintype.card K - 1)) :
    (∑ x : K, P.eval x) = -P.coeff (Fintype.card K - 1) := by
  classical
  set q := Fintype.card K
  have hrep : ∀ x : K, P.eval x = ∑ i ∈ Finset.range (2 * (q - 1)), P.coeff i * x ^ i := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hdeg]
  simp_rw [hrep]
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ Finset.range (2 * (q - 1)),
      ∑ x : K, P.coeff i * x ^ i = if i = q - 1 then -P.coeff (q - 1) else 0 := by
    intro i hi
    rw [← Finset.mul_sum, sum_pow_finiteField (Finset.mem_range.mp hi)]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : q - 1 ∈ Finset.range (2 * (q - 1)) := by
    have hpos : 0 < q - 1 := by have := Fintype.one_lt_card (α := K); omega
    exact Finset.mem_range.mpr (by omega)
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)

/-- In characteristic $p$, every coefficient of $h^p$ at a non-multiple of $p$ vanishes. -/
private theorem coeff_pow_prime_eq_zero_of_not_dvd {K : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (h : K[X]) {b : ℕ} (hb : ¬ p ∣ b) :
    (h ^ p).coeff b = 0 := by
  induction h using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_pow_char, Polynomial.coeff_add, hf, hg, add_zero]
  | monomial n c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne (fun h ↦ hb ⟨n, h.trans (mul_comm n p)⟩)

/-- One-step base-$p$ coefficient extraction: if $g \in K[X]$ has $\deg g < 2p - 1$ and
$g.\mathrm{coeff}\,(p - 1) = 0$, then $(g \cdot h^p).\mathrm{coeff}\,(p^r - 1) = 0$ for every
$r \ge 1$. -/
private theorem coeff_mul_pow_prime_eq_zero {K : Type*} [CommRing K] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] (g h : K[X]) (hgdeg : g.natDegree < 2 * p - 1)
    (hg0 : g.coeff (p - 1) = 0) {r : ℕ} (hr : 1 ≤ r) :
    (g * h ^ p).coeff (p ^ r - 1) = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hadd : ab.1 + ab.2 = p ^ r - 1 := Finset.mem_antidiagonal.mp hab
  by_cases hdvd : p ∣ ab.2
  · by_cases hlt : ab.1 ≤ g.natDegree
    · have ha_eq : ab.1 = p - 1 := by
        obtain ⟨k, hk⟩ := hdvd
        obtain ⟨s, hs⟩ : p ∣ p ^ r := dvd_pow_self p (by omega)
        have hp_pos : 0 < p := hp.out.pos
        have hps_pos : 1 ≤ p * s := hs ▸ Nat.one_le_pow r p hp_pos
        rw [hk, hs] at hadd
        have h2 : ab.1 + 1 + p * k = p * s := by omega
        have hd : p ∣ ab.1 + 1 := ⟨s - k, by
          have : p * (s - k) = p * s - p * k := Nat.mul_sub_left_distrib p s k
          omega⟩
        obtain ⟨t, ht⟩ := hd
        have h2p : ab.1 + 1 < 2 * p := by omega
        have ht0 : t ≠ 0 := by intro h; rw [h, mul_zero] at ht; omega
        have ht2 : t < 2 := by nlinarith
        have ht1 : t = 1 := by omega
        rw [ht1, mul_one] at ht
        omega
      rw [ha_eq, hg0, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hlt), zero_mul]
  · rw [coeff_pow_prime_eq_zero_of_not_dvd h hdvd, mul_zero]

/-- **Deuring--Hasse Criterion for Supersingular Legendre Curves**:
over any finite field $K$ of odd prime characteristic $p$, every root $\lambda \in K$ of
`legendreHassePoly p K` satisfies $\lambda \notin \{0, 1\}$ and defines a supersingular elliptic
Legendre curve `freyCurve (1 : K) (-l)`! -/
theorem isSupersingular_freyCurve_of_legendreHassePoly_eq_zero {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [Field K] [Finite K] [CharP K p] {l : K}
    (hl : (legendreHassePoly p K).eval l = 0) :
    l ≠ 0 ∧ l ≠ 1 ∧ ∃ (_ : (freyCurve (1 : K) (-l)).IsElliptic),
      (freyCurve (1 : K) (-l)).IsSupersingular p := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hl0 : l ≠ 0 := fun h ↦ legendreHassePoly_eval_zero_ne_zero p (h ▸ hl)
  have hl1 : l ≠ 1 := fun h ↦ legendreHassePoly_eval_one_ne_zero p hp2 (h ▸ hl)
  have h2 : (2 : K) ≠ 0 := fun h ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff K p 2).mp (by simpa using h)))
  have hell : (freyCurve (1 : K) (-l)).IsElliptic := by
    rw [TauCeti.isElliptic_freyCurve_one_neg_iff]
    exact (mul_ne_zero (mul_ne_zero h2 hl0) (sub_ne_zero.mpr hl1)).isUnit
  refine ⟨hl0, hl1, hell, ?_⟩
  have : ExpChar K p := .prime hp.out
  rw [WeierstrassCurve.isSupersingular_iff_card_point_modEq_one p]
  obtain ⟨r, -, hr⟩ := FiniteField.card K p
  have hq_eq : Fintype.card K = p ^ r.val := hr
  have hodd_q : Odd (Fintype.card K) := by
    rw [hq_eq]
    exact (hp.out.odd_of_ne_two hp2).pow
  set q := Fintype.card K
  set W := freyCurve (1 : K) (-l)
  set f : K[X] := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - Polynomial.C l)
  -- Express `#W(K)` via affine fibers over `x ∈ K` plus the point at infinity.
  let S := Option (Σ x : K, {y : K // y ^ 2 = f.eval x})
  have heq_iff : ∀ x y : K, W.toAffine.Equation x y ↔ y ^ 2 = f.eval x := fun x y ↦ by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W, f, TauCeti.freyCurve_a₁, TauCeti.freyCurve_a₂, TauCeti.freyCurve_a₃,
      TauCeti.freyCurve_a₄, TauCeti.freyCurve_a₆, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    constructor <;> intro h <;> linear_combination h
  have hns_iff : ∀ x y : K, W.toAffine.Equation x y → W.toAffine.Nonsingular x y := by
    intro x y hxy
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨hxy, ?_⟩
    simp only [W, TauCeti.freyCurve_a₁, TauCeti.freyCurve_a₂, TauCeti.freyCurve_a₃,
      TauCeti.freyCurve_a₄, zero_mul, add_zero]
    by_cases hy0 : y = 0
    · left
      have hcubic : x * (x - 1) * (x - l) = 0 := by
        have h' := (heq_iff x y).mp hxy
        simp only [f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_C, hy0, zero_pow (by decide : 2 ≠ 0)] at h'
        exact h'.symm
      rcases mul_eq_zero.mp hcubic with hx01 | hxl
      · rcases mul_eq_zero.mp hx01 with rfl | hx1
        · intro hder
          exact hl0 (by linear_combination -hder)
        · have hx1' : x = 1 := sub_eq_zero.mp hx1
          subst hx1'
          intro hder
          exact hl1 (by linear_combination hder)
      · have hxl' : x = l := sub_eq_zero.mp hxl
        intro hder
        rw [hxl'] at hder
        have hfac : l * (l - 1) = 0 := by linear_combination -hder
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact hl0 h0
        · exact hl1 (sub_eq_zero.mp h1)
    · right
      intro h2y
      exact mul_ne_zero h2 hy0 (by linear_combination h2y)
  let e : W.toAffine.Point ≃ S :=
    { toFun := fun P ↦ match P with
        | .zero => none
        | .some x y h => some ⟨x, ⟨y, (heq_iff x y).mp h.1⟩⟩
      invFun := fun s ↦ match s with
        | none => .zero
        | some ⟨x, ⟨y, hy⟩⟩ => .some x y (hns_iff x y ((heq_iff x y).mpr hy))
      left_inv := fun P ↦ by cases P <;> rfl
      right_inv := fun s ↦ by rcases s with _ | ⟨x, ⟨y, hy⟩⟩ <;> rfl }
  have hfinW : Finite W.toAffine.Point := Finite.of_equiv S e.symm
  have hpt_card : Nat.card W.toAffine.Point =
      1 + ∑ x : K, (Finset.univ.filter fun y : K ↦ y ^ 2 = f.eval x).card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by rw [Fintype.card_subtype]
  have hcard_eq : (Nat.card W.toAffine.Point : K) =
      1 + ∑ x : K, (f.eval x) ^ ((q - 1) / 2) := by
    rw [hpt_card, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have hq0 : (q : K) = 0 := by
      rw [hq_eq, Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow r.ne_zero]
    have hsum1 : (∑ x : K, ((Finset.univ.filter fun y : K ↦ y ^ 2 = f.eval x).card : K)) =
        ∑ x : K, (1 + (f.eval x) ^ ((q - 1) / 2)) :=
      Finset.sum_congr rfl fun x _ ↦ card_sq_eq_in_finiteField hodd_q h2 (f.eval x)
    rw [hsum1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hq0, zero_add]
  -- Evaluate the sum as `- (f ^ ((q - 1) / 2)).coeff (q - 1)`.
  set P : K[X] := f ^ ((q - 1) / 2)
  have hf_deg : f.natDegree ≤ 3 := by
    have h1 : (Polynomial.X : K[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
    have h2' : (Polynomial.X - 1 : K[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le Polynomial.X 1).trans
        (max_le Polynomial.natDegree_X_le (by simp))
    have h3 : (Polynomial.X - Polynomial.C l : K[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le Polynomial.X (Polynomial.C l)).trans
        (max_le Polynomial.natDegree_X_le (by simp))
    exact (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2')) h3)
  have hP_deg : P.natDegree < 2 * (q - 1) := by
    have hle : P.natDegree ≤ 3 * ((q - 1) / 2) := by
      calc P.natDegree ≤ ((q - 1) / 2) * f.natDegree := Polynomial.natDegree_pow_le
        _ ≤ ((q - 1) / 2) * 3 := Nat.mul_le_mul_left _ hf_deg
        _ = 3 * ((q - 1) / 2) := mul_comm _ _
    have hq3 : 3 ≤ q := by
      rw [hq_eq]
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      exact hp3.trans (Nat.le_self_pow r.ne_zero p)
    have hq2 : 2 * ((q - 1) / 2) = q - 1 := by
      obtain ⟨t, ht⟩ := hodd_q
      omega
    omega
  have hsumP : (∑ x : K, (f.eval x) ^ ((q - 1) / 2)) = -P.coeff (q - 1) := by
    have hev : ∀ x : K, (f.eval x) ^ ((q - 1) / 2) = P.eval x := fun x ↦ by
      simp [P]
    simp_rw [hev]
    exact sum_eval_eq_neg_coeff_of_natDegree_lt P hP_deg
  -- Factor `P = f^m * (f^s)^p` and kill `P.coeff (p^r - 1)` in one step.
  set m := (p - 1) / 2
  have hm2 : 2 * m = p - 1 := two_mul_half_pred_of_odd_prime hp.out hp2
  have hgeom : (q - 1) / 2 = m + p * (m * ((p ^ (r.val - 1) - 1) / (p - 1))) := by
    have hpm1 : p - 1 ∣ p ^ (r.val - 1) - 1 := by
      have hz : ((p : ℤ) - 1) ∣ ((p : ℤ) ^ (r.val - 1) - 1) := by
        simpa using sub_dvd_pow_sub_pow (p : ℤ) 1 (r.val - 1)
      have hp1 : 1 ≤ p := hp.out.one_le
      have hpr1 : 1 ≤ p ^ (r.val - 1) := Nat.one_le_pow _ _ hp.out.pos
      exact Int.ofNat_dvd.mp (by simpa [Nat.cast_sub hp1, Nat.cast_sub hpr1] using hz)
    have hdiv : (p - 1) * ((p ^ (r.val - 1) - 1) / (p - 1)) = p ^ (r.val - 1) - 1 :=
      Nat.mul_div_cancel' hpm1
    have hpowr : p ^ r.val = p * p ^ (r.val - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel r.pos, pow_succ']
    have h2q : 2 * ((q - 1) / 2) = q - 1 := by
      obtain ⟨t, ht⟩ := hodd_q
      omega
    have hpr_pos : 1 ≤ p ^ (r.val - 1) := Nat.one_le_pow _ _ hp.out.pos
    have hp1 : 1 ≤ p := hp.out.one_le
    have hcalc : 2 * (m + p * (m * ((p ^ (r.val - 1) - 1) / (p - 1)))) = q - 1 := by
      calc 2 * (m + p * (m * ((p ^ (r.val - 1) - 1) / (p - 1))))
          = 2 * m + p * ((2 * m) * ((p ^ (r.val - 1) - 1) / (p - 1))) := by ring
        _ = (p - 1) + p * ((p - 1) * ((p ^ (r.val - 1) - 1) / (p - 1))) := by rw [hm2]
        _ = (p - 1) + p * (p ^ (r.val - 1) - 1) := by rw [hdiv]
        _ = p * p ^ (r.val - 1) - 1 := by
            zify [hp1, hpr_pos, show 1 ≤ p * p ^ (r.val - 1) by nlinarith]
            ring
        _ = q - 1 := by rw [← hpowr, hq_eq]
    omega
  have hP_coeff : P.coeff (q - 1) = 0 := by
    have hP_eq : P = f ^ m * (f ^ (m * ((p ^ (r.val - 1) - 1) / (p - 1)))) ^ p := by
      dsimp only [P]
      rw [hgeom, pow_add, pow_mul']
    have hfm_deg : (f ^ m).natDegree < 2 * p - 1 := by
      have h1 : (f ^ m).natDegree ≤ 3 * m := by
        calc (f ^ m).natDegree ≤ m * f.natDegree := Polynomial.natDegree_pow_le
          _ ≤ m * 3 := Nat.mul_le_mul_left m hf_deg
          _ = 3 * m := mul_comm _ _
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      omega
    have hfm0 : (f ^ m).coeff (p - 1) = 0 := by
      rw [coeff_legendre_cubic_pow p hp2 l, hl]
    rw [hP_eq, hq_eq]
    exact coeff_mul_pow_prime_eq_zero (f ^ m) _ hfm_deg hfm0 r.pos
  rw [hsumP, hP_coeff, neg_zero, add_zero] at hcard_eq
  have hpos : 1 ≤ Nat.card W.toAffine.Point := by
    have : Nonempty W.toAffine.Point := ⟨0⟩
    exact Nat.pos_of_ne_zero (Nat.card_pos.ne')
  have hdvd : p ∣ (Nat.card W.toAffine.Point - 1) := by
    rw [← CharP.cast_eq_zero_iff K p, Nat.cast_sub hpos, Nat.cast_one, hcard_eq, sub_self]
  exact ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm

/-- **Unconditional Nonemptiness of the Supersingular Locus $\mathrm{SS}_p$ at Every Prime $p$**:
constructs an explicit supersingular elliptic curve over $\overline{\mathbb{F}}_p$ for every
prime $p$ ($Y^2 + Y = X^3$ for $p = 2$, $Y^2 = X^3 - X$ for $p = 3$, and a root of
`legendreHassePoly p` for all $p \ge 5$). -/
theorem nonempty_supersingularJLocus (p : ℕ) [hp : Fact p.Prime] :
    (SupersingularJLocus p).Nonempty := by
  let Ω := AlgebraicClosure (ZMod p)
  by_cases hp2 : p = 2
  · subst hp2
    let W : WeierstrassCurve (AlgebraicClosure (ZMod 2)) := WeierstrassCurve.deuringNormalForm 0
    have hΔ : W.Δ = 1 := by
      simp only [W, WeierstrassCurve.deuringNormalForm_Δ, zero_pow (by decide : 3 ≠ 0), zero_sub]
      have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
      linear_combination -14 * h2
    have : W.IsElliptic := ⟨by rw [hΔ]; exact isUnit_one⟩
    have hj : W.j = 0 := by
      rw [WeierstrassCurve.j, WeierstrassCurve.deuringNormalForm_c₄]
      simp
    have hss : W.IsSupersingular 2 :=
      (WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_two).mpr hj
    exact ⟨0, W, inferInstance, hss, hj⟩
  · by_cases hp3 : p = 3
    · subst hp3
      let W : WeierstrassCurve (AlgebraicClosure (ZMod 3)) := ⟨0, 0, 0, -1, 0⟩
      have hΔ : W.Δ = 1 := by
        have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := CharP.cast_eq_zero _ 3
        simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        linear_combination 21 * h3
      have : W.IsElliptic := ⟨by rw [hΔ]; exact isUnit_one⟩
      have hj : W.j = 0 := by
        have hc4 : W.c₄ = 0 := by
          have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := CharP.cast_eq_zero _ 3
          simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          linear_combination 16 * h3
        rw [WeierstrassCurve.j, hc4]
        simp
      have hss : W.IsSupersingular 3 :=
        (WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_three).mpr hj
      exact ⟨0, W, inferInstance, hss, hj⟩
    · have hp5 : 5 ≤ p := by
        have := hp.out.two_le
        by_contra hlt
        have : p = 4 := by omega
        subst this
        exact absurd hp.out (by decide)
      have hdeg : 0 < (legendreHassePoly p Ω).natDegree := by
        rw [natDegree_legendreHassePoly p Ω]
        omega
      obtain ⟨l, hl⟩ := IsAlgClosed.exists_root (legendreHassePoly p Ω)
        (Polynomial.degree_ne_of_natDegree_ne hdeg.ne')
      -- Adjoin `l` to `ZMod p` to form a finite field `K ⊆ Ω`.
      let K := IntermediateField.adjoin (ZMod p) ({l} : Set Ω)
      have hl_int : IsIntegral (ZMod p) l := Algebra.IsIntegral.isIntegral l
      have : FiniteDimensional (ZMod p) K :=
        IntermediateField.adjoin.finiteDimensional hl_int
      have : Finite K := Module.finite_of_finite (ZMod p)
      let lK : K := ⟨l, IntermediateField.subset_adjoin (ZMod p) _ (Set.mem_singleton l)⟩
      have hlK_eval : (legendreHassePoly p K).eval lK = 0 := by
        apply Subtype.ext
        have hmap : (legendreHassePoly p K).map K.val.toRingHom = legendreHassePoly p Ω := by
          unfold legendreHassePoly
          rw [Polynomial.map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
          simp
        change K.val.toRingHom ((legendreHassePoly p K).eval lK) = 0
        rw [← Polynomial.eval_map_apply, hmap]
        exact hl
      obtain ⟨_, _, hellK, hssK⟩ :=
        isSupersingular_freyCurve_of_legendreHassePoly_eq_zero hp2 hlK_eval
      let WΩ := (freyCurve (1 : K) (-lK)).baseChange Ω
      have : WΩ.IsElliptic := inferInstanceAs ((freyCurve (1 : K) (-lK)).map _).IsElliptic
      have hssΩ : WΩ.IsSupersingular p :=
        (WeierstrassCurve.isSupersingular_baseChange_iff (W := freyCurve (1 : K) (-lK)) Ω).mpr hssK
      exact ⟨WΩ.j, WΩ, inferInstance, hssΩ, rfl⟩

instance nonemptySupersingularJLocus (p : ℕ) [Fact p.Prime] :
    Nonempty (SupersingularJLocus p) :=
  (nonempty_supersingularJLocus p).to_subtype

/-- **Frobenius Preserves Supersingularity Over $\overline{\mathbb{F}}_p$**:
twisting an elliptic curve $W / \overline{\mathbb{F}}_p$ by `frobenius _ p` preserves
supersingularity. -/
theorem isSupersingular_map_frobenius_iff (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve (AlgebraicClosure (ZMod p))) [W.IsElliptic] :
    (W.map (frobenius (AlgebraicClosure (ZMod p)) p)).IsSupersingular p ↔
      W.IsSupersingular p := by
  let Ω := AlgebraicClosure (ZMod p)
  let _ : Algebra Ω Ω := (frobenius Ω p).toAlgebra
  exact WeierstrassCurve.isSupersingular_baseChange_iff (W := W) Ω

/-- Frobenius maps `SupersingularJLocus p` into itself ($j \mapsto j^p$). -/
theorem pow_prime_mem_supersingularJLocus {p : ℕ} [Fact p.Prime]
    {j : AlgebraicClosure (ZMod p)} (hj : j ∈ SupersingularJLocus p) :
    j ^ p ∈ SupersingularJLocus p := by
  obtain ⟨W, _, hss, rfl⟩ := hj
  refine ⟨W.map (frobenius (AlgebraicClosure (ZMod p)) p), inferInstance,
    (isSupersingular_map_frobenius_iff p W).mpr hss, ?_⟩
  rw [WeierstrassCurve.map_j, frobenius_def]

/-- **Genuine Frobenius Involution on $\mathrm{SS}_p$** ($j \mapsto j^p$):
strictly involutive by Deuring's theorem $j^{p^2} = j$. -/
@[expose] def supersingularJFrobPerm (p : ℕ) [Fact p.Prime] :
    Equiv.Perm (SupersingularJLocus p) where
  toFun j := ⟨j.1 ^ p, pow_prime_mem_supersingularJLocus j.2⟩
  invFun j := ⟨j.1 ^ p, pow_prime_mem_supersingularJLocus j.2⟩
  left_inv j := Subtype.ext <| by
    change (j.1 ^ p) ^ p = j.1
    rw [← pow_mul, ← sq]
    exact mem_supersingularJLocus_pow_sq j.2
  right_inv j := Subtype.ext <| by
    change (j.1 ^ p) ^ p = j.1
    rw [← pow_mul, ← sq]
    exact mem_supersingularJLocus_pow_sq j.2

@[simp]
theorem supersingularJFrobPerm_apply_val (p : ℕ) [Fact p.Prime] (j : SupersingularJLocus p) :
    (supersingularJFrobPerm p j).1 = j.1 ^ p := rfl

theorem supersingularJFrobPerm_involutive (p : ℕ) [Fact p.Prime] :
    Function.Involutive (supersingularJFrobPerm p) := fun j ↦
  Subtype.ext <| by
    change (j.1 ^ p) ^ p = j.1
    rw [← pow_mul, ← sq]
    exact mem_supersingularJLocus_pow_sq j.2

end SupersingularJInvariantLocus

/-! ### 3. Automorphism Groups and Deligne--Rapoport Node Thickness Classification -/

section NodeThicknessClassification

/-- For every elliptic curve $W$ over a field $k$, $2 \mid |\mathrm{Aut}(W)|$ (coming from the
order-$2$ subgroup $\{1, [-1]\}$), so $|\mathrm{Aut}(W)| / 2 \ge 1$ in every characteristic. -/
theorem two_dvd_natCard_autGroup {k : Type*} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] :
    2 ∣ Nat.card W.autGroup ∧ 1 ≤ Nat.card W.autGroup / 2 := by
  let g : W.autGroup := ⟨W.negVariableChange, W.negVariableChange_smul_self⟩
  have hg_ne : g ≠ 1 := fun h ↦ W.negVariableChange_ne_one (congrArg Subtype.val h)
  have hg_sq : g ^ 2 = 1 := Subtype.ext <| by
    change W.negVariableChange ^ 2 = 1
    rw [sq, WeierstrassCurve.negVariableChange_mul_self]
  have hord : orderOf g = 2 := orderOf_eq_prime hg_sq hg_ne
  have hdvd : 2 ∣ Nat.card W.autGroup := hord ▸ orderOf_dvd_natCard g
  have hpos : 0 < Nat.card W.autGroup := Nat.card_pos
  exact ⟨hdvd, Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by decide)⟩

/-- Conjugating by a `VariableChange` induces an isomorphism of automorphism groups. -/
def autGroupEquivOfSmul {k : Type*} [Field k] {W₁ W₂ : WeierstrassCurve k}
    (C : VariableChange k) (hC : C • W₁ = W₂) : W₁.autGroup ≃* W₂.autGroup where
  toFun D := ⟨C * D.1 * C⁻¹, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hC, inv_smul_smul,
      MulAction.mem_stabilizer_iff.mp D.2]⟩
  invFun D := ⟨C⁻¹ * D.1 * C, by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hC, MulAction.mem_stabilizer_iff.mp D.2,
      ← hC, inv_smul_smul]⟩
  left_inv D := Subtype.ext <| by
    change C⁻¹ * (C * D.1 * C⁻¹) * C = D.1
    group
  right_inv D := Subtype.ext <| by
    change C * (C⁻¹ * D.1 * C) * C⁻¹ = D.1
    group
  map_mul' D₁ D₂ := Subtype.ext <| by
    change C * (D₁.1 * D₂.1) * C⁻¹ = (C * D₁.1 * C⁻¹) * (C * D₂.1 * C⁻¹)
    group

/-- Over an algebraically closed field, any two elliptic curves with equal $j$-invariants have
isomorphic automorphism groups and equal $|\mathrm{Aut}|$. -/
theorem natCard_autGroup_eq_of_j_eq {k : Type*} [Field k] [IsAlgClosed k]
    {W₁ W₂ : WeierstrassCurve k} [W₁.IsElliptic] [W₂.IsElliptic] (hj : W₁.j = W₂.j) :
    Nat.card W₁.autGroup = Nat.card W₂.autGroup := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W₁ W₂ hj
  exact Nat.card_congr (autGroupEquivOfSmul C hC).toEquiv

/-- Over an algebraically closed field $k$ of characteristic $p$, if $p \nmid n$ ($n \ge 1$), then
$\{u \in k^\times \mid u^n = 1\}$ has exact cardinality $n$. -/
private theorem natCard_units_pow_eq_one {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (hn : 0 < n) (hnk : (n : k) ≠ 0) :
    Nat.card {u : kˣ // u ^ n = 1} = n := by
  classical
  let P : k[X] := Polynomial.X ^ n - Polynomial.C 1
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn 1
  have hP_deg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : k))
  have hP_sep : P.Separable := by
    rw [Polynomial.Separable]
    have hderiv : Polynomial.derivative P = Polynomial.C (n : k) * Polynomial.X ^ (n - 1) := by
      simp [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    rw [hderiv]
    refine ⟨-1, Polynomial.C ((n : k)⁻¹) * Polynomial.X, ?_⟩
    have h1 : Polynomial.C ((n : k)⁻¹) * Polynomial.X *
        (Polynomial.C (n : k) * Polynomial.X ^ (n - 1)) = Polynomial.X ^ n := by
      calc Polynomial.C ((n : k)⁻¹) * Polynomial.X *
              (Polynomial.C (n : k) * Polynomial.X ^ (n - 1))
          = (Polynomial.C ((n : k)⁻¹) * Polynomial.C (n : k)) *
              (Polynomial.X * Polynomial.X ^ (n - 1)) := by ring
        _ = 1 * Polynomial.X ^ n := by
            rw [← map_mul, inv_mul_cancel₀ hnk, map_one, ← pow_succ', Nat.sub_add_cancel hn]
        _ = Polynomial.X ^ n := one_mul _
    rw [h1]
    simp [P]
  have hcard_roots : P.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_sep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P), hP_deg]
  let e : {u : kˣ // u ^ n = 1} ≃ P.roots.toFinset :=
    { toFun := fun u ↦ ⟨(u.1 : k), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        have hu : ((u.1 : k) ^ n) = 1 := by simpa using congrArg Units.val u.2
        simp [P, hu]⟩
      invFun := fun r ↦
        have hr : r.1 ^ n = 1 := by
          have := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp r.2)
          rw [Polynomial.IsRoot.def] at this
          simpa [P, sub_eq_zero] using this
        have hr0 : r.1 ≠ 0 := fun h0 ↦ by
          rw [h0, zero_pow hn.ne'] at hr; exact zero_ne_one hr
        ⟨Units.mk0 r.1 hr0, Units.ext (by simpa using hr)⟩
      left_inv := fun u ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun r ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_roots]

/-- For $j(W) \notin \{0, 1728\}$, $|\mathrm{Aut}(W)| = 2$. -/
theorem natCard_autGroup_eq_two_of_j_ne {k : Type*} [Field k] (W : WeierstrassCurve k)
    [W.IsElliptic] (hj₀ : W.j ≠ 0) (hj₁₇₂₈ : W.j ≠ 1728) :
    Nat.card W.autGroup = 2 := by
  rw [Nat.card_congr (W.autGroupMulEquiv hj₀ hj₁₇₂₈).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card 2]

private theorem shortWeierstrass_aut_r_s_t_zero {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (h3 : (3 : k) ≠ 0) {a₄ a₆ : k} {C : VariableChange k}
    (hC : C • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve k) = ⟨0, 0, 0, a₄, a₆⟩) :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 := by
  obtain ⟨e1, e2, e3, _, _⟩ := WeierstrassCurve.ext_iff.mp hC
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    mul_zero, add_zero, zero_add, sub_zero] at e1 e2 e3
  have hs : C.s = 0 := by
    have h := congrArg (fun x : k ↦ (C.u : k) * x) e1
    simp only [mul_zero, ← mul_assoc, Units.mul_inv, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h)).resolve_left h2
  have hr : C.r = 0 := by
    rw [hs] at e2
    have h := congrArg (fun x : k ↦ (C.u : k) ^ 2 * x) e2
    simp only [mul_zero, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h)).resolve_left h3
  have ht : C.t = 0 := by
    have h := congrArg (fun x : k ↦ (C.u : k) ^ 3 * x) e3
    simp only [mul_zero, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h)).resolve_left h2
  exact ⟨hr, hs, ht⟩

/-- Over an algebraically closed field of characteristic $\neq 2, 3$, any elliptic curve with
$j = 1728$ has $|\mathrm{Aut}(W)| = 4$. -/
theorem natCard_autGroup_eq_four_of_j_eq_1728 {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (W : WeierstrassCurve k) [W.IsElliptic]
    (hj : W.j = 1728) :
    Nat.card W.autGroup = 4 := by
  let E : WeierstrassCurve k := ⟨0, 0, 0, 1, 0⟩
  have hΔ : E.Δ = -64 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hΔ_ne : E.Δ ≠ 0 := by
    rw [hΔ, show (-64 : k) = -(2 ^ 6) by norm_num]
    exact neg_ne_zero.mpr (pow_ne_zero 6 h2)
  have : E.IsElliptic := ⟨hΔ_ne.isUnit⟩
  have hEj : E.j = 1728 := by
    have hc4 : E.c₄ = -48 := by
      simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rw [WeierstrassCurve.j, hc4, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ]
    have h64 : (-64 : k) ≠ 0 := hΔ ▸ hΔ_ne
    apply mul_left_cancel₀ h64
    calc (-64 : k) * ((-64 : k)⁻¹ * (-48 : k) ^ 3) = (-48 : k) ^ 3 := by
            rw [← mul_assoc, mul_inv_cancel₀ h64, one_mul]
      _ = (-64 : k) * 1728 := by ring
  rw [natCard_autGroup_eq_of_j_eq (hj.trans hEj.symm)]
  let e : E.autGroup ≃ {u : kˣ // u ^ 4 = 1} :=
    { toFun := fun C ↦ ⟨C.1.u, by
        have hC := MulAction.mem_stabilizer_iff.mp C.2
        obtain ⟨hr, hs, _⟩ := shortWeierstrass_aut_r_s_t_zero h2 h3 hC
        have e4 := (WeierstrassCurve.ext_iff.mp hC).2.2.2.1
        simp only [E, variableChange_a₄, hr, hs, mul_zero, add_zero, sub_zero] at e4
        have h := congrArg (fun x : k ↦ (C.1.u : k) ^ 4 * x) e4
        simp only [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul, mul_one] at h
        exact Units.ext (by simpa using (show (C.1.u : k) ^ 4 = 1 by linear_combination -h))⟩
      invFun := fun u ↦ ⟨⟨u.1, 0, 0, 0⟩, by
        rw [MulAction.mem_stabilizer_iff]
        have hu4 : ((u.1 : k) ^ 4) = 1 := by simpa using congrArg Units.val u.2
        ext <;> simp [E, variableChange_def, hu4]⟩
      left_inv := fun C ↦ Subtype.ext <| by
        obtain ⟨hr, hs, ht⟩ := shortWeierstrass_aut_r_s_t_zero h2 h3
          (MulAction.mem_stabilizer_iff.mp C.2)
        exact VariableChange.ext rfl hr.symm hs.symm ht.symm
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e]
  exact natCard_units_pow_eq_one (by decide : 0 < 4)
    (by rw [show ((4 : ℕ) : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2)

/-- Over an algebraically closed field of characteristic $\neq 2, 3$, any elliptic curve with
$j = 0$ has $|\mathrm{Aut}(W)| = 6$. -/
theorem natCard_autGroup_eq_six_of_j_eq_zero {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (W : WeierstrassCurve k) [W.IsElliptic]
    (hj : W.j = 0) :
    Nat.card W.autGroup = 6 := by
  let E : WeierstrassCurve k := ⟨0, 0, 0, 0, 1⟩
  have hΔ : E.Δ = -432 := by
    simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hΔ_ne : E.Δ ≠ 0 := by
    rw [hΔ, show (-432 : k) = -(2 ^ 4 * 3 ^ 3) by norm_num]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3))
  have : E.IsElliptic := ⟨hΔ_ne.isUnit⟩
  have hEj : E.j = 0 := by
    have hc4 : E.c₄ = 0 := by
      simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rw [WeierstrassCurve.j, hc4]; simp
  rw [natCard_autGroup_eq_of_j_eq (hj.trans hEj.symm)]
  let e : E.autGroup ≃ {u : kˣ // u ^ 6 = 1} :=
    { toFun := fun C ↦ ⟨C.1.u, by
        have hC := MulAction.mem_stabilizer_iff.mp C.2
        obtain ⟨hr, _, ht⟩ := shortWeierstrass_aut_r_s_t_zero h2 h3 hC
        have e6 := (WeierstrassCurve.ext_iff.mp hC).2.2.2.2
        simp only [E, variableChange_a₆, hr, ht, mul_zero, add_zero, sub_zero] at e6
        have h := congrArg (fun x : k ↦ (C.1.u : k) ^ 6 * x) e6
        simp only [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul, mul_one] at h
        exact Units.ext (by simpa using (show (C.1.u : k) ^ 6 = 1 by linear_combination -h))⟩
      invFun := fun u ↦ ⟨⟨u.1, 0, 0, 0⟩, by
        rw [MulAction.mem_stabilizer_iff]
        have hu6 : ((u.1 : k) ^ 6) = 1 := by simpa using congrArg Units.val u.2
        ext <;> simp [E, variableChange_def, hu6]⟩
      left_inv := fun C ↦ Subtype.ext <| by
        obtain ⟨hr, hs, ht⟩ := shortWeierstrass_aut_r_s_t_zero h2 h3
          (MulAction.mem_stabilizer_iff.mp C.2)
        exact VariableChange.ext rfl hr.symm hs.symm ht.symm
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e]
  exact natCard_units_pow_eq_one (by decide : 0 < 6)
    (by rw [show ((6 : ℕ) : k) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3)

/-- Representative supersingular elliptic curve over $\overline{\mathbb{F}}_p$ attached to a
supersingular $j$-invariant `j : SupersingularJLocus p`. -/
@[expose] def supersingularRepCurve {p : ℕ} [Fact p.Prime] (j : SupersingularJLocus p) :
    WeierstrassCurve (AlgebraicClosure (ZMod p)) :=
  j.2.choose

@[expose] instance isElliptic_supersingularRepCurve {p : ℕ} [Fact p.Prime]
    (j : SupersingularJLocus p) : (supersingularRepCurve j).IsElliptic :=
  j.2.choose_spec.choose

theorem supersingularRepCurve_spec {p : ℕ} [Fact p.Prime] (j : SupersingularJLocus p) :
    (supersingularRepCurve j).IsSupersingular p ∧ (supersingularRepCurve j).j = j.1 :=
  j.2.choose_spec.choose_spec

/-- **Coarse Level-$p$ ($M = 1$) Deligne--Rapoport Local Node Thickness**:
$e_j = |\mathrm{Aut}(E_j)| / 2 \ge 1$ at each supersingular crossing point $j \in \mathrm{SS}_p$. -/
@[expose] def coarseNodeThickness (p : ℕ) [Fact p.Prime] (j : SupersingularJLocus p) : ℕ :=
  Nat.card (supersingularRepCurve j).autGroup / 2

theorem coarseNodeThickness_eq_of_curve {p : ℕ} [Fact p.Prime] (j : SupersingularJLocus p)
    (W : WeierstrassCurve (AlgebraicClosure (ZMod p))) [W.IsElliptic] (hj : W.j = j.1) :
    coarseNodeThickness p j = Nat.card W.autGroup / 2 := by
  unfold coarseNodeThickness
  rw [natCard_autGroup_eq_of_j_eq ((supersingularRepCurve_spec j).2.trans hj.symm)]

theorem coarseNodeThickness_pos (p : ℕ) [Fact p.Prime] (j : SupersingularJLocus p) :
    1 ≤ coarseNodeThickness p j :=
  (two_dvd_natCard_autGroup (supersingularRepCurve j)).2

/-- **Frobenius Invariance of Deligne--Rapoport Node Thickness** ($e_{j^p} = e_j$):
because `frobenius` is a field automorphism of $\overline{\mathbb{F}}_p$, twisting $E_j$ to
$E_j^{(p)}$ induces a group isomorphism $\mathrm{Aut}(E_j) \simeq \mathrm{Aut}(E_j^{(p)})$. -/
theorem coarseNodeThickness_frobPerm (p : ℕ) [hp : Fact p.Prime] (j : SupersingularJLocus p) :
    coarseNodeThickness p (supersingularJFrobPerm p j) = coarseNodeThickness p j := by
  let Ω := AlgebraicClosure (ZMod p)
  have : ExpChar Ω p := .prime hp.out
  let W := supersingularRepCurve j
  let Wp := W.map (frobenius Ω p)
  have hWpj : Wp.j = (supersingularJFrobPerm p j).1 := by
    change (W.map (frobenius Ω p)).j = j.1 ^ p
    rw [WeierstrassCurve.map_j, frobenius_def, (supersingularRepCurve_spec j).2]
  rw [coarseNodeThickness_eq_of_curve (supersingularJFrobPerm p j) Wp hWpj]
  unfold coarseNodeThickness
  congr 1
  let fEquiv : Ω ≃+* Ω :=
    RingEquiv.ofBijective (frobenius Ω p)
      ⟨(frobenius Ω p).injective, fun y ↦ by
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y hp.out.pos
        exact ⟨x, hx⟩⟩
  have hfEq : (fEquiv : Ω →+* Ω) = frobenius Ω p := rfl
  let e : W.autGroup ≃ Wp.autGroup :=
    { toFun := fun C ↦ ⟨C.1.map (fEquiv : Ω →+* Ω), by
        rw [MulAction.mem_stabilizer_iff, hfEq]
        change C.1.map (frobenius Ω p) • W.map (frobenius Ω p) = W.map (frobenius Ω p)
        rw [WeierstrassCurve.map_variableChange, MulAction.mem_stabilizer_iff.mp C.2]⟩
      invFun := fun D ↦ ⟨D.1.map (fEquiv.symm : Ω →+* Ω), by
        rw [MulAction.mem_stabilizer_iff]
        have hD := MulAction.mem_stabilizer_iff.mp D.2
        have hW : Wp.map (fEquiv.symm : Ω →+* Ω) = W := by
          change (W.map (fEquiv : Ω →+* Ω)).map (fEquiv.symm : Ω →+* Ω) = W
          rw [WeierstrassCurve.map_map]
          have hid : (fEquiv.symm : Ω →+* Ω).comp (fEquiv : Ω →+* Ω) = RingHom.id Ω := by
            ext x; simp
          rw [hid, WeierstrassCurve.map_id]
        calc D.1.map (fEquiv.symm : Ω →+* Ω) • W
            = D.1.map (fEquiv.symm : Ω →+* Ω) • Wp.map (fEquiv.symm : Ω →+* Ω) := by
              rw [hW]
          _ = (D.1 • Wp).map (fEquiv.symm : Ω →+* Ω) :=
                WeierstrassCurve.map_variableChange _ _ _
          _ = Wp.map (fEquiv.symm : Ω →+* Ω) := by rw [hD]
          _ = W := hW⟩
      left_inv := fun C ↦ Subtype.ext <| by
        change (C.1.map (fEquiv : Ω →+* Ω)).map (fEquiv.symm : Ω →+* Ω) = C.1
        ext <;> simp [VariableChange.map]
      right_inv := fun D ↦ Subtype.ext <| by
        change (D.1.map (fEquiv.symm : Ω →+* Ω)).map (fEquiv : Ω →+* Ω) = D.1
        ext <;> simp [VariableChange.map] }
  exact (Nat.card_congr e).symm

/-- **Exact Deligne--Rapoport Thickness Trichotomy ($e_x \in \{1, 2, 3\}$ for $p \ge 5$)**:
for every prime $p \ge 5$ and every supersingular crossing point $j \in \mathrm{SS}_p$:
- $e_j = 1$ when $j \notin \{0, 1728\}$;
- $e_j = 2$ when $j = 1728$;
- $e_j = 3$ when $j = 0$;
hence $e_j \in \{1, 2, 3\}$ in all cases. -/
theorem coarseNodeThickness_trichotomy {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (j : SupersingularJLocus p) :
    (j.1 ≠ 0 ∧ j.1 ≠ 1728 → coarseNodeThickness p j = 1) ∧
    (j.1 = 1728 → coarseNodeThickness p j = 2) ∧
    (j.1 = 0 → coarseNodeThickness p j = 3) ∧
    coarseNodeThickness p j ∈ ({1, 2, 3} : Finset ℕ) := by
  let Ω := AlgebraicClosure (ZMod p)
  have h2 : (2 : Ω) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff Ω p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3 : (3 : Ω) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff Ω p 3).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hj_eq := (supersingularRepCurve_spec j).2
  have h1 : j.1 ≠ 0 ∧ j.1 ≠ 1728 → coarseNodeThickness p j = 1 := fun ⟨h0, h17⟩ ↦ by
    unfold coarseNodeThickness
    rw [natCard_autGroup_eq_two_of_j_ne _ (hj_eq.symm ▸ h0) (hj_eq.symm ▸ h17)]
  have h2' : j.1 = 1728 → coarseNodeThickness p j = 2 := fun h17 ↦ by
    unfold coarseNodeThickness
    rw [natCard_autGroup_eq_four_of_j_eq_1728 h2 h3 _ (hj_eq.trans h17)]
  have h3' : j.1 = 0 → coarseNodeThickness p j = 3 := fun h0 ↦ by
    unfold coarseNodeThickness
    rw [natCard_autGroup_eq_six_of_j_eq_zero h2 h3 _ (hj_eq.trans h0)]
  refine ⟨h1, h2', h3', ?_⟩
  by_cases h0 : j.1 = 0
  · rw [h3' h0]; decide
  · by_cases h17 : j.1 = 1728
    · rw [h2' h17]; decide
    · rw [h1 ⟨h0, h17⟩]; decide

/-- **Fine-Level Rigidity ($M \ge 4 \implies e_x = 1$)**:
for every field $F$, every fine level $M \ge 4$, and every pointed elliptic curve
$X = (W, P) \in \mathrm{exactOrder}(F, M)$, the pointed automorphism group fixing $(W, P)$ is
trivial (`stabilizer = ⊥`, cardinality `1`), so every supersingular crossing point on
$X_1(p M)$ has Deligne--Rapoport node thickness $e_x = 1$. -/
theorem pointedStabilizer_eq_bot_of_four_le {F : Type*} [Field F] [DecidableEq F]
    {M : ℕ} (h4 : 4 ≤ M) {X : PointedWeierstrassCurve F}
    (hX : X ∈ PointedWeierstrassCurve.exactOrder F M) :
    MulAction.stabilizer (VariableChange F) X = ⊥ ∧
      Nat.card (MulAction.stabilizer (VariableChange F) X) = 1 := by
  have hX' := (PointedWeierstrassCurve.mem_exactOrder_iff X).mp hX
  have h₂ : 2 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf two_ne_zero (by omega)
  have h₃ : 3 • X.point ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf three_ne_zero (by omega)
  obtain ⟨hb, C₀, hC₀⟩ := PointedWeierstrassCurve.exists_smul_eq_tateNormalForm X h₂ h₃
  have hbot : MulAction.stabilizer (VariableChange F) X = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro C hC
    rw [MulAction.mem_stabilizer_iff] at hC
    have hconj : (C₀ * C * C₀⁻¹) •
        PointedWeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 hb =
        PointedWeierstrassCurve.tateNormalForm X.tateNormalFormCoeffs.1 hb := by
      rw [← hC₀, mul_smul, mul_smul, inv_smul_smul, hC]
    have h1 := ((PointedWeierstrassCurve.smul_tateNormalForm_eq_iff hb hb).mp hconj).1
    calc C = C₀⁻¹ * (C₀ * C * C₀⁻¹) * C₀ := by group
      _ = C₀⁻¹ * 1 * C₀ := by rw [h1]
      _ = 1 := by group
  refine ⟨hbot, ?_⟩
  rw [hbot, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨1⟩⟩

end NodeThicknessClassification

end PaperLib.NumberTheory.EulerSystems.Kato.DeligneRapoportNodalModel
end
