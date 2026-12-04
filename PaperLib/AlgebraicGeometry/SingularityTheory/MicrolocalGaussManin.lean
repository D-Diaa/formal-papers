/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.GaussManin
public import PaperLib.AlgebraicGeometry.SingularityTheory.GrothendieckResidue
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.Algebra.Polynomial.Div

/-!
# Microlocal Brieskorn Lattice, Sabbah–Saito `V`-Filtration Gluing, and Opposite Filtrations

Building on `Brieskorn.BrieskornHDoublePrime`, `Brieskorn.RelativeDifferentials`, and
`LaurentPolynomial` (`k[T;T⁻¹]`), this module develops the algebraic microlocal (Fourier–Laplace)
Brieskorn lattice and Gauss–Manin system of a hypersurface together with Sabbah–Saito `V`-filtration
gluing and M. Saito's opposite filtration theorem:

1. **Microlocal Brieskorn lattice `ℋ^{(0)}` (`Brieskorn.MicrolocalBrieskornLattice`)**:
   constructed as the `k[X]`-module quotient `(k[X] ⊗[k] Ω^{n + 1}) ⧸ (X ⊗ dη - 1 ⊗ (df ∧ η))`
   where `X = t = τ⁻¹`, equipped with its canonical central-fiber isomorphism
   `(ℋ^{(0)} ⧸ X ℋ^{(0)}) ≃ₗ[k] RelativeDifferentials δ f ≃ₗ[k] MilnorAlgebra δ f` and regular-pole
   operator `t² ∂_t` (`Brieskorn.microlocalPoleConnection`) of pole order at most `2`.
2. **Microlocal Gauss–Manin module `𝒢` (`Brieskorn.MicrolocalGaussManin`) and filtration**:
   constructed as the `k[T;T⁻¹]`-module quotient
   `(k[T;T⁻¹] ⊗[k] Ω^{n + 1}) ⧸ (1 ⊗ dη - T 1 ⊗ (df ∧ η))` (`T 1 = τ`), equipped with the
   Fourier–Laplace `∂_τ`-connection (`Brieskorn.microlocalTauConnection`) satisfying
   `t² ∂_t = -∂_τ` along `ℋ^{(0)} → 𝒢`, and the exhaustive increasing `ℤ`-filtration
   `𝒢_p = τ^p • im(ℋ^{(0)} → 𝒢)` (`Brieskorn.microlocalFiltration`).
3. **Sabbah–Saito `V`-filtration gluing and M. Saito's opposite filtration**:
   for any `k[T;T⁻¹]`-module `G` equipped with a `V`-filtration (`Brieskorn.IsVFiltration`) and a
   `t`-stable lattice `H0`, multiplication by `τ^{-p}` induces canonical `k`-linear gluing
   isomorphisms (`Brieskorn.vFiltrationGluingSubquotEquiv`,
   `Brieskorn.gradedLatticeEquivGradedCentralV`) identifying the `p`-th lattice graded piece of
   `C_α = V^α ⧸ V^{> α}` with `Gr_V^{α + p}(H0 ⧸ t H0)`. Given a `k`-linear splitting of the
   induced `V`-filtration (`Brieskorn.IsVFiltrationSplitting`), the transported subspaces define an
   opposite filtration `Brieskorn.oppositeFiltration` complementary to the Hodge/Brieskorn
   filtration (`Brieskorn.isCompl_oppositeFiltration`), instantiated on general finite-rank
   spectral `k[T;T⁻¹]`-modules (`Brieskorn.SpectralLaurentModule`) and Brieskorn–Pham singularities.

## Main declarations

- `Brieskorn.laurentTauDeriv`, `Brieskorn.tauPowEquiv`, `Brieskorn.latticeFiltration`.
- `Brieskorn.MicrolocalBrieskornLattice`, `Brieskorn.mkMicrolocalBrieskorn`,
  `Brieskorn.microlocalCentralFiberEquiv`, `Brieskorn.microlocalCentralFiberEquivMilnor`,
  `Brieskorn.microlocalPoleConnection`.
- `Brieskorn.MicrolocalGaussManin`, `Brieskorn.mkMicrolocalGaussManin`,
  `Brieskorn.microlocalTauConnection`, `Brieskorn.microlocalBrieskornToGaussManin`,
  `Brieskorn.microlocalFiltration`, `Brieskorn.iSup_microlocalFiltration`.
- `Brieskorn.IsVFiltration`, `Brieskorn.vFiltrationGt`, `Brieskorn.vGraded`,
  `Brieskorn.vFiltrationGluingSubquotEquiv`, `Brieskorn.gradedLatticeEquivGradedCentralV`.
- `Brieskorn.IsVFiltrationSplitting`, `Brieskorn.oppositeFiltration`,
  `Brieskorn.isCompl_oppositeFiltration`, `Brieskorn.inf_oppositeFiltration_sub_one`.
- `Brieskorn.SpectralLaurentModule`, `Brieskorn.spectralVFiltration`,
  `Brieskorn.instIsVFiltrationSpectral`, `Brieskorn.isVFiltrationSplitting_spectralSplitting`.

## References
- M. Saito (1989), *Ann. Inst. Fourier* 39, pp. 27–72; C. Sabbah (2006), *J. Algebraic Geom.* 15.
-/
public section

open Function Set
open scoped BigOperators Brieskorn LaurentPolynomial Pointwise Polynomial TensorProduct

namespace Brieskorn

/-! ### 1. Laurent `τ`-Derivation and `τ^p` Lattice Shifts -/

section LaurentSetup

variable {k : Type*} [CommRing k]
/-- Underlying `k`-linear map of `d/dτ` on `k[T;T⁻¹]`, sending `C c * T m` to
`m • (C c * T (m - 1))`. -/
noncomputable def laurentTauDerivLinear : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] :=
  (Finsupp.lsum k fun m : ℤ ↦
    LinearMap.toSpanSingleton k k[T;T⁻¹] (m • (LaurentPolynomial.T (m - 1) : k[T;T⁻¹]))).comp
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
@[simp, grind =] theorem laurentTauDerivLinear_C_mul_T (c : k) (m : ℤ) :
    laurentTauDerivLinear (LaurentPolynomial.C c * LaurentPolynomial.T m) =
      m • (LaurentPolynomial.C c * LaurentPolynomial.T (m - 1)) := by
  simp only [← LaurentPolynomial.single_eq_C_mul_T, laurentTauDerivLinear, LinearMap.comp_apply,
    LinearEquiv.coe_coe, AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  rw [smul_comm, LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.smul_eq_C_mul]
/-- The canonical `k`-derivation `d/dτ` on `k[T;T⁻¹]` (`T 1 = τ`). -/
noncomputable def laurentTauDeriv : Derivation k k[T;T⁻¹] k[T;T⁻¹] where
  toLinearMap := laurentTauDerivLinear
  map_one_eq_zero' := by
    have h1 : (1 : k[T;T⁻¹]) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by simp
    change laurentTauDerivLinear 1 = 0
    rw [h1, laurentTauDerivLinear_C_mul_T, zero_smul]
  leibniz' P Q := by
    induction P using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, map_add, map_add, hp₁, hp₂, add_smul, smul_add]; abel
    | C_mul_T m a =>
      induction Q using LaurentPolynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, map_add, map_add, hq₁, hq₂, smul_add, add_smul]; abel
      | C_mul_T r b =>
        have hmul (x y : k) (p q : ℤ) : (LaurentPolynomial.C x * LaurentPolynomial.T p) *
            (LaurentPolynomial.C y * LaurentPolynomial.T q) =
            LaurentPolynomial.C (x * y) * LaurentPolynomial.T (p + q) := by
          rw [show (LaurentPolynomial.C x * LaurentPolynomial.T p) *
            (LaurentPolynomial.C y * LaurentPolynomial.T q) =
            (LaurentPolynomial.C x * LaurentPolynomial.C y) *
              (LaurentPolynomial.T p * LaurentPolynomial.T q) by ring,
            ← map_mul, ← LaurentPolynomial.T_add]
        have hm1 : (LaurentPolynomial.C a * LaurentPolynomial.T m) •
            (r • (LaurentPolynomial.C b * LaurentPolynomial.T (r - 1))) =
            r • (LaurentPolynomial.C (a * b) * LaurentPolynomial.T (m + r - 1)) := by
          rw [smul_eq_mul, mul_smul_comm, hmul, Int.add_sub_assoc]
        have hm2 : (LaurentPolynomial.C b * LaurentPolynomial.T r) •
            (m • (LaurentPolynomial.C a * LaurentPolynomial.T (m - 1))) =
            m • (LaurentPolynomial.C (a * b) * LaurentPolynomial.T (m + r - 1)) := by
          rw [smul_eq_mul, mul_smul_comm, hmul, mul_comm b a, show r + (m - 1) = m + r - 1 by omega]
        change laurentTauDerivLinear _ =
          _ • laurentTauDerivLinear _ + _ • laurentTauDerivLinear _
        rw [hmul, laurentTauDerivLinear_C_mul_T, laurentTauDerivLinear_C_mul_T,
          laurentTauDerivLinear_C_mul_T, hm1, hm2, add_comm m r, add_zsmul]
@[simp, grind =] theorem laurentTauDeriv_T (m : ℤ) :
    laurentTauDeriv (LaurentPolynomial.T m : k[T;T⁻¹]) = m • LaurentPolynomial.T (m - 1) := by
  change laurentTauDerivLinear (LaurentPolynomial.T m) = _
  have h : (LaurentPolynomial.T m : k[T;T⁻¹]) = LaurentPolynomial.C 1 * LaurentPolynomial.T m := by
    simp
  rw [h, laurentTauDerivLinear_C_mul_T, map_one, one_mul]
@[simp, grind =] theorem laurentTauDeriv_C (c : k) :
    laurentTauDeriv (LaurentPolynomial.C c : k[T;T⁻¹]) = 0 := by
  change laurentTauDerivLinear (LaurentPolynomial.C c) = 0
  have h : (LaurentPolynomial.C c : k[T;T⁻¹]) = LaurentPolynomial.C c * LaurentPolynomial.T 0 := by
    simp
  rw [h, laurentTauDerivLinear_C_mul_T, zero_smul]
/-- Chain-rule identity relating `laurentTauDeriv` under `X ↦ T (-1) = τ⁻¹` to `-X² d/dX`. -/
theorem laurentTauDeriv_aeval_T_neg_one (P : k[X]) :
    laurentTauDeriv (Polynomial.aeval (LaurentPolynomial.T (-1) : k[T;T⁻¹]) P) =
      -Polynomial.aeval (LaurentPolynomial.T (-1) : k[T;T⁻¹])
        (Polynomial.X ^ 2 * Polynomial.derivative P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, mul_add, map_add, neg_add]
  | monomial d c =>
    have hmon : (Polynomial.monomial d c : k[X]) = c • Polynomial.X ^ d := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hmon, map_smul, map_pow, Polynomial.aeval_X, LaurentPolynomial.T_pow, Derivation.map_smul,
      laurentTauDeriv_T, Polynomial.derivative_smul, Polynomial.derivative_X_pow, mul_smul_comm,
      map_smul, ← smul_neg]
    congr 1
    rcases d with _ | d'
    · simp
    · rw [Nat.add_sub_cancel, ← mul_assoc, mul_comm (Polynomial.X ^ 2), mul_assoc, ← pow_add,
        map_mul, Polynomial.aeval_C, map_natCast, map_pow, Polynomial.aeval_X,
        LaurentPolynomial.T_pow, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_neg,
        Int.cast_one, mul_neg, mul_one, neg_mul]
      have hexp : ((d' + 1 : ℕ) : ℤ) * (-1) - 1 = ((2 + d' : ℕ) : ℤ) * (-1) := by
        push_cast; ring
      rw [hexp]
/-- `k`-linear automorphism of any `k[T;T⁻¹]`-module `G` given by scalar multiplication by
`T p = τ^p` (`p : ℤ`). -/
noncomputable def tauPowEquiv {G : Type*} [AddCommGroup G] [Module k G] [Module k[T;T⁻¹] G]
    [IsScalarTower k k[T;T⁻¹] G] (p : ℤ) : G ≃ₗ[k] G where
  toFun x := (LaurentPolynomial.T p : k[T;T⁻¹]) • x
  invFun x := (LaurentPolynomial.T (-p) : k[T;T⁻¹]) • x
  left_inv x := by dsimp only; rw [← mul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, one_smul]
  right_inv x := by dsimp only; rw [← mul_smul, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, one_smul]
  map_add' x y := smul_add _ x y
  map_smul' c x := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul k[T;T⁻¹] c,
      ← IsScalarTower.algebraMap_smul k[T;T⁻¹] c, ← mul_smul, ← mul_smul, mul_comm]
@[simp, grind =] theorem tauPowEquiv_apply {G : Type*} [AddCommGroup G] [Module k G]
    [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] (p : ℤ) (x : G) :
    tauPowEquiv (k := k) p x = (LaurentPolynomial.T p : k[T;T⁻¹]) • x := by rfl
@[simp, grind =] theorem tauPowEquiv_symm {G : Type*} [AddCommGroup G] [Module k G]
    [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] (p : ℤ) :
    (tauPowEquiv (k := k) (G := G) p).symm = tauPowEquiv (-p) := by ext x; rfl
@[simp] theorem tauPowEquiv_zero {G : Type*} [AddCommGroup G] [Module k G]
    [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] :
    tauPowEquiv (k := k) (G := G) 0 = LinearEquiv.refl k G := by ext x; simp
theorem tauPowEquiv_trans {G : Type*} [AddCommGroup G] [Module k G]
    [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] (p q : ℤ) :
    (tauPowEquiv (k := k) (G := G) p).trans (tauPowEquiv q) = tauPowEquiv (p + q) := by
  ext x; simp only [LinearEquiv.trans_apply, tauPowEquiv_apply, ← mul_smul,
    ← LaurentPolynomial.T_add, add_comm q p]
/-- The `ℤ`-indexed filtration `G_p = τ^p(H0)` generated by a `k`-submodule `H0 ⊆ G` of a
`k[T;T⁻¹]`-module `G`. -/
noncomputable def latticeFiltration {G : Type*} [AddCommGroup G] [Module k G] [Module k[T;T⁻¹] G]
    [IsScalarTower k k[T;T⁻¹] G] (H0 : Submodule k G) (p : ℤ) : Submodule k G :=
  H0.map (tauPowEquiv (k := k) p).toLinearMap
@[simp, grind =] theorem latticeFiltration_zero {G : Type*} [AddCommGroup G] [Module k G]
    [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] (H0 : Submodule k G) :
    latticeFiltration H0 0 = H0 := by simp [latticeFiltration]
@[simp, grind =] theorem map_tauPowEquiv_latticeFiltration {G : Type*} [AddCommGroup G]
    [Module k G] [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] (H0 : Submodule k G) (p q : ℤ) :
    (latticeFiltration H0 p).map (tauPowEquiv (k := k) q).toLinearMap =
      latticeFiltration H0 (p + q) := by
  rw [latticeFiltration, latticeFiltration, ← Submodule.map_comp]
  exact congrArg (H0.map ·) (congrArg LinearEquiv.toLinearMap (tauPowEquiv_trans p q))
/-- If `t(H0) = τ⁻¹(H0) ⊆ H0`, then `latticeFiltration H0` is `Monotone`. -/
theorem monotone_latticeFiltration {G : Type*} [AddCommGroup G] [Module k G] [Module k[T;T⁻¹] G]
    [IsScalarTower k k[T;T⁻¹] G] {H0 : Submodule k G}
    (hH0 : latticeFiltration H0 (-1) ≤ H0) :
    Monotone (latticeFiltration H0) := by
  refine monotone_int_of_le_succ fun p ↦ ?_
  have h := Submodule.map_mono (f := (tauPowEquiv (k := k) (p + 1)).toLinearMap) hH0
  rwa [map_tauPowEquiv_latticeFiltration, show (-1 : ℤ) + (p + 1) = p by omega,
    ← latticeFiltration] at h

end LaurentSetup

/-! ### 2. Microlocal Brieskorn Lattice `ℋ^{(0)}` and Gauss–Manin Module `𝒢` -/

section MicrolocalBrieskornAndGaussManin

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}
/-- Defining relation generator `η ↦ X ⊗ dη - 1 ⊗ (df ∧ η)` of `MicrolocalBrieskornLattice`. -/
noncomputable def brieskornRelGen (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    ⋀[O]^n (Fin (n + 1) → O) →ₗ[k] (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  (TensorProduct.mk k k[X] _ Polynomial.X).comp (deRhamDiffPow δ n) -
    (TensorProduct.mk k k[X] _ 1).comp ((dfWedge δ f n).restrictScalars k)
@[simp, grind =] theorem brieskornRelGen_apply (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (η : ⋀[O]^n (Fin (n + 1) → O)) :
    brieskornRelGen δ f η =
      Polynomial.X ⊗ₜ[k] deRhamDiffPow δ n η - 1 ⊗ₜ[k] dfWedge δ f n η := by rfl
/-- Defining `k[X]`-submodule of relations `(X ⊗ dη - 1 ⊗ (df ∧ η))` in `k[X] ⊗[k] Ω^{n + 1}`. -/
noncomputable def microlocalBrieskornRel (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Submodule k[X] (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  Submodule.span k[X] (Set.range (brieskornRelGen δ f))
/-- The **microlocal (Fourier–Laplace) Brieskorn lattice** `ℋ^{(0)}(f)` over `k[X]` (`X = t = τ⁻¹`),
defined as `(k[X] ⊗[k] Ω^{n + 1}) ⧸ microlocalBrieskornRel δ f`. -/
def MicrolocalBrieskornLattice (δ : Fin (n + 1) → Derivation k O O) (f : O) : Type _ :=
  (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) ⧸ microlocalBrieskornRel δ f
noncomputable instance instAddCommGroupMicrolocalBrieskornLattice
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : AddCommGroup (MicrolocalBrieskornLattice δ f) :=
  inferInstanceAs (AddCommGroup (_ ⧸ microlocalBrieskornRel δ f))
noncomputable instance instModulePolyMicrolocalBrieskornLattice
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k[X] (MicrolocalBrieskornLattice δ f) :=
  inferInstanceAs (Module k[X] (_ ⧸ microlocalBrieskornRel δ f))
noncomputable instance instModuleKMicrolocalBrieskornLattice
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k (MicrolocalBrieskornLattice δ f) :=
  inferInstanceAs (Module k (_ ⧸ microlocalBrieskornRel δ f))
instance instIsScalarTowerMicrolocalBrieskornLattice
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[X] (MicrolocalBrieskornLattice δ f) :=
  inferInstanceAs (IsScalarTower k k[X] (_ ⧸ microlocalBrieskornRel δ f))
/-- Canonical `k[X]`-linear quotient map `k[X] ⊗[k] Ω^{n + 1} →ₗ[k[X]] MicrolocalBrieskornLattice`.
-/
noncomputable def mkMicrolocalBrieskorn (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) →ₗ[k[X]] MicrolocalBrieskornLattice δ f :=
  (microlocalBrieskornRel δ f).mkQ
/-- Inclusion of constant-in-`t` top forms `ω ↦ [1 ⊗ ω]` into `MicrolocalBrieskornLattice δ f`. -/
noncomputable def mkMicrolocalBrieskornConst (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    ⋀[O]^(n + 1) (Fin (n + 1) → O) →ₗ[k] MicrolocalBrieskornLattice δ f :=
  ((mkMicrolocalBrieskorn δ f).restrictScalars k).comp (TensorProduct.mk k k[X] _ 1)
@[simp, grind =] theorem mkMicrolocalBrieskornConst_apply
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    mkMicrolocalBrieskornConst δ f ω = mkMicrolocalBrieskorn δ f (1 ⊗ₜ[k] ω) := by rfl
/-- Fundamental microlocal Brieskorn relation `X • [1 ⊗ dη] = [1 ⊗ (df ∧ η)]`. -/
@[grind =] theorem X_smul_mkMicrolocalBrieskornConst_deRhamDiffPow
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (η : ⋀[O]^n (Fin (n + 1) → O)) :
    (Polynomial.X : k[X]) • mkMicrolocalBrieskornConst δ f (deRhamDiffPow δ n η) =
      mkMicrolocalBrieskornConst δ f (dfWedge δ f n η) := by
  have htmul : (Polynomial.X : k[X]) • ((1 : k[X]) ⊗ₜ[k] deRhamDiffPow δ n η) =
      Polynomial.X ⊗ₜ[k] deRhamDiffPow δ n η := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [mkMicrolocalBrieskornConst_apply, mkMicrolocalBrieskornConst_apply, ← map_smul, htmul,
    ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.subset_span ⟨η, brieskornRelGen_apply δ f η⟩)
private noncomputable def ev0Raw (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) →ₗ[k] RelativeDifferentials δ f :=
  TensorProduct.lift
    { toFun := fun P ↦ P.eval 0 • (mkRelativeDifferentials δ f).restrictScalars k
      map_add' := fun P Q ↦ LinearMap.ext fun ω ↦ by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
          Polynomial.eval_add, add_smul]
      map_smul' := fun c P ↦ LinearMap.ext fun ω ↦ by
        simp only [LinearMap.smul_apply, LinearMap.restrictScalars_apply, RingHom.id_apply,
          Polynomial.eval_smul, smul_eq_mul, mul_smul] }
/-- **Central-fiber isomorphism for the microlocal Brieskorn lattice**:
`(ℋ^{(0)} ⧸ X ℋ^{(0)}) ≃ₗ[k] RelativeDifferentials δ f` (`Ω^{n + 1} ⧸ (df ∧ Ωⁿ)`). -/
noncomputable def microlocalCentralFiberEquiv (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (MicrolocalBrieskornLattice δ f ⧸
        ((Polynomial.X : k[X]) • (⊤ : Submodule k[X] (MicrolocalBrieskornLattice δ f)))) ≃ₗ[k]
      RelativeDifferentials δ f := by
  have hev0_tmul (P : k[X]) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
      ev0Raw δ f (P ⊗ₜ[k] ω) = P.eval 0 • mkRelativeDifferentials δ f ω := by
    simp [ev0Raw]
  have hev0_smul (P : k[X]) (z : k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
      ev0Raw δ f (P • z) = P.eval 0 • ev0Raw δ f z := by
    refine TensorProduct.inductionOn z (fun Q ω ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [TensorProduct.smul_tmul', smul_eq_mul, hev0_tmul, hev0_tmul, Polynomial.eval_mul,
        mul_smul]
    · rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have hrel : (microlocalBrieskornRel δ f).restrictScalars k ≤ LinearMap.ker (ev0Raw δ f) := by
    intro z hz
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [LinearMap.mem_ker, map_add, hx, hy, add_zero])
      (fun P x _ hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [hev0_smul, hx, smul_zero]) hz
    obtain ⟨η, rfl⟩ := hx
    rw [LinearMap.mem_ker, brieskornRelGen_apply, map_sub, hev0_tmul, hev0_tmul,
      Polynomial.eval_X, Polynomial.eval_one, zero_smul, one_smul, zero_sub, neg_eq_zero,
      mkRelativeDifferentials_eq_zero_iff]
    exact ⟨η, rfl⟩
  let Φ : MicrolocalBrieskornLattice δ f →ₗ[k] RelativeDifferentials δ f :=
    Submodule.liftQ ((microlocalBrieskornRel δ f).restrictScalars k) (ev0Raw δ f) hrel
  let Xtop : Submodule k[X] (MicrolocalBrieskornLattice δ f) := (Polynomial.X : k[X]) • ⊤
  have hΦ_X : Xtop.restrictScalars k ≤ LinearMap.ker Φ := by
    intro y hy
    rw [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨u, -, rfl⟩ := hy
    obtain ⟨z, rfl⟩ : ∃ z, mkMicrolocalBrieskorn δ f z = u := Submodule.mkQ_surjective _ u
    rw [LinearMap.mem_ker, ← map_smul]
    change ev0Raw δ f (Polynomial.X • z) = 0; rw [hev0_smul, Polynomial.eval_X, zero_smul]
  let Φbar : (MicrolocalBrieskornLattice δ f ⧸ Xtop) →ₗ[k] RelativeDifferentials δ f :=
    Submodule.liftQ (Xtop.restrictScalars k) Φ hΦ_X
  let qMap : MicrolocalBrieskornLattice δ f →ₗ[k] (MicrolocalBrieskornLattice δ f ⧸ Xtop) :=
    Xtop.mkQ.restrictScalars k
  let Ψ : RelativeDifferentials δ f →ₗ[k] (MicrolocalBrieskornLattice δ f ⧸ Xtop) :=
    Submodule.liftQ ((LinearMap.range (dfWedge δ f n)).restrictScalars k)
      (qMap.comp (mkMicrolocalBrieskornConst δ f)) fun ω hω ↦ by
        obtain ⟨η, rfl⟩ := hω
        rw [LinearMap.mem_ker, LinearMap.comp_apply,
          ← X_smul_mkMicrolocalBrieskornConst_deRhamDiffPow]
        exact (Submodule.Quotient.mk_eq_zero Xtop).mpr
          (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  refine LinearEquiv.ofLinearMap Φbar Ψ (LinearMap.ext fun r ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · obtain ⟨ω, rfl⟩ := mkRelativeDifferentials_surjective δ f r
    change ev0Raw δ f (1 ⊗ₜ[k] ω) = mkRelativeDifferentials δ f ω
    rw [hev0_tmul, Polynomial.eval_one, one_smul]
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective Xtop q
    obtain ⟨z, rfl⟩ : ∃ z, mkMicrolocalBrieskorn δ f z = u := Submodule.mkQ_surjective _ u
    refine TensorProduct.inductionOn z (fun P ω ↦ ?_) (fun x y hx hy ↦ ?_)
    · change Ψ (ev0Raw δ f (P ⊗ₜ[k] ω)) = Xtop.mkQ (mkMicrolocalBrieskorn δ f (P ⊗ₜ[k] ω))
      rw [hev0_tmul, map_smul]
      change P.eval 0 • Xtop.mkQ (mkMicrolocalBrieskorn δ f (1 ⊗ₜ[k] ω)) = _
      conv_rhs => rw [(Polynomial.X_mul_divX_add P).symm, Polynomial.coeff_zero_eq_eval_zero]
      have htmul : (Polynomial.X * P.divX + Polynomial.C (P.eval 0)) ⊗ₜ[k] ω =
          (Polynomial.X : k[X]) • (P.divX ⊗ₜ[k] ω) +
            Polynomial.C (P.eval 0) • ((1 : k[X]) ⊗ₜ[k] ω) := by
        rw [TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          smul_eq_mul, smul_eq_mul, mul_one]
      have hC_smul : Xtop.mkQ (mkMicrolocalBrieskorn δ f
          (Polynomial.C (P.eval 0) • ((1 : k[X]) ⊗ₜ[k] ω))) =
          P.eval 0 • Xtop.mkQ (mkMicrolocalBrieskorn δ f (1 ⊗ₜ[k] ω)) := by
        change Xtop.mkQ (mkMicrolocalBrieskorn δ f
          (algebraMap k k[X] (P.eval 0) • ((1 : k[X]) ⊗ₜ[k] ω))) = _
        rw [IsScalarTower.algebraMap_smul k[X] (P.eval 0)]
        exact (qMap.comp ((mkMicrolocalBrieskorn δ f).restrictScalars k)).map_smul (P.eval 0) _
      rw [htmul, map_add, map_smul, map_add, hC_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero Xtop).mpr
          (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top), zero_add]
    · rw [map_add, map_add, map_add, hx, hy]; rfl
@[grind =] theorem microlocalCentralFiberEquiv_mk_const
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    microlocalCentralFiberEquiv δ f
        (Submodule.Quotient.mk (mkMicrolocalBrieskornConst δ f ω)) =
      mkRelativeDifferentials δ f ω := by
  change ev0Raw δ f (1 ⊗ₜ[k] ω) = mkRelativeDifferentials δ f ω; simp [ev0Raw]
/-- Canonical `k`-linear identification of the central fiber `ℋ^{(0)} ⧸ X ℋ^{(0)}` with
`RingTheory.MilnorAlgebra δ f`. -/
noncomputable def microlocalCentralFiberEquivMilnor (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (MicrolocalBrieskornLattice δ f ⧸
        ((Polynomial.X : k[X]) • (⊤ : Submodule k[X] (MicrolocalBrieskornLattice δ f)))) ≃ₗ[k]
      RingTheory.MilnorAlgebra δ f :=
  (microlocalCentralFiberEquiv δ f).trans (relativeDifferentialsEquivMilnor δ f)
private noncomputable def rawPoleConn (f : O) :
    (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) →ₗ[k]
      (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  TensorProduct.lift
    { toFun := fun P ↦
        TensorProduct.mk k k[X] _ (Polynomial.X ^ 2 * Polynomial.derivative P) +
          (TensorProduct.mk k k[X] _ P).comp
            (LinearMap.lsmul O (⋀[O]^(n + 1) (Fin (n + 1) → O)) f |>.restrictScalars k)
      map_add' := fun P Q ↦ LinearMap.ext fun ω ↦ by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          Polynomial.derivative_add, mul_add, TensorProduct.add_tmul]
        abel
      map_smul' := fun c P ↦ LinearMap.ext fun ω ↦ by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          RingHom.id_apply, TensorProduct.mk_apply, Polynomial.derivative_smul, mul_smul_comm,
          TensorProduct.smul_tmul', smul_add] }
private lemma rawPoleConn_tmul (f : O) (P : k[X]) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    rawPoleConn f (P ⊗ₜ[k] ω) =
      (Polynomial.X ^ 2 * Polynomial.derivative P) ⊗ₜ[k] ω + P ⊗ₜ[k] (f • ω) := by
  simp [rawPoleConn]
private lemma rawPoleConn_smul (f : O) (P : k[X])
    (z : k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    rawPoleConn f (P • z) =
      (Polynomial.X ^ 2 * Polynomial.derivative P) • z + P • rawPoleConn f z := by
  refine TensorProduct.inductionOn z (fun Q ω ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [TensorProduct.smul_tmul', smul_eq_mul, rawPoleConn_tmul, rawPoleConn_tmul, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Polynomial.derivative_mul, mul_add, TensorProduct.add_tmul,
      show Polynomial.X ^ 2 * (Polynomial.derivative P * Q) =
        Polynomial.X ^ 2 * Polynomial.derivative P * Q by ring,
      show Polynomial.X ^ 2 * (P * Polynomial.derivative Q) =
        P * (Polynomial.X ^ 2 * Polynomial.derivative Q) by ring, add_assoc]
  · rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]; abel
private lemma deRhamDiffPow_smul_f (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (η : ⋀[O]^n (Fin (n + 1) → O)) :
    f • deRhamDiffPow δ n η = deRhamDiffPow δ n (f • η) - dfWedge δ f n η :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Submodule.coe_sub, coe_deRhamDiffPow_apply, coe_deRhamDiffPow_apply,
      Submodule.coe_smul, deRhamDiff_smul, coe_dfWedge_apply, df_def, add_sub_cancel_left]
/-- Regular-pole connection operator `t² ∂_t` (`X² ∂_X + f`) on `MicrolocalBrieskornLattice δ f`. -/
noncomputable def microlocalPoleConnection (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    MicrolocalBrieskornLattice δ f →ₗ[k] MicrolocalBrieskornLattice δ f :=
  Submodule.mapQ ((microlocalBrieskornRel δ f).restrictScalars k)
    ((microlocalBrieskornRel δ f).restrictScalars k) (rawPoleConn f) fun z hz ↦ by
      rw [Submodule.restrictScalars_mem] at hz
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun P x hx0 hx ↦ by
          rw [rawPoleConn_smul]
          exact add_mem ((microlocalBrieskornRel δ f).smul_mem _ hx0)
            ((microlocalBrieskornRel δ f).smul_mem _ hx)) hz
      obtain ⟨η, rfl⟩ := hx
      rw [brieskornRelGen_apply, map_sub, rawPoleConn_tmul, rawPoleConn_tmul,
        Polynomial.derivative_X, mul_one, Polynomial.derivative_one, mul_zero,
        TensorProduct.zero_tmul, zero_add, deRhamDiffPow_smul_f, ← map_smul (dfWedge δ f n),
        TensorProduct.tmul_sub]
      have hlin : (((Polynomial.X : k[X]) ^ 2) ⊗ₜ[k] deRhamDiffPow δ n η +
            ((Polynomial.X : k[X]) ⊗ₜ[k] deRhamDiffPow δ n (f • η) -
              (Polynomial.X : k[X]) ⊗ₜ[k] dfWedge δ f n η)) -
            (1 : k[X]) ⊗ₜ[k] dfWedge δ f n (f • η) =
          (Polynomial.X : k[X]) • brieskornRelGen δ f η + brieskornRelGen δ f (f • η) := by
        simp only [brieskornRelGen_apply, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, sq,
          mul_one]; abel
      rw [hlin]
      exact add_mem ((microlocalBrieskornRel δ f).smul_mem _ (Submodule.subset_span ⟨η, rfl⟩))
        (Submodule.subset_span ⟨f • η, rfl⟩)
@[simp, grind =] theorem microlocalPoleConnection_mk (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (P : k[X]) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    microlocalPoleConnection δ f (mkMicrolocalBrieskorn δ f (P ⊗ₜ[k] ω)) =
      mkMicrolocalBrieskorn δ f
        ((Polynomial.X ^ 2 * Polynomial.derivative P) ⊗ₜ[k] ω + P ⊗ₜ[k] (f • ω)) := by
  change mkMicrolocalBrieskorn δ f (rawPoleConn f (P ⊗ₜ[k] ω)) = _; rw [rawPoleConn_tmul]
/-- Pole-order-2 Leibniz rule `(t² ∂_t)(P • x) = (X² P') • x + P • (t² ∂_t)(x)` on `ℋ^{(0)}(f)`. -/
theorem microlocalPoleConnection_smul (δ : Fin (n + 1) → Derivation k O O) (f : O) (P : k[X])
    (x : MicrolocalBrieskornLattice δ f) :
    microlocalPoleConnection δ f (P • x) =
      (Polynomial.X ^ 2 * Polynomial.derivative P) • x + P • microlocalPoleConnection δ f x := by
  obtain ⟨z, rfl⟩ : ∃ z, mkMicrolocalBrieskorn δ f z = x := Submodule.mkQ_surjective _ x
  rw [← map_smul]
  change mkMicrolocalBrieskorn δ f (rawPoleConn f (P • z)) = _
  rw [rawPoleConn_smul, map_add, map_smul, map_smul]; rfl
/-- Defining relation generator `η ↦ 1 ⊗ dη - T 1 ⊗ (df ∧ η)` of `MicrolocalGaussManin`. -/
noncomputable def gaussManinRelGen (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    ⋀[O]^n (Fin (n + 1) → O) →ₗ[k] (k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  (TensorProduct.mk k k[T;T⁻¹] _ 1).comp (deRhamDiffPow δ n) -
    (TensorProduct.mk k k[T;T⁻¹] _ (LaurentPolynomial.T 1)).comp
      ((dfWedge δ f n).restrictScalars k)
@[simp, grind =] theorem gaussManinRelGen_apply (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (η : ⋀[O]^n (Fin (n + 1) → O)) :
    gaussManinRelGen δ f η =
      1 ⊗ₜ[k] deRhamDiffPow δ n η - LaurentPolynomial.T 1 ⊗ₜ[k] dfWedge δ f n η := by rfl
/-- Defining `k[T;T⁻¹]`-submodule of relations `(1 ⊗ dη - T 1 ⊗ (df ∧ η))`. -/
noncomputable def microlocalGaussManinRel (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Submodule k[T;T⁻¹] (k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  Submodule.span k[T;T⁻¹] (Set.range (gaussManinRelGen δ f))
/-- The **microlocal (Fourier–Laplace) Gauss–Manin module** `𝒢(f)` over `k[T;T⁻¹]` (`T 1 = τ`),
defined as `(k[T;T⁻¹] ⊗[k] Ω^{n + 1}) ⧸ microlocalGaussManinRel δ f`. -/
def MicrolocalGaussManin (δ : Fin (n + 1) → Derivation k O O) (f : O) : Type _ :=
  (k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) ⧸ microlocalGaussManinRel δ f
noncomputable instance instAddCommGroupMicrolocalGaussManin
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : AddCommGroup (MicrolocalGaussManin δ f) :=
  inferInstanceAs (AddCommGroup (_ ⧸ microlocalGaussManinRel δ f))
noncomputable instance instModuleLaurentMicrolocalGaussManin
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k[T;T⁻¹] (MicrolocalGaussManin δ f) :=
  inferInstanceAs (Module k[T;T⁻¹] (_ ⧸ microlocalGaussManinRel δ f))
noncomputable instance instModuleKMicrolocalGaussManin
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k (MicrolocalGaussManin δ f) :=
  inferInstanceAs (Module k (_ ⧸ microlocalGaussManinRel δ f))
instance instIsScalarTowerMicrolocalGaussManin
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[T;T⁻¹] (MicrolocalGaussManin δ f) :=
  inferInstanceAs (IsScalarTower k k[T;T⁻¹] (_ ⧸ microlocalGaussManinRel δ f))
/-- Canonical `k[T;T⁻¹]`-linear quotient map `k[T;T⁻¹] ⊗ Ω^{n + 1} →ₗ MicrolocalGaussManin`. -/
noncomputable def mkMicrolocalGaussManin (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) →ₗ[k[T;T⁻¹]] MicrolocalGaussManin δ f :=
  (microlocalGaussManinRel δ f).mkQ
private noncomputable def rawTauConn (f : O) :
    (k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) →ₗ[k]
      (k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  TensorProduct.lift
    { toFun := fun P ↦
        TensorProduct.mk k k[T;T⁻¹] _ (laurentTauDeriv P) -
          (TensorProduct.mk k k[T;T⁻¹] _ P).comp
            (LinearMap.lsmul O (⋀[O]^(n + 1) (Fin (n + 1) → O)) f |>.restrictScalars k)
      map_add' := fun P Q ↦ LinearMap.ext fun ω ↦ by
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          TensorProduct.mk_apply, map_add]
        abel
      map_smul' := fun c P ↦ LinearMap.ext fun ω ↦ by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          RingHom.id_apply, TensorProduct.mk_apply, Derivation.map_smul, TensorProduct.smul_tmul',
          smul_sub] }
private lemma rawTauConn_tmul (f : O) (P : k[T;T⁻¹]) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    rawTauConn f (P ⊗ₜ[k] ω) = laurentTauDeriv P ⊗ₜ[k] ω - P ⊗ₜ[k] (f • ω) := by
  simp [rawTauConn]
private lemma rawTauConn_smul (f : O) (P : k[T;T⁻¹])
    (z : k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    rawTauConn f (P • z) = laurentTauDeriv P • z + P • rawTauConn f z := by
  refine TensorProduct.inductionOn z (fun Q ω ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [TensorProduct.smul_tmul', smul_eq_mul, rawTauConn_tmul, rawTauConn_tmul, smul_sub,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm Q (laurentTauDeriv P), TensorProduct.add_tmul]; abel
  · rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]; abel
/-- The Fourier–Laplace `∂_τ`-connection on `MicrolocalGaussManin δ f`. -/
noncomputable def microlocalTauConnection (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    MicrolocalGaussManin δ f →ₗ[k] MicrolocalGaussManin δ f :=
  Submodule.mapQ ((microlocalGaussManinRel δ f).restrictScalars k)
    ((microlocalGaussManinRel δ f).restrictScalars k) (rawTauConn f) fun z hz ↦ by
      rw [Submodule.restrictScalars_mem] at hz
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun P x hx0 hx ↦ by
          rw [rawTauConn_smul]
          exact add_mem ((microlocalGaussManinRel δ f).smul_mem _ hx0)
            ((microlocalGaussManinRel δ f).smul_mem _ hx)) hz
      obtain ⟨η, rfl⟩ := hx
      rw [gaussManinRelGen_apply, map_sub, rawTauConn_tmul, rawTauConn_tmul,
        Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_sub, laurentTauDeriv_T,
        sub_self, LaurentPolynomial.T_zero, one_smul, deRhamDiffPow_smul_f,
        ← map_smul (dfWedge δ f n), TensorProduct.tmul_sub]
      rw [show -(1 ⊗ₜ[k] deRhamDiffPow δ n (f • η) - 1 ⊗ₜ[k] dfWedge δ f n η) -
          (1 ⊗ₜ[k] dfWedge δ f n η - LaurentPolynomial.T 1 ⊗ₜ[k] dfWedge δ f n (f • η)) =
          -gaussManinRelGen δ f (f • η) by rw [gaussManinRelGen_apply]; abel]
      exact neg_mem (Submodule.subset_span ⟨f • η, rfl⟩)
@[simp, grind =] theorem microlocalTauConnection_mk (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (P : k[T;T⁻¹]) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    microlocalTauConnection δ f (mkMicrolocalGaussManin δ f (P ⊗ₜ[k] ω)) =
      mkMicrolocalGaussManin δ f (laurentTauDeriv P ⊗ₜ[k] ω - P ⊗ₜ[k] (f • ω)) := by
  change mkMicrolocalGaussManin δ f (rawTauConn f (P ⊗ₜ[k] ω)) = _; rw [rawTauConn_tmul]
/-- Connection Leibniz rule `∂_τ(P • x) = P' • x + P • ∂_τ(x)` on `MicrolocalGaussManin δ f`. -/
theorem microlocalTauConnection_smul (δ : Fin (n + 1) → Derivation k O O) (f : O) (P : k[T;T⁻¹])
    (x : MicrolocalGaussManin δ f) :
    microlocalTauConnection δ f (P • x) =
      laurentTauDeriv P • x + P • microlocalTauConnection δ f x := by
  obtain ⟨z, rfl⟩ : ∃ z, mkMicrolocalGaussManin δ f z = x := Submodule.mkQ_surjective _ x
  rw [← map_smul]
  change mkMicrolocalGaussManin δ f (rawTauConn f (P • z)) = _
  rw [rawTauConn_smul, map_add, map_smul, map_smul]; rfl
private noncomputable def chartMap :
    (k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) →ₗ[k]
      (k[T;T⁻¹] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :=
  TensorProduct.map (Polynomial.aeval (LaurentPolynomial.T (-1) : k[T;T⁻¹])).toLinearMap
    LinearMap.id
/-- Canonical chart-at-infinity `k`-linear map `ℋ^{(0)}(f) →ₗ[k] 𝒢(f)` induced by `X = t ↦ T (-1)`.
-/
noncomputable def microlocalBrieskornToGaussManin (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    MicrolocalBrieskornLattice δ f →ₗ[k] MicrolocalGaussManin δ f := by
  have hsmul (P : k[X]) (z : k[X] ⊗[k] ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
      chartMap (O := O) (n := n) (P • z) =
        Polynomial.aeval (LaurentPolynomial.T (-1) : k[T;T⁻¹]) P •
          chartMap (O := O) (n := n) z := by
    refine TensorProduct.inductionOn z (fun Q ω ↦ ?_) (fun x y hx hy ↦ ?_)
    · simp only [chartMap, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, LinearMap.id_apply, map_mul]
    · rw [smul_add, map_add, hx, hy, map_add, smul_add]
  exact Submodule.mapQ ((microlocalBrieskornRel δ f).restrictScalars k)
    ((microlocalGaussManinRel δ f).restrictScalars k) (chartMap (O := O) (n := n)) fun z hz ↦ by
      rw [Submodule.restrictScalars_mem] at hz
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun P x _ hx ↦ by rw [hsmul]; exact (microlocalGaussManinRel δ f).smul_mem _ hx) hz
      obtain ⟨η, rfl⟩ := hx; rw [brieskornRelGen_apply, map_sub]
      simp only [chartMap, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        Polynomial.aeval_X, map_one]
      have hrel : LaurentPolynomial.T (-1) ⊗ₜ[k] deRhamDiffPow δ n η - 1 ⊗ₜ[k] dfWedge δ f n η =
          (LaurentPolynomial.T (-1) : k[T;T⁻¹]) • gaussManinRelGen δ f η := by
        rw [gaussManinRelGen_apply, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          smul_eq_mul, smul_eq_mul, mul_one, ← LaurentPolynomial.T_add, neg_add_cancel,
          LaurentPolynomial.T_zero]
      rw [hrel]; exact (microlocalGaussManinRel δ f).smul_mem _ (Submodule.subset_span ⟨η, rfl⟩)
@[simp, grind =] theorem microlocalBrieskornToGaussManin_mk
    (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (P : k[X]) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    microlocalBrieskornToGaussManin δ f (mkMicrolocalBrieskorn δ f (P ⊗ₜ[k] ω)) =
      mkMicrolocalGaussManin δ f
        (Polynomial.aeval (LaurentPolynomial.T (-1) : k[T;T⁻¹]) P ⊗ₜ[k] ω) := by
  change mkMicrolocalGaussManin δ f (chartMap (O := O) (n := n) (P ⊗ₜ[k] ω)) = _
  simp [chartMap]
/-- Semilinearity of `microlocalBrieskornToGaussManin` along `P(X) ↦ P(T (-1))`. -/
theorem microlocalBrieskornToGaussManin_smul (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (P : k[X]) (x : MicrolocalBrieskornLattice δ f) :
    microlocalBrieskornToGaussManin δ f (P • x) =
      Polynomial.aeval (LaurentPolynomial.T (-1) : k[T;T⁻¹]) P •
        microlocalBrieskornToGaussManin δ f x := by
  obtain ⟨z, rfl⟩ : ∃ z, mkMicrolocalBrieskorn δ f z = x := Submodule.mkQ_surjective _ x
  refine TensorProduct.inductionOn z (fun Q ω ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, microlocalBrieskornToGaussManin_mk,
      microlocalBrieskornToGaussManin_mk, map_mul, ← map_smul, TensorProduct.smul_tmul',
      smul_eq_mul]
  · rw [map_add, smul_add, map_add, hx, hy, map_add, smul_add]
/-- Intertwining identity `t² ∂_t = -∂_τ` along `microlocalBrieskornToGaussManin`. -/
theorem microlocalBrieskornToGaussManin_poleConnection
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (x : MicrolocalBrieskornLattice δ f) :
    microlocalBrieskornToGaussManin δ f (microlocalPoleConnection δ f x) =
      -microlocalTauConnection δ f (microlocalBrieskornToGaussManin δ f x) := by
  obtain ⟨z, rfl⟩ : ∃ z, mkMicrolocalBrieskorn δ f z = x := Submodule.mkQ_surjective _ x
  refine TensorProduct.inductionOn z (fun P ω ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [microlocalPoleConnection_mk, map_add, map_add, microlocalBrieskornToGaussManin_mk,
      microlocalBrieskornToGaussManin_mk, microlocalBrieskornToGaussManin_mk,
      microlocalTauConnection_mk, laurentTauDeriv_aeval_T_neg_one, TensorProduct.neg_tmul,
      ← map_add, ← map_neg]
    congr 1; abel
  · rw [map_add, map_add, map_add, hx, hy, map_add, map_add, neg_add]
/-- Increasing `ℤ`-indexed Hodge/Brieskorn filtration `𝒢_p = τ^p • im(ℋ^{(0)} → 𝒢)` on
`MicrolocalGaussManin δ f`. -/
noncomputable def microlocalFiltration (δ : Fin (n + 1) → Derivation k O O) (f : O) (p : ℤ) :
    Submodule k (MicrolocalGaussManin δ f) :=
  latticeFiltration (LinearMap.range (microlocalBrieskornToGaussManin δ f)) p
@[simp, grind =] theorem microlocalFiltration_zero (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    microlocalFiltration δ f 0 = LinearMap.range (microlocalBrieskornToGaussManin δ f) :=
  latticeFiltration_zero _
/-- Stability `t • 𝒢_0 ⊆ 𝒢_0` (`𝒢_{-1} ⊆ 𝒢_0`) of the microlocal Brieskorn image in `𝒢(f)`. -/
theorem microlocalFiltration_neg_one_le_zero (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    microlocalFiltration δ f (-1) ≤ microlocalFiltration δ f 0 := by
  rw [microlocalFiltration, microlocalFiltration_zero]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨(Polynomial.X : k[X]) • x, ?_⟩
  rw [microlocalBrieskornToGaussManin_smul, Polynomial.aeval_X]; rfl
/-- The microlocal Brieskorn filtration `microlocalFiltration δ f` is `Monotone`. -/
theorem monotone_microlocalFiltration (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Monotone (microlocalFiltration δ f) :=
  monotone_latticeFiltration
    (by simpa [microlocalFiltration] using microlocalFiltration_neg_one_le_zero δ f)
/-- Exhaustiveness `⨆ p : ℤ, microlocalFiltration δ f p = ⊤` of `microlocalFiltration`. -/
theorem iSup_microlocalFiltration (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (⨆ p : ℤ, microlocalFiltration δ f p) = ⊤ := by
  rw [eq_top_iff]; rintro y -
  obtain ⟨z, rfl⟩ : ∃ z, mkMicrolocalGaussManin δ f z = y := Submodule.mkQ_surjective _ y
  refine TensorProduct.inductionOn z (fun P ω ↦ ?_) (fun x y hx hy ↦ ?_)
  · induction P using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [TensorProduct.add_tmul, map_add]; exact add_mem hp hq
    | C_mul_T m c =>
      refine Submodule.mem_iSup_of_mem m ?_
      rw [microlocalFiltration, latticeFiltration, Submodule.mem_map]
      refine ⟨microlocalBrieskornToGaussManin δ f (mkMicrolocalBrieskorn δ f (1 ⊗ₜ[k] (c • ω))),
        ⟨_, rfl⟩, ?_⟩
      change tauPowEquiv m _ = _
      rw [microlocalBrieskornToGaussManin_mk, map_one, tauPowEquiv_apply, ← map_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', LaurentPolynomial.smul_eq_C_mul]
  · rw [map_add]; exact add_mem hx hy

end MicrolocalBrieskornAndGaussManin

/-! ### 3. Sabbah–Saito `V`-Filtration Gluing and M. Saito's Opposite Filtration -/

section VFiltrationAndOppositeFiltration

/-- Mixin characterizing a decreasing `ℚ`-indexed **Kashiwara–Malgrange `V`-filtration** on a
`k[T;T⁻¹]`-module `G` satisfying `τ(V^α) = V^{α - 1}`. -/
class IsVFiltration (k : Type*) {G : Type*} [CommRing k] [AddCommGroup G] [Module k G]
    [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] (V : ℚ → Submodule k G) : Prop where
  /-- Decreasing monotonicity `α ≤ β → V β ≤ V α`. -/
  antitone : Antitone V
  /-- `τ`-shift compatibility `(V α).map (tauPowEquiv 1) = V (α - 1)`. -/
  map_tau (α : ℚ) : (V α).map (tauPowEquiv (k := k) (G := G) 1).toLinearMap = V (α - 1)
variable {k G : Type*} [CommRing k] [AddCommGroup G] [Module k G] [Module k[T;T⁻¹] G]
  [IsScalarTower k k[T;T⁻¹] G] {V : ℚ → Submodule k G}
/-- Strict `V`-filtration step `V^{> α} = ⨆ β > α, V^β`. -/
@[expose] noncomputable def vFiltrationGt (V : ℚ → Submodule k G) (α : ℚ) : Submodule k G :=
  ⨆ (β : ℚ) (_ : α < β), V β
theorem vFiltrationGt_le [IsVFiltration k V] (α : ℚ) : vFiltrationGt V α ≤ V α :=
  iSup₂_le fun _ hβ ↦ IsVFiltration.antitone hβ.le
/-- `τ^p`-shift formula `(V α).map (tauPowEquiv p) = V (α - p)` for all `p : ℤ` and `α : ℚ`. -/
theorem IsVFiltration.map_tauPow [IsVFiltration k V] (p : ℤ) (α : ℚ) :
    (V α).map (tauPowEquiv (k := k) (G := G) p).toLinearMap = V (α - p) := by
  induction p using Int.induction_on generalizing α with
  | zero => simp [tauPowEquiv_zero]
  | succ m ih =>
    have htr : (tauPowEquiv (k := k) (G := G) ((m : ℤ) + 1)).toLinearMap =
        (tauPowEquiv 1).toLinearMap.comp (tauPowEquiv (m : ℤ)).toLinearMap :=
      congrArg LinearEquiv.toLinearMap (tauPowEquiv_trans (m : ℤ) 1).symm
    rw [htr, Submodule.map_comp, ih, IsVFiltration.map_tau]
    congr 1; push_cast; ring
  | pred m ih =>
    have heq := IsVFiltration.map_tau (k := k) (V := V) (α - (-(m : ℤ) - 1))
    have harg : α - (-(m : ℤ) - 1) - 1 = α - (-(m : ℤ)) := by push_cast; ring
    rw [harg] at heq
    have hmap := congrArg (Submodule.map (tauPowEquiv (k := k) (G := G) (-1)).toLinearMap) heq.symm
    rw [← Submodule.map_comp] at hmap
    have hcomp : (tauPowEquiv (k := k) (G := G) (-1)).toLinearMap.comp (tauPowEquiv 1).toLinearMap =
        LinearMap.id := LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tauPowEquiv_apply, ← mul_smul,
        ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_smul,
        LinearMap.id_apply]
    rw [hcomp, Submodule.map_id] at hmap
    have htr : (tauPowEquiv (k := k) (G := G) (-(m : ℤ) - 1)).toLinearMap =
        (tauPowEquiv (-1)).toLinearMap.comp (tauPowEquiv (-(m : ℤ))).toLinearMap := by
      rw [sub_eq_add_neg]
      exact congrArg LinearEquiv.toLinearMap (tauPowEquiv_trans (-(m : ℤ)) (-1)).symm
    rw [htr, Submodule.map_comp, ih, Int.cast_neg, hmap]
    congr 1; push_cast; ring
theorem map_tauPow_vFiltrationGt [IsVFiltration k V] (p : ℤ) (α : ℚ) :
    (vFiltrationGt V α).map (tauPowEquiv (k := k) (G := G) p).toLinearMap =
      vFiltrationGt V (α - p) := by
  rw [vFiltrationGt, vFiltrationGt, Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun β ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun hβ ↦ ?_
    rw [IsVFiltration.map_tauPow]; exact le_iSup₂_of_le (β - p) (by linarith) le_rfl
  · refine iSup₂_le fun γ hγ ↦ ?_
    have hle : (V (γ + p)).map (tauPowEquiv (k := k) (G := G) p).toLinearMap ≤
        ⨆ β, (⨆ (_ : α < β), V β).map (tauPowEquiv p).toLinearMap := by
      refine le_iSup_of_le (γ + p) ?_; rw [Submodule.map_iSup]
      exact le_iSup_of_le (by linarith) le_rfl
    rwa [IsVFiltration.map_tauPow, add_sub_cancel_right] at hle
/-- **Sabbah–Saito `V`-filtration gluing isomorphism (subquotient form)**: multiplication by
`τ^{-p}` (`tauPowEquiv (-p)`) identifies `(G_p ⊓ V^α) ⧸ ((G_{p-1} ⊓ V^α) ⊔ (G_p ⊓ V^{> α}))` with
`(V^{α + p} ⊓ H0) ⧸ ((V^{α + p} ⊓ G_{-1}) ⊔ (V^{> α + p} ⊓ H0))`. -/
noncomputable def vFiltrationGluingSubquotEquiv [IsVFiltration k V] (H0 : Submodule k G)
    (α : ℚ) (p : ℤ) :
    (↥(latticeFiltration H0 p ⊓ V α) ⧸
        Submodule.comap (latticeFiltration H0 p ⊓ V α).subtype
          ((latticeFiltration H0 (p - 1) ⊓ V α) ⊔ (latticeFiltration H0 p ⊓ vFiltrationGt V α)))
      ≃ₗ[k]
    (↥(V (α + p) ⊓ H0) ⧸
        Submodule.comap (V (α + p) ⊓ H0).subtype
          ((V (α + p) ⊓ latticeFiltration H0 (-1)) ⊔ (vFiltrationGt V (α + p) ⊓ H0))) := by
  let eTop : ↥(latticeFiltration H0 p ⊓ V α) ≃ₗ[k] ↥(V (α + p) ⊓ H0) :=
    ((tauPowEquiv (k := k) (G := G) (-p)).submoduleMap (latticeFiltration H0 p ⊓ V α)).trans
      (LinearEquiv.ofEq _ _ <| by
        rw [Submodule.map_inf _ (tauPowEquiv (-p)).injective, map_tauPowEquiv_latticeFiltration,
          add_neg_cancel, latticeFiltration_zero, IsVFiltration.map_tauPow, Int.cast_neg,
          sub_neg_eq_add, inf_comm])
  refine Submodule.Quotient.equiv _ _ eTop ?_
  ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, hx_sub, hxy⟩
    have hyeq : y = tauPowEquiv (k := k) (-p) x := (congrArg Subtype.val hxy).symm
    have hmap : tauPowEquiv (k := k) (-p) x ∈
        ((latticeFiltration H0 (p - 1) ⊓ V α) ⊔
          (latticeFiltration H0 p ⊓ vFiltrationGt V α)).map (tauPowEquiv (-p)).toLinearMap :=
      ⟨x, hx_sub, rfl⟩
    rw [Submodule.map_sup, Submodule.map_inf _ (tauPowEquiv (-p)).injective,
      Submodule.map_inf _ (tauPowEquiv (-p)).injective, map_tauPowEquiv_latticeFiltration,
      map_tauPowEquiv_latticeFiltration, show p - 1 + -p = -1 by omega, add_neg_cancel,
      latticeFiltration_zero, IsVFiltration.map_tauPow, map_tauPow_vFiltrationGt,
      Int.cast_neg, sub_neg_eq_add, inf_comm (latticeFiltration H0 (-1)), inf_comm H0] at hmap
    rwa [← hyeq] at hmap
  · intro hy_sub
    refine ⟨eTop.symm ⟨y, hy⟩, ?_, eTop.apply_symm_apply ⟨y, hy⟩⟩
    have hxsym : (eTop.symm ⟨y, hy⟩ : G) = tauPowEquiv (k := k) p y := by
      simp [eTop, tauPowEquiv_symm, neg_neg]
    rw [hxsym]
    have hmap : tauPowEquiv (k := k) p y ∈
        ((V (α + p) ⊓ latticeFiltration H0 (-1)) ⊔
          (vFiltrationGt V (α + p) ⊓ H0)).map (tauPowEquiv p).toLinearMap :=
      ⟨y, hy_sub, rfl⟩
    rw [Submodule.map_sup, Submodule.map_inf _ (tauPowEquiv p).injective,
      Submodule.map_inf _ (tauPowEquiv p).injective, map_tauPowEquiv_latticeFiltration,
      show (-1 : ℤ) + p = p - 1 by omega, IsVFiltration.map_tauPow, map_tauPow_vFiltrationGt,
      add_sub_cancel_right, ← latticeFiltration, inf_comm (V α), inf_comm (vFiltrationGt V α)]
      at hmap
    exact hmap
/-- Graded `V`-piece `C_α = V^α ⧸ V^{> α}`. -/
abbrev vGraded (V : ℚ → Submodule k G) (α : ℚ) : Type _ :=
  ↥(V α) ⧸ Submodule.comap (V α).subtype (vFiltrationGt V α)
/-- Canonical `τ^j`-shift isomorphism `C_{α + j} ≃ₗ[k] C_α` on graded `V`-pieces. -/
noncomputable def vGradedTauShift [IsVFiltration k V] (j : ℤ) (α : ℚ) :
    vGraded V (α + j) ≃ₗ[k] vGraded V α := by
  have hmapV : (V (α + j)).map (tauPowEquiv (k := k) (G := G) j).toLinearMap = V α := by
    rw [IsVFiltration.map_tauPow, add_sub_cancel_right]
  have hmapGt : (vFiltrationGt V (α + j)).map
      (tauPowEquiv (k := k) (G := G) j).toLinearMap = vFiltrationGt V α := by
    rw [map_tauPow_vFiltrationGt, add_sub_cancel_right]
  let eTop : ↥(V (α + j)) ≃ₗ[k] ↥(V α) :=
    ((tauPowEquiv (k := k) (G := G) j).submoduleMap (V (α + j))).trans (LinearEquiv.ofEq _ _ hmapV)
  refine Submodule.Quotient.equiv _ _ eTop ?_
  ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, hx_gt, hxy⟩
    have hyeq : y = tauPowEquiv (k := k) j x := (congrArg Subtype.val hxy).symm
    rw [hyeq, ← hmapGt]; exact ⟨x, hx_gt, rfl⟩
  · intro hy_gt
    refine ⟨eTop.symm ⟨y, hy⟩, ?_, eTop.apply_symm_apply ⟨y, hy⟩⟩
    have hxsym : (eTop.symm ⟨y, hy⟩ : G) = tauPowEquiv (k := k) (-j) y := by
      simp [eTop, tauPowEquiv_symm]
    rw [hxsym]
    have h := map_tauPow_vFiltrationGt (k := k) (V := V) (-j) α
    rw [Int.cast_neg, sub_neg_eq_add] at h
    rw [← h]; exact ⟨y, hy_gt, rfl⟩
/-- Increasing filtration `F_p(C_α) = im(G_p ⊓ V^α → C_α)` induced by `H0` on `C_α = vGraded V α`.
-/
noncomputable def inducedLatticeFiltration (V : ℚ → Submodule k G) (H0 : Submodule k G)
    (α : ℚ) (p : ℤ) : Submodule k (vGraded V α) :=
  Submodule.map (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ
    (Submodule.comap (V α).subtype (latticeFiltration H0 p))
theorem monotone_inducedLatticeFiltration (V : ℚ → Submodule k G) {H0 : Submodule k G}
    (hH0 : latticeFiltration H0 (-1) ≤ H0) (α : ℚ) :
    Monotone (inducedLatticeFiltration V H0 α) :=
  fun _ _ hpq ↦ Submodule.map_mono (Submodule.comap_mono (monotone_latticeFiltration hH0 hpq))
/-- If `⨆ p : ℤ, latticeFiltration H0 p = ⊤` and `t(H0) ⊆ H0`, then `inducedLatticeFiltration` is
exhaustive on every `C_α`. -/
theorem iSup_inducedLatticeFiltration_eq_top (V : ℚ → Submodule k G) {H0 : Submodule k G}
    (hH0 : latticeFiltration H0 (-1) ≤ H0)
    (hExhaust : (⨆ p : ℤ, latticeFiltration H0 p) = ⊤) (α : ℚ) :
    (⨆ p : ℤ, inducedLatticeFiltration V H0 α p) = ⊤ := by
  rw [eq_top_iff]; rintro z -
  obtain ⟨⟨x, hxV⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  have hx_top : x ∈ ⨆ p : ℤ, latticeFiltration H0 p := by rw [hExhaust]; exact Submodule.mem_top
  obtain ⟨p, hp⟩ := (Submodule.mem_iSup_of_directed _
    (monotone_latticeFiltration hH0).directed_le).mp hx_top
  exact Submodule.mem_iSup_of_mem p ⟨⟨x, hxV⟩, hp, rfl⟩
/-- Under `vGradedTauShift j α`, `F_q(C_{α + j})` maps onto `F_{q + j}(C_α)`. -/
theorem map_vGradedTauShift_inducedLatticeFiltration [IsVFiltration k V] (H0 : Submodule k G)
    (α : ℚ) (j q : ℤ) :
    (inducedLatticeFiltration V H0 (α + j) q).map
        (vGradedTauShift (k := k) (V := V) j α).toLinearMap =
      inducedLatticeFiltration V H0 α (q + j) := by
  ext z; simp only [Submodule.mem_map, inducedLatticeFiltration]
  constructor
  · rintro ⟨_, ⟨⟨x, hxV⟩, hxG, rfl⟩, rfl⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hxG
    have hxV' : tauPowEquiv (k := k) j x ∈ V α := by
      have hm : tauPowEquiv (k := k) j x ∈ (V (α + j)).map (tauPowEquiv (k := k) j).toLinearMap :=
        Submodule.mem_map.mpr ⟨x, hxV, rfl⟩
      rwa [IsVFiltration.map_tauPow, add_sub_cancel_right] at hm
    have hxG' : tauPowEquiv (k := k) j x ∈ latticeFiltration H0 (q + j) := by
      rw [← map_tauPowEquiv_latticeFiltration]; exact Submodule.mem_map.mpr ⟨x, hxG, rfl⟩
    exact ⟨⟨tauPowEquiv (k := k) j x, hxV'⟩, hxG', rfl⟩
  · rintro ⟨⟨y, hyV⟩, hyG, rfl⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hyG
    have hxV : tauPowEquiv (k := k) (-j) y ∈ V (α + j) := by
      have hm : tauPowEquiv (k := k) (-j) y ∈ (V α).map (tauPowEquiv (k := k) (-j)).toLinearMap :=
        Submodule.mem_map.mpr ⟨y, hyV, rfl⟩
      rwa [IsVFiltration.map_tauPow, Int.cast_neg, sub_neg_eq_add] at hm
    have hxG : tauPowEquiv (k := k) (-j) y ∈ latticeFiltration H0 q := by
      have hm : tauPowEquiv (k := k) (-j) y ∈
          (latticeFiltration H0 (q + j)).map (tauPowEquiv (k := k) (-j)).toLinearMap :=
        Submodule.mem_map.mpr ⟨y, hyG, rfl⟩
      rwa [map_tauPowEquiv_latticeFiltration, add_neg_cancel_right] at hm
    refine ⟨(Submodule.comap (V (α + j)).subtype (vFiltrationGt V (α + j))).mkQ
        ⟨tauPowEquiv (k := k) (-j) y, hxV⟩,
      ⟨⟨tauPowEquiv (k := k) (-j) y, hxV⟩, hxG, rfl⟩, ?_⟩
    change (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ
        ⟨tauPowEquiv (k := k) j (tauPowEquiv (k := k) (-j) y), _⟩ =
      (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ ⟨y, hyV⟩
    congr 1; apply Subtype.ext; exact (tauPowEquiv (k := k) j).apply_symm_apply y
/-- Central fiber `H0 ⧸ (H0 ⊓ G_{-1})` (`= H0 ⧸ t H0` when `t H0 ⊆ H0`) of a lattice `H0 ⊆ G`. -/
abbrev centralFiber (H0 : Submodule k G) : Type _ :=
  ↥H0 ⧸ Submodule.comap H0.subtype (latticeFiltration H0 (-1))
/-- Induced `V`-filtration `V^γ(H0 ⧸ t H0)` on `centralFiber H0`. -/
@[expose] noncomputable def centralVFiltration (V : ℚ → Submodule k G) (H0 : Submodule k G)
    (γ : ℚ) : Submodule k (centralFiber H0) :=
  Submodule.map (Submodule.comap H0.subtype (latticeFiltration H0 (-1))).mkQ
    (Submodule.comap H0.subtype (V γ))
/-- Strict induced `V`-filtration step `V^{> γ}(H0 ⧸ t H0)` on `centralFiber H0`. -/
@[expose] noncomputable def centralVFiltrationGt (V : ℚ → Submodule k G) (H0 : Submodule k G)
    (γ : ℚ) : Submodule k (centralFiber H0) :=
  Submodule.map (Submodule.comap H0.subtype (latticeFiltration H0 (-1))).mkQ
    (Submodule.comap H0.subtype (vFiltrationGt V γ))
/-- Definitional unfolding of `centralVFiltrationGt`. -/
theorem centralVFiltrationGt_def (V : ℚ → Submodule k G) (H0 : Submodule k G) (γ : ℚ) :
    centralVFiltrationGt V H0 γ =
      Submodule.map (Submodule.comap H0.subtype (latticeFiltration H0 (-1))).mkQ
        (Submodule.comap H0.subtype (vFiltrationGt V γ)) := rfl
/-- Graded piece `Gr_p^F(C_α)` of `inducedLatticeFiltration V H0 α`. -/
abbrev gradedInducedLattice (V : ℚ → Submodule k G) (H0 : Submodule k G) (α : ℚ) (p : ℤ) : Type _ :=
  ↥(inducedLatticeFiltration V H0 α p) ⧸
    Submodule.comap (inducedLatticeFiltration V H0 α p).subtype
      (inducedLatticeFiltration V H0 α (p - 1))
/-- Graded piece `Gr_V^γ(H0 ⧸ t H0)` of `centralVFiltration V H0`. -/
abbrev gradedCentralV (V : ℚ → Submodule k G) (H0 : Submodule k G) (γ : ℚ) : Type _ :=
  ↥(centralVFiltration V H0 γ) ⧸
    Submodule.comap (centralVFiltration V H0 γ).subtype (centralVFiltrationGt V H0 γ)
/-- **Sabbah–Saito `V`-filtration gluing isomorphism (graded form)**: when `t(H0) ⊆ H0`,
`Gr_p^F(C_α) ≃ₗ[k] Gr_V^{α + p}(H0 ⧸ t H0)`. -/
noncomputable def gradedLatticeEquivGradedCentralV [IsVFiltration k V] {H0 : Submodule k G}
    (hH0 : latticeFiltration H0 (-1) ≤ H0) (α : ℚ) (p : ℤ) :
    gradedInducedLattice V H0 α p ≃ₗ[k] gradedCentralV V H0 (α + p) := by
  let qV := (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ
  let iL : ↥(latticeFiltration H0 p ⊓ V α) →ₗ[k] ↥(inducedLatticeFiltration V H0 α p) :=
    { toFun := fun x ↦ ⟨qV ⟨x.1, x.2.2⟩, ⟨⟨x.1, x.2.2⟩, x.2.1, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (qV.map_add ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩)
      map_smul' := fun c x ↦ Subtype.ext <| by simpa using qV.map_smul c ⟨x.1, x.2.2⟩ }
  let qL : ↥(latticeFiltration H0 p ⊓ V α) →ₗ[k] gradedInducedLattice V H0 α p :=
    (Submodule.comap (inducedLatticeFiltration V H0 α p).subtype
      (inducedLatticeFiltration V H0 α (p - 1))).mkQ.comp iL
  have hsurjL : Surjective qL := fun q ↦ by
    obtain ⟨⟨_, ⟨⟨x, hxV⟩, hxG, rfl⟩⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨⟨x, hxG, hxV⟩, rfl⟩
  have hkerL : LinearMap.ker qL =
      Submodule.comap (latticeFiltration H0 p ⊓ V α).subtype
        ((latticeFiltration H0 (p - 1) ⊓ V α) ⊔ (latticeFiltration H0 p ⊓ vFiltrationGt V α)) := by
    ext ⟨x, hxG, hxV⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    change (Submodule.comap (inducedLatticeFiltration V H0 α p).subtype
      (inducedLatticeFiltration V H0 α (p - 1))).mkQ (iL ⟨x, hxG, hxV⟩) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change Submodule.Quotient.mk ⟨x, hxV⟩ ∈ inducedLatticeFiltration V H0 α (p - 1) ↔ _
    rw [inducedLatticeFiltration, Submodule.mem_map]
    constructor
    · rintro ⟨⟨y, hyV⟩, hyG, hyx⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hyG
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, map_sub,
        Submodule.coe_subtype] at hyx
      have hdiff : x - y ∈ vFiltrationGt V α := by simpa using neg_mem hyx
      have hyGp : y ∈ latticeFiltration H0 p :=
        monotone_latticeFiltration hH0 (by omega : p - 1 ≤ p) hyG
      exact Submodule.mem_sup.mpr ⟨y, ⟨hyG, hyV⟩, x - y, ⟨sub_mem hxG hyGp, hdiff⟩,
        add_sub_cancel y x⟩
    · intro hmem
      obtain ⟨y, ⟨hyG, hyV⟩, w, ⟨_, hwGt⟩, rfl⟩ := Submodule.mem_sup.mp hmem
      refine ⟨⟨y, hyV⟩, hyG, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, map_sub,
        Submodule.coe_subtype]
      simpa using neg_mem hwGt
  let eL := (Submodule.quotEquivOfEq _ _ hkerL.symm).trans
    (LinearMap.quotKerEquivOfSurjective qL hsurjL)
  let qH := (Submodule.comap H0.subtype (latticeFiltration H0 (-1))).mkQ
  let iR : ↥(V (α + p) ⊓ H0) →ₗ[k] ↥(centralVFiltration V H0 (α + p)) :=
    { toFun := fun x ↦ ⟨qH ⟨x.1, x.2.2⟩, ⟨⟨x.1, x.2.2⟩, x.2.1, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (qH.map_add ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩)
      map_smul' := fun c x ↦ Subtype.ext <| by simpa using qH.map_smul c ⟨x.1, x.2.2⟩ }
  let qR : ↥(V (α + p) ⊓ H0) →ₗ[k] gradedCentralV V H0 (α + p) :=
    (Submodule.comap (centralVFiltration V H0 (α + p)).subtype
      (centralVFiltrationGt V H0 (α + p))).mkQ.comp iR
  have hsurjR : Surjective qR := fun q ↦ by
    obtain ⟨⟨_, ⟨⟨x, hxH⟩, hxV, rfl⟩⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨⟨x, hxV, hxH⟩, rfl⟩
  have hkerR : LinearMap.ker qR =
      Submodule.comap (V (α + p) ⊓ H0).subtype
        ((V (α + p) ⊓ latticeFiltration H0 (-1)) ⊔ (vFiltrationGt V (α + p) ⊓ H0)) := by
    ext ⟨x, hxV, hxH⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    change (Submodule.comap (centralVFiltration V H0 (α + p)).subtype
      (centralVFiltrationGt V H0 (α + p))).mkQ (iR ⟨x, hxV, hxH⟩) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change Submodule.Quotient.mk ⟨x, hxH⟩ ∈ centralVFiltrationGt V H0 (α + p) ↔ _
    rw [centralVFiltrationGt, Submodule.mem_map]
    constructor
    · rintro ⟨⟨y, hyH⟩, hyGt, hyx⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hyGt
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, map_sub,
        Submodule.coe_subtype] at hyx
      have hdiff : x - y ∈ latticeFiltration H0 (-1) := by simpa using neg_mem hyx
      have hyV : y ∈ V (α + p) := vFiltrationGt_le (α + p) hyGt
      exact Submodule.mem_sup.mpr ⟨x - y, ⟨sub_mem hxV hyV, hdiff⟩, y, ⟨hyGt, hyH⟩,
        sub_add_cancel x y⟩
    · intro hmem
      obtain ⟨u, ⟨_, huG⟩, y, ⟨hyGt, hyH⟩, rfl⟩ := Submodule.mem_sup.mp hmem
      refine ⟨⟨y, hyH⟩, hyGt, ?_⟩
      rw [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, map_sub,
        Submodule.coe_subtype]
      simpa using neg_mem huG
  let eR := (Submodule.quotEquivOfEq _ _ hkerR.symm).trans
    (LinearMap.quotKerEquivOfSurjective qR hsurjR)
  exact eL.symm.trans ((vFiltrationGluingSubquotEquiv H0 α p).trans eR)
/-- Predicate asserting that `S : ∀ γ : ℚ, Submodule k (vGraded V γ)` is a `k`-linear splitting of
`F_0(C_γ) = S γ ⊕ F_{-1}(C_γ)` (equivalently, a section of `Gr_V^γ H0 ↠ Gr_V^γ(H0 ⧸ t H0)`). -/
structure IsVFiltrationSplitting (V : ℚ → Submodule k G) (H0 : Submodule k G)
    (S : ∀ γ : ℚ, Submodule k (vGraded V γ)) : Prop where
  /-- Each `S γ` lies in `F_0(C_γ)`. -/
  le_zero (γ : ℚ) : S γ ≤ inducedLatticeFiltration V H0 γ 0
  /-- `S γ` has trivial intersection with `F_{-1}(C_γ)`. -/
  disjoint_neg_one (γ : ℚ) : Disjoint (S γ) (inducedLatticeFiltration V H0 γ (-1))
  /-- `S γ` and `F_{-1}(C_γ)` span `F_0(C_γ)`. -/
  sup_neg_one (γ : ℚ) :
    S γ ⊔ inducedLatticeFiltration V H0 γ (-1) = inducedLatticeFiltration V H0 γ 0
/-- The `j`-th transported bigraded summand `τ^j S(α + j) ⊆ C_α`. -/
@[expose] noncomputable def gradedSummand [IsVFiltration k V]
    (S : ∀ γ : ℚ, Submodule k (vGraded V γ)) (α : ℚ) (j : ℤ) : Submodule k (vGraded V α) :=
  (S (α + j)).map (vGradedTauShift (k := k) (V := V) j α).toLinearMap
private lemma gradedSummand_step [IsVFiltration k V] {H0 : Submodule k G}
    {S : ∀ γ : ℚ, Submodule k (vGraded V γ)} (hS : IsVFiltrationSplitting V H0 S)
    (α : ℚ) (j : ℤ) :
    gradedSummand S α j ≤ inducedLatticeFiltration V H0 α j ∧
      Disjoint (gradedSummand S α j) (inducedLatticeFiltration V H0 α (j - 1)) ∧
      gradedSummand S α j ⊔ inducedLatticeFiltration V H0 α (j - 1) =
        inducedLatticeFiltration V H0 α j := by
  let e := vGradedTauShift (k := k) (V := V) j α
  have hF0 : (inducedLatticeFiltration V H0 (α + j) 0).map e.toLinearMap =
      inducedLatticeFiltration V H0 α j := by
    simpa using map_vGradedTauShift_inducedLatticeFiltration H0 α j 0
  have hFm1 : (inducedLatticeFiltration V H0 (α + j) (-1)).map e.toLinearMap =
      inducedLatticeFiltration V H0 α (j - 1) := by
    simpa [sub_eq_add_neg, add_comm] using
      map_vGradedTauShift_inducedLatticeFiltration H0 α j (-1)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hF0]; exact Submodule.map_mono (hS.le_zero (α + j))
  · rw [disjoint_iff, ← hFm1, gradedSummand, ← Submodule.map_inf _ e.injective,
      (hS.disjoint_neg_one (α + j)).eq_bot, Submodule.map_bot]
  · rw [gradedSummand, ← hFm1, ← Submodule.map_sup, hS.sup_neg_one, hF0]
/-- **M. Saito's opposite filtration** `U_p(C_α) = ⨆ j > p, τ^j S(α + j)` on `C_α = vGraded V α`
associated to a `V`-filtration splitting `S`. -/
noncomputable def oppositeFiltration [IsVFiltration k V] (S : ∀ γ : ℚ, Submodule k (vGraded V γ))
    (α : ℚ) (p : ℤ) : Submodule k (vGraded V α) :=
  ⨆ (j : ℤ) (_ : p < j), gradedSummand S α j
theorem antitone_oppositeFiltration [IsVFiltration k V] (S : ∀ γ : ℚ, Submodule k (vGraded V γ))
    (α : ℚ) : Antitone (oppositeFiltration S α) :=
  fun _ _ hpq ↦ iSup₂_le fun j hj ↦ le_iSup₂_of_le j (lt_of_le_of_lt hpq hj) le_rfl
/-- Shift equivariance of `oppositeFiltration` under `vGradedTauShift`. -/
theorem map_vGradedTauShift_oppositeFiltration [IsVFiltration k V]
    (S : ∀ γ : ℚ, Submodule k (vGraded V γ)) (α : ℚ) (r p : ℤ) :
    (oppositeFiltration S (α + r) p).map (vGradedTauShift (k := k) (V := V) r α).toLinearMap =
      oppositeFiltration S α (p + r) := by
  have mem_S_cast_mk {γ₁ γ₂ : ℚ} (h : γ₁ = γ₂) (x : G) (hx₁ : x ∈ V γ₁) :
      (Submodule.comap (V γ₂).subtype (vFiltrationGt V γ₂)).mkQ ⟨x, h ▸ hx₁⟩ ∈ S γ₂ ↔
        (Submodule.comap (V γ₁).subtype (vFiltrationGt V γ₁)).mkQ ⟨x, hx₁⟩ ∈ S γ₁ := by
    subst h; rfl
  have hshift_sum (j : ℤ) :
      (gradedSummand S (α + r) j).map (vGradedTauShift (k := k) (V := V) r α).toLinearMap =
        gradedSummand S α (j + r) := by
    rw [gradedSummand, gradedSummand, ← Submodule.map_comp]
    have hcast : α + (r : ℚ) + (j : ℚ) = α + ((j + r : ℤ) : ℚ) := by push_cast; ring
    ext z; simp only [Submodule.mem_map, LinearMap.comp_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨x, hxV⟩, rfl⟩ := Submodule.mkQ_surjective _ w
      refine ⟨(Submodule.comap (V (α + ↑(j + r))).subtype (vFiltrationGt V (α + ↑(j + r)))).mkQ
        ⟨x, hcast ▸ hxV⟩, (mem_S_cast_mk hcast x hxV).mpr hw, ?_⟩
      change (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ
          ⟨tauPowEquiv (k := k) (j + r) x, _⟩ =
        (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ
          ⟨tauPowEquiv (k := k) r (tauPowEquiv (k := k) j x), _⟩
      congr 1; apply Subtype.ext
      simpa using (LinearEquiv.congr_fun (tauPowEquiv_trans (k := k) j r) x).symm
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨x, hxV⟩, rfl⟩ := Submodule.mkQ_surjective _ w
      refine ⟨(Submodule.comap (V (α + ↑r + ↑j)).subtype (vFiltrationGt V (α + ↑r + ↑j))).mkQ
        ⟨x, hcast.symm ▸ hxV⟩, (mem_S_cast_mk hcast.symm x hxV).mpr hw, ?_⟩
      change (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ
          ⟨tauPowEquiv (k := k) r (tauPowEquiv (k := k) j x), _⟩ =
        (Submodule.comap (V α).subtype (vFiltrationGt V α)).mkQ
          ⟨tauPowEquiv (k := k) (j + r) x, _⟩
      congr 1; apply Subtype.ext
      simpa using LinearEquiv.congr_fun (tauPowEquiv_trans (k := k) j r) x
  rw [oppositeFiltration, oppositeFiltration, Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun j ↦ ?_; rw [Submodule.map_iSup]; refine iSup_le fun hj ↦ ?_
    rw [hshift_sum]; exact le_iSup₂_of_le (j + r) (by omega) le_rfl
  · refine iSup₂_le fun m hm ↦ ?_
    have hle : (gradedSummand S (α + r) (m - r)).map (vGradedTauShift r α).toLinearMap ≤
        ⨆ j, (⨆ (_ : p < j), gradedSummand S (α + r) j).map (vGradedTauShift r α).toLinearMap := by
      refine le_iSup_of_le (m - r) ?_; rw [Submodule.map_iSup]
      exact le_iSup_of_le (by omega) le_rfl
    rwa [hshift_sum, sub_add_cancel] at hle
/-- **M. Saito's opposite filtration theorem**: when `t(H0) ⊆ H0`,
`⨆ q : ℤ, latticeFiltration H0 q = ⊤`, and `S` splits `F_0 = S ⊕ F_{-1}`, `oppositeFiltration S α p`
is complementary (`IsCompl`) to `inducedLatticeFiltration V H0 α p` inside `C_α = vGraded V α` for
every `α : ℚ` and `p : ℤ`. -/
theorem isCompl_oppositeFiltration [IsVFiltration k V] {H0 : Submodule k G}
    (hH0 : latticeFiltration H0 (-1) ≤ H0)
    (hExhaust : (⨆ q : ℤ, latticeFiltration H0 q) = ⊤)
    {S : ∀ γ : ℚ, Submodule k (vGraded V γ)} (hS : IsVFiltrationSplitting V H0 S)
    (α : ℚ) (p : ℤ) :
    IsCompl (inducedLatticeFiltration V H0 α p) (oppositeFiltration S α p) := by
  let F := inducedLatticeFiltration V H0 α
  let W := gradedSummand S α
  have hF_mono : Monotone F := monotone_inducedLatticeFiltration V hH0 α
  have hstep := fun j ↦ gradedSummand_step hS α j
  refine ⟨?_, ?_⟩
  · have hfin_disj : ∀ M : ℕ,
        F p ⊓ (⨆ m ∈ Finset.range M, W (p + 1 + (m : ℤ))) = ⊥ := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
        have hrange : (⨆ m ∈ Finset.range (M + 1), W (p + 1 + (m : ℤ))) =
            (⨆ m ∈ Finset.range M, W (p + 1 + (m : ℤ))) ⊔ W (p + 1 + (M : ℤ)) := by
          apply le_antisymm
          · refine iSup₂_le fun m hm ↦ ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hm) with hlt | rfl
            · exact le_sup_of_le_left (le_iSup₂_of_le m (Finset.mem_range.mpr hlt) le_rfl)
            · exact le_sup_right
          · exact sup_le (iSup₂_le fun m hm ↦ le_iSup₂_of_le m
              (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm))) le_rfl)
              (le_iSup₂_of_le M (Finset.mem_range.mpr (Nat.lt_succ_self M)) le_rfl)
        rw [hrange, eq_bot_iff]
        rintro x ⟨hxFp, hxSup⟩
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxSup
        have hy_le : ⨆ m ∈ Finset.range M, W (p + 1 + (m : ℤ)) ≤ F (p + (M : ℤ)) :=
          iSup₂_le fun m hm ↦ (hstep _).1.trans (hF_mono (by
            have := Finset.mem_range.mp hm; omega))
        have hyF : y ∈ F (p + (M : ℤ)) := hy_le hy
        have hxF : y + z ∈ F (p + (M : ℤ)) := hF_mono (by omega) hxFp
        have hzF : z ∈ F (p + 1 + (M : ℤ) - 1) := by
          have : p + 1 + (M : ℤ) - 1 = p + (M : ℤ) := by omega
          rw [this]; simpa using sub_mem hxF hyF
        have hz0 : z = 0 := by
          have hmem : z ∈ W (p + 1 + (M : ℤ)) ⊓ F (p + 1 + (M : ℤ) - 1) := ⟨hz, hzF⟩
          rwa [(hstep (p + 1 + (M : ℤ))).2.1.eq_bot, Submodule.mem_bot] at hmem
        rw [hz0, add_zero] at hxFp ⊢
        have hy0 : y ∈ (⊥ : Submodule k (vGraded V α)) := ih ▸ ⟨hxFp, hy⟩
        exact hy0
    have hle_chain : oppositeFiltration S α p ≤
        ⨆ M : ℕ, ⨆ m ∈ Finset.range M, W (p + 1 + (m : ℤ)) := by
      refine iSup₂_le fun j hj ↦ ?_
      let m₀ : ℕ := (j - (p + 1)).toNat
      have hj_eq : j = p + 1 + (m₀ : ℤ) := by omega
      rw [hj_eq]
      exact le_iSup_of_le (m₀ + 1)
        (le_iSup₂_of_le m₀ (Finset.mem_range.mpr (Nat.lt_succ_self m₀)) le_rfl)
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxF, hxU⟩
    have hxU' := hle_chain hxU
    have hdir : Directed (· ≤ ·)
        (fun M : ℕ ↦ ⨆ m ∈ Finset.range M, W (p + 1 + (m : ℤ))) :=
      Monotone.directed_le fun a b hab ↦
        iSup₂_le fun m hm ↦ le_iSup₂_of_le m
          (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) hab)) le_rfl
    obtain ⟨M, hM⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp hxU'
    have hmem : x ∈ F p ⊓ (⨆ m ∈ Finset.range M, W (p + 1 + (m : ℤ))) := ⟨hxF, hM⟩
    rwa [hfin_disj M] at hmem
  · rw [codisjoint_iff]
    have hcov : ∀ m : ℕ, F (p + (m : ℤ)) ≤ F p ⊔ oppositeFiltration S α p := by
      intro m; induction m with
      | zero => simp [le_sup_left]
      | succ m ih =>
        have heq : p + ((m + 1 : ℕ) : ℤ) = (p + (m : ℤ) + 1) := by push_cast; ring
        dsimp only [F]
        rw [heq, ← (hstep (p + (m : ℤ) + 1)).2.2, add_sub_cancel_right]
        exact sup_le (le_sup_of_le_right (le_iSup₂_of_le (p + (m : ℤ) + 1) (by omega) le_rfl)) ih
    have hall : ∀ q : ℤ, F q ≤ F p ⊔ oppositeFiltration S α p := fun q ↦ by
      rcases le_or_gt q p with hqp | hpq
      · exact (hF_mono hqp).trans le_sup_left
      · have hq_eq : q = p + ((q - p).toNat : ℤ) := by omega
        rw [hq_eq]; exact hcov (q - p).toNat
    exact top_unique <|
      (iSup_inducedLatticeFiltration_eq_top V hH0 hExhaust α).symm.le.trans (iSup_le hall)
/-- Bigraded intersection identity `F_p(C_α) ⊓ U_{p - 1}(C_α) = τ^p S(α + p)`. -/
theorem inf_oppositeFiltration_sub_one [IsVFiltration k V] {H0 : Submodule k G}
    (hH0 : latticeFiltration H0 (-1) ≤ H0)
    (hExhaust : (⨆ q : ℤ, latticeFiltration H0 q) = ⊤)
    {S : ∀ γ : ℚ, Submodule k (vGraded V γ)} (hS : IsVFiltrationSplitting V H0 S)
    (α : ℚ) (p : ℤ) :
    inducedLatticeFiltration V H0 α p ⊓ oppositeFiltration S α (p - 1) =
      gradedSummand S α p := by
  have hdecomp : oppositeFiltration S α (p - 1) =
      gradedSummand S α p ⊔ oppositeFiltration S α p := by
    apply le_antisymm
    · refine iSup₂_le fun j hj ↦ ?_
      rcases eq_or_lt_of_le (by omega : p ≤ j) with rfl | hlt
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le j hlt le_rfl)
    · exact sup_le (le_iSup₂_of_le p (by omega) le_rfl)
        (antitone_oppositeFiltration S α (by omega))
  have hle : gradedSummand S α p ≤ inducedLatticeFiltration V H0 α p :=
    (gradedSummand_step hS α p).1
  have hdisj := (isCompl_oppositeFiltration hH0 hExhaust hS α p).disjoint.eq_bot
  rw [hdecomp, inf_comm, sup_inf_assoc_of_le _ hle, inf_comm, hdisj, sup_bot_eq]
/-- When `F_{p₀}(C_α) = ⊥` for some `p₀ : ℤ`, `F_p(C_α)` equals `⨆ j ≤ p, τ^j S(α + j)`. -/
theorem iSup_le_gradedSummand_eq [IsVFiltration k V] {H0 : Submodule k G}
    (hH0 : latticeFiltration H0 (-1) ≤ H0)
    {S : ∀ γ : ℚ, Submodule k (vGraded V γ)} (hS : IsVFiltrationSplitting V H0 S)
    {α : ℚ} (hSep : ∃ p₀ : ℤ, inducedLatticeFiltration V H0 α p₀ = ⊥) (p : ℤ) :
    (⨆ (j : ℤ) (_ : j ≤ p), gradedSummand S α j) = inducedLatticeFiltration V H0 α p := by
  obtain ⟨p₀, hp₀⟩ := hSep
  apply le_antisymm
  · exact iSup₂_le fun j hj ↦ (gradedSummand_step hS α j).1.trans
      (monotone_inducedLatticeFiltration V hH0 α hj)
  · have hstep_le : ∀ m : ℕ, inducedLatticeFiltration V H0 α (p₀ + (m : ℤ)) ≤
        ⨆ (j : ℤ) (_ : j ≤ p₀ + (m : ℤ)), gradedSummand S α j := by
      intro m
      induction m with
      | zero => simp [hp₀]
      | succ m ih =>
        have heq : p₀ + ((m + 1 : ℕ) : ℤ) = p₀ + (m : ℤ) + 1 := by push_cast; ring
        rw [heq, ← (gradedSummand_step hS α (p₀ + (m : ℤ) + 1)).2.2, add_sub_cancel_right]
        exact sup_le (le_iSup₂_of_le (p₀ + (m : ℤ) + 1) le_rfl le_rfl)
          (ih.trans (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (by omega) le_rfl))
    rcases le_or_gt p p₀ with hle | hgt
    · have h0 : inducedLatticeFiltration V H0 α p = ⊥ :=
        le_bot_iff.mp (hp₀ ▸ monotone_inducedLatticeFiltration V hH0 α hle)
      rw [h0]; exact bot_le
    · have hp_eq : p = p₀ + ((p - p₀).toNat : ℤ) := by omega
      rw [hp_eq]; exact hstep_le (p - p₀).toNat

end VFiltrationAndOppositeFiltration

/-! ### 4. Finite-Rank Spectral `k[T;T⁻¹]`-Modules and Brieskorn–Pham Instantiation -/

section SpectralLaurentModel
/-- Free finite-rank `k[T;T⁻¹]`-module `ι → k[T;T⁻¹]` indexed by spectral generators of weight
`w : ι → ℚ`. -/
abbrev SpectralLaurentModule (k : Type*) [CommRing k] {ι : Type*} (_w : ι → ℚ) : Type _ :=
  ι → k[T;T⁻¹]
/-- Canonical `t`-stable `k[T⁻¹]`-lattice `H0` in `SpectralLaurentModule k w`, consisting of tuples
with vanishing positive-degree `T`-coefficients. -/
noncomputable def spectralH0 (k : Type*) [CommRing k] {ι : Type*} (w : ι → ℚ) :
    Submodule k (SpectralLaurentModule k w) where
  carrier := {g | ∀ (i : ι) (m : ℤ), 0 < m → (g i).coeff m = 0}
  add_mem' hg₁ hg₂ i m hm := by simp [hg₁ i m hm, hg₂ i m hm]
  zero_mem' _ _ _ := by simp
  smul_mem' c g hg i m hm := by
    change (c • g i).coeff m = 0
    simp [hg i m hm]
/-- Canonical Kashiwara–Malgrange `V`-filtration on `SpectralLaurentModule k w`:
`g ∈ V^α` iff `(g i).coeff m = 0` whenever `(m : ℚ) > w i - α`. -/
noncomputable def spectralVFiltration (k : Type*) [CommRing k] {ι : Type*} (w : ι → ℚ) (α : ℚ) :
    Submodule k (SpectralLaurentModule k w) where
  carrier := {g | ∀ (i : ι) (m : ℤ), w i - α < (m : ℚ) → (g i).coeff m = 0}
  add_mem' hg₁ hg₂ i m hm := by simp [hg₁ i m hm, hg₂ i m hm]
  zero_mem' _ _ _ := by simp
  smul_mem' c g hg i m hm := by
    change (c • g i).coeff m = 0
    simp [hg i m hm]
private lemma coeff_T_smul_laurent {k : Type*} [CommRing k] (p : ℤ) (f : k[T;T⁻¹]) (m : ℤ) :
    (LaurentPolynomial.T p * f).coeff m = f.coeff (m - p) := by
  rw [LaurentPolynomial.T_mul]
  induction f using LaurentPolynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | C_mul_T r a =>
    rw [LaurentPolynomial.mul_T_assoc, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h1 h2
    · rfl
    · exfalso; apply h2; omega
    · exfalso; apply h1; omega
    · rfl
/-- `spectralVFiltration k w` satisfies `IsVFiltration`. -/
instance instIsVFiltrationSpectral (k : Type*) [CommRing k] {ι : Type*} (w : ι → ℚ) :
    IsVFiltration k (spectralVFiltration k w) where
  antitone α β hαβ g hg i m hm := hg i m (by linarith)
  map_tau α := by
    ext g; simp only [Submodule.mem_map, spectralVFiltration, Submodule.mem_mk]
    change (∃ x, _ ∧ _) ↔ ∀ (i : ι) (m : ℤ), w i - (α - 1) < (m : ℚ) → (g i).coeff m = 0
    refine ⟨?_, fun hg ↦ ⟨tauPowEquiv (k := k) (-1) g, fun i m hm ↦ ?_,
      (tauPowEquiv (k := k) 1).apply_symm_apply g⟩⟩
    · rintro ⟨h, hh, rfl⟩ i m hm
      change (LaurentPolynomial.T 1 * h i).coeff m = 0
      rw [coeff_T_smul_laurent]; exact hh i (m - 1) (by push_cast; linarith)
    · change (LaurentPolynomial.T (-1) * g i).coeff m = 0
      rw [coeff_T_smul_laurent]; exact hg i (m - (-1)) (by push_cast; linarith)
theorem spectralH0_neg_one_le (k : Type*) [CommRing k] {ι : Type*} (w : ι → ℚ) :
    latticeFiltration (spectralH0 k w) (-1) ≤ spectralH0 k w := by
  rintro _ ⟨g, hg, rfl⟩ i m hm
  change (LaurentPolynomial.T (-1) * g i).coeff m = 0
  rw [coeff_T_smul_laurent]; exact hg i (m - (-1)) (by omega)
theorem iSup_latticeFiltration_spectralH0 (k : Type*) [CommRing k] {ι : Type*} [Finite ι]
    (w : ι → ℚ) :
    (⨆ p : ℤ, latticeFiltration (spectralH0 k w) p) = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]; rintro g -
  let pNat : ℕ := Finset.sup Finset.univ fun i : ι ↦ Finset.sup (g i).coeff.support Int.toNat
  let p : ℤ := (pNat : ℤ)
  refine Submodule.mem_iSup_of_mem p ⟨tauPowEquiv (k := k) (-p) g, fun i m hm ↦ ?_,
    (tauPowEquiv (k := k) p).apply_symm_apply g⟩
  change (LaurentPolynomial.T (-p) * g i).coeff m = 0
  rw [coeff_T_smul_laurent]; by_contra hcoeff
  have hmem : m - (-p) ∈ (g i).coeff.support := Finsupp.mem_support_iff.mpr hcoeff
  have hle : (m - (-p)).toNat ≤ pNat :=
    (Finset.le_sup (f := Int.toNat) hmem).trans
      (Finset.le_sup (f := fun j ↦ Finset.sup (g j).coeff.support Int.toNat) (Finset.mem_univ i))
  omega
private lemma mem_vFiltrationGt_spectral_iff {k : Type*} [CommRing k] {ι : Type*} [Finite ι]
    (w : ι → ℚ) (α : ℚ) (g : SpectralLaurentModule k w) :
    g ∈ vFiltrationGt (spectralVFiltration k w) α ↔
      ∀ (i : ι) (m : ℤ), w i - α ≤ (m : ℚ) → (g i).coeff m = 0 := by
  cases nonempty_fintype ι
  constructor
  · intro hg
    have hle : vFiltrationGt (spectralVFiltration k w) α ≤
        { carrier := {f | ∀ (i : ι) (m : ℤ), w i - α ≤ (m : ℚ) → (f i).coeff m = 0}
          add_mem' := fun hf₁ hf₂ i m hm ↦ by simp [hf₁ i m hm, hf₂ i m hm]
          zero_mem' := fun _ _ _ ↦ by simp
          smul_mem' := fun c f hf i m hm ↦ by change (c • f i).coeff m = 0; simp [hf i m hm] } :=
      iSup₂_le fun β hβ f hf i m hm ↦ hf i m (by linarith)
    exact hle hg
  · intro hg
    let gaps : Finset ℚ := Finset.univ.biUnion fun i : ι ↦
      (g i).coeff.support.image fun m : ℤ ↦ (w i - α) - (m : ℚ)
    by_cases hne : gaps.Nonempty
    · let δ₀ : ℚ := gaps.min' hne
      have hδ₀_pos : 0 < δ₀ := by
        rw [Finset.lt_min'_iff]; intro d hd
        simp only [gaps, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finsupp.mem_support_iff] at hd
        obtain ⟨i, m, hcoeff, rfl⟩ := hd
        have hlt : (m : ℚ) < w i - α := by by_contra! hge; exact hcoeff (hg i m hge)
        linarith
      have hgβ : g ∈ spectralVFiltration k w (α + δ₀ / 2) := fun i m hm ↦ by
        by_contra hcoeff
        have hmin : δ₀ ≤ (w i - α) - (m : ℚ) := Finset.min'_le gaps _ <|
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr hcoeff, rfl⟩⟩
        linarith
      exact Submodule.mem_iSup_of_mem (α + δ₀ / 2)
        (Submodule.mem_iSup_of_mem (by linarith : α < α + δ₀ / 2) hgβ)
    · simp only [Finset.not_nonempty_iff_eq_empty] at hne
      have hg0 : g = 0 := by
        ext i m; rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_contra hcoeff
        have hmem : (w i - α) - (m : ℚ) ∈ gaps := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨m, Finsupp.mem_support_iff.mpr hcoeff, rfl⟩⟩
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem
      rw [hg0]; exact zero_mem _
/-- Canonical `k`-linear splitting of `F_0(C_γ)` on `SpectralLaurentModule k w`, spanned by
degree-zero constant classes supported on `{i : ι | w i = γ}`. -/
noncomputable def spectralSplitting (k : Type*) [CommRing k] {ι : Type*} (w : ι → ℚ) (γ : ℚ) :
    Submodule k (vGraded (spectralVFiltration k w) γ) :=
  Submodule.map
    (Submodule.comap (spectralVFiltration k w γ).subtype
      (vFiltrationGt (spectralVFiltration k w) γ)).mkQ
    { carrier := {x : ↥(spectralVFiltration k w γ) |
        ∀ i : ι, (w i = γ → ∀ m : ℤ, m ≠ 0 → (x.1 i).coeff m = 0) ∧ (w i ≠ γ → x.1 i = 0)}
      add_mem' := fun hx hy i ↦
        ⟨fun hγ m hm ↦ by simp [(hx i).1 hγ m hm, (hy i).1 hγ m hm],
         fun hne ↦ by simp [(hx i).2 hne, (hy i).2 hne]⟩
      zero_mem' := fun _ ↦ ⟨fun _ _ _ ↦ by simp, fun _ ↦ rfl⟩
      smul_mem' := fun c x hx i ↦
        ⟨fun hγ m hm ↦ by change (c • x.1 i).coeff m = 0; simp [(hx i).1 hγ m hm],
         fun hne ↦ by change c • x.1 i = 0; simp [(hx i).2 hne]⟩ }
/-- `spectralSplitting k w` is a genuine `IsVFiltrationSplitting` for `(spectralVFiltration k w,
spectralH0 k w)`. -/
theorem isVFiltrationSplitting_spectralSplitting (k : Type*) [CommRing k] {ι : Type*} [Finite ι]
    (w : ι → ℚ) :
    IsVFiltrationSplitting (spectralVFiltration k w) (spectralH0 k w)
      (spectralSplitting k w) where
  le_zero γ := by
    rintro _ ⟨⟨g, hgV⟩, hgS, rfl⟩; refine ⟨⟨g, hgV⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.coe_subtype, latticeFiltration_zero]
    intro i m hm; by_cases hγ : w i = γ
    · exact (hgS i).1 hγ m (by omega)
    · rw [(hgS i).2 hγ]; simp
  disjoint_neg_one γ := by
    rw [disjoint_iff, eq_bot_iff]
    rintro _ ⟨⟨⟨g, hgV⟩, hgS, rfl⟩, ⟨⟨h, hhV⟩, ⟨u, huH0, rfl⟩, hgh⟩⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
      map_sub, Submodule.coe_subtype] at hgh
    have hdiff : g - tauPowEquiv (k := k) (-1) u ∈ vFiltrationGt (spectralVFiltration k w) γ := by
      simpa using neg_mem hgh
    rw [mem_vFiltrationGt_spectral_iff] at hdiff
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, mem_vFiltrationGt_spectral_iff]
    intro i m hm
    by_cases hγ : w i = γ
    · rcases eq_or_ne m 0 with rfl | hm0
      · have h0 := hdiff i 0 (by rw [hγ]; norm_num)
        have hu0 : (tauPowEquiv (k := k) (-1) u i).coeff 0 = 0 := by
          change (LaurentPolynomial.T (-1) * u i).coeff 0 = 0
          rw [coeff_T_smul_laurent]; exact huH0 i 1 (by omega)
        change (g i).coeff 0 - (tauPowEquiv (k := k) (-1) u i).coeff 0 = 0 at h0
        rwa [hu0, sub_zero] at h0
      · exact (hgS i).1 hγ m hm0
    · rw [(hgS i).2 hγ]; simp
  sup_neg_one γ := by
    apply le_antisymm
    · refine sup_le ?_
        (monotone_inducedLatticeFiltration _ (spectralH0_neg_one_le k w) γ (by omega))
      rintro _ ⟨⟨g, hgV⟩, hgS, rfl⟩; refine ⟨⟨g, hgV⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.coe_subtype, latticeFiltration_zero]
      intro i m hm; by_cases hγ : w i = γ
      · exact (hgS i).1 hγ m (by omega)
      · rw [(hgS i).2 hγ]; simp
    · rintro _ ⟨⟨f, hfV⟩, hfH0, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.coe_subtype, latticeFiltration_zero]
        at hfH0
      classical
      let g : SpectralLaurentModule k w := fun i ↦
        if w i = γ then LaurentPolynomial.C ((f i).coeff 0) else 0
      let r : SpectralLaurentModule k w := fun i ↦
        if w i ≠ γ then LaurentPolynomial.C ((f i).coeff 0) else 0
      let h : SpectralLaurentModule k w := f - g - r
      have hgV : g ∈ spectralVFiltration k w γ := fun i m hm ↦ by
        dsimp [g]; split_ifs with hγ
        · subst hγ; rw [sub_self] at hm
          have hm_ne : m ≠ 0 := by exact_mod_cast hm.ne'
          rw [LaurentPolynomial.C_apply, ite_eq_right hm_ne]
        · simp
      have hrGt : r ∈ vFiltrationGt (spectralVFiltration k w) γ := by
        rw [mem_vFiltrationGt_spectral_iff]; intro i m hm; dsimp [r]
        by_cases hγ : w i = γ
        · simp [hγ]
        · rw [ite_eq_left hγ]
          rcases eq_or_ne m 0 with rfl | hm0
          · have hlt : w i < γ := lt_of_le_of_ne (by push_cast at hm; linarith) hγ
            rw [LaurentPolynomial.C_apply, ite_eq_left rfl]
            exact hfV i 0 (by push_cast; linarith)
          · rw [LaurentPolynomial.C_apply, ite_eq_right hm0]
      have hhV : h ∈ spectralVFiltration k w γ :=
        sub_mem (sub_mem hfV hgV) (vFiltrationGt_le γ hrGt)
      have hh_neg1 : h ∈ latticeFiltration (spectralH0 k w) (-1) := by
        refine ⟨tauPowEquiv (k := k) 1 h, fun i m hm ↦ ?_,
          (tauPowEquiv (k := k) (-1)).apply_symm_apply h⟩
        change (LaurentPolynomial.T 1 * h i).coeff m = 0; rw [coeff_T_smul_laurent]
        rcases eq_or_lt_of_le (by omega : 0 ≤ m - 1) with hm1 | hm1
        · rw [← hm1]; change (f i).coeff 0 - (g i).coeff 0 - (r i).coeff 0 = 0
          dsimp [g, r]; by_cases hγ : w i = γ <;> simp [hγ, LaurentPolynomial.C_apply]
        · have hf_m := hfH0 i (m - 1) hm1; have hm_ne : m - 1 ≠ 0 := by omega
          have hg_m : (g i).coeff (m - 1) = 0 := by
            dsimp [g]; split_ifs
            · rw [LaurentPolynomial.C_apply, ite_eq_right hm_ne]
            · simp
          have hr_m : (r i).coeff (m - 1) = 0 := by
            dsimp [r]; by_cases hγ : w i = γ
            · simp [hγ]
            · rw [ite_eq_left hγ, LaurentPolynomial.C_apply, ite_eq_right hm_ne]
          change (f i).coeff (m - 1) - (g i).coeff (m - 1) - (r i).coeff (m - 1) = 0
          rw [hf_m, hg_m, hr_m, sub_zero, sub_zero]
      have hg_mem : Submodule.Quotient.mk ⟨g, hgV⟩ ∈ spectralSplitting k w γ := by
        refine ⟨⟨g, hgV⟩, fun i ↦ ⟨fun hγ m hm ↦ ?_, fun hne ↦ ?_⟩, rfl⟩
        · dsimp [g]; rw [ite_eq_left hγ, LaurentPolynomial.C_apply, ite_eq_right hm]
        · dsimp [g]; exact ite_eq_right hne
      have heq_q : (Submodule.Quotient.mk ⟨f, hfV⟩ : vGraded (spectralVFiltration k w) γ) =
          Submodule.Quotient.mk ⟨g, hgV⟩ + Submodule.Quotient.mk ⟨h, hhV⟩ := by
        rw [← Submodule.Quotient.mk_add]; refine (Submodule.Quotient.eq _).mpr ?_
        change f - (g + h) ∈ vFiltrationGt (spectralVFiltration k w) γ
        rwa [show f - (g + h) = r by dsimp [h]; abel]
      rw [Submodule.mkQ_apply, heq_q]
      exact Submodule.add_mem_sup hg_mem ⟨⟨h, hhV⟩, hh_neg1, rfl⟩
/-- Left-boundedness `∃ p₀ : ℤ, F_{p₀}(C_α) = ⊥` of `inducedLatticeFiltration` on every finite-rank
`SpectralLaurentModule k w`. -/
theorem exists_bot_inducedLatticeFiltration_spectral (k : Type*) [CommRing k] {ι : Type*} [Finite ι]
    (w : ι → ℚ) (α : ℚ) :
    ∃ p₀ : ℤ, inducedLatticeFiltration (spectralVFiltration k w) (spectralH0 k w) α p₀ = ⊥ := by
  cases nonempty_fintype ι
  let M : ℕ := Finset.sup Finset.univ fun i : ι ↦ Nat.ceil (max (α - w i) 0)
  refine ⟨-((M : ℤ) + 1), eq_bot_iff.mpr ?_⟩
  rintro _ ⟨⟨g, hgV⟩, ⟨u, huH0, rfl⟩, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype, mem_vFiltrationGt_spectral_iff]
  intro i m hm
  have hceil : α - w i ≤ (M : ℚ) := (le_max_left _ _).trans <| (Nat.le_ceil _).trans <| by
    exact_mod_cast Finset.le_sup (f := fun j ↦ Nat.ceil (max (α - w j) 0)) (Finset.mem_univ i)
  have hm_gt : -((M : ℤ) + 1) < m := by
    have : ((-((M : ℤ) + 1) : ℤ) : ℚ) < (m : ℚ) := by push_cast; linarith
    exact_mod_cast this
  change (LaurentPolynomial.T (-((M : ℤ) + 1)) * u i).coeff m = 0
  rw [coeff_T_smul_laurent]; exact huH0 i (m - -((M : ℤ) + 1)) (by omega)
/-- Brieskorn–Pham spectral weight `∑_{j=0}^n (m_j + 1) / a_j ∈ ℚ` on `∀ j, Fin (a_j - 1)`. -/
def brieskornPhamSpectralWeight {n : ℕ} (a : Fin (n + 1) → ℕ)
    (m : ∀ j : Fin (n + 1), Fin (a j - 1)) : ℚ :=
  ∑ j : Fin (n + 1), ((m j : ℚ) + 1) / (a j : ℚ)
/-- **Concrete `[Nontrivial]` opposite-filtration witness** on the rank-`8` Brieskorn–Pham cubic
threefold singularity `z₀³ + z₁³ + z₂³` (`n = 2`, `a = ![3, 3, 3]`, minimal spectral weight `1`):
`vGraded (spectralVFiltration ℚ _) 1` is nontrivial and decomposes into complementary Hodge and
opposite subspaces `F_p ⊕ U_p`. -/
theorem nontrivial_and_isCompl_brieskornPham_cubic_threefold :
    let a : Fin 3 → ℕ := fun _ ↦ 3
    let w := brieskornPhamSpectralWeight a
    Nontrivial (vGraded (spectralVFiltration ℚ w) 1) ∧
      ∀ p : ℤ, IsCompl
        (inducedLatticeFiltration (spectralVFiltration ℚ w) (spectralH0 ℚ w) 1 p)
        (oppositeFiltration (spectralSplitting ℚ w) 1 p) := by
  intro a w
  refine ⟨?_, fun p ↦ isCompl_oppositeFiltration (spectralH0_neg_one_le ℚ w)
    (iSup_latticeFiltration_spectralH0 ℚ w) (isVFiltrationSplitting_spectralSplitting ℚ w) 1 p⟩
  let m₀ : ∀ j : Fin 3, Fin (a j - 1) := fun _ ↦ ⟨0, by decide⟩
  have hw₀ : w m₀ = 1 := by simp [w, brieskornPhamSpectralWeight, a, m₀]
  classical
  let g₀ : SpectralLaurentModule ℚ w := Pi.single m₀ 1
  have hg₀V : g₀ ∈ spectralVFiltration ℚ w 1 := fun i m hm ↦ by
    dsimp [g₀]; by_cases hi : i = m₀
    · subst hi; rw [hw₀, sub_self] at hm; rw [Pi.single_eq_same]
      have hm_ne : m ≠ 0 := by exact_mod_cast hm.ne'
      have h1 : (1 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 1 := rfl
      rw [h1, LaurentPolynomial.C_apply, ite_eq_right hm_ne]
    · rw [Pi.single_eq_of_ne hi]; simp
  refine ⟨⟨Submodule.Quotient.mk ⟨g₀, hg₀V⟩, 0, fun h0 ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    mem_vFiltrationGt_spectral_iff] at h0
  have h1 := h0 m₀ 0 (by rw [hw₀]; norm_num); simp [g₀] at h1
end SpectralLaurentModel
end Brieskorn
