/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.Quotient
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFontaineLaffaille
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
public import PaperLib.NumberTheory.GaloisDeformation.SelmerCondition
public import PaperLib.NumberTheory.GaloisDeformation.TangentCohomology
public import PaperLib.NumberTheory.GaloisDeformation.TangentSpace

import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Global Symplectic Cotangent--Selmer Duality and Balanced Euler Characteristic

Formalizes the cohomological and complex-conjugation foundations for $\mathrm{GSp}(4)$ global
deformation theory over a coefficient ring $\Lambda$ with residue field $k$
($\mathrm{char}\,k \neq 2$):

1. **Global Cotangent--Selmer Identification**: builds `Sp4AdjointMod` ($\mathrm{ad}^0\bar\rho$),
   its $G$-equivariant splitting `sp4AdjointProj`, the fixed-similitude global symplectic
   deformation subfunctor `sympGlobalSubfunctor`, the $Z^1/B^1$ isomorphism
   `sympGlobalTangentEquiv : H¹_𝒮(G, ad⁰ ρ̄) ≃ₗ[k] t_{Def_𝒮}`, and the reduced cotangent--dual
   Selmer identification `sympReducedCotangentModUniformizer_equiv_dualSelmer`.
2. **Odd Symplectic Complex Conjugation & Balanced Euler Characteristic**: proves
   `sympComplexConj = diag(1, 1, -1, -1)` satisfies $\nu(c) = -1$ with
   $\dim (\mathrm{ad}^0)^{c=+1} = 4$, $\dim (\mathrm{ad}^0)^{c=-1} = 6$, hence
   $\dim H^1_f(\mathbb{Q}_\ell) - \dim (\mathrm{ad}^0)^{c=+1} = 4 - 4 = 0$ and Wiles--Greenberg
   balance $g - r = 0$, together with local Tate orthogonality balance.

## References

* A. Wiles, *Ann. of Math.* (2) **141** (1995), 443--551, §3.
* B. Mazur and K. Rubin, *Mem. Amer. Math. Soc.* **168** (2004), no. 799.
* R. Taylor and A. Wiles, *Ann. of Math.* (2) **141** (1995), 553--572.
* G. Boxer, F. Calegari, T. Gee, and V. Pilloni, *Publ. Math. IHÉS* **134** (2021), 153--501.
-/

public section

noncomputable section

universe u uG v

open CategoryTheory DualNumber GaloisDeformation IsLocalRing Matrix Module
open TauCeti.Deformation TrivSqZeroExt
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFontaineLaffaille
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelTangentBase

private theorem sympJ4_entries (R : Type*) [CommRing R] :
    (symplecticJ4 R 0 0 = 0 ∧ symplecticJ4 R 0 1 = 0 ∧
      symplecticJ4 R 0 2 = 0 ∧ symplecticJ4 R 0 3 = 1) ∧
    (symplecticJ4 R 1 0 = 0 ∧ symplecticJ4 R 1 1 = 0 ∧
      symplecticJ4 R 1 2 = 1 ∧ symplecticJ4 R 1 3 = 0) ∧
    (symplecticJ4 R 2 0 = 0 ∧ symplecticJ4 R 2 1 = -1 ∧
      symplecticJ4 R 2 2 = 0 ∧ symplecticJ4 R 2 3 = 0) ∧
    (symplecticJ4 R 3 0 = -1 ∧ symplecticJ4 R 3 1 = 0 ∧
      symplecticJ4 R 3 2 = 0 ∧ symplecticJ4 R 3 3 = 0) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem sympJ4_transpose (R : Type*) [CommRing R] :
    (symplecticJ4 R).transpose = -symplecticJ4 R := by
  rcases sympJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, Matrix.neg_apply, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33]

private theorem sympJ4_mul_self (R : Type*) [CommRing R] :
    symplecticJ4 R * symplecticJ4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  rcases sympJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33]

private theorem map_sympJ4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.mapMatrix (symplecticJ4 R) = symplecticJ4 S := by
  rcases sympJ4_entries R with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
    ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
  rcases sympJ4_entries S with ⟨⟨f00, f01, f02, f03⟩, ⟨f10, f11, f12, f13⟩,
    ⟨f20, f21, f22, f23⟩, ⟨f30, f31, f32, f33⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, e00, e01, e02, e03, e10, e11, e12, e13,
      e20, e21, e22, e23, e30, e31, e32, e33, f00, f01, f02, f03, f10, f11, f12, f13,
      f20, f21, f22, f23, f30, f31, f32, f33]

private theorem map_sympSim4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Matrix (Fin 4) (Fin 4) R} {μ : R} (hM : IsSymplecticSimilitude4 M μ) :
    IsSymplecticSimilitude4 (f.mapMatrix M) (f μ) := by
  have hsim := congrArg f.mapMatrix hM
  have htr : f.mapMatrix M.transpose = (f.mapMatrix M).transpose := by
    ext a b; simp [RingHom.mapMatrix_apply]
  have hsm : f.mapMatrix (μ • symplecticJ4 R) = f μ • symplecticJ4 S := by
    rw [← map_sympJ4 f]; ext a b; exact map_mul f μ (symplecticJ4 R a b)
  rw [map_mul, map_mul, htr, map_sympJ4, hsm] at hsim; exact hsim

/-! ### 1. Symplectic Adjoint $G$-Module, 1-Cocycles, and Global Cotangent--Selmer Duality -/

section SymplecticAdjointAndCotangentSelmer

/-- The $10$-dimensional symplectic adjoint $R$-submodule $\mathrm{ad}^0(\rho_0) \le
\mathrm{Ad}(\rho_0)$ consisting of matrices in `sp4LieSubmodule R`. -/
@[expose] def sp4AdjointSubmodule {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) : Submodule R (AdjointModule ρ₀) where
  carrier := { x | x.toMatrix ∈ sp4LieSubmodule R }
  zero_mem' := (sp4LieSubmodule R).zero_mem
  add_mem' hx hy := (sp4LieSubmodule R).add_mem hx hy
  smul_mem' c _ hx := (sp4LieSubmodule R).smul_mem c hx

/-- Membership in `sp4AdjointSubmodule ρ₀`. -/
@[simp] theorem mem_sp4AdjointSubmodule_iff {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    {ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R} {x : AdjointModule ρ₀} :
    x ∈ sp4AdjointSubmodule ρ₀ ↔ x.toMatrix ∈ sp4LieSubmodule R := Iff.rfl

/-- Carrier of the $G$-equivariant symplectic adjoint module $\mathrm{ad}^0(\rho_0)$. -/
@[expose] def Sp4AdjointMod {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (_ν₀ : G →* Rˣ)
    (_hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (_ν₀ g)) :
    Type _ := ↥(sp4AdjointSubmodule ρ₀)

instance instAddCommGroupSp4AdjointMod {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν₀ : G →* Rˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (ν₀ g)) :
    AddCommGroup (Sp4AdjointMod ρ₀ ν₀ hρ₀) :=
  inferInstanceAs (AddCommGroup ↥(sp4AdjointSubmodule ρ₀))

instance instModuleSp4AdjointMod {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν₀ : G →* Rˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (ν₀ g)) :
    Module R (Sp4AdjointMod ρ₀ ν₀ hρ₀) :=
  inferInstanceAs (Module R ↥(sp4AdjointSubmodule ρ₀))

/-- Left conjugation `G`-action on `Sp4AdjointMod ρ₀ ν₀ hρ₀`. -/
instance instDistribMulActionSp4AdjointMod {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν₀ : G →* Rˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (ν₀ g)) :
    DistribMulAction G (Sp4AdjointMod ρ₀ ν₀ hρ₀) where
  smul g x := ⟨g • x.1, show (ρ₀ g : Matrix (Fin 4) (Fin 4) R) * x.1.toMatrix * ↑(ρ₀ g)⁻¹ ∈
      sp4LieSubmodule R from conj_mem_sp4LieSubmodule (hρ₀ g) x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)

/-- The `G`-action on `Sp4AdjointMod` commutes with `R`-scalar multiplication. -/
instance instSMulCommClassSp4AdjointMod {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν₀ : G →* Rˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (ν₀ g)) :
    SMulCommClass G R (Sp4AdjointMod ρ₀ ν₀ hρ₀) :=
  ⟨fun g c x ↦ Subtype.ext (show g • c • x.1 = c • g • x.1 from smul_comm g c x.1)⟩

/-- Canonical $G$-equivariant $R$-linear inclusion `Sp4AdjointMod →ₗ[R] AdjointModule`. -/
@[expose] def sp4AdjointIncl {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν₀ : G →* Rˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (ν₀ g)) :
    Sp4AdjointMod ρ₀ ν₀ hρ₀ →ₗ[R] AdjointModule ρ₀ :=
  (sp4AdjointSubmodule ρ₀).subtype

private theorem sp4Proj_mem {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (X : Matrix (Fin 4) (Fin 4) R) :
    (↑h2.unit⁻¹ : R) • (X + symplecticJ4 R * X.transpose * symplecticJ4 R) ∈
      sp4LieSubmodule R := by
  refine (sp4LieSubmodule R).smul_mem _ ?_
  let J := symplecticJ4 R
  change (X + J * X.transpose * J).transpose * J + J * (X + J * X.transpose * J) = 0
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    sympJ4_transpose, Matrix.add_mul, Matrix.mul_add]
  have h1 : -J * (X * -J) * J = -(J * X) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      Matrix.mul_assoc, sympJ4_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_neg]
  have h2' : J * (J * X.transpose * J) = -(X.transpose * J) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sympJ4_mul_self, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul]
  rw [h1, h2']; abel

/-- Canonical $G$-equivariant splitting projection `AdjointModule ρ₀ →ₗ[R] Sp4AdjointMod ρ₀ ν₀ hρ₀`
sending $X \mapsto 2^{-1}(X + J_4 X^T J_4)$ when `IsUnit (2 : R)`. -/
def sp4AdjointProj {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (h2 : IsUnit (2 : R)) (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν₀ : G →* Rˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (ν₀ g)) :
    AdjointModule ρ₀ →ₗ[R] Sp4AdjointMod ρ₀ ν₀ hρ₀ where
  toFun x := ⟨⟨(↑h2.unit⁻¹ : R) •
      (x.toMatrix + symplecticJ4 R * x.toMatrix.transpose * symplecticJ4 R)⟩,
    sp4Proj_mem h2 x.toMatrix⟩
  map_add' x y := Subtype.ext <| AdjointModule.ext <| by
    change (↑h2.unit⁻¹ : R) • ((x.toMatrix + y.toMatrix) +
      symplecticJ4 R * (x.toMatrix + y.toMatrix).transpose * symplecticJ4 R) =
      (↑h2.unit⁻¹ : R) • (x.toMatrix + symplecticJ4 R * x.toMatrix.transpose * symplecticJ4 R) +
      (↑h2.unit⁻¹ : R) • (y.toMatrix + symplecticJ4 R * y.toMatrix.transpose * symplecticJ4 R)
    rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, ← smul_add]; congr 1; abel
  map_smul' c x := Subtype.ext <| AdjointModule.ext <| by
    change (↑h2.unit⁻¹ : R) • ((c • x.toMatrix) +
      symplecticJ4 R * (c • x.toMatrix).transpose * symplecticJ4 R) =
      c • ((↑h2.unit⁻¹ : R) •
        (x.toMatrix + symplecticJ4 R * x.toMatrix.transpose * symplecticJ4 R))
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]

/-- `sp4AdjointProj` is a $G$-equivariant retraction of `sp4AdjointIncl`. -/
theorem sp4AdjointProj_retract_and_equivariant {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    (h2 : IsUnit (2 : R)) (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) R) (ν₀ : G →* Rˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) R) (ν₀ g)) :
    (∀ x : Sp4AdjointMod ρ₀ ν₀ hρ₀,
      sp4AdjointProj h2 ρ₀ ν₀ hρ₀ (sp4AdjointIncl ρ₀ ν₀ hρ₀ x) = x) ∧
    (∀ (g : G) (x : AdjointModule ρ₀),
      sp4AdjointProj h2 ρ₀ ν₀ hρ₀ (g • x) = g • sp4AdjointProj h2 ρ₀ ν₀ hρ₀ x) := by
  refine ⟨fun x ↦ Subtype.ext <| AdjointModule.ext ?_,
    fun g x ↦ Subtype.ext <| AdjointModule.ext ?_⟩
  · have hx : x.1.toMatrix.transpose * symplecticJ4 R = -(symplecticJ4 R * x.1.toMatrix) :=
      eq_neg_of_add_eq_zero_left x.2
    change (↑h2.unit⁻¹ : R) •
      (x.1.toMatrix + symplecticJ4 R * x.1.toMatrix.transpose * symplecticJ4 R) = x.1.toMatrix
    have hterm : symplecticJ4 R * x.1.toMatrix.transpose * symplecticJ4 R = x.1.toMatrix := by
      rw [Matrix.mul_assoc, hx, Matrix.mul_neg, ← Matrix.mul_assoc, sympJ4_mul_self,
        Matrix.neg_mul, Matrix.one_mul, neg_neg]
    rw [hterm, ← two_smul R, smul_smul, h2.val_inv_mul, one_smul]
  · let M := (ρ₀ g).1; let Minv : Matrix (Fin 4) (Fin 4) R := ↑(ρ₀ g)⁻¹
    let J := symplecticJ4 R; let μ : R := ν₀ g; let μinv : R := ↑(ν₀ g)⁻¹
    have hMJ : M.transpose * J = μ • (J * Minv) := by
      calc M.transpose * J = (M.transpose * J * M) * Minv := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = μ • (J * Minv) := by rw [hρ₀ g, Matrix.smul_mul]
    have hJM : J * Minv.transpose = μinv • (M * J) := by
      have h1 := congrArg Matrix.transpose hMJ
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
        Matrix.transpose_mul, sympJ4_transpose, Matrix.neg_mul, Matrix.mul_neg] at h1
      have h2' : J * M = μ • (Minv.transpose * J) := by
        simpa [smul_neg] using congrArg Neg.neg h1
      have h3 : M * J = μ • (J * Minv.transpose) := calc
        M * J = -(J * (J * M) * J) := by
            rw [← Matrix.mul_assoc J J M, sympJ4_mul_self, Matrix.neg_mul, Matrix.one_mul,
              Matrix.neg_mul, neg_neg]
        _ = -(J * (μ • (Minv.transpose * J)) * J) := by rw [h2']
        _ = μ • (J * Minv.transpose) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc J (Minv.transpose * J) J,
              Matrix.mul_assoc Minv.transpose J J, sympJ4_mul_self, Matrix.mul_neg,
              Matrix.mul_one, Matrix.mul_neg, smul_neg, neg_neg]
      rw [h3, smul_smul, Units.inv_mul, one_smul]
    change (↑h2.unit⁻¹ : R) • (M * x.toMatrix * Minv +
        J * (M * x.toMatrix * Minv).transpose * J) =
      M * ((↑h2.unit⁻¹ : R) • (x.toMatrix + J * x.toMatrix.transpose * J)) * Minv
    have hconj : J * (M * x.toMatrix * Minv).transpose * J =
        M * (J * x.toMatrix.transpose * J) * Minv := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc J * (Minv.transpose * (x.toMatrix.transpose * M.transpose)) * J
          = (J * Minv.transpose) * x.toMatrix.transpose * (M.transpose * J) := by
              simp only [Matrix.mul_assoc]
        _ = (μinv • (M * J)) * x.toMatrix.transpose * (μ • (J * Minv)) := by rw [hJM, hMJ]
        _ = (μinv * μ) • (M * (J * x.toMatrix.transpose * J) * Minv) := by
              rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm μinv μ]
              simp only [Matrix.mul_assoc]
        _ = M * (J * x.toMatrix.transpose * J) * Minv := by rw [Units.inv_mul, one_smul]
    rw [hconj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- Induced $k$-linear map on $1$-cocycles `Z¹(G, ad⁰ ρ₀) →ₗ[k] Z¹(G, Ad(ρ₀))`. -/
def sp4AdjointCocycleIncl {k : Type*} [Field k] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g)) :
    NumberTheory.oneCocycleSubmodule k G (Sp4AdjointMod ρ₀ ν₀ hρ₀) →ₗ[k]
      NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀) where
  toFun z := ⟨fun g ↦ (z.1 g).1, fun g h ↦ congrArg Subtype.val (z.2 g h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Induced $k$-linear splitting retraction on $1$-cocycles `Z¹(G, Ad(ρ₀)) →ₗ[k] Z¹(G, ad⁰ ρ₀)`. -/
def sp4AdjointCocycleProj {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g)) :
    NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀) →ₗ[k]
      NumberTheory.oneCocycleSubmodule k G (Sp4AdjointMod ρ₀ ν₀ hρ₀) where
  toFun z := ⟨fun g ↦ sp4AdjointProj h2.isUnit ρ₀ ν₀ hρ₀ (z.1 g), fun g h ↦ by
    dsimp only
    rw [z.2 g h, map_add, (sp4AdjointProj_retract_and_equivariant h2.isUnit ρ₀ ν₀ hρ₀).2]⟩
  map_add' _ _ := Subtype.ext <| funext fun g ↦ map_add _ _ _
  map_smul' c z := Subtype.ext <| funext fun g ↦
    map_smul (sp4AdjointProj h2.isUnit ρ₀ ν₀ hρ₀) c (z.1 g)

private def liftH1 {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    {M N : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [AddCommGroup N] [Module R N]
    (f : NumberTheory.oneCocycleSubmodule R G M →ₗ[R] N)
    (hf : LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G M) ≤ LinearMap.ker f) :
    NumberTheory.FirstCohomology G M →ₗ[R] N :=
  (Submodule.liftQ _ f hf).comp
    ((NumberTheory.firstCohomologyLinearMk R G M).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective).symm.toLinearMap

private theorem liftH1_mk {R : Type*} [CommRing R] {G : Type uG} [Monoid G]
    {M N : Type*} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    [AddCommGroup N] [Module R N]
    (f : NumberTheory.oneCocycleSubmodule R G M →ₗ[R] N)
    (hf : LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G M) ≤ LinearMap.ker f)
    (z : NumberTheory.oneCocycleSubmodule R G M) :
    liftH1 f hf (NumberTheory.firstCohomologyLinearMk R G M z) = f z := by
  have hsymm :
      ((NumberTheory.firstCohomologyLinearMk R G M).quotKerEquivOfSurjective
        NumberTheory.firstCohomologyLinearMk_surjective).symm
        (NumberTheory.firstCohomologyLinearMk R G M z) =
        (LinearMap.ker (NumberTheory.firstCohomologyLinearMk R G M)).mkQ z :=
    ((NumberTheory.firstCohomologyLinearMk R G M).quotKerEquivOfSurjective
      NumberTheory.firstCohomologyLinearMk_surjective).symm_apply_eq.mpr rfl
  rw [liftH1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, Submodule.mkQ_apply,
    Submodule.liftQ_apply]

/-- Induced $k$-linear inclusion on first cohomology `H¹(G, ad⁰ ρ₀) →ₗ[k] H¹(G, Ad(ρ₀))`. -/
def sp4AdjointH1Incl {k : Type*} [Field k] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g)) :
    NumberTheory.FirstCohomology G (Sp4AdjointMod ρ₀ ν₀ hρ₀) →ₗ[k]
      NumberTheory.FirstCohomology G (AdjointModule ρ₀) :=
  liftH1 ((NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)).comp
    (sp4AdjointCocycleIncl ρ₀ ν₀ hρ₀)) fun z hz ↦ by
      obtain ⟨m, hm⟩ := NumberTheory.mem_oneCoboundarySubmodule_iff.mp <| Submodule.mem_comap.mp <|
        NumberTheory.ker_firstCohomologyLinearMk k G (Sp4AdjointMod ρ₀ ν₀ hρ₀) ▸ hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
        NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff]
      exact ⟨m.1, funext fun g ↦ congrArg Subtype.val (congrFun hm g)⟩

/-- Induced $k$-linear splitting retraction `H¹(G, Ad(ρ₀)) →ₗ[k] H¹(G, ad⁰ ρ₀)` when `2 ≠ 0`. -/
def sp4AdjointH1Proj {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g)) :
    NumberTheory.FirstCohomology G (AdjointModule ρ₀) →ₗ[k]
      NumberTheory.FirstCohomology G (Sp4AdjointMod ρ₀ ν₀ hρ₀) :=
  liftH1 ((NumberTheory.firstCohomologyLinearMk k G (Sp4AdjointMod ρ₀ ν₀ hρ₀)).comp
    (sp4AdjointCocycleProj h2 ρ₀ ν₀ hρ₀)) fun z hz ↦ by
      obtain ⟨m, hm⟩ := NumberTheory.mem_oneCoboundarySubmodule_iff.mp <| Submodule.mem_comap.mp <|
        NumberTheory.ker_firstCohomologyLinearMk k G (AdjointModule ρ₀) ▸ hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
        NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff]
      refine ⟨sp4AdjointProj h2.isUnit ρ₀ ν₀ hρ₀ m, funext fun g ↦ ?_⟩
      rw [NumberTheory.principalOneCoboundary_apply]
      dsimp only [sp4AdjointCocycleProj, Submodule.coe_subtype]
      rw [← (sp4AdjointProj_retract_and_equivariant h2.isUnit ρ₀ ν₀ hρ₀).2, ← map_sub]
      exact congrArg _ (congrFun hm g)

/-- `sp4AdjointH1Proj` is a left inverse to `sp4AdjointH1Incl`; in particular `sp4AdjointH1Incl` is
injective. -/
theorem sp4AdjointH1Proj_comp_incl {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g)) :
    (∀ ξ : NumberTheory.FirstCohomology G (Sp4AdjointMod ρ₀ ν₀ hρ₀),
      sp4AdjointH1Proj h2 ρ₀ ν₀ hρ₀ (sp4AdjointH1Incl ρ₀ ν₀ hρ₀ ξ) = ξ) ∧
    Function.Injective (sp4AdjointH1Incl ρ₀ ν₀ hρ₀) := by
  have hleft : ∀ ξ, sp4AdjointH1Proj h2 ρ₀ ν₀ hρ₀ (sp4AdjointH1Incl ρ₀ ν₀ hρ₀ ξ) = ξ := fun ξ ↦ by
    obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
    rw [sp4AdjointH1Incl, liftH1_mk, LinearMap.comp_apply, sp4AdjointH1Proj, liftH1_mk,
      LinearMap.comp_apply]
    congr 1; apply Subtype.ext; ext g
    change sp4AdjointProj h2.isUnit ρ₀ ν₀ hρ₀ (sp4AdjointIncl ρ₀ ν₀ hρ₀ (z.1 g)) = z.1 g
    exact (sp4AdjointProj_retract_and_equivariant h2.isUnit ρ₀ ν₀ hρ₀).1 (z.1 g)
  exact ⟨hleft, Function.LeftInverse.injective hleft⟩

/-- Restriction map `H¹(G, ad⁰ ρ₀) →ₗ[k] H¹(H, ad⁰ (ρ₀ ∘ ι))` along `ι : H →* G`. -/
def restrictSp4AdjointH1LinearMap {k : Type*} [Field k] {G H : Type uG} [Monoid G] [Monoid H]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (ι : H →* G) :
    NumberTheory.FirstCohomology G (Sp4AdjointMod ρ₀ ν₀ hρ₀) →ₗ[k]
      NumberTheory.FirstCohomology H (Sp4AdjointMod (ρ₀.comp ι) (ν₀.comp ι) fun h ↦ hρ₀ (ι h)) :=
  let resZ : NumberTheory.oneCocycleSubmodule k G (Sp4AdjointMod ρ₀ ν₀ hρ₀) →ₗ[k]
      NumberTheory.oneCocycleSubmodule k H
        (Sp4AdjointMod (ρ₀.comp ι) (ν₀.comp ι) fun h ↦ hρ₀ (ι h)) :=
    { toFun := fun z ↦ ⟨fun h ↦ ⟨⟨(z.1 (ι h)).1.toMatrix⟩, (z.1 (ι h)).2⟩, fun h₁ h₂ ↦
        Subtype.ext <| AdjointModule.ext <| by
          change (z.1 (ι (h₁ * h₂))).1.toMatrix = _
          rw [map_mul]; exact congrArg (fun u : Sp4AdjointMod ρ₀ ν₀ hρ₀ ↦ u.1.toMatrix)
            (z.2 (ι h₁) (ι h₂))⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  liftH1 ((NumberTheory.firstCohomologyLinearMk k H _).comp resZ) fun z hz ↦ by
    obtain ⟨m, hm⟩ := NumberTheory.mem_oneCoboundarySubmodule_iff.mp <| Submodule.mem_comap.mp <|
      NumberTheory.ker_firstCohomologyLinearMk k G (Sp4AdjointMod ρ₀ ν₀ hρ₀) ▸ hz
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
      NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
      NumberTheory.mem_oneCoboundarySubmodule_iff]
    exact ⟨⟨⟨m.1.toMatrix⟩, m.2⟩, funext fun h ↦ Subtype.ext <| AdjointModule.ext <|
      congrArg (fun u : Sp4AdjointMod ρ₀ ν₀ hρ₀ ↦ u.1.toMatrix) (congrFun hm (ι h))⟩

private theorem restrictAdjointH1_comp_sp4Incl {k : Type*} [Field k] {G H : Type uG} [Monoid G]
    [Monoid H] (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (ι : H →* G) (ξ : NumberTheory.FirstCohomology G (Sp4AdjointMod ρ₀ ν₀ hρ₀)) :
    restrictAdjointH1LinearMap ρ₀ ι (sp4AdjointH1Incl ρ₀ ν₀ hρ₀ ξ) =
      sp4AdjointH1Incl (ρ₀.comp ι) (ν₀.comp ι) (fun h ↦ hρ₀ (ι h))
        (restrictSp4AdjointH1LinearMap ρ₀ ν₀ hρ₀ ι ξ) := by
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
  rw [sp4AdjointH1Incl, liftH1_mk, LinearMap.comp_apply, restrictAdjointH1LinearMap_mk,
    restrictSp4AdjointH1LinearMap, liftH1_mk, LinearMap.comp_apply, sp4AdjointH1Incl, liftH1_mk,
    LinearMap.comp_apply]
  rfl

/-- Fixed-similitude symplectic framed deformation subfunctor
`Lift_{ρ₀}^{sp, ν} ⊆ framedDeformationFunctor ρ₀`. -/
def sympFramedSubfunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν : G →* Λˣ) :
    Subfunctor (framedDeformationFunctor (Λ := Λ) ρ₀) where
  obj A := { ρ : FramedLift ρ₀ A |
    ∀ g : G, IsSymplecticSimilitude4 (ρ.hom g : Matrix (Fin 4) (Fin 4) A.obj.left)
      (algebraMap Λ A.obj.left (ν g : Λ)) }
  map {A B} f ρ hρ g := by
    let ρA : FramedLift ρ₀ A := ρ
    change IsSymplecticSimilitude4 ((FramedLift.map f ρA).hom g : Matrix (Fin 4) (Fin 4) B.obj.left)
      (algebraMap Λ B.obj.left (ν g : Λ))
    rw [FramedLift.map_hom_apply]
    simpa [AlgHom.commutes] using map_sympSim4 f.hom.left.hom.toRingHom (hρ g)

private theorem isSympSim4_of_map_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {M : Matrix (Fin 4) (Fin 4) R} :
    f.mapMatrix (M.transpose * symplecticJ4 R * M) =
      (f.mapMatrix M).transpose * symplecticJ4 S * f.mapMatrix M := by
  have htr : f.mapMatrix M.transpose = (f.mapMatrix M).transpose := by
    ext a b; simp [RingHom.mapMatrix_apply]
  rw [map_mul, map_mul, htr, map_sympJ4]

/-- `sympFramedSubfunctor` is unconditionally a strong deformation condition. -/
theorem sympFramedSubfunctor_isStrongDeformationCondition {Λ : Type*} [CommRing Λ] {k : Type*}
    [Field k] [Algebra Λ k] {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ) (ν : G →* Λˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (hν : ∀ g : G, algebraMap Λ k (ν g : Λ) = (ν₀ g : k)) :
    IsStrongDeformationCondition (sympFramedSubfunctor (Λ := Λ) ρ₀ ν) where
  nonempty_residue := ⟨residueFramedLift ρ₀, fun g ↦ by
    rw [residueFramedLift_hom_apply]
    change IsSymplecticSimilitude4 (ρ₀ g).1 (algebraMap Λ k (ν g : Λ))
    rw [hν g]; exact hρ₀ g⟩
  mem_pullback_of_surjective {A' A'' A} f g hg ρ h1 h2 γ := by
    let ρP : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg) := ρ
    let P := (ArtinLocalAlg.pullback f g hg).obj.left
    have h1' : IsSymplecticSimilitude4 ((FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) ρP).hom
        γ).1 (algebraMap Λ A'.obj.left (ν γ : Λ)) := h1 γ
    have h2' : IsSymplecticSimilitude4 ((FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) ρP).hom
        γ).1 (algebraMap Λ A''.obj.left (ν γ : Λ)) := h2 γ
    have hproj : ∀ {B : ArtinLocalAlg Λ k} (q : ArtinLocalAlg.pullback f g hg ⟶ B),
        IsSymplecticSimilitude4 ((FramedLift.map q ρP).hom γ).1
          (algebraMap Λ B.obj.left (ν γ : Λ)) →
        ∀ i j, q.hom.left.hom (((ρP.hom γ).1.transpose * symplecticJ4 P * (ρP.hom γ).1) i j) =
          q.hom.left.hom ((algebraMap Λ P (ν γ : Λ) • symplecticJ4 P) i j) := fun {B} q hq i j ↦ by
      rw [FramedLift.map_hom_apply] at hq
      have hL : q.hom.left.hom (((ρP.hom γ).1.transpose * symplecticJ4 P * (ρP.hom γ).1) i j) =
          ((q.hom.left.hom.toRingHom.mapMatrix (ρP.hom γ).1).transpose * symplecticJ4 B.obj.left *
            q.hom.left.hom.toRingHom.mapMatrix (ρP.hom γ).1) i j :=
        congrFun (congrFun (isSympSim4_of_map_eq q.hom.left.hom.toRingHom
          (M := (ρP.hom γ).1)) i) j
      have hR : q.hom.left.hom ((algebraMap Λ P (ν γ : Λ) • symplecticJ4 P) i j) =
          (algebraMap Λ B.obj.left (ν γ : Λ) • symplecticJ4 B.obj.left) i j := by
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
        rw [q.hom.left.hom.commutes]
        exact congrArg _ (congrFun (congrFun (map_sympJ4 q.hom.left.hom.toRingHom) i) j)
      exact hL.trans ((congrFun (congrFun hq i) j).trans hR.symm)
    ext i j
    refine Subtype.ext <| Prod.ext ?_ ?_
    · exact ((ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _).symm.trans
        (hproj (ArtinLocalAlg.pullbackFst f g hg) h1' i j)).trans
        (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _)
    · exact ((ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _).symm.trans
        (hproj (ArtinLocalAlg.pullbackSnd f g hg) h2' i j)).trans
        (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _)

private theorem infinitesimalLift_isSympSim_iff {Λ : Type*} [CommRing Λ] {k : Type*} [Field k]
    [Algebra Λ k] {G : Type uG} [Monoid G] (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k)
    (ν₀ : G →* kˣ) (ν : G →* Λˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (hν : ∀ g : G, algebraMap Λ k (ν g : Λ) = (ν₀ g : k))
    (z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val ∈
        (sympFramedSubfunctor (Λ := Λ) ρ₀ ν).obj (ArtinLocalAlg.dualNumbers Λ k) ↔
      ∀ g : G, z.1 g ∈ sp4AdjointSubmodule ρ₀ := by
  refine forall_congr' fun g ↦ ?_
  let inlH : k →+* k[ε] := TrivSqZeroExt.inlHom k k
  let M' : Matrix (Fin 4) (Fin 4) k[ε] := (ρ₀ g).1.map TrivSqZeroExt.inl
  let Minv' : Matrix (Fin 4) (Fin 4) k[ε] := (↑(ρ₀ g)⁻¹ : Matrix (Fin 4) (Fin 4) k).map
    TrivSqZeroExt.inl
  let U : Matrix (Fin 4) (Fin 4) k[ε] := GeneralLinearGroup.oneAddEps (z.1 g).toMatrix
  let gGL : Matrix.GeneralLinearGroup (Fin 4) k[ε] :=
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val.hom g
  have hhomGL : gGL = GeneralLinearGroup.infinitesimalLiftOfCocycle
      (isAdjointCocycle_of_mem_oneCocycleSubmodule z) g :=
    framedTangentCohomologyLinearEquiv_apply_hom (Λ := Λ) ρ₀ z g
  have hhom : (gGL : Matrix (Fin 4) (Fin 4) k[ε]) = U * M' := by
    have h1 := congrArg (fun u : Matrix.GeneralLinearGroup (Fin 4) k[ε] ↦ u.1) hhomGL
    rwa [GeneralLinearGroup.infinitesimalLiftOfCocycle_apply] at h1
  have hJmap : symplecticJ4 k[ε] = (symplecticJ4 k).map TrivSqZeroExt.inl :=
    Matrix.ext fun a b ↦ congrFun (congrFun (map_sympJ4 inlH).symm a) b
  let c0 : k[ε] := TrivSqZeroExt.inl (ν₀ g : k)
  have halg : (algebraMap Λ (ArtinLocalAlg.dualNumbers Λ k).obj.left (ν g : Λ) : k[ε]) = c0 := by
    change algebraMap Λ k[ε] (ν g : Λ) = _
    rw [IsScalarTower.algebraMap_apply Λ k k[ε], TrivSqZeroExt.algebraMap_eq_inl, hν g]
  have hMsim : M'.transpose * symplecticJ4 k[ε] * M' = c0 • symplecticJ4 k[ε] :=
    map_sympSim4 inlH (hρ₀ g)
  have hMinvL : M' * Minv' = 1 := by
    have h1 := congrArg inlH.mapMatrix (Units.mul_inv (ρ₀ g))
    rw [map_mul, map_one] at h1; exact h1
  have hMtL : Minv'.transpose * M'.transpose = 1 := by
    rw [← Matrix.transpose_mul, hMinvL, Matrix.transpose_one]
  change IsSymplecticSimilitude4 (gGL : Matrix (Fin 4) (Fin 4) k[ε])
      (algebraMap Λ (ArtinLocalAlg.dualNumbers Λ k).obj.left (ν g : Λ) : k[ε]) ↔ _
  rw [hhom, halg]
  change (U * M').transpose * symplecticJ4 k[ε] * (U * M') = c0 • symplecticJ4 k[ε] ↔ _
  rw [Matrix.transpose_mul]
  have hconj : M'.transpose * U.transpose * symplecticJ4 k[ε] * (U * M') =
      c0 • symplecticJ4 k[ε] ↔
      U.transpose * (symplecticJ4 k).map TrivSqZeroExt.inl * U =
        (symplecticJ4 k).map TrivSqZeroExt.inl := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [← hJmap] at h
      calc M'.transpose * U.transpose * symplecticJ4 k[ε] * (U * M')
          = M'.transpose * (U.transpose * symplecticJ4 k[ε] * U) * M' := by
              simp only [Matrix.mul_assoc]
        _ = c0 • symplecticJ4 k[ε] := by rw [h, hMsim]⟩
    have h' := congrArg (fun A ↦ Minv'.transpose * A * Minv') h
    rw [← hJmap]
    calc U.transpose * symplecticJ4 k[ε] * U
        = (Minv'.transpose * M'.transpose) * (U.transpose * symplecticJ4 k[ε] * U) *
            (M' * Minv') := by rw [hMtL, hMinvL, Matrix.one_mul, Matrix.mul_one]
      _ = Minv'.transpose * (M'.transpose * U.transpose * symplecticJ4 k[ε] * (U * M')) *
            Minv' := by simp only [Matrix.mul_assoc]
      _ = Minv'.transpose * (M'.transpose * symplecticJ4 k[ε] * M') * Minv' := by rw [h', hMsim]
      _ = (Minv'.transpose * M'.transpose) * symplecticJ4 k[ε] * (M' * Minv') := by
            simp only [Matrix.mul_assoc]
      _ = symplecticJ4 k[ε] := by rw [hMtL, hMinvL, Matrix.one_mul, Matrix.mul_one]
  exact hconj.trans (GeneralLinearGroup.transpose_oneAddEps_mul_inl_mul_eq_iff
    (symplecticJ4 k) (z.1 g).toMatrix)

/-- Fixed-similitude symplectic unframed deformation subfunctor
`Def_{ρ₀}^{sp, ν} ⊆ deformationFunctor ρ₀`. -/
def sympFixedSimSubfunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν : G →* Λˣ) :
    Subfunctor (deformationFunctor (Λ := Λ) ρ₀) where
  obj A := { x : Deformation ρ₀ A | ∃ ρ : FramedLift ρ₀ A,
    Deformation.mk ρ = x ∧
    ∀ g : G, IsSymplecticSimilitude4 (ρ.hom g : Matrix (Fin 4) (Fin 4) A.obj.left)
      (algebraMap Λ A.obj.left (ν g : Λ)) }
  map {A B} f x := fun ⟨ρ, hρ, hsim⟩ ↦ ⟨FramedLift.map f ρ, by
    let xA : Deformation ρ₀ A := x
    have hρ' : Deformation.mk ρ = xA := hρ
    change Deformation.mk (FramedLift.map f ρ) = Deformation.map f xA
    rw [← hρ', Deformation.map_mk],
    fun g ↦ by
      rw [FramedLift.map_hom_apply]
      simpa [AlgHom.commutes] using map_sympSim4 f.hom.left.hom.toRingHom (hsim g)⟩

private theorem smul_preserves_sympSim4 {A : Type*} [CommRing A]
    {M u : Matrix.GeneralLinearGroup (Fin 4) A} {μ c : A} (hc : IsUnit c)
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) A) μ)
    (hu : IsSymplecticSimilitude4 (u : Matrix (Fin 4) (Fin 4) A) c) :
    IsSymplecticSimilitude4 ((u * M * u⁻¹ : Matrix.GeneralLinearGroup (Fin 4) A) :
      Matrix (Fin 4) (Fin 4) A) μ := by
  let J := symplecticJ4 A; let uI : Matrix (Fin 4) (Fin 4) A := ↑u⁻¹
  have hMt : uI.transpose * u.1.transpose = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have huinv : uI.transpose * J * uI = (↑hc.unit⁻¹ : A) • J := by
    have h1 := congrArg (fun X ↦ uI.transpose * X * uI) hu
    have hL : uI.transpose * (u.1.transpose * J * u.1) * uI = J := calc
      _ = (uI.transpose * u.1.transpose) * J * (u.1 * uI) := by simp only [Matrix.mul_assoc]
      _ = J := by rw [hMt, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
    calc uI.transpose * J * uI
        = (↑hc.unit⁻¹ : A) • (c • (uI.transpose * J * uI)) := by
            rw [smul_smul, hc.val_inv_mul, one_smul]
      _ = (↑hc.unit⁻¹ : A) • J := by rw [← h1]
  change (u.1 * M.1 * uI).transpose * J * (u.1 * M.1 * uI) = μ • J
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  calc _ = uI.transpose * (M.1.transpose * (u.1.transpose * J * u.1) * M.1) * uI := by
            simp only [Matrix.mul_assoc]
    _ = (c * μ) • (uI.transpose * J * uI) := by
          rw [hu, Matrix.mul_smul, Matrix.smul_mul, hM, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = μ • J := by rw [huinv, smul_smul, mul_comm c μ, mul_assoc, hc.mul_val_inv, mul_one]

/-- Under `2 ≠ 0` and `HasScalarCentralizer ρ₀`, `sympFixedSimSubfunctor` is a deformation
condition via centralizer rigidity and Cayley--Hensel symplectic lifting. -/
theorem sympFixedSimSubfunctor_isDeformationCondition {Λ : Type*} [CommRing Λ] {k : Type*}
    [Field k] [Algebra Λ k] (h2 : (2 : k) ≠ 0) {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ) (ν : G →* Λˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (hν : ∀ g : G, algebraMap Λ k (ν g : Λ) = (ν₀ g : k))
    (hcent : HasScalarCentralizer ρ₀) :
    IsDeformationCondition (sympFixedSimSubfunctor (Λ := Λ) ρ₀ ν) where
  nonempty_residue := ⟨Deformation.mk (residueFramedLift ρ₀), residueFramedLift ρ₀, rfl, fun g ↦ by
    rw [residueFramedLift_hom_apply]
    change IsSymplecticSimilitude4 (ρ₀ g).1 (algebraMap Λ k (ν g : Λ)); rw [hν g]; exact hρ₀ g⟩
  mem_pullback_of_isSmallExtension {A' A'' A} f g hg w h1 h2' := by
    let wP : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg.surjective) := w
    obtain ⟨ρ₁, hρ₁, hsim₁⟩ := h1; obtain ⟨ρ₂, hρ₂, hsim₂⟩ := h2'
    have hρ₁' : Deformation.mk ρ₁ =
        Deformation.map (ArtinLocalAlg.pullbackFst f g hg.surjective) wP := hρ₁
    have hρ₂' : Deformation.mk ρ₂ =
        Deformation.map (ArtinLocalAlg.pullbackSnd f g hg.surjective) wP := hρ₂
    have heqA : Deformation.mk (FramedLift.map f ρ₁) = Deformation.mk (FramedLift.map g ρ₂) := by
      rw [← Deformation.map_mk, ← Deformation.map_mk, hρ₁', hρ₂',
        ← Deformation.map_comp, ← Deformation.map_comp, ArtinLocalAlg.pullback_condition]
    obtain ⟨u, hu⟩ := areStrictlyEquivalent_iff.mp (Deformation.mk_eq_mk_iff.mp heqA.symm)
    let ρ₂A := FramedLift.map g ρ₂; let J := symplecticJ4 A.obj.left
    have hsim₂A : ∀ γ : G, IsSymplecticSimilitude4 (ρ₂A.hom γ).1
        (algebraMap Λ A.obj.left (ν γ : Λ)) := fun γ ↦ by
      simpa [ρ₂A, FramedLift.map_hom_apply, AlgHom.commutes] using
        map_sympSim4 g.hom.left.hom.toRingHom (hsim₂ γ)
    have hsim₁A : ∀ γ : G, IsSymplecticSimilitude4 ((u • ρ₂A).hom γ).1
        (algebraMap Λ A.obj.left (ν γ : Λ)) := fun γ ↦ by
      rw [hu]; simpa [FramedLift.map_hom_apply, AlgHom.commutes] using
        map_sympSim4 f.hom.left.hom.toRingHom (hsim₁ γ)
    let S : Matrix (Fin 4) (Fin 4) A.obj.left := u.1.1.transpose * J * u.1.1
    have hcomm : ∀ γ : G, (ρ₂A.hom γ).1 * (-(J * S)) = (-(J * S)) * (ρ₂A.hom γ).1 := fun γ ↦ by
      let M := (ρ₂A.hom γ).1; let Minv : Matrix (Fin 4) (Fin 4) A.obj.left := ↑(ρ₂A.hom γ)⁻¹
      let μ := algebraMap Λ A.obj.left (ν γ : Λ)
      have hμ_u : IsUnit μ := (ν γ).isUnit.map (algebraMap Λ A.obj.left)
      have h1' : M.transpose * S * M = μ • S := by
        have hs1 := hsim₁A γ; rw [FramedLift.smul_hom_apply] at hs1
        have h2'' := congrArg (fun X ↦ u.1.1.transpose * X * u.1.1) hs1
        let uI : Matrix (Fin 4) (Fin 4) A.obj.left := ↑u.1⁻¹
        have hMt : u.1.1.transpose * uI.transpose = 1 := by
          rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
        have hL : u.1.1.transpose * ((u.1 * ρ₂A.hom γ * u.1⁻¹).1.transpose * J *
            (u.1 * ρ₂A.hom γ * u.1⁻¹).1) * u.1.1 = M.transpose * S * M := by
          rw [Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul]
          calc _ = (u.1.1.transpose * uI.transpose) * (M.transpose * S * M) * (uI * u.1.1) := by
                    simp only [S, M, uI, Matrix.mul_assoc]
            _ = M.transpose * S * M := by rw [hMt, Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
        rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h2''; exact h2''
      have hMtJ : M.transpose * J = μ • (J * Minv) := calc
        M.transpose * J = (M.transpose * J * M) * Minv := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = μ • (J * Minv) := by rw [hsim₂A γ, Matrix.smul_mul]
      have hMt : M.transpose = -(μ • (J * Minv * J)) := calc
        M.transpose = -(M.transpose * (J * J)) := by
            rw [sympJ4_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]
        _ = -(μ • (J * Minv * J)) := by rw [← Matrix.mul_assoc, hMtJ, Matrix.smul_mul]
      have hS_eq : -(J * Minv * J * S * M) = S := by
        have h2'' : μ • (-(J * Minv * J * S * M)) = μ • S := by
          rw [smul_neg, ← h1', hMt, Matrix.neg_mul, Matrix.neg_mul,
            Matrix.smul_mul, Matrix.smul_mul]
        calc -(J * Minv * J * S * M)
            = (↑hμ_u.unit⁻¹ : A.obj.left) • (μ • (-(J * Minv * J * S * M))) := by
                rw [smul_smul, hμ_u.val_inv_mul, one_smul]
          _ = S := by rw [h2'', smul_smul, hμ_u.val_inv_mul, one_smul]
      have hJS : M * (J * S) = (J * S) * M := calc
        M * (J * S) = -(M * (J * J) * Minv * (J * S * M)) := by
            conv_lhs => rw [← hS_eq]
            rw [Matrix.mul_neg, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
        _ = (J * S) * M := by
            rw [sympJ4_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Units.mul_inv,
              Matrix.neg_mul, Matrix.one_mul, neg_neg]
      rw [Matrix.mul_neg, Matrix.neg_mul, hJS]
    obtain ⟨c, hc⟩ := commutant_framedLift_eq_scalar hcent A ρ₂A (-(J * S)) hcomm
    have huSim : IsSymplecticSimilitude4 u.1.1 c := by
      have hJS := congrArg (J * ·) hc
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, sympJ4_mul_self, Matrix.neg_mul, Matrix.one_mul,
        neg_neg, Matrix.scalar_apply] at hJS
      exact hJS.trans (Matrix.ext fun a b ↦ by simp [J, Matrix.mul_diagonal, mul_comm])
    obtain ⟨c'', hc''⟩ := hg.surjective c
    have hsq : RingHom.ker g.hom.left.hom.toRingHom ^ 2 = ⊥ := eq_bot_iff.mpr <| by
      have hle : RingHom.ker g.hom.left.hom.toRingHom ≤ maximalIdeal A''.obj.left := fun x hx ↦
        ArtinLocalAlg.augmentation_eq_zero_iff.mp <| by
          rw [← ArtinLocalAlg.augmentation_hom_apply g x]
          change A.augmentation (g.hom.left.hom.toRingHom x) = 0
          rw [RingHom.mem_ker.mp hx, map_zero]
      intro y hy
      rw [← hg.maximalIdeal_mul_ker]
      rw [sq] at hy
      exact Submodule.mul_induction_on hy
        (fun a ha b hb ↦ Ideal.mul_mem_mul (hle ha) hb)
        (fun _ _ ha hb ↦ add_mem ha hb)
    have h2u : IsUnit (2 : A''.obj.left) :=
      ArtinLocalAlg.isUnit_iff_augmentation_ne_zero.mpr (by simpa [map_ofNat] using h2)
    obtain ⟨u'', hu''_map, hu''_sim⟩ := exists_sympSim_lift_of_ker_sq_eq_bot hg.surjective hsq h2u
      u.1 c'' (by simpa [hc''] using huSim)
    have hu''_ker : u'' ∈ kerAugmentationGL (Fin 4) A'' := by
      rw [mem_kerAugmentationGL_iff_map]
      have hcomp : A.augmentation.toRingHom.comp g.hom.left.hom.toRingHom =
          A''.augmentation.toRingHom :=
        congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp g)
      rw [← hcomp, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hu''_map]
      exact mem_kerAugmentationGL_iff_map.mp u.2
    have hc''_unit : IsUnit c'' := ArtinLocalAlg.isUnit_iff_augmentation_ne_zero.mpr <| by
      have haug := map_sympSim4 A''.augmentation.toRingHom hu''_sim
      have hu1 : A''.augmentation.toRingHom.mapMatrix u''.1 = 1 :=
        congrArg (fun M : Matrix.GeneralLinearGroup (Fin 4) k ↦ M.1)
          (mem_kerAugmentationGL_iff_map.mp hu''_ker)
      rw [hu1] at haug
      have h03 : (1 : k) = A''.augmentation c'' := by
        have h := congrFun (congrFun haug 0) 3
        rcases sympJ4_entries k with ⟨⟨_, _, _, e03⟩, _, _, _⟩
        rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
          e03, mul_one] at h; exact h
      rw [← h03]; exact one_ne_zero
    let u''K : kerAugmentationGL (Fin 4) A'' := ⟨u'', hu''_ker⟩
    let ρ₂' : FramedLift ρ₀ A'' := u''K • ρ₂
    have hglue : FramedLift.map f ρ₁ = FramedLift.map g ρ₂' := by
      rw [FramedLift.map_smul,
        show mapKerAugmentationGL g u''K = u from
          Subtype.ext ((coe_mapKerAugmentationGL_apply g u''K).trans hu''_map), hu]
    let z := (framedPullbackEquiv ρ₀ f g hg.surjective).symm ⟨(ρ₁, ρ₂'), hglue⟩
    have hz_sim : z ∈ (sympFramedSubfunctor (Λ := Λ) ρ₀ ν).obj _ :=
      (sympFramedSubfunctor_isStrongDeformationCondition ρ₀ ν₀ ν hρ₀ hν).2 f g hg.surjective z
        (by
          rw [framedDeformationFunctor_map_apply, show FramedLift.map _ z = ρ₁ from
            framedPullbackEquiv_symm_fst ρ₀ f g hg.surjective _]
          exact hsim₁)
        (by
          rw [framedDeformationFunctor_map_apply, show FramedLift.map _ z = ρ₂' from
            framedPullbackEquiv_symm_snd ρ₀ f g hg.surjective _]
          intro γ; rw [FramedLift.smul_hom_apply]
          exact smul_preserves_sympSim4 hc''_unit (hsim₂ γ) hu''_sim)
    have hzw : Deformation.mk z = wP :=
      (deformationPullbackBijective_of_hasScalarCentralizer hcent f g hg.surjective).1 <|
        Subtype.ext <| Prod.ext
          (by rw [deformationPullbackComparison_fst, deformationPullbackComparison_fst,
                Deformation.map_mk, framedPullbackEquiv_symm_fst, hρ₁'])
          (by rw [deformationPullbackComparison_snd, deformationPullbackComparison_snd,
                Deformation.map_mk, framedPullbackEquiv_symm_snd, Deformation.mk_smul, hρ₂'])
    exact ⟨z, hzw, hz_sim⟩

/-- Tangent preimage of `sympFixedSimSubfunctor` equals `LinearMap.range (sp4AdjointH1Incl)`. -/
theorem comap_deformationTangentSubmodule_sympFixedSim {Λ : Type*} [CommRing Λ] {k : Type*}
    [Field k] [Algebra Λ k] (h2 : (2 : k) ≠ 0) {G : Type uG} [Monoid G]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ) (ν : G →* Λˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (hν : ∀ g : G, algebraMap Λ k (ν g : Λ) = (ν₀ g : k))
    (hcent : HasScalarCentralizer ρ₀) :
    let _ := sympFixedSimSubfunctor_isDeformationCondition (Λ := Λ) h2 ρ₀ ν₀ ν hρ₀ hν hcent
    (deformationTangentSubmodule (sympFixedSimSubfunctor (Λ := Λ) ρ₀ ν)).comap
        (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap =
      LinearMap.range (sp4AdjointH1Incl ρ₀ ν₀ hρ₀) := by
  intro _; ext ξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    deformationTangentCohomologyLinearEquiv_apply_mk, mem_deformationTangentSubmodule_iff,
    tangentLinearMap_apply_toDualNumbers]
  have htd := toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ArtinLocalAlg.dualNumbers Λ k)
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val
  rw [htd]
  constructor
  · rintro ⟨ρ, hρ, hsim⟩
    let z' := (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).symm ⟨ρ⟩
    have hz'_mem := (infinitesimalLift_isSympSim_iff (Λ := Λ) ρ₀ ν₀ ν hρ₀ hν z').mp (by
      rw [show framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z' = ⟨ρ⟩ from
        (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).apply_symm_apply ⟨ρ⟩]
      exact hsim)
    let zSp : NumberTheory.oneCocycleSubmodule k G (Sp4AdjointMod ρ₀ ν₀ hρ₀) :=
      ⟨fun g ↦ ⟨z'.1 g, hz'_mem g⟩, fun g h ↦ Subtype.ext (z'.2 g h)⟩
    refine ⟨NumberTheory.firstCohomologyLinearMk k G _ zSp, ?_⟩
    apply (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).injective
    have hinc : sp4AdjointH1Incl ρ₀ ν₀ hρ₀ (NumberTheory.firstCohomologyLinearMk k G _ zSp) =
        NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z' := by
      rw [sp4AdjointH1Incl, liftH1_mk, LinearMap.comp_apply]; rfl
    rw [hinc, deformationTangentCohomologyLinearEquiv_apply_mk,
      deformationTangentCohomologyLinearEquiv_apply_mk]
    apply TangentSpace.ext
    rw [tangentLinearMap_apply_toDualNumbers, tangentLinearMap_apply_toDualNumbers]
    have hρ' : Deformation.mk ((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z').val) =
        Deformation.mk ((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val) := by
      simpa [z'] using hρ
    exact (toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ _ _).trans <|
      hρ'.trans (toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ _ _).symm
  · rintro ⟨ξ₀, hξ₀⟩
    obtain ⟨zSp, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ₀
    let z' := sp4AdjointCocycleIncl ρ₀ ν₀ hρ₀ zSp
    refine ⟨(framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z').val, ?_,
      (infinitesimalLift_isSympSim_iff (Λ := Λ) ρ₀ ν₀ ν hρ₀ hν z').mpr fun g ↦ (zSp.1 g).2⟩
    have hinc : sp4AdjointH1Incl ρ₀ ν₀ hρ₀ (NumberTheory.firstCohomologyLinearMk k G _ zSp) =
        NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z' := by
      rw [sp4AdjointH1Incl, liftH1_mk, LinearMap.comp_apply]
    rw [hinc] at hξ₀
    have h1 := congrArg (fun u ↦ (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ u).val) hξ₀
    rw [deformationTangentCohomologyLinearEquiv_apply_mk,
      deformationTangentCohomologyLinearEquiv_apply_mk, tangentLinearMap_apply_toDualNumbers,
      tangentLinearMap_apply_toDualNumbers] at h1
    exact (toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ _ _).symm.trans <|
      h1.trans (toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ _ _)

/-- Global symplectic locally constrained deformation subfunctor
`Def_{ρ₀, 𝒮}^{sp, ν} = Def_{ρ₀}^{sp, ν} ⊓ globalConstrainedSubfunctor ρ₀ ι D`. -/
def sympGlobalSubfunctor {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] {V : Type*} {Gv : V → Type uG} [∀ v, Monoid (Gv v)]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν : G →* Λˣ) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v)))) :
    Subfunctor (deformationFunctor (Λ := Λ) ρ₀) :=
  sympFixedSimSubfunctor (Λ := Λ) ρ₀ ν ⊓ globalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D

/-- Symplectic Bloch--Kato Selmer structure on $v \mapsto H^1(G_v, \mathrm{ad}^0(\rho_0|_v))$. -/
def sympSelmerStructure {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] {V : Type*} {Gv : V → Type uG} [∀ v, Monoid (Gv v)]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    NumberTheory.LinearSelmerStructure k
      (fun v : V ↦ NumberTheory.FirstCohomology (Gv v)
        (Sp4AdjointMod (ρ₀.comp (ι v)) (ν₀.comp (ι v)) fun h ↦ hρ₀ (ι v h))) where
  localCond v :=
    ((deformationSelmerStructure (Λ := Λ) ρ₀ ι D).localCond v).comap
      (sp4AdjointH1Incl (ρ₀.comp (ι v)) (ν₀.comp (ι v)) fun h ↦ hρ₀ (ι v h))

/-- Global symplectic Bloch--Kato Selmer group $H^1_{\mathcal{S}}(G, \mathrm{ad}^0 \bar{\rho})$. -/
abbrev sympSelmerModule {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] {V : Type*} {Gv : V → Type uG} [∀ v, Monoid (Gv v)]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    Submodule k (NumberTheory.FirstCohomology G (Sp4AdjointMod ρ₀ ν₀ hρ₀)) :=
  NumberTheory.selmerModule (fun v ↦ restrictSp4AdjointH1LinearMap ρ₀ ν₀ hρ₀ (ι v))
    (sympSelmerStructure (Λ := Λ) ρ₀ ν₀ hρ₀ ι D)

/-- `sympGlobalSubfunctor` inherits `IsDeformationCondition` when `2 ≠ 0` and
`HasScalarCentralizer ρ₀`. -/
theorem sympGlobalSubfunctor_isDeformationCondition {Λ : Type*} [CommRing Λ] {k : Type*}
    [Field k] [Algebra Λ k] (h2 : (2 : k) ≠ 0) {G : Type uG} [Monoid G]
    {V : Type*} {Gv : V → Type uG} [∀ v, Monoid (Gv v)]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ) (ν : G →* Λˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (hν : ∀ g : G, algebraMap Λ k (ν g : Λ) = (ν₀ g : k))
    (hcent : HasScalarCentralizer ρ₀) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    IsDeformationCondition (sympGlobalSubfunctor (Λ := Λ) ρ₀ ν ι D) := by
  have heq : sympGlobalSubfunctor (Λ := Λ) ρ₀ ν ι D =
      ⨅ b : Bool, cond b (sympFixedSimSubfunctor (Λ := Λ) ρ₀ ν)
        (globalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D) := by
    ext A x; simp [sympGlobalSubfunctor, Subfunctor.iInf_obj, Bool.forall_bool, and_comm]
  have _ : ∀ b : Bool, IsDeformationCondition (cond b (sympFixedSimSubfunctor (Λ := Λ) ρ₀ ν)
      (globalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D)) := fun b ↦ by
    cases b
    · exact instIsDeformationConditionGlobalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D
    · exact sympFixedSimSubfunctor_isDeformationCondition (Λ := Λ) h2 ρ₀ ν₀ ν hρ₀ hν hcent
  rw [heq]; infer_instance

/-- **Global Symplectic Tangent--Selmer Isomorphism**
$H^1_{\mathcal{S}}(G, \mathrm{ad}^0 \bar{\rho}) \simeq_k t_{\mathrm{Def}_{\mathcal{S}}^{sp, \nu}}$
built from symplectic $1$-cocycles modulo coboundaries ($Z^1 / B^1$). -/
def sympGlobalTangentEquiv {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
    (h2 : (2 : k) ≠ 0) {G : Type uG} [Monoid G] {V : Type*} {Gv : V → Type uG} [∀ v, Monoid (Gv v)]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ) (ν : G →* Λˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (hν : ∀ g : G, algebraMap Λ k (ν g : Λ) = (ν₀ g : k))
    (hcent : HasScalarCentralizer ρ₀) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    let _ := sympGlobalSubfunctor_isDeformationCondition (Λ := Λ) h2 ρ₀ ν₀ ν hρ₀ hν hcent ι D
    sympSelmerModule (Λ := Λ) ρ₀ ν₀ hρ₀ ι D ≃ₗ[k]
      TangentSpace (sympGlobalSubfunctor (Λ := Λ) ρ₀ ν ι D).toFunctor := by
  let _ := sympFixedSimSubfunctor_isDeformationCondition (Λ := Λ) h2 ρ₀ ν₀ ν hρ₀ hν hcent
  let _ := sympGlobalSubfunctor_isDeformationCondition (Λ := Λ) h2 ρ₀ ν₀ ν hρ₀ hν hcent ι D
  let Φ := (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap.comp
    (sp4AdjointH1Incl ρ₀ ν₀ hρ₀)
  have hΦ_inj : Function.Injective Φ :=
    (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).injective.comp
      (sp4AdjointH1Proj_comp_incl h2 ρ₀ ν₀ hρ₀).2
  have hmap_eq : (sympSelmerModule (Λ := Λ) ρ₀ ν₀ hρ₀ ι D).map Φ =
      deformationTangentSubmodule (sympGlobalSubfunctor (Λ := Λ) ρ₀ ν ι D) := by
    have hinf : deformationTangentSubmodule (sympGlobalSubfunctor (Λ := Λ) ρ₀ ν ι D) =
        deformationTangentSubmodule (sympFixedSimSubfunctor (Λ := Λ) ρ₀ ν) ⊓
          deformationTangentSubmodule (globalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D) := by
      ext v; rfl
    rw [hinf]; ext v; rw [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨?_, ?_⟩
      · change sp4AdjointH1Incl ρ₀ ν₀ hρ₀ ξ ∈
          (deformationTangentSubmodule (sympFixedSimSubfunctor (Λ := Λ) ρ₀ ν)).comap
            (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap
        rw [comap_deformationTangentSubmodule_sympFixedSim (Λ := Λ) h2 ρ₀ ν₀ ν hρ₀ hν hcent]
        exact ⟨ξ, rfl⟩
      · change sp4AdjointH1Incl ρ₀ ν₀ hρ₀ ξ ∈
          (deformationTangentSubmodule (globalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D)).comap
            (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap
        rw [comap_deformationTangentSubmodule_globalConstrainedSubfunctor,
          NumberTheory.mem_selmerModule_iff]
        intro v'; rw [restrictAdjointH1_comp_sp4Incl]
        exact NumberTheory.mem_selmerModule_iff.mp hξ v'
    · rintro ⟨hv1, hv2⟩
      let η := (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).symm v
      have hη1 : η ∈ LinearMap.range (sp4AdjointH1Incl ρ₀ ν₀ hρ₀) := by
        rw [← comap_deformationTangentSubmodule_sympFixedSim (Λ := Λ) h2 ρ₀ ν₀ ν hρ₀ hν hcent]
        simpa [η] using hv1
      obtain ⟨ξ, hξeq⟩ := hη1
      refine ⟨ξ, NumberTheory.mem_selmerModule_iff.mpr fun v' ↦ ?_, by simp [Φ, hξeq, η]⟩
      have hη2 : η ∈ NumberTheory.selmerModule (fun w ↦ restrictAdjointH1LinearMap ρ₀ (ι w))
          (deformationSelmerStructure (Λ := Λ) ρ₀ ι D) := by
        rw [← comap_deformationTangentSubmodule_globalConstrainedSubfunctor]; simpa [η] using hv2
      have hv' := NumberTheory.mem_selmerModule_iff.mp hη2 v'
      rwa [← hξeq, restrictAdjointH1_comp_sp4Incl] at hv'
  exact ((LinearEquiv.ofInjective (Φ.domRestrict (sympSelmerModule (Λ := Λ) ρ₀ ν₀ hρ₀ ι D))
    (fun _ _ h ↦ Subtype.ext (hΦ_inj h))).trans
    (LinearEquiv.ofEq _ _ (by
      ext v; simp [Submodule.mem_map, ← hmap_eq]))).trans
    (subfunctorTangentLinearEquiv (sympGlobalSubfunctor (Λ := Λ) ρ₀ ν ι D)).symm

/-- Reduced cotangent space $\mathfrak{m}_R / (\mathfrak{m}_R^2, \varpi)$ of a local
$\mathcal{O}$-algebra `R` modulo uniformizer `ϖ : O`. -/
abbrev reducedCotangentModUniformizer (O R : Type*) [CommRing O] [CommRing R]
    [Algebra O R] (ϖ : O) [IsLocalRing (R ⧸ Ideal.span {algebraMap O R ϖ})] : Type _ :=
  (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {algebraMap O R ϖ})).Cotangent

/-- **Global Reduced Cotangent--Dual Selmer Identification for $\mathrm{GSp}(4)$**:
when the special fiber $R_{\mathcal{S}} / \varpi R_{\mathcal{S}}$ is isomorphic over $k$ to $R_k$
corepresenting `sympGlobalSubfunctor` with finite-dimensional cotangent space, one gets a canonical
isomorphism $\mathfrak{m}_{R_{\mathcal{S}}} / (\mathfrak{m}_{R_{\mathcal{S}}}^2, \varpi) \simeq_k
H^1_{\mathcal{S}}(G, \mathrm{ad}^0 \bar{\rho})^\vee$ and exact dimension equality. -/
theorem sympReducedCotangentModUniformizer_equiv_dualSelmer
    {O R : Type u} [CommRing O] [CommRing R] [Algebra O R] (ϖ : O)
    {k : Type u} [Field k] [Algebra k (R ⧸ Ideal.span {algebraMap O R ϖ})]
    [IsLocalRing (R ⧸ Ideal.span {algebraMap O R ϖ})] (h2 : (2 : k) ≠ 0)
    {G : Type u} [Monoid G] {V : Type*} {Gv : V → Type u} [∀ v, Monoid (Gv v)]
    (ρ₀ : G →* Matrix.GeneralLinearGroup (Fin 4) k) (ν₀ : G →* kˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀ g : Matrix (Fin 4) (Fin 4) k) (ν₀ g))
    (hcent : HasScalarCentralizer ρ₀) (ι : ∀ v : V, Gv v →* G)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := k) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)]
    (Rk : ArtinLocalAlg k k)
    (eFib : (R ⧸ Ideal.span {algebraMap O R ϖ}) ≃ₐ[k] Rk.obj.left)
    (η : corepFunctor Rk ≅ (sympGlobalSubfunctor (Λ := k) ρ₀ ν₀ ι D).toFunctor)
    [Module.Finite k (IsLocalRing.maximalIdeal Rk.obj.left).Cotangent] :
    Nonempty (reducedCotangentModUniformizer O R ϖ ≃ₗ[k]
      Module.Dual k (sympSelmerModule (Λ := k) ρ₀ ν₀ hρ₀ ι D)) ∧
    Module.finrank k (reducedCotangentModUniformizer O R ϖ) =
      Module.finrank k (sympSelmerModule (Λ := k) ρ₀ ν₀ hρ₀ ι D) := by
  let _ := sympGlobalSubfunctor_isDeformationCondition (Λ := k) h2 ρ₀ ν₀ ν₀ hρ₀ (fun _ ↦ rfl)
    hcent ι D
  let Sbar := R ⧸ Ideal.span {algebraMap O R ϖ}
  have hmax : (IsLocalRing.maximalIdeal Rk.obj.left).comap eFib.toAlgHom =
      IsLocalRing.maximalIdeal Sbar := by
    ext x
    change ¬ IsUnit (eFib x) ↔ ¬ IsUnit x
    exact not_congr ⟨fun h ↦ by simpa using h.map eFib.symm.toRingHom,
      fun h ↦ h.map eFib.toRingHom⟩
  have hmax' : (IsLocalRing.maximalIdeal Sbar).comap eFib.symm.toAlgHom =
      IsLocalRing.maximalIdeal Rk.obj.left := by
    ext y
    change ¬ IsUnit (eFib.symm y) ↔ ¬ IsUnit y
    exact not_congr ⟨fun h ↦ by simpa using h.map eFib.toRingHom,
      fun h ↦ h.map eFib.symm.toRingHom⟩
  let eCot : reducedCotangentModUniformizer O R ϖ ≃ₗ[k]
      (IsLocalRing.maximalIdeal Rk.obj.left).Cotangent :=
    LinearEquiv.ofLinearMap (Ideal.mapCotangent _ _ eFib.toAlgHom hmax.ge)
      (Ideal.mapCotangent _ _ eFib.symm.toAlgHom hmax'.ge)
      (by ext x; obtain ⟨y, rfl⟩ := (IsLocalRing.maximalIdeal Rk.obj.left).toCotangent_surjective x
          simp [Ideal.mapCotangent_toCotangent])
      (by ext x; obtain ⟨y, rfl⟩ :=
            (IsLocalRing.maximalIdeal (R ⧸ Ideal.span {algebraMap O R ϖ})).toCotangent_surjective x
          simp [Ideal.mapCotangent_toCotangent])
  let eSel : sympSelmerModule (Λ := k) ρ₀ ν₀ hρ₀ ι D ≃ₗ[k]
      Module.Dual k (IsLocalRing.maximalIdeal Rk.obj.left).Cotangent :=
    ((sympGlobalTangentEquiv (Λ := k) h2 ρ₀ ν₀ ν₀ hρ₀ (fun _ ↦ rfl) hcent ι D).trans
      (tangentLinearEquiv η).symm).trans (corepTangentLinearEquiv Rk)
  let eFin : reducedCotangentModUniformizer O R ϖ ≃ₗ[k]
      Module.Dual k (sympSelmerModule (Λ := k) ρ₀ ν₀ hρ₀ ι D) :=
    (eCot.trans (Module.evalEquiv k (IsLocalRing.maximalIdeal Rk.obj.left).Cotangent)).trans
      eSel.dualMap
  have hfin : Module.finrank k (reducedCotangentModUniformizer O R ϖ) =
      Module.finrank k (sympSelmerModule (Λ := k) ρ₀ ν₀ hρ₀ ι D) := by
    rw [eCot.finrank_eq, ← Ideal.finrank_reducedTangent (K := k)
      (IsLocalRing.maximalIdeal Rk.obj.left), ← eSel.finrank_eq]
  exact ⟨⟨eFin⟩, hfin⟩

end SymplecticAdjointAndCotangentSelmer

/-! ### 2. Odd Symplectic Complex Conjugation and Wiles--Greenberg Balanced Euler Characteristic -/

section OddConjugationAndBalancedEuler

/-- Odd symplectic complex conjugation $c = \mathrm{diag}(1, 1, -1, -1)$ with $\nu(c) = -1$. -/
@[expose] def sympComplexConj (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- The `(+1)`-eigenspace $(\mathrm{ad}^0)^{c = +1} = \{X \in \mathfrak{sp}_4 \mid c X c = X\}$. -/
@[expose] def sp4ConjPlus (K : Type*) [Field K] (c : Matrix (Fin 4) (Fin 4) K) :
    Submodule K (sp4LieSubmodule K) where
  carrier := { X | c * X.1 * c = X.1 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change c * (X.1 + Y.1) * c = X.1 + Y.1; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  smul_mem' a {X} hX := by
    change c * (a • X.1) * c = a • X.1; rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- The `(-1)`-eigenspace $(\mathrm{ad}^0)^{c = -1} = \{X \in \mathfrak{sp}_4 \mid c X c = -X\}$. -/
@[expose] def sp4ConjMinus (K : Type*) [Field K] (c : Matrix (Fin 4) (Fin 4) K) :
    Submodule K (sp4LieSubmodule K) where
  carrier := { X | c * X.1 * c = -X.1 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change c * (X.1 + Y.1) * c = -(X.1 + Y.1); rw [Matrix.mul_add, Matrix.add_mul, hX, hY, neg_add]
  smul_mem' a {X} hX := by
    change c * (a • X.1) * c = -(a • X.1); rw [Matrix.mul_smul, Matrix.smul_mul, hX, smul_neg]

/-- **Oddness Calculation on $\mathfrak{sp}_4$**: for $c = \mathrm{diag}(1, 1, -1, -1)$ over a field
$K$ ($2 \neq 0$), $c^2 = 1$, $\det c = 1$, $c^T J_4 c = -J_4$ ($\nu(c) = -1$),
$\dim_K (\mathrm{ad}^0)^{c=+1} = 4$, $\dim_K (\mathrm{ad}^0)^{c=-1} = 6$, and `IsCompl`. -/
theorem sp4_odd_complexConj_eigenspaces (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    sympComplexConj K * sympComplexConj K = 1 ∧
      (sympComplexConj K).det = 1 ∧
      IsSymplecticSimilitude4 (sympComplexConj K) (-1) ∧
      Module.finrank K (sp4ConjPlus K (sympComplexConj K)) = 4 ∧
      Module.finrank K (sp4ConjMinus K (sympComplexConj K)) = 6 ∧
      IsCompl (sp4ConjPlus K (sympComplexConj K)) (sp4ConjMinus K (sympComplexConj K)) := by
  have hc2 : sympComplexConj K * sympComplexConj K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sympComplexConj]
  have hdet : (sympComplexConj K).det = 1 := by
    simp [sympComplexConj, Matrix.det_diagonal, Fin.prod_univ_four]
  have hodd : IsSymplecticSimilitude4 (sympComplexConj K) (-1) := by
    rcases sympJ4_entries K with ⟨⟨e00, e01, e02, e03⟩, ⟨e10, e11, e12, e13⟩,
      ⟨e20, e21, e22, e23⟩, ⟨e30, e31, e32, e33⟩⟩
    change (sympComplexConj K).transpose * symplecticJ4 K * sympComplexConj K =
      (-1 : K) • symplecticJ4 K
    rw [sympComplexConj, Matrix.diagonal_transpose]; ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  have htwo : ∀ a : K, -a = a → a = 0 := fun a ha ↦
    (mul_eq_zero.mp (by linear_combination -ha : (2 : K) * a = 0)).resolve_left h2
  have htwo' : ∀ a : K, a = -a → a = 0 := fun a ha ↦ htwo a ha.symm
  have hplus : Module.finrank K (sp4ConjPlus K (sympComplexConj K)) = 4 := by
    refine (finrank_sp4Submodule_of_coordMask (sp4ConjPlus K (sympComplexConj K))
      ({2, 3, 5, 6} : Finset (Fin 10)) fun v ↦ ?_).trans (by decide)
    let A := (sp4CoordEquiv K v).1
    change sympComplexConj K * A * sympComplexConj K = A ↔
      ∀ i : Fin 10, i ∉ ({2, 3, 5, 6} : Finset (Fin 10)) → v i = 0
    refine ⟨fun h i hi ↦ ?_, fun hv ↦ Matrix.ext fun a b ↦ ?_⟩
    · have hIJ : ∀ a b, (sympComplexConj K * A * sympComplexConj K) a b = A a b :=
        fun a b ↦ congrFun (congrFun h a) b
      have hA : A = Matrix.of ![![-v 3, -v 6, -v 8, -v 9], ![-v 2, -v 5, -v 7, -v 8],
          ![v 1, v 4, v 5, v 6], ![v 0, v 1, v 2, v 3]] := sp4CoordEquiv_apply_val K v
      fin_cases i
      · refine htwo _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 3 0
      · refine htwo _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 3 1
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · refine htwo _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 2 1
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · refine htwo' _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 1 2
      · refine htwo' _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 1 3
      · refine htwo' _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 0 3
    · rw [sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul]
      change _ * (sp4CoordEquiv K v).1 a b * _ = (sp4CoordEquiv K v).1 a b
      rw [sp4CoordEquiv_apply_val]
      fin_cases a <;> fin_cases b <;> simp [hv 0 (by decide), hv 1 (by decide), hv 4 (by decide),
        hv 7 (by decide), hv 8 (by decide), hv 9 (by decide)]
  have hminus : Module.finrank K (sp4ConjMinus K (sympComplexConj K)) = 6 := by
    refine (finrank_sp4Submodule_of_coordMask (sp4ConjMinus K (sympComplexConj K))
      ({0, 1, 4, 7, 8, 9} : Finset (Fin 10)) fun v ↦ ?_).trans (by decide)
    let A := (sp4CoordEquiv K v).1
    change sympComplexConj K * A * sympComplexConj K = -A ↔
      ∀ i : Fin 10, i ∉ ({0, 1, 4, 7, 8, 9} : Finset (Fin 10)) → v i = 0
    refine ⟨fun h i hi ↦ ?_, fun hv ↦ Matrix.ext fun a b ↦ ?_⟩
    · have hIJ : ∀ a b, (sympComplexConj K * A * sympComplexConj K) a b = -A a b :=
        fun a b ↦ congrFun (congrFun h a) b
      have hA : A = Matrix.of ![![-v 3, -v 6, -v 8, -v 9], ![-v 2, -v 5, -v 7, -v 8],
          ![v 1, v 4, v 5, v 6], ![v 0, v 1, v 2, v 3]] := sp4CoordEquiv_apply_val K v
      fin_cases i
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · refine htwo' _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 3 2
      · refine htwo' _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 3 3
      · exact absurd (by decide) hi
      · refine htwo' _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 2 2
      · refine htwo' _ ?_
        simpa [hA, sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul] using hIJ 2 3
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
    · rw [sympComplexConj, Matrix.mul_diagonal, Matrix.diagonal_mul]
      change _ * (sp4CoordEquiv K v).1 a b * _ = -(sp4CoordEquiv K v).1 a b
      rw [sp4CoordEquiv_apply_val]
      fin_cases a <;> fin_cases b <;>
        simp [hv 2 (by decide), hv 3 (by decide), hv 5 (by decide), hv 6 (by decide)]
  have hcompl : IsCompl (sp4ConjPlus K (sympComplexConj K))
      (sp4ConjMinus K (sympComplexConj K)) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun X ⟨hXp, hXm⟩ ↦ (Submodule.mem_bot K).mpr <| Subtype.ext <|
      Matrix.ext fun a b ↦ htwo' (X.1 a b) (congrFun (congrFun (hXp.symm.trans hXm) a) b),
      eq_top_iff.mpr fun X _ ↦ ?_⟩
    let inv2 : K := (2 : K)⁻¹
    let uC : Matrix.GeneralLinearGroup (Fin 4) K :=
      ⟨sympComplexConj K, sympComplexConj K, hc2, hc2⟩
    let cX : sp4LieSubmodule K := ⟨sympComplexConj K * X.1 * sympComplexConj K,
      conj_mem_sp4LieSubmodule (M := uC) (μ := -1) hodd X.2⟩
    have hcXc : sympComplexConj K * (sympComplexConj K * X.1 * sympComplexConj K) *
        sympComplexConj K = X.1 := by
      calc sympComplexConj K * (sympComplexConj K * X.1 * sympComplexConj K) * sympComplexConj K
          = (sympComplexConj K * sympComplexConj K) * X.1 *
              (sympComplexConj K * sympComplexConj K) := by simp only [Matrix.mul_assoc]
        _ = X.1 := by rw [hc2, Matrix.one_mul, Matrix.mul_one]
    have hXp : inv2 • (X + cX) ∈ sp4ConjPlus K (sympComplexConj K) := by
      change sympComplexConj K * (inv2 • (X.1 + sympComplexConj K * X.1 * sympComplexConj K)) *
        sympComplexConj K = inv2 • (X.1 + sympComplexConj K * X.1 * sympComplexConj K)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hcXc, add_comm]
    have hXm : inv2 • (X - cX) ∈ sp4ConjMinus K (sympComplexConj K) := by
      change sympComplexConj K * (inv2 • (X.1 - sympComplexConj K * X.1 * sympComplexConj K)) *
        sympComplexConj K = -(inv2 • (X.1 - sympComplexConj K * X.1 * sympComplexConj K))
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hcXc,
        ← smul_neg, neg_sub]
    have hsum : inv2 • (X + cX) + inv2 • (X - cX) = X := Subtype.ext <| by
      change inv2 • (X.1 + cX.1) + inv2 • (X.1 - cX.1) = X.1
      rw [← smul_add, add_add_sub_cancel, ← two_smul K, smul_smul, inv_mul_cancel₀ h2, one_smul]
    exact hsum ▸ Submodule.add_mem_sup hXp hXm
  exact ⟨hc2, hdet, hodd, hplus, hminus, hcompl⟩

/-- **Local--Archimedean Balance & Wiles--Greenberg Balanced Euler Characteristic (`g - r = 0`)**:
combines `sp4_blochKato_tangent_dim_and_framed_relDim` (`dim H¹_f - dim H⁰ = 4`) with
`sp4_odd_complexConj_eigenspaces` (`dim (ad⁰)^{c = +1} = 4`) to prove
`dim H¹_f(ℚ_ℓ) - dim H⁰(ℚ_ℓ) - dim (ad⁰)^{c = +1} = 0` and balanced global Euler characteristic
`(g : ℤ) - r = 0` (`g = r`). -/
theorem symp_wiles_greenberg_balanced_euler_char {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (M : SymplecticFLModule k) (hM : IsSymplecticFontaineLaffaille M)
    {S : Finset ℕ} (_hℓ : M.prime ∈ S) (dimLv dimH0v : ℕ → ℕ)
    (hbal_away : ∀ v ∈ S.erase M.prime, dimLv v = dimH0v v)
    (h0 h0Dual g r : ℕ) (hh0 : h0 = 0) (hh0Dual : h0Dual = 0)
    (hGW : (g : ℤ) - (r : ℤ) = (h0 : ℤ) - (h0Dual : ℤ) +
      ((Module.finrank k (sp4FLH1f M hM) : ℤ) - (Module.finrank k (sp4FLH0 M hM) : ℤ)) +
      (∑ v ∈ S.erase M.prime, ((dimLv v : ℤ) - (dimH0v v : ℤ))) -
      (Module.finrank k (sp4ConjPlus k (sympComplexConj k)) : ℤ)) :
    ((Module.finrank k (sp4FLH1f M hM) : ℤ) - (Module.finrank k (sp4FLH0 M hM) : ℤ) -
        (Module.finrank k (sp4ConjPlus k (sympComplexConj k)) : ℤ) = 0) ∧
      (Module.finrank k (sp4FLH0 M hM) = 0 →
        (Module.finrank k (sp4FLH1f M hM) : ℤ) -
          (Module.finrank k (sp4ConjPlus k (sympComplexConj k)) : ℤ) = 0) ∧
      (g : ℤ) - (r : ℤ) = 0 ∧ g = r := by
  have hbk := (sp4_blochKato_tangent_dim_and_framed_relDim h2 M hM).2.1
  have hc4 := (sp4_odd_complexConj_eigenspaces k h2).2.2.2.1
  have hloc : (Module.finrank k (sp4FLH1f M hM) : ℤ) - (Module.finrank k (sp4FLH0 M hM) : ℤ) -
      (Module.finrank k (sp4ConjPlus k (sympComplexConj k)) : ℤ) = 0 := by omega
  have hsum0 : (∑ v ∈ S.erase M.prime, ((dimLv v : ℤ) - (dimH0v v : ℤ))) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [hbal_away v hv, sub_self]
  have hgr : (g : ℤ) - (r : ℤ) = 0 := by rw [hh0, hh0Dual, hsum0] at hGW; omega
  exact ⟨hloc, fun h0M ↦ by rw [h0M] at hloc; simpa using hloc, hgr, by omega⟩

/-- Local Tate duality orthogonality balance: for any nondegenerate pairing `B v : Hloc v →ₗ
HlocDual v →ₗ k` on `2d`-dimensional local cohomology, the orthogonal complement of a
`d`-dimensional local condition `F.localCond v` also has dimension `d`. -/
theorem finrank_orthogonalBilin_localCond_balanced {k V : Type*} [Field k]
    {Hloc HlocDual : V → Type*}
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module k (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)]
    [∀ v, Module.Finite k (HlocDual v)]
    (B : ∀ v : V, Hloc v →ₗ[k] HlocDual v →ₗ[k] k)
    (F : NumberTheory.LinearSelmerStructure k Hloc) (v : V) (d : ℕ)
    (hsurj : Function.Surjective (B v).flip)
    (hdimD : Module.finrank k (HlocDual v) = 2 * d)
    (hdimL : Module.finrank k (F.localCond v) = d) :
    Module.finrank k ((F.localCond v).orthogonalBilin (B v)) = d := by
  let f : HlocDual v →ₗ[k] Module.Dual k (F.localCond v) :=
    (F.localCond v).subtype.dualMap.comp (B v).flip
  have hf_surj : Function.Surjective f :=
    (LinearMap.dualMap_surjective_iff.mpr (Submodule.injective_subtype _)).comp hsurj
  have hker : LinearMap.ker f = (F.localCond v).orthogonalBilin (B v) := by
    ext y; rw [LinearMap.mem_ker, Submodule.mem_orthogonalBilin]
    exact ⟨fun hy x hx ↦ LinearMap.congr_fun hy ⟨x, hx⟩,
      fun hy ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ hy x hx⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Subspace.dual_finrank_eq, hdimL, hker,
    hdimD] at hrn
  omega

end OddConjugationAndBalancedEuler

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelTangentBase
