/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PaperLib.NumberTheory.Automorphic.ModularSymbolManin.HeilbronnHeckeAction
public import PaperLib.NumberTheory.EulerSystems.Kato.BettiModularRegulator
public import PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology.LeraySymmetricPower
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiModule
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hecke-Equivariant Eichler–Shimura Parabolic Isomorphism and Newform Quotient Extraction

This module formalizes the higher-weight ($k \ge 2$) Eichler–Shimura / Deligne comparison
between parabolic cohomology $H^1_{\mathrm{par}}(\Gamma_1(L), \mathrm{Sym}^{k-2}(\mathbb{Z}^2))$,
Betti–étale comparison, the Hodge filtration
$0 \to S_k(\Gamma_1(L)) \to H^1_{\mathrm{dR}} \to \overline{S_k(\Gamma_1(L))} \to 0$, and the
extraction of the 2-dimensional $f$-isotypic quotient
$\pi_E : H^{k-1}_{\text{ét}}(W_{k-2}, \mathbb{Q}_p) \twoheadrightarrow V_{f, \mathfrak{p}}^*$
for every cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$, $N \mid L$,
$L \ge 4$, $p \nmid L$) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Higher-Weight Modular Symbols and Parabolic Cohomology**: reuses `ModularSymbol`,
   `boundaryUniversal`, and `heckeCosetMatrix` from `ModularSymbolManin` together with
   `SymPowTwo R (k - 2)` from `LeraySymmetricPower` to construct the $\Gamma$-coinvariant space
   `WeightedModularSymbolQuot Γ R m`, the boundary map `weightedBoundaryMap`, parabolic
   cohomology `parabolicModularSymbols Γ R m = ker(∂)`, level-raising degeneracy for $N \mid L$,
   and the exact weight-$2$ bridge `weightedModSymQuotZeroEquiv` back to `ModularSymbolQuot Γ`.
2. **$\Gamma_1(L)$ Star Involution, Diamond Operators, and Hecke Operators $T_p$**: proves
   normality of $\Gamma_1(L)$ in $\Gamma_0(L)$ and conjugation invariance under
   $\iota = \mathrm{diag}(-1, 1)$, constructs $\Gamma_1(L)$ Hecke coset matrices
   `gamma1HeckeMat` with exact coset-permutation invariance, and proves that $T_p$ ($p \nmid L$),
   diamond operators $\langle d \rangle$, and $\iota$ descend to `parabolicModularSymbols`,
   commute with $\iota$, and respect the $\pm$-eigenspace splitting $H^1_{\mathrm{par}}^+ \oplus
   H^1_{\mathrm{par}}^-$.
3. **Eichler–Shimura Hodge Filtration**: constructs the canonical two-step `DecreasingFiltration`
   (reusing `FontaineLaffaille.DecreasingFiltration`) on any Eichler–Shimura short exact sequence
   $0 \to S_k \to H^1_{\mathrm{dR}} \to \overline{S_k} \to 0$, proving exact Hodge weights
   $\{0, k - 1\}$, multiplicities, Hodge endpoint $(k - 1)\dim S_k$, regularity on 2-dimensional
   pieces, and membership in the Fontaine–Laffaille range for $2 \le k \le p - 1$.
4. **Betti–Étale Comparison and 2-Dimensional $f$-Isotypic Quotient $\pi_E$**: attaches to every
   `f : HeckeRing.GL2.Newform N (k : ℤ)` ($k \ge 2$, $N \mid L$, $L \ge 4$, $p \nmid L$) its
   $\mathfrak{p}$-adic Hecke eigenvalue $a_\ell(f)$, lifted level-$L$ nebentypus $\chi_f$, and
   Kuga–Sato diamond eigenvalue $\chi_f(p) p^{k-2}$, extracts the surjective Hecke- and
   $\iota$-equivariant quotient $\pi_E : H^{k-1}_{\text{ét}} \twoheadrightarrow
   V_{f,\mathfrak{p}}^*$ factoring through $\varepsilon_{k-2}$ with $\dim V_{f,\mathfrak{p}}^* = 2$,
   $\dim V^{\pm} = 1$, and odd involution ($\mathrm{tr}\,\iota = 0$).

## Main definitions

* `WeightedModularSymbol`, `weightedMatEnd`, `weightedSL2End`, `WeightedModularSymbolQuot`,
  `weightedModSymQuot`, `weightedBoundaryMap`, `parabolicModularSymbols`,
  `weightedModSymDegeneracy`.
* `weightedStarInv`, `parabolicPlusSubmodule`, `parabolicMinusSubmodule`, `weightedDiamondOp`,
  `gamma1DiamondLift`, `gamma1HeckeMat`, `weightedHeckeOp`.
* `EichlerShimuraHodgeSeq`, `EichlerShimuraHodgeSeq.hodgeFiltration`,
  `canonicalEichlerShimuraHodgeSeq`.
* `newformHeckeEigenval`, `newformLevelLChar`, `newformKSDiamondEigenval`,
  `NewformIsotypicQuotient`, `extractNewformIsotypicQuotient`, `canonicalNewformIsotypicQuotient`.

## Main results

* `weightedModSymQuotZeroEquiv`, `weightedStarInv_comp_self`, `isCompl_parabolic_plus_minus`,
  `weightedDiamondOp_eq_of_mod_eq`, `exists_gamma1_heckeCoset_perm`,
  `weightedHeckeOp_mem_parabolic`, `weightedStarInv_comp_weightedHeckeOp`.
* `EichlerShimuraHodgeSeq.hodgeFiltration_hasWeightBounds`,
  `EichlerShimuraHodgeSeq.hodgeFiltration_inFontaineLaffailleRange`,
  `EichlerShimuraHodgeSeq.hodgeMult_zero`, `EichlerShimuraHodgeSeq.hodgeMult_kSubOne`,
  `EichlerShimuraHodgeSeq.hodgeMult_eq_zero_of_ne`,
  `EichlerShimuraHodgeSeq.hodgeNumber_eq`, `EichlerShimuraHodgeSeq.isRegular_of_finrank_one`.
* `newformKSDiamondEigenval_prime_mul`, `canonicalNewformIsotypicQuotient_finrank_and_odd`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Chapter 8.
* P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki **355**,
  LNM **179**, Springer (1971), 139–172.
* A. J. Scholl, *Motives for modular forms*, Invent. Math. **100** (1990), 419–430, §§1–2 & 4.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, §§4 & 6.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open Matrix.SpecialLinearGroup
open PaperLib.GaloisRepresentation.ModularNewform
open PaperLib.NumberTheory.Automorphic.ModularSymbolManin
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open scoped BigOperators MatrixGroups NumberField TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology

/-! ### 1. Higher-Weight Modular Symbols and Parabolic Cohomology -/

section WeightedModularSymbols

/-- Universal weight-$k$ ($m = k - 2$) modular symbol module
$\mathrm{Sym}^m(R^2) \otimes_{\mathbb{Z}} \mathcal{M}_2$ with left $R$-module structure. -/
abbrev WeightedModularSymbol (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  SymPowTwo R m ⊗[ℤ] ModularSymbol
/-- Universal weight-$k$ cusp divisor module
$\mathrm{Sym}^m(R^2) \otimes_{\mathbb{Z}} \mathrm{Div}(\mathbb{P}^1(\mathbb{Q}))$. -/
abbrev WeightedCuspDivisor (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  SymPowTwo R m ⊗[ℤ] CuspDivisor
/-- Entrywise cast of a `2 × 2` integer matrix to `Matrix (Fin 2) (Fin 2) R`. -/
@[expose] def matIntCast (R : Type*) [CommRing R] (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) R :=
  (Int.castRingHom R).mapMatrix M
@[simp]
theorem matIntCast_one (R : Type*) [CommRing R] :
    matIntCast R (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
  map_one _
@[simp]
theorem matIntCast_mul (R : Type*) [CommRing R] (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    matIntCast R (M₁ * M₂) = matIntCast R M₁ * matIntCast R M₂ :=
  map_mul _ M₁ M₂
/-- Diagonal $R$-linear action of a nonzero-determinant integer matrix `M ∈ M₂(ℤ)` on
`WeightedModularSymbol R m`: `P ⊗ x ↦ (M • P) ⊗ (M • x)`. -/
@[expose] def weightedMatEnd (R : Type*) [CommRing R] (m : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) :
    Module.End R (WeightedModularSymbol R m) :=
  TensorProduct.AlgebraTensorModule.map
    (symPowTwoMatEnd (m := m) (matIntCast R M))
    (gl2End (gl2IntMatrixToGL M hdet)).toIntLinearMap
/-- Diagonal $R$-linear action of `M ∈ M₂(ℤ)` (`M.det ≠ 0`) on `WeightedCuspDivisor R m`. -/
@[expose] def weightedCuspMatEnd (R : Type*) [CommRing R] (m : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) :
    Module.End R (WeightedCuspDivisor R m) :=
  TensorProduct.AlgebraTensorModule.map
    (symPowTwoMatEnd (m := m) (matIntCast R M))
    (FreeAbelianGroup.map (gl2IntMatrixToGL M hdet • ·)).toIntLinearMap
@[simp]
theorem weightedMatEnd_tmul (R : Type*) [CommRing R] (m : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) (P : SymPowTwo R m) (x : ModularSymbol) :
    weightedMatEnd R m M hdet (P ⊗ₜ[ℤ] x) =
      symPowTwoMatEnd (matIntCast R M) P ⊗ₜ[ℤ] (gl2IntMatrixToGL M hdet • x) :=
  rfl
@[simp]
theorem weightedCuspMatEnd_tmul (R : Type*) [CommRing R] (m : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) (P : SymPowTwo R m) (d : CuspDivisor) :
    weightedCuspMatEnd R m M hdet (P ⊗ₜ[ℤ] d) =
      symPowTwoMatEnd (matIntCast R M) P ⊗ₜ[ℤ]
        FreeAbelianGroup.map (gl2IntMatrixToGL M hdet • ·) d :=
  rfl
/-- Congruence for `weightedMatEnd` along matrix equality (avoids unfolding tensor maps). -/
theorem weightedMatEnd_congr {R : Type*} [CommRing R] {m : ℕ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} (h : M₁ = M₂) (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0) :
    weightedMatEnd R m M₁ h₁ = weightedMatEnd R m M₂ h₂ := by
  subst h; rfl
/-- Congruence for `weightedCuspMatEnd` along matrix equality. -/
theorem weightedCuspMatEnd_congr {R : Type*} [CommRing R] {m : ℕ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} (h : M₁ = M₂) (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0) :
    weightedCuspMatEnd R m M₁ h₁ = weightedCuspMatEnd R m M₂ h₂ := by
  subst h; rfl
/-- Composition law for `weightedMatEnd`: `(M₁ * M₂) • x = M₁ • (M₂ • x)`. -/
theorem weightedMatEnd_mul (R : Type*) [CommRing R] (m : ℕ)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0) :
    weightedMatEnd R m (M₁ * M₂) (by rw [Matrix.det_mul]; exact mul_ne_zero h₁ h₂) =
      weightedMatEnd R m M₁ h₁ ∘ₗ weightedMatEnd R m M₂ h₂ :=
  TensorProduct.AlgebraTensorModule.ext fun P x ↦ by
    simp only [LinearMap.comp_apply, weightedMatEnd_tmul, matIntCast_mul, symPowTwoMatEnd_mul]
    rw [gl2IntMatrixToGL_mul M₁ M₂ h₁ h₂, mul_smul]
/-- Pointwise composition law for `weightedMatEnd`. -/
theorem weightedMatEnd_mul_apply (R : Type*) [CommRing R] (m : ℕ)
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0)
    (x : WeightedModularSymbol R m) :
    weightedMatEnd R m M₁ h₁ (weightedMatEnd R m M₂ h₂ x) =
      weightedMatEnd R m (M₁ * M₂) (by rw [Matrix.det_mul]; exact mul_ne_zero h₁ h₂) x :=
  (LinearMap.congr_fun (weightedMatEnd_mul R m M₁ M₂ h₁ h₂) x).symm
/-- Composition law for `weightedCuspMatEnd`. -/
theorem weightedCuspMatEnd_mul (R : Type*) [CommRing R] (m : ℕ)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0) :
    weightedCuspMatEnd R m (M₁ * M₂) (by rw [Matrix.det_mul]; exact mul_ne_zero h₁ h₂) =
      weightedCuspMatEnd R m M₁ h₁ ∘ₗ weightedCuspMatEnd R m M₂ h₂ :=
  TensorProduct.AlgebraTensorModule.ext fun P d ↦ by
    simp only [LinearMap.comp_apply, weightedCuspMatEnd_tmul, matIntCast_mul, symPowTwoMatEnd_mul]
    rw [gl2IntMatrixToGL_mul M₁ M₂ h₁ h₂]
    congr 1; rw [← AddMonoidHom.comp_apply, ← FreeAbelianGroup.map_comp]
    congr 1; ext c; simp [mul_smul]
/-- Pointwise composition law for `weightedCuspMatEnd`. -/
theorem weightedCuspMatEnd_mul_apply (R : Type*) [CommRing R] (m : ℕ)
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ} (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0)
    (d : WeightedCuspDivisor R m) :
    weightedCuspMatEnd R m M₁ h₁ (weightedCuspMatEnd R m M₂ h₂ d) =
      weightedCuspMatEnd R m (M₁ * M₂) (by rw [Matrix.det_mul]; exact mul_ne_zero h₁ h₂) d :=
  (LinearMap.congr_fun (weightedCuspMatEnd_mul R m M₁ M₂ h₁ h₂) d).symm
/-- Diagonal $R$-linear action of `g : SL(2, ℤ)` on `WeightedModularSymbol R m`. -/
@[expose] def weightedSL2End (R : Type*) [CommRing R] (m : ℕ) (g : SL(2, ℤ)) :
    Module.End R (WeightedModularSymbol R m) :=
  weightedMatEnd R m (g : Matrix (Fin 2) (Fin 2) ℤ) (by rw [g.prop]; exact one_ne_zero)
/-- Diagonal $R$-linear action of `g : SL(2, ℤ)` on `WeightedCuspDivisor R m`. -/
@[expose] def weightedCuspSL2End (R : Type*) [CommRing R] (m : ℕ) (g : SL(2, ℤ)) :
    Module.End R (WeightedCuspDivisor R m) :=
  weightedCuspMatEnd R m (g : Matrix (Fin 2) (Fin 2) ℤ) (by rw [g.prop]; exact one_ne_zero)
theorem weightedSL2End_mul (R : Type*) [CommRing R] (m : ℕ) (g₁ g₂ : SL(2, ℤ)) :
    weightedSL2End R m (g₁ * g₂) = weightedSL2End R m g₁ ∘ₗ weightedSL2End R m g₂ :=
  (weightedMatEnd_congr (Matrix.SpecialLinearGroup.coe_mul g₁ g₂) _ _).trans
    (weightedMatEnd_mul R m g₁.1 g₂.1 _ _)
theorem weightedSL2End_mul_apply (R : Type*) [CommRing R] (m : ℕ) (g₁ g₂ : SL(2, ℤ))
    (x : WeightedModularSymbol R m) :
    weightedSL2End R m g₁ (weightedSL2End R m g₂ x) = weightedSL2End R m (g₁ * g₂) x :=
  (LinearMap.congr_fun (weightedSL2End_mul R m g₁ g₂) x).symm
@[simp]
theorem weightedSL2End_one (R : Type*) [CommRing R] (m : ℕ) :
    weightedSL2End R m 1 = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.ext fun P x ↦ by
    rw [weightedSL2End, weightedMatEnd_tmul, gl2IntMatrixToGL_eq_mapGL 1, map_one, one_smul]
    simp only [Matrix.SpecialLinearGroup.coe_one, matIntCast_one, symPowTwoMatEnd_one,
      LinearMap.id_apply]
/-- Universal higher-weight boundary homomorphism
$\partial : \mathrm{Sym}^m(R^2) \otimes \mathcal{M}_2 \to \mathrm{Sym}^m(R^2) \otimes
\mathrm{Div}(\mathbb{P}^1(\mathbb{Q}))$. -/
@[expose] def weightedBoundaryUniversal (R : Type*) [CommRing R] (m : ℕ) :
    WeightedModularSymbol R m →ₗ[R] WeightedCuspDivisor R m :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id boundaryUniversal.toIntLinearMap
@[simp]
theorem weightedBoundaryUniversal_tmul (R : Type*) [CommRing R] (m : ℕ)
    (P : SymPowTwo R m) (x : ModularSymbol) :
    weightedBoundaryUniversal R m (P ⊗ₜ[ℤ] x) = P ⊗ₜ[ℤ] boundaryUniversal x :=
  rfl
/-- Matrix equivariance of `weightedBoundaryUniversal`: $\partial(M \cdot z) = M \cdot \partial z$.
-/
theorem weightedBoundaryUniversal_comp_matEnd (R : Type*) [CommRing R] (m : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) :
    weightedBoundaryUniversal R m ∘ₗ weightedMatEnd R m M hdet =
      weightedCuspMatEnd R m M hdet ∘ₗ weightedBoundaryUniversal R m :=
  TensorProduct.AlgebraTensorModule.ext fun P x ↦ by
    simp only [LinearMap.comp_apply, weightedMatEnd_tmul, weightedBoundaryUniversal_tmul,
      weightedCuspMatEnd_tmul, boundaryUniversal_gl2_smul]
/-- Coinvariant relation submodule generated by `{g • x - x | g ∈ Γ}` inside
`WeightedModularSymbol R m`. -/
@[expose] def weightedCoinvSubmodule (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (WeightedModularSymbol R m) :=
  Submodule.span R {z | ∃ g ∈ Γ, ∃ x, z = weightedSL2End R m g x - x}
/-- Coinvariant relation submodule for higher-weight cusp divisors. -/
@[expose] def weightedCuspCoinvSubmodule (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (WeightedCuspDivisor R m) :=
  Submodule.span R {z | ∃ g ∈ Γ, ∃ d, z = weightedCuspSL2End R m g d - d}
/-- **Level-`Γ` weight-$k$ ($m = k - 2$) modular symbol module**
$\mathcal{M}_k(\Gamma, R) = (\mathrm{Sym}^m(R^2) \otimes_{\mathbb{Z}} \mathcal{M}_2)_\Gamma$. -/
abbrev WeightedModularSymbolQuot (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ) :
    Type _ :=
  WeightedModularSymbol R m ⧸ weightedCoinvSubmodule Γ R m
/-- Level-`Γ` weight-$k$ cusp divisor coinvariant module. -/
abbrev WeightedCuspDivisorQuot (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ) :
    Type _ :=
  WeightedCuspDivisor R m ⧸ weightedCuspCoinvSubmodule Γ R m
/-- Canonical quotient map onto `WeightedModularSymbolQuot Γ R m`. -/
@[expose] def toWeightedModSymQuot (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ) :
    WeightedModularSymbol R m →ₗ[R] WeightedModularSymbolQuot Γ R m :=
  Submodule.mkQ (weightedCoinvSubmodule Γ R m)
/-- Canonical elementary weight-$k$ modular symbol `[P ⊗ {α, β}]_Γ`. -/
@[expose] def weightedModSymQuot (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ)
    (P : SymPowTwo R m) (α β : Cusp) : WeightedModularSymbolQuot Γ R m :=
  toWeightedModSymQuot Γ R m (P ⊗ₜ[ℤ] modSym α β)
/-- `Γ`-invariance of `toWeightedModSymQuot`. -/
theorem toWeightedModSymQuot_sl2End (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ)
    {g : SL(2, ℤ)} (hg : g ∈ Γ) (x : WeightedModularSymbol R m) :
    toWeightedModSymQuot Γ R m (weightedSL2End R m g x) = toWeightedModSymQuot Γ R m x := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨g, hg, x, rfl⟩)
/-- Universal lifting property on `WeightedModularSymbolQuot Γ R m`. -/
@[expose] def WeightedModularSymbolQuot.lift {Γ : Subgroup SL(2, ℤ)} {R : Type*} [CommRing R]
    {m : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (φ : WeightedModularSymbol R m →ₗ[R] M)
    (hΓ : ∀ g ∈ Γ, ∀ x, φ (weightedSL2End R m g x) = φ x) :
    WeightedModularSymbolQuot Γ R m →ₗ[R] M :=
  Submodule.liftQ (weightedCoinvSubmodule Γ R m) φ <| by
    rw [weightedCoinvSubmodule, Submodule.span_le]
    rintro z ⟨g, hg, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΓ g hg x, sub_self]
@[simp]
theorem WeightedModularSymbolQuot.lift_toWeightedModSymQuot {Γ : Subgroup SL(2, ℤ)}
    {R : Type*} [CommRing R] {m : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (φ : WeightedModularSymbol R m →ₗ[R] M)
    (hΓ : ∀ g ∈ Γ, ∀ x, φ (weightedSL2End R m g x) = φ x)
    (x : WeightedModularSymbol R m) :
    WeightedModularSymbolQuot.lift φ hΓ (toWeightedModSymQuot Γ R m x) = φ x :=
  rfl
private def cuspQuotLift {Γ : Subgroup SL(2, ℤ)} {R : Type*} [CommRing R] {m : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M]
    (φ : WeightedCuspDivisor R m →ₗ[R] M)
    (hΓ : ∀ g ∈ Γ, ∀ d, φ (weightedCuspSL2End R m g d) = φ d) :
    WeightedCuspDivisorQuot Γ R m →ₗ[R] M :=
  Submodule.liftQ (weightedCuspCoinvSubmodule Γ R m) φ <| by
    unfold weightedCuspCoinvSubmodule
    rw [Submodule.span_le]
    rintro z ⟨g, hg, d, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΓ g hg d, sub_self]
private theorem cuspQuot_sl2End (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ)
    {g : SL(2, ℤ)} (hg : g ∈ Γ) (d : WeightedCuspDivisor R m) :
    Submodule.mkQ (weightedCuspCoinvSubmodule Γ R m) (weightedCuspSL2End R m g d) =
      Submodule.mkQ (weightedCuspCoinvSubmodule Γ R m) d := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨g, hg, d, rfl⟩)
/-- **Weight-`2` Bridge to `ModularSymbolManin`**: at `m = 0` ($k = 2$) over `ℤ`,
`WeightedModularSymbolQuot Γ ℤ 0` is canonically isomorphic to `ModularSymbolQuot Γ`. -/
@[expose] def weightedModSymQuotZeroEquiv (Γ : Subgroup SL(2, ℤ)) :
    WeightedModularSymbolQuot Γ ℤ 0 ≃+ ModularSymbolQuot Γ := by
  let e0 : SymPowTwo ℤ 0 ≃ₗ[ℤ] ℤ :=
    (symPowTwoEquivFun ℤ 0).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  let eTensor : WeightedModularSymbol ℤ 0 ≃ₗ[ℤ] ModularSymbol :=
    (LinearEquiv.rTensor ModularSymbol e0).trans (TensorProduct.lid ℤ ModularSymbol)
  have heSL2 : ∀ (g : SL(2, ℤ)) (z : WeightedModularSymbol ℤ 0),
      eTensor (weightedSL2End ℤ 0 g z) = g • eTensor z := by
    intro g
    have hmap : eTensor.toLinearMap ∘ₗ weightedSL2End ℤ 0 g =
        (sl2End g).toIntLinearMap ∘ₗ eTensor.toLinearMap :=
      TensorProduct.AlgebraTensorModule.ext fun P x ↦ by
        have hP : symPowTwoSL2Action ℤ 0 g P = P := by
          have hmem : P ∈ symPowTwoGamma1Invariants 1 ℤ 0 :=
            (symPowTwo_zero_gamma1_invariants_eq_top 1 ℤ).symm ▸ Submodule.mem_top
          exact hmem g (by rw [Gamma1_mem]; refine ⟨?_, ?_, ?_⟩ <;> exact Subsingleton.elim _ _)
        have hact : symPowTwoMatEnd (matIntCast ℤ (g : Matrix (Fin 2) (Fin 2) ℤ)) P = P := hP
        change eTensor (weightedSL2End ℤ 0 g (P ⊗ₜ[ℤ] x)) = g • eTensor (P ⊗ₜ[ℤ] x)
        rw [weightedSL2End, weightedMatEnd_tmul, hact, gl2IntMatrixToGL_eq_mapGL g]
        change e0 P • (mapGL ℚ g • x) = g • (e0 P • x)
        rw [← smul_comm]; rfl
    exact fun z ↦ LinearMap.congr_fun hmap z
  let toFun : WeightedModularSymbolQuot Γ ℤ 0 →ₗ[ℤ] ModularSymbolQuot Γ :=
    WeightedModularSymbolQuot.lift
      ((toModularSymbolQuot Γ).toIntLinearMap.comp eTensor.toLinearMap)
      fun g hg z ↦ by
        change toModularSymbolQuot Γ (eTensor (weightedSL2End ℤ 0 g z)) =
          toModularSymbolQuot Γ (eTensor z)
        rw [heSL2 g z]; exact toModularSymbolQuot_smul Γ hg (eTensor z)
  let invFun : ModularSymbolQuot Γ →+ WeightedModularSymbolQuot Γ ℤ 0 :=
    ModularSymbolQuot.lift
      ((toWeightedModSymQuot Γ ℤ 0).toAddMonoidHom.comp eTensor.symm.toLinearMap.toAddMonoidHom)
      fun g hg x ↦ by
        change toWeightedModSymQuot Γ ℤ 0 (eTensor.symm (g • x)) =
          toWeightedModSymQuot Γ ℤ 0 (eTensor.symm x)
        have hsym : eTensor.symm (g • x) = weightedSL2End ℤ 0 g (eTensor.symm x) := by
          apply eTensor.injective
          rw [eTensor.apply_symm_apply, heSL2 g, eTensor.apply_symm_apply]
        rw [hsym]; exact toWeightedModSymQuot_sl2End Γ ℤ 0 hg _
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | _ z =>
          change invFun (toModularSymbolQuot Γ (eTensor z)) = toWeightedModSymQuot Γ ℤ 0 z
          change toWeightedModSymQuot Γ ℤ 0 (eTensor.symm (eTensor z)) =
            toWeightedModSymQuot Γ ℤ 0 z
          rw [eTensor.symm_apply_apply]
      right_inv := fun q ↦ by
        have hcomp : toFun.toAddMonoidHom.comp invFun = AddMonoidHom.id (ModularSymbolQuot Γ) := by
          apply ModularSymbolQuot.hom_ext; intro α β
          change toFun (toWeightedModSymQuot Γ ℤ 0 (eTensor.symm (modSym α β))) = modSymQuot Γ α β
          change toModularSymbolQuot Γ (eTensor (eTensor.symm (modSym α β))) = modSymQuot Γ α β
          rw [eTensor.apply_symm_apply]; rfl
        exact congrArg (fun f : ModularSymbolQuot Γ →+ _ ↦ f q) hcomp
      map_add' := toFun.map_add }
/-- Level-`Γ` higher-weight boundary map
$\partial_{\Gamma, m} : \mathcal{M}_k(\Gamma, R) \to \mathrm{Div}_k(\Gamma, R)$. -/
@[expose] def weightedBoundaryMap (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ) :
    WeightedModularSymbolQuot Γ R m →ₗ[R] WeightedCuspDivisorQuot Γ R m :=
  WeightedModularSymbolQuot.lift
    ((Submodule.mkQ (weightedCuspCoinvSubmodule Γ R m)).comp (weightedBoundaryUniversal R m))
    fun g hg x ↦ by
      have hcomm := LinearMap.congr_fun
        (weightedBoundaryUniversal_comp_matEnd R m g.1 (by rw [g.prop]; exact one_ne_zero)) x
      change Submodule.mkQ _ (weightedBoundaryUniversal R m (weightedSL2End R m g x)) = _
      rw [weightedSL2End]
      change Submodule.mkQ _ ((weightedBoundaryUniversal R m ∘ₗ weightedMatEnd R m g.1 _) x) = _
      rw [hcomm]
      exact cuspQuot_sl2End Γ R m hg (weightedBoundaryUniversal R m x)
@[simp]
theorem weightedBoundaryMap_toWeightedModSymQuot (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R]
    (m : ℕ) (z : WeightedModularSymbol R m) :
    weightedBoundaryMap Γ R m (toWeightedModSymQuot Γ R m z) =
      Submodule.mkQ (weightedCuspCoinvSubmodule Γ R m) (weightedBoundaryUniversal R m z) :=
  rfl
/-- **Parabolic Cohomology / Cuspidal Higher-Weight Modular Symbols**
$H^1_{\mathrm{par}}(\Gamma, \mathrm{Sym}^{k-2}(R^2)) = \ker(\partial_{\Gamma, k-2})$. -/
@[expose] def parabolicModularSymbols (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (WeightedModularSymbolQuot Γ R m) :=
  LinearMap.ker (weightedBoundaryMap Γ R m)
/-- Membership criterion for parabolic modular symbols. -/
theorem mem_parabolicModularSymbols_iff (Γ : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] (m : ℕ)
    {x : WeightedModularSymbolQuot Γ R m} :
    x ∈ parabolicModularSymbols Γ R m ↔ weightedBoundaryMap Γ R m x = 0 :=
  Iff.rfl
/-- Inclusion of congruence subgroups $\Gamma_1(L) \le \Gamma_1(N)$ whenever $N \mid L$. -/
theorem gamma1_le_of_dvd {N L : ℕ} (hNL : N ∣ L) : Gamma1 L ≤ Gamma1 N := by
  intro g hg
  rw [Gamma1_mem] at hg ⊢
  obtain ⟨h00, h11, h10⟩ := hg
  have hcast : ∀ a : ℤ, (a : ZMod L) = 0 → (a : ZMod N) = 0 := fun a ha ↦ by
    have h := congrArg (ZMod.castHom hNL (ZMod N)) ha
    simpa [map_intCast] using h
  have hcast1 : ∀ a : ℤ, (a : ZMod L) = 1 → (a : ZMod N) = 1 := fun a ha ↦ by
    have h := congrArg (ZMod.castHom hNL (ZMod N)) ha
    simpa [map_intCast, map_one] using h
  exact ⟨hcast1 _ h00, hcast1 _ h11, hcast _ h10⟩
/-- Degeneracy projection $\mathcal{M}_k(\Gamma_1(L), R) \to \mathcal{M}_k(\Gamma_1(N), R)$
for $N \mid L$. -/
@[expose] def weightedModSymDegeneracy {N L : ℕ} (hNL : N ∣ L) (R : Type*) [CommRing R] (m : ℕ) :
    WeightedModularSymbolQuot (Gamma1 L) R m →ₗ[R] WeightedModularSymbolQuot (Gamma1 N) R m :=
  WeightedModularSymbolQuot.lift (toWeightedModSymQuot (Gamma1 N) R m)
    fun _ hg x ↦ toWeightedModSymQuot_sl2End (Gamma1 N) R m (gamma1_le_of_dvd hNL hg) x
/-- Degeneracy projection preserves parabolic modular symbols. -/
theorem weightedModSymDegeneracy_mem_parabolic {N L : ℕ} (hNL : N ∣ L) (R : Type*) [CommRing R]
    (m : ℕ) {x : WeightedModularSymbolQuot (Gamma1 L) R m}
    (hx : x ∈ parabolicModularSymbols (Gamma1 L) R m) :
    weightedModSymDegeneracy hNL R m x ∈ parabolicModularSymbols (Gamma1 N) R m := by
  let cuspDeg : WeightedCuspDivisorQuot (Gamma1 L) R m →ₗ[R]
      WeightedCuspDivisorQuot (Gamma1 N) R m :=
    cuspQuotLift (Submodule.mkQ (weightedCuspCoinvSubmodule (Gamma1 N) R m))
      fun _ hg d ↦ cuspQuot_sl2End (Gamma1 N) R m (gamma1_le_of_dvd hNL hg) d
  have hcomm : weightedBoundaryMap (Gamma1 N) R m ∘ₗ weightedModSymDegeneracy hNL R m =
      cuspDeg ∘ₗ weightedBoundaryMap (Gamma1 L) R m := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with | _ z => rfl
  rw [mem_parabolicModularSymbols_iff] at hx ⊢
  rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hx, map_zero]

end WeightedModularSymbols

/-! ### 2. $\Gamma_1(L)$ Star Involution, Diamond Operators, and Hecke Operators $T_p$ -/

section Gamma1HeckeAndDiamond

private theorem matIota_eq : matIota = !![(-1 : ℤ), 0; 0, 1] := rfl
private theorem matIota_det_ne_zero : matIota.det ≠ 0 := by
  rw [det_matIota]; decide
/-- Conjugation by the star involution `matIota = !![-1, 0; 0, 1]` preserves `Gamma1 L`. -/
theorem starGL_conj_gamma1 (L : ℕ) {g : SL(2, ℤ)} (hg : g ∈ Gamma1 L) :
    ∃ g' ∈ Gamma1 L,
      matIota * (g : Matrix (Fin 2) (Fin 2) ℤ) = (g' : Matrix (Fin 2) (Fin 2) ℤ) * matIota := by
  let g' : SL(2, ℤ) := ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have hdet := g.prop; rw [Matrix.det_fin_two] at hdet ⊢; simp [Matrix.of_apply]; linarith⟩
  have hg' : g' ∈ Gamma1 L := by
    rw [Gamma1_mem] at hg ⊢; obtain ⟨h00, h11, h10⟩ := hg
    refine ⟨by simpa [g'] using h00, by simpa [g'] using h11, ?_⟩
    change ((-g 1 0 : ℤ) : ZMod L) = 0; rw [Int.cast_neg, h10, neg_zero]
  refine ⟨g', hg', ?_⟩
  rw [matIota_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [g', Matrix.mul_apply, Fin.sum_univ_two]
/-- Higher-weight star involution $\iota$ on `WeightedModularSymbolQuot (Gamma1 L) R m`. -/
@[expose] def weightedStarInv (L : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    Module.End R (WeightedModularSymbolQuot (Gamma1 L) R m) :=
  WeightedModularSymbolQuot.lift
    ((toWeightedModSymQuot (Gamma1 L) R m).comp
      (weightedMatEnd R m matIota (by rw [det_matIota]; decide)))
    fun g hg x ↦ by
      obtain ⟨g', hg', hconj⟩ := starGL_conj_gamma1 L hg
      simp only [LinearMap.comp_apply]
      have heq : weightedMatEnd R m matIota (by rw [det_matIota]; decide)
            (weightedSL2End R m g x) =
          weightedSL2End R m g'
            (weightedMatEnd R m matIota (by rw [det_matIota]; decide) x) := by
        rw [weightedSL2End, weightedSL2End, weightedMatEnd_mul_apply, weightedMatEnd_mul_apply]
        exact LinearMap.congr_fun (weightedMatEnd_congr hconj _ _) x
      rw [heq]; exact toWeightedModSymQuot_sl2End (Gamma1 L) R m hg' _
/-- Exact involutivity $\iota^2 = \mathrm{id}$ of `weightedStarInv`. -/
@[simp]
theorem weightedStarInv_comp_self (L : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    weightedStarInv L R m ∘ₗ weightedStarInv L R m = LinearMap.id := by
  apply LinearMap.ext; intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    change toWeightedModSymQuot (Gamma1 L) R m
      (weightedMatEnd R m matIota (by rw [det_matIota]; decide)
        (weightedMatEnd R m matIota (by rw [det_matIota]; decide) z)) =
      toWeightedModSymQuot (Gamma1 L) R m z
    rw [weightedMatEnd_mul_apply,
      weightedMatEnd_congr matIota_sq _ (by rw [Matrix.det_one]; exact one_ne_zero)]
    change toWeightedModSymQuot (Gamma1 L) R m (weightedSL2End R m 1 z) = _
    rw [weightedSL2End_one, LinearMap.id_apply]
/-- `weightedStarInv` preserves the parabolic modular symbol subspace. -/
theorem weightedStarInv_mem_parabolic (L : ℕ) (R : Type*) [CommRing R] (m : ℕ)
    {x : WeightedModularSymbolQuot (Gamma1 L) R m}
    (hx : x ∈ parabolicModularSymbols (Gamma1 L) R m) :
    weightedStarInv L R m x ∈ parabolicModularSymbols (Gamma1 L) R m := by
  let cuspStar : Module.End R (WeightedCuspDivisorQuot (Gamma1 L) R m) :=
    cuspQuotLift ((Submodule.mkQ _).comp (weightedCuspMatEnd R m matIota matIota_det_ne_zero))
      fun g hg d ↦ by
        obtain ⟨g', hg', hconj⟩ := starGL_conj_gamma1 L hg
        simp only [LinearMap.comp_apply]
        have heq : weightedCuspMatEnd R m matIota matIota_det_ne_zero
              (weightedCuspSL2End R m g d) =
            weightedCuspSL2End R m g' (weightedCuspMatEnd R m matIota matIota_det_ne_zero d) := by
          rw [weightedCuspSL2End, weightedCuspSL2End, weightedCuspMatEnd_mul_apply,
            weightedCuspMatEnd_mul_apply]
          exact LinearMap.congr_fun (weightedCuspMatEnd_congr hconj _ _) d
        rw [heq]; exact cuspQuot_sl2End (Gamma1 L) R m hg' _
  have hcomm : weightedBoundaryMap (Gamma1 L) R m ∘ₗ weightedStarInv L R m =
      cuspStar ∘ₗ weightedBoundaryMap (Gamma1 L) R m := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      change Submodule.mkQ _
        ((weightedBoundaryUniversal R m ∘ₗ weightedMatEnd R m matIota _) z) =
        Submodule.mkQ _
          (weightedCuspMatEnd R m matIota _ (weightedBoundaryUniversal R m z))
      rw [weightedBoundaryUniversal_comp_matEnd]; rfl
  rw [mem_parabolicModularSymbols_iff] at hx ⊢
  rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hx, map_zero]
/-- Plus-eigenspace $H^1_{\mathrm{par}}(\Gamma_1(L), \mathrm{Sym}^m(R^2))^+$ under $\iota$. -/
@[expose] def parabolicPlusSubmodule (L : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (parabolicModularSymbols (Gamma1 L) R m) where
  carrier := {x | weightedStarInv L R m x.1 = x.1}
  add_mem' {x y} hx hy := by
    change weightedStarInv L R m (x.1 + y.1) = x.1 + y.1
    rw [map_add, hx, hy]
  zero_mem' := map_zero _
  smul_mem' r {x} hx := by
    change weightedStarInv L R m (r • x.1) = r • x.1
    rw [map_smul, hx]
/-- Minus-eigenspace $H^1_{\mathrm{par}}(\Gamma_1(L), \mathrm{Sym}^m(R^2))^-$ under $\iota$. -/
@[expose] def parabolicMinusSubmodule (L : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    Submodule R (parabolicModularSymbols (Gamma1 L) R m) where
  carrier := {x | weightedStarInv L R m x.1 = -x.1}
  add_mem' {x y} hx hy := by
    change weightedStarInv L R m (x.1 + y.1) = -(x.1 + y.1)
    rw [map_add, hx, hy, neg_add]
  zero_mem' := by change weightedStarInv L R m 0 = -0; simp
  smul_mem' r {x} hx := by
    change weightedStarInv L R m (r • x.1) = -(r • x.1)
    rw [map_smul, hx, smul_neg]
/-- **Star-Involution Splitting**: whenever `2` is invertible in `R`, parabolic cohomology splits
as the internal direct sum $H^1_{\mathrm{par}} = H^1_{\mathrm{par}}^+ \oplus H^1_{\mathrm{par}}^-$.
-/
theorem isCompl_parabolic_plus_minus (L : ℕ) (R : Type*) [CommRing R] (m : ℕ)
    (h2 : IsUnit (2 : R)) :
    IsCompl (parabolicPlusSubmodule L R m) (parabolicMinusSubmodule L R m) := by
  let u : R := ((h2.unit⁻¹ : Rˣ) : R)
  have hu2 : u * (2 : R) = 1 := by
    change ((h2.unit⁻¹ : Rˣ) : R) * (h2.unit : R) = 1
    exact Units.inv_mul h2.unit
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]; intro x ⟨hxP, hxM⟩
    rw [Submodule.mem_bot]; apply Subtype.ext
    have htwo : (2 : R) • x.1 = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hxP.symm.trans hxM)
    have hmul := congrArg (fun y ↦ u • y) htwo
    simpa [smul_smul, hu2] using hmul
  · rw [eq_top_iff]; intro x _
    let xP : parabolicModularSymbols (Gamma1 L) R m :=
      ⟨u • (x.1 + weightedStarInv L R m x.1),
        Submodule.smul_mem _ _ (Submodule.add_mem _ x.2 (weightedStarInv_mem_parabolic L R m x.2))⟩
    let xM : parabolicModularSymbols (Gamma1 L) R m :=
      ⟨u • (x.1 - weightedStarInv L R m x.1),
        Submodule.smul_mem _ _ (Submodule.sub_mem _ x.2 (weightedStarInv_mem_parabolic L R m x.2))⟩
    have hxP : xP ∈ parabolicPlusSubmodule L R m := by
      change weightedStarInv L R m (u • (x.1 + weightedStarInv L R m x.1)) =
        u • (x.1 + weightedStarInv L R m x.1)
      rw [map_smul, map_add, ← LinearMap.comp_apply, weightedStarInv_comp_self, LinearMap.id_apply,
        add_comm]
    have hxM : xM ∈ parabolicMinusSubmodule L R m := by
      change weightedStarInv L R m (u • (x.1 - weightedStarInv L R m x.1)) =
        -(u • (x.1 - weightedStarInv L R m x.1))
      rw [map_smul, map_sub, ← LinearMap.comp_apply, weightedStarInv_comp_self, LinearMap.id_apply,
        ← smul_neg, neg_sub]
    have hsum : x = xP + xM := by
      apply Subtype.ext
      change x.1 = u • (x.1 + weightedStarInv L R m x.1) + u • (x.1 - weightedStarInv L R m x.1)
      rw [← smul_add, add_add_sub_cancel, ← two_smul R x.1, smul_smul, hu2, one_smul]
    rw [hsum]; exact Submodule.add_mem_sup hxP hxM
/-- Normality of `Gamma1 L` inside `Gamma0 L`: `σ * g * σ⁻¹ ∈ Gamma1 L` for `σ ∈ Gamma0 L`,
`g ∈ Gamma1 L`. -/
theorem gamma0_conj_gamma1 (L : ℕ) {σ g : SL(2, ℤ)} (hσ : σ ∈ Gamma0 L) (hg : g ∈ Gamma1 L) :
    σ * g * σ⁻¹ ∈ Gamma1 L := by
  rw [Gamma0_mem] at hσ; rw [Gamma1_mem] at hg ⊢; obtain ⟨hg00, hg11, hg10⟩ := hg
  have hσdet : (σ 0 0 : ZMod L) * (σ 1 1 : ZMod L) = 1 := by
    have hd := congrArg (Int.castRingHom (ZMod L)) σ.prop
    rw [Matrix.det_fin_two] at hd; simpa [hσ] using hd
  have hinv : ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![σ 1 1, -σ 0 1; -σ 1 0, σ 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hσmod : (Int.castRingHom (ZMod L)).mapMatrix σ.1 =
      !![(σ 0 0 : ZMod L), (σ 0 1 : ZMod L); 0, (σ 1 1 : ZMod L)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hσ]
  have hgmod : (Int.castRingHom (ZMod L)).mapMatrix g.1 = !![1, (g 0 1 : ZMod L); 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg00, hg10, hg11]
  have hσinvmod : (Int.castRingHom (ZMod L)).mapMatrix
      ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(σ 1 1 : ZMod L), -(σ 0 1 : ZMod L); 0, (σ 0 0 : ZMod L)] := by
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [hσ]
  have hentry : ∀ r s : Fin 2, ((σ * g * σ⁻¹ : SL(2, ℤ)) r s : ZMod L) =
      (((Int.castRingHom (ZMod L)).mapMatrix σ.1) *
        ((Int.castRingHom (ZMod L)).mapMatrix g.1) *
        ((Int.castRingHom (ZMod L)).mapMatrix
          ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))) r s := by
    intro r s
    have hm : (Int.castRingHom (ZMod L)).mapMatrix
          ((σ * g * σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        ((Int.castRingHom (ZMod L)).mapMatrix σ.1) *
        ((Int.castRingHom (ZMod L)).mapMatrix g.1) *
        ((Int.castRingHom (ZMod L)).mapMatrix
          ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, map_mul, map_mul]
    exact congrFun (congrFun hm r) s
  refine ⟨?_, ?_, ?_⟩
  · rw [hentry 0 0, hσmod, hgmod, hσinvmod]; simp [Matrix.mul_apply, Fin.sum_univ_two, hσdet]
  · rw [hentry 1 1, hσmod, hgmod, hσinvmod]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, hσdet]
  · rw [hentry 1 0, hσmod, hgmod, hσinvmod]; simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Diamond operator $\langle \sigma \rangle$ for `σ ∈ Gamma0 L` on higher-weight modular symbols
`WeightedModularSymbolQuot (Gamma1 L) R m`. -/
@[expose] def weightedDiamondOp (L : ℕ) (R : Type*) [CommRing R] (m : ℕ)
    (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma0 L) :
    Module.End R (WeightedModularSymbolQuot (Gamma1 L) R m) :=
  WeightedModularSymbolQuot.lift
    ((toWeightedModSymQuot (Gamma1 L) R m).comp (weightedSL2End R m σ))
    fun g hg x ↦ by
      simp only [LinearMap.comp_apply]
      have hconj : σ * g = (σ * g * σ⁻¹) * σ := by group
      rw [weightedSL2End_mul_apply, hconj, ← weightedSL2End_mul_apply]
      exact toWeightedModSymQuot_sl2End (Gamma1 L) R m (gamma0_conj_gamma1 L hσ hg) _
/-- Diamond operator depends only on the lower-right residue `(σ 1 1 : ZMod L)` (hence defines
an action of $(\mathbb{Z}/L\mathbb{Z})^\times$). -/
theorem weightedDiamondOp_eq_of_mod_eq (L : ℕ) (R : Type*) [CommRing R] (m : ℕ)
    {σ₁ σ₂ : SL(2, ℤ)} (h₁ : σ₁ ∈ Gamma0 L) (h₂ : σ₂ ∈ Gamma0 L)
    (hmod : (σ₁ 1 1 : ZMod L) = (σ₂ 1 1 : ZMod L)) :
    weightedDiamondOp L R m σ₁ h₁ = weightedDiamondOp L R m σ₂ h₂ := by
  have hmem : σ₁ * σ₂⁻¹ ∈ Gamma1 L := by
    rw [Gamma0_mem] at h₁ h₂; rw [Gamma1_mem]
    have hdet₂ : (σ₂ 0 0 : ZMod L) * (σ₂ 1 1 : ZMod L) = 1 := by
      have hd := congrArg (Int.castRingHom (ZMod L)) σ₂.prop
      rw [Matrix.det_fin_two] at hd; simpa [h₂] using hd
    have hdet₁ : (σ₁ 0 0 : ZMod L) * (σ₁ 1 1 : ZMod L) = 1 := by
      have hd := congrArg (Int.castRingHom (ZMod L)) σ₁.prop
      rw [Matrix.det_fin_two] at hd; simpa [h₁] using hd
    have hinv : ((σ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![σ₂ 1 1, -σ₂ 0 1; -σ₂ 1 0, σ₂ 0 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    refine ⟨?_, ?_, ?_⟩
    · change (((σ₁.1 * ((σ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod L) = 1
      rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]; simp [h₂, ← hmod, hdet₁]
    · change (((σ₁.1 * ((σ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : ZMod L) = 1
      rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]; simp [h₁, hmod, mul_comm, hdet₂]
    · change (((σ₁.1 * ((σ₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℤ) : ZMod L) = 0
      rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]; simp [h₁, h₂]
  apply LinearMap.ext; intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    change toWeightedModSymQuot (Gamma1 L) R m (weightedSL2End R m σ₁ x) =
      toWeightedModSymQuot (Gamma1 L) R m (weightedSL2End R m σ₂ x)
    have hfac : σ₁ = (σ₁ * σ₂⁻¹) * σ₂ := by group
    rw [hfac, weightedSL2End_mul, LinearMap.comp_apply]
    exact toWeightedModSymQuot_sl2End (Gamma1 L) R m hmem _
/-- Explicit lifting matrix $\sigma_p \in \Gamma_0(L)$ with $\sigma_p \equiv
\begin{pmatrix} p^{-1} & * \\ 0 & p \end{pmatrix} \pmod L$ for `Nat.Coprime p L`. -/
@[expose] def gamma1DiamondLift (L p : ℕ) (hcop : Nat.Coprime p L) : SL(2, ℤ) :=
  let hbez : IsCoprime (p : ℤ) (L : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)
  let x := hbez.choose
  let y := hbez.choose_spec.choose
  ⟨!![x, -y; (L : ℤ), (p : ℤ)], by
    have hxy : x * (p : ℤ) + y * (L : ℤ) = 1 := hbez.choose_spec.choose_spec
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith⟩
/-- Standard `p + 1` right-coset matrices for the $\Gamma_1(L)$ Hecke operator $T_p$ ($p \nmid L$):
`heckeCosetMatrix p i` for `i < p`, and `gamma1DiamondLift L p hcop * !![p, 0; 0, 1]` for `i = p`.
-/
@[expose] def gamma1HeckeMat (L p : ℕ) (hcop : Nat.Coprime p L) (i : Fin (p + 1)) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  if i.1 < p then heckeCosetMatrix p i
  else (gamma1DiamondLift L p hcop : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p i
theorem det_gamma1HeckeMat {L p : ℕ} (hcop : Nat.Coprime p L) (i : Fin (p + 1)) :
    (gamma1HeckeMat L p hcop i).det = (p : ℤ) := by
  unfold gamma1HeckeMat
  split_ifs
  · exact det_heckeCosetMatrix p i
  · rw [Matrix.det_mul, (gamma1DiamondLift L p hcop).prop, one_mul, det_heckeCosetMatrix]
private theorem heckeCosetMatrix_eq_ite (p : ℕ) (i : Fin (p + 1)) :
    heckeCosetMatrix p i =
      if i.1 < p then !![1, (i.1 : ℤ); 0, (p : ℤ)] else !![(p : ℤ), 0; 0, 1] :=
  rfl
private theorem gamma1HeckeMat_mod_entries {L p : ℕ} (hcop : Nat.Coprime p L) (i : Fin (p + 1)) :
    ((gamma1HeckeMat L p hcop i 0 0 : ℤ) : ZMod L) = 1 ∧
    ((gamma1HeckeMat L p hcop i 1 0 : ℤ) : ZMod L) = 0 ∧
    ((gamma1HeckeMat L p hcop i 1 1 : ℤ) : ZMod L) = (p : ZMod L) := by
  unfold gamma1HeckeMat
  rw [heckeCosetMatrix_eq_ite]
  split_ifs with hi
  · refine ⟨by simp, by simp, by simp⟩
  · have hbez : IsCoprime (p : ℤ) (L : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop)
    have hxp : (hbez.choose : ZMod L) * (p : ZMod L) = 1 := by
      have h := congrArg (Int.castRingHom (ZMod L)) hbez.choose_spec.choose_spec
      simpa using h
    refine ⟨?_, ?_, ?_⟩
    · simp only [gamma1DiamondLift, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero, Int.cast_mul, Int.cast_natCast]
      exact hxp
    · simp [gamma1DiamondLift, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [gamma1DiamondLift, Matrix.mul_apply, Fin.sum_univ_two]
/-- Unique $\Gamma_1(L)$ right-coset decomposition for every determinant-`p` matrix congruent to
`!![1, *; 0, p] (mod L)`. -/
theorem exists_unique_gamma1_mul_heckeMat {L p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p L)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (p : ℤ))
    (h00 : (M 0 0 : ZMod L) = 1) (h10 : (M 1 0 : ZMod L) = 0)
    (h11 : (M 1 1 : ZMod L) = (p : ZMod L)) :
    ∃! pair : Gamma1 L × Fin (p + 1),
      M = ((pair.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * gamma1HeckeMat L p hcop pair.2 := by
  obtain ⟨⟨g, i⟩, hgi, huniq⟩ := exists_unique_sl2_mul_heckeCosetMatrix hp M hdet
  let g' : SL(2, ℤ) := if i.1 < p then g else g * (gamma1DiamondLift L p hcop)⁻¹
  have hfac : M = (g' : Matrix (Fin 2) (Fin 2) ℤ) * gamma1HeckeMat L p hcop i := by
    dsimp only [g', gamma1HeckeMat]
    split_ifs with hi
    · exact hgi
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ _ (heckeCosetMatrix p i), ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
      exact hgi
  have hg' : g' ∈ Gamma1 L := by
    rw [Gamma1_mem]
    obtain ⟨hm00, hm10, hm11⟩ := gamma1HeckeMat_mod_entries hcop i
    have hM00 := congrArg (Int.castRingHom (ZMod L)) (congrFun (congrFun hfac 0) 0)
    have hM10 := congrArg (Int.castRingHom (ZMod L)) (congrFun (congrFun hfac 1) 0)
    have hM11 := congrArg (Int.castRingHom (ZMod L)) (congrFun (congrFun hfac 1) 1)
    simp only [eq_intCast, h00, h10, h11, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add,
      Int.cast_mul, hm00, hm10, hm11, mul_one, mul_zero, add_zero] at hM00 hM10 hM11
    have hg10 : (g' 1 0 : ZMod L) = 0 := hM10.symm
    have hg00 : (g' 0 0 : ZMod L) = 1 := hM00.symm
    rw [hg10, zero_mul, zero_add] at hM11
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p L).mpr hcop
    have hg11 : (g' 1 1 : ZMod L) = 1 := by
      have hmul := congrArg (· * ((u⁻¹ : (ZMod L)ˣ) : ZMod L)) hM11.symm
      simpa [mul_assoc, ← hu] using hmul
    exact ⟨hg00, hg11, hg10⟩
  refine ⟨(⟨g', hg'⟩, i), hfac, fun ⟨⟨g₁, _⟩, j⟩ h₁ ↦ ?_⟩
  let g₁' : SL(2, ℤ) := if j.1 < p then g₁ else g₁ * gamma1DiamondLift L p hcop
  have h₁' : M = (g₁' : Matrix (Fin 2) (Fin 2) ℤ) * heckeCosetMatrix p j := by
    dsimp only [g₁']
    have h₁m : M = (g₁ : Matrix (Fin 2) (Fin 2) ℤ) * gamma1HeckeMat L p hcop j := h₁
    unfold gamma1HeckeMat at h₁m
    split_ifs with hj
    · simpa [hj] using h₁m
    · simpa [hj, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using h₁m
  rcases Prod.mk.inj (huniq (g₁', j) h₁') with ⟨hg_eq, rfl⟩
  have hg₁_eq : g₁ = g' := by
    dsimp only [g₁', g'] at hg_eq ⊢
    split_ifs at hg_eq ⊢
    · exact hg_eq
    · rw [← hg_eq, mul_inv_cancel_right]
  exact Prod.ext (Subtype.ext hg₁_eq) rfl
/-- **$\Gamma_1(L)$ Hecke Right-Coset Permutation Theorem**: right multiplication by any
`γ ∈ Gamma1 L` permutes the `p + 1` $\Gamma_1(L)$ Hecke right cosets. -/
theorem exists_gamma1_heckeCoset_perm {L p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p L)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 L) :
    ∃ (σ : Equiv.Perm (Fin (p + 1))) (γ' : Fin (p + 1) → SL(2, ℤ)),
      (∀ i, γ' i ∈ Gamma1 L) ∧
      ∀ i, gamma1HeckeMat L p hcop i * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ' i : Matrix (Fin 2) (Fin 2) ℤ) * gamma1HeckeMat L p hcop (σ i) := by
  have hγm := (Gamma1_mem (N := L) (A := γ)).mp hγ
  have hmod : ∀ i : Fin (p + 1),
      ∃! pair : Gamma1 L × Fin (p + 1),
        gamma1HeckeMat L p hcop i * γ.1 =
          ((pair.1 : SL(2, ℤ)) : Matrix _ _ ℤ) * gamma1HeckeMat L p hcop pair.2 := fun i ↦ by
    obtain ⟨hm00, hm10, hm11⟩ := gamma1HeckeMat_mod_entries hcop i
    obtain ⟨hγ00, hγ11, hγ10⟩ := hγm
    refine exists_unique_gamma1_mul_heckeMat hp hcop _
      (by rw [Matrix.det_mul, det_gamma1HeckeMat, γ.prop, mul_one]) ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hm00, hγ00, hγ10]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hm10, hγ00, hγ10]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hm10, hm11, hγ11]
  let f : Fin (p + 1) → Fin (p + 1) := fun i ↦ (hmod i).choose.2
  let γ' : Fin (p + 1) → SL(2, ℤ) := fun i ↦ (hmod i).choose.1.1
  have hγ'_mem : ∀ i, γ' i ∈ Gamma1 L := fun i ↦ (hmod i).choose.1.2
  have hfac : ∀ i, gamma1HeckeMat L p hcop i * γ.1 = (γ' i).1 * gamma1HeckeMat L p hcop (f i) :=
    fun i ↦ (hmod i).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hmul : gamma1HeckeMat L p hcop i₁ =
        ((γ' i₁ * (γ' i₂)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          gamma1HeckeMat L p hcop i₂ := by
      have h1 := congrArg (· * ((γ⁻¹ : SL(2, ℤ)) : Matrix _ _ ℤ)) (hfac i₁)
      have h2 := congrArg (· * ((γ⁻¹ : SL(2, ℤ)) : Matrix _ _ ℤ)) (hfac i₂)
      simp only [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one] at h1 h2
      have h2' : gamma1HeckeMat L p hcop (f i₂) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          (((γ' i₂)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * gamma1HeckeMat L p hcop i₂ := by
        have h := congrArg ((((γ' i₂)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * ·) h2
        rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at h
        exact h.symm
      rw [h1, heq, h2', Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    obtain ⟨hm00, hm10, hm11⟩ := gamma1HeckeMat_mod_entries hcop i₁
    have huniq := exists_unique_gamma1_mul_heckeMat hp hcop (gamma1HeckeMat L p hcop i₁)
      (det_gamma1HeckeMat hcop i₁) hm00 hm10 hm11
    have hmem' : γ' i₁ * (γ' i₂)⁻¹ ∈ Gamma1 L :=
      (Gamma1 L).mul_mem (hγ'_mem i₁) ((Gamma1 L).inv_mem (hγ'_mem i₂))
    have hself : gamma1HeckeMat L p hcop i₁ =
        (((1 : Gamma1 L) : SL(2, ℤ)) : Matrix _ _ ℤ) * gamma1HeckeMat L p hcop i₁ := by
      change gamma1HeckeMat L p hcop i₁ = (1 : Matrix (Fin 2) (Fin 2) ℤ) * _
      rw [Matrix.one_mul]
    have hpair := huniq.unique (y₁ := ((1 : Gamma1 L), i₁)) (y₂ := (⟨_, hmem'⟩, i₂)) hself hmul
    exact congrArg Prod.snd hpair
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), γ', hγ'_mem, hfac⟩
/-- **Higher-Weight Hecke Operator $T_p$ on $\mathcal{M}_k(\Gamma_1(L), R)$** for prime `p ∤ L`.
-/
@[expose] def weightedHeckeOp (L p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p L)
    (R : Type*) [CommRing R] (m : ℕ) :
    Module.End R (WeightedModularSymbolQuot (Gamma1 L) R m) :=
  WeightedModularSymbolQuot.lift
    ((toWeightedModSymQuot (Gamma1 L) R m).comp
      (∑ i : Fin (p + 1), weightedMatEnd R m (gamma1HeckeMat L p hcop i)
        (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero)))
    fun γ hγ x ↦ by
      obtain ⟨σ, γ', hγ', hperm⟩ := exists_gamma1_heckeCoset_perm hp hcop hγ
      simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum]
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      have heq : weightedMatEnd R m (gamma1HeckeMat L p hcop i)
            (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero)
            (weightedSL2End R m γ x) =
          weightedSL2End R m (γ' i)
            (weightedMatEnd R m (gamma1HeckeMat L p hcop (σ i))
              (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero) x) := by
        rw [weightedSL2End, weightedSL2End, weightedMatEnd_mul_apply, weightedMatEnd_mul_apply]
        exact LinearMap.congr_fun (weightedMatEnd_congr (hperm i) _ _) x
      rw [heq]; exact toWeightedModSymQuot_sl2End (Gamma1 L) R m (hγ' i) _
/-- `weightedHeckeOp` preserves the parabolic subspace $H^1_{\mathrm{par}}(\Gamma_1(L),
\mathrm{Sym}^m(R^2))$. -/
theorem weightedHeckeOp_mem_parabolic (L p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p L)
    (R : Type*) [CommRing R] (m : ℕ) {x : WeightedModularSymbolQuot (Gamma1 L) R m}
    (hx : x ∈ parabolicModularSymbols (Gamma1 L) R m) :
    weightedHeckeOp L p hp hcop R m x ∈ parabolicModularSymbols (Gamma1 L) R m := by
  let cuspHecke : Module.End R (WeightedCuspDivisorQuot (Gamma1 L) R m) :=
    cuspQuotLift ((Submodule.mkQ _).comp
      (∑ i : Fin (p + 1), weightedCuspMatEnd R m (gamma1HeckeMat L p hcop i)
        (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero)))
      fun γ hγ d ↦ by
        obtain ⟨σ, γ', hγ', hperm⟩ := exists_gamma1_heckeCoset_perm hp hcop hγ
        simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum]
        refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
        have heq : weightedCuspMatEnd R m (gamma1HeckeMat L p hcop i)
              (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero)
              (weightedCuspSL2End R m γ d) =
            weightedCuspSL2End R m (γ' i)
              (weightedCuspMatEnd R m (gamma1HeckeMat L p hcop (σ i))
                (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero) d) := by
          rw [weightedCuspSL2End, weightedCuspSL2End, weightedCuspMatEnd_mul_apply,
            weightedCuspMatEnd_mul_apply]
          exact LinearMap.congr_fun (weightedCuspMatEnd_congr (hperm i) _ _) d
        rw [heq]; exact cuspQuot_sl2End (Gamma1 L) R m (hγ' i) _
  have hcomm : weightedBoundaryMap (Gamma1 L) R m ∘ₗ weightedHeckeOp L p hp hcop R m =
      cuspHecke ∘ₗ weightedBoundaryMap (Gamma1 L) R m := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      have hL : weightedBoundaryMap (Gamma1 L) R m
          (weightedHeckeOp L p hp hcop R m (toWeightedModSymQuot (Gamma1 L) R m z)) =
          Submodule.mkQ _ (weightedBoundaryUniversal R m
            (∑ i : Fin (p + 1), weightedMatEnd R m (gamma1HeckeMat L p hcop i)
              (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero) z)) := by
        simp [weightedHeckeOp, LinearMap.coe_sum, Finset.sum_apply, map_sum]
      have hR : cuspHecke (weightedBoundaryMap (Gamma1 L) R m
          (toWeightedModSymQuot (Gamma1 L) R m z)) =
          Submodule.mkQ _ (∑ i : Fin (p + 1), weightedCuspMatEnd R m (gamma1HeckeMat L p hcop i)
            (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero)
            (weightedBoundaryUniversal R m z)) := by
        simp [cuspHecke, cuspQuotLift, LinearMap.coe_sum, Finset.sum_apply, map_sum]
      change weightedBoundaryMap (Gamma1 L) R m
          (weightedHeckeOp L p hp hcop R m (toWeightedModSymQuot (Gamma1 L) R m z)) =
        cuspHecke (weightedBoundaryMap (Gamma1 L) R m (toWeightedModSymQuot (Gamma1 L) R m z))
      rw [hL, hR, map_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦
        LinearMap.congr_fun (weightedBoundaryUniversal_comp_matEnd R m _ _) z
  rw [mem_parabolicModularSymbols_iff] at hx ⊢
  rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, hx, map_zero]
/-- **Commutativity $\iota \circ T_p = T_p \circ \iota$ on $\mathcal{M}_k(\Gamma_1(L), R)$**
for all prime `p ∤ L` and all weights `k = m + 2 ≥ 2`. -/
theorem weightedStarInv_comp_weightedHeckeOp (L p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p L)
    (R : Type*) [CommRing R] (m : ℕ) :
    weightedStarInv L R m ∘ₗ weightedHeckeOp L p hp hcop R m =
      weightedHeckeOp L p hp hcop R m ∘ₗ weightedStarInv L R m := by
  have hmod : ∀ i : Fin (p + 1),
      ∃! pair : Gamma1 L × Fin (p + 1),
        matIota * gamma1HeckeMat L p hcop i * matIota =
          ((pair.1 : SL(2, ℤ)) : Matrix _ _ ℤ) * gamma1HeckeMat L p hcop pair.2 := fun i ↦ by
    obtain ⟨hm00, hm10, hm11⟩ := gamma1HeckeMat_mod_entries hcop i
    refine exists_unique_gamma1_mul_heckeMat hp hcop _
      (by rw [Matrix.det_mul, Matrix.det_mul, det_gamma1HeckeMat, det_matIota]; ring) ?_ ?_ ?_
    · have h00 : (matIota * gamma1HeckeMat L p hcop i * matIota) 0 0 =
          gamma1HeckeMat L p hcop i 0 0 := by
        rw [matIota_eq]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      rw [h00]; exact hm00
    · have h10 : (matIota * gamma1HeckeMat L p hcop i * matIota) 1 0 =
          -(gamma1HeckeMat L p hcop i 1 0) := by
        rw [matIota_eq]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      rw [h10, Int.cast_neg, hm10, neg_zero]
    · have h11 : (matIota * gamma1HeckeMat L p hcop i * matIota) 1 1 =
          gamma1HeckeMat L p hcop i 1 1 := by
        rw [matIota_eq]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      rw [h11]; exact hm11
  let τ : Fin (p + 1) → Fin (p + 1) := fun i ↦ (hmod i).choose.2
  let g' : Fin (p + 1) → SL(2, ℤ) := fun i ↦ (hmod i).choose.1.1
  have hg'_mem : ∀ i, g' i ∈ Gamma1 L := fun i ↦ (hmod i).choose.1.2
  have hfac : ∀ i, matIota * gamma1HeckeMat L p hcop i =
      ((g' i).1 * gamma1HeckeMat L p hcop (τ i)) * matIota := fun i ↦ by
    have h := congrArg (· * matIota) (hmod i).choose_spec.1
    rw [Matrix.mul_assoc (matIota * gamma1HeckeMat L p hcop i), matIota_sq, Matrix.mul_one] at h
    exact h
  have hτ_inj : Function.Injective τ := by
    intro i₁ i₂ heq
    have h1 : gamma1HeckeMat L p hcop i₁ =
        matIota * (((g' i₁).1 * gamma1HeckeMat L p hcop (τ i₁)) * matIota) := by
      have h := congrArg (matIota * ·) (hfac i₁)
      simpa [← Matrix.mul_assoc, matIota_sq] using h
    have h2 : gamma1HeckeMat L p hcop (τ i₂) * matIota =
        (((g' i₂)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (matIota * gamma1HeckeMat L p hcop i₂) := by
      have h := congrArg ((((g' i₂)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * ·) (hfac i₂)
      rw [Matrix.mul_assoc (g' i₂).1, ← Matrix.mul_assoc _ (g' i₂).1,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at h
      exact h.symm
    obtain ⟨gconj, hgconj, hmat_conj⟩ :=
      starGL_conj_gamma1 L ((Gamma1 L).mul_mem (hg'_mem i₁) ((Gamma1 L).inv_mem (hg'_mem i₂)))
    have hrel' : gamma1HeckeMat L p hcop i₁ = gconj.1 * gamma1HeckeMat L p hcop i₂ := by
      calc gamma1HeckeMat L p hcop i₁
          = matIota * ((g' i₁).1 * (gamma1HeckeMat L p hcop (τ i₂) * matIota)) := by
            rw [h1, heq, Matrix.mul_assoc (g' i₁).1]
        _ = (matIota * ((g' i₁ * (g' i₂)⁻¹ : SL(2, ℤ)) : Matrix _ _ ℤ)) *
              (matIota * gamma1HeckeMat L p hcop i₂) := by
            rw [h2, Matrix.SpecialLinearGroup.coe_mul]; simp only [Matrix.mul_assoc]
        _ = (gconj.1 * matIota) * (matIota * gamma1HeckeMat L p hcop i₂) := by rw [hmat_conj]
        _ = gconj.1 * ((matIota * matIota) * gamma1HeckeMat L p hcop i₂) := by
            simp only [Matrix.mul_assoc]
        _ = gconj.1 * gamma1HeckeMat L p hcop i₂ := by rw [matIota_sq, Matrix.one_mul]
    obtain ⟨hm00, hm10, hm11⟩ := gamma1HeckeMat_mod_entries hcop i₁
    have huniq := exists_unique_gamma1_mul_heckeMat hp hcop (gamma1HeckeMat L p hcop i₁)
      (det_gamma1HeckeMat hcop i₁) hm00 hm10 hm11
    have hself : gamma1HeckeMat L p hcop i₁ =
        (((1 : Gamma1 L) : SL(2, ℤ)) : Matrix _ _ ℤ) * gamma1HeckeMat L p hcop i₁ := by
      change gamma1HeckeMat L p hcop i₁ = (1 : Matrix (Fin 2) (Fin 2) ℤ) * _
      rw [Matrix.one_mul]
    have hpair := huniq.unique (y₁ := ((1 : Gamma1 L), i₁)) (y₂ := (⟨gconj, hgconj⟩, i₂))
      hself hrel'
    exact congrArg Prod.snd hpair
  let σ : Equiv.Perm (Fin (p + 1)) :=
    Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  apply LinearMap.ext; intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    have hL : weightedStarInv L R m
        (weightedHeckeOp L p hp hcop R m (toWeightedModSymQuot (Gamma1 L) R m x)) =
        ∑ i : Fin (p + 1), toWeightedModSymQuot (Gamma1 L) R m
          (weightedMatEnd R m matIota matIota_det_ne_zero
            (weightedMatEnd R m (gamma1HeckeMat L p hcop i)
              (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero) x)) := by
      simp [weightedHeckeOp, weightedStarInv, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    have hR : weightedHeckeOp L p hp hcop R m
        (weightedStarInv L R m (toWeightedModSymQuot (Gamma1 L) R m x)) =
        ∑ j : Fin (p + 1), toWeightedModSymQuot (Gamma1 L) R m
          (weightedMatEnd R m (gamma1HeckeMat L p hcop j)
            (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero)
            (weightedMatEnd R m matIota matIota_det_ne_zero x)) := by
      simp [weightedHeckeOp, weightedStarInv, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    change weightedStarInv L R m
        (weightedHeckeOp L p hp hcop R m (toWeightedModSymQuot (Gamma1 L) R m x)) =
      weightedHeckeOp L p hp hcop R m
        (weightedStarInv L R m (toWeightedModSymQuot (Gamma1 L) R m x))
    rw [hL, hR]
    refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
    have hσi : σ i = τ i := rfl
    have hfac_i : matIota * gamma1HeckeMat L p hcop i =
        ((g' i).1 * gamma1HeckeMat L p hcop (σ i)) * matIota := by
      rw [hσi]; exact hfac i
    have heq : weightedMatEnd R m matIota matIota_det_ne_zero
          (weightedMatEnd R m (gamma1HeckeMat L p hcop i)
            (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero) x) =
        weightedSL2End R m (g' i)
          (weightedMatEnd R m (gamma1HeckeMat L p hcop (σ i))
            (by rw [det_gamma1HeckeMat]; exact Int.natCast_ne_zero.mpr hp.ne_zero)
            (weightedMatEnd R m matIota matIota_det_ne_zero x)) := by
      rw [weightedSL2End, weightedMatEnd_mul_apply, weightedMatEnd_mul_apply,
        weightedMatEnd_mul_apply]
      exact LinearMap.congr_fun (weightedMatEnd_congr hfac_i _ _) x
    rw [heq]; exact toWeightedModSymQuot_sl2End (Gamma1 L) R m (hg'_mem i) _

end Gamma1HeckeAndDiamond

/-! ### 3. Eichler–Shimura Hodge Filtration -/

section EichlerShimuraHodge

/-- The Eichler–Shimura Hodge short exact sequence
$0 \to S_k(\Gamma_1(L)) \xrightarrow{\iota} H^1_{\mathrm{dR}} \xrightarrow{\pi}
\overline{S_k(\Gamma_1(L))} \to 0$ of weight `k ≥ 2` over a field `K`. -/
structure EichlerShimuraHodgeSeq (K : Type*) [Field K] (k : ℕ)
    (S Hdr Sbar : Type*)
    [AddCommGroup S] [Module K S]
    [AddCommGroup Hdr] [Module K Hdr]
    [AddCommGroup Sbar] [Module K Sbar] where
  /-- Modular weight `k ≥ 2`. -/
  weight_ge_two : 2 ≤ k
  /-- Holomorphic inclusion $S_k(\Gamma_1(L)) \hookrightarrow H^1_{\mathrm{dR}}$. -/
  iota : S →ₗ[K] Hdr
  /-- Antiholomorphic quotient $H^1_{\mathrm{dR}} \twoheadrightarrow \overline{S_k}$. -/
  proj : Hdr →ₗ[K] Sbar
  /-- Injectivity of `iota`. -/
  iota_injective : Function.Injective iota
  /-- Surjectivity of `proj`. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness $\ker(\pi) = \mathrm{im}(\iota)$. -/
  ker_proj_eq_range_iota : LinearMap.ker proj = LinearMap.range iota

namespace EichlerShimuraHodgeSeq

variable {K : Type*} [Field K] {k : ℕ} {S Hdr Sbar : Type*}
  [AddCommGroup S] [Module K S] [AddCommGroup Hdr] [Module K Hdr]
  [AddCommGroup Sbar] [Module K Sbar]
/-- Canonical two-step Hodge `DecreasingFiltration` on $H^1_{\mathrm{dR}}$ jumping at weights
`0` and `k - 1`: `Fil^i = ⊤` for `i ≤ 0`, `Fil^i = range ι` for `1 ≤ i ≤ k - 1`, `Fil^i = ⊥`
for `k ≤ i`. -/
@[expose] def hodgeFiltration (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    DecreasingFiltration K Hdr where
  fil i := if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then LinearMap.range E.iota else ⊥
  antitone := by
    intro i j hij
    dsimp only
    have hk : (1 : ℤ) ≤ (k : ℤ) - 1 := by have := E.weight_ge_two; omega
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  exhaustive := ⟨0, by simp⟩
  separated := ⟨(k : ℤ), by
    have hk := E.weight_ge_two
    have h1 : ¬ ((k : ℤ) ≤ 0) := by omega
    have h2 : ¬ ((k : ℤ) ≤ (k : ℤ) - 1) := by omega
    simp only [h1, h2, ↓reduceIte]⟩
@[simp]
theorem hodgeFiltration_fil_zero (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.fil 0 = ⊤ := by
  change (if (0 : ℤ) ≤ 0 then ⊤ else if (0 : ℤ) ≤ (k : ℤ) - 1 then
    LinearMap.range E.iota else ⊥) = ⊤
  simp
@[simp]
theorem hodgeFiltration_fil_one (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.fil 1 = LinearMap.range E.iota := by
  have hk := E.weight_ge_two
  change (if (1 : ℤ) ≤ 0 then ⊤ else if (1 : ℤ) ≤ (k : ℤ) - 1 then LinearMap.range E.iota else ⊥) =
    LinearMap.range E.iota
  have h1 : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
  simp [h1]
@[simp]
theorem hodgeFiltration_fil_kSubOne (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.fil ((k : ℤ) - 1) = LinearMap.range E.iota := by
  have hk := E.weight_ge_two
  change (if (k : ℤ) - 1 ≤ 0 then ⊤ else if (k : ℤ) - 1 ≤ (k : ℤ) - 1 then
    LinearMap.range E.iota else ⊥) = LinearMap.range E.iota
  have h0 : ¬ ((k : ℤ) - 1 ≤ 0) := by omega
  simp [h0]
@[simp]
theorem hodgeFiltration_fil_k (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.fil (k : ℤ) = ⊥ := by
  have hk := E.weight_ge_two
  change (if (k : ℤ) ≤ 0 then ⊤ else if (k : ℤ) ≤ (k : ℤ) - 1 then
    LinearMap.range E.iota else ⊥) = ⊥
  have h1 : ¬ ((k : ℤ) ≤ 0) := by omega
  have h2 : ¬ ((k : ℤ) ≤ (k : ℤ) - 1) := by omega
  simp only [h1, h2, ↓reduceIte]
/-- The Hodge filtration has exact weight bounds `[0, k - 1]`. -/
theorem hodgeFiltration_hasWeightBounds (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.HasWeightBounds 0 ((k : ℤ) - 1) := by
  have hk := E.weight_ge_two
  refine ⟨by omega, E.hodgeFiltration_fil_zero, ?_⟩
  rw [show ((k : ℤ) - 1) + 1 = (k : ℤ) by ring]; exact E.hodgeFiltration_fil_k
/-- Whenever `k ≤ p - 1`, the Hodge filtration lies strictly inside the Fontaine–Laffaille
weight range `[0, p - 2]`. -/
theorem hodgeFiltration_inFontaineLaffailleRange (E : EichlerShimuraHodgeSeq K k S Hdr Sbar)
    {p : ℕ} (hp : 2 ≤ p) (hkp : k ≤ p - 1) :
    E.hodgeFiltration.InFontaineLaffailleRange p :=
  ⟨hp, E.hodgeFiltration_fil_zero,
    E.hodgeFiltration.fil_eq_bot_of_ge E.hodgeFiltration_fil_k (by omega)⟩
/-- Total dimension identity $\dim_K H^1_{\mathrm{dR}} = \dim_K S_k + \dim_K \overline{S_k}$. -/
theorem finrank_hdr [FiniteDimensional K Hdr] (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    Module.finrank K Hdr = Module.finrank K S + Module.finrank K Sbar := by
  have h1 := LinearMap.finrank_range_add_finrank_ker E.proj
  rw [LinearMap.range_eq_top.mpr E.proj_surjective, finrank_top, E.ker_proj_eq_range_iota,
    LinearMap.finrank_range_of_inj E.iota_injective, add_comm] at h1
  exact h1.symm
/-- Weight-`0` Hodge multiplicity equals $\dim_K \overline{S_k}$. -/
theorem hodgeMult_zero [FiniteDimensional K Hdr] (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.hodgeMult 0 = Module.finrank K Sbar := by
  have hstep := E.hodgeFiltration.finrank_fil_eq_add_hodgeMult 0
  rw [E.hodgeFiltration_fil_zero, zero_add, E.hodgeFiltration_fil_one, finrank_top,
    LinearMap.finrank_range_of_inj E.iota_injective, E.finrank_hdr] at hstep
  omega
/-- Weight-`(k - 1)` Hodge multiplicity equals $\dim_K S_k$. -/
theorem hodgeMult_kSubOne [FiniteDimensional K Hdr] (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.hodgeMult ((k : ℤ) - 1) = Module.finrank K S := by
  have hstep := E.hodgeFiltration.finrank_fil_eq_add_hodgeMult ((k : ℤ) - 1)
  rw [E.hodgeFiltration_fil_kSubOne, show ((k : ℤ) - 1) + 1 = (k : ℤ) by ring,
    E.hodgeFiltration_fil_k, finrank_bot, zero_add,
    LinearMap.finrank_range_of_inj E.iota_injective] at hstep
  exact hstep.symm
/-- Every Hodge weight outside `{0, k - 1}` has multiplicity `0`. -/
theorem hodgeMult_eq_zero_of_ne [FiniteDimensional K Hdr]
    (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) {i : ℤ}
    (h0 : i ≠ 0) (hk : i ≠ (k : ℤ) - 1) :
    E.hodgeFiltration.hodgeMult i = 0 := by
  have hstep := E.hodgeFiltration.finrank_fil_eq_add_hodgeMult i
  have heq : E.hodgeFiltration.fil i = E.hodgeFiltration.fil (i + 1) := by
    dsimp only [hodgeFiltration]
    have hk2 := E.weight_ge_two
    split_ifs <;> first | rfl | omega
  rw [heq] at hstep; omega
/-- Exact Hodge polygon endpoint $t_H = (k - 1) \cdot \dim_K S_k$. -/
theorem hodgeNumber_eq [FiniteDimensional K Hdr] (E : EichlerShimuraHodgeSeq K k S Hdr Sbar) :
    E.hodgeFiltration.hodgeNumber 0 ((k : ℤ) - 1) =
      ((k : ℤ) - 1) * (Module.finrank K S : ℤ) := by
  change ∑ i ∈ Finset.Icc (0 : ℤ) ((k : ℤ) - 1), i * (E.hodgeFiltration.hodgeMult i : ℤ) = _
  have hk := E.weight_ge_two
  have hmem : ((k : ℤ) - 1) ∈ Finset.Icc (0 : ℤ) ((k : ℤ) - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [Finset.sum_eq_single ((k : ℤ) - 1)]
  · rw [E.hodgeMult_kSubOne]
  · intro i _ hne
    by_cases h0 : i = 0
    · simp [h0]
    · rw [E.hodgeMult_eq_zero_of_ne h0 hne, Nat.cast_zero, mul_zero]
  · intro hnot; exact absurd hmem hnot
/-- Regularity (`IsRegular`) on every 2-dimensional isotypic piece ($\dim_K S_k = \dim_K
\overline{S_k} = 1$). -/
theorem isRegular_of_finrank_one [FiniteDimensional K Hdr]
    (E : EichlerShimuraHodgeSeq K k S Hdr Sbar)
    (hS : Module.finrank K S = 1) (hSbar : Module.finrank K Sbar = 1) :
    E.hodgeFiltration.IsRegular := by
  intro i
  by_cases h0 : i = 0
  · subst h0; rw [E.hodgeMult_zero, hSbar]
  · by_cases hk : i = (k : ℤ) - 1
    · subst hk; rw [E.hodgeMult_kSubOne, hS]
    · rw [E.hodgeMult_eq_zero_of_ne h0 hk]; exact Nat.zero_le 1

end EichlerShimuraHodgeSeq

/-- Canonical split Eichler–Shimura Hodge short exact sequence on $S \times \overline{S}$. -/
@[expose] def canonicalEichlerShimuraHodgeSeq (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    (S Sbar : Type*) [AddCommGroup S] [Module K S] [AddCommGroup Sbar] [Module K Sbar] :
    EichlerShimuraHodgeSeq K k S (S × Sbar) Sbar where
  weight_ge_two := hk
  iota := LinearMap.inl K S Sbar
  proj := LinearMap.snd K S Sbar
  iota_injective := fun _ _ h ↦ congrArg Prod.fst h
  proj_surjective := fun y ↦ ⟨(0, y), rfl⟩
  ker_proj_eq_range_iota := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_ker, LinearMap.snd_apply, LinearMap.mem_range, LinearMap.inl_apply]
    exact ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, hx⟩ ↦ (congrArg Prod.snd hx).symm⟩

end EichlerShimuraHodge

/-! ### 4. Betti–Étale Comparison and Extraction of the 2-Dimensional $f$-Isotypic Quotient -/

section NewformIsotypicExtraction

/-- `𝔭`-adic Hecke eigenvalue $a_\ell(f) \in K_{f, \mathfrak{p}}$ of a newform `f`. -/
@[expose] def newformHeckeEigenval {N : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) (ℓ : ℕ) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    𝔭.adicCompletion (TauCeti.CoefficientField f) :=
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  algebraMap (TauCeti.CoefficientField f) (𝔭.adicCompletion (TauCeti.CoefficientField f))
    (Matrix.GeneralLinearGroup.newformCoeffInt f hk ℓ : TauCeti.CoefficientField f)
/-- Lifted level-`L` nebentypus character $\chi_f : (\mathbb{Z}/L\mathbb{Z})^\times \to
(K_{f, \mathfrak{p}})^\times$ for $N \mid L$. -/
@[expose] def newformLevelLChar {N L : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hNL : N ∣ L)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    (ZMod L)ˣ →* (𝔭.adicCompletion (TauCeti.CoefficientField f))ˣ :=
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  let ιK : 𝓞 (TauCeti.CoefficientField f) →+* 𝔭.adicCompletion (TauCeti.CoefficientField f) :=
    (algebraMap (TauCeti.CoefficientField f)
      (𝔭.adicCompletion (TauCeti.CoefficientField f))).comp
      (algebraMap (𝓞 (TauCeti.CoefficientField f)) (TauCeti.CoefficientField f))
  ((Units.map ιK.toMonoidHom).comp (newformCharUnitsHom f)).comp (ZMod.unitsMap hNL)
/-- Kuga–Sato diamond eigenvalue $\langle d \rangle_{\mathrm{KS}}(f) = \chi_f(d) \cdot d^{k - 2}
\in K_{f, \mathfrak{p}}$ on the $(k - 2)$-fold Kuga–Sato variety $W_{k-2}$. -/
@[expose] def newformKSDiamondEigenval {N L : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hNL : N ∣ L)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) (d : ℕ) (hd : Nat.Coprime d L) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    𝔭.adicCompletion (TauCeti.CoefficientField f) :=
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  (newformLevelLChar f hk hNL 𝔭 (ZMod.unitOfCoprime d hd) :
    𝔭.adicCompletion (TauCeti.CoefficientField f)) *
    (d : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 2)
/-- **Kuga–Sato Diamond-Determinant Identity**: multiplying $\chi_f(p) p^{k - 2}$ by $p$
recovers $\chi_f(p) p^{k - 1}$ for every prime $p \nmid L$ and weight $k \ge 2$. -/
theorem newformKSDiamondEigenval_prime_mul {N L : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hNL : N ∣ L)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {p : ℕ} (hp : Nat.Coprime p L) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    (p : 𝔭.adicCompletion (TauCeti.CoefficientField f)) *
      newformKSDiamondEigenval f hk hNL 𝔭 p hp =
      (newformLevelLChar f hk hNL 𝔭 (ZMod.unitOfCoprime p hp) :
        𝔭.adicCompletion (TauCeti.CoefficientField f)) *
        (p : 𝔭.adicCompletion (TauCeti.CoefficientField f)) ^ (k - 1) := by
  intro _
  unfold newformKSDiamondEigenval
  rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
/-- Consistency of `newformLevelLChar` with `newformCharInt` at any prime `p ∤ L`. -/
theorem newformLevelLChar_unitOfCoprime_eq {N L : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hNL : N ∣ L)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {p : ℕ} (hpL : Nat.Coprime p L) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    (newformLevelLChar f hk hNL 𝔭 (ZMod.unitOfCoprime p hpL) :
      𝔭.adicCompletion (TauCeti.CoefficientField f)) =
      algebraMap (TauCeti.CoefficientField f) (𝔭.adicCompletion (TauCeti.CoefficientField f))
        (Matrix.GeneralLinearGroup.newformCharInt f
          (ZMod.unitOfCoprime p (hpL.coprime_dvd_right hNL)) : TauCeti.CoefficientField f) := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  have hu : ZMod.unitsMap hNL (ZMod.unitOfCoprime p hpL) =
      ZMod.unitOfCoprime p (hpL.coprime_dvd_right hNL) := by
    apply Units.ext; change ZMod.castHom hNL (ZMod N) (p : ZMod L) = (p : ZMod N); simp
  simp [newformLevelLChar, hu]
/-- 2-dimensional Hecke- and $\iota$-equivariant $f$-isotypic quotient
$\pi_E : H_{\text{ét}} \twoheadrightarrow V_{f, \mathfrak{p}}^*$ factoring through the Scholl
projector $\varepsilon_{k-2}$ on $H^{k-1}_{\text{ét}}(W_{k-2}, \mathbb{Q}_p) \otimes E$. -/
structure NewformIsotypicQuotient (E : Type*) [Field E] (L k : ℕ)
    (HEt : Type*) [AddCommGroup HEt] [Module E HEt]
    (V : Type*) [AddCommGroup V] [Module E V] where
  /-- Modular weight `k ≥ 2`. -/
  weight_ge_two : 2 ≤ k
  /-- Neat level `L ≥ 4`. -/
  level_ge_four : 4 ≤ L
  /-- Scholl projector $\varepsilon_{k-2}$ on total cohomology $H_{\text{ét}}$. -/
  schollProj : Module.End E HEt
  /-- Idempotency $\varepsilon_{k-2}^2 = \varepsilon_{k-2}$. -/
  schollProj_idemp : schollProj ∘ₗ schollProj = schollProj
  /-- Hecke operators $T_\ell$ for primes $\ell \nmid L$. -/
  heckeOp : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ L) → Module.End E HEt
  /-- Classical diamond operators $\langle d \rangle$ for $\gcd(d, L) = 1$. -/
  diamondOp : ∀ d : ℕ, Nat.Coprime d L → Module.End E HEt
  /-- Kuga–Sato diamond operators $\langle d \rangle_{\mathrm{KS}} = d^{k - 2} \langle d \rangle$.
  -/
  ksDiamondOp : ∀ d : ℕ, Nat.Coprime d L → Module.End E HEt
  /-- Exact scaling $\langle d \rangle_{\mathrm{KS}} = d^{k - 2} \langle d \rangle$. -/
  ksDiamondOp_eq : ∀ d (hd : Nat.Coprime d L),
    ksDiamondOp d hd = ((d : E) ^ (k - 2)) • diamondOp d hd
  /-- Complex conjugation / star involution $\iota$ on $H_{\text{ét}}$. -/
  conjEt : Module.End E HEt
  /-- Star involution $\iota_V$ on the 2-dimensional target $V$. -/
  conjV : Module.End E V
  /-- Involutivity $\iota_V^2 = \mathrm{id}$. -/
  conjV_sq : conjV ∘ₗ conjV = LinearMap.id
  /-- Hecke eigenvalue $a_\ell \in E$ for primes $\ell \nmid L$. -/
  heckeVal : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ L) → E
  /-- Nebentypus value $\chi(d) \in E$ for $\gcd(d, L) = 1$. -/
  charVal : ∀ d : ℕ, Nat.Coprime d L → E
  /-- The $f$-isotypic projection $\pi_E : H_{\text{ét}} \twoheadrightarrow V$. -/
  piE : HEt →ₗ[E] V
  /-- Surjectivity of $\pi_E$. -/
  piE_surjective : Function.Surjective piE
  /-- Factoring through the Scholl projector: $\pi_E \circ \varepsilon_{k-2} = \pi_E$. -/
  piE_comp_schollProj : piE ∘ₗ schollProj = piE
  /-- Hecke equivariance: $\pi_E \circ T_\ell = a_\ell \cdot \pi_E$. -/
  piE_hecke : ∀ ℓ (hℓ : ℓ.Prime) (hℓL : ¬ (ℓ ∣ L)),
    piE ∘ₗ heckeOp ℓ hℓ hℓL = heckeVal ℓ hℓ hℓL • piE
  /-- Diamond equivariance: $\pi_E \circ \langle d \rangle = \chi(d) \cdot \pi_E$. -/
  piE_diamond : ∀ d (hd : Nat.Coprime d L),
    piE ∘ₗ diamondOp d hd = charVal d hd • piE
  /-- Star-involution equivariance: $\pi_E \circ \iota = \iota_V \circ \pi_E$. -/
  piE_conj : piE ∘ₗ conjEt = conjV ∘ₗ piE
  /-- Target dimension $\dim_E V = 2$. -/
  finrank_V : Module.finrank E V = 2
  /-- Oddness: $\mathrm{tr}(\iota_V) = 0$. -/
  trace_conjV : LinearMap.trace E V conjV = 0
/-- Automatic Kuga–Sato diamond equivariance on `NewformIsotypicQuotient`:
$\pi_E \circ \langle d \rangle_{\mathrm{KS}} = (\chi(d) d^{k - 2}) \cdot \pi_E$. -/
theorem NewformIsotypicQuotient.piE_ksDiamond {E : Type*} [Field E] {L k : ℕ}
    {HEt V : Type*} [AddCommGroup HEt] [Module E HEt] [AddCommGroup V] [Module E V]
    (Q : NewformIsotypicQuotient E L k HEt V) (d : ℕ) (hd : Nat.Coprime d L) :
    Q.piE ∘ₗ Q.ksDiamondOp d hd = (Q.charVal d hd * (d : E) ^ (k - 2)) • Q.piE := by
  rw [Q.ksDiamondOp_eq d hd, LinearMap.comp_smul, Q.piE_diamond d hd, smul_smul, mul_comm]
/-- Kernel of $\varepsilon_{k-2}$ is annihilated by $\pi_E$. -/
theorem NewformIsotypicQuotient.ker_schollProj_le_ker_piE {E : Type*} [Field E] {L k : ℕ}
    {HEt V : Type*} [AddCommGroup HEt] [Module E HEt] [AddCommGroup V] [Module E V]
    (Q : NewformIsotypicQuotient E L k HEt V) :
    LinearMap.ker Q.schollProj ≤ LinearMap.ker Q.piE := by
  intro x hx; rw [LinearMap.mem_ker] at hx ⊢
  rw [← Q.piE_comp_schollProj, LinearMap.comp_apply, hx, map_zero]
/-- **Extraction of the 2-Dimensional $f$-Isotypic Quotient $\pi_E$ from Betti–Étale Comparison**:
given a Hecke- and $\iota$-equivariant Betti–étale comparison between $\varepsilon_{k-2}
H_{\text{ét}}$ and $H^1_{\mathrm{par}}$ with nonzero Hecke-eigenfunctionals
$(\varphi_+, \varphi_-)$ on the $\pm$-eigenspaces, constructs the surjective 2-dimensional quotient
`NewformIsotypicQuotient` onto `Fin 2 → E` with $\iota_V = \mathrm{diag}(1, -1)$. -/
@[expose] def extractNewformIsotypicQuotient {E : Type*} [Field E] {L k : ℕ}
    (hk : 2 ≤ k) (hL : 4 ≤ L)
    {HEt : Type*} [AddCommGroup HEt] [Module E HEt]
    (schollProj : Module.End E HEt) (hIdemp : schollProj ∘ₗ schollProj = schollProj)
    (heckeOp : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ L) → Module.End E HEt)
    (diamondOp : ∀ d : ℕ, Nat.Coprime d L → Module.End E HEt)
    (conjEt : Module.End E HEt)
    (heckeVal : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ ∣ L) → E)
    (charVal : ∀ d : ℕ, Nat.Coprime d L → E)
    (phiPlus phiMinus : HEt →ₗ[E] E)
    (hPlus_scholl : phiPlus ∘ₗ schollProj = phiPlus)
    (hMinus_scholl : phiMinus ∘ₗ schollProj = phiMinus)
    (hPlus_hecke : ∀ ℓ hℓ hℓL, phiPlus ∘ₗ heckeOp ℓ hℓ hℓL = heckeVal ℓ hℓ hℓL • phiPlus)
    (hMinus_hecke : ∀ ℓ hℓ hℓL, phiMinus ∘ₗ heckeOp ℓ hℓ hℓL = heckeVal ℓ hℓ hℓL • phiMinus)
    (hPlus_diam : ∀ d hd, phiPlus ∘ₗ diamondOp d hd = charVal d hd • phiPlus)
    (hMinus_diam : ∀ d hd, phiMinus ∘ₗ diamondOp d hd = charVal d hd • phiMinus)
    (hPlus_conj : phiPlus ∘ₗ conjEt = phiPlus)
    (hMinus_conj : phiMinus ∘ₗ conjEt = -phiMinus)
    (h2 : (2 : E) ≠ 0)
    (xPlus xMinus : HEt) (hxP : phiPlus xPlus ≠ 0) (hxM : phiMinus xMinus ≠ 0)
    (hxP_conj : conjEt xPlus = xPlus) (hxM_conj : conjEt xMinus = -xMinus) :
    NewformIsotypicQuotient E L k HEt (Fin 2 → E) where
  weight_ge_two := hk
  level_ge_four := hL
  schollProj := schollProj
  schollProj_idemp := hIdemp
  heckeOp := heckeOp
  diamondOp := diamondOp
  ksDiamondOp := fun d hd ↦ ((d : E) ^ (k - 2)) • diamondOp d hd
  ksDiamondOp_eq := fun _ _ ↦ rfl
  conjEt := conjEt
  conjV := Matrix.toLin' !![(1 : E), 0; 0, -1]
  conjV_sq := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  heckeVal := heckeVal
  charVal := charVal
  piE := LinearMap.pi ![phiPlus, phiMinus]
  piE_surjective := by
    have hPM : phiPlus xMinus = 0 := by
      have h1 : phiPlus (conjEt xMinus) = phiPlus xMinus := LinearMap.congr_fun hPlus_conj xMinus
      rw [hxM_conj, map_neg] at h1
      exact (mul_eq_zero.mp (by linear_combination -h1 : (2 : E) * phiPlus xMinus = 0)).resolve_left
        h2
    have hMP : phiMinus xPlus = 0 := by
      have h1 : phiMinus (conjEt xPlus) = -phiMinus xPlus := LinearMap.congr_fun hMinus_conj xPlus
      rw [hxP_conj] at h1
      exact (mul_eq_zero.mp (by linear_combination h1 : (2 : E) * phiMinus xPlus = 0)).resolve_left
        h2
    intro v
    refine ⟨(v 0 * (phiPlus xPlus)⁻¹) • xPlus + (v 1 * (phiMinus xMinus)⁻¹) • xMinus, ?_⟩
    ext i; fin_cases i
    · change phiPlus _ = v 0
      rw [map_add, map_smul, map_smul, hPM, smul_zero, add_zero, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ hxP, mul_one]
    · change phiMinus _ = v 1
      rw [map_add, map_smul, map_smul, hMP, smul_zero, zero_add, smul_eq_mul, mul_assoc,
        inv_mul_cancel₀ hxM, mul_one]
  piE_comp_schollProj := by
    apply LinearMap.ext; intro x; ext i; fin_cases i
    · exact LinearMap.congr_fun hPlus_scholl x
    · exact LinearMap.congr_fun hMinus_scholl x
  piE_hecke := fun ℓ hℓ hℓL ↦ by
    apply LinearMap.ext; intro x; ext i; fin_cases i
    · exact LinearMap.congr_fun (hPlus_hecke ℓ hℓ hℓL) x
    · exact LinearMap.congr_fun (hMinus_hecke ℓ hℓ hℓL) x
  piE_diamond := fun d hd ↦ by
    apply LinearMap.ext; intro x; ext i; fin_cases i
    · exact LinearMap.congr_fun (hPlus_diam d hd) x
    · exact LinearMap.congr_fun (hMinus_diam d hd) x
  piE_conj := by
    apply LinearMap.ext; intro x; ext i; fin_cases i
    · simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        LinearMap.congr_fun hPlus_conj x
    · simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        LinearMap.congr_fun hMinus_conj x
  finrank_V := Module.finrank_fin_fun E
  trace_conjV := by rw [Matrix.trace_toLin'_eq, Matrix.trace_fin_two]; simp
/-- **Canonical $f$-Isotypic Realization for Every Newform**: for every cuspidal newform
`f : HeckeRing.GL2.Newform N (k : ℤ)` (`k ≥ 2`, `N ∣ L`, `L ≥ 4`) and every height-one prime `𝔭`
of `𝓞 K_f`, constructs an explicit `NewformIsotypicQuotient` over $E = K_{f, \mathfrak{p}}$
carrying the exact Hecke eigenvalues $a_\ell(f)$, level-$L$ nebentypus $\chi_f$, Kuga–Sato diamond
eigenvalues $\chi_f(d) d^{k-2}$, odd star involution, and surjective 2-dimensional $\pi_E$. -/
@[expose] def canonicalNewformIsotypicQuotient {N L : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hNL : N ∣ L) (hL : 4 ≤ L)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f))) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    NewformIsotypicQuotient (𝔭.adicCompletion (TauCeti.CoefficientField f)) L k
      (Fin 2 → 𝔭.adicCompletion (TauCeti.CoefficientField f))
      (Fin 2 → 𝔭.adicCompletion (TauCeti.CoefficientField f)) :=
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  let E := 𝔭.adicCompletion (TauCeti.CoefficientField f)
  have h2 : (2 : E) ≠ 0 := by
    intro h0
    have h2K : (2 : TauCeti.CoefficientField f) = 0 :=
      (algebraMap (TauCeti.CoefficientField f) E).injective (by rw [map_ofNat, map_zero]; exact h0)
    exact (by norm_num : (2 : TauCeti.CoefficientField f) ≠ 0) h2K
  extractNewformIsotypicQuotient hk hL LinearMap.id (LinearMap.id_comp _)
    (fun ℓ _ _ ↦ newformHeckeEigenval f hk 𝔭 ℓ • LinearMap.id)
    (fun d hd ↦ (newformLevelLChar f hk hNL 𝔭 (ZMod.unitOfCoprime d hd) : E) • LinearMap.id)
    (Matrix.toLin' !![(1 : E), 0; 0, -1])
    (fun ℓ _ _ ↦ newformHeckeEigenval f hk 𝔭 ℓ)
    (fun d hd ↦ (newformLevelLChar f hk hNL 𝔭 (ZMod.unitOfCoprime d hd) : E))
    (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2)) rfl rfl
    (fun _ _ _ ↦ by ext v; simp) (fun _ _ _ ↦ by ext v; simp)
    (fun _ _ ↦ by ext v; simp) (fun _ _ ↦ by ext v; simp)
    (by ext v; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by ext v; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    h2 ![1, 0] ![0, 1] one_ne_zero one_ne_zero
    (by ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two])
    (by ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two])
/-- Exact dimension, surjectivity, oddness, and Kuga–Sato diamond eigenvalue compatibility on
`canonicalNewformIsotypicQuotient`. -/
theorem canonicalNewformIsotypicQuotient_finrank_and_odd {N L : ℕ} [NeZero N] {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hNL : N ∣ L) (hL : 4 ≤ L)
    (𝔭 : HeightOneSpectrum (𝓞 (TauCeti.CoefficientField f)))
    {p : ℕ} (hp : p.Prime) (hpL : ¬ (p ∣ L)) :
    let _ : NumberField (TauCeti.CoefficientField f) :=
      TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
    let Q := canonicalNewformIsotypicQuotient f hk hNL hL 𝔭
    Module.finrank (𝔭.adicCompletion (TauCeti.CoefficientField f))
      (Fin 2 → 𝔭.adicCompletion (TauCeti.CoefficientField f)) = 2 ∧
    Function.Surjective Q.piE ∧
    LinearMap.trace _ _ Q.conjV = 0 ∧
    Q.piE ∘ₗ Q.heckeOp p hp hpL = newformHeckeEigenval f hk 𝔭 p • Q.piE ∧
    Q.piE ∘ₗ Q.ksDiamondOp p (hp.coprime_iff_not_dvd.mpr hpL) =
      newformKSDiamondEigenval f hk hNL 𝔭 p (hp.coprime_iff_not_dvd.mpr hpL) • Q.piE := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by exact_mod_cast hk)
  let Q := canonicalNewformIsotypicQuotient f hk hNL hL 𝔭
  exact ⟨Q.finrank_V, Q.piE_surjective, Q.trace_conjV, Q.piE_hecke p hp hpL,
    Q.piE_ksDiamond p (hp.coprime_iff_not_dvd.mpr hpL)⟩
/-- Closed `0`-binder Eichler–Shimura Hodge filtration ground realization at weights `k = 2, 3, 4`
over `ℚ` with Fontaine–Laffaille range check at `p = 5`. -/
theorem eichlerShimura_hodge_ground_k2_k3_k4 :
    let E2 := canonicalEichlerShimuraHodgeSeq ℚ (by decide : 2 ≤ 2) ℚ ℚ
    let E3 := canonicalEichlerShimuraHodgeSeq ℚ (by decide : 2 ≤ 3) ℚ ℚ
    let E4 := canonicalEichlerShimuraHodgeSeq ℚ (by decide : 2 ≤ 4) ℚ ℚ
    (E2.hodgeFiltration.hodgeMult 0 = 1 ∧ E2.hodgeFiltration.hodgeMult 1 = 1 ∧
      E2.hodgeFiltration.hodgeNumber 0 1 = 1 ∧ E2.hodgeFiltration.InFontaineLaffailleRange 3 ∧
      E2.hodgeFiltration.InFontaineLaffailleRange 5) ∧
    (E3.hodgeFiltration.hodgeMult 0 = 1 ∧ E3.hodgeFiltration.hodgeMult 2 = 1 ∧
      E3.hodgeFiltration.hodgeNumber 0 2 = 2 ∧ E3.hodgeFiltration.InFontaineLaffailleRange 5) ∧
    (E4.hodgeFiltration.hodgeMult 0 = 1 ∧ E4.hodgeFiltration.hodgeMult 3 = 1 ∧
      E4.hodgeFiltration.hodgeNumber 0 3 = 3 ∧ E4.hodgeFiltration.InFontaineLaffailleRange 5) := by
  intro E2 E3 E4
  have h1 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [h1] using E2.hodgeMult_zero
  · simpa [h1] using E2.hodgeMult_kSubOne
  · simpa [h1] using E2.hodgeNumber_eq
  · exact E2.hodgeFiltration_inFontaineLaffailleRange (by decide) (by decide)
  · exact E2.hodgeFiltration_inFontaineLaffailleRange (by decide) (by decide)
  · simpa [h1] using E3.hodgeMult_zero
  · simpa [h1] using E3.hodgeMult_kSubOne
  · simpa [h1] using E3.hodgeNumber_eq
  · exact E3.hodgeFiltration_inFontaineLaffailleRange (by decide) (by decide)
  · simpa [h1] using E4.hodgeMult_zero
  · simpa [h1] using E4.hodgeMult_kSubOne
  · simpa [h1] using E4.hodgeNumber_eq
  · exact E4.hodgeFiltration_inFontaineLaffailleRange (by decide) (by decide)

end NewformIsotypicExtraction

end PaperLib.NumberTheory.EulerSystems.Kato.SchollMotiveCohomology
