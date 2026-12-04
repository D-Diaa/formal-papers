/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.TateDualSymbolsEquiv
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularSymbolFreeness
public import PaperLib.NumberTheory.ManinShokurovModularSymbols.AtkinLehnerSymbols

import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AnalyticHeckeSpan
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation

/-!
# Betti and Modular-Symbol Cohomology of $Y_1(L)(\mathbb{C})$ and $X_1(L)(\mathbb{C})$

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module develops the
concrete Betti/modular-symbol cohomology of the open and compact modular curves $Y_1(L)(\mathbb{C})$
and $X_1(L)(\mathbb{C})$ together with their Hecke, diamond, Atkin--Lehner/Fricke, and complex
conjugation operators:

1. **Open, parabolic, and compactly supported Betti cohomology** (`OpenBettiH1`,
   `ParabolicBettiH1`, `CompactSupportBettiH1`, `BoundaryBettiH1`):
   - `parabolicBettiToOpen`: canonical $R$-linear injection from parabolic Betti cohomology
     $H^1_!(Y_1(L)(\mathbb{C}), R) \cong \mathrm{Hom}_{\mathbb{Z}}(\ker(\partial_{\Gamma_1(L)}), R)$
     into open Betti cohomology $H^1_B(Y_1(L)(\mathbb{C}), R) = \mathrm{Hom}(\Gamma_1(L), R)$,
     whose image is exactly the parabolic-trivial homomorphisms.
   - `boundaryToCompactSupport`, `compactSupportToParabolic`,
     `exact_boundary_compactSupport_parabolic`: the exact localization sequence
     $0 \to H^1_{\partial}(Y_1(L), R) \to H^1_c(Y_1(L), R) \to H^1_!(Y_1(L), R) \to 0$, proved
     exact over every commutative ring $R$ for $L \ge 1$ via $\mathbb{Z}$-freeness of the boundary
     image.
   - `moduleFree_parabolicBettiH1`, `parabolicBettiBaseChangeEquiv`: finite freeness of
     `ParabolicBettiH1 L R` ($L \ge 4$) and canonical scalar extension
     $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} H^1_B(X_1(L)(\mathbb{C}), \mathbb{Z}_p)
     \simeq_{\mathbb{Q}_p} H^1_B(X_1(L)(\mathbb{C}), \mathbb{Q}_p)$.
2. **Concrete Betti operators ($T_\ell$, $\langle d \rangle$, $w_L$, $c_B$)**:
   - `cuspidalStarSymbol`, `cuspidalFrickeSymbol` on $\ker(\partial_{\Gamma_1(L)})$ and their duals
     `bettiHeckeOp`, `bettiDiamondOp`, `bettiFrickeOp`, `bettiComplexConj` on `ParabolicBettiH1`
     (plus compatible open-curve operators `openBettiDiamondOp`, `openBettiFrickeOp`,
     `openBettiComplexConj` on `OpenBettiH1`).
   - Exact algebraic laws: involutivity $c_B^2 = 1$ and $w_L^2 = 1$, commutation of $c_B$ with
     $T_\ell$, $\langle d \rangle$, and $w_L$, twisted diamond commutation
     $w_L \circ \langle d \rangle = \langle d^{-1} \rangle \circ w_L$, and $\mathbb{Z}_p \to
     \mathbb{Q}_p$ base-change compatibility.
3. **Complex-conjugation $\pm 1$ eigenspace splitting** (`bettiPlusSubmodule`,
   `bettiMinusSubmodule`, `bettiPlusProj`, `bettiMinusProj`, `isCompl_bettiPlus_bettiMinus`,
   `bettiPlusMinusDirectSumEquiv`):
   - Over every commutative ring $R$ in which $2$ is invertible (in particular $\mathbb{Z}_p$ for
     every odd prime $p$ and $\mathbb{Q}_p$ for every prime $p$), splits
     $H^1_B = H^{1,+}_B \oplus H^{1,-}_B$ with Hecke, diamond, and Fricke invariance.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 3*, Lecture Notes in Math. **305**, Springer, 1973, Exposé XI, MR0354654.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Publications of
  the Mathematical Society of Japan **11**, Princeton Univ. Press, 1971, MR0314766.
* P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Séminaire Bourbaki,
  Exp. 355, Lecture Notes in Math. **179**, Springer, 1971, 139--172, MR3077124.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117--290, MR2104361.
-/

public section

noncomputable section

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm.ModularSymbols Module
open MulOpposite MvPolynomial Representation Submodule TauCeti TauCeti.ModularSymbols
open TensorProduct
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness
open PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
open scoped MatrixGroups TensorProduct

namespace PaperLib.NumberTheory.ModularForms.ArtinComparison

/-! ### Section 1: Open, Parabolic, and Compactly Supported Betti Cohomology -/

section BettiCohomologySpaces

/-- Open Betti (group/orbifold) cohomology $H^1_B(Y_1(L)(\mathbb{C}), R) =
\mathrm{Hom}(\Gamma_1(L), R)$ for a congruence level $L$ and coefficient ring $R$ (realized via
`Additive ↥(Gamma1 L) →+ R`; agrees with coarse singular $H^1(Y_1(L)(\mathbb{C}), R)$ when
$L \ge 4$ or $6 \in R^\times$, and models orbifold/group $H^1(\Gamma_1(L), R)$ for $L < 4$ when
$2$- or $3$-torsion is present in $R$). -/
abbrev OpenBettiH1 (L : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Additive ↥(Gamma1 L) →+ R

/-- Parabolic (compact-curve) Betti cohomology
$H^1_!(Y_1(L)(\mathbb{C}), R) = H^1_B(X_1(L)(\mathbb{C}), R) =
\mathrm{Hom}_{\mathbb{Z}}(\ker(\partial_{\Gamma_1(L)}), R)$. -/
abbrev ParabolicBettiH1 (L : ℕ) (R : Type*) [CommRing R] : Type _ :=
  LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)) →ₗ[ℤ] R

/-- Compactly supported Betti cohomology
$H^1_c(Y_1(L)(\mathbb{C}), R) = \mathrm{Hom}_{\mathbb{Z}}(\mathbb{M}_2(\Gamma_1(L); \mathbb{Z}),
R)$. -/
abbrev CompactSupportBettiH1 (L : ℕ) (R : Type*) [CommRing R] : Type _ :=
  TauCeti.ModularSymbols ℤ (Gamma1 L) 0 →ₗ[ℤ] R

/-- Cuspidal boundary Betti cohomology
$H^1_{\partial}(Y_1(L)(\mathbb{C}), R) =
\mathrm{Hom}_{\mathbb{Z}}(\mathrm{im}(\partial_{\Gamma_1(L)}), R)$. -/
abbrev BoundaryBettiH1 (L : ℕ) (R : Type*) [CommRing R] : Type _ :=
  LinearMap.range (cuspOrbitBoundary ℤ (Gamma1 L)) →ₗ[ℤ] R

/-- Pointwise $R$-module structure on `OpenBettiH1 L R` via scalar multiplication on values. -/
instance instModuleOpenBettiH1 (L : ℕ) (R : Type*) [CommRing R] :
    Module R (OpenBettiH1 L R) where
  smul r ψ :=
    { toFun := fun g ↦ r * ψ g
      map_zero' := by rw [map_zero, mul_zero]
      map_add' := fun x y ↦ by rw [map_add, mul_add] }
  one_smul ψ := AddMonoidHom.ext fun g ↦ one_mul (ψ g)
  mul_smul r s ψ := AddMonoidHom.ext fun g ↦ mul_assoc r s (ψ g)
  smul_zero r := AddMonoidHom.ext fun _ ↦ mul_zero r
  smul_add r ψ₁ ψ₂ := AddMonoidHom.ext fun g ↦ mul_add r (ψ₁ g) (ψ₂ g)
  add_smul r s ψ := AddMonoidHom.ext fun g ↦ add_mul r s (ψ g)
  zero_smul ψ := AddMonoidHom.ext fun g ↦ zero_mul (ψ g)

@[simp]
theorem openBettiH1_smul_apply (L : ℕ) (R : Type*) [CommRing R]
    (r : R) (ψ : OpenBettiH1 L R) (g : Additive ↥(Gamma1 L)) :
    (r • ψ) g = r * ψ g :=
  rfl

private lemma eq_evalCusp_smul_one_local {R : Type*} [CommRing R]
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 0) :
    P = ModularSymbols.evalCusp R 0 (∞ : OnePoint ℚ) P •
      (1 : MvPolynomial.homogeneousSubmodule (Fin 2) R 0) := by
  have hp : (P : MvPolynomial (Fin 2) R) ∈ (1 : Submodule R (MvPolynomial (Fin 2) R)) := by
    simpa only [MvPolynomial.homogeneousSubmodule_zero] using P.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.mp hp
  have hc' : (P : MvPolynomial (Fin 2) R) = MvPolynomial.C c := by
    rw [← hc, MvPolynomial.algebraMap_eq]
  apply Subtype.ext
  change (P : MvPolynomial (Fin 2) R) = ModularSymbols.evalCusp R 0 (∞ : OnePoint ℚ) P • 1
  rw [ModularSymbols.evalCusp_infty, hc', MvPolynomial.eval_C, Algebra.smul_def, mul_one,
    MvPolynomial.algebraMap_eq]

private lemma binaryFormRep_zero_apply_local {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : MvPolynomial.homogeneousSubmodule (Fin 2) R 0) :
    binaryFormRep R 0 (MulOpposite.op M) P = P := by
  have h1 : binaryFormRep R 0 (MulOpposite.op M) 1 = 1 :=
    Subtype.ext (by simp)
  conv_lhs => rw [eq_evalCusp_smul_one_local P, _root_.map_smul, h1]
  exact (eq_evalCusp_smul_one_local P).symm

private lemma symbol_mapGL_smul_sub_eq_infty_local (Γ : Subgroup SL(2, ℤ)) (γ : ↥Γ)
    (α : OnePoint ℚ) :
    ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α) α
        (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) =
      ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ))
        (∞ : OnePoint ℚ) 1 := by
  have h1 : ModularSymbols.symbol Γ (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α)
      (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ))
      (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) =
      ModularSymbols.symbol Γ α (∞ : OnePoint ℚ) 1 := by
    rw [ModularSymbols.symbol_mapGL_smul Γ γ.2, binaryFormRep_zero_apply_local]
  have h2 := LinearMap.congr_fun (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) Γ
    (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α) α (∞ : OnePoint ℚ)) 1
  have h3 := LinearMap.congr_fun (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) Γ
    (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • α)
    (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ)) 1
  simp only [LinearMap.add_apply] at h2 h3; rw [h1, add_comm] at h3
  exact add_right_cancel (h2.trans h3.symm)

private def cuspLiftLocal (Γ : Subgroup SL(2, ℤ)) (α : OnePoint ℚ) : ↥Γ :=
  have hrel : MulAction.orbitRel (Γ.map (Matrix.SpecialLinearGroup.mapGL ℚ)) (OnePoint ℚ)
      α (Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ)) :=
    Quotient.exact' (Quotient.out_eq (Quotient.mk'' α : CuspOrbitQ Γ)).symm
  let g := (MulAction.orbitRel_apply.mp hrel).choose
  ⟨(Subgroup.mem_map.mp g.2).choose, (Subgroup.mem_map.mp g.2).choose_spec.1⟩

private lemma cuspLiftLocal_smul (Γ : Subgroup SL(2, ℤ)) (α : OnePoint ℚ) :
    Matrix.SpecialLinearGroup.mapGL ℚ (cuspLiftLocal Γ α).1 •
      Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ) = α := by
  have hrel : MulAction.orbitRel (Γ.map (Matrix.SpecialLinearGroup.mapGL ℚ)) (OnePoint ℚ)
      α (Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ)) :=
    Quotient.exact' (Quotient.out_eq (Quotient.mk'' α : CuspOrbitQ Γ)).symm
  let g := (MulAction.orbitRel_apply.mp hrel).choose
  have hmap : Matrix.SpecialLinearGroup.mapGL ℚ (cuspLiftLocal Γ α).1 = g.1 :=
    (Subgroup.mem_map.mp g.2).choose_spec.2
  rw [hmap]; exact (MulAction.orbitRel_apply.mp hrel).choose_spec

private lemma parabolic_cuspLiftLocal_smul {Γ : Subgroup SL(2, ℤ)} {A : Type*} [AddCommGroup A]
    (χ : parabolicAddHomSubgroup Γ A) (δ : ↥Γ) (α : OnePoint ℚ) :
    χ.1 (Additive.ofMul (cuspLiftLocal Γ (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α))) =
      χ.1 (Additive.ofMul δ) + χ.1 (Additive.ofMul (cuspLiftLocal Γ α)) := by
  have hquot : (Quotient.mk'' (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α) : CuspOrbitQ Γ) =
      Quotient.mk'' α := by
    apply Quotient.sound'; rw [MulAction.orbitRel_apply]
    exact ⟨⟨Matrix.SpecialLinearGroup.mapGL ℚ δ.1, Subgroup.mem_map_of_mem _ δ.2⟩, rfl⟩
  let γ₁ := cuspLiftLocal Γ (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α)
  let γ₂ := δ * cuspLiftLocal Γ α
  have hfix : Matrix.SpecialLinearGroup.mapGL ℚ (γ₁⁻¹ * γ₂).1 •
      Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ) =
      Quotient.out (Quotient.mk'' α : CuspOrbitQ Γ) := by
    change Matrix.SpecialLinearGroup.mapGL ℚ (γ₁.1⁻¹ * (δ.1 * (cuspLiftLocal Γ α).1)) • _ = _
    rw [map_mul, map_mul, mul_smul, mul_smul, cuspLiftLocal_smul, map_inv, inv_smul_eq_iff]
    have h1 := cuspLiftLocal_smul Γ (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α)
    rw [hquot] at h1; exact h1.symm
  have h0 := χ.2 (γ₁⁻¹ * γ₂) _ hfix
  rw [ofMul_mul, map_add, ofMul_inv, map_neg, neg_add_eq_zero] at h0; rw [h0, ofMul_mul, map_add]

private def cuspOrbitProjLocal (Γ : Subgroup SL(2, ℤ)) :
    MonoidAlgebra ℤ (OnePoint ℚ) →ₗ[ℤ] MonoidAlgebra ℤ (CuspOrbitQ Γ) :=
  Finsupp.linearCombination ℤ (fun α ↦ MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ) 1) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private def cuspOutLiftLocal (Γ : Subgroup SL(2, ℤ)) :
    MonoidAlgebra ℤ (CuspOrbitQ Γ) →ₗ[ℤ] MonoidAlgebra ℤ (OnePoint ℚ) :=
  Finsupp.linearCombination ℤ (fun q : CuspOrbitQ Γ ↦ MonoidAlgebra.single q.out (1 : ℤ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private lemma cuspOrbitBoundary_mk_tmul_one (Γ : Subgroup SL(2, ℤ))
    (D : ModularSymbols.degreeZero ℤ) :
    cuspOrbitBoundary ℤ Γ (Representation.Coinvariants.mk _
      (D ⊗ₜ[ℤ] (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0))) =
      cuspOrbitProjLocal Γ D.1 := by
  have hmem (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
      E - MonoidAlgebra.single (∞ : OnePoint ℚ) (ModularSymbols.degree ℤ E) ∈
        ModularSymbols.degreeZero ℤ := by
    rw [ModularSymbols.mem_degreeZero_iff, map_sub, ModularSymbols.degree_single, sub_self]
  have hind (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
      cuspOrbitBoundary ℤ Γ (Representation.Coinvariants.mk _
        ((⟨E - MonoidAlgebra.single (∞ : OnePoint ℚ) (ModularSymbols.degree ℤ E), hmem E⟩ :
          ModularSymbols.degreeZero ℤ) ⊗ₜ[ℤ]
          (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0))) =
        cuspOrbitProjLocal Γ
          (E - MonoidAlgebra.single (∞ : OnePoint ℚ) (ModularSymbols.degree ℤ E)) := by
    induction E using MonoidAlgebra.induction_linear with
    | zero =>
      have h0 : (⟨(0 : MonoidAlgebra ℤ (OnePoint ℚ)) -
          MonoidAlgebra.single (∞ : OnePoint ℚ) (ModularSymbols.degree ℤ 0), hmem 0⟩ :
          ModularSymbols.degreeZero ℤ) = 0 := Subtype.ext (by simp)
      rw [h0, zero_tmul, map_zero, map_zero, map_zero, MonoidAlgebra.single_zero, sub_zero,
        map_zero]
    | add E₁ E₂ ih₁ ih₂ =>
      have hadd : (⟨E₁ + E₂ - MonoidAlgebra.single (∞ : OnePoint ℚ)
            (ModularSymbols.degree ℤ (E₁ + E₂)), hmem (E₁ + E₂)⟩ :
            ModularSymbols.degreeZero ℤ) =
          ⟨E₁ - MonoidAlgebra.single (∞ : OnePoint ℚ) (ModularSymbols.degree ℤ E₁), hmem E₁⟩ +
          ⟨E₂ - MonoidAlgebra.single (∞ : OnePoint ℚ) (ModularSymbols.degree ℤ E₂), hmem E₂⟩ :=
        Subtype.ext (by simp [add_sub_add_comm])
      rw [hadd, add_tmul, map_add, map_add, ih₁, ih₂, ← map_add]
      congr 1; simp [add_sub_add_comm]
    | single α r =>
      have hsub : (⟨MonoidAlgebra.single α r - MonoidAlgebra.single (∞ : OnePoint ℚ)
            (ModularSymbols.degree ℤ (MonoidAlgebra.single α r)), hmem _⟩ :
            ModularSymbols.degreeZero ℤ) =
          r • ⟨MonoidAlgebra.single α 1 - MonoidAlgebra.single (∞ : OnePoint ℚ) 1,
            ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ :=
        Subtype.ext (by simp [smul_sub])
      have htm : (r • (⟨MonoidAlgebra.single α 1 - MonoidAlgebra.single (∞ : OnePoint ℚ) 1,
            ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ : ModularSymbols.degreeZero ℤ))
          ⊗ₜ[ℤ] (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) =
          r • (⟨MonoidAlgebra.single α 1 - MonoidAlgebra.single (∞ : OnePoint ℚ) 1,
            ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ ⊗ₜ[ℤ]
            (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) :=
        TensorProduct.smul_tmul' r _ _
      rw [hsub, htm, map_zsmul, map_zsmul, ← ModularSymbols.symbol_apply,
        cuspOrbitBoundary_symbol]
      simp [cuspOrbitProjLocal, smul_sub]
  have hD0 : ModularSymbols.degree ℤ D.1 = 0 := ModularSymbols.mem_degreeZero_iff.mp D.2
  have hDeq : (⟨D.1 - MonoidAlgebra.single (∞ : OnePoint ℚ) (ModularSymbols.degree ℤ D.1),
      hmem D.1⟩ : ModularSymbols.degreeZero ℤ) = D :=
    Subtype.ext (by simp [hD0])
  simpa [hDeq, hD0] using hind D.1

/-- Surjectivity of `maninKerHom Γ : Additive ↥Γ →+ ker(cuspOrbitBoundary ℤ Γ)` for every subgroup
$\Gamma \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem maninKerHom_surjective_of_subgroup (Γ : Subgroup SL(2, ℤ)) :
    Function.Surjective (maninKerHom Γ) := by
  rintro ⟨x, hx⟩
  let ρ := (ModularSymbols.symbolRep ℤ 0).comp Γ.subtype
  obtain ⟨t, ht⟩ := Representation.Coinvariants.mk_surjective ρ x
  have htm (t₀ : ModularSymbols.degreeZero ℤ ⊗[ℤ] MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) :
      ∃ D : ModularSymbols.degreeZero ℤ,
        Representation.Coinvariants.mk ρ t₀ =
          Representation.Coinvariants.mk ρ
            (D ⊗ₜ[ℤ] (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) := by
    induction t₀ using TensorProduct.inductionOn with
    | tmul D P =>
      refine ⟨ModularSymbols.evalCusp ℤ 0 (∞ : OnePoint ℚ) P • D, ?_⟩
      congr 1
      conv_lhs => rw [eq_evalCusp_smul_one_local P]
      exact (TensorProduct.smul_tmul _ D _).symm
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨D₁, h₁⟩ := ih₁; obtain ⟨D₂, h₂⟩ := ih₂
      exact ⟨D₁ + D₂, by rw [map_add, h₁, h₂, add_tmul, map_add]⟩
  obtain ⟨D, hD⟩ := htm t
  have hD_ker : cuspOrbitProjLocal Γ D.1 = 0 := by
    rw [← cuspOrbitBoundary_mk_tmul_one Γ D, ← hD, ht]
    exact LinearMap.mem_ker.mp hx
  have hsubMem (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
      E - cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ E) ∈ ModularSymbols.degreeZero ℤ := by
    induction E using MonoidAlgebra.induction_linear with
    | zero => simp
    | add E₁ E₂ ih₁ ih₂ => rw [map_add, map_add, add_sub_add_comm]; exact add_mem ih₁ ih₂
    | single α r =>
      simp [cuspOrbitProjLocal, cuspOutLiftLocal, ModularSymbols.mem_degreeZero_iff]
  have hex (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
      ∃ g : Additive ↥Γ, (maninKerHom Γ g).1 = Representation.Coinvariants.mk _
        ((⟨E - cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ E), hsubMem E⟩ :
          ModularSymbols.degreeZero ℤ) ⊗ₜ[ℤ]
          (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) := by
    induction E using MonoidAlgebra.induction_linear with
    | zero =>
      have h0 : (⟨(0 : MonoidAlgebra ℤ (OnePoint ℚ)) -
          cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ 0), hsubMem 0⟩ :
          ModularSymbols.degreeZero ℤ) = 0 := Subtype.ext (by simp)
      exact ⟨0, by rw [map_zero, ZeroMemClass.coe_zero, h0, zero_tmul, map_zero]⟩
    | add E₁ E₂ ih₁ ih₂ =>
      obtain ⟨g₁, hg₁⟩ := ih₁; obtain ⟨g₂, hg₂⟩ := ih₂
      have hsub : (⟨E₁ + E₂ - cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ (E₁ + E₂)),
            hsubMem (E₁ + E₂)⟩ : ModularSymbols.degreeZero ℤ) =
          ⟨E₁ - cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ E₁), hsubMem E₁⟩ +
          ⟨E₂ - cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ E₂), hsubMem E₂⟩ :=
        Subtype.ext (by simp [add_sub_add_comm])
      exact ⟨g₁ + g₂, by rw [map_add, AddMemClass.coe_add, hg₁, hg₂, hsub, add_tmul, map_add]⟩
    | single α r =>
      have hsub : (⟨MonoidAlgebra.single α r -
            cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ (MonoidAlgebra.single α r)), hsubMem _⟩ :
            ModularSymbols.degreeZero ℤ) =
          r • ⟨MonoidAlgebra.single α 1 -
            MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out 1,
            ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ := by
        apply Subtype.ext
        simp [cuspOrbitProjLocal, cuspOutLiftLocal, smul_sub]
      have htm : (r • (⟨MonoidAlgebra.single α 1 -
            MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out 1,
            ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ : ModularSymbols.degreeZero ℤ))
          ⊗ₜ[ℤ] (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0) =
          r • (⟨MonoidAlgebra.single α 1 -
            MonoidAlgebra.single (Quotient.mk'' α : CuspOrbitQ Γ).out 1,
            ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ ⊗ₜ[ℤ]
            (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) :=
        TensorProduct.smul_tmul' r _ _
      refine ⟨r • Additive.ofMul (cuspLiftLocal Γ α), ?_⟩
      rw [map_zsmul, AddSubgroupClass.coe_zsmul, hsub, htm, map_zsmul]
      refine congrArg (r • ·) ?_
      change ModularSymbols.symbol Γ
          (Matrix.SpecialLinearGroup.mapGL ℚ (cuspLiftLocal Γ α).1 • (∞ : OnePoint ℚ))
          (∞ : OnePoint ℚ) 1 = _
      rw [← ModularSymbols.symbol_apply]
      have hsym := (symbol_mapGL_smul_sub_eq_infty_local Γ (cuspLiftLocal Γ α)
        (Quotient.mk'' α : CuspOrbitQ Γ).out).symm
      rw [cuspLiftLocal_smul Γ α] at hsym; exact hsym
  obtain ⟨g, hg⟩ := hex D.1
  have hD_eq : (⟨D.1 - cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ D.1), hsubMem D.1⟩ :
      ModularSymbols.degreeZero ℤ) = D :=
    Subtype.ext (by change D.1 - cuspOutLiftLocal Γ (cuspOrbitProjLocal Γ D.1) = D.1
                    rw [hD_ker, map_zero, sub_zero])
  exact ⟨g, Subtype.ext (by rw [hg, hD_eq, ← hD, ht])⟩

/-- Canonical $R$-linear inclusion $H^1_!(Y_1(L)(\mathbb{C}), R) \hookrightarrow
H^1_B(Y_1(L)(\mathbb{C}), R)$ induced by the Manin homomorphism $\gamma \mapsto \{\gamma\infty,
\infty\}$. -/
@[expose]
def parabolicBettiToOpen (L : ℕ) (R : Type*) [CommRing R] :
    ParabolicBettiH1 L R →ₗ[R] OpenBettiH1 L R where
  toFun φ := φ.toAddMonoidHom.comp (maninKerHom (Gamma1 L))
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl
  map_smul' _ _ := AddMonoidHom.ext fun _ ↦ rfl

@[simp]
theorem parabolicBettiToOpen_apply (L : ℕ) (R : Type*) [CommRing R]
    (φ : ParabolicBettiH1 L R) (g : Additive ↥(Gamma1 L)) :
    parabolicBettiToOpen L R φ g = φ (maninKerHom (Gamma1 L) g) :=
  rfl

/-- `parabolicBettiToOpen L R` is injective for every level $L$ and ring $R$. -/
theorem parabolicBettiToOpen_injective (L : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (parabolicBettiToOpen L R) := by
  intro φ₁ φ₂ h
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := maninKerHom_surjective_of_subgroup (Gamma1 L) x
  exact DFunLike.congr_fun h g

/-- Exact characterization of the range of `parabolicBettiToOpen L R`: an open Betti class lies in
parabolic Betti cohomology if and only if it vanishes on every parabolic element of $\Gamma_1(L)$.
-/
theorem mem_range_parabolicBettiToOpen_iff (L : ℕ) (R : Type*) [CommRing R]
    (ψ : OpenBettiH1 L R) :
    ψ ∈ LinearMap.range (parabolicBettiToOpen L R) ↔
      ψ ∈ parabolicAddHomSubgroup (Gamma1 L) R := by
  constructor
  · rintro ⟨φ, rfl⟩ γ α hα
    have h0 : maninKerHom (Gamma1 L) (Additive.ofMul γ) = 0 := Subtype.ext <| by
      change ModularSymbols.symbol (Gamma1 L)
        (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1 = 0
      rw [← symbol_mapGL_smul_sub_eq_infty_local (Gamma1 L) γ α, hα, ModularSymbols.symbol_self,
        LinearMap.zero_apply]
    simp [parabolicBettiToOpen_apply, h0]
  · intro hpar
    let χ : parabolicAddHomSubgroup (Gamma1 L) R := ⟨ψ, hpar⟩
    let fDiv : MonoidAlgebra ℤ (OnePoint ℚ) →ₗ[ℤ] R :=
      Finsupp.linearCombination ℤ (fun α ↦ ψ (Additive.ofMul (cuspLiftLocal (Gamma1 L) α))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
    let extHom : TauCeti.ModularSymbols ℤ (Gamma1 L) 0 →ₗ[ℤ] R :=
      Representation.Coinvariants.lift _
        ((TensorProduct.rid ℤ R).toLinearMap ∘ₗ
          TensorProduct.map (fDiv ∘ₗ (ModularSymbols.degreeZero ℤ).subtype)
            (ModularSymbols.evalCusp ℤ 0 (∞ : OnePoint ℚ)))
        fun δ ↦ TensorProduct.ext' fun D P ↦ by
          simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
            Subgroup.coe_subtype, ModularSymbols.symbolRep_tmul, TensorProduct.map_tmul,
            LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Submodule.coe_subtype,
            ModularSymbols.coe_degreeZeroRep_apply, ModularSymbols.binaryFormSLRep_apply,
            binaryFormRep_zero_apply_local]
          congr 1
          have hdeg0 : ModularSymbols.degree ℤ D.1 = 0 := ModularSymbols.mem_degreeZero_iff.mp D.2
          have hsumD (E : MonoidAlgebra ℤ (OnePoint ℚ)) :
              fDiv (ModularSymbols.divisorRep ℤ δ.1 E) =
                ModularSymbols.degree ℤ E • ψ (Additive.ofMul δ) + fDiv E := by
            induction E using MonoidAlgebra.induction_linear with
            | zero => simp
            | add E₁ E₂ ih₁ ih₂ =>
              rw [map_add, map_add, ih₁, ih₂, map_add, add_zsmul, map_add]; abel
            | single α r =>
              simp only [fDiv]
              have hstep : ψ (Additive.ofMul
                  (cuspLiftLocal (Gamma1 L) (Matrix.SpecialLinearGroup.mapGL ℚ δ.1 • α))) =
                  ψ (Additive.ofMul δ) + ψ (Additive.ofMul (cuspLiftLocal (Gamma1 L) α)) :=
                parabolic_cuspLiftLocal_smul χ δ α
              simp [hstep]
          rw [hsumD D.1, hdeg0, zero_smul, zero_add]
    refine ⟨extHom.comp (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))).subtype,
      AddMonoidHom.ext fun g ↦ ?_⟩
    let γ := Additive.toMul g
    have h1 : ModularSymbols.evalCusp ℤ 0 (∞ : OnePoint ℚ) 1 = 1 := by
      rw [ModularSymbols.evalCusp_infty]; simp
    change extHom (ModularSymbols.symbol (Gamma1 L)
      (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1) =
      ψ (Additive.ofMul γ)
    have hlift : extHom (ModularSymbols.symbol (Gamma1 L)
        (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1) =
        ((TensorProduct.rid ℤ R).toLinearMap ∘ₗ
          TensorProduct.map (fDiv ∘ₗ (ModularSymbols.degreeZero ℤ).subtype)
            (ModularSymbols.evalCusp ℤ 0 (∞ : OnePoint ℚ)))
          ((⟨MonoidAlgebra.single (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) 1 -
              MonoidAlgebra.single (∞ : OnePoint ℚ) 1,
            ModularSymbols.single_sub_single_mem_degreeZero _ _⟩ :
              ModularSymbols.degreeZero ℤ) ⊗ₜ[ℤ]
            (1 : MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 0)) := by
      rw [ModularSymbols.symbol_apply]
      exact Representation.Coinvariants.lift_mk _ _ _ _
    rw [hlift]
    have hstep : ψ (Additive.ofMul
        (cuspLiftLocal (Gamma1 L) (Matrix.SpecialLinearGroup.mapGL ℚ γ.1 • (∞ : OnePoint ℚ)))) =
        ψ (Additive.ofMul γ) + ψ (Additive.ofMul (cuspLiftLocal (Gamma1 L) (∞ : OnePoint ℚ))) :=
      parabolic_cuspLiftLocal_smul χ γ (∞ : OnePoint ℚ)
    simp [fDiv, h1, hstep]

/-- Canonical $R$-linear map from cuspidal boundary cohomology to compactly supported Betti
cohomology, induced by precomposition with `cuspOrbitBoundary`. -/
@[expose]
def boundaryToCompactSupport (L : ℕ) (R : Type*) [CommRing R] :
    BoundaryBettiH1 L R →ₗ[R] CompactSupportBettiH1 L R where
  toFun ψ := ψ.comp (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)))
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp]
theorem boundaryToCompactSupport_apply (L : ℕ) (R : Type*) [CommRing R]
    (ψ : BoundaryBettiH1 L R) (x : TauCeti.ModularSymbols ℤ (Gamma1 L) 0) :
    boundaryToCompactSupport L R ψ x =
      ψ (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x) :=
  rfl

/-- Canonical $R$-linear restriction from compactly supported Betti cohomology to parabolic Betti
cohomology. -/
@[expose]
def compactSupportToParabolic (L : ℕ) (R : Type*) [CommRing R] :
    CompactSupportBettiH1 L R →ₗ[R] ParabolicBettiH1 L R where
  toFun φ := φ.comp (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))).subtype
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp]
theorem compactSupportToParabolic_apply (L : ℕ) (R : Type*) [CommRing R]
    (φ : CompactSupportBettiH1 L R)
    (x : LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :
    compactSupportToParabolic L R φ x = φ x.1 :=
  rfl

/-- `boundaryToCompactSupport L R` is injective for every level $L$ and ring $R$. -/
theorem boundaryToCompactSupport_injective (L : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (boundaryToCompactSupport L R) := by
  intro ψ₁ ψ₂ h
  refine LinearMap.ext fun ⟨y, x, hx⟩ ↦ ?_
  have hApp := LinearMap.congr_fun h x
  have hEq : LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x = ⟨y, x, hx⟩ :=
    Subtype.ext hx
  simpa only [boundaryToCompactSupport_apply, hEq] using hApp

/-- `range (cuspOrbitBoundary ℤ (Gamma1 L))` is a finite free (hence projective) $\mathbb{Z}$-module
for every positive level $L$. -/
theorem projective_range_cuspOrbitBoundary (L : ℕ) [NeZero L] :
    Module.Projective ℤ (LinearMap.range (cuspOrbitBoundary ℤ (Gamma1 L))) := by
  have _ : (Gamma1 L).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)
  have _ : Module.Finite ℤ (LinearMap.range (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    Module.Finite.range (cuspOrbitBoundary ℤ (Gamma1 L))
  have _ : Module.IsTorsionFree ℤ (LinearMap.range (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    inferInstance
  have _ : Module.Free ℤ (LinearMap.range (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    Module.free_of_finite_type_torsion_free'
  exact Module.Projective.of_free

/-- Exactness of the compactly-supported to parabolic Betti cohomology sequence
$0 \to H^1_{\partial}(Y_1(L), R) \to H^1_c(Y_1(L), R) \to H^1_!(Y_1(L), R) \to 0$
over every commutative ring $R$ for every level $L \ge 1$. -/
theorem exact_boundary_compactSupport_parabolic (L : ℕ) [NeZero L] (R : Type*) [CommRing R] :
    Function.Injective (boundaryToCompactSupport L R) ∧
      LinearMap.range (boundaryToCompactSupport L R) =
        LinearMap.ker (compactSupportToParabolic L R) ∧
      Function.Surjective (compactSupportToParabolic L R) := by
  refine ⟨boundaryToCompactSupport_injective L R, ?_, ?_⟩
  · ext φ
    constructor
    · rintro ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun x ↦ ?_
      simp only [compactSupportToParabolic_apply, boundaryToCompactSupport_apply,
        LinearMap.zero_apply]
      have h0 : LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x.1 = 0 :=
        Subtype.ext (LinearMap.mem_ker.mp x.2)
      rw [h0, map_zero]
    · intro hker
      rw [LinearMap.mem_ker] at hker
      have hkill : LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)) ≤ LinearMap.ker φ := by
        intro x hx
        exact LinearMap.congr_fun hker ⟨x, hx⟩
      have hq : ∀ x₁ x₂, cuspOrbitBoundary ℤ (Gamma1 L) x₁ =
          cuspOrbitBoundary ℤ (Gamma1 L) x₂ → φ x₁ = φ x₂ := by
        intro x₁ x₂ heq
        have hsub : x₁ - x₂ ∈ LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)) := by
          rw [LinearMap.mem_ker, map_sub, heq, sub_self]
        have hφ0 : φ (x₁ - x₂) = 0 := hkill hsub
        rwa [map_sub, sub_eq_zero] at hφ0
      let ψ : BoundaryBettiH1 L R :=
        { toFun := fun y ↦ φ y.2.choose
          map_add' := fun y₁ y₂ ↦ by
            rw [← map_add]
            apply hq
            have h12 : cuspOrbitBoundary ℤ (Gamma1 L) (y₁ + y₂).2.choose = (y₁ + y₂).1 :=
              (y₁ + y₂).2.choose_spec
            rw [map_add, y₁.2.choose_spec, y₂.2.choose_spec, h12]
            rfl
          map_smul' := fun k y ↦ by
            rw [RingHom.id_apply, ← map_smul]
            apply hq
            have hky : cuspOrbitBoundary ℤ (Gamma1 L) (k • y).2.choose = (k • y).1 :=
              (k • y).2.choose_spec
            rw [map_smul, y.2.choose_spec, hky]
            rfl }
      refine ⟨ψ, LinearMap.ext fun x ↦ ?_⟩
      change φ (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x).2.choose = φ x
      apply hq
      exact (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x).2.choose_spec
  · intro φ
    have _ : Module.Projective ℤ (LinearMap.range (cuspOrbitBoundary ℤ (Gamma1 L))) :=
      projective_range_cuspOrbitBoundary L
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L))) LinearMap.id
      (LinearMap.surjective_rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)))
    let projKer : TauCeti.ModularSymbols ℤ (Gamma1 L) 0 →ₗ[ℤ]
        LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)) :=
      { toFun := fun x ↦
          ⟨x - s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x), by
            rw [LinearMap.mem_ker, map_sub]
            have hxs := congrArg Subtype.val
              (LinearMap.congr_fun hs (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x))
            change cuspOrbitBoundary ℤ (Gamma1 L)
              (s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x)) =
              cuspOrbitBoundary ℤ (Gamma1 L) x at hxs
            rw [hxs, sub_self]⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          change x + y - s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) (x + y)) =
            (x - s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x)) +
              (y - s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) y))
          rw [map_add, map_add]; abel
        map_smul' := fun r x ↦ Subtype.ext <| by
          change r • x - s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) (r • x)) =
            r • (x - s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x))
          rw [map_smul, map_smul, smul_sub] }
    refine ⟨φ.comp projKer, LinearMap.ext fun x ↦ ?_⟩
    simp only [compactSupportToParabolic_apply, LinearMap.comp_apply]
    congr 1
    apply Subtype.ext
    have h0 : LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x.1 = 0 :=
      Subtype.ext (LinearMap.mem_ker.mp x.2)
    change x.1 - s (LinearMap.rangeRestrict (cuspOrbitBoundary ℤ (Gamma1 L)) x.1) = x.1
    rw [h0, map_zero, sub_zero]

/-- For every level $L \ge 4$ and commutative ring $R$, `ParabolicBettiH1 L R` is a finite free
$R$-module. -/
theorem moduleFree_parabolicBettiH1 (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (R : Type*) [CommRing R] :
    Module.Finite R (ParabolicBettiH1 L R) ∧ Module.Free R (ParabolicBettiH1 L R) := by
  have _ : (Gamma1 L).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)
  have _ : Module.Finite ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have _ : Module.Free ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    moduleFree_ker_cuspOrbitBoundary_gamma1 h4
  let b := Module.Free.chooseBasis ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)))
  let ι := Module.Free.ChooseBasisIndex ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)))
  have _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ _
  let e : ParabolicBettiH1 L R ≃ₗ[R] (ι → R) :=
    { toFun := fun φ i ↦ φ (b i)
      invFun := fun f ↦ b.constr ℤ f
      left_inv := fun φ ↦ b.ext fun i ↦ by simp
      right_inv := fun f ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

/-- Scalar-extension isomorphism
$\mathbb{Q}_p \otimes_{\mathbb{Z}_p} H^1_!(Y_1(L)(\mathbb{C}), \mathbb{Z}_p) \simeq_{\mathbb{Q}_p}
H^1_!(Y_1(L)(\mathbb{C}), \mathbb{Q}_p)$ for every level $L \ge 1$ and prime $p$. -/
@[expose]
def parabolicBettiBaseChangeEquiv (p L : ℕ) [Fact p.Prime] [NeZero L] :
    ℚ_[p] ⊗[ℤ_[p]] ParabolicBettiH1 L ℤ_[p] ≃ₗ[ℚ_[p]] ParabolicBettiH1 L ℚ_[p] := by
  have _ : (Gamma1 L).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)
  have _ : Module.Finite ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact padicTensorHomIntEquivHomPadic p (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)))

@[simp]
theorem parabolicBettiBaseChangeEquiv_tmul (p L : ℕ) [Fact p.Prime] [NeZero L]
    (q : ℚ_[p]) (φ : ParabolicBettiH1 L ℤ_[p])
    (x : LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :
    parabolicBettiBaseChangeEquiv p L (q ⊗ₜ[ℤ_[p]] φ) x = q * (φ x : ℚ_[p]) := by
  have _ : (Gamma1 L).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)
  have _ : Module.Finite ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact padicTensorHomIntEquivHomPadic_tmul p q φ x

end BettiCohomologySpaces

/-! ### Section 2: Concrete Betti Hecke, Diamond, Atkin--Lehner, and Conjugation Operators -/

section BettiOperators

/-- $\Gamma_1(L)$ is stable under conjugation by $J = \mathrm{diag}(-1, 1)$. -/
theorem gamma1_conjJ_mem (L : ℕ) : ∀ γ ∈ Gamma1 L, γ.conjJ ∈ Gamma1 L := by
  intro γ hγ
  rw [Gamma1_mem] at hγ ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa only [coe_conjJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hγ.1
  · simpa only [coe_conjJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hγ.2.1
  · simpa only [coe_conjJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg, neg_eq_zero] using hγ.2.2

/-- Conjugation by $J = \mathrm{diag}(-1, 1)$ as an involutive group automorphism of $\Gamma_1(L)$.
-/
@[expose]
def gamma1ConjJHom (L : ℕ) : ↥(Gamma1 L) →* ↥(Gamma1 L) where
  toFun γ := ⟨γ.1.conjJ, gamma1_conjJ_mem L γ.1 γ.2⟩
  map_one' := Subtype.ext conjJ_one
  map_mul' γ₁ γ₂ := Subtype.ext (conjJ_mul γ₁.1 γ₂.1)

@[simp]
theorem gamma1ConjJHom_apply_val (L : ℕ) (γ : ↥(Gamma1 L)) :
    (gamma1ConjJHom L γ).1 = γ.1.conjJ :=
  rfl

@[simp]
theorem gamma1ConjJHom_involutive (L : ℕ) (γ : ↥(Gamma1 L)) :
    gamma1ConjJHom L (gamma1ConjJHom L γ) = γ :=
  Subtype.ext (conjJ_conjJ γ.1)

private lemma starMatrix_eq_diag : starMatrix = !![-1, 0; 0, 1] := by
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) ?_
  have hJ := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) map_starGL_eq_J
  ext i j
  have hij := congrFun (congrFun hJ i) j
  fin_cases i <;> fin_cases j <;> simpa [coe_starGL, UpperHalfPlane.J] using hij

private lemma starGL_mul_mapGL_eq (γ : SL(2, ℤ)) :
    starGL * mapGL ℚ γ = mapGL ℚ (conjJ γ) * starGL := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_starGL, starMatrix_eq_diag, coe_conjJ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma starInvolution_maninKerHom_val (L : ℕ) (γ : ↥(Gamma1 L)) :
    starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0
        (maninKerHom (Gamma1 L) (Additive.ofMul γ)).1 =
      (maninKerHom (Gamma1 L) (Additive.ofMul (gamma1ConjJHom L γ))).1 := by
  change starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0
      (symbol (Gamma1 L) (mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1) = _
  rw [starInvolution_symbol, starGL_smul_infty, ← mul_smul, starGL_mul_mapGL_eq, mul_smul,
    starGL_smul_infty, binaryFormRep_zero_eq_one, one_apply_eq_self]
  rfl

/-- The complex-conjugation involution `starInvolution` restricted to weight-$2$ cuspidal modular
symbols $\ker(\partial_{\Gamma_1(L)})$. -/
@[expose]
def cuspidalStarSymbol (L : ℕ) :
    Module.End ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) where
  toFun x :=
    ⟨starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0 x.1, by
      obtain ⟨g, hg⟩ := maninKerHom_surjective_of_subgroup (Gamma1 L) x
      rw [← hg, ← Equiv.apply_symm_apply Additive.ofMul g]
      change starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0
          (maninKerHom (Gamma1 L) (Additive.ofMul (Additive.toMul g))).1 ∈
        LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))
      rw [starInvolution_maninKerHom_val L (Additive.toMul g)]
      exact (maninKerHom (Gamma1 L) _).2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp]
theorem cuspidalStarSymbol_val (L : ℕ) (x : LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :
    (cuspidalStarSymbol L x).1 = starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0 x.1 :=
  rfl

theorem cuspidalStarSymbol_maninKerHom (L : ℕ) (γ : ↥(Gamma1 L)) :
    cuspidalStarSymbol L (maninKerHom (Gamma1 L) (Additive.ofMul γ)) =
      maninKerHom (Gamma1 L) (Additive.ofMul (gamma1ConjJHom L γ)) :=
  Subtype.ext (starInvolution_maninKerHom_val L γ)

theorem cuspidalStarSymbol_sq (L : ℕ) :
    cuspidalStarSymbol L ∘ₗ cuspidalStarSymbol L = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0
      (starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0 x.1) = x.1
  exact LinearMap.congr_fun
    (starInvolution_comp_starInvolution (Gamma1 L) (gamma1_conjJ_mem L) 0) x.1

theorem cuspidalStarSymbol_comm_hecke (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L) :
    cuspidalStarSymbol L ∘ₗ cuspidalHeckeT hℓ hℓL =
      cuspidalHeckeT hℓ hℓL ∘ₗ cuspidalStarSymbol L := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ← GaloisRepresentation.ModularNewform.AnalyticHeckeSpan.kerHeckeT_eq_cuspidalHeckeT hℓ hℓL,
    coe_kerHeckeT_apply]
  change starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0 (kerHeckeT L ℓ x).1 =
    heckeTSymbol ℤ 0 L ℓ (starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0 x.1)
  rw [coe_kerHeckeT_apply]
  exact LinearMap.congr_fun
    (commute_starInvolution_heckeTSymbol ℤ 0 L ℓ (gamma1_conjJ_mem L)) x.1

theorem cuspidalStarSymbol_comm_diamond (L : ℕ) [NeZero L] (u : (ZMod L)ˣ) :
    cuspidalStarSymbol L ∘ₗ cuspidalDiamondSymbol u =
      cuspidalDiamondSymbol u ∘ₗ cuspidalStarSymbol L := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ← GaloisRepresentation.ModularNewform.AnalyticHeckeSpan.kerDiamond_eq_cuspidalDiamondSymbol u,
    coe_kerDiamond_apply]
  change starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0 (kerDiamond L u x).1 =
    diamondSymbol ℤ 0 L u (starInvolution ℤ (Gamma1 L) (gamma1_conjJ_mem L) 0 x.1)
  rw [coe_kerDiamond_apply]
  exact LinearMap.congr_fun
    (commute_starInvolution_diamondSymbol ℤ 0 L (gamma1_conjJ_mem L) u) x.1

/-- The integral Fricke matrix $W_L = \begin{pmatrix} 0 & -1 \\ L & 0 \end{pmatrix}$. -/
@[expose]
def frickeIntMatrix (L : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; (L : ℤ), 0]

/-- `frickeIntMatrix L` satisfies `IsAtkinLehnerMatrix L L` for every level $L$. -/
theorem isAtkinLehnerMatrix_frickeIntMatrix (L : ℕ) :
    IsAtkinLehnerMatrix L L (frickeIntMatrix L) :=
  TauCeti.isAtkinLehnerMatrix_fricke

/-- Conjugation by the Fricke matrix $W_L$ on $\Gamma_1(L)$ (an involutive group automorphism for
$L \ge 1$). -/
@[expose]
def gamma1FrickeHom (L : ℕ) : ↥(Gamma1 L) →* ↥(Gamma1 L) :=
  TauCeti.frickeConjGamma1

@[simp]
theorem gamma1FrickeHom_apply_val (L : ℕ) (γ : ↥(Gamma1 L)) :
    (gamma1FrickeHom L γ).1 = frickeConjSL ⟨γ.1, Gamma1_in_Gamma0 L γ.2⟩ :=
  TauCeti.coe_frickeConjGamma1 γ

@[simp]
theorem gamma1FrickeHom_involutive (L : ℕ) [NeZero L] (γ : ↥(Gamma1 L)) :
    gamma1FrickeHom L (gamma1FrickeHom L γ) = γ := by
  apply Subtype.ext
  ext i j
  have hc : (L : ℤ) ∣ γ.1 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp (Gamma1_in_Gamma0 L γ.2))
  obtain ⟨k, hk⟩ := hc
  have hL0 : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne L)
  have hdiv2 : -((L : ℤ) * γ.1 0 1) / (L : ℤ) = -γ.1 0 1 := by
    rw [show -((L : ℤ) * γ.1 0 1) = (L : ℤ) * (-γ.1 0 1) by ring, Int.mul_ediv_cancel_left _ hL0]
  fin_cases i <;> fin_cases j
  · simp [gamma1FrickeHom_apply_val, coe_frickeConjSL]
  · simp [gamma1FrickeHom_apply_val, coe_frickeConjSL, hdiv2]
  · simp [gamma1FrickeHom_apply_val, coe_frickeConjSL, hk, Int.mul_ediv_cancel_left k hL0]
  · simp [gamma1FrickeHom_apply_val, coe_frickeConjSL]

private lemma frickeGLRat_mul_mapGL (L : ℕ) [NeZero L] (γ : ↥(Gamma1 L)) :
    atkinLehnerGLRat (Nat.pos_of_ne_zero (NeZero.ne L)) (isAtkinLehnerMatrix_frickeIntMatrix L) *
        mapGL ℚ γ.1 =
      mapGL ℚ (gamma1FrickeHom L γ).1 *
        atkinLehnerGLRat (Nat.pos_of_ne_zero (NeZero.ne L))
          (isAtkinLehnerMatrix_frickeIntMatrix L) := by
  have hc : (L : ℤ) ∣ γ.1 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp (Gamma1_in_Gamma0 L γ.2))
  obtain ⟨k, hk⟩ := hc
  ext i j
  fin_cases i <;> fin_cases j
  · simp [coe_atkinLehnerGLRat, frickeIntMatrix, gamma1FrickeHom_apply_val, coe_frickeConjSL,
      Matrix.mul_apply, Fin.sum_univ_two, hk]
  · simp [coe_atkinLehnerGLRat, frickeIntMatrix, gamma1FrickeHom_apply_val, coe_frickeConjSL,
      Matrix.mul_apply, Fin.sum_univ_two]
  · simp [coe_atkinLehnerGLRat, frickeIntMatrix, gamma1FrickeHom_apply_val, coe_frickeConjSL,
      Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [coe_atkinLehnerGLRat, frickeIntMatrix, gamma1FrickeHom_apply_val, coe_frickeConjSL,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma symbol_smul_sub_eq_infty_fricke (L : ℕ) (γ : ↥(Gamma1 L))
    (α : OnePoint ℚ) :
    symbol (Gamma1 L) (mapGL ℚ γ.1 • α) α
        (1 : homogeneousSubmodule (Fin 2) ℤ 0) =
      symbol (Gamma1 L) (mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1 := by
  have h1 := LinearMap.congr_fun
    (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) (Gamma1 L)
      (mapGL ℚ γ.1 • α) (mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ)) 1
  have h2 := LinearMap.congr_fun
    (ModularSymbols.symbol_add_symbol (R := ℤ) (w := 0) (Gamma1 L)
      (mapGL ℚ γ.1 • α) α (∞ : OnePoint ℚ)) 1
  simp only [LinearMap.add_apply] at h1 h2
  have hinv : symbol (Gamma1 L) (mapGL ℚ γ.1 • α) (mapGL ℚ γ.1 • (∞ : OnePoint ℚ))
      (1 : homogeneousSubmodule (Fin 2) ℤ 0) =
      symbol (Gamma1 L) α (∞ : OnePoint ℚ) 1 := by
    have hact := ModularSymbols.symbol_mapGL_smul (R := ℤ) (w := 0) (Gamma1 L) γ.2 α
      (∞ : OnePoint ℚ) (1 : homogeneousSubmodule (Fin 2) ℤ 0)
    simpa only [binaryFormRep_zero_eq_one, one_apply_eq_self] using hact
  rw [hinv] at h1
  have h3 : symbol (Gamma1 L) (mapGL ℚ γ.1 • α) α (1 : homogeneousSubmodule (Fin 2) ℤ 0) +
      symbol (Gamma1 L) α (∞ : OnePoint ℚ) 1 =
      symbol (Gamma1 L) α (∞ : OnePoint ℚ) 1 +
      symbol (Gamma1 L) (mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1 := by
    rw [h2, ← h1]
  rw [add_comm (symbol (Gamma1 L) α (∞ : OnePoint ℚ) 1)] at h3
  exact add_right_cancel h3

private lemma atkinLehnerSymbolGamma1_fricke_maninKerHom_val (L : ℕ) [NeZero L]
    (γ : ↥(Gamma1 L)) :
    atkinLehnerSymbolGamma1 ℤ 0 (Nat.pos_of_ne_zero (NeZero.ne L)) dvd_rfl
        (isAtkinLehnerMatrix_frickeIntMatrix L)
        (maninKerHom (Gamma1 L) (Additive.ofMul γ)).1 =
      (maninKerHom (Gamma1 L) (Additive.ofMul (gamma1FrickeHom L γ))).1 := by
  change atkinLehnerSymbolGamma1 ℤ 0 (Nat.pos_of_ne_zero (NeZero.ne L)) dvd_rfl
      (isAtkinLehnerMatrix_frickeIntMatrix L)
      (symbol (Gamma1 L) (mapGL ℚ γ.1 • (∞ : OnePoint ℚ)) (∞ : OnePoint ℚ) 1) = _
  rw [atkinLehnerSymbolGamma1_symbol, ← mul_smul, frickeGLRat_mul_mapGL, mul_smul,
    binaryFormRep_zero_eq_one, one_apply_eq_self]
  exact symbol_smul_sub_eq_infty_fricke L (gamma1FrickeHom L γ) _

/-- The Fricke / Atkin--Lehner involution $W_L$ restricted to weight-$2$ cuspidal modular symbols
$\ker(\partial_{\Gamma_1(L)})$. -/
@[expose]
def cuspidalFrickeSymbol (L : ℕ) [NeZero L] :
    Module.End ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) where
  toFun x :=
    ⟨atkinLehnerSymbolGamma1 ℤ 0 (Nat.pos_of_ne_zero (NeZero.ne L)) dvd_rfl
        (isAtkinLehnerMatrix_frickeIntMatrix L) x.1, by
      obtain ⟨g, hg⟩ := maninKerHom_surjective_of_subgroup (Gamma1 L) x
      rw [← hg, ← Equiv.apply_symm_apply Additive.ofMul g]
      change atkinLehnerSymbolGamma1 ℤ 0 (Nat.pos_of_ne_zero (NeZero.ne L)) dvd_rfl
          (isAtkinLehnerMatrix_frickeIntMatrix L)
          (maninKerHom (Gamma1 L) (Additive.ofMul (Additive.toMul g))).1 ∈
        LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))
      rw [atkinLehnerSymbolGamma1_fricke_maninKerHom_val L (Additive.toMul g)]
      exact (maninKerHom (Gamma1 L) _).2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp]
theorem cuspidalFrickeSymbol_val (L : ℕ) [NeZero L]
    (x : LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :
    (cuspidalFrickeSymbol L x).1 =
      atkinLehnerSymbolGamma1 ℤ 0 (Nat.pos_of_ne_zero (NeZero.ne L)) dvd_rfl
        (isAtkinLehnerMatrix_frickeIntMatrix L) x.1 :=
  rfl

theorem cuspidalFrickeSymbol_maninKerHom (L : ℕ) [NeZero L] (γ : ↥(Gamma1 L)) :
    cuspidalFrickeSymbol L (maninKerHom (Gamma1 L) (Additive.ofMul γ)) =
      maninKerHom (Gamma1 L) (Additive.ofMul (gamma1FrickeHom L γ)) := by
  apply Subtype.ext
  rw [cuspidalFrickeSymbol_val]
  exact atkinLehnerSymbolGamma1_fricke_maninKerHom_val L γ

theorem cuspidalFrickeSymbol_sq (L : ℕ) [NeZero L] :
    cuspidalFrickeSymbol L ∘ₗ cuspidalFrickeSymbol L = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := maninKerHom_surjective_of_subgroup (Gamma1 L) x
  let γ := Additive.toMul g
  have hg : g = Additive.ofMul γ := (Equiv.apply_symm_apply Additive.ofMul g).symm
  rw [hg, LinearMap.comp_apply, LinearMap.id_apply,
    cuspidalFrickeSymbol_maninKerHom, cuspidalFrickeSymbol_maninKerHom,
    gamma1FrickeHom_involutive]

theorem cuspidalFrickeSymbol_comp_diamond (L : ℕ) [NeZero L] (d : (ZMod L)ˣ) :
    cuspidalFrickeSymbol L ∘ₗ cuspidalDiamondSymbol d =
      cuspidalDiamondSymbol d⁻¹ ∘ₗ cuspidalFrickeSymbol L := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have h := LinearMap.congr_fun
    (atkinLehnerSymbolGamma1_comp_diamondSymbol ℤ 0 (Nat.pos_of_ne_zero (NeZero.ne L)) dvd_rfl
      (isAtkinLehnerMatrix_frickeIntMatrix L) d) x.1
  have hinv : ((isAtkinLehnerMatrix_frickeIntMatrix L).isExactDivisor
      (NeZero.ne L) dvd_rfl).unitsInvPart d = d⁻¹ := by
    rw [TauCeti.Nat.IsExactDivisor.unitsInvPart_self]
    rfl
  rw [hinv] at h
  change (cuspidalFrickeSymbol L (cuspidalDiamondSymbol d x)).1 =
    (cuspidalDiamondSymbol d⁻¹ (cuspidalFrickeSymbol L x)).1
  have h1 : (cuspidalDiamondSymbol d x).1 = diamondSymbol ℤ 0 L d x.1 := by
    rw [← GaloisRepresentation.ModularNewform.AnalyticHeckeSpan.kerDiamond_eq_cuspidalDiamondSymbol,
      coe_kerDiamond_apply]
  have h2 : (cuspidalDiamondSymbol d⁻¹ (cuspidalFrickeSymbol L x)).1 =
      diamondSymbol ℤ 0 L d⁻¹ (cuspidalFrickeSymbol L x).1 := by
    rw [← GaloisRepresentation.ModularNewform.AnalyticHeckeSpan.kerDiamond_eq_cuspidalDiamondSymbol,
      coe_kerDiamond_apply]
  rw [cuspidalFrickeSymbol_val, h1, h2, cuspidalFrickeSymbol_val]
  exact h

private lemma gamma1FrickeHom_comm_conjJ (L : ℕ) [NeZero L] (γ : ↥(Gamma1 L)) :
    gamma1FrickeHom L (gamma1ConjJHom L γ) = gamma1ConjJHom L (gamma1FrickeHom L γ) := by
  apply Subtype.ext
  ext i j
  have hc : (L : ℤ) ∣ γ.1 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp (Gamma1_in_Gamma0 L γ.2))
  obtain ⟨k, hk⟩ := hc
  have hL0 : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne L)
  have hdiv : γ.1 1 0 / (L : ℤ) = k := by rw [hk, Int.mul_ediv_cancel_left _ hL0]
  have hdivNeg : -(γ.1 1 0) / (L : ℤ) = -k := by
    rw [hk, show -(↑L * k) = ↑L * (-k) by ring, Int.mul_ediv_cancel_left _ hL0]
  fin_cases i <;> fin_cases j
  · simp [gamma1ConjJHom_apply_val, gamma1FrickeHom_apply_val, coe_frickeConjSL, coe_conjJ]
  · simp [gamma1ConjJHom_apply_val, gamma1FrickeHom_apply_val, coe_frickeConjSL, coe_conjJ,
      hdiv, hdivNeg]
  · simp [gamma1ConjJHom_apply_val, gamma1FrickeHom_apply_val, coe_frickeConjSL, coe_conjJ]
  · simp [gamma1ConjJHom_apply_val, gamma1FrickeHom_apply_val, coe_frickeConjSL, coe_conjJ]

theorem cuspidalFrickeSymbol_comm_star (L : ℕ) [NeZero L] :
    cuspidalFrickeSymbol L ∘ₗ cuspidalStarSymbol L =
      cuspidalStarSymbol L ∘ₗ cuspidalFrickeSymbol L := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨g, rfl⟩ := maninKerHom_surjective_of_subgroup (Gamma1 L) x
  let γ := Additive.toMul g
  have hg : g = Additive.ofMul γ := (Equiv.apply_symm_apply Additive.ofMul g).symm
  rw [hg]
  calc
    (cuspidalFrickeSymbol L ∘ₗ cuspidalStarSymbol L) (maninKerHom (Gamma1 L) (Additive.ofMul γ))
      = cuspidalFrickeSymbol L (maninKerHom (Gamma1 L) (Additive.ofMul (gamma1ConjJHom L γ))) :=
          congrArg (cuspidalFrickeSymbol L) (cuspidalStarSymbol_maninKerHom L γ)
    _ = maninKerHom (Gamma1 L) (Additive.ofMul (gamma1FrickeHom L (gamma1ConjJHom L γ))) :=
          cuspidalFrickeSymbol_maninKerHom L (gamma1ConjJHom L γ)
    _ = maninKerHom (Gamma1 L) (Additive.ofMul (gamma1ConjJHom L (gamma1FrickeHom L γ))) :=
          congrArg (fun γ' ↦ maninKerHom (Gamma1 L) (Additive.ofMul γ'))
            (gamma1FrickeHom_comm_conjJ L γ)
    _ = cuspidalStarSymbol L (maninKerHom (Gamma1 L) (Additive.ofMul (gamma1FrickeHom L γ))) :=
          (cuspidalStarSymbol_maninKerHom L (gamma1FrickeHom L γ)).symm
    _ = (cuspidalStarSymbol L ∘ₗ cuspidalFrickeSymbol L)
          (maninKerHom (Gamma1 L) (Additive.ofMul γ)) :=
          (congrArg (cuspidalStarSymbol L) (cuspidalFrickeSymbol_maninKerHom L γ)).symm

/-- Betti Hecke operator $T_\ell$ on $H^1_!(Y_1(L)(\mathbb{C}), R)$ for every prime $\ell \nmid L$.
-/
@[expose]
def bettiHeckeOp (L ℓ : ℕ) [NeZero L] [NeZero ℓ] (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L)
    (R : Type*) [CommRing R] :
    Module.End R (ParabolicBettiH1 L R) :=
  dualPrecompLinearMap (R := R) (cuspidalHeckeT hℓ hℓL)

/-- Betti diamond operator $\langle d \rangle$ on $H^1_!(Y_1(L)(\mathbb{C}), R)$. -/
@[expose]
def bettiDiamondOp (L : ℕ) [NeZero L] (d : (ZMod L)ˣ) (R : Type*) [CommRing R] :
    Module.End R (ParabolicBettiH1 L R) :=
  dualPrecompLinearMap (R := R) (cuspidalDiamondSymbol d)

/-- Betti Atkin--Lehner / Fricke involution $w_L$ on $H^1_!(Y_1(L)(\mathbb{C}), R)$. -/
@[expose]
def bettiFrickeOp (L : ℕ) [NeZero L] (R : Type*) [CommRing R] :
    Module.End R (ParabolicBettiH1 L R) :=
  dualPrecompLinearMap (R := R) (cuspidalFrickeSymbol L)

/-- Betti complex conjugation $c_B$ (induced by $\tau \mapsto -\bar\tau$ /
$J = \mathrm{diag}(-1,1)$) on $H^1_!(Y_1(L)(\mathbb{C}), R)$. -/
@[expose]
def bettiComplexConj (L : ℕ) (R : Type*) [CommRing R] :
    Module.End R (ParabolicBettiH1 L R) :=
  dualPrecompLinearMap (R := R) (cuspidalStarSymbol L)

/-- Open Betti diamond operator on $H^1_B(Y_1(L)(\mathbb{C}), R)$. -/
@[expose]
def openBettiDiamondOp (L : ℕ) (d : (ZMod L)ˣ) (R : Type*) [CommRing R] :
    Module.End R (OpenBettiH1 L R) where
  toFun ψ :=
    ψ.comp
      { toFun := fun g ↦
          Additive.ofMul
            ⟨gamma0TwistOfUnit d * (Additive.toMul g).1 * (gamma0TwistOfUnit d)⁻¹,
              Gamma0_normalizes_Gamma1 ⟨gamma0TwistOfUnit d, gamma0TwistOfUnit_mem_Gamma0 d⟩
                (Additive.toMul g).1 (Additive.toMul g).2⟩
        map_zero' := by
          change Additive.ofMul _ = Additive.ofMul (1 : ↥(Gamma1 L))
          congr 1; apply Subtype.ext; simp
        map_add' := fun g₁ g₂ ↦ by
          change Additive.ofMul _ = Additive.ofMul (_ * _)
          congr 1; apply Subtype.ext; simp [mul_assoc] }
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl
  map_smul' _ _ := AddMonoidHom.ext fun _ ↦ rfl

/-- Open Betti Fricke / Atkin--Lehner operator on $H^1_B(Y_1(L)(\mathbb{C}), R)$ (an involution
for $L \ge 1$). -/
@[expose]
def openBettiFrickeOp (L : ℕ) (R : Type*) [CommRing R] :
    Module.End R (OpenBettiH1 L R) where
  toFun ψ := ψ.comp (gamma1FrickeHom L).toAdditive
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl
  map_smul' _ _ := AddMonoidHom.ext fun _ ↦ rfl

/-- Open Betti complex conjugation on $H^1_B(Y_1(L)(\mathbb{C}), R)$. -/
@[expose]
def openBettiComplexConj (L : ℕ) (R : Type*) [CommRing R] :
    Module.End R (OpenBettiH1 L R) where
  toFun ψ := ψ.comp (gamma1ConjJHom L).toAdditive
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl
  map_smul' _ _ := AddMonoidHom.ext fun _ ↦ rfl

theorem parabolicBettiToOpen_diamond (L : ℕ) [NeZero L] (d : (ZMod L)ˣ)
    (R : Type*) [CommRing R] (φ : ParabolicBettiH1 L R) :
    parabolicBettiToOpen L R (bettiDiamondOp L d R φ) =
      openBettiDiamondOp L d R (parabolicBettiToOpen L R φ) := by
  refine AddMonoidHom.ext fun g ↦ ?_
  let γ := Additive.toMul g
  have hg : g = Additive.ofMul γ := (Equiv.apply_symm_apply Additive.ofMul g).symm
  rw [hg]
  change φ (cuspidalDiamondSymbol d (maninKerHom (Gamma1 L) (Additive.ofMul γ))) = _
  rw [cuspidalDiamondSymbol_maninKerHom]
  rfl

theorem parabolicBettiToOpen_fricke (L : ℕ) [NeZero L] (R : Type*) [CommRing R]
    (φ : ParabolicBettiH1 L R) :
    parabolicBettiToOpen L R (bettiFrickeOp L R φ) =
      openBettiFrickeOp L R (parabolicBettiToOpen L R φ) := by
  refine AddMonoidHom.ext fun g ↦ ?_
  let γ := Additive.toMul g
  have hg : g = Additive.ofMul γ := (Equiv.apply_symm_apply Additive.ofMul g).symm
  rw [hg]
  change φ (cuspidalFrickeSymbol L (maninKerHom (Gamma1 L) (Additive.ofMul γ))) = _
  rw [cuspidalFrickeSymbol_maninKerHom]
  rfl

theorem parabolicBettiToOpen_complexConj (L : ℕ) (R : Type*) [CommRing R]
    (φ : ParabolicBettiH1 L R) :
    parabolicBettiToOpen L R (bettiComplexConj L R φ) =
      openBettiComplexConj L R (parabolicBettiToOpen L R φ) := by
  refine AddMonoidHom.ext fun g ↦ ?_
  let γ := Additive.toMul g
  have hg : g = Additive.ofMul γ := (Equiv.apply_symm_apply Additive.ofMul g).symm
  rw [hg]
  change φ (cuspidalStarSymbol L (maninKerHom (Gamma1 L) (Additive.ofMul γ))) = _
  rw [cuspidalStarSymbol_maninKerHom]
  rfl

@[simp]
theorem bettiComplexConj_sq (L : ℕ) (R : Type*) [CommRing R] :
    bettiComplexConj L R ∘ₗ bettiComplexConj L R = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  change φ ((cuspidalStarSymbol L ∘ₗ cuspidalStarSymbol L) x) = φ x
  rw [cuspidalStarSymbol_sq, LinearMap.id_apply]

@[simp]
theorem openBettiComplexConj_sq (L : ℕ) (R : Type*) [CommRing R] :
    openBettiComplexConj L R ∘ₗ openBettiComplexConj L R = LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ AddMonoidHom.ext fun g ↦ ?_
  let γ := Additive.toMul g
  have hg : g = Additive.ofMul γ := (Equiv.apply_symm_apply Additive.ofMul g).symm
  rw [hg]
  change ψ (Additive.ofMul (gamma1ConjJHom L (gamma1ConjJHom L γ))) = ψ (Additive.ofMul γ)
  rw [gamma1ConjJHom_involutive]

@[simp]
theorem bettiFrickeOp_sq (L : ℕ) [NeZero L] (R : Type*) [CommRing R] :
    bettiFrickeOp L R ∘ₗ bettiFrickeOp L R = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  change φ ((cuspidalFrickeSymbol L ∘ₗ cuspidalFrickeSymbol L) x) = φ x
  rw [cuspidalFrickeSymbol_sq, LinearMap.id_apply]

@[simp]
theorem openBettiFrickeOp_sq (L : ℕ) [NeZero L] (R : Type*) [CommRing R] :
    openBettiFrickeOp L R ∘ₗ openBettiFrickeOp L R = LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ AddMonoidHom.ext fun g ↦ ?_
  let γ := Additive.toMul g
  have hg : g = Additive.ofMul γ := (Equiv.apply_symm_apply Additive.ofMul g).symm
  rw [hg]
  change ψ (Additive.ofMul (gamma1FrickeHom L (gamma1FrickeHom L γ))) = ψ (Additive.ofMul γ)
  rw [gamma1FrickeHom_involutive]

theorem bettiComplexConj_comm_hecke (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L) (R : Type*) [CommRing R] :
    bettiComplexConj L R ∘ₗ bettiHeckeOp L ℓ hℓ hℓL R =
      bettiHeckeOp L ℓ hℓ hℓL R ∘ₗ bettiComplexConj L R := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  change φ ((cuspidalHeckeT hℓ hℓL ∘ₗ cuspidalStarSymbol L) x) =
    φ ((cuspidalStarSymbol L ∘ₗ cuspidalHeckeT hℓ hℓL) x)
  rw [cuspidalStarSymbol_comm_hecke]

theorem bettiComplexConj_comm_diamond (L : ℕ) [NeZero L] (d : (ZMod L)ˣ)
    (R : Type*) [CommRing R] :
    bettiComplexConj L R ∘ₗ bettiDiamondOp L d R =
      bettiDiamondOp L d R ∘ₗ bettiComplexConj L R := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  change φ ((cuspidalDiamondSymbol d ∘ₗ cuspidalStarSymbol L) x) =
    φ ((cuspidalStarSymbol L ∘ₗ cuspidalDiamondSymbol d) x)
  rw [cuspidalStarSymbol_comm_diamond]

theorem bettiComplexConj_comm_fricke (L : ℕ) [NeZero L] (R : Type*) [CommRing R] :
    bettiComplexConj L R ∘ₗ bettiFrickeOp L R =
      bettiFrickeOp L R ∘ₗ bettiComplexConj L R := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  change φ ((cuspidalFrickeSymbol L ∘ₗ cuspidalStarSymbol L) x) =
    φ ((cuspidalStarSymbol L ∘ₗ cuspidalFrickeSymbol L) x)
  rw [cuspidalFrickeSymbol_comm_star]

/-- Twisted diamond commutation of the Betti Fricke involution:
$w_L \circ \langle d \rangle = \langle d^{-1} \rangle \circ w_L$. -/
theorem bettiFrickeOp_comp_diamond (L : ℕ) [NeZero L] (d : (ZMod L)ˣ)
    (R : Type*) [CommRing R] :
    bettiFrickeOp L R ∘ₗ bettiDiamondOp L d R =
      bettiDiamondOp L d⁻¹ R ∘ₗ bettiFrickeOp L R := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  change φ ((cuspidalDiamondSymbol d ∘ₗ cuspidalFrickeSymbol L) x) =
    φ ((cuspidalFrickeSymbol L ∘ₗ cuspidalDiamondSymbol d⁻¹) x)
  have h := cuspidalFrickeSymbol_comp_diamond L d⁻¹
  rw [inv_inv] at h
  rw [h]

/-- Base-change compatibility of `bettiHeckeOp`, `bettiDiamondOp`, `bettiFrickeOp`, and
`bettiComplexConj` along `parabolicBettiBaseChangeEquiv`. -/
theorem parabolicBettiBaseChangeEquiv_operators (p L ℓ : ℕ) [Fact p.Prime] [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L) (d : (ZMod L)ˣ)
    (v : ℚ_[p] ⊗[ℤ_[p]] ParabolicBettiH1 L ℤ_[p]) :
    parabolicBettiBaseChangeEquiv p L ((bettiHeckeOp L ℓ hℓ hℓL ℤ_[p]).baseChange ℚ_[p] v) =
        bettiHeckeOp L ℓ hℓ hℓL ℚ_[p] (parabolicBettiBaseChangeEquiv p L v) ∧
      parabolicBettiBaseChangeEquiv p L ((bettiDiamondOp L d ℤ_[p]).baseChange ℚ_[p] v) =
        bettiDiamondOp L d ℚ_[p] (parabolicBettiBaseChangeEquiv p L v) ∧
      parabolicBettiBaseChangeEquiv p L ((bettiFrickeOp L ℤ_[p]).baseChange ℚ_[p] v) =
        bettiFrickeOp L ℚ_[p] (parabolicBettiBaseChangeEquiv p L v) ∧
      parabolicBettiBaseChangeEquiv p L ((bettiComplexConj L ℤ_[p]).baseChange ℚ_[p] v) =
        bettiComplexConj L ℚ_[p] (parabolicBettiBaseChangeEquiv p L v) := by
  have _ : (Gamma1 L).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_le_Gamma1 L)
  have _ : Module.Finite ℤ (LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact ⟨padicTensorHomIntEquivHomPadic_precomp p (cuspidalHeckeT hℓ hℓL) v,
    padicTensorHomIntEquivHomPadic_precomp p (cuspidalDiamondSymbol d) v,
    padicTensorHomIntEquivHomPadic_precomp p (cuspidalFrickeSymbol L) v,
    padicTensorHomIntEquivHomPadic_precomp p (cuspidalStarSymbol L) v⟩

end BettiOperators

/-! ### Section 3: Complex-Conjugation $\pm 1$ Eigenspace Splitting -/

section EigenspaceSplitting

/-- For any odd prime $p \ne 2$, $2$ is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_two_padicInt {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hndvd : ¬ p ∣ 2 := by
    intro hd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ p := hp.out.two_le
    exact hp2 (le_antisymm hle hge)
  by_contra h
  have hlt : ‖(2 : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) h
  have hd : (p : ℤ_[p]) ^ 1 ∣ ((2 : ℤ) : ℤ_[p]) := by
    simpa using (PadicInt.norm_lt_one_iff_dvd (2 : ℤ_[p])).mp hlt
  rw [PadicInt.pow_p_dvd_int_iff] at hd
  exact hndvd (Int.natCast_dvd_natCast.mp (by simpa using hd))

/-- Constructive `Invertible (2 : ℤ_[p])` for every odd prime $p \ne 2$. -/
@[expose, instance_reducible]
def invertibleTwoPadicInt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : Invertible (2 : ℤ_[p]) :=
  (isUnit_two_padicInt hp2).invertible

/-- The $+1$-eigenspace $H^{1,+}_B(X_1(L)(\mathbb{C}), R)$ of Betti complex conjugation. -/
@[expose]
def bettiPlusSubmodule (L : ℕ) (R : Type*) [CommRing R] :
    Submodule R (ParabolicBettiH1 L R) :=
  LinearMap.ker (bettiComplexConj L R - LinearMap.id)

/-- The $-1$-eigenspace $H^{1,-}_B(X_1(L)(\mathbb{C}), R)$ of Betti complex conjugation. -/
@[expose]
def bettiMinusSubmodule (L : ℕ) (R : Type*) [CommRing R] :
    Submodule R (ParabolicBettiH1 L R) :=
  LinearMap.ker (bettiComplexConj L R + LinearMap.id)

theorem mem_bettiPlusSubmodule_iff (L : ℕ) (R : Type*) [CommRing R]
    {φ : ParabolicBettiH1 L R} :
    φ ∈ bettiPlusSubmodule L R ↔ bettiComplexConj L R φ = φ := by
  rw [bettiPlusSubmodule, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem mem_bettiMinusSubmodule_iff (L : ℕ) (R : Type*) [CommRing R]
    {φ : ParabolicBettiH1 L R} :
    φ ∈ bettiMinusSubmodule L R ↔ bettiComplexConj L R φ = -φ := by
  rw [bettiMinusSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- The $+1$-eigenspace projector $e_+ = \frac{1 + c_B}{2}$ on `ParabolicBettiH1 L R` when $2$ is
invertible in $R$. -/
@[expose]
def bettiPlusProj (L : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Module.End R (ParabolicBettiH1 L R) :=
  (⅟(2 : R)) • (LinearMap.id + bettiComplexConj L R)

/-- The $-1$-eigenspace projector $e_- = \frac{1 - c_B}{2}$ on `ParabolicBettiH1 L R` when $2$ is
invertible in $R$. -/
@[expose]
def bettiMinusProj (L : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Module.End R (ParabolicBettiH1 L R) :=
  (⅟(2 : R)) • (LinearMap.id - bettiComplexConj L R)

theorem bettiPlusProj_add_minusProj (L : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    bettiPlusProj L R + bettiMinusProj L R = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ ?_
  simp only [bettiPlusProj, bettiMinusProj, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  rw [← smul_add, add_add_sub_cancel, ← two_smul R φ, smul_smul, invOf_mul_self, one_smul]

theorem bettiPlusProj_mem (L : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (φ : ParabolicBettiH1 L R) :
    bettiPlusProj L R φ ∈ bettiPlusSubmodule L R := by
  rw [mem_bettiPlusSubmodule_iff]
  refine LinearMap.ext fun x ↦ ?_
  have hsq : cuspidalStarSymbol L (cuspidalStarSymbol L x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (cuspidalStarSymbol_sq L) x
  change ⅟(2 : R) * (φ (cuspidalStarSymbol L x) +
      φ (cuspidalStarSymbol L (cuspidalStarSymbol L x))) =
    ⅟(2 : R) * (φ x + φ (cuspidalStarSymbol L x))
  rw [hsq, add_comm]

theorem bettiMinusProj_mem (L : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (φ : ParabolicBettiH1 L R) :
    bettiMinusProj L R φ ∈ bettiMinusSubmodule L R := by
  rw [mem_bettiMinusSubmodule_iff]
  refine LinearMap.ext fun x ↦ ?_
  have hsq : cuspidalStarSymbol L (cuspidalStarSymbol L x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (cuspidalStarSymbol_sq L) x
  change ⅟(2 : R) * (φ (cuspidalStarSymbol L x) -
      φ (cuspidalStarSymbol L (cuspidalStarSymbol L x))) =
    -(⅟(2 : R) * (φ x - φ (cuspidalStarSymbol L x)))
  rw [hsq]
  ring

/-- **Complex-Conjugation Eigenspace Decomposition** $H^1_B = H^{1,+}_B \oplus H^{1,-}_B$ over any
commutative ring $R$ in which $2$ is invertible (in particular $\mathbb{Z}_p$ for every odd prime
$p$ and $\mathbb{Q}_p$ for every prime $p$). -/
theorem isCompl_bettiPlus_bettiMinus (L : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsCompl (bettiPlusSubmodule L R) (bettiMinusSubmodule L R) := by
  constructor
  · rw [disjoint_iff]
    ext φ
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_bettiPlusSubmodule_iff,
      mem_bettiMinusSubmodule_iff]
    constructor
    · rintro ⟨hp, hm⟩
      have h2 : (2 : R) • φ = 0 := by
        rw [two_smul]
        have hsum : φ + -φ = 0 := add_neg_cancel φ
        rwa [← hm, hp] at hsum
      have h3 := congrArg (fun x ↦ (⅟(2 : R)) • x) h2
      simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h3
    · rintro rfl
      exact ⟨map_zero _, by simp⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro φ _
    rw [Submodule.mem_sup]
    refine ⟨bettiPlusProj L R φ, bettiPlusProj_mem L R φ,
      bettiMinusProj L R φ, bettiMinusProj_mem L R φ, ?_⟩
    exact LinearMap.congr_fun (bettiPlusProj_add_minusProj L R) φ

/-- Explicit $R$-linear direct-sum isomorphism
$H^1_!(Y_1(L)(\mathbb{C}), R) \simeq_R H^{1,+}_B \times H^{1,-}_B$ when $2$ is invertible in $R$. -/
@[expose]
def bettiPlusMinusDirectSumEquiv (L : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    ParabolicBettiH1 L R ≃ₗ[R] bettiPlusSubmodule L R × bettiMinusSubmodule L R where
  toFun φ := (⟨bettiPlusProj L R φ, bettiPlusProj_mem L R φ⟩,
    ⟨bettiMinusProj L R φ, bettiMinusProj_mem L R φ⟩)
  invFun p := p.1.1 + p.2.1
  map_add' _ _ := Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
  map_smul' _ _ := Prod.ext (Subtype.ext (map_smul _ _ _)) (Subtype.ext (map_smul _ _ _))
  left_inv φ := LinearMap.congr_fun (bettiPlusProj_add_minusProj L R) φ
  right_inv p := by
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := p
    rw [mem_bettiPlusSubmodule_iff] at hx
    rw [mem_bettiMinusSubmodule_iff] at hy
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (⅟(2 : R)) • ((x + y) + bettiComplexConj L R (x + y)) = x
      rw [map_add, hx, hy, show (x + y) + (x + -y) = (2 : R) • x by rw [two_smul]; abel,
        smul_smul, invOf_mul_self, one_smul]
    · change (⅟(2 : R)) • ((x + y) - bettiComplexConj L R (x + y)) = y
      rw [map_add, hx, hy, show (x + y) - (x + -y) = (2 : R) • y by rw [two_smul]; abel,
        smul_smul, invOf_mul_self, one_smul]

private lemma preserve_eigenspaces_of_comm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {c T : Module.End R V} (hcomm : c ∘ₗ T = T ∘ₗ c) :
    (∀ v : V, c v = v → c (T v) = T v) ∧ (∀ v : V, c v = -v → c (T v) = -(T v)) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h := LinearMap.congr_fun hcomm v
    exact h.trans (by simp only [LinearMap.comp_apply, hv])
  · have h := LinearMap.congr_fun hcomm v
    exact h.trans (by simp only [LinearMap.comp_apply, hv, map_neg])

/-- Hecke, diamond, and Fricke operators preserve both Betti conjugation eigenspaces $H^{1,\pm}_B$.
-/
theorem bettiOperators_preserve_eigenspaces (L ℓ : ℕ) [NeZero L] [NeZero ℓ]
    (hℓ : Nat.Prime ℓ) (hℓL : ¬ ℓ ∣ L) (d : (ZMod L)ˣ) (R : Type*) [CommRing R] :
    (∀ φ ∈ bettiPlusSubmodule L R, bettiHeckeOp L ℓ hℓ hℓL R φ ∈ bettiPlusSubmodule L R) ∧
      (∀ φ ∈ bettiMinusSubmodule L R, bettiHeckeOp L ℓ hℓ hℓL R φ ∈ bettiMinusSubmodule L R) ∧
      (∀ φ ∈ bettiPlusSubmodule L R, bettiDiamondOp L d R φ ∈ bettiPlusSubmodule L R) ∧
      (∀ φ ∈ bettiMinusSubmodule L R, bettiDiamondOp L d R φ ∈ bettiMinusSubmodule L R) ∧
      (∀ φ ∈ bettiPlusSubmodule L R, bettiFrickeOp L R φ ∈ bettiPlusSubmodule L R) ∧
      (∀ φ ∈ bettiMinusSubmodule L R, bettiFrickeOp L R φ ∈ bettiMinusSubmodule L R) := by
  have hH := preserve_eigenspaces_of_comm (bettiComplexConj_comm_hecke L ℓ hℓ hℓL R)
  have hD := preserve_eigenspaces_of_comm (bettiComplexConj_comm_diamond L d R)
  have hF := preserve_eigenspaces_of_comm (bettiComplexConj_comm_fricke L R)
  exact ⟨fun φ hφ ↦
      (mem_bettiPlusSubmodule_iff L R).mpr (hH.1 φ ((mem_bettiPlusSubmodule_iff L R).mp hφ)),
    fun φ hφ ↦
      (mem_bettiMinusSubmodule_iff L R).mpr (hH.2 φ ((mem_bettiMinusSubmodule_iff L R).mp hφ)),
    fun φ hφ ↦
      (mem_bettiPlusSubmodule_iff L R).mpr (hD.1 φ ((mem_bettiPlusSubmodule_iff L R).mp hφ)),
    fun φ hφ ↦
      (mem_bettiMinusSubmodule_iff L R).mpr (hD.2 φ ((mem_bettiMinusSubmodule_iff L R).mp hφ)),
    fun φ hφ ↦
      (mem_bettiPlusSubmodule_iff L R).mpr (hF.1 φ ((mem_bettiPlusSubmodule_iff L R).mp hφ)),
    fun φ hφ ↦
      (mem_bettiMinusSubmodule_iff L R).mpr (hF.2 φ ((mem_bettiMinusSubmodule_iff L R).mp hφ))⟩

end EigenspaceSplitting

end PaperLib.NumberTheory.ModularForms.ArtinComparison
