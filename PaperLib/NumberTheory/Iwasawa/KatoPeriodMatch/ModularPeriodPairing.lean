/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import PaperLib.NumberTheory.EulerSystems.Kato.BettiModularRegulator
public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
public import PaperLib.NumberTheory.Iwasawa.KatoSelmer.BirchModularSymbol
public import PaperLib.NumberTheory.Iwasawa.KatoSyntomic.ModularCriticalPeriod
public import PaperLib.NumberTheory.ModularForms.ModularSymbols.RationalPeriodDescent
public import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.LValue
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Hecke

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ModularForms.LFunction.Period
import TauCeti.NumberTheory.ModularForms.LevelOne.LFunction

/-!
# Concrete Eichler--Shimura Period Pairing, Betti Sign Splitting, and Hecke--Euler Depletion

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module constructs
the concrete Eichler--Shimura period pairing on `TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2)`
and `CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)` across arbitrary level $N \ge 1$, weight
$k \ge 2$, and critical integers $1 \le j \le k - 1$ (G. Shimura, *Introduction to the Arithmetic
Theory of Automorphic Functions*, 1971, §8.2; G. Shimura, *Comm. Pure Appl. Math.* **29**, 1976,
783--804; K. Kato, *Astérisque* **295**, 2004, §§3--6):

1. **Concrete Betti Complex-Conjugation Involution and $\pm$-Projectors**: constructs the
   $\Gamma_1(N)$-invariant involution $F_\infty(\{\alpha, \beta\} \otimes P(X, Y)) =
   -\{-\alpha, -\beta\} \otimes P(-X, Y)$ (`bettiStarInvolution`) on
   `TauCeti.ModularSymbols R (Gamma1 N) w`, proves $F_\infty^2 = \mathrm{id}$, and splits
   $\mathbb{M}_w(\Gamma_1(N); K) = \mathbb{M}_w^+ \oplus \mathbb{M}_w^-$ over every
   characteristic-zero field $K$ (`isCompl_bettiPlusSubspace_bettiMinusSubspace`).
2. **Concrete Eichler--Shimura Period Pairing and Signed Critical Betti Cycles**: defines
   `eichlerShimuraPairing N w δ ω = periodMap ℂ (Gamma1 N) rfl ω δ` and the critical Betti cycles
   $\delta_{N, k, j} = \{\infty, 0\} \otimes X^{j - 1} Y^{k - 1 - j}$ (`criticalBettiCycle`),
   proving $F_\infty(\delta_{N, k, j}) = (-1)^j \delta_{N, k, j}$, the exact critical period law
   $\langle \delta_{N, k, j}^\pm, \omega_f \rangle = \Omega_f^\pm L_{\mathrm{alg}}(f, j) =
   \Gamma(j)(-2\pi i)^{-j} L(f, j)$ on matching sign $\pm = (-1)^j$, unconditional vanishing
   $\langle \delta_{N, k, j}^\mp, \omega_f \rangle = 0$ on opposite sign, and unconditional
   Shimura period algebraicity (`exists_eichlerShimura_shimuraPeriod_decomposition`).
3. **Hecke--Euler Depletion Equivariance and Convergent Half-Plane Non-Vanishing**: defines
   $\mathcal{E}_{p, j}^{\mathrm{MS}} = \mathrm{id} - p^{-j} T_p + p^{k - 1 - 2j} \langle p \rangle$
   on `ModularSymbols ℂ (Gamma1 N) (k - 2)` (`eulerDepletionSymbolOp`), proves
   $\langle \mathcal{E}_{p, j}^{\mathrm{MS}}(\delta), \omega_f \rangle = E_p(f, j) \cdot
   \langle \delta, \omega_f \rangle$ matching `BettiModularRegulator.heckeEulerFactor`, and proves
   $E_p(f, j) \ne 0$ for every good prime $p \nmid N$ in the Euler-product half-plane
   $j > k / 2 + 1$ under the explicit non-vanishing hypothesis $L(f, j) \ne 0$
   (`heckeEulerFactor_ne_zero_of_eulerProduct`).
4. **Level-One Period-Polynomial Bridge, Ramanujan $\Delta$ Ground Witnesses, and Sharpness**:
   links `eichlerShimuraPairing` to `TauCeti.periodPolynomial`, certifies Ramanujan's $\Delta$ at
   $p \in \{3, 5, 7\}$ and $j \in \{8, 9, 10, 11\}$ (both parities, including exact $E_3(\Delta,
   10) = 19600 / 19683$ and $E_3(\Delta, 11) = 176896 / 177147$), and gives concrete drop-one
   sign-mismatch counterexamples.
-/

public section
noncomputable section

open Complex CongruenceSubgroup HeckeRing.GL2 Matrix Matrix.GeneralLinearGroup
open Matrix.SpecialLinearGroup ModularForm MulOpposite MvPolynomial NumberField OnePoint
open Representation Submodule TauCeti TauCeti.ModularSymbols TensorProduct
open _root_.UpperHalfPlane hiding I
open PaperLib.ModularSymbol
open PaperLib.NumberTheory.EulerSystems.Kato
open PaperLib.NumberTheory.Iwasawa.KatoSelmer
open scoped MatrixGroups ModularForm NumberField

namespace PaperLib.NumberTheory.Iwasawa.KatoPeriodMatch

/-! ### 1. Betti Complex-Conjugation Involution and $\pm$-Period Projectors -/

section BettiInvolution

/-- The reflection matrix $\iota = \mathrm{diag}(-1, 1) \in M_2(\mathbb{Z})$ governing complex
conjugation on modular symbols. -/
@[expose] def starMatrixInt : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 0; 0, 1]

/-- The reflection matrix $\iota = \mathrm{diag}(-1, 1)$ viewed in $\mathrm{GL}_2(\mathbb{Q})$. -/
@[expose] def starMatrixGL : GL (Fin 2) ℚ :=
  Units.mkOfMulEqOne !![(-1 : ℚ), 0; 0, 1] !![(-1 : ℚ), 0; 0, 1] (by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num)

/-- The matrix $\iota \in M_2(\mathbb{Z})$ is an involution ($\iota^2 = I_2$). -/
@[simp]
theorem starMatrixInt_mul_self : starMatrixInt * starMatrixInt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [starMatrixInt]

/-- The matrix $\iota \in \mathrm{GL}_2(\mathbb{Q})$ is an involution ($\iota^2 = 1$). -/
@[simp]
theorem starMatrixGL_mul_self : starMatrixGL * starMatrixGL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [starMatrixGL]

/-- Inverse of `starMatrixGL` equals itself. -/
@[simp]
theorem starMatrixGL_inv : starMatrixGL⁻¹ = starMatrixGL :=
  inv_eq_of_mul_eq_one_right starMatrixGL_mul_self

/-- Under the Möbius action of $\mathrm{GL}_2(\mathbb{Q})$, $\iota$ fixes $\infty$. -/
@[simp]
theorem starMatrixGL_smul_infty : starMatrixGL • (∞ : OnePoint ℚ) = ∞ := by
  simp [starMatrixGL, OnePoint.smul_infty_eq_ite]

/-- Under the Möbius action of $\mathrm{GL}_2(\mathbb{Q})$, $\iota$ negates every rational cusp
$q \in \mathbb{Q}$. -/
@[simp]
theorem starMatrixGL_smul_coe (q : ℚ) :
    starMatrixGL • (q : OnePoint ℚ) = ((-q : ℚ) : OnePoint ℚ) := by
  simp [starMatrixGL, OnePoint.smul_some_eq_ite]

/-- Under the Möbius action of $\mathrm{GL}_2(\mathbb{Q})$, $\iota$ fixes the cusp $0$. -/
theorem starMatrixGL_smul_zero :
    starMatrixGL • ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  simp

/-- Conjugating $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ by $\iota = \mathrm{diag}(-1, 1)$ negates
the off-diagonal entries while preserving determinant $1$. -/
@[expose] def starConjSL2 (γ : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt, by
    rw [Matrix.det_mul, Matrix.det_mul, γ.det_coe]
    have hdet : starMatrixInt.det = -1 := by
      simp [starMatrixInt, Matrix.det_fin_two_of]
    rw [hdet]
    ring⟩

/-- Conjugation by $\iota$ preserves $\Gamma_1(N)$: if $\gamma \in \Gamma_1(N)$ then
$\iota \gamma \iota \in \Gamma_1(N)$. -/
theorem starConjSL2_mem_Gamma1 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    starConjSL2 γ ∈ Gamma1 N := by
  rw [CongruenceSubgroup.mem_Gamma1_iff] at hγ ⊢
  rcases hγ with ⟨hγ0, hd⟩
  have h10 : ((starConjSL2 γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) =
      -((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) := by
    change (starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) 1 0 = _
    simp [starMatrixInt, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h11 : ((starConjSL2 γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    change (starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) 1 1 = _
    simp [starMatrixInt, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem] at hγ0 ⊢
    rw [h10, Int.cast_neg, hγ0, neg_zero]
  · rw [h11]
    exact hd

private lemma starMatrixGL_mul_mapGL (γ : SL(2, ℤ)) :
    starMatrixGL * mapGL ℚ γ = mapGL ℚ (starConjSL2 γ) * starMatrixGL := by
  have hmap : ∀ g : SL(2, ℤ),
      (mapGL ℚ g : Matrix (Fin 2) (Fin 2) ℚ) =
        (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) := fun _ ↦ rfl
  ext i j
  change ((starMatrixGL : Matrix (Fin 2) (Fin 2) ℚ) *
      (mapGL ℚ γ : Matrix (Fin 2) (Fin 2) ℚ)) i j =
    ((mapGL ℚ (starConjSL2 γ) : Matrix (Fin 2) (Fin 2) ℚ) *
      (starMatrixGL : Matrix (Fin 2) (Fin 2) ℚ)) i j
  rw [hmap, hmap]
  fin_cases i <;> fin_cases j <;>
    simp [starMatrixGL, starConjSL2, starMatrixInt, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.map_apply]

private lemma inv_mul_starMatrixInt (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt =
      starMatrixInt * (((starConjSL2 γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hγinv : (γ : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    have h := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ)) (mul_inv_cancel γ)
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using h
  have hmul :
      (starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) *
        (starMatrixInt * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) = 1 := by
    calc
      (starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) *
          (starMatrixInt * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt)
        = starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) *
            (starMatrixInt * starMatrixInt) *
            ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt := by
          simp only [Matrix.mul_assoc]
      _ = starMatrixInt *
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) *
            starMatrixInt := by
          rw [starMatrixInt_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = starMatrixInt * 1 * starMatrixInt := by rw [hγinv]
      _ = 1 := by rw [Matrix.mul_one, starMatrixInt_mul_self]
  have hleft :
      (((starConjSL2 γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) = 1 := by
    have h := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ))
      (inv_mul_cancel (starConjSL2 γ))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
    exact h
  have hinv_eq :
      (((starConjSL2 γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        starMatrixInt * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt := by
    calc
      (((starConjSL2 γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
        = (((starConjSL2 γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) *
              (starMatrixInt * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
                starMatrixInt)) := by
          rw [hmul, Matrix.mul_one]
      _ = ((((starConjSL2 γ)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            (starMatrixInt * (γ : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt)) *
            (starMatrixInt * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
              starMatrixInt) := by
          simp only [Matrix.mul_assoc]
      _ = starMatrixInt * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt := by
          rw [hleft, Matrix.one_mul]
  rw [hinv_eq]
  calc
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt
      = (starMatrixInt * starMatrixInt) *
          ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt := by
        rw [starMatrixInt_mul_self, Matrix.one_mul]
    _ = starMatrixInt *
          (starMatrixInt * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * starMatrixInt) := by
        simp only [Matrix.mul_assoc]

/-- Raw complex-conjugation involution on `Div⁰(ℙ¹(ℚ)) ⊗ Sym^w(R²)` acting on generators by
`([α] - [β]) ⊗ P ↦ -([ι α] - [ι β]) ⊗ (P ∣ ι)` with orientation sign `-1` matching the analytic
Betti conjugation on `H₁(X₁(N)(ℂ), cusps)`. -/
@[expose] def bettiStarRaw (R : Type*) [CommRing R] (w : ℕ) :
    (degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) →ₗ[R]
      (degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w) :=
  TensorProduct.map (degreeZeroGLRep R starMatrixGL)
    (-binaryFormRep R w (op starMatrixInt))

private lemma bettiStarRaw_comp_symbolRep (R : Type*) [CommRing R] (w : ℕ) (γ : SL(2, ℤ)) :
    (bettiStarRaw R w).comp (symbolRep R w γ) =
      (symbolRep R w (starConjSL2 γ)).comp (bettiStarRaw R w) := by
  refine TensorProduct.ext' fun D P ↦ ?_
  simp only [LinearMap.comp_apply, bettiStarRaw, symbolRep_tmul, TensorProduct.map_tmul,
    LinearMap.neg_apply, map_neg]
  congr 1
  · rw [TauCeti.ModularSymbols.degreeZeroRep_apply, TauCeti.ModularSymbols.degreeZeroRep_apply,
      ← mul_apply_eq_comp, ← map_mul, starMatrixGL_mul_mapGL, map_mul, mul_apply_eq_comp]
  · congr 1
    rw [binaryFormSLRep_apply, binaryFormSLRep_apply, ← binaryFormRep_op_mul_apply,
      inv_mul_starMatrixInt, binaryFormRep_op_mul_apply]

/-- **Concrete Betti Complex-Conjugation Involution** $F_\infty$ on the modular-symbol module
`TauCeti.ModularSymbols R (Gamma1 N) w`, acting on generators by
$F_\infty(\{\alpha, \beta\} \otimes P(X, Y)) = -\{-\alpha, -\beta\} \otimes P(-X, Y)$. -/
@[expose] def bettiStarInvolution (R : Type*) [CommRing R] (N w : ℕ) :
    TauCeti.ModularSymbols R (Gamma1 N) w →ₗ[R] TauCeti.ModularSymbols R (Gamma1 N) w :=
  Coinvariants.lift _
    ((Coinvariants.mk _ : degreeZero R ⊗[R] homogeneousSubmodule (Fin 2) R w →ₗ[R]
        TauCeti.ModularSymbols R (Gamma1 N) w).comp (bettiStarRaw R w))
    fun γ ↦ by
      have hconj : starConjSL2 γ.1 ∈ Gamma1 N := starConjSL2_mem_Gamma1 γ.2
      have hmk := TauCeti.ModularSymbols.mk_comp_symbolIntRep_of_mem (R := R) (w := w) (Gamma1 N)
        (Subgroup.mem_map_of_mem (mapGL ℚ) hconj)
      rw [TauCeti.ModularSymbols.symbolIntRep_mapGL] at hmk
      rw [LinearMap.comp_assoc, MonoidHom.comp_apply, Subgroup.coe_subtype,
        bettiStarRaw_comp_symbolRep, ← LinearMap.comp_assoc, hmk]

/-- Action of `bettiStarInvolution` on a modular symbol generator `{α, β} ⊗ P`. -/
theorem bettiStarInvolution_symbol (R : Type*) [CommRing R] (N w : ℕ)
    (α β : OnePoint ℚ) (P : homogeneousSubmodule (Fin 2) R w) :
    bettiStarInvolution R N w (symbol (Gamma1 N) α β P) =
      -(symbol (Gamma1 N) (starMatrixGL • α) (starMatrixGL • β)
        (binaryFormRep R w (op starMatrixInt) P)) := by
  rw [symbol_apply, bettiStarInvolution, Coinvariants.lift_mk]
  simp only [LinearMap.comp_apply, bettiStarRaw, TensorProduct.map_tmul, LinearMap.neg_apply,
    degreeZeroGLRep_single_sub_single]
  rw [← symbol_apply, LinearMap.map_neg]

/-- `bettiStarInvolution` is an involution: $F_\infty \circ F_\infty = \mathrm{id}$. -/
theorem bettiStarInvolution_comp_self (R : Type*) [CommRing R] (N w : ℕ) :
    (bettiStarInvolution R N w).comp (bettiStarInvolution R N w) = LinearMap.id := by
  refine Coinvariants.hom_ext <| TensorProduct.ext' fun D P ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, bettiStarInvolution, Coinvariants.lift_mk,
    bettiStarRaw, TensorProduct.map_tmul, LinearMap.neg_apply, map_neg, neg_neg]
  congr 1
  congr 1
  · rw [← mul_apply_eq_comp, ← map_mul, starMatrixGL_mul_self, map_one, one_apply_eq_self]
  · rw [← binaryFormRep_op_mul_apply, starMatrixInt_mul_self, op_one, map_one, one_apply_eq_self]

/-- Pointwise involution law $F_\infty(F_\infty(\delta)) = \delta$. -/
@[simp]
theorem bettiStarInvolution_apply_apply (R : Type*) [CommRing R] (N w : ℕ)
    (δ : TauCeti.ModularSymbols R (Gamma1 N) w) :
    bettiStarInvolution R N w (bettiStarInvolution R N w δ) = δ :=
  LinearMap.congr_fun (bettiStarInvolution_comp_self R N w) δ

/-- The $+$-eigenspace $\mathbb{M}_w(\Gamma_1(N); R)^+ = \ker(F_\infty - \mathrm{id})$. -/
@[expose] def bettiPlusSubspace (R : Type*) [CommRing R] (N w : ℕ) :
    Submodule R (TauCeti.ModularSymbols R (Gamma1 N) w) :=
  LinearMap.ker (bettiStarInvolution R N w - LinearMap.id)

/-- The $-$-eigenspace $\mathbb{M}_w(\Gamma_1(N); R)^- = \ker(F_\infty + \mathrm{id})$. -/
@[expose] def bettiMinusSubspace (R : Type*) [CommRing R] (N w : ℕ) :
    Submodule R (TauCeti.ModularSymbols R (Gamma1 N) w) :=
  LinearMap.ker (bettiStarInvolution R N w + LinearMap.id)

/-- Membership in `bettiPlusSubspace` is characterized by $F_\infty(\delta) = \delta$. -/
@[simp]
theorem mem_bettiPlusSubspace_iff {R : Type*} [CommRing R] {N w : ℕ}
    (δ : TauCeti.ModularSymbols R (Gamma1 N) w) :
    δ ∈ bettiPlusSubspace R N w ↔ bettiStarInvolution R N w δ = δ := by
  simp [bettiPlusSubspace, sub_eq_zero]

/-- Membership in `bettiMinusSubspace` is characterized by $F_\infty(\delta) = -\delta$. -/
@[simp]
theorem mem_bettiMinusSubspace_iff {R : Type*} [CommRing R] {N w : ℕ}
    (δ : TauCeti.ModularSymbols R (Gamma1 N) w) :
    δ ∈ bettiMinusSubspace R N w ↔ bettiStarInvolution R N w δ = -δ := by
  simp [bettiMinusSubspace, add_eq_zero_iff_eq_neg]

section FieldProjectors

variable (K : Type*) [Field K]

/-- The $+$-period projector $\pi^+ = \frac{1}{2}(\mathrm{id} + F_\infty)$ on
`TauCeti.ModularSymbols K (Gamma1 N) w`. -/
@[expose] def bettiPlusProjector (N w : ℕ) :
    TauCeti.ModularSymbols K (Gamma1 N) w →ₗ[K] TauCeti.ModularSymbols K (Gamma1 N) w :=
  ((2 : K)⁻¹) • (LinearMap.id + bettiStarInvolution K N w)

/-- The $-$-period projector $\pi^- = \frac{1}{2}(\mathrm{id} - F_\infty)$ on
`TauCeti.ModularSymbols K (Gamma1 N) w`. -/
@[expose] def bettiMinusProjector (N w : ℕ) :
    TauCeti.ModularSymbols K (Gamma1 N) w →ₗ[K] TauCeti.ModularSymbols K (Gamma1 N) w :=
  ((2 : K)⁻¹) • (LinearMap.id - bettiStarInvolution K N w)

/-- The image of `bettiPlusProjector` lies in `bettiPlusSubspace`. -/
theorem bettiPlusProjector_mem_plusSubspace (N w : ℕ)
    (δ : TauCeti.ModularSymbols K (Gamma1 N) w) :
    bettiPlusProjector K N w δ ∈ bettiPlusSubspace K N w := by
  rw [mem_bettiPlusSubspace_iff]
  simp only [bettiPlusProjector, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.map_smul, map_add, bettiStarInvolution_apply_apply, add_comm]

/-- The image of `bettiMinusProjector` lies in `bettiMinusSubspace`. -/
theorem bettiMinusProjector_mem_minusSubspace (N w : ℕ)
    (δ : TauCeti.ModularSymbols K (Gamma1 N) w) :
    bettiMinusProjector K N w δ ∈ bettiMinusSubspace K N w := by
  rw [mem_bettiMinusSubspace_iff]
  simp only [bettiMinusProjector, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.map_smul, map_sub, bettiStarInvolution_apply_apply, ← smul_neg, neg_sub]

end FieldProjectors

section CharZeroProjectors

variable (K : Type*) [Field K] [CharZero K]

/-- Partition of unity $\pi^+(\delta) + \pi^-(\delta) = \delta$. -/
theorem bettiPlusProjector_add_minusProjector (N w : ℕ)
    (δ : TauCeti.ModularSymbols K (Gamma1 N) w) :
    bettiPlusProjector K N w δ + bettiMinusProjector K N w δ = δ := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [bettiPlusProjector, bettiMinusProjector, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  rw [← smul_add]
  have hsum : (δ + bettiStarInvolution K N w δ) + (δ - bettiStarInvolution K N w δ) = δ + δ := by
    abel
  rw [hsum, ← two_smul K δ, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Idempotency $\pi^+ \circ \pi^+ = \pi^+$. -/
theorem bettiPlusProjector_idempotent (N w : ℕ) (δ : TauCeti.ModularSymbols K (Gamma1 N) w) :
    bettiPlusProjector K N w (bettiPlusProjector K N w δ) = bettiPlusProjector K N w δ := by
  have hmem := (mem_bettiPlusSubspace_iff _).mp (bettiPlusProjector_mem_plusSubspace K N w δ)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [bettiPlusProjector, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply] at hmem ⊢
  rw [hmem, ← two_smul K _, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Idempotency $\pi^- \circ \pi^- = \pi^-$. -/
theorem bettiMinusProjector_idempotent (N w : ℕ) (δ : TauCeti.ModularSymbols K (Gamma1 N) w) :
    bettiMinusProjector K N w (bettiMinusProjector K N w δ) = bettiMinusProjector K N w δ := by
  have hmem := (mem_bettiMinusSubspace_iff _).mp (bettiMinusProjector_mem_minusSubspace K N w δ)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [bettiMinusProjector, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at hmem ⊢
  rw [hmem, sub_neg_eq_add, ← two_smul K _, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- **Complementary Betti $\pm$-Splitting**: over every characteristic-zero field $K$,
`bettiPlusSubspace K N w` and `bettiMinusSubspace K N w` are complementary submodules of
`TauCeti.ModularSymbols K (Gamma1 N) w`. -/
theorem isCompl_bettiPlusSubspace_bettiMinusSubspace (N w : ℕ) :
    IsCompl (bettiPlusSubspace K N w) (bettiMinusSubspace K N w) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    ext δ
    simp only [Submodule.mem_inf, mem_bettiPlusSubspace_iff, mem_bettiMinusSubspace_iff,
      Submodule.mem_bot]
    constructor
    · rintro ⟨h1, h2⟩
      have h2δ : (2 : K) • δ = 0 := by
        rw [two_smul]
        calc
          δ + δ = bettiStarInvolution K N w δ + δ := by rw [h1]
          _ = -δ + δ := by rw [h2]
          _ = 0 := neg_add_cancel δ
      have h2ne : (2 : K) ≠ 0 := two_ne_zero
      have := congrArg ((2 : K)⁻¹ • ·) h2δ
      simpa [smul_smul, inv_mul_cancel₀ h2ne] using this
    · rintro rfl
      exact ⟨map_zero _, by simp⟩
  · rw [codisjoint_iff]
    ext δ
    simp only [Submodule.mem_top, iff_true]
    rw [← bettiPlusProjector_add_minusProjector K N w δ]
    exact Submodule.add_mem_sup (bettiPlusProjector_mem_plusSubspace K N w δ)
      (bettiMinusProjector_mem_minusSubspace K N w δ)

end CharZeroProjectors

end BettiInvolution

/-! ### 2. Concrete Eichler--Shimura Period Pairing and Signed Critical Betti Cycles -/

section EichlerShimuraPeriod

/-- **Concrete Eichler--Shimura Period Pairing**
$\langle \delta, \omega \rangle_{\mathrm{ES}} = \mathrm{periodMap}(\omega)(\delta)$ pairing
Betti modular symbols $\delta \in \mathbb{M}_w(\Gamma_1(N); \mathbb{C})$ with holomorphic cusp
forms $\omega \in S_{w + 2}(\Gamma_1(N))$ (representing $\mathrm{Fil}^1 D_{\mathrm{dR}}$). -/
@[expose] def eichlerShimuraPairing (N w : ℕ) [NeZero N] :
    TauCeti.ModularSymbols ℂ (Gamma1 N) w →ₗ[ℂ]
      CuspForm ((Gamma1 N).map (mapGL ℝ)) ((w : ℤ) + 2) →ₗ[ℂ] ℂ :=
  (TauCeti.ModularSymbols.periodMap ℂ (Gamma1 N) rfl).flip

/-- Evaluation of `eichlerShimuraPairing` on a modular symbol generator `{α, β} ⊗ P`. -/
theorem eichlerShimuraPairing_symbol (N w : ℕ) [NeZero N] (α β : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) ℂ w)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((w : ℤ) + 2)) :
    eichlerShimuraPairing N w (symbol (Gamma1 N) α β P) f =
      TauCeti.cuspIntegral (TauCeti.ModularSymbols.periodIntegrand f P) β α := by
  exact TauCeti.ModularSymbols.periodMap_symbol (R := ℂ) (Γ := Gamma1 N) rfl f α β P

/-- **Hecke Equivariance of `eichlerShimuraPairing`**:
$\langle T_n \delta, \omega \rangle_{\mathrm{ES}} = \langle \delta, T_n \omega
\rangle_{\mathrm{ES}}$. -/
theorem eichlerShimuraPairing_heckeTSymbol (N n w : ℕ) [NeZero N] [NeZero n]
    (δ : TauCeti.ModularSymbols ℂ (Gamma1 N) w)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((w : ℤ) + 2)) :
    eichlerShimuraPairing N w (TauCeti.ModularSymbols.heckeTSymbol ℂ w N n δ) f =
      eichlerShimuraPairing N w δ (heckeTCuspNat ((w : ℤ) + 2) n f) := by
  change TauCeti.ModularSymbols.periodMap ℂ (Gamma1 N) rfl f
      (TauCeti.ModularSymbols.heckeTSymbol ℂ w N n δ) =
    TauCeti.ModularSymbols.periodMap ℂ (Gamma1 N) rfl (heckeTCuspNat ((w : ℤ) + 2) n f) δ
  rw [TauCeti.ModularSymbols.periodMap_heckeTCuspNat N n rfl f, LinearMap.comp_apply]

/-- **Diamond Equivariance of `eichlerShimuraPairing`**:
$\langle \langle d \rangle \delta, \omega \rangle_{\mathrm{ES}} =
\langle \delta, \langle d \rangle \omega \rangle_{\mathrm{ES}}$. -/
theorem eichlerShimuraPairing_diamondSymbol (N w : ℕ) [NeZero N] (d : (ZMod N)ˣ)
    (δ : TauCeti.ModularSymbols ℂ (Gamma1 N) w)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((w : ℤ) + 2)) :
    eichlerShimuraPairing N w (TauCeti.ModularSymbols.diamondSymbol ℂ w N d δ) f =
      eichlerShimuraPairing N w δ (diamondOpCusp ((w : ℤ) + 2) d f) := by
  change TauCeti.ModularSymbols.periodMap ℂ (Gamma1 N) rfl f
      (TauCeti.ModularSymbols.diamondSymbol ℂ w N d δ) =
    TauCeti.ModularSymbols.periodMap ℂ (Gamma1 N) rfl (diamondOpCusp ((w : ℤ) + 2) d f) δ
  rw [TauCeti.ModularSymbols.periodMap_diamondOpCusp N d rfl f, LinearMap.comp_apply]

/-- Cast a weight-`k` cusp form ($k \ge 2$) along `(k : ℤ) = ((k - 2 : ℕ) : ℤ) + 2` to match the
degree `k - 2` Eichler--Shimura pairing. -/
@[expose] def cuspFormOfWeightGeTwo {N k : ℕ} (hk : 2 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) (((k - 2 : ℕ) : ℤ) + 2) :=
  cast (by
    have hEq : (k : ℤ) = (((k - 2 : ℕ) : ℤ) + 2) := by omega
    rw [hEq]) f

private lemma coe_cuspForm_cast {N : ℕ} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k₁) (τ : ℍ) :
    (cast (congrArg (CuspForm ((Gamma1 N).map (mapGL ℝ))) h) f :
      CuspForm ((Gamma1 N).map (mapGL ℝ)) k₂) τ = f τ := by
  subst h
  rfl

private lemma coe_cuspFormOfWeightGeTwo {N k : ℕ} (hk : 2 ≤ k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) (τ : ℍ) :
    cuspFormOfWeightGeTwo hk f τ = f τ :=
  coe_cuspForm_cast (by omega) f τ

/-- **Critical Betti Geodesic Cycle** $\delta_{N, k, j} = \{\infty, 0\} \otimes X^{j - 1}
Y^{k - 1 - j} \in \mathbb{M}_{k - 2}(\Gamma_1(N); \mathbb{C})$ for $k \ge 2$ and
$1 \le j \le k - 1$. -/
@[expose] def criticalBettiCycle (N k j : ℕ) (hk : 2 ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2) :=
  symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
    (TauCeti.binaryFormMonomialBasis ℂ (k - 2) ⟨j - 1, by omega⟩)

/-- **Eigenvalue of Betti Complex Conjugation on `criticalBettiCycle`**:
$F_\infty(\delta_{N, k, j}) = (-1)^j \cdot \delta_{N, k, j}$. -/
theorem bettiStarInvolution_criticalBettiCycle (N k j : ℕ) (hk : 2 ≤ k)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    bettiStarInvolution ℂ N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂) =
      ((-1 : ℂ) ^ j) • criticalBettiCycle N k j hk hj₁ hj₂ := by
  rw [criticalBettiCycle, bettiStarInvolution_symbol, starMatrixGL_smul_infty,
    starMatrixGL_smul_zero]
  change -(symbol (Gamma1 N) ∞ ((0 : ℚ) : OnePoint ℚ)
      (binaryFormRep ℂ (k - 2) (op !![-1, 0; 0, 1])
        (TauCeti.binaryFormMonomialBasis ℂ (k - 2) ⟨j - 1, by omega⟩))) = _
  rw [TauCeti.binaryFormRep_parity_binaryFormMonomialBasis, LinearMap.map_smul,
    ← neg_one_smul ℂ, smul_smul]
  congr 1
  have hj : j = (j - 1) + 1 := by omega
  conv_rhs => rw [hj, pow_succ]
  ring

/-- The $+$-projected critical Betti cycle $\delta_{N, k, j}^+ = \pi^+(\delta_{N, k, j})$. -/
@[expose] def plusCriticalBettiCycle (N k j : ℕ) (hk : 2 ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2) :=
  bettiPlusProjector ℂ N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂)

/-- The $-$-projected critical Betti cycle $\delta_{N, k, j}^- = \pi^-(\delta_{N, k, j})$. -/
@[expose] def minusCriticalBettiCycle (N k j : ℕ) (hk : 2 ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2) :=
  bettiMinusProjector ℂ N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂)

/-- Sign-matched critical Betti cycle: $\delta_{N, k, j}^+$ for even $j$ and
$\delta_{N, k, j}^-$ for odd $j$. -/
@[expose] def matchedCriticalBettiCycle (N k j : ℕ) (hk : 2 ≤ k)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2) :=
  if Even j then plusCriticalBettiCycle N k j hk hj₁ hj₂
  else minusCriticalBettiCycle N k j hk hj₁ hj₂

/-- Opposite-sign (mismatched) critical Betti cycle: $\delta_{N, k, j}^-$ for even $j$ and
$\delta_{N, k, j}^+$ for odd $j$. -/
@[expose] def mismatchedCriticalBettiCycle (N k j : ℕ) (hk : 2 ≤ k)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2) :=
  if Even j then minusCriticalBettiCycle N k j hk hj₁ hj₂
  else plusCriticalBettiCycle N k j hk hj₁ hj₂

/-- When $j$ is even, $\delta_{N, k, j}^+ = \delta_{N, k, j}$ and $\delta_{N, k, j}^- = 0$. -/
theorem plus_minus_criticalBettiCycle_of_even (N k j : ℕ) (hk : 2 ≤ k)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) (heven : Even j) :
    plusCriticalBettiCycle N k j hk hj₁ hj₂ = criticalBettiCycle N k j hk hj₁ hj₂ ∧
      minusCriticalBettiCycle N k j hk hj₁ hj₂ = 0 := by
  have hstar : bettiStarInvolution ℂ N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂) =
      criticalBettiCycle N k j hk hj₁ hj₂ := by
    rw [bettiStarInvolution_criticalBettiCycle, heven.neg_one_pow, one_smul]
  constructor
  · simp only [plusCriticalBettiCycle, bettiPlusProjector, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, hstar, ← two_smul ℂ, smul_smul]
    norm_num
  · simp only [minusCriticalBettiCycle, bettiMinusProjector, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hstar, sub_self, smul_zero]

/-- When $j$ is odd, $\delta_{N, k, j}^- = \delta_{N, k, j}$ and $\delta_{N, k, j}^+ = 0$. -/
theorem plus_minus_criticalBettiCycle_of_odd (N k j : ℕ) (hk : 2 ≤ k)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) (hodd : Odd j) :
    minusCriticalBettiCycle N k j hk hj₁ hj₂ = criticalBettiCycle N k j hk hj₁ hj₂ ∧
      plusCriticalBettiCycle N k j hk hj₁ hj₂ = 0 := by
  have hstar : bettiStarInvolution ℂ N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂) =
      -(criticalBettiCycle N k j hk hj₁ hj₂) := by
    rw [bettiStarInvolution_criticalBettiCycle, hodd.neg_one_pow, neg_one_smul]
  constructor
  · simp only [minusCriticalBettiCycle, bettiMinusProjector, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, hstar, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
    norm_num
  · simp only [plusCriticalBettiCycle, bettiPlusProjector, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, hstar, add_neg_cancel, smul_zero]

/-- On matching parity, `matchedCriticalBettiCycle` recovers `criticalBettiCycle`. -/
@[simp]
theorem matchedCriticalBettiCycle_eq (N k j : ℕ) (hk : 2 ≤ k) (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    matchedCriticalBettiCycle N k j hk hj₁ hj₂ = criticalBettiCycle N k j hk hj₁ hj₂ := by
  by_cases he : Even j
  · simp [matchedCriticalBettiCycle, he,
      (plus_minus_criticalBettiCycle_of_even N k j hk hj₁ hj₂ he).1]
  · have ho : Odd j := Nat.not_even_iff_odd.mp he
    simp [matchedCriticalBettiCycle, he,
      (plus_minus_criticalBettiCycle_of_odd N k j hk hj₁ hj₂ ho).1]

/-- On opposite parity, `mismatchedCriticalBettiCycle` vanishes identically. -/
@[simp]
theorem mismatchedCriticalBettiCycle_eq_zero (N k j : ℕ) (hk : 2 ≤ k)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    mismatchedCriticalBettiCycle N k j hk hj₁ hj₂ = 0 := by
  by_cases he : Even j
  · simp [mismatchedCriticalBettiCycle, he,
      (plus_minus_criticalBettiCycle_of_even N k j hk hj₁ hj₂ he).2]
  · have ho : Odd j := Nat.not_even_iff_odd.mp he
    simp [mismatchedCriticalBettiCycle, he,
      (plus_minus_criticalBettiCycle_of_odd N k j hk hj₁ hj₂ ho).2]

/-- Canonical Shimura parity period selector $\Omega_f^{\pm}$ choosing $\Omega_+$ when $j$ is even
and $\Omega_-$ when $j$ is odd. -/
@[expose] def shimuraParityPeriod (Ω_plus Ω_minus : ℂ) (j : ℕ) : ℂ :=
  if Even j then Ω_plus else Ω_minus

/-- `shimuraParityPeriod` agrees with `KatoSelmer.shimuraSignPeriod` at the trivial character
$1 \pmod 1$. -/
theorem shimuraParityPeriod_eq_shimuraSignPeriod (Ω_plus Ω_minus : ℂ) (j : ℕ) :
    shimuraParityPeriod Ω_plus Ω_minus j =
      KatoSelmer.shimuraSignPeriod Ω_plus Ω_minus (1 : DirichletCharacter ℂ 1) j := by
  have h1 : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
    have : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [this, map_one]
  by_cases he : Even j
  · have hval : (1 : DirichletCharacter ℂ 1) (-1) = (-1 : ℂ) ^ j := by
      rw [h1, he.neg_one_pow]
    rw [shimuraParityPeriod, KatoSelmer.shimuraSignPeriod_of_eq Ω_plus Ω_minus hval]
    simp [he]
  · have ho : Odd j := Nat.not_even_iff_odd.mp he
    rw [shimuraParityPeriod]
    change (if Even j then Ω_plus else Ω_minus) =
      if (1 : DirichletCharacter ℂ 1) (-1) = (-1 : ℂ) ^ j then Ω_plus else Ω_minus
    rw [h1, ho.neg_one_pow]
    have hne : (1 : ℂ) ≠ -1 := by norm_num
    simp [he, hne]

/-- Non-vanishing of `shimuraParityPeriod` whenever $\Omega_+ \ne 0$ and $\Omega_- \ne 0$. -/
theorem shimuraParityPeriod_ne_zero {Ω_plus Ω_minus : ℂ}
    (hplus : Ω_plus ≠ 0) (hminus : Ω_minus ≠ 0) (j : ℕ) :
    shimuraParityPeriod Ω_plus Ω_minus j ≠ 0 := by
  unfold shimuraParityPeriod
  split_ifs <;> assumption

/-- **Concrete Eichler--Shimura Critical Period Identity**: for every cuspidal newform
$f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$) and critical integer $1 \le j \le k - 1$,
pairing `criticalBettiCycle N k j` against $\omega_f$ equals `bettiGeodesicPeriod f j`,
`criticalArchimedeanPeriod f hk0 j`, and $\Gamma(j)(-2\pi i)^{-j} L(f, j)$. -/
theorem eichlerShimuraPairing_criticalBettiCycle {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    eichlerShimuraPairing N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂)
        (cuspFormOfWeightGeTwo hk f.toCuspForm) =
      BettiModularRegulator.bettiGeodesicPeriod f j ∧
    eichlerShimuraPairing N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂)
        (cuspFormOfWeightGeTwo hk f.toCuspForm) =
      ShimuraPeriods.criticalArchimedeanPeriod f hk0 j ∧
    eichlerShimuraPairing N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂)
        (cuspFormOfWeightGeTwo hk f.toCuspForm) =
      Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
        ModularForm.L hk0 f.toCuspForm (j : ℂ) := by
  have h1 :
      eichlerShimuraPairing N (k - 2) (criticalBettiCycle N k j hk hj₁ hj₂)
          (cuspFormOfWeightGeTwo hk f.toCuspForm) =
        BettiModularRegulator.bettiGeodesicPeriod f j := by
    rw [criticalBettiCycle, eichlerShimuraPairing_symbol]
    change TauCeti.cuspIntegral _ _ _ =
      TauCeti.cuspIntegral (fun τ : ℍ ↦ f.toCuspForm τ * (τ : ℂ) ^ (j - 1))
        ((0 : ℚ) : OnePoint ℚ) ∞
    congr 1
    ext τ
    simp only [TauCeti.ModularSymbols.periodIntegrand_apply, coe_cuspFormOfWeightGeTwo,
      TauCeti.coe_binaryFormMonomialBasis, map_mul, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one]
  have h2 := (BettiModularRegulator.bettiGeodesicPeriod_eq_archimedeanL_and_birch f hk0 hj₁).1
  refine ⟨h1, h1.trans h2, ?_⟩
  rw [h1, h2, ShimuraPeriods.criticalArchimedeanPeriod_def]

/-- **Exact Eichler--Shimura Period Pairing Factorization & Opposite-Sign Vanishing**:
for any nonzero Shimura periods $(\Omega_+, \Omega_-)$ and critical $1 \le j \le k - 1$,
$\langle \delta_{N, k, j}^\pm, \omega_f \rangle_{\mathrm{ES}} =
\Omega_f^\pm \cdot L_{\mathrm{alg}}(f, j)$ on matching parity, while
$\langle \delta_{N, k, j}^\mp, \omega_f \rangle_{\mathrm{ES}} = 0$ on opposite parity. -/
theorem eichlerShimuraPairing_matched_and_mismatched {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1)
    {Ω_plus Ω_minus : ℂ} (hplus : Ω_plus ≠ 0) (hminus : Ω_minus ≠ 0) :
    eichlerShimuraPairing N (k - 2) (matchedCriticalBettiCycle N k j hk hj₁ hj₂)
        (cuspFormOfWeightGeTwo hk f.toCuspForm) =
      shimuraParityPeriod Ω_plus Ω_minus j *
        KatoSelmer.algebraicTwistedLValue Ω_plus Ω_minus f.toCuspForm
          (1 : DirichletCharacter ℂ 1) j ∧
    eichlerShimuraPairing N (k - 2) (mismatchedCriticalBettiCycle N k j hk hj₁ hj₂)
        (cuspFormOfWeightGeTwo hk f.toCuspForm) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [matchedCriticalBettiCycle_eq,
      (eichlerShimuraPairing_criticalBettiCycle f hk hk0 hj₁ hj₂).1]
    have hΩ : shimuraParityPeriod Ω_plus Ω_minus j ≠ 0 :=
      shimuraParityPeriod_ne_zero hplus hminus j
    change BettiModularRegulator.bettiGeodesicPeriod f j =
      shimuraParityPeriod Ω_plus Ω_minus j *
        (gaussSum (1 : DirichletCharacter ℂ 1)⁻¹ ZMod.stdAddChar *
          KatoSelmer.criticalTwistPeriod f.toCuspForm (1 : DirichletCharacter ℂ 1) j /
          KatoSelmer.shimuraSignPeriod Ω_plus Ω_minus (1 : DirichletCharacter ℂ 1) j)
    rw [← shimuraParityPeriod_eq_shimuraSignPeriod]
    have hgs : gaussSum (1 : DirichletCharacter ℂ 1)⁻¹ ZMod.stdAddChar = 1 := by
      rw [inv_one, gaussSum, Finset.sum_eq_single (0 : ZMod 1)]
      · have h01 : (0 : ZMod 1) = 1 := Subsingleton.elim _ _
        rw [AddChar.map_zero_eq_one, mul_one, h01, map_one]
      · intro b _ hb
        exact absurd (Subsingleton.elim b 0) hb
      · intro hmem
        exact absurd (Finset.mem_univ (0 : ZMod 1)) hmem
    rw [hgs, one_mul, mul_div_cancel₀ _ hΩ]
    have htw : KatoSelmer.criticalTwistPeriod f.toCuspForm (1 : DirichletCharacter ℂ 1) j =
        BettiModularRegulator.bettiGeodesicPeriod f j := by
      have hL1 := KatoSelmer.birchModular_criticalTwistPeriod_eq_L (hk := hk0)
        f.toCuspForm (1 : DirichletCharacter ℂ 1) hj₁
      have hL2 := (BettiModularRegulator.bettiGeodesicPeriod_eq_archimedeanL_and_birch f hk0
        hj₁).2.2
      rw [hgs] at hL2
      rw [hL1, hL2]
      change (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0 (KatoSelmer.twistedCuspForm f.toCuspForm
            (1 : DirichletCharacter ℂ 1)) (j : ℂ) =
        1 * (Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j) *
          ModularForm.L hk0 (KatoSelmer.twistedCuspForm f.toCuspForm
            (1 : DirichletCharacter ℂ 1)) (j : ℂ)
      ring
    exact htw.symm
  · rw [mismatchedCriticalBettiCycle_eq_zero, map_zero, LinearMap.zero_apply]

/-- **Unconditional Eichler--Shimura Period Algebraicity Decomposition**: for every cuspidal
newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$, `[NumberField (CoefficientField f)]`),
there exist nonzero complex periods $\Omega_+, \Omega_- \in \mathbb{C}^\times$ such that for every
critical integer $1 \le j \le k - 1$, there exists an algebraic critical ratio
$L_{\mathrm{alg}} \in K_f$ satisfying:
1. $\langle \delta_{N, k, j}^\pm, \omega_f \rangle_{\mathrm{ES}} = \Omega_f^\pm \cdot
   L_{\mathrm{alg}}$,
2. $\langle \delta_{N, k, j}^\mp, \omega_f \rangle_{\mathrm{ES}} = 0$, and
3. $L_{\mathrm{alg}} \ne 0 \iff L(f, j) \ne 0 \iff
   \langle \delta_{N, k, j}^\pm, \omega_f \rangle_{\mathrm{ES}} \ne 0$. -/
theorem exists_eichlerShimura_shimuraPeriod_decomposition {N k : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    [NumberField (TauCeti.CoefficientField f)] :
    ∃ (Ω_plus Ω_minus : ℂ),
      Ω_plus ≠ 0 ∧ Ω_minus ≠ 0 ∧
      ∀ {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1),
        ∃ l_alg : TauCeti.CoefficientField f,
          eichlerShimuraPairing N (k - 2) (matchedCriticalBettiCycle N k j hk hj₁ hj₂)
              (cuspFormOfWeightGeTwo hk f.toCuspForm) =
            shimuraParityPeriod Ω_plus Ω_minus j * (l_alg : ℂ) ∧
          (l_alg : ℂ) =
            KatoSelmer.algebraicTwistedLValue Ω_plus Ω_minus f.toCuspForm
              (1 : DirichletCharacter ℂ 1) j ∧
          eichlerShimuraPairing N (k - 2) (mismatchedCriticalBettiCycle N k j hk hj₁ hj₂)
              (cuspFormOfWeightGeTwo hk f.toCuspForm) = 0 ∧
          (l_alg ≠ 0 ↔ ModularForm.L hk0 f.toCuspForm (j : ℂ) ≠ 0) ∧
          (eichlerShimuraPairing N (k - 2) (matchedCriticalBettiCycle N k j hk hj₁ hj₂)
              (cuspFormOfWeightGeTwo hk f.toCuspForm) ≠ 0 ↔
            ModularForm.L hk0 f.toCuspForm (j : ℂ) ≠ 0) := by
  obtain ⟨Ω_plus, Ω_minus, hplus, hminus, halg⟩ :=
    ShimuraPeriods.exists_shimuraPeriods_algebraicLValue f hk hk0
  refine ⟨Ω_plus, Ω_minus, hplus, hminus, fun {j} hj₁ hj₂ ↦ ?_⟩
  have hmem : ShimuraPeriods.criticalArchimedeanPeriod f hk0 j /
      shimuraParityPeriod Ω_plus Ω_minus j ∈ TauCeti.CoefficientField f := halg hj₁ hj₂
  refine ⟨⟨_, hmem⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hΩ := shimuraParityPeriod_ne_zero hplus hminus j
    rw [matchedCriticalBettiCycle_eq,
      (eichlerShimuraPairing_criticalBettiCycle f hk hk0 hj₁ hj₂).2.1]
    exact (mul_div_cancel₀ _ hΩ).symm
  · have hpair := (eichlerShimuraPairing_matched_and_mismatched f hk hk0 hj₁ hj₂ hplus hminus).1
    have hΩ := shimuraParityPeriod_ne_zero hplus hminus j
    rw [matchedCriticalBettiCycle_eq,
      (eichlerShimuraPairing_criticalBettiCycle f hk hk0 hj₁ hj₂).2.1] at hpair
    exact (div_eq_iff hΩ).mpr (by rw [mul_comm]; exact hpair)
  · exact (eichlerShimuraPairing_matched_and_mismatched f hk hk0 hj₁ hj₂ hplus hminus).2
  · have hΩ := shimuraParityPeriod_ne_zero hplus hminus j
    have hgam : Complex.Gamma (j : ℂ) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm ↦ ?_
      have : (j : ℂ) + (m : ℂ) = 0 := by linear_combination hm
      have hnat : j + m = 0 := by exact_mod_cast this
      omega
    have hval : ((⟨ShimuraPeriods.criticalArchimedeanPeriod f hk0 j /
        shimuraParityPeriod Ω_plus Ω_minus j, hmem⟩ : TauCeti.CoefficientField f) : ℂ) =
      Complex.Gamma (j : ℂ) / (-2 * Real.pi * Complex.I) ^ j *
        ModularForm.L hk0 f.toCuspForm (j : ℂ) / shimuraParityPeriod Ω_plus Ω_minus j := rfl
    rw [← Subtype.coe_ne_coe, ZeroMemClass.coe_zero, hval]
    simp [div_eq_zero_iff, mul_eq_zero, hΩ, hgam]
  · have hgam : Complex.Gamma (j : ℂ) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm ↦ ?_
      have : (j : ℂ) + (m : ℂ) = 0 := by linear_combination hm
      have hnat : j + m = 0 := by exact_mod_cast this
      omega
    rw [matchedCriticalBettiCycle_eq,
      (eichlerShimuraPairing_criticalBettiCycle f hk hk0 hj₁ hj₂).2.2]
    simp [div_eq_zero_iff, mul_eq_zero, hgam]

end EichlerShimuraPeriod

/-! ### 3. Hecke--Euler Depletion Operator on Modular Symbols and Euler-Factor Equivariance -/

section HeckeEulerDepletion

/-- **Modular-Symbol Hecke--Euler Depletion Operator** at a good prime $p \nmid N$, weight
$k \ge 2$, and twist $j$:
$$\mathcal{E}_{p, j}^{\mathrm{MS}} := \mathrm{id} - p^{-j} T_p + p^{k - 1 - 2j} \langle p \rangle
  \in \mathrm{End}_{\mathbb{C}}\!\big(\mathbb{M}_{k - 2}(\Gamma_1(N); \mathbb{C})\big).$$ -/
@[expose] def eulerDepletionSymbolOp (N k p j : ℕ) [NeZero N] [NeZero p]
    (hpN : Nat.Coprime p N) :
    Module.End ℂ (TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2)) :=
  LinearMap.id -
    (((p : ℂ) ^ j)⁻¹) • TauCeti.ModularSymbols.heckeTSymbol ℂ (k - 2) N p +
    ((p : ℂ) ^ (k - 1) * ((p : ℂ) ^ (2 * j))⁻¹) •
      TauCeti.ModularSymbols.diamondSymbol ℂ (k - 2) N (ZMod.unitOfCoprime p hpN)

private lemma heckeTCuspNat_newform_prime {N k p : ℕ} [NeZero N] [NeZero p]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hp : p.Prime) (hpN : ¬ (p ∣ N)) :
    heckeTCuspNat (k : ℤ) p f.toCuspForm =
      (qExpansion 1 f.toCuspForm).coeff p • f.toCuspForm := by
  have hcop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN
  have heig : heckeTCuspNat (k : ℤ) p f.toCuspForm =
      f.eigenvalue ⟨p, hp.pos⟩ hcop • f.toCuspForm := by
    have h := congrArg Subtype.val
      (f.heckeRingHomCuspCharSpace_heckeTGeneratorGamma0_eq_smul
        (x := ⟨f.toCuspForm, f.mem_charSpace⟩) rfl rfl hp hcop)
    rw [HeckeRing.GL2.coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 (k : ℤ) f.χ hp] at h
    exact h
  have hval : f.eigenvalue ⟨p, hp.pos⟩ hcop = (qExpansion 1 f.toCuspForm).coeff p := by
    have hcoeff := f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hcop
    exact hcoeff.symm
  rw [heig, hval]

private lemma heckeTCuspNat_cast {N p : ℕ} [NeZero N] [NeZero p] {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k₁) :
    heckeTCuspNat k₂ p (cast (congrArg (CuspForm ((Gamma1 N).map (mapGL ℝ))) h) f) =
      cast (congrArg (CuspForm ((Gamma1 N).map (mapGL ℝ))) h) (heckeTCuspNat k₁ p f) := by
  subst h
  rfl

private lemma diamondOpCusp_cast {N : ℕ} {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (d : (ZMod N)ˣ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k₁) :
    diamondOpCusp k₂ d (cast (congrArg (CuspForm ((Gamma1 N).map (mapGL ℝ))) h) f) =
      cast (congrArg (CuspForm ((Gamma1 N).map (mapGL ℝ))) h) (diamondOpCusp k₁ d f) := by
  subst h
  rfl

private lemma cuspForm_cast_smul {N : ℕ} {k₁ k₂ : ℤ} (h : k₁ = k₂) (c : ℂ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k₁) :
    cast (congrArg (CuspForm ((Gamma1 N).map (mapGL ℝ))) h) (c • f) =
      c • cast (congrArg (CuspForm ((Gamma1 N).map (mapGL ℝ))) h) f := by
  subst h
  rfl

private lemma heckeTCuspNat_cuspFormOfWeightGeTwo {N k p : ℕ} [NeZero N] [NeZero p]
    (hk : 2 ≤ k) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    heckeTCuspNat (((k - 2 : ℕ) : ℤ) + 2) p (cuspFormOfWeightGeTwo hk f) =
      cuspFormOfWeightGeTwo hk (heckeTCuspNat (k : ℤ) p f) :=
  heckeTCuspNat_cast (by omega) f

private lemma diamondOpCusp_cuspFormOfWeightGeTwo {N k : ℕ}
    (hk : 2 ≤ k) (d : (ZMod N)ˣ) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    diamondOpCusp (((k - 2 : ℕ) : ℤ) + 2) d (cuspFormOfWeightGeTwo hk f) =
      cuspFormOfWeightGeTwo hk (diamondOpCusp (k : ℤ) d f) :=
  diamondOpCusp_cast (by omega) d f

private lemma cuspFormOfWeightGeTwo_smul {N k : ℕ} (hk : 2 ≤ k) (c : ℂ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ)) :
    cuspFormOfWeightGeTwo hk (c • f) = c • cuspFormOfWeightGeTwo hk f :=
  cuspForm_cast_smul (by omega) c f

/-- **Exact Hecke--Euler Depletion Theorem for `eichlerShimuraPairing`**:
for EVERY cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$), good prime
$p \nmid N$, twist $j \in \mathbb{N}$, and modular symbol $\delta \in
\mathbb{M}_{k - 2}(\Gamma_1(N); \mathbb{C})$:
$$\langle \mathcal{E}_{p, j}^{\mathrm{MS}}(\delta), \omega_f \rangle_{\mathrm{ES}} =
  E_p(f, j) \cdot \langle \delta, \omega_f \rangle_{\mathrm{ES}},$$
where $E_p(f, j) = \mathrm{BettiModularRegulator.heckeEulerFactor}(f, k, j, p) \in K_f$. -/
theorem eichlerShimuraPairing_eulerDepletionSymbolOp {N k p : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k)
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) (j : ℕ)
    (δ : TauCeti.ModularSymbols ℂ (Gamma1 N) (k - 2)) :
    have _ : NeZero p := ⟨hp.ne_zero⟩
    eichlerShimuraPairing N (k - 2)
        (eulerDepletionSymbolOp N k p j (hp.coprime_iff_not_dvd.mpr hpN) δ)
        (cuspFormOfWeightGeTwo hk f.toCuspForm) =
      ((BettiModularRegulator.heckeEulerFactor f hk j p hp hpN :
          TauCeti.CoefficientField f) : ℂ) *
        eichlerShimuraPairing N (k - 2) δ (cuspFormOfWeightGeTwo hk f.toCuspForm) := by
  intro _
  have hT := heckeTCuspNat_newform_prime f hp hpN
  have hD : diamondOpCusp (k : ℤ) (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN))
      f.toCuspForm =
      (f.χ (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN)) : ℂ) • f.toCuspForm :=
    TauCeti.diamondOpCusp_apply_of_mem_cuspFormCharSpace (k : ℤ) f.χ _ f.mem_charSpace
  simp only [eulerDepletionSymbolOp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, map_add, map_sub, LinearMap.map_smul,
    eichlerShimuraPairing_heckeTSymbol, eichlerShimuraPairing_diamondSymbol,
    heckeTCuspNat_cuspFormOfWeightGeTwo, diamondOpCusp_cuspFormOfWeightGeTwo,
    hT, hD, cuspFormOfWeightGeTwo_smul, smul_eq_mul, BettiModularRegulator.coe_heckeEulerFactor,
    Matrix.GeneralLinearGroup.coe_newformCoeffInt, Matrix.GeneralLinearGroup.coe_newformCharInt]
  ring

/-- **Euler-Depleted Signed Eichler--Shimura Period Pairing**: on the sign-matched critical cycle
$\delta_{N, k, j}^\pm$, applying $\mathcal{E}_{p, j}^{\mathrm{MS}}$ scales $\Omega_f^\pm \cdot
L_{\mathrm{alg}}(f, j)$ by the exact local Euler factor $E_p(f, j) \in K_f$. -/
theorem eichlerShimuraPairing_eulerDepleted_matched {N k p : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1)
    {Ω_plus Ω_minus : ℂ} (hplus : Ω_plus ≠ 0) (hminus : Ω_minus ≠ 0) :
    have _ : NeZero p := ⟨hp.ne_zero⟩
    eichlerShimuraPairing N (k - 2)
        (eulerDepletionSymbolOp N k p j (hp.coprime_iff_not_dvd.mpr hpN)
          (matchedCriticalBettiCycle N k j hk hj₁ hj₂))
        (cuspFormOfWeightGeTwo hk f.toCuspForm) =
      shimuraParityPeriod Ω_plus Ω_minus j *
        (((BettiModularRegulator.heckeEulerFactor f hk j p hp hpN :
            TauCeti.CoefficientField f) : ℂ) *
          KatoSelmer.algebraicTwistedLValue Ω_plus Ω_minus f.toCuspForm
            (1 : DirichletCharacter ℂ 1) j) := by
  intro _
  rw [eichlerShimuraPairing_eulerDepletionSymbolOp f hk hp hpN j,
    (eichlerShimuraPairing_matched_and_mismatched f hk hk0 hj₁ hj₂ hplus hminus).1]
  ring

/-- **Unconditional Good-Prime Euler Factor Non-Vanishing in the Convergent Half-Plane**:
for any cuspidal newform $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$), good prime
$p \nmid N$, and integer $j$ with $(k : \mathbb{R}) / 2 + 1 < j$, if $L(f, j) \ne 0$ then
`BettiModularRegulator.heckeEulerFactor f hk j p hp hpN ≠ 0`. -/
theorem heckeEulerFactor_ne_zero_of_eulerProduct {N k p j : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    (hp : p.Prime) (hpN : ¬ (p ∣ N)) (hj_re : ((k : ℤ) : ℝ) / 2 + 1 < (j : ℝ))
    (hL : ModularForm.L hk0 f.toCuspForm (j : ℂ) ≠ 0) :
    BettiModularRegulator.heckeEulerFactor f hk j p hp hpN ≠ 0 := by
  have hprod := HeckeRing.GL2.Newform.L_eulerProduct_hasProd (f := f) (hk := hk0)
    (s := (j : ℂ)) (by simpa using hj_re)
  intro hzero
  have hcoe_zero :
      ((BettiModularRegulator.heckeEulerFactor f hk j p hp hpN :
          TauCeti.CoefficientField f) : ℂ) = 0 := by
    rw [hzero, ZeroMemClass.coe_zero]
  have hfac_zero :
      (1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-(j : ℂ)) +
        f.dirichletLift p * (p : ℂ) ^ ((k : ℤ) - 1) * (p : ℂ) ^ (-2 * (j : ℂ))) = 0 := by
    have hcop : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN
    have hdir : f.dirichletLift p = (f.χ (ZMod.unitOfCoprime p hcop) : ℂ) :=
      HeckeRing.GL2.Newform.dirichletLift_apply_of_coprime f hcop
    have hcp1 : (p : ℂ) ^ (-(j : ℂ)) = ((p : ℂ) ^ j)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_natCast]
    have hcp2 : (p : ℂ) ^ (-2 * (j : ℂ)) = ((p : ℂ) ^ (2 * j))⁻¹ := by
      have h2j : (-2 * (j : ℂ)) = -((2 * j : ℕ) : ℂ) := by push_cast; ring
      rw [h2j, Complex.cpow_neg, Complex.cpow_natCast]
    have hcpk : (p : ℂ) ^ ((k : ℤ) - 1) = (p : ℂ) ^ (k - 1) := by
      have hk1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
      rw [hk1, zpow_natCast]
    rw [hdir, hcp1, hcp2, hcpk]
    simpa [BettiModularRegulator.coe_heckeEulerFactor] using hcoe_zero
  set g : Nat.Primes → ℂ := fun q ↦
    (1 - (qExpansion 1 f.toCuspForm).coeff q.val * (q.val : ℂ) ^ (-(j : ℂ)) +
      f.dirichletLift q.val * (q.val : ℂ) ^ ((k : ℤ) - 1) *
        (q.val : ℂ) ^ (-2 * (j : ℂ)))⁻¹
  have hgp : g ⟨p, hp⟩ = 0 := by
    simp only [g, hfac_zero, _root_.inv_zero]
  have hzero_ev : ∀ᶠ s : Finset Nat.Primes in Filter.atTop, (∏ q ∈ s, g q) = 0 := by
    refine Filter.eventually_atTop.mpr ⟨{⟨p, hp⟩}, fun s hs ↦ ?_⟩
    exact Finset.prod_eq_zero (hs (Finset.mem_singleton_self _)) hgp
  have htend0 : Filter.Tendsto (fun s : Finset Nat.Primes ↦ ∏ q ∈ s, g q)
      Filter.atTop (nhds (0 : ℂ)) :=
    tendsto_const_nhds.congr' (hzero_ev.mono fun _ hs ↦ hs.symm)
  exact hL (tendsto_nhds_unique hprod htend0)

end HeckeEulerDepletion

/-! ### 4. Level-One Period Polynomial Bridge, Ramanujan $\Delta$ Witnesses, and Sharpness -/

section LevelOneAndWitnesses

/-- **Level-One Eichler--Shimura Period-Polynomial Coordinate Bridge**: for every level-one cusp
form $f \in S_k(\mathrm{SL}_2(\mathbb{Z}))$ ($k \ge 2$) and critical integer $1 \le j \le k - 1$,
the $(k - 1 - j)$-th monomial coordinate of `TauCeti.periodPolynomial` recovers the concrete
Eichler--Shimura period pairing up to the explicit binomial and sign factor
$(-1)^{j - 1} \binom{k - 2}{k - 1 - j}$. -/
theorem periodPolynomial_repr_eq_eichlerShimura {k : ℕ} (hk : 2 ≤ k) (hk0 : 0 < (k : ℤ))
    (f : HeckeRing.GL2.Newform 1 (k : ℤ)) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k - 1) :
    let w := k - 2
    let idx : Fin (w + 1) := ⟨k - 1 - j, by omega⟩
    let fSL : CuspForm 𝒮ℒ (k : ℤ) :=
      CuspForm.restrict (by
        intro g hg
        rcases hg with ⟨γ, _, rfl⟩
        refine ⟨γ, ?_, rfl⟩
        change γ ∈ Gamma1 1
        rw [CongruenceSubgroup.mem_Gamma1_iff, CongruenceSubgroup.Gamma0_mem]
        exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩) f.toCuspForm
    (TauCeti.binaryFormMonomialBasis ℂ w).repr
        (TauCeti.periodPolynomial (by omega : (k : ℤ) = (w : ℤ) + 2) fSL) idx =
      ((-1 : ℂ) ^ (j - 1) * (w.choose (k - 1 - j) : ℂ)) *
        eichlerShimuraPairing 1 w (criticalBettiCycle 1 k j hk hj₁ hj₂)
          (cuspFormOfWeightGeTwo hk f.toCuspForm) := by
  intro w idx fSL
  rw [TauCeti.binaryFormMonomialBasis_repr_periodPolynomial]
  have hidx_val : (idx : ℕ) = k - 1 - j := rfl
  have hwsub : w - (idx : ℕ) = j - 1 := by
    rw [hidx_val]
    omega
  rw [hwsub, hidx_val]
  have hL_eq : ModularForm.Λ hk0 fSL (((j - 1 : ℕ) : ℂ) + 1) =
      ModularForm.Λ hk0 f.toCuspForm (((j - 1 : ℕ) : ℂ) + 1) := by
    rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
    rfl
  rw [hL_eq, (eichlerShimuraPairing_criticalBettiCycle f hk hk0 hj₁ hj₂).1]
  have hgeo : BettiModularRegulator.bettiGeodesicPeriod f j =
      Complex.I ^ (j - 1 + 1) * ModularForm.Λ hk0 f.toCuspForm (((j - 1 : ℕ) : ℂ) + 1) :=
    TauCeti.cuspIntegral_mul_pow_zero_infty hk0 f.toCuspForm (j - 1)
  rw [hgeo]
  ring

/-- **Concrete Exact Euler Factor of Ramanujan's $\Delta$ at $p = 3$**:
since $\tau(3) = 252$ and $\chi_\Delta(3) = 1$, $E_3(\Delta, j) = 1 - 252 \cdot 3^{-j} +
3^{11} \cdot 3^{-2j} \in \mathbb{C}$, giving explicit nonzero values at $j = 10$ and $j = 11$. -/
theorem discriminantNewform_eulerFactor_p3 (j : ℕ) :
    ((BettiModularRegulator.heckeEulerFactor discriminantNewform (by decide) j 3
        Nat.prime_three (by decide) : TauCeti.CoefficientField discriminantNewform) : ℂ) =
      1 - (252 : ℂ) * ((3 : ℂ) ^ j)⁻¹ + (3 : ℂ) ^ 11 * ((3 : ℂ) ^ (2 * j))⁻¹ := by
  rw [BettiModularRegulator.coe_heckeEulerFactor, Matrix.GeneralLinearGroup.coe_newformCoeffInt,
    Matrix.GeneralLinearGroup.coe_newformCharInt, discriminantNewform_coeff_three,
    discriminantNewform_nebentypus]
  norm_num

/-- **Closed `0`-Binder Ground Witness on Ramanujan's $\Delta$ ($k = 12$, $N = 1$,
$p \in \{3, 5, 7\}$, Both Betti Parities $j \in \{8, 9, 10, 11\}$)**:
unconditionally certifies non-vanishing of the matched Eichler--Shimura period pairing
$\langle \delta_{1, 12, j}^\pm, \omega_\Delta \rangle_{\mathrm{ES}}$, non-vanishing of the
local Hecke Euler factor $E_p(\Delta, j)$ at $p = 3, 5, 7$, non-vanishing of the Euler-depleted
Eichler--Shimura pairing, and exact $p = 3$ values at $j = 10$ (even $\delta^+$) and $j = 11$
(odd $\delta^-$). -/
theorem discriminantNewform_eichlerShimura_ground_primes :
    let hk : 2 ≤ 12 := by decide
    let ωΔ := cuspFormOfWeightGeTwo hk discriminantNewform.toCuspForm
    (∀ j : ℕ, (hj8 : 8 ≤ j) → (hj11 : j ≤ 11) →
      eichlerShimuraPairing 1 10
          (matchedCriticalBettiCycle 1 12 j hk (by omega) (by omega)) ωΔ ≠ 0 ∧
      (∀ p ∈ ({3, 5, 7} : Finset ℕ), ∀ (hp : p.Prime),
        have _ : NeZero p := ⟨hp.ne_zero⟩
        BettiModularRegulator.heckeEulerFactor discriminantNewform hk j p hp
            (by rw [Nat.dvd_one]; exact hp.ne_one) ≠ 0 ∧
          eichlerShimuraPairing 1 10
            (eulerDepletionSymbolOp 1 12 p j (Nat.coprime_one_right p)
              (matchedCriticalBettiCycle 1 12 j hk (by omega) (by omega))) ωΔ ≠ 0)) ∧
    ((BettiModularRegulator.heckeEulerFactor discriminantNewform hk 10 3
        Nat.prime_three (by decide) : TauCeti.CoefficientField discriminantNewform) : ℂ) =
      (19600 : ℂ) / 19683 ∧
    ((BettiModularRegulator.heckeEulerFactor discriminantNewform hk 11 3
        Nat.prime_three (by decide) : TauCeti.CoefficientField discriminantNewform) : ℂ) =
      (176896 : ℂ) / 177147 := by
  intro hk ωΔ
  have hk0 : (0 : ℤ) < 12 := by norm_num
  refine ⟨fun j hj8 hj11 ↦ ?_, ?_, ?_⟩
  · have hre : ((12 : ℤ) : ℝ) / 2 + 1 < (j : ℝ) := by
      have : (8 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj8
      linarith
    have hL : ModularForm.L hk0 discriminantNewform.toCuspForm (j : ℂ) ≠ 0 :=
      HeckeRing.GL2.Newform.L_ne_zero_of_lt_re (f := discriminantNewform) (hk := hk0)
        (s := (j : ℂ)) (by simpa using hre)
    have hgam : Complex.Gamma (j : ℂ) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm ↦ ?_
      have : (j : ℂ) + (m : ℂ) = 0 := by linear_combination hm
      have hnat : j + m = 0 := by exact_mod_cast this
      omega
    have h2pi : (-2 * Real.pi * Complex.I : ℂ) ^ j ≠ 0 :=
      pow_ne_zero j (by
        simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
          Real.pi_ne_zero, Complex.I_ne_zero, or_self, not_false_eq_true])
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ 12 - 1 := by omega
    have hpair : eichlerShimuraPairing 1 10
        (matchedCriticalBettiCycle 1 12 j hk hj1 hj2) ωΔ ≠ 0 := by
      rw [matchedCriticalBettiCycle_eq,
        (eichlerShimuraPairing_criticalBettiCycle discriminantNewform hk hk0 hj1 hj2).2.2]
      exact mul_ne_zero (div_ne_zero hgam h2pi) hL
    refine ⟨hpair, fun p _ hp ↦ ?_⟩
    have hp1 : ¬ (p ∣ 1) := by rw [Nat.dvd_one]; exact hp.ne_one
    have hE : BettiModularRegulator.heckeEulerFactor discriminantNewform hk j p hp hp1 ≠ 0 :=
      heckeEulerFactor_ne_zero_of_eulerProduct discriminantNewform hk hk0 hp hp1 hre hL
    have _ : NeZero p := ⟨hp.ne_zero⟩
    refine ⟨hE, ?_⟩
    rw [eichlerShimuraPairing_eulerDepletionSymbolOp discriminantNewform hk hp hp1 j]
    refine mul_ne_zero ?_ hpair
    exact Subtype.coe_ne_coe.mpr hE
  · rw [discriminantNewform_eulerFactor_p3 10]
    norm_num
  · rw [discriminantNewform_eulerFactor_p3 11]
    norm_num

/-- **Drop-One Sharpness #1 (Betti Sign Mismatch)**: on Ramanujan's $\Delta$ at $j = 10$ (even)
and $j = 11$ (odd), although $L(\Delta, j) \ne 0$ and the matched Eichler--Shimura pairing is
nonzero, pairing the opposite-sign Betti projection ($\delta_{1, 12, 10}^-$ and
$\delta_{1, 12, 11}^+$) against $\omega_\Delta$ vanishes identically. -/
theorem sharpness_signMismatch_eichlerShimura_zero :
    let hk : 2 ≤ 12 := by decide
    let ωΔ := cuspFormOfWeightGeTwo hk discriminantNewform.toCuspForm
    eichlerShimuraPairing 1 10
        (plusCriticalBettiCycle 1 12 10 hk (by omega) (by omega)) ωΔ ≠ 0 ∧
    eichlerShimuraPairing 1 10
        (minusCriticalBettiCycle 1 12 10 hk (by omega) (by omega)) ωΔ = 0 ∧
    eichlerShimuraPairing 1 10
        (minusCriticalBettiCycle 1 12 11 hk (by omega) (by omega)) ωΔ ≠ 0 ∧
    eichlerShimuraPairing 1 10
        (plusCriticalBettiCycle 1 12 11 hk (by omega) (by omega)) ωΔ = 0 := by
  intro hk ωΔ
  have h10 := (discriminantNewform_eichlerShimura_ground_primes.1 10 (by omega) (by omega)).1
  have h11 := (discriminantNewform_eichlerShimura_ground_primes.1 11 (by omega) (by omega)).1
  have he10 : Even 10 := ⟨5, rfl⟩
  have hne11 : ¬ Even 11 := by decide
  have hm10 : matchedCriticalBettiCycle 1 12 10 hk (by omega) (by omega) =
      plusCriticalBettiCycle 1 12 10 hk (by omega) (by omega) := by
    simp [matchedCriticalBettiCycle, he10]
  have hm11 : matchedCriticalBettiCycle 1 12 11 hk (by omega) (by omega) =
      minusCriticalBettiCycle 1 12 11 hk (by omega) (by omega) := by
    simp [matchedCriticalBettiCycle, hne11]
  refine ⟨hm10 ▸ h10, ?_, hm11 ▸ h11, ?_⟩
  · rw [(plus_minus_criticalBettiCycle_of_even 1 12 10 hk (by omega) (by omega) he10).2,
      map_zero, LinearMap.zero_apply]
  · rw [(plus_minus_criticalBettiCycle_of_odd 1 12 11 hk (by omega) (by omega)
        (by decide : Odd 11)).2, map_zero, LinearMap.zero_apply]

open _root_.NumberTheory.Iwasawa.KatoSyntomic in
/-- **Drop-One Sharpness #2 (Algebraic Manin Modular-Symbol Parity Contrast)**: pairs the
weight-$4$ level-$5$ Manin symbol (`criticalLValue = 10 ≠ 0` on matching parity) against the
level-$4$ $+$-symbol twisted by the odd character `oddCharMod4` (`criticalLValue = 0` on
mismatched parity). -/
theorem sharpness_algebraicManin_parity_contrast :
    ModularCriticalPeriod.criticalLValue (ModularCriticalPeriod.quadCharMod5 ℚ) 4 2
        (by omega) (by omega) (ModularCriticalPeriod.weight4ManinSymbol ℚ) = 10 ∧
    ModularCriticalPeriod.criticalLValue (ModularCriticalPeriod.oddCharMod4 ℚ) 2 1
        (by omega) (by omega) (ModularCriticalPeriod.mod4PlusSymbol ℚ) = 0 := by
  refine ⟨ModularCriticalPeriod.criticalLValue_weight4ManinSymbol_quadCharMod5 ℚ, ?_⟩
  exact ModularCriticalPeriod.criticalLValue_oddCharMod4_eq_zero_of_mem_plusSubspace
    (ModularCriticalPeriod.mod4PlusSymbol_mem_plusSubspace ℚ)

end LevelOneAndWitnesses

end PaperLib.NumberTheory.Iwasawa.KatoPeriodMatch
