/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Kaehler.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.HidaCongruenceIdeal
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.WilesLenstraCongruence
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSympLie
public import PaperLib.NumberTheory.ModularityLifting.DiamondFujiwaraPatching
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.KrullDimensionBound
public import PaperLib.NumberTheory.ModularityLifting.SchlessingerCriterion.ObstructionPresentation
public import TauCeti.RingTheory.KrullDimension.Integral

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.KrullDimension.Quotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mazur--Kisin Symplectic Galois Deformation Rings and Exact Zero Patching Defect ($g - r = 0$)

Develops the canonical local-to-global symplectic Galois deformation ring presentation,
Taylor--Wiles auxiliary prime balance ($g_Q - r_Q = 0$ from the $4 - 4 = 0$
crystalline/complex-conjugation balance on $\mathfrak{sp}_4$), Auslander--Buchsbaum patching
closure ($R_\emptyset \simeq \mathbb{T}_\emptyset$), and Wiles--Lenstra Kähler-to-congruence
length equality with strict finiteness certification over complete discrete valuation rings, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **The $4 - 4 = 0$ Crystalline / Complex-Conjugation Balance on $\mathfrak{sp}_4(k)$**:
   formalizes the $6$-dimensional regular-weight crystalline Borel filtration
   `sympDefRingCrystFil0 k ≤ gsp4BigImgSp4Lie k` (quotient dimension `4`), the $4$-dimensional
   odd-similitude complex-conjugation fixed space `sympDefRingOddConjFixed k` (yielding exact
   zero defect `4 - 4 = 0`), and the $6$-dimensional even-similitude complex-conjugation fixed
   space `sympDefRingEvenConjFixed k` (yielding positive defect `6 - 4 = 2 > 0`).
2. **Mazur--Kisin Local-to-Global Symplectic Deformation Ring Presentation**: packages the
   obstruction presentation `R_Q ≃ 𝒪⟦X₁, ..., X_g⟧ / I` with `g = dim_k H¹_Q`,
   `I.spanFinrank ≤ dim_k H¹_{Q*}`, Mazur's DVR Krull lower bound `g - r + 1 ≤ dim R_Q`, and
   unobstructed smoothness `I = ⊥` when dual Selmer vanishes.
3. **Taylor--Wiles Auxiliary Prime Balance Formula (`g_Q - r_Q = 0`)**: proves from the
   Greenberg--Wiles Euler characteristic for $\mathrm{Sp}_4$ (torus rank `2`) and the `4 - 4 = 0`
   archimedean/crystalline balance that killing dual Selmer with `q_tw` auxiliary Taylor--Wiles
   primes gives `h¹_Q(ad⁰) = 2 * q_tw = numVars(S_∞)` and exact zero patching defect `l_0 = 0`,
   while a nonzero defect `l_0 > 0` forces `numVars(R_∞) < numVars(S_∞)`.
4. **Kähler--Cotangent Isomorphism, Strict DVR Finiteness, and Patching Closure**:
   proves that every finite-length module over a finite-residue DVR is strictly `Finite`, builds
   the canonical $\mathcal{O}$-linear isomorphism `(𝒪 ⊗_{R, λ} Ω[R⁄𝒪]) ≃ₗ[𝒪] (ker λ).Cotangent`,
   deduces Auslander--Buchsbaum freeness of `M_∞` over `S_∞ = 𝒪⟦Δ_∞⟧`, `R_∞ ≃ S_∞`, and
   `R_∅ ≃ 𝕋_∅`, and establishes the Wiles--Lenstra Kähler length equality
   `Module.length 𝒪 (Ω_{R_∅/𝒪} ⊗ 𝒪) = Module.length 𝒪 (𝒪 ⧸ η_𝕋) < ⊤` with strict `Finite`
   certification on both sides (zero `ENat.toNat ⊤ = 0` loophole).
5. **Nonzero Defect Obstruction (`l_0 > 0`)**: proves via Cayley--Hamilton integrality and
   Cohen--Seidenberg Krull dimension preservation that whenever `numVars(R_∞) < numVars(S_∞)`
   (as forced by `l_0 > 0`), no nontrivial finitely generated `S_∞`-module factoring through
   `R_∞` can be free over `S_∞`.
6. **Ground Realizations and Sharpness**: zero-hypothesis realizations for `q_tw = 0, 1, 2` over
   `ℤ_[11]` (with strict `< ⊤` and `Finite` witnesses), paired with sharpness for `l_0 = 2`
   (`dim H⁰(ℝ, sp_4(𝔽_11))_even = 6 > 4`) breaking `S_∞`-freeness.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ.
  **16**, Springer, 1989, pp. 385--437.
* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) **170**
  (2009), no. 3, 1085--1180.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551.
* F. Diamond, *The Taylor--Wiles construction and multiplicity one*, Invent. Math. **128** (1997),
  no. 2, 379--391.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor--Wiles method*, Invent. Math.
  **211** (2018), no. 1, 297--433.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1986.
-/

public section

open Matrix IsLocalRing
open NumberTheory.ModularityLifting
open NumberTheory.ModularityLifting.PowerSeriesAugmentation
open NumberTheory.ModularityLifting.ModularityIsoDeduction
open NumberTheory.ModularityLifting.DiamondFujiwaraPatching
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open scoped BigOperators TensorProduct SchlessingerHull

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. The $4 - 4 = 0$ Crystalline / Complex-Conjugation Balance on $\mathfrak{sp}_4$ -/

section CrystallineConjugationBalance

/-- Regular-weight crystalline Borel filtration $\mathrm{Fil}^0 \mathfrak{sp}_4(R) \le
\mathfrak{sp}_4(R)$ defined by vanishing of the $4$ positive-root coordinates
`X 0 1 = 0, X 0 2 = 0, X 0 3 = 0, X 1 3 = 0` (so `B = 0` and `A` is lower-triangular, leaving
$6$ coordinates `(a₀₀, a₁₀, a₁₁, c₀₀, c₀₁, c₁₁)`). -/
@[expose]
def sympDefRingCrystFil0 (R : Type*) [CommRing R] : Submodule R (gsp4BigImgSp4Lie R) where
  carrier := {X | X.1 0 1 = 0 ∧ X.1 0 2 = 0 ∧ X.1 0 3 = 0 ∧ X.1 1 3 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' {X Y} hX hY := by
    rcases hX with ⟨h01, h02, h03, h13⟩
    rcases hY with ⟨g01, g02, g03, g13⟩
    exact ⟨by change X.1 0 1 + Y.1 0 1 = 0; rw [h01, g01, add_zero],
      by change X.1 0 2 + Y.1 0 2 = 0; rw [h02, g02, add_zero],
      by change X.1 0 3 + Y.1 0 3 = 0; rw [h03, g03, add_zero],
      by change X.1 1 3 + Y.1 1 3 = 0; rw [h13, g13, add_zero]⟩
  smul_mem' c {X} hX := by
    rcases hX with ⟨h01, h02, h03, h13⟩
    exact ⟨by change c * X.1 0 1 = 0; rw [h01, mul_zero],
      by change c * X.1 0 2 = 0; rw [h02, mul_zero],
      by change c * X.1 0 3 = 0; rw [h03, mul_zero],
      by change c * X.1 1 3 = 0; rw [h13, mul_zero]⟩

/-- Explicit $R$-linear isomorphism `sympDefRingCrystFil0 R ≃ₗ[R] (Fin 6 → R)`. -/
@[expose]
def sympDefRingCrystFil0EquivFin6 (R : Type*) [CommRing R] :
    sympDefRingCrystFil0 R ≃ₗ[R] (Fin 6 → R) where
  toFun X := ![X.1.1 0 0, X.1.1 1 0, X.1.1 1 1, X.1.1 2 0, X.1.1 2 1, X.1.1 3 1]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  invFun v :=
    ⟨⟨!![v 0, 0, 0, 0;
          v 1, v 2, 0, 0;
          v 3, v 4, -v 0, -v 1;
          v 4, v 5, 0, -v 2],
        gsp4BigImg_mem_sp4Lie_iff.mpr ⟨rfl, rfl, by simp, rfl, rfl, rfl⟩⟩,
      ⟨rfl, rfl, rfl, rfl⟩⟩
  left_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨h22, h23, h32, h33, h03, h21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.1.2
    obtain ⟨f01, f02, f03, f13⟩ := X.2
    have f12 : X.1.1 1 2 = 0 := h03.symm.trans f03
    have f32 : X.1.1 3 2 = 0 := by rw [h32, f01, neg_zero]
    fin_cases i <;> fin_cases j <;>
      simp [h22, h23, h33, h21, f01, f02, f03, f12, f13, f32]
  right_inv v := funext fun i ↦ by fin_cases i <;> rfl

/-- Over any field `k`, `sympDefRingCrystFil0 k` has dimension `6` and the crystalline quotient
$\mathfrak{sp}_4(k) / \mathrm{Fil}^0 \mathfrak{sp}_4(k)$ has exact dimension `4`. -/
theorem sympDefRing_finrank_crystFil0_and_quot (k : Type*) [Field k] :
    Module.finrank k (sympDefRingCrystFil0 k) = 6 ∧
      Module.finrank k (gsp4BigImgSp4Lie k ⧸ sympDefRingCrystFil0 k) = 4 := by
  have h6 : Module.finrank k (sympDefRingCrystFil0 k) = 6 := by
    rw [(sympDefRingCrystFil0EquivFin6 k).finrank_eq, Module.finrank_fin_fun]
  have hfin : Module.Finite k (gsp4BigImgSp4Lie k) :=
    Module.Finite.equiv (gsp4BigImgSp4LieEquivFin10 k).symm
  have hadd := Submodule.finrank_quotient_add_finrank (sympDefRingCrystFil0 k)
  rw [h6, gsp4BigImg_finrank_sp4Lie k] at hadd
  exact ⟨h6, by omega⟩

/-- Odd-similitude complex-conjugation fixed subspace
$H^0(\mathbb{R}, \mathfrak{sp}_4(R))_{\mathrm{odd}}$ for $c_{\mathrm{odd}} =
\mathrm{diag}(1, 1, -1, -1) \in \mathrm{GSp}_4(R)$. -/
@[expose]
def sympDefRingOddConjFixed (R : Type*) [CommRing R] : Submodule R (gsp4BigImgSp4Lie R) where
  carrier := {X | (gsp4BigImgOddConjMat R).1 * X.1 * (gsp4BigImgOddConjMat R)⁻¹.1 = X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (gsp4BigImgOddConjMat R).1 * (X.1 + Y.1) * (gsp4BigImgOddConjMat R)⁻¹.1 = X.1 + Y.1
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  smul_mem' c {X} hX := by
    change (gsp4BigImgOddConjMat R).1 * (c • X.1) * (gsp4BigImgOddConjMat R)⁻¹.1 = c • X.1
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- Entrywise characterization of `sympDefRingOddConjFixed k` when `(2 : k) ≠ 0`: $X \in
\mathfrak{sp}_4(k)$ is fixed by $c_{\mathrm{odd}}$ iff its off-diagonal symmetric blocks $B$ and
$C$ vanish (`X = diag(A, -Aᵀ)`). -/
theorem sympDefRing_mem_oddConjFixed_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {X : gsp4BigImgSp4Lie k} :
    X ∈ sympDefRingOddConjFixed k ↔
      X.1 0 2 = 0 ∧ X.1 0 3 = 0 ∧ X.1 1 3 = 0 ∧ X.1 2 0 = 0 ∧ X.1 2 1 = 0 ∧ X.1 3 1 = 0 := by
  change (gsp4BigImgOddConjMat k).1 * X.1 * (gsp4BigImgOddConjMat k)⁻¹.1 = X.1 ↔ _
  have hdiag : ∀ i j : Fin 4,
      ((gsp4BigImgOddConjMat k).1 * X.1 * (gsp4BigImgOddConjMat k)⁻¹.1) i j =
        (![(1 : k), 1, -1, -1] i) * X.1 i j * (![(1 : k), 1, -1, -1] j) := fun i j ↦ by
    change (Matrix.diagonal ![(1 : k), 1, -1, -1] * X.1 *
      Matrix.diagonal ![(1 : k), 1, -1, -1]) i j = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨fun h ↦ ?_, fun ⟨b00, b01, b11, c00, c01, c11⟩ ↦ ?_⟩
  · have kill : ∀ i j : Fin 4,
        (![(1 : k), 1, -1, -1] i) * (![(1 : k), 1, -1, -1] j) = -1 → X.1 i j = 0 := by
      intro i j hsgn
      have hij := congrFun (congrFun h i) j
      rw [hdiag i j] at hij
      have hmul : (2 : k) * X.1 i j = 0 := by
        have h1 : (![(1 : k), 1, -1, -1] i) * (![(1 : k), 1, -1, -1] j) * X.1 i j = X.1 i j := by
          linear_combination hij
        rw [hsgn] at h1
        linear_combination -h1
      exact (mul_eq_zero.mp hmul).resolve_left h2
    exact ⟨kill 0 2 (by simp), kill 0 3 (by simp), kill 1 3 (by simp),
      kill 2 0 (by simp), kill 2 1 (by simp), kill 3 1 (by simp)⟩
  · obtain ⟨_, _, _, _, h03, h21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.2
    have b10 : X.1 1 2 = 0 := h03.symm.trans b01
    have c10 : X.1 3 0 = 0 := h21.symm.trans c01
    ext i j
    rw [hdiag i j]
    fin_cases i <;> fin_cases j <;>
      simp [b00, b01, b10, b11, c00, c01, c10, c11]

/-- Explicit $k$-linear isomorphism `sympDefRingOddConjFixed k ≃ₗ[k] (Fin 4 → k)` when
`(2 : k) ≠ 0`. -/
@[expose]
def sympDefRingOddConjFixedEquivFin4 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    sympDefRingOddConjFixed k ≃ₗ[k] (Fin 4 → k) where
  toFun X := ![X.1.1 0 0, X.1.1 0 1, X.1.1 1 0, X.1.1 1 1]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  invFun v :=
    ⟨⟨!![v 0, v 1, 0, 0;
          v 2, v 3, 0, 0;
          0, 0, -v 0, -v 2;
          0, 0, -v 1, -v 3],
        gsp4BigImg_mem_sp4Lie_iff.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      (sympDefRing_mem_oddConjFixed_iff h2).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  left_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨h22, h23, h32, h33, h03, h21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.1.2
    obtain ⟨b00, b01, b11, c00, c01, c11⟩ := (sympDefRing_mem_oddConjFixed_iff h2).mp X.2
    have b10 : X.1.1 1 2 = 0 := h03.symm.trans b01
    have c10 : X.1.1 3 0 = 0 := h21.symm.trans c01
    fin_cases i <;> fin_cases j <;>
      simp [h22, h23, h32, h33, b00, b01, b10, b11, c00, c01, c10, c11]
  right_inv v := funext fun i ↦ by fin_cases i <;> rfl

/-- **Exact $4 - 4 = 0$ Crystalline / Complex-Conjugation Balance Theorem**: over any field `k`
with `(2 : k) ≠ 0`, `dim_k (sp_4 / Fil⁰) = 4` and `dim_k H⁰(ℝ, sp_4)_odd = 4`, giving exact zero
patching defect `4 - 4 = 0`. -/
theorem sympDefRing_crystalline_oddConj_balance {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    Module.finrank k (gsp4BigImgSp4Lie k ⧸ sympDefRingCrystFil0 k) = 4 ∧
      Module.finrank k (sympDefRingOddConjFixed k) = 4 ∧
      ((Module.finrank k (gsp4BigImgSp4Lie k ⧸ sympDefRingCrystFil0 k) : ℤ) -
        (Module.finrank k (sympDefRingOddConjFixed k) : ℤ)) = 0 := by
  have hcryst := (sympDefRing_finrank_crystFil0_and_quot k).2
  have hodd : Module.finrank k (sympDefRingOddConjFixed k) = 4 := by
    rw [(sympDefRingOddConjFixedEquivFin4 h2).finrank_eq, Module.finrank_fin_fun]
  exact ⟨hcryst, hodd, by omega⟩

/-- Even-similitude complex conjugation matrix $c_{\mathrm{even}} = \mathrm{diag}(1, -1, 1, -1) \in
\mathrm{Sp}_4(R)$ satisfying $c_{\mathrm{even}}^2 = 1$ and $\nu(c_{\mathrm{even}}) = +1$. -/
@[expose]
def sympDefRingEvenConjMat (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 4) R where
  val := Matrix.diagonal ![1, -1, 1, -1]
  inv := Matrix.diagonal ![1, -1, 1, -1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    refine (congrArg Matrix.diagonal (funext fun i ↦ ?_)).trans Matrix.diagonal_one
    fin_cases i <;> simp

/-- `sympDefRingEvenConjMat R` belongs to $\mathrm{Sp}_4(R)$ with similitude $+1$ and order $2$. -/
theorem sympDefRing_evenConjMat_mem_sp4 (R : Type*) [CommRing R] :
    sympDefRingEvenConjMat R ∈ gsp4BigImgSp4Subgroup R ∧
      (sympDefRingEvenConjMat R) ^ 2 = 1 ∧
      gsp4BigImgSimilitudeVal (sympDefRingEvenConjMat R).1 = 1 := by
  have hsp : (sympDefRingEvenConjMat R).1ᵀ * gsp4BigImgStdJ R * (sympDefRingEvenConjMat R).1 =
      gsp4BigImgStdJ R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sympDefRingEvenConjMat, gsp4BigImg_stdJ_eq, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hsp, ?_, gsp4BigImg_similitudeVal_eq (ν := 1) (by simpa only [one_smul] using hsp)⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq]
  exact (sympDefRingEvenConjMat R).val_inv

/-- Even-similitude complex-conjugation fixed subspace
$H^0(\mathbb{R}, \mathfrak{sp}_4(R))_{\mathrm{even}}$ for $c_{\mathrm{even}} =
\mathrm{diag}(1, -1, 1, -1) \in \mathrm{Sp}_4(R)$. -/
@[expose]
def sympDefRingEvenConjFixed (R : Type*) [CommRing R] : Submodule R (gsp4BigImgSp4Lie R) where
  carrier := {X | (sympDefRingEvenConjMat R).1 * X.1 * (sympDefRingEvenConjMat R)⁻¹.1 = X.1}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (sympDefRingEvenConjMat R).1 * (X.1 + Y.1) * (sympDefRingEvenConjMat R)⁻¹.1 =
      X.1 + Y.1
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  smul_mem' c {X} hX := by
    change (sympDefRingEvenConjMat R).1 * (c • X.1) * (sympDefRingEvenConjMat R)⁻¹.1 = c • X.1
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]

/-- Entrywise characterization of `sympDefRingEvenConjFixed k` when `(2 : k) ≠ 0`: $X$ fixes
`(a₀₀, a₁₁, b₀₀, b₁₁, c₀₀, c₁₁)` (dimension `6`) and kills `(a₀₁, a₁₀, b₀₁, c₀₁)`. -/
theorem sympDefRing_mem_evenConjFixed_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {X : gsp4BigImgSp4Lie k} :
    X ∈ sympDefRingEvenConjFixed k ↔
      X.1 0 1 = 0 ∧ X.1 1 0 = 0 ∧ X.1 0 3 = 0 ∧ X.1 2 1 = 0 := by
  change (sympDefRingEvenConjMat k).1 * X.1 * (sympDefRingEvenConjMat k)⁻¹.1 = X.1 ↔ _
  have hdiag : ∀ i j : Fin 4,
      ((sympDefRingEvenConjMat k).1 * X.1 * (sympDefRingEvenConjMat k)⁻¹.1) i j =
        (![(1 : k), -1, 1, -1] i) * X.1 i j * (![(1 : k), -1, 1, -1] j) := fun i j ↦ by
    change (Matrix.diagonal ![(1 : k), -1, 1, -1] * X.1 *
      Matrix.diagonal ![(1 : k), -1, 1, -1]) i j = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨fun h ↦ ?_, fun ⟨a01, a10, b01, c01⟩ ↦ ?_⟩
  · have kill : ∀ i j : Fin 4,
        (![(1 : k), -1, 1, -1] i) * (![(1 : k), -1, 1, -1] j) = -1 → X.1 i j = 0 := by
      intro i j hsgn
      have hij := congrFun (congrFun h i) j
      rw [hdiag i j] at hij
      have hmul : (2 : k) * X.1 i j = 0 := by
        have h1 : (![(1 : k), -1, 1, -1] i) * (![(1 : k), -1, 1, -1] j) * X.1 i j = X.1 i j := by
          linear_combination hij
        rw [hsgn] at h1
        linear_combination -h1
      exact (mul_eq_zero.mp hmul).resolve_left h2
    exact ⟨kill 0 1 (by simp), kill 1 0 (by simp), kill 0 3 (by simp), kill 2 1 (by simp)⟩
  · obtain ⟨_, h23, h32, _, h03, h21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.2
    have f23 : X.1 2 3 = 0 := by rw [h23, a10, neg_zero]
    have f32 : X.1 3 2 = 0 := by rw [h32, a01, neg_zero]
    have f12 : X.1 1 2 = 0 := h03.symm.trans b01
    have f30 : X.1 3 0 = 0 := h21.symm.trans c01
    ext i j
    rw [hdiag i j]
    fin_cases i <;> fin_cases j <;>
      simp [a01, a10, b01, c01, f23, f32, f12, f30]

/-- Explicit $k$-linear isomorphism `sympDefRingEvenConjFixed k ≃ₗ[k] (Fin 6 → k)` when
`(2 : k) ≠ 0`. -/
@[expose]
def sympDefRingEvenConjFixedEquivFin6 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    sympDefRingEvenConjFixed k ≃ₗ[k] (Fin 6 → k) where
  toFun X := ![X.1.1 0 0, X.1.1 1 1, X.1.1 0 2, X.1.1 1 3, X.1.1 2 0, X.1.1 3 1]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  invFun v :=
    ⟨⟨!![v 0, 0, v 2, 0;
          0, v 1, 0, v 3;
          v 4, 0, -v 0, 0;
          0, v 5, 0, -v 1],
        gsp4BigImg_mem_sp4Lie_iff.mpr ⟨rfl, by simp, by simp, rfl, rfl, rfl⟩⟩,
      (sympDefRing_mem_evenConjFixed_iff h2).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  left_inv X := Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨h22, h23, h32, h33, h03, h21⟩ := gsp4BigImg_mem_sp4Lie_iff.mp X.1.2
    obtain ⟨a01, a10, b01, c01⟩ := (sympDefRing_mem_evenConjFixed_iff h2).mp X.2
    have f23 : X.1.1 2 3 = 0 := by rw [h23, a10, neg_zero]
    have f32 : X.1.1 3 2 = 0 := by rw [h32, a01, neg_zero]
    have f12 : X.1.1 1 2 = 0 := h03.symm.trans b01
    have f30 : X.1.1 3 0 = 0 := h21.symm.trans c01
    fin_cases i <;> fin_cases j <;>
      simp [h22, h33, a01, a10, b01, c01, f23, f32, f12, f30]
  right_inv v := funext fun i ↦ by fin_cases i <;> rfl

/-- **Even-Similitude Positive Defect Theorem**: over any field `k` with `(2 : k) ≠ 0`,
`dim_k H⁰(ℝ, sp_4)_even = 6 > 4 = dim_k (sp_4 / Fil⁰)`, yielding positive patching defect
`l_0 = 6 - 4 = 2 > 0`. -/
theorem sympDefRing_evenConj_positive_defect {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    Module.finrank k (sympDefRingEvenConjFixed k) = 6 ∧
      ((Module.finrank k (sympDefRingEvenConjFixed k) : ℤ) -
        (Module.finrank k (gsp4BigImgSp4Lie k ⧸ sympDefRingCrystFil0 k) : ℤ)) = 2 := by
  have heven : Module.finrank k (sympDefRingEvenConjFixed k) = 6 := by
    rw [(sympDefRingEvenConjFixedEquivFin6 h2).finrank_eq, Module.finrank_fin_fun]
  have hcryst := (sympDefRing_finrank_crystFil0_and_quot k).2
  exact ⟨heven, by omega⟩

end CrystallineConjugationBalance

/-! ### 2. Mazur--Kisin Local-to-Global Symplectic Deformation Ring Presentation -/

section MazurKisinPresentation

open CategoryTheory

universe u z

/-- **Mazur--Kisin Local-to-Global Symplectic Deformation Ring Presentation**: for a complete
discrete valuation ring `𝒪` with residue field `k`, a symplectic Galois deformation functor
`D : ArtinLocalAlg 𝒪 k ⥤ Type u` with complete linear obstruction theory `O_D` valued in `V`
(modeling dual Selmer `H¹_{Q*}(G_{ℚ,S∪Q}, ad⁰(1))`), and a formally smooth hull presentation
`R_Q = 𝒪⟦X₁, …, X_g⟧ ⧸ I` (`I ≤ firstOrderMvIdeal 𝒪 g`, where `g = dim_k H¹_Q`):
1. the minimal number of defining relations satisfies
   `I.spanFinrank = finrank k (RelationsCotangent 𝒪 k I) ≤ finrank k V`;
2. `I` is generated by `finrank k V` power series in `firstOrderMvIdeal 𝒪 g` with explicit
   `CNLEquiv`;
3. Mazur's DVR Krull lower bound `(g : ℤ) - (finrank k V : ℤ) + 1 ≤ krullDimNat (𝒪⟦X⟧ ⧸ I)` holds.
-/
theorem sympDefRing_mazur_kisin_presentation {𝒪 k : Type u} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Field k] [Algebra 𝒪 k]
    [SchlessingerHull.IsResidueAlgebra 𝒪 k]
    {D : TauCeti.Deformation.ArtinLocalAlg 𝒪 k ⥤ Type u} {V : Type z} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (O_D : TauCeti.Deformation.ObstructionTheory D V) (hO : O_D.IsComplete)
    {g : ℕ} (I : Ideal (MvPowerSeries (Fin g) 𝒪)) (hI : I ≤ SchlessingerHull.firstOrderMvIdeal 𝒪 g)
    (η : SchlessingerHull.proRepFunctor ((SchlessingerHull.presMvPowerSeriesCNLAlg 𝒪 k g).quotient I
      (hI.trans (SchlessingerHull.firstOrderMvIdeal_le_maximalIdeal 𝒪 g))) ⟶ D)
    [TauCeti.Deformation.IsFormallySmoothNatTrans η] :
    I.spanFinrank = Module.finrank k (SchlessingerHull.RelationsCotangent 𝒪 k I) ∧
      I.spanFinrank ≤ Module.finrank k V ∧
      (∃ (f : Fin (Module.finrank k V) → MvPowerSeries (Fin g) 𝒪)
        (hf : ∀ j, f j ∈ SchlessingerHull.firstOrderMvIdeal 𝒪 g),
        I = Ideal.span (Set.range f) ∧
        Nonempty (SchlessingerHull.CNLEquiv
          ((SchlessingerHull.presMvPowerSeriesCNLAlg 𝒪 k g).quotient I
            (hI.trans (SchlessingerHull.firstOrderMvIdeal_le_maximalIdeal 𝒪 g)))
          (SchlessingerHull.presMvPowerSeriesQuotCNLAlg 𝒪 k g (Ideal.span (Set.range f))
            ((SchlessingerHull.span_range_le_firstOrderMvIdeal hf).trans
              (SchlessingerHull.firstOrderMvIdeal_le_maximalIdeal 𝒪 g))))) ∧
      (g : ℤ) - (Module.finrank k V : ℤ) + 1 ≤
        (SchlessingerHull.krullDimNat (MvPowerSeries (Fin g) 𝒪 ⧸ I) : ℤ) := by
  have hspan : I.spanFinrank = Module.finrank k (SchlessingerHull.RelationsCotangent 𝒪 k I) :=
    SchlessingerHull.spanFinrank_eq_finrank_relationsCotangent (k := k) I
  have hle : I.spanFinrank ≤ Module.finrank k V := by
    rw [hspan]
    exact SchlessingerHull.finrank_relationsCotangent_le_obstruction O_D hO I hI η
  have hpres := SchlessingerHull.exists_obstruction_presentation_cnlEquiv O_D hO I hI η
  have hkrull := SchlessingerHull.krullDimNat_dvr_sub_add_one_le_of_spanFinrank_le
    (hI.trans (SchlessingerHull.firstOrderMvIdeal_le_maximalIdeal 𝒪 g)) hle
  exact ⟨hspan, hle, hpres, hkrull⟩

/-- **Unobstructed Taylor--Wiles Deformation Ring**: when the dual Selmer obstruction space `V`
vanishes (`finrank k V = 0`), the defining ideal `I` of `R_Q` is `⊥`, `R_Q ≃ 𝒪⟦X₁, …, X_g⟧` in
`CNLAlg 𝒪 k`, and `krullDimNat (𝒪⟦X₁, …, X_g⟧ ⧸ I) = g + 1`. -/
theorem sympDefRing_unobstructed_of_dualSelmer_zero {𝒪 k : Type u} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [Field k] [Algebra 𝒪 k]
    [SchlessingerHull.IsResidueAlgebra 𝒪 k]
    {D : TauCeti.Deformation.ArtinLocalAlg 𝒪 k ⥤ Type u} {V : Type z} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (O_D : TauCeti.Deformation.ObstructionTheory D V) (hO : O_D.IsComplete)
    (hV0 : Module.finrank k V = 0) {g : ℕ} (I : Ideal (MvPowerSeries (Fin g) 𝒪))
    (hI : I ≤ SchlessingerHull.firstOrderMvIdeal 𝒪 g)
    (η : SchlessingerHull.proRepFunctor ((SchlessingerHull.presMvPowerSeriesCNLAlg 𝒪 k g).quotient I
      (hI.trans (SchlessingerHull.firstOrderMvIdeal_le_maximalIdeal 𝒪 g))) ⟶ D)
    [TauCeti.Deformation.IsFormallySmoothNatTrans η] :
    I = ⊥ ∧
      Nonempty (SchlessingerHull.CNLEquiv
        ((SchlessingerHull.presMvPowerSeriesCNLAlg 𝒪 k g).quotient I
          (hI.trans (SchlessingerHull.firstOrderMvIdeal_le_maximalIdeal 𝒪 g)))
        (SchlessingerHull.presMvPowerSeriesCNLAlg 𝒪 k g)) ∧
      SchlessingerHull.krullDimNat (MvPowerSeries (Fin g) 𝒪 ⧸ I) = g + 1 := by
  obtain ⟨hbot, heq⟩ :=
    SchlessingerHull.ideal_eq_bot_of_finrank_obstruction_eq_zero O_D hO hV0 I hI η
  refine ⟨hbot, heq, ?_⟩
  subst hbot
  have e : (MvPowerSeries (Fin g) 𝒪 ⧸ (⊥ : Ideal (MvPowerSeries (Fin g) 𝒪))) ≃+*
      MvPowerSeries (Fin g) 𝒪 := RingEquiv.quotientBot _
  rw [SchlessingerHull.krullDimNat_eq_of_ringEquiv e,
    SchlessingerHull.krullDimNat_mvPowerSeries_dvr]

end MazurKisinPresentation

/-! ### 3. Taylor--Wiles Auxiliary Prime Balance Formula (`g_Q - r_Q = 0`) & Defect `l_0` -/

section TaylorWilesBalance

/-- The Calegari--Geraghty patching defect `l_0 = dim H⁰(ℝ, ad⁰) - dim (ad⁰ / Fil⁰)`. -/
@[expose]
def sympDefRingPatchingDefect (crystDim archFixedDim : ℕ) : ℤ :=
  (archFixedDim : ℤ) - (crystDim : ℤ)

/-- Greenberg--Wiles Euler characteristic balance for a Taylor--Wiles auxiliary prime system:
`h¹_Q(ad⁰) - h¹_{Q*}(ad⁰(1)) = (dim(ad⁰/Fil⁰) - dim H⁰(ℝ, ad⁰)) + torusRank * q_tw`. -/
@[expose]
def SympDefRingIsGreenbergWilesBalanced
    (h1Q h1DualQ qTw crystDim archFixedDim torusRank : ℕ) : Prop :=
  (h1Q : ℤ) - (h1DualQ : ℤ) =
    (crystDim : ℤ) - (archFixedDim : ℤ) + (torusRank : ℤ) * (qTw : ℤ)

/-- **General Taylor--Wiles Variable-Defect Identity**: when the dual Selmer group is annihilated
(`h1DualQ = 0`) and `diamondVars = torusRank * qTw`, the shortfall
`numVars(S_∞) - numVars(R_∞)` equals the patching defect `l_0 = archFixedDim - crystDim`. -/
theorem sympDefRing_numVars_defect_eq {h1Q h1DualQ qTw crystDim archFixedDim torusRank
    diamondVars : ℕ}
    (hbal : SympDefRingIsGreenbergWilesBalanced h1Q h1DualQ qTw crystDim archFixedDim torusRank)
    (hdual : h1DualQ = 0) (hdiam : diamondVars = torusRank * qTw) :
    (diamondVars : ℤ) - (h1Q : ℤ) = sympDefRingPatchingDefect crystDim archFixedDim := by
  unfold SympDefRingIsGreenbergWilesBalanced at hbal
  unfold sympDefRingPatchingDefect
  rw [hdual, Nat.cast_zero, sub_zero] at hbal
  rw [hdiam, Nat.cast_mul]
  omega

/-- **Taylor--Wiles Auxiliary Prime Balance Formula for $\mathrm{GSp}_4$ (`g_Q - r_Q = 0`,
`l_0 = 0`)**: combining the `4 - 4 = 0` crystalline/odd-conjugation balance on $\mathfrak{sp}_4(k)$
with the `Sp_4` Cartan rank `2` (`Module.finrank k (gsp4BigImgCartanSubalg k) = 2`) and dual
Selmer vanishing `h¹_{Q*}(ad⁰(1)) = 0` yields `l_0 = 0`, `h¹_Q(ad⁰) = 2 * q_tw = numVars(S_∞)`,
and exact zero patching defect `(h¹_Q : ℤ) - (diamondVars : ℤ) = 0`. -/
theorem sympDefRing_taylorWiles_balance_zero_defect {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {h1Q h1DualQ qTw crystDim archFixedDim torusRank diamondVars : ℕ}
    (hbal : SympDefRingIsGreenbergWilesBalanced h1Q h1DualQ qTw crystDim archFixedDim torusRank)
    (hdual : h1DualQ = 0)
    (hcryst : crystDim = Module.finrank k (gsp4BigImgSp4Lie k ⧸ sympDefRingCrystFil0 k))
    (harch : archFixedDim = Module.finrank k (sympDefRingOddConjFixed k))
    (hrank : torusRank = Module.finrank k (gsp4BigImgCartanSubalg k))
    (hdiam : diamondVars = torusRank * qTw) :
    sympDefRingPatchingDefect crystDim archFixedDim = 0 ∧
      h1Q = 2 * qTw ∧
      diamondVars = 2 * qTw ∧
      h1Q = diamondVars ∧
      (h1Q : ℤ) - (diamondVars : ℤ) = 0 := by
  obtain ⟨h4c, h4o, _⟩ := sympDefRing_crystalline_oddConj_balance h2
  have h2t : torusRank = 2 := hrank.trans (gsp4BigImg_finrank_cartanSubalg k)
  have hdef := sympDefRing_numVars_defect_eq hbal hdual hdiam
  unfold sympDefRingPatchingDefect at hdef ⊢
  rw [hcryst, harch, h4c, h4o] at hdef ⊢
  rw [h2t] at hdiam
  refine ⟨by omega, by omega, hdiam, by omega, by omega⟩

/-- **Strict Variable Deficit under Positive Defect (`l_0 > 0`)**: whenever
`crystDim < archFixedDim` (for example `4 < 6` under even-similitude conjugation), dual Selmer
vanishing forces `numVars(R_∞) < numVars(S_∞)`. -/
theorem sympDefRing_strict_var_deficit_of_pos_defect {h1Q h1DualQ qTw crystDim archFixedDim
    torusRank diamondVars : ℕ}
    (hbal : SympDefRingIsGreenbergWilesBalanced h1Q h1DualQ qTw crystDim archFixedDim torusRank)
    (hdual : h1DualQ = 0) (hdiam : diamondVars = torusRank * qTw)
    (hpos : 0 < sympDefRingPatchingDefect crystDim archFixedDim) :
    h1Q < diamondVars := by
  have hdef := sympDefRing_numVars_defect_eq hbal hdual hdiam
  omega

end TaylorWilesBalance

/-! ### 4. Strict DVR Finiteness, Kähler--Cotangent Isomorphism, and Patching Closure -/

section FinitenessKaehlerAndPatching

private theorem sympDefRing_finite_of_exact_short {R N M P : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] M) (g : M →ₗ[R] P) (hg : Function.Surjective g) (hex : Function.Exact f g)
    [Finite N] [Finite P] : Finite M := by
  classical
  choose sec hsec using hg
  let φ : N × P → M := fun p ↦ f p.1 + sec p.2
  have hsurj : Function.Surjective φ := fun m ↦ by
    have hker : g (m - sec (g m)) = 0 := by rw [map_sub, hsec, sub_self]
    obtain ⟨n, hn⟩ := (hex (m - sec (g m))).mp hker
    refine ⟨(n, g m), ?_⟩
    change f n + sec (g m) = m
    rw [hn, sub_add_cancel]
  exact Finite.of_surjective φ hsurj

/-- **Strict Finiteness of Finite-Length DVR Modules**: over any discrete valuation ring `𝒪` whose
residue field `𝒪 ⧸ maximalIdeal 𝒪` is finite, every `𝒪`-module `M` with `Module.length 𝒪 M < ⊤`
is strictly `Finite` (eliminating any `ENat.toNat ⊤ = 0` loophole). -/
theorem sympDefRing_finite_of_dvr_length_lt_top {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ maximalIdeal 𝒪)]
    [AddCommGroup M] [Module 𝒪 M] (hfin : Module.length 𝒪 M < ⊤) : Finite M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hres_fin : Finite (𝒪 ⧸ Ideal.span {ϖ}) := by
    have heq : Ideal.span {ϖ} = maximalIdeal 𝒪 := dvr_span_uniformizer_eq_maximalIdeal hϖ
    exact Finite.of_equiv (𝒪 ⧸ maximalIdeal 𝒪) (Submodule.quotEquivOfEq _ _ heq).symm.toEquiv
  have hfl : IsFiniteLength 𝒪 M := Module.length_ne_top_iff.mp hfin.ne
  obtain ⟨s, hs_head, hs_last⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfl
  have hsub_fin : ∀ (k : ℕ) (hk : k ≤ s.length), Finite (s ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbot : s ⟨0, Nat.zero_lt_succ _⟩ = ⊥ := hs_head
      have hsub : Subsingleton (s ⟨0, Nat.zero_lt_succ _⟩) := by
        rw [hbot]
        infer_instance
      exact Finite.of_subsingleton
    | succ k ih =>
      intro hk
      have hk_le : k ≤ s.length := Nat.le_of_succ_le hk
      have _ : Finite (s ⟨k, Nat.lt_succ_of_le hk_le⟩) := ih hk_le
      have hcov : s ⟨k, Nat.lt_succ_of_le hk_le⟩ ⋖ s ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
        s.step ⟨k, hk⟩
      let A : Submodule 𝒪 M := s ⟨k, Nat.lt_succ_of_le hk_le⟩
      let B : Submodule 𝒪 M := s ⟨k + 1, Nat.lt_succ_of_le hk⟩
      let K : Submodule 𝒪 B := A.comap B.subtype
      have hAB : A ≤ B := hcov.le
      have hsimp : IsSimpleModule 𝒪 (B ⧸ K) := by
        rw [isSimpleModule_iff_isCoatom]
        refine ⟨fun hKtop ↦ hcov.lt.not_ge fun b hb ↦ ?_, fun C hKC ↦ eq_top_iff.mpr fun b _ ↦ ?_⟩
        · have hbK : (⟨b, hb⟩ : B) ∈ K := hKtop ▸ Submodule.mem_top
          exact hbK
        · let C' : Submodule 𝒪 M := Submodule.map B.subtype C
          have hAC' : A < C' := by
            refine lt_of_le_of_ne (fun a ha ↦ ⟨⟨a, hAB ha⟩, hKC.le ha, rfl⟩) fun heq ↦ ?_
            apply hKC.ne
            refine le_antisymm hKC.le fun x hx ↦ ?_
            have hxC' : x.1 ∈ C' := ⟨x, hx, rfl⟩
            rw [← heq] at hxC'
            exact hxC'
          have hC'B : C' ≤ B := by
            rintro _ ⟨x, _, rfl⟩
            exact x.2
          have hC'eq : C' = B := by
            by_contra hne
            exact hcov.2 hAC' (lt_of_le_of_ne hC'B hne)
          have hbC' : b.1 ∈ C' := hC'eq.symm ▸ b.2
          obtain ⟨y, hyC, hyb⟩ := hbC'
          exact (Subtype.ext hyb) ▸ hyC
      obtain ⟨eSimple⟩ := dvr_simpleModule_nonempty_equiv hϖ hsimp
      have _ : Finite (B ⧸ K) := Finite.of_equiv (𝒪 ⧸ Ideal.span {ϖ}) eSimple.symm.toEquiv
      let eAK : A ≃ₗ[𝒪] K :=
        { toFun := fun x ↦ ⟨⟨x.1, hAB x.2⟩, x.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have _ : Finite K := Finite.of_equiv A eAK.toEquiv
      exact sympDefRing_finite_of_exact_short K.subtype K.mkQ (Submodule.mkQ_surjective K)
        (LinearMap.exact_subtype_mkQ K)
  have htop_fin : Finite (s ⟨s.length, Nat.lt_succ_self _⟩) := hsub_fin s.length le_rfl
  have heq_top : s ⟨s.length, Nat.lt_succ_self _⟩ = ⊤ := hs_last
  let eTop : (s ⟨s.length, Nat.lt_succ_self _⟩) ≃ₗ[𝒪] M :=
    (LinearEquiv.ofEq _ _ heq_top).trans Submodule.topEquiv
  exact Finite.of_equiv _ eTop.toEquiv

/-- Type wrapper equipping `𝒪` with the `R`-algebra structure induced by an augmentation
`lam : R →ₐ[𝒪] 𝒪`, avoiding any typeclass diamond on `𝒪` itself. -/
@[ext]
structure SympDefRingAugBase {𝒪 R : Type*} [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R]
    (lam : R →ₐ[𝒪] 𝒪) where
  /-- Underlying scalar in `𝒪`. -/
  val : 𝒪

namespace SympDefRingAugBase

variable {𝒪 R : Type*} [CommRing 𝒪] [CommRing R] [Algebra 𝒪 R] {lam : R →ₐ[𝒪] 𝒪}

instance instCommRing : CommRing (SympDefRingAugBase lam) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  mul x y := ⟨x.val * y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc _ _ _ := SympDefRingAugBase.ext (add_assoc _ _ _)
  zero_add _ := SympDefRingAugBase.ext (zero_add _)
  add_zero _ := SympDefRingAugBase.ext (add_zero _)
  nsmul_zero _ := SympDefRingAugBase.ext (zero_smul ℕ _)
  nsmul_succ _ _ := SympDefRingAugBase.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := SympDefRingAugBase.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := SympDefRingAugBase.ext (zero_zsmul _)
  zsmul_succ' _ _ := SympDefRingAugBase.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := SympDefRingAugBase.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := SympDefRingAugBase.ext (neg_add_cancel _)
  add_comm _ _ := SympDefRingAugBase.ext (add_comm _ _)
  left_distrib _ _ _ := SympDefRingAugBase.ext (left_distrib _ _ _)
  right_distrib _ _ _ := SympDefRingAugBase.ext (right_distrib _ _ _)
  zero_mul _ := SympDefRingAugBase.ext (zero_mul _)
  mul_zero _ := SympDefRingAugBase.ext (mul_zero _)
  mul_assoc _ _ _ := SympDefRingAugBase.ext (mul_assoc _ _ _)
  one_mul _ := SympDefRingAugBase.ext (one_mul _)
  mul_one _ := SympDefRingAugBase.ext (mul_one _)
  npow_zero _ := SympDefRingAugBase.ext (pow_zero _)
  npow_succ _ _ := SympDefRingAugBase.ext (pow_succ _ _)
  natCast_zero := SympDefRingAugBase.ext Nat.cast_zero
  natCast_succ _ := SympDefRingAugBase.ext (Nat.cast_succ _)
  intCast_ofNat _ := SympDefRingAugBase.ext (Int.cast_natCast _)
  intCast_negSucc _ := SympDefRingAugBase.ext (Int.cast_negSucc _)
  mul_comm _ _ := SympDefRingAugBase.ext (mul_comm _ _)

instance instAlgebraBase : Algebra 𝒪 (SympDefRingAugBase lam) where
  algebraMap :=
    { toFun := fun c ↦ ⟨c⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  smul c x := ⟨c * x.val⟩
  commutes' _ _ := SympDefRingAugBase.ext (mul_comm _ _)
  smul_def' _ _ := rfl

instance instAlgebraTarget : Algebra R (SympDefRingAugBase lam) where
  algebraMap :=
    { toFun := fun r ↦ ⟨lam r⟩
      map_one' := SympDefRingAugBase.ext (map_one lam)
      map_mul' := fun x y ↦ SympDefRingAugBase.ext (map_mul lam x y)
      map_zero' := SympDefRingAugBase.ext (map_zero lam)
      map_add' := fun x y ↦ SympDefRingAugBase.ext (map_add lam x y) }
  smul r x := ⟨lam r * x.val⟩
  commutes' _ _ := SympDefRingAugBase.ext (mul_comm _ _)
  smul_def' _ _ := rfl

instance instIsScalarTower : IsScalarTower 𝒪 R (SympDefRingAugBase lam) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ SympDefRingAugBase.ext (lam.commutes c).symm

end SympDefRingAugBase

/-- Canonical `𝒪`-derivation `r ↦ toCotangent (r - algebraMap (lam r))` from `R` into
`(augIdeal lam).Cotangent`. -/
@[expose]
noncomputable def sympDefRingAugCotangentDeriv {𝒪 R : Type*} [CommRing 𝒪] [CommRing R]
    [Algebra 𝒪 R] (lam : R →ₐ[𝒪] 𝒪) :
    Derivation 𝒪 R (augIdeal lam).Cotangent :=
  let toCotFun : R →ₗ[𝒪] (augIdeal lam).Cotangent :=
    { toFun := fun r ↦ Ideal.toCotangent (augIdeal lam)
        ⟨r - algebraMap 𝒪 R (lam r), by
          change lam (r - algebraMap 𝒪 R (lam r)) = 0
          rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        change x + y - algebraMap 𝒪 R (lam (x + y)) =
          (x - algebraMap 𝒪 R (lam x)) + (y - algebraMap 𝒪 R (lam y))
        rw [map_add, map_add]
        ring
      map_smul' := fun c x ↦ by
        rw [← LinearMap.map_smul_of_tower]
        congr 1
        apply Subtype.ext
        change c • x - algebraMap 𝒪 R (lam (c • x)) = c • (x - algebraMap 𝒪 R (lam x))
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, lam.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, map_mul]
        ring }
  { toLinearMap := toCotFun
    map_one_eq_zero' := by
      have h0 : (⟨(1 : R) - algebraMap 𝒪 R (lam 1), by
          change lam (1 - algebraMap 𝒪 R (lam 1)) = 0
          rw [map_sub, map_one, map_one, map_one, sub_self]⟩ : augIdeal lam) = 0 := by
        apply Subtype.ext
        change (1 : R) - algebraMap 𝒪 R (lam 1) = 0
        rw [map_one, map_one, sub_self]
      change Ideal.toCotangent (augIdeal lam) _ = 0
      rw [h0, map_zero]
    leibniz' := fun x y ↦ by
      let dx : augIdeal lam := ⟨x - algebraMap 𝒪 R (lam x), by
        change lam (x - algebraMap 𝒪 R (lam x)) = 0
        rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
      let dy : augIdeal lam := ⟨y - algebraMap 𝒪 R (lam y), by
        change lam (y - algebraMap 𝒪 R (lam y)) = 0
        rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
      have hprod : dx.1 * dy.1 ∈ (augIdeal lam) ^ 2 := by
        rw [pow_two]
        exact Ideal.mul_mem_mul dx.2 dy.2
      have hid : x * y - algebraMap 𝒪 R (lam (x * y)) - (x * dy.1 + y * dx.1) = -(dx.1 * dy.1) := by
        change x * y - algebraMap 𝒪 R (lam (x * y)) -
          (x * (y - algebraMap 𝒪 R (lam y)) + y * (x - algebraMap 𝒪 R (lam x))) =
          -((x - algebraMap 𝒪 R (lam x)) * (y - algebraMap 𝒪 R (lam y)))
        rw [map_mul, map_mul]
        ring
      change Ideal.toCotangent (augIdeal lam) ⟨x * y - algebraMap 𝒪 R (lam (x * y)), _⟩ =
        x • Ideal.toCotangent (augIdeal lam) dy + y • Ideal.toCotangent (augIdeal lam) dx
      rw [← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq]
      change x * y - algebraMap 𝒪 R (lam (x * y)) - (x * dy.1 + y * dx.1) ∈ (augIdeal lam) ^ 2
      rw [hid]
      exact neg_mem hprod }

/-- **Kähler--Cotangent Isomorphism along an Augmentation**: for any commutative `𝒪`-algebra `R`
and `𝒪`-algebra augmentation `lam : R →ₐ[𝒪] 𝒪`, the base-changed Kähler differential module
`SympDefRingAugBase lam ⊗[R] Ω[R⁄𝒪]` is canonically `𝒪`-linearly isomorphic to the augmentation
cotangent module `(augIdeal lam).Cotangent`. -/
@[expose]
noncomputable def sympDefRingKaehlerBaseChangeEquivCotangent {𝒪 R : Type*} [CommRing 𝒪]
    [CommRing R] [Algebra 𝒪 R] (lam : R →ₐ[𝒪] 𝒪) :
    (SympDefRingAugBase lam ⊗[R] Ω[R⁄𝒪]) ≃ₗ[𝒪] (augIdeal lam).Cotangent := by
  let B := SympDefRingAugBase lam
  let d : Derivation 𝒪 R (augIdeal lam).Cotangent := sympDefRingAugCotangentDeriv lam
  let liftD : Ω[R⁄𝒪] →ₗ[R] (augIdeal lam).Cotangent := d.liftKaehlerDifferential
  have hsmul_eq : ∀ (r : R) (q : (augIdeal lam).Cotangent),
      r • q = (lam r) • q := fun r q ↦ by
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective (augIdeal lam) q
    rw [← map_smul, ← LinearMap.map_smul_of_tower, Ideal.toCotangent_eq]
    change r * x.1 - (lam r) • x.1 ∈ (augIdeal lam) ^ 2
    rw [Algebra.smul_def, ← sub_mul, pow_two]
    refine Ideal.mul_mem_mul ?_ x.2
    change lam (r - algebraMap 𝒪 R (lam r)) = 0
    rw [map_sub, lam.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  let bilin : B →ₗ[R] Ω[R⁄𝒪] →ₗ[R] (augIdeal lam).Cotangent :=
    { toFun := fun b ↦
        { toFun := fun ω ↦ b.val • liftD ω
          map_add' := fun ω₁ ω₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun r ω ↦ by
            change b.val • liftD (r • ω) = r • (b.val • liftD ω)
            rw [liftD.map_smul, smul_comm] }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun ω ↦ by
        change (b₁.val + b₂.val) • liftD ω = b₁.val • liftD ω + b₂.val • liftD ω
        rw [add_smul]
      map_smul' := fun r b ↦ LinearMap.ext fun ω ↦ by
        change (lam r * b.val) • liftD ω = r • (b.val • liftD ω)
        rw [hsmul_eq r, smul_smul] }
  let toCotR : (B ⊗[R] Ω[R⁄𝒪]) →ₗ[R] (augIdeal lam).Cotangent := TensorProduct.lift bilin
  let toCot : (B ⊗[R] Ω[R⁄𝒪]) →ₗ[𝒪] (augIdeal lam).Cotangent := toCotR.restrictScalars 𝒪
  have hkillB : ∀ x : augIdeal lam, x.1 • (1 : B) = 0 := fun x ↦ by
    apply SympDefRingAugBase.ext
    have hx0 : lam x.1 = 0 := x.2
    change lam x.1 * 1 = 0
    rw [hx0, zero_mul]
  let rawFrom : (augIdeal lam) →ₗ[R] (B ⊗[R] Ω[R⁄𝒪]) :=
    { toFun := fun x ↦ (1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R x.1
      map_add' := fun x y ↦ by
        change (1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R (x.1 + y.1) = _
        rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun r x ↦ by
        change (1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R (r * x.1) =
          r • ((1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R x.1)
        rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          TensorProduct.tmul_smul, show x.1 • ((1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R r) =
            (x.1 • (1 : B)) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R r from TensorProduct.smul_tmul' _ _ _,
          hkillB x, TensorProduct.zero_tmul, add_zero] }
  let fromCotR : (augIdeal lam).Cotangent →ₗ[R] (B ⊗[R] Ω[R⁄𝒪]) :=
    Submodule.liftQ _ rawFrom <| by
      rw [Submodule.smul_eq_map₂]
      refine iSup_le fun x ↦ Submodule.map_le_iff_le_comap.mpr fun y _ ↦ ?_
      change (1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R (x.1 * y.1) = 0
      rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        hkillB x, hkillB y, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
  let fromCot : (augIdeal lam).Cotangent →ₗ[𝒪] (B ⊗[R] Ω[R⁄𝒪]) := fromCotR.restrictScalars 𝒪
  refine LinearEquiv.ofLinearMap toCot fromCot ?_ ?_
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective (augIdeal lam) q
    change toCotR ((1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R x.1) =
      Ideal.toCotangent (augIdeal lam) x
    simp only [toCotR, TensorProduct.lift.tmul, bilin, LinearMap.coe_mk, AddHom.coe_mk]
    change (1 : 𝒪) • liftD (KaehlerDifferential.D 𝒪 R x.1) = _
    rw [one_smul, Derivation.liftKaehlerDifferential_comp_D]
    have hx0 : lam x.1 = 0 := x.2
    change Ideal.toCotangent (augIdeal lam) ⟨x.1 - algebraMap 𝒪 R (lam x.1), _⟩ =
      Ideal.toCotangent (augIdeal lam) x
    apply congrArg (Ideal.toCotangent (augIdeal lam))
    apply Subtype.ext
    change x.1 - algebraMap 𝒪 R (lam x.1) = x.1
    rw [hx0, map_zero, sub_zero]
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul b ω =>
      obtain ⟨f, rfl⟩ := KaehlerDifferential.linearCombination_surjective 𝒪 R ω
      induction f using Finsupp.induction_linear with
      | zero =>
        change fromCot (toCot (b ⊗ₜ[R] 0)) = b ⊗ₜ[R] 0
        rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add f₁ f₂ h₁ h₂ =>
        change fromCot (toCot (b ⊗ₜ[R]
          (Finsupp.linearCombination R (KaehlerDifferential.D 𝒪 R) (f₁ + f₂)))) = _
        rw [map_add, TensorProduct.tmul_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | single r s =>
        rw [Finsupp.linearCombination_single]
        change fromCot (toCot (b ⊗ₜ[R] (s • KaehlerDifferential.D 𝒪 R r))) =
          b ⊗ₜ[R] (s • KaehlerDifferential.D 𝒪 R r)
        have htmul : b ⊗ₜ[R] (s • KaehlerDifferential.D 𝒪 R r) =
            (b.val * lam s) • ((1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R r) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
          congr 1
          apply SympDefRingAugBase.ext
          change lam s * b.val = (b.val * lam s) * 1
          ring
        rw [htmul, map_smul, map_smul]
        congr 1
        change fromCotR (toCotR ((1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R r)) =
          (1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R r
        simp only [toCotR, TensorProduct.lift.tmul, bilin, LinearMap.coe_mk, AddHom.coe_mk]
        change fromCotR ((1 : 𝒪) • liftD (KaehlerDifferential.D 𝒪 R r)) = _
        rw [one_smul, Derivation.liftKaehlerDifferential_comp_D]
        change (1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R (r - algebraMap 𝒪 R (lam r)) =
          (1 : B) ⊗ₜ[R] KaehlerDifferential.D 𝒪 R r
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
    | add t₁ t₂ h₁ h₂ =>
      change fromCot (toCot (t₁ + t₂)) = t₁ + t₂
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂

/-- **Length Equality between Base-Changed Kähler Differentials and Augmentation Cotangent**:
`Module.length 𝒪 (SympDefRingAugBase lam ⊗[R] Ω[R⁄𝒪]) = Module.length 𝒪 (augIdeal lam).Cotangent`.
-/
theorem sympDefRing_length_kaehler_eq_cotangent {𝒪 R : Type*} [CommRing 𝒪] [CommRing R]
    [Algebra 𝒪 R] (lam : R →ₐ[𝒪] 𝒪) :
    Module.length 𝒪 (SympDefRingAugBase lam ⊗[R] Ω[R⁄𝒪]) =
      Module.length 𝒪 (augIdeal lam).Cotangent :=
  (sympDefRingKaehlerBaseChangeEquivCotangent lam).length_eq

/-- **Auslander--Buchsbaum Zero-Defect Patching Closure (`l_0 = 0`, `R_∞ ≃ S_∞`, `R_∅ ≃ 𝕋_∅`)**:
over a DVR `𝒪` with uniformizer `ϖ` and `q_tw` Taylor--Wiles primes (`2 * q_tw` diamond
variables in `S_∞ = 𝒪⟦Y₀, …, Y_{2*q_tw-1}⟧`), depth equality (`(coordVarList 𝒪 (2*q_tw) ++ [C ϖ])`
weakly `M_∞`-regular) forces `M_∞` free over `S_∞`, `S_∞ ≃+* R_∞`, `M_∞` free over `R_∞`,
specialization `R_∅ ≃+* 𝕋_∅` modulo `Δ_∞`, and Hecke-module freeness of coinvariants. -/
theorem sympDefRing_zeroDefect_patching_closure {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (q_tw : ℕ) {R_inf M_inf HeckeT : Type*}
    [CommRing R_inf] [CommRing HeckeT] [Algebra (MvPowerSeries (Fin (2 * q_tw)) 𝒪) R_inf]
    [AddCommGroup M_inf] [Module (MvPowerSeries (Fin (2 * q_tw)) 𝒪) M_inf] [Module R_inf M_inf]
    [IsScalarTower (MvPowerSeries (Fin (2 * q_tw)) 𝒪) R_inf M_inf]
    [Algebra (R_inf ⧸ patchedAugmentationIdeal 𝒪 (2 * q_tw) R_inf) HeckeT]
    [Module HeckeT (Coinvariants (patchedAugmentationIdeal 𝒪 (2 * q_tw) R_inf) M_inf)]
    [IsScalarTower (R_inf ⧸ patchedAugmentationIdeal 𝒪 (2 * q_tw) R_inf) HeckeT
      (Coinvariants (patchedAugmentationIdeal 𝒪 (2 * q_tw) R_inf) M_inf)]
    [Nontrivial M_inf] [Module.Finite (MvPowerSeries (Fin (2 * q_tw)) 𝒪) M_inf]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular M_inf
      (coordVarList 𝒪 (2 * q_tw) ++ [MvPowerSeries.C ϖ]))
    (h_surj : Function.Surjective (algebraMap (MvPowerSeries (Fin (2 * q_tw)) 𝒪) R_inf))
    (hφ : Function.Surjective
      (algebraMap (R_inf ⧸ patchedAugmentationIdeal 𝒪 (2 * q_tw) R_inf) HeckeT)) :
    Module.Free (MvPowerSeries (Fin (2 * q_tw)) 𝒪) M_inf ∧
      Nonempty (MvPowerSeries (Fin (2 * q_tw)) 𝒪 ≃+* R_inf) ∧
      Module.Free R_inf M_inf ∧
      Nonempty ((R_inf ⧸ patchedAugmentationIdeal 𝒪 (2 * q_tw) R_inf) ≃+* HeckeT) ∧
      Module.Free HeckeT (Coinvariants (patchedAugmentationIdeal 𝒪 (2 * q_tw) R_inf) M_inf) := by
  have hfreeS : Module.Free (MvPowerSeries (Fin (2 * q_tw)) 𝒪) M_inf :=
    free_mvPowerSeries_dvr_of_isWeaklyRegular hϖ hreg
  obtain ⟨eSR, hfreeR, _, eRT, hfreeT⟩ :=
    integral_modularity_and_multiplicity_one_dvr hϖ hreg h_surj hφ
  exact ⟨hfreeS, eSR, hfreeR, eRT, hfreeT⟩

/-- **Wiles--Lenstra Symplectic Kähler Length Equality with Strict Finiteness**:
for a complete-intersection specialization `R_∅ = 𝒪⟦X₀, …, X_{2*q_tw-1}⟧ ⧸ (f₀, …, f_{2*q_tw-1})`
(exact zero defect `g = r = 2 * q_tw`) isomorphic as an `𝒪`-algebra to the reduced finite free
Hecke algebra `𝕋_∅` via `e : R_∅ ≃ₐ[𝒪] 𝕋_∅`, and any augmentation `lam_T : 𝕋_∅ →ₐ[𝒪] 𝒪` whose
pullback `lam_R = lam_T.comp e.toAlgHom` vanishes on the coordinates `X_j`:
1. the congruence ideal `η_𝕋 = hidaCongruenceIdeal 𝒪 𝕋_∅ lam_T` is nonzero (`≠ ⊥`);
2. `Module.length 𝒪 (Ω_{R_∅/𝒪} ⊗ 𝒪) = Module.length 𝒪 (𝒪 ⧸ η_𝕋)`;
3. both lengths are strictly `< ⊤`, and both `Ω_{R_∅/𝒪} ⊗ 𝒪` and `𝒪 ⧸ η_𝕋` are strictly `Finite`
   whenever `𝒪 ⧸ maximalIdeal 𝒪` is finite. -/
theorem sympDefRing_kaehler_length_eq_congruence_and_finite {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ maximalIdeal 𝒪)] {q_tw : ℕ}
    (f : Fin (2 * q_tw) → MvPowerSeries (Fin (2 * q_tw)) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin (2 * q_tw)) 𝒪 ⧸ Ideal.span (Set.range f))]
    [Module.Free 𝒪 (MvPowerSeries (Fin (2 * q_tw)) 𝒪 ⧸ Ideal.span (Set.range f))]
    [IsReduced (MvPowerSeries (Fin (2 * q_tw)) 𝒪 ⧸ Ideal.span (Set.range f))]
    {HeckeT : Type*} [CommRing HeckeT] [Algebra 𝒪 HeckeT]
    (e : (MvPowerSeries (Fin (2 * q_tw)) 𝒪 ⧸ Ideal.span (Set.range f)) ≃ₐ[𝒪] HeckeT)
    (lam_T : HeckeT →ₐ[𝒪] 𝒪)
    (hf0 : ∀ i : Fin (2 * q_tw), MvPowerSeries.constantCoeff (f i) = 0)
    (hlamX : ∀ j : Fin (2 * q_tw),
      lam_T (e (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j))) = 0) :
    let R_base := MvPowerSeries (Fin (2 * q_tw)) 𝒪 ⧸ Ideal.span (Set.range f)
    let lam_R : R_base →ₐ[𝒪] 𝒪 := lam_T.comp e.toAlgHom
    hidaCongruenceIdeal 𝒪 HeckeT lam_T ≠ ⊥ ∧
      Module.length 𝒪 (SympDefRingAugBase lam_R ⊗[R_base] Ω[R_base⁄𝒪]) =
        Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal 𝒪 HeckeT lam_T) ∧
      Module.length 𝒪 (SympDefRingAugBase lam_R ⊗[R_base] Ω[R_base⁄𝒪]) < ⊤ ∧
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal 𝒪 HeckeT lam_T) < ⊤ ∧
      Finite (SympDefRingAugBase lam_R ⊗[R_base] Ω[R_base⁄𝒪]) ∧
      Finite (𝒪 ⧸ hidaCongruenceIdeal 𝒪 HeckeT lam_T) := by
  intro R_base lam_R
  have hwl := wiles_lenstra_ci_congruence_ideal f lam_R hf0 hlamX
  have hhida_eq : hidaCongruenceIdeal 𝒪 R_base lam_R = hidaCongruenceIdeal 𝒪 HeckeT lam_T := by
    ext c
    rw [mem_hidaCongruenceIdeal_iff, mem_hidaCongruenceIdeal_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e z, ?_, rfl⟩
      intro t ht
      have hpre : e.symm t ∈ RingHom.ker lam_R.toRingHom := by
        change lam_T (e (e.symm t)) = 0
        rw [AlgEquiv.apply_symm_apply]
        exact ht
      have h0 : z * e.symm t = 0 := hz (e.symm t) hpre
      change e z * t = 0
      rw [← AlgEquiv.apply_symm_apply e t, ← map_mul, h0, map_zero]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e.symm w, ?_, ?_⟩
      · intro r hr
        have him : e r ∈ RingHom.ker lam_T.toRingHom := hr
        have h0 : w * e r = 0 := hw (e r) him
        change e.symm w * r = 0
        rw [← AlgEquiv.symm_apply_apply e r, ← map_mul, h0, map_zero]
      · change lam_T (e (e.symm w)) = lam_T w
        rw [AlgEquiv.apply_symm_apply]
  have hne : hidaCongruenceIdeal 𝒪 HeckeT lam_T ≠ ⊥ := hhida_eq ▸ hwl.1
  have hlen : Module.length 𝒪 (SympDefRingAugBase lam_R ⊗[R_base] Ω[R_base⁄𝒪]) =
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal 𝒪 HeckeT lam_T) := by
    rw [sympDefRing_length_kaehler_eq_cotangent lam_R, hwl.2, hhida_eq]
  have hlt_T : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal 𝒪 HeckeT lam_T) < ⊤ :=
    dvr_length_quotient_ideal_lt_top hne
  have hlt_K : Module.length 𝒪 (SympDefRingAugBase lam_R ⊗[R_base] Ω[R_base⁄𝒪]) < ⊤ :=
    hlen ▸ hlt_T
  exact ⟨hne, hlen, hlt_K, hlt_T,
    sympDefRing_finite_of_dvr_length_lt_top hlt_K,
    sympDefRing_finite_of_dvr_length_lt_top hlt_T⟩

end FinitenessKaehlerAndPatching

/-! ### 5. Nonzero Defect Obstruction (`l_0 > 0`) to $S_\infty$-Freeness -/

section NonzeroDefectObstruction

/-- **Nonzero Patching Defect Obstruction (`numVars(R_∞) < numVars(S_∞)` breaks freeness)**:
over any discrete valuation ring `𝒪`, if `g < s`, `S_∞ = 𝒪⟦Y₀, …, Y_{s-1}⟧`, and
`R_∞ = 𝒪⟦X₀, …, X_{g-1}⟧ ⧸ I`, and `M_∞` is a nontrivial finitely generated `S_∞`-module whose
`S_∞`-action factors through an algebra map `S_∞ →+* R_∞` (`IsScalarTower S_∞ R_∞ M_∞`), then
`M_∞` CANNOT be free over `S_∞`. -/
theorem sympDefRing_not_free_of_strict_var_deficit {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {g s : ℕ} (hgs : g < s)
    {I : Ideal (MvPowerSeries (Fin g) 𝒪)}
    [Algebra (MvPowerSeries (Fin s) 𝒪) (MvPowerSeries (Fin g) 𝒪 ⧸ I)]
    {M_inf : Type*} [AddCommGroup M_inf]
    [Module (MvPowerSeries (Fin s) 𝒪) M_inf]
    [Module (MvPowerSeries (Fin g) 𝒪 ⧸ I) M_inf]
    [IsScalarTower (MvPowerSeries (Fin s) 𝒪) (MvPowerSeries (Fin g) 𝒪 ⧸ I) M_inf]
    [Nontrivial M_inf] [Module.Finite (MvPowerSeries (Fin s) 𝒪) M_inf] :
    ¬ Module.Free (MvPowerSeries (Fin s) 𝒪) M_inf := by
  intro hfree
  let S_inf := MvPowerSeries (Fin s) 𝒪
  let R_inf := MvPowerSeries (Fin g) 𝒪 ⧸ I
  let J_ann : Ideal R_inf := Module.annihilator R_inf M_inf
  let Q := R_inf ⧸ J_ann
  have _ : IsNoetherianRing S_inf := SchlessingerHull.isNoetherianRing_mvPowerSeries_fin 𝒪 s
  let ψ : R_inf →ₐ[S_inf] Module.End S_inf M_inf :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • m
          map_add' := fun m₁ m₂ ↦ smul_add r m₁ m₂
          map_smul' := fun s m ↦ by
            change r • (s • m) = s • (r • m)
            rw [← algebraMap_smul R_inf s m, ← algebraMap_smul R_inf s (r • m),
              smul_smul, smul_smul, mul_comm] }
      map_one' := LinearMap.ext fun m ↦ one_smul R_inf m
      map_mul' := fun r₁ r₂ ↦ LinearMap.ext fun m ↦ mul_smul r₁ r₂ m
      map_zero' := LinearMap.ext fun m ↦ zero_smul R_inf m
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun m ↦ add_smul r₁ r₂ m
      commutes' := fun x ↦ LinearMap.ext fun m ↦ algebraMap_smul R_inf x m }
  have hkerψ : ∀ r : R_inf, ψ r = 0 ↔ r ∈ J_ann := fun r ↦ by
    rw [Module.mem_annihilator]
    exact ⟨fun h m ↦ congrArg (fun f : Module.End S_inf M_inf ↦ f m) h,
      fun h ↦ LinearMap.ext h⟩
  let emb : Q →ₗ[S_inf] Module.End S_inf M_inf :=
    (Ideal.Quotient.liftₐ J_ann ψ fun r hr ↦ (hkerψ r).mpr hr).toLinearMap
  have hemb_inj : Function.Injective emb := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_ker] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hkerψ r).mp hq
  have _ : Module.Finite S_inf Q := Module.Finite.of_injective emb hemb_inj
  have _ : Algebra.IsIntegral S_inf Q := Algebra.IsIntegral.of_finite S_inf Q
  have _ : FaithfulSMul S_inf Q := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot,
      Submodule.eq_bot_iff]
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hmem : algebraMap S_inf R_inf x ∈ J_ann := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hannS : x ∈ Module.annihilator S_inf M_inf := by
      rw [Module.mem_annihilator] at hmem ⊢
      intro m
      rw [← algebraMap_smul R_inf x m]
      exact hmem m
    have hbot : Module.annihilator S_inf M_inf = ⊥ :=
      annihilator_eq_bot_of_free_nontrivial (R_base := S_inf) (H_base := M_inf)
    rwa [hbot, Submodule.mem_bot] at hannS
  have hdim_eq : ringKrullDim Q = ringKrullDim S_inf := by
    convert @TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul S_inf Q _ _ _ _ _
  have hle1 : ringKrullDim Q ≤ ringKrullDim R_inf :=
    ringKrullDim_quotient_le J_ann
  have hle2 : ringKrullDim R_inf ≤ ringKrullDim (MvPowerSeries (Fin g) 𝒪) :=
    ringKrullDim_quotient_le I
  have hchain : ringKrullDim S_inf ≤ ringKrullDim (MvPowerSeries (Fin g) 𝒪) :=
    hdim_eq ▸ hle1.trans hle2
  rw [SchlessingerHull.ringKrullDim_mvPowerSeries_dvr 𝒪 s,
    SchlessingerHull.ringKrullDim_mvPowerSeries_dvr 𝒪 g] at hchain
  have hnat : s + 1 ≤ g + 1 := by exact_mod_cast hchain
  omega

end NonzeroDefectObstruction

/-! ### 6. Ground Realizations for `q_tw = 0, 1, 2` over $\mathbb{Z}_{11}$ and Sharpness -/

section GroundRealizationsAndSharpness

private theorem sympDefRing_finite_residue_padicInt (p : ℕ) [Fact p.Prime] :
    Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
  Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv

/-- Complete-intersection realization over `ℤ_[11]` for any Taylor--Wiles prime count `q_tw : ℕ`
(`2 * q_tw` variables and `2 * q_tw` coordinate relations), proving exact Kähler--congruence
length equality with strict `< ⊤` and `Finite` certification. -/
theorem sympDefRing_padic11_ci_realization (q_tw : ℕ) :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let f : Fin (2 * q_tw) → MvPowerSeries (Fin (2 * q_tw)) ℤ_[11] := MvPowerSeries.X
    let R_base := MvPowerSeries (Fin (2 * q_tw)) ℤ_[11] ⧸ Ideal.span (Set.range f)
    ∃ (lam : R_base →ₐ[ℤ_[11]] ℤ_[11]),
      SchlessingerHull.krullDimNat (MvPowerSeries (Fin (2 * q_tw)) ℤ_[11]) = 2 * q_tw + 1 ∧
      hidaCongruenceIdeal ℤ_[11] R_base lam ≠ ⊥ ∧
      Module.length ℤ_[11] (SympDefRingAugBase lam ⊗[R_base] Ω[R_base⁄ℤ_[11]]) =
        Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal ℤ_[11] R_base lam) ∧
      Module.length ℤ_[11] (SympDefRingAugBase lam ⊗[R_base] Ω[R_base⁄ℤ_[11]]) < ⊤ ∧
      Module.length ℤ_[11] (ℤ_[11] ⧸ hidaCongruenceIdeal ℤ_[11] R_base lam) < ⊤ ∧
      Finite (SympDefRingAugBase lam ⊗[R_base] Ω[R_base⁄ℤ_[11]]) ∧
      Finite (ℤ_[11] ⧸ hidaCongruenceIdeal ℤ_[11] R_base lam) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Finite (ℤ_[11] ⧸ maximalIdeal ℤ_[11]) := sympDefRing_finite_residue_padicInt 11
  let f : Fin (2 * q_tw) → MvPowerSeries (Fin (2 * q_tw)) ℤ_[11] := MvPowerSeries.X
  let J : Ideal (MvPowerSeries (Fin (2 * q_tw)) ℤ_[11]) := Ideal.span (Set.range f)
  let R_base := MvPowerSeries (Fin (2 * q_tw)) ℤ_[11] ⧸ J
  have hJ_aug : J = augmentationIdeal ℤ_[11] (2 * q_tw) :=
    (augmentationIdeal_eq_span_range_X ℤ_[11] (2 * q_tw)).symm
  let eRing : R_base ≃+* ℤ_[11] :=
    (Ideal.quotEquivOfEq hJ_aug).trans (quotAugmentationIdealEquiv ℤ_[11] (2 * q_tw))
  let eAlg : R_base ≃ₐ[ℤ_[11]] ℤ_[11] :=
    { eRing with
      commutes' := fun c ↦ by
        change quotAugmentationIdealEquiv ℤ_[11] (2 * q_tw)
          (Ideal.Quotient.mk (augmentationIdeal ℤ_[11] (2 * q_tw)) (MvPowerSeries.C c)) = c
        rw [quotAugmentationIdealEquiv_mk, MvPowerSeries.constantCoeff_C] }
  let _ : Module.Finite ℤ_[11] R_base := Module.Finite.equiv eAlg.toLinearEquiv.symm
  let _ : Module.Free ℤ_[11] R_base := Module.Free.of_equiv eAlg.toLinearEquiv.symm
  let _ : IsReduced R_base :=
    ⟨fun z ⟨_, hz⟩ ↦ eAlg.injective (eq_zero_of_pow_eq_zero (by rw [← map_pow, hz, map_zero]))⟩
  have hf0 : ∀ i : Fin (2 * q_tw), MvPowerSeries.constantCoeff (f i) = 0 :=
    fun i ↦ MvPowerSeries.constantCoeff_X i
  have hlamX : ∀ j : Fin (2 * q_tw),
      eAlg.toAlgHom (AlgEquiv.refl (R := ℤ_[11]) (A₁ := R_base)
        (Ideal.Quotient.mk J (MvPowerSeries.X j))) = 0 := fun j ↦ by
    change quotAugmentationIdealEquiv ℤ_[11] (2 * q_tw)
      (Ideal.Quotient.mk (augmentationIdeal ℤ_[11] (2 * q_tw)) (MvPowerSeries.X j)) = 0
    rw [quotAugmentationIdealEquiv_mk, MvPowerSeries.constantCoeff_X]
  have hmain := sympDefRing_kaehler_length_eq_congruence_and_finite f
    (AlgEquiv.refl (R := ℤ_[11]) (A₁ := R_base)) eAlg.toAlgHom hf0 hlamX
  refine ⟨eAlg.toAlgHom, SchlessingerHull.krullDimNat_mvPowerSeries_padicInt 11 (2 * q_tw),
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-- **Ground Realizations for `q_tw = 0, 1, 2` over $\mathbb{Z}_{11}$ ($0$-hypothesis)**:
verifies the $4 - 4 = 0$ crystalline/odd-conjugation balance over $\mathbb{F}_{11}$, the exact
Taylor--Wiles variable match `g_Q = 2 * q_tw = 0, 2, 4` with Krull dimensions `1, 3, 5`, the
complete-intersection Wiles--Lenstra Kähler length equality with strict `< ⊤` and `Finite`
certification for `q_tw = 0, 1, 2`, and a nontrivial length-$1$ congruence quotient
`ℤ_[11] ⧸ (11)` (`Module.length = 1 < ⊤` and `Finite`). -/
theorem sympDefRing_ground_realization_padic11_q012 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    (Module.finrank (ZMod 11) (gsp4BigImgSp4Lie (ZMod 11) ⧸ sympDefRingCrystFil0 (ZMod 11)) = 4 ∧
      Module.finrank (ZMod 11) (sympDefRingOddConjFixed (ZMod 11)) = 4 ∧
      sympDefRingPatchingDefect 4 4 = 0) ∧
    (∀ q_tw ∈ ({0, 1, 2} : Finset ℕ),
      SympDefRingIsGreenbergWilesBalanced (2 * q_tw) 0 q_tw 4 4 2 ∧
        SchlessingerHull.krullDimNat (MvPowerSeries (Fin (2 * q_tw)) ℤ_[11]) = 2 * q_tw + 1) ∧
    (Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) = 1 ∧
      Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) < ⊤ ∧
      Finite (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])})) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Finite (ℤ_[11] ⧸ maximalIdeal ℤ_[11]) := sympDefRing_finite_residue_padicInt 11
  have hbal11 := sympDefRing_crystalline_oddConj_balance (k := ZMod 11) (by decide)
  have hirr11 : Irreducible (11 : ℤ_[11]) := PadicInt.irreducible_p (p := 11)
  have hlen11 : Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) = 1 :=
    dvr_length_quotient_uniformizer hirr11
  have hlt11 : Module.length ℤ_[11] (ℤ_[11] ⧸ Ideal.span {(11 : ℤ_[11])}) < ⊤ := by
    rw [hlen11]
    exact WithTop.coe_lt_top 1
  refine ⟨⟨hbal11.1, hbal11.2.1, by decide⟩, fun q_tw _ ↦ ?_,
    ⟨hlen11, hlt11, sympDefRing_finite_of_dvr_length_lt_top hlt11⟩⟩
  refine ⟨?_, SchlessingerHull.krullDimNat_mvPowerSeries_padicInt 11 (2 * q_tw)⟩
  dsimp only [SympDefRingIsGreenbergWilesBalanced]
  omega

/-- **Sharpness for Nonzero Patching Defect (`l_0 = 2 > 0`)**: under even-similitude complex
conjugation $c_{\mathrm{even}} = \mathrm{diag}(1, -1, 1, -1) \in \mathrm{Sp}_4(\mathbb{F}_{11})$,
`dim H⁰(ℝ, sp_4(𝔽_11))_even = 6 > 4 = dim (sp_4 / Fil⁰)` gives `l_0 = 2 > 0`, forcing
`numVars(R_∞) = 0 < 2 = numVars(S_∞)` at `q_tw = 1`, so NO nontrivial finitely generated
`ℤ_[11]⟦Y₀, Y₁⟧`-module factoring through `R_∞ = ℤ_[11]⟦∅⟧ ⧸ ⊥` can be free over
`ℤ_[11]⟦Y₀, Y₁⟧`. -/
theorem sympDefRing_sharpness_evenConj_defect_two :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    Module.finrank (ZMod 11) (sympDefRingEvenConjFixed (ZMod 11)) = 6 ∧
      sympDefRingPatchingDefect 4 6 = 2 ∧
      (∀ h1Q qTw diamondVars : ℕ,
        SympDefRingIsGreenbergWilesBalanced h1Q 0 qTw 4 6 2 →
        diamondVars = 2 * qTw → h1Q < diamondVars) ∧
      (∀ (M_inf : Type) [AddCommGroup M_inf]
        [Module (MvPowerSeries (Fin 2) ℤ_[11]) M_inf]
        [Module (MvPowerSeries (Fin 0) ℤ_[11] ⧸ (⊥ : Ideal (MvPowerSeries (Fin 0) ℤ_[11]))) M_inf]
        [Algebra (MvPowerSeries (Fin 2) ℤ_[11])
          (MvPowerSeries (Fin 0) ℤ_[11] ⧸ (⊥ : Ideal (MvPowerSeries (Fin 0) ℤ_[11])))]
        [IsScalarTower (MvPowerSeries (Fin 2) ℤ_[11])
          (MvPowerSeries (Fin 0) ℤ_[11] ⧸ (⊥ : Ideal (MvPowerSeries (Fin 0) ℤ_[11]))) M_inf]
        [Nontrivial M_inf] [Module.Finite (MvPowerSeries (Fin 2) ℤ_[11]) M_inf],
        ¬ Module.Free (MvPowerSeries (Fin 2) ℤ_[11]) M_inf) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have heven := sympDefRing_evenConj_positive_defect (k := ZMod 11) (by decide)
  refine ⟨heven.1, by decide, fun h1Q qTw diamondVars hbal hdiam ↦ ?_,
    fun M_inf _ _ _ _ _ _ _ ↦ sympDefRing_not_free_of_strict_var_deficit
      (I := (⊥ : Ideal (MvPowerSeries (Fin 0) ℤ_[11]))) (by omega : 0 < 2)⟩
  exact sympDefRing_strict_var_deficit_of_pos_defect hbal rfl hdiam (by decide)

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
