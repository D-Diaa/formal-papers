module

public import PaperLib.Analysis.BanachHolomorphic.Gateaux
public import PaperLib.Analysis.CStarAlgebra.OperatorFreeProbability.BlockMatrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import PaperLib.Analysis.CStarAlgebra.OperatorFreeProbability.Analyticity

/-!
# Truncated Noncommutative Sets, Intertwining-Preserving Functions, and Matrix Derivatives

This module develops finite-height (truncated) free noncommutative function theory over unital
C⋆-algebras (Kaliuzhnyi-Verbovetskyi--Vinnikov, Helton--Klep--McCullough, and Agler--McCarthy,
in the height-$n$ C⋆-algebraic setting).

## Main definitions

* `PaperLib.CStarAlgebra.NoncommutativeSet`, `PaperLib.CStarAlgebra.NoncommutativeSet.IsOpen`:
  height-$n$ noncommutative sets (level families closed under block-diagonal direct sums of total
  size `≤ n`) and levelwise openness.
* `PaperLib.CStarAlgebra.NoncommutativeFun`, `PaperLib.CStarAlgebra.NoncommutativeFun.IsContinuous`,
  `PaperLib.CStarAlgebra.NoncommutativeFun.RespectsIntertwinings`,
  `PaperLib.CStarAlgebra.NoncommutativeFun.ofRespectsIntertwinings`: height-$n$ noncommutative
  functions, continuity, intertwining preservation, and construction from intertwinings.
* `PaperLib.CStarAlgebra.NoncommutativeFun.diffOpRight`: the right difference-differential
  operator $\Delta_R f(X, Y)(Z)$.
* `PaperLib.CStarAlgebra.upperHalfPlaneNCSet`, `PaperLib.CStarAlgebra.ringInverseNCFun`:
  the height-$n$ operator upper half-plane noncommutative set and matrix inversion function.

## Main results

* `PaperLib.CStarAlgebra.NoncommutativeFun.differentiableOn_levelOne`,
  `PaperLib.CStarAlgebra.NoncommutativeFun.levelTwo_finUpperBlock_eq_fderiv`,
  `PaperLib.CStarAlgebra.NoncommutativeFun.differentiableOn_scalarLevelOne` (via
  `isGateauxHolomorphicOn_levelOne_and_levelTwo_gateauxDeriv`): height-$2$ matrix
  derivative theorem establishing complex Fréchet holomorphy of `f.level 1` and expressing the
  off-diagonal block of `f.level 2 (finUpperBlock a h a)` as `fderiv ℂ (f.level 1) a h`.
* `PaperLib.CStarAlgebra.NoncommutativeFun.finUpperBlock_apply_eq_diffOpRight`,
  `PaperLib.CStarAlgebra.NoncommutativeFun.diffOpRight_smul`,
  `PaperLib.CStarAlgebra.NoncommutativeFun.diffOpRight_firstOrderDifference`,
  `PaperLib.CStarAlgebra.NoncommutativeFun.diffOpRight_eq_fderiv`: block evaluation formula,
  homogeneity, first-order difference formula, and diagonal reduction to `fderiv`.

## References

* D. Kaliuzhnyi-Verbovetskyi and V. Vinnikov, *Foundations of Free Noncommutative Function Theory*,
  AMS Mathematical Surveys and Monographs 199, 2014, DOI `10.1090/surv/199`.
* F. Colombo, I. Sabadini, and D. C. Struppa, *Noncommutative Functional Calculus*, Springer Basel,
  2011, DOI `10.1007/978-3-0348-0110-2`.
* J. Agler and J. E. McCarthy, *Global Holomorphic Functions in Several Noncommuting Variables*,
  Canad. J. Math. (2014), DOI `10.4153/cjm-2014-024-1`.
* J. Volčič, *Matrix coefficient realization theory of noncommutative rational functions*,
  J. Algebra (2018), DOI `10.1016/j.jalgebra.2017.12.009`.
-/

public section

noncomputable section

open Complex ComplexStarModule Filter Metric Set Topology
open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix Ring

/-! ### Part 1: Height-$n$ Noncommutative Sets and Noncommutative Functions -/

namespace PaperLib

namespace CStarAlgebra

section NCDefs

/-- A **noncommutative set of height `n`** over a unital C⋆-algebra `A`: a family of level sets
`level k ⊆ CStarMatrix (Fin k) (Fin k) A` closed under block-diagonal direct sums
`PaperLib.CStarMatrix.finBlockDiag` whenever `1 ≤ k`, `1 ≤ l`, and `k + l ≤ n`. -/
structure NoncommutativeSet (A : Type*) [CStarAlgebra A] (n : ℕ) where
  /-- The $k$-th matrix level $\Omega_k \subseteq M_k(A)$. -/
  level : (k : ℕ) → Set (CStarMatrix (Fin k) (Fin k) A)
  /-- Closure under block-diagonal direct sums of total height `≤ n`. -/
  finBlockDiag_mem' : ∀ {k l : ℕ}, 1 ≤ k → 1 ≤ l → k + l ≤ n →
    ∀ {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A},
      X ∈ level k → Y ∈ level l → CStarMatrix.finBlockDiag X Y ∈ level (k + l)

namespace NoncommutativeSet

variable {A : Type*} [CStarAlgebra A] {n : ℕ}

theorem finBlockDiag_mem (Ω : NoncommutativeSet A n) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) :
    CStarMatrix.finBlockDiag X Y ∈ Ω.level (k + l) :=
  Ω.finBlockDiag_mem' hk hl hkl hX hY

/-- A height-`n` noncommutative set `Ω` is **open** if every level `Ω.level k` (`1 ≤ k ≤ n`) is
open in `CStarMatrix (Fin k) (Fin k) A`. -/
@[expose]
def IsOpen (Ω : NoncommutativeSet A n) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → _root_.IsOpen (Ω.level k)

theorem isOpen_iff {Ω : NoncommutativeSet A n} :
    Ω.IsOpen ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → _root_.IsOpen (Ω.level k) := Iff.rfl

theorem IsOpen.isOpen_level {Ω : NoncommutativeSet A n} (hΩ : Ω.IsOpen) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : _root_.IsOpen (Ω.level k) :=
  hΩ k hk hkn

end NoncommutativeSet

/-- A **noncommutative function of height `n`** from `Ω : NoncommutativeSet A n` into matrices
over `B`: a family of level maps
`level k : CStarMatrix (Fin k) (Fin k) A → CStarMatrix (Fin k) (Fin k) B`
respecting block-diagonal direct sums and scalar similarities `S X S⁻¹` for `1 ≤ k ≤ n`. -/
structure NoncommutativeFun {A : Type*} [CStarAlgebra A]
    {n : ℕ} (Ω : NoncommutativeSet A n) (B : Type*) [CStarAlgebra B] where
  /-- Level-$k$ evaluation map $f^{(k)} : M_k(A) \to M_k(B)$. -/
  level : (k : ℕ) → CStarMatrix (Fin k) (Fin k) A → CStarMatrix (Fin k) (Fin k) B
  /-- Direct sum preservation: $f^{(k+l)}(X \oplus Y) = f^{(k)}(X) \oplus f^{(l)}(Y)$. -/
  map_finBlockDiag' : ∀ {k l : ℕ}, 1 ≤ k → 1 ≤ l → k + l ≤ n →
    ∀ {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A},
      X ∈ Ω.level k → Y ∈ Ω.level l →
      level (k + l) (CStarMatrix.finBlockDiag X Y) =
        CStarMatrix.finBlockDiag (level k X) (level l Y)
  /-- Similarity preservation: $f^{(k)}(S X S^{-1}) = S f^{(k)}(X) S^{-1}$. -/
  map_conj' : ∀ {k : ℕ}, 1 ≤ k → k ≤ n →
    ∀ {X : CStarMatrix (Fin k) (Fin k) A} {S : Matrix (Fin k) (Fin k) ℂ},
      IsUnit S → X ∈ Ω.level k →
      CStarMatrix.ofScalarMatrix S * X * CStarMatrix.ofScalarMatrix S⁻¹ ∈ Ω.level k →
      level k (CStarMatrix.ofScalarMatrix S * X * CStarMatrix.ofScalarMatrix S⁻¹) =
        CStarMatrix.ofScalarMatrix S * level k X * CStarMatrix.ofScalarMatrix S⁻¹

namespace NoncommutativeFun

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {n : ℕ}
  {Ω : NoncommutativeSet A n}

theorem map_finBlockDiag (f : NoncommutativeFun Ω B) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) :
    f.level (k + l) (CStarMatrix.finBlockDiag X Y) =
      CStarMatrix.finBlockDiag (f.level k X) (f.level l Y) :=
  f.map_finBlockDiag' hk hl hkl hX hY

theorem map_conj (f : NoncommutativeFun Ω B) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {S : Matrix (Fin k) (Fin k) ℂ}
    (hS : IsUnit S) (hX : X ∈ Ω.level k)
    (hSXS : CStarMatrix.ofScalarMatrix S * X * CStarMatrix.ofScalarMatrix S⁻¹ ∈ Ω.level k) :
    f.level k (CStarMatrix.ofScalarMatrix S * X * CStarMatrix.ofScalarMatrix S⁻¹) =
      CStarMatrix.ofScalarMatrix S * f.level k X * CStarMatrix.ofScalarMatrix S⁻¹ :=
  f.map_conj' hk hkn hS hX hSXS

/-- Continuity of a height-`n` noncommutative function: `ContinuousOn (f.level k) (Ω.level k)`
for every `1 ≤ k ≤ n`. -/
@[expose]
def IsContinuous (f : NoncommutativeFun Ω B) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ContinuousOn (f.level k) (Ω.level k)

theorem isContinuous_iff {f : NoncommutativeFun Ω B} :
    f.IsContinuous ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → ContinuousOn (f.level k) (Ω.level k) := Iff.rfl

theorem IsContinuous.continuousOn_level {f : NoncommutativeFun Ω B} (hf : f.IsContinuous)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : ContinuousOn (f.level k) (Ω.level k) :=
  hf k hk hkn

/-- A height-`n` noncommutative function `f` **respects intertwinings** if whenever `X ∈ Ω.level k`,
`Y ∈ Ω.level l` (`1 ≤ k, l ≤ n`), and `T : Matrix (Fin k) (Fin l) ℂ` satisfies `X T = T Y`,
then `f.level k X * T = T * f.level l Y`. -/
@[expose]
def RespectsIntertwinings (f : NoncommutativeFun Ω B) : Prop :=
  ∀ {k l : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ l → l ≤ n →
    ∀ {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
      {T : Matrix (Fin k) (Fin l) ℂ},
      X ∈ Ω.level k → Y ∈ Ω.level l →
      CStarMatrix.scalarMulRight X T = CStarMatrix.scalarMulLeft T Y →
      CStarMatrix.scalarMulRight (f.level k X) T = CStarMatrix.scalarMulLeft T (f.level l Y)

theorem respectsIntertwinings_iff {f : NoncommutativeFun Ω B} :
    f.RespectsIntertwinings ↔
      ∀ {k l : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ l → l ≤ n →
        ∀ {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
          {T : Matrix (Fin k) (Fin l) ℂ},
          X ∈ Ω.level k → Y ∈ Ω.level l →
          CStarMatrix.scalarMulRight X T = CStarMatrix.scalarMulLeft T Y →
          CStarMatrix.scalarMulRight (f.level k X) T = CStarMatrix.scalarMulLeft T (f.level l Y) :=
  Iff.rfl

/-- Construct a `NoncommutativeFun Ω B` from a level family `F` preserving intertwinings
(KVV Proposition 2.1 in the truncated setting). -/
def ofRespectsIntertwinings (Ω : NoncommutativeSet A n)
    (F : (k : ℕ) → CStarMatrix (Fin k) (Fin k) A → CStarMatrix (Fin k) (Fin k) B)
    (hInt : ∀ {k l : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ l → l ≤ n →
      ∀ {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
        {T : Matrix (Fin k) (Fin l) ℂ},
        X ∈ Ω.level k → Y ∈ Ω.level l →
        CStarMatrix.scalarMulRight X T = CStarMatrix.scalarMulLeft T Y →
        CStarMatrix.scalarMulRight (F k X) T = CStarMatrix.scalarMulLeft T (F l Y)) :
    NoncommutativeFun Ω B where
  level := F
  map_finBlockDiag' {k l} hk hl hkl X Y hX hY := by
    have hk_le : k ≤ n := by omega
    have hl_le : l ≤ n := by omega
    have hXY : CStarMatrix.finBlockDiag X Y ∈ Ω.level (k + l) :=
      Ω.finBlockDiag_mem hk hl hkl hX hY
    let P₁ : Matrix (Fin k) (Fin (k + l)) ℂ :=
      Matrix.of fun i j ↦ if (Fin.castAdd l i : Fin (k + l)) = j then 1 else 0
    let P₂ : Matrix (Fin l) (Fin (k + l)) ℂ :=
      Matrix.of fun i j ↦ if (Fin.natAdd k i : Fin (k + l)) = j then 1 else 0
    have hP₁ : CStarMatrix.scalarMulRight X P₁ =
        CStarMatrix.scalarMulLeft P₁ (CStarMatrix.finBlockDiag X Y) := by
      ext i j
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂
      · have hje : j = Fin.castAdd l j₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hje
        simp [P₁, CStarMatrix.finBlockDiag_def]
      · have hje : j = Fin.natAdd k j₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hje
        have hne : ∀ r : Fin k, Fin.castAdd l r ≠ Fin.natAdd k j₂ := by
          intro r h; exact absurd (congrArg Fin.val h) (by simp; omega)
        simp [P₁, CStarMatrix.finBlockDiag_def, hne]
    have hP₂ : CStarMatrix.scalarMulRight Y P₂ =
        CStarMatrix.scalarMulLeft P₂ (CStarMatrix.finBlockDiag X Y) := by
      ext i j
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂
      · have hje : j = Fin.castAdd l j₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hje
        have hne : ∀ r : Fin l, Fin.natAdd k r ≠ Fin.castAdd l j₁ := by
          intro r h; exact absurd (congrArg Fin.val h) (by simp; omega)
        simp [P₂, CStarMatrix.finBlockDiag_def, hne]
      · have hje : j = Fin.natAdd k j₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hje
        simp [P₂, CStarMatrix.finBlockDiag_def]
    have hFP₁ := hInt hk hk_le (by omega : 1 ≤ k + l) hkl hX hXY hP₁
    have hFP₂ := hInt hl hl_le (by omega : 1 ≤ k + l) hkl hY hXY hP₂
    ext i j
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · have hie : i = Fin.castAdd l i₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.castAdd l j₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      have h := congrArg (fun M : CStarMatrix (Fin k) (Fin (k + l)) B ↦
        M i₁ (Fin.castAdd l j₁)) hFP₁
      simpa [P₁, CStarMatrix.finBlockDiag_def] using h.symm
    · have hie : i = Fin.castAdd l i₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.natAdd k j₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      have h := congrArg (fun M : CStarMatrix (Fin k) (Fin (k + l)) B ↦
        M i₁ (Fin.natAdd k j₂)) hFP₁
      have hne : ∀ r : Fin k, Fin.castAdd l r ≠ Fin.natAdd k j₂ := by
        intro r hr; exact absurd (congrArg Fin.val hr) (by simp; omega)
      simpa [P₁, CStarMatrix.finBlockDiag_def, hne] using h.symm
    · have hie : i = Fin.natAdd k i₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.castAdd l j₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      have h := congrArg (fun M : CStarMatrix (Fin l) (Fin (k + l)) B ↦
        M i₂ (Fin.castAdd l j₁)) hFP₂
      have hne : ∀ r : Fin l, Fin.natAdd k r ≠ Fin.castAdd l j₁ := by
        intro r hr; exact absurd (congrArg Fin.val hr) (by simp; omega)
      simpa [P₂, CStarMatrix.finBlockDiag_def, hne] using h.symm
    · have hie : i = Fin.natAdd k i₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.natAdd k j₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      have h := congrArg (fun M : CStarMatrix (Fin l) (Fin (k + l)) B ↦
        M i₂ (Fin.natAdd k j₂)) hFP₂
      simpa [P₂, CStarMatrix.finBlockDiag_def] using h.symm
  map_conj' {k} hk hkn X S hS hX hSXS := by
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have hmul : CStarMatrix.scalarMulRight
        (CStarMatrix.ofScalarMatrix S * X * CStarMatrix.ofScalarMatrix S⁻¹) S =
        CStarMatrix.scalarMulLeft S X := by
      rw [CStarMatrix.scalarMulRight_eq_ofScalarMatrix_mul,
        CStarMatrix.scalarMulLeft_eq_mul_ofScalarMatrix, mul_assoc, mul_assoc,
        ← CStarMatrix.ofScalarMatrix_mul, Matrix.nonsing_inv_mul S hdet,
        CStarMatrix.ofScalarMatrix_one, mul_one]
    have hF := hInt hk hkn hk hkn hSXS hX hmul
    rw [CStarMatrix.scalarMulRight_eq_ofScalarMatrix_mul,
      CStarMatrix.scalarMulLeft_eq_mul_ofScalarMatrix] at hF
    have hF' := congrArg (· * CStarMatrix.ofScalarMatrix S⁻¹) hF
    simpa [mul_assoc, ← CStarMatrix.ofScalarMatrix_mul, Matrix.mul_nonsing_inv S hdet,
      CStarMatrix.ofScalarMatrix_one, mul_one] using hF'

@[simp, grind =]
theorem ofRespectsIntertwinings_level (Ω : NoncommutativeSet A n)
    (F : (k : ℕ) → CStarMatrix (Fin k) (Fin k) A → CStarMatrix (Fin k) (Fin k) B)
    (hInt : ∀ {k l : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ l → l ≤ n →
      ∀ {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
        {T : Matrix (Fin k) (Fin l) ℂ},
        X ∈ Ω.level k → Y ∈ Ω.level l →
        CStarMatrix.scalarMulRight X T = CStarMatrix.scalarMulLeft T Y →
        CStarMatrix.scalarMulRight (F k X) T = CStarMatrix.scalarMulLeft T (F l Y))
    (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) A) :
    (ofRespectsIntertwinings Ω F hInt).level k X = F k X := by rfl

theorem respectsIntertwinings_ofRespectsIntertwinings (Ω : NoncommutativeSet A n)
    (F : (k : ℕ) → CStarMatrix (Fin k) (Fin k) A → CStarMatrix (Fin k) (Fin k) B)
    (hInt : ∀ {k l : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ l → l ≤ n →
      ∀ {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
        {T : Matrix (Fin k) (Fin l) ℂ},
        X ∈ Ω.level k → Y ∈ Ω.level l →
        CStarMatrix.scalarMulRight X T = CStarMatrix.scalarMulLeft T Y →
        CStarMatrix.scalarMulRight (F k X) T = CStarMatrix.scalarMulLeft T (F l Y)) :
    (ofRespectsIntertwinings Ω F hInt).RespectsIntertwinings := by
  intro k l hk hkn hl hln X Y T hX hY hT
  exact hInt hk hkn hl hln hX hY hT

end NoncommutativeFun

end NCDefs

/-! ### Part 2: Height-$2$ Matrix Derivative Theorem -/

section HeightTwoMatrixDerivative

namespace NoncommutativeFun

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {n : ℕ}
  {Ω : NoncommutativeSet A n}

private lemma levelTwo_finUpperBlock_diffQuot
    (hn : 2 ≤ n) (f : NoncommutativeFun Ω B)
    {a h : CStarMatrix (Fin 1) (Fin 1) A} {z : ℂ} (hz : z ≠ 0)
    (ha : a ∈ Ω.level 1) (haz : a + z • h ∈ Ω.level 1)
    (hmat : CStarMatrix.finUpperBlock a h (a + z • h) ∈ Ω.level 2) :
    f.level 2 (CStarMatrix.finUpperBlock a h (a + z • h)) =
      CStarMatrix.finUpperBlock (f.level 1 a)
        (z⁻¹ • (f.level 1 (a + z • h) - f.level 1 a)) (f.level 1 (a + z • h)) := by
  let S : Matrix (Fin 1) (Fin 1) ℂ := z⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hS : IsUnit (Matrix.finUpperUnipotent S) := Matrix.isUnit_finUpperUnipotent S
  have hdiag_mem : CStarMatrix.finBlockDiag a (a + z • h) ∈ Ω.level 2 :=
    Ω.finBlockDiag_mem le_rfl le_rfl hn ha haz
  have hleft : CStarMatrix.scalarMulLeft S (a + z • h) - CStarMatrix.scalarMulRight a S = h := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [S, smul_add, smul_smul, inv_mul_cancel₀ hz]
  have hconj_eq : CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent S) *
      CStarMatrix.finBlockDiag a (a + z • h) *
      CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent S)⁻¹ =
      CStarMatrix.finUpperBlock a h (a + z • h) := by
    rw [Matrix.inv_finUpperUnipotent,
      CStarMatrix.ofScalarMatrix_finUpperUnipotent_conj_finBlockDiag, hleft]
  rw [← hconj_eq]
  have hmem_conj : CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent S) *
      CStarMatrix.finBlockDiag a (a + z • h) *
      CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent S)⁻¹ ∈ Ω.level 2 := by
    simpa [hconj_eq] using hmat
  rw [f.map_conj (k := 2) (by decide) hn hS hdiag_mem hmem_conj,
    f.map_finBlockDiag le_rfl le_rfl hn ha haz,
    Matrix.inv_finUpperUnipotent,
    CStarMatrix.ofScalarMatrix_finUpperUnipotent_conj_finBlockDiag]
  have hright : CStarMatrix.scalarMulLeft S (f.level 1 (a + z • h)) -
      CStarMatrix.scalarMulRight (f.level 1 a) S =
      z⁻¹ • (f.level 1 (a + z • h) - f.level 1 a) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [S, smul_sub]
  rw [hright]

/-- A continuous noncommutative function of height `n ≥ 2` on an open noncommutative set `Ω` has
Gâteaux-holomorphic first level `f.level 1` on `Ω.level 1`, and for every `a ∈ Ω.level 1` and `h`
satisfying `CStarMatrix.finUpperBlock a h a ∈ Ω.level 2`, the off-diagonal block of
`f.level 2 (finUpperBlock a h a)` equals `Complex.gateauxDeriv (f.level 1) a h`. -/
theorem isGateauxHolomorphicOn_levelOne_and_levelTwo_gateauxDeriv
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (hn : 2 ≤ n) (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B) (hf : f.IsContinuous) :
    Complex.IsGateauxHolomorphicOn (f.level 1) (Ω.level 1) ∧
      ∀ {a h : CStarMatrix (Fin 1) (Fin 1) A},
        a ∈ Ω.level 1 → CStarMatrix.finUpperBlock a h a ∈ Ω.level 2 →
        f.level 2 (CStarMatrix.finUpperBlock a h a) =
          CStarMatrix.finUpperBlock (f.level 1 a)
            (Complex.gateauxDeriv (f.level 1) a h) (f.level 1 a) := by
  have hΩ1 : _root_.IsOpen (Ω.level 1) := hΩ.isOpen_level le_rfl (by omega)
  have hΩ2 : _root_.IsOpen (Ω.level 2) := hΩ.isOpen_level (by decide) hn
  have hf1_cont : ContinuousOn (f.level 1) (Ω.level 1) := hf.continuousOn_level le_rfl (by omega)
  have hf2_cont : ContinuousOn (f.level 2) (Ω.level 2) := hf.continuousOn_level (by decide) hn
  have hmain : ∀ {a h : CStarMatrix (Fin 1) (Fin 1) A},
      a ∈ Ω.level 1 → CStarMatrix.finUpperBlock a h a ∈ Ω.level 2 →
      ∃ L : CStarMatrix (Fin 1) (Fin 1) B,
        HasDerivAt (fun z : ℂ ↦ f.level 1 (a + z • h)) L 0 ∧
        f.level 2 (CStarMatrix.finUpperBlock a h a) =
          CStarMatrix.finUpperBlock (f.level 1 a) L (f.level 1 a) := by
    intro a h ha hmat
    let g : ℂ → CStarMatrix (Fin (1 + 1)) (Fin (1 + 1)) A :=
      fun z ↦ CStarMatrix.finUpperBlock a h (a + z • h)
    have hg_cont : Continuous g :=
      CStarMatrix.continuous_finUpperBlock.comp
        (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.add (continuous_id.smul continuous_const))))
    have hcont_line : Continuous (fun z : ℂ ↦ a + z • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds1 : {z : ℂ | a + z • h ∈ Ω.level 1} ∈ 𝓝 (0 : ℂ) :=
      (hΩ1.preimage hcont_line).mem_nhds (by simpa using ha)
    have hnhds2 : {z : ℂ | g z ∈ Ω.level 2} ∈ 𝓝 (0 : ℂ) :=
      (hΩ2.preimage hg_cont).mem_nhds (by simpa [g] using hmat)
    have hg0 : (g 0 : CStarMatrix (Fin 2) (Fin 2) A) ∈ Ω.level 2 := by simpa [g] using hmat
    have hf2_at : ContinuousAt (f.level 2) (g 0) := hf2_cont.continuousAt (hΩ2.mem_nhds hg0)
    have hten_full : Tendsto (fun z : ℂ ↦ f.level 2 (g z)) (𝓝 (0 : ℂ)) (𝓝 (f.level 2 (g 0))) :=
      (hf2_at.comp hg_cont.continuousAt).tendsto
    let L : CStarMatrix (Fin 1) (Fin 1) B :=
      CStarMatrix.finToBlock₁₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1) (f.level 2 (g 0))
    have hten_f2 : Tendsto
        (fun z : ℂ ↦ CStarMatrix.finToBlock₁₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
          (f.level 2 (g z)))
        (𝓝 (0 : ℂ)) (𝓝 L) :=
      CStarMatrix.continuous_finToBlock₁₂.continuousAt.tendsto.comp hten_full
    have hten_dq : Tendsto
        (fun z : ℂ ↦ z⁻¹ • (f.level 1 (a + z • h) - f.level 1 a)) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
      refine (hten_f2.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds1,
        nhdsWithin_le_nhds hnhds2] with z hz haz hmz
      have hfd := f.levelTwo_finUpperBlock_diffQuot hn hz ha haz hmz
      have h12 := congrArg
        (CStarMatrix.finToBlock₁₂ (A := B) (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)) hfd
      simpa [g] using h12
    have hderiv : HasDerivAt (fun z : ℂ ↦ f.level 1 (a + z • h)) L 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hfn : slope (fun z : ℂ ↦ f.level 1 (a + z • h)) 0 =
          fun z : ℂ ↦ z⁻¹ • (f.level 1 (a + z • h) - f.level 1 a) := by
        ext z
        simp [slope_def_module]
      rwa [hfn]
    have h11 : CStarMatrix.finToBlock₁₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
        (f.level 2 (g 0)) = f.level 1 a := by
      have h_lim : Tendsto
          (fun z : ℂ ↦ CStarMatrix.finToBlock₁₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g z)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (CStarMatrix.finToBlock₁₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g 0)))) :=
        (CStarMatrix.continuous_finToBlock₁₁.continuousAt.tendsto.comp hten_full).mono_left
          nhdsWithin_le_nhds
      have h_const : Tendsto
          (fun z : ℂ ↦ CStarMatrix.finToBlock₁₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g z)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (f.level 1 a)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds1,
          nhdsWithin_le_nhds hnhds2] with z hz haz hmz
        have hfd := f.levelTwo_finUpperBlock_diffQuot hn hz ha haz hmz
        simpa [g] using (congrArg
          (CStarMatrix.finToBlock₁₁ (A := B) (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)) hfd).symm
      exact tendsto_nhds_unique h_lim h_const
    have h21 : CStarMatrix.finToBlock₂₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
        (f.level 2 (g 0)) = 0 := by
      have h_lim : Tendsto
          (fun z : ℂ ↦ CStarMatrix.finToBlock₂₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g z)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (CStarMatrix.finToBlock₂₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g 0)))) :=
        (CStarMatrix.continuous_finToBlock₂₁.continuousAt.tendsto.comp hten_full).mono_left
          nhdsWithin_le_nhds
      have h_const : Tendsto
          (fun z : ℂ ↦ CStarMatrix.finToBlock₂₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g z)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (0 : CStarMatrix (Fin 1) (Fin 1) B)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds1,
          nhdsWithin_le_nhds hnhds2] with z hz haz hmz
        have hfd := f.levelTwo_finUpperBlock_diffQuot hn hz ha haz hmz
        simpa [g] using (congrArg
          (CStarMatrix.finToBlock₂₁ (A := B) (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)) hfd).symm
      exact tendsto_nhds_unique h_lim h_const
    have h22 : CStarMatrix.finToBlock₂₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
        (f.level 2 (g 0)) = f.level 1 a := by
      have h_lim : Tendsto
          (fun z : ℂ ↦ CStarMatrix.finToBlock₂₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g z)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (CStarMatrix.finToBlock₂₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g 0)))) :=
        (CStarMatrix.continuous_finToBlock₂₂.continuousAt.tendsto.comp hten_full).mono_left
          nhdsWithin_le_nhds
      have hcont1 : Tendsto (fun z : ℂ ↦ f.level 1 (a + z • h)) (𝓝 (0 : ℂ)) (𝓝 (f.level 1 a)) :=
        (hf1_cont.continuousAt (hΩ1.mem_nhds ha)).tendsto.comp
          (by simpa using (hcont_line.continuousAt (x := (0 : ℂ))).tendsto)
      have h_const : Tendsto
          (fun z : ℂ ↦ CStarMatrix.finToBlock₂₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
            (f.level 2 (g z)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (f.level 1 a)) := by
        refine (hcont1.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds1,
          nhdsWithin_le_nhds hnhds2] with z hz haz hmz
        have hfd := f.levelTwo_finUpperBlock_diffQuot hn hz ha haz hmz
        simpa [g] using (congrArg
          (CStarMatrix.finToBlock₂₂ (A := B) (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)) hfd).symm
      exact tendsto_nhds_unique h_lim h_const
    refine ⟨L, hderiv, ?_⟩
    have h0eq : g 0 = CStarMatrix.finUpperBlock a h a := by simp [g]
    rw [← CStarMatrix.finFromBlocks_finToBlocks (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
      (f.level 2 (CStarMatrix.finUpperBlock a h a))]
    have h11' : CStarMatrix.finToBlock₁₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
        (f.level 2 (CStarMatrix.finUpperBlock a h a)) = f.level 1 a := by simpa [h0eq] using h11
    have h12' : CStarMatrix.finToBlock₁₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
        (f.level 2 (CStarMatrix.finUpperBlock a h a)) = L := by simp [L, h0eq]
    have h21' : CStarMatrix.finToBlock₂₁ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
        (f.level 2 (CStarMatrix.finUpperBlock a h a)) = 0 := by simpa [h0eq] using h21
    have h22' : CStarMatrix.finToBlock₂₂ (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)
        (f.level 2 (CStarMatrix.finUpperBlock a h a)) = f.level 1 a := by simpa [h0eq] using h22
    rw [h11', h12', h21', h22', CStarMatrix.finUpperBlock_def]
  have hg : Complex.IsGateauxHolomorphicOn (f.level 1) (Ω.level 1) := by
    refine ⟨hΩ1, fun a ha h ↦ ?_⟩
    have hdiag_mem : CStarMatrix.finUpperBlock a 0 a ∈ Ω.level 2 := by
      simpa using Ω.finBlockDiag_mem le_rfl le_rfl hn ha ha
    have hcont_slice : Continuous (fun r : ℂ ↦ CStarMatrix.finUpperBlock a (r • h) a) :=
      CStarMatrix.continuous_finUpperBlock.comp
        (continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk continuous_const))
    have hnhds_r : {r : ℂ | CStarMatrix.finUpperBlock a (r • h) a ∈ Ω.level 2} ∈ 𝓝 (0 : ℂ) :=
      (hΩ2.preimage hcont_slice).mem_nhds (by simpa using hdiag_mem)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds_r
    let r0 : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hr0_ne : r0 ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hδ_pos).ne'
    have hr0_mem : CStarMatrix.finUpperBlock a (r0 • h) a ∈ Ω.level 2 := by
      apply hδ
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ_pos).le]
      exact half_lt_self hδ_pos
    obtain ⟨L, hderiv, -⟩ := hmain ha hr0_mem
    have hline : HasDerivAt (fun z : ℂ ↦ r0⁻¹ * z) r0⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul r0⁻¹
    have hcomp := HasDerivAt.scomp_of_eq 0 hderiv hline (mul_zero r0⁻¹).symm
    have heq : (fun z : ℂ ↦ f.level 1 (a + (r0⁻¹ * z) • (r0 • h))) =
        fun z : ℂ ↦ f.level 1 (a + z • h) := by
      funext z
      rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hr0_ne, one_mul]
    change HasDerivAt (fun z : ℂ ↦ f.level 1 (a + (r0⁻¹ * z) • (r0 • h))) (r0⁻¹ • L) 0 at hcomp
    rw [heq] at hcomp
    exact hcomp.differentiableAt
  refine ⟨hg, fun {a h} ha hmat ↦ ?_⟩
  obtain ⟨L, hderiv, hblock⟩ := hmain ha hmat
  have hL : L = Complex.gateauxDeriv (f.level 1) a h := hderiv.deriv.symm
  rwa [hL] at hblock

/-- **Height-2 matrix derivative theorem (Fréchet holomorphy)**: a continuous noncommutative
function `f` of height `n ≥ 2` on an open noncommutative set `Ω` has complex Fréchet
differentiable first level `f.level 1` on `Ω.level 1`. -/
theorem differentiableOn_levelOne
    (hn : 2 ≤ n) (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B) (hf : f.IsContinuous) :
    DifferentiableOn ℂ (f.level 1) (Ω.level 1) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hg := (f.isGateauxHolomorphicOn_levelOne_and_levelTwo_gateauxDeriv hn hΩ hf).1
  have hΩ1 : _root_.IsOpen (Ω.level 1) := hΩ.isOpen_level le_rfl (by omega)
  have hbdd : Complex.IsLocallyNormBoundedOn (f.level 1) (Ω.level 1) :=
    (hf.continuousOn_level le_rfl (by omega)).isLocallyNormBoundedOn hΩ1
  exact hg.differentiableOn_of_locallyNormBounded hbdd

/-- **Height-2 matrix derivative formula**: for a continuous noncommutative function `f` of height
`n ≥ 2` on an open noncommutative set `Ω`, every `a ∈ Ω.level 1` and `h` with
`CStarMatrix.finUpperBlock a h a ∈ Ω.level 2` satisfies `f.level 2 (finUpperBlock a h a)` equals
`finUpperBlock (f.level 1 a) (fderiv ℂ (f.level 1) a h) (f.level 1 a)`. -/
theorem levelTwo_finUpperBlock_eq_fderiv
    (hn : 2 ≤ n) (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B) (hf : f.IsContinuous)
    {a h : CStarMatrix (Fin 1) (Fin 1) A}
    (ha : a ∈ Ω.level 1) (hmat : CStarMatrix.finUpperBlock a h a ∈ Ω.level 2) :
    f.level 2 (CStarMatrix.finUpperBlock a h a) =
      CStarMatrix.finUpperBlock (f.level 1 a) (fderiv ℂ (f.level 1) a h) (f.level 1 a) := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hres := f.isGateauxHolomorphicOn_levelOne_and_levelTwo_gateauxDeriv hn hΩ hf
  have hdiff : DifferentiableAt ℂ (f.level 1) a :=
    (f.differentiableOn_levelOne hn hΩ hf).differentiableAt
      ((hΩ.isOpen_level le_rfl (by omega)).mem_nhds ha)
  rw [hres.2 ha hmat, Complex.gateauxDeriv_eq_fderiv hdiff h]

/-- Scalar-algebra wrapper for the height-2 matrix derivative theorem: when identifying
`A` and `B` with `1 × 1` C⋆-matrices via `PaperLib.CStarMatrix.scalarOneEquiv`, `f₁ : A → B` is
complex differentiable on `Ω₁`. -/
theorem differentiableOn_scalarLevelOne
    (hn : 2 ≤ n) (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B) (hf : f.IsContinuous) :
    let Ω₁ : Set A := (CStarMatrix.scalarOneEquiv A) ⁻¹' (Ω.level 1)
    let f₁ : A → B := fun a ↦ (CStarMatrix.scalarOneEquiv B).symm
      (f.level 1 (CStarMatrix.scalarOneEquiv A a))
    DifferentiableOn ℂ f₁ Ω₁ := by
  intro Ω₁ f₁
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hdiff := f.differentiableOn_levelOne hn hΩ hf
  have h1 : DifferentiableOn ℂ (f.level 1 ∘ CStarMatrix.scalarOneCLM A) Ω₁ := by
    refine hdiff.comp (CStarMatrix.scalarOneCLM A).differentiable.differentiableOn ?_
    intro x hx
    simpa [Ω₁] using hx
  have hfun :
      f₁ = (CStarMatrix.scalarOneCLM B).symm ∘ (f.level 1 ∘ CStarMatrix.scalarOneCLM A) := by
    funext a
    simp [f₁]
  rw [hfun]
  exact (CStarMatrix.scalarOneCLM B).symm.differentiable.comp_differentiableOn h1

end NoncommutativeFun

end HeightTwoMatrixDerivative

/-! ### Part 3: Right Difference-Differential Operator $\Delta_R$ -/

section DifferenceDifferentialOperator

namespace NoncommutativeFun

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {n : ℕ}
  {Ω : NoncommutativeSet A n}

private lemma finUpperBlock_apply_of_respectsIntertwinings
    (f : NoncommutativeFun Ω B) (hf : f.RespectsIntertwinings)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Z : CStarMatrix (Fin k) (Fin l) A}
    {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l)
    (hmat : CStarMatrix.finUpperBlock X Z Y ∈ Ω.level (k + l)) :
    CStarMatrix.finToBlock₁₁ (f.level (k + l) (CStarMatrix.finUpperBlock X Z Y)) = f.level k X ∧
    CStarMatrix.finToBlock₂₁ (f.level (k + l) (CStarMatrix.finUpperBlock X Z Y)) = 0 ∧
    CStarMatrix.finToBlock₂₂ (f.level (k + l) (CStarMatrix.finUpperBlock X Z Y)) = f.level l Y := by
  let I₁ : Matrix (Fin (k + l)) (Fin k) ℂ :=
    Matrix.of fun i j ↦ if i = Fin.castAdd l j then 1 else 0
  let P₂ : Matrix (Fin l) (Fin (k + l)) ℂ :=
    Matrix.of fun i j ↦ if (Fin.natAdd k i : Fin (k + l)) = j then 1 else 0
  have hI₁ : CStarMatrix.scalarMulRight (CStarMatrix.finUpperBlock X Z Y) I₁ =
      CStarMatrix.scalarMulLeft I₁ X := by
    ext i j
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂
    · have hie : i = Fin.castAdd l i₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      subst hie
      simp [I₁, CStarMatrix.finUpperBlock_def]
    · have hie : i = Fin.natAdd k i₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      subst hie
      have hne : ∀ r : Fin k, Fin.natAdd k i₂ ≠ Fin.castAdd l r := by
        intro r hr; exact absurd (congrArg Fin.val hr) (by simp; omega)
      simp [I₁, CStarMatrix.finUpperBlock_def, hne]
  have hP₂ : CStarMatrix.scalarMulRight Y P₂ =
      CStarMatrix.scalarMulLeft P₂ (CStarMatrix.finUpperBlock X Z Y) := by
    ext i j
    rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · have hje : j = Fin.castAdd l j₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hje
      have hne : ∀ r : Fin l, Fin.natAdd k r ≠ Fin.castAdd l j₁ := by
        intro r hr; exact absurd (congrArg Fin.val hr) (by simp; omega)
      simp [P₂, CStarMatrix.finUpperBlock_def, hne]
    · have hje : j = Fin.natAdd k j₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hje
      simp [P₂, CStarMatrix.finUpperBlock_def]
  have hFI₁ := hf (by omega) hkl hk (by omega) hmat hX hI₁
  have hFP₂ := hf hl (by omega) (by omega) hkl hY hmat hP₂
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have h := congrArg (fun M : CStarMatrix (Fin (k + l)) (Fin k) B ↦
      M (Fin.castAdd l i) j) hFI₁
    simpa [I₁, CStarMatrix.finToBlock₁₁_apply, Fin.sum_univ_add] using h
  · ext i j
    have h := congrArg (fun M : CStarMatrix (Fin (k + l)) (Fin k) B ↦
      M (Fin.natAdd k i) j) hFI₁
    have hne : ∀ r : Fin k, Fin.natAdd k i ≠ Fin.castAdd l r := by
      intro r hr; exact absurd (congrArg Fin.val hr) (by simp; omega)
    simpa [I₁, CStarMatrix.finToBlock₂₁_apply, Fin.sum_univ_add, hne] using h
  · ext i j
    have h := congrArg (fun M : CStarMatrix (Fin l) (Fin (k + l)) B ↦
      M i (Fin.natAdd k j)) hFP₂
    simpa [P₂, CStarMatrix.finToBlock₂₂_apply, Fin.sum_univ_add] using h.symm

/-- When `Ω` is open and `f` respects intertwinings, for `X ∈ Ω.level k` and `Y ∈ Ω.level l`
(`1 ≤ k, l`, `k + l ≤ n`) and any `Z`,
`CStarMatrix.finUpperBlock X ((r : ℂ) • Z) Y ∈ Ω.level (k + l)` for small `r > 0`. -/
theorem exists_pos_finUpperBlock_mem (hΩ : Ω.IsOpen) {k l : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) (Z : CStarMatrix (Fin k) (Fin l) A) :
    ∃ r : ℝ, 0 < r ∧ CStarMatrix.finUpperBlock X ((r : ℂ) • Z) Y ∈ Ω.level (k + l) := by
  have hΩkl : _root_.IsOpen (Ω.level (k + l)) := hΩ.isOpen_level (by omega) hkl
  have hdiag : CStarMatrix.finBlockDiag X Y ∈ Ω.level (k + l) :=
    Ω.finBlockDiag_mem hk hl hkl hX hY
  have hcont : Continuous (fun r : ℝ ↦ CStarMatrix.finUpperBlock X ((r : ℂ) • Z) Y) :=
    CStarMatrix.continuous_finUpperBlock.comp
      (continuous_const.prodMk
        (((Complex.continuous_ofReal.smul continuous_const)).prodMk continuous_const))
  have hnhds : {r : ℝ | CStarMatrix.finUpperBlock X ((r : ℂ) • Z) Y ∈ Ω.level (k + l)} ∈
      𝓝 (0 : ℝ) := by
    refine (hΩkl.preimage hcont).mem_nhds ?_
    change CStarMatrix.finUpperBlock X (((0 : ℝ) : ℂ) • Z) Y ∈ Ω.level (k + l)
    simpa [CStarMatrix.finUpperBlock_zero] using hdiag
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ / 2, half_pos hδ_pos, hδ ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ_pos).le]
  exact half_lt_self hδ_pos

/-- **Right difference-differential operator** $\Delta_R f(X, Y)(Z)$ for a height-`n`
intertwining-preserving noncommutative function `f` on an open noncommutative set `Ω`
(Kaliuzhnyi-Verbovetskyi--Vinnikov Proposition 2.4 in the truncated setting). -/
def diffOpRight (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B) (_hf : f.RespectsIntertwinings)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) (Z : CStarMatrix (Fin k) (Fin l) A) :
    CStarMatrix (Fin k) (Fin l) B :=
  let r : ℝ := Classical.choose (exists_pos_finUpperBlock_mem hΩ hk hl hkl hX hY Z)
  ((r : ℂ)⁻¹) • CStarMatrix.finToBlock₁₂
    (f.level (k + l) (CStarMatrix.finUpperBlock X ((r : ℂ) • Z) Y))

private lemma diffOpRight_eq_of_mem (f : NoncommutativeFun Ω B)
    (hf : f.RespectsIntertwinings) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (Z : CStarMatrix (Fin k) (Fin l) A)
    {c : ℂ} (hc : c ≠ 0) (hcZ : CStarMatrix.finUpperBlock X (c • Z) Y ∈ Ω.level (k + l))
    {c' : ℂ} (hc' : c' ≠ 0) (hc'Z : CStarMatrix.finUpperBlock X (c' • Z) Y ∈ Ω.level (k + l)) :
    c⁻¹ • CStarMatrix.finToBlock₁₂ (f.level (k + l) (CStarMatrix.finUpperBlock X (c • Z) Y)) =
      c'⁻¹ • CStarMatrix.finToBlock₁₂
        (f.level (k + l) (CStarMatrix.finUpperBlock X (c' • Z) Y)) := by
  let S : Matrix (Fin (k + l)) (Fin (k + l)) ℂ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((c * c'⁻¹) • (1 : Matrix (Fin k) (Fin k) ℂ)) 0 0
        (1 : Matrix (Fin l) (Fin l) ℂ))
  have hmul_in : CStarMatrix.scalarMulRight (CStarMatrix.finUpperBlock X (c • Z) Y) S =
      CStarMatrix.scalarMulLeft S (CStarMatrix.finUpperBlock X (c' • Z) Y) := by
    ext i j
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · have hie : i = Fin.castAdd l i₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.castAdd l j₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      simp [CStarMatrix.scalarMulRight_apply, CStarMatrix.scalarMulLeft_apply,
        CStarMatrix.finUpperBlock_def, S, Fin.sum_univ_add, Matrix.one_apply]
    · have hie : i = Fin.castAdd l i₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.natAdd k j₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      simp [CStarMatrix.scalarMulRight_apply, CStarMatrix.scalarMulLeft_apply,
        CStarMatrix.finUpperBlock_def, S, Fin.sum_univ_add, Matrix.one_apply,
        smul_smul, inv_mul_cancel_right₀ hc']
    · have hie : i = Fin.natAdd k i₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.castAdd l j₁ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      simp [CStarMatrix.scalarMulRight_apply, CStarMatrix.scalarMulLeft_apply,
        CStarMatrix.finUpperBlock_def, S, Fin.sum_univ_add]
    · have hie : i = Fin.natAdd k i₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hi
      have hje : j = Fin.natAdd k j₂ := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
      subst hie; subst hje
      simp [CStarMatrix.scalarMulRight_apply, CStarMatrix.scalarMulLeft_apply,
        CStarMatrix.finUpperBlock_def, S, Fin.sum_univ_add, Matrix.one_apply]
  have hF := hf (by omega) hkl (by omega) hkl hcZ hc'Z hmul_in
  have h12 := congrArg (fun M : CStarMatrix (Fin (k + l)) (Fin (k + l)) B ↦
    CStarMatrix.finToBlock₁₂ M) hF
  have hlhs : CStarMatrix.finToBlock₁₂
      (CStarMatrix.scalarMulRight (f.level (k + l) (CStarMatrix.finUpperBlock X (c • Z) Y)) S) =
      CStarMatrix.finToBlock₁₂ (f.level (k + l) (CStarMatrix.finUpperBlock X (c • Z) Y)) := by
    ext i j
    simp [CStarMatrix.finToBlock₁₂_apply, S, Fin.sum_univ_add, Matrix.one_apply]
  have hrhs : CStarMatrix.finToBlock₁₂
      (CStarMatrix.scalarMulLeft S (f.level (k + l) (CStarMatrix.finUpperBlock X (c' • Z) Y))) =
      (c * c'⁻¹) • CStarMatrix.finToBlock₁₂
        (f.level (k + l) (CStarMatrix.finUpperBlock X (c' • Z) Y)) := by
    ext i j
    simp [CStarMatrix.finToBlock₁₂_apply, S, Fin.sum_univ_add, Matrix.one_apply]
  rw [hlhs, hrhs] at h12
  have hscaled := congrArg (c⁻¹ • ·) h12
  rw [smul_smul, ← mul_assoc c⁻¹ c c'⁻¹, inv_mul_cancel₀ hc, one_mul] at hscaled
  exact hscaled

/-- Block evaluation formula for `diffOpRight`: whenever `finUpperBlock X Z Y ∈ Ω.level (k + l)`,
`f.level (k + l) (finUpperBlock X Z Y)` equals
`finUpperBlock (f.level k X) (diffOpRight f X Y Z) (f.level l Y)`. -/
theorem finUpperBlock_apply_eq_diffOpRight (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B)
    (hf : f.RespectsIntertwinings) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) (Z : CStarMatrix (Fin k) (Fin l) A)
    (hmat : CStarMatrix.finUpperBlock X Z Y ∈ Ω.level (k + l)) :
    f.level (k + l) (CStarMatrix.finUpperBlock X Z Y) =
      CStarMatrix.finUpperBlock (f.level k X)
        (diffOpRight hΩ f hf hk hl hkl hX hY Z) (f.level l Y) := by
  have hblocks := finUpperBlock_apply_of_respectsIntertwinings f hf hk hl hkl hX hY hmat
  have h12 : CStarMatrix.finToBlock₁₂ (f.level (k + l) (CStarMatrix.finUpperBlock X Z Y)) =
      diffOpRight hΩ f hf hk hl hkl hX hY Z := by
    dsimp [diffOpRight]
    set hr := Classical.choose_spec (exists_pos_finUpperBlock_mem hΩ hk hl hkl hX hY Z)
    have hZ1 : CStarMatrix.finUpperBlock X ((1 : ℂ) • Z) Y ∈ Ω.level (k + l) := by
      simpa using hmat
    have heq := diffOpRight_eq_of_mem f hf hk hl hkl Z one_ne_zero hZ1
      (Complex.ofReal_ne_zero.mpr hr.1.ne') hr.2
    simpa using heq
  rw [← CStarMatrix.finFromBlocks_finToBlocks
    (f.level (k + l) (CStarMatrix.finUpperBlock X Z Y)),
    hblocks.1, hblocks.2.1, hblocks.2.2, h12, CStarMatrix.finUpperBlock_def]

/-- Scaling homogeneity of `diffOpRight`: `diffOpRight f X Y (c • Z) = c • diffOpRight f X Y Z`. -/
theorem diffOpRight_smul (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B)
    (hf : f.RespectsIntertwinings) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) (c : ℂ) (Z : CStarMatrix (Fin k) (Fin l) A) :
    diffOpRight hΩ f hf hk hl hkl hX hY (c • Z) =
      c • diffOpRight hΩ f hf hk hl hkl hX hY Z := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_smul]
    have hdiag : CStarMatrix.finUpperBlock X 0 Y ∈ Ω.level (k + l) := by
      simpa using Ω.finBlockDiag_mem hk hl hkl hX hY
    have hev := finUpperBlock_apply_eq_diffOpRight hΩ f hf hk hl hkl hX hY 0 hdiag
    have hbd := f.map_finBlockDiag hk hl hkl hX hY
    rw [CStarMatrix.finUpperBlock_zero] at hev
    rw [hbd, CStarMatrix.finBlockDiag_def, CStarMatrix.finUpperBlock_def] at hev
    exact ((CStarMatrix.finFromBlocks_inj.mp hev).2.1).symm
  · obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_pos_finUpperBlock_mem hΩ hk hl hkl hX hY (c • Z)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := exists_pos_finUpperBlock_mem hΩ hk hl hkl hX hY Z
    have h_diff1 : diffOpRight hΩ f hf hk hl hkl hX hY (c • Z) =
        ((r₁ : ℂ)⁻¹) • CStarMatrix.finToBlock₁₂
          (f.level (k + l) (CStarMatrix.finUpperBlock X (((r₁ : ℂ) * c) • Z) Y)) := by
      have h0 : diffOpRight hΩ f hf hk hl hkl hX hY (c • Z) =
          ((r₁ : ℂ)⁻¹) • CStarMatrix.finToBlock₁₂
            (f.level (k + l) (CStarMatrix.finUpperBlock X ((r₁ : ℂ) • (c • Z)) Y)) := by
        dsimp [diffOpRight]
        set hs := Classical.choose_spec (exists_pos_finUpperBlock_mem hΩ hk hl hkl hX hY (c • Z))
        exact diffOpRight_eq_of_mem f hf hk hl hkl (c • Z)
          (Complex.ofReal_ne_zero.mpr hs.1.ne') hs.2
          (Complex.ofReal_ne_zero.mpr hr₁_pos.ne') hr₁
      simpa only [smul_smul] using h0
    have h_diff2 : diffOpRight hΩ f hf hk hl hkl hX hY Z =
        ((r₂ : ℂ)⁻¹) • CStarMatrix.finToBlock₁₂
          (f.level (k + l) (CStarMatrix.finUpperBlock X ((r₂ : ℂ) • Z) Y)) := by
      dsimp [diffOpRight]
      set hs := Classical.choose_spec (exists_pos_finUpperBlock_mem hΩ hk hl hkl hX hY Z)
      exact diffOpRight_eq_of_mem f hf hk hl hkl Z
        (Complex.ofReal_ne_zero.mpr hs.1.ne') hs.2
        (Complex.ofReal_ne_zero.mpr hr₂_pos.ne') hr₂
    have heqZ := diffOpRight_eq_of_mem f hf hk hl hkl Z
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₁_pos.ne') hc)
      (by simpa only [smul_smul] using hr₁)
      (Complex.ofReal_ne_zero.mpr hr₂_pos.ne') hr₂
    rw [h_diff1, h_diff2, ← heqZ, smul_smul]
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr hr₁_pos.ne', hc]

@[simp]
theorem diffOpRight_zero (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B)
    (hf : f.RespectsIntertwinings) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) :
    diffOpRight hΩ f hf hk hl hkl hX hY 0 = 0 := by
  simpa using diffOpRight_smul hΩ f hf hk hl hkl hX hY 0 0

/-- **First-order difference formula** for height-`n` intertwining-preserving noncommutative
functions (corrected KVV Theorem 2.11): for `X ∈ Ω.level k`, `Y ∈ Ω.level l` (`1 ≤ k, l`,
`k + l ≤ n`), and `S : Matrix (Fin k) (Fin l) ℂ`,
`S * f.level l Y - f.level k X * S = diffOpRight f X Y (S * Y - X * S)`. -/
theorem diffOpRight_firstOrderDifference (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B)
    (hf : f.RespectsIntertwinings) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hkl : k + l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) A} {Y : CStarMatrix (Fin l) (Fin l) A}
    (hX : X ∈ Ω.level k) (hY : Y ∈ Ω.level l) (S : Matrix (Fin k) (Fin l) ℂ) :
    CStarMatrix.scalarMulLeft S (f.level l Y) - CStarMatrix.scalarMulRight (f.level k X) S =
      diffOpRight hΩ f hf hk hl hkl hX hY
        (CStarMatrix.scalarMulLeft S Y - CStarMatrix.scalarMulRight X S) := by
  let Z : CStarMatrix (Fin k) (Fin l) A :=
    CStarMatrix.scalarMulLeft S Y - CStarMatrix.scalarMulRight X S
  obtain ⟨r, hr_pos, hr_mem⟩ := exists_pos_finUpperBlock_mem hΩ hk hl hkl hX hY Z
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hdiag_mem : CStarMatrix.finBlockDiag X Y ∈ Ω.level (k + l) :=
    Ω.finBlockDiag_mem hk hl hkl hX hY
  have hZ_eq : (r : ℂ) • Z =
      CStarMatrix.scalarMulLeft ((r : ℂ) • S) Y - CStarMatrix.scalarMulRight X ((r : ℂ) • S) := by
    simp only [Z, smul_sub, CStarMatrix.scalarMulLeft_smul_left,
      CStarMatrix.scalarMulRight_smul_right]
  have hconj : CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent ((r : ℂ) • S)) *
      CStarMatrix.finBlockDiag X Y *
      CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent ((r : ℂ) • S))⁻¹ =
      CStarMatrix.finUpperBlock X ((r : ℂ) • Z) Y := by
    rw [Matrix.inv_finUpperUnipotent,
      CStarMatrix.ofScalarMatrix_finUpperUnipotent_conj_finBlockDiag, ← hZ_eq]
  have hmem_conj : CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent ((r : ℂ) • S)) *
      CStarMatrix.finBlockDiag X Y *
      CStarMatrix.ofScalarMatrix (Matrix.finUpperUnipotent ((r : ℂ) • S))⁻¹ ∈ Ω.level (k + l) := by
    rw [hconj]
    exact hr_mem
  have hf_conj := f.map_conj (k := k + l) (by omega) hkl
    (Matrix.isUnit_finUpperUnipotent ((r : ℂ) • S)) hdiag_mem hmem_conj
  rw [hconj, f.map_finBlockDiag hk hl hkl hX hY, Matrix.inv_finUpperUnipotent,
    CStarMatrix.ofScalarMatrix_finUpperUnipotent_conj_finBlockDiag,
    finUpperBlock_apply_eq_diffOpRight hΩ f hf hk hl hkl hX hY ((r : ℂ) • Z) hr_mem] at hf_conj
  have h12 := congrArg CStarMatrix.finToBlock₁₂ hf_conj
  simp only [CStarMatrix.finToBlock₁₂_finUpperBlock] at h12
  rw [diffOpRight_smul hΩ f hf hk hl hkl hX hY (r : ℂ) Z,
    CStarMatrix.scalarMulLeft_smul_left, CStarMatrix.scalarMulRight_smul_right,
    ← smul_sub] at h12
  exact smul_right_injective _ hr_ne h12.symm

/-- On the diagonal `X = Y = a ∈ Ω.level 1` when `n ≥ 2` and `f` is continuous and respects
intertwinings, `diffOpRight f a a h = fderiv ℂ (f.level 1) a h`. -/
theorem diffOpRight_eq_fderiv (hn : 2 ≤ n) (hΩ : Ω.IsOpen) (f : NoncommutativeFun Ω B)
    (hf_cont : f.IsContinuous) (hf_int : f.RespectsIntertwinings)
    {a : CStarMatrix (Fin 1) (Fin 1) A} (ha : a ∈ Ω.level 1)
    (h : CStarMatrix (Fin 1) (Fin 1) A) :
    diffOpRight hΩ f hf_int le_rfl le_rfl hn ha ha h = fderiv ℂ (f.level 1) a h := by
  obtain ⟨r, hr_pos, hr_mem⟩ := exists_pos_finUpperBlock_mem hΩ le_rfl le_rfl hn ha ha h
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have h1 :=
    finUpperBlock_apply_eq_diffOpRight hΩ f hf_int le_rfl le_rfl hn ha ha ((r : ℂ) • h) hr_mem
  have h2 := f.levelTwo_finUpperBlock_eq_fderiv hn hΩ hf_cont ha hr_mem
  have h12 := congrArg
    (CStarMatrix.finToBlock₁₂ (A := B) (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)) (h1.symm.trans h2)
  simp only [CStarMatrix.finToBlock₁₂_finUpperBlock] at h12
  rw [diffOpRight_smul hΩ f hf_int le_rfl le_rfl hn ha ha (r : ℂ) h, map_smul] at h12
  exact smul_right_injective _ hr_ne h12

end NoncommutativeFun

end DifferenceDifferentialOperator

/-! ### Part 4: Active Witnesses (Upper Half-Plane NC Set & Matrix Inversion NC Function) -/

section Witnesses

variable (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- The **height-`n` operator upper half-plane noncommutative set** over `B`, whose $k$-th level is
`CStarAlgebra.upperHalfPlane (CStarMatrix (Fin k) (Fin k) B)`. -/
def upperHalfPlaneNCSet (n : ℕ) : NoncommutativeSet B n where
  level k := CStarAlgebra.upperHalfPlane (CStarMatrix (Fin k) (Fin k) B)
  finBlockDiag_mem' _ _ _ _ _ hX hY := CStarMatrix.finBlockDiag_mem_upperHalfPlane hX hY

@[simp, grind =]
theorem upperHalfPlaneNCSet_level (n k : ℕ) :
    (upperHalfPlaneNCSet B n).level k =
      CStarAlgebra.upperHalfPlane (CStarMatrix (Fin k) (Fin k) B) := by rfl

theorem mem_upperHalfPlaneNCSet_level {n k : ℕ} {X : CStarMatrix (Fin k) (Fin k) B} :
    X ∈ (upperHalfPlaneNCSet B n).level k ↔
      X ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin k) (Fin k) B) := by rfl

theorem isOpen_upperHalfPlaneNCSet (n : ℕ) : (upperHalfPlaneNCSet B n).IsOpen := by
  intro _ _ _
  exact CStarAlgebra.isOpen_upperHalfPlane

private lemma ringInverse_respectsIntertwinings (n : ℕ) {k l : ℕ}
    (_hk : 1 ≤ k) (_hkn : k ≤ n) (_hl : 1 ≤ l) (_hln : l ≤ n)
    {X : CStarMatrix (Fin k) (Fin k) B} {Y : CStarMatrix (Fin l) (Fin l) B}
    {T : Matrix (Fin k) (Fin l) ℂ}
    (hX : X ∈ (upperHalfPlaneNCSet B n).level k) (hY : Y ∈ (upperHalfPlaneNCSet B n).level l)
    (hTXY : CStarMatrix.scalarMulRight X T = CStarMatrix.scalarMulLeft T Y) :
    CStarMatrix.scalarMulRight X⁻¹ʳ T = CStarMatrix.scalarMulLeft T Y⁻¹ʳ := by
  have huX : IsUnit X := CStarAlgebra.isUnit_of_mem_upperHalfPlane hX
  have huY : IsUnit Y := CStarAlgebra.isUnit_of_mem_upperHalfPlane hY
  have hX_inv : X⁻¹ʳ * X = 1 := Ring.inverse_mul_cancel X huX
  have hY_inv : Y * Y⁻¹ʳ = 1 := Ring.mul_inverse_cancel Y huY
  have hT_mat : CStarMatrix.ofMatrix.symm X * T.map (algebraMap ℂ B) =
      T.map (algebraMap ℂ B) * CStarMatrix.ofMatrix.symm Y := by
    have h1 := congrArg CStarMatrix.ofMatrix.symm hTXY
    have hL : CStarMatrix.ofMatrix.symm (CStarMatrix.scalarMulRight X T) =
        CStarMatrix.ofMatrix.symm X * T.map (algebraMap ℂ B) := by
      ext i j
      simp [CStarMatrix.scalarMulRight_apply, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one,
        Algebra.mul_smul_comm]
    have hR : CStarMatrix.ofMatrix.symm (CStarMatrix.scalarMulLeft T Y) =
        T.map (algebraMap ℂ B) * CStarMatrix.ofMatrix.symm Y := by
      ext i j
      simp [CStarMatrix.scalarMulLeft_apply, Matrix.mul_apply, Algebra.smul_def]
    rwa [hL, hR] at h1
  have hX_inv' : CStarMatrix.ofMatrix.symm X⁻¹ʳ * CStarMatrix.ofMatrix.symm X =
      (1 : Matrix (Fin k) (Fin k) B) :=
    congrArg CStarMatrix.ofMatrix.symm hX_inv
  have hY_inv' : CStarMatrix.ofMatrix.symm Y * CStarMatrix.ofMatrix.symm Y⁻¹ʳ =
      (1 : Matrix (Fin l) (Fin l) B) :=
    congrArg CStarMatrix.ofMatrix.symm hY_inv
  have hcalc : CStarMatrix.ofMatrix.symm X⁻¹ʳ * T.map (algebraMap ℂ B) =
      T.map (algebraMap ℂ B) * CStarMatrix.ofMatrix.symm Y⁻¹ʳ := by
    calc CStarMatrix.ofMatrix.symm X⁻¹ʳ * T.map (algebraMap ℂ B)
        = CStarMatrix.ofMatrix.symm X⁻¹ʳ *
            (T.map (algebraMap ℂ B) * (1 : Matrix (Fin l) (Fin l) B)) := by rw [Matrix.mul_one]
      _ = CStarMatrix.ofMatrix.symm X⁻¹ʳ * (T.map (algebraMap ℂ B) *
            (CStarMatrix.ofMatrix.symm Y * CStarMatrix.ofMatrix.symm Y⁻¹ʳ)) := by
          rw [hY_inv']
      _ = CStarMatrix.ofMatrix.symm X⁻¹ʳ * ((T.map (algebraMap ℂ B) *
            CStarMatrix.ofMatrix.symm Y) * CStarMatrix.ofMatrix.symm Y⁻¹ʳ) := by
          rw [Matrix.mul_assoc]
      _ = CStarMatrix.ofMatrix.symm X⁻¹ʳ * ((CStarMatrix.ofMatrix.symm X *
            T.map (algebraMap ℂ B)) * CStarMatrix.ofMatrix.symm Y⁻¹ʳ) := by
          rw [hT_mat]
      _ = (CStarMatrix.ofMatrix.symm X⁻¹ʳ * CStarMatrix.ofMatrix.symm X) *
            (T.map (algebraMap ℂ B) * CStarMatrix.ofMatrix.symm Y⁻¹ʳ) := by
          simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin k) (Fin k) B) *
            (T.map (algebraMap ℂ B) * CStarMatrix.ofMatrix.symm Y⁻¹ʳ) := by rw [hX_inv']
      _ = T.map (algebraMap ℂ B) * CStarMatrix.ofMatrix.symm Y⁻¹ʳ := by rw [Matrix.one_mul]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin k) (Fin l) B ↦ M i j) hcalc
  simpa [CStarMatrix.scalarMulRight_apply, CStarMatrix.scalarMulLeft_apply, Matrix.mul_apply,
    Algebra.smul_def, Algebra.commutes] using hij

/-- Matrix inversion `X ↦ X⁻¹ʳ` on `upperHalfPlaneNCSet B n` is a continuous height-`n`
noncommutative function respecting intertwinings. -/
def ringInverseNCFun (n : ℕ) :
    NoncommutativeFun (upperHalfPlaneNCSet B n) B :=
  NoncommutativeFun.ofRespectsIntertwinings (upperHalfPlaneNCSet B n)
    (fun _ X ↦ X⁻¹ʳ) (ringInverse_respectsIntertwinings B n)

@[simp, grind =]
theorem ringInverseNCFun_level (n k : ℕ) (X : CStarMatrix (Fin k) (Fin k) B) :
    (ringInverseNCFun B n).level k X = X⁻¹ʳ := by rfl

theorem isContinuous_ringInverseNCFun (n : ℕ) : (ringInverseNCFun B n).IsContinuous := by
  intro k _ _
  exact CStarAlgebra.differentiableOn_ringInverse_upperHalfPlane.continuousOn

theorem respectsIntertwinings_ringInverseNCFun (n : ℕ) :
    (ringInverseNCFun B n).RespectsIntertwinings := by
  dsimp only [ringInverseNCFun]
  exact NoncommutativeFun.respectsIntertwinings_ofRespectsIntertwinings _ _
    (ringInverse_respectsIntertwinings B n)

example :
    let Ω := upperHalfPlaneNCSet ℂ 2
    let f := ringInverseNCFun ℂ 2
    let a : CStarMatrix (Fin 1) (Fin 1) ℂ := CStarMatrix.scalarOneEquiv ℂ Complex.I
    let h : CStarMatrix (Fin 1) (Fin 1) ℂ := CStarMatrix.scalarOneEquiv ℂ 1
    a ∈ Ω.level 1 ∧
      f.IsContinuous ∧
      f.RespectsIntertwinings ∧
      f.level 1 a = CStarMatrix.scalarOneEquiv ℂ (-Complex.I) ∧
      fderiv ℂ (f.level 1) a h = CStarMatrix.scalarOneEquiv ℂ 1 ∧
      ∀ ha : a ∈ Ω.level 1,
        NoncommutativeFun.diffOpRight (isOpen_upperHalfPlaneNCSet ℂ 2) f
          (respectsIntertwinings_ringInverseNCFun ℂ 2) le_rfl le_rfl (le_refl 2) ha ha h =
          CStarMatrix.scalarOneEquiv ℂ 1 := by
  intro Ω f a h
  have ha : a ∈ Ω.level 1 := by
    change a ∈ upperHalfPlane (CStarMatrix (Fin 1) (Fin 1) ℂ)
    exact PaperLib.StarAlgHom.map_mem_upperHalfPlane
      (CStarMatrix.scalarOneEquiv ℂ).toStarAlgHom PaperLib.Complex.I_mem_upperHalfPlane
  have hf_cont : f.IsContinuous := isContinuous_ringInverseNCFun ℂ 2
  have hf_int : f.RespectsIntertwinings := respectsIntertwinings_ringInverseNCFun ℂ 2
  have hf1_eq : ∀ x : CStarMatrix (Fin 1) (Fin 1) ℂ, f.level 1 x = x⁻¹ʳ := fun _ ↦ rfl
  have hval : f.level 1 a = CStarMatrix.scalarOneEquiv ℂ (-Complex.I) := by
    rw [hf1_eq]
    have hmul : a * CStarMatrix.scalarOneEquiv ℂ (-Complex.I) = 1 := by
      rw [← map_mul, mul_neg, Complex.I_mul_I, neg_neg, map_one]
    have hua : IsUnit a := isUnit_of_mem_upperHalfPlane ha
    calc a⁻¹ʳ = a⁻¹ʳ * 1 := (mul_one _).symm
      _ = a⁻¹ʳ * (a * CStarMatrix.scalarOneEquiv ℂ (-Complex.I)) := by rw [hmul]
      _ = (a⁻¹ʳ * a) * CStarMatrix.scalarOneEquiv ℂ (-Complex.I) := (mul_assoc _ _ _).symm
      _ = 1 * CStarMatrix.scalarOneEquiv ℂ (-Complex.I) := by
            rw [Ring.inverse_mul_cancel a hua]
      _ = CStarMatrix.scalarOneEquiv ℂ (-Complex.I) := one_mul _
  have hderiv : fderiv ℂ (f.level 1) a h = CStarMatrix.scalarOneEquiv ℂ 1 := by
    have hfd := hasFDerivAt_ringInverse_of_mem_upperHalfPlane ha
    have hfeq : f.level 1 = Ring.inverse := funext hf1_eq
    rw [hfeq, hfd.fderiv]
    change -(a⁻¹ʳ * h * a⁻¹ʳ) = CStarMatrix.scalarOneEquiv ℂ 1
    have ha_inv : a⁻¹ʳ = CStarMatrix.scalarOneEquiv ℂ (-Complex.I) := hval
    rw [ha_inv]
    dsimp [h]
    rw [← map_mul, ← map_mul, ← map_neg]
    simp
  refine ⟨ha, hf_cont, hf_int, hval, hderiv, fun ha' ↦ ?_⟩
  rw [NoncommutativeFun.diffOpRight_eq_fderiv (le_refl 2) (isOpen_upperHalfPlaneNCSet ℂ 2)
    f hf_cont hf_int ha' h]
  exact hderiv

end Witnesses

end CStarAlgebra

end PaperLib

end
