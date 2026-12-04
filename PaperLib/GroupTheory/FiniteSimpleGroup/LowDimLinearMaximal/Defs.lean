module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General- and Low-Dimensional Special Linear Maximal Subgroup Predicates and Witnesses

This module develops geometric subgroup predicates, general-dimension finite classical group order
formulas and uniform Aschbacher/Kleidman–Liebeck class predicates ($\mathcal{C}_1$–$\mathcal{C}_8$
and $\mathcal{S}$), and the Bray–Holt–Roney-Dougal (2013) maximal subgroup order and structural
classifications for $\mathrm{SL}_9(F)$, $\mathrm{SL}_{10}(F)$, and $\mathrm{SL}_{11}(F)$ over
arbitrary finite fields $F$, together with base-case and hypothesis-sharpness witnesses proved
under standard Lean axioms.

## Main definitions

- `PaperLib.LowDimLinearMaximal.StabilizesSubspaceOfDim`,
  `PaperLib.LowDimLinearMaximal.PreservesNondegenerateQuadraticFormUpToScalar`,
  `PaperLib.LowDimLinearMaximal.PreservesNondegenerateHermitianFormUpToScalar`: canonical geometric
  predicates on subgroups of $\mathrm{SL}_n(F)$.
- `PaperLib.LowDimLinearMaximal.slOrder`, `PaperLib.LowDimLinearMaximal.spOrder`,
  `PaperLib.LowDimLinearMaximal.suOrder`: finite classical group order formulas for
  $\mathrm{SL}_n(q)$, $\mathrm{Sp}_{2m}(q)$, and $\mathrm{SU}_n(q_0)$.
- `PaperLib.LowDimLinearMaximal.IsSLClassC1` .. `PaperLib.LowDimLinearMaximal.IsSLClassC8`,
  `PaperLib.LowDimLinearMaximal.IsSLGeometricMaximal`,
  `PaperLib.LowDimLinearMaximal.IsBHRDClassSOrder9`,
  `PaperLib.LowDimLinearMaximal.IsBHRDClassSOrder10`,
  `PaperLib.LowDimLinearMaximal.IsBHRDClassSOrder11`,
  `PaperLib.LowDimLinearMaximal.IsSLClassS`: general-dimension Aschbacher/Kleidman–Liebeck
  geometric ($\mathcal{C}_1$–$\mathcal{C}_8$) and residual ($\mathcal{S}$) maximal subgroup
  predicates for $\mathrm{SL}_n(F)$.
- `PaperLib.LowDimLinearMaximal.IsBHRDMaximalSubgroup9`,
  `PaperLib.LowDimLinearMaximal.IsBHRDMaximalSubgroup10`: Bray–Holt–Roney-Dougal Tables 8.54–8.55
  and 8.60–8.61 maximal subgroup classifications for $\mathrm{SL}_9(F)$ and $\mathrm{SL}_{10}(F)$.
- `PaperLib.LowDimLinearMaximal.maxSubgroupOrder11Case1` ..
  `PaperLib.LowDimLinearMaximal.maxSubgroupOrder11Case14`,
  `PaperLib.LowDimLinearMaximal.IsMaximalSubgroupOrder11`: exact maximal subgroup order formulas and
  14-case predicate from Bray–Holt–Roney-Dougal Tables 8.70–8.71 for $\mathrm{SL}_{11}(F)$.
- `PaperLib.LowDimLinearMaximal.coordLineStab`: the stabilizer of the first coordinate line $F e_0$
  in $\mathrm{SL}_{m+1}(F)$.

## Main results

- `PaperLib.LowDimLinearMaximal.isCoatom_coordLineStab`,
  `PaperLib.LowDimLinearMaximal.natCard_coordLineStab`: proof under standard Lean axioms that the
  stabilizer of the first coordinate line $F e_0$ is a maximal subgroup of $\mathrm{SL}_n(F)$
  ($n \ge 3$) of exact order $q^{n(n-1)/2} \prod_{i=1}^{n-1} (q^i - 1)$.
- `PaperLib.LowDimLinearMaximal.base_case_isSLGeometricMaximal`: general-dimension base-case
  witness under standard Lean axioms for all $n = m + 1 \ge 3$ and all finite fields $F$.
- `PaperLib.LowDimLinearMaximal.exists_isCoatom_not_isSLGeometricMaximal_or_classS_dim_two`:
  dimension-bound sharpness witness in $\mathrm{SL}_2(\mathbb{F}_2)$ under standard Lean axioms.
- `PaperLib.LowDimLinearMaximal.base_case_isBHRDMaximalSubgroup9`,
  `PaperLib.LowDimLinearMaximal.base_case_isBHRDMaximalSubgroup10`,
  `PaperLib.LowDimLinearMaximal.base_case_isMaximalSubgroupOrder11`: base-case witnesses under
  standard Lean axioms for $\mathrm{SL}_9(F)$, $\mathrm{SL}_{10}(F)$, and $\mathrm{SL}_{11}(F)$.
- `PaperLib.LowDimLinearMaximal.not_isMaximalSubgroupOrder11_bot`: sharpness witness under
  standard Lean axioms showing that dropping maximality (`IsCoatom`) refutes
  `IsMaximalSubgroupOrder11`.

## References

- P. B. Kleidman and M. W. Liebeck, *The Subgroup Structure of the Finite Classical Groups*,
  London Mathematical Society Lecture Note Series **129**, Cambridge University Press, Cambridge,
  1990, ISBN 978-0-521-35949-8, DOI: `10.1017/CBO9780511629235`.
- J. N. Bray, D. F. Holt, and C. M. Roney-Dougal, *The Maximal Subgroups of the Low-Dimensional
  Finite Classical Groups*, London Mathematical Society Lecture Note Series **407**, Cambridge
  University Press, Cambridge, 2013, ISBN 978-0-521-13860-4,
  DOI: `10.1017/CBO9781139192576`, Chapters 2 and 8, Tables 8.54–8.55, 8.60–8.63, and 8.70–8.71.
- M. Aschbacher, *On the maximal subgroups of the finite classical groups*, *Invent. Math.*
  **76** (1984), 469–514, DOI: `10.1007/BF01388470`.
-/

public section

namespace PaperLib.LowDimLinearMaximal

open Matrix

section GeometricPredicates

variable {n : ℕ} {F : Type*} [CommRing F]

/-- A subgroup $M \le \mathrm{SL}_n(F)$ stabilizes a $k$-dimensional subspace of $F^n$ if there
exists an $M$-invariant submodule $W \le F^n$ of `Module.finrank` equal to $k$. -/
@[expose] def StabilizesSubspaceOfDim (M : Subgroup (SpecialLinearGroup (Fin n) F)) (k : ℕ) :
    Prop :=
  ∃ W : Submodule F (Fin n → F),
    Module.finrank F W = k ∧ ∀ g ∈ M, ∀ w ∈ W, (g : Matrix (Fin n) (Fin n) F) *ᵥ w ∈ W

/-- Unfolding characterization of `StabilizesSubspaceOfDim`. -/
@[grind =] theorem stabilizesSubspaceOfDim_iff
    {M : Subgroup (SpecialLinearGroup (Fin n) F)} {k : ℕ} :
    StabilizesSubspaceOfDim M k ↔
      ∃ W : Submodule F (Fin n → F),
        Module.finrank F W = k ∧ ∀ g ∈ M, ∀ w ∈ W, (g : Matrix (Fin n) (Fin n) F) *ᵥ w ∈ W :=
  Iff.rfl

/-- A subgroup $M \le \mathrm{SL}_n(F)$ preserves a nondegenerate quadratic form up to scalar if
there exists a quadratic form $Q$ on $F^n$ whose polar bilinear form has trivial radical and such
that every $g \in M$ acts as a similitude of $Q$. -/
@[expose] def PreservesNondegenerateQuadraticFormUpToScalar
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  ∃ Q : QuadraticForm F (Fin n → F),
    (∀ u, (∀ v, QuadraticMap.polar ⇑Q u v = 0) → u = 0) ∧
    ∀ g ∈ M, ∃ μ : Fˣ, ∀ v, Q ((g : Matrix (Fin n) (Fin n) F) *ᵥ v) = (μ : F) * Q v

/-- Unfolding characterization of `PreservesNondegenerateQuadraticFormUpToScalar`. -/
@[grind =] theorem preservesNondegenerateQuadraticFormUpToScalar_iff
    {M : Subgroup (SpecialLinearGroup (Fin n) F)} :
    PreservesNondegenerateQuadraticFormUpToScalar M ↔
      ∃ Q : QuadraticForm F (Fin n → F),
        (∀ u, (∀ v, QuadraticMap.polar ⇑Q u v = 0) → u = 0) ∧
        ∀ g ∈ M, ∃ μ : Fˣ, ∀ v, Q ((g : Matrix (Fin n) (Fin n) F) *ᵥ v) = (μ : F) * Q v :=
  Iff.rfl

/-- A subgroup $M \le \mathrm{SL}_n(F)$ preserves a nondegenerate $\sigma$-Hermitian form up to
scalar if there exists an involutive field automorphism $\sigma \in \mathrm{Aut}(F)$ and an
invertible $\sigma$-Hermitian matrix $H \in \mathrm{GL}_n(F)$ such that every $g \in M$ satisfies
$(g^\top)^\sigma H g = \mu H$ for some $\sigma$-fixed unit $\mu \in F^\times$. -/
@[expose] def PreservesNondegenerateHermitianFormUpToScalar
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  ∃ (σ : RingAut F) (H : GL (Fin n) F),
    σ ≠ 1 ∧ σ * σ = 1 ∧ (H.valᵀ).map σ.toRingHom = H.val ∧
    ∀ g ∈ M, ∃ μ : Fˣ, σ (μ : F) = (μ : F) ∧
      ((g : Matrix (Fin n) (Fin n) F)ᵀ).map σ.toRingHom * H.val *
        (g : Matrix (Fin n) (Fin n) F) = (μ : F) • H.val

/-- Unfolding characterization of `PreservesNondegenerateHermitianFormUpToScalar`. -/
@[grind =] theorem preservesNondegenerateHermitianFormUpToScalar_iff
    {M : Subgroup (SpecialLinearGroup (Fin n) F)} :
    PreservesNondegenerateHermitianFormUpToScalar M ↔
      ∃ (σ : RingAut F) (H : GL (Fin n) F),
        σ ≠ 1 ∧ σ * σ = 1 ∧ (H.valᵀ).map σ.toRingHom = H.val ∧
        ∀ g ∈ M, ∃ μ : Fˣ, σ (μ : F) = (μ : F) ∧
          ((g : Matrix (Fin n) (Fin n) F)ᵀ).map σ.toRingHom * H.val *
            (g : Matrix (Fin n) (Fin n) F) = (μ : F) • H.val :=
  Iff.rfl

end GeometricPredicates

section Dim9And10Classifications

/-- Bray–Holt–Roney-Dougal (2013, Tables 8.54–8.55) maximal subgroup classification predicate for
$\mathrm{SL}_9(F)$ over a finite field $F$ of order $q = |F|$, recording the geometric classes
$\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3, \mathcal{C}_5, \mathcal{C}_6, \mathcal{C}_7,
\mathcal{C}_8$ and residual class $\mathcal{S}$ together with their order constraints and
geometric stabilizers. -/
@[expose] def IsBHRDMaximalSubgroup9 {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin 9) F)) : Prop :=
  let q := Fintype.card F
  -- C₁ (P₁, P₈): stabilizer of a 1-dimensional subspace or hyperplane
  ((StabilizesSubspaceOfDim M 1 ∨ StabilizesSubspaceOfDim M 8) ∧
    Nat.card M = q ^ 36 * (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) *
      (q ^ 5 - 1) * (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1)) ∨
  -- C₁ (P_k, 2 ≤ k ≤ 7, up to duality k ∈ {2, 3, 4})
  (∃ k ∈ ({2, 3, 4} : Finset ℕ),
    Nat.card M = q ^ 36 * (q - 1) * (∏ i ∈ Finset.Icc 2 k, (q ^ i - 1)) *
      (∏ j ∈ Finset.Icc 2 (9 - k), (q ^ j - 1))) ∨
  -- C₂: imprimitive stabilizers (9 = 9·1 or 9 = 3·3)
  (Nat.card M ∣ Nat.factorial 9 * (q - 1) ^ 8 ∨
    Nat.card M ∣ 6 * (q - 1) ^ 2 * (q ^ 3 * (q ^ 2 - 1) * (q ^ 3 - 1)) ^ 3) ∨
  -- C₃: field extension ΓL₃(q³) ∩ SL₉(q)
  (Nat.card M ∣ 3 * (q ^ 2 + q + 1) * q ^ 9 * (q ^ 6 - 1) * (q ^ 9 - 1)) ∨
  -- C₅: prime-index subfield SL₉(q₀).gcd(9, (q-1)/(q₀-1))
  (∃ q₀ r : ℕ, r.Prime ∧ q = q₀ ^ r ∧
    Nat.card M ∣ q₀ ^ 36 * (∏ i ∈ Finset.Icc 2 9, (q₀ ^ i - 1)) *
      Nat.gcd 9 ((q - 1) / (q₀ - 1))) ∨
  -- C₆: extraspecial normalizer 3₊^{1+4} : Sp₄(3)
  (Nat.card M ∣ 2 ^ 7 * 3 ^ 10 * 5) ∨
  -- C₇: tensor-induced stabilizer V₃ ⊗ V₃
  (Nat.card M ∣ 2 * q ^ 6 * (q - 1) ^ 2 * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2) ∨
  -- C₈ (orthogonal, q odd): gcd(9, q-1) × SO₉(q) preserving a nondegenerate quadratic form
  (Odd q ∧ PreservesNondegenerateQuadraticFormUpToScalar M ∧
    Nat.card M ∣ Nat.gcd 9 (q - 1) * q ^ 16 * (q ^ 2 - 1) * (q ^ 4 - 1) *
      (q ^ 6 - 1) * (q ^ 8 - 1)) ∨
  -- C₈ (unitary, q = q₀²): gcd(9, q₀-1) × SU₉(q₀)
  (∃ q₀ : ℕ, q = q₀ ^ 2 ∧
    Nat.card M ∣ Nat.gcd 9 (q₀ - 1) * q₀ ^ 36 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) *
      (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) * (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) *
      (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1)) ∨
  -- Class S (Table 8.55): defining-characteristic SL₃(q²)/SL₃(q)/SU₃(q)/SL₂, 3.J₃ (q=4),
  -- L₂(19), L₂(17), or cross-characteristic/alternating/sporadic groups with all primes ≤ 13
  (Nat.card M ∣ 36 * q ^ 6 * (q ^ 4 - 1) * (q ^ 6 - 1) ∨
    (q = 4 ∧ Nat.card M ∣ 2 ^ 8 * 3 ^ 6 * 5 * 17 * 19) ∨
    Nat.card M ∣ Nat.gcd 9 (q - 1) * 2 * 3420 ∨
    Nat.card M ∣ Nat.gcd 9 (q - 1) * 2 * 2448 ∨
    (∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ≤ 13))

/-- Unfolding characterization of `IsBHRDMaximalSubgroup9`. -/
@[grind =] theorem isBHRDMaximalSubgroup9_iff {F : Type*} [Field F] [Fintype F]
    {M : Subgroup (SpecialLinearGroup (Fin 9) F)} :
    IsBHRDMaximalSubgroup9 M ↔
      let q := Fintype.card F
      ((StabilizesSubspaceOfDim M 1 ∨ StabilizesSubspaceOfDim M 8) ∧
        Nat.card M = q ^ 36 * (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) *
          (q ^ 5 - 1) * (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1)) ∨
      (∃ k ∈ ({2, 3, 4} : Finset ℕ),
        Nat.card M = q ^ 36 * (q - 1) * (∏ i ∈ Finset.Icc 2 k, (q ^ i - 1)) *
          (∏ j ∈ Finset.Icc 2 (9 - k), (q ^ j - 1))) ∨
      (Nat.card M ∣ Nat.factorial 9 * (q - 1) ^ 8 ∨
        Nat.card M ∣ 6 * (q - 1) ^ 2 * (q ^ 3 * (q ^ 2 - 1) * (q ^ 3 - 1)) ^ 3) ∨
      (Nat.card M ∣ 3 * (q ^ 2 + q + 1) * q ^ 9 * (q ^ 6 - 1) * (q ^ 9 - 1)) ∨
      (∃ q₀ r : ℕ, r.Prime ∧ q = q₀ ^ r ∧
        Nat.card M ∣ q₀ ^ 36 * (∏ i ∈ Finset.Icc 2 9, (q₀ ^ i - 1)) *
          Nat.gcd 9 ((q - 1) / (q₀ - 1))) ∨
      (Nat.card M ∣ 2 ^ 7 * 3 ^ 10 * 5) ∨
      (Nat.card M ∣ 2 * q ^ 6 * (q - 1) ^ 2 * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2) ∨
      (Odd q ∧ PreservesNondegenerateQuadraticFormUpToScalar M ∧
        Nat.card M ∣ Nat.gcd 9 (q - 1) * q ^ 16 * (q ^ 2 - 1) * (q ^ 4 - 1) *
          (q ^ 6 - 1) * (q ^ 8 - 1)) ∨
      (∃ q₀ : ℕ, q = q₀ ^ 2 ∧
        Nat.card M ∣ Nat.gcd 9 (q₀ - 1) * q₀ ^ 36 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) *
          (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) * (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) *
          (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1)) ∨
      (Nat.card M ∣ 36 * q ^ 6 * (q ^ 4 - 1) * (q ^ 6 - 1) ∨
        (q = 4 ∧ Nat.card M ∣ 2 ^ 8 * 3 ^ 6 * 5 * 17 * 19) ∨
        Nat.card M ∣ Nat.gcd 9 (q - 1) * 2 * 3420 ∨
        Nat.card M ∣ Nat.gcd 9 (q - 1) * 2 * 2448 ∨
        (∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ≤ 13)) :=
  Iff.rfl

/-- Bray–Holt–Roney-Dougal (2013, Tables 8.62–8.63) maximal subgroup classification predicate for
$\mathrm{SL}_{10}(F)$ over a finite field $F$ of order $q = |F|$, recording the geometric classes
$\mathcal{C}_1, \mathcal{C}_2, \mathcal{C}_3, \mathcal{C}_4, \mathcal{C}_5, \mathcal{C}_8$ and
residual class $\mathcal{S}$ together with their order constraints and geometric stabilizers. -/
@[expose] def IsBHRDMaximalSubgroup10 {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin 10) F)) : Prop :=
  let q := Fintype.card F
  -- C₁ (P₁, P₉): stabilizer of a 1-dimensional subspace or hyperplane
  ((StabilizesSubspaceOfDim M 1 ∨ StabilizesSubspaceOfDim M 9) ∧
    Nat.card M = q ^ 45 * (q - 1) * (∏ i ∈ Finset.Icc 2 9, (q ^ i - 1))) ∨
  -- C₁ (P_k, 2 ≤ k ≤ 8, up to duality k ∈ {2, 3, 4, 5})
  (∃ k ∈ ({2, 3, 4, 5} : Finset ℕ),
    Nat.card M = q ^ 45 * (q - 1) * (∏ i ∈ Finset.Icc 2 k, (q ^ i - 1)) *
      (∏ j ∈ Finset.Icc 2 (10 - k), (q ^ j - 1))) ∨
  -- C₂: imprimitive stabilizers (10 = 10·1, 5·2, 2·5)
  (Nat.card M ∣ Nat.factorial 10 * (q - 1) ^ 9 ∨
    Nat.card M ∣ Nat.factorial 5 * (q - 1) ^ 4 * (q * (q ^ 2 - 1)) ^ 5 ∨
    Nat.card M ∣ 2 * (q - 1) *
      (q ^ 10 * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1)) ^ 2) ∨
  -- C₃: field extensions (10 = 2·5 or 10 = 5·2)
  (Nat.card M ∣ 2 * (q + 1) * q ^ 20 * (q ^ 4 - 1) * (q ^ 6 - 1) *
      (q ^ 8 - 1) * (q ^ 10 - 1) ∨
    Nat.card M ∣ 5 * ((q ^ 5 - 1) / (q - 1)) * q ^ 5 * (q ^ 10 - 1)) ∨
  -- C₄: tensor product V₂ ⊗ V₅
  (Nat.card M ∣ q ^ 11 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1)) ∨
  -- C₅: prime-index subfield SL₁₀(q₀).gcd(10, (q-1)/(q₀-1))
  (∃ q₀ r : ℕ, r.Prime ∧ q = q₀ ^ r ∧
    Nat.card M ∣ q₀ ^ 45 * (∏ i ∈ Finset.Icc 2 10, (q₀ ^ i - 1)) *
      Nat.gcd 10 ((q - 1) / (q₀ - 1))) ∨
  -- C₈ (symplectic): Sp₁₀(q) similitudes
  (Nat.card M ∣ Nat.gcd 10 (q - 1) * q ^ 25 * (q ^ 2 - 1) * (q ^ 4 - 1) *
      (q ^ 6 - 1) * (q ^ 8 - 1) * (q ^ 10 - 1)) ∨
  -- C₈ (orthogonal): SO₁₀^±(q) similitudes
  (Nat.card M ∣ 20 * q ^ 20 * (q ^ 5 - 1) * (q ^ 2 - 1) * (q ^ 4 - 1) *
      (q ^ 6 - 1) * (q ^ 8 - 1) ∨
    Nat.card M ∣ 20 * q ^ 20 * (q ^ 5 + 1) * (q ^ 2 - 1) * (q ^ 4 - 1) *
      (q ^ 6 - 1) * (q ^ 8 - 1)) ∨
  -- C₈ (unitary, q = q₀²): gcd(10, q₀-1) × SU₁₀(q₀) preserving a nondegenerate Hermitian form
  (∃ q₀ : ℕ, q = q₀ ^ 2 ∧ PreservesNondegenerateHermitianFormUpToScalar M ∧
    Nat.card M ∣ Nat.gcd 10 (q₀ - 1) * q₀ ^ 45 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) *
      (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) * (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) *
      (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) * (q₀ ^ 10 - 1)) ∨
  -- Class S (Table 8.63): defining-characteristic SL₅/SL₄/SL₃, L₂(19), or groups with primes ≤ 17
  (Nat.card M ∣ 20 * q ^ 10 * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) ∨
    Nat.card M ∣ 20 * 3420 ∨
    (∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ≤ 17))

/-- Unfolding characterization of `IsBHRDMaximalSubgroup10`. -/
@[grind =] theorem isBHRDMaximalSubgroup10_iff {F : Type*} [Field F] [Fintype F]
    {M : Subgroup (SpecialLinearGroup (Fin 10) F)} :
    IsBHRDMaximalSubgroup10 M ↔
      let q := Fintype.card F
      ((StabilizesSubspaceOfDim M 1 ∨ StabilizesSubspaceOfDim M 9) ∧
        Nat.card M = q ^ 45 * (q - 1) * (∏ i ∈ Finset.Icc 2 9, (q ^ i - 1))) ∨
      (∃ k ∈ ({2, 3, 4, 5} : Finset ℕ),
        Nat.card M = q ^ 45 * (q - 1) * (∏ i ∈ Finset.Icc 2 k, (q ^ i - 1)) *
          (∏ j ∈ Finset.Icc 2 (10 - k), (q ^ j - 1))) ∨
      (Nat.card M ∣ Nat.factorial 10 * (q - 1) ^ 9 ∨
        Nat.card M ∣ Nat.factorial 5 * (q - 1) ^ 4 * (q * (q ^ 2 - 1)) ^ 5 ∨
        Nat.card M ∣ 2 * (q - 1) *
          (q ^ 10 * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1)) ^ 2) ∨
      (Nat.card M ∣ 2 * (q + 1) * q ^ 20 * (q ^ 4 - 1) * (q ^ 6 - 1) *
          (q ^ 8 - 1) * (q ^ 10 - 1) ∨
        Nat.card M ∣ 5 * ((q ^ 5 - 1) / (q - 1)) * q ^ 5 * (q ^ 10 - 1)) ∨
      (Nat.card M ∣ q ^ 11 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1)) ∨
      (∃ q₀ r : ℕ, r.Prime ∧ q = q₀ ^ r ∧
        Nat.card M ∣ q₀ ^ 45 * (∏ i ∈ Finset.Icc 2 10, (q₀ ^ i - 1)) *
          Nat.gcd 10 ((q - 1) / (q₀ - 1))) ∨
      (Nat.card M ∣ Nat.gcd 10 (q - 1) * q ^ 25 * (q ^ 2 - 1) * (q ^ 4 - 1) *
          (q ^ 6 - 1) * (q ^ 8 - 1) * (q ^ 10 - 1)) ∨
      (Nat.card M ∣ 20 * q ^ 20 * (q ^ 5 - 1) * (q ^ 2 - 1) * (q ^ 4 - 1) *
          (q ^ 6 - 1) * (q ^ 8 - 1) ∨
        Nat.card M ∣ 20 * q ^ 20 * (q ^ 5 + 1) * (q ^ 2 - 1) * (q ^ 4 - 1) *
          (q ^ 6 - 1) * (q ^ 8 - 1)) ∨
      (∃ q₀ : ℕ, q = q₀ ^ 2 ∧ PreservesNondegenerateHermitianFormUpToScalar M ∧
        Nat.card M ∣ Nat.gcd 10 (q₀ - 1) * q₀ ^ 45 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) *
          (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) * (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) *
          (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) * (q₀ ^ 10 - 1)) ∨
      (Nat.card M ∣ 20 * q ^ 10 * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) ∨
        Nat.card M ∣ 20 * 3420 ∨
        (∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ≤ 17)) :=
  Iff.rfl

end Dim9And10Classifications

section Dim11OrderClassification

/-- Order of a Case 1 maximal subgroup $E_{q^{10}} : \mathrm{GL}_{10}(q)$ of $\mathrm{SL}_{11}(q)$:
$q^{55}\prod_{i=1}^{10}(q^i - 1)$. -/
@[expose] def maxSubgroupOrder11Case1 (q : ℕ) : ℕ :=
  q ^ 55 * (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) *
    (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1) * (q ^ 9 - 1) * (q ^ 10 - 1)

/-- Order of a Case 2 maximal subgroup
$E_{q^{18}} : (\mathrm{SL}_9(q) \times \mathrm{SL}_2(q)) : (q - 1)$ of $\mathrm{SL}_{11}(q)$:
$q^{55}(q - 1)(q^2 - 1)^2\prod_{i=3}^9(q^i - 1)$. -/
@[expose] def maxSubgroupOrder11Case2 (q : ℕ) : ℕ :=
  q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) *
    (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1) * (q ^ 9 - 1)

/-- Order of a Case 3 maximal subgroup
$E_{q^{24}} : (\mathrm{SL}_8(q) \times \mathrm{SL}_3(q)) : (q - 1)$ of $\mathrm{SL}_{11}(q)$:
$q^{55}(q - 1)(q^2 - 1)^2(q^3 - 1)^2\prod_{i=4}^8(q^i - 1)$. -/
@[expose] def maxSubgroupOrder11Case3 (q : ℕ) : ℕ :=
  q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2 * (q ^ 4 - 1) * (q ^ 5 - 1) *
    (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1)

/-- Order of a Case 4 maximal subgroup
$E_{q^{28}} : (\mathrm{SL}_7(q) \times \mathrm{SL}_4(q)) : (q - 1)$ of $\mathrm{SL}_{11}(q)$:
$q^{55}(q - 1)(q^2 - 1)^2(q^3 - 1)^2(q^4 - 1)^2(q^5 - 1)(q^6 - 1)(q^7 - 1)$. -/
@[expose] def maxSubgroupOrder11Case4 (q : ℕ) : ℕ :=
  q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2 * (q ^ 4 - 1) ^ 2 *
    (q ^ 5 - 1) * (q ^ 6 - 1) * (q ^ 7 - 1)

/-- Order of a Case 5 maximal subgroup
$E_{q^{30}} : (\mathrm{SL}_6(q) \times \mathrm{SL}_5(q)) : (q - 1)$ of $\mathrm{SL}_{11}(q)$:
$q^{55}(q - 1)(q^2 - 1)^2(q^3 - 1)^2(q^4 - 1)^2(q^5 - 1)^2(q^6 - 1)$. -/
@[expose] def maxSubgroupOrder11Case5 (q : ℕ) : ℕ :=
  q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2 * (q ^ 4 - 1) ^ 2 *
    (q ^ 5 - 1) ^ 2 * (q ^ 6 - 1)

/-- Order of a Case 6 maximal subgroup $(q - 1)^{10} : S_{11}$ of $\mathrm{SL}_{11}(q)$
($q \ge 5$): $2^8 \cdot 3^4 \cdot 5^2 \cdot 7 \cdot 11 \cdot (q - 1)^{10}$. -/
@[expose] def maxSubgroupOrder11Case6 (q : ℕ) : ℕ :=
  2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 * 11 * (q - 1) ^ 10

/-- Order of a Case 7 maximal subgroup $\frac{q^{11} - 1}{q - 1} : 11$ of $\mathrm{SL}_{11}(q)$:
$11 \cdot \frac{q^{11} - 1}{q - 1}$. -/
@[expose] def maxSubgroupOrder11Case7 (q : ℕ) : ℕ :=
  11 * ((q ^ 11 - 1) / (q - 1))

/-- Order of a Case 8 subfield maximal subgroup
$\mathrm{SL}_{11}(q_0) . \gcd(11, \frac{q_0^r - 1}{q_0 - 1})$ of $\mathrm{SL}_{11}(q_0^r)$
($r$ prime):
$q_0^{55}\prod_{i=2}^{11}(q_0^i - 1) \cdot \gcd(11, \frac{q_0^r - 1}{q_0 - 1})$. -/
@[expose] def maxSubgroupOrder11Case8 (q₀ r : ℕ) : ℕ :=
  q₀ ^ 55 * (q₀ ^ 2 - 1) * (q₀ ^ 3 - 1) * (q₀ ^ 4 - 1) * (q₀ ^ 5 - 1) *
    (q₀ ^ 6 - 1) * (q₀ ^ 7 - 1) * (q₀ ^ 8 - 1) * (q₀ ^ 9 - 1) * (q₀ ^ 10 - 1) *
    (q₀ ^ 11 - 1) * Nat.gcd 11 ((q₀ ^ r - 1) / (q₀ - 1))

/-- Order of a Case 9 extraspecial normalizer maximal subgroup $11_+^{1+2} : \mathrm{Sp}_2(11)$
of $\mathrm{SL}_{11}(q)$: $2^3 \cdot 3 \cdot 5 \cdot 11^4$. -/
@[expose] def maxSubgroupOrder11Case9 : ℕ :=
  2 ^ 3 * 3 * 5 * 11 ^ 4

/-- Order of a Case 10 orthogonal maximal subgroup $d \times \mathrm{SO}_{11}(q)$ of
$\mathrm{SL}_{11}(q)$ ($q$ odd):
$d \cdot q^{25}(q^2 - 1)(q^4 - 1)(q^6 - 1)(q^8 - 1)(q^{10} - 1)$, where $d = \gcd(11, q - 1)$. -/
@[expose] def maxSubgroupOrder11Case10 (q : ℕ) : ℕ :=
  Nat.gcd 11 (q - 1) * q ^ 25 * (q ^ 2 - 1) * (q ^ 4 - 1) * (q ^ 6 - 1) *
    (q ^ 8 - 1) * (q ^ 10 - 1)

/-- Order of a Case 11 unitary maximal subgroup $\gcd(11, q_0 - 1) \times \mathrm{SU}_{11}(q_0)$
of $\mathrm{SL}_{11}(q_0^2)$:
$q_0^{55}(q_0^2 - 1)(q_0^3 + 1)(q_0^4 - 1)(q_0^5 + 1)(q_0^6 - 1)(q_0^7 + 1)(q_0^8 - 1)
(q_0^9 + 1)(q_0^{10} - 1)(q_0^{11} + 1)\gcd(11, q_0 - 1)$. -/
@[expose] def maxSubgroupOrder11Case11 (q₀ : ℕ) : ℕ :=
  q₀ ^ 55 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) * (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) *
    (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) * (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) * (q₀ ^ 10 - 1) *
    (q₀ ^ 11 + 1) * Nat.gcd 11 (q₀ - 1)

/-- Order of a Case 12 maximal subgroup $d \times L_2(23)$ of $\mathrm{SL}_{11}(q)$
($q = p \neq 2$): $2^3 \cdot 3 \cdot 11 \cdot 23 \cdot d$, where $d = \gcd(11, q - 1)$. -/
@[expose] def maxSubgroupOrder11Case12 (q : ℕ) : ℕ :=
  2 ^ 3 * 3 * 11 * 23 * Nat.gcd 11 (q - 1)

/-- Order of a Case 13 maximal subgroup $d \times U_5(2)$ of $\mathrm{SL}_{11}(q)$
($q = p \equiv 1 \pmod 3$): $2^{10} \cdot 3^5 \cdot 5 \cdot 11 \cdot d$, where
$d = \gcd(11, q - 1)$. -/
@[expose] def maxSubgroupOrder11Case13 (q : ℕ) : ℕ :=
  2 ^ 10 * 3 ^ 5 * 5 * 11 * Nat.gcd 11 (q - 1)

/-- Order of a Case 14 maximal subgroup $M_{24}$ of $\mathrm{SL}_{11}(2)$:
$2^{10} \cdot 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 23$. -/
@[expose] def maxSubgroupOrder11Case14 : ℕ :=
  2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23

lemma maxSubgroupOrder11Case1_def (q : ℕ) :
    maxSubgroupOrder11Case1 q =
      q ^ 55 * (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) *
        (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1) * (q ^ 9 - 1) * (q ^ 10 - 1) := rfl

lemma maxSubgroupOrder11Case2_def (q : ℕ) :
    maxSubgroupOrder11Case2 q =
      q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) *
        (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1) * (q ^ 9 - 1) := rfl

lemma maxSubgroupOrder11Case3_def (q : ℕ) :
    maxSubgroupOrder11Case3 q =
      q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2 * (q ^ 4 - 1) * (q ^ 5 - 1) *
        (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1) := rfl

lemma maxSubgroupOrder11Case4_def (q : ℕ) :
    maxSubgroupOrder11Case4 q =
      q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2 * (q ^ 4 - 1) ^ 2 *
        (q ^ 5 - 1) * (q ^ 6 - 1) * (q ^ 7 - 1) := rfl

lemma maxSubgroupOrder11Case5_def (q : ℕ) :
    maxSubgroupOrder11Case5 q =
      q ^ 55 * (q - 1) * (q ^ 2 - 1) ^ 2 * (q ^ 3 - 1) ^ 2 * (q ^ 4 - 1) ^ 2 *
        (q ^ 5 - 1) ^ 2 * (q ^ 6 - 1) := rfl

lemma maxSubgroupOrder11Case6_def (q : ℕ) :
    maxSubgroupOrder11Case6 q = 2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7 * 11 * (q - 1) ^ 10 := rfl

lemma maxSubgroupOrder11Case7_def (q : ℕ) :
    maxSubgroupOrder11Case7 q = 11 * ((q ^ 11 - 1) / (q - 1)) := rfl

lemma maxSubgroupOrder11Case8_def (q₀ r : ℕ) :
    maxSubgroupOrder11Case8 q₀ r =
      q₀ ^ 55 * (q₀ ^ 2 - 1) * (q₀ ^ 3 - 1) * (q₀ ^ 4 - 1) * (q₀ ^ 5 - 1) *
        (q₀ ^ 6 - 1) * (q₀ ^ 7 - 1) * (q₀ ^ 8 - 1) * (q₀ ^ 9 - 1) * (q₀ ^ 10 - 1) *
        (q₀ ^ 11 - 1) * Nat.gcd 11 ((q₀ ^ r - 1) / (q₀ - 1)) := rfl

lemma maxSubgroupOrder11Case9_def : maxSubgroupOrder11Case9 = 2 ^ 3 * 3 * 5 * 11 ^ 4 := rfl

lemma maxSubgroupOrder11Case10_def (q : ℕ) :
    maxSubgroupOrder11Case10 q =
      Nat.gcd 11 (q - 1) * q ^ 25 * (q ^ 2 - 1) * (q ^ 4 - 1) * (q ^ 6 - 1) *
        (q ^ 8 - 1) * (q ^ 10 - 1) := rfl

lemma maxSubgroupOrder11Case11_def (q₀ : ℕ) :
    maxSubgroupOrder11Case11 q₀ =
      q₀ ^ 55 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) * (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) *
        (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) * (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) * (q₀ ^ 10 - 1) *
        (q₀ ^ 11 + 1) * Nat.gcd 11 (q₀ - 1) := rfl

lemma maxSubgroupOrder11Case12_def (q : ℕ) :
    maxSubgroupOrder11Case12 q = 2 ^ 3 * 3 * 11 * 23 * Nat.gcd 11 (q - 1) := rfl

lemma maxSubgroupOrder11Case13_def (q : ℕ) :
    maxSubgroupOrder11Case13 q = 2 ^ 10 * 3 ^ 5 * 5 * 11 * Nat.gcd 11 (q - 1) := rfl

lemma maxSubgroupOrder11Case14_def :
    maxSubgroupOrder11Case14 = 2 ^ 10 * 3 ^ 3 * 5 * 7 * 11 * 23 := rfl

/-- Predicate stating that $N$ is one of the 14 maximal subgroup orders of $\mathrm{SL}_{11}(q)$
in Bray–Holt–Roney-Dougal (2013, Tables 8.70–8.71), subject to the corresponding arithmetic
conditions on $q$. -/
inductive IsMaximalSubgroupOrder11 (q : ℕ) : ℕ → Prop
  | case1 : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case1 q)
  | case2 : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case2 q)
  | case3 : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case3 q)
  | case4 : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case4 q)
  | case5 : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case5 q)
  | case6 (hq : 5 ≤ q) : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case6 q)
  | case7 : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case7 q)
  | case8 (q₀ r : ℕ) (hr : r.Prime) (hq : q = q₀ ^ r) :
      IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case8 q₀ r)
  | case9 (p : ℕ) (hp : p.Prime)
      (hq : (q = p ∧ p % 11 = 1) ∨ (q = p ^ 5 ∧ p % 11 ∈ ({3, 4, 5, 9} : Finset ℕ))) :
      IsMaximalSubgroupOrder11 q maxSubgroupOrder11Case9
  | case10 (hq : Odd q) : IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case10 q)
  | case11 (q₀ : ℕ) (hq : q = q₀ ^ 2) :
      IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case11 q₀)
  | case12 (hp : q.Prime)
      (hmod : q % 23 ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ)) (hne : q ≠ 2) :
      IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case12 q)
  | case13 (hp : q.Prime) (hmod : q % 3 = 1) :
      IsMaximalSubgroupOrder11 q (maxSubgroupOrder11Case13 q)
  | case14 (hq : q = 2) : IsMaximalSubgroupOrder11 q maxSubgroupOrder11Case14

/-- Characterization of `IsMaximalSubgroupOrder11 q N` as the 14-way disjunction of maximal
subgroup order cases. -/
theorem isMaximalSubgroupOrder11_iff (q N : ℕ) :
    IsMaximalSubgroupOrder11 q N ↔
      N = maxSubgroupOrder11Case1 q ∨
      N = maxSubgroupOrder11Case2 q ∨
      N = maxSubgroupOrder11Case3 q ∨
      N = maxSubgroupOrder11Case4 q ∨
      N = maxSubgroupOrder11Case5 q ∨
      (5 ≤ q ∧ N = maxSubgroupOrder11Case6 q) ∨
      N = maxSubgroupOrder11Case7 q ∨
      (∃ q₀ r : ℕ, r.Prime ∧ q = q₀ ^ r ∧ N = maxSubgroupOrder11Case8 q₀ r) ∨
      ((∃ p : ℕ, p.Prime ∧
        ((q = p ∧ p % 11 = 1) ∨ (q = p ^ 5 ∧ p % 11 ∈ ({3, 4, 5, 9} : Finset ℕ)))) ∧
        N = maxSubgroupOrder11Case9) ∨
      (Odd q ∧ N = maxSubgroupOrder11Case10 q) ∨
      (∃ q₀ : ℕ, q = q₀ ^ 2 ∧ N = maxSubgroupOrder11Case11 q₀) ∨
      (q.Prime ∧ q % 23 ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) ∧ q ≠ 2 ∧
        N = maxSubgroupOrder11Case12 q) ∨
      (q.Prime ∧ q % 3 = 1 ∧ N = maxSubgroupOrder11Case13 q) ∨
      (q = 2 ∧ N = maxSubgroupOrder11Case14) := by
  constructor
  · rintro (_ | _ | _ | _ | _ | hq | _ | ⟨q₀, r, hr, hq⟩ | ⟨p, hp, hq⟩ | hq |
      ⟨q₀, hq⟩ | ⟨hp, hmod, hne⟩ | ⟨hp, hmod⟩ | hq)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨q₀, r, hr, hq, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨⟨p, hp, hq⟩, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hq, rfl⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨q₀, hq, rfl⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hp, hmod, hne, rfl⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨hp, hmod, rfl⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨hq, rfl⟩))))))))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨hq, rfl⟩ | rfl | ⟨q₀, r, hr, hq, rfl⟩ |
      ⟨⟨p, hp, hq⟩, rfl⟩ | ⟨hq, rfl⟩ | ⟨q₀, hq, rfl⟩ | ⟨hp, hmod, hne, rfl⟩ |
      ⟨hp, hmod, rfl⟩ | ⟨hq, rfl⟩)
    · exact .case1
    · exact .case2
    · exact .case3
    · exact .case4
    · exact .case5
    · exact .case6 hq
    · exact .case7
    · exact .case8 q₀ r hr hq
    · exact .case9 p hp hq
    · exact .case10 hq
    · exact .case11 q₀ hq
    · exact .case12 hp hmod hne
    · exact .case13 hp hmod
    · exact .case14 hq

end Dim11OrderClassification

section StandardLeanAxiomsBaseCaseAndSharpness

/-- The stabilizer in $\mathrm{SL}_{m+1}(F)$ of the first standard coordinate line $F e_0$,
consisting of matrices whose first column vanishes below entry $0$. -/
@[expose] def coordLineStab (m : ℕ) (F : Type*) [CommRing F] :
    Subgroup (SpecialLinearGroup (Fin (m + 1)) F) where
  carrier := {g | ∀ i : Fin m, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ 0 = 0}
  mul_mem' {a b} ha hb i := by
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ]
    have hsum : ∑ j : Fin m, a.val i.succ j.succ * b.val j.succ 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hb j]
    simp [ha i, hsum]
  one_mem' i := by simp [Fin.succ_ne_zero]
  inv_mem' {a} ha := by
    intro i
    have hcol : ∀ j : Fin m, ((a⁻¹ : SpecialLinearGroup (Fin (m + 1)) F).val *
        (a : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) j.succ 0 = 0 := fun j ↦ by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
        Matrix.one_apply_ne (Fin.succ_ne_zero j)]
    have hdet : a.val 0 0 * (a.val.submatrix Fin.succ Fin.succ).det = 1 := by
      have hd := a.prop
      rw [Matrix.det_succ_column_zero] at hd
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at hd
      have hsum : ∑ j : Fin m, (-1 : F) ^ (j.succ : ℕ) * a.val j.succ 0 *
          (a.val.submatrix j.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [ha j]
      rw [hsum, add_zero] at hd
      exact hd
    have ha0_unit : IsUnit (a.val 0 0) := isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    have hi := hcol i
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at hi
    have hsum2 : ∑ j : Fin m, (a⁻¹ : SpecialLinearGroup (Fin (m + 1)) F).val i.succ j.succ *
        a.val j.succ 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [ha j]
    rw [hsum2, add_zero] at hi
    exact ha0_unit.mul_left_eq_zero.mp hi

/-- Membership characterization for `coordLineStab`. -/
@[grind =] theorem mem_coordLineStab_iff {m : ℕ} {F : Type*} [CommRing F]
    {g : SpecialLinearGroup (Fin (m + 1)) F} :
    g ∈ coordLineStab m F ↔
      ∀ i : Fin m, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.succ 0 = 0 :=
  Iff.rfl

/-- `coordLineStab m F` stabilizes the $1$-dimensional coordinate line $F e_0$. -/
theorem stabilizesSubspaceOfDim_one_coordLineStab {m : ℕ} {F : Type*} [Field F] :
    StabilizesSubspaceOfDim (coordLineStab m F) 1 := by
  let e₀ : Fin (m + 1) → F := Pi.single (0 : Fin (m + 1)) (1 : F)
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (0 : Fin (m + 1))
    simp [e₀] at h0
  refine ⟨Submodule.span F {e₀}, finrank_span_singleton (K := F) he₀, fun g hg w hw ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rw [Submodule.mem_span_singleton]
  refine ⟨c * g.val 0 0, ?_⟩
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [e₀, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  · intro j
    simp [e₀, Matrix.mulVec, dotProduct, Pi.single_apply, hg j]

private def coordLineStabEquiv {m : ℕ} (F : Type*) [Field F] :
    coordLineStab m F ≃ (Fin m → F) × GL (Fin m) F where
  toFun g :=
    let A : Matrix (Fin m) (Fin m) F := g.1.val.submatrix Fin.succ Fin.succ
    have hdet : g.1.val 0 0 * A.det = 1 := by
      have hd := g.1.prop
      rw [Matrix.det_succ_column_zero] at hd
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at hd
      have hsum : ∑ j : Fin m, (-1 : F) ^ (j.succ : ℕ) * g.1.val j.succ 0 *
          (g.1.val.submatrix j.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [g.2 j]
      rw [hsum, add_zero] at hd
      exact hd
    (fun j ↦ g.1.val 0 j.succ, Matrix.GeneralLinearGroup.mkOfDetNeZero A
      (fun h0 ↦ by simp [h0] at hdet))
  invFun p :=
    let v := p.1
    let A := p.2.val
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun i j ↦
      Fin.cases (Fin.cases A.det⁻¹ v j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i
    have hdet : M.det = 1 := by
      rw [Matrix.det_succ_column_zero]
      simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have hsum : ∑ j : Fin m, (-1 : F) ^ (j.succ : ℕ) * M j.succ 0 *
          (M.submatrix j.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [M]
      rw [hsum, add_zero]
      have hsub : M.submatrix Fin.succ Fin.succ = A := by ext i j; simp [M]
      rw [hsub]
      change A.det⁻¹ * A.det = 1
      exact inv_mul_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero p.2)
    ⟨⟨M, hdet⟩, fun _ ↦ by simp [M]⟩
  left_inv g := by
    ext i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · have hdet : g.1.val 0 0 * (g.1.val.submatrix Fin.succ Fin.succ).det = 1 := by
          have hd := g.1.prop
          rw [Matrix.det_succ_column_zero] at hd
          simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at hd
          have hsum : ∑ k : Fin m, (-1 : F) ^ (k.succ : ℕ) * g.1.val k.succ 0 *
              (g.1.val.submatrix k.succ.succAbove Fin.succ).det = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [g.2 k]
          rw [hsum, add_zero] at hd
          exact hd
        change (g.1.val.submatrix Fin.succ Fin.succ).det⁻¹ = g.1.val 0 0
        exact (eq_inv_of_mul_eq_one_left hdet).symm
      · intro j'; rfl
    · intro i'
      refine Fin.cases ?_ ?_ j
      · exact (g.2 i').symm
      · intro j'; rfl
  right_inv p := by
    ext i j
    · rfl
    · rfl

/-- Exact cardinality of `coordLineStab m F` over a finite field $F$:
$|P_1| = |F|^m \cdot |\mathrm{GL}_m(F)|$. -/
theorem natCard_coordLineStab (m : ℕ) (F : Type*) [Field F] [Fintype F] :
    Nat.card (coordLineStab m F) =
      Fintype.card F ^ m * ∏ i : Fin m, (Fintype.card F ^ m - Fintype.card F ^ (i : ℕ)) := by
  classical
  rw [Nat.card_congr (coordLineStabEquiv F), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := F), Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
    Matrix.card_GL_field]

private lemma prod_sub_pow_eq (m q : ℕ) :
    ∏ i : Fin m, (q ^ m - q ^ (i : ℕ)) =
      q ^ (m * (m - 1) / 2) * ∏ j ∈ Finset.range m, (q ^ (j + 1) - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Finset.prod_range_succ]
    simp only [Fin.val_zero, pow_zero]
    have hfact : ∀ i : Fin k, q ^ (k + 1) - q ^ (i.succ : ℕ) = q * (q ^ k - q ^ (i : ℕ)) := by
      intro i
      rw [Fin.val_succ, pow_succ, pow_succ, ← Nat.mul_sub_right_distrib, mul_comm]
    simp_rw [hfact, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ih]
    have hexp : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      cases k with
      | zero => simp
      | succ r =>
        have h1 : (r + 1) * r + 2 * (r + 1) = (r + 2) * (r + 1) := by ring
        have h2 : (r + 1) + (r + 1) * r / 2 = ((r + 1) * r + 2 * (r + 1)) / 2 := by
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; omega
        simpa [Nat.add_sub_cancel] using h2.trans (congr_arg (· / 2) h1)
    rw [show (k + 1) - 1 = k by omega, ← hexp, pow_add]
    ring

/-- Closed-form cardinality of `coordLineStab m F` for $m = 8$ ($\mathrm{SL}_9(F)$). -/
theorem natCard_coordLineStab_eight (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    Nat.card (coordLineStab 8 F) =
      q ^ 36 * (q - 1) * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) *
        (q ^ 5 - 1) * (q ^ 6 - 1) * (q ^ 7 - 1) * (q ^ 8 - 1) := by
  rw [natCard_coordLineStab, prod_sub_pow_eq]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.reduceAdd,
    pow_one]
  ring

/-- Closed-form cardinality of `coordLineStab m F` for $m = 9$ ($\mathrm{SL}_{10}(F)$). -/
theorem natCard_coordLineStab_nine (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    Nat.card (coordLineStab 9 F) =
      q ^ 45 * (q - 1) * (∏ i ∈ Finset.Icc 2 9, (q ^ i - 1)) := by
  dsimp only
  rw [natCard_coordLineStab, prod_sub_pow_eq]
  have hIcc : ∏ i ∈ Finset.Icc 2 9, (Fintype.card F ^ i - 1) =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 4 - 1) *
      (Fintype.card F ^ 5 - 1) * (Fintype.card F ^ 6 - 1) * (Fintype.card F ^ 7 - 1) *
      (Fintype.card F ^ 8 - 1) * (Fintype.card F ^ 9 - 1) := by
    rw [show (Finset.Icc 2 9 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8, 9} by decide]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    ring
  rw [hIcc]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.reduceAdd,
    pow_one]
  ring

/-- Closed-form cardinality of `coordLineStab m F` for $m = 10$ ($\mathrm{SL}_{11}(F)$). -/
theorem natCard_coordLineStab_ten (F : Type*) [Field F] [Fintype F] :
    Nat.card (coordLineStab 10 F) = maxSubgroupOrder11Case1 (Fintype.card F) := by
  rw [natCard_coordLineStab, prod_sub_pow_eq, maxSubgroupOrder11Case1]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, Nat.reduceAdd,
    pow_one]
  ring

private lemma exists_basis_zero_one {m : ℕ} {F : Type*} [Field F] (hm : 2 ≤ m)
    {u : Fin (m + 1) → F} (hu : ∃ i : Fin m, u i.succ ≠ 0) :
    ∃ b : Module.Basis (Fin (m + 1)) F (Fin (m + 1) → F),
      b 0 = Pi.single (0 : Fin (m + 1)) (1 : F) ∧ b ⟨1, by omega⟩ = u := by
  classical
  let e₀ : Fin (m + 1) → F := Pi.single (0 : Fin (m + 1)) (1 : F)
  have hne_vec : e₀ ≠ u := fun h ↦ by
    rcases hu with ⟨i₀, hi₀⟩
    have := congr_fun h i₀.succ
    simp [e₀, Fin.succ_ne_zero] at this
    exact hi₀ this.symm
  let s : Set (Fin (m + 1) → F) := {e₀, u}
  have hs_indep : LinearIndepOn F id s := by
    rw [linearIndepOn_iff']
    intro t g hts hsum x hxt
    have hte : ∀ y ∈ t, y = e₀ ∨ y = u := fun y hy ↦ by
      have := hts hy; simpa [s] using this
    rcases hu with ⟨i₀, hi₀⟩
    have hgu : (if u ∈ t then g u else 0) * u i₀.succ = 0 := by
      have h := congr_fun hsum i₀.succ
      rw [Finset.sum_apply, Pi.zero_apply] at h
      have hterm : ∀ y ∈ t, (g y • id y) i₀.succ = if y = u then g u * u i₀.succ else 0 := by
        intro y hy
        rcases hte y hy with rfl | rfl
        · simp [hne_vec, e₀, Fin.succ_ne_zero]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h
      split_ifs at h with hut
      · simp [hut, h]
      · simp [hut]
    have hgu0 : u ∈ t → g u = 0 := fun hut ↦ by
      simp only [hut, ↓reduceIte] at hgu
      exact (mul_eq_zero.mp hgu).resolve_right hi₀
    rcases hte x hxt with rfl | rfl
    · have h0 := congr_fun hsum 0
      rw [Finset.sum_apply, Pi.zero_apply] at h0
      have hterm : ∀ y ∈ t, (g y • id y) 0 = if y = e₀ then g e₀ else 0 := by
        intro y hy
        rcases hte y hy with rfl | rfl
        · simp [e₀]
        · simp [hne_vec.symm, hgu0 hy]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      simpa [hxt] using h0
    · exact hgu0 hxt
  let bExt := Module.Basis.extend hs_indep
  have hst : s ⊆ hs_indep.extend (Set.subset_univ s) :=
    hs_indep.subset_extend (Set.subset_univ s)
  have hcard : Fintype.card (hs_indep.extend (Set.subset_univ s)) = m + 1 := by
    have h := Module.finrank_eq_card_basis bExt
    rw [Module.finrank_fin_fun] at h
    omega
  have he₀t : e₀ ∈ hs_indep.extend (Set.subset_univ s) := hst (by simp [s])
  have hut : u ∈ hs_indep.extend (Set.subset_univ s) := hst (by simp [s])
  let x₀ : hs_indep.extend (Set.subset_univ s) := ⟨e₀, he₀t⟩
  let x₁ : hs_indep.extend (Set.subset_univ s) := ⟨u, hut⟩
  have hne : x₀ ≠ x₁ := fun h ↦ hne_vec (congr_arg Subtype.val h)
  let e1 : hs_indep.extend (Set.subset_univ s) ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hcard
  let e2 : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap (e1 x₀) 0
  have hidx1_ne0 : e2 (e1 x₁) ≠ 0 := by
    intro h0
    have h1 : e1 x₁ = e1 x₀ := by
      apply e2.injective; rw [h0]; simp [e2]
    exact hne (e1.injective h1).symm
  let e3 : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap (e2 (e1 x₁)) ⟨1, by omega⟩
  have he3_0 : e3 0 = 0 := Equiv.swap_apply_of_ne_of_ne hidx1_ne0.symm (by simp [Fin.ext_iff])
  let e : Fin (m + 1) ≃ hs_indep.extend (Set.subset_univ s) := (e1.trans (e2.trans e3)).symm
  refine ⟨bExt.reindex e.symm, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    have he0 : e 0 = x₀ := by
      apply e.symm.injective
      simp [e, e2, he3_0]
    rw [he0]; exact Module.Basis.extend_apply_self hs_indep x₀
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    have he1 : e ⟨1, by omega⟩ = x₁ := by
      apply e.symm.injective
      simp [e, e3]
    rw [he1]; exact Module.Basis.extend_apply_self hs_indep x₁

private lemma exists_mem_coordLineStab_mulVec_eq {m : ℕ} {F : Type*} [Field F] (hm : 2 ≤ m)
    {u v : Fin (m + 1) → F}
    (hu : ∃ i : Fin m, u i.succ ≠ 0) (hv : ∃ i : Fin m, v i.succ ≠ 0) :
    ∃ p ∈ coordLineStab m F, (p : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ u = v := by
  classical
  let e₀ : Fin (m + 1) → F := Pi.single (0 : Fin (m + 1)) (1 : F)
  obtain ⟨bu, hbu0, hbu1⟩ := exists_basis_zero_one hm hu
  obtain ⟨bv, hbv0, hbv1⟩ := exists_basis_zero_one hm hv
  let f : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F) := bu.equiv bv (Equiv.refl _)
  have hf0 : f e₀ = e₀ := by
    calc f e₀ = f (bu 0) := by rw [hbu0]
      _ = bv 0 := by simp [f]
      _ = e₀ := hbv0
  have hf1 : f u = v := by
    calc f u = f (bu ⟨1, by omega⟩) := by rw [hbu1]
      _ = bv ⟨1, by omega⟩ := by simp [f]
      _ = v := hbv1
  let i2 : Fin (m + 1) := ⟨2, by omega⟩
  let d : F := LinearMap.det f.toLinearMap
  have hd0 : d ≠ 0 := by
    have h := (LinearEquiv.isUnit_det f bu bu).ne_zero
    rwa [LinearMap.det_toMatrix] at h
  let w : Fin (m + 1) → Fˣ := fun j ↦ if j = i2 then Units.mk0 d⁻¹ (inv_ne_zero hd0) else 1
  let scale : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F) :=
    bv.equiv (bv.unitsSMul w) (Equiv.refl _)
  have hscale_bv : ∀ j, scale (bv j) = (w j : F) • bv j := fun j ↦ by
    simp [scale, Module.Basis.unitsSMul_apply, Units.smul_def]
  let g : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F) := f.trans scale
  have hg_det : (LinearMap.toMatrix' g.toLinearMap).det = 1 := by
    rw [LinearMap.det_toMatrix', LinearEquiv.coe_trans, LinearMap.det_comp]
    have hscale_det : LinearMap.det scale.toLinearMap = d⁻¹ := by
      rw [← LinearMap.det_toMatrix bv]
      have hdiag : LinearMap.toMatrix bv bv scale.toLinearMap =
          Matrix.diagonal (fun j ↦ (w j : F)) := by
        ext i j
        rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
        change (bv.repr (scale (bv j))) i = _
        rw [hscale_bv j, map_smul, bv.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [hdiag, Matrix.det_diagonal]
      have hprod : ∏ j : Fin (m + 1), (w j : F) = d⁻¹ := by
        rw [Finset.prod_eq_single i2]
        · simp [w]
        · intro b _ hb; simp [w, hb]
        · intro h; exact absurd (Finset.mem_univ i2) h
      exact hprod
    rw [hscale_det, inv_mul_cancel₀ hd0]
  let p : SpecialLinearGroup (Fin (m + 1)) F := ⟨LinearMap.toMatrix' g.toLinearMap, hg_det⟩
  have hp_mulVec : ∀ x, p.val *ᵥ x = g x := fun x ↦ by
    change (Matrix.toLin' (LinearMap.toMatrix' g.toLinearMap)) x = g x
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hpe₀ : p.val *ᵥ e₀ = e₀ := by
    have hbv0' : bv 0 = e₀ := hbv0
    rw [hp_mulVec, LinearEquiv.trans_apply, hf0, ← hbv0', hscale_bv 0]
    have h02 : (0 : Fin (m + 1)) ≠ i2 := by simp [i2, Fin.ext_iff]
    simp [w, h02]
  have hpu : p.val *ᵥ u = v := by
    rw [hp_mulVec, LinearEquiv.trans_apply, hf1, ← hbv1, hscale_bv ⟨1, by omega⟩]
    have h12 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ i2 := by simp [i2, Fin.ext_iff]
    simp [w, h12]
  refine ⟨p, fun i ↦ ?_, hpu⟩
  have h := congr_fun hpe₀ i.succ
  simpa [e₀, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.succ_ne_zero] using h

/-- Standard Lean axioms maximality witness: for every field $F$ and $m \ge 2$ (i.e., dimension $n =
  m + 1
\ge 3$), the stabilizer `coordLineStab m F` of the first coordinate line $F e_0$ is a maximal
subgroup (`IsCoatom`) of $\mathrm{SL}_{m+1}(F)$. -/
theorem isCoatom_coordLineStab {m : ℕ} (hm : 2 ≤ m) (F : Type*) [Field F] :
    IsCoatom (coordLineStab m F) := by
  refine ⟨fun htop ↦ ?_, fun K hlt ↦ ?_⟩
  · let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 ⟨1, by omega⟩
    let d : Fin (m + 1) → F := fun i ↦ if i = ⟨2, by omega⟩ then -1 else 1
    let swapMat : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.diagonal d * σ.permMatrix F
    have hdet : swapMat.det = 1 := by
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation,
        Equiv.Perm.sign_swap (by simp [Fin.ext_iff] : (0 : Fin (m + 1)) ≠ ⟨1, by omega⟩)]
      simp [d]
    let g : SpecialLinearGroup (Fin (m + 1)) F := ⟨swapMat, hdet⟩
    have hg : g ∈ coordLineStab m F := htop ▸ Subgroup.mem_top g
    have h10 : swapMat ⟨1, by omega⟩ 0 = 0 := hg ⟨0, by omega⟩
    have hval : swapMat ⟨1, by omega⟩ 0 = 1 := by
      change (Matrix.diagonal d * σ.permMatrix F) ⟨1, by omega⟩ 0 = 1
      rw [Matrix.diagonal_mul]
      have h12 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      simp [d, h12, Equiv.Perm.permMatrix, PEquiv.toMatrix, σ, Equiv.swap_apply_right]
    exact one_ne_zero (hval.symm.trans h10)
  · rw [eq_top_iff]
    intro h _
    by_cases hh : h ∈ coordLineStab m F
    · exact hlt.le hh
    · obtain ⟨g, hgK, hgP⟩ : ∃ g ∈ K, g ∉ coordLineStab m F := by
        by_contra hall
        push Not at hall
        exact hlt.ne (le_antisymm hlt.le fun x hx ↦ hall x hx)
      rw [mem_coordLineStab_iff] at hgP hh
      push Not at hgP hh
      let e₀ : Fin (m + 1) → F := Pi.single (0 : Fin (m + 1)) (1 : F)
      have hcol_e₀ : ∀ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (i : Fin m),
          (A *ᵥ e₀) i.succ = A i.succ 0 := fun A i ↦ by
        simp [e₀, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hge₀ : ∃ i : Fin m, (g.val *ᵥ e₀) i.succ ≠ 0 := by
        rcases hgP with ⟨i, hi⟩
        exact ⟨i, by rwa [hcol_e₀]⟩
      have hhe₀ : ∃ i : Fin m, (h.val *ᵥ e₀) i.succ ≠ 0 := by
        rcases hh with ⟨i, hi⟩
        exact ⟨i, by rwa [hcol_e₀]⟩
      obtain ⟨p, hpP, hpg⟩ := exists_mem_coordLineStab_mulVec_eq hm hge₀ hhe₀
      have hpg_inv_h : (p * g)⁻¹ * h ∈ coordLineStab m F := by
        intro i
        have h1 : (p * g : SpecialLinearGroup (Fin (m + 1)) F).1 *ᵥ e₀ = h.1 *ᵥ e₀ := by
          rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hpg]
        have hact : ((p * g)⁻¹ * h : SpecialLinearGroup (Fin (m + 1)) F).1 *ᵥ e₀ = e₀ := by
          rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec,
            ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
            Matrix.one_mulVec]
        have hi := congr_fun hact i.succ
        rw [hcol_e₀] at hi
        simpa [e₀, Fin.succ_ne_zero] using hi
      have hmem : (p * g) * ((p * g)⁻¹ * h) ∈ K :=
        K.mul_mem (K.mul_mem (hlt.le hpP) hgK) (hlt.le hpg_inv_h)
      simpa [mul_assoc] using hmem

/-- Base-case (under standard Lean axioms) witness for $\mathrm{SL}_9(F)$: the coordinate-line
  stabilizer
`coordLineStab 8 F` is a maximal subgroup satisfying `IsBHRDMaximalSubgroup9`. -/
theorem base_case_isBHRDMaximalSubgroup9 (F : Type*) [Field F] [Fintype F] :
    IsCoatom (coordLineStab 8 F) ∧ IsBHRDMaximalSubgroup9 (coordLineStab 8 F) :=
  ⟨isCoatom_coordLineStab (by decide) F,
    Or.inl ⟨Or.inl (stabilizesSubspaceOfDim_one_coordLineStab (m := 8) (F := F)),
      natCard_coordLineStab_eight F⟩⟩

/-- Base-case (under standard Lean axioms) witness for $\mathrm{SL}_{10}(F)$: the coordinate-line
  stabilizer
`coordLineStab 9 F` is a maximal subgroup satisfying `IsBHRDMaximalSubgroup10`. -/
theorem base_case_isBHRDMaximalSubgroup10 (F : Type*) [Field F] [Fintype F] :
    IsCoatom (coordLineStab 9 F) ∧ IsBHRDMaximalSubgroup10 (coordLineStab 9 F) :=
  ⟨isCoatom_coordLineStab (by decide) F,
    Or.inl ⟨Or.inl (stabilizesSubspaceOfDim_one_coordLineStab (m := 9) (F := F)),
      natCard_coordLineStab_nine F⟩⟩

/-- Base-case (under standard Lean axioms) witness for $\mathrm{SL}_{11}(F)$: the coordinate-line
  stabilizer
`coordLineStab 10 F` is a maximal subgroup whose order satisfies `IsMaximalSubgroupOrder11`. -/
theorem base_case_isMaximalSubgroupOrder11 (F : Type*) [Field F] [Fintype F] :
    IsCoatom (coordLineStab 10 F) ∧
      IsMaximalSubgroupOrder11 (Fintype.card F) (Nat.card (coordLineStab 10 F)) :=
  ⟨isCoatom_coordLineStab (by decide) F,
    natCard_coordLineStab_ten F ▸ IsMaximalSubgroupOrder11.case1⟩

/-- Hypothesis-sharpness counterexample (under standard Lean axioms): dropping maximality (`IsCoatom
  M`) refutes
`IsMaximalSubgroupOrder11`, as the trivial subgroup $\bot \le \mathrm{SL}_{11}(\mathbb{F}_2)$
has order $1$, which matches none of the 14 maximal subgroup orders. -/
theorem not_isMaximalSubgroupOrder11_bot :
    ¬ IsMaximalSubgroupOrder11 (Fintype.card (ZMod 2))
        (Nat.card (⊥ : Subgroup (SpecialLinearGroup (Fin 11) (ZMod 2)))) := by
  rw [ZMod.card, Subgroup.card_bot, isMaximalSubgroupOrder11_iff]
  rintro (h | h | h | h | h | ⟨hq, _⟩ | h | ⟨q₀, r, hr, hq, _⟩ | ⟨⟨p, hp, hq⟩, _⟩ |
      ⟨hq, _⟩ | ⟨q₀, hq, _⟩ | ⟨_, _, hne, _⟩ | ⟨_, hmod, _⟩ | ⟨_, h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · omega
  · exact absurd h (by decide)
  · have hq0 : 2 ≤ q₀ := by
      by_contra hlt; push Not at hlt
      interval_cases q₀
      · rw [zero_pow hr.ne_zero] at hq; omega
      · rw [one_pow] at hq; omega
    have hr2 : 2 ≤ r := hr.two_le
    have : 2 ^ 2 ≤ q₀ ^ r := le_trans (Nat.pow_le_pow_right (by decide) hr2)
      (Nat.pow_le_pow_left hq0 r)
    omega
  · rcases hq with ⟨rfl, hmod⟩ | ⟨hq5, _⟩
    · omega
    · have hp2 : 2 ≤ p := hp.two_le
      have : 2 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hp2 5
      omega
  · exact absurd hq (by decide)
  · have hq0 : 2 ≤ q₀ := by
      by_contra hlt; push Not at hlt
      interval_cases q₀
      · simp at hq
      · simp at hq
    have : 2 ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq0 2
    omega
  · exact hne rfl
  · omega
  · exact absurd h (by decide)

end StandardLeanAxiomsBaseCaseAndSharpness

section GeneralDimAschbacherPredicates

/-- Order of $\mathrm{SL}_n(q)$: $q^{n(n-1)/2} \prod_{i=2}^n (q^i - 1)$. -/
@[expose] def slOrder (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1)

/-- Order of $\mathrm{Sp}_{2m}(q)$ (and of $\mathrm{SO}_{2m+1}(q)$ for odd $q$):
$q^{m^2} \prod_{i=1}^m (q^{2i} - 1)$. -/
@[expose] def spOrder (m q : ℕ) : ℕ :=
  q ^ (m ^ 2) * ∏ i ∈ Finset.Icc 1 m, (q ^ (2 * i) - 1)

/-- Order of $\mathrm{SU}_n(q_0)$:
$q_0^{n(n-1)/2} \prod_{j=2}^n (q_0^j - (-1)^j)$. -/
@[expose] def suOrder (n q₀ : ℕ) : ℕ :=
  q₀ ^ (n * (n - 1) / 2) *
    ∏ j ∈ Finset.Icc 2 n, (if Even j then q₀ ^ j - 1 else q₀ ^ j + 1)

lemma slOrder_def (n q : ℕ) :
    slOrder n q = q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 2 n, (q ^ i - 1) := rfl

lemma spOrder_def (m q : ℕ) :
    spOrder m q = q ^ (m ^ 2) * ∏ i ∈ Finset.Icc 1 m, (q ^ (2 * i) - 1) := rfl

lemma suOrder_def (n q₀ : ℕ) :
    suOrder n q₀ =
      q₀ ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 2 n, (if Even j then q₀ ^ j - 1 else q₀ ^ j + 1) := rfl

private lemma prod_Icc_two_nine (f : ℕ → ℕ) :
    ∏ j ∈ Finset.Icc 2 9, f j = f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := by
  repeat rw [Finset.prod_Icc_succ_top (by decide)]
  simp

lemma suOrder_nine (q₀ : ℕ) :
    suOrder 9 q₀ =
      q₀ ^ 36 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) * (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) *
        (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) * (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) := by
  rw [suOrder, prod_Icc_two_nine]
  simp only [Nat.even_iff, Nat.reduceMod, Nat.one_ne_zero, ite_true, ite_false]; ring

lemma suOrder_ten (q₀ : ℕ) :
    suOrder 10 q₀ =
      q₀ ^ 45 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) * (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) *
        (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) * (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) * (q₀ ^ 10 - 1) := by
  rw [suOrder, Finset.prod_Icc_succ_top (by decide), prod_Icc_two_nine]
  simp only [Nat.even_iff, Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ite_true, ite_false]; ring

lemma suOrder_eleven (q₀ : ℕ) :
    suOrder 11 q₀ =
      q₀ ^ 55 * (q₀ ^ 2 - 1) * (q₀ ^ 3 + 1) * (q₀ ^ 4 - 1) * (q₀ ^ 5 + 1) *
        (q₀ ^ 6 - 1) * (q₀ ^ 7 + 1) * (q₀ ^ 8 - 1) * (q₀ ^ 9 + 1) * (q₀ ^ 10 - 1) *
        (q₀ ^ 11 + 1) := by
  rw [suOrder, Finset.prod_Icc_succ_top (by decide), Finset.prod_Icc_succ_top (by decide),
    prod_Icc_two_nine]
  simp only [Nat.even_iff, Nat.reduceAdd, Nat.reduceMod, Nat.one_ne_zero, ite_true, ite_false]; ring

/-- Aschbacher Class $\mathcal{C}_1$ (reducible maximal parabolic $P_k$, $1 \le k < n$) predicate
on subgroups of $\mathrm{SL}_n(F)$ (Kleidman–Liebeck 1990, Proposition 4.1.17). -/
@[expose] def IsSLClassC1 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ StabilizesSubspaceOfDim M k ∧
    Nat.card M = q ^ (n * (n - 1) / 2) * (q - 1) *
      (∏ i ∈ Finset.Icc 2 k, (q ^ i - 1)) * (∏ j ∈ Finset.Icc 2 (n - k), (q ^ j - 1))

/-- Aschbacher Class $\mathcal{C}_2$ (imprimitive stabilizer of $V_1 \oplus \dots \oplus V_t$,
$m t = n$, $t \ge 2$, with $q \ge 5$ when $m = 1$) predicate on subgroups of $\mathrm{SL}_n(F)$
(Kleidman–Liebeck 1990, Proposition 4.2.9 and Table 3.5.A). -/
@[expose] def IsSLClassC2 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  ∃ m t : ℕ, 1 ≤ m ∧ 2 ≤ t ∧ m * t = n ∧ (m = 1 → 5 ≤ q) ∧
    Nat.card M = Nat.factorial t * (q - 1) ^ (t - 1) * slOrder m q ^ t

/-- Aschbacher Class $\mathcal{C}_3$ (prime-degree field extension
$\Gamma\mathrm{L}_m(q^r) \cap \mathrm{SL}_n(q)$, $r$ prime, $r m = n$) predicate on subgroups of
$\mathrm{SL}_n(F)$ (Kleidman–Liebeck 1990, Proposition 4.3.6). -/
@[expose] def IsSLClassC3 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  ∃ r m : ℕ, r.Prime ∧ 1 ≤ m ∧ r * m = n ∧
    Nat.card M = r * ((q ^ r - 1) / (q - 1)) * q ^ (r * m * (m - 1) / 2) *
      ∏ i ∈ Finset.Icc 2 m, (q ^ (r * i) - 1)

/-- Aschbacher Class $\mathcal{C}_4$ (tensor product stabilizer $V_{n_1} \otimes V_{n_2}$,
$2 \le n_1 < n_2$, $n_1 n_2 = n$) predicate on subgroups of $\mathrm{SL}_n(F)$
(Kleidman–Liebeck 1990, Proposition 4.4.10). -/
@[expose] def IsSLClassC4 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  ∃ n₁ n₂ : ℕ, 2 ≤ n₁ ∧ n₁ < n₂ ∧ n₁ * n₂ = n ∧
    Nat.card M ∣ (q - 1) * slOrder n₁ q * slOrder n₂ q

/-- Aschbacher Class $\mathcal{C}_5$ (prime-index subfield normalizer
$N_{\mathrm{SL}_n(q)}(\mathrm{SL}_n(q_0))$, $q = q_0^r$, $r$ prime) predicate on subgroups of
$\mathrm{SL}_n(F)$ (Kleidman–Liebeck 1990, Proposition 4.5.3). -/
@[expose] def IsSLClassC5 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  ∃ q₀ r : ℕ, r.Prime ∧ q = q₀ ^ r ∧
    Nat.card M = slOrder n q₀ * Nat.gcd n ((q - 1) / (q₀ - 1))

/-- Aschbacher Class $\mathcal{C}_6$ (normalizer of an extraspecial or symplectic-type $r$-group
in dimension $n = r^m$, $q = p^e$, $r \ne p$) predicate on subgroups of $\mathrm{SL}_n(F)$
(Kleidman–Liebeck 1990, Propositions 4.6.5–4.6.6 and Table 3.5.A). -/
@[expose] def IsSLClassC6 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  ∃ r m p e : ℕ, r.Prime ∧ 1 ≤ m ∧ n = r ^ m ∧ p.Prime ∧ r ≠ p ∧ 1 ≤ e ∧ q = p ^ e ∧
    ((Odd r ∧ Odd e ∧ p ^ e % r = 1 ∧ (∀ k : ℕ, 0 < k → k < e → p ^ k % r ≠ 1) ∧
        (n = 3 → Nat.card M ∣ Nat.gcd n (q - 1) * r ^ (2 * m) * spOrder m r) ∧
        (n ≠ 3 → Nat.card M = Nat.gcd n (q - 1) * r ^ (2 * m) * spOrder m r)) ∨
      (r = 2 ∧ 2 ≤ m ∧ e = 1 ∧ p % 4 = 1 ∧
        Nat.card M ∣ Nat.gcd n (q - 1) * 2 ^ (2 * m) * spOrder m 2))

/-- Aschbacher Class $\mathcal{C}_7$ (tensor-induced stabilizer of $V_1 \otimes \dots \otimes V_t$,
$d \ge 3$, $t \ge 2$, $d^t = n$) predicate on subgroups of $\mathrm{SL}_n(F)$
(Kleidman–Liebeck 1990, Proposition 4.7.3 and Table 3.5.A). -/
@[expose] def IsSLClassC7 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  ∃ d t : ℕ, 3 ≤ d ∧ 2 ≤ t ∧ d ^ t = n ∧
    Nat.card M ∣ Nat.gcd n (q - 1) * Nat.factorial t * slOrder d q ^ t

/-- Aschbacher Class $\mathcal{C}_8$ (symplectic, odd-characteristic orthogonal, and unitary
classical similitude subgroups) predicate on subgroups of $\mathrm{SL}_n(F)$
(Kleidman–Liebeck 1990, Propositions 4.8.3–4.8.5 and Table 3.5.A). -/
@[expose] def IsSLClassC8 {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let q := Fintype.card F
  (∃ m : ℕ, 2 ≤ m ∧ n = 2 * m ∧ Nat.card M = Nat.gcd m (q - 1) * spOrder m q) ∨
  (Odd q ∧ PreservesNondegenerateQuadraticFormUpToScalar M ∧
    ((∃ m : ℕ, 1 ≤ m ∧ n = 2 * m + 1 ∧ Nat.card M = Nat.gcd n (q - 1) * spOrder m q) ∨
      (∃ m : ℕ, 2 ≤ m ∧ n = 2 * m ∧
        (Nat.card M ∣ 2 * Nat.gcd n (q - 1) * q ^ (m * (m - 1)) * (q ^ m - 1) *
            ∏ i ∈ Finset.Icc 1 (m - 1), (q ^ (2 * i) - 1) ∨
          Nat.card M ∣ 2 * Nat.gcd n (q - 1) * q ^ (m * (m - 1)) * (q ^ m + 1) *
            ∏ i ∈ Finset.Icc 1 (m - 1), (q ^ (2 * i) - 1))))) ∨
  (∃ q₀ : ℕ, q = q₀ ^ 2 ∧ PreservesNondegenerateHermitianFormUpToScalar M ∧
    Nat.card M = Nat.gcd n (q₀ - 1) * suOrder n q₀)

/-- Uniform Aschbacher geometric maximal subgroup predicate
($\mathcal{C}_1 \cup \dots \cup \mathcal{C}_8$) for $\mathrm{SL}_n(F)$. -/
@[expose] def IsSLGeometricMaximal {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  IsSLClassC1 M ∨ IsSLClassC2 M ∨ IsSLClassC3 M ∨ IsSLClassC4 M ∨
  IsSLClassC5 M ∨ IsSLClassC6 M ∨ IsSLClassC7 M ∨ IsSLClassC8 M

/-- Residual Class $\mathcal{S}$ maximal subgroup order predicate for $\mathrm{SL}_9(q)$ from
Bray–Holt–Roney-Dougal (2013, Table 8.55). -/
@[expose] def IsBHRDClassSOrder9 (q N : ℕ) : Prop :=
  N ∣ 36 * q ^ 6 * (q ^ 4 - 1) * (q ^ 6 - 1) ∨
  (q = 4 ∧ N ∣ 2 ^ 8 * 3 ^ 6 * 5 * 17 * 19) ∨
  N ∣ Nat.gcd 9 (q - 1) * 2 * 3420 ∨
  N ∣ Nat.gcd 9 (q - 1) * 2 * 2448 ∨
  (∀ p : ℕ, p.Prime → p ∣ N → p ≤ 13)

/-- Residual Class $\mathcal{S}$ maximal subgroup order predicate for $\mathrm{SL}_{10}(q)$ from
Bray–Holt–Roney-Dougal (2013, Table 8.63). -/
@[expose] def IsBHRDClassSOrder10 (q N : ℕ) : Prop :=
  N ∣ 20 * q ^ 10 * (q ^ 2 - 1) * (q ^ 3 - 1) * (q ^ 4 - 1) * (q ^ 5 - 1) ∨
  N ∣ 20 * 3420 ∨
  (∀ p : ℕ, p.Prime → p ∣ N → p ≤ 17)

/-- Residual Class $\mathcal{S}$ maximal subgroup order predicate for $\mathrm{SL}_{11}(q)$ from
Bray–Holt–Roney-Dougal (2013, Table 8.71). -/
@[expose] def IsBHRDClassSOrder11 (q N : ℕ) : Prop :=
  (q.Prime ∧ q % 23 ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) ∧ q ≠ 2 ∧
    N = maxSubgroupOrder11Case12 q) ∨
  (q.Prime ∧ q % 3 = 1 ∧ N = maxSubgroupOrder11Case13 q) ∨
  (q = 2 ∧ N = maxSubgroupOrder11Case14)

/-- Aschbacher Class $\mathcal{S}$ predicate on a subgroup $M \le \mathrm{SL}_n(F)$: $M$ contains
the center $Z(\mathrm{SL}_n(F))$, its projective image $\overline{M} \le \mathrm{PSL}_n(F)$ is
almost simple (admitting a normal nonabelian simple subgroup $S \trianglelefteq \overline{M}$ with
$C_{\overline{M}}(S) = 1$), and in dimensions $n \in \{9, 10, 11\}$ the order $|M|$ satisfies the
complete Bray–Holt–Roney-Dougal (2013, Tables 8.55, 8.63, 8.71) Class $\mathcal{S}$ classification.
-/
@[expose] def IsSLClassS {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (M : Subgroup (SpecialLinearGroup (Fin n) F)) : Prop :=
  let Q := M.map (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin n) F)))
  Subgroup.center (SpecialLinearGroup (Fin n) F) ≤ M ∧
    (∃ S : Subgroup Q, S.Normal ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
      Subgroup.centralizer (S : Set Q) = ⊥) ∧
    (n = 9 → IsBHRDClassSOrder9 (Fintype.card F) (Nat.card M)) ∧
    (n = 10 → IsBHRDClassSOrder10 (Fintype.card F) (Nat.card M)) ∧
    (n = 11 → IsBHRDClassSOrder11 (Fintype.card F) (Nat.card M))

/-- Base-case (under standard Lean axioms) witness in all dimensions $n = m + 1 \ge 3$ and over
every finite field $F$: the coordinate-line parabolic stabilizer `coordLineStab m F` is maximal
and belongs to `IsSLGeometricMaximal` (Class $\mathcal{C}_1$, $k = 1$). -/
theorem base_case_isSLGeometricMaximal {m : ℕ} (hm : 2 ≤ m)
    (F : Type*) [Field F] [Fintype F] :
    IsCoatom (coordLineStab m F) ∧ IsSLGeometricMaximal (coordLineStab m F) := by
  refine ⟨isCoatom_coordLineStab hm F, Or.inl ⟨1, le_rfl, by omega,
    stabilizesSubspaceOfDim_one_coordLineStab (m := m) (F := F), ?_⟩⟩
  rw [natCard_coordLineStab, prod_sub_pow_eq]
  have h1 : (Finset.Icc 2 1 : Finset ℕ) = ∅ := by decide
  rw [h1, Finset.prod_empty, mul_one, show m + 1 - 1 = m by omega, mul_comm (m + 1) m]
  have hprod : ∏ i ∈ Finset.range m, (Fintype.card F ^ (i + 1) - 1) =
      (Fintype.card F - 1) * ∏ j ∈ Finset.Icc 2 m, (Fintype.card F ^ j - 1) := by
    have hrange : ∏ i ∈ Finset.range m, (Fintype.card F ^ (i + 1) - 1) =
        ∏ j ∈ Finset.Icc 1 m, (Fintype.card F ^ j - 1) := by
      refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrange]
    have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), pow_one]
  have hexp : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    have h2 : 2 * m + m * (m - 1) = m * (m + 1) := by
      rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
      rw [show 2 + k - 1 = k + 1 by omega]; ring
    rw [← h2, Nat.mul_add_div (by decide : 0 < 2)]
  rw [hprod, ← mul_assoc, ← pow_add, hexp, mul_assoc]

private lemma eq_zero_or_one_of_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) (x : F) : x = 0 ∨ x = 1 := by
  classical
  have hsub : ({0, 1} : Finset F) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_pair (zero_ne_one : (0 : F) ≠ 1), hcard])
  have hx : x ∈ ({0, 1} : Finset F) := hsub ▸ Finset.mem_univ x
  simpa using hx

private lemma one_add_one_eq_zero_of_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) : (1 : F) + 1 = 0 := by
  rcases eq_zero_or_one_of_card_two hcard ((1 : F) + 1) with h | h
  · exact h
  · have h10 : (1 : F) = 0 := by simpa using congr_arg (fun x : F ↦ x - 1) h
    exact absurd h10 one_ne_zero

private def sl2Order3 {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 2) :
    Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {g | g.1 = 1 ∨ g.1 = !![0, 1; 1, 1] ∨ g.1 = !![1, 1; 1, 0]}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h2 : (1 : F) + 1 = 0 := one_add_one_eq_zero_of_card_two hcard
    intro a b ha hb
    change (a.1 * b.1 = 1 ∨ a.1 * b.1 = !![0, 1; 1, 1] ∨ a.1 * b.1 = !![1, 1; 1, 0])
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
    · left; simp
    · right; left; simp
    · right; right; simp
    · right; left; simp
    · right; right; ext i j; fin_cases i <;> fin_cases j <;> simp [h2]
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h2]
    · right; right; simp
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h2]
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp [h2]
  inv_mem' := by
    have h2 : (1 : F) + 1 = 0 := one_add_one_eq_zero_of_card_two hcard
    intro a ha
    have hmul : a.1 * (a⁻¹).1 = 1 := by rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    have huniq : ∀ B : Matrix (Fin 2) (Fin 2) F, a.1 * B = 1 →
        B = 1 ∨ B = !![0, 1; 1, 1] ∨ B = !![1, 1; 1, 0] := by
      intro B hB
      rcases ha with ha | ha | ha
      · left; rw [ha, Matrix.one_mul] at hB; exact hB
      · right; right
        have hL : !![(1 : F), 1; 1, 0] * !![0, 1; 1, 1] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [h2]
        have := congr_arg (fun X ↦ !![(1 : F), 1; 1, 0] * X) hB
        rw [ha, ← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_one] at this
        exact this
      · right; left
        have hL : !![(0 : F), 1; 1, 1] * !![1, 1; 1, 0] = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [h2]
        have := congr_arg (fun X ↦ !![(0 : F), 1; 1, 1] * X) hB
        rw [ha, ← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_one] at this
        exact this
    exact huniq _ hmul

private lemma natCard_sl2Order3 {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) : Nat.card (sl2Order3 hcard) = 3 := by
  classical
  have h2 : (1 : F) + 1 = 0 := one_add_one_eq_zero_of_card_two hcard
  have hneg1 : (-1 : F) = 1 := by
    have := add_eq_zero_iff_eq_neg.mp h2; exact this.symm
  have h10 : !![(0 : F), 1; 1, 1] ≠ 1 := fun h ↦
    (zero_ne_one : (0 : F) ≠ 1) (by simpa using congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2))
  have h20 : !![(1 : F), 1; 1, 0] ≠ 1 := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congr_fun (congr_fun h (0 : Fin 2)) (1 : Fin 2))
  have h21 : !![(1 : F), 1; 1, 0] ≠ !![0, 1; 1, 1] := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2))
  let a : SpecialLinearGroup (Fin 2) F :=
    ⟨!![0, 1; 1, 1], by simp [Matrix.det_fin_two, hneg1]⟩
  let b : SpecialLinearGroup (Fin 2) F :=
    ⟨!![1, 1; 1, 0], by simp [Matrix.det_fin_two, hneg1]⟩
  let e : sl2Order3 hcard ≃ Fin 3 :=
    { toFun := fun g ↦
        if g.1.1 = 1 then 0 else if g.1.1 = !![0, 1; 1, 1] then 1 else 2
      invFun := fun
        | 0 => ⟨1, Or.inl rfl⟩
        | 1 => ⟨a, Or.inr (Or.inl rfl)⟩
        | 2 => ⟨b, Or.inr (Or.inr rfl)⟩
      left_inv := by
        rintro ⟨g, hg⟩
        apply Subtype.ext; apply Subtype.ext
        rcases hg with h | h | h
        · simp [h]
        · simp [h, h10, a]
        · simp [h, h20, h21, b]
      right_inv := by
        intro i; fin_cases i
        · simp
        · simp [a, h10]
        · simp [b, h20, h21] }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma natCard_sl2_of_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) : Nat.card (SpecialLinearGroup (Fin 2) F) = 6 := by
  let e : SpecialLinearGroup (Fin 2) F ≃ GL (Fin 2) F :=
    { toFun := fun g ↦ SpecialLinearGroup.toGL g
      invFun := fun g ↦ ⟨g.1, by
        rcases eq_zero_or_one_of_card_two hcard (g.det : F) with h0 | h1
        · exact absurd h0 (Units.ne_zero g.det)
        · simpa using h1⟩
      left_inv := fun g ↦ by ext i j; rfl
      right_inv := fun g ↦ by ext i j; rfl }
  rw [Nat.card_congr e, Matrix.card_GL_field, hcard, Fin.prod_univ_two]
  norm_num

/-- Hypothesis-sharpness witness (under standard Lean axioms): dropping the dimension hypothesis
$3 \le n$ refutes `IsSLGeometricMaximal M ∨ IsSLClassS M`, as for every field $F$ of order $2$
the cyclic index-$2$ subgroup of order $3$ in $\mathrm{SL}_2(F) \cong S_3$ is maximal (`IsCoatom`)
yet belongs to neither class. -/
theorem exists_isCoatom_not_isSLGeometricMaximal_or_classS_dim_two
    (F : Type*) [Field F] [Fintype F] (hcardF : Fintype.card F = 2) :
    ∃ M : Subgroup (SpecialLinearGroup (Fin 2) F),
      IsCoatom M ∧ ¬ (IsSLGeometricMaximal M ∨ IsSLClassS M) := by
  refine ⟨sl2Order3 hcardF, ⟨fun htop ↦ ?_, fun K hlt ↦ ?_⟩, ?_⟩
  · have h := natCard_sl2Order3 hcardF
    rw [htop, Subgroup.card_top, natCard_sl2_of_card_two hcardF] at h
    omega
  · have hdiv1 : Nat.card (sl2Order3 hcardF) ∣ Nat.card K := Subgroup.card_dvd_of_le hlt.le
    have hdiv2 : Nat.card K ∣ Nat.card (SpecialLinearGroup (Fin 2) F) :=
      Subgroup.card_subgroup_dvd_card K
    rw [natCard_sl2Order3 hcardF] at hdiv1
    rw [natCard_sl2_of_card_two hcardF] at hdiv2
    have hne_card : Nat.card (sl2Order3 hcardF) ≠ Nat.card K := fun heq ↦
      hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le heq.symm.le)
    rw [natCard_sl2Order3 hcardF] at hne_card
    have hK6 : Nat.card K = 6 := by
      rcases hdiv1 with ⟨c, hc⟩
      have hpos : 0 < Nat.card K := Nat.card_pos
      have hc2 : 2 ≤ c := by omega
      have : 3 * c ≤ 6 := Nat.le_of_dvd (by decide) (hc ▸ hdiv2)
      omega
    exact Subgroup.eq_top_of_card_eq K (hK6.trans (natCard_sl2_of_card_two hcardF).symm)
  · rintro ((h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8) | hS)
    · rcases h1 with ⟨k, hk1, hk2, _, hcard⟩
      have hk : k = 1 := by omega
      subst hk
      rw [natCard_sl2Order3 hcardF, hcardF] at hcard
      exact absurd hcard (by decide)
    · rcases h2 with ⟨m, t, hm, ht, hmt, hq5, _⟩
      have hm1 : m = 1 := by nlinarith
      have := hq5 hm1
      rw [hcardF] at this
      omega
    · rcases h3 with ⟨r, m, hr, hm, hrm, hcard⟩
      have hr2 : r = 2 := by nlinarith [hr.two_le]
      have hm1 : m = 1 := by nlinarith
      subst hr2; subst hm1
      rw [natCard_sl2Order3 hcardF, hcardF] at hcard
      exact absurd hcard (by decide)
    · rcases h4 with ⟨n₁, n₂, hn₁, hlt, hmul, _⟩
      nlinarith
    · rcases h5 with ⟨q₀, r, hr, hq, _⟩
      rw [hcardF] at hq
      have hq0 : 2 ≤ q₀ := by
        by_contra hlt; push Not at hlt; interval_cases q₀
        · rw [zero_pow hr.ne_zero] at hq; omega
        · rw [one_pow] at hq; omega
      have : 2 ^ 2 ≤ q₀ ^ r := le_trans (Nat.pow_le_pow_right (by decide) hr.two_le)
        (Nat.pow_le_pow_left hq0 r)
      omega
    · rcases h6 with ⟨r, m, p, e, hr, hm, hn, hp, hne, he, hq, (hodd | heven)⟩
      · have hr2 : r = 2 := by
          have h1 : r ^ 1 ≤ r ^ m := Nat.pow_le_pow_right hr.pos hm
          rw [pow_one] at h1
          have h2 : 2 ≤ r := hr.two_le
          omega
        subst hr2
        exact absurd hodd.1 (by decide)
      · rcases heven with ⟨rfl, hm2, _⟩
        have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
        omega
    · rcases h7 with ⟨d, t, hd, ht, hdt, _⟩
      have : 3 ^ 2 ≤ d ^ t := le_trans (Nat.pow_le_pow_right (by decide) ht)
        (Nat.pow_le_pow_left hd t)
      omega
    · rcases h8 with ⟨m, hm, hn, _⟩ | ⟨hodd, _⟩ | ⟨q₀, hq, _⟩
      · omega
      · rw [hcardF] at hodd; exact absurd hodd (by decide)
      · rw [hcardF] at hq
        have hq0 : 2 ≤ q₀ := by
          by_contra hlt; push Not at hlt; interval_cases q₀ <;> simp at hq
        have : 2 ^ 2 ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq0 2
        omega
    · rcases hS with ⟨_, ⟨S, _, hSsimple, hSnonab, _⟩, _⟩
      have hcardQ : Nat.card ((sl2Order3 hcardF).map
          (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) F)))) ∣ 3 := by
        rw [← natCard_sl2Order3 hcardF]
        exact Subgroup.card_map_dvd _ _
      have hcardS : Nat.card S ∣ 3 := dvd_trans (Subgroup.card_subgroup_dvd_card S) hcardQ
      have hSgt1 : 1 < Nat.card S := Finite.one_lt_card
      have hS3 : Nat.card S = 3 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hcardS with h1 | h3
        · omega
        · exact h3
      have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hcyc : IsCyclic S := isCyclic_of_prime_card hS3
      exact hSnonab (inferInstance : IsMulCommutative S)

end GeneralDimAschbacherPredicates

end PaperLib.LowDimLinearMaximal
