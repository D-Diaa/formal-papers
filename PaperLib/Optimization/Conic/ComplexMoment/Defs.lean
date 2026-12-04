/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.HermitianPolynomial.SOSConjecture
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.SumOfSquares.GramMatrix

import Mathlib.Analysis.Matrix.PosDef

/-!
# Bounded-Degree Hermitian Sums of Squares and Complex Gram-Matrix LMIs

Foundational convex-optimization and semidefinite-programming theory for multivariate Hermitian
sum-of-squares (HSOS) polynomials in conjugate variables
`(z, w) = (z₁, …, zₙ, w₁, …, wₙ)` over `ℂ`:

1. **Exponent splitting and joining**: `splitLeft`, `splitRight`, and `joinExp` identifying
   multi-indices `s : (Fin n ⊕ Fin n) →₀ ℕ` with pairs `(α, β) : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)`,
   together with `@[simp]` roundtrip, additivity, degree, and `Sum.swap` lemmas.
2. **Bounded-degree HSOS cone and convexity**: `IsBoundedDegreeHSOS d P` (finite sums of Hermitian
   squares `MvPolynomial.hermitianSq (h i)` of holomorphic polynomials `h i` of total degree at
   most `d`), closure under constants, addition, nonnegative real scaling, degree monotonicity, and
   finite sums, degree bound `2 * d`, pointwise real nonnegativity along `(z, star z)`, exhaustion
   of `MvPolynomial.IsHermitianSOS`, and `Convex ℝ` convexity.
3. **Complex monomial vector, Gram polynomial, and LMI equivalence**: `complexMonomialVec d z`,
   the Hermitian Gram polynomial `complexGramPoly Q`, conjugate-symmetry `conjPoly_complexGramPoly`,
   degree bound, quadratic evaluation `evalConj_complexGramPoly`, rank-one outer-product formula
   `complexGramPoly_vecMulVec`, and the three-way equivalence `isBoundedDegreeHSOS_tfae` linking
   `IsBoundedDegreeHSOS d P`, `Q.PosSemidef`, and `ProperCone.hermPsdCone`.

## Main declarations

- `PaperLib.Optimization.ComplexMoment.splitLeft`,
  `PaperLib.Optimization.ComplexMoment.splitRight`,
  `PaperLib.Optimization.ComplexMoment.joinExp`.
- `PaperLib.Optimization.ComplexMoment.IsBoundedDegreeHSOS`,
  `PaperLib.Optimization.ComplexMoment.isHermitianSOS_iff_exists_isBoundedDegreeHSOS`,
  `PaperLib.Optimization.ComplexMoment.convex_setOf_isBoundedDegreeHSOS`.
- `PaperLib.Optimization.ComplexMoment.complexMonomialVec`,
  `PaperLib.Optimization.ComplexMoment.complexGramPoly`,
  `PaperLib.Optimization.ComplexMoment.conjPoly_complexGramPoly`,
  `PaperLib.Optimization.ComplexMoment.evalConj_complexGramPoly`,
  `PaperLib.Optimization.ComplexMoment.complexGramPoly_vecMulVec`,
  `PaperLib.Optimization.ComplexMoment.isBoundedDegreeHSOS_tfae`,
  `PaperLib.Optimization.ComplexMoment.isBoundedDegreeHSOS_iff_exists_posSemidef`,
  `PaperLib.Optimization.ComplexMoment.isBoundedDegreeHSOS_iff_exists_mem_hermPsdCone`,
  `PaperLib.Optimization.ComplexMoment.isBoundedDegreeHSOS_complexGramPoly_of_posSemidef`.
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix ComplexConjugate ComplexOrder

namespace PaperLib.Optimization.ComplexMoment

/-! ### Section 1: Exponent splitting and joining on `Fin n ⊕ Fin n` -/

section Exponents

variable {n : ℕ}

/-- Holomorphic (`Sum.inl`) component of a multi-index `s : (Fin n ⊕ Fin n) →₀ ℕ`. -/
noncomputable def splitLeft (s : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp s).1

/-- Anti-holomorphic (`Sum.inr`) component of a multi-index `s : (Fin n ⊕ Fin n) →₀ ℕ`. -/
noncomputable def splitRight (s : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp s).2

/-- Joins holomorphic and anti-holomorphic multi-indices `α β : Fin n →₀ ℕ` into a single
multi-index on `Fin n ⊕ Fin n`. -/
noncomputable def joinExp (α β : Fin n →₀ ℕ) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)

/-- Unfolding lemma for `PaperLib.Optimization.ComplexMoment.splitLeft`. -/
theorem splitLeft_def (s : (Fin n ⊕ Fin n) →₀ ℕ) :
    splitLeft s = (Finsupp.sumFinsuppEquivProdFinsupp s).1 := by rfl

/-- Unfolding lemma for `PaperLib.Optimization.ComplexMoment.splitRight`. -/
theorem splitRight_def (s : (Fin n ⊕ Fin n) →₀ ℕ) :
    splitRight s = (Finsupp.sumFinsuppEquivProdFinsupp s).2 := by rfl

/-- Unfolding lemma for `PaperLib.Optimization.ComplexMoment.joinExp`. -/
theorem joinExp_def (α β : Fin n →₀ ℕ) :
    joinExp α β = Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β) := by rfl

@[simp, grind =] theorem splitLeft_apply (s : (Fin n ⊕ Fin n) →₀ ℕ) (i : Fin n) :
    splitLeft s i = s (Sum.inl i) := by rfl

@[simp, grind =] theorem splitRight_apply (s : (Fin n ⊕ Fin n) →₀ ℕ) (i : Fin n) :
    splitRight s i = s (Sum.inr i) := by rfl

@[simp, grind =] theorem joinExp_apply_inl (α β : Fin n →₀ ℕ) (i : Fin n) :
    joinExp α β (Sum.inl i) = α i := by
  simp [joinExp_def]

@[simp, grind =] theorem joinExp_apply_inr (α β : Fin n →₀ ℕ) (i : Fin n) :
    joinExp α β (Sum.inr i) = β i := by
  simp [joinExp_def]

@[simp] theorem splitLeft_joinExp (α β : Fin n →₀ ℕ) : splitLeft (joinExp α β) = α := by
  ext i; simp

@[simp] theorem splitRight_joinExp (α β : Fin n →₀ ℕ) : splitRight (joinExp α β) = β := by
  ext i; simp

@[simp] theorem joinExp_splitLeft_splitRight (s : (Fin n ⊕ Fin n) →₀ ℕ) :
    joinExp (splitLeft s) (splitRight s) = s := by
  ext x; cases x <;> simp

@[simp] theorem joinExp_inj {α₁ β₁ α₂ β₂ : Fin n →₀ ℕ} :
    joinExp α₁ β₁ = joinExp α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [← splitLeft_joinExp α₁ β₁, h, splitLeft_joinExp]
  · rw [← splitRight_joinExp α₁ β₁, h, splitRight_joinExp]
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem splitLeft_zero : splitLeft (0 : (Fin n ⊕ Fin n) →₀ ℕ) = 0 := by
  ext i; simp

@[simp] theorem splitRight_zero : splitRight (0 : (Fin n ⊕ Fin n) →₀ ℕ) = 0 := by
  ext i; simp

@[simp] theorem joinExp_zero_zero : joinExp (0 : Fin n →₀ ℕ) 0 = 0 := by
  ext x; cases x <;> simp

@[simp] theorem splitLeft_add (s t : (Fin n ⊕ Fin n) →₀ ℕ) :
    splitLeft (s + t) = splitLeft s + splitLeft t := by
  ext i; simp

@[simp] theorem splitRight_add (s t : (Fin n ⊕ Fin n) →₀ ℕ) :
    splitRight (s + t) = splitRight s + splitRight t := by
  ext i; simp

@[simp] theorem joinExp_add (α₁ β₁ α₂ β₂ : Fin n →₀ ℕ) :
    joinExp (α₁ + α₂) (β₁ + β₂) = joinExp α₁ β₁ + joinExp α₂ β₂ := by
  ext x; cases x <;> simp

/-- Total degree of `joinExp α β` equals `α.degree + β.degree`. -/
@[simp] theorem degree_joinExp (α β : Fin n →₀ ℕ) :
    (joinExp α β).degree = α.degree + β.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

/-- Sum of the degrees of `splitLeft s` and `splitRight s` equals `s.degree`. -/
theorem degree_splitLeft_add_degree_splitRight (s : (Fin n ⊕ Fin n) →₀ ℕ) :
    (splitLeft s).degree + (splitRight s).degree = s.degree := by
  conv_rhs => rw [← joinExp_splitLeft_splitRight s, degree_joinExp]

/-- Degree of `splitLeft s` is at most `s.degree`. -/
theorem degree_splitLeft_le (s : (Fin n ⊕ Fin n) →₀ ℕ) : (splitLeft s).degree ≤ s.degree := by
  have h := degree_splitLeft_add_degree_splitRight s
  omega

/-- Degree of `splitRight s` is at most `s.degree`. -/
theorem degree_splitRight_le (s : (Fin n ⊕ Fin n) →₀ ℕ) : (splitRight s).degree ≤ s.degree := by
  have h := degree_splitLeft_add_degree_splitRight s
  omega

private lemma sum_swap_inj {α : Type*} : Function.Injective (Sum.swap : α ⊕ α → α ⊕ α) :=
  fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl

@[simp] theorem splitLeft_mapDomain_swap (s : (Fin n ⊕ Fin n) →₀ ℕ) :
    splitLeft (Finsupp.mapDomain Sum.swap s) = splitRight s := by
  ext i
  rw [splitLeft_apply, show (Sum.inl i : Fin n ⊕ Fin n) = Sum.swap (Sum.inr i) from rfl]
  exact Finsupp.mapDomain_apply_of_injective sum_swap_inj s (Sum.inr i)

@[simp] theorem splitRight_mapDomain_swap (s : (Fin n ⊕ Fin n) →₀ ℕ) :
    splitRight (Finsupp.mapDomain Sum.swap s) = splitLeft s := by
  ext i
  rw [splitRight_apply, show (Sum.inr i : Fin n ⊕ Fin n) = Sum.swap (Sum.inl i) from rfl]
  exact Finsupp.mapDomain_apply_of_injective sum_swap_inj s (Sum.inl i)

@[simp] theorem mapDomain_swap_joinExp (α β : Fin n →₀ ℕ) :
    Finsupp.mapDomain Sum.swap (joinExp α β) = joinExp β α := by
  rw [← joinExp_splitLeft_splitRight (Finsupp.mapDomain Sum.swap (joinExp α β)),
    splitLeft_mapDomain_swap, splitRight_mapDomain_swap, splitLeft_joinExp, splitRight_joinExp]

/-- Decomposition of `joinExp α β` as `mapDomain Sum.inl α + mapDomain Sum.inr β`. -/
theorem joinExp_eq_mapDomain_add (α β : Fin n →₀ ℕ) :
    joinExp α β = Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β := by
  ext x
  cases x with
  | inl i =>
    rw [joinExp_apply_inl, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective α i,
      Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_, h⟩ ↦ by cases h), add_zero]
  | inr i =>
    rw [joinExp_apply_inr, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective β i,
      Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_, h⟩ ↦ by cases h), zero_add]

/-- Conjugate evaluation of `monomial s c` in terms of `splitLeft s` and `splitRight s`. -/
theorem evalConj_monomial (z : Fin n → ℂ) (s : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    evalConj z (monomial s c) =
      c * (∏ i : Fin n, z i ^ splitLeft s i) * (∏ i : Fin n, star (z i) ^ splitRight s i) := by
  rw [evalConj_def, aeval_monomial, show (algebraMap ℂ ℂ) c = c from rfl,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply, splitLeft_apply, splitRight_apply]
  ring

/-- Conjugate evaluation of `monomial (joinExp α β) c`. -/
theorem evalConj_monomial_joinExp (z : Fin n → ℂ) (α β : Fin n →₀ ℕ) (c : ℂ) :
    evalConj z (monomial (joinExp α β) c) =
      c * (∏ i : Fin n, z i ^ α i) * (∏ i : Fin n, star (z i) ^ β i) := by
  rw [evalConj_monomial, splitLeft_joinExp, splitRight_joinExp]

/-- Polynomial conjugation `conjPoly n` swaps `splitLeft` and `splitRight` and conjugates the
coefficient. -/
theorem conjPoly_monomial (s : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    conjPoly n (monomial s c) = monomial (Finsupp.mapDomain Sum.swap s) (star c) := by
  refine eq_of_forall_evalConj_eq fun z ↦ ?_
  rw [evalConj_conjPoly, evalConj_monomial, evalConj_monomial, splitLeft_mapDomain_swap,
    splitRight_mapDomain_swap, star_mul', star_mul', star_prod, star_prod]
  simp only [star_pow, star_star]
  ring

/-- Polynomial conjugation `conjPoly n` on `monomial (joinExp α β) c`. -/
@[simp] theorem conjPoly_monomial_joinExp (α β : Fin n →₀ ℕ) (c : ℂ) :
    conjPoly n (monomial (joinExp α β) c) = monomial (joinExp β α) (star c) := by
  rw [conjPoly_monomial, mapDomain_swap_joinExp]

end Exponents

/-! ### Section 2: Bounded-degree Hermitian sums of squares and convexity -/

section BoundedDegreeHSOS

variable {n : ℕ}

/-- A polynomial `P : MvPolynomial (Fin n ⊕ Fin n) ℂ` is a *bounded-degree Hermitian sum of
squares* of half-degree at most `d` if it can be written as a finite sum
`∑ i : Fin k, MvPolynomial.hermitianSq (h i)` where each holomorphic polynomial `h i` satisfies
`(h i).totalDegree ≤ d`. -/
def IsBoundedDegreeHSOS (d : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  ∃ (k : ℕ) (h : Fin k → MvPolynomial (Fin n) ℂ),
    (∀ i, (h i).totalDegree ≤ d) ∧ P = ∑ i, MvPolynomial.hermitianSq (h i)

/-- Definitional formula for `PaperLib.Optimization.ComplexMoment.IsBoundedDegreeHSOS`. -/
theorem isBoundedDegreeHSOS_def (d : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    IsBoundedDegreeHSOS d P =
      (∃ (k : ℕ) (h : Fin k → MvPolynomial (Fin n) ℂ),
        (∀ i, (h i).totalDegree ≤ d) ∧ P = ∑ i, MvPolynomial.hermitianSq (h i)) := by rfl

/-- Characterization of `PaperLib.Optimization.ComplexMoment.IsBoundedDegreeHSOS`. -/
@[grind =] theorem isBoundedDegreeHSOS_iff {d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    IsBoundedDegreeHSOS d P ↔
      ∃ (k : ℕ) (h : Fin k → MvPolynomial (Fin n) ℂ),
        (∀ i, (h i).totalDegree ≤ d) ∧ P = ∑ i, MvPolynomial.hermitianSq (h i) := Iff.rfl

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {m : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ m) :
    (∑ i ∈ s, f i).totalDegree ≤ m := by
  classical
  exact (MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le hf)

private lemma totalDegree_hermitianSq_le {h : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hh : h.totalDegree ≤ d) : (hermitianSq h).totalDegree ≤ 2 * d := by
  rw [hermitianSq_def]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (rename (Sum.inl : Fin n → Fin n ⊕ Fin n) h).totalDegree ≤ d :=
    (totalDegree_rename_le (Sum.inl : Fin n → Fin n ⊕ Fin n) h).trans hh
  have hmap : (map (starRingEnd ℂ) h).totalDegree ≤ h.totalDegree := by
    simp only [MvPolynomial.totalDegree_eq,
      support_map_of_injective _ (starRingEnd ℂ).injective]
    exact le_rfl
  have h2 : (rename (Sum.inr : Fin n → Fin n ⊕ Fin n) (map (starRingEnd ℂ) h)).totalDegree ≤ d :=
    (totalDegree_rename_le (Sum.inr : Fin n → Fin n ⊕ Fin n) _).trans (hmap.trans hh)
  omega

/-- Zero is a bounded-degree Hermitian sum of squares of every half-degree `d`. -/
theorem isBoundedDegreeHSOS_zero (d : ℕ) :
    IsBoundedDegreeHSOS d (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- A single Hermitian square `hermitianSq h` with `h.totalDegree ≤ d` satisfies
`IsBoundedDegreeHSOS d`. -/
theorem isBoundedDegreeHSOS_hermitianSq {d : ℕ} {h : MvPolynomial (Fin n) ℂ}
    (hh : h.totalDegree ≤ d) : IsBoundedDegreeHSOS d (hermitianSq h) :=
  ⟨1, fun _ ↦ h, fun _ ↦ hh, by simp⟩

/-- Every nonnegative real constant polynomial `C (r : ℂ)` satisfies `IsBoundedDegreeHSOS d`. -/
theorem isBoundedDegreeHSOS_ofReal_C (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsBoundedDegreeHSOS d (C (r : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by
  have hsq : (C (r : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ) =
      hermitianSq (C (Real.sqrt r : ℂ)) := by
    rw [hermitianSq_def, rename_C, map_C, rename_C, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, ← map_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  rw [hsq]
  exact isBoundedDegreeHSOS_hermitianSq (by simp)

/-- The constant polynomial `1` satisfies `IsBoundedDegreeHSOS d` for every `d`. -/
theorem isBoundedDegreeHSOS_one (d : ℕ) :
    IsBoundedDegreeHSOS d (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) := by
  simpa only [Complex.ofReal_one, map_one] using isBoundedDegreeHSOS_ofReal_C (n := n) d zero_le_one

/-- Bounded-degree Hermitian sums of squares of half-degree `d` are closed under addition. -/
theorem IsBoundedDegreeHSOS.add {d : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBoundedDegreeHSOS d P) (hQ : IsBoundedDegreeHSOS d Q) :
    IsBoundedDegreeHSOS d (P + Q) := by
  obtain ⟨k₁, h₁, hd₁, rfl⟩ := hP
  obtain ⟨k₂, h₂, hd₂, rfl⟩ := hQ
  refine ⟨k₁ + k₂, Fin.addCases h₁ h₂, fun j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.addCases_left] using hd₁ i
    · simpa only [Fin.addCases_right] using hd₂ i
  · rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma hermitianSq_real_smul {c : ℝ} (hc : 0 ≤ c) (h : MvPolynomial (Fin n) ℂ) :
    hermitianSq (C (Real.sqrt c : ℂ) * h) = c • hermitianSq h := by
  rw [hermitianSq_mul, hermitianSq_def (C (Real.sqrt c : ℂ)), rename_C, map_C, rename_C,
    starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, ← map_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hc, Algebra.smul_def]
  rfl

/-- Bounded-degree Hermitian sums of squares are closed under nonnegative real scaling. -/
theorem IsBoundedDegreeHSOS.smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBoundedDegreeHSOS d P) : IsBoundedDegreeHSOS d (c • P) := by
  obtain ⟨k, h, hd, rfl⟩ := hP
  refine ⟨k, fun i ↦ C (Real.sqrt c : ℂ) * h i, fun i ↦ ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hd i)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hermitianSq_real_smul hc (h i)).symm

/-- Monotonicity of `IsBoundedDegreeHSOS` in the half-degree bound `d`. -/
theorem IsBoundedDegreeHSOS.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBoundedDegreeHSOS d₁ P) : IsBoundedDegreeHSOS d₂ P := by
  obtain ⟨k, h, hdeg, rfl⟩ := hP
  exact ⟨k, h, fun i ↦ (hdeg i).trans hd, rfl⟩

/-- Finite sums of bounded-degree Hermitian sums of squares remain bounded-degree HSOS. -/
theorem IsBoundedDegreeHSOS.sum {ι : Type*} {d : ℕ} {s : Finset ι}
    {f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hf : ∀ i ∈ s, IsBoundedDegreeHSOS d (f i)) : IsBoundedDegreeHSOS d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isBoundedDegreeHSOS_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every bounded-degree Hermitian sum of squares is a Hermitian sum of squares. -/
theorem IsBoundedDegreeHSOS.isHermitianSOS {d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBoundedDegreeHSOS d P) : IsHermitianSOS P := by
  obtain ⟨k, h, -, rfl⟩ := hP
  exact ⟨k, h, rfl⟩

/-- Every bounded-degree Hermitian sum of squares is a Hermitian polynomial. -/
theorem IsBoundedDegreeHSOS.isHermitianPoly {d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBoundedDegreeHSOS d P) : IsHermitianPoly P :=
  hP.isHermitianSOS.isHermitianPoly

/-- Every polynomial satisfying `IsBoundedDegreeHSOS d P` has total degree at most `2 * d`. -/
theorem IsBoundedDegreeHSOS.totalDegree_le {d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBoundedDegreeHSOS d P) : P.totalDegree ≤ 2 * d := by
  obtain ⟨_, h, hdeg, rfl⟩ := hP
  exact totalDegree_finset_sum_le Finset.univ (fun i ↦ hermitianSq (h i)) fun i _ ↦
    totalDegree_hermitianSq_le (hdeg i)

/-- Every bounded-degree HSOS polynomial has nonnegative real part along `(z, star z)`. -/
theorem IsBoundedDegreeHSOS.evalConj_re_nonneg {d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBoundedDegreeHSOS d P) (z : Fin n → ℂ) : 0 ≤ (evalConj z P).re :=
  hP.isHermitianSOS.evalConj_re_nonneg z

/-- A polynomial is a Hermitian sum of squares iff it is a bounded-degree HSOS for some `d`. -/
theorem isHermitianSOS_iff_exists_isBoundedDegreeHSOS {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    IsHermitianSOS P ↔ ∃ d : ℕ, IsBoundedDegreeHSOS d P := by
  refine ⟨fun hP ↦ ?_, fun ⟨_, hP⟩ ↦ hP.isHermitianSOS⟩
  obtain ⟨k, h, rfl⟩ := hP
  exact ⟨Finset.univ.sup (fun i ↦ (h i).totalDegree), k, h,
    fun i ↦ Finset.le_sup (f := fun j ↦ (h j).totalDegree) (Finset.mem_univ i), rfl⟩

/-- For each half-degree `d : ℕ`, the cone `{P | IsBoundedDegreeHSOS d P}` is convex over `ℝ`. -/
theorem convex_setOf_isBoundedDegreeHSOS (n d : ℕ) :
    Convex ℝ {P : MvPolynomial (Fin n ⊕ Fin n) ℂ | IsBoundedDegreeHSOS d P} :=
  fun _ hP _ hQ _ _ ha hb _ ↦ (hP.smul ha).add (hQ.smul hb)

end BoundedDegreeHSOS

/-! ### Section 3: Complex monomial vector, Gram polynomials, and LMI characterization -/

section ComplexGramMatrix

variable {n : ℕ}

/-- The complex monomial evaluation vector `v_d(z) : BoundedDegreeIndex (Fin n) d → ℂ` sending a
multi-index `β` to `∏ i : Fin n, z i ^ β.1 i`. -/
noncomputable def complexMonomialVec (d : ℕ) (z : Fin n → ℂ) : BoundedDegreeIndex (Fin n) d → ℂ :=
  fun β ↦ ∏ i : Fin n, z i ^ β.1 i

/-- Unfolding lemma for `PaperLib.Optimization.ComplexMoment.complexMonomialVec`. -/
theorem complexMonomialVec_def (d : ℕ) (z : Fin n → ℂ) :
    complexMonomialVec d z = fun β ↦ ∏ i : Fin n, z i ^ β.1 i := by rfl

/-- Component evaluation formula for `PaperLib.Optimization.ComplexMoment.complexMonomialVec`. -/
@[simp, grind =] theorem complexMonomialVec_apply (d : ℕ) (z : Fin n → ℂ)
    (β : BoundedDegreeIndex (Fin n) d) :
    complexMonomialVec d z β = ∏ i : Fin n, z i ^ β.1 i := by rfl

/-- Evaluating `monomial β.1 (1 : ℂ)` at `z` equals `complexMonomialVec d z β`. -/
theorem eval_monomial_eq_complexMonomialVec {d : ℕ} (z : Fin n → ℂ)
    (β : BoundedDegreeIndex (Fin n) d) :
    eval z (monomial β.1 (1 : ℂ)) = complexMonomialVec d z β := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rfl

/-- Product `v_d(z)_β * star (v_d(z)_γ)` equals `evalConj z (monomial (joinExp β.1 γ.1) 1)`. -/
theorem complexMonomialVec_mul_star_complexMonomialVec {d : ℕ} (z : Fin n → ℂ)
    (β γ : BoundedDegreeIndex (Fin n) d) :
    complexMonomialVec d z β * star (complexMonomialVec d z γ) =
      evalConj z (monomial (joinExp β.1 γ.1) 1) := by
  rw [evalConj_monomial_joinExp, one_mul, complexMonomialVec_apply, complexMonomialVec_apply,
    star_prod]
  simp only [star_pow]

/-- The complex Gram polynomial `∑ β, ∑ γ, C (Q β γ) * monomial (joinExp β.1 γ.1) 1` associated to
a matrix `Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ`. -/
noncomputable def complexGramPoly {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ β, ∑ γ, C (Q β γ) * monomial (joinExp β.1 γ.1) 1

/-- Unfolding lemma for `PaperLib.Optimization.ComplexMoment.complexGramPoly`. -/
theorem complexGramPoly_def {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexGramPoly Q = ∑ β, ∑ γ, C (Q β γ) * monomial (joinExp β.1 γ.1) 1 := by rfl

@[simp] theorem complexGramPoly_zero (d : ℕ) :
    complexGramPoly
      (0 : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) = 0 := by
  simp [complexGramPoly_def]

@[simp] theorem complexGramPoly_add {d : ℕ}
    (Q₁ Q₂ : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexGramPoly (Q₁ + Q₂) = complexGramPoly Q₁ + complexGramPoly Q₂ := by
  simp only [complexGramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem complexGramPoly_sub {d : ℕ}
    (Q₁ Q₂ : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexGramPoly (Q₁ - Q₂) = complexGramPoly Q₁ - complexGramPoly Q₂ := by
  simp only [complexGramPoly_def, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem complexGramPoly_smul {d : ℕ} (c : ℂ)
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexGramPoly (c • Q) = c • complexGramPoly Q := by
  simp only [complexGramPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- Real scalar multiplication compatibility of `complexGramPoly`. -/
theorem complexGramPoly_real_smul {d : ℕ} (r : ℝ)
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexGramPoly (r • Q) = r • complexGramPoly Q := by
  have hQ : (r • Q : Matrix _ _ ℂ) = (r : ℂ) • Q := by ext β γ; simp [Complex.real_smul]
  rw [hQ, complexGramPoly_smul, Algebra.smul_def, Algebra.smul_def]
  rfl

/-- `complexGramPoly` commutes with finite sums of matrices. -/
theorem complexGramPoly_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (Q : ι → Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexGramPoly (∑ i ∈ s, Q i) = ∑ i ∈ s, complexGramPoly (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, complexGramPoly_add, ih, Finset.sum_insert ha]

/-- Conjugating `complexGramPoly Q` via `MvPolynomial.conjPoly n` replaces `Q` with `Qᴴ`. -/
@[simp] theorem conjPoly_complexGramPoly {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    conjPoly n (complexGramPoly Q) = complexGramPoly Qᴴ := by
  rw [complexGramPoly_def, complexGramPoly_def, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_mul, conjPoly_monomial_joinExp, star_one, Matrix.conjTranspose_apply]
  congr 1
  refine eq_of_forall_evalConj_eq fun z ↦ by simp

/-- The complex Gram polynomial of a Hermitian matrix is a Hermitian polynomial. -/
theorem isHermitianPoly_complexGramPoly {d : ℕ}
    {Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ}
    (hQ : Q.IsHermitian) : IsHermitianPoly (complexGramPoly Q) := by
  rw [isHermitianPoly_iff, conjPoly_complexGramPoly, hQ.eq]

/-- Every complex Gram polynomial `complexGramPoly Q` of order `d` has total degree at most
`2 * d`. -/
theorem complexGramPoly_totalDegree_le {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    (complexGramPoly Q).totalDegree ≤ 2 * d := by
  rw [complexGramPoly_def]
  refine totalDegree_finset_sum_le Finset.univ _ fun β _ ↦
    totalDegree_finset_sum_le Finset.univ _ fun γ _ ↦ ?_
  calc (C (Q β γ) * monomial (joinExp β.1 γ.1) (1 : ℂ)).totalDegree
      ≤ (C (Q β γ) : MvPolynomial (Fin n ⊕ Fin n) ℂ).totalDegree +
          (monomial (joinExp β.1 γ.1) (1 : ℂ)).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + (joinExp β.1 γ.1).degree := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_monomial_le (joinExp β.1 γ.1) 1) 0
    _ = β.1.degree + γ.1.degree := by rw [zero_add, degree_joinExp]
    _ ≤ d + d := Nat.add_le_add β.2 γ.2
    _ = 2 * d := (two_mul d).symm

/-- Conjugate evaluation of `complexGramPoly Q` equals the sesquilinear quadratic form
`v_d(z) ⬝ᵥ Q *ᵥ star (v_d(z))`. -/
theorem evalConj_complexGramPoly {d : ℕ}
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ)
    (z : Fin n → ℂ) :
    evalConj z (complexGramPoly Q) =
      dotProduct (complexMonomialVec d z) (Q.mulVec (star (complexMonomialVec d z))) := by
  simp only [complexGramPoly_def, map_sum, map_mul, evalConj_C, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← complexMonomialVec_mul_star_complexMonomialVec z β γ]
  simp only [Pi.star_apply]
  ring

/-- The complex Gram polynomial of a rank-one Hermitian outer product `vecMulVec c (star c)` equals
the Hermitian square of the holomorphic polynomial with coefficient vector `c`. -/
theorem complexGramPoly_vecMulVec {d : ℕ} (c : BoundedDegreeIndex (Fin n) d → ℂ) :
    complexGramPoly (Matrix.vecMulVec c (star c)) =
      hermitianSq (∑ β : BoundedDegreeIndex (Fin n) d, C (c β) * monomial β.1 1) := by
  refine eq_of_forall_evalConj_eq fun z ↦ ?_
  rw [evalConj_complexGramPoly, evalConj_hermitianSq, ← Complex.mul_conj, ← Complex.star_def]
  have hev : eval z (∑ β : BoundedDegreeIndex (Fin n) d, C (c β) * monomial β.1 1) =
      ∑ β : BoundedDegreeIndex (Fin n) d, c β * complexMonomialVec d z β := by
    simp only [map_sum, map_mul, eval_C, eval_monomial_eq_complexMonomialVec]
  rw [hev, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [star_mul']; ring

private lemma eq_sum_boundedDegreeIndex_of_totalDegree_le {d : ℕ} {h : MvPolynomial (Fin n) ℂ}
    (hh : h.totalDegree ≤ d) :
    h = ∑ β : BoundedDegreeIndex (Fin n) d, C (h.coeff β.1) * monomial β.1 1 := by
  classical
  have hsub : h.support ⊆
      (Finset.univ : Finset (BoundedDegreeIndex (Fin n) d)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro s hs
    exact Finset.mem_map.mpr
      ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hh⟩, Finset.mem_univ _, rfl⟩
  calc h = ∑ s ∈ h.support, monomial s (h.coeff s) := h.as_sum
    _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex (Fin n) d)).map
          ⟨Subtype.val, Subtype.val_injective⟩, monomial s (h.coeff s) := by
        refine Finset.sum_subset hsub fun s _ hs ↦ ?_
        rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ β : BoundedDegreeIndex (Fin n) d, monomial β.1 (h.coeff β.1) := by
        rw [Finset.sum_map]; rfl
    _ = ∑ β : BoundedDegreeIndex (Fin n) d, C (h.coeff β.1) * monomial β.1 1 :=
        Finset.sum_congr rfl fun β _ ↦ by rw [C_mul_monomial, mul_one]

private lemma totalDegree_sum_boundedDegreeIndex_le {d : ℕ} (c : BoundedDegreeIndex (Fin n) d → ℂ) :
    (∑ β : BoundedDegreeIndex (Fin n) d, C (c β) * monomial β.1 (1 : ℂ)).totalDegree ≤ d := by
  refine totalDegree_finset_sum_le Finset.univ _ fun β _ ↦ ?_
  calc (C (c β) * monomial β.1 (1 : ℂ)).totalDegree
      ≤ (C (c β) : MvPolynomial (Fin n) ℂ).totalDegree +
          (monomial β.1 (1 : ℂ)).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + β.1.degree := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_monomial_le β.1 1) 0
    _ ≤ d := by simpa only [zero_add] using β.2

private lemma posSemidef_sum_complex {ι α : Type*} {s : Finset ι}
    {A : ι → Matrix α α ℂ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

section MatrixOrderTFAE
open scoped MatrixOrder

/-- **Complex Gram-Matrix LMI Characterization of Bounded-Degree HSOS**: for a polynomial
`P : MvPolynomial (Fin n ⊕ Fin n) ℂ` and any half-degree `d : ℕ`, the following are equivalent:
1. `P` is a bounded-degree Hermitian sum of squares of half-degree at most `d`;
2. `P = complexGramPoly Q` for some Hermitian positive semidefinite matrix
   `Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ`;
3. `P = complexGramPoly Q.toMatrix` for some
   `Q ∈ ProperCone.hermPsdCone (BoundedDegreeIndex (Fin n) d)`. -/
theorem isBoundedDegreeHSOS_tfae {d : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    List.TFAE
      [IsBoundedDegreeHSOS d P,
       ∃ Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ,
         Q.PosSemidef ∧ complexGramPoly Q = P,
       ∃ Q ∈ ProperCone.hermPsdCone (BoundedDegreeIndex (Fin n) d),
         complexGramPoly Q.toMatrix = P] := by
  tfae_have 1 → 2 := by
    rintro ⟨k, h, hdeg, rfl⟩
    let c : Fin k → BoundedDegreeIndex (Fin n) d → ℂ := fun i β ↦ (h i).coeff β.1
    refine ⟨∑ i : Fin k, Matrix.vecMulVec (c i) (star (c i)),
      posSemidef_sum_complex fun i _ ↦ Matrix.posSemidef_vecMulVec_self_star (c i), ?_⟩
    rw [complexGramPoly_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [complexGramPoly_vecMulVec, ← eq_sum_boundedDegreeIndex_of_totalDegree_le (hdeg i)]
  tfae_have 2 → 3 := by
    rintro ⟨Q, hQ, rfl⟩
    let Qh : Matrix.HermFrobenius (BoundedDegreeIndex (Fin n) d) :=
      Matrix.HermFrobenius.ofIsHermitian Q hQ.isHermitian
    exact ⟨Qh, ProperCone.mem_hermPsdCone_iff.mpr (by
      simpa only [Qh, Matrix.HermFrobenius.toMatrix_ofIsHermitian] using hQ), rfl⟩
  tfae_have 3 → 2 := by
    rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q.toMatrix, ProperCone.mem_hermPsdCone_iff.mp hQ, rfl⟩
  tfae_have 2 → 1 := by
    rintro ⟨Q, hQ, rfl⟩
    classical
    let R := CFC.sqrt Q
    have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
    have hR_entry : ∀ δ γ, R δ γ = star (R γ δ) := fun δ γ ↦ by
      have h := congrFun (congrFun hR_psd.isHermitian.eq δ) γ
      simpa only [Matrix.conjTranspose_apply] using h.symm
    have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
    have hQ_eq : Q = ∑ δ : BoundedDegreeIndex (Fin n) d,
        Matrix.vecMulVec (fun β ↦ R β δ) (star (fun β ↦ R β δ)) := by
      ext β γ
      rw [← hRR, Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      rw [Matrix.vecMulVec_apply, Pi.star_apply, hR_entry δ γ]
    let e := Fintype.equivFin (BoundedDegreeIndex (Fin n) d)
    refine ⟨Fintype.card (BoundedDegreeIndex (Fin n) d),
      fun j ↦ ∑ β : BoundedDegreeIndex (Fin n) d, C (R β (e.symm j)) * monomial β.1 1,
      fun j ↦ totalDegree_sum_boundedDegreeIndex_le _, ?_⟩
    rw [hQ_eq, complexGramPoly_sum]
    conv_lhs =>
      arg 2
      ext δ
      rw [complexGramPoly_vecMulVec]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  tfae_finish

end MatrixOrderTFAE

/-- A polynomial satisfies `IsBoundedDegreeHSOS d P` iff it admits a Hermitian positive
semidefinite complex Gram matrix `Q`. -/
theorem isBoundedDegreeHSOS_iff_exists_posSemidef {d : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    IsBoundedDegreeHSOS d P ↔
      ∃ Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ,
        Q.PosSemidef ∧ complexGramPoly Q = P :=
  (isBoundedDegreeHSOS_tfae (d := d) P).out 1 2

/-- A polynomial satisfies `IsBoundedDegreeHSOS d P` iff it is the complex Gram polynomial of an
element of `ProperCone.hermPsdCone (BoundedDegreeIndex (Fin n) d)`. -/
theorem isBoundedDegreeHSOS_iff_exists_mem_hermPsdCone {d : ℕ}
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} :
    IsBoundedDegreeHSOS d P ↔
      ∃ Q ∈ ProperCone.hermPsdCone (BoundedDegreeIndex (Fin n) d),
        complexGramPoly Q.toMatrix = P :=
  (isBoundedDegreeHSOS_tfae (d := d) P).out 1 3

/-- The complex Gram polynomial of any positive semidefinite matrix is a bounded-degree HSOS. -/
theorem isBoundedDegreeHSOS_complexGramPoly_of_posSemidef {d : ℕ}
    {Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ}
    (hQ : Q.PosSemidef) : IsBoundedDegreeHSOS d (complexGramPoly Q) :=
  isBoundedDegreeHSOS_iff_exists_posSemidef.mpr ⟨Q, hQ, rfl⟩

end ComplexGramMatrix

end PaperLib.Optimization.ComplexMoment
