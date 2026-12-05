module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Probability.Distributions.MultivariateHermite.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Matrix Representations of Homogeneous Polynomials and Pseudo-Moments

Finite-dimensional tensor-matricization calculus for homogeneous real multivariate polynomials,
linear functionals (pseudo-expectations), mode-symmetric coefficient and moment matrices,
nuclear–spectral Hölder duality, and the orthogonal projector onto the symmetric tensor subspace
$\bigvee^d \mathbb{R}^n \subseteq (\mathbb{R}^n)^{\otimes d}$.

All results are proved under standard Lean axioms.

## Main declarations

- **Tuple multi-indices & multinomial counting**: `tupleMultiIndex` (`_def`, `_apply`),
  `degree_tupleMultiIndex`, `tupleMultiIndex_comp_equiv`,
  `prod_eq_eval_monomial_tupleMultiIndex`, `card_tuples_with_tupleMultiIndex`,
  `card_pairs_tupleMultiIndex_mul_multiFactorial`.
- **Matrix representations & mode symmetry**: `IsPolyMatrixRep` (`_def`, `_iff`, `.eval_eq`,
  `.coeff_eq`, `.isHomogeneous`), `IsMomentMatrixRep` (`_def`, `_iff`, `_of_entry_eq`,
  `.entry_eq_of_isModeSymmetric`), `IsModeSymmetric` (`_def`, `_iff`, `_iff_perm`).
- **Canonical & squaremost coefficient matrices**: `canonicalCoeffMatrix` (`_def`, `_apply`),
  `squaremostCoeffMatrix` (`_def`, `_apply`), `isModeSymmetric_canonicalCoeffMatrix`,
  `isPolyMatrixRep_canonicalCoeffMatrix`,
  `eq_canonicalCoeffMatrix_of_isModeSymmetric_of_isPolyMatrixRep`.
- **Frobenius pairing & $(1, \infty)$-Hölder**: `frobeniusBilin_eq_pseudoExpectation_of_left`,
  `frobeniusBilin_eq_pseudoExpectation_of_right`,
  `abs_pseudoExpectation_le_opNorm_mul_nuclearNorm`.
- **Symmetric tensor subspace & projector**: `symSubspace`, `mem_symSubspace_iff`,
  `symProjectorMatrix` (`_def`, `_apply`), `mulVec_symProjectorMatrix_apply`,
  `symProjectorMatrix_isSymm`, `mulVec_symProjectorMatrix_mem_symSubspace`,
  `mulVec_symProjectorMatrix_of_mem`, `symProjectorMatrix_mul_self`,
  `symProjectorMatrix_transpose_mul_self`.
-/

public section

namespace Optimization.SumOfSquares

open scoped Matrix

/-! ### 1. Tuple Multi-Indices and Multinomial Fiber Counting -/

section TupleMultiIndex

private lemma finsupp_finset_sum_apply {α ι : Type*} (s : Finset α) (f : α → ι →₀ ℕ) (i : ι) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i :=
  map_sum (Finsupp.applyAddHom i) f s

/-- The multi-index counting coordinate multiplicities of a tuple `u : Fin a → Fin n`. -/
noncomputable def tupleMultiIndex {a n : ℕ} (u : Fin a → Fin n) : Fin n →₀ ℕ :=
  ∑ r : Fin a, Finsupp.single (u r) 1

/-- Definitional expansion of `tupleMultiIndex`. -/
theorem tupleMultiIndex_def {a n : ℕ} (u : Fin a → Fin n) :
    tupleMultiIndex u = ∑ r : Fin a, Finsupp.single (u r) 1 := by rfl

/-- The `i`-th coordinate of `tupleMultiIndex u` counts positions `r` with `u r = i`. -/
@[simp] theorem tupleMultiIndex_apply {a n : ℕ} (u : Fin a → Fin n) (i : Fin n) :
    tupleMultiIndex u i = (Finset.univ.filter fun r : Fin a ↦ u r = i).card := by
  rw [tupleMultiIndex_def, finsupp_finset_sum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun r _ ↦ Finsupp.single_apply

/-- The total degree of `tupleMultiIndex u` equals the tuple length `a`. -/
@[simp] theorem degree_tupleMultiIndex {a n : ℕ} (u : Fin a → Fin n) :
    (tupleMultiIndex u).degree = a := by
  rw [tupleMultiIndex_def, map_sum]; simp [Finsupp.degree_single]

/-- Reordering a tuple by a permutation preserves `tupleMultiIndex`. -/
theorem tupleMultiIndex_comp_equiv {a n : ℕ} (u : Fin a → Fin n) (σ : Equiv.Perm (Fin a)) :
    tupleMultiIndex (u ∘ σ) = tupleMultiIndex u := by
  rw [tupleMultiIndex_def, tupleMultiIndex_def]
  exact Fintype.sum_equiv σ (fun r ↦ Finsupp.single (u (σ r)) 1)
    (fun r ↦ Finsupp.single (u r) 1) fun _ ↦ rfl

/-- Evaluating the monomial of `tupleMultiIndex u` at `x` yields `∏ r, x (u r)`. -/
theorem prod_eq_eval_monomial_tupleMultiIndex {a n : ℕ} {R : Type*} [CommSemiring R]
    (u : Fin a → Fin n) (x : Fin n → R) :
    ∏ r : Fin a, x (u r) = MvPolynomial.eval x (MvPolynomial.monomial (tupleMultiIndex u) 1) := by
  induction a with
  | zero => simp [tupleMultiIndex_def]
  | succ a ih =>
    have hsplit : tupleMultiIndex u =
        Finsupp.single (u 0) 1 + tupleMultiIndex (u ∘ Fin.succ) := by
      rw [tupleMultiIndex_def, Fin.sum_univ_succ, tupleMultiIndex_def]; rfl
    have hmul : MvPolynomial.monomial (tupleMultiIndex u) (1 : R) =
        MvPolynomial.monomial (Finsupp.single (u 0) 1) 1 *
          MvPolynomial.monomial (tupleMultiIndex (u ∘ Fin.succ)) 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul, hsplit]
    rw [Fin.prod_univ_succ, hmul, map_mul, MvPolynomial.eval_monomial,
      Finsupp.prod_single_index (h := fun j e ↦ x j ^ e) (pow_zero _), pow_one, one_mul]
    congr 1; exact ih (u ∘ Fin.succ)

private lemma multiFactorial_add_single_one {ι : Type*} (α : ι →₀ ℕ) (i : ι) :
    Finsupp.multiFactorial (α + Finsupp.single i 1) = (α i + 1) * Finsupp.multiFactorial α := by
  classical
  have h := Finsupp.multiChoose_mul_multiFactorial (α := α + Finsupp.single i 1)
    (A := Finsupp.single i 1) le_add_self
  rw [add_tsub_cancel_right, Finsupp.multiChoose_single, Finsupp.multiFactorial_single,
    Nat.factorial_one, mul_one, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.choose_one_right] at h
  exact h.symm

private lemma degree_eq_sum_univ {n : ℕ} (γ : Fin n →₀ ℕ) : γ.degree = ∑ i : Fin n, γ i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi

private lemma tupleMultiIndex_cons {d n : ℕ} (i : Fin n) (v : Fin d → Fin n) :
    tupleMultiIndex (Fin.cons i v) = Finsupp.single i 1 + tupleMultiIndex v := by
  rw [tupleMultiIndex_def, Fin.sum_univ_succ, tupleMultiIndex_def]
  simp [Fin.cons_zero, Fin.cons_succ]

/-- **Multinomial fiber counting**: the number of length-`d` tuples in `Fin n` with multi-index `γ`
of degree `d`, multiplied by `γ.multiFactorial`, equals `d!`. -/
theorem card_tuples_with_tupleMultiIndex {d n : ℕ} (γ : Fin n →₀ ℕ) (hγ : γ.degree = d) :
    (Finset.univ.filter (fun u : Fin d → Fin n ↦ tupleMultiIndex u = γ)).card *
      Finsupp.multiFactorial γ = d.factorial := by
  induction d generalizing γ with
  | zero =>
    have hγ0 : γ = 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.mp (by rw [← degree_eq_sum_univ, hγ]) i (Finset.mem_univ i)
    subst hγ0
    have hflt : Finset.univ.filter (fun u : Fin 0 → Fin n ↦ tupleMultiIndex u = 0) =
        Finset.univ := by ext u; simp [tupleMultiIndex_def]
    rw [hflt, Finset.card_univ, Fintype.card_fun, Finsupp.multiFactorial_zero, Nat.factorial_zero]
    simp
  | succ d ih =>
    let S : Finset (Fin (d + 1) → Fin n) := Finset.univ.filter fun u ↦ tupleMultiIndex u = γ
    have hpart : S.card = ∑ i : Fin n, (S.filter fun u ↦ u 0 = i).card := by
      simpa only [Finset.card_eq_sum_ones] using
        (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := fun u ↦ u 0)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))).symm
    have hfiber : ∀ i : Fin n, (S.filter fun u ↦ u 0 = i).card * Finsupp.multiFactorial γ =
        γ i * d.factorial := fun i ↦ by
      by_cases hi : γ i = 0
      · have hempty : S.filter (fun u ↦ u 0 = i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have h1 : 1 ≤ tupleMultiIndex u i := by
            rw [tupleMultiIndex_apply]
            exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩⟩
          rw [hu.1, hi] at h1; omega
        rw [hempty, Finset.card_empty, hi, zero_mul, zero_mul]
      · have hpos : 0 < γ i := Nat.pos_of_ne_zero hi
        let γ' : Fin n →₀ ℕ := γ - Finsupp.single i 1
        have hle : Finsupp.single i 1 ≤ γ := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using Nat.succ_le_of_lt hpos
          · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
        have hadd : γ' + Finsupp.single i 1 = γ := tsub_add_cancel_of_le hle
        have hdeg' : γ'.degree = d := by
          have hd : (γ' + Finsupp.single i 1).degree = d + 1 := by rw [hadd, hγ]
          rw [map_add, Finsupp.degree_single] at hd; omega
        have hbij : (S.filter fun u ↦ u 0 = i).card =
            (Finset.univ.filter fun v : Fin d → Fin n ↦ tupleMultiIndex v = γ').card := by
          refine Finset.card_bij (fun u _ ↦ u ∘ Fin.succ) ?_ ?_ ?_
          · intro u hu; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hcons : Fin.cons (u 0) (u ∘ Fin.succ) = u := Fin.cons_self_tail u
            have heq : Finsupp.single i 1 + tupleMultiIndex (u ∘ Fin.succ) = γ := by
              rw [← hu.2, ← tupleMultiIndex_cons, hcons, hu.1]
            rw [← hadd, add_comm γ'] at heq; exact add_left_cancel heq
          · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_filter] at hu₁ hu₂
            have htail : Fin.tail u₁ = Fin.tail u₂ := heq
            rw [← Fin.cons_self_tail u₁, ← Fin.cons_self_tail u₂, hu₁.2, hu₂.2, htail]
          · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            refine ⟨Fin.cons i v, ?_, by ext k; simp [Fin.cons_succ]⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero, and_true]
            rw [tupleMultiIndex_cons, hv, add_comm, hadd]
        have hmf : Finsupp.multiFactorial γ = γ i * Finsupp.multiFactorial γ' := by
          have hmf' := multiFactorial_add_single_one γ' i; rw [hadd] at hmf'
          have hγi : γ' i + 1 = γ i := by
            simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using
              congrArg (fun f : Fin n →₀ ℕ ↦ f i) hadd
          rwa [hγi] at hmf'
        rw [hbij, hmf, ← mul_assoc, mul_comm _ (γ i), mul_assoc, ih γ' hdeg']
    calc S.card * Finsupp.multiFactorial γ
        = ∑ i : Fin n, (S.filter fun u ↦ u 0 = i).card * Finsupp.multiFactorial γ := by
            rw [hpart, Finset.sum_mul]
      _ = ∑ i : Fin n, γ i * d.factorial := Finset.sum_congr rfl fun i _ ↦ hfiber i
      _ = (d + 1).factorial := by
            rw [← Finset.sum_mul, ← degree_eq_sum_univ, hγ, Nat.factorial_succ]

private def pairToTupleEquiv (a b n : ℕ) :
    ((Fin a → Fin n) × (Fin b → Fin n)) ≃ (Fin (a + b) → Fin n) where
  toFun p := Sum.elim p.1 p.2 ∘ finSumFinEquiv.symm
  invFun w := (fun r ↦ w (finSumFinEquiv (Sum.inl r)), fun s ↦ w (finSumFinEquiv (Sum.inr s)))
  left_inv p := by ext <;> simp
  right_inv w := by
    ext k
    cases hk : finSumFinEquiv.symm k with
    | inl r =>
      have hk' : k = finSumFinEquiv (Sum.inl r) := by simpa using congrArg finSumFinEquiv hk
      simp [hk']
    | inr s =>
      have hk' : k = finSumFinEquiv (Sum.inr s) := by simpa using congrArg finSumFinEquiv hk
      simp [hk']

private lemma tupleMultiIndex_pairToTupleEquiv {a b n : ℕ}
    (p : (Fin a → Fin n) × (Fin b → Fin n)) :
    tupleMultiIndex (pairToTupleEquiv a b n p) = tupleMultiIndex p.1 + tupleMultiIndex p.2 := by
  rw [tupleMultiIndex_def, tupleMultiIndex_def, tupleMultiIndex_def]
  calc ∑ k : Fin (a + b), Finsupp.single (Sum.elim p.1 p.2 (finSumFinEquiv.symm k)) 1
      = ∑ x : Fin a ⊕ Fin b, Finsupp.single (Sum.elim p.1 p.2 x) 1 :=
          Fintype.sum_equiv finSumFinEquiv.symm _ (fun x ↦ Finsupp.single (Sum.elim p.1 p.2 x) 1)
            fun _ ↦ rfl
    _ = _ := Fintype.sum_sum_type _

/-- **Pair multinomial fiber counting**: the number of pairs `(u, v)` of lengths `(a, b)` with
combined multi-index `γ` of degree `a + b`, multiplied by `γ.multiFactorial`, equals `(a + b)!`. -/
theorem card_pairs_tupleMultiIndex_mul_multiFactorial {a b n : ℕ} (γ : Fin n →₀ ℕ)
    (hγ : γ.degree = a + b) :
    (Finset.univ.filter (fun p : (Fin a → Fin n) × (Fin b → Fin n) ↦
      tupleMultiIndex p.1 + tupleMultiIndex p.2 = γ)).card * Finsupp.multiFactorial γ =
      (a + b).factorial := by
  have hcard : (Finset.univ.filter (fun p : (Fin a → Fin n) × (Fin b → Fin n) ↦
      tupleMultiIndex p.1 + tupleMultiIndex p.2 = γ)).card =
      (Finset.univ.filter (fun w : Fin (a + b) → Fin n ↦ tupleMultiIndex w = γ)).card := by
    refine Finset.card_bij (fun p _ ↦ pairToTupleEquiv a b n p) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [tupleMultiIndex_pairToTupleEquiv, hp]
    · intro _ _ _ _ h; exact (pairToTupleEquiv a b n).injective h
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨(pairToTupleEquiv a b n).symm w, ?_, (pairToTupleEquiv a b n).apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← tupleMultiIndex_pairToTupleEquiv, (pairToTupleEquiv a b n).apply_symm_apply, hw]
  rw [hcard]; exact card_tuples_with_tupleMultiIndex γ hγ

end TupleMultiIndex

/-! ### 2. Polynomial, Moment, and Mode-Symmetric Matrix Representations -/

section MatrixReps

variable {a b n : ℕ}

/-- `M` is an `(a, b)`-shaped matrix representation of the homogeneous polynomial `p` when
`∑ u, ∑ v, C (M u v) * monomial (tupleMultiIndex u + tupleMultiIndex v) 1 = p`. -/
def IsPolyMatrixRep (M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∑ u : Fin a → Fin n, ∑ v : Fin b → Fin n,
    MvPolynomial.C (M u v) * MvPolynomial.monomial (tupleMultiIndex u + tupleMultiIndex v) 1 = p

/-- Definitional expansion of `IsPolyMatrixRep`. -/
theorem isPolyMatrixRep_def (M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    IsPolyMatrixRep M p ↔ ∑ u : Fin a → Fin n, ∑ v : Fin b → Fin n,
      MvPolynomial.C (M u v) *
        MvPolynomial.monomial (tupleMultiIndex u + tupleMultiIndex v) 1 = p := by rfl

/-- Characterization of `IsPolyMatrixRep`. -/
theorem isPolyMatrixRep_iff (M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    IsPolyMatrixRep M p ↔ ∑ u : Fin a → Fin n, ∑ v : Fin b → Fin n,
      MvPolynomial.C (M u v) *
        MvPolynomial.monomial (tupleMultiIndex u + tupleMultiIndex v) 1 = p := by rfl

/-- Evaluating a polynomial represented by `M` at `x` yields the bilinear tensor contraction. -/
theorem IsPolyMatrixRep.eval_eq {M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} (h : IsPolyMatrixRep M p) (x : Fin n → ℝ) :
    MvPolynomial.eval x p = ∑ u : Fin a → Fin n, ∑ v : Fin b → Fin n,
      M u v * (∏ r : Fin a, x (u r)) * (∏ s : Fin b, x (v s)) := by
  rw [← (isPolyMatrixRep_iff M p).mp h, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmul : MvPolynomial.monomial (tupleMultiIndex u + tupleMultiIndex v) (1 : ℝ) =
      MvPolynomial.monomial (tupleMultiIndex u) 1 * MvPolynomial.monomial (tupleMultiIndex v) 1 :=
    by rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmul, map_mul, map_mul, MvPolynomial.eval_C, ← prod_eq_eval_monomial_tupleMultiIndex,
    ← prod_eq_eval_monomial_tupleMultiIndex, mul_assoc]

/-- The `γ`-coefficient of a polynomial represented by `M` is the fiber sum of `M u v`. -/
theorem IsPolyMatrixRep.coeff_eq {M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} (h : IsPolyMatrixRep M p) (γ : Fin n →₀ ℕ) :
    p.coeff γ = ∑ q ∈ Finset.univ.filter (fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
      tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ), M q.1 q.2 := by
  rw [← (isPolyMatrixRep_iff M p).mp h]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite,
    mul_one, mul_zero]
  rw [← Fintype.sum_prod_type', Finset.sum_filter]

/-- Every polynomial admitting an `(a, b)`-shaped matrix representation is homogeneous of degree
`a + b`. -/
theorem IsPolyMatrixRep.isHomogeneous {M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} (h : IsPolyMatrixRep M p) : p.IsHomogeneous (a + b) := by
  rw [← (isPolyMatrixRep_iff M p).mp h]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
  have hdeg : (tupleMultiIndex u + tupleMultiIndex v).degree = a + b := by
    rw [map_add, degree_tupleMultiIndex, degree_tupleMultiIndex]
  exact (MvPolynomial.isHomogeneous_monomial (1 : ℝ) hdeg).C_mul (M u v)

/-- `V` is an `(a, b)`-shaped moment matrix representation of `L` when for every degree-`(a + b)`
multi-index `γ`, the fiber average of `V q.1 q.2` equals `L (monomial γ 1)`. -/
def IsMomentMatrixRep (V : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ)
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ γ : Fin n →₀ ℕ, γ.degree = a + b →
    ∑ q ∈ Finset.univ.filter (fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
      tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ), V q.1 q.2 =
      ((Finset.univ.filter (fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
        tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ)).card : ℝ) *
        L (MvPolynomial.monomial γ 1)

/-- Definitional expansion of `IsMomentMatrixRep`. -/
theorem isMomentMatrixRep_def (V : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ)
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsMomentMatrixRep V L ↔ ∀ γ : Fin n →₀ ℕ, γ.degree = a + b →
      ∑ q ∈ Finset.univ.filter (fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
        tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ), V q.1 q.2 =
        ((Finset.univ.filter (fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
          tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ)).card : ℝ) *
          L (MvPolynomial.monomial γ 1) := by rfl

/-- Characterization of `IsMomentMatrixRep`. -/
theorem isMomentMatrixRep_iff (V : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ)
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    IsMomentMatrixRep V L ↔ ∀ γ : Fin n →₀ ℕ, γ.degree = a + b →
      ∑ q ∈ Finset.univ.filter (fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
        tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ), V q.1 q.2 =
        ((Finset.univ.filter (fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
          tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ)).card : ℝ) *
          L (MvPolynomial.monomial γ 1) := by rfl

/-- A matrix with entries `V u v = L (monomial (tupleMultiIndex u + tupleMultiIndex v) 1)` is a
moment matrix representation of `L`. -/
theorem isMomentMatrixRep_of_entry_eq {V : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ}
    {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (h : ∀ u v, V u v = L (MvPolynomial.monomial (tupleMultiIndex u + tupleMultiIndex v) 1)) :
    IsMomentMatrixRep V L := fun γ _ ↦ by
  rw [Finset.sum_congr rfl fun q hq ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq; rw [h, hq],
    Finset.sum_const, nsmul_eq_mul]

/-- A matrix `M` is mode-symmetric when `M u v` depends only on
`tupleMultiIndex u + tupleMultiIndex v`. -/
def IsModeSymmetric (M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ) : Prop :=
  ∀ u₁ u₂ v₁ v₂, tupleMultiIndex u₁ + tupleMultiIndex v₁ =
    tupleMultiIndex u₂ + tupleMultiIndex v₂ → M u₁ v₁ = M u₂ v₂

/-- Definitional expansion of `IsModeSymmetric`. -/
theorem isModeSymmetric_def (M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ) :
    IsModeSymmetric M ↔ ∀ u₁ u₂ v₁ v₂, tupleMultiIndex u₁ + tupleMultiIndex v₁ =
      tupleMultiIndex u₂ + tupleMultiIndex v₂ → M u₁ v₁ = M u₂ v₂ := by rfl

/-- Characterization of `IsModeSymmetric`. -/
theorem isModeSymmetric_iff (M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ) :
    IsModeSymmetric M ↔ ∀ u₁ u₂ v₁ v₂, tupleMultiIndex u₁ + tupleMultiIndex v₁ =
      tupleMultiIndex u₂ + tupleMultiIndex v₂ → M u₁ v₁ = M u₂ v₂ := by rfl

private lemma sum_single_sum_elim (u : Fin a → Fin n) (v : Fin b → Fin n) :
    ∑ x : Fin a ⊕ Fin b, Finsupp.single (Sum.elim u v x) 1 =
      tupleMultiIndex u + tupleMultiIndex v := by
  rw [Fintype.sum_sum_type, tupleMultiIndex_def, tupleMultiIndex_def]; rfl

/-- Mode symmetry is equivalent to invariance under all permutations
`σ : Equiv.Perm (Fin a ⊕ Fin b)` acting on `Sum.elim u v`. -/
theorem isModeSymmetric_iff_perm (M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ) :
    IsModeSymmetric M ↔
      ∀ (σ : Equiv.Perm (Fin a ⊕ Fin b)) (u : Fin a → Fin n) (v : Fin b → Fin n),
        M (fun r ↦ Sum.elim u v (σ (Sum.inl r))) (fun s ↦ Sum.elim u v (σ (Sum.inr s))) =
          M u v := by
  constructor
  · intro hM σ u v; apply hM
    rw [← sum_single_sum_elim, ← sum_single_sum_elim]
    have hcomp : Sum.elim (fun r ↦ Sum.elim u v (σ (Sum.inl r)))
        (fun s ↦ Sum.elim u v (σ (Sum.inr s))) = Sum.elim u v ∘ σ :=
      funext fun x ↦ by rcases x with r | s <;> rfl
    rw [hcomp]
    exact Fintype.sum_equiv σ (fun x ↦ Finsupp.single (Sum.elim u v (σ x)) 1)
      (fun x ↦ Finsupp.single (Sum.elim u v x) 1) fun _ ↦ rfl
  · intro hperm u₁ u₂ v₁ v₂ hmul
    let f₁ : Fin a ⊕ Fin b → Fin n := Sum.elim u₁ v₁
    let f₂ : Fin a ⊕ Fin b → Fin n := Sum.elim u₂ v₂
    have hcard : ∀ i : Fin n, Fintype.card {x : Fin a ⊕ Fin b // f₁ x = i} =
        Fintype.card {x : Fin a ⊕ Fin b // f₂ x = i} := fun i ↦ by
      have hi := congrArg (fun g : Fin n →₀ ℕ ↦ g i)
        (by rw [sum_single_sum_elim, sum_single_sum_elim, hmul] :
          ∑ x : Fin a ⊕ Fin b, Finsupp.single (f₁ x) 1 =
            ∑ x : Fin a ⊕ Fin b, Finsupp.single (f₂ x) 1)
      rw [finsupp_finset_sum_apply, finsupp_finset_sum_apply] at hi
      simp only [Finsupp.single_apply] at hi
      rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
      exact hi
    let e : ∀ i : Fin n, {x : Fin a ⊕ Fin b // f₁ x = i} ≃ {x : Fin a ⊕ Fin b // f₂ x = i} :=
      fun i ↦ Fintype.equivOfCardEq (hcard i)
    let σ : Equiv.Perm (Fin a ⊕ Fin b) :=
      (Equiv.sigmaFiberEquiv f₁).symm.trans ((Equiv.sigmaCongrRight e).trans
        (Equiv.sigmaFiberEquiv f₂))
    have hσ : ∀ x : Fin a ⊕ Fin b, f₂ (σ x) = f₁ x := fun x ↦ (e (f₁ x) ⟨x, rfl⟩).2
    have h1 : (fun r ↦ Sum.elim u₂ v₂ (σ (Sum.inl r))) = u₁ := funext fun r ↦ hσ (Sum.inl r)
    have h2 : (fun s ↦ Sum.elim u₂ v₂ (σ (Sum.inr s))) = v₁ := funext fun s ↦ hσ (Sum.inr s)
    rw [← h1, ← h2]; exact hperm σ u₂ v₂

/-- A mode-symmetric moment matrix representation of `L` has exact entries
`V u v = L (monomial (tupleMultiIndex u + tupleMultiIndex v) 1)`. -/
theorem IsMomentMatrixRep.entry_eq_of_isModeSymmetric
    {V : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ} {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hV : IsMomentMatrixRep V L) (hsym : IsModeSymmetric V)
    (u : Fin a → Fin n) (v : Fin b → Fin n) :
    V u v = L (MvPolynomial.monomial (tupleMultiIndex u + tupleMultiIndex v) 1) := by
  let γ : Fin n →₀ ℕ := tupleMultiIndex u + tupleMultiIndex v
  let F := Finset.univ.filter fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
    tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ
  have hdeg : γ.degree = a + b := by rw [map_add, degree_tupleMultiIndex, degree_tupleMultiIndex]
  have hconst : ∑ q ∈ F, V q.1 q.2 = (F.card : ℝ) * V u v := by
    rw [Finset.sum_congr rfl fun q hq ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hq; exact hsym q.1 u q.2 v hq,
      Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨(u, v), by simp [F, γ]⟩
  exact mul_left_cancel₀ hpos.ne' (hconst.symm.trans (hV γ hdeg))

end MatrixReps

/-! ### 3. Canonical and Squaremost Coefficient Matrices -/

section CanonicalCoeffMatrix

/-- The canonical mode-symmetric `(a, b)`-shaped coefficient matrix of `p`. -/
noncomputable def canonicalCoeffMatrix {n : ℕ} (a b : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ :=
  Matrix.of fun u v ↦ ((Finsupp.multiFactorial (tupleMultiIndex u + tupleMultiIndex v) : ℝ) /
    ((a + b).factorial : ℝ)) * p.coeff (tupleMultiIndex u + tupleMultiIndex v)

/-- Definitional expansion of `canonicalCoeffMatrix`. -/
theorem canonicalCoeffMatrix_def {n : ℕ} (a b : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    canonicalCoeffMatrix a b p = Matrix.of fun u v ↦
      ((Finsupp.multiFactorial (tupleMultiIndex u + tupleMultiIndex v) : ℝ) /
        ((a + b).factorial : ℝ)) * p.coeff (tupleMultiIndex u + tupleMultiIndex v) := by rfl

/-- Entry formula for `canonicalCoeffMatrix`. -/
@[simp] theorem canonicalCoeffMatrix_apply {n : ℕ} (a b : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (u : Fin a → Fin n) (v : Fin b → Fin n) :
    canonicalCoeffMatrix a b p u v =
      ((Finsupp.multiFactorial (tupleMultiIndex u + tupleMultiIndex v) : ℝ) /
        ((a + b).factorial : ℝ)) * p.coeff (tupleMultiIndex u + tupleMultiIndex v) := by rfl

/-- The squaremost canonical coefficient matrix of `p`, of shape `(⌊d / 2⌋, ⌈d / 2⌉)`. -/
noncomputable def squaremostCoeffMatrix {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    Matrix (Fin (d / 2) → Fin n) (Fin ((d + 1) / 2) → Fin n) ℝ :=
  canonicalCoeffMatrix (d / 2) ((d + 1) / 2) p

/-- Definitional expansion of `squaremostCoeffMatrix`. -/
theorem squaremostCoeffMatrix_def {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    squaremostCoeffMatrix d p = canonicalCoeffMatrix (d / 2) ((d + 1) / 2) p := by rfl

/-- Entry formula for `squaremostCoeffMatrix`. -/
@[simp] theorem squaremostCoeffMatrix_apply {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (u : Fin (d / 2) → Fin n) (v : Fin ((d + 1) / 2) → Fin n) :
    squaremostCoeffMatrix d p u v =
      ((Finsupp.multiFactorial (tupleMultiIndex u + tupleMultiIndex v) : ℝ) /
        (d.factorial : ℝ)) *
        p.coeff (tupleMultiIndex u + tupleMultiIndex v) := by
  have hd : d / 2 + (d + 1) / 2 = d := by omega
  rw [squaremostCoeffMatrix_def, canonicalCoeffMatrix_apply, hd]

/-- `canonicalCoeffMatrix a b p` is always mode-symmetric. -/
theorem isModeSymmetric_canonicalCoeffMatrix {n : ℕ} (a b : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    IsModeSymmetric (canonicalCoeffMatrix a b p) := fun _ _ _ _ h ↦ by
  simp only [canonicalCoeffMatrix_apply, h]

private lemma card_fiber_mul_ratio_eq_one {a b n : ℕ} (γ : Fin n →₀ ℕ) (hγ : γ.degree = a + b) :
    ((Finset.univ.filter fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
      tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ).card : ℝ) *
      ((Finsupp.multiFactorial γ : ℝ) / ((a + b).factorial : ℝ)) = 1 := by
  have hcnt : ((Finset.univ.filter fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
      tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ).card : ℝ) * (Finsupp.multiFactorial γ : ℝ) =
      ((a + b).factorial : ℝ) := by
    exact_mod_cast card_pairs_tupleMultiIndex_mul_multiFactorial (a := a) (b := b) γ hγ
  have hfac : ((a + b).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (a + b)
  rw [← mul_div_assoc, hcnt, div_self hfac]

/-- For `p` homogeneous of degree `a + b`, `canonicalCoeffMatrix a b p` represents `p`. -/
theorem isPolyMatrixRep_canonicalCoeffMatrix {n : ℕ} (a b : ℕ) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous (a + b)) : IsPolyMatrixRep (canonicalCoeffMatrix a b p) p := by
  rw [isPolyMatrixRep_iff]; ext γ
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite,
    mul_one, mul_zero]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  let F := Finset.univ.filter fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
    tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ
  change ∑ q ∈ F, canonicalCoeffMatrix a b p q.1 q.2 = p.coeff γ
  by_cases hdeg : γ.degree = a + b
  · rw [Finset.sum_congr rfl fun q hq ↦ by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [canonicalCoeffMatrix_apply, hq], Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      card_fiber_mul_ratio_eq_one γ hdeg, one_mul]
  · have hempty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqdeg : (tupleMultiIndex q.1 + tupleMultiIndex q.2).degree = a + b := by
        rw [map_add, degree_tupleMultiIndex, degree_tupleMultiIndex]
      rw [hq] at hqdeg; exact hdeg hqdeg
    rw [hempty, Finset.sum_empty, hp.coeff_eq_zero hdeg]

/-- **Uniqueness of mode-symmetric matrix representations**: any mode-symmetric matrix
representation of `p` equals `canonicalCoeffMatrix a b p`. -/
theorem eq_canonicalCoeffMatrix_of_isModeSymmetric_of_isPolyMatrixRep {a b n : ℕ}
    {M : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hsym : IsModeSymmetric M) (hrep : IsPolyMatrixRep M p) :
    M = canonicalCoeffMatrix a b p := by
  ext u v
  let γ : Fin n →₀ ℕ := tupleMultiIndex u + tupleMultiIndex v
  let F := Finset.univ.filter fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦
    tupleMultiIndex q.1 + tupleMultiIndex q.2 = γ
  have hdeg : γ.degree = a + b := by rw [map_add, degree_tupleMultiIndex, degree_tupleMultiIndex]
  have hcoeff : p.coeff γ = (F.card : ℝ) * M u v := by
    rw [hrep.coeff_eq γ, Finset.sum_congr rfl fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq; exact hsym q.1 u q.2 v hq,
      Finset.sum_const, nsmul_eq_mul]
  rw [canonicalCoeffMatrix_apply]
  change M u v = ((Finsupp.multiFactorial γ : ℝ) / ((a + b).factorial : ℝ)) * p.coeff γ
  rw [hcoeff, ← mul_assoc, mul_comm _ (F.card : ℝ), card_fiber_mul_ratio_eq_one γ hdeg, one_mul]

end CanonicalCoeffMatrix

/-! ### 4. Frobenius Inner Product and $(1, \infty)$-Hölder Duality -/

section FrobeniusHolder

variable {a b n : ℕ} {M V : Matrix (Fin a → Fin n) (Fin b → Fin n) ℝ}
  {p : MvPolynomial (Fin n) ℝ} {L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}

/-- If `M` is a mode-symmetric representation of `p` and `V` represents the moments of `L`, then
`Matrix.frobeniusBilin _ _ M V = L p`. -/
theorem frobeniusBilin_eq_pseudoExpectation_of_left
    (hM : IsPolyMatrixRep M p) (hV : IsMomentMatrixRep V L) (hsym : IsModeSymmetric M) :
    Matrix.frobeniusBilin (Fin a → Fin n) (Fin b → Fin n) M V = L p := by
  let g : (Fin a → Fin n) × (Fin b → Fin n) → (Fin n →₀ ℕ) :=
    fun q ↦ tupleMultiIndex q.1 + tupleMultiIndex q.2
  let S : Finset (Fin n →₀ ℕ) := Finset.univ.image g
  have hMcan := eq_canonicalCoeffMatrix_of_isModeSymmetric_of_isPolyMatrixRep hsym hM
  have hlhs : Matrix.frobeniusBilin (Fin a → Fin n) (Fin b → Fin n) M V =
      ∑ γ ∈ S, p.coeff γ * L (MvPolynomial.monomial γ 1) := by
    rw [Matrix.frobeniusBilin_apply, ← Fintype.sum_prod_type',
      ← Finset.sum_fiberwise_of_maps_to (t := S) (g := g)
        (fun q _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ q))]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rcases Finset.mem_image.mp hγ with ⟨q₀, _, rfl⟩
    have hdeg : (g q₀).degree = a + b := by
      rw [map_add, degree_tupleMultiIndex, degree_tupleMultiIndex]
    let F := Finset.univ.filter fun q : (Fin a → Fin n) × (Fin b → Fin n) ↦ g q = g q₀
    calc ∑ q ∈ F, M q.1 q.2 * V q.1 q.2
        = ∑ q ∈ F, (((Finsupp.multiFactorial (g q₀) : ℝ) / ((a + b).factorial : ℝ)) *
            p.coeff (g q₀)) * V q.1 q.2 := Finset.sum_congr rfl fun q hq ↦ by
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              dsimp only [g] at hq; rw [hMcan, canonicalCoeffMatrix_apply, hq]
      _ = (((Finsupp.multiFactorial (g q₀) : ℝ) / ((a + b).factorial : ℝ)) * p.coeff (g q₀)) *
            ((F.card : ℝ) * L (MvPolynomial.monomial (g q₀) 1)) := by
              rw [← Finset.mul_sum, hV (g q₀) hdeg]
      _ = ((F.card : ℝ) * ((Finsupp.multiFactorial (g q₀) : ℝ) / ((a + b).factorial : ℝ))) *
            (p.coeff (g q₀) * L (MvPolynomial.monomial (g q₀) 1)) := by ring
      _ = p.coeff (g q₀) * L (MvPolynomial.monomial (g q₀) 1) := by
            rw [card_fiber_mul_ratio_eq_one (g q₀) hdeg, one_mul]
  have hrhs : L p = ∑ γ ∈ S, p.coeff γ * L (MvPolynomial.monomial γ 1) := by
    conv_lhs => rw [← (isPolyMatrixRep_iff M p).mp hM]
    rw [map_sum]
    simp_rw [map_sum, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_fiberwise_of_maps_to (t := S) (g := g)
        (fun q _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ q))]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hM.coeff_eq γ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq; rw [hq]
  exact hlhs.trans hrhs.symm

/-- If `M` represents `p` and `V` is a mode-symmetric moment matrix representation of `L`, then
`Matrix.frobeniusBilin _ _ M V = L p`. -/
theorem frobeniusBilin_eq_pseudoExpectation_of_right
    (hM : IsPolyMatrixRep M p) (hV : IsMomentMatrixRep V L) (hsym : IsModeSymmetric V) :
    Matrix.frobeniusBilin (Fin a → Fin n) (Fin b → Fin n) M V = L p := by
  rw [Matrix.frobeniusBilin_apply, ← (isPolyMatrixRep_iff M p).mp hM, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, hV.entry_eq_of_isModeSymmetric hsym u v]

/-- **$(1, \infty)$-Hölder bound for pseudo-expectations**: if `M` represents `p`, `V` represents
the `(a, b)`-moments of `L`, and at least one of `M` or `V` is mode-symmetric, then
`|L p| ≤ ‖M‖_op * ‖V‖_*`. -/
theorem abs_pseudoExpectation_le_opNorm_mul_nuclearNorm
    (hM : IsPolyMatrixRep M p) (hV : IsMomentMatrixRep V L)
    (hsym : IsModeSymmetric M ∨ IsModeSymmetric V) :
    |L p| ≤ @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm M * Matrix.nuclearNorm V := by
  have heq : L p = Matrix.frobeniusBilin (Fin a → Fin n) (Fin b → Fin n) M V :=
    hsym.elim (fun h ↦ (frobeniusBilin_eq_pseudoExpectation_of_left hM hV h).symm)
      (fun h ↦ (frobeniusBilin_eq_pseudoExpectation_of_right hM hV h).symm)
  rw [heq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
  exact Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm M V

end FrobeniusHolder

/-! ### 5. Symmetric Tensor Subspace and Orthogonal Projector -/

section SymmetricProjector

/-- The symmetric tensor subspace `⋁^d ℝ^n ⊆ (ℝ^n)^{⊗ d}` of permutation-invariant tensors. -/
def symSubspace (n d : ℕ) : Submodule ℝ ((Fin d → Fin n) → ℝ) where
  carrier := {v | ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → Fin n), v (u ∘ σ) = v u}
  add_mem' ha hb σ u := by simp [ha σ u, hb σ u]
  zero_mem' _ _ := rfl
  smul_mem' c _ hv σ u := by simp [hv σ u]

/-- Membership characterization for `symSubspace n d`. -/
@[simp] theorem mem_symSubspace_iff {n d : ℕ} {v : (Fin d → Fin n) → ℝ} :
    v ∈ symSubspace n d ↔ ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → Fin n), v (u ∘ σ) = v u := by
  rfl

/-- The orthogonal projector matrix `(1 / d!) ∑_{π ∈ S_d} P_d(π)` onto `symSubspace n d`. -/
noncomputable def symProjectorMatrix (n d : ℕ) : Matrix (Fin d → Fin n) (Fin d → Fin n) ℝ :=
  Matrix.of fun u w ↦
    ((d.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin d), if u ∘ π = w then (1 : ℝ) else 0

/-- Definitional expansion of `symProjectorMatrix`. -/
theorem symProjectorMatrix_def (n d : ℕ) :
    symProjectorMatrix n d = Matrix.of fun u w ↦
      ((d.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin d), if u ∘ π = w then (1 : ℝ) else 0 := by
  rfl

/-- Entry formula for `symProjectorMatrix`. -/
@[simp] theorem symProjectorMatrix_apply (n d : ℕ) (u w : Fin d → Fin n) :
    symProjectorMatrix n d u w =
      ((d.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin d), if u ∘ π = w then (1 : ℝ) else 0 := by
  rfl

/-- Action of `symProjectorMatrix n d` on `v`: coordinatewise average over `S_d`. -/
theorem mulVec_symProjectorMatrix_apply (n d : ℕ) (v : (Fin d → Fin n) → ℝ)
    (u : Fin d → Fin n) :
    (symProjectorMatrix n d).mulVec v u =
      ((d.factorial : ℝ)⁻¹) * ∑ π : Equiv.Perm (Fin d), v (u ∘ π) := by
  simp only [Matrix.mulVec, dotProduct, symProjectorMatrix_apply, mul_assoc, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun π _ ↦ by simp

/-- `symProjectorMatrix n d` is symmetric. -/
theorem symProjectorMatrix_isSymm (n d : ℕ) : (symProjectorMatrix n d).IsSymm := by
  ext u w; simp only [Matrix.transpose_apply, symProjectorMatrix_apply]; congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin d))) _ _ fun π ↦ ?_
  have hiff : w ∘ π = u ↔ u ∘ (π⁻¹ : Equiv.Perm (Fin d)) = w :=
    ⟨fun h ↦ by ext k; rw [← h]; simp, fun h ↦ by ext k; rw [← h]; simp⟩
  simp only [Equiv.inv_apply, hiff]

/-- Every vector in the image of `symProjectorMatrix n d` belongs to `symSubspace n d`. -/
theorem mulVec_symProjectorMatrix_mem_symSubspace (n d : ℕ) (v : (Fin d → Fin n) → ℝ) :
    (symProjectorMatrix n d).mulVec v ∈ symSubspace n d := by
  rw [mem_symSubspace_iff]; intro σ u
  rw [mulVec_symProjectorMatrix_apply, mulVec_symProjectorMatrix_apply]
  congr 1; exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl

/-- `symProjectorMatrix n d` fixes every vector in `symSubspace n d`. -/
theorem mulVec_symProjectorMatrix_of_mem {n d : ℕ} {v : (Fin d → Fin n) → ℝ}
    (hv : v ∈ symSubspace n d) : (symProjectorMatrix n d).mulVec v = v := by
  ext u; rw [mulVec_symProjectorMatrix_apply]
  have hsum : ∑ π : Equiv.Perm (Fin d), v (u ∘ π) = (d.factorial : ℝ) * v u := by
    rw [Finset.sum_congr rfl fun π _ ↦ hv π u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_perm, Fintype.card_fin]
  have hfac : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- `symProjectorMatrix n d` is idempotent: `sym * sym = sym`. -/
theorem symProjectorMatrix_mul_self (n d : ℕ) :
    symProjectorMatrix n d * symProjectorMatrix n d = symProjectorMatrix n d := by
  ext u w
  have hcol := mulVec_symProjectorMatrix_of_mem
    (mulVec_symProjectorMatrix_mem_symSubspace n d (Pi.single w (1 : ℝ)))
  rw [Matrix.mulVec_mulVec] at hcol
  simpa [Matrix.mulVec_single, Matrix.col_apply] using congrFun hcol u

/-- Orthogonality of the symmetric projector: `symᵀ * sym = sym`. -/
theorem symProjectorMatrix_transpose_mul_self (n d : ℕ) :
    (symProjectorMatrix n d)ᵀ * symProjectorMatrix n d = symProjectorMatrix n d := by
  rw [(symProjectorMatrix_isSymm n d).eq, symProjectorMatrix_mul_self]

end SymmetricProjector

end Optimization.SumOfSquares
