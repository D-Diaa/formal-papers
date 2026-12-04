/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.WeisfeilerLeman.Defs
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Bilinear Polynomial Matrices, Classical Weisfeiler--Leman Refinement, and Stabilization Bounds

Algebraic and iterative theory of the classical 2-dimensional Weisfeiler--Leman (`2-WL`) algorithm
on pair colorings `X : Matrix V V α` over a finite vertex type `V`:

1. **Noncommutative and commutative bilinear walk-polynomial matrices**
   (`PaperLib.WeisfeilerLeman.ncVarMatrix`, `PaperLib.WeisfeilerLeman.ncProductMatrix`,
   `PaperLib.WeisfeilerLeman.leftCommVarMatrix`, `PaperLib.WeisfeilerLeman.rightCommVarMatrix`,
   `PaperLib.WeisfeilerLeman.commProductMatrix`, `PaperLib.WeisfeilerLeman.pairMonomial`):
   given `X : Matrix V V α`, the noncommutative variable matrix `ncVarMatrix X` over
   `FreeAlgebra ℤ α` has square `ncProductMatrix X`, while the left and right commutative variable
   matrices `leftCommVarMatrix X` and `rightCommVarMatrix X` over `MvPolynomial (α ⊕ α) ℤ` have
   bilinear product `commProductMatrix X`. Both products encode the 2-step walk counts
   `walkColorCount X r s u v` as monomial coefficients, induce the exact same color-class
   partition `colorClasses (ncProductMatrix X) = colorClasses (commProductMatrix X)`, and have
   total degree at most `2`.
2. **Canonical partition matrix, order-preserving renumbering, and classical WL iteration**
   (`PaperLib.WeisfeilerLeman.canonicalPartitionMatrix`,
   `PaperLib.WeisfeilerLeman.renumberColoring`, `PaperLib.WeisfeilerLeman.wlStep`,
   `PaperLib.WeisfeilerLeman.wlIter`):
   `canonicalPartitionMatrix X` maps `(u, v)` to its color class `colorClassOf X (X u v)`, turning
   partition equality into matrix equality; `renumberColoring X` canonically renumbers any
   linearly ordered coloring into `{0, ..., numColorClasses X - 1}` while preserving `<` and
   `colorClasses`; `wlStep X` performs one classical Weisfeiler--Leman refinement step, and
   `wlIter k X` iterates `wlStep` starting from the canonical rainbow preprocessing at `k = 0`.
3. **Fixed-point characterization, finite stabilization, coherent closure, and worst-case bounds**
   (`PaperLib.WeisfeilerLeman.wlStabilizationTime`, `PaperLib.WeisfeilerLeman.maxWlIterations`):
   coherent colorings are precisely the rainbow fixed points of `wlStep`. On any finite vertex
   type `V`, `wlIter k X` stabilizes in at most `|V|^2` steps to the coherent closure of `X`. The
   worst-case `n`-vertex iteration bound `maxWlIterations n` satisfies
   `maxWlIterations n ≤ n ^ 2`, `maxWlIterations 0 = 0`, `maxWlIterations 1 = 0`, and
   `1 ≤ maxWlIterations n` for all `n ≥ 2`.

## Main declarations

* `PaperLib.WeisfeilerLeman.ncVarMatrix`, `PaperLib.WeisfeilerLeman.ncProductMatrix`
* `PaperLib.WeisfeilerLeman.leftCommVarMatrix`, `PaperLib.WeisfeilerLeman.rightCommVarMatrix`,
  `PaperLib.WeisfeilerLeman.commProductMatrix`, `PaperLib.WeisfeilerLeman.pairMonomial`,
  `PaperLib.WeisfeilerLeman.coeff_pairMonomial_commProductMatrix`
* `PaperLib.WeisfeilerLeman.commProductMatrix_apply_eq_iff_forall_walkColorCount`,
  `PaperLib.WeisfeilerLeman.ncProductMatrix_apply_eq_iff_forall_walkColorCount`,
  `PaperLib.WeisfeilerLeman.ncProductMatrix_apply_eq_iff_commProductMatrix_apply_eq`,
  `PaperLib.WeisfeilerLeman.colorClasses_ncProductMatrix_eq_commProductMatrix`,
  `PaperLib.WeisfeilerLeman.colorClasses_commProductMatrix_eq_of_colorClasses_eq`,
  `PaperLib.WeisfeilerLeman.totalDegree_commProductMatrix_apply_le`,
  `PaperLib.WeisfeilerLeman.totalDegree_commProductMatrix_sub_le`
* `PaperLib.WeisfeilerLeman.canonicalPartitionMatrix`,
  `PaperLib.WeisfeilerLeman.colorClasses_canonicalPartitionMatrix`,
  `PaperLib.WeisfeilerLeman.canonicalPartitionMatrix_eq_iff_colorClasses_eq`
* `PaperLib.WeisfeilerLeman.renumberColoring`,
  `PaperLib.WeisfeilerLeman.renumberColoring_lt_iff_lt`,
  `PaperLib.WeisfeilerLeman.colorClasses_renumberColoring`,
  `PaperLib.WeisfeilerLeman.renumberColoring_apply_lt_numColorClasses`
* `PaperLib.WeisfeilerLeman.wlStep`, `PaperLib.WeisfeilerLeman.isColorRefinement_wlStep`,
  `PaperLib.WeisfeilerLeman.IsRainbow.wlStep`,
  `PaperLib.WeisfeilerLeman.isCoherentColoring_iff_colorClasses_wlStep_eq`
* `PaperLib.WeisfeilerLeman.wlIter`, `PaperLib.WeisfeilerLeman.isRainbow_wlIter`,
  `PaperLib.WeisfeilerLeman.isColorRefinement_wlIter_of_le`,
  `PaperLib.WeisfeilerLeman.isColorRefinement_wlIter`
* `PaperLib.WeisfeilerLeman.exists_wlIter_stabilizes_le_sq`,
  `PaperLib.WeisfeilerLeman.wlStabilizationTime`,
  `PaperLib.WeisfeilerLeman.isCoherentClosure_wlIter_wlStabilizationTime`,
  `PaperLib.WeisfeilerLeman.isCoherentClosure_wlIter_of_ge`
* `PaperLib.WeisfeilerLeman.maxWlIterations`, `PaperLib.WeisfeilerLeman.maxWlIterations_le_sq`,
  `PaperLib.WeisfeilerLeman.wlStabilizationTime_le_maxWlIterations`,
  `PaperLib.WeisfeilerLeman.maxWlIterations_zero`, `PaperLib.WeisfeilerLeman.maxWlIterations_one`,
  `PaperLib.WeisfeilerLeman.one_le_maxWlIterations_of_two_le`,
  `PaperLib.WeisfeilerLeman.not_maxWlIterations_le_zero_of_two_le`

## References

* D. G. Higman, *Coherent configurations*, Geometriae Dedicata (1975),
  DOI `10.1007/bf00147398`.
* B. Weisfeiler, *On Construction and Identification of Graphs*, Lecture Notes in Mathematics,
  Springer (1976), DOI `10.1007/bfb0089374`.
* J.-Y. Cai, M. Fürer, and N. Immerman, *An optimal lower bound on the number of variables for
  graph identification*, Combinatorica (1992), DOI `10.1007/bf01305232`.
* M. Grohe, *Descriptive Complexity, Canonisation, and Definable Graph Structure Theory*,
  Cambridge University Press (2017), DOI `10.1017/9781139028868`.
* M. Grohe, M. Lichter, and D. Neuen, *The Iteration Number of the Weisfeiler-Leman Algorithm*,
  ACM Transactions on Computational Logic (2025), DOI `10.1145/3708891`.
-/

public section

open Finset

namespace PaperLib.WeisfeilerLeman

/-! ### 1. Noncommutative and commutative bilinear polynomial matrices -/

section PolynomialMatrices

variable {V α β : Type*}

/-- The noncommutative variable matrix $X[x_1, x_2, \dots]$ of a pair coloring `X : Matrix V V α`,
with `(u, v)`-entry equal to the generator `FreeAlgebra.ι ℤ (X u v)` in `FreeAlgebra ℤ α`. -/
noncomputable def ncVarMatrix (X : Matrix V V α) : Matrix V V (FreeAlgebra ℤ α) :=
  fun u v ↦ FreeAlgebra.ι ℤ (X u v)

lemma ncVarMatrix_def (X : Matrix V V α) :
    ncVarMatrix X = fun u v ↦ FreeAlgebra.ι ℤ (X u v) := by rfl

@[simp, grind =]
lemma ncVarMatrix_apply (X : Matrix V V α) (u v : V) :
    ncVarMatrix X u v = FreeAlgebra.ι ℤ (X u v) := by rfl

/-- The noncommutative walk-polynomial square $A = X[x] \cdot X[x]$ of a pair coloring
`X : Matrix V V α` over `FreeAlgebra ℤ α`. -/
noncomputable def ncProductMatrix [Fintype V] (X : Matrix V V α) : Matrix V V (FreeAlgebra ℤ α) :=
  ncVarMatrix X * ncVarMatrix X

lemma ncProductMatrix_def [Fintype V] (X : Matrix V V α) :
    ncProductMatrix X = ncVarMatrix X * ncVarMatrix X := by rfl

@[simp, grind =]
lemma ncProductMatrix_apply [Fintype V] (X : Matrix V V α) (u v : V) :
    ncProductMatrix X u v = ∑ w : V, FreeAlgebra.ι ℤ (X u w) * FreeAlgebra.ι ℤ (X w v) := by rfl

/-- The left commutative variable matrix $X[y_1, y_2, \dots]$ of a pair coloring
`X : Matrix V V α`, with `(u, v)`-entry equal to the indeterminate
`MvPolynomial.X (Sum.inl (X u v))` in `MvPolynomial (α ⊕ α) ℤ`. -/
noncomputable def leftCommVarMatrix (X : Matrix V V α) : Matrix V V (MvPolynomial (α ⊕ α) ℤ) :=
  fun u v ↦ MvPolynomial.X (Sum.inl (X u v))

lemma leftCommVarMatrix_def (X : Matrix V V α) :
    leftCommVarMatrix X = fun u v ↦ MvPolynomial.X (Sum.inl (X u v)) := by rfl

@[simp, grind =]
lemma leftCommVarMatrix_apply (X : Matrix V V α) (u v : V) :
    leftCommVarMatrix X u v = MvPolynomial.X (Sum.inl (X u v)) := by rfl

/-- The right commutative variable matrix $X[z_1, z_2, \dots]$ of a pair coloring
`X : Matrix V V α`, with `(u, v)`-entry equal to the indeterminate
`MvPolynomial.X (Sum.inr (X u v))` in `MvPolynomial (α ⊕ α) ℤ`. -/
noncomputable def rightCommVarMatrix (X : Matrix V V α) : Matrix V V (MvPolynomial (α ⊕ α) ℤ) :=
  fun u v ↦ MvPolynomial.X (Sum.inr (X u v))

lemma rightCommVarMatrix_def (X : Matrix V V α) :
    rightCommVarMatrix X = fun u v ↦ MvPolynomial.X (Sum.inr (X u v)) := by rfl

@[simp, grind =]
lemma rightCommVarMatrix_apply (X : Matrix V V α) (u v : V) :
    rightCommVarMatrix X u v = MvPolynomial.X (Sum.inr (X u v)) := by rfl

/-- The commutative bilinear walk-polynomial product $B = X[y] \cdot X[z]$ of a pair coloring
`X : Matrix V V α` over `MvPolynomial (α ⊕ α) ℤ`. -/
noncomputable def commProductMatrix [Fintype V] (X : Matrix V V α) :
    Matrix V V (MvPolynomial (α ⊕ α) ℤ) :=
  leftCommVarMatrix X * rightCommVarMatrix X

lemma commProductMatrix_def [Fintype V] (X : Matrix V V α) :
    commProductMatrix X = leftCommVarMatrix X * rightCommVarMatrix X := by rfl

@[simp, grind =]
lemma commProductMatrix_apply [Fintype V] (X : Matrix V V α) (u v : V) :
    commProductMatrix X u v =
      ∑ w : V, MvPolynomial.X (Sum.inl (X u w)) * MvPolynomial.X (Sum.inr (X w v)) := by rfl

/-- Fiberwise walk-count expansion for any 2-step sum `∑ w : V, f (X u w) (X w v)` valued in an
additive commutative monoid `M`. -/
theorem sum_walk_eq_sum_walkColorCount [Fintype V] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (X : Matrix V V α) (f : α → α → M) (u v : V) :
    ∑ w : V, f (X u w) (X w v) =
      ∑ r ∈ Finset.univ.image (fun q : V × V ↦ X q.1 q.2),
        ∑ s ∈ Finset.univ.image (fun q : V × V ↦ X q.1 q.2),
          walkColorCount X r s u v • f r s := by
  let S : Finset α := Finset.univ.image (fun q : V × V ↦ X q.1 q.2)
  have houter := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := fun w ↦ X u w) (f := fun w ↦ f (X u w) (X w v))
    (fun w _ ↦ Finset.mem_image.mpr ⟨(u, w), Finset.mem_univ _, rfl⟩)
  rw [← houter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner := Finset.sum_fiberwise_of_maps_to (s := {w : V | X u w = r}) (t := S)
    (g := fun w ↦ X w v) (f := fun w ↦ f (X u w) (X w v))
    (fun w _ ↦ Finset.mem_image.mpr ⟨(w, v), Finset.mem_univ _, rfl⟩)
  rw [← hinner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hconst : ∑ w ∈ {w ∈ ({w : V | X u w = r} : Finset V) | X w v = s}, f (X u w) (X w v) =
      ∑ _w ∈ ({w : V | X u w = r ∧ X w v = s} : Finset V), f r s := by
    refine Finset.sum_congr ?_ fun w hw ↦ ?_
    · ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hw.1, hw.2]
  rw [hconst, Finset.sum_const, walkColorCount_def]

/-- If two vertex pairs `(u₁, v₁)` and `(u₂, v₂)` have identical 2-step walk counts for all color
pairs `(r, s)`, then any 2-step sum `∑ w : V, f (X u w) (X w v)` takes the same value at
`(u₁, v₁)` and `(u₂, v₂)`. -/
theorem sum_walk_eq_of_forall_walkColorCount_eq [Fintype V] [DecidableEq α] {M : Type*}
    [AddCommMonoid M] (X : Matrix V V α) (f : α → α → M) {u₁ v₁ u₂ v₂ : V}
    (h : ∀ r s : α, walkColorCount X r s u₁ v₁ = walkColorCount X r s u₂ v₂) :
    ∑ w : V, f (X u₁ w) (X w v₁) = ∑ w : V, f (X u₂ w) (X w v₂) := by
  rw [sum_walk_eq_sum_walkColorCount X f u₁ v₁, sum_walk_eq_sum_walkColorCount X f u₂ v₂]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [h r s]

/-- The degree-2 bilinear monomial exponent `e_{inl r} + e_{inr s}` corresponding to the variable
product $y_r z_s$ in `MvPolynomial (α ⊕ α) ℤ`. -/
noncomputable def pairMonomial (r s : α) : (α ⊕ α) →₀ ℕ :=
  Finsupp.single (Sum.inl r) 1 + Finsupp.single (Sum.inr s) 1

lemma pairMonomial_def (r s : α) :
    pairMonomial r s = Finsupp.single (Sum.inl r) 1 + Finsupp.single (Sum.inr s) 1 := by rfl

@[simp, grind =]
lemma pairMonomial_inj_iff {r₁ s₁ r₂ s₂ : α} :
    pairMonomial r₁ s₁ = pairMonomial r₂ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  classical
  constructor
  · intro h
    have h₁ : pairMonomial r₁ s₁ (Sum.inl r₁) = pairMonomial r₂ s₂ (Sum.inl r₁) := by rw [h]
    have h₂ : pairMonomial r₁ s₁ (Sum.inr s₁) = pairMonomial r₂ s₂ (Sum.inr s₁) := by rw [h]
    simp only [pairMonomial, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
      add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq] at h₁ h₂
    split_ifs at h₁ with hr
    split_ifs at h₂ with hs
    exact ⟨hr.symm, hs.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The coefficient of $y_r z_s$ (`pairMonomial r s`) in `commProductMatrix X u v` is the 2-step
walk count `(walkColorCount X r s u v : ℤ)`. -/
@[grind =]
theorem coeff_pairMonomial_commProductMatrix [Fintype V] [DecidableEq α]
    (X : Matrix V V α) (r s : α) (u v : V) :
    (commProductMatrix X u v).coeff (pairMonomial r s) =
      (walkColorCount X r s u v : ℤ) := by
  rw [commProductMatrix_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ w : V,
      (MvPolynomial.X (Sum.inl (X u w)) *
        MvPolynomial.X (Sum.inr (X w v)) : MvPolynomial (α ⊕ α) ℤ).coeff (pairMonomial r s) =
      if X u w = r ∧ X w v = s then 1 else 0 := by
    intro w
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      ← pairMonomial_def, MvPolynomial.coeff_monomial]
    simp only [pairMonomial_inj_iff]
  simp only [hterm, Finset.sum_boole, walkColorCount_def]

/-- Two entries of the commutative bilinear product matrix `commProductMatrix X` are equal if and
only if all 2-step walk counts `walkColorCount X r s` agree at the two vertex pairs. -/
theorem commProductMatrix_apply_eq_iff_forall_walkColorCount [Fintype V] [DecidableEq α]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    commProductMatrix X u₁ v₁ = commProductMatrix X u₂ v₂ ↔
      ∀ r s : α, walkColorCount X r s u₁ v₁ = walkColorCount X r s u₂ v₂ := by
  constructor
  · intro h r s
    have hc := congr_arg (fun p : MvPolynomial (α ⊕ α) ℤ ↦ p.coeff (pairMonomial r s)) h
    rw [coeff_pairMonomial_commProductMatrix, coeff_pairMonomial_commProductMatrix] at hc
    exact Int.ofNat.inj hc
  · intro h
    exact sum_walk_eq_of_forall_walkColorCount_eq X
      (fun r s ↦ MvPolynomial.X (Sum.inl r) * MvPolynomial.X (Sum.inr s)) h

/-- Auxiliary $3 \times 3$ matrix representation map on generators of `FreeAlgebra ℤ α` used to
extract the coefficient of the length-2 word $x_r x_s$. -/
private def ncWalkExtractorGen [DecidableEq α] (r s c : α) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j ↦
    (if i = 0 ∧ j = 1 ∧ c = r then 1 else 0) + (if i = 1 ∧ j = 2 ∧ c = s then 1 else 0)

private lemma ncWalkExtractorGen_mul_zero_two [DecidableEq α] (r s a b : α) :
    (ncWalkExtractorGen r s a * ncWalkExtractorGen r s b) 0 2 =
      if a = r ∧ b = s then 1 else 0 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [Matrix.mul_apply, huniv]
  dsimp [ncWalkExtractorGen]
  by_cases ha : a = r <;> by_cases hb : b = s <;> simp [ha, hb]

/-- Evaluating the `(0, 2)` entry of the $3 \times 3$ matrix algebra lift on
`ncProductMatrix X u v` recovers `(walkColorCount X r s u v : ℤ)`. -/
private theorem lift_ncWalkExtractorGen_ncProductMatrix [Fintype V] [DecidableEq α]
    (X : Matrix V V α) (r s : α) (u v : V) :
    (FreeAlgebra.lift ℤ (ncWalkExtractorGen r s) (ncProductMatrix X u v)) 0 2 =
      (walkColorCount X r s u v : ℤ) := by
  rw [ncProductMatrix_apply, map_sum]
  have hsum : ∀ (f : V → Matrix (Fin 3) (Fin 3) ℤ),
      (∑ w : V, f w) 0 2 = ∑ w : V, f w 0 2 := by
    intro f
    simp [Matrix.sum_apply]
  rw [hsum]
  simp only [map_mul, FreeAlgebra.lift_ι_apply, ncWalkExtractorGen_mul_zero_two,
    Finset.sum_boole, walkColorCount_def]

/-- Two entries of the noncommutative walk-polynomial square `ncProductMatrix X` are equal if and
only if all 2-step walk counts `walkColorCount X r s` agree at the two vertex pairs. -/
theorem ncProductMatrix_apply_eq_iff_forall_walkColorCount [Fintype V] [DecidableEq α]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    ncProductMatrix X u₁ v₁ = ncProductMatrix X u₂ v₂ ↔
      ∀ r s : α, walkColorCount X r s u₁ v₁ = walkColorCount X r s u₂ v₂ := by
  constructor
  · intro h r s
    have hc := congr_arg
      (fun p ↦ (FreeAlgebra.lift ℤ (ncWalkExtractorGen r s) p) 0 2) h
    rw [lift_ncWalkExtractorGen_ncProductMatrix, lift_ncWalkExtractorGen_ncProductMatrix] at hc
    exact Int.ofNat.inj hc
  · intro h
    exact sum_walk_eq_of_forall_walkColorCount_eq X
      (fun r s ↦ FreeAlgebra.ι ℤ r * FreeAlgebra.ι ℤ s) h

/-- Two entries of `ncProductMatrix X` are equal if and only if the corresponding entries of
`commProductMatrix X` are equal. -/
theorem ncProductMatrix_apply_eq_iff_commProductMatrix_apply_eq [Fintype V]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    ncProductMatrix X u₁ v₁ = ncProductMatrix X u₂ v₂ ↔
      commProductMatrix X u₁ v₁ = commProductMatrix X u₂ v₂ := by
  classical
  rw [ncProductMatrix_apply_eq_iff_forall_walkColorCount,
    commProductMatrix_apply_eq_iff_forall_walkColorCount]

/-- The noncommutative walk-polynomial square $A = X[x] \cdot X[x]$ and the commutative bilinear
walk-polynomial product $B = X[y] \cdot X[z]$ induce the exact same color-class partition
$S(A) = S(B)$. -/
theorem colorClasses_ncProductMatrix_eq_commProductMatrix [Fintype V] (X : Matrix V V α) :
    colorClasses (ncProductMatrix X) = colorClasses (commProductMatrix X) := by
  rw [colorClasses_eq_iff_forall_eq_iff]
  exact ncProductMatrix_apply_eq_iff_commProductMatrix_apply_eq X

/-- If `X` refines `X'`, then `commProductMatrix X` refines `commProductMatrix X'`. -/
theorem isColorRefinement_commProductMatrix_of_isColorRefinement [Fintype V]
    {X : Matrix V V α} {X' : Matrix V V β} (h : IsColorRefinement X X') :
    IsColorRefinement (commProductMatrix X) (commProductMatrix X') := by
  classical
  rw [isColorRefinement_iff_forall_eq]
  intro u₁ v₁ u₂ v₂ hB
  rw [commProductMatrix_apply_eq_iff_forall_walkColorCount] at hB
  have href := isColorRefinement_iff_forall_eq.mp h
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact isEmptyElim u₁
  · let f : α → β := fun c ↦
      if hc : ∃ p : V × V, X p.1 p.2 = c then
        X' (Classical.choose hc).1 (Classical.choose hc).2
      else X' v₀ v₀
    have hf : ∀ u v : V, f (X u v) = X' u v := by
      intro u v
      have hc : ∃ p : V × V, X p.1 p.2 = X u v := ⟨(u, v), rfl⟩
      have hpos : f (X u v) = X' (Classical.choose hc).1 (Classical.choose hc).2 := by
        simp only [f, hc, ↓reduceDIte]
      rw [hpos]
      exact href _ _ _ _ (Classical.choose_spec hc)
    have hsum : ∀ u v : V,
        commProductMatrix X' u v =
          ∑ w : V, MvPolynomial.X (Sum.inl (f (X u w))) *
            MvPolynomial.X (Sum.inr (f (X w v))) := by
      intro u v
      rw [commProductMatrix_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hf u w, hf w v]
    rw [hsum u₁ v₁, hsum u₂ v₂]
    exact sum_walk_eq_of_forall_walkColorCount_eq X
      (fun r s ↦ MvPolynomial.X (Sum.inl (f r)) * MvPolynomial.X (Sum.inr (f s))) hB

/-- If `X` refines `X'`, then `ncProductMatrix X` refines `ncProductMatrix X'`. -/
theorem isColorRefinement_ncProductMatrix_of_isColorRefinement [Fintype V]
    {X : Matrix V V α} {X' : Matrix V V β} (h : IsColorRefinement X X') :
    IsColorRefinement (ncProductMatrix X) (ncProductMatrix X') := by
  have hB := isColorRefinement_commProductMatrix_of_isColorRefinement h
  rw [isColorRefinement_iff_forall_eq] at hB ⊢
  intro u₁ v₁ u₂ v₂ hA
  rw [ncProductMatrix_apply_eq_iff_commProductMatrix_apply_eq] at hA ⊢
  exact hB u₁ v₁ u₂ v₂ hA

/-- If `X` and `X'` have the same color-class partition $S(\mathfrak{X}) = S(\mathfrak{X}')$, then
their commutative bilinear product matrices induce the same color-class partition
$S(B) = S(B')$. -/
theorem colorClasses_commProductMatrix_eq_of_colorClasses_eq [Fintype V]
    {X : Matrix V V α} {X' : Matrix V V β} (h : colorClasses X = colorClasses X') :
    colorClasses (commProductMatrix X) = colorClasses (commProductMatrix X') := by
  rcases colorClasses_eq_iff_isColorRefinement_and.mp h with ⟨h₁, h₂⟩
  exact colorClasses_eq_iff_isColorRefinement_and.mpr
    ⟨isColorRefinement_commProductMatrix_of_isColorRefinement h₁,
      isColorRefinement_commProductMatrix_of_isColorRefinement h₂⟩

/-- If `X` and `X'` have the same color-class partition $S(\mathfrak{X}) = S(\mathfrak{X}')$, then
their noncommutative product matrices induce the same color-class partition $S(A) = S(A')$. -/
theorem colorClasses_ncProductMatrix_eq_of_colorClasses_eq [Fintype V]
    {X : Matrix V V α} {X' : Matrix V V β} (h : colorClasses X = colorClasses X') :
    colorClasses (ncProductMatrix X) = colorClasses (ncProductMatrix X') := by
  rw [colorClasses_ncProductMatrix_eq_commProductMatrix,
    colorClasses_ncProductMatrix_eq_commProductMatrix,
    colorClasses_commProductMatrix_eq_of_colorClasses_eq h]

/-- Every entry of the commutative bilinear product matrix `commProductMatrix X` has total degree
at most `2`. -/
theorem totalDegree_commProductMatrix_apply_le [Fintype V] (X : Matrix V V α) (u v : V) :
    (commProductMatrix X u v).totalDegree ≤ 2 := by
  rw [commProductMatrix_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun w _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]

/-- The difference of any two entries of `commProductMatrix X` has total degree at most `2`. -/
theorem totalDegree_commProductMatrix_sub_le [Fintype V]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    (commProductMatrix X u₁ v₁ - commProductMatrix X u₂ v₂).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  exact max_le (totalDegree_commProductMatrix_apply_le X u₁ v₁)
    (totalDegree_commProductMatrix_apply_le X u₂ v₂)

end PolynomialMatrices

/-! ### 2. Canonical partition matrix, sorted renumbering, and classical WL iteration -/

section ClassicalIteration

variable {V α β γ : Type*}

/-- Canonical partition representation of a pair coloring `X : Matrix V V α`, assigning to each
vertex pair `(u, v)` its color class `colorClassOf X (X u v) : Set (V × V)`. -/
def canonicalPartitionMatrix (X : Matrix V V α) : Matrix V V (Set (V × V)) :=
  fun u v ↦ colorClassOf X (X u v)

lemma canonicalPartitionMatrix_def (X : Matrix V V α) :
    canonicalPartitionMatrix X = fun u v ↦ colorClassOf X (X u v) := by rfl

@[simp, grind =]
lemma canonicalPartitionMatrix_apply (X : Matrix V V α) (u v : V) :
    canonicalPartitionMatrix X u v = colorClassOf X (X u v) := by rfl

/-- Two entries of `canonicalPartitionMatrix X` are equal if and only if the corresponding entries
of `X` are equal. -/
@[grind =]
theorem canonicalPartitionMatrix_apply_eq_iff (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    canonicalPartitionMatrix X u₁ v₁ = canonicalPartitionMatrix X u₂ v₂ ↔ X u₁ v₁ = X u₂ v₂ := by
  constructor
  · intro h
    have hmem : (u₁, v₁) ∈ canonicalPartitionMatrix X u₂ v₂ := by
      rw [← h, canonicalPartitionMatrix_apply, mem_colorClassOf_iff]
    exact (mem_colorClassOf_iff.mp (by rwa [canonicalPartitionMatrix_apply] at hmem))
  · intro h
    simp only [canonicalPartitionMatrix_apply, h]

/-- The canonical partition matrix `canonicalPartitionMatrix X` has the exact same color classes as
`X`. -/
@[simp, grind =]
theorem colorClasses_canonicalPartitionMatrix (X : Matrix V V α) :
    colorClasses (canonicalPartitionMatrix X) = colorClasses X := by
  rw [colorClasses_eq_iff_forall_eq_iff]
  exact canonicalPartitionMatrix_apply_eq_iff X

/-- Two pair colorings have equal canonical partition matrices if and only if they induce the same
color-class partition. -/
theorem canonicalPartitionMatrix_eq_iff_colorClasses_eq
    {X : Matrix V V α} {Y : Matrix V V β} :
    canonicalPartitionMatrix X = canonicalPartitionMatrix Y ↔
      colorClasses X = colorClasses Y := by
  rw [colorClasses_eq_iff_forall_eq_iff]
  constructor
  · intro h u₁ v₁ u₂ v₂
    have hext : colorClassOf X (X u₂ v₂) = colorClassOf Y (Y u₂ v₂) :=
      congr_fun (congr_fun h u₂) v₂
    simpa only [mem_colorClassOf_iff] using Set.ext_iff.mp hext (u₁, v₁)
  · intro h
    ext u v ⟨a, b⟩
    simp only [canonicalPartitionMatrix_apply, mem_colorClassOf_iff]
    exact h a b u v

/-- Canonical order-preserving natural-number renumbering of a pair coloring `X : Matrix V V α`
over a linearly ordered color alphabet `α`, assigning to `(u, v)` the number of distinct active
colors of `X` strictly smaller than `X u v`. -/
def renumberColoring [Fintype V] [LinearOrder α] (X : Matrix V V α) : Matrix V V ℕ :=
  fun u v ↦ ((Finset.univ.image fun p : V × V ↦ X p.1 p.2).filter (· < X u v)).card

lemma renumberColoring_def [Fintype V] [LinearOrder α] (X : Matrix V V α) :
    renumberColoring X =
      fun u v ↦ ((Finset.univ.image fun p : V × V ↦ X p.1 p.2).filter (· < X u v)).card := by rfl

@[simp, grind =]
lemma renumberColoring_apply [Fintype V] [LinearOrder α] (X : Matrix V V α) (u v : V) :
    renumberColoring X u v =
      ((Finset.univ.image fun p : V × V ↦ X p.1 p.2).filter (· < X u v)).card := by rfl

/-- Canonical renumbering strictly preserves the linear order on colors. -/
@[grind =]
theorem renumberColoring_lt_iff_lt [Fintype V] [LinearOrder α]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    renumberColoring X u₁ v₁ < renumberColoring X u₂ v₂ ↔ X u₁ v₁ < X u₂ v₂ := by
  let S : Finset α := Finset.univ.image fun p : V × V ↦ X p.1 p.2
  have hmono : ∀ a b : α, a ≤ b →
      (S.filter (· < a)).card ≤ (S.filter (· < b)).card := by
    intro a b hab
    exact Finset.card_le_card fun c hc ↦ by
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, lt_of_lt_of_le hc.2 hab⟩
  constructor
  · intro hlt
    by_contra hnot
    exact not_le_of_gt hlt (hmono _ _ (le_of_not_gt hnot))
  · intro hlt
    refine Finset.card_lt_card ⟨fun c hc ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, lt_trans hc.2 hlt⟩
    · have hmem : X u₁ v₁ ∈ S.filter (· < X u₂ v₂) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_image.mpr ⟨(u₁, v₁), Finset.mem_univ _, rfl⟩, hlt⟩
      have hcontra := hsub hmem
      rw [Finset.mem_filter] at hcontra
      exact lt_irrefl (X u₁ v₁) hcontra.2

/-- Canonical renumbering preserves weak inequalities between colors. -/
@[grind =]
theorem renumberColoring_le_iff_le [Fintype V] [LinearOrder α]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    renumberColoring X u₁ v₁ ≤ renumberColoring X u₂ v₂ ↔ X u₁ v₁ ≤ X u₂ v₂ := by
  rw [← not_lt, renumberColoring_lt_iff_lt, not_lt]

/-- Two entries of `renumberColoring X` are equal if and only if the corresponding entries of `X`
are equal. -/
@[grind =]
theorem renumberColoring_apply_eq_iff [Fintype V] [LinearOrder α]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    renumberColoring X u₁ v₁ = renumberColoring X u₂ v₂ ↔ X u₁ v₁ = X u₂ v₂ := by
  rw [le_antisymm_iff, le_antisymm_iff, renumberColoring_le_iff_le, renumberColoring_le_iff_le]

/-- Canonical renumbering preserves the color-class partition $S(\mathrm{renum}(\mathfrak{X})) =
S(\mathfrak{X})$. -/
@[simp, grind =]
theorem colorClasses_renumberColoring [Fintype V] [LinearOrder α] (X : Matrix V V α) :
    colorClasses (renumberColoring X) = colorClasses X := by
  rw [colorClasses_eq_iff_forall_eq_iff]
  exact renumberColoring_apply_eq_iff X

/-- Every entry of `renumberColoring X` lies in `{0, ..., numColorClasses X - 1}`. -/
theorem renumberColoring_apply_lt_numColorClasses [Fintype V] [LinearOrder α]
    (X : Matrix V V α) (u v : V) :
    renumberColoring X u v < numColorClasses X := by
  rw [renumberColoring_apply, numColorClasses_def]
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem : X u v ∈ Finset.univ.image (fun p : V × V ↦ X p.1 p.2) :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
  have hcontra := hsub hmem
  rw [Finset.mem_filter] at hcontra
  exact lt_irrefl (X u v) hcontra.2

/-- Single step of the classical 2-dimensional Weisfeiler--Leman refinement operator, pairing `X`
with its noncommutative walk-polynomial square `ncProductMatrix X` and passing to the canonical
partition matrix. -/
noncomputable def wlStep [Fintype V] (X : Matrix V V α) : Matrix V V (Set (V × V)) :=
  canonicalPartitionMatrix (pairRefine X (ncProductMatrix X))

lemma wlStep_def [Fintype V] (X : Matrix V V α) :
    wlStep X = canonicalPartitionMatrix (pairRefine X (ncProductMatrix X)) := by rfl

/-- Two vertex pairs receive the same color after `wlStep X` if and only if they have the same
color in `X` and the same entry in `ncProductMatrix X`. -/
theorem wlStep_apply_eq_iff_ncProductMatrix [Fintype V]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    wlStep X u₁ v₁ = wlStep X u₂ v₂ ↔
      X u₁ v₁ = X u₂ v₂ ∧ ncProductMatrix X u₁ v₁ = ncProductMatrix X u₂ v₂ := by
  rw [wlStep_def, canonicalPartitionMatrix_apply_eq_iff, pairRefine_apply, pairRefine_apply,
    Prod.mk.injEq]

/-- Two vertex pairs receive the same color after `wlStep X` if and only if they have the same
color in `X` and the same entry in `commProductMatrix X`. -/
theorem wlStep_apply_eq_iff_commProductMatrix [Fintype V]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    wlStep X u₁ v₁ = wlStep X u₂ v₂ ↔
      X u₁ v₁ = X u₂ v₂ ∧ commProductMatrix X u₁ v₁ = commProductMatrix X u₂ v₂ := by
  rw [wlStep_apply_eq_iff_ncProductMatrix, ncProductMatrix_apply_eq_iff_commProductMatrix_apply_eq]

/-- Two vertex pairs receive the same color after `wlStep X` if and only if they have the same
color in `X` and identical 2-step walk counts `walkColorCount X r s` for all color pairs
`(r, s)`. -/
theorem wlStep_apply_eq_iff_walkColorCount [Fintype V] [DecidableEq α]
    (X : Matrix V V α) (u₁ v₁ u₂ v₂ : V) :
    wlStep X u₁ v₁ = wlStep X u₂ v₂ ↔
      X u₁ v₁ = X u₂ v₂ ∧
        ∀ r s : α, walkColorCount X r s u₁ v₁ = walkColorCount X r s u₂ v₂ := by
  rw [wlStep_apply_eq_iff_ncProductMatrix, ncProductMatrix_apply_eq_iff_forall_walkColorCount]

/-- The color classes of `wlStep X` coincide with those of `pairRefine X (ncProductMatrix X)`. -/
theorem colorClasses_wlStep_eq_pairRefine_ncProductMatrix [Fintype V] (X : Matrix V V α) :
    colorClasses (wlStep X) = colorClasses (pairRefine X (ncProductMatrix X)) :=
  colorClasses_canonicalPartitionMatrix _

/-- The color classes of `wlStep X` coincide with those of `pairRefine X (commProductMatrix X)`. -/
theorem colorClasses_wlStep_eq_pairRefine_commProductMatrix [Fintype V] (X : Matrix V V α) :
    colorClasses (wlStep X) = colorClasses (pairRefine X (commProductMatrix X)) := by
  rw [colorClasses_eq_iff_forall_eq_iff]
  intro u₁ v₁ u₂ v₂
  rw [wlStep_apply_eq_iff_commProductMatrix, pairRefine_apply, pairRefine_apply, Prod.mk.injEq]

/-- The classical Weisfeiler--Leman step `wlStep X` always refines `X`. -/
theorem isColorRefinement_wlStep [Fintype V] (X : Matrix V V α) :
    IsColorRefinement (wlStep X) X := by
  rw [isColorRefinement_iff_forall_eq]
  intro u₁ v₁ u₂ v₂ h
  exact (wlStep_apply_eq_iff_ncProductMatrix X u₁ v₁ u₂ v₂).mp h |>.1

/-- If `X` is a rainbow coloring, then `wlStep X` is also a rainbow coloring. -/
theorem IsRainbow.wlStep [Fintype V] {X : Matrix V V α} (h : IsRainbow X) :
    IsRainbow (PaperLib.WeisfeilerLeman.wlStep X) := by
  classical
  rcases isRainbow_iff_forall_eq.mp h with ⟨hdiag, hswap⟩
  rw [isRainbow_iff_forall_eq]
  refine ⟨fun u v w hvw hEq ↦ ?_, fun u₁ v₁ u₂ v₂ hEq ↦ ?_⟩
  · exact hdiag u v w hvw ((wlStep_apply_eq_iff_ncProductMatrix X u u v w).mp hEq).1
  · rw [wlStep_apply_eq_iff_walkColorCount] at hEq ⊢
    refine ⟨hswap u₁ v₁ u₂ v₂ hEq.1, fun r s ↦ ?_⟩
    by_cases hr : ∃ a b : V, X a b = r
    · by_cases hs : ∃ c d : V, X c d = s
      · rcases hr with ⟨a, b, rfl⟩
        rcases hs with ⟨c, d, rfl⟩
        have hrev : ∀ u v : V,
            walkColorCount X (X a b) (X c d) v u = walkColorCount X (X d c) (X b a) u v := by
          intro u v
          rw [walkColorCount_def, walkColorCount_def]
          congr 1
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hswap w u c d h₂, hswap v w a b h₁⟩,
            fun ⟨h₁, h₂⟩ ↦ ⟨hswap w v b a h₂, hswap u w d c h₁⟩⟩
        rw [hrev u₁ v₁, hrev u₂ v₂]
        exact hEq.2 (X d c) (X b a)
      · push Not at hs
        have hemp : ∀ u v : V, ({w : V | X u w = r ∧ X w v = s} : Finset V) = ∅ := by
          intro u v
          ext w
          simp [hs w v]
        rw [walkColorCount_def, walkColorCount_def, hemp v₁ u₁, hemp v₂ u₂]
    · push Not at hr
      have hemp : ∀ u v : V, ({w : V | X u w = r ∧ X w v = s} : Finset V) = ∅ := by
        intro u v
        ext w
        simp [hr u w]
      rw [walkColorCount_def, walkColorCount_def, hemp v₁ u₁, hemp v₂ u₂]

/-- The Weisfeiler--Leman step operator `wlStep` is monotone with respect to `IsColorRefinement`. -/
theorem isColorRefinement_wlStep_of_isColorRefinement [Fintype V]
    {X : Matrix V V α} {Y : Matrix V V β} (h : IsColorRefinement X Y) :
    IsColorRefinement (wlStep X) (wlStep Y) := by
  rw [isColorRefinement_iff_forall_eq]
  intro u₁ v₁ u₂ v₂ hEq
  rw [wlStep_apply_eq_iff_ncProductMatrix] at hEq ⊢
  exact ⟨isColorRefinement_iff_forall_eq.mp h _ _ _ _ hEq.1,
    isColorRefinement_iff_forall_eq.mp
      (isColorRefinement_ncProductMatrix_of_isColorRefinement h) _ _ _ _ hEq.2⟩

/-- The Weisfeiler--Leman step `wlStep X` depends only on the color-class partition
`colorClasses X`. -/
theorem wlStep_eq_of_colorClasses_eq [Fintype V]
    {X : Matrix V V α} {Y : Matrix V V β} (h : colorClasses X = colorClasses Y) :
    wlStep X = wlStep Y := by
  rcases colorClasses_eq_iff_isColorRefinement_and.mp h with ⟨h₁, h₂⟩
  rw [wlStep_def, wlStep_def, canonicalPartitionMatrix_eq_iff_colorClasses_eq,
    ← colorClasses_wlStep_eq_pairRefine_ncProductMatrix,
    ← colorClasses_wlStep_eq_pairRefine_ncProductMatrix,
    colorClasses_eq_iff_isColorRefinement_and]
  exact ⟨isColorRefinement_wlStep_of_isColorRefinement h₁,
    isColorRefinement_wlStep_of_isColorRefinement h₂⟩

/-- Fixed-point characterization of coherent colorings: a pair coloring `X` is a coherent coloring
if and only if `X` is rainbow and `wlStep X` preserves the color-class partition of `X`. -/
theorem isCoherentColoring_iff_colorClasses_wlStep_eq [Fintype V] [DecidableEq α]
    (X : Matrix V V α) :
    IsCoherentColoring X ↔ IsRainbow X ∧ colorClasses (wlStep X) = colorClasses X := by
  rw [isCoherentColoring_def]
  refine and_congr_right' ?_
  rw [colorClasses_eq_iff_forall_eq_iff]
  simp only [wlStep_apply_eq_iff_walkColorCount]
  constructor
  · intro h u₁ v₁ u₂ v₂
    exact ⟨fun h₁ ↦ h₁.1, fun h₁ ↦ ⟨h₁, h u₁ v₁ u₂ v₂ h₁⟩⟩
  · intro h u₁ v₁ u₂ v₂ hX
    exact ((h u₁ v₁ u₂ v₂).mpr hX).2

/-- Classical 2-dimensional Weisfeiler--Leman iteration sequence on `X : Matrix V V α`, starting at
step `0` with the canonical partition matrix of `rainbowRefine X` and applying `wlStep` at each
subsequent step. -/
noncomputable def wlIter [Fintype V] [DecidableEq V] :
    ℕ → Matrix V V α → Matrix V V (Set (V × V))
  | 0, X => canonicalPartitionMatrix (rainbowRefine X)
  | k + 1, X => wlStep (wlIter k X)

lemma wlIter_def [Fintype V] [DecidableEq V] (k : ℕ) (X : Matrix V V α) :
    wlIter k X =
      match k with
      | 0 => canonicalPartitionMatrix (rainbowRefine X)
      | k + 1 => wlStep (wlIter k X) := by
  cases k <;> rfl

@[simp, grind =]
lemma wlIter_zero [Fintype V] [DecidableEq V] (X : Matrix V V α) :
    wlIter 0 X = canonicalPartitionMatrix (rainbowRefine X) := by rfl

@[simp, grind =]
lemma wlIter_succ [Fintype V] [DecidableEq V] (k : ℕ) (X : Matrix V V α) :
    wlIter (k + 1) X = wlStep (wlIter k X) := by rfl

/-- Every iterate `wlIter k X` is a canonical partition matrix of itself. -/
@[simp, grind =]
lemma canonicalPartitionMatrix_wlIter [Fintype V] [DecidableEq V] (k : ℕ) (X : Matrix V V α) :
    canonicalPartitionMatrix (wlIter k X) = wlIter k X := by
  cases k with
  | zero =>
    rw [wlIter_zero, canonicalPartitionMatrix_eq_iff_colorClasses_eq,
      colorClasses_canonicalPartitionMatrix]
  | succ k =>
    rw [wlIter_succ, wlStep_def, canonicalPartitionMatrix_eq_iff_colorClasses_eq,
      colorClasses_canonicalPartitionMatrix]

/-- Two iterates `wlIter j X` and `wlIter k Y` have equal color-class partitions if and only if
they are equal as matrices. -/
theorem colorClasses_wlIter_eq_iff [Fintype V] [DecidableEq V]
    (j k : ℕ) (X : Matrix V V α) (Y : Matrix V V β) :
    colorClasses (wlIter j X) = colorClasses (wlIter k Y) ↔ wlIter j X = wlIter k Y := by
  rw [← canonicalPartitionMatrix_eq_iff_colorClasses_eq, canonicalPartitionMatrix_wlIter,
    canonicalPartitionMatrix_wlIter]

/-- Every iterate `wlIter k X` of the classical Weisfeiler--Leman algorithm is a rainbow
coloring. -/
theorem isRainbow_wlIter [Fintype V] [DecidableEq V] (k : ℕ) (X : Matrix V V α) :
    IsRainbow (wlIter k X) := by
  induction k with
  | zero =>
    exact (isRainbow_rainbowRefine X).of_colorClasses_eq
      (colorClasses_canonicalPartitionMatrix _).symm
  | succ k ih =>
    exact ih.wlStep

/-- Each step `wlIter (k + 1) X` refines the previous step `wlIter k X`. -/
theorem isColorRefinement_wlIter_succ [Fintype V] [DecidableEq V] (k : ℕ) (X : Matrix V V α) :
    IsColorRefinement (wlIter (k + 1) X) (wlIter k X) :=
  isColorRefinement_wlStep (wlIter k X)

/-- Whenever `j ≤ k`, `wlIter k X` refines `wlIter j X`. -/
theorem isColorRefinement_wlIter_of_le [Fintype V] [DecidableEq V]
    {j k : ℕ} (h : j ≤ k) (X : Matrix V V α) :
    IsColorRefinement (wlIter k X) (wlIter j X) := by
  induction h with
  | refl => exact isColorRefinement_refl _
  | @step m _ ih => exact (isColorRefinement_wlIter_succ m X).trans ih

/-- Every iterate `wlIter k X` refines the initial pair coloring `X`. -/
theorem isColorRefinement_wlIter [Fintype V] [DecidableEq V] (k : ℕ) (X : Matrix V V α) :
    IsColorRefinement (wlIter k X) X := by
  refine (isColorRefinement_wlIter_of_le (Nat.zero_le k) X).trans ?_
  have h₀ : colorClasses (wlIter 0 X) = colorClasses (rainbowRefine X) :=
    colorClasses_canonicalPartitionMatrix _
  exact (colorClasses_eq_iff_isColorRefinement_and.mp h₀).1.trans
    (isColorRefinement_rainbowRefine X)

/-- The Weisfeiler--Leman iteration sequence `wlIter k X` depends only on the initial color-class
partition `colorClasses X`. -/
theorem wlIter_eq_of_colorClasses_eq [Fintype V] [DecidableEq V]
    {X : Matrix V V α} {Y : Matrix V V β} (h : colorClasses X = colorClasses Y) (k : ℕ) :
    wlIter k X = wlIter k Y := by
  induction k with
  | zero =>
    rcases colorClasses_eq_iff_isColorRefinement_and.mp h with ⟨hXY, hYX⟩
    rw [wlIter_zero, wlIter_zero, canonicalPartitionMatrix_eq_iff_colorClasses_eq,
      colorClasses_eq_iff_isColorRefinement_and]
    exact ⟨isColorRefinement_rainbowRefine_of_isRainbow (isRainbow_rainbowRefine X)
        ((isColorRefinement_rainbowRefine X).trans hXY),
      isColorRefinement_rainbowRefine_of_isRainbow (isRainbow_rainbowRefine Y)
        ((isColorRefinement_rainbowRefine Y).trans hYX)⟩
  | succ k ih =>
    rw [wlIter_succ, wlIter_succ, ih]

end ClassicalIteration

/-! ### 3. Stabilization in at most `|V|^2` steps, coherent closure, and worst-case bounds -/

section Stabilization

variable {V α β γ : Type*}

/-- If the Weisfeiler--Leman iteration stabilizes at step `k`
(`colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X)`), then `wlIter m X = wlIter k X`
for all `m ≥ k`. -/
theorem wlIter_eq_of_stabilized [Fintype V] [DecidableEq V]
    {X : Matrix V V α} {k m : ℕ}
    (h : colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X)) (hkm : k ≤ m) :
    wlIter m X = wlIter k X := by
  have hstep : wlIter (k + 1) X = wlIter k X :=
    ((colorClasses_wlIter_eq_iff k (k + 1) X X).mp h).symm
  induction hkm with
  | refl => rfl
  | @step m _ ih =>
    rw [wlIter_succ, ih, ← wlIter_succ, hstep]

/-- If the Weisfeiler--Leman iteration stabilizes at step `k`, then `wlIter k X` is a coherent
coloring. -/
theorem isCoherentColoring_wlIter_of_stabilized [Fintype V] [DecidableEq V]
    [DecidableEq (Set (V × V))] {X : Matrix V V α} {k : ℕ}
    (h : colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X)) :
    IsCoherentColoring (wlIter k X) := by
  rw [isCoherentColoring_iff_colorClasses_wlStep_eq]
  exact ⟨isRainbow_wlIter k X, h.symm⟩

/-- Every coherent coloring `Z` refining `X` also refines every Weisfeiler--Leman iterate
`wlIter k X`. -/
theorem isColorRefinement_wlIter_of_isCoherentColoring [Fintype V] [DecidableEq V]
    [DecidableEq γ] {X : Matrix V V α} {Z : Matrix V V γ}
    (hZ : IsCoherentColoring Z) (hZX : IsColorRefinement Z X) (k : ℕ) :
    IsColorRefinement Z (wlIter k X) := by
  induction k with
  | zero =>
    have hZ_rain : IsColorRefinement Z (rainbowRefine X) :=
      isColorRefinement_rainbowRefine_of_isRainbow hZ.isRainbow hZX
    have h₀ : colorClasses (wlIter 0 X) = colorClasses (rainbowRefine X) :=
      colorClasses_canonicalPartitionMatrix _
    exact hZ_rain.trans (colorClasses_eq_iff_isColorRefinement_and.mp h₀).2
  | succ k ih =>
    have hZ_step : colorClasses (wlStep Z) = colorClasses Z :=
      ((isCoherentColoring_iff_colorClasses_wlStep_eq Z).mp hZ).2
    have hZ_wl : IsColorRefinement Z (wlStep Z) :=
      (colorClasses_eq_iff_isColorRefinement_and.mp hZ_step).2
    exact hZ_wl.trans (isColorRefinement_wlStep_of_isColorRefinement ih)

/-- If the Weisfeiler--Leman iteration stabilizes at step `k`, then `wlIter k X` is the coherent
closure of `X`. -/
theorem isCoherentClosure_wlIter_of_stabilized [Fintype V] [DecidableEq V]
    [DecidableEq (Set (V × V))] {X : Matrix V V α} {k : ℕ}
    (h : colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X)) :
    IsCoherentClosure X (wlIter k X) := by
  rw [isCoherentClosure_def]
  exact ⟨isCoherentColoring_wlIter_of_stabilized h,
    isColorRefinement_wlIter k X,
    fun _ hZ hZX ↦ isColorRefinement_wlIter_of_isCoherentColoring hZ hZX k⟩

/-- On any finite vertex type `V`, the classical Weisfeiler--Leman iteration stabilizes in at most
`Fintype.card V ^ 2` steps. -/
theorem exists_wlIter_stabilizes_le_sq [Fintype V] [DecidableEq V] (X : Matrix V V α) :
    ∃ k ≤ Fintype.card V ^ 2, colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [colorClasses_wlIter_eq_iff]
    ext u
    exact isEmptyElim u
  · by_contra! hnot
    have hgrow : ∀ k ≤ Fintype.card V ^ 2, 1 + k ≤ numColorClasses (wlIter k X) := by
      intro k hk
      induction k with
      | zero =>
        have hpos := numColorClasses_pos (wlIter 0 X)
        omega
      | succ k ih =>
        have hk' : k ≤ Fintype.card V ^ 2 := Nat.le_of_succ_le hk
        have hlt : numColorClasses (wlIter k X) < numColorClasses (wlIter (k + 1) X) :=
          numColorClasses_lt_of_isColorRefinement_of_ne
            (isColorRefinement_wlIter_succ k X) (hnot k hk').symm
        omega
    have hbound := numColorClasses_le_card_sq (wlIter (Fintype.card V ^ 2) X)
    have hcontra := hgrow (Fintype.card V ^ 2) le_rfl
    omega

/-- The Weisfeiler--Leman stabilization time $\tau(\mathfrak{X})$, defined as the least step
`k ≤ |V|^2` at which `colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X)`. -/
noncomputable def wlStabilizationTime [Fintype V] [DecidableEq V] (X : Matrix V V α) : ℕ :=
  @Nat.find (fun k ↦ k ≤ Fintype.card V ^ 2 ∧
    colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X))
    (Classical.decPred _) (exists_wlIter_stabilizes_le_sq X)

lemma wlStabilizationTime_def [Fintype V] [DecidableEq V] (X : Matrix V V α) :
    wlStabilizationTime X =
      @Nat.find (fun k ↦ k ≤ Fintype.card V ^ 2 ∧
        colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X))
        (Classical.decPred _) (exists_wlIter_stabilizes_le_sq X) := by rfl

/-- The Weisfeiler--Leman stabilization time is at most `Fintype.card V ^ 2`. -/
theorem wlStabilizationTime_le_sq [Fintype V] [DecidableEq V] (X : Matrix V V α) :
    wlStabilizationTime X ≤ Fintype.card V ^ 2 := by
  classical
  exact (@Nat.find_spec (fun k ↦ k ≤ Fintype.card V ^ 2 ∧
    colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X))
    (Classical.decPred _) (exists_wlIter_stabilizes_le_sq X)).1

/-- At step `wlStabilizationTime X`, the color-class partition stabilizes. -/
theorem colorClasses_wlIter_wlStabilizationTime_succ [Fintype V] [DecidableEq V]
    (X : Matrix V V α) :
    colorClasses (wlIter (wlStabilizationTime X) X) =
      colorClasses (wlIter (wlStabilizationTime X + 1) X) := by
  classical
  exact (@Nat.find_spec (fun k ↦ k ≤ Fintype.card V ^ 2 ∧
    colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X))
    (Classical.decPred _) (exists_wlIter_stabilizes_le_sq X)).2

/-- For every `k ≥ wlStabilizationTime X`, `wlIter k X` equals the stabilized coloring
`wlIter (wlStabilizationTime X) X`. -/
theorem wlIter_eq_wlIter_wlStabilizationTime_of_ge [Fintype V] [DecidableEq V]
    {X : Matrix V V α} {k : ℕ} (hk : wlStabilizationTime X ≤ k) :
    wlIter k X = wlIter (wlStabilizationTime X) X :=
  wlIter_eq_of_stabilized (colorClasses_wlIter_wlStabilizationTime_succ X) hk

/-- The stabilized Weisfeiler--Leman coloring `wlIter (wlStabilizationTime X) X` is the coherent
closure of `X`. -/
theorem isCoherentClosure_wlIter_wlStabilizationTime [Fintype V] [DecidableEq V]
    [DecidableEq (Set (V × V))] (X : Matrix V V α) :
    IsCoherentClosure X (wlIter (wlStabilizationTime X) X) :=
  isCoherentClosure_wlIter_of_stabilized (colorClasses_wlIter_wlStabilizationTime_succ X)

/-- For every `k ≥ wlStabilizationTime X`, `wlIter k X` is the coherent closure of `X`. -/
theorem isCoherentClosure_wlIter_of_ge [Fintype V] [DecidableEq V]
    [DecidableEq (Set (V × V))] {X : Matrix V V α} {k : ℕ} (hk : wlStabilizationTime X ≤ k) :
    IsCoherentClosure X (wlIter k X) := by
  rw [wlIter_eq_wlIter_wlStabilizationTime_of_ge hk]
  exact isCoherentClosure_wlIter_wlStabilizationTime X

/-- If `colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X)`, then
`wlStabilizationTime X ≤ k`. -/
theorem wlStabilizationTime_le_of_stabilized [Fintype V] [DecidableEq V]
    {X : Matrix V V α} {k : ℕ}
    (h : colorClasses (wlIter k X) = colorClasses (wlIter (k + 1) X)) :
    wlStabilizationTime X ≤ k := by
  by_cases hk : k ≤ Fintype.card V ^ 2
  · exact @Nat.find_min' (fun m ↦ m ≤ Fintype.card V ^ 2 ∧
      colorClasses (wlIter m X) = colorClasses (wlIter (m + 1) X))
      (Classical.decPred _) (exists_wlIter_stabilizes_le_sq X) k ⟨hk, h⟩
  · exact (wlStabilizationTime_le_sq X).trans (le_of_not_ge hk)

/-- The stabilization time `wlStabilizationTime X` depends only on `colorClasses X`. -/
theorem wlStabilizationTime_eq_of_colorClasses_eq [Fintype V] [DecidableEq V]
    {X : Matrix V V α} {Y : Matrix V V β} (h : colorClasses X = colorClasses Y) :
    wlStabilizationTime X = wlStabilizationTime Y := by
  have hiter : ∀ k : ℕ, wlIter k X = wlIter k Y := wlIter_eq_of_colorClasses_eq h
  apply le_antisymm
  · apply wlStabilizationTime_le_of_stabilized
    rw [hiter, hiter]
    exact colorClasses_wlIter_wlStabilizationTime_succ Y
  · apply wlStabilizationTime_le_of_stabilized
    rw [← hiter, ← hiter]
    exact colorClasses_wlIter_wlStabilizationTime_succ X

/-- Worst-case `n`-vertex classical Weisfeiler--Leman stabilization time $\tau_{\max}(n)$, defined
as the supremum of `wlStabilizationTime X` over all pair colorings
`X : Matrix (Fin n) (Fin n) (Fin (n * n))`. -/
noncomputable def maxWlIterations (n : ℕ) : ℕ :=
  Finset.univ.sup (fun X : Matrix (Fin n) (Fin n) (Fin (n * n)) ↦ wlStabilizationTime X)

lemma maxWlIterations_def (n : ℕ) :
    maxWlIterations n =
      Finset.univ.sup (fun X : Matrix (Fin n) (Fin n) (Fin (n * n)) ↦
        wlStabilizationTime X) := by rfl

/-- The worst-case `n`-vertex stabilization time is at most `n ^ 2`. -/
theorem maxWlIterations_le_sq (n : ℕ) :
    maxWlIterations n ≤ n ^ 2 := by
  rw [maxWlIterations_def, Finset.sup_le_iff]
  intro X _
  simpa [Fintype.card_fin] using wlStabilizationTime_le_sq X

/-- Auxiliary partition-equivalence transport along a vertex bijection `e : W ≃ V`. -/
private def RelEquivAlong {W V γ δ : Type*} (e : W ≃ V)
    (A : Matrix W W γ) (B : Matrix V V δ) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : W, A i₁ j₁ = A i₂ j₂ ↔ B (e i₁) (e j₁) = B (e i₂) (e j₂)

private lemma relEquivAlong_wlStep {W V γ δ : Type*} [Fintype W] [Fintype V]
    (e : W ≃ V) {A : Matrix W W γ} {B : Matrix V V δ}
    (h : RelEquivAlong e A B) :
    RelEquivAlong e (wlStep A) (wlStep B) := by
  classical
  have hwalk : ∀ i j i₃ j₃ i₄ j₄ : W,
      walkColorCount A (A i₃ j₃) (A i₄ j₄) i j =
        walkColorCount B (B (e i₃) (e j₃)) (B (e i₄) (e j₄)) (e i) (e j) := by
    intro i j i₃ j₃ i₄ j₄
    rw [walkColorCount_def, walkColorCount_def]
    refine Finset.card_nbij' (fun w ↦ e w) (fun v ↦ e.symm v) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨(h i w i₃ j₃).mp hw.1, (h w j i₄ j₄).mp hw.2⟩
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨(h i (e.symm v) i₃ j₃).mpr ?_, (h (e.symm v) j i₄ j₄).mpr ?_⟩
      · simpa using hv.1
      · simpa using hv.2
    · intro w _
      exact e.symm_apply_apply w
    · intro v _
      exact e.apply_symm_apply v
  intro i₁ j₁ i₂ j₂
  rw [wlStep_apply_eq_iff_walkColorCount, wlStep_apply_eq_iff_walkColorCount]
  refine and_congr (h i₁ j₁ i₂ j₂) ⟨fun hA r' s' ↦ ?_, fun hB r s ↦ ?_⟩
  · by_cases hr' : ∃ a b : V, B a b = r'
    · by_cases hs' : ∃ c d : V, B c d = s'
      · rcases hr' with ⟨a, b, rfl⟩
        rcases hs' with ⟨c, d, rfl⟩
        have h₁ := hwalk i₁ j₁ (e.symm a) (e.symm b) (e.symm c) (e.symm d)
        have h₂ := hwalk i₂ j₂ (e.symm a) (e.symm b) (e.symm c) (e.symm d)
        simp only [e.apply_symm_apply] at h₁ h₂
        rw [← h₁, ← h₂]
        exact hA _ _
      · push Not at hs'
        have hemp : ∀ u v : V, ({w : V | B u w = r' ∧ B w v = s'} : Finset V) = ∅ := by
          intro u v; ext w; simp [hs' w v]
        rw [walkColorCount_def, walkColorCount_def, hemp, hemp]
    · push Not at hr'
      have hemp : ∀ u v : V, ({w : V | B u w = r' ∧ B w v = s'} : Finset V) = ∅ := by
        intro u v; ext w; simp [hr' u w]
      rw [walkColorCount_def, walkColorCount_def, hemp, hemp]
  · by_cases hr : ∃ i₃ j₃ : W, A i₃ j₃ = r
    · by_cases hs : ∃ i₄ j₄ : W, A i₄ j₄ = s
      · rcases hr with ⟨i₃, j₃, rfl⟩
        rcases hs with ⟨i₄, j₄, rfl⟩
        rw [hwalk i₁ j₁ i₃ j₃ i₄ j₄, hwalk i₂ j₂ i₃ j₃ i₄ j₄]
        exact hB _ _
      · push Not at hs
        have hemp : ∀ i j : W, ({w : W | A i w = r ∧ A w j = s} : Finset W) = ∅ := by
          intro i j; ext w; simp [hs w j]
        rw [walkColorCount_def, walkColorCount_def, hemp, hemp]
    · push Not at hr
      have hemp : ∀ i j : W, ({w : W | A i w = r ∧ A w j = s} : Finset W) = ∅ := by
        intro i j; ext w; simp [hr i w]
      rw [walkColorCount_def, walkColorCount_def, hemp, hemp]

private lemma relEquivAlong_wlIter {W V γ δ : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (e : W ≃ V) {A : Matrix W W γ} {B : Matrix V V δ}
    (h : RelEquivAlong e A B) (k : ℕ) :
    RelEquivAlong e (wlIter k A) (wlIter k B) := by
  induction k with
  | zero =>
    intro i₁ j₁ i₂ j₂
    rw [wlIter_zero, wlIter_zero, canonicalPartitionMatrix_apply_eq_iff,
      canonicalPartitionMatrix_apply_eq_iff]
    by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂
    · subst h₁ h₂
      simp [h i₁ i₁ i₂ i₂]
    · subst h₁
      have he₂ : e i₂ ≠ e j₂ := fun heq ↦ h₂ (e.injective heq)
      simp [h₂, he₂]
    · subst h₂
      have he₁ : e i₁ ≠ e j₁ := fun heq ↦ h₁ (e.injective heq)
      simp [h₁, he₁]
    · have he₁ : e i₁ ≠ e j₁ := fun heq ↦ h₁ (e.injective heq)
      have he₂ : e i₂ ≠ e j₂ := fun heq ↦ h₂ (e.injective heq)
      simp [h₁, h₂, he₁, he₂, h i₁ j₁ i₂ j₂, h j₁ i₁ j₂ i₂]
  | succ k ih =>
    exact relEquivAlong_wlStep e ih

private lemma wlStabilizationTime_eq_of_relEquivAlong {W V γ δ : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (e : W ≃ V) {A : Matrix W W γ} {B : Matrix V V δ}
    (h : RelEquivAlong e A B) :
    wlStabilizationTime A = wlStabilizationTime B := by
  have hstab : ∀ k : ℕ,
      colorClasses (wlIter k A) = colorClasses (wlIter (k + 1) A) ↔
        colorClasses (wlIter k B) = colorClasses (wlIter (k + 1) B) := by
    intro k
    have hk := relEquivAlong_wlIter e h k
    have hk1 := relEquivAlong_wlIter e h (k + 1)
    rw [colorClasses_eq_iff_forall_eq_iff, colorClasses_eq_iff_forall_eq_iff]
    constructor
    · intro hA u₁ v₁ u₂ v₂
      have h₁ := hk (e.symm u₁) (e.symm v₁) (e.symm u₂) (e.symm v₂)
      have h₂ := hk1 (e.symm u₁) (e.symm v₁) (e.symm u₂) (e.symm v₂)
      simp only [e.apply_symm_apply] at h₁ h₂
      rw [← h₁, ← h₂]
      exact hA _ _ _ _
    · intro hB i₁ j₁ i₂ j₂
      rw [hk i₁ j₁ i₂ j₂, hk1 i₁ j₁ i₂ j₂]
      exact hB _ _ _ _
  apply le_antisymm
  · apply wlStabilizationTime_le_of_stabilized
    exact (hstab (wlStabilizationTime B)).mpr (colorClasses_wlIter_wlStabilizationTime_succ B)
  · apply wlStabilizationTime_le_of_stabilized
    exact (hstab (wlStabilizationTime A)).mp (colorClasses_wlIter_wlStabilizationTime_succ A)

/-- For any pair coloring `X : Matrix V V α` on any finite vertex type `V`, its stabilization time
is bounded by `maxWlIterations (Fintype.card V)`. -/
theorem wlStabilizationTime_le_maxWlIterations [Fintype V] [DecidableEq V] (X : Matrix V V α) :
    wlStabilizationTime X ≤ maxWlIterations (Fintype.card V) := by
  let n := Fintype.card V
  let e : Fin n ≃ V := (Fintype.equivFin V).symm
  let rep : ∀ c : α, (∃ q : Fin n × Fin n, X (e q.1) (e q.2) = c) → Fin (n * n) :=
    fun c hc ↦ finProdFinEquiv (Classical.choose hc)
  let X₀ : Matrix (Fin n) (Fin n) (Fin (n * n)) :=
    fun i j ↦ rep (X (e i) (e j)) ⟨(i, j), rfl⟩
  have hrel : RelEquivAlong e X₀ X := by
    intro i₁ j₁ i₂ j₂
    constructor
    · intro hEq
      have hex₁ : ∃ q : Fin n × Fin n, X (e q.1) (e q.2) = X (e i₁) (e j₁) := ⟨(i₁, j₁), rfl⟩
      have hex₂ : ∃ q : Fin n × Fin n, X (e q.1) (e q.2) = X (e i₂) (e j₂) := ⟨(i₂, j₂), rfl⟩
      have hpair : Classical.choose hex₁ = Classical.choose hex₂ :=
        finProdFinEquiv.injective hEq
      have h₁ := Classical.choose_spec hex₁
      have h₂ := Classical.choose_spec hex₂
      rw [← h₁, ← h₂, hpair]
    · intro hEq
      dsimp only [X₀]
      congr 1
  rw [← wlStabilizationTime_eq_of_relEquivAlong e hrel, maxWlIterations_def]
  exact Finset.le_sup (Finset.mem_univ X₀)

/-- On `0` vertices, the worst-case Weisfeiler--Leman stabilization time is `0`. -/
@[simp, grind =]
theorem maxWlIterations_zero : maxWlIterations 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxWlIterations_le_sq 0)

/-- On `1` vertex, the worst-case Weisfeiler--Leman stabilization time is `0`. -/
@[simp, grind =]
theorem maxWlIterations_one : maxWlIterations 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxWlIterations_def, Finset.sup_le_iff]
  intro X _
  apply wlStabilizationTime_le_of_stabilized
  rw [colorClasses_eq_iff_forall_eq_iff]
  intro u₁ v₁ u₂ v₂
  rw [Subsingleton.elim u₁ u₂, Subsingleton.elim v₁ v₂]
  simp

/-- For every `n ≥ 2`, the worst-case `n`-vertex Weisfeiler--Leman stabilization time is at least
`1` ($0$ iterations never suffice in the worst case on $n \ge 2$ vertices). -/
theorem one_le_maxWlIterations_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ maxWlIterations n := by
  have hn_one : 1 < n * n :=
    calc
      1 < 2 * 2 := by decide
      _ ≤ n * n := Nat.mul_le_mul hn hn
  have hn_pos : 0 < n * n := Nat.zero_lt_of_lt hn_one
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let c₀ : Fin (n * n) := ⟨0, hn_pos⟩
  let c₁ : Fin (n * n) := ⟨1, hn_one⟩
  have hv₀₁ : v₀ ≠ v₁ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [v₀, v₁] at hval
    omega
  have hc₁₀ : c₁ ≠ c₀ := by
    intro h
    have hval := congr_arg Fin.val h
    dsimp [c₀, c₁] at hval
    omega
  let X : Matrix (Fin n) (Fin n) (Fin (n * n)) :=
    fun i j ↦ if i = v₀ ∧ j = v₁ then c₁ else c₀
  have hX₀₀ : X v₀ v₀ = c₀ := by simp [X, hv₀₁]
  have hX₁₁ : X v₁ v₁ = c₀ := by simp [X, hv₀₁.symm]
  have hX₀₁ : X v₀ v₁ = c₁ := by simp [X]
  have hiter0_eq : wlIter 0 X v₀ v₀ = wlIter 0 X v₁ v₁ := by
    rw [wlIter_zero, canonicalPartitionMatrix_apply_eq_iff, rainbowRefine_apply_diag,
      rainbowRefine_apply_diag, hX₀₀, hX₁₁]
  let r : Set (Fin n × Fin n) := wlIter 0 X v₀ v₁
  let s : Set (Fin n × Fin n) := wlIter 0 X v₁ v₀
  have hcount₀ : 0 < @walkColorCount (Fin n) (Set (Fin n × Fin n)) _ (Classical.decEq _)
      (wlIter 0 X) r s v₀ v₀ := by
    rw [walkColorCount_def, Finset.card_pos]
    exact ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have hcount₁ : @walkColorCount (Fin n) (Set (Fin n × Fin n)) _ (Classical.decEq _)
      (wlIter 0 X) r s v₁ v₁ = 0 := by
    rw [walkColorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    have hEq : rainbowRefine X v₁ w = rainbowRefine X v₀ v₁ :=
      (canonicalPartitionMatrix_apply_eq_iff (rainbowRefine X) v₁ w v₀ v₁).mp hw.1
    have hfst := congr_arg Prod.fst hEq
    rw [fst_rainbowRefine_apply, fst_rainbowRefine_apply, hX₀₁] at hfst
    dsimp [X] at hfst
    split_ifs at hfst with hcond
    · exact hv₀₁.symm hcond.1
    · exact hc₁₀ hfst.symm
  have hne : colorClasses (wlIter 0 X) ≠ colorClasses (wlIter 1 X) := by
    intro hEq
    have h1 := (colorClasses_eq_iff_forall_eq_iff.mp hEq v₀ v₀ v₁ v₁).mp hiter0_eq
    rw [wlIter_succ] at h1
    have hwalk := (@wlStep_apply_eq_iff_walkColorCount (Fin n) (Set (Fin n × Fin n)) _
      (Classical.decEq _) (wlIter 0 X) v₀ v₀ v₁ v₁).mp h1
    have hEqCount := hwalk.2 r s
    omega
  have hstab_ne : wlStabilizationTime X ≠ 0 := by
    intro hzero
    have hspec := colorClasses_wlIter_wlStabilizationTime_succ X
    rw [hzero] at hspec
    exact hne hspec
  have hle : wlStabilizationTime X ≤ maxWlIterations n := by
    rw [maxWlIterations_def]
    exact Finset.le_sup (Finset.mem_univ X)
  omega

/-- For `n ≥ 2`, `maxWlIterations n` is never `≤ 0`. -/
theorem not_maxWlIterations_le_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ maxWlIterations n ≤ 0 := by
  have h := one_le_maxWlIterations_of_two_le hn
  omega

end Stabilization

end PaperLib.WeisfeilerLeman
