/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Probabilistic Coherence Spaces and Total Coherence Spaces

This module formalizes the foundational definitions and preliminary API for finite-web
probabilistic coherence spaces (Girard; Danos--Ehrhard) and total probabilistic coherence spaces
over the nonnegative reals `ℝ≥0`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `LinearLogic.polar`: polarity `P⊥` of a set of nonnegative real vectors on a finite web `S`.
- `LinearLogic.IsProbabilisticCoherenceSpace`, `LinearLogic.ProbabilisticCoherenceSpace`,
  `LinearLogic.ProbabilisticCoherenceSpace.dual`: predicate, bundled structure, and orthogonal
  dual space `X⊥` for finite-web probabilistic coherence spaces.
- `LinearLogic.tensorVec`, `LinearLogic.tensorSet`, `LinearLogic.piTensorVec`,
  `LinearLogic.piTensorSet`: elementary binary and indexed tensor vectors and their sets.
- `LinearLogic.kroneckerDelta`, `LinearLogic.matrixApply`, `LinearLogic.matrixMul`: basis
  indicators, matrix-vector application, and matrix composition on finite webs.
- `LinearLogic.pcsBool`, `LinearLogic.pcsTensor`, `LinearLogic.pcsLolli`, `LinearLogic.pcsPi`:
  Boolean, binary tensor, linear implication, and indexed tensor constructions on clique sets.
- `LinearLogic.totalPolar`, `LinearLogic.IsTotalCoherence`, `LinearLogic.TotalCoherenceSpace`,
  `LinearLogic.TotalCoherenceSpace.toProbabilisticCoherenceSpace`, `LinearLogic.boolTotal`,
  `LinearLogic.pcsTotalTensor`, `LinearLogic.pcsTotalLolli`: total polarity, total coherence
  spaces, and Boolean/tensor/implication totality.
- `LinearLogic.boolPCS`, `LinearLogic.boolTotalSpace`: bundled Boolean probabilistic and total
  probabilistic coherence spaces.

## Main results

- `LinearLogic.zero_mem_polar`, `LinearLogic.polar_antitone`, `LinearLogic.subset_polar_polar`,
  `LinearLogic.polar_polar_polar_eq`: basic closure and involution laws for `polar`.
- `LinearLogic.zero_mem_of_bipolar_eq`, `LinearLogic.IsProbabilisticCoherenceSpace.zero_mem`,
  `LinearLogic.ProbabilisticCoherenceSpace.zero_mem`,
  `LinearLogic.IsProbabilisticCoherenceSpace.polar`,
  `LinearLogic.ProbabilisticCoherenceSpace.dual_dual`: zero membership and polar duality.
- `LinearLogic.matrixApply_kroneckerDelta`, `LinearLogic.matrixApply_matrixMul`: basis extraction
  and associativity of matrix composition with `matrixApply`.
- `LinearLogic.tensorSet_subset_pcsTensor`, `LinearLogic.tensorVec_mem_pcsTensor`,
  `LinearLogic.mem_pcsLolli_iff`, `LinearLogic.mem_pcsLolli_iff_of_bipolar`,
  `LinearLogic.IsProbabilisticCoherenceSpace.mem_pcsLolli_iff`,
  `LinearLogic.piTensorSet_subset_pcsPi`, `LinearLogic.piTensorVec_mem_pcsPi`: tensor inclusions
  and matrix-action characterization of linear implication.
- `LinearLogic.totalPolar_subset_polar`, `LinearLogic.totalPolar_antitone`,
  `LinearLogic.subset_totalPolar_totalPolar`, `LinearLogic.pcsTotalLolli_eq_totalPolar`: basic
  properties of total polarity and the total-polar characterization of `pcsTotalLolli`.
- `LinearLogic.isProbabilisticCoherenceSpace_pcsBool`, `LinearLogic.isTotalCoherence_boolTotal`,
  `LinearLogic.not_isProbabilisticCoherenceSpace_empty`, `LinearLogic.not_mem_boolTotal_zero`,
  `LinearLogic.bernoulli_mem_boolTotal`: concrete positive, negative, and Bernoulli witnesses.

## References

* J.-Y. Girard, *Linear Logic*, Theoretical Computer Science **50** (1987), 1–101.
* [A. Blass, *A game semantics for linear logic*][MR1167694] (1992), *Annals of Pure and Applied
  Logic* **56**(1–3), 183–220, doi:10.1016/0168-0072(92)90073-9, MR1167694.
* J.-Y. Girard, *Between logic and quantic: a tract*, in *Linear Logic in Computer Science*,
  Cambridge University Press (2004).
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 2 (§§2.1, 2.6), ISBN 978-0-521-83378-3.
* V. Danos and T. Ehrhard, *Probabilistic coherence spaces as a model of higher-order probabilistic
  computation*, Information and Computation (2011).
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011] (2011), Cambridge Tracts in Mathematics,
  Cambridge University Press, doi:10.1017/CBO9780511910135.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), 2nd ed., Cambridge University Press,
  Ch. 0 & Ch. 8, ISBN 978-0-521-54823-6.

## Tags

linear logic, probabilistic coherence space, total coherence space, polar, linear implication
-/

public section

open scoped NNReal

universe u v w

namespace LinearLogic

/-! ### Polarity on finite webs -/

section Polar

/-- The polar set `P⊥` of `P : Set (S → ℝ≥0)`, consisting of all `y : S → ℝ≥0` whose pairing
`∑ a, x a * y a` with every `x ∈ P` is at most `1`. -/
def polar (S : Type u) [Fintype S] (P : Set (S → ℝ≥0)) : Set (S → ℝ≥0) :=
  {y | ∀ x ∈ P, ∑ a, x a * y a ≤ 1}

/-- Definitional unfolding of `polar`. -/
theorem polar_def (S : Type u) [Fintype S] (P : Set (S → ℝ≥0)) :
    polar S P = {y | ∀ x ∈ P, ∑ a, x a * y a ≤ 1} := by
  rfl

/-- Membership characterization for `polar`. -/
@[simp, grind =]
theorem mem_polar_iff {S : Type u} [Fintype S] {P : Set (S → ℝ≥0)} {y : S → ℝ≥0} :
    y ∈ polar S P ↔ ∀ x ∈ P, ∑ a, x a * y a ≤ 1 := by
  rfl

/-- The zero vector belongs to every polar set. -/
theorem zero_mem_polar {S : Type u} [Fintype S] (P : Set (S → ℝ≥0)) :
    (0 : S → ℝ≥0) ∈ polar S P := by
  intro _ _
  simp

/-- Taking the polar is antitone with respect to set inclusion. -/
theorem polar_antitone {S : Type u} [Fintype S] {P Q : Set (S → ℝ≥0)} (h : P ⊆ Q) :
    polar S Q ⊆ polar S P := by
  exact fun _ hy x hx ↦ hy x (h hx)

/-- Every set is contained in its bipolar. -/
theorem subset_polar_polar {S : Type u} [Fintype S] (P : Set (S → ℝ≥0)) :
    P ⊆ polar S (polar S P) := by
  intro x hx y hy
  simpa [mul_comm] using hy x hx

/-- Taking the polar three times agrees with taking the polar once. -/
theorem polar_polar_polar_eq {S : Type u} [Fintype S] (P : Set (S → ℝ≥0)) :
    polar S (polar S (polar S P)) = polar S P :=
  Set.Subset.antisymm (polar_antitone (subset_polar_polar P))
    (subset_polar_polar (polar S P))

end Polar

/-! ### Probabilistic coherence spaces -/

section PCS

/-- Predicate expressing that `(S, P)` is a finite-web probabilistic coherence space: `P` equals
its bipolar, and every coordinate of `S` is both bounded above on `P` and strictly positive on
some clique in `P`. -/
structure IsProbabilisticCoherenceSpace (S : Type u) [Fintype S] (P : Set (S → ℝ≥0)) :
    Prop where
  /-- `P` equals its own bipolar. -/
  bipolar_eq : polar S (polar S P) = P
  /-- Each coordinate is bounded across `P` by a strictly positive constant. -/
  bdd_dir : ∀ a, ∃ r : ℝ≥0, 0 < r ∧ ∀ x ∈ P, x a ≤ r
  /-- Each coordinate is strictly positive on at least one clique of `P`. -/
  pos_dir : ∀ a, ∃ x ∈ P, 0 < x a

/-- Unfolding characterization of `IsProbabilisticCoherenceSpace`. -/
theorem isProbabilisticCoherenceSpace_iff {S : Type u} [Fintype S] {P : Set (S → ℝ≥0)} :
    IsProbabilisticCoherenceSpace S P ↔
      polar S (polar S P) = P ∧
      (∀ a, ∃ r : ℝ≥0, 0 < r ∧ ∀ x ∈ P, x a ≤ r) ∧
      (∀ a, ∃ x ∈ P, 0 < x a) :=
  ⟨fun h ↦ ⟨h.bipolar_eq, h.bdd_dir, h.pos_dir⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A probabilistic coherence space over a finite web `S`. -/
@[ext]
structure ProbabilisticCoherenceSpace (S : Type u) [Fintype S] where
  /-- The set of cliques of the probabilistic coherence space. -/
  cliques : Set (S → ℝ≥0)
  /-- Proof that `cliques` satisfies the axioms of a probabilistic coherence space. -/
  isPCS : IsProbabilisticCoherenceSpace S cliques

/-- Any bipolar-closed set contains the zero vector. -/
theorem zero_mem_of_bipolar_eq {S : Type u} [Fintype S] {P : Set (S → ℝ≥0)}
    (hP : polar S (polar S P) = P) : (0 : S → ℝ≥0) ∈ P := by
  rw [← hP]
  exact zero_mem_polar (polar S P)

/-- Every probabilistic coherence space contains the zero vector. -/
@[simp]
theorem IsProbabilisticCoherenceSpace.zero_mem {S : Type u} [Fintype S] {P : Set (S → ℝ≥0)}
    (hP : IsProbabilisticCoherenceSpace S P) : (0 : S → ℝ≥0) ∈ P :=
  zero_mem_of_bipolar_eq hP.bipolar_eq

/-- Every bundled probabilistic coherence space contains the zero vector. -/
@[simp]
theorem ProbabilisticCoherenceSpace.zero_mem {S : Type u} [Fintype S]
    (X : ProbabilisticCoherenceSpace S) : (0 : S → ℝ≥0) ∈ X.cliques :=
  X.isPCS.zero_mem

/-- The polar of a probabilistic coherence space is again a probabilistic coherence space. -/
theorem IsProbabilisticCoherenceSpace.polar {S : Type u} [Fintype S] {P : Set (S → ℝ≥0)}
    (hP : IsProbabilisticCoherenceSpace S P) :
    IsProbabilisticCoherenceSpace S (LinearLogic.polar S P) where
  bipolar_eq := polar_polar_polar_eq P
  bdd_dir a := by
    obtain ⟨x, hx, hxa⟩ := hP.pos_dir a
    refine ⟨(x a)⁻¹, inv_pos.mpr hxa, fun y hy ↦ ?_⟩
    rw [mem_polar_iff] at hy
    have hle : x a * y a ≤ 1 := by
      calc
        x a * y a ≤ ∑ b, x b * y b :=
          Finset.single_le_sum (f := fun b ↦ x b * y b) (fun _ _ ↦ zero_le) (Finset.mem_univ a)
        _ ≤ 1 := hy x hx
    exact (NNReal.le_inv_iff_mul_le hxa.ne').mpr (by simpa [mul_comm] using hle)
  pos_dir a := by
    classical
    obtain ⟨r, hr, hxr⟩ := hP.bdd_dir a
    refine ⟨fun b ↦ if b = a then r⁻¹ else 0, ?_, by simp [hr]⟩
    rw [mem_polar_iff]
    intro x hx
    have hsum : (∑ b, x b * (if b = a then r⁻¹ else 0)) = x a * r⁻¹ := by
      rw [Fintype.sum_eq_single a (fun b hb ↦ by simp [hb])]
      simp
    rw [hsum]
    calc
      x a * r⁻¹ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_right (hxr x hx) zero_le
      _ = 1 := mul_inv_cancel₀ hr.ne'

/-- The dual (orthogonal) probabilistic coherence space `X⊥`. -/
def ProbabilisticCoherenceSpace.dual {S : Type u} [Fintype S]
    (X : ProbabilisticCoherenceSpace S) : ProbabilisticCoherenceSpace S :=
  ⟨polar S X.cliques, X.isPCS.polar⟩

/-- Definitional unfolding of `ProbabilisticCoherenceSpace.dual`. -/
theorem ProbabilisticCoherenceSpace.dual_def {S : Type u} [Fintype S]
    (X : ProbabilisticCoherenceSpace S) :
    X.dual = ⟨polar S X.cliques, X.isPCS.polar⟩ := by
  rfl

/-- The cliques of `X.dual` are the polar `polar S X.cliques`. -/
@[simp]
theorem ProbabilisticCoherenceSpace.dual_cliques {S : Type u} [Fintype S]
    (X : ProbabilisticCoherenceSpace S) :
    X.dual.cliques = polar S X.cliques := by
  rfl

/-- Polar duality on bundled probabilistic coherence spaces is an involution. -/
@[simp]
theorem ProbabilisticCoherenceSpace.dual_dual {S : Type u} [Fintype S]
    (X : ProbabilisticCoherenceSpace S) :
    X.dual.dual = X := by
  ext
  simp [X.isPCS.bipolar_eq]

end PCS

/-! ### Elementary tensors, Kronecker deltas, and matrix operations -/

section TensorsAndMatrices

/-- Elementary binary tensor product `(x ⊗ y)(a, b) = x a * y b`. -/
def tensorVec {S : Type u} {T : Type v} (x : S → ℝ≥0) (y : T → ℝ≥0) : S × T → ℝ≥0 :=
  fun p ↦ x p.1 * y p.2

/-- Definitional unfolding of `tensorVec`. -/
theorem tensorVec_def {S : Type u} {T : Type v} (x : S → ℝ≥0) (y : T → ℝ≥0) :
    tensorVec x y = fun p ↦ x p.1 * y p.2 := by
  rfl

/-- Evaluation of `tensorVec` at a pair. -/
@[simp]
theorem tensorVec_apply {S : Type u} {T : Type v} (x : S → ℝ≥0) (y : T → ℝ≥0) (p : S × T) :
    tensorVec x y p = x p.1 * y p.2 := by
  rfl

/-- Set of elementary binary tensor products `{x ⊗ y | x ∈ P, y ∈ Q}`. -/
def tensorSet {S : Type u} {T : Type v} (P : Set (S → ℝ≥0)) (Q : Set (T → ℝ≥0)) :
    Set (S × T → ℝ≥0) :=
  {z | ∃ x ∈ P, ∃ y ∈ Q, tensorVec x y = z}

/-- Definitional unfolding of `tensorSet`. -/
theorem tensorSet_def {S : Type u} {T : Type v} (P : Set (S → ℝ≥0)) (Q : Set (T → ℝ≥0)) :
    tensorSet P Q = {z | ∃ x ∈ P, ∃ y ∈ Q, tensorVec x y = z} := by
  rfl

/-- Membership characterization for `tensorSet`. -/
theorem mem_tensorSet_iff {S : Type u} {T : Type v} {P : Set (S → ℝ≥0)} {Q : Set (T → ℝ≥0)}
    {z : S × T → ℝ≥0} :
    z ∈ tensorSet P Q ↔ ∃ x ∈ P, ∃ y ∈ Q, tensorVec x y = z := by
  rfl

/-- An elementary tensor of members belongs to `tensorSet`. -/
theorem tensorVec_mem_tensorSet {S : Type u} {T : Type v} {P : Set (S → ℝ≥0)} {Q : Set (T → ℝ≥0)}
    {x : S → ℝ≥0} {y : T → ℝ≥0} (hx : x ∈ P) (hy : y ∈ Q) :
    tensorVec x y ∈ tensorSet P Q :=
  mem_tensorSet_iff.mpr ⟨x, hx, y, hy, rfl⟩

/-- Elementary indexed tensor product `g ↦ ∏ v, f v (g v)`. -/
def piTensorVec {V : Type u} {W : V → Type v} [Fintype V] (f : ∀ v, W v → ℝ≥0) :
    (∀ v, W v) → ℝ≥0 :=
  fun g ↦ ∏ v, f v (g v)

/-- Definitional unfolding of `piTensorVec`. -/
theorem piTensorVec_def {V : Type u} {W : V → Type v} [Fintype V] (f : ∀ v, W v → ℝ≥0) :
    piTensorVec f = fun g ↦ ∏ v, f v (g v) := by
  rfl

/-- Evaluation of `piTensorVec` at a dependent tuple. -/
@[simp]
theorem piTensorVec_apply {V : Type u} {W : V → Type v} [Fintype V] (f : ∀ v, W v → ℝ≥0)
    (g : ∀ v, W v) : piTensorVec f g = ∏ v, f v (g v) := by
  rfl

/-- Set of elementary indexed tensor products over a dependent family of clique sets. -/
def piTensorSet {V : Type u} {W : V → Type v} [Fintype V] (P : ∀ v, Set (W v → ℝ≥0)) :
    Set ((∀ v, W v) → ℝ≥0) :=
  {z | ∃ f : ∀ v, W v → ℝ≥0, (∀ v, f v ∈ P v) ∧ piTensorVec f = z}

/-- Definitional unfolding of `piTensorSet`. -/
theorem piTensorSet_def {V : Type u} {W : V → Type v} [Fintype V] (P : ∀ v, Set (W v → ℝ≥0)) :
    piTensorSet P = {z | ∃ f : ∀ v, W v → ℝ≥0, (∀ v, f v ∈ P v) ∧ piTensorVec f = z} := by
  rfl

/-- Membership characterization for `piTensorSet`. -/
theorem mem_piTensorSet_iff {V : Type u} {W : V → Type v} [Fintype V]
    {P : ∀ v, Set (W v → ℝ≥0)} {z : (∀ v, W v) → ℝ≥0} :
    z ∈ piTensorSet P ↔ ∃ f : ∀ v, W v → ℝ≥0, (∀ v, f v ∈ P v) ∧ piTensorVec f = z := by
  rfl

/-- An elementary indexed tensor of members belongs to `piTensorSet`. -/
theorem piTensorVec_mem_piTensorSet {V : Type u} {W : V → Type v} [Fintype V]
    {P : ∀ v, Set (W v → ℝ≥0)} {f : ∀ v, W v → ℝ≥0} (hf : ∀ v, f v ∈ P v) :
    piTensorVec f ∈ piTensorSet P :=
  mem_piTensorSet_iff.mpr ⟨f, hf, rfl⟩

/-- The Kronecker delta `δ a b : ℝ≥0`, equal to `1` when `a = b` and `0` otherwise. -/
def kroneckerDelta {S : Type u} [DecidableEq S] (a b : S) : ℝ≥0 :=
  if a = b then 1 else 0

/-- Definitional unfolding of `kroneckerDelta`. -/
theorem kroneckerDelta_def {S : Type u} [DecidableEq S] (a b : S) :
    kroneckerDelta a b = if a = b then 1 else 0 := by
  rfl

/-- Diagonal evaluation of `kroneckerDelta`. -/
@[simp]
theorem kroneckerDelta_self {S : Type u} [DecidableEq S] (a : S) : kroneckerDelta a a = 1 := by
  simp [kroneckerDelta_def]

/-- Off-diagonal evaluation of `kroneckerDelta`. -/
@[simp]
theorem kroneckerDelta_of_ne {S : Type u} [DecidableEq S] {a b : S} (h : a ≠ b) :
    kroneckerDelta a b = 0 := by
  simp [kroneckerDelta_def, h]

/-- Symmetry of `kroneckerDelta`. -/
theorem kroneckerDelta_comm {S : Type u} [DecidableEq S] (a b : S) :
    kroneckerDelta a b = kroneckerDelta b a := by
  simp [kroneckerDelta_def, eq_comm]

/-- Action of a nonnegative matrix `M : S × T → ℝ≥0` on a vector `x : S → ℝ≥0`. -/
def matrixApply {S : Type u} {T : Type v} [Fintype S] (M : S × T → ℝ≥0) (x : S → ℝ≥0) :
    T → ℝ≥0 :=
  fun b ↦ ∑ a, x a * M (a, b)

/-- Definitional unfolding of `matrixApply`. -/
theorem matrixApply_def {S : Type u} {T : Type v} [Fintype S] (M : S × T → ℝ≥0) (x : S → ℝ≥0) :
    matrixApply M x = fun b ↦ ∑ a, x a * M (a, b) := by
  rfl

/-- Pointwise evaluation of `matrixApply`. -/
@[simp]
theorem matrixApply_apply {S : Type u} {T : Type v} [Fintype S] (M : S × T → ℝ≥0)
    (x : S → ℝ≥0) (b : T) : matrixApply M x b = ∑ a, x a * M (a, b) := by
  rfl

/-- Multiplication of nonnegative matrices `M : S × T → ℝ≥0` and `N : T × U → ℝ≥0`. -/
def matrixMul {S : Type u} {T : Type v} {U : Type w} [Fintype T] (M : S × T → ℝ≥0)
    (N : T × U → ℝ≥0) : S × U → ℝ≥0 :=
  fun p ↦ ∑ b, M (p.1, b) * N (b, p.2)

/-- Definitional unfolding of `matrixMul`. -/
theorem matrixMul_def {S : Type u} {T : Type v} {U : Type w} [Fintype T] (M : S × T → ℝ≥0)
    (N : T × U → ℝ≥0) : matrixMul M N = fun p ↦ ∑ b, M (p.1, b) * N (b, p.2) := by
  rfl

/-- Pointwise evaluation of `matrixMul`. -/
@[simp]
theorem matrixMul_apply {S : Type u} {T : Type v} {U : Type w} [Fintype T] (M : S × T → ℝ≥0)
    (N : T × U → ℝ≥0) (p : S × U) : matrixMul M N p = ∑ b, M (p.1, b) * N (b, p.2) := by
  rfl

/-- Applying a matrix `M` to the basis vector `kroneckerDelta a` extracts row `a`. -/
theorem matrixApply_kroneckerDelta {S : Type u} {T : Type v} [Fintype S] [DecidableEq S]
    (M : S × T → ℝ≥0) (a : S) : matrixApply M (kroneckerDelta a) = fun b ↦ M (a, b) := by
  ext b
  rw [matrixApply_apply, Fintype.sum_eq_single a (fun c hc ↦ by simp [hc.symm])]
  simp

/-- Matrix multiplication corresponds to composition of `matrixApply`. -/
theorem matrixApply_matrixMul {S : Type u} {T : Type v} {U : Type w} [Fintype S] [Fintype T]
    (M : S × T → ℝ≥0) (N : T × U → ℝ≥0) (x : S → ℝ≥0) :
    matrixApply (matrixMul M N) x = matrixApply N (matrixApply M x) := by
  ext c
  simp only [matrixApply_apply, matrixMul_apply, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]

end TensorsAndMatrices

/-! ### Canonical PCS connectives -/

section Connectives

/-- The Boolean probabilistic coherence space clique set `{α | α true + α false ≤ 1}`. -/
def pcsBool : Set (Bool → ℝ≥0) :=
  {α | α true + α false ≤ 1}

/-- Definitional unfolding of `pcsBool`. -/
theorem pcsBool_def : pcsBool = {α | α true + α false ≤ 1} := by
  rfl

/-- Membership characterization for `pcsBool`. -/
@[simp]
theorem mem_pcsBool_iff {α : Bool → ℝ≥0} : α ∈ pcsBool ↔ α true + α false ≤ 1 := by
  rfl

/-- Tensor product of clique sets, defined as the bipolar of elementary tensor vectors. -/
def pcsTensor {S : Type u} {T : Type v} [Fintype S] [Fintype T] (P : Set (S → ℝ≥0))
    (Q : Set (T → ℝ≥0)) : Set (S × T → ℝ≥0) :=
  polar (S × T) (polar (S × T) (tensorSet P Q))

/-- Definitional unfolding of `pcsTensor`. -/
theorem pcsTensor_def {S : Type u} {T : Type v} [Fintype S] [Fintype T] (P : Set (S → ℝ≥0))
    (Q : Set (T → ℝ≥0)) :
    pcsTensor P Q = polar (S × T) (polar (S × T) (tensorSet P Q)) := by
  rfl

/-- Elementary tensors are contained in `pcsTensor`. -/
theorem tensorSet_subset_pcsTensor {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    (P : Set (S → ℝ≥0)) (Q : Set (T → ℝ≥0)) : tensorSet P Q ⊆ pcsTensor P Q := by
  exact subset_polar_polar (tensorSet P Q)

/-- Every elementary tensor `x ⊗ y` with `x ∈ P` and `y ∈ Q` lies in `pcsTensor P Q`. -/
theorem tensorVec_mem_pcsTensor {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    {P : Set (S → ℝ≥0)} {Q : Set (T → ℝ≥0)} {x : S → ℝ≥0} {y : T → ℝ≥0}
    (hx : x ∈ P) (hy : y ∈ Q) : tensorVec x y ∈ pcsTensor P Q :=
  tensorSet_subset_pcsTensor P Q (tensorVec_mem_tensorSet hx hy)

/-- Linear implication of clique sets, defined as `(P ⊙ Q⊥)⊥`. -/
def pcsLolli {S : Type u} {T : Type v} [Fintype S] [Fintype T] (P : Set (S → ℝ≥0))
    (Q : Set (T → ℝ≥0)) : Set (S × T → ℝ≥0) :=
  polar (S × T) (tensorSet P (polar T Q))

/-- Definitional unfolding of `pcsLolli`. -/
theorem pcsLolli_def {S : Type u} {T : Type v} [Fintype S] [Fintype T] (P : Set (S → ℝ≥0))
    (Q : Set (T → ℝ≥0)) : pcsLolli P Q = polar (S × T) (tensorSet P (polar T Q)) := by
  rfl

private theorem sum_tensorVec_mul_eq {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    (M : S × T → ℝ≥0) (x : S → ℝ≥0) (y : T → ℝ≥0) :
    ∑ p : S × T, tensorVec x y p * M p = ∑ b : T, y b * matrixApply M x b := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [tensorVec_apply, matrixApply_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Membership characterization for `pcsLolli` in terms of `matrixApply` into the bipolar of
`Q`. -/
@[simp]
theorem mem_pcsLolli_iff {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    {P : Set (S → ℝ≥0)} {Q : Set (T → ℝ≥0)} {M : S × T → ℝ≥0} :
    M ∈ pcsLolli P Q ↔ ∀ x ∈ P, matrixApply M x ∈ polar T (polar T Q) := by
  rw [pcsLolli_def, mem_polar_iff]
  constructor
  · intro h x hx
    rw [mem_polar_iff]
    intro y hy
    rw [← sum_tensorVec_mul_eq]
    exact h (tensorVec x y) (tensorVec_mem_tensorSet hx hy)
  · rintro h z hz
    rw [mem_tensorSet_iff] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [sum_tensorVec_mul_eq]
    have hMx := h x hx
    rw [mem_polar_iff] at hMx
    exact hMx y hy

/-- Membership characterization for `pcsLolli` when the codomain set is bipolar-closed. -/
theorem mem_pcsLolli_iff_of_bipolar {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    {P : Set (S → ℝ≥0)} {Q : Set (T → ℝ≥0)} (hQ : polar T (polar T Q) = Q) {M : S × T → ℝ≥0} :
    M ∈ pcsLolli P Q ↔ ∀ x ∈ P, matrixApply M x ∈ Q := by
  simp only [mem_pcsLolli_iff, hQ]

/-- Membership characterization for `pcsLolli` into a probabilistic coherence space. -/
theorem IsProbabilisticCoherenceSpace.mem_pcsLolli_iff {S : Type u} {T : Type v}
    [Fintype S] [Fintype T] {P : Set (S → ℝ≥0)} {Q : Set (T → ℝ≥0)}
    (hQ : IsProbabilisticCoherenceSpace T Q) {M : S × T → ℝ≥0} :
    M ∈ pcsLolli P Q ↔ ∀ x ∈ P, matrixApply M x ∈ Q :=
  LinearLogic.mem_pcsLolli_iff_of_bipolar hQ.bipolar_eq

/-- Indexed tensor product of clique sets, defined as the bipolar of `piTensorSet P`. -/
noncomputable def pcsPi {V : Type u} {W : V → Type v} [Fintype V] [∀ v, Fintype (W v)]
    (P : ∀ v, Set (W v → ℝ≥0)) : Set ((∀ v, W v) → ℝ≥0) := by
  classical
  exact polar (∀ v, W v) (polar (∀ v, W v) (piTensorSet P))

/-- Definitional unfolding of `pcsPi`. -/
theorem pcsPi_def {V : Type u} {W : V → Type v} [Fintype V] [∀ v, Fintype (W v)]
    [Fintype (∀ v, W v)] (P : ∀ v, Set (W v → ℝ≥0)) :
    pcsPi P = polar (∀ v, W v) (polar (∀ v, W v) (piTensorSet P)) := by
  rw [pcsPi]
  congr!

/-- Elementary indexed tensors are contained in `pcsPi`. -/
theorem piTensorSet_subset_pcsPi {V : Type u} {W : V → Type v} [Fintype V] [∀ v, Fintype (W v)]
    (P : ∀ v, Set (W v → ℝ≥0)) : piTensorSet P ⊆ pcsPi P := by
  classical
  rw [pcsPi_def]
  exact subset_polar_polar (piTensorSet P)

/-- Every elementary indexed tensor lies in `pcsPi`. -/
theorem piTensorVec_mem_pcsPi {V : Type u} {W : V → Type v} [Fintype V] [∀ v, Fintype (W v)]
    {P : ∀ v, Set (W v → ℝ≥0)} {f : ∀ v, W v → ℝ≥0} (hf : ∀ v, f v ∈ P v) :
    piTensorVec f ∈ pcsPi P :=
  piTensorSet_subset_pcsPi P (piTensorVec_mem_piTensorSet hf)

end Connectives

/-! ### Total polarity and total coherence spaces -/

section TotalCoherence

/-- The total polar `totalPolar S P T` of a subset `T` relative to `P`, consisting of all
`y ∈ polar S P` that pair to `1` with every `x ∈ T`. -/
def totalPolar (S : Type u) [Fintype S] (P T : Set (S → ℝ≥0)) : Set (S → ℝ≥0) :=
  {y ∈ polar S P | ∀ x ∈ T, ∑ a, x a * y a = 1}

/-- Definitional unfolding of `totalPolar`. -/
theorem totalPolar_def (S : Type u) [Fintype S] (P T : Set (S → ℝ≥0)) :
    totalPolar S P T = {y ∈ polar S P | ∀ x ∈ T, ∑ a, x a * y a = 1} := by
  rfl

/-- Membership characterization for `totalPolar`. -/
@[simp, grind =]
theorem mem_totalPolar_iff {S : Type u} [Fintype S] {P T : Set (S → ℝ≥0)} {y : S → ℝ≥0} :
    y ∈ totalPolar S P T ↔ y ∈ polar S P ∧ ∀ x ∈ T, ∑ a, x a * y a = 1 := by
  rfl

/-- Every element of `totalPolar S P T` lies in `polar S P`. -/
theorem totalPolar_subset_polar (S : Type u) [Fintype S] (P T : Set (S → ℝ≥0)) :
    totalPolar S P T ⊆ polar S P := by
  exact fun _ hy ↦ hy.1

/-- Total polarity is antitone in its second set argument. -/
theorem totalPolar_antitone {S : Type u} [Fintype S] (P : Set (S → ℝ≥0))
    {T₁ T₂ : Set (S → ℝ≥0)} (h : T₁ ⊆ T₂) :
    totalPolar S P T₂ ⊆ totalPolar S P T₁ := by
  exact fun _ hy ↦ ⟨hy.1, fun x hx ↦ hy.2 x (h hx)⟩

/-- Any subset of the bipolar `polar S (polar S P)` is contained in its total bipolar. -/
theorem subset_totalPolar_totalPolar {S : Type u} [Fintype S] {P T : Set (S → ℝ≥0)}
    (hT : T ⊆ polar S (polar S P)) :
    T ⊆ totalPolar S (polar S P) (totalPolar S P T) := by
  intro x hx
  exact ⟨hT hx, fun _ hy ↦ by simpa [mul_comm] using hy.2 x hx⟩

/-- Predicate expressing that `T` is a total coherence subset of `P`. -/
structure IsTotalCoherence (S : Type u) [Fintype S] (P T : Set (S → ℝ≥0)) : Prop where
  /-- Total elements are cliques in `P`. -/
  subset_cliques : T ⊆ P
  /-- `T` equals its own total bipolar relative to `P`. -/
  total_bipolar_eq : totalPolar S (polar S P) (totalPolar S P T) = T

/-- Unfolding characterization of `IsTotalCoherence`. -/
theorem isTotalCoherence_iff {S : Type u} [Fintype S] {P T : Set (S → ℝ≥0)} :
    IsTotalCoherence S P T ↔
      T ⊆ P ∧ totalPolar S (polar S P) (totalPolar S P T) = T :=
  ⟨fun h ↦ ⟨h.subset_cliques, h.total_bipolar_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A total probabilistic coherence space over a finite web `S`. -/
@[ext]
structure TotalCoherenceSpace (S : Type u) [Fintype S] where
  /-- The set of all cliques. -/
  cliques : Set (S → ℝ≥0)
  /-- The distinguished subset of total cliques. -/
  total : Set (S → ℝ≥0)
  /-- Proof that `(S, cliques)` is a probabilistic coherence space. -/
  isPCS : IsProbabilisticCoherenceSpace S cliques
  /-- Proof that `total` satisfies total coherence inside `cliques`. -/
  isTotal : IsTotalCoherence S cliques total

/-- Underlying probabilistic coherence space of a `TotalCoherenceSpace`. -/
def TotalCoherenceSpace.toProbabilisticCoherenceSpace {S : Type u} [Fintype S]
    (X : TotalCoherenceSpace S) : ProbabilisticCoherenceSpace S :=
  ⟨X.cliques, X.isPCS⟩

/-- Definitional unfolding of `TotalCoherenceSpace.toProbabilisticCoherenceSpace`. -/
theorem TotalCoherenceSpace.toProbabilisticCoherenceSpace_def {S : Type u} [Fintype S]
    (X : TotalCoherenceSpace S) :
    X.toProbabilisticCoherenceSpace = ⟨X.cliques, X.isPCS⟩ := by
  rfl

/-- The underlying probabilistic coherence space of `X` has the same cliques as `X`. -/
@[simp]
theorem TotalCoherenceSpace.toProbabilisticCoherenceSpace_cliques {S : Type u} [Fintype S]
    (X : TotalCoherenceSpace S) :
    X.toProbabilisticCoherenceSpace.cliques = X.cliques := by
  rfl

/-- The total cliques on Booleans: distributions summing to `1`. -/
def boolTotal : Set (Bool → ℝ≥0) :=
  {α | α true + α false = 1}

/-- Definitional unfolding of `boolTotal`. -/
theorem boolTotal_def : boolTotal = {α | α true + α false = 1} := by
  rfl

/-- Membership characterization for `boolTotal`. -/
@[simp]
theorem mem_boolTotal_iff {α : Bool → ℝ≥0} : α ∈ boolTotal ↔ α true + α false = 1 := by
  rfl

/-- Total cliques of a tensor product of total coherence spaces. -/
def pcsTotalTensor {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    (P TP : Set (S → ℝ≥0)) (Q TQ : Set (T → ℝ≥0)) : Set (S × T → ℝ≥0) :=
  totalPolar (S × T) (polar (S × T) (pcsTensor P Q))
    (totalPolar (S × T) (pcsTensor P Q) (tensorSet TP TQ))

/-- Definitional unfolding of `pcsTotalTensor`. -/
theorem pcsTotalTensor_def {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    (P TP : Set (S → ℝ≥0)) (Q TQ : Set (T → ℝ≥0)) :
    pcsTotalTensor P TP Q TQ =
      totalPolar (S × T) (polar (S × T) (pcsTensor P Q))
        (totalPolar (S × T) (pcsTensor P Q) (tensorSet TP TQ)) := by
  rfl

/-- Total cliques of linear implication: matrices in `pcsLolli P Q` mapping `TP` into `TQ`. -/
def pcsTotalLolli {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    (P TP : Set (S → ℝ≥0)) (Q TQ : Set (T → ℝ≥0)) : Set (S × T → ℝ≥0) :=
  {M ∈ pcsLolli P Q | ∀ x ∈ TP, matrixApply M x ∈ TQ}

/-- Definitional unfolding of `pcsTotalLolli`. -/
theorem pcsTotalLolli_def {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    (P TP : Set (S → ℝ≥0)) (Q TQ : Set (T → ℝ≥0)) :
    pcsTotalLolli P TP Q TQ = {M ∈ pcsLolli P Q | ∀ x ∈ TP, matrixApply M x ∈ TQ} := by
  rfl

/-- Membership characterization for `pcsTotalLolli`. -/
@[simp]
theorem mem_pcsTotalLolli_iff {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    {P TP : Set (S → ℝ≥0)} {Q TQ : Set (T → ℝ≥0)} {M : S × T → ℝ≥0} :
    M ∈ pcsTotalLolli P TP Q TQ ↔ M ∈ pcsLolli P Q ∧ ∀ x ∈ TP, matrixApply M x ∈ TQ := by
  rfl

/-- Under `TP ⊆ P` and `IsTotalCoherence T Q TQ`, `pcsTotalLolli` coincides with the total
polar characterization
`totalPolar (S × T) (polar (S × T) (pcsLolli P Q)) (tensorSet TP (totalPolar T Q TQ))`. -/
theorem pcsTotalLolli_eq_totalPolar {S : Type u} {T : Type v} [Fintype S] [Fintype T]
    {P TP : Set (S → ℝ≥0)} {Q TQ : Set (T → ℝ≥0)} (hTP : TP ⊆ P)
    (hTQ : IsTotalCoherence T Q TQ) :
    pcsTotalLolli P TP Q TQ =
      totalPolar (S × T) (polar (S × T) (pcsLolli P Q))
        (tensorSet TP (totalPolar T Q TQ)) := by
  ext M
  have hLolliBip : polar (S × T) (polar (S × T) (pcsLolli P Q)) = pcsLolli P Q := by
    rw [pcsLolli_def]
    exact polar_polar_polar_eq _
  rw [mem_pcsTotalLolli_iff, mem_totalPolar_iff, hLolliBip]
  constructor
  · rintro ⟨hM, htot⟩
    refine ⟨hM, ?_⟩
    rintro z hz
    rw [mem_tensorSet_iff] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [sum_tensorVec_mul_eq]
    rw [mem_totalPolar_iff] at hy
    simpa [mul_comm] using hy.2 (matrixApply M x) (htot x hx)
  · rintro ⟨hM, htot⟩
    refine ⟨hM, fun x hx ↦ ?_⟩
    rw [← hTQ.total_bipolar_eq, mem_totalPolar_iff]
    refine ⟨(mem_pcsLolli_iff.mp hM) x (hTP hx), fun y hy ↦ ?_⟩
    have hxy := htot (tensorVec x y) (tensorVec_mem_tensorSet hx hy)
    rw [sum_tensorVec_mul_eq] at hxy
    simpa [mul_comm] using hxy

end TotalCoherence

/-! ### Positive and negative carrier witnesses -/

section Witnesses

private theorem one_mem_polar_pcsBool : (fun _ : Bool ↦ (1 : ℝ≥0)) ∈ polar Bool pcsBool := by
  rw [mem_polar_iff]
  intro β hβ
  rw [mem_pcsBool_iff] at hβ
  simpa [Fintype.sum_bool] using hβ

/-- The Boolean clique set `pcsBool` forms a probabilistic coherence space. -/
theorem isProbabilisticCoherenceSpace_pcsBool :
    IsProbabilisticCoherenceSpace Bool pcsBool where
  bipolar_eq := by
    refine Set.Subset.antisymm ?_ (subset_polar_polar pcsBool)
    intro α hα
    rw [mem_polar_iff] at hα
    rw [mem_pcsBool_iff]
    have hsum := hα (fun _ ↦ 1) one_mem_polar_pcsBool
    simpa [Fintype.sum_bool] using hsum
  bdd_dir a := by
    refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    rw [mem_pcsBool_iff] at hx
    cases a
    · exact le_trans le_add_self hx
    · exact le_trans le_self_add hx
  pos_dir a := by
    refine ⟨kroneckerDelta a, ?_, by simp⟩
    rw [mem_pcsBool_iff]
    cases a <;> simp

/-- The bundled Boolean probabilistic coherence space. -/
def boolPCS : ProbabilisticCoherenceSpace Bool :=
  ⟨pcsBool, isProbabilisticCoherenceSpace_pcsBool⟩

/-- Definitional unfolding of `boolPCS`. -/
theorem boolPCS_def :
    boolPCS = ⟨pcsBool, isProbabilisticCoherenceSpace_pcsBool⟩ := by
  rfl

/-- The cliques of `boolPCS` are `pcsBool`. -/
@[simp]
theorem boolPCS_cliques : boolPCS.cliques = pcsBool := by
  rfl

/-- `boolTotal` satisfies total coherence inside `pcsBool`. -/
theorem isTotalCoherence_boolTotal :
    IsTotalCoherence Bool pcsBool boolTotal where
  subset_cliques _ hα := mem_pcsBool_iff.mpr (le_of_eq (mem_boolTotal_iff.mp hα))
  total_bipolar_eq := by
    refine Set.Subset.antisymm ?_ (subset_totalPolar_totalPolar ?_)
    · intro α hα
      rw [mem_totalPolar_iff] at hα
      rw [mem_boolTotal_iff]
      have hu : (fun _ : Bool ↦ (1 : ℝ≥0)) ∈ totalPolar Bool pcsBool boolTotal := by
        rw [mem_totalPolar_iff]
        refine ⟨one_mem_polar_pcsBool, fun β hβ ↦ ?_⟩
        rw [mem_boolTotal_iff] at hβ
        simpa [Fintype.sum_bool] using hβ
      have hsum := hα.2 (fun _ ↦ 1) hu
      simpa [Fintype.sum_bool] using hsum
    · intro α hα
      exact subset_polar_polar pcsBool (mem_pcsBool_iff.mpr (le_of_eq (mem_boolTotal_iff.mp hα)))

/-- The bundled Boolean total probabilistic coherence space. -/
def boolTotalSpace : TotalCoherenceSpace Bool :=
  ⟨pcsBool, boolTotal, isProbabilisticCoherenceSpace_pcsBool, isTotalCoherence_boolTotal⟩

/-- Definitional unfolding of `boolTotalSpace`. -/
theorem boolTotalSpace_def :
    boolTotalSpace =
      ⟨pcsBool, boolTotal, isProbabilisticCoherenceSpace_pcsBool,
        isTotalCoherence_boolTotal⟩ := by
  rfl

/-- The cliques of `boolTotalSpace` are `pcsBool`. -/
@[simp]
theorem boolTotalSpace_cliques : boolTotalSpace.cliques = pcsBool := by
  rfl

/-- The total cliques of `boolTotalSpace` are `boolTotal`. -/
@[simp]
theorem boolTotalSpace_total : boolTotalSpace.total = boolTotal := by
  rfl

/-- The empty set of vectors on a nonempty web is not a probabilistic coherence space. -/
theorem not_isProbabilisticCoherenceSpace_empty {S : Type u} [Fintype S] [Nonempty S] :
    ¬ IsProbabilisticCoherenceSpace S (∅ : Set (S → ℝ≥0)) := by
  intro h
  obtain ⟨x, hx, _⟩ := h.pos_dir (Classical.arbitrary S)
  exact hx

/-- The zero distribution on `Bool` does not belong to `boolTotal`. -/
theorem not_mem_boolTotal_zero : (0 : Bool → ℝ≥0) ∉ boolTotal := by
  simp

/-- Every Bernoulli parameter `p ≤ 1` defines a total Boolean distribution. -/
theorem bernoulli_mem_boolTotal (p : ℝ≥0) (hp : p ≤ 1) :
    (fun b ↦ if b then p else 1 - p) ∈ boolTotal := by
  rw [mem_boolTotal_iff]
  simp [add_tsub_cancel_of_le hp]

end Witnesses

end LinearLogic
