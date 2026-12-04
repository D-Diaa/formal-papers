/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Character
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Trace

/-!
# Block-Matrix Realization of Induced Representations

This module develops the concrete block-matrix realization of an induced representation of a group
`G` from a subgroup `H ≤ G` relative to a right-coset transversal `S : ι → G`, proves its trace
and characteristic-polynomial invariance laws, and establishes a Schur-complement determinant
formula for block-cyclic shift matrices. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Representation.IsRightCosetTransversal`: predicate asserting that `S : ι → G` indexes a
  complete set of right-coset representatives for `H` in `G` (equivalently, `i ↦ (S i)⁻¹ H` is
  bijective onto `G ⧸ H`).
* `Representation.IsRightCosetTransversal.equivQuotient`: the canonical equivalence `ι ≃ G ⧸ H`
  induced by a right-coset transversal.
* `Representation.zeroExtMatrix`: zero-extension of a matrix monoid homomorphism
  `A : H →* Matrix d d k` from `H` to `G`.
* `Representation.blockIndMatrix`: the `(ι × d) × (ι × d)` block-induced matrix with `(i, j)`
  block `zeroExtMatrix H A (S i * σ * (S j)⁻¹)`.
* `Representation.blockIndMatrixHom`: the monoid homomorphism `G →* Matrix (ι × d) (ι × d) k`
  afforded by `blockIndMatrix`.
* `Representation.blockIndRep`: the linear representation `Representation k G (ι × d → k)`
  afforded by `blockIndMatrixHom`.
* `Representation.blockCycleMatrix`: the block-cyclic shift matrix of length `l` with wrap-around
  block `M`.

## Main results

* `Representation.isRightCosetTransversal_iff`,
  `Representation.IsRightCosetTransversal.existsUnique`,
  `Representation.IsRightCosetTransversal.eq_of_mul_inv_mem`,
  `Representation.IsRightCosetTransversal.comp_equiv`,
  `Representation.exists_rightCosetTransversal`: coset uniqueness characterization, equivalence
  reindexing, and existence of right-coset transversals for every subgroup.
* `Representation.blockIndMatrix_one`, `Representation.blockIndMatrix_mul`: identity and
  multiplicativity laws for the block-induced matrix construction.
* `Representation.trace_blockIndMatrix`, `Representation.blockIndRep_character`: identification of
  the trace of `blockIndMatrix H S A σ` (and character of `blockIndRep`) with
  `Subgroup.indClassFun H (fun h ↦ Matrix.trace (A h)) σ`.
* `Representation.det_one_sub_smul_blockIndMatrix_conj`,
  `Representation.det_one_sub_smul_blockIndMatrix_transversal`: conjugacy and transversal
  invariance of `det (1 - t • blockIndMatrix H S A σ)`.
* `Representation.det_one_sub_smul_blockCycleMatrix`: Schur-complement determinant formula
  `det (1 - t • blockCycleMatrix l M) = det (1 - t ^ l • M)` for `0 < l`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics 211,
  Springer New York, Ch. XVIII (§§1–7), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Graduate Texts in Mathematics 42,
  Springer-Verlag, New York, Ch. 3 and Ch. 7 (§§7.1–7.2).
* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Ch. 5.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Ch. 0, ISBN 978-0-521-54823-6.

## Tags

representation theory, induced representation, block matrix, right-coset transversal, character,
Schur complement, determinant
-/

universe u v w z w'

namespace Representation

public section

section RightCosetTransversal

variable {G : Type v} [Group G] {ι : Type w} {ι' : Type w'}

/-- A family `S : ι → G` is a right-coset transversal for `H` in `G` if `i ↦ H (S i)` is a
bijection onto the right cosets of `H`, equivalently `i ↦ (S i)⁻¹ H` is a bijection `ι → G ⧸ H`. -/
def IsRightCosetTransversal (H : Subgroup G) (S : ι → G) : Prop :=
  Function.Bijective (fun i : ι ↦ (QuotientGroup.mk (S i)⁻¹ : G ⧸ H))

/-- Unfolding lemma for `IsRightCosetTransversal`. -/
theorem isRightCosetTransversal_def (H : Subgroup G) (S : ι → G) :
    IsRightCosetTransversal H S ↔
      Function.Bijective (fun i : ι ↦ (QuotientGroup.mk (S i)⁻¹ : G ⧸ H)) := by
  exact Iff.rfl

private theorem mk_inv_eq_iff (H : Subgroup G) (x y : G) :
    (QuotientGroup.mk x⁻¹ : G ⧸ H) = QuotientGroup.mk y⁻¹ ↔ x * y⁻¹ ∈ H := by
  rw [QuotientGroup.eq, inv_inv]

private theorem mul_inv_mem_symm {H : Subgroup G} {x y : G} (h : x * y⁻¹ ∈ H) :
    y * x⁻¹ ∈ H := by
  simpa only [mul_inv_rev, inv_inv] using H.inv_mem h

/-- A family `S : ι → G` is a right-coset transversal for `H` if and only if every `g : G`
satisfies `g * (S i)⁻¹ ∈ H` for a unique index `i : ι`. -/
theorem isRightCosetTransversal_iff (H : Subgroup G) (S : ι → G) :
    IsRightCosetTransversal H S ↔ ∀ g : G, ∃! i : ι, g * (S i)⁻¹ ∈ H := by
  rw [isRightCosetTransversal_def]
  constructor
  · rintro ⟨hinj, hsurj⟩ g
    obtain ⟨i, hi⟩ := hsurj (QuotientGroup.mk g⁻¹)
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · exact mul_inv_mem_symm ((mk_inv_eq_iff H (S i) g).mp hi)
    · apply hinj
      rw [hi, mk_inv_eq_iff]
      exact mul_inv_mem_symm hj
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun q ↦ ?_⟩
    · have hmem : S i * (S j)⁻¹ ∈ H := (mk_inv_eq_iff H (S i) (S j)).mp hij
      obtain ⟨k, _, hkuniq⟩ := h (S i)
      have hik : i = k := hkuniq i (by dsimp only; rw [mul_inv_cancel]; exact H.one_mem)
      have hjk : j = k := hkuniq j hmem
      exact hik.trans hjk.symm
    · refine Quotient.inductionOn' q fun x ↦ ?_
      obtain ⟨i, hi, _⟩ := h x⁻¹
      refine ⟨i, ?_⟩
      rw [← inv_inv x, mk_inv_eq_iff]
      exact mul_inv_mem_symm hi

/-- Every group element `g` lies in a unique right coset `H * S i`. -/
theorem IsRightCosetTransversal.existsUnique {H : Subgroup G} {S : ι → G}
    (hS : IsRightCosetTransversal H S) (g : G) :
    ∃! i : ι, g * (S i)⁻¹ ∈ H :=
  (isRightCosetTransversal_iff H S).mp hS g

/-- Distinct elements of a right-coset transversal represent distinct right cosets. -/
theorem IsRightCosetTransversal.eq_of_mul_inv_mem {H : Subgroup G} {S : ι → G}
    (hS : IsRightCosetTransversal H S) {i j : ι} (h : S i * (S j)⁻¹ ∈ H) : i = j := by
  obtain ⟨k, _, hk⟩ := hS.existsUnique (S i)
  exact (hk i (by dsimp only; rw [mul_inv_cancel]; exact H.one_mem)).trans (hk j h).symm

/-- The bijection `ι ≃ G ⧸ H` induced by a right-coset transversal `S : ι → G`. -/
noncomputable def IsRightCosetTransversal.equivQuotient {H : Subgroup G} {S : ι → G}
    (hS : IsRightCosetTransversal H S) : ι ≃ G ⧸ H :=
  Equiv.ofBijective (fun i ↦ (QuotientGroup.mk (S i)⁻¹ : G ⧸ H))
    ((isRightCosetTransversal_def H S).mp hS)

/-- Unfolding lemma for `IsRightCosetTransversal.equivQuotient`. -/
theorem IsRightCosetTransversal.equivQuotient_def {H : Subgroup G} {S : ι → G}
    (hS : IsRightCosetTransversal H S) :
    hS.equivQuotient = Equiv.ofBijective (fun i ↦ (QuotientGroup.mk (S i)⁻¹ : G ⧸ H))
      ((isRightCosetTransversal_def H S).mp hS) := by
  rfl

/-- Applying `hS.equivQuotient` sends `i` to the left coset `(S i)⁻¹ H`. -/
@[simp]
theorem IsRightCosetTransversal.equivQuotient_apply {H : Subgroup G} {S : ι → G}
    (hS : IsRightCosetTransversal H S) (i : ι) :
    hS.equivQuotient i = (QuotientGroup.mk (S i)⁻¹ : G ⧸ H) := by
  rfl

/-- Reindexing a right-coset transversal along an equivalence yields a right-coset transversal. -/
theorem IsRightCosetTransversal.comp_equiv {H : Subgroup G} {S : ι → G}
    (hS : IsRightCosetTransversal H S) (e : ι' ≃ ι) :
    IsRightCosetTransversal H (S ∘ e) :=
  hS.comp e.bijective

/-- Every subgroup `H ≤ G` admits a right-coset transversal indexed by `G ⧸ H`. -/
theorem exists_rightCosetTransversal (H : Subgroup G) :
    ∃ S : (G ⧸ H) → G, IsRightCosetTransversal H S := by
  refine ⟨fun q ↦ (Quotient.out q)⁻¹, ?_⟩
  rw [isRightCosetTransversal_def]
  have hfun : (fun q : G ⧸ H ↦ (QuotientGroup.mk ((Quotient.out q)⁻¹)⁻¹ : G ⧸ H)) = id := by
    funext q
    simp only [inv_inv, QuotientGroup.out_eq', id_eq]
  rw [hfun]
  exact Function.bijective_id

end RightCosetTransversal

section ExtMatrix

variable {k : Type u} {G : Type v} {d : Type z}
variable [Semiring k] [Group G] [Fintype d] [DecidableEq d]

/-- The zero-extension of a matrix homomorphism `A : H →* Matrix d d k` to all of `G`. -/
def zeroExtMatrix (H : Subgroup G) [DecidablePred (· ∈ H)]
    (A : H →* Matrix d d k) (g : G) : Matrix d d k :=
  if h : g ∈ H then A ⟨g, h⟩ else 0

/-- Unfolding lemma for `zeroExtMatrix`. -/
theorem zeroExtMatrix_def (H : Subgroup G) [DecidablePred (· ∈ H)] (A : H →* Matrix d d k) :
    zeroExtMatrix H A = fun g ↦ if h : g ∈ H then A ⟨g, h⟩ else 0 := by
  rfl

/-- On elements of `H`, `zeroExtMatrix H A` agrees with `A`. -/
@[simp]
theorem zeroExtMatrix_of_mem (H : Subgroup G) [DecidablePred (· ∈ H)]
    (A : H →* Matrix d d k) {g : G} (hg : g ∈ H) :
    zeroExtMatrix H A g = A ⟨g, hg⟩ := by
  rw [zeroExtMatrix, dite_eq_left hg]

/-- Outside `H`, `zeroExtMatrix H A` vanishes. -/
@[simp]
theorem zeroExtMatrix_of_notMem (H : Subgroup G) [DecidablePred (· ∈ H)]
    (A : H →* Matrix d d k) {g : G} (hg : g ∉ H) :
    zeroExtMatrix H A g = 0 := by
  rw [zeroExtMatrix, dite_eq_right hg]

/-- At the identity element `1 : G`, `zeroExtMatrix H A` evaluates to the identity matrix. -/
theorem zeroExtMatrix_one (H : Subgroup G) [DecidablePred (· ∈ H)]
    (A : H →* Matrix d d k) :
    zeroExtMatrix H A 1 = 1 := by
  rw [zeroExtMatrix_of_mem H A H.one_mem]
  exact A.map_one

end ExtMatrix

section BlockIndMatrix

variable {k : Type u} {G : Type v} {ι : Type w} {ι' : Type w'} {d : Type z}
variable [Group G] [Fintype d] [DecidableEq d]

/-- Entry invariance of the identity matrix under any injective index reindexing. -/
private theorem matrix_one_apply_inj {R α β : Type*} [Zero R] [One R]
    [DecidableEq α] [DecidableEq β] {φ : α → β} (hφ : Function.Injective φ) (x y : α) :
    (1 : Matrix β β R) (φ x) (φ y) = (1 : Matrix α α R) x y := by
  by_cases h : x = y
  · subst h
    simp only [Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne (fun hxy ↦ h (hφ hxy)), Matrix.one_apply_ne h]

/-- The concrete `(ι × d) × (ι × d)` block-induced matrix of `A : H →* Matrix d d k` relative to
a right-coset transversal `S : ι → G`, evaluated at `σ : G`. -/
def blockIndMatrix [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (S : ι → G) (A : H →* Matrix d d k) (σ : G) : Matrix (ι × d) (ι × d) k :=
  fun p q ↦ zeroExtMatrix H A (S p.1 * σ * (S q.1)⁻¹) p.2 q.2

/-- Unfolding lemma for `blockIndMatrix`. -/
theorem blockIndMatrix_def [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (S : ι → G) (A : H →* Matrix d d k) (σ : G) :
    blockIndMatrix H S A σ = fun p q ↦ zeroExtMatrix H A (S p.1 * σ * (S q.1)⁻¹) p.2 q.2 := by
  rfl

/-- Entry formula for `blockIndMatrix`. -/
@[simp]
theorem blockIndMatrix_apply [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (S : ι → G) (A : H →* Matrix d d k) (σ : G) (p q : ι × d) :
    blockIndMatrix H S A σ p q = zeroExtMatrix H A (S p.1 * σ * (S q.1)⁻¹) p.2 q.2 := by
  rfl

/-- Evaluating `blockIndMatrix` at the identity yields the identity matrix. -/
theorem blockIndMatrix_one [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [DecidableEq ι]
    (A : H →* Matrix d d k) :
    blockIndMatrix H S A 1 = 1 := by
  ext p q
  rw [blockIndMatrix_apply, mul_one]
  by_cases h1 : p.1 = q.1
  · rw [h1, mul_inv_cancel, zeroExtMatrix_one]
    by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      rw [h2, hpq, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
      rw [Matrix.one_apply_ne h2, Matrix.one_apply_ne hpq]
  · have hnot : S p.1 * (S q.1)⁻¹ ∉ H := fun hmem ↦ h1 (hS.eq_of_mul_inv_mem hmem)
    have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    rw [zeroExtMatrix_of_notMem H A hnot, Matrix.zero_apply, Matrix.one_apply_ne hpq]

/-- Block-matrix multiplication identity for a right-coset transversal: used for both
multiplicativity (`blockIndMatrix_mul`) and transversal change-of-basis. -/
private theorem sum_zeroExtMatrix_mul [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι]
    (A : H →* Matrix d d k) (x y : G) (a b : d) :
    ∑ r : ι × d, zeroExtMatrix H A (x * (S r.1)⁻¹) a r.2 * zeroExtMatrix H A (S r.1 * y) r.2 b =
      zeroExtMatrix H A (x * y) a b := by
  rw [Fintype.sum_prod_type]
  obtain ⟨k₀, hk₀, huniq⟩ := hS.existsUnique x
  rw [Finset.sum_eq_single k₀]
  · dsimp only
    rw [zeroExtMatrix_of_mem H A hk₀]
    have hsplit : x * y = (x * (S k₀)⁻¹) * (S k₀ * y) := by group
    by_cases h2 : S k₀ * y ∈ H
    · have hprod : x * y ∈ H := by
        rw [hsplit]
        exact H.mul_mem hk₀ h2
      rw [zeroExtMatrix_of_mem H A h2, zeroExtMatrix_of_mem H A hprod]
      have hmul : A ⟨x * y, hprod⟩ = A ⟨x * (S k₀)⁻¹, hk₀⟩ * A ⟨S k₀ * y, h2⟩ := by
        rw [← map_mul]
        congr 1
        ext
        exact hsplit
      rw [hmul, Matrix.mul_apply]
    · have hprod : x * y ∉ H := by
        intro hmem
        apply h2
        have h : (x * (S k₀)⁻¹)⁻¹ * (x * y) ∈ H := H.mul_mem (H.inv_mem hk₀) hmem
        simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using h
      rw [zeroExtMatrix_of_notMem H A h2, zeroExtMatrix_of_notMem H A hprod]
      simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
  · intro k _ hk
    dsimp only
    have hnot : x * (S k)⁻¹ ∉ H := fun hmem ↦ hk (huniq k hmem)
    simp only [zeroExtMatrix_of_notMem H A hnot, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ k₀) h

/-- The block-induced matrix assignment is multiplicative in `G`. -/
theorem blockIndMatrix_mul [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι]
    (A : H →* Matrix d d k) (σ τ : G) :
    blockIndMatrix H S A (σ * τ) = blockIndMatrix H S A σ * blockIndMatrix H S A τ := by
  ext p q
  rw [blockIndMatrix_apply, Matrix.mul_apply]
  have h := sum_zeroExtMatrix_mul H hS A (S p.1 * σ) (τ * (S q.1)⁻¹) p.2 q.2
  have harg : S p.1 * σ * (τ * (S q.1)⁻¹) = S p.1 * (σ * τ) * (S q.1)⁻¹ := by group
  rw [harg] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [blockIndMatrix_apply, mul_assoc]

/-- The monoid homomorphism `G →* Matrix (ι × d) (ι × d) k` given by `blockIndMatrix`. -/
def blockIndMatrixHom [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix d d k) : G →* Matrix (ι × d) (ι × d) k where
  toFun := blockIndMatrix H S A
  map_one' := blockIndMatrix_one H hS A
  map_mul' := blockIndMatrix_mul H hS A

/-- Unfolding lemma for `blockIndMatrixHom`. -/
theorem blockIndMatrixHom_def [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix d d k) :
    (blockIndMatrixHom H hS A : G → Matrix (ι × d) (ι × d) k) = blockIndMatrix H S A := by
  rfl

/-- Applying `blockIndMatrixHom` gives `blockIndMatrix`. -/
@[simp]
theorem blockIndMatrixHom_apply [Semiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix d d k) (σ : G) :
    blockIndMatrixHom H hS A σ = blockIndMatrix H S A σ := by
  rfl

/-- The linear representation `Representation k G (ι × d → k)` afforded by `blockIndMatrixHom`. -/
def blockIndRep [CommSemiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix d d k) : Representation k G (ι × d → k) where
  toFun σ := Matrix.toLin' (blockIndMatrix H S A σ)
  map_one' := by
    rw [blockIndMatrix_one H hS A, Matrix.toLin'_one]
    exact Module.End.one_eq_id.symm
  map_mul' σ τ := by
    rw [blockIndMatrix_mul H hS A σ τ, Matrix.toLin'_mul]
    exact (Module.End.mul_eq_comp _ _).symm

/-- Unfolding lemma for `blockIndRep`. -/
theorem blockIndRep_def [CommSemiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix d d k) :
    (blockIndRep H hS A : G → Module.End k (ι × d → k)) =
      fun σ ↦ Matrix.toLin' (blockIndMatrix H S A σ) := by
  rfl

/-- Applying `blockIndRep` gives `Matrix.toLin'` of `blockIndMatrix`. -/
@[simp]
theorem blockIndRep_apply [CommSemiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix d d k) (σ : G) :
    blockIndRep H hS A σ = Matrix.toLin' (blockIndMatrix H S A σ) := by
  rfl

/-- The trace of `blockIndMatrix H S A σ` equals the induced class function of `h ↦ trace (A h)`. -/
theorem trace_blockIndMatrix [CommSemiring k] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [H.FiniteIndex]
    (A : H →* Matrix d d k) (σ : G) :
    Matrix.trace (blockIndMatrix H S A σ) =
      Subgroup.indClassFun H (fun h : H ↦ Matrix.trace (A h)) σ := by
  classical
  -- Step 1: Establish conjugation invariance of `h ↦ trace (A h)` on `H`.
  let f : H → k := fun h ↦ Matrix.trace (A h)
  have hf_conj : ∀ y s : H, f (s * y * s⁻¹) = f y := by
    intro y s
    change Matrix.trace (A (s * y * s⁻¹)) = Matrix.trace (A y)
    rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
  -- Step 2: Match each diagonal `i`-block trace with `Function.indTerm f σ (S i)⁻¹`.
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : ι,
      ∑ a : d, blockIndMatrix H S A σ (i, a) (i, a) =
        Function.indTerm f σ (S i)⁻¹ := by
    intro i
    simp only [blockIndMatrix_apply]
    rw [Function.indTerm_apply]
    have heq : ((S i)⁻¹)⁻¹ * σ * (S i)⁻¹ = S i * σ * (S i)⁻¹ := by rw [inv_inv]
    rw [heq]
    by_cases hmem : S i * σ * (S i)⁻¹ ∈ H
    · rw [zeroExtMatrix_of_mem H A hmem, dite_eq_left hmem]
      rfl
    · rw [zeroExtMatrix_of_notMem H A hmem, dite_eq_right hmem]
      simp only [Matrix.zero_apply, Finset.sum_const_zero]
  simp_rw [hterm]
  -- Step 3: Reindex along `hS.equivQuotient : ι ≃ G ⧸ H` to match `Subgroup.indClassFun`.
  rw [Subgroup.indClassFun_apply]
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  refine Fintype.sum_equiv hS.equivQuotient _ _ fun i ↦ ?_
  have hmk : (QuotientGroup.mk (S i)⁻¹ : G ⧸ H) =
      QuotientGroup.mk (Quotient.out (hS.equivQuotient i)) := by
    rw [hS.equivQuotient_apply, QuotientGroup.out_eq']
  rw [Function.indTerm_eq_of_mk_eq_of_conj f hf_conj σ (S i)⁻¹
      (Quotient.out (hS.equivQuotient i)) hmk, Function.indTerm_apply]
  rfl

/-- The character of `blockIndRep` equals the induced class function of `h ↦ trace (A h)`. -/
theorem blockIndRep_character {F : Type u} [Field F] (H : Subgroup G) [DecidablePred (· ∈ H)]
    {S : ι → G} (hS : IsRightCosetTransversal H S) [Fintype ι] [DecidableEq ι] [H.FiniteIndex]
    (A : H →* Matrix d d F) (σ : G) :
    (blockIndRep H hS A).character σ =
      Subgroup.indClassFun H (fun h : H ↦ Matrix.trace (A h)) σ := by
  rw [Representation.character, blockIndRep_apply, Matrix.trace_toLin'_eq,
    trace_blockIndMatrix H hS A σ]

private theorem det_one_sub_smul_conj {R : Type u} {n : Type w}
    [CommRing R] [Fintype n] [DecidableEq n]
    (U U' M : Matrix n n R) (hUU' : U * U' = 1) (t : R) :
    Matrix.det (1 - t • (U * M * U')) = Matrix.det (1 - t • M) := by
  have h1 : 1 - t • (U * M * U') = U * (1 - t • M) * U' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU',
      Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU',
    Matrix.det_one, one_mul]

/-- For a fixed transversal `S`, `det (1 - t • blockIndMatrix H S A σ)` depends only on the
conjugacy class of `σ` in `G`. -/
theorem det_one_sub_smul_blockIndMatrix_conj [CommRing k] (H : Subgroup G)
    [DecidablePred (· ∈ H)] {S : ι → G} (hS : IsRightCosetTransversal H S)
    [Fintype ι] [DecidableEq ι] (A : H →* Matrix d d k) (t : k) (τ σ : G) :
    Matrix.det (1 - t • blockIndMatrix H S A (τ * σ * τ⁻¹)) =
      Matrix.det (1 - t • blockIndMatrix H S A σ) := by
  have hmul : blockIndMatrix H S A (τ * σ * τ⁻¹) =
      blockIndMatrix H S A τ * blockIndMatrix H S A σ * blockIndMatrix H S A τ⁻¹ := by
    rw [blockIndMatrix_mul H hS A (τ * σ) τ⁻¹, blockIndMatrix_mul H hS A τ σ]
  have hinv : blockIndMatrix H S A τ * blockIndMatrix H S A τ⁻¹ = 1 := by
    rw [← blockIndMatrix_mul H hS A τ τ⁻¹, mul_inv_cancel, blockIndMatrix_one H hS A]
  rw [hmul]
  exact det_one_sub_smul_conj _ _ _ hinv t

/-- Transversal change-of-basis identity: for two right-coset transversals `S, T : ι → G`
indexed by the same type `ι`, `blockIndMatrix H T A σ` is conjugate to `blockIndMatrix H S A σ`. -/
private theorem blockIndMatrix_conj_same_index [CommRing k] (H : Subgroup G)
    [DecidablePred (· ∈ H)] {S T : ι → G}
    (hS : IsRightCosetTransversal H S) (hT : IsRightCosetTransversal H T)
    [Fintype ι] [DecidableEq ι] (A : H →* Matrix d d k) (σ : G) :
    ∃ U U' : Matrix (ι × d) (ι × d) k,
      U * U' = 1 ∧ blockIndMatrix H T A σ = U * blockIndMatrix H S A σ * U' := by
  let U : Matrix (ι × d) (ι × d) k := fun p q ↦ zeroExtMatrix H A (T p.1 * (S q.1)⁻¹) p.2 q.2
  let U' : Matrix (ι × d) (ι × d) k := fun p q ↦ zeroExtMatrix H A (S p.1 * (T q.1)⁻¹) p.2 q.2
  refine ⟨U, U', ?_, ?_⟩
  · ext p q
    rw [Matrix.mul_apply]
    have h := sum_zeroExtMatrix_mul H hS A (T p.1) (T q.1)⁻¹ p.2 q.2
    change (∑ r : ι × d,
      zeroExtMatrix H A (T p.1 * (S r.1)⁻¹) p.2 r.2 *
        zeroExtMatrix H A (S r.1 * (T q.1)⁻¹) r.2 q.2) =
        (1 : Matrix (ι × d) (ι × d) k) p q
    rw [h]
    have h1 := congrFun (congrFun (blockIndMatrix_one H hT A) p) q
    simpa only [blockIndMatrix_apply, mul_one] using h1
  · ext p q
    rw [blockIndMatrix_apply, Matrix.mul_apply]
    have hUS : ∀ p r, (U * blockIndMatrix H S A σ) p r =
        zeroExtMatrix H A (T p.1 * σ * (S r.1)⁻¹) p.2 r.2 := by
      intro p r
      rw [Matrix.mul_apply]
      have h := sum_zeroExtMatrix_mul H hS A (T p.1) (σ * (S r.1)⁻¹) p.2 r.2
      rw [← mul_assoc] at h
      rw [← h]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [U, blockIndMatrix_apply, mul_assoc]
    simp_rw [hUS]
    exact (sum_zeroExtMatrix_mul H hS A (T p.1 * σ) (T q.1)⁻¹ p.2 q.2).symm

/-- The characteristic polynomial `det (1 - t • blockIndMatrix H S A σ)` is independent of the
choice of right-coset transversal `S` (even across different index types `ι` and `ι'`). -/
theorem det_one_sub_smul_blockIndMatrix_transversal [CommRing k] (H : Subgroup G)
    [DecidablePred (· ∈ H)] {S : ι → G} {T : ι' → G}
    (hS : IsRightCosetTransversal H S) (hT : IsRightCosetTransversal H T)
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (A : H →* Matrix d d k) (t : k) (σ : G) :
    Matrix.det (1 - t • blockIndMatrix H T A σ) =
      Matrix.det (1 - t • blockIndMatrix H S A σ) := by
  -- Step 1: Reindex `S` along `e = hT.equivQuotient.trans hS.equivQuotient.symm` to share `ι'`.
  let e : ι' ≃ ι := hT.equivQuotient.trans hS.equivQuotient.symm
  let eProd : (ι' × d) ≃ (ι × d) := _root_.Equiv.prodCongr e (_root_.Equiv.refl d)
  let S' : ι' → G := S ∘ e
  have hS' : IsRightCosetTransversal H S' := hS.comp_equiv e
  -- Step 2: Apply same-index transversal conjugation invariance on `ι'`.
  obtain ⟨U, U', hUU', hconj⟩ := blockIndMatrix_conj_same_index H hS' hT A σ
  rw [hconj, det_one_sub_smul_conj U U' _ hUU' t]
  -- Step 3: Reindex rows and columns simultaneously along `eProd` back to `S`.
  have hre : Matrix.reindex eProd eProd (1 - t • blockIndMatrix H S' A σ) =
      1 - t • blockIndMatrix H S A σ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      blockIndMatrix_apply, eProd, _root_.Equiv.prodCongr_symm, _root_.Equiv.prodCongr_apply,
      _root_.Equiv.refl_symm, _root_.Equiv.refl_apply, Prod.map_apply, S',
      Function.comp_apply, _root_.Equiv.apply_symm_apply]
    have h1 := matrix_one_apply_inj (R := k) (φ := fun p : ι × d ↦ (e.symm p.1, p.2))
      (fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h ↦ by
        obtain ⟨hi, ha⟩ := Prod.mk.inj h
        exact Prod.ext (e.symm.injective hi) ha)
      (i, a) (j, b)
    exact congrArg (· - _) h1
  rw [← Matrix.det_reindex_self eProd (1 - t • blockIndMatrix H S' A σ), hre]

end BlockIndMatrix

section BlockCycleMatrix

variable {k : Type u} {d : Type z}

/-- The block-cyclic shift matrix of length `l` with wrap-around block `M`: its `(a, b)` block
is `1` when `a + 1 = b`, `M` when `a + 1 = l` and `b = 0`, and `0` otherwise. -/
def blockCycleMatrix [Semiring k] [DecidableEq d]
    (l : ℕ) (M : Matrix d d k) : Matrix (Fin l × d) (Fin l × d) k :=
  fun p q ↦
    if p.1.1 + 1 = q.1.1 then (1 : Matrix d d k) p.2 q.2
    else if p.1.1 + 1 = l ∧ q.1.1 = 0 then M p.2 q.2
    else 0

/-- Unfolding lemma for `blockCycleMatrix`. -/
theorem blockCycleMatrix_def [Semiring k] [DecidableEq d]
    (l : ℕ) (M : Matrix d d k) :
    blockCycleMatrix l M =
      fun p q ↦
        if p.1.1 + 1 = q.1.1 then (1 : Matrix d d k) p.2 q.2
        else if p.1.1 + 1 = l ∧ q.1.1 = 0 then M p.2 q.2
        else 0 := by
  rfl

/-- Entry formula for `blockCycleMatrix`. -/
@[simp]
theorem blockCycleMatrix_apply [Semiring k] [DecidableEq d]
    (l : ℕ) (M : Matrix d d k) (p q : Fin l × d) :
    blockCycleMatrix l M p q =
      if p.1.1 + 1 = q.1.1 then (1 : Matrix d d k) p.2 q.2
      else if p.1.1 + 1 = l ∧ q.1.1 = 0 then M p.2 q.2
      else 0 := by
  rfl

/-- Equivalence splitting the first block `(0, x)` off from `Fin (n + 1) × d`. -/
private def splitFirstBlock (n : ℕ) (d : Type z) : (Fin (n + 1) × d) ≃ d ⊕ (Fin n × d) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
  invFun
    | Sum.inl x => (0, x)
    | Sum.inr (i, x) => (i.succ, x)
  left_inv p := by
    rcases p with ⟨i, x⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  right_inv s := by
    rcases s with x | ⟨i, x⟩ <;> rfl

/-- Upper-right `d × (Fin n × d)` block of `1 - t • blockCycleMatrix (n + 1) M`. -/
private def blockCycleTopRight [Ring k] [DecidableEq d] (n : ℕ) (t : k) :
    Matrix d (Fin n × d) k :=
  fun a q ↦ if q.1.1 = 0 then -(t • (1 : Matrix d d k) a q.2) else 0

/-- Lower-left `(Fin n × d) × d` block of `1 - t • blockCycleMatrix (n + 1) M`. -/
private def blockCycleBottomLeft [Ring k] (n : ℕ) (t : k) (M : Matrix d d k) :
    Matrix (Fin n × d) d k :=
  fun p b ↦ if p.1.1 + 1 = n then -(t • M p.2 b) else 0

/-- Lower-right `(Fin n × d) × (Fin n × d)` block of `1 - t • blockCycleMatrix (n + 1) M`. -/
private def blockCycleBottomRight [Ring k] [DecidableEq d] (n : ℕ) (t : k) :
    Matrix (Fin n × d) (Fin n × d) k :=
  fun p q ↦
    (1 : Matrix (Fin n × d) (Fin n × d) k) p q -
      if p.1.1 + 1 = q.1.1 then t • (1 : Matrix d d k) p.2 q.2 else 0

private theorem det_one_sub_smul_blockCycleMatrix_one [CommRing k] [Fintype d] [DecidableEq d]
    (t : k) (M : Matrix d d k) :
    Matrix.det (1 - t • blockCycleMatrix 1 M) = Matrix.det (1 - t ^ 1 • M) := by
  let e : (Fin 1 × d) ≃ d :=
    { toFun := Prod.snd
      invFun := fun x ↦ (0, x)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl }
  have hre : Matrix.reindex e e (1 - t • blockCycleMatrix 1 M) = 1 - t ^ 1 • M := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      blockCycleMatrix_apply, pow_one, e, Equiv.coe_fn_symm_mk, Fin.val_zero, zero_add,
      Nat.one_ne_zero, ↓reduceIte, and_self]
    have h1 := matrix_one_apply_inj (R := k) (φ := fun x : d ↦ ((0 : Fin 1), x))
      (fun _ _ h ↦ congrArg Prod.snd h) a b
    exact congrArg (· - _) h1
  rw [← Matrix.det_reindex_self e, hre]

private theorem reindex_one_sub_smul_blockCycleMatrix_succ [Ring k] [DecidableEq d]
    (m : ℕ) (t : k) (M : Matrix d d k) :
    let n' := m + 1
    Matrix.reindex (splitFirstBlock n' d) (splitFirstBlock n' d)
        (1 - t • blockCycleMatrix (n' + 1) M) =
      Matrix.fromBlocks 1 (blockCycleTopRight n' t)
        (blockCycleBottomLeft n' t M) (blockCycleBottomRight n' t) := by
  intro n'
  ext p q
  cases p with
  | inl a =>
    cases q with
    | inl b =>
      rw [Matrix.fromBlocks_apply₁₁]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.smul_apply, blockCycleMatrix_apply, splitFirstBlock, Equiv.coe_fn_symm_mk,
        Fin.val_zero, zero_add, Nat.succ_ne_zero, ↓reduceIte]
      have hne1 : 1 ≠ n' + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne1), smul_zero, sub_zero]
      exact matrix_one_apply_inj (R := k) (φ := fun x : d ↦ ((0 : Fin (n' + 1)), x))
        (fun _ _ h ↦ congrArg Prod.snd h) a b
    | inr q =>
      rw [Matrix.fromBlocks_apply₁₂]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.smul_apply, blockCycleMatrix_apply, splitFirstBlock, Equiv.coe_fn_symm_mk,
        Fin.val_zero, zero_add, Fin.val_succ, Nat.succ_ne_zero, and_false, ↓reduceIte]
      have hne : ((0 : Fin (n' + 1)), a) ≠ (q.1.succ, q.2) :=
        fun h ↦ (Fin.succ_ne_zero q.1).symm (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hne, zero_sub]
      change -(t • if 1 = q.1.1 + 1 then (1 : Matrix d d k) a q.2 else 0) =
        blockCycleTopRight n' t a q
      simp only [blockCycleTopRight]
      by_cases hq : q.1.1 = 0 <;> simp [hq]
  | inr p =>
    cases q with
    | inl b =>
      rw [Matrix.fromBlocks_apply₂₁]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.smul_apply, blockCycleMatrix_apply, splitFirstBlock, Equiv.coe_fn_symm_mk,
        Fin.val_zero, Fin.val_succ, and_true]
      have hne : (p.1.succ, p.2) ≠ ((0 : Fin (n' + 1)), b) :=
        fun h ↦ Fin.succ_ne_zero p.1 (congrArg Prod.fst h)
      have hne0 : p.1.1 + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [Matrix.one_apply_ne hne, zero_sub, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
      change -(t • if p.1.1 + 1 + 1 = n' + 1 then M p.2 b else 0) =
        blockCycleBottomLeft n' t M p b
      simp only [blockCycleBottomLeft]
      by_cases hp : p.1.1 + 1 = n' <;> simp [hp]
    | inr q =>
      rw [Matrix.fromBlocks_apply₂₂]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
        Matrix.smul_apply, blockCycleMatrix_apply, splitFirstBlock, Equiv.coe_fn_symm_mk,
        Fin.val_succ, Nat.succ_ne_zero, and_false, ↓reduceIte]
      have h1 := matrix_one_apply_inj (R := k) (φ := fun r : Fin n' × d ↦ (r.1.succ, r.2))
        (fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h ↦ by
          obtain ⟨hi, ha⟩ := Prod.mk.inj h
          exact Prod.ext (Fin.succ_inj.mp hi) ha)
        p q
      rw [h1]
      change (1 : Matrix (Fin n' × d) (Fin n' × d) k) p q -
          t • (if p.1.1 + 1 + 1 = q.1.1 + 1 then (1 : Matrix d d k) p.2 q.2 else 0) =
        blockCycleBottomRight n' t p q
      simp only [blockCycleBottomRight]
      by_cases hstep : p.1.1 + 1 = q.1.1 <;> simp [hstep]

private theorem schur_complement_blockCycleMatrix [CommRing k] [Fintype d] [DecidableEq d]
    {n' : ℕ} (hn' : 0 < n') (t : k) (M : Matrix d d k) :
    blockCycleBottomRight n' t - blockCycleBottomLeft n' t M * blockCycleTopRight n' t =
      1 - t • blockCycleMatrix n' (t • M) := by
  ext p q
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    blockCycleMatrix_apply]
  have hCB : (∑ x : d, blockCycleBottomLeft n' t M p x * blockCycleTopRight n' t x q) =
      if p.1.1 + 1 = n' ∧ q.1.1 = 0 then t • (t • M p.2 q.2) else 0 := by
    simp only [blockCycleBottomLeft, blockCycleTopRight]
    by_cases hp : p.1.1 + 1 = n'
    · by_cases hq : q.1.1 = 0
      · simp only [hp, hq, and_self, ↓reduceIte, neg_mul_neg, smul_eq_mul]
        rw [Finset.sum_eq_single q.2]
        · rw [Matrix.one_apply_eq, mul_one, mul_comm (t * M p.2 q.2) t]
        · intro x _ hx
          rw [Matrix.one_apply_ne hx, mul_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ q.2) h
      · simp [hp, hq]
    · simp [hp]
  rw [hCB]
  change (1 : Matrix (Fin n' × d) (Fin n' × d) k) p q -
      (if p.1.1 + 1 = q.1.1 then t • (1 : Matrix d d k) p.2 q.2 else 0) -
      (if p.1.1 + 1 = n' ∧ q.1.1 = 0 then t • (t • M p.2 q.2) else 0) =
    (1 : Matrix (Fin n' × d) (Fin n' × d) k) p q -
      t • (if p.1.1 + 1 = q.1.1 then (1 : Matrix d d k) p.2 q.2
        else if p.1.1 + 1 = n' ∧ q.1.1 = 0 then (t • M) p.2 q.2 else 0)
  by_cases hstep : p.1.1 + 1 = q.1.1
  · have hnot0 : q.1.1 ≠ 0 := by omega
    simp [hstep, hnot0]
  · by_cases hwrap : p.1.1 + 1 = n' ∧ q.1.1 = 0
    · have hne0 : n' ≠ 0 := Nat.ne_of_gt hn'
      simp [hwrap, hne0]
    · simp [hstep, hwrap]

/-- Schur-complement determinant formula for the block-cyclic shift matrix: for every `l > 0`,
`det (1 - t • blockCycleMatrix l M) = det (1 - t ^ l • M)`. -/
theorem det_one_sub_smul_blockCycleMatrix [CommRing k] [Fintype d] [DecidableEq d]
    {l : ℕ} (hl : 0 < l) (t : k) (M : Matrix d d k) :
    Matrix.det (1 - t • blockCycleMatrix l M) = Matrix.det (1 - t ^ l • M) := by
  induction l generalizing M with
  | zero => exact absurd hl (Nat.lt_irrefl 0)
  | succ n ih =>
    cases n with
    | zero => exact det_one_sub_smul_blockCycleMatrix_one t M
    | succ m =>
      let n' := m + 1
      -- Step 1: Partition off the first block `(0, x)` via `splitFirstBlock n' d`.
      have hre := reindex_one_sub_smul_blockCycleMatrix_succ m t M
      -- Step 2: Identify the Schur complement `D - C * B = 1 - t • blockCycleMatrix n' (t • M)`.
      have hschur := schur_complement_blockCycleMatrix (Nat.succ_pos m) t M
      -- Step 3: Apply the block Schur-complement formula and the induction hypothesis.
      rw [← Matrix.det_reindex_self (splitFirstBlock n' d) (1 - t • blockCycleMatrix (n' + 1) M),
        hre, Matrix.det_fromBlocks_one₁₁, hschur, ih (Nat.succ_pos m), smul_smul, ← pow_succ]

end BlockCycleMatrix

end

end Representation
