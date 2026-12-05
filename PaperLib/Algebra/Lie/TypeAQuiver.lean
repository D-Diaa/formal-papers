module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.Abel

/-!
# Type-A Quiver Cartan Matrices and Weight Lattices

This module develops the combinatorial Cartan matrices, weight lattices, root lattices, and
abstract weight realizations associated to a general Type-A quiver, as used in Kac--Moody
categorification (Khovanov--Lauda, Rouquier, and Brundan--Savage--Webster).

A Type-A quiver on a vertex type `I` is encoded by a fixed-point-free permutation
`succ : Equiv.Perm I` (`ShiftQuiver I`), giving each vertex `i : I` a unique outgoing arrow
`i → succ i` and a unique incoming arrow `succ⁻¹ i → i`. This simultaneously covers the linear
infinite quiver `A_∞` on `ℤ` (`aInftyQuiver`), the cyclic affine quivers `A_{n-1}^{(1)}` on
`ZMod n` for `n ≥ 2` (`affineTypeAQuiver`, including the `2`-cycle `A_1^{(1)}` with off-diagonal
Cartan entry `-2`), and arbitrary disjoint unions of Type-A quivers (`sigmaQuiver`).

## Main declarations

* `TypeAQuiver.ShiftQuiver`, `TypeAQuiver.ShiftQuiver.next`, `TypeAQuiver.ShiftQuiver.prev`:
  fixed-point-free permutation quiver and its successor and predecessor maps.
* `TypeAQuiver.ShiftQuiver.cartanMatrix`: generalized Cartan matrix with symmetry, off-diagonal
  nonpositivity, and exact five-case evaluation formulas.
* `TypeAQuiver.WeightLattice`, `TypeAQuiver.fundamentalWeight`, `TypeAQuiver.pairing`,
  `TypeAQuiver.IsDominant`, `TypeAQuiver.DominantWeights`,
  `TypeAQuiver.dominantWeightsEquivFinsuppNat`: weight lattice, coroot pairing, and dominant
  weights.
* `TypeAQuiver.ShiftQuiver.simpleRoot`, `TypeAQuiver.ShiftQuiver.rootLattice`,
  `TypeAQuiver.ShiftQuiver.sum_simpleRoot_eq_zero_of_invariant`: simple roots, root sublattice,
  and vanishing of simple-root sums on finite invariant subsets.
* `TypeAQuiver.WeightRealization`, `TypeAQuiver.weightLatticeRealization`,
  `TypeAQuiver.prodWeightRealization`: abstract weight realization interface and its finitely
  supported and unrestricted product realizations.
* `TypeAQuiver.aInftyQuiver`, `TypeAQuiver.affineTypeAQuiver`,
  `TypeAQuiver.sum_simpleRoot_affineTypeA`, `TypeAQuiver.sigmaQuiver`: standard infinite, affine,
  and disjoint-union Type-A quivers.
-/

public section

universe u v w

namespace TypeAQuiver

/-! ### 1. Shift Quivers -/

/-- A Type-A shift quiver on an index type `I` consists of a fixed-point-free permutation `succ`
representing the unique outgoing arrow `i → succ i` at every vertex `i : I`. -/
structure ShiftQuiver (I : Type u) where
  /-- The successor permutation assigning to each vertex `i` the target of its outgoing arrow. -/
  succ : Equiv.Perm I
  /-- The quiver has no loops: `succ` has no fixed points. -/
  succ_ne : ∀ i : I, succ i ≠ i

namespace ShiftQuiver

variable {I : Type u} (Q : ShiftQuiver I)

/-- The successor vertex along the unique outgoing arrow from `i`. -/
abbrev next (i : I) : I := Q.succ i

/-- The predecessor vertex along the unique incoming arrow to `i`. -/
abbrev prev (i : I) : I := Q.succ.symm i

theorem prev_next (i : I) : Q.prev (Q.next i) = i := Q.succ.symm_apply_apply i

theorem next_prev (i : I) : Q.next (Q.prev i) = i := Q.succ.apply_symm_apply i

@[simp] theorem next_ne (i : I) : Q.next i ≠ i := Q.succ_ne i

@[simp]
theorem prev_ne (i : I) : Q.prev i ≠ i := by
  intro h
  exact Q.succ_ne i (by simpa [prev] using congrArg Q.succ h.symm)

theorem ne_next (i : I) : i ≠ Q.next i := (Q.next_ne i).symm

theorem ne_prev (i : I) : i ≠ Q.prev i := (Q.prev_ne i).symm

theorem next_injective : Function.Injective Q.next := Q.succ.injective

theorem prev_injective : Function.Injective Q.prev := Q.succ.symm.injective

theorem next_eq_iff_eq_prev {i j : I} : Q.next i = j ↔ i = Q.prev j := Q.succ.eq_symm_apply.symm

theorem prev_eq_iff_eq_next {i j : I} : Q.prev i = j ↔ i = Q.next j := Q.succ.symm_apply_eq

/-! ### 2. Generalized Cartan Matrix -/

/-- The generalized Cartan matrix of a shift quiver `Q`: diagonal entries equal `2`, and for
`i ≠ j` the `(i, j)`-entry counts negated arrows in both directions between `i` and `j`. -/
def cartanMatrix [DecidableEq I] : Matrix I I ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else -(if Q.next i = j then (1 : ℤ) else 0) - (if i = Q.next j then (1 : ℤ) else 0)

theorem cartanMatrix_def [DecidableEq I] :
    Q.cartanMatrix =
      Matrix.of fun i j ↦
        if i = j then 2
        else -(if Q.next i = j then (1 : ℤ) else 0) - (if i = Q.next j then (1 : ℤ) else 0) := by
  rfl

theorem cartanMatrix_apply [DecidableEq I] (i j : I) :
    Q.cartanMatrix i j =
      if i = j then 2
      else -(if Q.next i = j then (1 : ℤ) else 0) - (if i = Q.next j then (1 : ℤ) else 0) := by
  rfl

/-- Diagonal entries of `Q.cartanMatrix` equal `2`. -/
@[simp]
theorem cartanMatrix_diag [DecidableEq I] (i : I) : Q.cartanMatrix i i = 2 := by
  simp [cartanMatrix_apply]

/-- Off-diagonal entry formula for `Q.cartanMatrix`. -/
theorem cartanMatrix_ne [DecidableEq I] {i j : I} (h : i ≠ j) :
    Q.cartanMatrix i j =
      -(if Q.next i = j then (1 : ℤ) else 0) - (if i = Q.next j then (1 : ℤ) else 0) := by
  rw [cartanMatrix_apply, ite_eq_right_iff.mpr fun hij ↦ absurd hij h]

/-- The generalized Cartan matrix of a shift quiver is symmetric. -/
theorem cartanMatrix_symm [DecidableEq I] (i j : I) :
    Q.cartanMatrix i j = Q.cartanMatrix j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Q.cartanMatrix_ne hij, Q.cartanMatrix_ne (Ne.symm hij)]
    have h1 : (Q.next i = j) ↔ (j = Q.next i) := eq_comm
    have h2 : (i = Q.next j) ↔ (Q.next j = i) := eq_comm
    simp only [h1, h2]
    abel

/-- Transpose invariance of `Q.cartanMatrix`. -/
theorem cartanMatrix_transpose [DecidableEq I] : Q.cartanMatrix.transpose = Q.cartanMatrix := by
  ext i j; exact Q.cartanMatrix_symm j i

/-- Off-diagonal entries of `Q.cartanMatrix` are nonpositive. -/
theorem cartanMatrix_offDiag_nonpos [DecidableEq I] {i j : I} (h : i ≠ j) :
    Q.cartanMatrix i j ≤ 0 := by
  rw [Q.cartanMatrix_ne h]; split_ifs <;> omega

/-- Symmetry of vanishing entries (generalized Cartan matrix axiom). -/
theorem cartanMatrix_eq_zero_iff [DecidableEq I] (i j : I) :
    Q.cartanMatrix i j = 0 ↔ Q.cartanMatrix j i = 0 := by
  rw [Q.cartanMatrix_symm i j]

/-- Exact entry formula when `j = i`: the Cartan entry is `2`. -/
theorem cartanMatrix_of_eq [DecidableEq I] {i j : I} (h : j = i) : Q.cartanMatrix i j = 2 := by
  subst h; exact Q.cartanMatrix_diag j

/-- Exact entry formula for a single forward arrow `i → j` without a reverse arrow `j → i`: the
Cartan entry is `-1`. -/
theorem cartanMatrix_of_prev_eq_of_ne_next [DecidableEq I] {i j : I}
    (hprev : Q.prev j = i) (hnext : i ≠ Q.next j) : Q.cartanMatrix i j = -1 := by
  have hni : Q.next i = j := Q.next_eq_iff_eq_prev.mpr hprev.symm
  have hij : i ≠ j := by rintro rfl; exact Q.next_ne i hni
  rw [Q.cartanMatrix_ne hij]; simp [hni, hnext]

/-- Exact entry formula for a single backward arrow `j → i` without a forward arrow `i → j`: the
Cartan entry is `-1`. -/
theorem cartanMatrix_of_prev_ne_of_eq_next [DecidableEq I] {i j : I}
    (hprev : Q.prev j ≠ i) (hnext : i = Q.next j) : Q.cartanMatrix i j = -1 := by
  have hni : Q.next i ≠ j := fun h ↦ hprev (Q.next_eq_iff_eq_prev.mp h).symm
  have hij : i ≠ j := by rintro rfl; exact Q.ne_next i hnext
  rw [Q.cartanMatrix_ne hij]
  split_ifs with h1
  · exact absurd h1 hni
  · norm_num

/-- Exact entry formula when `i` and `j` form a `2`-cycle (`A_1^{(1)}`): the Cartan entry is
`-2`. -/
theorem cartanMatrix_of_prev_eq_of_eq_next [DecidableEq I] {i j : I}
    (hprev : Q.prev j = i) (hnext : i = Q.next j) : Q.cartanMatrix i j = -2 := by
  have hni : Q.next i = j := Q.next_eq_iff_eq_prev.mpr hprev.symm
  have hij : i ≠ j := by rintro rfl; exact Q.ne_next i hnext
  rw [Q.cartanMatrix_ne hij]
  split_ifs
  norm_num

/-- Exact entry formula for distinct non-adjacent vertices: the Cartan entry is `0`. -/
theorem cartanMatrix_of_ne_of_prev_ne_of_next_ne [DecidableEq I] {i j : I}
    (hne : j ≠ i) (hprev : Q.prev j ≠ i) (hnext : Q.next j ≠ i) :
    Q.cartanMatrix i j = 0 := by
  have hni : Q.next i ≠ j := fun h ↦ hprev (Q.next_eq_iff_eq_prev.mp h).symm
  rw [Q.cartanMatrix_ne (Ne.symm hne)]; simp [hni, Ne.symm hnext]

end ShiftQuiver

/-! ### 3. Weight Lattice, Dominant Weights, Simple Roots, and Root Lattice -/

/-- The finitely supported weight lattice `I →₀ ℤ` indexed by a vertex type `I`. -/
abbrev WeightLattice (I : Type u) : Type u := I →₀ ℤ

/-- The `i`-th fundamental weight `Λ_i`, represented as the unit basis vector at `i`. -/
noncomputable def fundamentalWeight {I : Type u} (i : I) : WeightLattice I :=
  Finsupp.single i 1

theorem fundamentalWeight_def {I : Type u} (i : I) :
    fundamentalWeight i = Finsupp.single i 1 := by rfl

theorem fundamentalWeight_apply {I : Type u} [DecidableEq I] (i j : I) :
    fundamentalWeight i j = if i = j then 1 else 0 := by
  rw [fundamentalWeight_def, Finsupp.single_apply]

@[simp]
theorem fundamentalWeight_apply_self {I : Type u} (i : I) : fundamentalWeight i i = 1 := by
  rw [fundamentalWeight_def, Finsupp.single_eq_same]

@[simp]
theorem fundamentalWeight_apply_ne {I : Type u} {i j : I} (h : i ≠ j) :
    fundamentalWeight i j = 0 := by
  rw [fundamentalWeight_def, Finsupp.single_eq_of_ne h.symm]

/-- The canonical pairing `⟨h_i, w⟩ = w(i)` between simple coroots and weights in
`WeightLattice I`. -/
def pairing {I : Type u} (i : I) (w : WeightLattice I) : ℤ := w i

theorem pairing_def {I : Type u} (i : I) (w : WeightLattice I) : pairing i w = w i := by rfl

@[simp] theorem pairing_zero {I : Type u} (i : I) : pairing i (0 : WeightLattice I) = 0 := by rfl

@[simp]
theorem pairing_add {I : Type u} (i : I) (w₁ w₂ : WeightLattice I) :
    pairing i (w₁ + w₂) = pairing i w₁ + pairing i w₂ := by rfl

@[simp]
theorem pairing_sub {I : Type u} (i : I) (w₁ w₂ : WeightLattice I) :
    pairing i (w₁ - w₂) = pairing i w₁ - pairing i w₂ := by rfl

@[simp]
theorem pairing_neg {I : Type u} (i : I) (w : WeightLattice I) :
    pairing i (-w) = -pairing i w := by rfl

@[simp]
theorem pairing_smul {I : Type u} (i : I) (n : ℤ) (w : WeightLattice I) :
    pairing i (n • w) = n * pairing i w := by rfl

theorem pairing_fundamentalWeight {I : Type u} [DecidableEq I] (i j : I) :
    pairing j (fundamentalWeight i) = if i = j then 1 else 0 :=
  fundamentalWeight_apply i j

@[simp]
theorem pairing_fundamentalWeight_self {I : Type u} (i : I) :
    pairing i (fundamentalWeight i) = 1 :=
  fundamentalWeight_apply_self i

@[simp]
theorem pairing_fundamentalWeight_ne {I : Type u} {i j : I} (h : i ≠ j) :
    pairing j (fundamentalWeight i) = 0 :=
  fundamentalWeight_apply_ne h

theorem pairing_sum {I : Type u} {α : Type*} (s : Finset α) (f : α → WeightLattice I) (i : I) :
    pairing i (∑ a ∈ s, f a) = ∑ a ∈ s, pairing i (f a) := by
  simp [pairing_def]

/-- A weight `w : WeightLattice I` is dominant if `pairing i w ≥ 0` for all `i : I`. -/
def IsDominant {I : Type u} (w : WeightLattice I) : Prop := ∀ i : I, 0 ≤ pairing i w

@[simp]
theorem isDominant_iff {I : Type u} (w : WeightLattice I) :
    IsDominant w ↔ ∀ i : I, 0 ≤ pairing i w := by rfl

/-- The zero weight is dominant. -/
theorem isDominant_zero (I : Type u) : IsDominant (0 : WeightLattice I) := fun _ ↦ le_rfl

/-- Every fundamental weight is dominant. -/
theorem isDominant_fundamentalWeight {I : Type u} (i : I) : IsDominant (fundamentalWeight i) := by
  classical
  intro j; rw [pairing_fundamentalWeight]; split_ifs <;> omega

/-- The sum of two dominant weights is dominant. -/
theorem IsDominant.add {I : Type u} {w₁ w₂ : WeightLattice I}
    (h₁ : IsDominant w₁) (h₂ : IsDominant w₂) : IsDominant (w₁ + w₂) :=
  fun i ↦ add_nonneg (h₁ i) (h₂ i)

/-- The subtype of dominant weights in `WeightLattice I`. -/
abbrev DominantWeights (I : Type u) : Type u := {w : WeightLattice I // IsDominant w}

/-- The canonical equivalence between dominant weights `DominantWeights I` and finitely supported
functions `I →₀ ℕ`. -/
noncomputable def dominantWeightsEquivFinsuppNat (I : Type u) : DominantWeights I ≃ (I →₀ ℕ) where
  toFun w := Finsupp.mapRange Int.toNat rfl w.1
  invFun f := ⟨Finsupp.mapRange ((↑) : ℕ → ℤ) rfl f, fun i ↦ by
    change 0 ≤ (f i : ℤ); exact Nat.cast_nonneg (f i)⟩
  left_inv w := by
    apply Subtype.ext; ext i
    change ((w.1 i).toNat : ℤ) = w.1 i; exact Int.toNat_of_nonneg (w.2 i)
  right_inv f := by
    ext i; change ((f i : ℤ).toNat) = f i; exact Int.toNat_natCast (f i)

@[simp]
theorem dominantWeightsEquivFinsuppNat_apply {I : Type u} (w : DominantWeights I) (i : I) :
    dominantWeightsEquivFinsuppNat I w i = (w.1 i).toNat := by rfl

@[simp]
theorem dominantWeightsEquivFinsuppNat_symm_apply {I : Type u} (f : I →₀ ℕ) (i : I) :
    ((dominantWeightsEquivFinsuppNat I).symm f).1 i = (f i : ℤ) := by rfl

namespace ShiftQuiver

variable {I : Type u} (Q : ShiftQuiver I)

/-- The `i`-th simple root `α_i = 2Λ_i - Λ_{next i} - Λ_{prev i}` in `WeightLattice I`. -/
noncomputable def simpleRoot (i : I) : WeightLattice I :=
  (2 : ℤ) • fundamentalWeight i - fundamentalWeight (Q.next i) - fundamentalWeight (Q.prev i)

theorem simpleRoot_def (i : I) :
    Q.simpleRoot i =
      (2 : ℤ) • fundamentalWeight i - fundamentalWeight (Q.next i) -
        fundamentalWeight (Q.prev i) := by rfl

/-- Pairing simple coroot `j` with simple root `α_i` yields the `(i, j)`-entry of the Cartan
matrix. -/
theorem pairing_simpleRoot [DecidableEq I] (j i : I) :
    pairing j (Q.simpleRoot i) = Q.cartanMatrix i j := by
  rw [simpleRoot_def, pairing_sub, pairing_sub, pairing_smul,
    pairing_fundamentalWeight, pairing_fundamentalWeight, pairing_fundamentalWeight,
    cartanMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ¬Q.next i = i := Q.next_ne i
    have h2 : ¬Q.prev i = i := Q.prev_ne i
    simp [h1, h2]
  · have hp : (Q.prev i = j) ↔ (i = Q.next j) := Q.prev_eq_iff_eq_next
    simp [hij, hp]

theorem simpleRoot_apply [DecidableEq I] (i j : I) : Q.simpleRoot i j = Q.cartanMatrix i j :=
  Q.pairing_simpleRoot j i

/-- The root lattice of `Q`, generated inside `WeightLattice I` by the simple roots. -/
noncomputable def rootLattice : AddSubgroup (WeightLattice I) :=
  AddSubgroup.closure (Set.range Q.simpleRoot)

theorem rootLattice_def : Q.rootLattice = AddSubgroup.closure (Set.range Q.simpleRoot) := by rfl

/-- Every simple root lies in the root lattice. -/
theorem simpleRoot_mem_rootLattice (i : I) : Q.simpleRoot i ∈ Q.rootLattice :=
  AddSubgroup.subset_closure ⟨i, rfl⟩

/-- The sum of simple roots over any finite `next`-invariant subset of vertices vanishes. -/
theorem sum_simpleRoot_eq_zero_of_invariant {S : Finset I} (hS : ∀ i ∈ S, Q.next i ∈ S) :
    ∑ i ∈ S, Q.simpleRoot i = 0 := by
  classical
  have hImg : S.image Q.next = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact hS i hi
    · rw [Finset.card_image_of_injective S Q.next_injective]
  have hSprev : ∀ j ∈ S, Q.prev j ∈ S := by
    intro j hj; rw [← hImg] at hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; simpa [prev_next] using hi
  have hSumNext : ∑ i ∈ S, fundamentalWeight (Q.next i) = ∑ i ∈ S, fundamentalWeight i := by
    refine Finset.sum_bij (fun i _ ↦ Q.next i) (fun i hi ↦ hS i hi)
      (fun a _ b _ h ↦ Q.next_injective h) ?_ (fun _ _ ↦ rfl)
    intro j hj; exact ⟨Q.prev j, hSprev j hj, Q.next_prev j⟩
  have hSumPrev : ∑ i ∈ S, fundamentalWeight (Q.prev i) = ∑ i ∈ S, fundamentalWeight i := by
    refine Finset.sum_bij (fun i _ ↦ Q.prev i) (fun i hi ↦ hSprev i hi)
      (fun a _ b _ h ↦ Q.prev_injective h) ?_ (fun _ _ ↦ rfl)
    intro j hj; exact ⟨Q.next j, hS j hj, Q.prev_next j⟩
  have hExp : ∑ i ∈ S, Q.simpleRoot i =
      ∑ i ∈ S, ((2 : ℤ) • fundamentalWeight i) -
      ∑ i ∈ S, fundamentalWeight (Q.next i) -
      ∑ i ∈ S, fundamentalWeight (Q.prev i) := by
    simp only [simpleRoot_def, Finset.sum_sub_distrib]
  rw [hExp, ← Finset.smul_sum, hSumNext, hSumPrev, two_zsmul]
  abel

end ShiftQuiver

/-! ### 4. Abstract Weight Realizations and Canonical Instances -/

/-- An abstract weight realization for a shift quiver `Q` packages a carrier `Weight` equipped with
commuting simple-root translations `addRoot` and `subRoot` and an integer coroot pairing `pairing`
compatible with the Cartan matrix of `Q`. This interface applies uniformly to both the finitely
supported weight lattice `I →₀ ℤ` and the unrestricted product `I → ℤ`. -/
structure WeightRealization {I : Type u} (Q : ShiftQuiver I) where
  /-- The carrier type of weights. -/
  Weight : Type w
  /-- Translation of a weight by the simple root `α_i`. -/
  addRoot : Weight → I → Weight
  /-- Translation of a weight by `-α_i`. -/
  subRoot : Weight → I → Weight
  /-- Adding `α_i` after subtracting `α_i` recovers the original weight. -/
  addRoot_subRoot : ∀ (w : Weight) (i : I), addRoot (subRoot w i) i = w
  /-- Subtracting `α_i` after adding `α_i` recovers the original weight. -/
  subRoot_addRoot : ∀ (w : Weight) (i : I), subRoot (addRoot w i) i = w
  /-- Simple-root translations commute. -/
  addRoot_comm : ∀ (w : Weight) (i j : I), addRoot (addRoot w i) j = addRoot (addRoot w j) i
  /-- Pairing of simple coroot `i` with a weight. -/
  pairing : I → Weight → ℤ
  /-- Shifting a weight by `α_i` shifts its `j`-th pairing by `Q.simpleRoot i j`. -/
  pairing_addRoot : ∀ (w : Weight) (i j : I),
    pairing j (addRoot w i) = pairing j w + Q.simpleRoot i j

namespace WeightRealization

variable {I : Type u} {Q : ShiftQuiver I} (D : WeightRealization.{u, w} Q)

/-- Subtracting simple roots commutes. -/
theorem subRoot_comm (w : D.Weight) (i j : I) :
    D.subRoot (D.subRoot w i) j = D.subRoot (D.subRoot w j) i := by
  have h :
      D.addRoot (D.addRoot (D.subRoot (D.subRoot w i) j) j) i =
      D.addRoot (D.addRoot (D.subRoot (D.subRoot w j) i) j) i := by
    rw [D.addRoot_subRoot, D.addRoot_subRoot, D.addRoot_comm _ j i,
      D.addRoot_subRoot, D.addRoot_subRoot]
  have h1 := congrArg (fun x ↦ D.subRoot x i) h
  simp only [D.subRoot_addRoot] at h1
  have h2 := congrArg (fun x ↦ D.subRoot x j) h1
  simpa only [D.subRoot_addRoot] using h2

/-- Adding one simple root and subtracting another commute. -/
theorem addRoot_subRoot_comm (w : D.Weight) (i j : I) :
    D.addRoot (D.subRoot w i) j = D.subRoot (D.addRoot w j) i := by
  have h : D.addRoot (D.addRoot (D.subRoot w i) j) i = D.addRoot w j := by
    rw [D.addRoot_comm, D.addRoot_subRoot]
  have h1 := congrArg (fun x ↦ D.subRoot x i) h
  simpa only [D.subRoot_addRoot] using h1

/-- Shifting a weight by `-α_i` subtracts `Q.simpleRoot i j` from its `j`-th pairing. -/
theorem pairing_subRoot (w : D.Weight) (i j : I) :
    D.pairing j (D.subRoot w i) = D.pairing j w - Q.simpleRoot i j := by
  have h := D.pairing_addRoot (D.subRoot w i) i j
  rw [D.addRoot_subRoot] at h
  omega

/-- Pairing shift under `addRoot`, expressed via `Q.cartanMatrix`. -/
theorem pairing_addRoot_eq_cartanMatrix [DecidableEq I] (w : D.Weight) (i j : I) :
    D.pairing j (D.addRoot w i) = D.pairing j w + Q.cartanMatrix i j := by
  rw [D.pairing_addRoot, Q.simpleRoot_apply]

/-- Pairing shift under `subRoot`, expressed via `Q.cartanMatrix`. -/
theorem pairing_subRoot_eq_cartanMatrix [DecidableEq I] (w : D.Weight) (i j : I) :
    D.pairing j (D.subRoot w i) = D.pairing j w - Q.cartanMatrix i j := by
  rw [D.pairing_subRoot, Q.simpleRoot_apply]

end WeightRealization

/-- The canonical weight realization on the finitely supported weight lattice `WeightLattice I`. -/
noncomputable abbrev weightLatticeRealization {I : Type u} (Q : ShiftQuiver I) :
    WeightRealization.{u, u} Q where
  Weight := WeightLattice I
  addRoot w i := w + Q.simpleRoot i
  subRoot w i := w - Q.simpleRoot i
  addRoot_subRoot w i := sub_add_cancel w (Q.simpleRoot i)
  subRoot_addRoot w i := add_sub_cancel_right w (Q.simpleRoot i)
  addRoot_comm w i j := by abel
  pairing := pairing
  pairing_addRoot w i j := by rfl

theorem weightLatticeRealization_def {I : Type u} (Q : ShiftQuiver I) :
    (weightLatticeRealization Q).Weight = WeightLattice I := rfl

theorem weightLatticeRealization_addRoot {I : Type u} (Q : ShiftQuiver I)
    (w : WeightLattice I) (i : I) :
    (weightLatticeRealization Q).addRoot w i = w + Q.simpleRoot i := rfl

theorem weightLatticeRealization_subRoot {I : Type u} (Q : ShiftQuiver I)
    (w : WeightLattice I) (i : I) :
    (weightLatticeRealization Q).subRoot w i = w - Q.simpleRoot i := rfl

theorem weightLatticeRealization_pairing {I : Type u} (Q : ShiftQuiver I)
    (i : I) (w : WeightLattice I) :
    (weightLatticeRealization Q).pairing i w = pairing i w := rfl

/-- The canonical weight realization on the unrestricted product `I → ℤ`, supporting infinite-color
weight towers without finite-support restrictions. -/
noncomputable abbrev prodWeightRealization {I : Type u} (Q : ShiftQuiver I) :
    WeightRealization.{u, u} Q where
  Weight := I → ℤ
  addRoot w i j := w j + Q.simpleRoot i j
  subRoot w i j := w j - Q.simpleRoot i j
  addRoot_subRoot w i := by funext j; exact sub_add_cancel (w j) (Q.simpleRoot i j)
  subRoot_addRoot w i := by funext j; exact add_sub_cancel_right (w j) (Q.simpleRoot i j)
  addRoot_comm w i j := by funext k; dsimp; omega
  pairing i w := w i
  pairing_addRoot w i j := by rfl

theorem prodWeightRealization_def {I : Type u} (Q : ShiftQuiver I) :
    (prodWeightRealization Q).Weight = (I → ℤ) := rfl

theorem prodWeightRealization_addRoot {I : Type u} (Q : ShiftQuiver I) (w : I → ℤ) (i j : I) :
    (prodWeightRealization Q).addRoot w i j = w j + Q.simpleRoot i j := rfl

theorem prodWeightRealization_subRoot {I : Type u} (Q : ShiftQuiver I) (w : I → ℤ) (i j : I) :
    (prodWeightRealization Q).subRoot w i j = w j - Q.simpleRoot i j := rfl

theorem prodWeightRealization_pairing {I : Type u} (Q : ShiftQuiver I) (i : I) (w : I → ℤ) :
    (prodWeightRealization Q).pairing i w = w i := rfl

/-! ### 5. Standard Type-A Quiver Constructions and Disjoint Unions -/

/-- The doubly infinite Type-A quiver `A_∞` on `ℤ` with arrows `i → i + 1`. -/
def aInftyQuiver : ShiftQuiver ℤ where
  succ := Equiv.addRight (1 : ℤ)
  succ_ne i := by change i + 1 ≠ i; omega

theorem aInftyQuiver_def : aInftyQuiver.succ = Equiv.addRight (1 : ℤ) := by rfl

@[simp] theorem aInftyQuiver_next (i : ℤ) : aInftyQuiver.next i = i + 1 := by rfl

@[simp] theorem aInftyQuiver_prev (i : ℤ) : aInftyQuiver.prev i = i - 1 := by rfl

/-- Adjacent forward Cartan entry of `aInftyQuiver` equals `-1`. -/
theorem aInftyQuiver_cartanMatrix_add_one (i : ℤ) :
    aInftyQuiver.cartanMatrix i (i + 1) = -1 := by
  apply aInftyQuiver.cartanMatrix_of_prev_eq_of_ne_next
  · simp
  · simp; omega

/-- Adjacent backward Cartan entry of `aInftyQuiver` equals `-1`. -/
theorem aInftyQuiver_cartanMatrix_sub_one (i : ℤ) :
    aInftyQuiver.cartanMatrix i (i - 1) = -1 := by
  apply aInftyQuiver.cartanMatrix_of_prev_ne_of_eq_next
  · simp; omega
  · simp

/-- Non-adjacent vertices at distance at least `2` in `aInftyQuiver` have Cartan entry `0`. -/
theorem aInftyQuiver_cartanMatrix_of_two_le_abs {i j : ℤ} (h : 2 ≤ |i - j|) :
    aInftyQuiver.cartanMatrix i j = 0 := by
  rcases le_or_gt 0 (i - j) with h0 | h0
  · rw [abs_of_nonneg h0] at h
    apply aInftyQuiver.cartanMatrix_of_ne_of_prev_ne_of_next_ne <;> simp <;> omega
  · rw [abs_of_neg h0] at h
    apply aInftyQuiver.cartanMatrix_of_ne_of_prev_ne_of_next_ne <;> simp <;> omega

/-- The cyclic affine Type-A quiver `A_{n-1}^{(1)}` on `ZMod n` for `2 ≤ n`, with arrows
`i → i + 1`. -/
def affineTypeAQuiver (n : ℕ) (hn : 2 ≤ n) : ShiftQuiver (ZMod n) where
  succ := Equiv.addRight (1 : ZMod n)
  succ_ne i := by
    intro h; change i + 1 = i at h
    have h1 : (1 : ZMod n) = 0 := by
      have := congrArg (fun x : ZMod n ↦ x - i) h; simpa using this
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero h1

theorem affineTypeAQuiver_def (n : ℕ) (hn : 2 ≤ n) :
    (affineTypeAQuiver n hn).succ = Equiv.addRight (1 : ZMod n) := by rfl

@[simp]
theorem affineTypeAQuiver_next (n : ℕ) (hn : 2 ≤ n) (i : ZMod n) :
    (affineTypeAQuiver n hn).next i = i + 1 := by rfl

@[simp]
theorem affineTypeAQuiver_prev (n : ℕ) (hn : 2 ≤ n) (i : ZMod n) :
    (affineTypeAQuiver n hn).prev i = i - 1 := by
  rw [ShiftQuiver.prev, affineTypeAQuiver_def]
  exact (sub_eq_add_neg i 1).symm

/-- The sum of all simple roots in the cyclic affine quiver `A_{n-1}^{(1)}` vanishes (the null
root relation in the weight lattice). -/
theorem sum_simpleRoot_affineTypeA (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∑ i : ZMod n, (affineTypeAQuiver n hn).simpleRoot i = 0 :=
  (affineTypeAQuiver n hn).sum_simpleRoot_eq_zero_of_invariant fun _ _ ↦ Finset.mem_univ _

/-- The disjoint union of a family `Q` of shift quivers indexed by `κ`. -/
def sigmaQuiver {κ : Type v} {I : κ → Type u} (Q : ∀ c : κ, ShiftQuiver (I c)) :
    ShiftQuiver (Σ c : κ, I c) where
  succ := Equiv.sigmaCongrRight fun c ↦ (Q c).succ
  succ_ne := by
    rintro ⟨c, i⟩ h
    exact (Q c).succ_ne i (eq_of_heq (Sigma.mk.inj h).2)

theorem sigmaQuiver_def {κ : Type v} {I : κ → Type u} (Q : ∀ c : κ, ShiftQuiver (I c)) :
    (sigmaQuiver Q).succ = Equiv.sigmaCongrRight fun c ↦ (Q c).succ := by rfl

@[simp]
theorem sigmaQuiver_next {κ : Type v} {I : κ → Type u}
    (Q : ∀ c : κ, ShiftQuiver (I c)) (c : κ) (i : I c) :
    (sigmaQuiver Q).next ⟨c, i⟩ = ⟨c, (Q c).next i⟩ := by rfl

@[simp]
theorem sigmaQuiver_prev {κ : Type v} {I : κ → Type u}
    (Q : ∀ c : κ, ShiftQuiver (I c)) (c : κ) (i : I c) :
    (sigmaQuiver Q).prev ⟨c, i⟩ = ⟨c, (Q c).prev i⟩ := by rfl

/-- Within a fixed component `c`, the Cartan matrix of `sigmaQuiver Q` agrees with that of `Q c`. -/
theorem cartanMatrix_sigma_same_color {κ : Type v} {I : κ → Type u}
    [DecidableEq κ] [∀ c, DecidableEq (I c)]
    (Q : ∀ c : κ, ShiftQuiver (I c)) (c : κ) (i j : I c) :
    (sigmaQuiver Q).cartanMatrix ⟨c, i⟩ ⟨c, j⟩ = (Q c).cartanMatrix i j := by
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (⟨c, i⟩ : Σ c, I c) ≠ ⟨c, j⟩ := fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)
    rw [(sigmaQuiver Q).cartanMatrix_ne hne, (Q c).cartanMatrix_ne hij]
    have h1 : ((sigmaQuiver Q).next ⟨c, i⟩ = ⟨c, j⟩) ↔ ((Q c).next i = j) := by
      simp [sigmaQuiver_next]
    have h2 : ((⟨c, i⟩ : Σ c, I c) = (sigmaQuiver Q).next ⟨c, j⟩) ↔ (i = (Q c).next j) := by
      simp [sigmaQuiver_next]
    simp only [h1, h2]

/-- Distinct components of `sigmaQuiver Q` are orthogonal in the generalized Cartan matrix. -/
theorem cartanMatrix_sigma_ne_color {κ : Type v} {I : κ → Type u}
    [DecidableEq κ] [∀ c, DecidableEq (I c)]
    (Q : ∀ c : κ, ShiftQuiver (I c)) {c₁ c₂ : κ} (hc : c₁ ≠ c₂) (i : I c₁) (j : I c₂) :
    (sigmaQuiver Q).cartanMatrix ⟨c₁, i⟩ ⟨c₂, j⟩ = 0 := by
  apply (sigmaQuiver Q).cartanMatrix_of_ne_of_prev_ne_of_next_ne
  · intro h; exact hc (Sigma.mk.inj h).1.symm
  · intro h; exact hc (Sigma.mk.inj h).1.symm
  · intro h; exact hc (Sigma.mk.inj h).1.symm

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `A_∞`: adjacent entries equal `-1` and distance-`2` entries vanish. -/
theorem aInftyQuiver_cartanMatrix_witness :
    aInftyQuiver.cartanMatrix 0 0 = 2 ∧
    aInftyQuiver.cartanMatrix 0 1 = -1 ∧
    aInftyQuiver.cartanMatrix 0 2 = 0 :=
  ⟨aInftyQuiver.cartanMatrix_diag 0,
   aInftyQuiver_cartanMatrix_add_one 0,
   aInftyQuiver_cartanMatrix_of_two_le_abs (by norm_num)⟩

/-- Non-vacuity witness for the `2`-cycle `A_1^{(1)}`: off-diagonal Cartan entries equal `-2`. -/
theorem affineTypeAQuiver_two_cartanMatrix_witness :
    (affineTypeAQuiver 2 (by decide)).cartanMatrix 0 0 = 2 ∧
    (affineTypeAQuiver 2 (by decide)).cartanMatrix 0 1 = -2 ∧
    (affineTypeAQuiver 2 (by decide)).cartanMatrix 1 0 = -2 := by
  refine ⟨(affineTypeAQuiver 2 (by decide)).cartanMatrix_diag 0, ?_, ?_⟩
  · apply (affineTypeAQuiver 2 (by decide)).cartanMatrix_of_prev_eq_of_eq_next <;> decide
  · apply (affineTypeAQuiver 2 (by decide)).cartanMatrix_of_prev_eq_of_eq_next <;> decide

/-- Non-vacuity witness for the `3`-cycle `A_2^{(1)}`: distinct vertices have Cartan entry
`-1`. -/
theorem affineTypeAQuiver_three_cartanMatrix_witness :
    (affineTypeAQuiver 3 (by decide)).cartanMatrix 0 0 = 2 ∧
    (affineTypeAQuiver 3 (by decide)).cartanMatrix 0 1 = -1 ∧
    (affineTypeAQuiver 3 (by decide)).cartanMatrix 0 2 = -1 := by
  refine ⟨(affineTypeAQuiver 3 (by decide)).cartanMatrix_diag 0, ?_, ?_⟩
  · apply (affineTypeAQuiver 3 (by decide)).cartanMatrix_of_prev_eq_of_ne_next <;> decide
  · apply (affineTypeAQuiver 3 (by decide)).cartanMatrix_of_prev_ne_of_eq_next <;> decide

/-- Non-vacuity witness for `prodWeightRealization` on `A_∞`: shifting the constant weight `1` by
`α_0` yields pairing `3` at `0` and `0` at `1`. -/
theorem prodWeightRealization_aInfty_witness :
    (prodWeightRealization aInftyQuiver).pairing 0
        ((prodWeightRealization aInftyQuiver).addRoot (fun _ ↦ 1) 0) = 3 ∧
    (prodWeightRealization aInftyQuiver).pairing 1
        ((prodWeightRealization aInftyQuiver).addRoot (fun _ ↦ 1) 0) = 0 := by
  constructor
  · rw [(prodWeightRealization aInftyQuiver).pairing_addRoot_eq_cartanMatrix,
      prodWeightRealization_pairing, aInftyQuiver.cartanMatrix_diag]
    rfl
  · rw [(prodWeightRealization aInftyQuiver).pairing_addRoot_eq_cartanMatrix,
      prodWeightRealization_pairing]
    have h := aInftyQuiver_cartanMatrix_add_one 0
    simp only [zero_add] at h
    rw [h]
    rfl

end TypeAQuiver
