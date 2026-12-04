module

public import PaperLib.Combinatorics.PolynomialMethod.MultilinearRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Minimal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Indexed Tensor Slice Rank and Sawin–Tao's Functional Maximal-Support Lemma

This module extends Tao's slice rank from three-tensors to arbitrary dependent multi-indexed
tensors `T : (∀ i : ι, A i) → K` over a commutative semiring `K`, establishes Sawin–Tao's
functional maximal-support covering bound over fields, and deduces the diagonal tensor slice-rank
identity for order `|ι| ≥ 2`:

1. **Multi-Indexed Coordinate Slices and Slice Rank**:
   - `IsTensorSliceAt j S` and `IsTensorSlice S`: rank-one coordinate slices factoring off
     coordinate `j : ι` (`isTensorSliceAt_def`, `isTensorSliceAt_zero`, `isTensorSliceAt_smul`,
     `isTensorSliceAt_iff_exists_indep`, `isTensorSlice_def`, `isTensorSlice_iff`,
     `isTensorSlice_zero`).
   - `HasTensorSliceRankLe T r` and `tensorSliceRank T`: slice-rank bounds and minimum slice rank
     (`hasTensorSliceRankLe_def`, `HasTensorSliceRankLe.mono`, `hasTensorSliceRankLe_zero_iff`,
     `hasTensorSliceRankLe_add`, `hasTensorSliceRankLe_iff_exists_coordCounts`,
     `hasTensorSliceRankLe_card_of_index`, `hasTensorSliceRankLe_card`,
     `hasTensorSliceRankLe_finThree_iff`, `tensorSliceRank_def`,
     `hasTensorSliceRankLe_tensorSliceRank`, `tensorSliceRank_le_iff`, `le_tensorSliceRank_iff`,
     `tensorSliceRank_le_card`, `tensorSliceRank_zero`, `tensorSliceRank_eq_zero_iff`,
     `tensorSliceRank_pos_iff`, `tensorSliceRank_eq_one_of_isTensorSlice`,
     `tensorSliceRank_add_le`, `tensorSliceRank_finThree_eq`,
     `hasTensorSliceRankLe_comp_coordEquiv`, `tensorSliceRank_comp_coordEquiv`).
2. **Tensor Support and Sawin–Tao's Functional Maximal-Support Lemma**:
   - `tensorSupport T` and `maxTensorSupport T`: nonzero support and product-order maximal support
     of `T` (`tensorSupport_def`, `mem_tensorSupport`, `maxTensorSupport_def`,
     `mem_maxTensorSupport`, `mem_maxTensorSupport_iff_maximal`,
     `maxTensorSupport_subset_tensorSupport`).
   - `HasTensorSliceRankLe.exists_cover_maxTensorSupport`,
     `exists_cover_maxTensorSupport_le_tensorSliceRank`, `coverMaxTensorSupportCardSet_nonempty`,
     `sInf_cover_maxTensorSupport_le_tensorSliceRank`: if `T` has slice rank at most `r` over a
     field `K` and finite linearly ordered coordinate domains `A i`, then `maxTensorSupport T` is
     covered by coordinate subsets `C j` whose `j`-projections have total cardinality at most `r`.
3. **Diagonal Tensor Slice Rank and Sharpness Witnesses**:
   - `HasTensorSliceRankLe.diag_card_le` and `tensorSliceRank_diag_eq_card`: for `2 ≤ |ι|`,
     diagonal tensors on `ι → B` over a field `K` have slice rank `Fintype.card B`.
   - `tensorSliceRank_diag_finThree_eq_two`, `tensorSliceRank_diag_finOne_sharp`, and
     `sInf_cover_maxTensorSupport_witness`: concrete non-vacuity and sharpness witnesses.

## Main declarations

* `IsTensorSliceAt`, `isTensorSliceAt_def`, `isTensorSliceAt_zero`, `isTensorSliceAt_smul`,
  `isTensorSliceAt_iff_exists_indep`
* `IsTensorSlice`, `isTensorSlice_def`, `isTensorSlice_iff`, `isTensorSlice_zero`
* `HasTensorSliceRankLe`, `hasTensorSliceRankLe_def`, `HasTensorSliceRankLe.mono`,
  `hasTensorSliceRankLe_zero_iff`, `hasTensorSliceRankLe_add`,
  `hasTensorSliceRankLe_iff_exists_coordCounts`, `hasTensorSliceRankLe_card_of_index`,
  `hasTensorSliceRankLe_card`, `hasTensorSliceRankLe_finThree_iff`,
  `hasTensorSliceRankLe_comp_coordEquiv`
* `tensorSliceRank`, `tensorSliceRank_def`, `hasTensorSliceRankLe_tensorSliceRank`,
  `tensorSliceRank_le_iff`, `le_tensorSliceRank_iff`, `tensorSliceRank_le_card`,
  `tensorSliceRank_zero`, `tensorSliceRank_eq_zero_iff`, `tensorSliceRank_pos_iff`,
  `tensorSliceRank_eq_one_of_isTensorSlice`, `tensorSliceRank_add_le`,
  `tensorSliceRank_finThree_eq`, `tensorSliceRank_comp_coordEquiv`
* `tensorSupport`, `tensorSupport_def`, `mem_tensorSupport`, `maxTensorSupport`,
  `maxTensorSupport_def`, `mem_maxTensorSupport`, `mem_maxTensorSupport_iff_maximal`,
  `maxTensorSupport_subset_tensorSupport`
* `HasTensorSliceRankLe.exists_cover_maxTensorSupport`,
  `exists_cover_maxTensorSupport_le_tensorSliceRank`, `coverMaxTensorSupportCardSet_nonempty`,
  `sInf_cover_maxTensorSupport_le_tensorSliceRank`
* `HasTensorSliceRankLe.diag_card_le`, `tensorSliceRank_diag_eq_card`
* `tensorSliceRank_diag_finThree_eq_two`, `tensorSliceRank_diag_finOne_sharp`,
  `sInf_cover_maxTensorSupport_witness`

## Source correspondence

* Tao and Sawin (2016), *Notes on the "slice rank" of tensors*
  (`HasTensorSliceRankLe.exists_cover_maxTensorSupport`,
  `sInf_cover_maxTensorSupport_le_tensorSliceRank`, `tensorSliceRank_diag_eq_card`).
-/

@[expose] public section

/-! ### 1. Multi-Indexed Coordinate Slices and Slice Rank -/

section TensorSlices

variable {ι : Type*} {A : ι → Type*} {K : Type*}

/-- A multi-indexed tensor `S : (∀ i : ι, A i) → K` is a *coordinate slice at `j : ι`* if it
factors as `S x = f (x j) * g (fun i : {i // i ≠ j} ↦ x i.1)`. -/
def IsTensorSliceAt [CommSemiring K] (j : ι) (S : (∀ i : ι, A i) → K) : Prop :=
  ∃ (f : A j → K) (g : (∀ i : {i : ι // i ≠ j}, A i.1) → K),
    ∀ x : ∀ i : ι, A i, S x = f (x j) * g (fun i ↦ x i.1)

/-- Definitional characterization of `IsTensorSliceAt`. -/
theorem isTensorSliceAt_def [CommSemiring K] (j : ι) (S : (∀ i : ι, A i) → K) :
    IsTensorSliceAt j S ↔
      ∃ (f : A j → K) (g : (∀ i : {i : ι // i ≠ j}, A i.1) → K),
        ∀ x : ∀ i : ι, A i, S x = f (x j) * g (fun i ↦ x i.1) :=
  Iff.rfl

/-- The zero tensor is a coordinate slice at every index `j : ι`. -/
theorem isTensorSliceAt_zero [CommSemiring K] (j : ι) :
    IsTensorSliceAt j (0 : (∀ i : ι, A i) → K) :=
  ⟨0, 0, fun x ↦ by simp⟩

/-- Scalar multiples of coordinate slices at `j` remain coordinate slices at `j`. -/
theorem isTensorSliceAt_smul [CommSemiring K] {j : ι} {S : (∀ i : ι, A i) → K}
    (c : K) (hS : IsTensorSliceAt j S) : IsTensorSliceAt j (c • S) := by
  rcases hS with ⟨f, g, hfg⟩
  exact ⟨c • f, g, fun x ↦ by simp [hfg x, smul_eq_mul, mul_assoc]⟩

/-- A tensor `S` is a coordinate slice at `j` if and only if it factors as `f (x j) * g x` where
`g` is independent of the `j`-th coordinate. -/
theorem isTensorSliceAt_iff_exists_indep [CommSemiring K] (j : ι) (S : (∀ i : ι, A i) → K) :
    IsTensorSliceAt j S ↔
      ∃ (f : A j → K) (g : (∀ i : ι, A i) → K),
        (∀ x y : ∀ i : ι, A i, (∀ i, i ≠ j → x i = y i) → g x = g y) ∧
        ∀ x : ∀ i : ι, A i, S x = f (x j) * g x := by
  classical
  constructor
  · rintro ⟨f, g, hfg⟩
    refine ⟨f, (fun x ↦ g (fun i ↦ x i.1)), fun x y hxy ↦ ?_, hfg⟩
    exact congrArg g (funext fun i ↦ hxy i.1 i.2)
  · rintro ⟨f, g, hg, hfg⟩
    by_cases hAj : Nonempty (A j)
    · obtain ⟨a₀⟩ := hAj
      refine ⟨f, (fun u ↦ g (fun i ↦ if hi : i = j then hi ▸ a₀ else u ⟨i, hi⟩)), fun x ↦ ?_⟩
      rw [hfg x]
      congr 1
      refine hg x _ fun i hi ↦ ?_
      simp [hi]
    · refine ⟨f, 0, fun x ↦ False.elim (hAj ⟨x j⟩)⟩

/-- A multi-indexed tensor `S : (∀ i : ι, A i) → K` is a *tensor slice* if it is a coordinate slice
at some index `j : ι`. -/
def IsTensorSlice [CommSemiring K] (S : (∀ i : ι, A i) → K) : Prop :=
  ∃ j : ι, IsTensorSliceAt j S

/-- Definitional equality unfolding `IsTensorSlice`. -/
theorem isTensorSlice_def [CommSemiring K] (S : (∀ i : ι, A i) → K) :
    IsTensorSlice S = (∃ j : ι, IsTensorSliceAt j S) :=
  rfl

/-- Existential characterization of `IsTensorSlice`. -/
@[simp]
theorem isTensorSlice_iff [CommSemiring K] (S : (∀ i : ι, A i) → K) :
    IsTensorSlice S ↔ ∃ j : ι, IsTensorSliceAt j S :=
  Iff.rfl

/-- Over a nonempty index type `ι`, the zero tensor is a tensor slice. -/
theorem isTensorSlice_zero [CommSemiring K] [Nonempty ι] :
    IsTensorSlice (0 : (∀ i : ι, A i) → K) :=
  ⟨Classical.arbitrary ι, isTensorSliceAt_zero _⟩

/-- A multi-indexed tensor `T : (∀ i : ι, A i) → K` has *slice rank at most `r`* if it is a sum
of `k ≤ r` tensor slices. -/
def HasTensorSliceRankLe [CommSemiring K] (T : (∀ i : ι, A i) → K) (r : ℕ) : Prop :=
  ∃ (k : ℕ), k ≤ r ∧ ∃ (S : Fin k → (∀ i : ι, A i) → K),
    (∀ m : Fin k, IsTensorSlice (S m)) ∧ ∀ x : ∀ i : ι, A i, T x = ∑ m : Fin k, S m x

/-- Definitional characterization of `HasTensorSliceRankLe`. -/
theorem hasTensorSliceRankLe_def [CommSemiring K] (T : (∀ i : ι, A i) → K) (r : ℕ) :
    HasTensorSliceRankLe T r ↔
      ∃ (k : ℕ), k ≤ r ∧ ∃ (S : Fin k → (∀ i : ι, A i) → K),
        (∀ m : Fin k, IsTensorSlice (S m)) ∧ ∀ x : ∀ i : ι, A i, T x = ∑ m : Fin k, S m x :=
  Iff.rfl

/-- Slice-rank upper bounds are monotone in `r`. -/
theorem HasTensorSliceRankLe.mono [CommSemiring K] {T : (∀ i : ι, A i) → K} {r s : ℕ}
    (h : HasTensorSliceRankLe T r) (hrs : r ≤ s) : HasTensorSliceRankLe T s := by
  rcases h with ⟨k, hkr, S, hS, hT⟩
  exact ⟨k, hkr.trans hrs, S, hS, hT⟩

/-- A tensor has slice rank at most `0` if and only if it is identically zero. -/
@[simp]
theorem hasTensorSliceRankLe_zero_iff [CommSemiring K] (T : (∀ i : ι, A i) → K) :
    HasTensorSliceRankLe T 0 ↔ T = 0 := by
  rw [hasTensorSliceRankLe_def]
  constructor
  · rintro ⟨k, hk, S, _, hT⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    funext x
    simpa using hT x
  · rintro rfl
    exact ⟨0, le_rfl, Fin.elim0, fun m ↦ m.elim0, fun x ↦ by simp⟩

/-- Slice rank is subadditive under tensor addition. -/
theorem hasTensorSliceRankLe_add [CommSemiring K] {T₁ T₂ : (∀ i : ι, A i) → K} {r₁ r₂ : ℕ}
    (h₁ : HasTensorSliceRankLe T₁ r₁) (h₂ : HasTensorSliceRankLe T₂ r₂) :
    HasTensorSliceRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨k₁, hk₁, S₁, hS₁, hT₁⟩
  rcases h₂ with ⟨k₂, hk₂, S₂, hS₂, hT₂⟩
  refine ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂, Fin.append S₁ S₂, fun m ↦ ?_, fun x ↦ ?_⟩
  · induction m using Fin.addCases with
    | left m₁ => simpa using hS₁ m₁
    | right m₂ => simpa using hS₂ m₂
  · simp [Pi.add_apply, hT₁ x, hT₂ x, Fin.sum_univ_add]

private lemma sliceAt_cast {ι : Type*} {A : ι → Type*} {K : Type*} [CommSemiring K]
    {j j' : ι} (h : j' = j) (S : (∀ i : ι, A i) → K) (hS : IsTensorSliceAt j' S) :
    ∃ (f : A j → K) (g : (∀ i : {i : ι // i ≠ j}, A i.1) → K),
      ∀ x : ∀ i : ι, A i, S x = f (x j) * g (fun i ↦ x i.1) := by
  subst h
  exact hS

/-- Over a finite index type `ι`, `HasTensorSliceRankLe T r` is equivalent to partitioning the
slice count into coordinate counts `c : ι → ℕ` summing to at most `r`. -/
theorem hasTensorSliceRankLe_iff_exists_coordCounts [CommSemiring K] [Fintype ι]
    (T : (∀ i : ι, A i) → K) (r : ℕ) :
    HasTensorSliceRankLe T r ↔
      ∃ (c : ι → ℕ), (∑ j : ι, c j) ≤ r ∧
        ∃ (f : ∀ j : ι, Fin (c j) → A j → K)
          (g : ∀ j : ι, Fin (c j) → (∀ i : {i : ι // i ≠ j}, A i.1) → K),
          ∀ x : ∀ i : ι, A i,
            T x = ∑ j : ι, ∑ m : Fin (c j), f j m (x j) * g j m (fun i ↦ x i.1) := by
  classical
  constructor
  · rintro ⟨k, hkr, S, hS, hT⟩
    choose coord hcoord using hS
    let fiber : ι → Finset (Fin k) := fun j ↦ Finset.univ.filter fun m : Fin k ↦ coord m = j
    let c : ι → ℕ := fun j ↦ (fiber j).card
    have heqFiber : ∀ j : ι, {m : Fin k // coord m = j} ≃ Fin (c j) := fun j ↦
      (Equiv.subtypeEquivRight fun m ↦ by simp [fiber]).trans (Finset.equivFin (fiber j))
    let e : (Σ j : ι, Fin (c j)) ≃ Fin k :=
      (Equiv.sigmaCongrRight fun j ↦ (heqFiber j).symm).trans (Equiv.sigmaFiberEquiv coord)
    have hcoord_e : ∀ (j : ι) (m : Fin (c j)), coord (e ⟨j, m⟩) = j := fun j m ↦
      ((heqFiber j).symm m).2
    have hsum_c : (∑ j : ι, c j) = k := by
      have hcard := Fintype.card_congr e
      simpa only [Fintype.card_sigma, Fintype.card_fin] using hcard
    have hslice : ∀ (j : ι) (m : Fin (c j)),
        ∃ (f : A j → K) (g : (∀ i : {i : ι // i ≠ j}, A i.1) → K),
          ∀ x : ∀ i : ι, A i, S (e ⟨j, m⟩) x = f (x j) * g (fun i ↦ x i.1) :=
      fun j m ↦ sliceAt_cast (hcoord_e j m) (S (e ⟨j, m⟩)) (hcoord (e ⟨j, m⟩))
    choose f g hfg using hslice
    refine ⟨c, hsum_c ▸ hkr, f, g, fun x ↦ ?_⟩
    rw [hT x, ← Fintype.sum_equiv e (fun p ↦ S (e p) x) (fun m ↦ S m x) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ hfg j m x
  · rintro ⟨c, hcr, f, g, hT⟩
    let k : ℕ := ∑ j : ι, c j
    have hcard : Fintype.card (Σ j : ι, Fin (c j)) = Fintype.card (Fin k) := by
      simp [k]
    let e : (Σ j : ι, Fin (c j)) ≃ Fin k := Fintype.equivOfCardEq hcard
    let S : Fin k → (∀ i : ι, A i) → K := fun m x ↦
      f (e.symm m).1 (e.symm m).2 (x (e.symm m).1) *
        g (e.symm m).1 (e.symm m).2 (fun i ↦ x i.1)
    refine ⟨k, hcr, S, fun m ↦ ⟨(e.symm m).1, f (e.symm m).1 (e.symm m).2,
      g (e.symm m).1 (e.symm m).2, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
    rw [hT x, ← Fintype.sum_equiv e (fun p ↦ S (e p) x) (fun m ↦ S m x) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [S]
    rw [e.symm_apply_apply]

/-- Every multi-indexed tensor `T` over finite coordinate types has slice rank at most
`Fintype.card (A j₀)` for any index `j₀ : ι`. -/
theorem hasTensorSliceRankLe_card_of_index [CommSemiring K] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) (j₀ : ι) :
    HasTensorSliceRankLe T (Fintype.card (A j₀)) := by
  classical
  let k : ℕ := Fintype.card (A j₀)
  let e : Fin k ≃ A j₀ := (Fintype.equivFin (A j₀)).symm
  let S : Fin k → (∀ i : ι, A i) → K := fun m x ↦
    (if x j₀ = e m then (1 : K) else 0) *
      T (fun i ↦ if hi : i = j₀ then hi ▸ e m else x i)
  refine ⟨k, le_rfl, S, fun m ↦ ⟨j₀, (fun a ↦ if a = e m then 1 else 0),
    (fun u ↦ T (fun i ↦ if hi : i = j₀ then hi ▸ e m else u ⟨i, hi⟩)), fun x ↦ ?_⟩,
    fun x ↦ ?_⟩
  · simp only [S]
  · let m₀ : Fin k := e.symm (x j₀)
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : e m₀ = x j₀ := e.apply_symm_apply (x j₀)
      have hx_eq : (fun i : ι ↦ if hi : i = j₀ then hi ▸ e m₀ else x i) = x := by
        ext i
        split_ifs with hi
        · subst hi
          exact hm₀
        · rfl
      have h1 : (if x j₀ = e m₀ then (1 : K) else 0) = 1 := ite_eq_left hm₀.symm
      dsimp only [S]
      rw [hx_eq, h1, one_mul]
    · intro m _ hm
      have hne : x j₀ ≠ e m := fun h ↦ hm (by rw [← e.symm_apply_apply m, ← h])
      have h0 : (if x j₀ = e m then (1 : K) else 0) = 0 := ite_eq_right hne
      dsimp only [S]
      rw [h0, zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ m₀) hm

/-- Every multi-indexed tensor `T` over a nonempty index type and finite coordinate types has
slice rank at most `Fintype.card (A (Classical.arbitrary ι))`. -/
theorem hasTensorSliceRankLe_card [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    HasTensorSliceRankLe T (Fintype.card (A (Classical.arbitrary ι))) :=
  hasTensorSliceRankLe_card_of_index T (Classical.arbitrary ι)

/-- On `Fin 3 → I`, multi-indexed slice rank `HasTensorSliceRankLe T r` is equivalent to
three-tensor slice rank `HasSliceRankLe (fun x y z ↦ T ![x, y, z]) r`. -/
theorem hasTensorSliceRankLe_finThree_iff {I K : Type*} [CommSemiring K]
    (T : (Fin 3 → I) → K) (r : ℕ) :
    HasTensorSliceRankLe T r ↔ HasSliceRankLe (fun x y z ↦ T ![x, y, z]) r := by
  rw [hasTensorSliceRankLe_iff_exists_coordCounts, hasSliceRankLe_def]
  constructor
  · rintro ⟨c, hcr, f, g, hT⟩
    refine ⟨c 0, c 1, c 2, by simpa [Fin.sum_univ_three] using hcr,
      f 0, (fun a y z ↦ g 0 a fun i ↦ if i.1 = 1 then y else z),
      f 1, (fun b x z ↦ g 1 b fun i ↦ if i.1 = 0 then x else z),
      f 2, (fun d x y ↦ g 2 d fun i ↦ if i.1 = 0 then x else y),
      fun x y z ↦ ?_⟩
    have h0 : (fun i : {i : Fin 3 // i ≠ 0} ↦ ![x, y, z] i.1) =
        fun i ↦ if i.1 = 1 then y else z := by
      ext ⟨i, hi⟩
      fin_cases i
      · exact absurd rfl hi
      · rfl
      · rfl
    have h1 : (fun i : {i : Fin 3 // i ≠ 1} ↦ ![x, y, z] i.1) =
        fun i ↦ if i.1 = 0 then x else z := by
      ext ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact absurd rfl hi
      · rfl
    have h2 : (fun i : {i : Fin 3 // i ≠ 2} ↦ ![x, y, z] i.1) =
        fun i ↦ if i.1 = 0 then x else y := by
      ext ⟨i, hi⟩
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    simpa [Fin.sum_univ_three, h0, h1, h2] using hT ![x, y, z]
  · rintro ⟨r₁, r₂, r₃, hsum, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
    let c : Fin 3 → ℕ := ![r₁, r₂, r₃]
    let f : ∀ j : Fin 3, Fin (c j) → I → K := fun j m ↦
      if hj0 : j = 0 then f₁ (m.cast (by simp [c, hj0]))
      else if hj1 : j = 1 then f₂ (m.cast (by simp [c, hj1]))
      else f₃ (m.cast (by
        have hj2 : j = 2 := by omega
        simp [c, hj2]))
    let g : ∀ j : Fin 3, Fin (c j) → (∀ i : {i : Fin 3 // i ≠ j}, I) → K := fun j m u ↦
      if hj0 : j = 0 then
        g₁ (m.cast (by simp [c, hj0])) (u ⟨1, by simp [hj0]⟩) (u ⟨2, by simp [hj0]⟩)
      else if hj1 : j = 1 then
        g₂ (m.cast (by simp [c, hj1])) (u ⟨0, by simp [hj1]⟩) (u ⟨2, by simp [hj1]⟩)
      else
        have hj2 : j = 2 := by omega
        g₃ (m.cast (by simp [c, hj2])) (u ⟨0, by simp [hj2]⟩) (u ⟨1, by simp [hj2]⟩)
    refine ⟨c, by simpa [c, Fin.sum_univ_three] using hsum, f, g, fun x ↦ ?_⟩
    have hx : x = ![x 0, x 1, x 2] := by
      ext i
      fin_cases i <;> rfl
    conv_lhs => rw [hx]
    rw [hT (x 0) (x 1) (x 2), Fin.sum_univ_three]
    simp [c, f, g]
    rfl

/-- **Multi-Indexed Tensor Slice Rank**: for `T : (∀ i : ι, A i) → K` over a commutative semiring
`K`, nonempty index type `ι`, and finite coordinate types `A i`, the minimum `r : ℕ` such that
`HasTensorSliceRankLe T r`. -/
noncomputable def tensorSliceRank [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩

/-- Definitional expansion of `tensorSliceRank`. -/
theorem tensorSliceRank_def [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    tensorSliceRank T =
      @Nat.find _ (Classical.decPred _)
        ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩ :=
  rfl

/-- Every finite multi-indexed tensor admits a slice decomposition of size `tensorSliceRank T`. -/
theorem hasTensorSliceRankLe_tensorSliceRank [CommSemiring K] [Nonempty ι]
    [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K) :
    HasTensorSliceRankLe T (tensorSliceRank T) :=
  @Nat.find_spec _ (Classical.decPred _)
    ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩

/-- Slice-rank upper bound characterization via `tensorSliceRank`. -/
@[simp, grind =]
theorem tensorSliceRank_le_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) (r : ℕ) :
    tensorSliceRank T ≤ r ↔ HasTensorSliceRankLe T r :=
  ⟨fun hle ↦ (hasTensorSliceRankLe_tensorSliceRank T).mono hle,
    fun hr ↦ @Nat.find_min' _ (Classical.decPred _)
      ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩ r hr⟩

/-- Lower bound characterization of `tensorSliceRank`. -/
theorem le_tensorSliceRank_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) (r : ℕ) :
    r ≤ tensorSliceRank T ↔ ∀ s < r, ¬ HasTensorSliceRankLe T s := by
  classical
  simpa only [tensorSliceRank_def] using
    @Nat.le_find_iff (HasTensorSliceRankLe T) (Classical.decPred _)
      ⟨Fintype.card (A (Classical.arbitrary ι)), hasTensorSliceRankLe_card T⟩ r

/-- The tensor slice rank of `T` is at most `Fintype.card (A (Classical.arbitrary ι))`. -/
theorem tensorSliceRank_le_card [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    tensorSliceRank T ≤ Fintype.card (A (Classical.arbitrary ι)) :=
  (tensorSliceRank_le_iff T _).mpr (hasTensorSliceRankLe_card T)

/-- The zero tensor has slice rank `0`. -/
@[simp]
theorem tensorSliceRank_zero [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)] :
    tensorSliceRank (0 : (∀ i : ι, A i) → K) = 0 :=
  Nat.eq_zero_of_le_zero ((tensorSliceRank_le_iff _ 0).mpr (by simp))

/-- A tensor has slice rank `0` if and only if it is identically zero. -/
theorem tensorSliceRank_eq_zero_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    tensorSliceRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, tensorSliceRank_le_iff, hasTensorSliceRankLe_zero_iff]

/-- A tensor has positive slice rank if and only if it is nonzero. -/
theorem tensorSliceRank_pos_iff [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T : (∀ i : ι, A i) → K) :
    0 < tensorSliceRank T ↔ T ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, tensorSliceRank_eq_zero_iff]

/-- Every nonzero tensor slice has slice rank `1`. -/
theorem tensorSliceRank_eq_one_of_isTensorSlice [CommSemiring K] [Nonempty ι]
    [∀ i, Fintype (A i)] {S : (∀ i : ι, A i) → K} (hS : IsTensorSlice S) (hne : S ≠ 0) :
    tensorSliceRank S = 1 := by
  refine le_antisymm ?_ ?_
  · rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_def]
    exact ⟨1, le_rfl, fun _ ↦ S, fun _ ↦ hS, fun x ↦ by simp⟩
  · exact (tensorSliceRank_pos_iff S).mpr hne

/-- Subadditivity of `tensorSliceRank`. -/
theorem tensorSliceRank_add_le [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)]
    (T₁ T₂ : (∀ i : ι, A i) → K) :
    tensorSliceRank (T₁ + T₂) ≤ tensorSliceRank T₁ + tensorSliceRank T₂ :=
  (tensorSliceRank_le_iff _ _).mpr
    (hasTensorSliceRankLe_add (hasTensorSliceRankLe_tensorSliceRank T₁)
      (hasTensorSliceRankLe_tensorSliceRank T₂))

/-- On `Fin 3 → I`, `tensorSliceRank T` coincides with `sliceRank (fun x y z ↦ T ![x, y, z])`. -/
theorem tensorSliceRank_finThree_eq {I K : Type*} [CommSemiring K] [Fintype I]
    (T : (Fin 3 → I) → K) :
    tensorSliceRank T = sliceRank (fun x y z ↦ T ![x, y, z]) := by
  refine le_antisymm ?_ ?_
  · rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_finThree_iff]
    exact hasSliceRankLe_sliceRank _
  · rw [sliceRank_le_iff, ← hasTensorSliceRankLe_finThree_iff]
    exact hasTensorSliceRankLe_tensorSliceRank T

private lemma hasTensorSliceRankLe_comp_coordEquiv_aux {ι : Type*} {A B : ι → Type*} {K : Type*}
    [CommSemiring K] (φ : ∀ i : ι, B i ≃ A i) (T : (∀ i : ι, A i) → K) (r : ℕ)
    (hr : HasTensorSliceRankLe T r) :
    HasTensorSliceRankLe (fun y : ∀ i : ι, B i ↦ T (fun i ↦ φ i (y i))) r := by
  rcases hr with ⟨k, hkr, S, hS, hT⟩
  refine ⟨k, hkr, (fun m y ↦ S m (fun i ↦ φ i (y i))), fun m ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨j, f, g, hfg⟩ := hS m
    exact ⟨j, (fun b ↦ f (φ j b)), (fun u ↦ g (fun i ↦ φ i.1 (u i))), fun y ↦ hfg _⟩
  · exact hT _

/-- Precomposing each coordinate with a bijection preserves slice-rank upper bounds. -/
theorem hasTensorSliceRankLe_comp_coordEquiv {ι : Type*} {A B : ι → Type*} {K : Type*}
    [CommSemiring K] (φ : ∀ i : ι, B i ≃ A i) (T : (∀ i : ι, A i) → K) (r : ℕ) :
    HasTensorSliceRankLe (fun y : ∀ i : ι, B i ↦ T (fun i ↦ φ i (y i))) r ↔
      HasTensorSliceRankLe T r := by
  refine ⟨fun h ↦ ?_, hasTensorSliceRankLe_comp_coordEquiv_aux φ T r⟩
  have h' := hasTensorSliceRankLe_comp_coordEquiv_aux (fun i ↦ (φ i).symm)
    (fun y : ∀ i : ι, B i ↦ T (fun i ↦ φ i (y i))) r h
  simpa using h'

/-- Precomposing each coordinate with a bijection preserves `tensorSliceRank`. -/
theorem tensorSliceRank_comp_coordEquiv {ι : Type*} {A B : ι → Type*} {K : Type*}
    [CommSemiring K] [Nonempty ι] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (φ : ∀ i : ι, B i ≃ A i) (T : (∀ i : ι, A i) → K) :
    tensorSliceRank (fun y : ∀ i : ι, B i ↦ T (fun i ↦ φ i (y i))) = tensorSliceRank T := by
  refine le_antisymm ?_ ?_
  · rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_comp_coordEquiv]
    exact hasTensorSliceRankLe_tensorSliceRank T
  · rw [tensorSliceRank_le_iff, ← hasTensorSliceRankLe_comp_coordEquiv φ]
    exact hasTensorSliceRankLe_tensorSliceRank _

end TensorSlices

/-! ### 2. Tensor Support and Sawin–Tao's Functional Maximal-Support Lemma -/

section SawinTao

/-- The support of a finite multi-indexed tensor `T`, consisting of all tuples `x` with
`T x ≠ 0`. -/
noncomputable def tensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K) :
    Finset (∀ i : ι, A i) := by
  classical
  exact Finset.univ.filter fun x ↦ T x ≠ 0

/-- Definitional expansion of `tensorSupport`. -/
theorem tensorSupport_def {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K) :
    tensorSupport T = by classical exact Finset.univ.filter fun x ↦ T x ≠ 0 :=
  rfl

/-- Membership characterization of `tensorSupport`. -/
@[simp, grind =]
theorem mem_tensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] (T : (∀ i : ι, A i) → K)
    (x : ∀ i : ι, A i) :
    x ∈ tensorSupport T ↔ T x ≠ 0 := by
  classical
  simp [tensorSupport]

/-- The maximal support of a finite multi-indexed tensor `T`, consisting of the maximal elements
of `tensorSupport T` with respect to the coordinatewise product order. -/
noncomputable def maxTensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) :
    Finset (∀ i : ι, A i) := by
  classical
  exact (tensorSupport T).filter fun x ↦ ∀ y ∈ tensorSupport T, x ≤ y → y ≤ x

/-- Definitional expansion of `maxTensorSupport`. -/
theorem maxTensorSupport_def {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) :
    maxTensorSupport T =
      by classical exact (tensorSupport T).filter fun x ↦ ∀ y ∈ tensorSupport T, x ≤ y → y ≤ x :=
  rfl

/-- Membership characterization of `maxTensorSupport` for partially ordered coordinate types. -/
@[simp, grind =]
theorem mem_maxTensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, PartialOrder (A i)]
    (T : (∀ i : ι, A i) → K) (x : ∀ i : ι, A i) :
    x ∈ maxTensorSupport T ↔ T x ≠ 0 ∧ ∀ y : ∀ i : ι, A i, T y ≠ 0 → x ≤ y → y = x := by
  classical
  rw [maxTensorSupport_def, Finset.mem_filter, mem_tensorSupport]
  simp only [mem_tensorSupport]
  exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦
    ⟨fun h hxy ↦ le_antisymm (h hxy) hxy, fun h hxy ↦ (h hxy).le⟩

/-- Membership in `maxTensorSupport T` is equivalent to `Maximal (· ∈ tensorSupport T) x`. -/
theorem mem_maxTensorSupport_iff_maximal {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) (x : ∀ i : ι, A i) :
    x ∈ maxTensorSupport T ↔ Maximal (· ∈ tensorSupport T) x := by
  classical
  rw [maxTensorSupport_def, Finset.mem_filter]
  rfl

/-- The maximal support of `T` is a subset of `tensorSupport T`. -/
theorem maxTensorSupport_subset_tensorSupport {ι : Type*} {A : ι → Type*} {K : Type*}
    [Zero K] [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Preorder (A i)]
    (T : (∀ i : ι, A i) → K) :
    maxTensorSupport T ⊆ tensorSupport T := by
  classical
  rw [maxTensorSupport_def]
  exact Finset.filter_subset _ _

private lemma exists_pivotFinset_of_submodule {B K : Type*} [Fintype B] [LinearOrder B] [Field K]
    (V : Submodule K (B → K)) :
    ∃ P : Finset B, P.card ≤ Module.finrank K V ∧
      ∀ b₀ ∉ P, ∃ w : B → K,
        w b₀ = 1 ∧ (∀ b : B, w b ≠ 0 → b₀ ≤ b) ∧ ∀ h ∈ V, ∑ b : B, w b * h b = 0 := by
  classical
  let hasPivot : B → Prop := fun b ↦ ∃ h ∈ V, h b ≠ 0 ∧ ∀ b' : B, b < b' → h b' = 0
  let P : Finset B := Finset.univ.filter hasPivot
  have hP_card : P.card ≤ Module.finrank K V := by
    have hP_spec : ∀ p : P, ∃ e ∈ V, e p.1 = 1 ∧ ∀ b' : B, p.1 < b' → e b' = 0 := by
      intro p
      obtain ⟨h, hhV, hhp, hhgt⟩ := (Finset.mem_filter.mp p.2).2
      refine ⟨(h p.1)⁻¹ • h, V.smul_mem _ hhV, ?_, fun b' hb' ↦ ?_⟩
      · simp [inv_mul_cancel₀ hhp]
      · simp [hhgt b' hb']
    choose e heV hep hegt using hP_spec
    have hli : LinearIndependent K e := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hne
      push Not at hne
      let S : Finset P := Finset.univ.filter fun p : P ↦ g p ≠ 0
      have hS_ne : S.Nonempty := by
        obtain ⟨p, hp⟩ := hne
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
      let p₀ : B := (S.image Subtype.val).max' (hS_ne.image Subtype.val)
      have hp₀_mem : p₀ ∈ S.image Subtype.val := Finset.max'_mem _ _
      obtain ⟨⟨p₀, hp₀P⟩, hp₀S, rfl⟩ := Finset.mem_image.mp hp₀_mem
      have hgp₀ : g ⟨p₀, hp₀P⟩ ≠ 0 := (Finset.mem_filter.mp hp₀S).2
      have heval : (∑ p : P, g p • e p) p₀ = 0 := congrFun hg p₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      rw [Finset.sum_eq_single ⟨p₀, hp₀P⟩] at heval
      · rw [hep ⟨p₀, hp₀P⟩, mul_one] at heval
        exact hgp₀ heval
      · intro p _ hp
        by_cases hgp : g p = 0
        · simp [hgp]
        · have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hgp⟩
          have hle : p.1 ≤ p₀ := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hpS)
          have hne_val : p.1 ≠ p₀ := fun h ↦ hp (Subtype.ext h)
          have hlt : p.1 < p₀ := lt_of_le_of_ne hle hne_val
          rw [hegt p p₀ hlt, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hspan_le : Submodule.span K (Set.range e) ≤ V :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr heV)
    calc P.card = Fintype.card P := (Fintype.card_coe P).symm
      _ = Module.finrank K (Submodule.span K (Set.range e)) := (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank K V := Submodule.finrank_mono hspan_le
  refine ⟨P, hP_card, fun b₀ hb₀ ↦ ?_⟩
  let Pgt : Finset B := P.filter fun p : B ↦ b₀ < p
  let L : Pgt → V →ₗ[K] K := fun p ↦
    { toFun := fun h ↦ h.1 p.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ev₀ : V →ₗ[K] K :=
    { toFun := fun h ↦ h.1 b₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : ⨅ p : Pgt, LinearMap.ker (L p) ≤ LinearMap.ker ev₀ := by
    intro h hh
    rw [Submodule.mem_iInf] at hh
    rw [LinearMap.mem_ker]
    change h.1 b₀ = 0
    by_contra hb₀_ne
    let S : Finset B := Finset.univ.filter fun b : B ↦ b₀ ≤ b ∧ h.1 b ≠ 0
    have hb₀_S : b₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, le_rfl, hb₀_ne⟩
    let p : B := S.max' ⟨b₀, hb₀_S⟩
    have hp_S : p ∈ S := Finset.max'_mem S ⟨b₀, hb₀_S⟩
    obtain ⟨_, hbp, hp_ne⟩ := Finset.mem_filter.mp hp_S
    have hp_gt : ∀ b' : B, p < b' → h.1 b' = 0 := by
      intro b' hpb'
      by_contra hb'_ne
      have hb'_S : b' ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b', hbp.trans hpb'.le, hb'_ne⟩
      have hle : b' ≤ p := Finset.le_max' S b' hb'_S
      exact (not_lt_of_ge hle) hpb'
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ p, h.1, h.2, hp_ne, hp_gt⟩
    have hne_b₀ : b₀ ≠ p := fun hEq ↦ hb₀ (hEq ▸ hpP)
    have hlt_b₀ : b₀ < p := lt_of_le_of_ne hbp hne_b₀
    have hpPgt : p ∈ Pgt := Finset.mem_filter.mpr ⟨hpP, hlt_b₀⟩
    have hLp : L ⟨p, hpPgt⟩ h = 0 := LinearMap.mem_ker.mp (hh ⟨p, hpPgt⟩)
    exact hp_ne hLp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_of_iInf_ker_le_ker hker)
  let w : B → K := fun b ↦ if b = b₀ then 1 else if h : b ∈ Pgt then -c ⟨b, h⟩ else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · simp [w]
  · intro b hwb
    dsimp only [w] at hwb
    split_ifs at hwb with h1 h2
    · exact h1.symm.le
    · exact (Finset.mem_filter.mp h2).2.le
    · exact absurd rfl hwb
  · intro h hhV
    have hev : (∑ p : Pgt, c p • L p) ⟨h, hhV⟩ = ev₀ ⟨h, hhV⟩ :=
      DFunLike.congr_fun hc ⟨h, hhV⟩
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, L, ev₀, LinearMap.coe_mk, AddHom.coe_mk] at hev
    have hb₀_notMem : b₀ ∉ Pgt := fun hmem ↦ (lt_irrefl b₀) (Finset.mem_filter.mp hmem).2
    have hsplit : ∑ b : B, w b * h b =
        w b₀ * h b₀ + ∑ b ∈ Finset.univ.erase b₀, w b * h b :=
      (Finset.add_sum_erase Finset.univ (fun b ↦ w b * h b) (Finset.mem_univ b₀)).symm
    have hPgt_sub : Pgt ⊆ Finset.univ.erase b₀ := fun b hb ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hb₀_notMem (heq ▸ hb), Finset.mem_univ b⟩
    have herase : ∑ b ∈ Finset.univ.erase b₀, w b * h b = -∑ p : Pgt, c p * h p.1 := by
      rw [← Finset.sum_subset hPgt_sub]
      · rw [← Finset.sum_coe_sort Pgt, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hne : (p : B) ≠ b₀ := fun heq ↦ hb₀_notMem (heq ▸ p.2)
        simp [w, hne, p.2]
      · intro b hb hbPgt
        have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
        simp [w, hne, hbPgt]
    rw [hsplit, herase]
    have hwb₀ : w b₀ = 1 := by simp [w]
    rw [hwb₀, one_mul, hev, add_neg_cancel]

private lemma exists_coord_mem_pivot_of_mem_maxTensorSupport
    {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {K : Type*} [Field K]
    (V : ∀ j : ι, Submodule K (A j → K))
    (P : ∀ j : ι, Finset (A j))
    (hw : ∀ j : ι, ∀ b₀ ∉ P j, ∃ w : A j → K,
      w b₀ = 1 ∧ (∀ b : A j, w b ≠ 0 → b₀ ≤ b) ∧ ∀ h ∈ V j, ∑ b : A j, w b * h b = 0)
    (J : Finset ι) :
    ∀ (c : ι → ℕ), (∀ j ∉ J, c j = 0) →
      ∀ (f : ∀ j : ι, Fin (c j) → A j → K), (∀ j m, f j m ∈ V j) →
      ∀ (g : ∀ j : ι, Fin (c j) → (∀ i : {i : ι // i ≠ j}, A i.1) → K)
      (T : (∀ i : ι, A i) → K),
      (∀ y : ∀ i : ι, A i,
        T y = ∑ j : ι, ∑ m : Fin (c j), f j m (y j) * g j m (fun i ↦ y i.1)) →
      ∀ (x : ∀ i : ι, A i), x ∈ maxTensorSupport T →
      ∃ j ∈ J, x j ∈ P j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro c hc0 f _ g T hT x hx
    have hxT : T x ≠ 0 := (mem_maxTensorSupport T x).mp hx |>.1
    have hzero : T x = 0 := by
      rw [hT x]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have hm0 : m.val < 0 := by simpa [hc0 j (Finset.notMem_empty j)] using m.isLt
      exact False.elim (Nat.not_lt_zero m.val hm0)
    exact absurd hzero hxT
  | insert j₀ J' hj₀ ih =>
    intro c hc0 f hfV g T hT x hx
    by_cases hxj₀ : x j₀ ∈ P j₀
    · exact ⟨j₀, Finset.mem_insert_self j₀ J', hxj₀⟩
    · obtain ⟨w, hwb₀, hwle, hwV⟩ := hw j₀ (x j₀) hxj₀
      obtain ⟨hxT, hxmax⟩ := (mem_maxTensorSupport T x).mp hx
      let T' : (∀ i : ι, A i) → K := fun y ↦ ∑ a : A j₀, w a * T (Function.update y j₀ a)
      let c' : ι → ℕ := fun j ↦ if j = j₀ then 0 else c j
      have hc'0 : ∀ j ∉ J', c' j = 0 := by
        intro j hjJ'
        by_cases hj : j = j₀
        · simp [c', hj]
        · simp [c', hj, hc0 j (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hj hjJ')]
      let f' : ∀ j : ι, Fin (c' j) → A j → K := fun j m ↦
        if hj : j = j₀ then
          False.elim (Nat.not_lt_zero m.val (by simpa [c', hj] using m.isLt))
        else
          f j (m.cast (ite_eq_right hj))
      have hf'V : ∀ j m, f' j m ∈ V j := by
        intro j m
        by_cases hj : j = j₀
        · exact False.elim (Nat.not_lt_zero m.val (by simpa [c', hj] using m.isLt))
        · simp only [f', hj, ↓reduceDIte]
          exact hfV j _
      let g' : ∀ j : ι, Fin (c' j) → (∀ i : {i : ι // i ≠ j}, A i.1) → K := fun j m u ↦
        if hj : j = j₀ then
          False.elim (Nat.not_lt_zero m.val (by simpa [c', hj] using m.isLt))
        else
          ∑ a : A j₀, w a *
            g j (m.cast (ite_eq_right hj)) (fun i ↦ if hi : i.1 = j₀ then hi ▸ a else u i)
      have hT' : ∀ y : ∀ i : ι, A i,
          T' y = ∑ j : ι, ∑ m : Fin (c' j), f' j m (y j) * g' j m (fun i ↦ y i.1) := by
        intro y
        simp only [T', hT]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have hzero1 : ∑ a : A j, ∑ m : Fin (c j), w a * (f j m (Function.update y j a j) *
                g j m (fun i ↦ Function.update y j a i.1)) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            have hinner : ∑ a : A j, w a * (f j m (Function.update y j a j) *
                g j m (fun i ↦ Function.update y j a i.1)) =
                (∑ a : A j, w a * f j m a) * g j m (fun i ↦ y i.1) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hu : (fun i : {i : ι // i ≠ j} ↦ Function.update y j a i.1) =
                  fun i : {i : ι // i ≠ j} ↦ y i.1 := by
                ext ⟨i, hi⟩
                exact Function.update_of_ne hi a y
              rw [Function.update_self, hu, mul_assoc]
            rw [hinner, hwV (f j m) (hfV j m), zero_mul]
          have hzero2 : ∑ m : Fin (c' j), f' j m (y j) * g' j m (fun i ↦ y i.1) = 0 :=
            Finset.sum_eq_zero fun m _ ↦
              False.elim (Nat.not_lt_zero m.val (by simpa [c'] using m.isLt))
          exact hzero1.trans hzero2.symm
        · let eCast : Fin (c' j) ≃ Fin (c j) := (Fin.castOrderIso (ite_eq_right hj)).toEquiv
          have hrhs : ∑ m : Fin (c' j), f' j m (y j) * g' j m (fun i ↦ y i.1) =
              ∑ m : Fin (c j), f j m (y j) * ∑ a : A j₀, w a *
                g j m (fun i ↦ if hi : i.1 = j₀ then hi ▸ a else y i.1) :=
            Fintype.sum_equiv eCast _ _ fun m ↦ by simp [f', g', hj, eCast]
          rw [hrhs, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hu : (fun i : {i : ι // i ≠ j} ↦ Function.update y j₀ a i.1) =
              fun i ↦ if hi : i.1 = j₀ then hi ▸ a else y i.1 := by
            funext ⟨i, hi'⟩
            by_cases hi : i = j₀
            · subst hi
              simp
            · simp [hi]
          rw [Function.update_of_ne hj, hu, mul_left_comm]
      have hxT' : T' x ≠ 0 := by
        have hsingle : T' x = w (x j₀) * T (Function.update x j₀ (x j₀)) := by
          refine Finset.sum_eq_single (x j₀) (fun a _ ha ↦ ?_)
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
          by_contra hne
          have hwa : w a ≠ 0 := left_ne_zero_of_mul hne
          have hTa : T (Function.update x j₀ a) ≠ 0 := right_ne_zero_of_mul hne
          have hle : x ≤ Function.update x j₀ a := by
            intro i
            by_cases hi : i = j₀
            · subst hi
              simpa using hwle a hwa
            · simp [Function.update_of_ne hi]
          have heq : Function.update x j₀ a = x := hxmax _ hTa hle
          exact ha (by simpa using congrFun heq j₀)
        rw [hsingle, hwb₀, one_mul, Function.update_eq_self]
        exact hxT
      obtain ⟨y, hxy, hymax⟩ :=
        (tensorSupport T').exists_le_maximal ((mem_tensorSupport T' x).mpr hxT')
      have hy : y ∈ maxTensorSupport T' := (mem_maxTensorSupport_iff_maximal T' y).mpr hymax
      obtain ⟨j, hjJ', hyP⟩ := ih c' hc'0 f' hf'V g' T' hT' y hy
      have hyT' : T' y ≠ 0 := (mem_maxTensorSupport T' y).mp hy |>.1
      obtain ⟨a, _, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyT'
      have hwa : w a ≠ 0 := left_ne_zero_of_mul ha_ne
      have hTa : T (Function.update y j₀ a) ≠ 0 := right_ne_zero_of_mul ha_ne
      have hle_x : x ≤ Function.update y j₀ a := by
        intro i
        by_cases hi : i = j₀
        · subst hi
          simpa using hwle a hwa
        · simpa [Function.update_of_ne hi] using hxy i
      have heq_x : Function.update y j₀ a = x := hxmax _ hTa hle_x
      have hj_ne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjJ')
      have hyxj : y j = x j := by
        simpa [Function.update_of_ne hj_ne] using congrFun heq_x j
      exact ⟨j, Finset.mem_insert_of_mem hjJ', hyxj ▸ hyP⟩

/-- **Sawin–Tao Functional Maximal-Support Lemma**: if `T : (∀ i : ι, A i) → K` over a field `K`
and finite linearly ordered coordinate domains `A i` has slice rank at most `r`, then
`maxTensorSupport T` can be covered by coordinate subsets `C j` (`j : ι`) whose `j`-th coordinate
projections have total cardinality at most `r`. -/
theorem HasTensorSliceRankLe.exists_cover_maxTensorSupport
    {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {K : Type*} [Field K] {T : (∀ i : ι, A i) → K} {r : ℕ}
    (hr : HasTensorSliceRankLe T r) :
    ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      ∑ j : ι, ((C j).image (fun x ↦ x j)).card ≤ r := by
  rw [hasTensorSliceRankLe_iff_exists_coordCounts] at hr
  rcases hr with ⟨c, hcr, f, g, hT⟩
  let V : ∀ j : ι, Submodule K (A j → K) := fun j ↦ Submodule.span K (Set.range (f j))
  have hpivot : ∀ j : ι, ∃ P : Finset (A j), P.card ≤ Module.finrank K (V j) ∧
      ∀ b₀ ∉ P, ∃ w : A j → K,
        w b₀ = 1 ∧ (∀ b : A j, w b ≠ 0 → b₀ ≤ b) ∧ ∀ h ∈ V j, ∑ b : A j, w b * h b = 0 :=
    fun j ↦ exists_pivotFinset_of_submodule (V j)
  choose P hPcard hw using hpivot
  let C : ι → Finset (∀ i : ι, A i) := fun j ↦ (maxTensorSupport T).filter fun x ↦ x j ∈ P j
  refine ⟨C, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨j, _, hjP⟩ := exists_coord_mem_pivot_of_mem_maxTensorSupport V P hw Finset.univ
        c (fun _ h ↦ absurd (Finset.mem_univ _) h) f (fun j m ↦ Submodule.subset_span ⟨m, rfl⟩)
        g T hT x hx
      exact ⟨j, hx, hjP⟩
  · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hcr
    have himg : (C j).image (fun x ↦ x j) ⊆ P j := by
      intro a ha
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hxC).2
    have hVcard : Module.finrank K (V j) ≤ c j := by
      simpa only [V, Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := K) (f j)
    exact (Finset.card_le_card himg).trans ((hPcard j).trans hVcard)

/-- Sawin–Tao maximal-support covering bound in terms of `tensorSliceRank T`. -/
theorem exists_cover_maxTensorSupport_le_tensorSliceRank
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {K : Type*} [Field K] (T : (∀ i : ι, A i) → K) :
    ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      ∑ j : ι, ((C j).image (fun x ↦ x j)).card ≤ tensorSliceRank T :=
  (hasTensorSliceRankLe_tensorSliceRank T).exists_cover_maxTensorSupport

/-- The set of coordinate-projection cover cardinalities of `maxTensorSupport T` is nonempty
whenever `ι` is nonempty. -/
theorem coverMaxTensorSupportCardSet_nonempty
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Preorder (A i)] [∀ i, DecidableEq (A i)]
    {K : Type*} [Zero K] (T : (∀ i : ι, A i) → K) :
    ({n : ℕ | ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : ι, ((C j).image (fun x ↦ x j)).card}).Nonempty := by
  classical
  let j₀ : ι := Classical.arbitrary ι
  let C : ι → Finset (∀ i : ι, A i) := fun j ↦ if j = j₀ then maxTensorSupport T else ∅
  refine ⟨∑ j : ι, ((C j).image (fun x ↦ x j)).card, C, ?_, rfl⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C]
  constructor
  · rintro ⟨j, hj⟩
    split_ifs at hj with hj0
    · exact hj
    · exact absurd hj (Finset.notMem_empty x)
  · intro hx
    exact ⟨j₀, by simp [hx]⟩

/-- The minimum total coordinate-projection cardinality of a cover of `maxTensorSupport T` is at
most `tensorSliceRank T`. -/
theorem sInf_cover_maxTensorSupport_le_tensorSliceRank
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)]
    {K : Type*} [Field K] (T : (∀ i : ι, A i) → K) :
    sInf {n : ℕ | ∃ C : ι → Finset (∀ i : ι, A i),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : ι, ((C j).image (fun x ↦ x j)).card} ≤ tensorSliceRank T := by
  obtain ⟨C, hU, hcard⟩ := exists_cover_maxTensorSupport_le_tensorSliceRank T
  have hmem : (∑ j : ι, ((C j).image (fun x ↦ x j)).card) ∈
      {n : ℕ | ∃ C : ι → Finset (∀ i : ι, A i),
        Finset.univ.biUnion C = maxTensorSupport T ∧
        n = ∑ j : ι, ((C j).image (fun x ↦ x j)).card} :=
    ⟨C, hU, rfl⟩
  exact (Nat.sInf_le hmem).trans hcard

end SawinTao

/-! ### 3. Diagonal Tensor Slice Rank and Sharpness Witnesses -/

section DiagonalAndWitnesses

private abbrev DiagFinCoord (n : ℕ) : Bool → Type
  | false => Fin n
  | true => (Fin n)ᵒᵈ

private def diagCoordEquiv (n : ℕ) : ∀ b : Bool, Fin n ≃ DiagFinCoord n b
  | false => Equiv.refl (Fin n)
  | true => OrderDual.toDual

private instance (n : ℕ) (b : Bool) : Fintype (DiagFinCoord n b) := by
  cases b <;> infer_instance

private instance (n : ℕ) (b : Bool) : LinearOrder (DiagFinCoord n b) := by
  cases b <;> infer_instance

private lemma diagCoordEquiv_le_false {n : ℕ} {d : Bool} (hd : d = false)
    (x : Fin n) (y : DiagFinCoord n d) :
    diagCoordEquiv n d x ≤ y → x ≤ (diagCoordEquiv n d).symm y := by
  subst hd
  exact id

private lemma diagCoordEquiv_le_true {n : ℕ} {d : Bool} (hd : d = true)
    (x : Fin n) (y : DiagFinCoord n d) :
    diagCoordEquiv n d x ≤ y → (diagCoordEquiv n d).symm y ≤ x := by
  subst hd
  exact id

private lemma diag_card_le_aux {ι B K : Type*} [Field K] [Finite ι] [Fintype B]
    {A : ι → Type*} [∀ i, Finite (A i)] [∀ i, LinearOrder (A i)]
    (φ : ∀ i : ι, B ≃ A i) (i₀ : ι)
    (hanti : ∀ b : B, ∀ y : ∀ i : ι, A i,
      (∀ i : ι, (φ i).symm (y i) = (φ i₀).symm (y i₀)) →
      (fun i : ι ↦ φ i b) ≤ y → y = fun i : ι ↦ φ i b)
    {T : (ι → B) → K}
    (hdiag : ∀ b : B, T (fun _ ↦ b) ≠ 0)
    (hoff : ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j)
    {r : ℕ} (hr : HasTensorSliceRankLe T r) :
    Fintype.card B ≤ r := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  let T' : (∀ i : ι, A i) → K := fun y ↦ T (fun i ↦ (φ i).symm (y i))
  have hr' : HasTensorSliceRankLe T' r :=
    (hasTensorSliceRankLe_comp_coordEquiv (fun i ↦ (φ i).symm) T r).mpr hr
  obtain ⟨C, hU, hcard⟩ := hr'.exists_cover_maxTensorSupport
  have hdiag_mem : ∀ b : B, (fun i : ι ↦ φ i b) ∈ maxTensorSupport T' := by
    intro b
    rw [mem_maxTensorSupport]
    refine ⟨by simpa [T'] using hdiag b, fun y hyT hle ↦ ?_⟩
    exact hanti b y (fun i ↦ hoff _ hyT i i₀) hle
  have hinj_coord : ∀ j : ι, Set.InjOn (fun y : ∀ i : ι, A i ↦ y j) (C j) := by
    intro j y₁ hy₁ y₂ hy₂ heq
    have hy₁_max : y₁ ∈ maxTensorSupport T' := by
      rw [← hU]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy₁⟩
    have hy₂_max : y₂ ∈ maxTensorSupport T' := by
      rw [← hU]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy₂⟩
    have hy₁T : T' y₁ ≠ 0 := (mem_maxTensorSupport T' y₁).mp hy₁_max |>.1
    have hy₂T : T' y₂ ≠ 0 := (mem_maxTensorSupport T' y₂).mp hy₂_max |>.1
    funext i
    have h1 : (φ i).symm (y₁ i) = (φ j).symm (y₁ j) := hoff _ hy₁T i j
    have h2 : (φ i).symm (y₂ i) = (φ j).symm (y₂ j) := hoff _ hy₂T i j
    exact (φ i).symm.injective (h1.trans ((congrArg (φ j).symm heq).trans h2.symm))
  let diagEmb : B ↪ (∀ i : ι, A i) :=
    ⟨fun b i ↦ φ i b, fun b₁ b₂ h ↦ (φ i₀).injective (congrFun h i₀)⟩
  have hsub : Finset.univ.map diagEmb ⊆ maxTensorSupport T' := by
    intro y hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
    exact hdiag_mem b
  calc Fintype.card B
      = (Finset.univ.map diagEmb).card := (Finset.card_map diagEmb).symm
    _ ≤ (maxTensorSupport T').card := Finset.card_le_card hsub
    _ = (Finset.univ.biUnion C).card := by rw [hU]
    _ ≤ ∑ j : ι, (C j).card := Finset.card_biUnion_le
    _ = ∑ j : ι, ((C j).image (fun y ↦ y j)).card :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.card_image_of_injOn (hinj_coord j)).symm
    _ ≤ r := hcard

/-- Over any field `K` and finite index type `ι` with `2 ≤ Fintype.card ι`, any diagonal tensor
`T : (ι → B) → K` (`T (fun _ ↦ b) ≠ 0` and `T x ≠ 0 → ∀ i j, x i = x j`) has slice-rank lower
bound `Fintype.card B ≤ r`. -/
theorem HasTensorSliceRankLe.diag_card_le {ι B K : Type*} [Field K] [Fintype ι]
    [Fintype B] (hι : 2 ≤ Fintype.card ι) {T : (ι → B) → K}
    (hdiag : ∀ b : B, T (fun _ ↦ b) ≠ 0)
    (hoff : ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j)
    {r : ℕ} (hr : HasTensorSliceRankLe T r) :
    Fintype.card B ≤ r := by
  classical
  obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let n : ℕ := Fintype.card B
  let e : B ≃ Fin n := Fintype.equivFin B
  let A : ι → Type := fun i ↦ DiagFinCoord n (decide (i = i₁))
  let φ : ∀ i : ι, B ≃ A i := fun i ↦ e.trans (diagCoordEquiv n (decide (i = i₁)))
  refine diag_card_le_aux φ i₀ ?_ hdiag hoff hr
  intro b y hy_const hle
  have h0 : e b ≤ e ((φ i₀).symm (y i₀)) := by
    simpa [φ] using diagCoordEquiv_le_false (decide_eq_false hi₀₁) (e b) (y i₀) (hle i₀)
  have h1 : e ((φ i₁).symm (y i₁)) ≤ e b := by
    simpa [φ] using diagCoordEquiv_le_true (decide_eq_true rfl) (e b) (y i₁) (hle i₁)
  have hyb : (φ i₀).symm (y i₀) = b := e.injective (le_antisymm (hy_const i₁ ▸ h1) h0)
  funext i
  exact (φ i).symm.injective (by simpa using (hy_const i).trans hyb)

/-- Over any field `K` and finite index type `ι` with `2 ≤ Fintype.card ι`, any diagonal tensor
`T : (ι → B) → K` has `tensorSliceRank T = Fintype.card B`. -/
theorem tensorSliceRank_diag_eq_card {ι B K : Type*} [Field K] [Fintype ι] [Fintype B]
    (hι : 2 ≤ Fintype.card ι) {T : (ι → B) → K}
    (hdiag : ∀ b : B, T (fun _ ↦ b) ≠ 0)
    (hoff : ∀ x : ι → B, T x ≠ 0 → ∀ i j : ι, x i = x j) :
    let instNonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    tensorSliceRank T = Fintype.card B := by
  let instNonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm (tensorSliceRank_le_card T) ?_
  exact (hasTensorSliceRankLe_tensorSliceRank T).diag_card_le hι hdiag hoff

/-- Non-vacuity witness for `tensorSliceRank_diag_eq_card`: the diagonal `3`-tensor on `Fin 2`
over `ZMod 3` has `tensorSliceRank = 2`. -/
theorem tensorSliceRank_diag_finThree_eq_two :
    tensorSliceRank
      (fun x : Fin 3 → Fin 2 ↦ if x 0 = x 1 ∧ x 1 = x 2 then (1 : ZMod 3) else 0) = 2 := by
  have hfact : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [Fintype.card_fin] using tensorSliceRank_diag_eq_card
    (ι := Fin 3) (B := Fin 2) (K := ZMod 3) (by decide)
    (fun b ↦ by simp)
    (fun x hne i j ↦ by
      split_ifs at hne with h
      · fin_cases i <;> fin_cases j <;> simp_all
      · exact absurd rfl hne)

/-- Sharpness witness for the `2 ≤ Fintype.card ι` hypothesis in `tensorSliceRank_diag_eq_card`:
on `ι = Fin 1` and `B = Fin 2` over `ℚ`, the diagonal tensor satisfies both diagonal conditions
yet has `tensorSliceRank T = 1 < 2 = Fintype.card (Fin 2)`. -/
theorem tensorSliceRank_diag_finOne_sharp :
    ∃ T : (Fin 1 → Fin 2) → ℚ,
      (∀ b : Fin 2, T (fun _ ↦ b) ≠ 0) ∧
      (∀ x : Fin 1 → Fin 2, T x ≠ 0 → ∀ i j : Fin 1, x i = x j) ∧
      tensorSliceRank T = 1 ∧
      tensorSliceRank T < Fintype.card (Fin 2) := by
  let T : (Fin 1 → Fin 2) → ℚ := fun x ↦ if ∀ i j : Fin 1, x i = x j then 1 else 0
  have hT_one : ∀ x : Fin 1 → Fin 2, T x = 1 := fun x ↦ by simp [T]
  have hslice : IsTensorSlice T :=
    ⟨0, (fun _ ↦ 1), (fun _ ↦ 1), fun x ↦ by simp [hT_one x]⟩
  have hne : T ≠ 0 := fun h ↦ by
    have h0 := congrFun h (fun _ ↦ 0)
    simp [hT_one] at h0
  have hrank : tensorSliceRank T = 1 := tensorSliceRank_eq_one_of_isTensorSlice hslice hne
  refine ⟨T, fun b ↦ by simp [hT_one], fun x _ i j ↦ congrArg x (Subsingleton.elim i j), hrank, ?_⟩
  rw [hrank, Fintype.card_fin]
  omega

/-- Sharp equality witness for `sInf_cover_maxTensorSupport_le_tensorSliceRank`: on `Fin 2 → Fin 2`
over `ℚ`, the anti-diagonal tensor `fun x ↦ if x 0 ≠ x 1 then 1 else 0` has maximal support
`{![0, 1], ![1, 0]}`, minimum coordinate-projection cover size `2`, and `tensorSliceRank = 2`. -/
theorem sInf_cover_maxTensorSupport_witness :
    let T : (Fin 2 → Fin 2) → ℚ := fun x ↦ if x 0 ≠ x 1 then 1 else 0
    sInf {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card} = 2 ∧
    tensorSliceRank T = 2 := by
  intro T
  let x01 : Fin 2 → Fin 2 := ![0, 1]
  let x10 : Fin 2 → Fin 2 := ![1, 0]
  have hx01_max : x01 ∈ maxTensorSupport T := (mem_maxTensorSupport T x01).mpr (by decide)
  have hx10_max : x10 ∈ maxTensorSupport T := (mem_maxTensorSupport T x10).mpr (by decide)
  have hge_two : ∀ n ∈ {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card}, 2 ≤ n := by
    rintro n ⟨C, hU, rfl⟩
    have h1 : x01 ∈ Finset.univ.biUnion C := by rw [hU]; exact hx01_max
    have h2 : x10 ∈ Finset.univ.biUnion C := by rw [hU]; exact hx10_max
    obtain ⟨j1, _, hj1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j2, _, hj2⟩ := Finset.mem_biUnion.mp h2
    rw [Fin.sum_univ_two]
    fin_cases j1 <;> fin_cases j2
    · have h0_mem : (0 : Fin 2) ∈ (C 0).image (fun x ↦ x 0) :=
        Finset.mem_image.mpr ⟨x01, hj1, rfl⟩
      have h1_mem : (1 : Fin 2) ∈ (C 0).image (fun x ↦ x 0) :=
        Finset.mem_image.mpr ⟨x10, hj2, rfl⟩
      have hcard0 : 2 ≤ ((C 0).image (fun x ↦ x 0)).card := by
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆ (C 0).image (fun x ↦ x 0) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact le_trans (by decide) (Finset.card_le_card hsub)
      omega
    · have hc0 : 1 ≤ ((C 0).image (fun x ↦ x 0)).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨x01, hj1, rfl⟩⟩
      have hc1 : 1 ≤ ((C 1).image (fun x ↦ x 1)).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr ⟨x10, hj2, rfl⟩⟩
      omega
    · have hc0 : 1 ≤ ((C 0).image (fun x ↦ x 0)).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨x10, hj2, rfl⟩⟩
      have hc1 : 1 ≤ ((C 1).image (fun x ↦ x 1)).card :=
        Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨x01, hj1, rfl⟩⟩
      omega
    · have h1_mem : (1 : Fin 2) ∈ (C 1).image (fun x ↦ x 1) :=
        Finset.mem_image.mpr ⟨x01, hj1, rfl⟩
      have h0_mem : (0 : Fin 2) ∈ (C 1).image (fun x ↦ x 1) :=
        Finset.mem_image.mpr ⟨x10, hj2, rfl⟩
      have hcard1 : 2 ≤ ((C 1).image (fun x ↦ x 1)).card := by
        have hsub : ({0, 1} : Finset (Fin 2)) ⊆ (C 1).image (fun x ↦ x 1) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        exact le_trans (by decide) (Finset.card_le_card hsub)
      omega
  have hrank_le : tensorSliceRank T ≤ 2 := by
    rw [tensorSliceRank_le_iff, hasTensorSliceRankLe_def]
    let S₀ : (Fin 2 → Fin 2) → ℚ := fun x ↦
      (if x 0 = 0 then 1 else 0) * (if x 1 = 1 then 1 else 0)
    let S₁ : (Fin 2 → Fin 2) → ℚ := fun x ↦
      (if x 0 = 1 then 1 else 0) * (if x 1 = 0 then 1 else 0)
    refine ⟨2, le_rfl, ![S₀, S₁], fun m ↦ ?_, fun x ↦ ?_⟩
    · fin_cases m
      · exact ⟨0, (fun a ↦ if a = 0 then 1 else 0),
          (fun u ↦ if u ⟨1, by decide⟩ = 1 then 1 else 0), fun _ ↦ rfl⟩
      · exact ⟨0, (fun a ↦ if a = 1 then 1 else 0),
          (fun u ↦ if u ⟨1, by decide⟩ = 0 then 1 else 0), fun _ ↦ rfl⟩
    · have hx0 : x 0 = 0 ∨ x 0 = 1 := by omega
      have hx1 : x 1 = 0 ∨ x 1 = 1 := by omega
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;>
        simp [T, S₀, S₁, Fin.sum_univ_two, h0, h1]
  have hsInf_le : sInf {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card} ≤ tensorSliceRank T :=
    sInf_cover_maxTensorSupport_le_tensorSliceRank T
  have hle_sInf : 2 ≤ sInf {n : ℕ | ∃ C : Fin 2 → Finset (Fin 2 → Fin 2),
      Finset.univ.biUnion C = maxTensorSupport T ∧
      n = ∑ j : Fin 2, ((C j).image (fun x ↦ x j)).card} :=
    le_csInf (coverMaxTensorSupportCardSet_nonempty T) hge_two
  omega

end DiagonalAndWitnesses

end
