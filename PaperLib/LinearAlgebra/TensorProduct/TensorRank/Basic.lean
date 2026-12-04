module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
import PaperLib.LinearAlgebra.TensorProduct.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite-Support Tensors, Coordinate Restrictions, Slice Rank, Partition Rank, and CP Rank

Foundational library for finitely supported $d$-tensors $T : (\mathrm{Fin}\ d \to \mathbb{N})
\to_0 F$ over a field $F$ (modeling $(F^\infty)^{\otimes d}$), coordinate restrictions
$T|_{I_1 \times \cdots \times I_d}$, mode slices, multilinear evaluation, slice rank (Tao),
partition rank (Naslund), Tao's diagonal tensor slice-rank theorem, and canonical polyadic (CP)
tensor rank with its identity-plus-all-ones Lipschitz non-example.

## Main declarations

- `PaperLib.TensorRank.FinTensor`, `PaperLib.TensorRank.restrict`,
  `PaperLib.TensorRank.restrict_def`, `PaperLib.TensorRank.restrict_apply`,
  `PaperLib.TensorRank.restrict_zero`, `PaperLib.TensorRank.restrict_add`,
  `PaperLib.TensorRank.restrict_neg`, `PaperLib.TensorRank.restrict_smul`,
  `PaperLib.TensorRank.restrict_restrict`, `PaperLib.TensorRank.restrict_univ`,
  `PaperLib.TensorRank.slice`, `PaperLib.TensorRank.slice_def`,
  `PaperLib.TensorRank.restrict_lipschitz_of_subadd_of_slice_le_one`
- `PaperLib.TensorRank.ofBox`, `PaperLib.TensorRank.ofBox_def`, `PaperLib.TensorRank.toBox`,
  `PaperLib.TensorRank.toBox_def`, `PaperLib.TensorRank.boxBound`, `PaperLib.TensorRank.eval`,
  `PaperLib.TensorRank.eval_def`
- `PaperLib.TensorRank.IsSliceRankOne`, `PaperLib.TensorRank.sliceRank`,
  `PaperLib.TensorRank.sliceRank_zero`, `PaperLib.TensorRank.sliceRank_add_le`,
  `PaperLib.TensorRank.sliceRank_restrict_le`, `PaperLib.TensorRank.sliceRank_slice_le_one`,
  `PaperLib.TensorRank.sliceRank_restrict_lipschitz`
- `PaperLib.TensorRank.IsPartitionRankOne`, `PaperLib.TensorRank.partitionRank`,
  `PaperLib.TensorRank.partitionRank_zero`, `PaperLib.TensorRank.partitionRank_add_le`,
  `PaperLib.TensorRank.partitionRank_restrict_le`,
  `PaperLib.TensorRank.partitionRank_slice_le_one`,
  `PaperLib.TensorRank.partitionRank_le_sliceRank`,
  `PaperLib.TensorRank.partitionRank_restrict_lipschitz`
- `PaperLib.TensorRank.diagFinTensor`, `PaperLib.TensorRank.card_le_sliceRank_of_diag`,
  `PaperLib.TensorRank.sliceRank_diagFinTensor`
- `PaperLib.TensorRank.IsCPRankOne`, `PaperLib.TensorRank.cpTensorRank`,
  `PaperLib.TensorRank.cpTensorRank_zero`, `PaperLib.TensorRank.cpTensorRank_add_le`,
  `PaperLib.TensorRank.cpTensorRank_restrict_le`,
  `PaperLib.TensorRank.sliceRank_le_cpTensorRank`, `PaperLib.TensorRank.idAllOnesTensor`,
  `PaperLib.TensorRank.cpTensorRank_idAllOnesTensor_ge`,
  `PaperLib.TensorRank.cpTensorRank_idAllOnesTensor_drop_first_le_one`
-/

public section
noncomputable section

namespace PaperLib.TensorRank

/-! ### Helper for Finite Sums of `Finsupp`s and Matrix Rank Sub-additivity -/

section Helpers

private lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma matrix_rank_sum_vecMulVec_le {m n : Type*} [Fintype n] {F : Type*}
    [Field F] {r : ℕ} (u : Fin r → m → F) (v : Fin r → n → F) :
    (∑ i : Fin r, Matrix.vecMulVec (u i) (v i)).rank ≤ r := by
  simpa using Matrix.rank_sum_smul_vecMulVec_le (K := F) (fun _ : Fin r ↦ (1 : F)) u v

end Helpers

/-! ### Finite-Support $d$-Tensors and Coordinate Restrictions -/

section FinTensorBasic

/-- A finitely supported $d$-tensor over $R$, modeling the space $(R^\infty)^{\otimes d}$ of
$d$-dimensional arrays indexed by $\mathbb{N}^d$ with finitely many nonzero entries. -/
abbrev FinTensor (d : ℕ) (R : Type*) [Zero R] := (Fin d → ℕ) →₀ R

variable {d : ℕ} {R : Type*}

/-- Coordinate restriction $T|_{I_1 \times \cdots \times I_d}$ of a finite-support $d$-tensor
$T \in (R^\infty)^{\otimes d}$ to subsets $I_i \subseteq \mathbb{N}$: entries outside
$\prod_{i} I_i$ are zeroed out. -/
def restrict [Zero R] (T : FinTensor d R) (I : Fin d → Set ℕ) : FinTensor d R :=
  by classical exact T.filter (fun p ↦ ∀ i, p i ∈ I i)

/-- Definitional unfolding of `PaperLib.TensorRank.restrict`. -/
lemma restrict_def [Zero R] (T : FinTensor d R) (I : Fin d → Set ℕ) :
    restrict T I = by classical exact T.filter (fun p ↦ ∀ i, p i ∈ I i) := by rfl

@[simp, grind =] lemma restrict_apply [Zero R] (T : FinTensor d R) (I : Fin d → Set ℕ)
    (p : Fin d → ℕ) [Decidable (∀ i, p i ∈ I i)] :
    restrict T I p = if ∀ i, p i ∈ I i then T p else 0 := by
  classical
  rw [restrict_def, Finsupp.filter_apply]
  by_cases h : ∀ i, p i ∈ I i <;> simp [h]

@[simp, grind =] lemma restrict_zero [Zero R] (I : Fin d → Set ℕ) :
    restrict (0 : FinTensor d R) I = 0 := by
  classical
  ext p
  rw [restrict_apply]
  simp

@[simp] lemma restrict_univ [Zero R] (T : FinTensor d R) :
    restrict T (fun _ ↦ Set.univ) = T := by
  classical
  ext p
  simp

lemma restrict_add [AddZeroClass R] (T S : FinTensor d R) (I : Fin d → Set ℕ) :
    restrict (T + S) I = restrict T I + restrict S I := by
  classical
  ext p
  by_cases h : ∀ i, p i ∈ I i <;> simp [h]

lemma restrict_neg [AddGroup R] (T : FinTensor d R) (I : Fin d → Set ℕ) :
    restrict (-T) I = -restrict T I := by
  classical
  ext p
  by_cases h : ∀ i, p i ∈ I i <;> simp [h]

lemma restrict_sub [AddGroup R] (T S : FinTensor d R) (I : Fin d → Set ℕ) :
    restrict (T - S) I = restrict T I - restrict S I := by
  classical
  ext p
  by_cases h : ∀ i, p i ∈ I i <;> simp [h]

lemma restrict_smul [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (c : R) (T : FinTensor d M) (I : Fin d → Set ℕ) :
    restrict (c • T) I = c • restrict T I := by
  classical
  ext p
  by_cases h : ∀ i, p i ∈ I i <;> simp [h]

lemma restrict_restrict [Zero R] (T : FinTensor d R) (I J : Fin d → Set ℕ) :
    restrict (restrict T I) J = restrict T (fun i ↦ I i ∩ J i) := by
  classical
  ext p
  rw [restrict_apply, restrict_apply, restrict_apply]
  split_ifs with hJ hI hIJ hIJ hIJ
  · rfl
  · exact absurd (fun i ↦ ⟨hI i, hJ i⟩) hIJ
  · exact absurd (fun i ↦ (hIJ i).1) hI
  · rfl
  · exact absurd (fun i ↦ (hIJ i).2) hJ
  · rfl

/-- Restriction to the $u$-th slice in mode $i$: restricts mode $i$ to $\{u\}$ and keeps all
other modes unrestricted. -/
def slice [Zero R] (T : FinTensor d R) (i : Fin d) (u : ℕ) : FinTensor d R :=
  restrict T (Function.update (fun _ ↦ Set.univ) i {u})

/-- Definitional unfolding of `PaperLib.TensorRank.slice`. -/
lemma slice_def [Zero R] (T : FinTensor d R) (i : Fin d) (u : ℕ) :
    slice T i u = restrict T (Function.update (fun _ ↦ Set.univ) i {u}) := by rfl

@[simp, grind =] lemma slice_apply [Zero R] (T : FinTensor d R) (i : Fin d) (u : ℕ)
    (p : Fin d → ℕ) :
    slice T i u p = if p i = u then T p else 0 := by
  classical
  rw [slice_def, restrict_apply]
  have hIff : (∀ j, p j ∈ Function.update (fun _ ↦ (Set.univ : Set ℕ)) i {u} j) ↔ p i = u := by
    constructor
    · intro h; simpa using h i
    · intro h j
      by_cases hji : j = i
      · subst hji; simpa using h
      · simp [Function.update_of_ne hji]
  simp [hIff]

lemma restrict_insert_mode [AddCommMonoid R] (T : FinTensor d R) (I : Fin d → Set ℕ)
    (i : Fin d) (u : ℕ) (hu : u ∉ I i) :
    restrict T (Function.update I i (insert u (I i))) =
      restrict T I + slice (restrict T (Function.update I i Set.univ)) i u := by
  classical
  ext p
  rw [Finsupp.add_apply, restrict_apply, restrict_apply, slice_apply, restrict_apply]
  by_cases hOther : ∀ j ≠ i, p j ∈ I j
  · by_cases hpi : p i = u
    · have h1 : ∀ j, p j ∈ Function.update I i (insert u (I i)) j := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [hpi]
        · rw [Function.update_of_ne hji]; exact hOther j hji
      have h2 : ¬ ∀ j, p j ∈ I j := fun h ↦ hu (hpi ▸ h i)
      have h3 : ∀ j, p j ∈ Function.update I i Set.univ j := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact hOther j hji
      simp [h1, h2, h3, hpi]
    · have h1 : (∀ j, p j ∈ Function.update I i (insert u (I i)) j) ↔ p i ∈ I i := by
        constructor
        · intro h
          have hi := h i
          simp only [Function.update_self, Set.mem_insert_iff] at hi
          exact hi.resolve_left hpi
        · intro hi j
          by_cases hji : j = i
          · subst hji; simp [hi]
          · rw [Function.update_of_ne hji]; exact hOther j hji
      have h2 : (∀ j, p j ∈ I j) ↔ p i ∈ I i := by
        constructor
        · intro h; exact h i
        · intro hi j
          by_cases hji : j = i
          · subst hji; exact hi
          · exact hOther j hji
      by_cases hMem : p i ∈ I i
      · simp only [h1.mpr hMem, h2.mpr hMem, hpi, ↓reduceIte, add_zero]
      · simp only [mt h1.mp hMem, mt h2.mp hMem, hpi, ↓reduceIte, add_zero]
  · push Not at hOther
    obtain ⟨j₀, hj₀ne, hj₀not⟩ := hOther
    have h1 : ¬ ∀ j, p j ∈ Function.update I i (insert u (I i)) j := fun h ↦ by
      have hj := h j₀; rw [Function.update_of_ne hj₀ne] at hj; exact hj₀not hj
    have h2 : ¬ ∀ j, p j ∈ I j := fun h ↦ hj₀not (h j₀)
    have h3 : ¬ ∀ j, p j ∈ Function.update I i Set.univ j := fun h ↦ by
      have hj := h j₀; rw [Function.update_of_ne hj₀ne] at hj; exact hj₀not hj
    simp [h1, h2, h3]

/-- General slice-induction principle: if a function $r : (R^\infty)^{\otimes d} \to \mathbb{R}$ is
sub-additive and assigns rank at most $1$ to every mode slice, then $r$ satisfies the restriction
Lipschitz property for all finite sets $I_i \subseteq J_i$. -/
theorem restrict_lipschitz_of_subadd_of_slice_le_one [AddCommMonoid R]
    (rk : FinTensor d R → ℝ)
    (hAdd : ∀ T S, rk (T + S) ≤ rk T + rk S)
    (hSlice : ∀ T i u, rk (slice T i u) ≤ 1)
    (T : FinTensor d R) (I J : Fin d → Finset ℕ) (hIJ : ∀ i, I i ⊆ J i) :
    rk (restrict T (fun i ↦ (J i : Set ℕ))) ≤
      rk (restrict T (fun i ↦ (I i : Set ℕ))) + ∑ i : Fin d, ((J i \ I i).card : ℝ) := by
  classical
  have hStep : ∀ (m : ℕ) (I' J' : Fin d → Finset ℕ),
      (∀ i, I' i ⊆ J' i) → (∑ i : Fin d, (J' i \ I' i).card = m) →
      rk (restrict T (fun i ↦ (J' i : Set ℕ))) ≤
        rk (restrict T (fun i ↦ (I' i : Set ℕ))) + (m : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro I' J' hSub hCard
      have hEq : I' = J' := funext fun i ↦ by
        have hZero : (J' i \ I' i).card = 0 := by
          have hLe : (J' i \ I' i).card ≤ ∑ j : Fin d, (J' j \ I' j).card :=
            Finset.single_le_sum (f := fun j : Fin d ↦ (J' j \ I' j).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hEmp : J' i \ I' i = ∅ := Finset.card_eq_zero.mp hZero
        exact Finset.Subset.antisymm (hSub i) (Finset.sdiff_eq_empty_iff_subset.mp hEmp)
      subst hEq
      simp
    | succ k ih =>
      intro I' J' hSub hCard
      have hEx : ∃ i : Fin d, (J' i \ I' i).Nonempty := by
        by_contra hNone
        push Not at hNone
        have hZero : ∑ i : Fin d, (J' i \ I' i).card = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hNone i]
        omega
      obtain ⟨i₀, u, hu⟩ := hEx
      rw [Finset.mem_sdiff] at hu
      let I'' : Fin d → Finset ℕ := Function.update I' i₀ (insert u (I' i₀))
      have hSub' : ∀ i, I'' i ⊆ J' i := fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp only [I'', Function.update_self]; exact Finset.insert_subset hu.1 (hSub i)
        · simp only [I'', Function.update_of_ne h]; exact hSub i
      have hCard' : ∑ i : Fin d, (J' i \ I'' i).card = k := by
        have hPoint : ∀ i : Fin d, (J' i \ I'' i).card =
            if i = i₀ then (J' i₀ \ I' i₀).card - 1 else (J' i \ I' i).card := fun i ↦ by
          by_cases h : i = i₀
          · subst h
            simp only [I'', Function.update_self, ↓reduceIte]
            have hSdiff : J' i \ insert u (I' i) = (J' i \ I' i).erase u := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
              tauto
            rw [hSdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu)]
          · simp only [I'', Function.update_of_ne h, h, ↓reduceIte]
        have hPos : 0 < (J' i₀ \ I' i₀).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr hu⟩
        have hSumEq : ∑ i : Fin d, (J' i \ I'' i).card + 1 =
            ∑ i : Fin d, (J' i \ I' i).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (fun i ↦ (J' i \ I' i).card) (Finset.mem_univ i₀)]
          have hRest : ∑ i ∈ Finset.univ.erase i₀, (J' i \ I'' i).card =
              ∑ i ∈ Finset.univ.erase i₀, (J' i \ I' i).card :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [hPoint i, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hi).1)]
          rw [hPoint i₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hRest]
          omega
        omega
      have hIH := ih I'' J' hSub' hCard'
      have hUpdSet : (fun i ↦ (I'' i : Set ℕ)) =
          Function.update (fun i ↦ (I' i : Set ℕ)) i₀ (insert u (I' i₀ : Set ℕ)) := by
        ext i x
        by_cases h : i = i₀
        · subst h; simp [I'']
        · simp [I'', Function.update_of_ne h]
      have hDecomp : restrict T (fun i ↦ (I'' i : Set ℕ)) =
          restrict T (fun i ↦ (I' i : Set ℕ)) +
            slice (restrict T (Function.update (fun i ↦ (I' i : Set ℕ)) i₀ Set.univ)) i₀ u := by
        rw [hUpdSet]
        exact restrict_insert_mode T (fun i ↦ (I' i : Set ℕ)) i₀ u (by simpa using hu.2)
      have hOne : rk (restrict T (fun i ↦ (I'' i : Set ℕ))) ≤
          rk (restrict T (fun i ↦ (I' i : Set ℕ))) + 1 := by
        rw [hDecomp]
        exact (hAdd _ _).trans (add_le_add_right (hSlice _ i₀ u) _)
      push_cast at hIH ⊢
      linarith
  have hRes := hStep (∑ i : Fin d, (J i \ I i).card) I J hIJ rfl
  simpa [Nat.cast_sum] using hRes

/-- Embedding a box-indexed tensor $T : (\prod_{i : \mathrm{Fin}\ d} \mathrm{Fin}\ (n_i)) \to R$
into the finite-support tensor space `PaperLib.TensorRank.FinTensor d R`. -/
def ofBox [Zero R] {n : Fin d → ℕ} (T : (∀ i, Fin (n i)) → R) : FinTensor d R :=
  by classical
    exact Finsupp.onFinset
      (Fintype.piFinset fun i ↦ Finset.range (n i))
      (fun p ↦ if h : ∀ i, p i < n i then T (fun i ↦ ⟨p i, h i⟩) else 0)
      (fun p hp ↦ by
        by_contra hNot
        apply hp
        have hNotLt : ¬ ∀ i, p i < n i := fun h ↦
          hNot (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (h i))
        simp [hNotLt])

/-- Definitional unfolding of `PaperLib.TensorRank.ofBox`. -/
lemma ofBox_def [Zero R] {n : Fin d → ℕ} (T : (∀ i, Fin (n i)) → R) (p : Fin d → ℕ) :
    ofBox T p = if h : ∀ i, p i < n i then T (fun i ↦ ⟨p i, h i⟩) else 0 := by
  classical
  simp [ofBox]

@[simp] lemma ofBox_apply_coe [Zero R] {n : Fin d → ℕ}
    (T : (∀ i, Fin (n i)) → R) (x : ∀ i, Fin (n i)) :
    ofBox T (fun i ↦ (x i : ℕ)) = T x := by
  rw [ofBox_def]
  have h : ∀ i, (x i : ℕ) < n i := fun i ↦ (x i).2
  simp [h]

/-- Reading off the box restriction $T|_{\prod_i \mathrm{Fin}(n_i)}$ of a finite-support tensor. -/
def toBox [Zero R] (n : Fin d → ℕ) (T : FinTensor d R) : (∀ i, Fin (n i)) → R :=
  fun x ↦ T (fun i ↦ (x i : ℕ))

/-- Definitional unfolding of `PaperLib.TensorRank.toBox`. -/
lemma toBox_def [Zero R] (n : Fin d → ℕ) (T : FinTensor d R) (x : ∀ i, Fin (n i)) :
    toBox n T x = T (fun i ↦ (x i : ℕ)) := by rfl

@[simp] lemma toBox_ofBox [Zero R] {n : Fin d → ℕ} (T : (∀ i, Fin (n i)) → R) :
    toBox n (ofBox T) = T := by
  ext x; simp [toBox_def]

/-- Bounding box of a finite-support $d$-tensor: returns $N_i$ strictly greater than every index
appearing in mode $i$ of `T.support`. -/
def boxBound [Zero R] (T : FinTensor d R) (i : Fin d) : ℕ :=
  (T.support.image (fun p ↦ p i)).sup id + 1

/-- Every point in the support of $T$ lies strictly inside `boxBound T`. -/
lemma lt_boxBound_of_mem_support [Zero R] {T : FinTensor d R} {p : Fin d → ℕ}
    (hp : p ∈ T.support) (i : Fin d) : p i < boxBound T i := by
  have hMem : p i ∈ T.support.image (fun q ↦ q i) := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hLe : p i ≤ (T.support.image (fun q ↦ q i)).sup id := Finset.le_sup (f := id) hMem
  unfold boxBound
  omega

/-- Multilinear evaluation of a finite-support $d$-tensor $T$ on vectors $x_i : \mathbb{N} \to R$:
$\sum_{p \in \mathrm{supp}(T)} T(p) \prod_{i=1}^d x_i(p_i)$. -/
def eval [CommSemiring R] (T : FinTensor d R) (x : Fin d → ℕ → R) : R :=
  ∑ p ∈ T.support, T p * ∏ i : Fin d, x i (p i)

/-- Definitional unfolding of `PaperLib.TensorRank.eval`. -/
lemma eval_def [CommSemiring R] (T : FinTensor d R) (x : Fin d → ℕ → R) :
    eval T x = ∑ p ∈ T.support, T p * ∏ i : Fin d, x i (p i) := by rfl

lemma eval_eq_sum_of_support_subset [CommSemiring R] (T : FinTensor d R) (x : Fin d → ℕ → R)
    (S : Finset (Fin d → ℕ)) (hS : T.support ⊆ S) :
    eval T x = ∑ p ∈ S, T p * ∏ i : Fin d, x i (p i) := by
  rw [eval_def]
  exact Finset.sum_subset hS fun p _ hp ↦ by
    simp [Finsupp.notMem_support_iff.mp hp]

@[simp, grind =] lemma eval_zero [CommSemiring R] (x : Fin d → ℕ → R) :
    eval (0 : FinTensor d R) x = 0 := by
  simp [eval_def]

lemma eval_add [CommSemiring R] (T S : FinTensor d R) (x : Fin d → ℕ → R) :
    eval (T + S) x = eval T x + eval S x := by
  classical
  let U := T.support ∪ S.support
  have hTS : (T + S).support ⊆ U := Finsupp.support_add
  rw [eval_eq_sum_of_support_subset (T + S) x U hTS,
    eval_eq_sum_of_support_subset T x U Finset.subset_union_left,
    eval_eq_sum_of_support_subset S x U Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.add_apply, add_mul]

end FinTensorBasic

/-! ### Slice Rank (Tao) -/

section SliceRank

variable {d : ℕ} {R : Type*}

/-- A finite-support $d$-tensor $T$ is a slice-rank-at-most-$1$ factor if there exist a mode
$i \in \mathrm{Fin}\ d$, a univariate factor $u : \mathbb{N} \to R$, and a complementary factor
$v : (\mathrm{Fin}\ d \to \mathbb{N}) \to R$ independent of coordinate $i$ such that
$T(p) = u(p_i) \cdot v(p)$ for all $p$. -/
def IsSliceRankOne [CommSemiring R] (T : FinTensor d R) : Prop :=
  ∃ (i : Fin d) (u : ℕ → R) (v : (Fin d → ℕ) → R),
    (∀ p q, (∀ j ≠ i, p j = q j) → v p = v q) ∧ ∀ p, T p = u (p i) * v p

/-- Definitional unfolding of `PaperLib.TensorRank.IsSliceRankOne`. -/
lemma isSliceRankOne_def [CommSemiring R] (T : FinTensor d R) :
    IsSliceRankOne T ↔ ∃ (i : Fin d) (u : ℕ → R) (v : (Fin d → ℕ) → R),
      (∀ p q, (∀ j ≠ i, p j = q j) → v p = v q) ∧ ∀ p, T p = u (p i) * v p := by rfl

/-- Every mode slice `slice T i u` satisfies `IsSliceRankOne`. -/
lemma isSliceRankOne_slice [CommSemiring R] (T : FinTensor d R) (i : Fin d) (u : ℕ) :
    IsSliceRankOne (slice T i u) := by
  classical
  refine ⟨i, fun a ↦ if a = u then 1 else 0, fun p ↦ T (Function.update p i u), ?_, ?_⟩
  · intro p q hpq
    have hEq : Function.update p i u = Function.update q i u := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji, hpq j hji]
    exact congrArg T hEq
  · intro p
    rw [slice_apply]
    by_cases h : p i = u
    · simp only [h, ↓reduceIte, one_mul]
      rw [Function.update_eq_self_iff.mpr h.symm]
    · simp only [h, ↓reduceIte, zero_mul]

/-- Restriction preserves `IsSliceRankOne`. -/
lemma IsSliceRankOne.restrict [CommSemiring R] {T : FinTensor d R} (hT : IsSliceRankOne T)
    (I : Fin d → Set ℕ) : IsSliceRankOne (restrict T I) := by
  classical
  obtain ⟨i, u, v, hv, hEq⟩ := hT
  refine ⟨i, fun a ↦ if a ∈ I i then u a else 0,
    fun p ↦ if ∀ j ≠ i, p j ∈ I j then v p else 0, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have hIff : (∀ j ≠ i, p j ∈ I j) ↔ (∀ j ≠ i, q j ∈ I j) := by
      constructor <;> intro h j hj
      · rw [← hpq j hj]; exact h j hj
      · rw [hpq j hj]; exact h j hj
    split_ifs with h1 h2 h2
    · exact hv p q hpq
    · exact absurd (hIff.mp h1) h2
    · exact absurd (hIff.mpr h2) h1
    · rfl
  · intro p
    dsimp only
    rw [restrict_apply, hEq p]
    by_cases hAll : ∀ j, p j ∈ I j
    · simp [hAll]
    · by_cases hi : p i ∈ I i
      · have hno : ¬ ∀ j ≠ i, p j ∈ I j := fun ho ↦ hAll fun j ↦ by
          by_cases hji : j = i
          · exact hji ▸ hi
          · exact ho j hji
        simp [hAll, hi, hno]
      · simp [hAll, hi]

/-- Predicate that a finite-support tensor admits a decomposition as a sum of $r$ slice-rank-one
tensors. -/
def HasSliceRankDecomp [CommSemiring R] (T : FinTensor d R) (r : ℕ) : Prop :=
  ∃ f : Fin r → FinTensor d R, (∀ k, IsSliceRankOne (f k)) ∧ T = ∑ k : Fin r, f k

/-- Every finite-support $d$-tensor with $d \ge 1$ has a finite slice-rank decomposition (summing
over its support in mode $0$). -/
lemma exists_hasSliceRankDecomp [CommSemiring R] (hd : 0 < d) (T : FinTensor d R) :
    ∃ r : ℕ, HasSliceRankDecomp T r := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let S : Finset ℕ := T.support.image (fun p ↦ p i₀)
  refine ⟨S.card, fun k ↦ slice T i₀ (S.equivFin.symm k),
    fun k ↦ isSliceRankOne_slice T i₀ _, ?_⟩
  ext p
  rw [finsupp_sum_apply]
  have hSum : ∑ k : Fin S.card, slice T i₀ (S.equivFin.symm k) p =
      ∑ u ∈ S, slice T i₀ u p := by
    refine (Fintype.sum_equiv S.equivFin.symm _
      (fun u : S ↦ slice T i₀ u.1 p) (fun _ ↦ rfl)).trans ?_
    exact Finset.sum_coe_sort S (fun u ↦ slice T i₀ u p)
  rw [hSum]
  by_cases hp : p ∈ T.support
  · have hMem : p i₀ ∈ S := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [Finset.sum_eq_single (p i₀)]
    · simp
    · intro u _ hne; simp [hne.symm]
    · intro hAbs; exact absurd hMem hAbs
  · have hZero : T p = 0 := Finsupp.notMem_support_iff.mp hp
    rw [hZero]
    symm
    exact Finset.sum_eq_zero fun u _ ↦ by simp [hZero]

/-- Tao's slice rank $\mathrm{srank}(T) \in \mathbb{N}$ of a finite-support $d$-tensor $T$
(for $d \ge 1$). -/
def sliceRank [CommSemiring R] (T : FinTensor d R) : ℕ :=
  by classical
    exact if h : ∃ r, HasSliceRankDecomp T r then Nat.find h else 0

/-- Definitional unfolding of `PaperLib.TensorRank.sliceRank`. -/
lemma sliceRank_def [CommSemiring R] (T : FinTensor d R) :
    sliceRank T = by classical exact if h : ∃ r, HasSliceRankDecomp T r then Nat.find h else 0 := by
  rfl

lemma sliceRank_le_of_decomp [CommSemiring R] {T : FinTensor d R} {r : ℕ}
    (h : HasSliceRankDecomp T r) : sliceRank T ≤ r := by
  classical
  rw [sliceRank_def]
  split_ifs with hEx
  · exact Nat.find_min' hEx h
  · exact absurd ⟨r, h⟩ hEx

lemma hasSliceRankDecomp_sliceRank [CommSemiring R] (hd : 0 < d) (T : FinTensor d R) :
    HasSliceRankDecomp T (sliceRank T) := by
  classical
  have hEx := exists_hasSliceRankDecomp hd T
  have hEq : sliceRank T = Nat.find hEx := by
    rw [sliceRank_def]; split_ifs; rfl
  rw [hEq]
  exact Nat.find_spec hEx

@[simp, grind =] lemma sliceRank_zero [CommSemiring R] :
    sliceRank (0 : FinTensor d R) = 0 := by
  have h : HasSliceRankDecomp (0 : FinTensor d R) 0 :=
    ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
  exact Nat.eq_zero_of_le_zero (sliceRank_le_of_decomp h)

/-- Slice rank is sub-additive for all $d \ge 1$. -/
theorem sliceRank_add_le [CommSemiring R] (hd : 0 < d) (T S : FinTensor d R) :
    sliceRank (T + S) ≤ sliceRank T + sliceRank S := by
  obtain ⟨fT, hfT, hTEq⟩ := hasSliceRankDecomp_sliceRank hd T
  obtain ⟨fS, hfS, hSEq⟩ := hasSliceRankDecomp_sliceRank hd S
  refine sliceRank_le_of_decomp ⟨Fin.append fT fS, fun k ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simpa [Fin.append_left] using hfT a
    · simpa [Fin.append_right] using hfS b
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) hTEq hSEq

/-- Slice rank is monotone under coordinate restrictions for all $d \ge 1$. -/
theorem sliceRank_restrict_le [CommSemiring R] (hd : 0 < d) (T : FinTensor d R)
    (I : Fin d → Set ℕ) :
    sliceRank (restrict T I) ≤ sliceRank T := by
  obtain ⟨f, hf, hEq⟩ := hasSliceRankDecomp_sliceRank hd T
  refine sliceRank_le_of_decomp ⟨fun k ↦ restrict (f k) I, fun k ↦ (hf k).restrict I, ?_⟩
  classical
  ext p
  rw [restrict_apply, finsupp_sum_apply]
  have hTp : T p = ∑ k : Fin (sliceRank T), f k p := by
    conv_lhs => rw [hEq]
    exact finsupp_sum_apply _ _ _
  rw [hTp]
  by_cases h : ∀ i, p i ∈ I i
  · simp [h]
  · simp [h]

/-- Every mode slice has slice rank at most $1$. -/
theorem sliceRank_slice_le_one [CommSemiring R] (T : FinTensor d R) (i : Fin d) (u : ℕ) :
    sliceRank (slice T i u) ≤ 1 := by
  refine sliceRank_le_of_decomp ⟨fun _ ↦ slice T i u, fun _ ↦ isSliceRankOne_slice T i u, ?_⟩
  simp

/-- Restriction Lipschitz property for slice rank ($d \ge 1$). -/
theorem sliceRank_restrict_lipschitz [CommSemiring R] (hd : 0 < d) (T : FinTensor d R)
    (I J : Fin d → Finset ℕ) (hIJ : ∀ i, I i ⊆ J i) :
    (sliceRank (restrict T (fun i ↦ (J i : Set ℕ))) : ℝ) ≤
      (sliceRank (restrict T (fun i ↦ (I i : Set ℕ))) : ℝ) +
        ∑ i : Fin d, ((J i \ I i).card : ℝ) :=
  restrict_lipschitz_of_subadd_of_slice_le_one (fun X ↦ (sliceRank X : ℝ))
    (fun X Y ↦ by exact_mod_cast sliceRank_add_le hd X Y)
    (fun X i u ↦ by exact_mod_cast sliceRank_slice_le_one X i u) T I J hIJ

end SliceRank

/-! ### Partition Rank (Naslund) -/

section PartitionRank

variable {d : ℕ} {R : Type*}

/-- A finite-support $d$-tensor $T$ is a partition-rank-at-most-$1$ factor if there exists a
nonempty strict subset $A \subsetneq \mathrm{Fin}\ d$ and factors $u, v : (\mathrm{Fin}\ d \to
\mathbb{N}) \to R$ depending only on $A$ and $A^c$ respectively such that $T(p) = u(p) v(p)$. -/
def IsPartitionRankOne [CommSemiring R] (T : FinTensor d R) : Prop :=
  ∃ (A : Finset (Fin d)) (u v : (Fin d → ℕ) → R),
    A.Nonempty ∧ A ≠ Finset.univ ∧
    (∀ p q, (∀ j ∈ A, p j = q j) → u p = u q) ∧
    (∀ p q, (∀ j ∉ A, p j = q j) → v p = v q) ∧
    ∀ p, T p = u p * v p

/-- Definitional unfolding of `PaperLib.TensorRank.IsPartitionRankOne`. -/
lemma isPartitionRankOne_def [CommSemiring R] (T : FinTensor d R) :
    IsPartitionRankOne T ↔ ∃ (A : Finset (Fin d)) (u v : (Fin d → ℕ) → R),
      A.Nonempty ∧ A ≠ Finset.univ ∧
      (∀ p q, (∀ j ∈ A, p j = q j) → u p = u q) ∧
      (∀ p q, (∀ j ∉ A, p j = q j) → v p = v q) ∧
      ∀ p, T p = u p * v p := by rfl

/-- For $d \ge 2$, every slice-rank-one tensor is partition-rank-one (taking $A = \{i\}$). -/
lemma IsSliceRankOne.isPartitionRankOne [CommSemiring R] (hd : 2 ≤ d) {T : FinTensor d R}
    (hT : IsSliceRankOne T) : IsPartitionRankOne T := by
  obtain ⟨i, u, v, hv, hEq⟩ := hT
  refine ⟨{i}, fun p ↦ u (p i), v, Finset.singleton_nonempty i, ?_, ?_, ?_, hEq⟩
  · intro hUniv
    have hCard : ({i} : Finset (Fin d)).card = (Finset.univ : Finset (Fin d)).card :=
      congrArg Finset.card hUniv
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hCard
    omega
  · intro p q hpq; exact congrArg u (hpq i (Finset.mem_singleton_self i))
  · intro p q hpq; exact hv p q fun j hj ↦ hpq j (by simpa using hj)

/-- Restriction preserves `IsPartitionRankOne`. -/
lemma IsPartitionRankOne.restrict [CommSemiring R] {T : FinTensor d R}
    (hT : IsPartitionRankOne T) (I : Fin d → Set ℕ) : IsPartitionRankOne (restrict T I) := by
  classical
  obtain ⟨A, u, v, hAne, hAnu, hu, hv, hEq⟩ := hT
  refine ⟨A, fun p ↦ if ∀ j ∈ A, p j ∈ I j then u p else 0,
    fun p ↦ if ∀ j ∉ A, p j ∈ I j then v p else 0, hAne, hAnu, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have hIff : (∀ j ∈ A, p j ∈ I j) ↔ (∀ j ∈ A, q j ∈ I j) := by
      constructor <;> intro h j hj
      · rw [← hpq j hj]; exact h j hj
      · rw [hpq j hj]; exact h j hj
    split_ifs with h1 h2 h2
    · exact hu p q hpq
    · exact absurd (hIff.mp h1) h2
    · exact absurd (hIff.mpr h2) h1
    · rfl
  · intro p q hpq
    dsimp only
    have hIff : (∀ j ∉ A, p j ∈ I j) ↔ (∀ j ∉ A, q j ∈ I j) := by
      constructor <;> intro h j hj
      · rw [← hpq j hj]; exact h j hj
      · rw [hpq j hj]; exact h j hj
    split_ifs with h1 h2 h2
    · exact hv p q hpq
    · exact absurd (hIff.mp h1) h2
    · exact absurd (hIff.mpr h2) h1
    · rfl
  · intro p
    dsimp only
    rw [restrict_apply, hEq p]
    by_cases hAll : ∀ j, p j ∈ I j
    · simp [hAll]
    · by_cases hA : ∀ j ∈ A, p j ∈ I j
      · have hAc : ¬ ∀ j ∉ A, p j ∈ I j := fun hAc ↦ hAll fun j ↦ by
          by_cases hj : j ∈ A
          · exact hA j hj
          · exact hAc j hj
        simp [hAll, hAc]
      · simp [hAll, hA]

/-- Predicate that a finite-support tensor admits a decomposition as a sum of $r$
partition-rank-one tensors. -/
def HasPartitionRankDecomp [CommSemiring R] (T : FinTensor d R) (r : ℕ) : Prop :=
  ∃ f : Fin r → FinTensor d R, (∀ k, IsPartitionRankOne (f k)) ∧ T = ∑ k : Fin r, f k

lemma exists_hasPartitionRankDecomp [CommSemiring R] (hd : 2 ≤ d) (T : FinTensor d R) :
    ∃ r : ℕ, HasPartitionRankDecomp T r := by
  obtain ⟨r, f, hf, hEq⟩ := exists_hasSliceRankDecomp (by omega) T
  exact ⟨r, f, fun k ↦ (hf k).isPartitionRankOne hd, hEq⟩

/-- Naslund's partition rank $\mathrm{prank}(T) \in \mathbb{N}$ of a finite-support $d$-tensor $T$
(for $d \ge 2$). -/
def partitionRank [CommSemiring R] (T : FinTensor d R) : ℕ :=
  by classical
    exact if h : ∃ r, HasPartitionRankDecomp T r then Nat.find h else 0

/-- Definitional unfolding of `PaperLib.TensorRank.partitionRank`. -/
lemma partitionRank_def [CommSemiring R] (T : FinTensor d R) :
    partitionRank T =
      by classical exact if h : ∃ r, HasPartitionRankDecomp T r then Nat.find h else 0 := by
  rfl

lemma partitionRank_le_of_decomp [CommSemiring R] {T : FinTensor d R} {r : ℕ}
    (h : HasPartitionRankDecomp T r) : partitionRank T ≤ r := by
  classical
  rw [partitionRank_def]
  split_ifs with hEx
  · exact Nat.find_min' hEx h
  · exact absurd ⟨r, h⟩ hEx

lemma hasPartitionRankDecomp_partitionRank [CommSemiring R] (hd : 2 ≤ d) (T : FinTensor d R) :
    HasPartitionRankDecomp T (partitionRank T) := by
  classical
  have hEx := exists_hasPartitionRankDecomp hd T
  have hEq : partitionRank T = Nat.find hEx := by
    rw [partitionRank_def]; split_ifs; rfl
  rw [hEq]
  exact Nat.find_spec hEx

@[simp, grind =] lemma partitionRank_zero [CommSemiring R] :
    partitionRank (0 : FinTensor d R) = 0 := by
  have h : HasPartitionRankDecomp (0 : FinTensor d R) 0 :=
    ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
  exact Nat.eq_zero_of_le_zero (partitionRank_le_of_decomp h)

/-- Partition rank is bounded above by slice rank for all $d \ge 2$. -/
theorem partitionRank_le_sliceRank [CommSemiring R] (hd : 2 ≤ d) (T : FinTensor d R) :
    partitionRank T ≤ sliceRank T := by
  obtain ⟨f, hf, hEq⟩ := hasSliceRankDecomp_sliceRank (by omega) T
  exact partitionRank_le_of_decomp ⟨f, fun k ↦ (hf k).isPartitionRankOne hd, hEq⟩

/-- Partition rank is sub-additive for all $d \ge 2$. -/
theorem partitionRank_add_le [CommSemiring R] (hd : 2 ≤ d) (T S : FinTensor d R) :
    partitionRank (T + S) ≤ partitionRank T + partitionRank S := by
  obtain ⟨fT, hfT, hTEq⟩ := hasPartitionRankDecomp_partitionRank hd T
  obtain ⟨fS, hfS, hSEq⟩ := hasPartitionRankDecomp_partitionRank hd S
  refine partitionRank_le_of_decomp ⟨Fin.append fT fS, fun k ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simpa [Fin.append_left] using hfT a
    · simpa [Fin.append_right] using hfS b
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) hTEq hSEq

/-- Partition rank is monotone under coordinate restrictions for all $d \ge 2$. -/
theorem partitionRank_restrict_le [CommSemiring R] (hd : 2 ≤ d) (T : FinTensor d R)
    (I : Fin d → Set ℕ) :
    partitionRank (restrict T I) ≤ partitionRank T := by
  obtain ⟨f, hf, hEq⟩ := hasPartitionRankDecomp_partitionRank hd T
  refine partitionRank_le_of_decomp ⟨fun k ↦ restrict (f k) I, fun k ↦ (hf k).restrict I, ?_⟩
  classical
  ext p
  rw [restrict_apply, finsupp_sum_apply]
  have hTp : T p = ∑ k : Fin (partitionRank T), f k p := by
    conv_lhs => rw [hEq]
    exact finsupp_sum_apply _ _ _
  rw [hTp]
  by_cases h : ∀ i, p i ∈ I i
  · simp [h]
  · simp [h]

/-- Every mode slice has partition rank at most $1$ for $d \ge 2$. -/
theorem partitionRank_slice_le_one [CommSemiring R] (hd : 2 ≤ d) (T : FinTensor d R)
    (i : Fin d) (u : ℕ) :
    partitionRank (slice T i u) ≤ 1 :=
  (partitionRank_le_sliceRank hd _).trans (sliceRank_slice_le_one T i u)

/-- Restriction Lipschitz property for partition rank ($d \ge 2$). -/
theorem partitionRank_restrict_lipschitz [CommSemiring R] (hd : 2 ≤ d) (T : FinTensor d R)
    (I J : Fin d → Finset ℕ) (hIJ : ∀ i, I i ⊆ J i) :
    (partitionRank (restrict T (fun i ↦ (J i : Set ℕ))) : ℝ) ≤
      (partitionRank (restrict T (fun i ↦ (I i : Set ℕ))) : ℝ) +
        ∑ i : Fin d, ((J i \ I i).card : ℝ) :=
  restrict_lipschitz_of_subadd_of_slice_le_one (fun X ↦ (partitionRank X : ℝ))
    (fun X Y ↦ by exact_mod_cast partitionRank_add_le hd X Y)
    (fun X i u ↦ by exact_mod_cast partitionRank_slice_le_one hd X i u) T I J hIJ

end PartitionRank

/-! ### Tao's Diagonal Tensor Slice-Rank Theorem -/

section DiagonalSliceRank

/-- The $n$-element diagonal $d$-tensor with $1$ at every constant tuple $(a, \dots, a)$ for
$a < n$ and $0$ elsewhere. -/
def diagFinTensor (d n : ℕ) (R : Type*) [Semiring R] : FinTensor d R :=
  ofBox (n := fun _ : Fin d ↦ n) fun x ↦ if ∀ i j : Fin d, x i = x j then 1 else 0

/-- Entry formula for `PaperLib.TensorRank.diagFinTensor`. -/
lemma diagFinTensor_apply {d n : ℕ} {R : Type*} [Semiring R] (p : Fin d → ℕ) :
    diagFinTensor d n R p =
      if (∀ i, p i < n) ∧ (∀ i j, p i = p j) then 1 else 0 := by
  classical
  rw [diagFinTensor, ofBox_def]
  by_cases h1 : ∀ i, p i < n
  · have hEq1 : (if h : ∀ i, p i < n then
        if ∀ i j : Fin d, (⟨p i, h i⟩ : Fin n) = ⟨p j, h j⟩ then (1 : R) else 0 else 0) =
        if ∀ i j : Fin d, (⟨p i, h1 i⟩ : Fin n) = ⟨p j, h1 j⟩ then (1 : R) else 0 :=
      dite_eq_left_of_eq_true (eq_true h1)
    rw [hEq1]
    by_cases h2 : ∀ i j, p i = p j
    · rw [ite_eq_left_iff.mpr (fun hAbs ↦ absurd (fun i j ↦ Fin.ext (h2 i j)) hAbs),
        ite_eq_left_iff.mpr (fun hAbs ↦ absurd ⟨h1, h2⟩ hAbs)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (fun i j ↦ congrArg Fin.val (h i j)) h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2)]
  · rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1)]

/-- Upper bound: the $n$-element diagonal $d$-tensor ($d \ge 1$) has slice rank at most $n$. -/
lemma sliceRank_diagFinTensor_le {d n : ℕ} (hd : 0 < d) {R : Type*} [CommSemiring R] :
    sliceRank (diagFinTensor d n R) ≤ n := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  refine sliceRank_le_of_decomp ⟨fun k : Fin n ↦ slice (diagFinTensor d n R) i₀ k.1,
    fun k ↦ isSliceRankOne_slice _ i₀ k.1, ?_⟩
  ext p
  rw [finsupp_sum_apply]
  by_cases h : (∀ i, p i < n) ∧ (∀ i j, p i = p j)
  · have hVal : diagFinTensor d n R p = 1 := by
      rw [diagFinTensor_apply, ite_eq_left_iff.mpr (fun hAbs ↦ absurd h hAbs)]
    rw [hVal]
    let k₀ : Fin n := ⟨p i₀, h.1 i₀⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀, hVal]
    · intro k _ hne
      have hne' : p i₀ ≠ k.1 := fun heq ↦ hne (Fin.ext heq.symm)
      simp [hne']
    · intro hAbs; exact absurd (Finset.mem_univ k₀) hAbs
  · have hVal : diagFinTensor d n R p = 0 := by
      rw [diagFinTensor_apply, ite_eq_right_iff.mpr (fun hAbs ↦ absurd hAbs h)]
    rw [hVal]
    symm
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hVal]

/-- Helper: every subspace $W \subseteq (S \to F)$ contains a vector with support of size at least
$\dim_F W$. -/
private lemma exists_mem_card_support_ge_finrank {S : Type*} [Fintype S]
    {F : Type*} [Field F] [DecidableEq F] (W : Submodule F (S → F)) :
    ∃ w ∈ W, Module.finrank F W ≤ (Finset.univ.filter (fun a : S ↦ w a ≠ 0)).card := by
  classical
  let suppCard : (S → F) → ℕ := fun w ↦ (Finset.univ.filter (fun a : S ↦ w a ≠ 0)).card
  have hExMax : ∃ w ∈ W, ∀ w' ∈ W, suppCard w' ≤ suppCard w := by
    have hBdd : BddAbove {n : ℕ | ∃ w ∈ W, suppCard w = n} :=
      ⟨Fintype.card S, by
        rintro n ⟨w, _, rfl⟩
        exact (Finset.card_filter_le _ _).trans (by simp)⟩
    have hNE : ({n : ℕ | ∃ w ∈ W, suppCard w = n}).Nonempty :=
      ⟨0, 0, W.zero_mem, by simp [suppCard]⟩
    obtain ⟨w, hwW, hwCard⟩ := Nat.sSup_mem hNE hBdd
    exact ⟨w, hwW, fun w' hw' ↦ hwCard.symm ▸ le_csSup hBdd ⟨w', hw', rfl⟩⟩
  obtain ⟨w, hwW, hwMax⟩ := hExMax
  refine ⟨w, hwW, ?_⟩
  by_contra hBig
  push Not at hBig
  let U : Finset S := Finset.univ.filter (fun a : S ↦ w a ≠ 0)
  have hUeq : U.card = (Finset.univ.filter (fun a : S ↦ w a ≠ 0)).card := rfl
  let proj : W →ₗ[F] (U → F) :=
    { toFun := fun v a ↦ v.1 a.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hProjKer : 0 < Module.finrank F (LinearMap.ker proj) := by
    have hRN := LinearMap.finrank_range_add_finrank_ker proj
    have hRanLe : Module.finrank F (LinearMap.range proj) ≤ U.card := by
      calc Module.finrank F (LinearMap.range proj) ≤ Module.finrank F (U → F) :=
            Submodule.finrank_le _
        _ = U.card := by simp
    omega
  have hNontriv : Nontrivial (LinearMap.ker proj) := Module.nontrivial_of_finrank_pos hProjKer
  obtain ⟨⟨v, hvKer⟩, hvNe⟩ := exists_ne (0 : LinearMap.ker proj)
  have hvValNe : v.1 ≠ 0 := fun h0 ↦ hvNe (Subtype.ext (Subtype.ext h0))
  have hvZeroOnU : ∀ a ∈ U, v.1 a = 0 := fun a ha ↦
    congrFun (LinearMap.mem_ker.mp hvKer) ⟨a, ha⟩
  have hExOutside : ∃ a₀ : S, v.1 a₀ ≠ 0 := by
    by_contra hAll; push Not at hAll; exact hvValNe (funext hAll)
  obtain ⟨a₀, ha₀⟩ := hExOutside
  have ha₀NotU : a₀ ∉ U := fun hIn ↦ ha₀ (hvZeroOnU a₀ hIn)
  have hwa₀ : w a₀ = 0 := by simpa [U] using ha₀NotU
  have hStrict : U.card < suppCard (w + v.1) := by
    have hSub : insert a₀ U ⊆ Finset.univ.filter (fun a : S ↦ (w + v.1) a ≠ 0) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
      rcases Finset.mem_insert.mp ha with rfl | haU
      · simpa [hwa₀] using ha₀
      · have hv0 := hvZeroOnU a haU
        have hw0 : w a ≠ 0 := (Finset.mem_filter.mp haU).2
        simpa [hv0] using hw0
    calc U.card < (insert a₀ U).card := by rw [Finset.card_insert_of_notMem ha₀NotU]; omega
      _ ≤ suppCard (w + v.1) := Finset.card_le_card hSub
  have hLeMax := hwMax (w + v.1) (W.add_mem hwW v.2)
  change suppCard w < Module.finrank F W at hBig
  have hUcard : U.card = suppCard w := rfl
  rw [hUcard] at hStrict
  omega

/-- **Tao's Diagonal Slice-Rank Lemma** (Tao 2016, Lemma 1): over any field $F$ and for $d \ge 2$,
any diagonal $d$-tensor with nonzero entries on a finite set $S \subseteq \mathbb{N}$ has slice
rank at least $|S|$. -/
theorem card_le_sliceRank_of_diag {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F]
    (S : Finset ℕ) (c : ℕ → F) (hc : ∀ a ∈ S, c a ≠ 0) (T : FinTensor d F)
    (hT : ∀ p : Fin d → ℕ,
      T p = if ∃ a ∈ S, p = fun _ ↦ a then c (p ⟨0, by omega⟩) else 0) :
    S.card ≤ sliceRank T := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  induction k generalizing S c with
  | zero =>
    obtain ⟨f, hf, hEq⟩ := hasSliceRankDecomp_sliceRank (by omega : 0 < 0 + 2) T
    let r := sliceRank T
    let M : Matrix S S F := Matrix.of fun a b ↦ T ![a.1, b.1]
    have hMDiag : M = Matrix.diagonal (fun a : S ↦ c a.1) := by
      ext a b
      simp only [M, Matrix.of_apply, Matrix.diagonal_apply, hT]
      by_cases hab : a = b
      · subst hab
        have hEx : ∃ x ∈ S, (![a.1, a.1] : Fin 2 → ℕ) = fun _ ↦ x :=
          ⟨a.1, a.2, funext fun i ↦ by fin_cases i <;> rfl⟩
        simp [hEx]
      · have hNot : ¬ ∃ x ∈ S, (![a.1, b.1] : Fin 2 → ℕ) = fun _ ↦ x := by
          rintro ⟨x, _, hx⟩
          have h0 : a.1 = x := by simpa using congrFun hx 0
          have h1 : b.1 = x := by simpa using congrFun hx 1
          exact hab (Subtype.ext (h0.trans h1.symm))
        simp [hab, hNot]
    have hMRank : M.rank = S.card := by
      rw [hMDiag]
      have hDet : (Matrix.diagonal (fun a : S ↦ c a.1)).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ hc a.1 a.2
      have hUnit : IsUnit (Matrix.diagonal (fun a : S ↦ c a.1)) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet)
      have hFull := Matrix.rank_of_isUnit _ hUnit
      simpa using hFull
    have hFac : ∀ t : Fin r, ∃ (col : S → F) (row : S → F),
        Matrix.of (fun a b : S ↦ f t ![a.1, b.1]) = Matrix.vecMulVec col row := by
      intro t
      obtain ⟨i, u, v, hv, hft⟩ := hf t
      fin_cases i
      · refine ⟨fun a ↦ u a.1, fun b ↦ v ![0, b.1], ?_⟩
        ext a b
        simp only [Matrix.of_apply, Matrix.vecMulVec_apply]
        rw [hft ![a.1, b.1]]
        congr 1
        exact hv ![a.1, b.1] ![0, b.1] fun j hj ↦ by
          fin_cases j
          · exact absurd rfl hj
          · rfl
      · refine ⟨fun a ↦ v ![a.1, 0], fun b ↦ u b.1, ?_⟩
        ext a b
        simp only [Matrix.of_apply, Matrix.vecMulVec_apply]
        rw [hft ![a.1, b.1], mul_comm]
        congr 1
        exact hv ![a.1, b.1] ![a.1, 0] fun j hj ↦ by
          fin_cases j
          · rfl
          · exact absurd rfl hj
    choose col row hMatFac using hFac
    have hMDecomp : M = ∑ t : Fin r, Matrix.vecMulVec (col t) (row t) := by
      ext a b
      simp only [M, Matrix.of_apply, Matrix.sum_apply]
      have hTp : T ![a.1, b.1] = ∑ t : Fin r, f t ![a.1, b.1] := by
        conv_lhs => rw [hEq]
        exact finsupp_sum_apply _ _ _
      rw [hTp]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact congrFun (congrFun (hMatFac t) a) b
    have hLe : M.rank ≤ r := by
      rw [hMDecomp]
      exact matrix_rank_sum_vecMulVec_le col row
    omega
  | succ m ih =>
    by_contra hLt
    push Not at hLt
    obtain ⟨f, hf, hEq⟩ := hasSliceRankDecomp_sliceRank (by omega : 0 < m + 1 + 2) T
    let r := sliceRank T
    let lastIdx : Fin (m + 1 + 2) := Fin.last (m + 1 + 1)
    have hChoice : ∀ t : Fin r, ∃ (i : Fin (m + 1 + 2)) (u : ℕ → F)
        (v : (Fin (m + 1 + 2) → ℕ) → F),
        (∀ p q, (∀ j ≠ i, p j = q j) → v p = v q) ∧ ∀ p, f t p = u (p i) * v p := hf
    choose idx uFac vFac hvFac hfEq using hChoice
    let lastTerms : Finset (Fin r) := Finset.univ.filter (fun t ↦ idx t = lastIdx)
    let otherTerms : Finset (Fin r) := Finset.univ.filter (fun t ↦ idx t ≠ lastIdx)
    have hCardAdd : lastTerms.card + otherTerms.card = r := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_fin r
        ext t; simp [lastTerms, otherTerms, em]
      · refine Finset.disjoint_left.mpr fun t h1 h2 ↦ ?_
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    let L : (S → F) →ₗ[F] (lastTerms → F) :=
      { toFun := fun w t ↦ ∑ a : S, w a * uFac t.1 a.1
        map_add' := fun w₁ w₂ ↦ by
          ext t; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun α w ↦ by
          ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum] }
    have hDimDom : Module.finrank F (S → F) = S.card := by simp
    have hDimCod : Module.finrank F (lastTerms → F) = lastTerms.card := by simp
    have hKerDim : S.card - lastTerms.card ≤ Module.finrank F (LinearMap.ker L) := by
      have hRN := LinearMap.finrank_range_add_finrank_ker L
      have hRangeLe : Module.finrank F (LinearMap.range L) ≤ lastTerms.card := by
        calc Module.finrank F (LinearMap.range L) ≤ Module.finrank F (lastTerms → F) :=
              Submodule.finrank_le _
          _ = lastTerms.card := hDimCod
      omega
    obtain ⟨w, hwKer, hwSupp⟩ := exists_mem_card_support_ge_finrank (LinearMap.ker L)
    let S' : Finset ℕ := S.filter (fun a ↦ ∃ ha : a ∈ S, w ⟨a, ha⟩ ≠ 0)
    have hS'Card : S'.card = (Finset.univ.filter (fun a : S ↦ w a ≠ 0)).card := by
      refine Finset.card_bij (fun a ha ↦ (⟨a, (Finset.mem_filter.mp ha).1⟩ : S)) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨_, ⟨_, hne⟩⟩ := Finset.mem_filter.mp ha
        exact hne
      · intro a₁ _ a₂ _ hEq; exact congrArg Subtype.val hEq
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, ha⟩, rfl⟩
    have hS'Large : otherTerms.card < S'.card := by
      rw [hS'Card]; omega
    let wExt : ℕ → F := fun a ↦ if ha : a ∈ S then w ⟨a, ha⟩ else 0
    let contract : FinTensor (m + 1 + 2) F → FinTensor (m + 2) F := fun X ↦
      Finsupp.onFinset
        (X.support.image (fun p : Fin (m + 1 + 2) → ℕ ↦ fun j : Fin (m + 2) ↦ p j.castSucc))
        (fun q ↦ ∑ a ∈ S, wExt a * X (Fin.snoc q a))
        (fun q hq ↦ by
          by_contra hNot
          apply hq
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hZero : X (Fin.snoc q a) = 0 := by
            by_contra hNe
            apply hNot
            refine Finset.mem_image.mpr ⟨Fin.snoc q a, Finsupp.mem_support_iff.mpr hNe, ?_⟩
            ext j
            exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) a q j
          rw [hZero, mul_zero])
    have hContractApply : ∀ (X : FinTensor (m + 1 + 2) F) (q : Fin (m + 2) → ℕ),
        contract X q = ∑ a ∈ S, wExt a * X (Fin.snoc q a) := fun X q ↦ by
      simp [contract]
    have hContractT : ∀ q : Fin (m + 2) → ℕ,
        contract T q = if ∃ a ∈ S', q = fun _ ↦ a then
            (wExt (q ⟨0, by omega⟩) * c (q ⟨0, by omega⟩)) else 0 := by
      intro q
      rw [hContractApply]
      by_cases hDiag : ∃ a ∈ S', q = fun _ ↦ a
      · obtain ⟨a, haS', hqEq⟩ := hDiag
        have haS : a ∈ S := (Finset.mem_filter.mp haS').1
        rw [ite_eq_left_iff.mpr (fun hAbs ↦ absurd ⟨a, haS', hqEq⟩ hAbs)]
        rw [Finset.sum_eq_single a]
        · have hSnoc : Fin.snoc q a = fun _ ↦ a := by
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp
            · intro j'; simp [Fin.snoc_castSucc, hqEq]
          have hVal : T (Fin.snoc q a) = c a := by
            rw [hT, ite_eq_left_iff.mpr (fun hAbs ↦ absurd ⟨a, haS, hSnoc⟩ hAbs), hSnoc]
          rw [hVal, hqEq]
        · intro b _hbS hba
          have hNot : ¬ ∃ x ∈ S, Fin.snoc q b = fun _ ↦ x := by
            rintro ⟨x, _, hx⟩
            have h0 : q ⟨0, by omega⟩ = x := by
              have := congrFun hx (⟨0, by omega⟩ : Fin (m + 2)).castSucc
              simpa [Fin.snoc_castSucc] using this
            have hLast : b = x := by
              have := congrFun hx lastIdx
              simpa [lastIdx] using this
            rw [hqEq] at h0
            exact hba (hLast.trans h0.symm)
          rw [hT, ite_eq_right_iff.mpr (fun hAbs ↦ absurd hAbs hNot), mul_zero]
        · intro hAbs; exact absurd haS hAbs
      · rw [ite_eq_right_iff.mpr (fun hAbs ↦ absurd hAbs hDiag)]
        refine Finset.sum_eq_zero fun b hbS ↦ ?_
        by_cases hSnoc : ∃ x ∈ S, Fin.snoc q b = fun _ ↦ x
        · obtain ⟨x, _, hx⟩ := hSnoc
          have hbx : b = x := by
            have := congrFun hx lastIdx
            simpa [lastIdx] using this
          subst hbx
          have hqConst : q = fun _ ↦ b := funext fun j ↦ by
            have := congrFun hx j.castSucc
            simpa [Fin.snoc_castSucc] using this
          have hNotS' : b ∉ S' := fun hbS' ↦ hDiag ⟨b, hbS', hqConst⟩
          have hwZero : w ⟨b, hbS⟩ = 0 := by
            by_contra hNe
            exact hNotS' (Finset.mem_filter.mpr ⟨hbS, hbS, hNe⟩)
          simp [wExt, hbS, hwZero]
        · rw [hT, ite_eq_right_iff.mpr (fun hAbs ↦ absurd hAbs hSnoc), mul_zero]
    have hContractDecomp : contract T = ∑ t ∈ otherTerms, contract (f t) := by
      ext q
      rw [finsupp_sum_apply, hContractApply]
      have hSumT : ∑ a ∈ S, wExt a * T (Fin.snoc q a) =
          ∑ t : Fin r, contract (f t) q := by
        calc ∑ a ∈ S, wExt a * T (Fin.snoc q a)
            = ∑ a ∈ S, wExt a * ∑ t : Fin r, f t (Fin.snoc q a) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                have hTa : T (Fin.snoc q a) = ∑ t : Fin r, f t (Fin.snoc q a) := by
                  conv_lhs => rw [hEq]
                  exact finsupp_sum_apply _ _ _
                rw [hTa]
          _ = ∑ a ∈ S, ∑ t : Fin r, wExt a * f t (Fin.snoc q a) := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
          _ = ∑ t : Fin r, ∑ a ∈ S, wExt a * f t (Fin.snoc q a) := Finset.sum_comm
          _ = ∑ t : Fin r, contract (f t) q := by
                refine Finset.sum_congr rfl fun t _ ↦ (hContractApply (f t) q).symm
      rw [hSumT]
      symm
      refine Finset.sum_subset (Finset.subset_univ otherTerms) fun t _ htNot ↦ ?_
      have htLast : t ∈ lastTerms := by
        simp only [otherTerms, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at htNot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, htNot⟩
      have htIdx : idx t = lastIdx := (Finset.mem_filter.mp htLast).2
      rw [hContractApply]
      have hvConst : ∀ a : ℕ, vFac t (Fin.snoc q a) = vFac t (Fin.snoc q 0) := fun a ↦ by
        refine hvFac t _ _ fun j hj ↦ ?_
        rw [htIdx] at hj
        refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ by simp [Fin.snoc_castSucc]) j hj
      calc ∑ a ∈ S, wExt a * f t (Fin.snoc q a)
          = ∑ a ∈ S, wExt a * (uFac t a * vFac t (Fin.snoc q 0)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [hfEq t (Fin.snoc q a), htIdx, hvConst a]
              simp [lastIdx]
        _ = (∑ a ∈ S, wExt a * uFac t a) * vFac t (Fin.snoc q 0) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = 0 * vFac t (Fin.snoc q 0) := by
              congr 1
              have hL0 : ∑ a : S, w a * uFac t a.1 = 0 :=
                congrFun (LinearMap.mem_ker.mp hwKer) ⟨t, htLast⟩
              rw [← Finset.sum_coe_sort S (fun a ↦ wExt a * uFac t a)]
              have hAtt : ∑ a : S, wExt a.1 * uFac t a.1 = ∑ a : S, w a * uFac t a.1 :=
                Finset.sum_congr rfl fun a _ ↦ by simp [wExt, a.2]
              exact hAtt.trans hL0
        _ = 0 := zero_mul _
    have hContractSlice : ∀ t ∈ otherTerms, IsSliceRankOne (contract (f t)) := fun t ht ↦ by
      have hNeLast : idx t ≠ lastIdx := (Finset.mem_filter.mp ht).2
      have hLtIdx : (idx t).1 < m + 2 := by
        have h1 := (idx t).2
        have h2 : (idx t).1 ≠ m + 1 + 1 := fun heq ↦ hNeLast (Fin.ext heq)
        omega
      let i' : Fin (m + 2) := ⟨(idx t).1, hLtIdx⟩
      have hi'Eq : i'.castSucc = idx t := Fin.ext rfl
      refine ⟨i', uFac t, fun q ↦ ∑ a ∈ S, wExt a * vFac t (Fin.snoc q a), ?_, ?_⟩
      · intro q₁ q₂ hq
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        refine hvFac t _ _ fun j hj ↦ ?_
        refine Fin.lastCases (fun _ ↦ by simp) (fun j' hj' ↦ ?_) j hj
        have hne' : j' ≠ i' := fun heq ↦ hj' (by rw [heq, hi'Eq])
        simpa [Fin.snoc_castSucc] using hq j' hne'
      · intro q
        rw [hContractApply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hfEq t (Fin.snoc q a), ← hi'Eq, Fin.snoc_castSucc]
        ring
    have hContractRank : sliceRank (contract T) ≤ otherTerms.card := by
      refine sliceRank_le_of_decomp ⟨fun k : Fin otherTerms.card ↦
          contract (f (otherTerms.equivFin.symm k).1),
        fun k ↦ hContractSlice _ (otherTerms.equivFin.symm k).2, ?_⟩
      rw [hContractDecomp]
      symm
      refine (Fintype.sum_equiv otherTerms.equivFin.symm _
        (fun t : otherTerms ↦ contract (f t.1)) (fun _ ↦ rfl)).trans ?_
      exact Finset.sum_coe_sort otherTerms (fun t ↦ contract (f t))
    have hNonzero : ∀ a ∈ S', wExt a * c a ≠ 0 := fun a ha ↦ by
      obtain ⟨haS, ⟨_, hwa⟩⟩ := Finset.mem_filter.mp ha
      exact mul_ne_zero (by simp [wExt, haS, hwa]) (hc a haS)
    have hLower := ih S' (fun a ↦ wExt a * c a) hNonzero (by omega) (contract T) hContractT
    omega

/-- **Tao's Diagonal Slice-Rank Theorem** (Tao 2016, Lemma 1): for every $d \ge 2$ and every field
$F$, the $n$-element diagonal $d$-tensor has slice rank exactly $n$. -/
theorem sliceRank_diagFinTensor {d n : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] :
    sliceRank (diagFinTensor d n F) = n := by
  refine le_antisymm (sliceRank_diagFinTensor_le (by omega)) ?_
  have hCard := card_le_sliceRank_of_diag hd (Finset.range n) (fun _ ↦ (1 : F))
    (fun _ _ ↦ one_ne_zero) (diagFinTensor d n F) (fun p ↦ by
      rw [diagFinTensor_apply]
      by_cases h : (∀ i, p i < n) ∧ (∀ i j, p i = p j)
      · have hEx : ∃ a ∈ Finset.range n, p = fun _ ↦ a :=
          ⟨p ⟨0, by omega⟩, Finset.mem_range.mpr (h.1 _), funext fun i ↦ h.2 i ⟨0, by omega⟩⟩
        rw [ite_eq_left_iff.mpr (fun hAbs ↦ absurd h hAbs),
          ite_eq_left_iff.mpr (fun hAbs ↦ absurd hEx hAbs)]
      · have hNot : ¬ ∃ a ∈ Finset.range n, p = fun _ ↦ a := by
          rintro ⟨a, ha, rfl⟩
          exact h ⟨fun _ ↦ Finset.mem_range.mp ha, fun _ _ ↦ rfl⟩
        rw [ite_eq_right_iff.mpr (fun hAbs ↦ absurd hAbs h),
          ite_eq_right_iff.mpr (fun hAbs ↦ absurd hAbs hNot)])
  simpa using hCard

end DiagonalSliceRank

/-! ### Canonical Polyadic (CP) Tensor Rank and Failure of the Restriction Lipschitz Property -/

section CPTensorRank

variable {d : ℕ} {R : Type*}

/-- A finite-support $d$-tensor $T$ is a CP rank-at-most-$1$ (elementary) tensor if it factors as
$T(p) = c \prod_{i=1}^d u_i(p_i)$ for a scalar $c \in R$ and univariate maps $u_i : \mathbb{N} \to
R$. -/
def IsCPRankOne [CommSemiring R] (T : FinTensor d R) : Prop :=
  ∃ (c : R) (u : Fin d → ℕ → R), ∀ p, T p = c * ∏ i : Fin d, u i (p i)

/-- Definitional unfolding of `PaperLib.TensorRank.IsCPRankOne`. -/
lemma isCPRankOne_def [CommSemiring R] (T : FinTensor d R) :
    IsCPRankOne T ↔ ∃ (c : R) (u : Fin d → ℕ → R), ∀ p, T p = c * ∏ i : Fin d, u i (p i) := by
  rfl

/-- Restriction preserves `IsCPRankOne`. -/
lemma IsCPRankOne.restrict [CommSemiring R] {T : FinTensor d R} (hT : IsCPRankOne T)
    (I : Fin d → Set ℕ) : IsCPRankOne (restrict T I) := by
  classical
  obtain ⟨c, u, hEq⟩ := hT
  refine ⟨c, fun i a ↦ if a ∈ I i then u i a else 0, fun p ↦ ?_⟩
  rw [restrict_apply, hEq p]
  split_ifs with hAll
  · congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [hAll i, ↓reduceIte]
  · push Not at hAll
    obtain ⟨i₀, hi₀⟩ := hAll
    have hProd : (∏ i : Fin d, if p i ∈ I i then u i (p i) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hProd, mul_zero]

/-- Predicate that a finite-support tensor decomposes as a sum of $r$ elementary CP rank-$1$
tensors. -/
def HasCPDecomp [CommSemiring R] (T : FinTensor d R) (r : ℕ) : Prop :=
  ∃ f : Fin r → FinTensor d R, (∀ k, IsCPRankOne (f k)) ∧ T = ∑ k : Fin r, f k

lemma exists_hasCPDecomp [CommSemiring R] (T : FinTensor d R) :
    ∃ r : ℕ, HasCPDecomp T r := by
  classical
  refine ⟨T.support.card, fun k ↦
      Finsupp.single (T.support.equivFin.symm k).1 (T (T.support.equivFin.symm k).1),
    fun k ↦ ?_, ?_⟩
  · let q := (T.support.equivFin.symm k).1
    refine ⟨T q, fun i a ↦ if a = q i then 1 else 0, fun p ↦ ?_⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [q, Finsupp.single_eq_same, ↓reduceIte, Finset.prod_const_one, mul_one]
    · have hEx : ∃ i : Fin d, p i ≠ q i := by
        by_contra hAll; push Not at hAll; exact hpq (funext hAll)
      obtain ⟨i₀, hi₀⟩ := hEx
      have hProd : (∏ i : Fin d, if p i = q i then (1 : R) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [show Finsupp.single (T.support.equivFin.symm k).1 (T (T.support.equivFin.symm k).1) p = 0
        from Finsupp.single_eq_of_ne hpq, hProd, mul_zero]
  · ext p
    rw [finsupp_sum_apply]
    have hSum : ∑ k : Fin T.support.card,
        Finsupp.single (T.support.equivFin.symm k).1 (T (T.support.equivFin.symm k).1) p =
        ∑ q ∈ T.support, Finsupp.single q (T q) p := by
      refine (Fintype.sum_equiv T.support.equivFin.symm _
        (fun q : T.support ↦ Finsupp.single q.1 (T q.1) p) (fun _ ↦ rfl)).trans ?_
      exact Finset.sum_coe_sort T.support (fun q ↦ Finsupp.single q (T q) p)
    rw [hSum]
    by_cases hp : p ∈ T.support
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro hAbs; exact absurd hp hAbs
    · rw [Finsupp.notMem_support_iff.mp hp]
      symm
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hne : p ≠ q := fun heq ↦ hp (heq ▸ hq)
      simp [Finsupp.single_eq_of_ne hne]

/-- Canonical polyadic (CP) tensor rank $\mathrm{rank}(T) \in \mathbb{N}$ of a finite-support
$d$-tensor $T$. -/
def cpTensorRank [CommSemiring R] (T : FinTensor d R) : ℕ :=
  by classical
    exact Nat.find (exists_hasCPDecomp T)

/-- Definitional unfolding of `PaperLib.TensorRank.cpTensorRank`. -/
lemma cpTensorRank_def [CommSemiring R] (T : FinTensor d R) :
    cpTensorRank T = by classical exact Nat.find (exists_hasCPDecomp T) := by rfl

lemma cpTensorRank_le_of_decomp [CommSemiring R] {T : FinTensor d R} {r : ℕ}
    (h : HasCPDecomp T r) : cpTensorRank T ≤ r := by
  classical
  rw [cpTensorRank_def]
  exact Nat.find_min' (exists_hasCPDecomp T) h

lemma hasCPDecomp_cpTensorRank [CommSemiring R] (T : FinTensor d R) :
    HasCPDecomp T (cpTensorRank T) := by
  classical
  rw [cpTensorRank_def]
  exact Nat.find_spec (exists_hasCPDecomp T)

@[simp, grind =] lemma cpTensorRank_zero [CommSemiring R] :
    cpTensorRank (0 : FinTensor d R) = 0 := by
  have h : HasCPDecomp (0 : FinTensor d R) 0 := ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
  exact Nat.eq_zero_of_le_zero (cpTensorRank_le_of_decomp h)

/-- CP tensor rank is sub-additive. -/
theorem cpTensorRank_add_le [CommSemiring R] (T S : FinTensor d R) :
    cpTensorRank (T + S) ≤ cpTensorRank T + cpTensorRank S := by
  obtain ⟨fT, hfT, hTEq⟩ := hasCPDecomp_cpTensorRank T
  obtain ⟨fS, hfS, hSEq⟩ := hasCPDecomp_cpTensorRank S
  refine cpTensorRank_le_of_decomp ⟨Fin.append fT fS, fun k ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simpa [Fin.append_left] using hfT a
    · simpa [Fin.append_right] using hfS b
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) hTEq hSEq

/-- CP tensor rank is monotone under coordinate restrictions. -/
theorem cpTensorRank_restrict_le [CommSemiring R] (T : FinTensor d R) (I : Fin d → Set ℕ) :
    cpTensorRank (restrict T I) ≤ cpTensorRank T := by
  obtain ⟨f, hf, hEq⟩ := hasCPDecomp_cpTensorRank T
  refine cpTensorRank_le_of_decomp ⟨fun k ↦ restrict (f k) I, fun k ↦ (hf k).restrict I, ?_⟩
  classical
  ext p
  rw [restrict_apply, finsupp_sum_apply]
  have hTp : T p = ∑ k : Fin (cpTensorRank T), f k p := by
    conv_lhs => rw [hEq]
    exact finsupp_sum_apply _ _ _
  rw [hTp]
  by_cases h : ∀ i, p i ∈ I i
  · simp [h]
  · simp [h]

/-- For $d \ge 1$, slice rank is bounded above by CP tensor rank. -/
theorem sliceRank_le_cpTensorRank [CommSemiring R] (hd : 0 < d) (T : FinTensor d R) :
    sliceRank T ≤ cpTensorRank T := by
  obtain ⟨f, hf, hEq⟩ := hasCPDecomp_cpTensorRank T
  refine sliceRank_le_of_decomp ⟨f, fun k ↦ ?_, hEq⟩
  obtain ⟨c, u, hfk⟩ := hf k
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨i₀, fun a ↦ c * u i₀ a, fun p ↦ ∏ j ∈ Finset.univ.erase i₀, u j (p j), ?_, ?_⟩
  · intro p q hpq
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hpq j (Finset.mem_erase.mp hj).1]
  · intro p
    rw [hfk p, mul_assoc,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ u j (p j)) (Finset.mem_univ i₀)]

/-- The identity-plus-all-ones $3$-tensor $T \in F^{[n] \times [n] \times [2]}$ with
$T(i, j, 0) = \delta_{i, j}$ and $T(i, j, 1) = 1$ for $i, j < n$. -/
def idAllOnesTensor (n : ℕ) (R : Type*) [Semiring R] : FinTensor 3 R :=
  ofBox (n := ![n, n, 2]) fun x ↦
    if (x 2).1 = 0 then (if (x 0).1 = (x 1).1 then 1 else 0) else 1

/-- Lower bound: the $n \times n \times 2$ identity-plus-all-ones $3$-tensor has CP tensor rank
at least $n$ over any field $F$ (its slice at mode $2$, coordinate $0$ is the $n \times n$
identity matrix). -/
theorem cpTensorRank_idAllOnesTensor_ge {F : Type*} [Field F] (n : ℕ) :
    n ≤ cpTensorRank (idAllOnesTensor n F) := by
  classical
  obtain ⟨f, hf, hEq⟩ := hasCPDecomp_cpTensorRank (idAllOnesTensor n F)
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun a b ↦ idAllOnesTensor n F ![a.1, b.1, 0]
  have hMId : M = 1 := by
    ext a b
    simp only [M, Matrix.of_apply, Matrix.one_apply, idAllOnesTensor, ofBox_def]
    have hLt : ∀ i : Fin 3, (![a.1, b.1, 0] : Fin 3 → ℕ) i < (![n, n, 2] : Fin 3 → ℕ) i := by
      intro i; fin_cases i
      · exact a.2
      · exact b.2
      · exact Nat.zero_lt_two
    simp only [hLt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      simp [hab, hne]
  have hMRank : M.rank = n := by
    rw [hMId, Matrix.rank_of_isUnit (1 : Matrix (Fin n) (Fin n) F) isUnit_one, Fintype.card_fin]
  have hFac : ∀ k : Fin (cpTensorRank (idAllOnesTensor n F)),
      ∃ (col : Fin n → F) (row : Fin n → F),
        Matrix.of (fun a b : Fin n ↦ f k ![a.1, b.1, 0]) = Matrix.vecMulVec col row := by
    intro k
    obtain ⟨c, u, hfk⟩ := hf k
    refine ⟨fun a ↦ c * u 2 0 * u 0 a.1, fun b ↦ u 1 b.1, ?_⟩
    ext a b
    simp only [Matrix.of_apply, Matrix.vecMulVec_apply]
    rw [hfk ![a.1, b.1, 0], Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  choose col row hMatFac using hFac
  have hMDecomp : M = ∑ k : Fin (cpTensorRank (idAllOnesTensor n F)),
      Matrix.vecMulVec (col k) (row k) := by
    ext a b
    simp only [M, Matrix.of_apply, Matrix.sum_apply]
    have hTp : idAllOnesTensor n F ![a.1, b.1, 0] =
        ∑ k : Fin (cpTensorRank (idAllOnesTensor n F)), f k ![a.1, b.1, 0] := by
      conv_lhs => rw [hEq]
      exact finsupp_sum_apply _ _ _
    rw [hTp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrFun (congrFun (hMatFac k) a) b
  have hLe : M.rank ≤ cpTensorRank (idAllOnesTensor n F) := by
    rw [hMDecomp]
    exact matrix_rank_sum_vecMulVec_le col row
  omega

/-- Removing the first slice (mode $2$, coordinate $0$) of `idAllOnesTensor n R` drops its CP
tensor rank to at most $1$ (leaving the all-ones $n \times n \times 1$ subtensor), demonstrating
that CP tensor rank violates the restriction Lipschitz property for every $n \ge 3$. -/
theorem cpTensorRank_idAllOnesTensor_drop_first_le_one {R : Type*} [CommSemiring R] (n : ℕ)
    (I0 I1 : Set ℕ) :
    cpTensorRank (restrict (idAllOnesTensor n R) ![I0, I1, {1}]) ≤ 1 := by
  classical
  refine cpTensorRank_le_of_decomp ⟨fun _ ↦ restrict (idAllOnesTensor n R) ![I0, I1, {1}],
    fun _ ↦ ?_, by simp⟩
  refine ⟨1, ![fun a ↦ if a < n ∧ a ∈ I0 then 1 else 0,
      fun b ↦ if b < n ∧ b ∈ I1 then 1 else 0,
      fun c ↦ if c = 1 then 1 else 0], fun p ↦ ?_⟩
  rw [restrict_apply, idAllOnesTensor, ofBox_def, one_mul, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hI : (∀ i : Fin 3, p i ∈ (![I0, I1, {1}] : Fin 3 → Set ℕ) i) ↔
      p 0 ∈ I0 ∧ p 1 ∈ I1 ∧ p 2 = 1 := by
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
  have hLt : (∀ i : Fin 3, p i < (![n, n, 2] : Fin 3 → ℕ) i) ↔ p 0 < n ∧ p 1 < n ∧ p 2 < 2 := by
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
  by_cases hAll : p 0 < n ∧ p 1 < n ∧ p 0 ∈ I0 ∧ p 1 ∈ I1 ∧ p 2 = 1
  · obtain ⟨hp0, hp1, hI0, hI1, hp2⟩ := hAll
    have hI' : ∀ i : Fin 3, p i ∈ (![I0, I1, {1}] : Fin 3 → Set ℕ) i := hI.mpr ⟨hI0, hI1, hp2⟩
    have hLt' : ∀ i : Fin 3, p i < (![n, n, 2] : Fin 3 → ℕ) i := hLt.mpr ⟨hp0, hp1, by omega⟩
    simp [hI', hLt', hp0, hp1, hI0, hI1, hp2]
  · have hRHS : (if p 0 < n ∧ p 0 ∈ I0 then (1 : R) else 0) *
        (if p 1 < n ∧ p 1 ∈ I1 then (1 : R) else 0) *
        (if p 2 = 1 then (1 : R) else 0) = 0 := by
      by_cases h0 : p 0 < n ∧ p 0 ∈ I0 <;> by_cases h1 : p 1 < n ∧ p 1 ∈ I1 <;>
        by_cases h2 : p 2 = 1 <;> simp_all
    rw [hRHS]
    by_cases hI' : ∀ i : Fin 3, p i ∈ (![I0, I1, {1}] : Fin 3 → Set ℕ) i
    · have ⟨hI0, hI1, hp2⟩ := hI.mp hI'
      have hNotLt : ¬ ∀ i : Fin 3, p i < (![n, n, 2] : Fin 3 → ℕ) i := fun hL ↦ by
        have ⟨hp0, hp1, _⟩ := hLt.mp hL
        exact hAll ⟨hp0, hp1, hI0, hI1, hp2⟩
      simp [hI', hNotLt]
    · simp [hI']

end CPTensorRank

end PaperLib.TensorRank
