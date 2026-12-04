module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Fin

/-!
# Slice Rank and Partition-Indexed Tensor Rank

This module develops the foundational API for tensor supports, coordinate restrictions,
coordinate equivalences, partition-indexed rank (`partitionRank R T`) relative to an arbitrary
family `R` of finite partitions of the index set `ι`, and Tao's slice rank (`sliceRank T`) as
the special case where `R = slicePartitions ι` consists of all two-part partitions
`{{j}, {j}ᶜ}` of `Finset.univ : Finset ι`.

## Main definitions

* `PaperLib.Combinatorics.tensorSupport`: finite support of a tensor `T : (∀ i, α i) → F`.
* `PaperLib.Combinatorics.tensorRestrict`: restriction of `T` to finite coordinate subsets
  `X : ∀ i, Finset (α i)`.
* `PaperLib.Combinatorics.tensorCongrEquiv`: pullback of `T` along coordinatewise equivalences
  `e : ∀ i, β i ≃ α i`.
* `PaperLib.Combinatorics.HasPartRankOne`: rank-one factorization predicate relative to a
  partition `P` of `Finset.univ : Finset ι`.
* `PaperLib.Combinatorics.HasPartitionRankLe`: predicate asserting `R`-partition rank at most `k`.
* `PaperLib.Combinatorics.partitionRank`: minimum `R`-partition rank
  `sInf {k : ℕ | HasPartitionRankLe R T k}`.
* `PaperLib.Combinatorics.slicePartitions`: two-part slice partitions `{{j}, {j}ᶜ}` of
  `Finset.univ : Finset ι`.
* `PaperLib.Combinatorics.sliceRank`: Tao's slice rank `partitionRank (slicePartitions ι) T`.

## Main results

* **Support, restriction, and coordinate equivalence**:
  `PaperLib.Combinatorics.tensorSupport_def`, `PaperLib.Combinatorics.mem_tensorSupport`,
  `PaperLib.Combinatorics.tensorSupport_zero`,
  `PaperLib.Combinatorics.tensorSupport_eq_empty_iff`,
  `PaperLib.Combinatorics.tensorRestrict_def`, `PaperLib.Combinatorics.tensorRestrict_apply`,
  `PaperLib.Combinatorics.tensorRestrict_zero`, `PaperLib.Combinatorics.tensorRestrict_add`,
  `PaperLib.Combinatorics.tensorRestrict_sub`, `PaperLib.Combinatorics.tensorRestrict_neg`,
  `PaperLib.Combinatorics.tensorCongrEquiv_def`, `PaperLib.Combinatorics.tensorCongrEquiv_apply`,
  `PaperLib.Combinatorics.tensorCongrEquiv_symm_tensorCongrEquiv`,
  `PaperLib.Combinatorics.tensorCongrEquiv_tensorCongrEquiv_symm`.
* **Partition-indexed rank**: `PaperLib.Combinatorics.hasPartRankOne_def`,
  `PaperLib.Combinatorics.hasPartRankOne_iff`, `PaperLib.Combinatorics.hasPartRankOne_zero`,
  `PaperLib.Combinatorics.HasPartRankOne.restrict`,
  `PaperLib.Combinatorics.HasPartRankOne.congr_equiv`,
  `PaperLib.Combinatorics.hasPartRankOne_single`, `PaperLib.Combinatorics.HasPartRankOne.neg`,
  `PaperLib.Combinatorics.hasPartitionRankLe_def`,
  `PaperLib.Combinatorics.hasPartitionRankLe_iff`,
  `PaperLib.Combinatorics.hasPartitionRankLe_zero_iff`,
  `PaperLib.Combinatorics.HasPartitionRankLe.mono_nat`,
  `PaperLib.Combinatorics.HasPartitionRankLe.mono_family`,
  `PaperLib.Combinatorics.HasPartitionRankLe.add`,
  `PaperLib.Combinatorics.HasPartitionRankLe.neg`,
  `PaperLib.Combinatorics.HasPartitionRankLe.sub`,
  `PaperLib.Combinatorics.HasPartitionRankLe.restrict`,
  `PaperLib.Combinatorics.HasPartitionRankLe.congr_equiv`,
  `PaperLib.Combinatorics.hasPartitionRankLe_card_tensorSupport`,
  `PaperLib.Combinatorics.partitionRank_def`,
  `PaperLib.Combinatorics.HasPartitionRankLe.partitionRank_le`,
  `PaperLib.Combinatorics.partitionRank_le_iff`, `PaperLib.Combinatorics.le_partitionRank_iff`,
  `PaperLib.Combinatorics.hasPartitionRankLe_partitionRank`,
  `PaperLib.Combinatorics.partitionRank_zero`,
  `PaperLib.Combinatorics.partitionRank_eq_zero_iff`,
  `PaperLib.Combinatorics.partitionRank_le_card_tensorSupport`,
  `PaperLib.Combinatorics.partitionRank_mono_family`,
  `PaperLib.Combinatorics.partitionRank_add_le`, `PaperLib.Combinatorics.partitionRank_neg`,
  `PaperLib.Combinatorics.partitionRank_sub_le`,
  `PaperLib.Combinatorics.partitionRank_restrict_le`,
  `PaperLib.Combinatorics.partitionRank_congr_equiv`.
* **Slice partitions and slice rank**: `PaperLib.Combinatorics.slicePartitions_def`,
  `PaperLib.Combinatorics.mem_slicePartitions_iff`,
  `PaperLib.Combinatorics.slicePartitions_nonempty`,
  `PaperLib.Combinatorics.exists_mem_slicePartitions`, `PaperLib.Combinatorics.sliceRank_def`,
  `PaperLib.Combinatorics.hasPartRankOne_slice_iff`,
  `PaperLib.Combinatorics.hasSliceRankLe_iff`,
  `PaperLib.Combinatorics.hasPartitionRankLe_sliceRank`,
  `PaperLib.Combinatorics.sliceRank_le_iff`, `PaperLib.Combinatorics.le_sliceRank_iff`,
  `PaperLib.Combinatorics.sliceRank_zero`, `PaperLib.Combinatorics.sliceRank_eq_zero_iff`,
  `PaperLib.Combinatorics.sliceRank_le_card_tensorSupport`,
  `PaperLib.Combinatorics.sliceRank_add_le`, `PaperLib.Combinatorics.sliceRank_sub_le`,
  `PaperLib.Combinatorics.sliceRank_neg`, `PaperLib.Combinatorics.sliceRank_restrict_le`,
  `PaperLib.Combinatorics.sliceRank_congr_equiv`.
* **Non-vacuity witnesses**: `PaperLib.Combinatorics.sliceRank_const_one`,
  `PaperLib.Combinatorics.sliceRank_const_one_finTwo_rat`,
  `PaperLib.Combinatorics.sliceRank_zero_finTwo_rat`.

## References

* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*,
  blog post, 2016.
* E. Naslund and W. F. Sawin, *Upper Bounds for Sunflower-Free Sets*, Forum of Mathematics,
  Sigma (2017), DOI: 10.1017/fms.2017.12.
* L. Milićević, *Polynomial bound for partition rank in terms of analytic rank*, Geometric
  and Functional Analysis (2019), DOI: 10.1007/s00039-019-00505-4.
* E. Naslund, *The partition rank of a tensor and k-right corners in Fqn*, Journal of
  Combinatorial Theory, Series A (2020), DOI: 10.1016/j.jcta.2019.105190.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  DOI: 10.1017/cbo9780511755149.
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Tensor Support, Restriction, and Coordinate Equivalence -/

section Support

variable {ι : Type*} {α : ι → Type*} {F : Type*} [Fintype ι] [∀ i, Fintype (α i)] [Zero F]

/-- The support of a finite-domain tensor `T : (∀ i, α i) → F` as the finite set of tuples where
`T` takes a nonzero value. -/
noncomputable def tensorSupport (T : (∀ i, α i) → F) : Finset (∀ i, α i) :=
  @Finset.filter (∀ i, α i) (fun x ↦ T x ≠ 0) (Classical.decPred _)
    (@Finset.univ (∀ i, α i) (@Pi.instFintype ι α (Classical.decEq ι) _ _))

lemma tensorSupport_def (T : (∀ i, α i) → F) :
    tensorSupport T =
      @Finset.filter (∀ i, α i) (fun x ↦ T x ≠ 0) (Classical.decPred _)
        (@Finset.univ (∀ i, α i) (@Pi.instFintype ι α (Classical.decEq ι) _ _)) := by rfl

@[simp, grind =] lemma mem_tensorSupport {T : (∀ i, α i) → F} {x : ∀ i, α i} :
    x ∈ tensorSupport T ↔ T x ≠ 0 := by
  rw [tensorSupport_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]

@[simp] lemma tensorSupport_zero : tensorSupport (0 : (∀ i, α i) → F) = ∅ := by
  ext x; simp only [mem_tensorSupport, Pi.zero_apply, ne_eq, not_true_eq_false, Finset.notMem_empty]

@[simp] lemma tensorSupport_eq_empty_iff {T : (∀ i, α i) → F} : tensorSupport T = ∅ ↔ T = 0 := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ tensorSupport_zero⟩
  by_contra hx
  exact Finset.notMem_empty x (h ▸ mem_tensorSupport.mpr hx)

end Support

section RestrictCongr

variable {ι : Type*} {α β : ι → Type*} {F : Type*}

/-- Restriction of a tensor `T : (∀ i, α i) → F` to a product of finite coordinate subsets
`X : ∀ i, Finset (α i)`. -/
def tensorRestrict (T : (∀ i, α i) → F) (X : ∀ i, Finset (α i)) : (∀ i, X i) → F :=
  fun x ↦ T (fun i ↦ (x i).1)

lemma tensorRestrict_def (T : (∀ i, α i) → F) (X : ∀ i, Finset (α i)) :
    tensorRestrict T X = fun x ↦ T (fun i ↦ (x i).1) := by rfl

@[simp, grind =] lemma tensorRestrict_apply (T : (∀ i, α i) → F) (X : ∀ i, Finset (α i))
    (x : ∀ i, X i) : tensorRestrict T X x = T (fun i ↦ (x i).1) := by rfl

@[simp] lemma tensorRestrict_zero [Zero F] (X : ∀ i, Finset (α i)) :
    tensorRestrict (0 : (∀ i, α i) → F) X = 0 := by rfl

@[simp] lemma tensorRestrict_add [Add F] (T₁ T₂ : (∀ i, α i) → F) (X : ∀ i, Finset (α i)) :
    tensorRestrict (T₁ + T₂) X = tensorRestrict T₁ X + tensorRestrict T₂ X := by rfl

@[simp] lemma tensorRestrict_sub [Sub F] (T₁ T₂ : (∀ i, α i) → F) (X : ∀ i, Finset (α i)) :
    tensorRestrict (T₁ - T₂) X = tensorRestrict T₁ X - tensorRestrict T₂ X := by rfl

@[simp] lemma tensorRestrict_neg [Neg F] (T : (∀ i, α i) → F) (X : ∀ i, Finset (α i)) :
    tensorRestrict (-T) X = -tensorRestrict T X := by rfl

/-- Pullback of a tensor `T : (∀ i, α i) → F` along a coordinatewise family of equivalences
`e : ∀ i, β i ≃ α i`. -/
def tensorCongrEquiv (e : ∀ i, β i ≃ α i) (T : (∀ i, α i) → F) : (∀ i, β i) → F :=
  fun x ↦ T (fun i ↦ e i (x i))

lemma tensorCongrEquiv_def (e : ∀ i, β i ≃ α i) (T : (∀ i, α i) → F) :
    tensorCongrEquiv e T = fun x ↦ T (fun i ↦ e i (x i)) := by rfl

@[simp, grind =] lemma tensorCongrEquiv_apply (e : ∀ i, β i ≃ α i) (T : (∀ i, α i) → F)
    (x : ∀ i, β i) : tensorCongrEquiv e T x = T (fun i ↦ e i (x i)) := by rfl

@[simp] lemma tensorCongrEquiv_symm_tensorCongrEquiv (e : ∀ i, β i ≃ α i) (T : (∀ i, α i) → F) :
    tensorCongrEquiv (fun i ↦ (e i).symm) (tensorCongrEquiv e T) = T := by
  funext x; simp only [tensorCongrEquiv_apply, Equiv.apply_symm_apply]

@[simp] lemma tensorCongrEquiv_tensorCongrEquiv_symm (e : ∀ i, β i ≃ α i) (T : (∀ i, β i) → F) :
    tensorCongrEquiv e (tensorCongrEquiv (fun i ↦ (e i).symm) T) = T := by
  funext x; simp only [tensorCongrEquiv_apply, Equiv.symm_apply_apply]

end RestrictCongr

/-! ### 2. Partition-Indexed Rank -/

section PartitionRankSemiring

variable {ι : Type*} {α : ι → Type*} {F : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring F]

/-- A tensor `T : (∀ i, α i) → F` has *rank one relative to a partition `P`* of `Finset.univ` if
it factors as a product of functions depending only on the coordinates in each part `J ∈ P.parts`.
-/
def HasPartRankOne (P : Finpartition (Finset.univ : Finset ι)) (T : (∀ i, α i) → F) : Prop :=
  ∃ a : ∀ J ∈ P.parts, ((j : J) → α j.1) → F,
    ∀ x, T x = ∏ J : P.parts, a J.1 J.2 (fun j ↦ x j.1)

lemma hasPartRankOne_def (P : Finpartition (Finset.univ : Finset ι)) (T : (∀ i, α i) → F) :
    HasPartRankOne P T =
      (∃ a : ∀ J ∈ P.parts, ((j : J) → α j.1) → F,
        ∀ x, T x = ∏ J : P.parts, a J.1 J.2 (fun j ↦ x j.1)) := by rfl

lemma hasPartRankOne_iff (P : Finpartition (Finset.univ : Finset ι)) (T : (∀ i, α i) → F) :
    HasPartRankOne P T ↔
      ∃ a : ∀ J ∈ P.parts, ((j : J) → α j.1) → F,
        ∀ x, T x = ∏ J : P.parts, a J.1 J.2 (fun j ↦ x j.1) := Iff.rfl

/-- Over a nonempty index set `ι`, the zero tensor has rank one relative to every partition `P`
of `Finset.univ`. -/
@[simp]
theorem hasPartRankOne_zero [Nonempty ι] (P : Finpartition (Finset.univ : Finset ι)) :
    HasPartRankOne P (0 : (∀ i, α i) → F) := by
  obtain ⟨J₀, hJ₀⟩ := P.parts_nonempty Finset.univ_nonempty.ne_empty
  exact ⟨fun _ _ _ ↦ 0, fun _ ↦ (Finset.prod_eq_zero (Finset.mem_univ ⟨J₀, hJ₀⟩) rfl).symm⟩

/-- Partition rank one is preserved under restriction to finite coordinate subsets. -/
theorem HasPartRankOne.restrict {P : Finpartition (Finset.univ : Finset ι)}
    {T : (∀ i, α i) → F} (hT : HasPartRankOne P T) (X : ∀ i, Finset (α i)) :
    HasPartRankOne P (tensorRestrict T X) := by
  obtain ⟨a, ha⟩ := hT
  exact ⟨fun J hJ y ↦ a J hJ (fun j ↦ (y j).1), fun x ↦ ha (fun i ↦ (x i).1)⟩

/-- Partition rank one is preserved under coordinatewise equivalences. -/
theorem HasPartRankOne.congr_equiv {β : ι → Type*}
    {P : Finpartition (Finset.univ : Finset ι)} {T : (∀ i, α i) → F}
    (hT : HasPartRankOne P T) (e : ∀ i, β i ≃ α i) :
    HasPartRankOne P (tensorCongrEquiv e T) := by
  obtain ⟨a, ha⟩ := hT
  exact ⟨fun J hJ y ↦ a J hJ (fun j ↦ e j.1 (y j)), fun x ↦ ha (fun i ↦ e i (x i))⟩

/-- Over a nonempty index set `ι`, every point-mass tensor `fun x ↦ if x = y then c else 0` has
rank one relative to every partition `P` of `Finset.univ`. -/
theorem hasPartRankOne_single [Nonempty ι] [DecidableEq (∀ i, α i)]
    (P : Finpartition (Finset.univ : Finset ι)) (y : ∀ i, α i) (c : F) :
    HasPartRankOne P (fun x ↦ if x = y then c else 0) := by
  classical
  obtain ⟨J₀, hJ₀⟩ := P.parts_nonempty Finset.univ_nonempty.ne_empty
  refine ⟨fun J _ z ↦ if z = (fun j : J ↦ y j.1) then (if J = J₀ then c else 1) else 0, fun x ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]; symm
    simpa only [↓reduceIte] using
      Finset.prod_eq_single_of_mem (⟨J₀, hJ₀⟩ : P.parts) (Finset.mem_univ _)
        (f := fun J : P.parts ↦ if J.1 = J₀ then c else 1) (fun J _ hJ ↦ by
          have hne : J.1 ≠ J₀ := fun h ↦ hJ (Subtype.ext h)
          simp only [hne, ↓reduceIte])
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ i : ι, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨J, hJ, hiJ⟩ := P.exists_mem (Finset.mem_univ i)
    have hsub : (fun j : J ↦ x j.1) ≠ (fun j : J ↦ y j.1) := fun h ↦ hi (congrFun h ⟨i, hiJ⟩)
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨J, hJ⟩ : P.parts))
      (by simp only [hsub, ↓reduceIte])).symm

/-- A tensor `T : (∀ i, α i) → F` has *`R`-partition rank at most `k`* if it is a sum of `k`
tensors, each of rank one relative to some partition in `R`. -/
def HasPartitionRankLe (R : Set (Finpartition (Finset.univ : Finset ι)))
    (T : (∀ i, α i) → F) (k : ℕ) : Prop :=
  ∃ (P : Fin k → Finpartition (Finset.univ : Finset ι)) (U : Fin k → (∀ i, α i) → F),
    (∀ r, P r ∈ R) ∧ (∀ r, HasPartRankOne (P r) (U r)) ∧ ∀ x, T x = ∑ r : Fin k, U r x

lemma hasPartitionRankLe_def (R : Set (Finpartition (Finset.univ : Finset ι)))
    (T : (∀ i, α i) → F) (k : ℕ) :
    HasPartitionRankLe R T k =
      (∃ (P : Fin k → Finpartition (Finset.univ : Finset ι)) (U : Fin k → (∀ i, α i) → F),
        (∀ r, P r ∈ R) ∧ (∀ r, HasPartRankOne (P r) (U r)) ∧
          ∀ x, T x = ∑ r : Fin k, U r x) := by rfl

lemma hasPartitionRankLe_iff (R : Set (Finpartition (Finset.univ : Finset ι)))
    (T : (∀ i, α i) → F) (k : ℕ) :
    HasPartitionRankLe R T k ↔
      ∃ (P : Fin k → Finpartition (Finset.univ : Finset ι)) (U : Fin k → (∀ i, α i) → F),
        (∀ r, P r ∈ R) ∧ (∀ r, HasPartRankOne (P r) (U r)) ∧ ∀ x, T x = ∑ r : Fin k, U r x :=
  Iff.rfl

@[simp]
lemma hasPartitionRankLe_zero_iff {R : Set (Finpartition (Finset.univ : Finset ι))}
    {T : (∀ i, α i) → F} : HasPartitionRankLe R T 0 ↔ T = 0 := by
  constructor
  · rintro ⟨_, _, _, _, hT⟩
    funext x
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply] using hT x
  · rintro rfl
    refine ⟨Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun x ↦ ?_⟩
    simp only [Pi.zero_apply, Finset.univ_eq_empty, Finset.sum_empty]

/-- Upward monotonicity of `HasPartitionRankLe` in the rank bound `k`, under `[Nonempty ι]` and
`R.Nonempty`. -/
theorem HasPartitionRankLe.mono_nat [Nonempty ι]
    {R : Set (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    {T : (∀ i, α i) → F} {k l : ℕ} (hT : HasPartitionRankLe R T k) (hkl : k ≤ l) :
    HasPartitionRankLe R T l := by
  obtain ⟨P, U, hP, hU, hsum⟩ := hT
  obtain ⟨P₀, hP₀⟩ := hR
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  refine ⟨Fin.addCases P (fun _ ↦ P₀), Fin.addCases U (fun _ ↦ 0), ?_, ?_, ?_⟩
  · exact fun r ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hP i)
      (fun _ ↦ by simpa only [Fin.addCases_right] using hP₀) r
  · exact fun r ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hU i)
      (fun _ ↦ by simpa only [Fin.addCases_right] using hasPartRankOne_zero P₀) r
  · intro x
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, Finset.sum_const_zero,
      add_zero, hsum x]

/-- Monotonicity of `HasPartitionRankLe` under enlarging the partition family `R`. -/
theorem HasPartitionRankLe.mono_family
    {R₁ R₂ : Set (Finpartition (Finset.univ : Finset ι))}
    {T : (∀ i, α i) → F} {k : ℕ} (hT : HasPartitionRankLe R₁ T k) (hR : R₁ ⊆ R₂) :
    HasPartitionRankLe R₂ T k := by
  obtain ⟨P, U, hP, hU, hsum⟩ := hT
  exact ⟨P, U, fun r ↦ hR (hP r), hU, hsum⟩

/-- Subadditivity of `HasPartitionRankLe` under tensor addition. -/
theorem HasPartitionRankLe.add
    {R : Set (Finpartition (Finset.univ : Finset ι))}
    {T₁ T₂ : (∀ i, α i) → F} {k₁ k₂ : ℕ}
    (h₁ : HasPartitionRankLe R T₁ k₁) (h₂ : HasPartitionRankLe R T₂ k₂) :
    HasPartitionRankLe R (T₁ + T₂) (k₁ + k₂) := by
  obtain ⟨P₁, U₁, hP₁, hU₁, hsum₁⟩ := h₁
  obtain ⟨P₂, U₂, hP₂, hU₂, hsum₂⟩ := h₂
  refine ⟨Fin.addCases P₁ P₂, Fin.addCases U₁ U₂, ?_, ?_, ?_⟩
  · exact fun r ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hP₁ i)
      (fun i ↦ by simpa only [Fin.addCases_right] using hP₂ i) r
  · exact fun r ↦ Fin.addCases (fun i ↦ by simpa only [Fin.addCases_left] using hU₁ i)
      (fun i ↦ by simpa only [Fin.addCases_right] using hU₂ i) r
  · intro x
    rw [Fin.sum_univ_add]
    simp only [Pi.add_apply, Fin.addCases_left, Fin.addCases_right, hsum₁, hsum₂]

/-- `HasPartitionRankLe` is preserved under restriction to finite coordinate subsets. -/
theorem HasPartitionRankLe.restrict {R : Set (Finpartition (Finset.univ : Finset ι))}
    {T : (∀ i, α i) → F} {k : ℕ} (hT : HasPartitionRankLe R T k) (X : ∀ i, Finset (α i)) :
    HasPartitionRankLe R (tensorRestrict T X) k := by
  obtain ⟨P, U, hP, hU, hsum⟩ := hT
  exact ⟨P, fun r ↦ tensorRestrict (U r) X, hP, fun r ↦ (hU r).restrict X,
    fun x ↦ hsum (fun i ↦ (x i).1)⟩

/-- `HasPartitionRankLe` is preserved under coordinatewise equivalences. -/
theorem HasPartitionRankLe.congr_equiv {β : ι → Type*}
    {R : Set (Finpartition (Finset.univ : Finset ι))} {T : (∀ i, α i) → F} {k : ℕ}
    (hT : HasPartitionRankLe R T k) (e : ∀ i, β i ≃ α i) :
    HasPartitionRankLe R (tensorCongrEquiv e T) k := by
  obtain ⟨P, U, hP, hU, hsum⟩ := hT
  exact ⟨P, fun r ↦ tensorCongrEquiv e (U r), hP, fun r ↦ (hU r).congr_equiv e,
    fun x ↦ hsum (fun i ↦ e i (x i))⟩

/-- Every finite-domain tensor over a nonempty index set has `R`-partition rank at most the
cardinality of its support whenever `R` is nonempty. -/
theorem hasPartitionRankLe_card_tensorSupport [Nonempty ι] [∀ i, Fintype (α i)]
    {R : Set (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    (T : (∀ i, α i) → F) :
    HasPartitionRankLe R T (tensorSupport T).card := by
  classical
  obtain ⟨P₀, hP₀⟩ := hR
  let e : Fin (tensorSupport T).card ≃ tensorSupport T := (tensorSupport T).equivFin.symm
  refine ⟨fun _ ↦ P₀, fun r x ↦ if x = (e r).1 then T (e r).1 else 0,
    fun _ ↦ hP₀, fun r ↦ hasPartRankOne_single P₀ (e r).1 (T (e r).1), fun x ↦ ?_⟩
  have hreidx :
      (∑ r : Fin (tensorSupport T).card, if x = (e r).1 then T (e r).1 else 0) =
        ∑ y ∈ tensorSupport T, if x = y then T y else 0 := by
    rw [Equiv.sum_comp e (fun y : tensorSupport T ↦ if x = y.1 then T y.1 else 0)]
    exact Finset.sum_coe_sort (tensorSupport T) (fun y ↦ if x = y then T y else 0)
  rw [hreidx, Finset.sum_ite_eq]
  by_cases hx : x ∈ tensorSupport T
  · simp only [hx, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    by_contra hTx
    exact hx (mem_tensorSupport.mpr hTx)

/-- The `R`-partition rank of a tensor `T : (∀ i, α i) → F`, defined as the least `k : ℕ`
such that `HasPartitionRankLe R T k` (totalized to `0` if no finite decomposition exists). -/
noncomputable def partitionRank (R : Set (Finpartition (Finset.univ : Finset ι)))
    (T : (∀ i, α i) → F) : ℕ :=
  sInf {k : ℕ | HasPartitionRankLe R T k}

lemma partitionRank_def (R : Set (Finpartition (Finset.univ : Finset ι)))
    (T : (∀ i, α i) → F) :
    partitionRank R T = sInf {k : ℕ | HasPartitionRankLe R T k} := by rfl

/-- Any witness `HasPartitionRankLe R T k` bounds `partitionRank R T` above by `k`. -/
theorem HasPartitionRankLe.partitionRank_le
    {R : Set (Finpartition (Finset.univ : Finset ι))} {T : (∀ i, α i) → F} {k : ℕ}
    (hT : HasPartitionRankLe R T k) : partitionRank R T ≤ k :=
  Nat.sInf_le hT

private lemma partitionRank_empty (T : (∀ i, α i) → F) :
    partitionRank (∅ : Set (Finpartition (Finset.univ : Finset ι))) T = 0 := by
  rw [partitionRank_def]
  by_cases hT : T = 0
  · subst hT; exact Nat.eq_zero_of_le_zero (Nat.sInf_le (hasPartitionRankLe_zero_iff.mpr rfl))
  · have hempty : {k : ℕ | HasPartitionRankLe (∅ : Set _) T k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      cases k with
      | zero => exact fun h ↦ hT (hasPartitionRankLe_zero_iff.mp h)
      | succ m => rintro ⟨P, _, hP, _, _⟩; exact hP 0
    rw [hempty, Nat.sInf_empty]

private lemma exists_hasPartitionRankLe [Nonempty ι] [∀ i, Finite (α i)]
    {R : Set (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    (T : (∀ i, α i) → F) : ({k : ℕ | HasPartitionRankLe R T k}).Nonempty := by
  have hfin : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  exact ⟨(tensorSupport T).card, hasPartitionRankLe_card_tensorSupport hR T⟩

/-- For a finite-domain tensor over a nonempty index set and a nonempty partition family `R`, the
infimum `partitionRank R T` is attained. -/
theorem hasPartitionRankLe_partitionRank [Nonempty ι] [∀ i, Finite (α i)]
    {R : Set (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    (T : (∀ i, α i) → F) :
    HasPartitionRankLe R T (partitionRank R T) :=
  Nat.sInf_mem (s := {k : ℕ | HasPartitionRankLe R T k}) (exists_hasPartitionRankLe hR T)

/-- Characterization of upper bounds on `partitionRank R T` for finite-domain tensors over a
nonempty index set and a nonempty partition family `R`. -/
theorem partitionRank_le_iff [Nonempty ι] [∀ i, Finite (α i)]
    {R : Set (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    {T : (∀ i, α i) → F} {k : ℕ} :
    partitionRank R T ≤ k ↔ HasPartitionRankLe R T k :=
  ⟨fun h ↦ (hasPartitionRankLe_partitionRank hR T).mono_nat hR h, fun h ↦ h.partitionRank_le⟩

/-- Characterization of lower bounds on `partitionRank R T` for finite-domain tensors over a
nonempty index set and a nonempty partition family `R`. -/
theorem le_partitionRank_iff [Nonempty ι] [∀ i, Finite (α i)]
    {R : Set (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    {T : (∀ i, α i) → F} {k : ℕ} :
    k ≤ partitionRank R T ↔ ∀ m, HasPartitionRankLe R T m → k ≤ m := by
  rw [partitionRank_def, le_csInf_iff (OrderBot.bddBelow _) (exists_hasPartitionRankLe hR T)]; rfl

/-- The zero tensor has `R`-partition rank `0` for every partition family `R`. -/
@[simp]
theorem partitionRank_zero (R : Set (Finpartition (Finset.univ : Finset ι))) :
    partitionRank R (0 : (∀ i, α i) → F) = 0 :=
  Nat.eq_zero_of_le_zero (hasPartitionRankLe_zero_iff.mpr rfl).partitionRank_le

/-- Over a nonempty index set, finite coordinate types, and a nonempty partition family `R`, a
tensor has `R`-partition rank `0` if and only if it is the zero tensor. -/
theorem partitionRank_eq_zero_iff [Nonempty ι] [∀ i, Finite (α i)]
    {R : Set (Finpartition (Finset.univ : Finset ι))} (hR : R.Nonempty)
    {T : (∀ i, α i) → F} : partitionRank R T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, partitionRank_le_iff hR, hasPartitionRankLe_zero_iff]

/-- The `R`-partition rank of a finite-domain tensor over a nonempty index set is at most the
cardinality of its support. -/
theorem partitionRank_le_card_tensorSupport [Nonempty ι] [∀ i, Fintype (α i)]
    (R : Set (Finpartition (Finset.univ : Finset ι))) (T : (∀ i, α i) → F) :
    partitionRank R T ≤ (tensorSupport T).card := by
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp only [partitionRank_empty, Nat.zero_le]
  · exact (hasPartitionRankLe_card_tensorSupport hR T).partitionRank_le

/-- Enlarging a nonempty partition family `R₁ ⊆ R₂` can only decrease the partition rank of a
finite-domain tensor over a nonempty index set. -/
theorem partitionRank_mono_family [Nonempty ι] [∀ i, Finite (α i)]
    {R₁ R₂ : Set (Finpartition (Finset.univ : Finset ι))}
    (hR₁ : R₁.Nonempty) (hR : R₁ ⊆ R₂) (T : (∀ i, α i) → F) :
    partitionRank R₂ T ≤ partitionRank R₁ T :=
  ((hasPartitionRankLe_partitionRank hR₁ T).mono_family hR).partitionRank_le

/-- Subadditivity of `partitionRank` under addition for finite-domain tensors over a nonempty
index set. -/
theorem partitionRank_add_le [Nonempty ι] [∀ i, Finite (α i)]
    (R : Set (Finpartition (Finset.univ : Finset ι))) (T₁ T₂ : (∀ i, α i) → F) :
    partitionRank R (T₁ + T₂) ≤ partitionRank R T₁ + partitionRank R T₂ := by
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp only [partitionRank_empty, add_zero, le_refl]
  · exact ((hasPartitionRankLe_partitionRank hR T₁).add
      (hasPartitionRankLe_partitionRank hR T₂)).partitionRank_le

/-- Restriction to finite coordinate subsets cannot increase `partitionRank` for finite-domain
tensors over a nonempty index set. -/
theorem partitionRank_restrict_le [Nonempty ι] [∀ i, Finite (α i)]
    (R : Set (Finpartition (Finset.univ : Finset ι)))
    (T : (∀ i, α i) → F) (X : ∀ i, Finset (α i)) :
    partitionRank R (tensorRestrict T X) ≤ partitionRank R T := by
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp only [partitionRank_empty, le_refl]
  · exact ((hasPartitionRankLe_partitionRank hR T).restrict X).partitionRank_le

/-- Coordinatewise equivalences preserve `partitionRank`. -/
theorem partitionRank_congr_equiv {β : ι → Type*}
    (R : Set (Finpartition (Finset.univ : Finset ι)))
    (e : ∀ i, β i ≃ α i) (T : (∀ i, α i) → F) :
    partitionRank R (tensorCongrEquiv e T) = partitionRank R T := by
  simp only [partitionRank_def]; congr 1; ext k; simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr_equiv e⟩
  simpa only [tensorCongrEquiv_symm_tensorCongrEquiv] using h.congr_equiv (fun i ↦ (e i).symm)

end PartitionRankSemiring

section PartitionRankRing

variable {ι : Type*} {α : ι → Type*} {F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]

/-- Over a nonempty index set and a commutative ring, negation preserves `HasPartRankOne`. -/
theorem HasPartRankOne.neg [Nonempty ι]
    {P : Finpartition (Finset.univ : Finset ι)} {T : (∀ i, α i) → F}
    (hT : HasPartRankOne P T) : HasPartRankOne P (-T) := by
  classical
  obtain ⟨a, ha⟩ := hT
  obtain ⟨J₀, hJ₀⟩ := P.parts_nonempty Finset.univ_nonempty.ne_empty
  refine ⟨fun J hJ z ↦ if J = J₀ then -a J hJ z else a J hJ z, fun x ↦ ?_⟩
  rw [Pi.neg_apply, ha x,
    ← Finset.mul_prod_erase Finset.univ (fun J : P.parts ↦ a J.1 J.2 (fun j ↦ x j.1))
      (Finset.mem_univ ⟨J₀, hJ₀⟩),
    ← Finset.mul_prod_erase Finset.univ
      (fun J : P.parts ↦ if J.1 = J₀ then -a J.1 J.2 (fun j ↦ x j.1)
        else a J.1 J.2 (fun j ↦ x j.1))
      (Finset.mem_univ ⟨J₀, hJ₀⟩)]
  simp only [↓reduceIte, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun J hJ ↦ ?_
  have hne : J.1 ≠ J₀ := fun h ↦ (Finset.ne_of_mem_erase hJ) (Subtype.ext h)
  simp only [hne, ↓reduceIte]

/-- Over a nonempty index set and a commutative ring, negation preserves `HasPartitionRankLe`. -/
theorem HasPartitionRankLe.neg [Nonempty ι]
    {R : Set (Finpartition (Finset.univ : Finset ι))}
    {T : (∀ i, α i) → F} {k : ℕ} (hT : HasPartitionRankLe R T k) :
    HasPartitionRankLe R (-T) k := by
  obtain ⟨P, U, hP, hU, hsum⟩ := hT
  refine ⟨P, fun r ↦ -U r, hP, fun r ↦ (hU r).neg, fun x ↦ ?_⟩
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum x]

/-- Over a nonempty index set and a commutative ring, `HasPartitionRankLe` is subadditive under
subtraction. -/
theorem HasPartitionRankLe.sub [Nonempty ι]
    {R : Set (Finpartition (Finset.univ : Finset ι))}
    {T₁ T₂ : (∀ i, α i) → F} {k₁ k₂ : ℕ}
    (h₁ : HasPartitionRankLe R T₁ k₁) (h₂ : HasPartitionRankLe R T₂ k₂) :
    HasPartitionRankLe R (T₁ - T₂) (k₁ + k₂) :=
  sub_eq_add_neg T₁ T₂ ▸ h₁.add h₂.neg

/-- Over a nonempty index set and a commutative ring, negation preserves `partitionRank`. -/
theorem partitionRank_neg [Nonempty ι]
    (R : Set (Finpartition (Finset.univ : Finset ι))) (T : (∀ i, α i) → F) :
    partitionRank R (-T) = partitionRank R T := by
  simp only [partitionRank_def]; congr 1; ext k; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h ↦ neg_neg T ▸ h.neg, fun h ↦ h.neg⟩

/-- Over a nonempty index set and a commutative ring, `partitionRank` is subadditive under
subtraction for finite-domain tensors. -/
theorem partitionRank_sub_le [Nonempty ι] [∀ i, Finite (α i)]
    (R : Set (Finpartition (Finset.univ : Finset ι))) (T₁ T₂ : (∀ i, α i) → F) :
    partitionRank R (T₁ - T₂) ≤ partitionRank R T₁ + partitionRank R T₂ := by
  rw [sub_eq_add_neg, ← partitionRank_neg R T₂]
  exact partitionRank_add_le R T₁ (-T₂)

end PartitionRankRing

/-! ### 3. Slice Partitions and Slice Rank -/

/-- The family of slice partitions of `Finset.univ : Finset ι`, consisting of all two-part
partitions `{{j}, {j}ᶜ}` isolating a single coordinate `j : ι`. -/
def slicePartitions (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Finpartition (Finset.univ : Finset ι)) :=
  {P | ∃ j : ι, P.parts = {{j}, ({j} : Finset ι)ᶜ}}

lemma slicePartitions_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    slicePartitions ι = {P | ∃ j : ι, P.parts = {{j}, ({j} : Finset ι)ᶜ}} := by rfl

section SlicePartitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[grind =]
lemma mem_slicePartitions_iff {P : Finpartition (Finset.univ : Finset ι)} :
    P ∈ slicePartitions ι ↔ ∃ j : ι, P.parts = {{j}, ({j} : Finset ι)ᶜ} := Iff.rfl

/-- Whenever `2 ≤ Fintype.card ι`, every coordinate `j : ι` defines a slice partition in
`slicePartitions ι` with parts `{{j}, {j}ᶜ}`. -/
theorem exists_mem_slicePartitions (hcard : 2 ≤ Fintype.card ι) (j : ι) :
    ∃ P ∈ slicePartitions ι, P.parts = {{j}, ({j} : Finset ι)ᶜ} := by
  have hcompl_ne : ({j} : Finset ι)ᶜ ≠ ∅ := by
    obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j
    exact Finset.Nonempty.ne_empty ⟨i, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hij)⟩
  refine ⟨{ parts := {{j}, ({j} : Finset ι)ᶜ}
            supIndep := Set.PairwiseDisjoint.supIndep fun u hu v hv huv ↦ ?_
            sup_parts := by
              rw [Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq, Finset.union_compl]
            bot_notMem := ?_ }, ⟨j, rfl⟩, rfl⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact absurd rfl huv | exact disjoint_compl_right | exact disjoint_compl_left
  · simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty j).symm, hcompl_ne.symm⟩

/-- The slice partition family `slicePartitions ι` is nonempty whenever `2 ≤ Fintype.card ι`. -/
theorem slicePartitions_nonempty (hcard : 2 ≤ Fintype.card ι) : (slicePartitions ι).Nonempty := by
  obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P, hP, _⟩ := exists_mem_slicePartitions hcard j; exact ⟨P, hP⟩

private lemma slicePartitions_eq_empty_of_lt (hcard : Fintype.card ι < 2) :
    slicePartitions ι = ∅ := by
  ext P; simp only [mem_slicePartitions_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j hP
  have hmem : ({j} : Finset ι)ᶜ ∈ P.parts := by
    rw [hP]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hmem)
  have hij : i ≠ j := Finset.notMem_singleton.mp (Finset.mem_compl.mp hi)
  have hle := Finset.card_le_card (Finset.subset_univ ({i, j} : Finset ι))
  rw [Finset.card_pair hij, Finset.card_univ] at hle; omega

end SlicePartitions

section SliceRankSemiring

variable {ι : Type*} {α : ι → Type*} {F : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring F]

/-- Tao's slice rank of a tensor `T : (∀ i, α i) → F`, defined as the partition-indexed rank
relative to `slicePartitions ι`. -/
noncomputable def sliceRank (T : (∀ i, α i) → F) : ℕ :=
  partitionRank (slicePartitions ι) T

lemma sliceRank_def (T : (∀ i, α i) → F) :
    sliceRank T = partitionRank (slicePartitions ι) T := by rfl

/-- A tensor has rank one relative to the slice partition `P` with parts `{{j}, {j}ᶜ}` if and
only if it factors as `f (x j) * g (fun i : {i // i ≠ j} ↦ x i.1)`. -/
theorem hasPartRankOne_slice_iff {j : ι} {P : Finpartition (Finset.univ : Finset ι)}
    (hP : P.parts = {{j}, ({j} : Finset ι)ᶜ}) (T : (∀ i, α i) → F) :
    HasPartRankOne P T ↔
      ∃ (f : α j → F) (g : ((i : {i : ι // i ≠ j}) → α i.1) → F),
        ∀ x, T x = f (x j) * g (fun i ↦ x i.1) := by
  have hJ₁ : ({j} : Finset ι) ∈ P.parts := hP ▸ Finset.mem_insert_self _ _
  have hJ₂ : ({j} : Finset ι)ᶜ ∈ P.parts := by
    rw [hP]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hne : ({j} : Finset ι) ≠ ({j} : Finset ι)ᶜ := fun heq ↦
    Finset.notMem_singleton.mp (Finset.mem_compl.mp (heq ▸ Finset.mem_singleton_self j)) rfl
  have hneSub : (⟨{j}, hJ₁⟩ : P.parts) ≠ ⟨({j} : Finset ι)ᶜ, hJ₂⟩ := fun h ↦
    hne (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset P.parts) = {⟨{j}, hJ₁⟩, ⟨({j} : Finset ι)ᶜ, hJ₂⟩} := by
    ext ⟨K, hK⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (show K ∈ ({{j}, ({j} : Finset ι)ᶜ} : Finset (Finset ι)) from hP ▸ hK)
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun u ↦ a {j} hJ₁ (fun k ↦ (Finset.mem_singleton.mp k.2).symm ▸ u),
      fun z ↦ a ({j} : Finset ι)ᶜ hJ₂
        (fun k ↦ z ⟨k.1, Finset.notMem_singleton.mp (Finset.mem_compl.mp k.2)⟩),
      fun x ↦ ?_⟩
    rw [ha x, huniv, Finset.prod_pair hneSub]
    congr 2; funext ⟨k, hk⟩; obtain rfl : k = j := Finset.mem_singleton.mp hk; rfl
  · rintro ⟨f, g, hfg⟩
    refine ⟨fun J hJ y ↦
      if h1 : J = {j} then f (y ⟨j, h1.symm ▸ Finset.mem_singleton_self j⟩)
      else
        have h2 : J = ({j} : Finset ι)ᶜ := by
          have hJ' : J ∈ ({{j}, ({j} : Finset ι)ᶜ} : Finset (Finset ι)) := hP ▸ hJ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'
          exact hJ'.resolve_left h1
        g (fun i ↦ y ⟨i.1, h2.symm ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr i.2)⟩),
      fun x ↦ ?_⟩
    rw [huniv, Finset.prod_pair hneSub, hfg x]; simp only [↓reduceDIte, hne.symm]

/-- Explicit slice-decomposition characterization of `HasPartitionRankLe (slicePartitions ι) T k`
for `2 ≤ Fintype.card ι`. -/
theorem hasSliceRankLe_iff (hcard : 2 ≤ Fintype.card ι) (T : (∀ i, α i) → F) (k : ℕ) :
    HasPartitionRankLe (slicePartitions ι) T k ↔
      ∃ (j : Fin k → ι) (f : ∀ r : Fin k, α (j r) → F)
        (g : ∀ r : Fin k, ((i : {i : ι // i ≠ j r}) → α i.1) → F),
        ∀ x, T x = ∑ r : Fin k, f r (x (j r)) * g r (fun i ↦ x i.1) := by
  constructor
  · rintro ⟨P, U, hP, hU, hsum⟩
    have hdecomp : ∀ r : Fin k,
        ∃ (j : ι) (f : α j → F) (g : ((i : {i : ι // i ≠ j}) → α i.1) → F),
          ∀ x, U r x = f (x j) * g (fun i ↦ x i.1) := fun r ↦ by
      obtain ⟨j, hj⟩ := mem_slicePartitions_iff.mp (hP r)
      obtain ⟨f, g, hfg⟩ := (hasPartRankOne_slice_iff hj (U r)).mp (hU r)
      exact ⟨j, f, g, hfg⟩
    choose j f g hfg using hdecomp
    exact ⟨j, f, g, fun x ↦ (hsum x).trans (Finset.sum_congr rfl fun r _ ↦ hfg r x)⟩
  · rintro ⟨j, f, g, hsum⟩
    choose P hPmem hPparts using fun r : Fin k ↦ exists_mem_slicePartitions hcard (j r)
    exact ⟨P, fun r x ↦ f r (x (j r)) * g r (fun i ↦ x i.1), hPmem,
      fun r ↦ (hasPartRankOne_slice_iff (hPparts r) _).mpr ⟨f r, g r, fun _ ↦ rfl⟩, hsum⟩

/-- For `2 ≤ Fintype.card ι` and finite coordinate types, the slice rank infimum is attained. -/
theorem hasPartitionRankLe_sliceRank [∀ i, Finite (α i)]
    (hcard : 2 ≤ Fintype.card ι) (T : (∀ i, α i) → F) :
    HasPartitionRankLe (slicePartitions ι) T (sliceRank T) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact hasPartitionRankLe_partitionRank (slicePartitions_nonempty hcard) T

/-- Characterization of upper bounds on `sliceRank T` for `2 ≤ Fintype.card ι` and finite
coordinate types. -/
theorem sliceRank_le_iff [∀ i, Finite (α i)] (hcard : 2 ≤ Fintype.card ι)
    {T : (∀ i, α i) → F} {k : ℕ} :
    sliceRank T ≤ k ↔ HasPartitionRankLe (slicePartitions ι) T k := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact partitionRank_le_iff (slicePartitions_nonempty hcard)

/-- Characterization of lower bounds on `sliceRank T` for `2 ≤ Fintype.card ι` and finite
coordinate types. -/
theorem le_sliceRank_iff [∀ i, Finite (α i)] (hcard : 2 ≤ Fintype.card ι)
    {T : (∀ i, α i) → F} {k : ℕ} :
    k ≤ sliceRank T ↔ ∀ m, HasPartitionRankLe (slicePartitions ι) T m → k ≤ m := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact le_partitionRank_iff (slicePartitions_nonempty hcard)

/-- The zero tensor has slice rank `0`. -/
@[simp]
theorem sliceRank_zero : sliceRank (0 : (∀ i, α i) → F) = 0 :=
  partitionRank_zero (slicePartitions ι)

/-- For `2 ≤ Fintype.card ι` and finite coordinate types, a tensor has slice rank `0` if and only
if it is the zero tensor. -/
theorem sliceRank_eq_zero_iff [∀ i, Finite (α i)] (hcard : 2 ≤ Fintype.card ι)
    {T : (∀ i, α i) → F} : sliceRank T = 0 ↔ T = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact partitionRank_eq_zero_iff (slicePartitions_nonempty hcard)

/-- The slice rank of a finite-domain tensor is at most the cardinality of its support. -/
theorem sliceRank_le_card_tensorSupport [∀ i, Fintype (α i)] (T : (∀ i, α i) → F) :
    sliceRank T ≤ (tensorSupport T).card := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact partitionRank_le_card_tensorSupport (slicePartitions ι) T
  · have hEmpty : slicePartitions ι = ∅ := slicePartitions_eq_empty_of_lt (by omega)
    rw [sliceRank_def, hEmpty, partitionRank_empty]; exact Nat.zero_le _

/-- Subadditivity of `sliceRank` under addition for finite-domain tensors. -/
theorem sliceRank_add_le [∀ i, Finite (α i)] (T₁ T₂ : (∀ i, α i) → F) :
    sliceRank (T₁ + T₂) ≤ sliceRank T₁ + sliceRank T₂ := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact partitionRank_add_le (slicePartitions ι) T₁ T₂
  · have hEmpty : slicePartitions ι = ∅ := slicePartitions_eq_empty_of_lt (by omega)
    simp only [sliceRank_def, hEmpty, partitionRank_empty, add_zero, le_refl]

/-- Restriction to finite coordinate subsets cannot increase `sliceRank` for finite-domain
tensors. -/
theorem sliceRank_restrict_le [∀ i, Finite (α i)] (T : (∀ i, α i) → F) (X : ∀ i, Finset (α i)) :
    sliceRank (tensorRestrict T X) ≤ sliceRank T := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact partitionRank_restrict_le (slicePartitions ι) T X
  · have hEmpty : slicePartitions ι = ∅ := slicePartitions_eq_empty_of_lt (by omega)
    simp only [sliceRank_def, hEmpty, partitionRank_empty, le_refl]

/-- Coordinatewise equivalences preserve `sliceRank`. -/
theorem sliceRank_congr_equiv {β : ι → Type*} (e : ∀ i, β i ≃ α i) (T : (∀ i, α i) → F) :
    sliceRank (tensorCongrEquiv e T) = sliceRank T :=
  partitionRank_congr_equiv (slicePartitions ι) e T

end SliceRankSemiring

section SliceRankRing
variable {ι : Type*} {α : ι → Type*} {F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]

/-- Negation preserves `sliceRank` over a commutative ring. -/
theorem sliceRank_neg (T : (∀ i, α i) → F) : sliceRank (-T) = sliceRank T := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact partitionRank_neg (slicePartitions ι) T
  · have hEmpty : slicePartitions ι = ∅ := slicePartitions_eq_empty_of_lt (by omega)
    simp only [sliceRank_def, hEmpty, partitionRank_empty]

/-- Subadditivity of `sliceRank` under subtraction for finite-domain tensors over a commutative
ring. -/
theorem sliceRank_sub_le [∀ i, Finite (α i)] (T₁ T₂ : (∀ i, α i) → F) :
    sliceRank (T₁ - T₂) ≤ sliceRank T₁ + sliceRank T₂ := by
  rw [sub_eq_add_neg, ← sliceRank_neg T₂]; exact sliceRank_add_le T₁ (-T₂)

end SliceRankRing

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- On at least two coordinates with nonempty coordinate types over a nontrivial commutative
semiring, the constant-one tensor has slice rank `1`. -/
theorem sliceRank_const_one {ι : Type*} {α : ι → Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Nonempty (α i)]
    [CommSemiring F] [Nontrivial F] (hcard : 2 ≤ Fintype.card ι) :
    sliceRank (fun _ : (∀ i, α i) ↦ (1 : F)) = 1 := by
  have h1 : HasPartitionRankLe (slicePartitions ι) (fun _ : (∀ i, α i) ↦ (1 : F)) 1 := by
    obtain ⟨P, hP⟩ := slicePartitions_nonempty hcard
    refine ⟨fun _ ↦ P, fun _ _ ↦ 1, fun _ ↦ hP,
      fun _ ↦ ⟨fun _ _ _ ↦ 1, fun _ ↦ by simp only [Finset.prod_const_one]⟩,
      fun _ ↦ by simp only [Fin.sum_univ_one]⟩
  apply le_antisymm h1.partitionRank_le
  rw [partitionRank_def]
  refine le_csInf ⟨1, h1⟩ fun m hm ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have hzero : (fun _ : (∀ i, α i) ↦ (1 : F)) = 0 := hasPartitionRankLe_zero_iff.mp hm
    have h10 : (1 : F) = 0 :=
      congrFun hzero (fun i ↦ Classical.choice (inferInstance : Nonempty (α i)))
    exact absurd h10 one_ne_zero
  · exact hpos

/-- Concrete non-vacuity witness: the constant-one tensor on `Fin 2 → Fin 2` over `ℚ` has slice
rank `1`. -/
theorem sliceRank_const_one_finTwo_rat : sliceRank (fun _ : Fin 2 → Fin 2 ↦ (1 : ℚ)) = 1 :=
  sliceRank_const_one (by decide : 2 ≤ Fintype.card (Fin 2))

/-- Concrete witness: the zero tensor on `Fin 2 → Fin 2` over `ℚ` has slice rank `0`. -/
theorem sliceRank_zero_finTwo_rat : sliceRank (0 : (Fin 2 → Fin 2) → ℚ) = 0 :=
  sliceRank_zero

end Witnesses
end PaperLib.Combinatorics
