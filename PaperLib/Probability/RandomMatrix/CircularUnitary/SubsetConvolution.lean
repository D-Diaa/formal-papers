/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.CircularUnitary.DiaconisShahshahani

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Subset Convolution Algebra, Exponential/Logarithm, and Amitsur's Determinant-Trace Identity

This module develops the finite subset convolution `ℂ`-algebra `ProbabilityTheory.SubsetAlgebra S`
on subsets of a finite ground set `S : Finset α`, its truncated exponential and logarithm maps
`subExp` and `subLogOneAdd`, their partition and set-cumulant expansions, the polynomial Jacobi
determinant derivative formula, and Amitsur's identity expressing `det (1 + B)` as the subset
exponential of alternating trace power sums for matrices with nilpotent entries.

## Main declarations

* **Subset convolution algebra**: `ProbabilityTheory.SubsetAlgebra`, `SubsetAlgebra.eval`,
  `SubsetAlgebra.ofFun`, `SubsetAlgebra.eval_of_subset`, `SubsetAlgebra.eval_eq_zero_of_not_subset`,
  `SubsetAlgebra.eval_ofFun`, `SubsetAlgebra.ext_eval`, `SubsetAlgebra.instCommRing`,
  `SubsetAlgebra.instAlgebra`, `SubsetAlgebra.eval_zero`, `SubsetAlgebra.eval_one`,
  `SubsetAlgebra.eval_algebraMap`, `SubsetAlgebra.eval_add`, `SubsetAlgebra.eval_neg`,
  `SubsetAlgebra.eval_sub`, `SubsetAlgebra.eval_smul`, `SubsetAlgebra.eval_mul`,
  `SubsetAlgebra.eval_mul_of_mem`, `SubsetAlgebra.eval_pow_eq_zero_of_lt`,
  `SubsetAlgebra.pow_succ_card_eq_zero`.
* **Singleton generators**: `SubsetAlgebra.single`, `SubsetAlgebra.eval_single`,
  `SubsetAlgebra.single_mul_single`, `SubsetAlgebra.prod_one_add_smul_single`.
* **Truncated exponential, logarithm, and cumulant bridge**: `SubsetAlgebra.subExp`,
  `SubsetAlgebra.subExp_def`, `SubsetAlgebra.subLogOneAdd`, `SubsetAlgebra.subLogOneAdd_def`,
  `SubsetAlgebra.subExp_zero`, `SubsetAlgebra.subExp_add`, `SubsetAlgebra.subLogOneAdd_subExp`,
  `SubsetAlgebra.subExp_subLogOneAdd`, `SubsetAlgebra.eval_subExp_eq_sum_finpartition`,
  `SubsetAlgebra.eval_subLogOneAdd_eq_setCumulantℂ`.
* **Jacobi derivative and Amitsur's identity**: `Matrix.derivative_det`,
  `ProbabilityTheory.det_one_add_eq_subExp_sum_trace_pow`,
  `ProbabilityTheory.subLogOneAdd_det_one_add_eq_sum_trace_pow`,
  `ProbabilityTheory.det_one_add_two_witness`.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

/-! ### 1. The Subset Convolution Algebra -/

section SubsetAlgebraDef

variable {α : Type*}

/-- The finite subset convolution `ℂ`-algebra on subsets of `S : Finset α`, with elements
represented by functions on `{I : Finset α // I ⊆ S}` and multiplication given by disjoint subset
convolution. -/
@[ext]
structure SubsetAlgebra (S : Finset α) where
  /-- The underlying map assigning a complex value to each subset `I ⊆ S`. -/
  toFun : {I : Finset α // I ⊆ S} → ℂ

namespace SubsetAlgebra

/-- Evaluate `a : SubsetAlgebra S` at `I : Finset α`, returning `0` when `¬ I ⊆ S`. -/
noncomputable def eval {S : Finset α} (a : SubsetAlgebra S) (I : Finset α) : ℂ := by
  classical
  exact if h : I ⊆ S then a.toFun ⟨I, h⟩ else 0

/-- Evaluation of `a : SubsetAlgebra S` on a subset `I ⊆ S`. -/
@[grind =]
theorem eval_of_subset {S : Finset α} (a : SubsetAlgebra S) {I : Finset α} (h : I ⊆ S) :
    a.eval I = a.toFun ⟨I, h⟩ := by
  classical
  change (if h' : I ⊆ S then a.toFun ⟨I, h'⟩ else 0) = a.toFun ⟨I, h⟩
  split_ifs; rfl

/-- Evaluation of `a : SubsetAlgebra S` vanishes outside subsets of `S`. -/
@[simp, grind =]
theorem eval_eq_zero_of_not_subset {S : Finset α} (a : SubsetAlgebra S) {I : Finset α}
    (h : ¬ I ⊆ S) : a.eval I = 0 := by
  classical
  change (if h' : I ⊆ S then a.toFun ⟨I, h'⟩ else 0) = 0
  split_ifs; rfl

/-- Construct an element of `SubsetAlgebra S` by restricting `f : Finset α → ℂ` to subsets of
`S`. -/
def ofFun (S : Finset α) (f : Finset α → ℂ) : SubsetAlgebra S := ⟨fun I ↦ f I.1⟩

/-- Evaluation of `ofFun S f` on a subset `I ⊆ S` agrees with `f I`. -/
@[simp, grind =]
theorem eval_ofFun {S : Finset α} (f : Finset α → ℂ) {I : Finset α} (h : I ⊆ S) :
    (ofFun S f).eval I = f I := by
  rw [eval_of_subset _ h]; rfl

/-- Extensionality for `SubsetAlgebra S` in terms of `eval` on subsets `I ⊆ S`. -/
theorem ext_eval {S : Finset α} {a b : SubsetAlgebra S}
    (h : ∀ I ⊆ S, a.eval I = b.eval I) : a = b := by
  ext ⟨I, hI⟩; simpa [eval_of_subset _ hI] using h I hI

end SubsetAlgebra

end SubsetAlgebraDef

/-! ### 2. Commutative Ring and `ℂ`-Algebra Structure -/

namespace SubsetAlgebra

section AlgebraInstances

variable {α : Type*} {S : Finset α}

/-- Zero element of `SubsetAlgebra S`. -/
instance instZero (S : Finset α) : Zero (SubsetAlgebra S) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Multiplicative identity of `SubsetAlgebra S`, supported on `∅` with value `1`. -/
noncomputable instance instOne (S : Finset α) : One (SubsetAlgebra S) where
  one := by classical exact ofFun S (fun I ↦ if I = ∅ then 1 else 0)

/-- Pointwise addition on `SubsetAlgebra S`. -/
instance instAdd (S : Finset α) : Add (SubsetAlgebra S) :=
  ⟨fun a b ↦ ⟨fun I ↦ a.toFun I + b.toFun I⟩⟩

/-- Pointwise negation on `SubsetAlgebra S`. -/
instance instNeg (S : Finset α) : Neg (SubsetAlgebra S) := ⟨fun a ↦ ⟨fun I ↦ -a.toFun I⟩⟩

/-- Pointwise subtraction on `SubsetAlgebra S`. -/
instance instSub (S : Finset α) : Sub (SubsetAlgebra S) :=
  ⟨fun a b ↦ ⟨fun I ↦ a.toFun I - b.toFun I⟩⟩

/-- Pointwise scalar multiplication by `ℂ` on `SubsetAlgebra S`. -/
instance instSMul (S : Finset α) : SMul ℂ (SubsetAlgebra S) := ⟨fun c a ↦ ⟨fun I ↦ c * a.toFun I⟩⟩

/-- Subset convolution multiplication on `SubsetAlgebra S`:
`(a * b).eval I = ∑ J ∈ I.powerset, a.eval J * b.eval (I \ J)`. -/
noncomputable instance instMul (S : Finset α) : Mul (SubsetAlgebra S) where
  mul a b := by classical exact ⟨fun I ↦ ∑ J ∈ I.1.powerset, a.eval J * b.eval (I.1 \ J)⟩

@[simp, grind =]
theorem eval_zero (I : Finset α) : (0 : SubsetAlgebra S).eval I = 0 := by
  by_cases hI : I ⊆ S
  · rw [eval_of_subset _ hI]; rfl
  · exact eval_eq_zero_of_not_subset _ hI

@[simp, grind =]
theorem eval_add (a b : SubsetAlgebra S) (I : Finset α) :
    (a + b).eval I = a.eval I + b.eval I := by
  by_cases hI : I ⊆ S
  · rw [eval_of_subset _ hI, eval_of_subset _ hI, eval_of_subset _ hI]; rfl
  · simp [eval_eq_zero_of_not_subset _ hI]

@[simp, grind =]
theorem eval_neg (a : SubsetAlgebra S) (I : Finset α) : (-a).eval I = -a.eval I := by
  by_cases hI : I ⊆ S <;>
    [(rw [eval_of_subset _ hI, eval_of_subset _ hI]; rfl); simp [eval_eq_zero_of_not_subset _ hI]]

@[simp, grind =]
theorem eval_sub (a b : SubsetAlgebra S) (I : Finset α) :
    (a - b).eval I = a.eval I - b.eval I := by
  by_cases hI : I ⊆ S
  · rw [eval_of_subset _ hI, eval_of_subset _ hI, eval_of_subset _ hI]; rfl
  · simp [eval_eq_zero_of_not_subset _ hI]

@[simp, grind =]
theorem eval_smul (c : ℂ) (a : SubsetAlgebra S) (I : Finset α) :
    (c • a).eval I = c * a.eval I := by
  by_cases hI : I ⊆ S <;>
    [(rw [eval_of_subset _ hI, eval_of_subset _ hI]; rfl); simp [eval_eq_zero_of_not_subset _ hI]]

/-- Evaluation of `1 : SubsetAlgebra S` at `∅` equals `1`. -/
theorem eval_one_empty : (1 : SubsetAlgebra S).eval ∅ = 1 := by
  classical
  rw [eval_of_subset _ (Finset.empty_subset S)]
  change (if (∅ : Finset α) = ∅ then (1 : ℂ) else 0) = 1; simp

/-- Evaluation of `1 : SubsetAlgebra S` at a nonempty finset equals `0`. -/
theorem eval_one_of_ne_empty {I : Finset α} (hI : I ≠ ∅) : (1 : SubsetAlgebra S).eval I = 0 := by
  classical
  by_cases hsub : I ⊆ S
  · rw [eval_of_subset _ hsub]
    change (if I = ∅ then (1 : ℂ) else 0) = 0; simp [hI]
  · exact eval_eq_zero_of_not_subset _ hsub

@[simp, grind =]
theorem eval_one [DecidableEq α] (I : Finset α) :
    (1 : SubsetAlgebra S).eval I = if I = ∅ then 1 else 0 := by
  by_cases hI : I = ∅
  · subst hI; rw [eval_one_empty]; simp
  · rw [eval_one_of_ne_empty hI]; simp [hI]

/-- Subset convolution evaluation for `a * b` on `I ⊆ S`. -/
theorem eval_mul_of_mem [DecidableEq α] (a b : SubsetAlgebra S) {I : Finset α} (hI : I ⊆ S) :
    (a * b).eval I = ∑ J ∈ I.powerset, a.eval J * b.eval (I \ J) := by
  rw [eval_of_subset _ hI]
  change (∑ J ∈ I.powerset, a.eval J * b.eval _) = _
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hs : @SDiff.sdiff (Finset α) (@Finset.instSDiff α (Classical.decEq α)) I J = I \ J := by
    ext x; simp
  rw [hs]

/-- Subset convolution evaluation for `a * b` at any finset `I`. -/
theorem eval_mul [DecidableEq α] (a b : SubsetAlgebra S) (I : Finset α) :
    (a * b).eval I = ∑ J ∈ I.powerset, a.eval J * b.eval (I \ J) := by
  by_cases hI : I ⊆ S
  · exact eval_mul_of_mem a b hI
  · rw [eval_eq_zero_of_not_subset _ hI]; symm
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    obtain ⟨x, hxI, hxS⟩ := Finset.not_subset.mp hI
    by_cases hxJ : x ∈ J
    · rw [eval_eq_zero_of_not_subset _ (fun h ↦ hxS (h hxJ)), zero_mul]
    · rw [eval_eq_zero_of_not_subset _ (fun h ↦ hxS (h (Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩))),
        mul_zero]

/-- Commutative ring structure on `SubsetAlgebra S` under pointwise addition and subset
convolution multiplication. -/
noncomputable instance instCommRing (S : Finset α) : CommRing (SubsetAlgebra S) where
  add_assoc _ _ _ := ext_eval fun I _ ↦ by simp [add_assoc]
  zero_add _ := ext_eval fun I _ ↦ by simp
  add_zero _ := ext_eval fun I _ ↦ by simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_eval fun I _ ↦ by simp
  add_comm _ _ := ext_eval fun I _ ↦ by simp [add_comm]
  left_distrib _ _ _ := by
    classical
    exact ext_eval fun I hI ↦ by simp [eval_mul_of_mem _ _ hI, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by
    classical
    exact ext_eval fun I hI ↦ by simp [eval_mul_of_mem _ _ hI, add_mul, Finset.sum_add_distrib]
  zero_mul _ := by classical exact ext_eval fun I hI ↦ by simp [eval_mul_of_mem _ _ hI]
  mul_zero _ := by classical exact ext_eval fun I hI ↦ by simp [eval_mul_of_mem _ _ hI]
  mul_assoc a b c := by
    classical
    refine ext_eval fun I hI ↦ ?_
    rw [eval_mul_of_mem (a * b) c hI, eval_mul_of_mem a (b * c) hI]
    have hL : ∑ K ∈ I.powerset, (a * b).eval K * c.eval (I \ K) =
        ∑ p ∈ I.powerset.sigma (fun K ↦ K.powerset),
          a.eval p.2 * b.eval (p.1 \ p.2) * c.eval (I \ p.1) := by
      trans ∑ K ∈ I.powerset, ∑ J ∈ K.powerset, a.eval J * b.eval (K \ J) * c.eval (I \ K)
      · exact Finset.sum_congr rfl fun K hK ↦ by
          rw [eval_mul_of_mem a b ((Finset.mem_powerset.mp hK).trans hI), Finset.sum_mul]
      · exact Finset.sum_sigma' _ _ _
    have hR : ∑ J ∈ I.powerset, a.eval J * (b * c).eval (I \ J) =
        ∑ q ∈ I.powerset.sigma (fun J ↦ (I \ J).powerset),
          a.eval q.1 * b.eval q.2 * c.eval ((I \ q.1) \ q.2) := by
      trans ∑ J ∈ I.powerset, ∑ L ∈ (I \ J).powerset,
          a.eval J * b.eval L * c.eval ((I \ J) \ L)
      · refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [eval_mul_of_mem b c (Finset.sdiff_subset.trans hI), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_sigma' _ _ _
    rw [hL, hR]
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩) (fun q _ ↦ ⟨q.1 ∪ q.2, q.1⟩)
      (fun ⟨_, _⟩ hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp ⊢
        exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 subset_rfl⟩)
      (fun ⟨_, _⟩ hq ↦ by
        rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hq ⊢
        exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩)
      (fun ⟨_, _⟩ hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
        ext <;> simp [Finset.union_sdiff_of_subset hp.2])
      (fun ⟨J, L⟩ hq ↦ by
        rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hq
        have hdisj : Disjoint J L :=
          Finset.disjoint_left.mpr fun x hxJ hxL ↦ (Finset.mem_sdiff.mp (hq.2 hxL)).2 hxJ
        ext <;> simp [Finset.union_sdiff_cancel_left hdisj])
      (fun ⟨K, J⟩ hp ↦ by
        rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
        have hsdiff : (I \ J) \ (K \ J) = I \ K := by
          ext x; simp only [Finset.mem_sdiff]
          exact ⟨fun ⟨⟨hxI, hxJ⟩, hnot⟩ ↦ ⟨hxI, fun hxK ↦ hnot ⟨hxK, hxJ⟩⟩,
            fun ⟨hxI, hxK⟩ ↦ ⟨⟨hxI, fun hxJ ↦ hxK (hp.2 hxJ)⟩, fun ⟨hxK', _⟩ ↦ hxK hxK'⟩⟩
        rw [hsdiff])
  one_mul a := by
    classical
    refine ext_eval fun I hI ↦ ?_
    rw [eval_mul_of_mem 1 a hI, Finset.sum_eq_single ∅]
    · rw [eval_one_empty, one_mul, Finset.sdiff_empty]
    · intro J _ hJ; rw [eval_one_of_ne_empty hJ, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_powerset.mpr (Finset.empty_subset I)))
  mul_one a := by
    classical
    refine ext_eval fun I hI ↦ ?_
    rw [eval_mul_of_mem a 1 hI, Finset.sum_eq_single I]
    · rw [Finset.sdiff_self, eval_one_empty, mul_one]
    · intro J hJ hJI
      have hne : I \ J ≠ ∅ := mt Finset.sdiff_eq_empty_iff_subset.mp
        (not_subset_of_ssubset ((Finset.mem_powerset.mp hJ).ssubset_of_ne hJI))
      rw [eval_one_of_ne_empty hne, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_powerset.mpr subset_rfl))
  mul_comm a b := by
    classical
    refine ext_eval fun I hI ↦ ?_
    rw [eval_mul_of_mem a b hI, eval_mul_of_mem b a hI]
    refine Finset.sum_bij' (fun J _ ↦ I \ J) (fun K _ ↦ I \ K)
      (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun _ hJ ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ))
      (fun _ hK ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hK))
      (fun J hJ ↦ by rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ), mul_comm])

/-- `ℂ`-algebra structure on `SubsetAlgebra S` via scalar embedding at `∅`. -/
noncomputable instance instAlgebra (S : Finset α) : Algebra ℂ (SubsetAlgebra S) where
  algebraMap :=
    { toFun := fun c ↦ by classical exact ofFun S (fun I ↦ if I = ∅ then c else 0)
      map_one' := by classical exact ext_eval fun I hI ↦ by rw [eval_ofFun _ hI, eval_one]
      map_mul' := fun c d ↦ by
        classical
        refine ext_eval fun I hI ↦ ?_
        rw [eval_ofFun _ hI, eval_mul_of_mem _ _ hI]
        by_cases hIe : I = ∅
        · subst hIe
          rw [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty,
            eval_ofFun _ (Finset.empty_subset S), eval_ofFun _ (Finset.empty_subset S)]; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hIe h)]; symm
          refine Finset.sum_eq_zero fun J hJ ↦ ?_
          by_cases hJe : J = ∅
          · subst hJe; rw [eval_ofFun _ (Finset.sdiff_subset.trans hI),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hIe (by simpa using h))), mul_zero]
          · rw [eval_ofFun _ ((Finset.mem_powerset.mp hJ).trans hI),
              ite_eq_right_iff.mpr fun h ↦ False.elim (hJe h), zero_mul]
      map_zero' := by
        classical exact ext_eval fun I hI ↦ by rw [eval_ofFun _ hI, eval_zero]; split_ifs <;> rfl
      map_add' := fun c d ↦ by
        classical
        exact ext_eval fun I hI ↦ by
          rw [eval_add, eval_ofFun _ hI, eval_ofFun _ hI, eval_ofFun _ hI]; split_ifs <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    classical
    refine ext_eval fun I hI ↦ ?_
    rw [eval_smul, eval_mul_of_mem _ _ hI, Finset.sum_eq_single ∅]
    · simp only [Finset.sdiff_empty]
      change r * x.eval I = (ofFun S (fun K ↦ if K = ∅ then r else 0)).eval ∅ * x.eval I
      rw [eval_ofFun _ (Finset.empty_subset S), ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    · intro J hJ hJne
      have hev : (ofFun S (fun K ↦ if K = ∅ then r else 0)).eval J = 0 := by
        rw [eval_ofFun _ ((Finset.mem_powerset.mp hJ).trans hI)]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hJne h)
      change (ofFun S (fun K ↦ if K = ∅ then r else 0)).eval J * x.eval (I \ J) = 0
      rw [hev, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_powerset.mpr (Finset.empty_subset I)))

/-- Evaluation of `algebraMap ℂ (SubsetAlgebra S) c` at `∅` equals `c`. -/
theorem eval_algebraMap_empty (c : ℂ) : (algebraMap ℂ (SubsetAlgebra S) c).eval ∅ = c := by
  classical
  change (ofFun S (fun I ↦ if I = ∅ then c else 0)).eval ∅ = c
  rw [eval_ofFun _ (Finset.empty_subset S), ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

/-- Evaluation of `algebraMap ℂ (SubsetAlgebra S) c` at a nonempty finset equals `0`. -/
theorem eval_algebraMap_of_ne_empty (c : ℂ) {I : Finset α} (hI : I ≠ ∅) :
    (algebraMap ℂ (SubsetAlgebra S) c).eval I = 0 := by
  classical
  by_cases hsub : I ⊆ S
  · change (ofFun S (fun J ↦ if J = ∅ then c else 0)).eval I = 0
    rw [eval_ofFun _ hsub, ite_eq_right_iff.mpr fun h ↦ False.elim (hI h)]
  · exact eval_eq_zero_of_not_subset _ hsub

@[simp, grind =]
theorem eval_algebraMap [DecidableEq α] (c : ℂ) (I : Finset α) :
    (algebraMap ℂ (SubsetAlgebra S) c).eval I = if I = ∅ then c else 0 := by
  by_cases hI : I = ∅
  · subst hI; rw [eval_algebraMap_empty]; simp
  · rw [eval_algebraMap_of_ne_empty c hI]; simp [hI]

/-- Evaluation commutes with finite sums in `SubsetAlgebra S`. -/
@[simp, grind =]
theorem eval_sum {ι : Type*} (t : Finset ι) (f : ι → SubsetAlgebra S) (I : Finset α) :
    (∑ k ∈ t, f k).eval I = ∑ k ∈ t, (f k).eval I := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Ring homomorphism given by evaluation at `∅`: `a ↦ a.eval ∅`. -/
noncomputable def evalEmptyHom (S : Finset α) : SubsetAlgebra S →+* ℂ where
  toFun a := a.eval ∅
  map_one' := eval_one_empty
  map_mul' a b := by classical rw [eval_mul_of_mem a b (Finset.empty_subset S)]; simp
  map_zero' := eval_zero ∅
  map_add' a b := eval_add a b ∅

/-- Evaluation of `evalEmptyHom S` agrees with `eval · ∅`. -/
@[simp, grind =]
theorem evalEmptyHom_apply (a : SubsetAlgebra S) : evalEmptyHom S a = a.eval ∅ := rfl

end AlgebraInstances

/-! ### 3. Nilpotency and Singleton Generators -/

section Nilpotency

variable {α : Type*} {S : Finset α}

/-- Any product of elements `p i : SubsetAlgebra S` vanishing at `∅` vanishes on every finset `I`
with `I.card < m`. -/
theorem eval_prod_eq_zero_of_lt {m : ℕ} {p : Fin m → SubsetAlgebra S}
    (hp : ∀ i, (p i).eval ∅ = 0) {I : Finset α} (hI : I.card < m) :
    (∏ i : Fin m, p i).eval I = 0 := by
  classical
  induction m generalizing I with
  | zero => omega
  | succ m ih =>
    rw [Fin.prod_univ_succ, eval_mul]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    by_cases hJe : J = ∅
    · subst hJe; rw [hp 0, zero_mul]
    · have hJpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJe)
      have hJsub : J ⊆ I := Finset.mem_powerset.mp hJ
      have hle : J.card ≤ I.card := Finset.card_le_card hJsub
      have hcard : (I \ J).card = I.card - J.card := Finset.card_sdiff_of_subset hJsub
      rw [ih (fun i ↦ hp i.succ) (by omega), mul_zero]

/-- **Nilpotency of the maximal ideal**: if `a.eval ∅ = 0`, then `(a ^ m).eval I = 0` whenever
`I.card < m`. -/
theorem eval_pow_eq_zero_of_lt {a : SubsetAlgebra S} (ha : a.eval ∅ = 0) {m : ℕ}
    {I : Finset α} (hI : I.card < m) : (a ^ m).eval I = 0 := by
  simpa using eval_prod_eq_zero_of_lt (m := m) (p := fun _ ↦ a) (fun _ ↦ ha) hI

/-- Every element `a : SubsetAlgebra S` with `a.eval ∅ = 0` satisfies `a ^ m = 0` for
`S.card < m`. -/
theorem pow_eq_zero_of_card_lt {a : SubsetAlgebra S} (ha : a.eval ∅ = 0) {m : ℕ}
    (hm : S.card < m) : a ^ m = 0 := by
  refine ext_eval fun I hI ↦ ?_
  rw [eval_pow_eq_zero_of_lt ha ((Finset.card_le_card hI).trans_lt hm), eval_zero]

/-- Every element `a : SubsetAlgebra S` with `a.eval ∅ = 0` is nilpotent of index at most
`S.card + 1`: `a ^ (S.card + 1) = 0`. -/
theorem pow_succ_card_eq_zero {a : SubsetAlgebra S} (ha : a.eval ∅ = 0) : a ^ (S.card + 1) = 0 :=
  pow_eq_zero_of_card_lt ha (Nat.lt_succ_self S.card)

/-- If `a.eval ∅ = 0` and `b.eval ∅ = 0`, then `a ^ i * b ^ j = 0` whenever `S.card < i + j`. -/
theorem pow_mul_pow_eq_zero_of_card_lt {a b : SubsetAlgebra S}
    (ha : a.eval ∅ = 0) (hb : b.eval ∅ = 0) {i j : ℕ} (hij : S.card < i + j) :
    a ^ i * b ^ j = 0 := by
  classical
  refine ext_eval fun I hI ↦ ?_
  rw [eval_mul_of_mem _ _ hI, eval_zero]
  refine Finset.sum_eq_zero fun J hJ ↦ ?_
  have hJsub : J ⊆ I := Finset.mem_powerset.mp hJ
  have hcard : (I \ J).card + J.card = I.card := Finset.card_sdiff_add_card_eq_card hJsub
  have hIle : I.card ≤ S.card := Finset.card_le_card hI
  by_cases hJi : J.card < i
  · rw [eval_pow_eq_zero_of_lt ha hJi, zero_mul]
  · rw [eval_pow_eq_zero_of_lt hb (by omega), mul_zero]

end Nilpotency

section Single

variable {α : Type*}

/-- The singleton basis element of `SubsetAlgebra S` supported on `{x}` with value `1` (when
`x ∈ S`, and `0` otherwise). -/
noncomputable def single (S : Finset α) (x : α) : SubsetAlgebra S := by
  classical exact ofFun S (fun I ↦ if I = {x} then 1 else 0)

/-- Evaluation of `single S x` at `∅` vanishes. -/
@[simp, grind =]
theorem eval_single_empty (S : Finset α) (x : α) : (single S x).eval ∅ = 0 := by
  classical
  rw [single, eval_ofFun _ (Finset.empty_subset S)]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.singleton_ne_empty x).symm h)

/-- Evaluation of `single S x` at `{x}` when `x ∈ S` equals `1`. -/
theorem eval_single_self {S : Finset α} {x : α} (hx : x ∈ S) : (single S x).eval {x} = 1 := by
  classical
  rw [single, eval_ofFun _ (Finset.singleton_subset_iff.mpr hx)]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- Evaluation of `single S x` at any finset `I`. -/
@[simp, grind =]
theorem eval_single [DecidableEq α] (S : Finset α) (x : α) (I : Finset α) :
    (single S x).eval I = if I = {x} ∧ x ∈ S then 1 else 0 := by
  by_cases h : I = {x} ∧ x ∈ S
  · rcases h with ⟨rfl, hx⟩
    rw [eval_single_self hx]
    exact (ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨rfl, hx⟩)).symm
  · rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
    by_cases hsub : I ⊆ S
    · have hne : I ≠ {x} := fun heq ↦ h ⟨heq, hsub (heq.symm ▸ Finset.mem_singleton_self x)⟩
      classical rw [single, eval_ofFun _ hsub]; simp [hne]
    · exact eval_eq_zero_of_not_subset _ hsub

/-- Evaluation of `single S x` when `x ∈ S`. -/
theorem eval_single_of_mem [DecidableEq α] {S : Finset α} {x : α} (hx : x ∈ S) (I : Finset α) :
    (single S x).eval I = if I = {x} then 1 else 0 := by simp [hx]

/-- Square-zero nilpotency of singleton generators: `single S x * single S x = 0`. -/
@[simp, grind =]
theorem single_mul_single (S : Finset α) (x : α) : single S x * single S x = 0 := by
  classical
  refine ext_eval fun I hI ↦ ?_
  rw [eval_mul_of_mem _ _ hI, eval_zero]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  by_cases hxS : x ∈ S
  · rw [eval_single_of_mem hxS, eval_single_of_mem hxS]
    split_ifs with h1 h2
    · exfalso
      have hmem : x ∈ I \ J := h2 ▸ Finset.mem_singleton_self x
      rw [Finset.mem_sdiff, h1] at hmem
      exact hmem.2 (Finset.mem_singleton_self x)
    all_goals simp
  · simp [eval_single, hxS]

/-- Expansion of `∏ i ∈ T, (1 + c i • single S i)` for `T ⊆ S`: its coefficient at `I ⊆ S` is
`∏ i ∈ I, c i` if `I ⊆ T` and `0` otherwise. -/
theorem prod_one_add_smul_single [DecidableEq α] {S T : Finset α} (hT : T ⊆ S) (c : α → ℂ) :
    (∏ i ∈ T, (1 + c i • single S i)) =
      ofFun S (fun I ↦ if I ⊆ T then ∏ i ∈ I, c i else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ext_eval fun I hI ↦ ?_
    rw [Finset.prod_empty, eval_one, eval_ofFun _ hI]
    by_cases h : I = ∅ <;> simp [h]
  | insert x T hx ih =>
    have hxS : x ∈ S := hT (Finset.mem_insert_self x T)
    rw [Finset.prod_insert hx, ih ((Finset.subset_insert x T).trans hT)]
    refine ext_eval fun I hI ↦ ?_
    rw [add_mul, one_mul, eval_add, smul_mul_assoc, eval_smul,
      eval_mul_of_mem _ _ hI, eval_ofFun _ hI, eval_ofFun _ hI]
    have hmul :
        (∑ J ∈ I.powerset,
          (single S x).eval J *
            (ofFun S (fun K ↦ if K ⊆ T then ∏ i ∈ K, c i else 0)).eval (I \ J)) =
          if x ∈ I ∧ I \ {x} ⊆ T then ∏ i ∈ I \ {x}, c i else 0 := by
      by_cases hxI : x ∈ I
      · rw [Finset.sum_eq_single {x}]
        · rw [eval_single_of_mem hxS, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), one_mul,
            eval_ofFun _ (Finset.sdiff_subset.trans hI)]
          simp [hxI]
        · intro J _ hJx
          rw [eval_single_of_mem hxS, ite_eq_right_iff.mpr fun h ↦ False.elim (hJx h), zero_mul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hxI)))
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxI h.1)]
        refine Finset.sum_eq_zero fun J hJ ↦ ?_
        rw [eval_single_of_mem hxS]
        split_ifs with hJx
        · exact False.elim (hxI (Finset.mem_powerset.mp hJ (hJx ▸ Finset.mem_singleton_self x)))
        · simp
    rw [hmul]
    by_cases hxI : x ∈ I
    · have hnot : ¬ I ⊆ T := fun h ↦ hx (h hxI)
      have hiff : I \ {x} ⊆ T ↔ I ⊆ insert x T :=
        ⟨fun h y hy ↦ if hyx : y = x then hyx ▸ Finset.mem_insert_self x T else
           Finset.mem_insert_of_mem (h (Finset.mem_sdiff.mpr ⟨hy, by simp [hyx]⟩)),
         fun h y hy ↦ (Finset.mem_insert.mp (h (Finset.mem_sdiff.mp hy).1)).resolve_left
           fun hyx ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton.mpr hyx)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_add]
      by_cases hsub : I ⊆ insert x T
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hxI, hiff.mpr hsub⟩),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hsub),
          ← Finset.mul_prod_erase I c hxI, Finset.sdiff_singleton_eq_erase]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hsub (hiff.mp h.2)),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hsub h), mul_zero]
    · have hiff : I ⊆ T ↔ I ⊆ insert x T :=
        ⟨fun h ↦ h.trans (Finset.subset_insert x T),
         fun h y hy ↦ (Finset.mem_insert.mp (h hy)).resolve_left (fun hyx ↦ hxI (hyx ▸ hy))⟩
      simp only [hxI, false_and, ↓reduceIte, mul_zero, add_zero, hiff]

/-- Evaluation of `∏ i ∈ T, (1 + c i • single S i)` on a subset `I ⊆ T` (for `T ⊆ S`). -/
theorem eval_prod_one_add_smul_single_of_subset {S T : Finset α} (hT : T ⊆ S) (c : α → ℂ)
    {I : Finset α} (hI : I ⊆ T) :
    (∏ i ∈ T, (1 + c i • single S i)).eval I = ∏ i ∈ I, c i := by
  classical
  rw [prod_one_add_smul_single hT c, eval_ofFun _ (hI.trans hT),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hI)]

/-- Evaluation of `∏ i ∈ T, (1 + c i • single S i)` vanishes off subsets of `T` (for `T ⊆ S`). -/
theorem eval_prod_one_add_smul_single_of_not_subset {S T : Finset α} (hT : T ⊆ S) (c : α → ℂ)
    {I : Finset α} (hI : ¬ I ⊆ T) :
    (∏ i ∈ T, (1 + c i • single S i)).eval I = 0 := by
  classical
  by_cases hIS : I ⊆ S
  · rw [prod_one_add_smul_single hT c, eval_ofFun _ hIS,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hI h)]
  · exact eval_eq_zero_of_not_subset _ hIS

end Single

/-! ### 4. Truncated Exponential, Logarithm, and Set-Cumulant Bridge -/

section ExpLog

variable {α : Type*}

/-- Truncated exponential on `SubsetAlgebra S`:
`subExp S a = ∑ m ∈ Finset.range (S.card + 1), (m.factorial : ℂ)⁻¹ • (a ^ m)`. -/
noncomputable def subExp (S : Finset α) (a : SubsetAlgebra S) : SubsetAlgebra S :=
  ∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (a ^ m)

/-- Unfolding equation for `SubsetAlgebra.subExp`. -/
theorem subExp_def (S : Finset α) (a : SubsetAlgebra S) :
    subExp S a = ∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (a ^ m) := rfl

/-- Truncated logarithm `log(1 + a)` on `SubsetAlgebra S`:
`subLogOneAdd S a = ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (a ^ m)`. -/
noncomputable def subLogOneAdd (S : Finset α) (a : SubsetAlgebra S) : SubsetAlgebra S :=
  ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (a ^ m)

/-- Unfolding equation for `SubsetAlgebra.subLogOneAdd`. -/
theorem subLogOneAdd_def (S : Finset α) (a : SubsetAlgebra S) :
    subLogOneAdd S a =
      ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (a ^ m) := rfl

/-- Evaluation of `subExp S a` at `∅` equals `1` when `a.eval ∅ = 0`. -/
@[simp, grind =]
theorem eval_subExp_empty {S : Finset α} {a : SubsetAlgebra S} (ha : a.eval ∅ = 0) :
    (subExp S a).eval ∅ = 1 := by
  rw [subExp_def, eval_sum, Finset.sum_eq_single 0]
  · rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, eval_one_empty]
  · intro m _ hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [eval_smul, eval_pow_eq_zero_of_lt ha (by simp), mul_zero]
  · simp

/-- Evaluation of `subLogOneAdd S a` at `∅` equals `0` when `a.eval ∅ = 0`. -/
@[simp, grind =]
theorem eval_subLogOneAdd_empty {S : Finset α} {a : SubsetAlgebra S} (ha : a.eval ∅ = 0) :
    (subLogOneAdd S a).eval ∅ = 0 := by
  rw [subLogOneAdd_def, eval_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [eval_smul, eval_pow_eq_zero_of_lt ha (Finset.mem_Ico.mp hm).1, mul_zero]

/-- Truncated exponential at `0`: `subExp S 0 = 1`. -/
@[simp, grind =]
theorem subExp_zero (S : Finset α) : subExp S 0 = 1 := by
  rw [subExp_def, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; rw [zero_pow hm, smul_zero]
  · simp

/-- Exponential addition law on the maximal ideal: if `a.eval ∅ = 0` and `b.eval ∅ = 0`, then
`subExp S (a + b) = subExp S a * subExp S b`. -/
theorem subExp_add {S : Finset α} {a b : SubsetAlgebra S}
    (ha : a.eval ∅ = 0) (hb : b.eval ∅ = 0) :
    subExp S (a + b) = subExp S a * subExp S b := by
  rw [subExp_def, subExp_def, subExp_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hL :
      ∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (a + b) ^ m =
        ∑ m ∈ Finset.range (S.card + 1), ∑ p ∈ Finset.antidiagonal m,
          (((p.1.factorial : ℂ)⁻¹) • a ^ p.1) * (((p.2.factorial : ℂ)⁻¹) • b ^ p.2) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_pow, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ (((k.factorial : ℂ)⁻¹) • a ^ k) * (((l.factorial : ℂ)⁻¹) • b ^ l))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_comm (a ^ k * b ^ (m - k)), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul]
    congr 1
    have hchC : (k.factorial : ℂ) * ((m - k).factorial : ℂ) * (m.choose k : ℂ) =
        (m.factorial : ℂ) := by
      exact_mod_cast (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        Nat.choose_mul_factorial_mul_factorial hkm :
          k.factorial * (m - k).factorial * m.choose k = m.factorial)
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk0 : ((m - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp; linear_combination hchC
  have hsig :
      ∑ p ∈ (Finset.range (S.card + 1)).sigma Finset.antidiagonal,
          (((p.2.1.factorial : ℂ)⁻¹) • a ^ p.2.1) * (((p.2.2.factorial : ℂ)⁻¹) • b ^ p.2.2) =
        ∑ m ∈ Finset.range (S.card + 1), ∑ p ∈ Finset.antidiagonal m,
          (((p.1.factorial : ℂ)⁻¹) • a ^ p.1) * (((p.2.factorial : ℂ)⁻¹) • b ^ p.2) :=
    (Finset.sum_sigma' (Finset.range (S.card + 1)) Finset.antidiagonal
      (fun _ p ↦ (((p.1.factorial : ℂ)⁻¹) • a ^ p.1) *
        (((p.2.factorial : ℂ)⁻¹) • b ^ p.2))).symm
  rw [hL, ← hsig, ← Finset.sum_product' (Finset.range (S.card + 1)) (Finset.range (S.card + 1))
    (fun k l ↦ (((k.factorial : ℂ)⁻¹) • a ^ k) * (((l.factorial : ℂ)⁻¹) • b ^ l))]
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.2.1, p.2.2)) ?_ ?_ ?_ (fun _ _ _ ↦ rfl)
  · rintro ⟨m, ⟨i, j⟩⟩ hp _; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
      Finset.mem_product] at hp ⊢; exact ⟨by omega, by omega⟩
  · rintro ⟨m₁, ⟨i₁, j₁⟩⟩ hp₁ _ ⟨m₂, ⟨i₂, j₂⟩⟩ hp₂ _ heq
    have hm₁ : i₁ + j₁ = m₁ := (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₁).2)
    have hm₂ : i₂ + j₂ = m₂ := (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₂).2)
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    obtain rfl := hm₁.symm.trans hm₂
    rfl
  · rintro ⟨i, j⟩ hq hne
    simp only [Finset.mem_product, Finset.mem_range] at hq
    have hij : i + j ≤ S.card := by
      by_contra hlt; push Not at hlt; apply hne
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, pow_mul_pow_eq_zero_of_card_lt ha hb hlt]
      simp
    exact ⟨⟨i + j, (i, j)⟩, by simp [hij], hne, rfl⟩

private theorem one_add_mul_alt_geom_sum {R : Type*} [Ring R] (Z : R) (m : ℕ) :
    (1 + Z) * (∑ k ∈ Finset.range m, (-Z) ^ k) = 1 - (-Z) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul,
      (Commute.neg_right (Commute.refl Z)).pow_right m, pow_succ, mul_neg, sub_neg_eq_add]
    abel

private theorem coeff_sum_eq {R ι : Type*} [Semiring R] (t : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ m ∈ t, f m).coeff k = ∑ m ∈ t, (f m).coeff k :=
  map_sum (Polynomial.lcoeff R k) f t

private theorem eval_poly_smul {S : Finset α} (c : ℂ) (x : SubsetAlgebra S)
    (q : Polynomial (SubsetAlgebra S)) : (c • q).eval x = c • q.eval x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (SubsetAlgebra S)
    (Polynomial (SubsetAlgebra S)), Polynomial.algebraMap_eq, Polynomial.eval_mul,
    Polynomial.eval_C, ← Algebra.smul_def]

private theorem eval_poly_finset_sum {S : Finset α} {ι : Type*} (t : Finset ι)
    (f : ι → Polynomial (SubsetAlgebra S)) (x : SubsetAlgebra S) :
    (∑ m ∈ t, f m).eval x = ∑ m ∈ t, (f m).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private theorem eval_smul_pow {S : Finset α} (c : ℂ) (p : Polynomial (SubsetAlgebra S))
    (m : ℕ) (x : SubsetAlgebra S) : (c • p ^ m).eval x = c • (p.eval x) ^ m := by
  rw [eval_poly_smul, Polynomial.eval_pow]

private theorem neg_one_pow_smul_eq {A : Type*} [Ring A] [Algebra ℂ A] (k : ℕ) (x : A) :
    (-1 : ℂ) ^ k • x = (-1 : A) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_comm, mul_smul, ih, neg_one_smul, pow_succ', mul_assoc, neg_mul, one_mul]

private theorem eq_of_derivative_eq_mul_of_coeff_zero {A : Type*} [CommRing A] [Algebra ℂ A]
    {D E L : Polynomial A} (hD : D.derivative = D * L.derivative)
    (hE : E.derivative = E * L.derivative) (h0 : D.coeff 0 = E.coeff 0) : D = E := by
  set R : Polynomial A := D - E
  have hR : R.derivative = R * L.derivative := by
    simp only [R, Polynomial.derivative_sub, hD, hE, sub_mul]
  have hcoeff : ∀ n : ℕ, R.coeff n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp [R, h0]
      | succ k =>
        have hk : R.coeff (k + 1) * ((k : A) + 1) = 0 := by
          rw [← Polynomial.coeff_derivative, hR, Polynomial.coeff_mul]
          exact Finset.sum_eq_zero fun x hx ↦ by
            rw [ih x.1 (by have := Finset.mem_antidiagonal.mp hx; omega), zero_mul]
        have hcast : ((k : A) + 1) = algebraMap ℂ A ((k + 1 : ℕ) : ℂ) := by
          rw [map_natCast]; push_cast; rfl
        have hmul :
            R.coeff (k + 1) *
                (algebraMap ℂ A ((k + 1 : ℕ) : ℂ) * algebraMap ℂ A (((k + 1 : ℕ) : ℂ)⁻¹)) = 0 := by
          rw [← mul_assoc, ← hcast, hk, zero_mul]
        rwa [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
          map_one, mul_one] at hmul
  exact sub_eq_zero.mp (AddMonoidAlgebra.ext (DFunLike.ext _ _ hcoeff))

private theorem eq_of_derivative_eq_of_coeff_zero {A : Type*} [CommRing A] [Algebra ℂ A]
    {D E : Polynomial A} (hderiv : D.derivative = E.derivative) (h0 : D.coeff 0 = E.coeff 0) :
    D = E :=
  sub_eq_zero.mp (eq_of_derivative_eq_mul_of_coeff_zero (L := 0)
    (by simp [hderiv]) (by simp) (by simp [h0]))

private theorem eval_coeff_prod_poly_eq_zero_of_lt {S : Finset α} {m : ℕ}
    {f : Fin m → Polynomial (SubsetAlgebra S)}
    (hf : ∀ i k, ((f i).coeff k).eval ∅ = 0) (k : ℕ) {I : Finset α} (hI : I.card < m) :
    ((∏ i : Fin m, f i).coeff k).eval I = 0 := by
  classical
  induction m generalizing k I with
  | zero => omega
  | succ m ih =>
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul, eval_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [eval_mul]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    by_cases hJe : J = ∅
    · subst hJe; rw [hf 0 x.1, zero_mul]
    · have hJpos : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJe)
      have hJsub : J ⊆ I := Finset.mem_powerset.mp hJ
      have hle : J.card ≤ I.card := Finset.card_le_card hJsub
      have hcard : (I \ J).card = I.card - J.card := Finset.card_sdiff_of_subset hJsub
      rw [ih (fun i ↦ hf i.succ) x.2 (by omega), mul_zero]

private theorem poly_pow_mul_eq_zero_of_coeff_eval_empty {S : Finset α}
    {p q : Polynomial (SubsetAlgebra S)}
    (hp : ∀ k, (p.coeff k).eval ∅ = 0) (hq : ∀ k, (q.coeff k).eval ∅ = 0) :
    p ^ S.card * q = 0 := by
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
  rw [Polynomial.coeff_zero]; refine ext_eval fun I hI ↦ ?_; rw [eval_zero]
  let f : Fin (S.card + 1) → Polynomial (SubsetAlgebra S) := fun i ↦ Fin.cases q (fun _ ↦ p) i
  have hf : ∀ i r, ((f i).coeff r).eval ∅ = 0 := fun i r ↦ Fin.cases (hq r) (fun _ ↦ hp r) i
  have hprod : ∏ i : Fin (S.card + 1), f i = q * p ^ S.card := by rw [Fin.prod_univ_succ]; simp [f]
  simpa [hprod, mul_comm] using
    eval_coeff_prod_poly_eq_zero_of_lt hf k (Nat.lt_succ_of_le (Finset.card_le_card hI))

private theorem poly_derivative_coeff_eval_empty {S : Finset α}
    {p : Polynomial (SubsetAlgebra S)} (hp : ∀ k, (p.coeff k).eval ∅ = 0) (k : ℕ) :
    (p.derivative.coeff k).eval ∅ = 0 := by
  rw [Polynomial.coeff_derivative, mul_add, mul_one, mul_comm _ (k : SubsetAlgebra S),
    ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, eval_add, eval_smul, hp (k + 1), mul_zero,
    add_zero]

private theorem derivative_subExp_poly {S : Finset α}
    (P : Polynomial (SubsetAlgebra S)) (hP : ∀ k, (P.coeff k).eval ∅ = 0) :
    (∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (P ^ m)).derivative =
      (∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (P ^ m)) * P.derivative := by
  have hkill : P ^ S.card * P.derivative = 0 :=
    poly_pow_mul_eq_zero_of_coeff_eval_empty hP (poly_derivative_coeff_eval_empty hP)
  rw [Polynomial.derivative_sum]
  have hterm :
      ∑ m ∈ Finset.range (S.card + 1), (((m.factorial : ℂ)⁻¹) • (P ^ m)).derivative =
        ∑ m ∈ Finset.Ico 1 (S.card + 1),
          (((m - 1).factorial : ℂ)⁻¹ • P ^ (m - 1)) * P.derivative := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos S.card)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      Polynomial.derivative_one, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
    rw [Polynomial.derivative_smul, Polynomial.derivative_pow_succ, ← Nat.cast_succ,
      Polynomial.C_eq_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_mul_assoc, smul_smul, ← smul_mul_assoc, Nat.add_succ_sub_one, add_zero]
    refine congrArg (· * P.derivative) (congrArg (· • P ^ k) ?_)
    rw [mul_comm, Nat.factorial_succ]
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast; field_simp
  have hshift :
      ∑ m ∈ Finset.Ico 1 (S.card + 1), ((m - 1).factorial : ℂ)⁻¹ • P ^ (m - 1) =
        ∑ k ∈ Finset.range S.card, (k.factorial : ℂ)⁻¹ • P ^ k :=
    Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
      (fun m₁ hm₁ m₂ hm₂ h ↦ by have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        by simp⟩) (fun _ _ ↦ rfl)
  rw [hterm, ← Finset.sum_mul, hshift, Finset.sum_range_succ, add_mul, Algebra.smul_mul_assoc,
    hkill, smul_zero, add_zero]

private theorem derivative_subLogOneAdd_poly {S : Finset α}
    (Q : Polynomial (SubsetAlgebra S)) :
    (∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (Q ^ m)).derivative =
      (∑ k ∈ Finset.range S.card, (-Q) ^ k) * Q.derivative := by
  rw [Polynomial.derivative_sum]
  have hterm :
      ∑ m ∈ Finset.Ico 1 (S.card + 1),
          (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (Q ^ m)).derivative =
        ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-Q) ^ (m - 1)) * Q.derivative := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
    rw [Polynomial.derivative_smul, Polynomial.derivative_pow_succ, ← Nat.cast_succ,
      Polynomial.C_eq_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_mul_assoc, smul_smul, Nat.add_succ_sub_one, add_zero]
    have hm0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hcoeff : ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) * ((k + 1 : ℕ) : ℂ) = (-1 : ℂ) ^ k := by
      field_simp
    rw [hcoeff, ← smul_mul_assoc]; congr 1; rw [← smul_pow, neg_one_smul]
  rw [hterm, ← Finset.sum_mul]; congr 1
  exact Finset.sum_bij (fun m _ ↦ m - 1)
    (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
      by simp⟩) (fun _ _ ↦ rfl)

private theorem eval_empty_coeff_C_mul_X_pow {S : Finset α} {a : SubsetAlgebra S}
    (ha : a.eval ∅ = 0) {m k : ℕ} (hmk : 0 < m ∨ 0 < k) :
    (((Polynomial.C a * Polynomial.X) ^ m).coeff k).eval ∅ = 0 := by
  rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · cases m with
    | zero => omega
    | succ m =>
      rw [← evalEmptyHom_apply, map_pow, evalEmptyHom_apply, ha, zero_pow (Nat.succ_ne_zero m)]
  · exact eval_zero ∅

private theorem eval_coeff_C_empty {S : Finset α} {a : SubsetAlgebra S}
    (ha : a.eval ∅ = 0) (k : ℕ) : ((Polynomial.C a).coeff k).eval ∅ = 0 := by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact eval_zero ∅

/-- Logarithm-exponential cancellation: for `a.eval ∅ = 0`,
`subLogOneAdd S (subExp S a - 1) = a`. -/
theorem subLogOneAdd_subExp {S : Finset α} {a : SubsetAlgebra S} (ha : a.eval ∅ = 0) :
    subLogOneAdd S (subExp S a - 1) = a := by
  let p : Polynomial (SubsetAlgebra S) := Polynomial.C a * Polynomial.X
  let E : Polynomial (SubsetAlgebra S) :=
    ∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (p ^ m)
  let H : Polynomial (SubsetAlgebra S) :=
    ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • ((E - 1) ^ m)
  have hp_eval : ∀ k, (p.coeff k).eval ∅ = 0 := fun k ↦ by
    simpa [p] using eval_empty_coeff_C_mul_X_pow ha (Or.inl Nat.one_pos)
  have hE_deriv : E.derivative = E * Polynomial.C a := by
    have hp_deriv : p.derivative = Polynomial.C a := by simp [p]
    rw [derivative_subExp_poly p hp_eval, hp_deriv]
  have hp0 : p.eval 0 = 0 := by simp [p]
  have hE0 : E.eval 0 = 1 := by
    dsimp only [E]; rw [eval_poly_finset_sum, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [eval_smul_pow, hp0, zero_pow (Nat.succ_ne_zero r), smul_zero]
    · simp
  have hEm1_eval : ∀ k, ((E - 1).coeff k).eval ∅ = 0 := fun k ↦ by
    cases k with
    | zero =>
      rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero,
        Polynomial.coeff_zero_eq_eval_zero, hE0, eval_sub, eval_one_empty, sub_self]
    | succ k =>
      rw [Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), sub_zero]
      dsimp only [E]; rw [coeff_sum_eq, eval_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, eval_smul,
        eval_empty_coeff_C_mul_X_pow ha (Or.inr (Nat.succ_pos k)), mul_zero]
  have hH_deriv : H.derivative = Polynomial.C a := by
    have h1 : (E - 1).derivative = E * Polynomial.C a := by simpa using hE_deriv
    have hgeom : E * ∑ k ∈ Finset.range S.card, (-(E - 1)) ^ k = 1 - (-(E - 1)) ^ S.card := by
      simpa [add_sub_cancel] using one_add_mul_alt_geom_sum (E - 1) S.card
    rw [derivative_subLogOneAdd_poly (E - 1), h1, ← mul_assoc,
      mul_comm (∑ k ∈ Finset.range S.card, (-(E - 1)) ^ k) E, hgeom, sub_mul, one_mul]
    have hkill : (-(E - 1)) ^ S.card * Polynomial.C a = 0 :=
      poly_pow_mul_eq_zero_of_coeff_eval_empty
        (fun k ↦ by rw [Polynomial.coeff_neg, eval_neg, hEm1_eval k, neg_zero])
        (eval_coeff_C_empty ha)
    rw [hkill, sub_zero]
  have hHE : H = p := by
    refine eq_of_derivative_eq_of_coeff_zero (by simp [hH_deriv, p]) ?_
    have hH0 : H.eval 0 = 0 := by
      dsimp only [H]; rw [eval_poly_finset_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
      rw [eval_smul_pow, Polynomial.eval_sub, Polynomial.eval_one, hE0, sub_self,
        zero_pow (Nat.succ_ne_zero r), smul_zero]
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hH0, hp0]
  have heval1 := congrArg (Polynomial.eval 1) hHE
  have hE1 : E.eval 1 = subExp S a := by
    dsimp only [E]; rw [eval_poly_finset_sum, subExp_def]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_smul_pow]; simp [p]
  have hH1 : H.eval 1 = subLogOneAdd S (subExp S a - 1) := by
    dsimp only [H]; rw [eval_poly_finset_sum, subLogOneAdd_def]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [eval_smul_pow, Polynomial.eval_sub, Polynomial.eval_one, hE1]
  rw [hH1] at heval1; simpa [p] using heval1

/-- Exponential-logarithm cancellation: for `a.eval ∅ = 0`,
`subExp S (subLogOneAdd S a) = 1 + a`. -/
theorem subExp_subLogOneAdd {S : Finset α} {a : SubsetAlgebra S} (ha : a.eval ∅ = 0) :
    subExp S (subLogOneAdd S a) = 1 + a := by
  let p : Polynomial (SubsetAlgebra S) := Polynomial.C a * Polynomial.X
  let G : Polynomial (SubsetAlgebra S) :=
    ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (p ^ m)
  let F : Polynomial (SubsetAlgebra S) :=
    ∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (G ^ m)
  have hp_eval : ∀ k, (p.coeff k).eval ∅ = 0 := fun k ↦ by
    simpa [p] using eval_empty_coeff_C_mul_X_pow ha (Or.inl Nat.one_pos)
  have hG_eval : ∀ k, (G.coeff k).eval ∅ = 0 := fun k ↦ by
    dsimp only [G]; rw [coeff_sum_eq, eval_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, eval_smul,
      eval_empty_coeff_C_mul_X_pow ha (Or.inl (Finset.mem_Ico.mp hm).1), mul_zero]
  have h1p_deriv : (1 + p).derivative = (1 + p) * G.derivative := by
    have hp_deriv : p.derivative = Polynomial.C a := by simp [p]
    rw [Polynomial.derivative_add, Polynomial.derivative_one, zero_add, hp_deriv,
      derivative_subLogOneAdd_poly p, hp_deriv, ← mul_assoc, one_add_mul_alt_geom_sum,
      sub_mul, one_mul]
    have hkill : (-p) ^ S.card * Polynomial.C a = 0 :=
      poly_pow_mul_eq_zero_of_coeff_eval_empty
        (fun k ↦ by rw [Polynomial.coeff_neg, eval_neg, hp_eval k, neg_zero])
        (eval_coeff_C_empty ha)
    rw [hkill, sub_zero]
  have hp0 : p.eval 0 = 0 := by simp [p]
  have hG0 : G.eval 0 = 0 := by
    dsimp only [G]; rw [eval_poly_finset_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
    rw [eval_smul_pow, hp0, zero_pow (Nat.succ_ne_zero r), smul_zero]
  have hF1p : F = 1 + p := by
    refine eq_of_derivative_eq_mul_of_coeff_zero (derivative_subExp_poly G hG_eval) h1p_deriv ?_
    have hF0 : F.eval 0 = 1 := by
      dsimp only [F]; rw [eval_poly_finset_sum, Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        rw [eval_smul_pow, hG0, zero_pow (Nat.succ_ne_zero r), smul_zero]
      · simp
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hF0]; simp [hp0]
  have heval1 := congrArg (Polynomial.eval 1) hF1p
  have hG1 : G.eval 1 = subLogOneAdd S a := by
    dsimp only [G]; rw [eval_poly_finset_sum, subLogOneAdd_def]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_smul_pow]; simp [p]
  have hF1 : F.eval 1 = subExp S (subLogOneAdd S a) := by
    dsimp only [F]; rw [eval_poly_finset_sum, subExp_def]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_smul_pow, hG1]
  rw [hF1] at heval1; simpa [p] using heval1

private theorem finpartition_heq [DecidableEq α] {S T : Finset α} {P : Finpartition S}
    {Q : Finpartition T} (hST : S = T) (hp : P.parts = Q.parts) : HEq P Q := by
  subst hST; exact heq_of_eq (Finpartition.ext hp)

private noncomputable def finpartitionInsertEquiv [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.1) where
  toFun P :=
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase a (P.le (P.part_mem.mpr ha)))⟩,
     P.ofSubset (Finset.erase_subset (P.part a) P.parts) (by
       ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
       exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦ ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
           (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le hIP hxI⟩,
           fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
         fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦ ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩,
           P.part_mem.mpr hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
  invFun x := x.2.extend (Finset.insert_ne_empty a x.1.1)
    (Finset.disjoint_left.mpr fun _ hz hzi ↦ (Finset.mem_insert.mp hzi).elim
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2)
    (by
      ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (·.1.2) (·.elim (· ▸ ha)
          fun hzK ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.2 hzK)).2),
        fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.1 <;> tauto⟩)
  left_inv P := by
    ext I
    simp [Finset.insert_erase (P.mem_part_self.mpr ha), Finset.insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S := x.2.extend (Finset.insert_ne_empty a x.1.1) _ _
    have haK : a ∉ x.1.1 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.2 h)).1 rfl
    have hPa : P.part a = insert a x.1.1 := P.eq_of_mem_parts (P.part_mem.mpr ha)
      (Finset.mem_insert_self _ _) (P.mem_part_self.mpr ha) (Finset.mem_insert_self a x.1.1)
    have hKval : (P.part a).erase a = x.1.1 := by rw [hPa, Finset.erase_insert haK]
    have hnot : insert a x.1.1 ∉ x.2.parts := fun h ↦ (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (x.2.le h (Finset.mem_insert_self a x.1.1))).1).1 rfl
    exact Sigma.ext (Subtype.ext hKval) (finpartition_heq
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.1; rw [hKval])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact Finset.erase_insert hnot))

private theorem sum_finpartition_insert [DecidableEq α] {I : Finset α} {x : α} (hx : x ∈ I)
    (f : Finset α → ℂ) :
    ∑ P : Finpartition I, ∏ B ∈ P.parts, f B =
      ∑ K ∈ (I.erase x).powerset,
        f (insert x K) * ∑ Q : Finpartition (I.erase x \ K), ∏ B ∈ Q.parts, f B := by
  rw [← Equiv.sum_comp (finpartitionInsertEquiv hx).symm, Fintype.sum_sigma]
  have hterm (K : (I.erase x).powerset) :
      ∑ Q : Finpartition (I.erase x \ K.1),
          ∏ B ∈ ((finpartitionInsertEquiv hx).symm ⟨K, Q⟩).parts, f B =
        f (insert x K.1) * ∑ Q : Finpartition (I.erase x \ K.1), ∏ B ∈ Q.parts, f B := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have hnot : insert x K.1 ∉ Q.parts := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Q.le h (Finset.mem_insert_self x K.1))).1).1 rfl
    change ∏ B ∈ insert (insert x K.1) Q.parts, f B = _
    rw [Finset.prod_insert hnot]
  simp_rw [hterm]
  exact Finset.sum_coe_sort (I.erase x).powerset
    (fun K ↦ f (insert x K) * ∑ Q : Finpartition (I.erase x \ K), ∏ B ∈ Q.parts, f B)

/-- **Partition expansion of `subExp`**: for `a.eval ∅ = 0` and any `I ⊆ S`,
`(subExp S a).eval I = ∑ P : Finpartition I, ∏ B ∈ P.parts, a.eval B`. -/
theorem eval_subExp_eq_sum_finpartition [DecidableEq α] {S : Finset α} {a : SubsetAlgebra S}
    (ha : a.eval ∅ = 0) {I : Finset α} (hI : I ⊆ S) :
    (subExp S a).eval I = ∑ P : Finpartition I, ∏ B ∈ P.parts, a.eval B := by
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hIe : I = ∅
    · subst hIe
      have huniv : (Finset.univ : Finset (Finpartition (∅ : Finset α))) =
          {Finpartition.empty _} := by
        ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finpartition.ext (by
          rw [Finpartition.parts_eq_empty_iff.mpr rfl, Finpartition.empty_parts])
      rw [eval_subExp_empty ha, huniv]; simp
    · obtain ⟨x, hxI⟩ := Finset.nonempty_iff_ne_empty.mpr hIe
      let a₀ : SubsetAlgebra S := ofFun S (fun J ↦ if x ∈ J then 0 else a.eval J)
      let a₁ : SubsetAlgebra S := ofFun S (fun J ↦ if x ∈ J then a.eval J else 0)
      have ha_split : a = a₀ + a₁ := ext_eval fun J hJ ↦ by
        rw [eval_add, eval_ofFun _ hJ, eval_ofFun _ hJ]; split_ifs <;> simp
      have ha₀0 : a₀.eval ∅ = 0 := by
        rw [eval_ofFun _ (Finset.empty_subset S), ite_eq_right_iff.mpr (by simp), ha]
      have ha₁0 : a₁.eval ∅ = 0 := by
        rw [eval_ofFun _ (Finset.empty_subset S), ite_eq_right_iff.mpr (by simp)]
      have ha₁_sq : a₁ * a₁ = 0 := ext_eval fun J hJ ↦ by
        rw [eval_mul_of_mem _ _ hJ, eval_zero]; refine Finset.sum_eq_zero fun K hK ↦ ?_
        rw [eval_ofFun _ ((Finset.mem_powerset.mp hK).trans hJ),
          eval_ofFun _ (Finset.sdiff_subset.trans hJ)]
        split_ifs with h1 h2
        · exact False.elim ((Finset.mem_sdiff.mp h2).2 h1)
        all_goals simp
      have hsub1 : subExp S a₁ = 1 + a₁ := by
        rw [subExp_def]
        have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hI hxI⟩
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by omega),
          show Finset.Ico 0 2 = {0, 1} by decide, Finset.sum_pair (by decide),
          Finset.sum_eq_zero fun m hm ↦ by
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
            rw [pow_add, pow_two, ha₁_sq, mul_zero, smul_zero]]
        simp
      have ha₀_vanish : ∀ m J, x ∈ J → (a₀ ^ m).eval J = 0 := fun m ↦ by
        induction m with
        | zero =>
          intro J hxJ; rw [pow_zero, eval_one,
            ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_empty_of_mem hxJ h)]
        | succ m ih_m =>
          intro J hxJ; by_cases hJS : J ⊆ S
          · rw [pow_succ, eval_mul_of_mem _ _ hJS]; refine Finset.sum_eq_zero fun K _ ↦ ?_
            rw [eval_ofFun _ (Finset.sdiff_subset.trans hJS)]
            split_ifs with hdiff
            · simp
            · rw [ih_m K (by by_contra hnot; exact hdiff (Finset.mem_sdiff.mpr ⟨hxJ, hnot⟩)),
                zero_mul]
          · exact eval_eq_zero_of_not_subset _ hJS
      have ha₀_eq : ∀ m L, L ⊆ S → x ∉ L → (a₀ ^ m).eval L = (a ^ m).eval L := fun m ↦ by
        induction m with
        | zero => intro L _ _; simp
        | succ m ih_m =>
          intro L hLS hxL
          rw [pow_succ, pow_succ, eval_mul_of_mem _ _ hLS, eval_mul_of_mem _ _ hLS]
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          have hKsub : K ⊆ L := Finset.mem_powerset.mp hK
          rw [ih_m K (hKsub.trans hLS) (fun h ↦ hxL (hKsub h)),
            eval_ofFun _ (Finset.sdiff_subset.trans hLS),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hxL (Finset.sdiff_subset h))]
      have hsub0_I : (subExp S a₀).eval I = 0 := by
        rw [subExp_def, eval_sum]
        exact Finset.sum_eq_zero fun m _ ↦ by rw [eval_smul, ha₀_vanish m I hxI, mul_zero]
      have hsub0_L : ∀ L, L ⊆ S → x ∉ L → (subExp S a₀).eval L = (subExp S a).eval L :=
        fun L hLS hxL ↦ by
          rw [subExp_def, subExp_def, eval_sum, eval_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_smul, eval_smul, ha₀_eq m L hLS hxL]
      have hLHS : (subExp S a).eval I =
          ∑ K ∈ (I.erase x).powerset, a.eval (insert x K) * (subExp S a).eval (I.erase x \ K) := by
        calc
          (subExp S a).eval I
            = (subExp S (a₀ + a₁)).eval I := by rw [← ha_split]
          _ = (a₁ * subExp S a₀).eval I := by
                rw [subExp_add ha₀0 ha₁0, hsub1, mul_add, mul_one, mul_comm _ a₁, eval_add,
                  hsub0_I, zero_add]
          _ = ∑ J ∈ I.powerset, a₁.eval J * (subExp S a₀).eval (I \ J) := eval_mul_of_mem _ _ hI
          _ = ∑ J ∈ I.powerset with x ∈ J, a₁.eval J * (subExp S a₀).eval (I \ J) := by
                rw [← Finset.sum_filter_add_sum_filter_not I.powerset (fun J ↦ x ∈ J), add_eq_left]
                refine Finset.sum_eq_zero fun J hJ ↦ ?_
                have hJp := Finset.mem_filter.mp hJ
                rw [eval_ofFun _ ((Finset.mem_powerset.mp hJp.1).trans hI),
                  ite_eq_right_iff.mpr fun h ↦ False.elim (hJp.2 h), zero_mul]
          _ = ∑ K ∈ (I.erase x).powerset,
                a.eval (insert x K) * (subExp S a).eval (I.erase x \ K) := by
                refine Finset.sum_bij (fun J _ ↦ J.erase x)
                  (fun J hJ ↦ Finset.mem_powerset.mpr (Finset.erase_subset_erase x
                    (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)))
                  (fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
                    rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
                      ← Finset.insert_erase (Finset.mem_filter.mp hJ₂).2, heq])
                  (fun K hK ↦ ⟨insert x K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                    (Finset.insert_subset_iff.mpr
                      ⟨hxI, (Finset.mem_powerset.mp hK).trans (Finset.erase_subset x I)⟩),
                    Finset.mem_insert_self x K⟩,
                    Finset.erase_insert (fun h ↦
                      Finset.notMem_erase x I (Finset.mem_powerset.mp hK h))⟩) ?_
                intro J hJ
                have hJp := Finset.mem_filter.mp hJ
                have hsub : I.erase x \ J.erase x = I \ J := by
                  ext y; simp only [Finset.mem_sdiff, Finset.mem_erase]
                  exact ⟨fun ⟨⟨hyx, hyI⟩, hyJ⟩ ↦ ⟨hyI, fun h ↦ hyJ ⟨hyx, h⟩⟩,
                    fun ⟨hyI, hyJ⟩ ↦ ⟨⟨fun h ↦ hyJ (h ▸ hJp.2), hyI⟩, fun h ↦ hyJ h.2⟩⟩
                rw [Finset.insert_erase hJp.2,
                  eval_ofFun _ ((Finset.mem_powerset.mp hJp.1).trans hI),
                  ite_eq_left_iff.mpr (by simp [hJp.2]), hsub,
                  hsub0_L (I \ J) (Finset.sdiff_subset.trans hI)
                    (fun h ↦ (Finset.mem_sdiff.mp h).2 hJp.2)]
      rw [hLHS, sum_finpartition_insert hxI]
      refine Finset.sum_congr rfl fun K _ ↦ congrArg _ ?_
      have hcard_lt : (I.erase x \ K).card < n := by
        have h1 : (I.erase x \ K).card ≤ (I.erase x).card := Finset.card_le_card Finset.sdiff_subset
        have h2 : (I.erase x).card = n - 1 := by rw [Finset.card_erase_of_mem hxI, hn]
        have h3 : 0 < n := by rw [← hn]; exact Finset.card_pos.mpr ⟨x, hxI⟩
        omega
      exact ih (I.erase x \ K).card hcard_lt
        (Finset.sdiff_subset.trans ((Finset.erase_subset x I).trans hI)) rfl

/-- **Logarithmic-cumulant correspondence**: when `ψ.eval ∅ = 1` and `I ⊆ S` is nonempty,
`(subLogOneAdd S (ψ - 1)).eval I = setCumulantℂ I ψ.eval`. -/
theorem eval_subLogOneAdd_eq_setCumulantℂ [DecidableEq α] {S : Finset α}
    {ψ : SubsetAlgebra S} (hψ : ψ.eval ∅ = 1) {I : Finset α} (hI : I ⊆ S) (hIne : I.Nonempty) :
    (subLogOneAdd S (ψ - 1)).eval I = setCumulantℂ I ψ.eval := by
  have h0 : (ψ - 1).eval ∅ = 0 := by rw [eval_sub, hψ, eval_one_empty, sub_self]
  have ha0 : (subLogOneAdd S (ψ - 1)).eval ∅ = 0 := eval_subLogOneAdd_empty h0
  have hexp : subExp S (subLogOneAdd S (ψ - 1)) = ψ := by
    rw [subExp_subLogOneAdd h0]; abel
  symm
  refine setCumulantℂ_unique hIne fun J hJI _ ↦ ?_
  conv_lhs => rw [← hexp]
  exact eval_subExp_eq_sum_finpartition ha0 (hJI.trans hI)

end ExpLog

end SubsetAlgebra

end ProbabilityTheory

/-! ### 5. Jacobi Determinant Derivative, Amitsur's Identity, and `N = 2` Witness -/

namespace Matrix

private theorem adjugate_updateCol_eq {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) (j : n) (v : n → R) (i : n) :
    (M.updateCol j v).adjugate j i = M.adjugate j i := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.det_apply', Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  by_cases hσ : σ j = i
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [hσ]
    · have hσk : σ k ≠ i := fun h ↦ hkj (σ.injective (h.trans hσ.symm))
      simp [Matrix.updateRow_ne hσk, Matrix.updateCol_ne hkj]
  · let k : n := σ⁻¹ i
    have hkσ : σ k = i := Equiv.apply_symm_apply σ i
    have hkj : k ≠ j := fun h ↦ hσ (by rw [← h, hkσ])
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkσ, Pi.single_eq_of_ne hkj]),
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkσ, Pi.single_eq_of_ne hkj])]

/-- **Jacobi's determinant derivative formula** over any commutative polynomial ring `R[X]`:
`derivative (M.det) = (M.adjugate * M.map Polynomial.derivative).trace`. -/
theorem derivative_det {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n (Polynomial R)) :
    (M.det).derivative = (M.adjugate * M.map Polynomial.derivative).trace := by
  rw [Matrix.det_apply', Polynomial.derivative_sum]
  have hterm :
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : Polynomial R) * ∏ i, M (σ i) i).derivative =
        ∑ j : n, ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : Polynomial R) *
          ((∏ i ∈ Finset.univ.erase j, M (σ i) i) * (M (σ j) j).derivative) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Polynomial.C_eq_intCast, Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset,
      Finset.mul_sum]
  rw [hterm]
  have hcol (j : n) :
      (∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : Polynomial R) *
          ((∏ i ∈ Finset.univ.erase j, M (σ i) i) * (M (σ j) j).derivative)) =
        ∑ i : n, M.adjugate j i * (M i j).derivative := by
    have hdet :
        (M.updateCol j (fun i ↦ (M i j).derivative)).det =
          ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : Polynomial R) *
            ((∏ i ∈ Finset.univ.erase j, M (σ i) i) * (M (σ j) j).derivative) := by
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦
        Matrix.updateCol_ne (Finset.mem_erase.mp hi).1) (by simp)
    rw [← hdet, Matrix.det_eq_sum_mul_adjugate_col _ j]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.updateCol_self, adjugate_updateCol_eq, mul_comm]
  simp_rw [hcol]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

end Matrix

namespace ProbabilityTheory

section Amitsur

variable {α : Type*}

private theorem eval_matrix_pow_eq_zero_of_lt {S : Finset α} {N : ℕ}
    {B : Matrix (Fin N) (Fin N) (SubsetAlgebra S)} (hB : ∀ a b, (B a b).eval ∅ = 0)
    {m : ℕ} (a b : Fin N) {I : Finset α} (hI : I.card < m) : ((B ^ m) a b).eval I = 0 := by
  induction m generalizing a b I with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, SubsetAlgebra.eval_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    classical
    rw [SubsetAlgebra.eval_mul]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    by_cases hJeq : J = I
    · subst hJeq; rw [Finset.sdiff_self, hB k b, mul_zero]
    · have hJsub : J ⊂ I := (Finset.mem_powerset.mp hJ).ssubset_of_ne hJeq
      rw [ih a k ((Finset.card_lt_card hJsub).trans_le (Nat.lt_succ_iff.mp hI)), zero_mul]

private theorem matrix_pow_succ_card_eq_zero {S : Finset α} {N : ℕ}
    {B : Matrix (Fin N) (Fin N) (SubsetAlgebra S)} (hB : ∀ a b, (B a b).eval ∅ = 0) :
    B ^ (S.card + 1) = 0 := by
  refine Matrix.ext fun a b ↦ SubsetAlgebra.ext_eval fun I hI ↦ ?_
  rw [eval_matrix_pow_eq_zero_of_lt hB a b (Nat.lt_succ_of_le (Finset.card_le_card hI)),
    Matrix.zero_apply, SubsetAlgebra.eval_zero]

private theorem matrix_smul_pow {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (c : R) (M : Matrix n n R) (k : ℕ) : (c • M) ^ k = (c ^ k) • (M ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem eval_trace_pow_empty {S : Finset α} {N : ℕ}
    {B : Matrix (Fin N) (Fin N) (SubsetAlgebra S)} (hB : ∀ a b, (B a b).eval ∅ = 0)
    {m : ℕ} (hm : 0 < m) : ((B ^ m).trace).eval ∅ = 0 := by
  dsimp only [Matrix.trace, Matrix.diag]; rw [SubsetAlgebra.eval_sum]
  exact Finset.sum_eq_zero fun i _ ↦ eval_matrix_pow_eq_zero_of_lt hB i i hm

/-- **Amitsur's determinant-trace identity** in `SubsetAlgebra S`: for any `N : ℕ` and any matrix
`B : Matrix (Fin N) (Fin N) (SubsetAlgebra S)` with nilpotent entries `∀ a b, (B a b).eval ∅ = 0`,
`(1 + B).det = subExp S (∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1) ^ (m - 1) / m) • (B ^ m).trace)`.
-/
theorem det_one_add_eq_subExp_sum_trace_pow {S : Finset α} {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (SubsetAlgebra S)) (hB : ∀ a b, (B a b).eval ∅ = 0) :
    (1 + B).det = SubsetAlgebra.subExp S
      (∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (B ^ m).trace) := by
  let BX : Matrix (Fin N) (Fin N) (Polynomial (SubsetAlgebra S)) := Polynomial.C.mapMatrix B
  let Xpoly : Polynomial (SubsetAlgebra S) := Polynomial.X
  let M : Matrix (Fin N) (Fin N) (Polynomial (SubsetAlgebra S)) := 1 + Xpoly • BX
  let U : Matrix (Fin N) (Fin N) (Polynomial (SubsetAlgebra S)) :=
    ∑ k ∈ Finset.range (S.card + 1), ((-Xpoly) ^ k) • (BX ^ k)
  have hB_nil : B ^ (S.card + 1) = 0 := matrix_pow_succ_card_eq_zero hB
  have hBX_nil : BX ^ (S.card + 1) = 0 := by
    dsimp only [BX]; rw [← map_pow, hB_nil, map_zero]
  have hMU : M * U = 1 := by
    have hZ : (-(Xpoly • BX)) ^ (S.card + 1) = 0 := by
      rw [← neg_smul, matrix_smul_pow, hBX_nil, smul_zero]
    have hsum : U = ∑ k ∈ Finset.range (S.card + 1), (-(Xpoly • BX)) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← neg_smul, matrix_smul_pow]
    rw [hsum, SubsetAlgebra.one_add_mul_alt_geom_sum, hZ, sub_zero]
  have hadj : M.adjugate = M.det • U := by
    calc
      M.adjugate = M.adjugate * (M * U) := by rw [hMU, Matrix.mul_one]
      _ = (M.adjugate * M) * U := (Matrix.mul_assoc _ _ _).symm
      _ = M.det • U := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hM_deriv : M.map Polynomial.derivative = BX := by
    ext1 i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M, Xpoly, BX,
      RingHom.mapMatrix_apply, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, Polynomial.derivative_C, mul_zero, add_zero]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  let L : Polynomial (SubsetAlgebra S) :=
    ∑ m ∈ Finset.Ico 1 (S.card + 1),
      Polynomial.C (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (B ^ m).trace) * Polynomial.X ^ m
  have hL_deriv : L.derivative = (U * BX).trace := by
    have hL1 :
        L.derivative = ∑ m ∈ Finset.Ico 1 (S.card + 1),
          Polynomial.C ((-1 : ℂ) ^ (m - 1) • (B ^ m).trace) * Polynomial.X ^ (m - 1) := by
      dsimp only [L]; rw [Polynomial.derivative_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc,
        ← Polynomial.C_mul, mul_comm _ (((k + 1 : ℕ) : SubsetAlgebra S)), ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.add_succ_sub_one, add_zero]
      have hm0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hcoeff : ((k + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) = (-1 : ℂ) ^ k := by
        field_simp
      rw [hcoeff]
    have hshift :
        ∑ m ∈ Finset.Ico 1 (S.card + 1),
            Polynomial.C ((-1 : ℂ) ^ (m - 1) • (B ^ m).trace) * Polynomial.X ^ (m - 1) =
          ∑ k ∈ Finset.range S.card, (-Xpoly) ^ k * Polynomial.C ((B ^ (k + 1)).trace) := by
      refine Finset.sum_bij (fun m _ ↦ m - 1)
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
          by simp⟩) fun m hm ↦ ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1
      have hX : (-Xpoly) ^ k = Polynomial.C ((-1 : SubsetAlgebra S) ^ k) * Xpoly ^ k := by
        rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
      rw [Nat.add_succ_sub_one, add_zero, SubsetAlgebra.neg_one_pow_smul_eq, hX, Polynomial.C_mul]
      dsimp only [Xpoly]; ring
    have hUB :
        (U * BX).trace =
          ∑ k ∈ Finset.range S.card, (-Xpoly) ^ k * Polynomial.C ((B ^ (k + 1)).trace) := by
      dsimp only [U]
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.sum_range_succ,
        show (((-Xpoly) ^ S.card • BX ^ S.card) * BX).trace = 0 by
          rw [Matrix.smul_mul, ← pow_succ, hBX_nil, smul_zero, Matrix.trace_zero], add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, ← pow_succ, Matrix.trace_smul, smul_eq_mul]
      dsimp only [BX]; rw [← map_pow, RingHom.mapMatrix_apply]
      simp [Matrix.trace, Matrix.diag, map_sum]
    rw [hL1, hshift, hUB]
  have hD_deriv : M.det.derivative = M.det * L.derivative := by
    rw [Matrix.derivative_det, hM_deriv, hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      hL_deriv]
  have hL_eval : ∀ k, (L.coeff k).eval ∅ = 0 := fun k ↦ by
    dsimp only [L]; rw [SubsetAlgebra.coeff_sum_eq, SubsetAlgebra.eval_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [SubsetAlgebra.eval_smul, eval_trace_pow_empty hB (Finset.mem_Ico.mp hm).1, mul_zero]
    · exact SubsetAlgebra.eval_zero ∅
  let E : Polynomial (SubsetAlgebra S) :=
    ∑ m ∈ Finset.range (S.card + 1), ((m.factorial : ℂ)⁻¹) • (L ^ m)
  have hDE : M.det = E := by
    refine SubsetAlgebra.eq_of_derivative_eq_mul_of_coeff_zero hD_deriv
      (SubsetAlgebra.derivative_subExp_poly L hL_eval) ?_
    have hD0 : M.det.eval 0 = 1 := by
      have hm0 : (Polynomial.evalRingHom (0 : SubsetAlgebra S)).mapMatrix M = 1 := by
        ext1 i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
          M, Xpoly, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
        split_ifs <;> simp
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hm0, Matrix.det_one]
    have hL0 : L.eval 0 = 0 := by
      dsimp only [L]; rw [SubsetAlgebra.eval_poly_finset_sum]
      exact Finset.sum_eq_zero fun m hm ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hm).1; simp
    have hE0 : E.eval 0 = 1 := by
      dsimp only [E]; rw [SubsetAlgebra.eval_poly_finset_sum, Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        rw [SubsetAlgebra.eval_smul_pow, hL0, zero_pow (Nat.succ_ne_zero r), smul_zero]
      · simp
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hD0, hE0]
  have heval1 := congrArg (Polynomial.eval 1) hDE
  have hD1 : M.det.eval 1 = (1 + B).det := by
    have hm1 : (Polynomial.evalRingHom (1 : SubsetAlgebra S)).mapMatrix M = 1 + B := by
      ext1 i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
        M, Xpoly, BX, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> simp
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hm1]
  have hL1 : L.eval 1 =
      ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (B ^ m).trace := by
    dsimp only [L]; rw [SubsetAlgebra.eval_poly_finset_sum]; simp
  have hE1 : E.eval 1 = SubsetAlgebra.subExp S
      (∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (B ^ m).trace) := by
    dsimp only [E]; rw [SubsetAlgebra.eval_poly_finset_sum, SubsetAlgebra.subExp_def]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [SubsetAlgebra.eval_smul_pow, hL1]
  rw [hD1, hE1] at heval1; exact heval1

/-- Logarithmic form of **Amitsur's determinant-trace identity**: for any `N : ℕ` and any matrix
`B : Matrix (Fin N) (Fin N) (SubsetAlgebra S)` with nilpotent entries `∀ a b, (B a b).eval ∅ = 0`,
`subLogOneAdd S ((1 + B).det - 1)` equals the alternating trace power sum. -/
theorem subLogOneAdd_det_one_add_eq_sum_trace_pow {S : Finset α} {N : ℕ}
    (B : Matrix (Fin N) (Fin N) (SubsetAlgebra S)) (hB : ∀ a b, (B a b).eval ∅ = 0) :
    SubsetAlgebra.subLogOneAdd S ((1 + B).det - 1) =
      ∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (B ^ m).trace := by
  have hL0 : (∑ m ∈ Finset.Ico 1 (S.card + 1),
      ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (B ^ m).trace).eval ∅ = 0 := by
    rw [SubsetAlgebra.eval_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [SubsetAlgebra.eval_smul, eval_trace_pow_empty hB (Finset.mem_Ico.mp hm).1, mul_zero]
  rw [det_one_add_eq_subExp_sum_trace_pow B hB, SubsetAlgebra.subLogOneAdd_subExp hL0]

/-- **Concrete `N = 2` matrix witness for Amitsur's identity**: on `S = {0, 1}`, for the
`2 × 2` upper-triangular nilpotent-entry matrix with diagonal `(single S 0, single S 1)` and
superdiagonal `single S 0 + single S 1`, both sides of Amitsur's identity equal
`1 + single S 0 + single S 1 + single S 0 * single S 1`, evaluating to `1` on `{0, 1}`. -/
theorem det_one_add_two_witness :
    let S : Finset ℕ := {0, 1}
    let e₀ := SubsetAlgebra.single S 0
    let e₁ := SubsetAlgebra.single S 1
    let B : Matrix (Fin 2) (Fin 2) (SubsetAlgebra S) :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => e₀ | 0, 1 => e₀ + e₁ | 1, 0 => 0 | 1, 1 => e₁
    (1 + B).det = SubsetAlgebra.subExp S
        (∑ m ∈ Finset.Ico 1 (S.card + 1), ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) • (B ^ m).trace) ∧
      (1 + B).det = 1 + e₀ + e₁ + e₀ * e₁ ∧
      (1 + B).det.eval {0, 1} = 1 := by
  intro S e₀ e₁ B
  have hB0 : ∀ a b, (B a b).eval ∅ = 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [B]
    · exact SubsetAlgebra.eval_single_empty S 0
    · rw [SubsetAlgebra.eval_add, SubsetAlgebra.eval_single_empty,
        SubsetAlgebra.eval_single_empty, add_zero]
    · exact SubsetAlgebra.eval_zero ∅
    · exact SubsetAlgebra.eval_single_empty S 1
  have hdet : (1 + B).det = 1 + e₀ + e₁ + e₀ * e₁ := by
    rw [Matrix.det_fin_two]; simp [B]; ring
  refine ⟨det_one_add_eq_subExp_sum_trace_pow B hB0, hdet, ?_⟩
  have hmul : (e₀ * e₁).eval {0, 1} = 1 := by
    rw [SubsetAlgebra.eval_mul_of_mem _ _ Subset.rfl, Finset.sum_eq_single {0}]
    · rw [show ({0, 1} : Finset ℕ) \ {0} = {1} by decide,
        SubsetAlgebra.eval_single_of_mem (by decide : (0 : ℕ) ∈ S),
        SubsetAlgebra.eval_single_of_mem (by decide : (1 : ℕ) ∈ S)]
      simp
    · intro J _ hJ0; rw [SubsetAlgebra.eval_single]
      split_ifs with h
      · exact False.elim (hJ0 h.1)
      · rw [zero_mul]
    · intro hmem; exact False.elim (hmem (by decide))
  rw [hdet, SubsetAlgebra.eval_add, SubsetAlgebra.eval_add, SubsetAlgebra.eval_add,
    SubsetAlgebra.eval_one_of_ne_empty (by decide), SubsetAlgebra.eval_single,
    SubsetAlgebra.eval_single, hmul]
  simp [show ({0, 1} : Finset ℕ) ≠ {0} by decide, show ({0, 1} : Finset ℕ) ≠ {1} by decide]

end Amitsur

end ProbabilityTheory
