module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoBidegree
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Right Braided Skew Derivations and Coinvariant Decomposition

This module constructs the right braided skew derivation `rightSkewDeriv q k` on `FreeAlgebra R I`
commuting with every left braided skew derivation `skewDeriv q j`, proves the iterated $q$-binomial
Leibniz formulas for both left and right skew derivations and their nilpotency at
`quantumTruncOrder (q k k) = N`, descends `rightSkewDeriv q k` to `nicholsRightSkewDeriv q k`, and
establishes the bidegree-graded direct-sum decomposition
`(Fin N₀ → kerRightSubalgebra q) ≃ₗ[K] NicholsAlgebra q`.

## Main declarations

- `NicholsAlgebra.rightSkewDeriv`, `NicholsAlgebra.rightSkewDeriv_mul`,
  `NicholsAlgebra.skewDeriv_rightSkewDeriv_comm`,
  `NicholsAlgebra.iterate_rightSkewDeriv_mul`, `NicholsAlgebra.iterate_skewDeriv_mul`,
  `NicholsAlgebra.qBinom_eq_zero_of_quantumTruncOrder_eq_coe`,
  `NicholsAlgebra.iterate_rightSkewDeriv_eq_zero_of_quantumTruncOrder_eq_coe`,
  `NicholsAlgebra.iterate_skewDeriv_eq_zero_of_quantumTruncOrder_eq_coe`.
- `NicholsAlgebra.nicholsRightSkewDeriv`,
  `NicholsAlgebra.nicholsRightSkewDeriv_nicholsRootVector_eq_zero`,
  `NicholsAlgebra.iterate_nicholsRightSkewDeriv_eq_zero`,
  `NicholsAlgebra.iterate_nicholsSkewDeriv_eq_zero`.
- `NicholsAlgebra.kerRightSubalgebra`, `NicholsAlgebra.kerRightBideg`,
  `NicholsAlgebra.kerRightMulLinearMap`, `NicholsAlgebra.kerRightMulLinearEquiv`,
  `NicholsAlgebra.finrank_nicholsBidegSubmodule_eq_sum_kerRightBideg`.
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

/-! ### 1. Right braided skew derivations on `FreeAlgebra R I` -/

section RightSkewDerivation

variable {I R : Type*} [CommSemiring R]

private theorem iterate_linearMap_zero {M : Type*} [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Upper-triangular `2 × 2` matrix lift encoding the `k`-th right braided skew derivation
together with the identity and `rowTwist q k` on the diagonal. -/
@[no_expose] noncomputable def rightSkewDerivLift (q : Matrix I I R) (k : I) :
    FreeAlgebra R I →ₐ[R] Matrix (Fin 2) (Fin 2) (FreeAlgebra R I) := by
  classical
  exact FreeAlgebra.lift R fun a ↦
    Matrix.of fun r s : Fin 2 ↦
      match r, s with
      | 0, 0 => FreeAlgebra.ι R a | 0, 1 => if a = k then 1 else 0
      | 1, 0 => 0 | 1, 1 => rowTwist q k (FreeAlgebra.ι R a)

/-- The `k`-th right braided skew derivation `∂_k^R` on `FreeAlgebra R I` satisfying
`∂_k^R(u * v) = ∂_k^R(u) * rowTwist q k v + u * ∂_k^R(v)`. -/
@[no_expose] noncomputable def rightSkewDeriv (q : Matrix I I R) (k : I) :
    FreeAlgebra R I →ₗ[R] FreeAlgebra R I where
  toFun u := rightSkewDerivLift q k u 0 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem rightSkewDeriv_apply_eq_lift (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    rightSkewDeriv q k u = rightSkewDerivLift q k u 0 1 := rfl

private theorem rightSkewDerivLift_entries (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    rightSkewDerivLift q k u 0 0 = u ∧
      rightSkewDerivLift q k u 1 0 = 0 ∧
      rightSkewDerivLift q k u 1 1 = rowTwist q k u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  | grade1 a => classical simp [rightSkewDerivLift]
  | mul u v ihu ihv =>
    rcases ihu with ⟨hu00, hu10, hu11⟩; rcases ihv with ⟨hv00, hv10, hv11⟩
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨by rw [hu00, hv00, hv10, mul_zero, add_zero],
      by rw [hu10, zero_mul, hv10, mul_zero, add_zero],
      by rw [hu10, zero_mul, hu11, hv11, zero_add]⟩
  | add u v ihu ihv =>
    rcases ihu with ⟨hu00, hu10, hu11⟩; rcases ihv with ⟨hv00, hv10, hv11⟩
    simp [map_add, hu00, hu10, hu11, hv00, hv10, hv11]

@[simp] theorem rightSkewDeriv_algebraMap (q : Matrix I I R) (k : I) (r : R) :
    rightSkewDeriv q k (algebraMap R (FreeAlgebra R I) r) = 0 := by
  rw [rightSkewDeriv_apply_eq_lift, AlgHom.commutes]
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]

@[simp] theorem rightSkewDeriv_one (q : Matrix I I R) (k : I) : rightSkewDeriv q k 1 = 0 := by
  simpa using rightSkewDeriv_algebraMap q k 1

@[simp] theorem rightSkewDeriv_ι_self (q : Matrix I I R) (k : I) :
    rightSkewDeriv q k (FreeAlgebra.ι R k) = 1 := by
  classical simp [rightSkewDeriv_apply_eq_lift, rightSkewDerivLift]

theorem rightSkewDeriv_ι_of_ne (q : Matrix I I R) {k a : I} (h : a ≠ k) :
    rightSkewDeriv q k (FreeAlgebra.ι R a) = 0 := by
  classical simp [rightSkewDeriv_apply_eq_lift, rightSkewDerivLift, h]

theorem rightSkewDeriv_mul (q : Matrix I I R) (k : I) (u v : FreeAlgebra R I) :
    rightSkewDeriv q k (u * v) =
      rightSkewDeriv q k u * rowTwist q k v + u * rightSkewDeriv q k v := by
  rcases rightSkewDerivLift_entries q k u with ⟨hu00, _, _⟩
  rcases rightSkewDerivLift_entries q k v with ⟨_, _, hv11⟩
  rw [rightSkewDeriv_apply_eq_lift, rightSkewDeriv_apply_eq_lift, rightSkewDeriv_apply_eq_lift,
    map_mul, Matrix.mul_apply, Fin.sum_univ_two, hu00, hv11, add_comm]

theorem rightSkewDeriv_rowTwist (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    rightSkewDeriv q k (rowTwist q i u) = q i k • rowTwist q i (rightSkewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical rw [rowTwist_ι, map_smul]
    by_cases hak : a = k
    · subst hak; simp
    · simp [rightSkewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [map_mul, rightSkewDeriv_mul, ihu, ihv, rightSkewDeriv_mul, map_add, map_mul, map_mul,
      rowTwist_comm, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add, smul_add]

theorem rightSkewDeriv_colTwist (q : Matrix I I R) (k i : I) (u : FreeAlgebra R I) :
    rightSkewDeriv q k (colTwist q i u) = q k i • colTwist q i (rightSkewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical rw [colTwist_ι, map_smul]
    by_cases hak : a = k
    · subst hak; simp
    · simp [rightSkewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [map_mul, rightSkewDeriv_mul, ihu, ihv, rightSkewDeriv_mul, map_add, map_mul, map_mul,
      rowTwist_colTwist_comm, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add, smul_add]

/-- Exact commutation between left and right braided skew derivations on `FreeAlgebra R I`. -/
theorem skewDeriv_rightSkewDeriv_comm (q : Matrix I I R) (j k : I) (u : FreeAlgebra R I) :
    skewDeriv q j (rightSkewDeriv q k u) = rightSkewDeriv q k (skewDeriv q j u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical
    by_cases haj : a = j
    · subst haj; simp
      by_cases hjk : a = k
      · subst hjk; simp
      · simp [rightSkewDeriv_ι_of_ne q hjk]
    · simp [skewDeriv_ι_of_ne q haj]
      by_cases hak : a = k
      · subst hak; simp
      · simp [rightSkewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [rightSkewDeriv_mul, map_add, skewDeriv_mul, skewDeriv_mul, skewDeriv_rowTwist, ihu, ihv,
      skewDeriv_mul, map_add, rightSkewDeriv_mul, rightSkewDeriv_mul, rightSkewDeriv_colTwist,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    abel
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, map_add, map_add]

theorem algebraMapInv_rightSkewDeriv_eq_skewDeriv (q : Matrix I I R) (k : I)
    (u : FreeAlgebra R I) :
    FreeAlgebra.algebraMapInv (rightSkewDeriv q k u) =
      FreeAlgebra.algebraMapInv (skewDeriv q k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a =>
    classical
    by_cases hak : a = k
    · subst hak; simp
    · simp [rightSkewDeriv_ι_of_ne q hak, skewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [rightSkewDeriv_mul, skewDeriv_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      algebraMapInv_rowTwist, algebraMapInv_colTwist, ihu, ihv]
  | add u v ihu ihv => rw [map_add, map_add, map_add, map_add, ihu, ihv]

theorem rightSkewDeriv_ι_pow_self_succ (q : Matrix I I R) (i : I) (n : ℕ) :
    rightSkewDeriv q i (FreeAlgebra.ι R i ^ (n + 1)) =
      QAnalogue.qInt (q i i) (n + 1) • (FreeAlgebra.ι R i ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (FreeAlgebra.ι R i) (n + 1), rightSkewDeriv_mul, rightSkewDeriv_ι_self, one_mul,
      rowTwist_ι_pow, ih, Algebra.mul_smul_comm, ← pow_succ', ← add_smul, add_comm,
      ← QAnalogue.qInt_succ]

theorem rightSkewDeriv_zero_mem_freeBidegSubmodule (q : Matrix (Fin 2) (Fin 2) R) {a b : ℕ}
    {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R (a + 1, b)) :
    rightSkewDeriv q 0 u ∈ freeBidegSubmodule R (a, b) := by
  have hlist : ∀ l : List (Fin 2),
      rightSkewDeriv q 0 (l.map (FreeAlgebra.ι R)).prod =
        ∑ r : Fin l.length,
          if l[r] = 0 then
            ((l.drop (r + 1)).map (q 0 ·)).prod •
              (((l.take r).map (FreeAlgebra.ι R)).prod *
                ((l.drop (r + 1)).map (FreeAlgebra.ι R)).prod)
          else 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.prod_cons, rightSkewDeriv_mul, ih, List.length_cons]
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · by_cases hc : c = 0
        · subst hc
          simp only [rightSkewDeriv_ι_self, one_mul, Fin.val_zero, List.take_zero,
            List.map_nil, List.prod_nil, List.drop_succ_cons, List.drop_zero]
          have hrt : ∀ m : List (Fin 2),
              rowTwist q 0 (m.map (FreeAlgebra.ι R)).prod =
                (m.map (q 0 ·)).prod • (m.map (FreeAlgebra.ι R)).prod := fun m ↦ by
            induction m with
            | nil => simp
            | cons x m ihm =>
              simp only [List.map_cons, List.prod_cons, map_mul, rowTwist_ι, ihm,
                Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
          exact hrt l
        · simp [hc, rightSkewDeriv_ι_of_ne q hc]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hget : (c :: l)[r.succ] = l[r] := rfl
        simp only [hget, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
          List.prod_cons]
        split_ifs
        · rw [Algebra.mul_smul_comm, mul_assoc]
        · simp
  rw [freeBideg_repr_sum u, map_sum]
  refine sum_mem fun w hw ↦ ?_
  have hwd : wordBideg w = (a + 1, b) := by
    by_contra hne
    have hz := hu w hne
    rw [← FreeAlgebra.repr_basisFreeMonoid_apply] at hz
    exact Finsupp.mem_support_iff.mp hw hz
  rw [map_smul, TauCeti.basisFreeMonoid_apply, hlist w.toList]
  refine Submodule.smul_mem _ _ (sum_mem fun r _ ↦ ?_)
  split_ifs with hr
  · refine Submodule.smul_mem _ _ ?_
    have hprod : ((w.toList.take r).map (FreeAlgebra.ι R)).prod *
        ((w.toList.drop (r + 1)).map (FreeAlgebra.ι R)).prod =
        FreeAlgebra.basisFreeMonoid R (Fin 2)
          (FreeMonoid.ofList (w.toList.take r ++ w.toList.drop (r + 1))) := by
      simp [TauCeti.basisFreeMonoid_apply, List.map_append, List.prod_append]
    rw [hprod]
    refine basisFreeMonoid_mem_freeBidegSubmodule ?_
    have hdel := wordBideg_delete_pos w r 0 hr
    rw [hwd] at hdel
    simp only [↓reduceIte, Fin.zero_ne_one] at hdel
    exact Prod.ext (by omega) (by omega)
  · exact zero_mem _

theorem rightSkewDeriv_zero_eq_zero_of_mem_freeBidegSubmodule_zero (q : Matrix (Fin 2) (Fin 2) R)
    {b : ℕ} {u : FreeAlgebra R (Fin 2)} (hu : u ∈ freeBidegSubmodule R (0, b)) :
    rightSkewDeriv q 0 u = 0 := by
  have h0 : ∀ l : List (Fin 2), l.count 0 = 0 →
      rightSkewDeriv q 0 (l.map (FreeAlgebra.ι R)).prod = 0 := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons c l ih =>
      rcases fin2_eq_zero_or_one c with rfl | rfl
      · simp at hl
      · simp only [List.count_cons, show ((1 : Fin 2) == 0) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl
        simp [rightSkewDeriv_mul, rightSkewDeriv_ι_of_ne q Fin.zero_ne_one.symm, ih hl]
  rw [freeBideg_repr_sum u, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hwd : wordBideg w = (0, b) := by
    by_contra hne
    have hz := hu w hne
    rw [← FreeAlgebra.repr_basisFreeMonoid_apply] at hz
    exact Finsupp.mem_support_iff.mp hw hz
  rw [map_smul, TauCeti.basisFreeMonoid_apply, h0 w.toList (congrArg Prod.fst hwd), smul_zero]

/-- Iterated right skew derivation $q$-binomial Leibniz formula on `FreeAlgebra R I`. -/
theorem iterate_rightSkewDeriv_mul (q : Matrix I I R) (k : I) (n : ℕ) (u v : FreeAlgebra R I) :
    (rightSkewDeriv q k)^[n] (u * v) =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q k k) n j •
          ((rightSkewDeriv q k)^[j] u * (rowTwist q k)^[j] ((rightSkewDeriv q k)^[n - j] v)) := by
  have hcomm_iter : ∀ (j : ℕ) (x : FreeAlgebra R I),
      rightSkewDeriv q k ((rowTwist q k)^[j] x) =
        q k k ^ j • (rowTwist q k)^[j] (rightSkewDeriv q k x) := fun j ↦ by
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', rightSkewDeriv_rowTwist, ih, map_smul, smul_smul,
        pow_succ', ← Function.iterate_succ_apply' (rowTwist q k)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_smul, rightSkewDeriv_mul, smul_add, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q k k) n j •
          (rightSkewDeriv q k ((rightSkewDeriv q k)^[j] u) *
            rowTwist q k ((rowTwist q k)^[j] ((rightSkewDeriv q k)^[n - j] v)))) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then 0 else QAnalogue.qBinom (q k k) n (j - 1)) •
            ((rightSkewDeriv q k)^[j] u *
              (rowTwist q k)^[j] ((rightSkewDeriv q k)^[n + 1 - j] v)) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        Function.iterate_succ_apply']
    have h2 : (∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q k k) n j •
          ((rightSkewDeriv q k)^[j] u *
            rightSkewDeriv q k ((rowTwist q k)^[j] ((rightSkewDeriv q k)^[n - j] v)))) =
        ∑ j ∈ Finset.range (n + 2),
          (q k k ^ j * QAnalogue.qBinom (q k k) n j) •
            ((rightSkewDeriv q k)^[j] u *
              (rowTwist q k)^[j] ((rightSkewDeriv q k)^[n + 1 - j] v)) := by
      rw [Finset.sum_range_succ _ (n + 1),
        QAnalogue.qBinom_eq_zero_of_lt (q k k) (Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hcomm_iter j, Algebra.mul_smul_comm, smul_smul, mul_comm (QAnalogue.qBinom _ _ _),
        ← Function.iterate_succ_apply' (rightSkewDeriv q k) (n - j),
        show (n - j).succ = n + 1 - j by omega]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul]
      congr 1
      rw [QAnalogue.qBinom_succ_succ, add_comm]

/-- Iterated left skew derivation $q$-binomial Leibniz formula on `FreeAlgebra R I`. -/
theorem iterate_skewDeriv_mul (q : Matrix I I R) (k : I) (n : ℕ) (u v : FreeAlgebra R I) :
    (skewDeriv q k)^[n] (u * v) =
      ∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q k k) n j •
          ((colTwist q k)^[n - j] ((skewDeriv q k)^[j] u) * (skewDeriv q k)^[n - j] v) := by
  have hcomm_iter : ∀ (r : ℕ) (x : FreeAlgebra R I),
      skewDeriv q k ((colTwist q k)^[r] x) =
        q k k ^ r • (colTwist q k)^[r] (skewDeriv q k x) := fun r ↦ by
    induction r with
    | zero => intro x; simp
    | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply', skewDeriv_colTwist, ih, map_smul, smul_smul, pow_succ',
        ← Function.iterate_succ_apply' (colTwist q k)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_smul, skewDeriv_mul, smul_add, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q k k) n j •
          (skewDeriv q k ((colTwist q k)^[n - j] ((skewDeriv q k)^[j] u)) *
            (skewDeriv q k)^[n - j] v)) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then 0 else q k k ^ (n - (j - 1)) * QAnalogue.qBinom (q k k) n (j - 1)) •
            ((colTwist q k)^[n + 1 - j] ((skewDeriv q k)^[j] u) *
              (skewDeriv q k)^[n + 1 - j] v) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        hcomm_iter, Algebra.smul_mul_assoc, smul_smul, mul_comm (QAnalogue.qBinom _ _ _),
        Function.iterate_succ_apply']
    have h2 : (∑ j ∈ Finset.range (n + 1),
        QAnalogue.qBinom (q k k) n j •
          (colTwist q k ((colTwist q k)^[n - j] ((skewDeriv q k)^[j] u)) *
            skewDeriv q k ((skewDeriv q k)^[n - j] v))) =
        ∑ j ∈ Finset.range (n + 2),
          QAnalogue.qBinom (q k k) n j •
            ((colTwist q k)^[n + 1 - j] ((skewDeriv q k)^[j] u) *
              (skewDeriv q k)^[n + 1 - j] v) := by
      rw [Finset.sum_range_succ _ (n + 1),
        QAnalogue.qBinom_eq_zero_of_lt (q k k) (Nat.lt_succ_self n), zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Function.iterate_succ_apply' (colTwist q k) (n - j),
        ← Function.iterate_succ_apply' (skewDeriv q k) (n - j),
        show (n - j).succ = n + 1 - j by omega]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul]
      congr 1
      rw [QAnalogue.qBinom_succ_succ', add_comm]

theorem qBinom_eq_zero_of_quantumTruncOrder_eq_coe {K : Type*} [CommRing K] [IsDomain K]
    {v : K} {N j : ℕ} (hN : quantumTruncOrder v = (N : ℕ∞)) (hj1 : 1 ≤ j) (hjN : j < N) :
    QAnalogue.qBinom v N j = 0 := by
  have hmul := QAnalogue.qBinom_mul_qFactorial v (le_of_lt hjN)
  have hfz : QAnalogue.qFactorial v N = 0 :=
    (qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hN N).mpr le_rfl
  rw [hfz] at hmul
  have hne1 : QAnalogue.qFactorial v j ≠ 0 :=
    qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe hN hjN
  have hne2 : QAnalogue.qFactorial v (N - j) ≠ 0 :=
    qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe hN (by omega)
  exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hne1 hne2)

theorem iterate_rightSkewDeriv_eq_zero_of_quantumTruncOrder_eq_coe {K : Type*} [CommRing K]
    [IsDomain K] (q : Matrix I I K) (k : I) {N : ℕ}
    (hN : quantumTruncOrder (q k k) = (N : ℕ∞)) (u : FreeAlgebra K I) :
    (rightSkewDeriv q k)^[N] u = 0 := by
  have hN2 : 2 ≤ N := two_le_of_quantumTruncOrder_eq_coe hN
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Function.iterate_succ_apply, rightSkewDeriv_algebraMap, iterate_linearMap_zero]
  | grade1 a =>
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    classical
    by_cases hak : a = k
    · subst hak; rw [rightSkewDeriv_ι_self, rightSkewDeriv_one, iterate_linearMap_zero]
    · rw [rightSkewDeriv_ι_of_ne q hak, map_zero, iterate_linearMap_zero]
  | mul u v ihu ihv =>
    rw [iterate_rightSkewDeriv_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [ihv]
    · rcases eq_or_lt_of_le hjle with rfl | hjlt
      · simp [ihu]
      · rw [qBinom_eq_zero_of_quantumTruncOrder_eq_coe hN hjpos hjlt, zero_smul]
  | add u v ihu ihv =>
    have hadd : ∀ n (x y : FreeAlgebra K I),
        (rightSkewDeriv q k)^[n] (x + y) =
          (rightSkewDeriv q k)^[n] x + (rightSkewDeriv q k)^[n] y := fun n ↦ by
      induction n with
      | zero => intro _ _; rfl
      | succ n ihn => intro x y; simp only [Function.iterate_succ_apply', ihn, map_add]
    rw [hadd, ihu, ihv, add_zero]

theorem iterate_skewDeriv_eq_zero_of_quantumTruncOrder_eq_coe {K : Type*} [CommRing K]
    [IsDomain K] (q : Matrix I I K) (k : I) {N : ℕ}
    (hN : quantumTruncOrder (q k k) = (N : ℕ∞)) (u : FreeAlgebra K I) :
    (skewDeriv q k)^[N] u = 0 := by
  have hN2 : 2 ≤ N := two_le_of_quantumTruncOrder_eq_coe hN
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Function.iterate_succ_apply, skewDeriv_algebraMap, iterate_linearMap_zero]
  | grade1 a =>
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    classical
    by_cases hak : a = k
    · subst hak; rw [skewDeriv_ι_self, skewDeriv_one, iterate_linearMap_zero]
    · rw [skewDeriv_ι_of_ne q hak, map_zero, iterate_linearMap_zero]
  | mul u v ihu ihv =>
    rw [iterate_skewDeriv_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [ihv]
    · rcases eq_or_lt_of_le hjle with rfl | hjlt
      · simp [ihu]
      · rw [qBinom_eq_zero_of_quantumTruncOrder_eq_coe hN hjpos hjlt, zero_smul]
  | add u v ihu ihv =>
    have hadd : ∀ n (x y : FreeAlgebra K I),
        (skewDeriv q k)^[n] (x + y) =
          (skewDeriv q k)^[n] x + (skewDeriv q k)^[n] y := fun n ↦ by
      induction n with
      | zero => intro _ _; rfl
      | succ n ihn => intro x y; simp only [Function.iterate_succ_apply', ihn, map_add]
    rw [hadd, ihu, ihv, add_zero]

end RightSkewDerivation

/-! ### 2. Descended right skew derivation on `NicholsAlgebra q` -/

section DescendedRightSkewDerivation

variable {I R : Type*} [CommRing R]

theorem rightSkewDeriv_mem_nicholsRadical {q : Matrix I I R} (k : I) {u : FreeAlgebra R I}
    (hu : u ∈ nicholsRadical q) : rightSkewDeriv q k u ∈ nicholsRadical q := fun w ↦ by
  have hcomm : iteratedSkewDeriv q w (rightSkewDeriv q k u) =
      rightSkewDeriv q k (iteratedSkewDeriv q w u) := by
    induction w with
    | nil => rfl
    | cons j rest ih =>
      simp only [iteratedSkewDeriv_cons_apply, ih, skewDeriv_rightSkewDeriv_comm]
  rw [hcomm, algebraMapInv_rightSkewDeriv_eq_skewDeriv]
  exact hu (k :: w)

/-- The `k`-th right braided skew derivation descended to `NicholsAlgebra q`. -/
noncomputable def nicholsRightSkewDeriv (q : Matrix I I R) (k : I) :
    NicholsAlgebra q →ₗ[R] NicholsAlgebra q where
  toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup
    ((mk q).toLinearMap.comp (rightSkewDeriv q k)).toAddMonoidHom fun _ hu ↦
      mk_eq_zero_iff.mpr (rightSkewDeriv_mem_nicholsRadical k hu)
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := mk_surjective q x
    change mk q (rightSkewDeriv q k (r • u)) = r • mk q (rightSkewDeriv q k u)
    rw [map_smul, map_smul]

@[simp] theorem nicholsRightSkewDeriv_mk (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    nicholsRightSkewDeriv q k (mk q u) = mk q (rightSkewDeriv q k u) := rfl

@[simp] theorem nicholsRightSkewDeriv_one (q : Matrix I I R) (k : I) :
    nicholsRightSkewDeriv q k 1 = 0 := by
  rw [← map_one (mk q), nicholsRightSkewDeriv_mk, rightSkewDeriv_one, map_zero]

@[simp] theorem nicholsRightSkewDeriv_ι_self (q : Matrix I I R) (k : I) :
    nicholsRightSkewDeriv q k (ι q k) = 1 := by
  rw [← mk_ι, nicholsRightSkewDeriv_mk, rightSkewDeriv_ι_self, map_one]

theorem nicholsRightSkewDeriv_ι_of_ne (q : Matrix I I R) {k a : I} (h : a ≠ k) :
    nicholsRightSkewDeriv q k (ι q a) = 0 := by
  rw [← mk_ι, nicholsRightSkewDeriv_mk, rightSkewDeriv_ι_of_ne q h, map_zero]

theorem nicholsRightSkewDeriv_mul (q : Matrix I I R) (k : I) (x y : NicholsAlgebra q) :
    nicholsRightSkewDeriv q k (x * y) =
      nicholsRightSkewDeriv q k x * nicholsRowTwist q k y + x * nicholsRightSkewDeriv q k y := by
  obtain ⟨u, rfl⟩ := mk_surjective q x; obtain ⟨v, rfl⟩ := mk_surjective q y
  rw [← map_mul, nicholsRightSkewDeriv_mk, rightSkewDeriv_mul, map_add, map_mul, map_mul,
    nicholsRightSkewDeriv_mk, nicholsRightSkewDeriv_mk, nicholsRowTwist_mk]

theorem nicholsRightSkewDeriv_ι_pow_self_succ (q : Matrix I I R) (i : I) (n : ℕ) :
    nicholsRightSkewDeriv q i (ι q i ^ (n + 1)) =
      QAnalogue.qInt (q i i) (n + 1) • (ι q i ^ n) := by
  rw [ι_def, ← map_pow, nicholsRightSkewDeriv_mk, rightSkewDeriv_ι_pow_self_succ, map_smul,
    map_pow]

theorem nicholsSkewDeriv_nicholsRightSkewDeriv_comm (q : Matrix I I R) (j k : I)
    (x : NicholsAlgebra q) :
    nicholsSkewDeriv q j (nicholsRightSkewDeriv q k x) =
      nicholsRightSkewDeriv q k (nicholsSkewDeriv q j x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  simp only [nicholsSkewDeriv_mk, nicholsRightSkewDeriv_mk, skewDeriv_rightSkewDeriv_comm]

theorem nicholsRightSkewDeriv_nicholsRowTwist (q : Matrix I I R) (k i : I)
    (x : NicholsAlgebra q) :
    nicholsRightSkewDeriv q k (nicholsRowTwist q i x) =
      q i k • nicholsRowTwist q i (nicholsRightSkewDeriv q k x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  simp only [nicholsRightSkewDeriv_mk, nicholsRowTwist_mk, rightSkewDeriv_rowTwist, map_smul]

theorem nicholsRightSkewDeriv_nicholsColTwist (q : Matrix I I R) (k i : I)
    (x : NicholsAlgebra q) :
    nicholsRightSkewDeriv q k (nicholsColTwist q i x) =
      q k i • nicholsColTwist q i (nicholsRightSkewDeriv q k x) := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  simp only [nicholsRightSkewDeriv_mk, nicholsColTwist_mk, rightSkewDeriv_colTwist, map_smul]

theorem nicholsRightSkewDeriv_nicholsRootVector_eq_zero (q : Matrix I I R) {i j : I}
    (hij : i ≠ j) (m : ℕ) :
    nicholsRightSkewDeriv q i (nicholsRootVector q i j m) = 0 := by
  induction m with
  | zero => exact nicholsRightSkewDeriv_ι_of_ne q hij.symm
  | succ m ih =>
    rw [nicholsRootVector_succ, nicholsBraidedAdjoint_apply, map_sub,
      nicholsRightSkewDeriv_mul, nicholsRightSkewDeriv_mul, nicholsRightSkewDeriv_ι_self,
      nicholsRightSkewDeriv_nicholsRowTwist, ih, map_zero, smul_zero, mul_zero, zero_mul,
      one_mul, add_zero, zero_add, mul_one, sub_self]

theorem iterate_nicholsRightSkewDeriv_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    (q : Matrix I I K) (k : I) {N : ℕ} (hN : quantumTruncOrder (q k k) = (N : ℕ∞))
    (x : NicholsAlgebra q) : (nicholsRightSkewDeriv q k)^[N] x = 0 := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  have hmk : ∀ n, (nicholsRightSkewDeriv q k)^[n] (mk q u) =
      mk q ((rightSkewDeriv q k)^[n] u) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, nicholsRightSkewDeriv_mk]
  rw [hmk, iterate_rightSkewDeriv_eq_zero_of_quantumTruncOrder_eq_coe q k hN u, map_zero]

theorem iterate_nicholsSkewDeriv_eq_zero {K : Type*} [CommRing K] [IsDomain K]
    (q : Matrix I I K) (k : I) {N : ℕ} (hN : quantumTruncOrder (q k k) = (N : ℕ∞))
    (x : NicholsAlgebra q) : (nicholsSkewDeriv q k)^[N] x = 0 := by
  obtain ⟨u, rfl⟩ := mk_surjective q x
  have hmk : ∀ n, (nicholsSkewDeriv q k)^[n] (mk q u) =
      mk q ((skewDeriv q k)^[n] u) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, nicholsSkewDeriv_mk]
  rw [hmk, iterate_skewDeriv_eq_zero_of_quantumTruncOrder_eq_coe q k hN u, map_zero]

end DescendedRightSkewDerivation

/-! ### 3. Right-coinvariant decomposition `B = ⨁_{r < N₀} A · x₀^r` -/

section KerRightDecomposition

variable {K : Type*} [Field K]

/-- The right-coinvariant subalgebra $A = \ker(\partial_0^R) \subseteq \mathfrak{B}(q)$. -/
noncomputable def kerRightSubalgebra (q : Matrix (Fin 2) (Fin 2) K) :
    Subalgebra K (NicholsAlgebra q) where
  carrier := {x | nicholsRightSkewDeriv q 0 x = 0}
  mul_mem' {x y} hx hy := by
    change nicholsRightSkewDeriv q 0 (x * y) = 0
    rw [nicholsRightSkewDeriv_mul, hx, hy, zero_mul, mul_zero, add_zero]
  one_mem' := nicholsRightSkewDeriv_one q 0
  add_mem' {x y} hx hy := by
    change nicholsRightSkewDeriv q 0 (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero _
  algebraMap_mem' r := by
    change nicholsRightSkewDeriv q 0 (algebraMap K _ r) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, nicholsRightSkewDeriv_one, smul_zero]

@[simp] theorem mem_kerRightSubalgebra_iff (q : Matrix (Fin 2) (Fin 2) K)
    {x : NicholsAlgebra q} :
    x ∈ kerRightSubalgebra q ↔ nicholsRightSkewDeriv q 0 x = 0 := Iff.rfl

/-- Bidegree-`d` component of the right-coinvariant subalgebra `kerRightSubalgebra q`. -/
noncomputable def kerRightBideg (q : Matrix (Fin 2) (Fin 2) K) (d : ℕ × ℕ) :
    Submodule K (kerRightSubalgebra q) :=
  (nicholsBidegSubmodule q d).comap (kerRightSubalgebra q).val.toLinearMap

@[simp] theorem mem_kerRightBideg_iff (q : Matrix (Fin 2) (Fin 2) K) {d : ℕ × ℕ}
    {a : kerRightSubalgebra q} :
    a ∈ kerRightBideg q d ↔ (a : NicholsAlgebra q) ∈ nicholsBidegSubmodule q d := Iff.rfl

theorem nicholsRightSkewDeriv_zero_mem_bidegSubmodule (q : Matrix (Fin 2) (Fin 2) K) {a b : ℕ}
    {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (a + 1, b)) :
    nicholsRightSkewDeriv q 0 x ∈ nicholsBidegSubmodule q (a, b) := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  exact mk_mem_nicholsBidegSubmodule q (rightSkewDeriv_zero_mem_freeBidegSubmodule q hu)

theorem nicholsRightSkewDeriv_zero_eq_zero_of_mem_bideg_zero (q : Matrix (Fin 2) (Fin 2) K)
    {b : ℕ} {x : NicholsAlgebra q} (hx : x ∈ nicholsBidegSubmodule q (0, b)) :
    nicholsRightSkewDeriv q 0 x = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsBidegSubmodule_iff.mp hx
  rw [nicholsRightSkewDeriv_mk,
    rightSkewDeriv_zero_eq_zero_of_mem_freeBidegSubmodule_zero q hu, map_zero]

theorem nicholsBidegProj_mem_kerRightSubalgebra (q : Matrix (Fin 2) (Fin 2) K) (d : ℕ × ℕ)
    {x : NicholsAlgebra q} (hx : x ∈ kerRightSubalgebra q) :
    nicholsBidegProj q d x ∈ kerRightSubalgebra q := by
  rw [mem_kerRightSubalgebra_iff] at hx ⊢
  obtain ⟨s, hs⟩ := sum_nicholsBidegProj_eq_self q x
  have hsum : ∑ d' ∈ s, nicholsRightSkewDeriv q 0 (nicholsBidegProj q d' x) = 0 := by
    rw [← map_sum, hs, hx]
  cases d with
  | mk a b =>
    cases a with
    | zero =>
      exact nicholsRightSkewDeriv_zero_eq_zero_of_mem_bideg_zero q (nicholsBidegProj_mem q (0, b) x)
    | succ a =>
      have hproj := congrArg (nicholsBidegProj q (a, b)) hsum
      rw [map_sum, map_zero] at hproj
      by_cases hmem : (a + 1, b) ∈ s
      · rw [Finset.sum_eq_single (a + 1, b)] at hproj
        · rwa [nicholsBidegProj_eq_self_of_mem q
            (nicholsRightSkewDeriv_zero_mem_bidegSubmodule q
              (nicholsBidegProj_mem q (a + 1, b) x))] at hproj
        · intro d' _ hne
          cases d' with
          | mk a' b' =>
            cases a' with
            | zero =>
              rw [nicholsRightSkewDeriv_zero_eq_zero_of_mem_bideg_zero q
                (nicholsBidegProj_mem q (0, b') x), map_zero]
            | succ a' =>
              have hne' : (a, b) ≠ (a', b') := fun h ↦ hne (by cases h; rfl)
              exact nicholsBidegProj_eq_zero_of_mem_ne q hne'
                (nicholsRightSkewDeriv_zero_mem_bidegSubmodule q
                  (nicholsBidegProj_mem q (a' + 1, b') x))
        · intro hnot; exact absurd hmem hnot
      · have hzero : nicholsBidegProj q (a + 1, b) x = 0 := by
          have hp := congrArg (nicholsBidegProj q (a + 1, b)) hs.symm
          rw [map_sum] at hp
          rw [hp]
          refine Finset.sum_eq_zero fun d' hd' ↦
            nicholsBidegProj_eq_zero_of_mem_ne q (fun h ↦ hmem (by rwa [h]))
              (nicholsBidegProj_mem q d' x)
        rw [hzero, map_zero]

private theorem iterate_nicholsRightSkewDeriv_mul_ι_pow (q : Matrix (Fin 2) (Fin 2) K)
    (a : kerRightSubalgebra q) (r s : ℕ) :
    (nicholsRightSkewDeriv q 0)^[s] ((a : NicholsAlgebra q) * ι q 0 ^ r) =
      if s ≤ r then
        (∏ i ∈ Finset.range s, QAnalogue.qInt (q 0 0) (r - i)) •
          ((a : NicholsAlgebra q) * ι q 0 ^ (r - s))
      else 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2
    · rw [map_smul, show r - s = (r - (s + 1)) + 1 by omega, nicholsRightSkewDeriv_mul,
        a.2, zero_mul, zero_add, nicholsRightSkewDeriv_ι_pow_self_succ, Algebra.mul_smul_comm,
        smul_smul, Finset.prod_range_succ]
      congr 2
      rw [show r - (s + 1) + 1 = r - s by omega]
    · have hsr : s = r := by omega
      subst hsr
      simp only [Nat.sub_self, pow_zero, mul_one, map_smul]
      rw [a.2, smul_zero]
    · omega
    · rw [map_zero]

/-- Direct-sum decomposition map `(Fin N₀ → kerRightSubalgebra q) →ₗ[K] NicholsAlgebra q` sending
`f ↦ ∑ r, f r * x₀^r`. -/
noncomputable def kerRightMulLinearMap (q : Matrix (Fin 2) (Fin 2) K) (N₀ : ℕ) :
    (Fin N₀ → kerRightSubalgebra q) →ₗ[K] NicholsAlgebra q where
  toFun f := ∑ r : Fin N₀, (f r : NicholsAlgebra q) * ι q 0 ^ r.val
  map_add' _ _ := by
    simp only [Pi.add_apply, Subalgebra.coe_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, SetLike.val_smul, Algebra.smul_mul_assoc, Finset.smul_sum,
      RingHom.id_apply]

theorem kerRightMulLinearMap_apply (q : Matrix (Fin 2) (Fin 2) K) (N₀ : ℕ)
    (f : Fin N₀ → kerRightSubalgebra q) :
    kerRightMulLinearMap q N₀ f = ∑ r : Fin N₀, (f r : NicholsAlgebra q) * ι q 0 ^ r.val := rfl

theorem kerRightMulLinearMap_bijective (q : Matrix (Fin 2) (Fin 2) K) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (q 0 0) = (N₀ : ℕ∞)) :
    Function.Bijective (kerRightMulLinearMap q N₀) := by
  have hN₀2 : 2 ≤ N₀ := two_le_of_quantumTruncOrder_eq_coe hN₀
  have hiter_sum : ∀ (s : Finset (Fin N₀)) (n : ℕ) (g : Fin N₀ → NicholsAlgebra q),
      (nicholsRightSkewDeriv q 0)^[n] (∑ i ∈ s, g i) =
        ∑ i ∈ s, (nicholsRightSkewDeriv q 0)^[n] (g i) := fun s n g ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]
  have hqint_ne : ∀ r : ℕ, 1 ≤ r → r < N₀ → QAnalogue.qInt (q 0 0) r ≠ 0 := fun r h1 hlt ↦
    qInt_ne_zero_of_lt_quantumTruncOrder h1 (by rw [hN₀]; exact Nat.cast_lt.mpr hlt)
  have htop_vanish : ∀ (f : Fin N₀ → kerRightSubalgebra q) (k : ℕ), 1 ≤ k → k ≤ N₀ →
      (∀ r : Fin N₀, k ≤ r.val → f r = 0) →
      (nicholsRightSkewDeriv q 0)^[k - 1] (kerRightMulLinearMap q N₀ f) = 0 →
      ∀ r : Fin N₀, k - 1 ≤ r.val → f r = 0 := by
    intro f k hkpos hk habove hzero r hr
    by_cases heq : r.val = k - 1
    · have hterm := hzero
      simp only [kerRightMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at hterm
      rw [hiter_sum] at hterm
      rw [Finset.sum_eq_single r] at hterm
      · rw [iterate_nicholsRightSkewDeriv_mul_ι_pow] at hterm
        simp only [heq, le_rfl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hterm
        have hprod_ne : (∏ i ∈ Finset.range (k - 1), QAnalogue.qInt (q 0 0) (k - 1 - i)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
          have hi' := Finset.mem_range.mp hi
          exact hqint_ne (k - 1 - i) (by omega) (by omega)
        have h0 : (f r : NicholsAlgebra q) = 0 := by
          have hsc := congrArg
            ((∏ i ∈ Finset.range (k - 1), QAnalogue.qInt (q 0 0) (k - 1 - i))⁻¹ • ·) hterm
          rwa [smul_smul, inv_mul_cancel₀ hprod_ne, one_smul, smul_zero] at hsc
        exact Subtype.ext h0
      · intro r' _ hne
        by_cases hlt : r'.val < k - 1
        · rw [iterate_nicholsRightSkewDeriv_mul_ι_pow]
          simp only [show ¬ (k - 1 ≤ r'.val) by omega, ↓reduceIte]
        · have hge : k ≤ r'.val := by
            have hneval : r'.val ≠ r.val := fun h ↦ hne (Fin.ext h)
            omega
          rw [habove r' hge, ZeroMemClass.coe_zero, zero_mul, iterate_linearMap_zero]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    · exact habove r (by omega)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have hdown : ∀ m : ℕ, m ≤ N₀ → ∀ r : Fin N₀, N₀ - m ≤ r.val → f r = 0 := fun m ↦ by
      induction m with
      | zero => intro _ r hr; omega
      | succ m ih =>
        intro hm
        have habove := ih (by omega)
        have hzero :
            (nicholsRightSkewDeriv q 0)^[N₀ - m - 1] (kerRightMulLinearMap q N₀ f) = 0 := by
          rw [hf, iterate_linearMap_zero]
        have hstep := htop_vanish f (N₀ - m) (by omega) (by omega) habove hzero
        intro r hr
        exact hstep r (by omega)
    ext r
    exact congrArg Subtype.val (hdown N₀ le_rfl r (by omega))
  · intro x
    have hsurj : ∀ m : ℕ, m ≤ N₀ → ∀ y : NicholsAlgebra q,
        (nicholsRightSkewDeriv q 0)^[m] y = 0 →
        ∃ f : Fin N₀ → kerRightSubalgebra q, kerRightMulLinearMap q N₀ f = y := fun m ↦ by
      induction m with
      | zero =>
        intro _ y hy
        exact ⟨0, by simpa using hy.symm⟩
      | succ m ih =>
        intro hm y hy
        have hdy : (nicholsRightSkewDeriv q 0)^[m] (nicholsRightSkewDeriv q 0 y) = 0 := by
          rwa [← Function.iterate_succ_apply]
        obtain ⟨g, hg⟩ := ih (by omega) (nicholsRightSkewDeriv q 0 y) hdy
        have htop_zero : g ⟨N₀ - 1, by omega⟩ = 0 := by
          have hiter_top :
              (nicholsRightSkewDeriv q 0)^[N₀ - 1] (kerRightMulLinearMap q N₀ g) = 0 := by
            rw [hg, ← Function.iterate_succ_apply, show (N₀ - 1).succ = N₀ by omega]
            exact iterate_nicholsRightSkewDeriv_eq_zero q 0 hN₀ y
          exact htop_vanish g N₀ (by omega) le_rfl (fun r hr ↦ by omega) hiter_top
            ⟨N₀ - 1, by omega⟩ le_rfl
        let f_hi : Fin N₀ → kerRightSubalgebra q := fun r ↦
          if h : 1 ≤ r.val then
            (QAnalogue.qInt (q 0 0) r.val)⁻¹ • g ⟨r.val - 1, by omega⟩
          else 0
        have hdiff_ker : y - kerRightMulLinearMap q N₀ f_hi ∈ kerRightSubalgebra q := by
          rw [mem_kerRightSubalgebra_iff, map_sub, sub_eq_zero, ← hg]
          simp only [kerRightMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
          have hsum_hi :
              ∑ r : Fin N₀,
                nicholsRightSkewDeriv q 0 ((f_hi r : NicholsAlgebra q) * ι q 0 ^ r.val) =
              ∑ r : Fin N₀, (g r : NicholsAlgebra q) * ι q 0 ^ r.val := by
            have hrewrite :
                ∑ r : Fin N₀,
                  nicholsRightSkewDeriv q 0 ((f_hi r : NicholsAlgebra q) * ι q 0 ^ r.val) =
                ∑ r ∈ Finset.univ.filter (fun r : Fin N₀ ↦ 1 ≤ r.val),
                  (g ⟨r.val - 1, by omega⟩ : NicholsAlgebra q) * ι q 0 ^ (r.val - 1) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N₀ ↦ 1 ≤ r.val)]
              have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin N₀ ↦ ¬ 1 ≤ r.val),
                  nicholsRightSkewDeriv q 0 ((f_hi r : NicholsAlgebra q) * ι q 0 ^ r.val) = 0 := by
                refine Finset.sum_eq_zero fun r hr ↦ ?_
                have hnot : ¬ 1 ≤ r.val := (Finset.mem_filter.mp hr).2
                simp [f_hi, hnot]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hr1 : 1 ≤ r.val := (Finset.mem_filter.mp hr).2
              simp only [f_hi, hr1, ↓reduceDIte, SetLike.val_smul, Algebra.smul_mul_assoc, map_smul]
              have hpow_eq : ι q 0 ^ r.val = ι q 0 ^ ((r.val - 1) + 1) := by
                congr 1; omega
              rw [hpow_eq, nicholsRightSkewDeriv_mul, (g ⟨r.val - 1, by omega⟩).2, zero_mul,
                zero_add, nicholsRightSkewDeriv_ι_pow_self_succ, Algebra.mul_smul_comm, smul_smul,
                show r.val - 1 + 1 = r.val by omega,
                inv_mul_cancel₀ (hqint_ne r.val hr1 r.isLt), one_smul]
            rw [hrewrite]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun r : Fin N₀ ↦ r.val < N₀ - 1)]
            have hlast : ∑ r ∈ Finset.univ.filter (fun r : Fin N₀ ↦ ¬ r.val < N₀ - 1),
                (g r : NicholsAlgebra q) * ι q 0 ^ r.val = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hr_eq : r = ⟨N₀ - 1, by omega⟩ := Fin.ext (by
                have hnot := (Finset.mem_filter.mp hr).2
                have hlt := r.isLt
                dsimp; omega)
              rw [hr_eq, htop_zero, ZeroMemClass.coe_zero, zero_mul]
            rw [hlast, add_zero]
            refine Finset.sum_bij (fun (r : Fin N₀) hr ↦ ⟨r.val + 1, by
                have := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_ ?_
            · intro r _; simp
            · intro _ _ _ _ heq; exact Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
            · intro r hr
              have hr1 := (Finset.mem_filter.mp hr).2
              have hlt := r.isLt
              exact ⟨⟨r.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
            · intro r _; simp
          exact hsum_hi.symm
        let f : Fin N₀ → kerRightSubalgebra q := fun r ↦
          if r.val = 0 then ⟨y - kerRightMulLinearMap q N₀ f_hi, hdiff_ker⟩ else f_hi r
        refine ⟨f, ?_⟩
        simp only [kerRightMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        have hsplit : ∑ r : Fin N₀, (f r : NicholsAlgebra q) * ι q 0 ^ r.val =
            (y - kerRightMulLinearMap q N₀ f_hi) +
              ∑ r ∈ Finset.univ.filter (fun r : Fin N₀ ↦ r.val ≠ 0),
                (f_hi r : NicholsAlgebra q) * ι q 0 ^ r.val := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N₀ ↦ r.val = 0)]
          congr 1
          · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N₀)]
            · simp [f]
            · intro r hr hne
              have h0 := (Finset.mem_filter.mp hr).2
              exact absurd (Fin.ext h0) hne
            · intro hnot
              exact absurd ((Finset.mem_filter (p := fun r : Fin N₀ ↦ r.val = 0)).mpr
                ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin N₀), rfl⟩) hnot
          · refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hne0 := (Finset.mem_filter.mp hr).2
            simp [f, hne0]
        have hhi_eq : kerRightMulLinearMap q N₀ f_hi =
            ∑ r ∈ Finset.univ.filter (fun r : Fin N₀ ↦ r.val ≠ 0),
              (f_hi r : NicholsAlgebra q) * ι q 0 ^ r.val := by
          simp only [kerRightMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N₀ ↦ r.val ≠ 0)]
          have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin N₀ ↦ ¬ r.val ≠ 0),
              (f_hi r : NicholsAlgebra q) * ι q 0 ^ r.val = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hr0 : r.val = 0 := not_not.mp (Finset.mem_filter.mp hr).2
            have hnot1 : ¬ 1 ≤ r.val := by omega
            simp [f_hi, hnot1]
          rw [h0, add_zero]
        rw [hsplit, ← hhi_eq, sub_add_cancel]
    exact hsurj N₀ le_rfl x (iterate_nicholsRightSkewDeriv_eq_zero q 0 hN₀ x)

/-- Bundled `K`-linear equivalence `(Fin N₀ → kerRightSubalgebra q) ≃ₗ[K] NicholsAlgebra q`. -/
noncomputable def kerRightMulLinearEquiv (q : Matrix (Fin 2) (Fin 2) K) {N₀ : ℕ}
    (hN₀ : quantumTruncOrder (q 0 0) = (N₀ : ℕ∞)) :
    (Fin N₀ → kerRightSubalgebra q) ≃ₗ[K] NicholsAlgebra q :=
  LinearEquiv.ofBijective (kerRightMulLinearMap q N₀) (kerRightMulLinearMap_bijective q hN₀)

/-- Bidegree-by-bidegree dimension identity from `B = ⨁_{r < N₀} A · x₀^r`. -/
theorem finrank_nicholsBidegSubmodule_eq_sum_kerRightBideg (q : Matrix (Fin 2) (Fin 2) K)
    {N₀ : ℕ} (hN₀ : quantumTruncOrder (q 0 0) = (N₀ : ℕ∞)) [Module.Finite K (NicholsAlgebra q)]
    (a b : ℕ) :
    Module.finrank K (nicholsBidegSubmodule q (a, b)) =
      ∑ r : Fin N₀, if r.val ≤ a then Module.finrank K (kerRightBideg q (a - r.val, b)) else 0 := by
  let piece : Fin N₀ → Submodule K (kerRightSubalgebra q) := fun r ↦
    if r.val ≤ a then kerRightBideg q (a - r.val, b) else ⊥
  let e : (∀ r : Fin N₀, piece r) ≃ₗ[K] nicholsBidegSubmodule q (a, b) :=
    LinearEquiv.ofBijective
      (((kerRightMulLinearMap q N₀).comp
        (LinearMap.pi fun r : Fin N₀ ↦ (piece r).subtype.comp (LinearMap.proj r))).codRestrict
        (nicholsBidegSubmodule q (a, b)) fun f ↦ by
          simp only [LinearMap.comp_apply, kerRightMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.pi_apply, Submodule.coe_subtype, LinearMap.proj_apply]
          refine sum_mem fun r _ ↦ ?_
          by_cases hr : r.val ≤ a
          · have hfmem : ((f r : kerRightSubalgebra q) : NicholsAlgebra q) ∈
                nicholsBidegSubmodule q (a - r.val, b) := by
              have hfr := (f r).2
              simpa [piece, hr] using hfr
            have hmul := mul_mem_nicholsBidegSubmodule q hfmem
              (ι_zero_pow_mem_nicholsBidegSubmodule q r.val)
            simpa [Prod.mk_add_mk, Nat.sub_add_cancel hr] using hmul
          · have hfr : (f r : kerRightSubalgebra q) = 0 := by
              have h := (f r).2
              simpa [piece, hr] using h
            rw [hfr, ZeroMemClass.coe_zero, zero_mul]
            exact zero_mem _)
      ⟨by
        intro f g hfg
        have hval : kerRightMulLinearMap q N₀ (fun r ↦ (f r).1) =
            kerRightMulLinearMap q N₀ (fun r ↦ (g r).1) := congrArg Subtype.val hfg
        have hfun := (kerRightMulLinearMap_bijective q hN₀).1 hval
        ext r
        exact congrArg Subtype.val (congrFun hfun r),
       by
        rintro ⟨x, hx⟩
        obtain ⟨f, hf⟩ := (kerRightMulLinearMap_bijective q hN₀).2 x
        have hf_mem : ∀ r : Fin N₀, f r ∈ piece r := by
          have hproj_sum : ∀ d : ℕ × ℕ,
              kerRightMulLinearMap q N₀ (fun r ↦
                if r.val ≤ d.1 then
                  ⟨nicholsBidegProj q (d.1 - r.val, d.2) (f r),
                    nicholsBidegProj_mem_kerRightSubalgebra q _ (f r).2⟩
                else 0) = nicholsBidegProj q d x := by
            intro d
            rw [← hf]
            simp only [kerRightMulLinearMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            obtain ⟨s, hs⟩ := sum_nicholsBidegProj_eq_self q (f r : NicholsAlgebra q)
            have hsum_mul_eq :
                (∑ d' ∈ s, nicholsBidegProj q d' (f r)) * ι q 0 ^ r.val =
                  ∑ d' ∈ s, nicholsBidegProj q d' (f r) * ι q 0 ^ r.val := by
              clear hs
              induction s using Finset.cons_induction with
              | empty => simp
              | cons d' s hd' ih => simp only [Finset.sum_cons, add_mul, ih]
            conv_rhs => rw [← hs, hsum_mul_eq, map_sum]
            by_cases hr : r.val ≤ d.1
            · simp only [hr, ↓reduceIte]
              by_cases hds : (d.1 - r.val, d.2) ∈ s
              · rw [Finset.sum_eq_single (d.1 - r.val, d.2)]
                · symm
                  refine nicholsBidegProj_eq_self_of_mem q ?_
                  have hmul := mul_mem_nicholsBidegSubmodule q
                    (nicholsBidegProj_mem q (d.1 - r.val, d.2) (f r))
                    (ι_zero_pow_mem_nicholsBidegSubmodule q r.val)
                  simpa [Prod.mk_add_mk, Nat.sub_add_cancel hr] using hmul
                · intro d' _ hne
                  have hne' : d ≠ (d'.1 + r.val, d'.2) := fun heq ↦ hne (by
                    have h1 := congrArg Prod.fst heq
                    have h2 := congrArg Prod.snd heq
                    exact Prod.ext (by omega) h2.symm)
                  exact nicholsBidegProj_eq_zero_of_mem_ne q hne'
                    (mul_mem_nicholsBidegSubmodule q (nicholsBidegProj_mem q d' (f r))
                      (ι_zero_pow_mem_nicholsBidegSubmodule q r.val))
                · intro hnot; exact absurd hds hnot
              · have hzero : nicholsBidegProj q (d.1 - r.val, d.2) (f r) = 0 := by
                  have hp := congrArg (nicholsBidegProj q (d.1 - r.val, d.2)) hs.symm
                  rw [map_sum] at hp
                  rw [hp]
                  refine Finset.sum_eq_zero fun d' hd' ↦
                    nicholsBidegProj_eq_zero_of_mem_ne q (fun h ↦ hds (by rwa [h]))
                      (nicholsBidegProj_mem q d' (f r))
                rw [hzero, zero_mul]
                symm
                refine Finset.sum_eq_zero fun d' hd' ↦ ?_
                have hne' : d ≠ (d'.1 + r.val, d'.2) := fun heq ↦ hds (by
                  have h1 := congrArg Prod.fst heq
                  have h2 := congrArg Prod.snd heq
                  rwa [show (d.1 - r.val, d.2) = d' from Prod.ext (by omega) h2])
                exact nicholsBidegProj_eq_zero_of_mem_ne q hne'
                  (mul_mem_nicholsBidegSubmodule q (nicholsBidegProj_mem q d' (f r))
                    (ι_zero_pow_mem_nicholsBidegSubmodule q r.val))
            · simp only [hr, ↓reduceIte, ZeroMemClass.coe_zero, zero_mul]
              symm
              refine Finset.sum_eq_zero fun d' _ ↦ ?_
              have hne' : d ≠ (d'.1 + r.val, d'.2) := fun heq ↦ hr (by
                have h1 := congrArg Prod.fst heq; omega)
              exact nicholsBidegProj_eq_zero_of_mem_ne q hne'
                (mul_mem_nicholsBidegSubmodule q (nicholsBidegProj_mem q d' (f r))
                  (ι_zero_pow_mem_nicholsBidegSubmodule q r.val))
          have hfx := hproj_sum (a, b)
          rw [nicholsBidegProj_eq_self_of_mem q hx, ← hf] at hfx
          have heqf := (kerRightMulLinearMap_bijective q hN₀).1 hfx
          intro r
          have hfr := (congrFun heqf r).symm
          rw [hfr]
          by_cases hr : r.val ≤ a
          · simp only [piece, hr, ↓reduceIte, mem_kerRightBideg_iff]
            exact nicholsBidegProj_mem q (a - r.val, b) (f r)
          · simp [piece, hr]
        refine ⟨fun r ↦ ⟨f r, hf_mem r⟩, Subtype.ext hf⟩⟩
  have hfin_piece : ∀ r : Fin N₀, Module.Finite K (piece r) := fun r ↦
    Module.rank_lt_aleph0_iff.mp <|
      lt_of_le_of_lt
        (((kerRightSubalgebra q).val.toLinearMap.comp (piece r).subtype).rank_le_of_injective
          (Subtype.val_injective.comp Subtype.val_injective))
        (Module.rank_lt_aleph0 K (NicholsAlgebra q))
  rw [← e.finrank_eq, @Module.finrank_pi_fintype K _ _ (Fin N₀) _ (fun r ↦ piece r) _ _
    (fun _ ↦ inferInstance) hfin_piece]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r.val ≤ a
  · have hsub : piece r = kerRightBideg q (a - r.val, b) := by simp only [piece, hr, ↓reduceIte]
    rw [hsub]
    simp only [hr, ↓reduceIte]
  · have hsub : piece r = ⊥ := by simp only [piece, hr, ↓reduceIte]
    rw [hsub, finrank_bot]
    simp only [hr, ↓reduceIte]

end KerRightDecomposition

end NicholsAlgebra
