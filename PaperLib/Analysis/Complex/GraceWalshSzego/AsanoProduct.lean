module

public import PaperLib.Analysis.Complex.GraceWalshSzego.AsanoContraction
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Multi-Coordinate Asano Products and Simple-Graph Partition Bounds

This module defines the Asano coefficientwise product (`MvPolynomial.asanoOne`,
`MvPolynomial.asanoMul`, `MvPolynomial.asanoProd`), the local-factor padding and product
(`MvPolynomial.asanoLocalPad`, `MvPolynomial.asanoLocalProd`), and the finite simple-graph
specialization (`MvPolynomial.asanoGraphProd`), and proves the open-polydisk nonvanishing
theorems (`MvPolynomial.asanoMul_ne_zero_ball`, `MvPolynomial.asanoProd_ne_zero_ball`,
`MvPolynomial.asanoLocalProd_ne_zero_ball`, `MvPolynomial.asanoGraphProd_ne_zero_ball`).

## Main declarations

* `MvPolynomial.asanoOne`, `MvPolynomial.asanoOne_def`, `MvPolynomial.eval_asanoOne`,
  `MvPolynomial.asanoOne_eq_sum`, `MvPolynomial.isMultiaffine_asanoOne`,
  `MvPolynomial.asanoOne_ne_zero_ball`.
* `MvPolynomial.asanoMul`, `MvPolynomial.asanoMul_def`, `MvPolynomial.coeff_asanoMul_unitVec`,
  `MvPolynomial.isMultiaffine_asanoMul`, `MvPolynomial.asanoMul_add_left`,
  `MvPolynomial.asanoMul_add_right`, `MvPolynomial.asanoMul_C_mul_left`,
  `MvPolynomial.asanoMul_C_mul_right`, `MvPolynomial.asanoMul_comm`,
  `MvPolynomial.asanoMul_ne_zero_ball`.
* `MvPolynomial.asanoProd`, `MvPolynomial.asanoProd_def`, `MvPolynomial.asanoProd_empty`,
  `MvPolynomial.asanoProd_insert`, `MvPolynomial.coeff_asanoProd_unitVec`,
  `MvPolynomial.isMultiaffine_asanoProd`, `MvPolynomial.asanoProd_ne_zero_ball`.
* `MvPolynomial.asanoLocalPad`, `MvPolynomial.asanoLocalPad_def`,
  `MvPolynomial.isMultiaffine_asanoLocalPad`, `MvPolynomial.coeff_asanoLocalPad_unitVec`,
  `MvPolynomial.asanoLocalPad_ne_zero_ball`.
* `MvPolynomial.asanoLocalProd`, `MvPolynomial.asanoLocalProd_def`,
  `MvPolynomial.coeff_asanoLocalProd_unitVec`, `MvPolynomial.asanoLocalProd_ne_zero_ball`.
* `MvPolynomial.asanoGraphProd`, `MvPolynomial.asanoGraphProd_def`,
  `MvPolynomial.coeff_asanoGraphProd_unitVec`, `MvPolynomial.asanoGraphProd_ne_zero_ball`.
* Witness: `MvPolynomial.asanoGraphProd_witness_top_finTwo`.
-/

@[expose] public section

namespace MvPolynomial

section AsanoProducts

variable {ι α R : Type*}

private lemma eval_bind₁ {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (g : τ → R) (P : MvPolynomial σ R) :
    (bind₁ f P).eval g = P.eval (fun i ↦ (f i).eval g) :=
  eval₂Hom_bind₁ (RingHom.id R) g f P

private lemma eval_bind₁_update_zero {α : Type*} [CommSemiring R] [DecidableEq α] (i : α)
    (P : MvPolynomial α R) (w : α → R) :
    (bind₁ (Function.update X i 0) P).eval w = P.eval (Function.update w i 0) := by
  rw [eval_bind₁]
  refine congrArg (fun g ↦ P.eval g) (funext fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma eval_update_zero_of_degreeOf_eq_zero {α : Type*} [CommSemiring R] [DecidableEq α]
    {i : α} {Q : MvPolynomial α R} (h0 : Q.degreeOf i = 0) (w : α → R) :
    Q.eval (Function.update w i 0) = Q.eval w := by
  rw [Q.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmi : m i = 0 := by have := monomial_le_degreeOf i hm; omega
  have hi_not : i ∉ m.support := by simp [hmi]
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := fun h ↦ hi_not (h ▸ hj)
  rw [Function.update_of_ne hji]

private lemma eval_update_of_degreeOf_le_one {α : Type*} [CommSemiring R] [DecidableEq α]
    {i : α} {P : MvPolynomial α R} (hdeg : P.degreeOf i ≤ 1) (w : α → R) :
    P.eval w =
      P.eval (Function.update w i 0) + w i * (pderiv i P).eval (Function.update w i 0) := by
  conv_lhs => rw [eq_add_X_mul_pderiv_of_degreeOf_le_one hdeg]
  rw [map_add, map_mul, eval_X, eval_bind₁_update_zero,
    eval_update_zero_of_degreeOf_eq_zero (degreeOf_pderiv_self_eq_zero_of_le_one hdeg) w]

private lemma sum_single_one_apply [DecidableEq ι] (S : Finset ι) (j : ι) :
    (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = if j ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private lemma sum_single_one_inj :
    Function.Injective (fun S : Finset ι ↦ ∑ i ∈ S, Finsupp.single i (1 : ℕ)) := by
  classical
  intro S₁ S₂ h
  ext j
  have hj := congrArg (fun f : ι →₀ ℕ ↦ f j) h
  rw [sum_single_one_apply, sum_single_one_apply] at hj
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all

private lemma prod_X_eq_monomial [CommSemiring R] (S : Finset ι) :
    (∏ i ∈ S, (X i : MvPolynomial ι R)) = monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]

private lemma coeff_prod_X_sum_single [DecidableEq ι] [CommSemiring R] (S T : Finset ι) :
    (∏ i ∈ S, (X i : MvPolynomial ι R)).coeff (∑ i ∈ T, Finsupp.single i 1) =
      if S = T then 1 else 0 := by
  simp [prod_X_eq_monomial, coeff_monomial, sum_single_one_inj.eq_iff]

/-- The Asano product unit `∏ i : ι, (1 + X i) = ∑ S : Finset ι, ∏ i ∈ S, X i`. -/
noncomputable def asanoOne (ι R : Type*) [Fintype ι] [CommSemiring R] : MvPolynomial ι R :=
  ∏ i : ι, (1 + X i)

theorem asanoOne_def (ι R : Type*) [Fintype ι] [CommSemiring R] :
    asanoOne ι R = ∏ i : ι, (1 + X i) := rfl

@[simp, grind =] theorem eval_asanoOne [Fintype ι] [CommSemiring R] (z : ι → R) :
    (asanoOne ι R).eval z = ∏ i : ι, (1 + z i) := by
  simp [asanoOne_def]

theorem asanoOne_eq_sum [Fintype ι] [CommSemiring R] :
    asanoOne ι R = ∑ S : Finset ι, ∏ i ∈ S, (X i : MvPolynomial ι R) := by
  classical
  rw [asanoOne_def, Finset.prod_one_add, Finset.powerset_univ]

theorem isMultiaffine_asanoOne [Fintype ι] [CommSemiring R] :
    (asanoOne ι R).IsMultiaffine := by
  classical
  rw [asanoOne_eq_sum, isMultiaffine_iff]
  intro j
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [prod_X_eq_monomial]
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [Finset.mem_singleton.mp (support_monomial_subset hm), sum_single_one_apply]
  split_ifs <;> simp

theorem asanoOne_ne_zero_ball [Fintype ι] {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1) :
    (asanoOne ι ℂ).eval z ≠ 0 := by
  rw [eval_asanoOne, Finset.prod_ne_zero_iff]
  intro i _ h0
  have hz_neg : z i = -1 := eq_neg_of_add_eq_zero_right h0
  have hlt := hz i
  rw [hz_neg, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Coefficientwise **Asano product** `P *_{Asano} Q` on squarefree monomials `∏ i ∈ S, X i`. -/
noncomputable def asanoMul [Fintype ι] [CommSemiring R]
    (P Q : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ S : Finset ι,
    C (P.coeff (∑ i ∈ S, Finsupp.single i 1) * Q.coeff (∑ i ∈ S, Finsupp.single i 1)) *
      ∏ i ∈ S, X i

theorem asanoMul_def [Fintype ι] [CommSemiring R] (P Q : MvPolynomial ι R) :
    asanoMul P Q =
      ∑ S : Finset ι,
        C (P.coeff (∑ i ∈ S, Finsupp.single i 1) * Q.coeff (∑ i ∈ S, Finsupp.single i 1)) *
          ∏ i ∈ S, X i := rfl

@[simp, grind =] theorem coeff_asanoMul_unitVec [Fintype ι] [CommSemiring R]
    (P Q : MvPolynomial ι R) (T : Finset ι) :
    (asanoMul P Q).coeff (∑ i ∈ T, Finsupp.single i 1) =
      P.coeff (∑ i ∈ T, Finsupp.single i 1) * Q.coeff (∑ i ∈ T, Finsupp.single i 1) := by
  classical
  rw [asanoMul_def, coeff_sum]
  simp_rw [coeff_C_mul, coeff_prod_X_sum_single, mul_ite, mul_one, mul_zero]
  simp

theorem isMultiaffine_asanoMul [Fintype ι] [CommSemiring R]
    (P Q : MvPolynomial ι R) : (asanoMul P Q).IsMultiaffine := by
  classical
  rw [isMultiaffine_iff]
  intro j
  rw [asanoMul_def]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_C_mul_le _ j _).trans ?_
  rw [prod_X_eq_monomial]
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [Finset.mem_singleton.mp (support_monomial_subset hm), sum_single_one_apply]
  split_ifs <;> simp

@[simp] theorem asanoMul_zero_left [Fintype ι] [CommSemiring R]
    (Q : MvPolynomial ι R) : asanoMul 0 Q = 0 := by simp [asanoMul_def]

@[simp] theorem asanoMul_zero_right [Fintype ι] [CommSemiring R]
    (P : MvPolynomial ι R) : asanoMul P 0 = 0 := by simp [asanoMul_def]

theorem asanoMul_add_left [Fintype ι] [CommSemiring R]
    (P₁ P₂ Q : MvPolynomial ι R) :
    asanoMul (P₁ + P₂) Q = asanoMul P₁ Q + asanoMul P₂ Q := by
  simp only [asanoMul_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hc : (P₁ + P₂).coeff (∑ i ∈ S, Finsupp.single i 1) =
      P₁.coeff (∑ i ∈ S, Finsupp.single i 1) + P₂.coeff (∑ i ∈ S, Finsupp.single i 1) := rfl
  rw [hc, add_mul, map_add, add_mul]

theorem asanoMul_add_right [Fintype ι] [CommSemiring R]
    (P Q₁ Q₂ : MvPolynomial ι R) :
    asanoMul P (Q₁ + Q₂) = asanoMul P Q₁ + asanoMul P Q₂ := by
  simp only [asanoMul_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hc : (Q₁ + Q₂).coeff (∑ i ∈ S, Finsupp.single i 1) =
      Q₁.coeff (∑ i ∈ S, Finsupp.single i 1) + Q₂.coeff (∑ i ∈ S, Finsupp.single i 1) := rfl
  rw [hc, mul_add, map_add, add_mul]

theorem asanoMul_C_mul_left [Fintype ι] [CommSemiring R] (a : R)
    (P Q : MvPolynomial ι R) : asanoMul (C a * P) Q = C a * asanoMul P Q := by
  simp only [asanoMul_def, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc, map_mul, mul_assoc]

theorem asanoMul_C_mul_right [Fintype ι] [CommSemiring R] (a : R)
    (P Q : MvPolynomial ι R) : asanoMul P (C a * Q) = C a * asanoMul P Q := by
  simp only [asanoMul_def, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_left_comm, map_mul, mul_assoc]

theorem asanoMul_comm [Fintype ι] [CommSemiring R] (P Q : MvPolynomial ι R) :
    asanoMul P Q = asanoMul Q P := by
  simp only [asanoMul_def, mul_comm]

private noncomputable def sliceZero [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin n) R :=
  bind₁ (Fin.cases (0 : MvPolynomial (Fin n) R) X) P

private noncomputable def sliceOne [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin n) R :=
  bind₁ (Fin.cases (0 : MvPolynomial (Fin n) R) X) (pderiv 0 P)

private lemma degreeOf_sliceZero_le [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (i : Fin n) :
    (sliceZero P).degreeOf i ≤ P.degreeOf i.succ := by
  classical
  have hsum : sliceZero P = ∑ m ∈ P.support,
      bind₁ (Fin.cases (0 : MvPolynomial (Fin n) R) X) (monomial m (P.coeff m)) := by
    dsimp [sliceZero]; conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum, degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  obtain ⟨m, hm, hsm⟩ := Finset.mem_biUnion.mp (support_sum hs)
  rw [bind₁, aeval_monomial, algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ] at hsm
  simp only [Fin.cases_zero, Fin.cases_succ] at hsm
  by_cases hm0 : m 0 = 0
  · rw [hm0, pow_zero, one_mul] at hsm
    have hmon : C (P.coeff m) * ∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ m j.succ =
        monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ m j.succ)) (P.coeff m) := by
      rw [monomial_eq, C_mul', smul_eq_C_mul]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp
    rw [hmon] at hsm
    rw [Finset.mem_singleton.mp (support_monomial_subset hsm)]
    simpa using monomial_le_degreeOf i.succ hm
  · rw [zero_pow hm0, zero_mul, mul_zero] at hsm
    simp at hsm

private lemma isMultiaffine_sliceZero [CommSemiring R] {n : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hP : P.IsMultiaffine) : (sliceZero P).IsMultiaffine :=
  isMultiaffine_iff.mpr fun i ↦ (degreeOf_sliceZero_le P i).trans ((isMultiaffine_iff.mp hP) i.succ)

private lemma isMultiaffine_sliceOne [CommSemiring R] {n : ℕ} {P : MvPolynomial (Fin (n + 1)) R}
    (hP : P.IsMultiaffine) : (sliceOne P).IsMultiaffine :=
  isMultiaffine_sliceZero (hP.pderiv 0)

private lemma eval_sliceZero_add_mul_sliceOne [CommSemiring R] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) R} (hdeg : P.degreeOf 0 ≤ 1) (u : R) (z : Fin n → R) :
    P.eval (Fin.cons u z) = (sliceZero P + C u * sliceOne P).eval z := by
  have hev_slice : ∀ Q : MvPolynomial (Fin (n + 1)) R,
      (bind₁ (Fin.cases (0 : MvPolynomial (Fin n) R) X) Q).eval z = Q.eval (Fin.cons 0 z) := by
    intro Q
    rw [eval_bind₁]
    refine congrArg (fun g ↦ Q.eval g) (funext fun j ↦ ?_)
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  have hupd : Function.update (Fin.cons u z) 0 0 = Fin.cons (α := fun _ ↦ R) 0 z := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  have hstep := eval_update_of_degreeOf_le_one hdeg (Fin.cons u z)
  rw [hupd, Fin.cons_zero] at hstep
  rw [hstep, map_add, map_mul, eval_C, sliceZero, sliceOne, hev_slice, hev_slice]

private lemma coeff_sliceZero_unitVec [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (S : Finset (Fin n)) :
    (sliceZero P).coeff (∑ i ∈ S, Finsupp.single i 1) =
      P.coeff (∑ j ∈ S.image Fin.succ, Finsupp.single j 1) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have h1 : (sliceZero (p + q)).coeff (∑ i ∈ S, Finsupp.single i 1) =
        (sliceZero p).coeff (∑ i ∈ S, Finsupp.single i 1) +
          (sliceZero q).coeff (∑ i ∈ S, Finsupp.single i 1) := by
      simp only [sliceZero, map_add]; rfl
    have h2 : (p + q).coeff (∑ j ∈ S.image Fin.succ, Finsupp.single j 1) =
        p.coeff (∑ j ∈ S.image Fin.succ, Finsupp.single j 1) +
          q.coeff (∑ j ∈ S.image Fin.succ, Finsupp.single j 1) := rfl
    rw [h1, h2, hp, hq]
  | monomial m c =>
    rw [sliceZero, bind₁, aeval_monomial, algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    by_cases hm0 : m 0 = 0
    · rw [hm0, pow_zero, one_mul]
      have hmon : C c * ∏ j : Fin n, (X j : MvPolynomial (Fin n) R) ^ m j.succ =
          monomial (Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ m j.succ)) c := by
        rw [monomial_eq, C_mul', smul_eq_C_mul]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp
      rw [hmon, coeff_monomial, coeff_monomial]
      have heq : Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ m j.succ) =
          (∑ i ∈ S, Finsupp.single i 1) ↔
          m = ∑ j ∈ S.image Fin.succ, Finsupp.single j 1 := by
        constructor
        · intro h
          ext k
          refine Fin.cases ?_ (fun i ↦ ?_) k
          · rw [hm0, sum_single_one_apply]; simp
          · have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
            rw [sum_single_one_apply] at hi
            rw [sum_single_one_apply]
            simpa [(Fin.succ_injective n).mem_finset_image] using hi
        · intro h
          ext i
          have hi := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i.succ) h
          rw [sum_single_one_apply] at hi
          rw [sum_single_one_apply]
          simpa [(Fin.succ_injective n).mem_finset_image] using hi
      simp only [heq]
    · rw [zero_pow hm0, zero_mul, mul_zero, show (0 : MvPolynomial (Fin n) R).coeff _ = 0 from rfl,
        coeff_monomial]
      have hne : m ≠ ∑ j ∈ S.image Fin.succ, Finsupp.single j 1 := by
        intro h
        have h0 := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f 0) h
        rw [sum_single_one_apply] at h0
        simp only [Finset.mem_image, Fin.succ_ne_zero, and_false, exists_false, ↓reduceIte] at h0
        exact hm0 h0
      rw [ite_eq_right hne]

private lemma coeff_sliceOne_unitVec [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (S : Finset (Fin n)) :
    (sliceOne P).coeff (∑ i ∈ S, Finsupp.single i 1) =
      P.coeff (∑ j ∈ insert 0 (S.image Fin.succ), Finsupp.single j 1) := by
  rw [sliceOne, show (bind₁ (Fin.cases (0 : MvPolynomial (Fin n) R) X)) (pderiv 0 P) =
    sliceZero (pderiv 0 P) from rfl, coeff_sliceZero_unitVec, coeff_pderiv]
  have hm0 : (∑ j ∈ S.image Fin.succ, Finsupp.single j (1 : ℕ)) 0 = 0 := by
    rw [sum_single_one_apply]; simp
  have hsum_ins :
      (∑ j ∈ S.image Fin.succ, Finsupp.single j (1 : ℕ)) + Finsupp.single 0 1 =
        ∑ j ∈ insert 0 (S.image Fin.succ), Finsupp.single j 1 := by
    simp [Finset.sum_insert, add_comm]
  rw [hsum_ins, hm0]
  simp

private lemma eval_asanoMul_fin_succ [CommSemiring R] {n : ℕ}
    (P Q : MvPolynomial (Fin (n + 1)) R) (z : Fin (n + 1) → R) :
    (asanoMul P Q).eval z =
      (asanoMul (sliceZero P) (sliceZero Q)).eval (z ∘ Fin.succ) +
        z 0 * (asanoMul (sliceOne P) (sliceOne Q)).eval (z ∘ Fin.succ) := by
  rw [asanoMul_def, map_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S ↦ (0 : Fin (n + 1)) ∈ S)]
  have heq0 :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ 0 ∉ S),
          (C (P.coeff (∑ j ∈ S, Finsupp.single j 1) * Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
            ∏ j ∈ S, X j).eval z) =
        (asanoMul (sliceZero P) (sliceZero Q)).eval (z ∘ Fin.succ) := by
    rw [asanoMul_def, map_sum]
    refine Finset.sum_bij (fun S _ ↦ S.preimage Fin.succ (Fin.succ_injective n).injOn) ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro S₁ h₁ S₂ h₂ heq
      have h1 : (0 : Fin (n + 1)) ∉ S₁ := (Finset.mem_filter.mp h₁).2
      have h2 : (0 : Fin (n + 1)) ∉ S₂ := (Finset.mem_filter.mp h₂).2
      ext k
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · simp [h1, h2]
      · have := Finset.ext_iff.mp heq i; simpa using this
    · intro S' _
      refine ⟨S'.image Fin.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext i; simp [(Fin.succ_injective n).mem_finset_image]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.mp hS).2
      have himg : (S.preimage Fin.succ (Fin.succ_injective n).injOn).image Fin.succ = S := by
        ext k
        refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp [h0, (Fin.succ_injective n).mem_finset_image]
      rw [map_mul, eval_C, map_prod, map_mul, eval_C, map_prod]
      have hcP := coeff_sliceZero_unitVec P (S.preimage Fin.succ (Fin.succ_injective n).injOn)
      have hcQ := coeff_sliceZero_unitVec Q (S.preimage Fin.succ (Fin.succ_injective n).injOn)
      rw [himg] at hcP hcQ
      rw [hcP, hcQ]
      congr 1
      nth_rw 1 [← himg]
      rw [Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective n h)]
      simp
  have heq1 :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ S),
          (C (P.coeff (∑ j ∈ S, Finsupp.single j 1) * Q.coeff (∑ j ∈ S, Finsupp.single j 1)) *
            ∏ j ∈ S, X j).eval z) =
        z 0 * (asanoMul (sliceOne P) (sliceOne Q)).eval (z ∘ Fin.succ) := by
    rw [asanoMul_def, map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun S _ ↦ S.preimage Fin.succ (Fin.succ_injective n).injOn) ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro S₁ h₁ S₂ h₂ heq
      have h1 : (0 : Fin (n + 1)) ∈ S₁ := (Finset.mem_filter.mp h₁).2
      have h2 : (0 : Fin (n + 1)) ∈ S₂ := (Finset.mem_filter.mp h₂).2
      ext k
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · simp [h1, h2]
      · have := Finset.ext_iff.mp heq i; simpa using this
    · intro S' _
      refine ⟨insert 0 (S'.image Fin.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext i; simp [(Fin.succ_injective n).mem_finset_image]
    · intro S hS
      have h0 : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
      have himg :
          insert 0 ((S.preimage Fin.succ (Fin.succ_injective n).injOn).image Fin.succ) = S := by
        ext k
        refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp [h0, (Fin.succ_injective n).mem_finset_image]
      rw [map_mul, eval_C, map_prod, map_mul, eval_C, map_prod]
      have hcP := coeff_sliceOne_unitVec P (S.preimage Fin.succ (Fin.succ_injective n).injOn)
      have hcQ := coeff_sliceOne_unitVec Q (S.preimage Fin.succ (Fin.succ_injective n).injOn)
      rw [himg] at hcP hcQ
      rw [hcP, hcQ]
      have hprod :
          (∏ j ∈ S, z j) =
            z 0 * ∏ i ∈ S.preimage Fin.succ (Fin.succ_injective n).injOn, z i.succ := by
        nth_rw 1 [← himg]
        rw [Finset.prod_insert (by simp),
          Finset.prod_image (fun a _ b _ h ↦ Fin.succ_injective n h)]
      simp only [eval_X, Function.comp_apply]
      rw [hprod]
      simp [mul_left_comm, mul_assoc]
  rw [add_comm, heq0, heq1]

private lemma asanoMul_ne_zero_ball_fin :
    ∀ {n : ℕ} {P Q : MvPolynomial (Fin n) ℂ} {r₁ r₂ : Fin n → ℝ},
      P.IsMultiaffine → Q.IsMultiaffine →
      (∀ i, 0 < r₁ i) → (∀ i, 0 < r₂ i) →
      (∀ z : Fin n → ℂ, (∀ i, ‖z i‖ < r₁ i) → P.eval z ≠ 0) →
      (∀ z : Fin n → ℂ, (∀ i, ‖z i‖ < r₂ i) → Q.eval z ≠ 0) →
      ∀ {z : Fin n → ℂ}, (∀ i, ‖z i‖ < r₁ i * r₂ i) → (asanoMul P Q).eval z ≠ 0
  | 0, P, Q, _, _, _, _, _, _, hP, hQ, z, _ => by
    have hz0 : z = fun _ ↦ 0 := Subsingleton.elim _ _
    have hP0 : P.eval (fun _ ↦ 0) ≠ 0 := hP (fun _ ↦ 0) (fun i ↦ Fin.elim0 i)
    have hQ0 : Q.eval (fun _ ↦ 0) ≠ 0 := hQ (fun _ ↦ 0) (fun i ↦ Fin.elim0 i)
    have hP_c : P.coeff 0 = P.eval (fun _ ↦ 0) := by
      rw [P.eq_C_of_isEmpty]; simp
    have hQ_c : Q.coeff 0 = Q.eval (fun _ ↦ 0) := by
      rw [Q.eq_C_of_isEmpty]; simp
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      constructor <;> intro _
      · exact Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty S)
      · exact Finset.mem_univ S
    rw [asanoMul_def, huniv, Finset.sum_singleton, Finset.sum_empty, Finset.prod_empty, mul_one,
      eval_C, hP_c, hQ_c]
    exact mul_ne_zero hP0 hQ0
  | n + 1, P, Q, r₁, r₂, hPma, hQma, hr₁, hr₂, hP, hQ, z, hz => by
    let P₀ := sliceZero P
    let P₁ := sliceOne P
    let Q₀ := sliceZero Q
    let Q₁ := sliceOne Q
    let z' : Fin n → ℂ := z ∘ Fin.succ
    let c₀₀ : ℂ := (asanoMul P₀ Q₀).eval z'
    let c₁₀ : ℂ := (asanoMul P₁ Q₀).eval z'
    let c₀₁ : ℂ := (asanoMul P₀ Q₁).eval z'
    let c₁₁ : ℂ := (asanoMul P₁ Q₁).eval z'
    let R₂ : MvPolynomial (Fin 2 ⊕ Empty) ℂ :=
      C c₀₀ + X (.inl 0) * C c₁₀ + X (.inl 1) * C c₀₁ + X (.inl 0) * X (.inl 1) * C c₁₁
    have hR0 : R₂.degreeOf (.inl 0) ≤ 1 := by
      refine (degreeOf_add_le (Sum.inl 0) _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_add_le (Sum.inl 0) _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_add_le (Sum.inl 0) _ _).trans (max_le ?_ ?_)
          · simp
          · refine (degreeOf_mul_le (Sum.inl 0) _ _).trans ?_
            simp
        · refine (degreeOf_mul_le (Sum.inl 0) _ _).trans ?_
          rw [degreeOf_X_of_ne (by decide), degreeOf_C, add_zero]; exact Nat.zero_le 1
      · refine (degreeOf_mul_le (Sum.inl 0) _ _).trans ?_
        rw [degreeOf_C, add_zero]
        refine (degreeOf_mul_le (Sum.inl 0) _ _).trans ?_
        rw [degreeOf_X_self, degreeOf_X_of_ne (by decide)]
    have hR1 : R₂.degreeOf (.inl 1) ≤ 1 := by
      refine (degreeOf_add_le (Sum.inl 1) _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_add_le (Sum.inl 1) _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_add_le (Sum.inl 1) _ _).trans (max_le ?_ ?_)
          · simp
          · refine (degreeOf_mul_le (Sum.inl 1) _ _).trans ?_
            rw [degreeOf_X_of_ne (by decide), degreeOf_C, add_zero]; exact Nat.zero_le 1
        · refine (degreeOf_mul_le (Sum.inl 1) _ _).trans ?_
          simp
      · refine (degreeOf_mul_le (Sum.inl 1) _ _).trans ?_
        rw [degreeOf_C, add_zero]
        refine (degreeOf_mul_le (Sum.inl 1) _ _).trans ?_
        rw [degreeOf_X_of_ne (by decide), degreeOf_X_self]
    have hR_ball : ∀ w : Fin 2 ⊕ Empty → ℂ,
        ‖w (.inl 0)‖ < r₁ 0 → ‖w (.inl 1)‖ < r₂ 0 →
        (∀ i : Empty, ‖w (.inr i)‖ < 1) → R₂.eval w ≠ 0 := by
      intro w hw0 hw1 _
      set u : ℂ := w (.inl 0)
      set v : ℂ := w (.inl 1)
      have hPu_ma : (P₀ + C u * P₁).IsMultiaffine :=
        (isMultiaffine_sliceZero hPma).add ((isMultiaffine_sliceOne hPma).C_mul u)
      have hQv_ma : (Q₀ + C v * Q₁).IsMultiaffine :=
        (isMultiaffine_sliceZero hQma).add ((isMultiaffine_sliceOne hQma).C_mul v)
      have hPu_ne : ∀ z₀ : Fin n → ℂ, (∀ i, ‖z₀ i‖ < r₁ i.succ) → (P₀ + C u * P₁).eval z₀ ≠ 0 := by
        intro z₀ hz₀
        rw [← eval_sliceZero_add_mul_sliceOne ((isMultiaffine_iff.mp hPma) 0) u z₀]
        refine hP (Fin.cons u z₀) ?_
        intro j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [hw0, hz₀]
      have hQv_ne : ∀ z₀ : Fin n → ℂ, (∀ i, ‖z₀ i‖ < r₂ i.succ) → (Q₀ + C v * Q₁).eval z₀ ≠ 0 := by
        intro z₀ hz₀
        rw [← eval_sliceZero_add_mul_sliceOne ((isMultiaffine_iff.mp hQma) 0) v z₀]
        refine hQ (Fin.cons v z₀) ?_
        intro j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [hw1, hz₀]
      have hIH := asanoMul_ne_zero_ball_fin hPu_ma hQv_ma (fun i ↦ hr₁ i.succ) (fun i ↦ hr₂ i.succ)
        hPu_ne hQv_ne (fun i ↦ hz i.succ)
      have heq_eval : R₂.eval w = (asanoMul (P₀ + C u * P₁) (Q₀ + C v * Q₁)).eval z' := by
        rw [asanoMul_add_left, asanoMul_add_right, asanoMul_add_right, asanoMul_C_mul_left,
          asanoMul_C_mul_right, asanoMul_C_mul_right, asanoMul_C_mul_left]
        simp only [R₂, map_add, map_mul, eval_X, eval_C]
        dsimp only [c₀₀, c₁₀, c₀₁, c₁₁, u, v]
        ring
      rwa [heq_eval]
    have hcon := asanoContract_ne_zero_ball₂ (hr₁ 0) (hr₂ 0) hR0 hR1 hR_ball (hz 0)
      (z := Empty.elim) (fun i ↦ Empty.elim i)
    have hpderiv_R :
        pderiv (.inl 0) (pderiv (.inl 1) R₂) = C c₁₁ := by
      have h00 :
          pderiv (Sum.inl 0 : Fin 2 ⊕ Empty) (X (.inl 0) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 1 :=
        pderiv_X_self _
      have h11 :
          pderiv (Sum.inl 1 : Fin 2 ⊕ Empty) (X (.inl 1) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 1 :=
        pderiv_X_self _
      have h01 :
          pderiv (Sum.inl 0 : Fin 2 ⊕ Empty) (X (.inl 1) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 0 :=
        pderiv_X_of_ne (by decide)
      have h10 :
          pderiv (Sum.inl 1 : Fin 2 ⊕ Empty) (X (.inl 0) : MvPolynomial (Fin 2 ⊕ Empty) ℂ) = 0 :=
        pderiv_X_of_ne (by decide)
      simp only [R₂, map_add, pderiv_mul, pderiv_C, h10, h11, h00, h01]
      simp
    rw [eval_asanoContract_optionElim, hpderiv_R] at hcon
    have heval_R0 : R₂.eval (Sum.elim (fun _ ↦ 0) Empty.elim) = c₀₀ := by
      simp [R₂]
    have heval_R1 : (C c₁₁ : MvPolynomial (Fin 2 ⊕ Empty) ℂ).eval
        (Sum.elim (fun _ ↦ 0) Empty.elim) = c₁₁ := by
      simp
    rw [heval_R0, heval_R1] at hcon
    rw [← eval_asanoMul_fin_succ] at hcon
    exact hcon

/-- **Two-Factor Asano–Ruelle Product Theorem on Open Polydisks**:
if `P, Q : MvPolynomial ι ℂ` are multiaffine and zero-free on open polydisks of positive radii
`r₁` and `r₂`, then `asanoMul P Q` is multiaffine and zero-free on
`{z | ∀ i, ‖z i‖ < r₁ i * r₂ i}`. -/
theorem asanoMul_ne_zero_ball [Fintype ι] {P Q : MvPolynomial ι ℂ}
    {r₁ r₂ : ι → ℝ} (hPma : P.IsMultiaffine) (hQma : Q.IsMultiaffine)
    (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i)
    (hP : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < r₁ i) → P.eval z ≠ 0)
    (hQ : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < r₂ i) → Q.eval z ≠ 0)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < r₁ i * r₂ i) :
    (asanoMul P Q).eval z ≠ 0 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P' : MvPolynomial (Fin (Fintype.card ι)) ℂ := rename e P
  let Q' : MvPolynomial (Fin (Fintype.card ι)) ℂ := rename e Q
  have hren : rename e (asanoMul P Q) = asanoMul P' Q' := by
    rw [asanoMul_def, asanoMul_def, map_sum]
    refine (Finset.sum_bij (fun S _ ↦ S.image e) ?_ ?_ ?_ ?_)
    · intro _ _; simp
    · intro S₁ _ S₂ _ heq; exact Finset.image_injective e.injective heq
    · intro T _
      refine ⟨T.image e.symm, Finset.mem_univ _, ?_⟩
      ext j; simp [Finset.mem_image]
    · intro S _
      rw [map_mul, rename_C, map_prod]
      have hc : ∀ A : MvPolynomial ι ℂ,
          A.coeff (∑ i ∈ S, Finsupp.single i 1) =
            (rename e A).coeff (∑ j ∈ S.image e, Finsupp.single j 1) := fun A ↦ by
        have hsum_map : (∑ i ∈ S, Finsupp.single i (1 : ℕ)).mapDomain e =
            ∑ j ∈ S.image e, Finsupp.single j 1 := by
          rw [Finsupp.mapDomain_finsetSum, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
          simp
        rw [← hsum_map, coeff_rename_mapDomain _ e.injective]
      rw [hc P, hc Q]
      congr 1
      rw [Finset.prod_image (fun a _ b _ h ↦ e.injective h)]
      simp
  have hP'_ne : ∀ w, (∀ j, ‖w j‖ < r₁ (e.symm j)) → P'.eval w ≠ 0 := fun w hw ↦ by
    rw [show P'.eval w = P.eval (w ∘ e) by simp [P', eval_rename]]
    refine hP (w ∘ e) fun i ↦ ?_
    simpa using hw (e i)
  have hQ'_ne : ∀ w, (∀ j, ‖w j‖ < r₂ (e.symm j)) → Q'.eval w ≠ 0 := fun w hw ↦ by
    rw [show Q'.eval w = Q.eval (w ∘ e) by simp [Q', eval_rename]]
    refine hQ (w ∘ e) fun i ↦ ?_
    simpa using hw (e i)
  have hfin := asanoMul_ne_zero_ball_fin (hPma.rename e.injective) (hQma.rename e.injective)
    (fun j ↦ hr₁ (e.symm j)) (fun j ↦ hr₂ (e.symm j)) hP'_ne hQ'_ne
    (z := z ∘ e.symm) (fun j ↦ hz (e.symm j))
  rw [← hren, eval_rename] at hfin
  simpa [Function.comp_def] using hfin

/-- Finite-family **Asano product** `∏^{Asano}_{a ∈ s} P a` on squarefree monomials. -/
noncomputable def asanoProd [Fintype ι] [CommSemiring R]
    (s : Finset α) (P : α → MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ S : Finset ι, C (∏ a ∈ s, (P a).coeff (∑ i ∈ S, Finsupp.single i 1)) * ∏ i ∈ S, X i

theorem asanoProd_def [Fintype ι] [CommSemiring R]
    (s : Finset α) (P : α → MvPolynomial ι R) :
    asanoProd s P =
      ∑ S : Finset ι, C (∏ a ∈ s, (P a).coeff (∑ i ∈ S, Finsupp.single i 1)) * ∏ i ∈ S, X i :=
  rfl

@[simp, grind =] theorem asanoProd_empty [Fintype ι] [CommSemiring R]
    (P : α → MvPolynomial ι R) : asanoProd (∅ : Finset α) P = asanoOne ι R := by
  simp [asanoProd_def, asanoOne_eq_sum]

@[simp, grind =] theorem asanoProd_insert [Fintype ι] [DecidableEq α]
    [CommSemiring R] {a : α} {s : Finset α} (ha : a ∉ s) (P : α → MvPolynomial ι R) :
    asanoProd (insert a s) P = asanoMul (P a) (asanoProd s P) := by
  classical
  rw [asanoProd_def, asanoMul_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_insert ha]
  have hcoeff : (asanoProd s P).coeff (∑ i ∈ S, Finsupp.single i 1) =
      ∏ b ∈ s, (P b).coeff (∑ i ∈ S, Finsupp.single i 1) := by
    rw [asanoProd_def, coeff_sum]
    simp_rw [coeff_C_mul, coeff_prod_X_sum_single, mul_ite, mul_one, mul_zero]
    simp
  rw [hcoeff]

@[simp, grind =] theorem coeff_asanoProd_unitVec [Fintype ι] [CommSemiring R]
    (s : Finset α) (P : α → MvPolynomial ι R) (T : Finset ι) :
    (asanoProd s P).coeff (∑ i ∈ T, Finsupp.single i 1) =
      ∏ a ∈ s, (P a).coeff (∑ i ∈ T, Finsupp.single i 1) := by
  classical
  rw [asanoProd_def, coeff_sum]
  simp_rw [coeff_C_mul, coeff_prod_X_sum_single, mul_ite, mul_one, mul_zero]
  simp

theorem isMultiaffine_asanoProd [Fintype ι] [CommSemiring R]
    (s : Finset α) (P : α → MvPolynomial ι R) : (asanoProd s P).IsMultiaffine := by
  classical
  rw [isMultiaffine_iff]
  intro j
  rw [asanoProd_def]
  refine (degreeOf_sum_le j _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_C_mul_le _ j _).trans ?_
  rw [prod_X_eq_monomial]
  refine degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [Finset.mem_singleton.mp (support_monomial_subset hm), sum_single_one_apply]
  split_ifs <;> simp

/-- **Finite-Family Asano–Ruelle Product Theorem on Open Polydisks**. -/
theorem asanoProd_ne_zero_ball [Fintype ι] (s : Finset α)
    (P : α → MvPolynomial ι ℂ) (r : α → ι → ℝ)
    (hma : ∀ a ∈ s, (P a).IsMultiaffine) (hr : ∀ a ∈ s, ∀ i, 0 < r a i)
    (hP : ∀ a ∈ s, ∀ z : ι → ℂ, (∀ i, ‖z i‖ < r a i) → (P a).eval z ≠ 0)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < ∏ a ∈ s, r a i) :
    (asanoProd s P).eval z ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [asanoProd_empty]
    exact asanoOne_ne_zero_ball (by simpa using hz)
  | insert a t hat ih =>
    rw [asanoProd_insert hat]
    refine asanoMul_ne_zero_ball (hma a (Finset.mem_insert_self a t))
      (isMultiaffine_asanoProd t P) (hr a (Finset.mem_insert_self a t))
      (fun i ↦ Finset.prod_pos fun b hb ↦ hr b (Finset.mem_insert_of_mem hb) i)
      (hP a (Finset.mem_insert_self a t))
      (fun w hw ↦ ih (fun b hb ↦ hma b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hr b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb)) hw) ?_
    intro i
    simpa [Finset.prod_insert hat] using hz i

/-- Padding a local factor `P` supported on `S ⊆ ι` to all of `ι` via
`∏ i ∈ univ \ S, (1 + X i)`. -/
noncomputable def asanoLocalPad [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (S : Finset ι) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  P * ∏ i ∈ Finset.univ \ S, (1 + X i)

theorem asanoLocalPad_def [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (S : Finset ι) (P : MvPolynomial ι R) :
    asanoLocalPad S P = P * ∏ i ∈ Finset.univ \ S, (1 + X i) := rfl

private lemma eq_sum_powerset_of_isMultiaffine [CommSemiring R]
    {S : Finset ι} {P : MvPolynomial ι R} (hP : P.IsMultiaffine) (hvars : P.vars ⊆ S) :
    P = ∑ R₀ ∈ S.powerset, C (P.coeff (∑ i ∈ R₀, Finsupp.single i 1)) * ∏ i ∈ R₀, X i := by
  classical
  ext m
  rw [coeff_sum]
  have hterm : ∀ R₀ : Finset ι,
      (C (P.coeff (∑ i ∈ R₀, Finsupp.single i 1)) * ∏ i ∈ R₀, X i).coeff m =
        if ∑ i ∈ R₀, Finsupp.single i 1 = m then P.coeff m else 0 := fun R₀ ↦ by
    rw [coeff_C_mul, prod_X_eq_monomial, coeff_monomial]
    split_ifs with heq
    · rw [heq, mul_one]
    · simp
  simp_rw [hterm]
  by_cases hm : m ∈ P.support
  · have hm_supp : m.support ∈ S.powerset :=
      Finset.mem_powerset.mpr ((support_subset_vars_of_mem_support hm).trans hvars)
    have hm_eq : ∑ i ∈ m.support, Finsupp.single i (1 : ℕ) = m := by
      ext j
      rw [sum_single_one_apply]
      by_cases hj : j ∈ m.support
      · have hle : m j ≤ 1 := (monomial_le_degreeOf j hm).trans ((isMultiaffine_iff.mp hP) j)
        have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        simp [hj]; omega
      · simp [hj, Finsupp.notMem_support_iff.mp hj]
    rw [Finset.sum_eq_single m.support]
    · simp [hm_eq]
    · intro R₀ _ hne
      have hne' : ∑ i ∈ R₀, Finsupp.single i (1 : ℕ) ≠ m := fun h ↦
        hne (sum_single_one_inj (h.trans hm_eq.symm))
      simp [hne']
    · intro hnot; exact absurd hm_supp hnot
  · have hm0 : P.coeff m = 0 := notMem_support_iff.mp hm
    simp [hm0]

theorem isMultiaffine_asanoLocalPad [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {S : Finset ι} {P : MvPolynomial ι R} (hP : P.IsMultiaffine) (hvars : P.vars ⊆ S) :
    (asanoLocalPad S P).IsMultiaffine := by
  rw [asanoLocalPad_def, isMultiaffine_iff]
  intro j
  refine (degreeOf_mul_le j _ _).trans ?_
  have hprod_le : (∏ i ∈ Finset.univ \ S, (1 + X i : MvPolynomial ι R)).degreeOf j ≤
      if j ∈ S then 0 else 1 := by
    refine (degreeOf_prod_le j _ _).trans ?_
    have hterm : ∀ i ∈ Finset.univ \ S, (1 + X i : MvPolynomial ι R).degreeOf j ≤
        if i = j then 1 else 0 := fun i _ ↦ by
      refine (degreeOf_add_le j 1 (X i)).trans ?_
      rw [degreeOf_one, Nat.zero_max]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        simpa using degreeOf_mul_X_self i (1 : MvPolynomial ι R)
      · simp [hij, degreeOf_X_of_ne (Ne.symm hij)]
    have hsum := Finset.sum_le_sum hterm
    refine hsum.trans ?_
    split_ifs with hjS
    · have hj_not : j ∉ Finset.univ \ S := by simp [hjS]
      simp [hj_not]
    · have hj_mem : j ∈ Finset.univ \ S := by simp [hjS]
      simp [hj_mem]
  by_cases hjS : j ∈ S
  · have h2 : (∏ i ∈ Finset.univ \ S, (1 + X i : MvPolynomial ι R)).degreeOf j = 0 :=
      Nat.eq_zero_of_le_zero (hprod_le.trans (by simp [hjS]))
    rw [h2, add_zero]
    exact (isMultiaffine_iff.mp hP) j
  · have hj_not : j ∉ P.vars := fun h ↦ hjS (hvars h)
    have h1 : P.degreeOf j = 0 := by
      by_contra hne
      exact hj_not (mem_vars_iff_degreeOf_ne_zero.mpr hne)
    have h2 : (∏ i ∈ Finset.univ \ S, (1 + X i : MvPolynomial ι R)).degreeOf j ≤ 1 := by
      simpa [hjS] using hprod_le
    omega

@[simp, grind =] theorem coeff_asanoLocalPad_unitVec [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {S : Finset ι} {P : MvPolynomial ι R} (hP : P.IsMultiaffine) (hvars : P.vars ⊆ S)
    (T : Finset ι) :
    (asanoLocalPad S P).coeff (∑ i ∈ T, Finsupp.single i 1) =
      P.coeff (∑ i ∈ T ∩ S, Finsupp.single i 1) := by
  rw [asanoLocalPad_def]
  nth_rw 1 [eq_sum_powerset_of_isMultiaffine hP hvars]
  rw [Finset.prod_one_add, Finset.sum_mul]
  simp_rw [Finset.mul_sum, coeff_sum]
  have hterm : ∀ R₀ ∈ S.powerset, ∀ U ∈ (Finset.univ \ S).powerset,
      (C (P.coeff (∑ i ∈ R₀, Finsupp.single i 1)) * (∏ i ∈ R₀, X i) * ∏ i ∈ U, X i).coeff
          (∑ i ∈ T, Finsupp.single i 1) =
        if R₀ ∪ U = T then P.coeff (∑ i ∈ R₀, Finsupp.single i 1) else 0 := by
    intro R₀ hR₀ U hU
    have hdisj : Disjoint R₀ U :=
      Finset.disjoint_left.mpr fun i hiR hiU ↦
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hiU)).2 (Finset.mem_powerset.mp hR₀ hiR)
    rw [mul_assoc, ← Finset.prod_union hdisj, coeff_C_mul, coeff_prod_X_sum_single]
    simp [mul_ite]
  have hinner : ∀ R₀ ∈ S.powerset,
      (∑ U ∈ (Finset.univ \ S).powerset,
        (C (P.coeff (∑ i ∈ R₀, Finsupp.single i 1)) * (∏ i ∈ R₀, X i) * ∏ i ∈ U, X i).coeff
          (∑ i ∈ T, Finsupp.single i 1)) =
        if R₀ = T ∩ S then P.coeff (∑ i ∈ T ∩ S, Finsupp.single i 1) else 0 := by
    intro R₀ hR₀
    rw [Finset.sum_congr rfl (fun U hU ↦ hterm R₀ hR₀ U hU)]
    by_cases hRT : R₀ = T ∩ S
    · subst hRT
      have hTS_mem : T \ S ∈ (Finset.univ \ S).powerset := by
        rw [Finset.mem_powerset]; intro i hi; simp [(Finset.mem_sdiff.mp hi).2]
      rw [Finset.sum_eq_single (T \ S)]
      · have hun : T ∩ S ∪ T \ S = T := by rw [Finset.union_comm, Finset.sdiff_union_inter]
        simp [hun]
      · intro U hU hUne
        have hneq : T ∩ S ∪ U ≠ T := fun h ↦ by
          apply hUne
          ext i
          have hmem := Finset.ext_iff.mp h i
          have hUS : i ∈ U → i ∉ S := fun hi ↦
            (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hi)).2
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hmem ⊢
          constructor
          · intro hiU; exact ⟨hmem.mp (Or.inr hiU), hUS hiU⟩
          · rintro ⟨hiT, hiS⟩
            rcases hmem.mpr hiT with ⟨_, hS⟩ | hiU
            · exact absurd hS hiS
            · exact hiU
        simp [hneq]
      · intro hnot; exact absurd hTS_mem hnot
    · rw [ite_eq_right hRT]
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      have hneq : R₀ ∪ U ≠ T := fun h ↦ by
        apply hRT
        ext i
        have hmem := Finset.ext_iff.mp h i
        have hRS : i ∈ R₀ → i ∈ S := fun hi ↦ Finset.mem_powerset.mp hR₀ hi
        have hUS : i ∈ U → i ∉ S := fun hi ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hi)).2
        simp only [Finset.mem_inter, Finset.mem_union] at hmem ⊢
        constructor
        · intro hiR; exact ⟨hmem.mp (Or.inl hiR), hRS hiR⟩
        · rintro ⟨hiT, hiS⟩
          rcases hmem.mpr hiT with hiR | hiU
          · exact hiR
          · exact absurd hiS (hUS hiU)
      simp [hneq]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_eq_single (T ∩ S)]
  · simp
  · intro R₀ _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr Finset.inter_subset_right) hnot

theorem asanoLocalPad_ne_zero_ball [Fintype ι] [DecidableEq ι] {S : Finset ι}
    {P : MvPolynomial ι ℂ} {κ : ℝ}
    (hP : ∀ z : ι → ℂ, (∀ i ∈ S, ‖z i‖ < κ) → P.eval z ≠ 0)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < if i ∈ S then κ else 1) :
    (asanoLocalPad S P).eval z ≠ 0 := by
  rw [asanoLocalPad_def, map_mul, eval_prod]
  refine mul_ne_zero (hP z fun i hi ↦ by simpa [hi] using hz i) ?_
  rw [Finset.prod_ne_zero_iff]
  intro i hi h0
  have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
  have hz_neg : z i = -1 := by
    simp only [map_add, map_one, eval_X] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hlt := hz i
  simp only [hiS, ↓reduceIte, hz_neg, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- **Local-Factor Asano Product**: pads each local factor `P a` (supported on `S a`) and takes
their finite Asano product. -/
noncomputable def asanoLocalProd [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (s : Finset α) (S : α → Finset ι) (P : α → MvPolynomial ι R) : MvPolynomial ι R :=
  asanoProd s (fun a ↦ asanoLocalPad (S a) (P a))

theorem asanoLocalProd_def [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (s : Finset α) (S : α → Finset ι) (P : α → MvPolynomial ι R) :
    asanoLocalProd s S P = asanoProd s (fun a ↦ asanoLocalPad (S a) (P a)) := rfl

@[simp, grind =] theorem coeff_asanoLocalProd_unitVec [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (s : Finset α) (S : α → Finset ι) (P : α → MvPolynomial ι R)
    (hma : ∀ a ∈ s, (P a).IsMultiaffine) (hvars : ∀ a ∈ s, (P a).vars ⊆ S a) (T : Finset ι) :
    (asanoLocalProd s S P).coeff (∑ i ∈ T, Finsupp.single i 1) =
      ∏ a ∈ s, (P a).coeff (∑ i ∈ T ∩ S a, Finsupp.single i 1) := by
  rw [asanoLocalProd_def, coeff_asanoProd_unitVec]
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  exact coeff_asanoLocalPad_unitVec (hma a ha) (hvars a ha) T

/-- **Local-Factor Asano–Ruelle Product Theorem on Open Polydisks**. -/
theorem asanoLocalProd_ne_zero_ball [Fintype ι] [DecidableEq ι]
    (s : Finset α) (S : α → Finset ι) (P : α → MvPolynomial ι ℂ) (κ : α → ℝ)
    (hma : ∀ a ∈ s, (P a).IsMultiaffine) (hvars : ∀ a ∈ s, (P a).vars ⊆ S a)
    (hκ : ∀ a ∈ s, 0 < κ a)
    (hP : ∀ a ∈ s, ∀ z : ι → ℂ, (∀ i ∈ S a, ‖z i‖ < κ a) → (P a).eval z ≠ 0)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < ∏ a ∈ s.filter (fun a ↦ i ∈ S a), κ a) :
    (asanoLocalProd s S P).eval z ≠ 0 := by
  rw [asanoLocalProd_def]
  refine asanoProd_ne_zero_ball s (fun a ↦ asanoLocalPad (S a) (P a))
    (fun a i ↦ if i ∈ S a then κ a else 1)
    (fun a ha ↦ isMultiaffine_asanoLocalPad (hma a ha) (hvars a ha))
    (fun a ha i ↦ by
      split_ifs
      · exact hκ a ha
      · exact zero_lt_one)
    (fun a ha w hw ↦ asanoLocalPad_ne_zero_ball (hP a ha) hw) ?_
  intro i
  have hprod : (∏ a ∈ s, (if i ∈ S a then κ a else 1)) =
      ∏ a ∈ s.filter (fun a ↦ i ∈ S a), κ a := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun a ↦ i ∈ S a)]
    have h1 : (∏ a ∈ s.filter (fun a ↦ i ∈ S a), (if i ∈ S a then κ a else 1)) =
        ∏ a ∈ s.filter (fun a ↦ i ∈ S a), κ a :=
      Finset.prod_congr rfl fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
    have h2 : (∏ a ∈ s.filter (fun a ↦ ¬ i ∈ S a), (if i ∈ S a then κ a else 1)) = 1 :=
      Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
    rw [h1, h2, mul_one]
  simpa [hprod] using hz i

/-- **Simple-Graph Asano Partition Polynomial** for a finite simple graph `G` and edge factors
`P : Sym2 V → MvPolynomial V R`. -/
noncomputable def asanoGraphProd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [CommSemiring R]
    (P : Sym2 V → MvPolynomial V R) : MvPolynomial V R :=
  asanoLocalProd G.edgeFinset Sym2.toFinset P

theorem asanoGraphProd_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [CommSemiring R]
    (P : Sym2 V → MvPolynomial V R) :
    asanoGraphProd G P = asanoLocalProd G.edgeFinset Sym2.toFinset P := rfl

@[grind =] theorem coeff_asanoGraphProd_unitVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [CommSemiring R]
    (P : Sym2 V → MvPolynomial V R)
    (hma : ∀ e ∈ G.edgeFinset, (P e).IsMultiaffine)
    (hvars : ∀ e ∈ G.edgeFinset, (P e).vars ⊆ e.toFinset) (T : Finset V) :
    (asanoGraphProd G P).coeff (∑ v ∈ T, Finsupp.single v 1) =
      ∏ e ∈ G.edgeFinset, (P e).coeff (∑ v ∈ T ∩ e.toFinset, Finsupp.single v 1) :=
  coeff_asanoLocalProd_unitVec G.edgeFinset Sym2.toFinset P hma hvars T

/-- **Simple-Graph Asano–Lee–Yang Theorem on Open Disks**: if every edge factor `P e` is
multiaffine, depends only on the endpoints of `e`, and is zero-free when `‖z v‖ < κ` for both
endpoints `v ∈ e`, then `asanoGraphProd G P` is zero-free whenever `‖z v‖ < κ ^ (G.degree v)`
for all `v : V`. -/
theorem asanoGraphProd_ne_zero_ball {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℝ} (hκ : 0 < κ)
    (P : Sym2 V → MvPolynomial V ℂ)
    (hma : ∀ e ∈ G.edgeFinset, (P e).IsMultiaffine)
    (hvars : ∀ e ∈ G.edgeFinset, (P e).vars ⊆ e.toFinset)
    (hP : ∀ e ∈ G.edgeFinset, ∀ z : V → ℂ, (∀ v ∈ e.toFinset, ‖z v‖ < κ) → (P e).eval z ≠ 0)
    {z : V → ℂ} (hz : ∀ v : V, ‖z v‖ < κ ^ G.degree v) :
    (asanoGraphProd G P).eval z ≠ 0 := by
  rw [asanoGraphProd_def]
  refine asanoLocalProd_ne_zero_ball G.edgeFinset Sym2.toFinset P (fun _ ↦ κ) hma hvars
    (fun _ _ ↦ hκ) hP ?_
  intro v
  have hfilt : G.edgeFinset.filter (fun e ↦ v ∈ e.toFinset) = G.incidenceFinset v := by
    rw [G.incidenceFinset_eq_filter]
    ext e; simp
  rw [hfilt, Finset.prod_const, G.card_incidenceFinset_eq_degree]
  exact hz v

end AsanoProducts

/-- Simple-graph Asano witness on `⊤ : SimpleGraph (Fin 2)` with uniform factor
`1 + (X 0 + X 1) / 2 + X 0 * X 1 / 4` (`κ = 2`, degree `1`). -/
theorem asanoGraphProd_witness_top_finTwo {z : Fin 2 → ℂ} (hz : ∀ v, ‖z v‖ < 2) :
    (asanoGraphProd (⊤ : SimpleGraph (Fin 2))
      (fun _ ↦ (1 + C (1 / 2) * X 0) * (1 + C (1 / 2) * X 1))).eval z ≠ 0 := by
  let P₀ : MvPolynomial (Fin 2) ℂ := (1 + C (1 / 2) * X 0) * (1 + C (1 / 2) * X 1)
  refine asanoGraphProd_ne_zero_ball (⊤ : SimpleGraph (Fin 2)) (by norm_num : (0 : ℝ) < 2)
    (fun _ ↦ P₀) ?_ ?_ ?_ ?_
  · intro e _
    rw [isMultiaffine_iff]
    intro j
    refine (degreeOf_mul_le j _ _).trans ?_
    have h0 : (1 + C (1 / 2 : ℂ) * X 0 : MvPolynomial (Fin 2) ℂ).degreeOf j ≤
        if j = 0 then 1 else 0 := by
      refine (degreeOf_add_le j _ _).trans (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans ?_))
      by_cases hj : j = 0
      · subst hj; simp [degreeOf_X_self]
      · rw [ite_eq_right hj, degreeOf_X_of_ne hj]
    have h1 : (1 + C (1 / 2 : ℂ) * X 1 : MvPolynomial (Fin 2) ℂ).degreeOf j ≤
        if j = 1 then 1 else 0 := by
      refine (degreeOf_add_le j _ _).trans (max_le (by simp) ((degreeOf_C_mul_le _ _ _).trans ?_))
      by_cases hj : j = 1
      · subst hj; simp [degreeOf_X_self]
      · rw [ite_eq_right hj, degreeOf_X_of_ne hj]
    fin_cases j <;> simp at h0 h1 ⊢ <;> omega
  · intro e he
    have he_top : e.toFinset = Finset.univ := by
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨u, v⟩
      have huv : u ≠ v := (SimpleGraph.top_adj u v).mp he
      ext w
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [Sym2.toFinset]
    rw [he_top]
    exact Finset.subset_univ _
  · intro e he w hw h0
    have he_top : e.toFinset = Finset.univ := by
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨u, v⟩
      have huv : u ≠ v := (SimpleGraph.top_adj u v).mp he
      ext x
      fin_cases u <;> fin_cases v <;> fin_cases x <;> simp_all [Sym2.toFinset]
    simp only [P₀, map_mul, map_add, map_one, eval_C, eval_X, mul_eq_zero] at h0
    rcases h0 with h | h
    · have hw0 : w 0 = -2 := by linear_combination 2 * h
      have hlt := hw 0 (by rw [he_top]; simp)
      rw [hw0, norm_neg] at hlt; norm_num at hlt
    · have hw1 : w 1 = -2 := by linear_combination 2 * h
      have hlt := hw 1 (by rw [he_top]; simp)
      rw [hw1, norm_neg] at hlt; norm_num at hlt
  · intro v
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset_top, Finset.card_compl,
        Finset.card_singleton, Fintype.card_fin]
    simpa [hdeg] using hz v

end MvPolynomial
