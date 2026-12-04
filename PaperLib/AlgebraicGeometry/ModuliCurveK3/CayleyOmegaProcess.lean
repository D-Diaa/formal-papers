module

public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Cayley $\Omega$-Process for Determinant-Equivariant Matrix Polynomials

This module proves a self-contained algebraic form of the Cayley $\Omega$-process over any field
$K$ of characteristic $0$: if $F \in K[a_{r,p}]_{r \in \mathrm{Fin}\,m,\, p \in \iota}$ satisfies
$$F(G \cdot A) = (\det G)^\delta \cdot F(A)$$
for every invertible $m \times m$ matrix $G$ and every $m \times \iota$ matrix $A$, then there
exists a homogeneous polynomial $s \in K[X_I]_{I : \mathrm{Fin}\,m \to \iota}$ of degree $\delta$
whose evaluation on the maximal Plücker minors of $A$ recovers $F(A)$, and every monomial of $s$
preserves the column-multiset of some monomial of $F$.

## Main declarations

* `AlgebraicGeometry.exists_pluckerPoly_of_det_equivariant`: Cayley $\Omega$-process lifting any
  determinant-equivariant polynomial $F(G \cdot A) = (\det G)^\delta F(A)$ over a characteristic-$0$
  field to a degree-$\delta$ homogeneous Plücker polynomial preserving column multisets.
* `AlgebraicGeometry.exists_pluckerPoly_det_equivariant_rat_witness`: proved in Lean with standard
  axioms, nontrivial base-case
  witness over $\mathbb{Q}$ ($m = 1$, $\iota = \mathrm{Fin}\,2$, $\delta = 1$) for $F = X_{(0,0)}$.
-/

@[expose] public section

namespace AlgebraicGeometry

open MvPolynomial
open scoped Matrix

section DifferentialOperators

private theorem finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset β) (f : β → α →₀ M) (a : α) :
    (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b t hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Finsupp.add_apply, ih]

private noncomputable def pderivEnd {R α : Type*} [CommRing R] (a : α) :
    Module.End R (MvPolynomial α R) :=
  (MvPolynomial.pderiv a).toLinearMap

private theorem pderivEnd_comm {R α : Type*} [CommRing R] (a b : α) :
    pderivEnd (R := R) a * pderivEnd b = pderivEnd b * pderivEnd a := by
  apply LinearMap.ext
  intro P
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  exact (MvPolynomial.pderiv_comm b a P).symm

private theorem pderivEnd_pow_comm {R α : Type*} [CommRing R]
    (a b : α) (k l : ℕ) :
    pderivEnd (R := R) a ^ k * pderivEnd b ^ l = pderivEnd b ^ l * pderivEnd a ^ k :=
  Commute.pow_pow (pderivEnd_comm a b) k l

private noncomputable def diffList {R α : Type*} [CommRing R] [DecidableEq α] :
    List α → Module.End R (MvPolynomial α R)
  | [] => 1
  | a :: l => pderivEnd a * diffList l

private theorem diffList_cons {R α : Type*} [CommRing R] [DecidableEq α] (a : α) (l : List α) :
    diffList (R := R) (a :: l) = pderivEnd a * diffList l := rfl

private theorem diffList_map_comm {R S α : Type*} [CommRing R] [CommRing S] [DecidableEq α]
    (φ : R →+* S) (l : List α) (P : MvPolynomial α R) :
    diffList l (MvPolynomial.map φ P) = MvPolynomial.map φ (diffList l P) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [diffList_cons, diffList_cons, mul_apply_eq_comp, mul_apply_eq_comp]
    change MvPolynomial.pderiv a (diffList t (MvPolynomial.map φ P)) =
      MvPolynomial.map φ (MvPolynomial.pderiv a (diffList t P))
    rw [ih, MvPolynomial.pderiv_map]

private noncomputable def diffListPow {R α : Type*} [CommRing R] [DecidableEq α] :
    List α → (α →₀ ℕ) → Module.End R (MvPolynomial α R)
  | [], _ => 1
  | a :: l, e => pderivEnd a ^ e a * diffListPow l e

private theorem diffListPow_comm_pderivEnd_pow {R α : Type*} [CommRing R] [DecidableEq α]
    (a : α) (k : ℕ) (l : List α) (e : α →₀ ℕ) :
    pderivEnd (R := R) a ^ k * diffListPow l e = diffListPow l e * pderivEnd a ^ k := by
  induction l with
  | nil => simp [diffListPow]
  | cons b t ih =>
    simp only [diffListPow]
    rw [← mul_assoc, pderivEnd_pow_comm, mul_assoc, ih, ← mul_assoc]

private theorem diffListPow_add {R α : Type*} [CommRing R] [DecidableEq α]
    (l : List α) (e₁ e₂ : α →₀ ℕ) :
    diffListPow (R := R) l (e₁ + e₂) = diffListPow l e₁ * diffListPow l e₂ := by
  induction l with
  | nil => simp [diffListPow]
  | cons a t ih =>
    simp only [diffListPow, Finsupp.add_apply, pow_add, ih]
    calc pderivEnd a ^ e₁ a * pderivEnd a ^ e₂ a * (diffListPow t e₁ * diffListPow t e₂)
        = pderivEnd a ^ e₁ a * ((pderivEnd a ^ e₂ a * diffListPow t e₁) * diffListPow t e₂) := by
          simp only [mul_assoc]
      _ = pderivEnd a ^ e₁ a * ((diffListPow t e₁ * pderivEnd a ^ e₂ a) * diffListPow t e₂) := by
          rw [diffListPow_comm_pderivEnd_pow]
      _ = pderivEnd a ^ e₁ a * diffListPow t e₁ * (pderivEnd a ^ e₂ a * diffListPow t e₂) := by
          simp only [mul_assoc]

private theorem diffListPow_zero {R α : Type*} [CommRing R] [DecidableEq α] (l : List α) :
    diffListPow (R := R) l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [diffListPow, ih]

private theorem diffListPow_single_notMem {R α : Type*} [CommRing R] [DecidableEq α]
    {l : List α} {a : α} (ha : a ∉ l) :
    diffListPow (R := R) l (Finsupp.single a 1) = 1 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self ..)
    have hat : a ∉ t := fun h ↦ ha (List.mem_cons_of_mem b h)
    simp [diffListPow, hab, ih hat]

private theorem diffListPow_single {R α : Type*} [CommRing R] [DecidableEq α]
    {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    diffListPow (R := R) l (Finsupp.single a 1) = pderivEnd a := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp ha with rfl | hat
    · simp [diffListPow, diffListPow_single_notMem hl.1]
    · have hab : a ≠ b := fun h ↦ hl.1 (h ▸ hat)
      simp [diffListPow, hab, ih hl.2 hat]

private theorem pderivEnd_pow_monomial {R α : Type*} [CommRing R]
    (a : α) (k : ℕ) (f : α →₀ ℕ) (c : R) :
    (pderivEnd (R := R) a ^ k) (monomial f c) =
      if k ≤ f a then
        monomial (f - Finsupp.single a k) (c * ((Nat.descFactorial (f a) k : ℕ) : R))
      else 0 := by
  classical
  induction k with
  | zero =>
    simp [Nat.descFactorial_zero]
  | succ k ih =>
    have hstep : (pderivEnd (R := R) a ^ (k + 1)) (monomial f c) =
        MvPolynomial.pderiv a ((pderivEnd (R := R) a ^ k) (monomial f c)) := by
      rw [pow_succ', mul_apply_eq_comp]
      rfl
    rw [hstep, ih]
    by_cases hle : k + 1 ≤ f a
    · have hk : k ≤ f a := Nat.le_of_succ_le hle
      rw [ite_eq_left hk, ite_eq_left hle, MvPolynomial.pderiv_monomial]
      have hsub : f - Finsupp.single a k - Finsupp.single a 1 = f - Finsupp.single a (k + 1) := by
        ext b
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      have hval : (f - Finsupp.single a k) a = f a - k := by simp
      rw [hsub, hval, Nat.descFactorial_succ]
      congr 1
      push_cast
      ring
    · rw [ite_eq_right hle]
      by_cases hk : k ≤ f a
      · have heq : f a = k := by omega
        rw [ite_eq_left hk, MvPolynomial.pderiv_monomial]
        have hval : (f - Finsupp.single a k) a = 0 := by simp [heq]
        rw [hval, Nat.cast_zero, mul_zero, monomial_zero]
      · rw [ite_eq_right hk, map_zero]

private theorem diffListPow_monomial {R α : Type*} [CommRing R] [DecidableEq α]
    {l : List α} (hl : l.Nodup) (e f : α →₀ ℕ) (c : R) :
    diffListPow (R := R) l e (monomial f c) =
      if ∀ a ∈ l, e a ≤ f a then
        monomial (f - l.toFinset.sum fun a ↦ Finsupp.single a (e a))
          (c * ∏ a ∈ l.toFinset, ((Nat.descFactorial (f a) (e a) : ℕ) : R))
      else 0 := by
  induction l generalizing c with
  | nil => simp [diffListPow]
  | cons b t ih =>
    rw [List.nodup_cons] at hl
    rw [diffListPow, mul_apply_eq_comp, ih hl.2]
    have hb_notMem : b ∉ t.toFinset := by simpa [List.mem_toFinset] using hl.1
    by_cases hall : ∀ a ∈ b :: t, e a ≤ f a
    · have hbt : ∀ a ∈ t, e a ≤ f a := fun a ha ↦ hall a (List.mem_cons_of_mem b ha)
      have hbe : e b ≤ f b := hall b (List.mem_cons_self ..)
      rw [ite_eq_left hbt, ite_eq_left hall, pderivEnd_pow_monomial]
      have hfb : (f - t.toFinset.sum fun a ↦ Finsupp.single a (e a)) b = f b := by
        rw [Finsupp.tsub_apply, finsupp_finset_sum_apply]
        have h0 : ∑ a ∈ t.toFinset, Finsupp.single a (e a) b = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            have hab : a ≠ b := fun h ↦ hb_notMem (h ▸ ha)
            rw [Finsupp.single_apply, ite_eq_right hab]
        rw [h0, Nat.sub_zero]
      rw [hfb, ite_eq_left hbe, List.toFinset_cons, Finset.sum_insert hb_notMem,
        Finset.prod_insert hb_notMem]
      refine congrArg₂ (fun d a ↦ monomial d a) ?_ (by ring)
      ext x
      rw [Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.add_apply]
      omega
    · rw [ite_eq_right hall]
      by_cases hbt : ∀ a ∈ t, e a ≤ f a
      · have hnotb : ¬ e b ≤ f b := fun hb ↦ hall fun a ha ↦ by
          rcases List.mem_cons.mp ha with rfl | hat
          · exact hb
          · exact hbt a hat
        rw [ite_eq_left hbt, pderivEnd_pow_monomial]
        have hfb : (f - t.toFinset.sum fun a ↦ Finsupp.single a (e a)) b = f b := by
          rw [Finsupp.tsub_apply, finsupp_finset_sum_apply]
          have h0 : ∑ a ∈ t.toFinset, Finsupp.single a (e a) b = 0 :=
            Finset.sum_eq_zero fun a ha ↦ by
              have hab : a ≠ b := fun h ↦ hb_notMem (h ▸ ha)
              rw [Finsupp.single_apply, ite_eq_right hab]
          rw [h0, Nat.sub_zero]
        rw [hfb, ite_eq_right hnotb]
      · rw [ite_eq_right hbt, map_zero]

private theorem eval_zero_diffListPow_monomial {R α : Type*} [CommRing R]
    [DecidableEq α] {l : List α} (hl : l.Nodup) (hcov : ∀ a : α, a ∈ l)
    (e f : α →₀ ℕ) :
    MvPolynomial.eval 0 (diffListPow (R := R) l e (monomial f (1 : R))) =
      if e = f then ∏ a ∈ e.support, ((e a).factorial : R) else 0 := by
  rw [diffListPow_monomial hl]
  by_cases hef : e = f
  · subst hef
    have hall : ∀ a ∈ l, e a ≤ e a := fun _ _ ↦ le_rfl
    rw [ite_eq_left hall, ite_eq_left rfl]
    have hsub0 : e - l.toFinset.sum (fun a ↦ Finsupp.single a (e a)) = 0 := by
      ext a
      have ha : a ∈ l.toFinset := List.mem_toFinset.mpr (hcov a)
      simp only [Finsupp.tsub_apply, finsupp_finset_sum_apply,
        Finsupp.single_apply, Finset.sum_ite_eq', ha, ↓reduceIte, Nat.sub_self, Finsupp.zero_apply]
    rw [hsub0, one_mul, eval_monomial, Finsupp.prod_zero_index, mul_one]
    have hprod : ∏ a ∈ l.toFinset, ((Nat.descFactorial (e a) (e a) : ℕ) : R) =
        ∏ a ∈ e.support, ((e a).factorial : R) := by
      rw [← Finset.prod_subset (fun a _ ↦ List.mem_toFinset.mpr (hcov a))]
      · refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [Nat.descFactorial_self]
      · intro a _ ha
        have ha0 : e a = 0 := Finsupp.notMem_support_iff.mp ha
        simp [ha0]
    exact hprod
  · rw [ite_eq_right hef]
    by_cases hall : ∀ a ∈ l, e a ≤ f a
    · rw [ite_eq_left hall, eval_monomial, Finsupp.prod]
      have hne0 : f - l.toFinset.sum (fun a ↦ Finsupp.single a (e a)) ≠ 0 := by
        intro h0
        apply hef
        ext a
        have ha_mem : a ∈ l.toFinset := List.mem_toFinset.mpr (hcov a)
        have ha := DFunLike.congr_fun h0 a
        simp only [Finsupp.tsub_apply, finsupp_finset_sum_apply,
          Finsupp.single_apply, Finset.sum_ite_eq', ha_mem, ↓reduceIte, Finsupp.zero_apply] at ha
        have hle := hall a (hcov a)
        omega
      obtain ⟨a₀, ha₀⟩ := Finsupp.support_nonempty_iff.mpr hne0
      have hpos : (f - l.toFinset.sum (fun a ↦ Finsupp.single a (e a))) a₀ ≠ 0 :=
        Finsupp.mem_support_iff.mp ha₀
      have hprod0 : ∏ x ∈ (f - l.toFinset.sum (fun a ↦ Finsupp.single a (e a))).support,
          (0 : α → R) x ^ (f - l.toFinset.sum (fun a ↦ Finsupp.single a (e a))) x = 0 := by
        simp only [Pi.zero_apply]
        exact Finset.prod_eq_zero ha₀ (zero_pow hpos)
      rw [hprod0, mul_zero]
    · rw [ite_eq_right hall, map_zero]

/-- Explicit nodup enumeration of `Fin m × Fin m`. -/
private def finProdList (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun r ↦ (List.finRange m).map fun j ↦ (r, j)

private theorem mem_finProdList {m : ℕ} (a : Fin m × Fin m) : a ∈ finProdList m := by
  simp [finProdList]

private theorem nodup_finProdList (m : ℕ) : (finProdList m).Nodup := by
  unfold finProdList
  rw [List.nodup_flatMap]
  refine ⟨fun r _ ↦ (List.nodup_finRange m).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange m).imp_of_mem fun {r₁ r₂} _ _ hne x hx₁ hx₂ ↦ ?_
  simp only [List.mem_map] at hx₁ hx₂
  rcases hx₁ with ⟨j₁, _, rfl⟩
  rcases hx₂ with ⟨j₂, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

/-- Constant-coefficient differential operator `P(∂_G)` on `MvPolynomial (Fin m × Fin m) R`. -/
private noncomputable def diffPoly (R : Type*) [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m × Fin m) R) : Module.End R (MvPolynomial (Fin m × Fin m) R) :=
  ∑ e ∈ P.support, P.coeff e • diffListPow (finProdList m) e

private theorem diffPoly_X (R : Type*) [CommRing R] {m : ℕ} (a : Fin m × Fin m) :
    diffPoly R (X a) = pderivEnd a := by
  classical
  unfold diffPoly
  by_cases h1 : (1 : R) = 0
  · apply LinearMap.ext
    intro P
    apply MvPolynomial.ext
    intro e
    have hsub : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact @Subsingleton.elim _ hsub _ _
  · rw [X, support_monomial, ite_eq_right h1, Finset.sum_singleton, coeff_monomial,
      ite_eq_left rfl, one_smul, diffListPow_single (nodup_finProdList m) (mem_finProdList a)]

private theorem diffPoly_add (R : Type*) [CommRing R] {m : ℕ}
    (P Q : MvPolynomial (Fin m × Fin m) R) :
    diffPoly R (P + Q) = diffPoly R P + diffPoly R Q := by
  unfold diffPoly
  have hsubP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hsubQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  have hsubPQ : (P + Q).support ⊆ P.support ∪ Q.support := support_add
  rw [Finset.sum_subset hsubPQ (fun e _ he ↦ by rw [notMem_support_iff.mp he, zero_smul]),
    Finset.sum_subset hsubP (fun e _ he ↦ by rw [notMem_support_iff.mp he, zero_smul]),
    Finset.sum_subset hsubQ (fun e _ he ↦ by rw [notMem_support_iff.mp he, zero_smul]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]

private theorem diffPoly_zero (R : Type*) [CommRing R] {m : ℕ} :
    diffPoly R (0 : MvPolynomial (Fin m × Fin m) R) = 0 := by
  simp [diffPoly]

private theorem diffPoly_sum {R ι : Type*} [CommRing R] {m : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin m × Fin m) R) :
    diffPoly R (∑ i ∈ s, f i) = ∑ i ∈ s, diffPoly R (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [diffPoly_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, diffPoly_add, ih]

private theorem diffPoly_monomial (R : Type*) [CommRing R] {m : ℕ}
    (e : Fin m × Fin m →₀ ℕ) (c : R) :
    diffPoly R (monomial e c) = c • diffListPow (finProdList m) e := by
  classical
  unfold diffPoly
  by_cases hc : c = 0
  · subst hc; simp
  · rw [support_monomial, ite_eq_right hc, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

private theorem diffPoly_C (R : Type*) [CommRing R] {m : ℕ} (c : R) :
    diffPoly R (C c : MvPolynomial (Fin m × Fin m) R) = c • 1 := by
  rw [C_apply, diffPoly_monomial, diffListPow_zero]

private theorem diffPoly_smul (R : Type*) [CommRing R] {m : ℕ}
    (c : R) (P : MvPolynomial (Fin m × Fin m) R) :
    diffPoly R (c • P) = c • diffPoly R P := by
  conv_lhs => rw [P.as_sum, Finset.smul_sum]
  rw [diffPoly_sum]
  conv_rhs => rw [P.as_sum, diffPoly_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_monomial, smul_eq_mul, diffPoly_monomial, diffPoly_monomial, mul_smul]

private theorem diffPoly_mul (R : Type*) [CommRing R] {m : ℕ}
    (P Q : MvPolynomial (Fin m × Fin m) R) :
    diffPoly R (P * Q) = diffPoly R P * diffPoly R Q := by
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
  rw [diffPoly_sum]
  conv_rhs => rw [P.as_sum, Q.as_sum, diffPoly_sum, diffPoly_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, diffPoly_sum]
  refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
  rw [monomial_mul_monomial, diffPoly_monomial, diffPoly_monomial, diffPoly_monomial,
    diffListPow_add, smul_mul_smul_comm]

private theorem diffPoly_one (R : Type*) [CommRing R] {m : ℕ} :
    diffPoly R (1 : MvPolynomial (Fin m × Fin m) R) = 1 := by
  rw [← map_one C, diffPoly_C, one_smul]

private theorem diffPoly_pow (R : Type*) [CommRing R] {m : ℕ}
    (P : MvPolynomial (Fin m × Fin m) R) (k : ℕ) :
    diffPoly R (P ^ k) = diffPoly R P ^ k := by
  induction k with
  | zero => simp [diffPoly_one]
  | succ k ih => rw [pow_succ, pow_succ, diffPoly_mul, ih]

private theorem eval_zero_diffPoly_map_int_ne_zero (K : Type*) [Field K] [CharZero K] {m : ℕ}
    (P : MvPolynomial (Fin m × Fin m) ℤ) (hP : P ≠ 0) :
    MvPolynomial.eval 0 (diffPoly K (MvPolynomial.map (Int.castRingHom K) P)
      (MvPolynomial.map (Int.castRingHom K) P)) ≠ 0 := by
  let φ := Int.castRingHom K
  have hφ_inj : Function.Injective φ := Int.cast_injective
  have hmap_sum : MvPolynomial.map φ P =
      ∑ e ∈ P.support, (φ (P.coeff e)) • monomial e (1 : K) := by
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_monomial, smul_monomial, smul_eq_mul, mul_one]
  have hdiff_eq : diffPoly K (MvPolynomial.map φ P) =
      ∑ e ∈ P.support, φ (P.coeff e) • diffListPow (finProdList m) e := by
    rw [hmap_sum, diffPoly_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [diffPoly_smul, diffPoly_monomial, one_smul]
  have heval_eq : MvPolynomial.eval 0 (diffPoly K (MvPolynomial.map φ P)
      (MvPolynomial.map φ P)) =
      φ (∑ e ∈ P.support, (P.coeff e) ^ 2 * ∏ a ∈ e.support, ((e a).factorial : ℤ)) := by
    rw [hdiff_eq, hmap_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smul]
    simp only [smul_eq_C_mul, map_mul, eval_C]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_eq_single e]
    · rw [eval_zero_diffListPow_monomial (nodup_finProdList m) mem_finProdList, ite_eq_left rfl]
      simp only [map_pow, map_prod, map_natCast]
      ring
    · intro f _ hne
      rw [eval_zero_diffListPow_monomial (nodup_finProdList m) mem_finProdList,
        ite_eq_right hne, mul_zero, mul_zero]
    · intro h; exact absurd he h
  rw [heval_eq]
  have hpos : (0 : ℤ) < ∑ e ∈ P.support, (P.coeff e) ^ 2 *
      ∏ a ∈ e.support, ((e a).factorial : ℤ) := by
    refine Finset.sum_pos (fun e he ↦ ?_) (MvPolynomial.support_nonempty.mpr hP)
    have hc : P.coeff e ≠ 0 := mem_support_iff.mp he
    refine mul_pos (sq_pos_of_ne_zero hc) (Finset.prod_pos fun a _ ↦ ?_)
    exact_mod_cast Nat.factorial_pos (e a)
  exact (map_ne_zero_iff φ hφ_inj).mpr (ne_of_gt hpos)

end DifferentialOperators

section OmegaProcess

/-- Determinant polynomial $\det(G)$ in `MvPolynomial (Fin m × Fin m) R`. -/
private noncomputable def detMatPoly (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  (Matrix.of fun r j : Fin m ↦ (X (r, j) : MvPolynomial (Fin m × Fin m) R)).det

/-- Cayley $\Omega$-operator $\det(\partial / \partial G_{r,j})$ on
`MvPolynomial (Fin m × Fin m) R`. -/
private noncomputable def omegaOp (R : Type*) [CommRing R] (m : ℕ) :
    Module.End R (MvPolynomial (Fin m × Fin m) R) :=
  ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
    diffList ((List.finRange m).map fun r ↦ (r, σ r))

private theorem diffPoly_detMatPoly (R : Type*) [CommRing R] (m : ℕ) :
    diffPoly R (detMatPoly R m) = omegaOp R m := by
  unfold detMatPoly omegaOp
  rw [← Matrix.det_transpose, Matrix.det_apply, diffPoly_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hz : ∀ (z : ℤ) (P : MvPolynomial (Fin m × Fin m) R),
      diffPoly R (z • P) = z • diffPoly R P := fun z P ↦ by
    rw [← Int.cast_smul_eq_zsmul R z P, ← Int.cast_smul_eq_zsmul R z (diffPoly R P)]
    exact diffPoly_smul R (z : R) P
  rw [Units.smul_def, hz]
  congr 1
  have hprod : ∏ r : Fin m, (Matrix.of fun r j : Fin m ↦
        (X (r, j) : MvPolynomial (Fin m × Fin m) R))ᵀ (σ r) r =
      ∏ r ∈ (List.finRange m).toFinset, (X (r, σ r) : MvPolynomial (Fin m × Fin m) R) := by
    have hfin : (List.finRange m).toFinset = Finset.univ := by
      ext r; simp
    rw [hfin]
    rfl
  rw [hprod]
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      diffPoly R (∏ r ∈ l.toFinset, (X (r, σ r) : MvPolynomial (Fin m × Fin m) R)) =
        diffList (l.map fun r ↦ (r, σ r)) := by
    intro l hl
    induction l with
    | nil => simp [diffPoly_one, diffList]
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      have ha : a ∉ t.toFinset := by simpa [List.mem_toFinset] using hl.1
      rw [List.toFinset_cons, Finset.prod_insert ha, diffPoly_mul, diffPoly_X, ih hl.2,
        List.map_cons, diffList_cons]
  exact hfold (List.finRange m) (List.nodup_finRange m)

private theorem omegaOp_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ)
    (P : MvPolynomial (Fin m × Fin m) R) :
    omegaOp S m (MvPolynomial.map φ P) = MvPolynomial.map φ (omegaOp R m P) := by
  unfold omegaOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, diffList_map_comm]

private theorem omegaOp_pow_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m k : ℕ)
    (P : MvPolynomial (Fin m × Fin m) R) :
    (omegaOp S m ^ k) (MvPolynomial.map φ P) = MvPolynomial.map φ ((omegaOp R m ^ k) P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, omegaOp_map]

private theorem eval_zero_omegaOp_pow_detMatPoly_ne_zero (K : Type*) [Field K] [CharZero K]
    (m δ : ℕ) :
    MvPolynomial.eval 0 ((omegaOp K m ^ δ) (detMatPoly K m ^ δ)) ≠ 0 := by
  rw [← diffPoly_detMatPoly K m, ← diffPoly_pow]
  let P : MvPolynomial (Fin m × Fin m) ℤ := detMatPoly ℤ m ^ δ
  have hmap : MvPolynomial.map (Int.castRingHom K) P = detMatPoly K m ^ δ := by
    dsimp only [P, detMatPoly]
    rw [map_pow]
    congr 1
    rw [RingHom.map_det]
    congr 1
    ext r j
    simp [RingHom.mapMatrix_apply]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval fun p : Fin m × Fin m ↦
      if p.1 = p.2 then (1 : ℤ) else 0) h0
    dsimp only [P, detMatPoly] at hev
    rw [map_zero, map_pow, RingHom.map_det] at hev
    have hmat : (MvPolynomial.eval fun p : Fin m × Fin m ↦
        if p.1 = p.2 then (1 : ℤ) else 0).mapMatrix
        (Matrix.of fun r j : Fin m ↦ (X (r, j) : MvPolynomial (Fin m × Fin m) ℤ)) = 1 := by
      ext r j; simp [RingHom.mapMatrix_apply, Matrix.one_apply]
    rw [hmat, Matrix.det_one, one_pow] at hev
    exact one_ne_zero hev
  rw [← hmap]
  exact eval_zero_diffPoly_map_int_ne_zero K P hP_ne

/-- Generic $m \times \iota$ matrix whose $(j, p)$-entry is `X (j, p)`. -/
private noncomputable def genericEntryMatrix (K : Type*) [CommRing K] (m : ℕ) (ι : Type*) :
    Matrix (Fin m) ι (MvPolynomial (Fin m × ι) K) :=
  Matrix.of fun j p ↦ X (j, p)

private noncomputable def linForm {K : Type*} [CommRing K] {m : ℕ} {ι : Type*}
    (r : Fin m) (p : ι) : MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin m × ι) K) :=
  ∑ j : Fin m, X (r, j) * C (X (j, p))

private theorem pderiv_linForm {K : Type*} [CommRing K] {m : ℕ} {ι : Type*}
    (r r' j : Fin m) (p : ι) :
    MvPolynomial.pderiv (r, j) (linForm (K := K) r' p) =
      if r = r' then C (X (j, p)) else 0 := by
  unfold linForm
  rw [map_sum]
  by_cases hr : r = r'
  · subst hr
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C,
        mul_zero, add_zero, one_mul]
    · intro k _ hne
      have hne' : (r, k) ≠ (r, j) := fun h ↦ hne (Prod.mk.inj h).2
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne', MvPolynomial.pderiv_C,
        zero_mul, mul_zero, add_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne' : (r', k) ≠ (r, j) := fun h ↦ hr (Prod.mk.inj h).1.symm
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hne', MvPolynomial.pderiv_C,
      zero_mul, mul_zero, add_zero]

private noncomputable def rowFactor {K : Type*} [CommRing K] {m δ : ℕ} {ι : Type*}
    (r : Fin m) (T : Finset (Fin δ)) (f : Fin δ → ι) :
    MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin m × ι) K) :=
  ∏ t ∈ T, linForm r (f t)

private theorem pderiv_rowFactor_of_ne {K : Type*} [CommRing K] {m δ : ℕ} {ι : Type*}
    {r r' : Fin m} (hne : r ≠ r') (j : Fin m) (T : Finset (Fin δ)) (f : Fin δ → ι) :
    MvPolynomial.pderiv (r, j) (rowFactor (K := K) r' T f) = 0 := by
  classical
  induction T using Finset.induction with
  | empty => simp [rowFactor]
  | insert t s ht ih =>
    unfold rowFactor at ih ⊢
    rw [Finset.prod_insert ht, MvPolynomial.pderiv_mul, pderiv_linForm, ite_eq_right hne, ih,
      mul_zero, zero_mul, add_zero]

private theorem pderiv_rowFactor_self {K : Type*} [CommRing K] {m δ : ℕ} {ι : Type*}
    (r j : Fin m) (T : Finset (Fin δ)) (f : Fin δ → ι) :
    MvPolynomial.pderiv (r, j) (rowFactor (K := K) r T f) =
      ∑ t ∈ T, C (X (j, f t)) * rowFactor r (T.erase t) f := by
  classical
  induction T using Finset.induction with
  | empty => simp [rowFactor]
  | insert t s ht ih =>
    unfold rowFactor at ih ⊢
    rw [Finset.prod_insert ht, MvPolynomial.pderiv_mul, pderiv_linForm, ite_eq_left rfl, ih,
      Finset.mul_sum, Finset.sum_insert ht, Finset.erase_insert ht]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hut : u ≠ t := fun h ↦ ht (h ▸ hu)
    rw [Finset.erase_insert_of_ne hut.symm, Finset.prod_insert (by simp [ht])]
    ring

private theorem diffList_mul_left_of_zero {R α : Type*} [CommRing R] [DecidableEq α]
    (l : List α) (g h : MvPolynomial α R)
    (hg : ∀ a ∈ l, MvPolynomial.pderiv a g = 0) :
    diffList l (g * h) = g * diffList l h := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : MvPolynomial.pderiv a g = 0 := hg a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, MvPolynomial.pderiv b g = 0 := fun b hb ↦ hg b (List.mem_cons_of_mem a hb)
    rw [diffList_cons, mul_apply_eq_comp, mul_apply_eq_comp]
    change MvPolynomial.pderiv a (diffList t (g * h)) = g * MvPolynomial.pderiv a (diffList t h)
    rw [ih ht, MvPolynomial.pderiv_mul, ha, zero_mul, zero_add]

private theorem pderiv_prod_of_forall_zero {R α β : Type*} [CommRing R]
    (a : α) (s : Finset β) (f : β → MvPolynomial α R)
    (hf : ∀ b ∈ s, MvPolynomial.pderiv a (f b) = 0) :
    MvPolynomial.pderiv a (∏ b ∈ s, f b) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b t hb ih =>
    rw [Finset.prod_insert hb, MvPolynomial.pderiv_mul, hf b (Finset.mem_insert_self b t),
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)), mul_zero, zero_mul, add_zero]

private theorem pderiv_diffList_rowProd_of_notMem {K : Type*} [CommRing K] {m δ : ℕ} {ι : Type*}
    {r : Fin m} {l : List (Fin m)} (hr : r ∉ l) (j : Fin m)
    (S_rows : Fin m → Finset (Fin δ)) (col : Fin m → Fin δ → ι)
    (σ : Equiv.Perm (Fin m)) :
    MvPolynomial.pderiv (r, j)
      (∏ r' ∈ l.toFinset, ∑ t ∈ S_rows r',
        C (X (σ r', col r' t)) * rowFactor (K := K) r' ((S_rows r').erase t) (col r')) = 0 := by
  refine pderiv_prod_of_forall_zero _ _ _ fun r' hr' ↦ ?_
  have hne : r ≠ r' := fun h ↦ hr (h ▸ (List.mem_toFinset.mp hr'))
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [MvPolynomial.pderiv_C_mul, pderiv_rowFactor_of_ne hne, mul_zero]

private theorem diffList_rows_prod {K : Type*} [CommRing K] {m δ : ℕ} {ι : Type*}
    (l : List (Fin m)) (hl : l.Nodup) (σ : Equiv.Perm (Fin m))
    (S_rows : Fin m → Finset (Fin δ)) (col : Fin m → Fin δ → ι) :
    diffList (l.map fun r ↦ (r, σ r))
      (∏ r ∈ l.toFinset, rowFactor (K := K) r (S_rows r) (col r)) =
      ∏ r ∈ l.toFinset, ∑ t ∈ S_rows r,
        C (X (σ r, col r t)) * rowFactor (K := K) r ((S_rows r).erase t) (col r) := by
  induction l with
  | nil => simp [diffList]
  | cons r t ih =>
    rw [List.nodup_cons] at hl
    have hr_fin : r ∉ t.toFinset := by simpa [List.mem_toFinset] using hl.1
    rw [List.map_cons, diffList_cons, mul_apply_eq_comp, List.toFinset_cons,
      Finset.prod_insert hr_fin, Finset.prod_insert hr_fin]
    change MvPolynomial.pderiv (r, σ r) (diffList (t.map fun r' ↦ (r', σ r'))
      (rowFactor (K := K) r (S_rows r) (col r) *
        ∏ r' ∈ t.toFinset, rowFactor (K := K) r' (S_rows r') (col r'))) = _
    have hzero_left : ∀ a ∈ t.map fun r' ↦ (r', σ r'),
        MvPolynomial.pderiv a (rowFactor (K := K) r (S_rows r) (col r)) = 0 := by
      intro a ha
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp ha
      have hne : r' ≠ r := fun h ↦ hl.1 (h ▸ hr')
      exact pderiv_rowFactor_of_ne hne _ _ _
    rw [diffList_mul_left_of_zero _ _ _ hzero_left, ih hl.2, MvPolynomial.pderiv_mul,
      pderiv_rowFactor_self, pderiv_diffList_rowProd_of_notMem hl.1, mul_zero, add_zero]

private noncomputable def rowProd {K : Type*} [CommRing K] {m δ : ℕ} {ι : Type*}
    (S_rows : Fin m → Finset (Fin δ)) (col : Fin m → Fin δ → ι) :
    MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin m × ι) K) :=
  ∏ r : Fin m, rowFactor r (S_rows r) (col r)

private theorem omegaOp_rowProd {K : Type*} [CommRing K] {m δ : ℕ} {ι : Type*}
    (S_rows : Fin m → Finset (Fin δ)) (col : Fin m → Fin δ → ι) :
    omegaOp (MvPolynomial (Fin m × ι) K) m (rowProd (K := K) S_rows col) =
      ∑ τ ∈ Fintype.piFinset S_rows,
        C ((genericEntryMatrix K m ι).pluckerMinor (fun r ↦ col r (τ r))) *
          rowProd (K := K) (fun r ↦ (S_rows r).erase (τ r)) col := by
  classical
  have hfin : (List.finRange m).toFinset = Finset.univ := by ext r; simp
  have hrow_eq : rowProd (K := K) S_rows col =
      ∏ r ∈ (List.finRange m).toFinset, rowFactor r (S_rows r) (col r) := by
    rw [hfin]; rfl
  unfold omegaOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      diffList ((List.finRange m).map fun r ↦ (r, σ r)) (rowProd (K := K) S_rows col) =
        ∑ τ ∈ Fintype.piFinset S_rows,
          (∏ r : Fin m, C (X (σ r, col r (τ r)))) *
            rowProd (K := K) (fun r ↦ (S_rows r).erase (τ r)) col := by
    intro σ
    rw [hrow_eq, diffList_rows_prod (List.finRange m) (List.nodup_finRange m), hfin,
      Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    rfl
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Matrix.pluckerMinor_def, Matrix.det_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, smul_mul_assoc, map_prod]
  rfl

private theorem omegaOp_pow_rowProd {K : Type*} [CommRing K] {m δ : ℕ}
    {ι : Type*} [DecidableEq ι] (k : ℕ)
    (S_rows : Fin m → Finset (Fin δ)) (hcard : ∀ r : Fin m, (S_rows r).card = k)
    (col : Fin m → Fin δ → ι) :
    ∃ s : MvPolynomial (Fin m → ι) K,
      s.IsHomogeneous k ∧
      (∀ μ ∈ s.support, ∀ p : ι,
        ∑ I ∈ μ.support, μ I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card =
          ∑ r : Fin m, ((S_rows r).filter fun t ↦ col r t = p).card) ∧
      (omegaOp (MvPolynomial (Fin m × ι) K) m ^ k) (rowProd (K := K) S_rows col) =
        C (aeval (genericEntryMatrix K m ι).pluckerMinor s) := by
  classical
  induction k generalizing S_rows with
  | zero =>
    refine ⟨1, isHomogeneous_one _ _, fun μ hμ p ↦ ?_, ?_⟩
    · have hμ0 : μ = 0 := by
        have h1 : (1 : MvPolynomial (Fin m → ι) K) = monomial 0 1 := by
          rw [← C_1, C_apply]
        rw [h1] at hμ
        exact Finset.mem_singleton.mp (support_monomial_subset hμ)
      subst hμ0
      simp only [Finsupp.support_zero, Finset.sum_empty]
      symm
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hemp : S_rows r = ∅ := Finset.card_eq_zero.mp (hcard r)
      simp [hemp]
    · have hprod1 : rowProd (K := K) S_rows col = 1 := by
        refine Finset.prod_eq_one fun r _ ↦ ?_
        have hemp : S_rows r = ∅ := Finset.card_eq_zero.mp (hcard r)
        simp [rowFactor, hemp]
      simp [hprod1]
  | succ k ih =>
    have hstep : ∀ τ : Fin m → Fin δ, τ ∈ Fintype.piFinset S_rows →
        ∃ sτ : MvPolynomial (Fin m → ι) K,
          sτ.IsHomogeneous k ∧
          (∀ μ ∈ sτ.support, ∀ p : ι,
            ∑ I ∈ μ.support, μ I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card =
              ∑ r : Fin m, (((S_rows r).erase (τ r)).filter fun t ↦ col r t = p).card) ∧
          (omegaOp (MvPolynomial (Fin m × ι) K) m ^ k)
              (rowProd (K := K) (fun r ↦ (S_rows r).erase (τ r)) col) =
            C (aeval (genericEntryMatrix K m ι).pluckerMinor sτ) := by
      intro τ hτ
      have hmem : ∀ r, τ r ∈ S_rows r := Fintype.mem_piFinset.mp hτ
      refine ih (fun r ↦ (S_rows r).erase (τ r)) fun r ↦ ?_
      rw [Finset.card_erase_of_mem (hmem r), hcard r, Nat.add_sub_cancel]
    choose sτ hsτ_hom hsτ_cnt hsτ_eq using hstep
    let Iτ (τ : Fin m → Fin δ) : Fin m → ι := fun r ↦ col r (τ r)
    let s : MvPolynomial (Fin m → ι) K :=
      ∑ τ ∈ (Fintype.piFinset S_rows).attach, X (Iτ τ.1) * sτ τ.1 τ.2
    refine ⟨s, ?_, ?_, ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun τ _ ↦ ?_
      have h1 := (isHomogeneous_X K (Iτ τ.1)).mul (hsτ_hom τ.1 τ.2)
      rwa [add_comm] at h1
    · intro μ hμ p
      have hmem_union : μ ∈ (Fintype.piFinset S_rows).attach.biUnion
          fun τ ↦ (X (Iτ τ.1) * sτ τ.1 τ.2).support := support_sum hμ
      obtain ⟨τ, -, hμτ⟩ := Finset.mem_biUnion.mp hmem_union
      have hX_eq : X (Iτ τ.1) * sτ τ.1 τ.2 =
          ∑ ν ∈ (sτ τ.1 τ.2).support,
            monomial (Finsupp.single (Iτ τ.1) 1 + ν) ((sτ τ.1 τ.2).coeff ν) := by
        conv_lhs => rw [(sτ τ.1 τ.2).as_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [X, monomial_mul_monomial, one_mul]
      rw [hX_eq] at hμτ
      obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.mp (support_sum hμτ)
      have hμ_eq : μ = Finsupp.single (Iτ τ.1) 1 + ν :=
        Finset.mem_singleton.mp (support_monomial_subset hμν)
      let μ' : (Fin m → ι) →₀ ℕ := Finsupp.single (Iτ τ.1) 1 + ν
      have hcnt_add :
          ∑ I ∈ μ'.support, μ' I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card =
          (Finset.univ.filter fun r : Fin m ↦ Iτ τ.1 r = p).card +
            ∑ I ∈ ν.support, ν I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card := by
        let w : (Fin m → ι) → ℕ := fun I ↦ (Finset.univ.filter fun r : Fin m ↦ I r = p).card
        let suppU := ({Iτ τ.1} : Finset (Fin m → ι)) ∪ ν.support
        have hsub1 : μ'.support ⊆ suppU :=
          Finsupp.support_add.trans (Finset.union_subset_union_left Finsupp.support_single_subset)
        have hsub2 : ν.support ⊆ suppU := Finset.subset_union_right
        rw [Finset.sum_subset hsub1 (fun I _ hI ↦ by
            rw [Finsupp.notMem_support_iff.mp hI, zero_mul]),
          Finset.sum_subset hsub2 (fun I _ hI ↦ by
            rw [Finsupp.notMem_support_iff.mp hI, zero_mul])]
        have hsplit : ∑ I ∈ suppU, μ' I * w I =
            ∑ I ∈ suppU, (Finsupp.single (Iτ τ.1) 1 : (Fin m → ι) →₀ ℕ) I * w I +
              ∑ I ∈ suppU, ν I * w I := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          change (Finsupp.single (Iτ τ.1) 1 + ν : (Fin m → ι) →₀ ℕ) I * w I = _
          rw [Finsupp.add_apply, add_mul]
        rw [hsplit]
        congr 1
        rw [Finset.sum_eq_single (Iτ τ.1)]
        · rw [Finsupp.single_eq_same, one_mul]
        · intro I _ hne; rw [Finsupp.single_apply, ite_eq_right hne.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_union_left _ (Finset.mem_singleton_self _)) h
      rw [hμ_eq]
      change ∑ I ∈ μ'.support, μ' I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card = _
      rw [hcnt_add, hsτ_cnt τ.1 τ.2 ν hν p]
      have hmem : ∀ r, τ.1 r ∈ S_rows r := Fintype.mem_piFinset.mp τ.2
      have hfilter_card :
          (Finset.univ.filter fun r : Fin m ↦ Iτ τ.1 r = p).card =
            ∑ r : Fin m, if col r (τ.1 r) = p then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hfilter_card, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsplit : (S_rows r).filter (fun t ↦ col r t = p) =
          (if col r (τ.1 r) = p then {τ.1 r} else ∅) ∪
            ((S_rows r).erase (τ.1 r)).filter (fun t ↦ col r t = p) := by
        ext t
        by_cases ht : t = τ.1 r
        · subst ht; split_ifs with h <;> simp [h, hmem r]
        · split_ifs with h <;> simp [ht]
      rw [hsplit, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp
    · rw [pow_succ, mul_apply_eq_comp, omegaOp_rowProd, map_sum]
      rw [map_sum, map_sum, ← Finset.sum_attach (Fintype.piFinset S_rows)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hC_smul : ∀ (a : MvPolynomial (Fin m × ι) K)
          (P : MvPolynomial (Fin m × Fin m) (MvPolynomial (Fin m × ι) K)),
          (omegaOp (MvPolynomial (Fin m × ι) K) m ^ k) (C a * P) =
            C a * (omegaOp (MvPolynomial (Fin m × ι) K) m ^ k) P := fun a P ↦ by
        rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      rw [hC_smul, hsτ_eq τ.1 τ.2, map_mul, aeval_X, map_mul]

/-- **Cayley $\Omega$-Process**: over a field $K$ of characteristic $0$ and a finite column index
type $\iota$, every polynomial $F \in K[a_{r,p}]_{r \in \mathrm{Fin}\,m,\, p \in \iota}$ satisfying
$F(G \cdot A) = (\det G)^\delta \cdot F(A)$ for all invertible $m \times m$ matrices $G$
($\det G \ne 0$) and all $m \times \iota$ matrices $A$ is represented on maximal Plücker minors by
a homogeneous polynomial $s$ of degree $\delta$ whose monomials preserve the column-multisets of
monomials in $\mathrm{supp}(F)$. -/
theorem exists_pluckerPoly_of_det_equivariant (K : Type*) [Field K] [CharZero K]
    {m : ℕ} {ι : Type*} [Finite ι] [DecidableEq ι] (δ : ℕ)
    (F : MvPolynomial (Fin m × ι) K)
    (hequiv : ∀ (G : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin m) ι K), G.det ≠ 0 →
      MvPolynomial.eval (fun rp ↦ (G * A) rp.1 rp.2) F =
        G.det ^ δ * MvPolynomial.eval (fun rp ↦ A rp.1 rp.2) F) :
    ∃ s : MvPolynomial (Fin m → ι) K,
      s.IsHomogeneous δ ∧
      (∀ A : Matrix (Fin m) ι K,
        MvPolynomial.eval A.pluckerMinor s = MvPolynomial.eval (fun rp ↦ A rp.1 rp.2) F) ∧
      (∀ μ ∈ s.support, ∃ e ∈ F.support, ∀ p : ι,
        ∑ I ∈ μ.support, μ I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card =
          ∑ r : Fin m, e (r, p)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let R := MvPolynomial (Fin m × ι) K
  let S := MvPolynomial (Fin m × Fin m) R
  -- Step 1: Row-homogeneity of degree `δ` in every row `r₀ : Fin m`.
  have hrow_deg : ∀ e ∈ F.support, ∀ r₀ : Fin m, ∑ p : ι, e (r₀, p) = δ := by
    intro e he r₀
    let G : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun r ↦ if r = r₀ then (2 : K) else 1
    have hdet : G.det = 2 := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single r₀]
      · simp
      · intro r _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hG_ne : G.det ≠ 0 := hdet ▸ two_ne_zero
    let act : R →ₐ[K] R := aeval fun rp ↦ (if rp.1 = r₀ then (2 : K) else 1) • X rp
    have hact_eq : act F = (2 : K) ^ δ • F := by
      apply MvPolynomial.funext
      intro a
      let A : Matrix (Fin m) ι K := Matrix.of fun r p ↦ a (r, p)
      have hLHS : MvPolynomial.eval a (act F) =
          MvPolynomial.eval (fun rp ↦ (G * A) rp.1 rp.2) F := by
        have hEq : (MvPolynomial.eval a).comp act.toRingHom =
            MvPolynomial.eval (fun rp ↦ (G * A) rp.1 rp.2) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, act]
            rw [aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_C]
          · intro rp
            dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, act]
            rw [eval_X, aeval_X, smul_eq_C_mul, map_mul, eval_C, eval_X]
            simp only [G, A, Matrix.diagonal_mul, Matrix.of_apply]
        exact RingHom.congr_fun hEq F
      have hRHS : MvPolynomial.eval a ((2 : K) ^ δ • F) =
          G.det ^ δ * MvPolynomial.eval (fun rp ↦ A rp.1 rp.2) F := by
        rw [smul_eq_C_mul, map_mul, eval_C, hdet]
        rfl
      rw [hLHS, hRHS, hequiv G A hG_ne]
    have hcoeff_act : (act F).coeff e = (2 : K) ^ (∑ p : ι, e (r₀, p)) * F.coeff e := by
      conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single e]
      · rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
        have hprod : ∏ rp ∈ e.support, act (X rp ^ e rp) =
            C ((2 : K) ^ (∑ p : ι, e (r₀, p))) * ∏ rp ∈ e.support, X rp ^ e rp := by
          have h1 : ∀ rp ∈ e.support, act (X rp ^ e rp) =
              C ((if rp.1 = r₀ then (2 : K) else 1) ^ e rp) * X rp ^ e rp := fun rp _ ↦ by
            rw [map_pow, aeval_X, smul_eq_C_mul, mul_pow, ← map_pow]
          rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← map_prod]
          congr 2
          rw [Finset.prod_subset (Finset.subset_univ e.support) (fun rp _ hrp ↦ by
            simp [Finsupp.notMem_support_iff.mp hrp])]
          rw [Fintype.prod_prod_type]
          rw [Finset.prod_eq_single r₀]
          · simp [Finset.prod_pow_eq_pow_sum]
          · intro r _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ r₀) h
        rw [hprod, MvPolynomial.algebraMap_eq]
        have hmul : C (F.coeff e) * (C ((2 : K) ^ ∑ p : ι, e (r₀, p)) *
            ∏ rp ∈ e.support, X rp ^ e rp) =
            monomial e ((2 : K) ^ (∑ p : ι, e (r₀, p)) * F.coeff e) := by
          rw [monomial_eq, Finsupp.prod, ← mul_assoc, ← map_mul, mul_comm (F.coeff e)]
        rw [hmul, coeff_monomial, ite_eq_left rfl]
      · intro f _ hne
        rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
        have h1 : ∀ rp ∈ f.support, act (X rp ^ f rp) =
            C ((if rp.1 = r₀ then (2 : K) else 1) ^ f rp) * X rp ^ f rp := fun rp _ ↦ by
          rw [map_pow, aeval_X, smul_eq_C_mul, mul_pow, ← map_pow]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← map_prod,
          ← mul_assoc, ← map_mul]
        have hmul : C (F.coeff f * ∏ x ∈ f.support, (if x.1 = r₀ then (2 : K) else 1) ^ f x) *
            ∏ x ∈ f.support, X x ^ f x =
            monomial f (F.coeff f * ∏ x ∈ f.support, (if x.1 = r₀ then (2 : K) else 1) ^ f x) := by
          rw [monomial_eq, Finsupp.prod]
        rw [hmul, coeff_monomial, ite_eq_right hne]
      · intro h; exact absurd he h
    have hcoeff_eq := congrArg (fun P : R ↦ P.coeff e) hact_eq
    rw [hcoeff_act, coeff_smul, smul_eq_mul] at hcoeff_eq
    have hpow_eq : (2 : K) ^ (∑ p : ι, e (r₀, p)) = (2 : K) ^ δ :=
      mul_right_cancel₀ (mem_support_iff.mp he) hcoeff_eq
    have hnat : ((2 ^ (∑ p : ι, e (r₀, p)) : ℕ) : K) = ((2 ^ δ : ℕ) : K) := by
      simpa using hpow_eq
    exact Nat.pow_right_injective (by omega : 1 < 2) (Nat.cast_injective hnat)
  -- Step 2: Polynomial identity `F_GA = detMatPoly R m ^ δ * C F` in `S`.
  let F_GA : S := aeval (fun rp : Fin m × ι ↦ linForm (K := K) rp.1 rp.2) F
  have hpoly_id : F_GA = detMatPoly R m ^ δ * C F := by
    let eTot : S ≃ₐ[K] MvPolynomial ((Fin m × Fin m) ⊕ (Fin m × ι)) K :=
      (sumAlgEquiv K (Fin m × Fin m) (Fin m × ι)).symm
    have hprod0 : eTot (detMatPoly R m * (F_GA - detMatPoly R m ^ δ * C F)) = 0 := by
      apply MvPolynomial.funext
      intro v
      let G : Matrix (Fin m) (Fin m) K := Matrix.of fun r j ↦ v (Sum.inl (r, j))
      let A : Matrix (Fin m) ι K := Matrix.of fun j p ↦ v (Sum.inr (j, p))
      let evA : R →+* K := MvPolynomial.eval fun rp ↦ A rp.1 rp.2
      let evG : S →+* K := MvPolynomial.eval₂Hom evA fun rj ↦ G rj.1 rj.2
      have hev_comp : ∀ P : S, MvPolynomial.eval v (eTot P) = evG P := by
        intro P
        let φ₁ : S →+* K := (MvPolynomial.eval v).comp eTot.toRingHom
        have hEq : φ₁ = evG := by
          apply MvPolynomial.ringHom_ext
          · have hC : φ₁.comp C = evG.comp C := by
              apply MvPolynomial.ringHom_ext
              · intro c
                change MvPolynomial.eval v (eTot (C (C c))) = evG (C (C c))
                dsimp only [evG, evA]
                rw [MvPolynomial.eval₂Hom_C, eval_C]
                have hCC : (C (C c) : S) = algebraMap K S c := rfl
                rw [hCC, AlgEquiv.commutes, MvPolynomial.algebraMap_eq, eval_C]
              · intro rp
                change MvPolynomial.eval v (eTot (C (X rp))) = evG (C (X rp))
                dsimp only [evG, evA]
                rw [MvPolynomial.eval₂Hom_C, eval_X]
                have hCX : eTot (C (X rp)) = X (Sum.inr rp) :=
                  MvPolynomial.sumAlgEquiv_symm_C_X K (Fin m × Fin m) (Fin m × ι) rp
                rw [hCX, eval_X]
                rfl
            exact fun r ↦ RingHom.congr_fun hC r
          · intro rj
            change MvPolynomial.eval v (eTot (X rj)) = evG (X rj)
            dsimp only [evG]
            rw [MvPolynomial.eval₂Hom_X']
            have hX : eTot (X rj) = X (Sum.inl rj) :=
              MvPolynomial.sumAlgEquiv_symm_X K (Fin m × Fin m) (Fin m × ι) rj
            rw [hX, eval_X]
            rfl
        exact RingHom.congr_fun hEq P
      rw [hev_comp, map_mul, map_sub, map_mul, map_pow, map_zero]
      have hdet_ev : evG (detMatPoly R m) = G.det := by
        dsimp only [detMatPoly]
        rw [RingHom.map_det]
        congr 1; ext r j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, evG]
        rw [MvPolynomial.eval₂Hom_X']
      have hCF_ev : evG (C F) = MvPolynomial.eval (fun rp ↦ A rp.1 rp.2) F := by
        dsimp only [evG, evA]
        rw [MvPolynomial.eval₂Hom_C]
      have hFGA_ev : evG F_GA = MvPolynomial.eval (fun rp ↦ (G * A) rp.1 rp.2) F := by
        have hEq : evG.comp (aeval (fun rp : Fin m × ι ↦ linForm (K := K) rp.1 rp.2)).toRingHom =
            MvPolynomial.eval (fun rp ↦ (G * A) rp.1 rp.2) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            rw [aeval_C, eval_C]
            change evG (C (C c)) = c
            dsimp only [evG, evA]
            rw [MvPolynomial.eval₂Hom_C, eval_C]
          · intro rp
            dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            rw [aeval_X, eval_X, Matrix.mul_apply]
            dsimp only [linForm, evG, evA]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', eval_X, mul_comm]
        exact RingHom.congr_fun hEq F
      rw [hdet_ev, hCF_ev, hFGA_ev]
      by_cases hG0 : G.det = 0
      · rw [hG0, zero_mul]
      · rw [hequiv G A hG0, sub_self, mul_zero]
    have hmul0 : detMatPoly R m * (F_GA - detMatPoly R m ^ δ * C F) = 0 :=
      eTot.injective (hprod0.trans (map_zero eTot).symm)
    have hdet_ne : detMatPoly R m ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval fun p : Fin m × Fin m ↦
        if p.1 = p.2 then (1 : R) else 0) h0
      dsimp only [detMatPoly] at h1
      rw [map_zero, RingHom.map_det] at h1
      have hmat : (MvPolynomial.eval fun p : Fin m × Fin m ↦
          if p.1 = p.2 then (1 : R) else 0).mapMatrix
          (Matrix.of fun r j : Fin m ↦ (X (r, j) : S)) = 1 := by
        ext r j; simp [RingHom.mapMatrix_apply, Matrix.one_apply]
      rw [hmat, Matrix.det_one] at h1
      exact one_ne_zero h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hdet_ne)
  -- Step 3: For each `e ∈ F.support`, express the `F_GA` monomial as a `rowProd` and apply `Ω^δ`.
  have hex_mon : ∀ e ∈ F.support,
      ∃ s_e : MvPolynomial (Fin m → ι) K,
        s_e.IsHomogeneous δ ∧
        (∀ μ ∈ s_e.support, ∀ p : ι,
          ∑ I ∈ μ.support, μ I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card =
            ∑ r : Fin m, e (r, p)) ∧
        (omegaOp R m ^ δ) (∏ rp ∈ e.support, linForm (K := K) rp.1 rp.2 ^ e rp) =
          C (aeval (genericEntryMatrix K m ι).pluckerMinor s_e) := by
    intro e he
    have hrow_equiv : ∀ r : Fin m, Fin δ ≃ Σ p : ι, Fin (e (r, p)) := fun r ↦
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_sigma]
        simpa [Fintype.card_fin] using (hrow_deg e he r).symm)
    let col : Fin m → Fin δ → ι := fun r t ↦ (hrow_equiv r t).1
    have hcol_card : ∀ (r : Fin m) (p : ι),
        (Finset.univ.filter fun t : Fin δ ↦ col r t = p).card = e (r, p) := by
      intro r p
      have hbij : (Finset.univ.filter fun t : Fin δ ↦ col r t = p).card =
          (Finset.univ : Finset (Fin (e (r, p)))).card := by
        refine Finset.card_bij (fun t ht ↦
          Fin.cast (congrArg (fun x ↦ e (r, x)) (Finset.mem_filter.mp ht).2)
            (hrow_equiv r t).2) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ heq
          apply (hrow_equiv r).injective
          have hp1 : (hrow_equiv r t₁).1 = p := (Finset.mem_filter.mp ht₁).2
          have hp2 : (hrow_equiv r t₂).1 = p := (Finset.mem_filter.mp ht₂).2
          apply Sigma.ext (hp1.trans hp2.symm)
          have hval : (hrow_equiv r t₁).2.1 = (hrow_equiv r t₂).2.1 := by
            simpa using congrArg Fin.val heq
          exact (Fin.heq_ext_iff (congrArg (fun x ↦ e (r, x)) (hp1.trans hp2.symm))).mpr hval
        · intro k _
          let t := (hrow_equiv r).symm ⟨p, k⟩
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩, ?_⟩
          · dsimp only [col, t]; rw [(hrow_equiv r).apply_symm_apply]
          · apply Fin.ext
            have h1 := (hrow_equiv r).apply_symm_apply ⟨p, k⟩
            have h2 : (hrow_equiv r t).2.1 = k.1 :=
              congrArg (fun x : Σ p : ι, Fin (e (r, p)) ↦ x.2.1) h1
            simpa using h2
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hprod_eq : ∏ rp ∈ e.support, linForm (K := K) rp.1 rp.2 ^ e rp =
        rowProd (K := K) (fun _ ↦ Finset.univ) col := by
      rw [Finset.prod_subset (Finset.subset_univ e.support) (fun rp _ hrp ↦ by
        simp [Finsupp.notMem_support_iff.mp hrp]), Fintype.prod_prod_type]
      unfold rowProd rowFactor
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← Finset.prod_fiberwise_of_maps_to (g := col r) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hconst : ∏ t ∈ Finset.univ.filter (fun t ↦ col r t = p), linForm (K := K) r (col r t) =
          ∏ _ ∈ Finset.univ.filter (fun t ↦ col r t = p), linForm (K := K) r p :=
        Finset.prod_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
      rw [hconst, Finset.prod_const, hcol_card r p]
    obtain ⟨s_e, hs_hom, hs_cnt, hs_eq⟩ := omegaOp_pow_rowProd (K := K) δ
      (fun _ ↦ Finset.univ) (fun _ ↦ by simp) col
    refine ⟨s_e, hs_hom, fun μ hμ p ↦ ?_, ?_⟩
    · rw [hs_cnt μ hμ p]
      exact Finset.sum_congr rfl fun r _ ↦ hcol_card r p
    · rw [hprod_eq, hs_eq]
  choose s_e hs_hom hs_cnt hs_eq using hex_mon
  -- Step 4: Apply `eval 0 ∘ omegaOp^δ` to `F_GA = detMatPoly^δ * C F` and divide by `c₀ ≠ 0`.
  let c₀ : K := MvPolynomial.eval 0 ((omegaOp K m ^ δ) (detMatPoly K m ^ δ))
  have hc₀_ne : c₀ ≠ 0 := eval_zero_omegaOp_pow_detMatPoly_ne_zero K m δ
  let s : MvPolynomial (Fin m → ι) K :=
    C c₀⁻¹ * ∑ e ∈ F.support.attach, C (F.coeff e.1) * s_e e.1 e.2
  have hs_hom_final : s.IsHomogeneous δ := by
    have hsum : (∑ e ∈ F.support.attach, C (F.coeff e.1) * s_e e.1 e.2).IsHomogeneous δ :=
      IsHomogeneous.sum _ _ _ fun e _ ↦ by
        simpa using (isHomogeneous_C _ (F.coeff e.1)).mul (hs_hom e.1 e.2)
    simpa using (isHomogeneous_C _ c₀⁻¹).mul hsum
  have hs_cnt_final : ∀ μ ∈ s.support, ∃ e ∈ F.support, ∀ p : ι,
      ∑ I ∈ μ.support, μ I * (Finset.univ.filter fun r : Fin m ↦ I r = p).card =
        ∑ r : Fin m, e (r, p) := by
    intro μ hμ
    have h1 : μ ∈ (∑ e ∈ F.support.attach, C (F.coeff e.1) * s_e e.1 e.2).support := by
      have hsm : s = c₀⁻¹ • ∑ e ∈ F.support.attach, C (F.coeff e.1) * s_e e.1 e.2 := by
        simp [s, smul_eq_C_mul]
      rw [hsm] at hμ
      exact MvPolynomial.support_smul hμ
    obtain ⟨e, -, heμ⟩ := Finset.mem_biUnion.mp (support_sum h1)
    have h2 : μ ∈ (s_e e.1 e.2).support := by
      rw [← smul_eq_C_mul] at heμ
      exact MvPolynomial.support_smul heμ
    exact ⟨e.1, e.2, hs_cnt e.1 e.2 μ h2⟩
  have hF_repr : aeval (genericEntryMatrix K m ι).pluckerMinor s = F := by
    have hRHS : MvPolynomial.eval 0 ((omegaOp R m ^ δ) (detMatPoly R m ^ δ * C F)) =
        C c₀ * F := by
      have hcomm : detMatPoly R m ^ δ * C F = F • detMatPoly R m ^ δ := by
        rw [smul_eq_C_mul, mul_comm]
      rw [hcomm, map_smul, smul_eq_C_mul, map_mul, eval_C]
      have hmap_det : detMatPoly R m ^ δ = MvPolynomial.map C (detMatPoly K m ^ δ) := by
        dsimp only [detMatPoly]
        rw [map_pow]
        congr 1
        rw [RingHom.map_det]
        congr 1; ext r j; simp [RingHom.mapMatrix_apply]
      rw [hmap_det, omegaOp_pow_map, mul_comm]
      congr 1
      have hev_map : ∀ P : MvPolynomial (Fin m × Fin m) K,
          MvPolynomial.eval (0 : Fin m × Fin m → R) (MvPolynomial.map (C : K →+* R) P) =
            C (MvPolynomial.eval 0 P) := fun P ↦ by
        have hEq : (MvPolynomial.eval (0 : Fin m × Fin m → R)).comp
            (MvPolynomial.map (C : K →+* R)) = (C : K →+* R).comp (MvPolynomial.eval 0) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro rj; simp
        exact RingHom.congr_fun hEq P
      exact hev_map _
    have hLHS : MvPolynomial.eval 0 ((omegaOp R m ^ δ) F_GA) =
        aeval (genericEntryMatrix K m ι).pluckerMinor
          (∑ e ∈ F.support.attach, C (F.coeff e.1) * s_e e.1 e.2) := by
      have hFGA_sum : F_GA = ∑ e ∈ F.support.attach,
          C (C (F.coeff e.1)) * ∏ rp ∈ e.1.support, linForm (K := K) rp.1 rp.2 ^ e.1 rp := by
        dsimp only [F_GA]
        conv_lhs => rw [F.as_sum, map_sum, ← Finset.sum_attach F.support]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun rp _ ↦ by rw [map_pow, aeval_X]
      rw [hFGA_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, hs_eq e.1 e.2, ← map_mul, eval_C,
        map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    have heq := congrArg (fun P : S ↦ MvPolynomial.eval 0 ((omegaOp R m ^ δ) P)) hpoly_id
    rw [hLHS, hRHS] at heq
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq, heq, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc₀_ne, map_one, one_mul]
  refine ⟨s, hs_hom_final, fun A ↦ ?_, hs_cnt_final⟩
  have hcomp : MvPolynomial.eval A.pluckerMinor s =
      MvPolynomial.eval (fun rp ↦ A rp.1 rp.2)
        (aeval (genericEntryMatrix K m ι).pluckerMinor s) := by
    have hEq : (MvPolynomial.eval (fun rp ↦ A rp.1 rp.2)).comp
        (aeval (genericEntryMatrix K m ι).pluckerMinor).toRingHom =
        MvPolynomial.eval A.pluckerMinor := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro I
        dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [aeval_X, eval_X, Matrix.pluckerMinor_def, Matrix.pluckerMinor_def, RingHom.map_det]
        congr 1
        ext j k
        simp [genericEntryMatrix, RingHom.mapMatrix_apply]
    exact (RingHom.congr_fun hEq s).symm
  rw [hcomp, hF_repr]

/-- Under standard Lean axioms, nontrivial base-case witness over `ℚ` (`m = 1`, `ι = Fin 2`, `δ =
1`): the coordinate
polynomial `F = X (0, 0)` on `1 × 2` rational matrices satisfies
`F (G * A) = (det G) ^ 1 * F A` for all `G` and `A`, and `exists_pluckerPoly_of_det_equivariant`
produces a nonzero homogeneous degree-`1` Plücker polynomial recovering `A 0 0` on maximal
`1 × 1` minors while preserving column multisets. -/
theorem exists_pluckerPoly_det_equivariant_rat_witness :
    ∃ s : MvPolynomial (Fin 1 → Fin 2) ℚ,
      s ≠ 0 ∧
      s.IsHomogeneous 1 ∧
      (∀ A : Matrix (Fin 1) (Fin 2) ℚ, MvPolynomial.eval A.pluckerMinor s = A 0 0) ∧
      (∀ μ ∈ s.support, ∀ p : Fin 2,
        ∑ I ∈ μ.support, μ I * (Finset.univ.filter fun r : Fin 1 ↦ I r = p).card =
          if p = 0 then 1 else 0) := by
  let F : MvPolynomial (Fin 1 × Fin 2) ℚ := X ((0 : Fin 1), (0 : Fin 2))
  have hequiv : ∀ (G : Matrix (Fin 1) (Fin 1) ℚ) (A : Matrix (Fin 1) (Fin 2) ℚ), G.det ≠ 0 →
      MvPolynomial.eval (fun rp ↦ (G * A) rp.1 rp.2) F =
        G.det ^ 1 * MvPolynomial.eval (fun rp ↦ A rp.1 rp.2) F := by
    intro G A _
    simp [F, Matrix.mul_apply]
  obtain ⟨s, hs_hom, hs_eval, hs_cnt⟩ := exists_pluckerPoly_of_det_equivariant ℚ 1 F hequiv
  have hs_ne : s ≠ 0 := by
    intro h0
    let A₀ : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    have h1 := hs_eval A₀
    rw [h0, map_zero] at h1
    simp [F, A₀] at h1
  refine ⟨s, hs_ne, hs_hom, fun A ↦ by simpa [F] using hs_eval A, fun μ hμ p ↦ ?_⟩
  obtain ⟨e, he, hcnt⟩ := hs_cnt μ hμ
  have he_eq : e = Finsupp.single ((0 : Fin 1), (0 : Fin 2)) 1 := by
    have hsupp : F.support = {Finsupp.single ((0 : Fin 1), (0 : Fin 2)) 1} := by
      simp [F, X, support_monomial]
    rw [hsupp, Finset.mem_singleton] at he
    exact he
  rw [hcnt p, he_eq]
  by_cases hp : p = 0 <;> simp [hp, Finsupp.single_apply]

end OmegaProcess

end AlgebraicGeometry
