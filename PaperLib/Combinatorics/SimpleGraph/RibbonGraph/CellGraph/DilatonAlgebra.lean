module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentRecursion

/-!
# Algebraic Dilaton Commutators and Merging Compatibility for `catalanRecPoly`

This module develops the core algebraic machinery for the multivariate Dilaton equation of the
recursive higher-genus Catalan Laurent polynomials (`catalanRecPoly`): the derivative Dilaton
operator `dilatonDerivOp`, the reduction of the Dilaton identity to its $t_0$-derivative
(`dilaton_eq_of_deriv_eq`), the commutator identities for `quadPrefactor` and `mergeLaurentOp`,
and the specialization-at-one compatibility lemmas for `quadPrefactor`, `mergeLaurentOp`, and
general `Finsupp.mapDomain` algebra homomorphisms, under standard Lean axioms.

## Main definitions

* `PaperLib.CellGraph.eulerDerivCoeff`, `PaperLib.CellGraph.dilatonDerivOp`: commutator coefficient
  and derivative Dilaton operator on $\mathbb{Q}[t_0^{\pm 1}, \dots, t_m^{\pm 1}]$.

## Main results

* `PaperLib.CellGraph.laurentDeriv_zero_dilatonRHS`, `PaperLib.CellGraph.dilaton_eq_of_deriv_eq`:
  reduction of the multivariate Dilaton equation to its $t_0$-derivative.
* `PaperLib.CellGraph.quadPrefactor_dilaton_id`,
  `PaperLib.CellGraph.dilatonDerivOp_quadPrefactor_mul`: Dilaton commutator for `quadPrefactor`.
* `PaperLib.CellGraph.mul_t0_sq_sub_var_sq_eq_zero`, `PaperLib.CellGraph.mul_mergeLaurentOp_factor`,
  `PaperLib.CellGraph.laurentEulerDeriv_spectator_mergeLaurentOp`,
  `PaperLib.CellGraph.mergeLaurentOp_dilaton_comm`,
  `PaperLib.CellGraph.dilatonDerivOp_mergeLaurentOp`: Dilaton commutators for `mergeLaurentOp`.
* `PaperLib.CellGraph.laurentEvalVar_last_mapDomain_cast`,
  `PaperLib.CellGraph.laurentEvalVar_last_mapDomain_last`,
  `PaperLib.CellGraph.laurentEvalVar_last_quadPrefactor`,
  `PaperLib.CellGraph.laurentEvalVar_last_mergeLaurentOp_castSucc`: last-variable specialization
  compatibility lemmas.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315.
-/

public section

open Finset

namespace PaperLib.CellGraph

/-! ### 1. Basic Algebraic, Commutation, and Parity Helpers -/

private lemma isOddOrConstInVar_neg {n : ℕ} {i : Fin n} {F : LaurentPoly n}
    (hF : IsOddOrConstInVar i F) : IsOddOrConstInVar i (-F) := by
  simpa using isOddOrConstInVar_smul (-1 : ℚ) hF

private lemma isOddOrConstInVar_sub {n : ℕ} {i : Fin n} {F G : LaurentPoly n}
    (hF : IsOddOrConstInVar i F) (hG : IsOddOrConstInVar i G) : IsOddOrConstInVar i (F - G) := by
  rw [sub_eq_add_neg]; exact isOddOrConstInVar_add hF (isOddOrConstInVar_neg hG)

private lemma isUnit_laurentVar {n : ℕ} (i : Fin n) : IsUnit (laurentVar i) :=
  isUnit_iff_exists_inv.mpr ⟨laurentInvVar i, laurentVar_mul_laurentInvVar i⟩

private lemma eq_of_qsmul_eq {R : Type*} [AddCommGroup R] [Module ℚ R] {c : ℚ} (hc : c ≠ 0)
    {A B : R} (h : c • A = c • B) : A = B := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (fun x : R ↦ c⁻¹ • x) h

private lemma nat_qsmul_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : R) :
    (k : ℚ) • x = (k : R) * x := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

private lemma qsmul_two_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (2 : ℚ) • x = 2 * x :=
  nat_qsmul_eq_mul 2 x

private lemma qsmul_four_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (4 : ℚ) • x = 4 * x :=
  nat_qsmul_eq_mul 4 x

private lemma qsmul_eight_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (8 : ℚ) • x = 8 * x :=
  nat_qsmul_eq_mul 8 x

private lemma laurentDeriv_pow {n : ℕ} (i : Fin n) (F : LaurentPoly n) (k : ℕ) :
    laurentDeriv i (F ^ k) = (k : ℚ) • (F ^ (k - 1) * laurentDeriv i F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, laurentDeriv_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [pow_succ, add_mul, smul_mul_assoc, mul_right_comm (F ^ k) (laurentDeriv i F) F]

private lemma laurentEulerDeriv_one {n : ℕ} (i : Fin n) :
    laurentEulerDeriv i (1 : LaurentPoly n) = 0 := by
  rw [laurentEulerDeriv_apply, laurentDeriv_one, mul_zero, smul_zero]

private lemma laurentEulerDeriv_natCast {n : ℕ} (i : Fin n) (k : ℕ) :
    laurentEulerDeriv i (k : LaurentPoly n) = 0 := by
  rw [show (k : LaurentPoly n) = (k : ℚ) • 1 by rw [nat_qsmul_eq_mul, mul_one], map_smul,
    laurentEulerDeriv_one, smul_zero]

private lemma laurentDeriv_natCast {n : ℕ} (i : Fin n) (k : ℕ) :
    laurentDeriv i (k : LaurentPoly n) = 0 := by
  rw [show (k : LaurentPoly n) = (k : ℚ) • 1 by rw [nat_qsmul_eq_mul, mul_one], map_smul,
    laurentDeriv_one, smul_zero]

private lemma laurentEulerDeriv_pow {n : ℕ} (i : Fin n) (F : LaurentPoly n) (k : ℕ) :
    laurentEulerDeriv i (F ^ k) = (k : ℚ) • (F ^ (k - 1) * laurentEulerDeriv i F) := by
  induction k with
  | zero => simp [laurentEulerDeriv_one]
  | succ k ih =>
    rw [pow_succ, laurentEulerDeriv_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      rw [pow_succ, add_mul, smul_mul_assoc, mul_right_comm (F ^ k) (laurentEulerDeriv i F) F]

private lemma laurentEulerDeriv_laurentVar {n : ℕ} (i j : Fin n) :
    laurentEulerDeriv i (laurentVar j) =
      if i = j then (1 / 4 : ℚ) • (laurentVar i ^ 3 - laurentInvVar i) else 0 := by
  rw [laurentEulerDeriv_apply, laurentDeriv_laurentVar]; split_ifs <;> simp

private lemma laurentEulerDeriv_laurentInvVar {n : ℕ} (i j : Fin n) :
    laurentEulerDeriv i (laurentInvVar j) =
      if i = j then (1 / 4 : ℚ) • (laurentInvVar i ^ 3 - laurentVar i) else 0 := by
  rw [laurentEulerDeriv_apply, laurentDeriv_laurentInvVar]
  split_ifs with hij
  · subst hij; congr 1
    linear_combination -(laurentVar i ^ 2 * laurentInvVar i + laurentVar i) *
      laurentVar_mul_laurentInvVar i
  · simp

private lemma laurentEulerDeriv_laurentVar_sq_same {n : ℕ} (i : Fin n) :
    laurentEulerDeriv i (laurentVar i ^ 2) = (1 / 2 : ℚ) • (laurentVar i ^ 4 - 1) := by
  rw [laurentEulerDeriv_pow, laurentEulerDeriv_laurentVar,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_smul_comm, smul_smul]
  congr 1; · norm_num
  · linear_combination -laurentVar_mul_laurentInvVar i

private lemma laurentEulerDeriv_laurentInvVar_sq_same {n : ℕ} (i : Fin n) :
    laurentEulerDeriv i (laurentInvVar i ^ 2) = (1 / 2 : ℚ) • (laurentInvVar i ^ 4 - 1) := by
  rw [laurentEulerDeriv_pow, laurentEulerDeriv_laurentInvVar,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_smul_comm, smul_smul]
  congr 1; · norm_num
  · linear_combination -laurentVar_mul_laurentInvVar i

private lemma laurentEvalVar_last_comm_zero {m : ℕ} (c d : ℚˣ) (F : LaurentPoly (m + 2)) :
    laurentEvalVar 0 d (laurentEvalVar (Fin.last (m + 1)) c F) =
      laurentEvalVar (Fin.last m) c (laurentEvalVar 0 d F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e a =>
    simp only [laurentEvalVar_single, Finsupp.comapDomain_apply, Fin.succAbove_zero,
      Fin.succAbove_last, Fin.castSucc_zero, Fin.succ_last]
    congr 1
    · ext j; simp [Finsupp.comapDomain_apply, Fin.castSucc_succ]
    · ring

/-- Partial differentiation commutes with evaluation at a disjoint coordinate. -/
theorem laurentDeriv_laurentEvalVar_succAbove {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ)
    (j : Fin n) (F : LaurentPoly (n + 1)) :
    laurentDeriv j (laurentEvalVar i c F) =
      laurentEvalVar i c (laurentDeriv (i.succAbove j) F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e a =>
    simp only [laurentEvalVar_single, laurentDeriv_single, Finsupp.comapDomain_apply,
      Finsupp.sub_apply, Finsupp.single_eq_of_ne (Fin.succAbove_ne i j).symm, sub_zero]
    congr 1
    · ext k; simp only [Finsupp.sub_apply, Finsupp.comapDomain_apply, Finsupp.single_apply]
      by_cases hk : k = j <;> simp [hk]
    · ring

/-- Euler derivation commutes with evaluation at a disjoint coordinate. -/
theorem laurentEvalVar_laurentEulerDeriv_succAbove {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ)
    (j : Fin n) (F : LaurentPoly (n + 1)) :
    laurentEvalVar i c (laurentEulerDeriv (i.succAbove j) F) =
      laurentEulerDeriv j (laurentEvalVar i c F) := by
  simp only [laurentEulerDeriv_apply, map_smul, map_mul, map_sub, map_pow,
    laurentEvalVar_laurentVar_succAbove, laurentEvalVar_laurentInvVar_succAbove,
    laurentDeriv_laurentEvalVar_succAbove]

private lemma laurentEvalVar_negOne_laurentEulerDeriv_zero {m : ℕ} (F : LaurentPoly (m + 1)) :
    laurentEvalVar 0 (-1) (laurentEulerDeriv 0 F) = 0 := by
  rw [laurentEulerDeriv_apply]
  simp only [map_smul, map_mul, map_sub, map_pow, laurentEvalVar_laurentVar_self,
    laurentEvalVar_laurentInvVar_self]
  rw [show ((-1 : ℚˣ) : ℚ) = -1 from rfl, show (((-1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = -1 by decide,
    map_neg, map_one, show (-1 : LaurentPoly m) ^ 3 - -1 = 0 by ring, zero_mul, smul_zero]

/-- Evaluation at a disjoint coordinate preserves odd-or-constant parity. -/
theorem isOddOrConstInVar_laurentEvalVar_succAbove {n : ℕ} (i : Fin (n + 1)) (c : ℚˣ)
    (j : Fin n) {F : LaurentPoly (n + 1)} (hF : IsOddOrConstInVar (i.succAbove j) F) :
    IsOddOrConstInVar j (laurentEvalVar i c F) := by
  rw [laurentPoly_eq_sum_single F, Finsupp.sum, map_sum]
  refine isOddOrConstInVar_sum _ _ fun e he ↦ ?_
  rw [laurentEvalVar_single, isOddOrConstInVar_iff]; intro a ha
  by_cases hc : F.coeff e * ((c ^ e i : ℚˣ) : ℚ) = 0
  · rw [AddMonoidAlgebra.coeff_single, hc, Finsupp.single_zero, Finsupp.support_zero] at ha
    exact absurd ha (Finset.notMem_empty a)
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc, Finset.mem_singleton] at ha
    subst ha; simpa [Finsupp.comapDomain_apply] using (isOddOrConstInVar_iff _ _).mp hF e he

private lemma isOddOrConstInVar_zero_laurentEulerDeriv {m : ℕ} (k : Fin (m + 1))
    {F : LaurentPoly (m + 1)} (hF : IsOddOrConstInVar 0 F) :
    IsOddOrConstInVar 0 (laurentEulerDeriv k F) := by
  have hpow3 : ∀ q : Fin (m + 1), laurentVar q ^ 3 =
      AddMonoidAlgebra.single (Finsupp.single q 3) 1 := fun q ↦ by
    rw [pow_succ, laurentVar_sq_eq, laurentVar_eq_single, AddMonoidAlgebra.single_mul_single,
      ← Finsupp.single_add, mul_one]; rfl
  have hmul : ∀ (q : Fin (m + 1)) (s : ℤ) (G : LaurentPoly (m + 1)),
      (∀ b ∈ G.coeff.support,
        (Finsupp.single q s 0 + b 0 = 0 ∨ Odd (Finsupp.single q s 0 + b 0))) →
      IsOddOrConstInVar (0 : Fin (m + 1))
        (AddMonoidAlgebra.single (Finsupp.single q s) (1 : ℚ) * G) := fun q s G hG ↦ by
    classical
    rw [isOddOrConstInVar_iff]
    open Pointwise in
    intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at ha
    subst ha; exact hG b hb
  rw [laurentEulerDeriv_apply, sub_mul, hpow3, laurentInvVar_eq_single]
  refine isOddOrConstInVar_smul _ (isOddOrConstInVar_sub ?_ ?_)
  · cases k using Fin.cases with
    | zero =>
      exact hmul 0 3 _ fun b hb ↦ Or.inr (by
        have h3 : Odd (3 : ℤ) := ⟨1, rfl⟩
        simpa using h3.add_even ((isEvenInVar_iff 0 _).mp (isEvenInVar_laurentDeriv hF) b hb))
    | succ j =>
      exact hmul j.succ 3 _ fun b hb ↦ by
        simpa [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm] using
          (isOddOrConstInVar_iff 0 _).mp
            (isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero j) hF) b hb
  · cases k using Fin.cases with
    | zero =>
      exact hmul 0 (-1) _ fun b hb ↦ Or.inr (by
        have hm1 : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
        simpa using hm1.add_even ((isEvenInVar_iff 0 _).mp (isEvenInVar_laurentDeriv hF) b hb))
    | succ j =>
      exact hmul j.succ (-1) _ fun b hb ↦ by
        simpa [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j).symm] using
          (isOddOrConstInVar_iff 0 _).mp
            (isOddOrConstInVar_laurentDeriv_ne (Fin.succ_ne_zero j) hF) b hb

/-- Commutator $[\partial_{t_k}, E_k](F) = \frac{1}{4}(3 t_k^2 + t_k^{-2}) \partial_{t_k} F$. -/
theorem laurentDeriv_laurentEulerDeriv_same {n : ℕ} (k : Fin n) (F : LaurentPoly n) :
    laurentDeriv k (laurentEulerDeriv k F) =
      (1 / 4 : ℚ) • (3 • laurentVar k ^ 2 + laurentInvVar k ^ 2) * laurentDeriv k F +
        laurentEulerDeriv k (laurentDeriv k F) := by
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, map_smul, laurentDeriv_mul, map_sub,
    laurentDeriv_pow, laurentDeriv_laurentVar_same, laurentDeriv_laurentInvVar_same]
  simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl, mul_one, sub_neg_eq_add]
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul]
  simp only [smul_add, add_mul, smul_mul_assoc]

/-- Partial differentiation commutes with Euler derivation in a distinct coordinate. -/
theorem laurentDeriv_laurentEulerDeriv_ne {n : ℕ} {k l : Fin n} (hkl : k ≠ l)
    (F : LaurentPoly n) :
    laurentDeriv k (laurentEulerDeriv l F) = laurentEulerDeriv l (laurentDeriv k F) := by
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, map_smul, laurentDeriv_mul, map_sub,
    laurentDeriv_pow, laurentDeriv_laurentVar, laurentDeriv_laurentInvVar,
    ite_eq_right_iff.mpr fun h ↦ absurd h hkl, ite_eq_right_iff.mpr fun h ↦ absurd h hkl,
    mul_zero, smul_zero, sub_self, zero_mul, zero_add, laurentDeriv_comm]

/-- Coefficient $E'(t_0) = \frac{1}{4}(3 t_0^2 + t_0^{-2})$ arising from the commutator
$[\partial_{t_0}, E_0]$. -/
@[expose] noncomputable def eulerDerivCoeff (m : ℕ) : LaurentPoly (m + 1) :=
  (1 / 4 : ℚ) • (3 • laurentVar 0 ^ 2 + laurentInvVar 0 ^ 2)

/-- Explicit Laurent expansion of `eulerDerivCoeff m`. -/
theorem eulerDerivCoeff_eq (m : ℕ) :
    eulerDerivCoeff m = (1 / 4 : ℚ) • (3 • laurentVar 0 ^ 2 + laurentInvVar 0 ^ 2) := rfl

/-- Linear operator expressing $\partial_{t_0}\bigl(c F - \frac{1}{2}\sum_i E_i F\bigr)$ in terms
of $D = \partial_{t_0} F$. -/
@[expose] noncomputable def dilatonDerivOp (c : ℚ) {m : ℕ} (D : LaurentPoly (m + 1)) :
    LaurentPoly (m + 1) :=
  c • D - (1 / 2 : ℚ) • (eulerDerivCoeff m * D + ∑ i : Fin (m + 1), laurentEulerDeriv i D)

/-- Action of `dilatonDerivOp c` on `D`. -/
theorem dilatonDerivOp_apply (c : ℚ) {m : ℕ} (D : LaurentPoly (m + 1)) :
    dilatonDerivOp c D =
      c • D - (1 / 2 : ℚ) • (eulerDerivCoeff m * D + ∑ i : Fin (m + 1), laurentEulerDeriv i D) :=
  rfl

/-- `dilatonDerivOp c` sends `0` to `0`. -/
@[simp] theorem dilatonDerivOp_zero (c : ℚ) {m : ℕ} :
    dilatonDerivOp c (0 : LaurentPoly (m + 1)) = 0 := by simp [dilatonDerivOp]

/-- `dilatonDerivOp c` is additive. -/
theorem dilatonDerivOp_add (c : ℚ) {m : ℕ} (A B : LaurentPoly (m + 1)) :
    dilatonDerivOp c (A + B) = dilatonDerivOp c A + dilatonDerivOp c B := by
  simp only [dilatonDerivOp, smul_add, mul_add, map_add, Finset.sum_add_distrib]; module

/-- `dilatonDerivOp c` distributes over finite sums. -/
theorem dilatonDerivOp_sum (c : ℚ) {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPoly (m + 1)) :
    dilatonDerivOp c (∑ a ∈ s, f a) = ∑ a ∈ s, dilatonDerivOp c (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dilatonDerivOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, dilatonDerivOp_add, ih, Finset.sum_insert ha]

/-- Applying $\partial_{t_0}$ to the Dilaton right-hand side yields `dilatonDerivOp c (∂_0 F)`. -/
theorem laurentDeriv_zero_dilatonRHS (c : ℚ) {m : ℕ} (F : LaurentPoly (m + 1)) :
    laurentDeriv 0 (c • F - (1 / 2 : ℚ) • ∑ i : Fin (m + 1), laurentEulerDeriv i F) =
      dilatonDerivOp c (laurentDeriv 0 F) := by
  rw [map_sub, map_smul, map_smul, map_sum, Fin.sum_univ_succ,
    laurentDeriv_laurentEulerDeriv_same 0]
  have hrest : ∑ j : Fin m, laurentDeriv 0 (laurentEulerDeriv j.succ F) =
      ∑ j : Fin m, laurentEulerDeriv j.succ (laurentDeriv 0 F) :=
    Finset.sum_congr rfl fun j _ ↦ laurentDeriv_laurentEulerDeriv_ne (Fin.succ_ne_zero j).symm F
  rw [hrest, dilatonDerivOp, eulerDerivCoeff, Fin.sum_univ_succ]; module

/-- Reduction of the Dilaton equation for `catalanRecPoly g (m + 2)` to its `∂_{t_0}`-derivative
form, using odd-or-constant parity in `t_0` and boundary vanishing at `t_0 = -1`. -/
theorem dilaton_eq_of_deriv_eq {g m : ℕ}
    (hderiv : laurentEvalVar (Fin.last (m + 1)) 1 (laurentDeriv 0 (catalanRecPoly g (m + 2))) =
      dilatonDerivOp (2 * (g : ℚ) - 2 + ((m + 1 : ℕ) : ℚ))
        (laurentDeriv 0 (catalanRecPoly g (m + 1)))) :
    laurentEvalVar (Fin.last (m + 1)) 1 (catalanRecPoly g (m + 2)) =
      (2 * (g : ℚ) - 2 + ((m + 1 : ℕ) : ℚ)) • catalanRecPoly g (m + 1) -
        (1 / 2 : ℚ) • ∑ i : Fin (m + 1), laurentEulerDeriv i (catalanRecPoly g (m + 1)) := by
  set c : ℚ := 2 * (g : ℚ) - 2 + ((m + 1 : ℕ) : ℚ)
  set LHS : LaurentPoly (m + 1) := laurentEvalVar (Fin.last (m + 1)) 1 (catalanRecPoly g (m + 2))
  set RHS : LaurentPoly (m + 1) :=
    c • catalanRecPoly g (m + 1) -
      (1 / 2 : ℚ) • ∑ i : Fin (m + 1), laurentEulerDeriv i (catalanRecPoly g (m + 1))
  have h0 : (Fin.last (m + 1)).succAbove (0 : Fin (m + 1)) = 0 := by simp
  have hoddL : IsOddOrConstInVar 0 LHS :=
    isOddOrConstInVar_laurentEvalVar_succAbove (Fin.last (m + 1)) 1 0
      (by simpa [h0] using isOddOrConst_catalanRecPoly g (m + 2) 0)
  have hoddR : IsOddOrConstInVar 0 RHS :=
    isOddOrConstInVar_sub (isOddOrConstInVar_smul _ (isOddOrConst_catalanRecPoly g (m + 1) 0))
      (isOddOrConstInVar_smul _ (isOddOrConstInVar_sum _ _ fun i _ ↦
        isOddOrConstInVar_zero_laurentEulerDeriv i (isOddOrConst_catalanRecPoly g (m + 1) 0)))
  have hevalL : laurentEvalVar 0 (-1) LHS = 0 := by
    dsimp [LHS]; rw [laurentEvalVar_last_comm_zero, evalVar_negOne_catalanRecPoly, map_zero]
  have hevalR : laurentEvalVar 0 (-1) RHS = 0 := by
    dsimp [RHS]
    rw [map_sub, map_smul, map_smul, map_sum, evalVar_negOne_catalanRecPoly, smul_zero,
      Fin.sum_univ_succ, laurentEvalVar_negOne_laurentEulerDeriv_zero, zero_add,
      Finset.sum_eq_zero fun j _ ↦ by
        rw [show j.succ = (0 : Fin (m + 1)).succAbove j by simp,
          laurentEvalVar_laurentEulerDeriv_succAbove, evalVar_negOne_catalanRecPoly, map_zero],
      smul_zero, sub_self]
  have hdL : laurentDeriv 0 LHS = dilatonDerivOp c (laurentDeriv 0 (catalanRecPoly g (m + 1))) := by
    dsimp [LHS]; rw [laurentDeriv_laurentEvalVar_succAbove, h0]; exact hderiv
  rw [eq_laurentIntFromNegOne hoddL hdL hevalL,
    eq_laurentIntFromNegOne hoddR (laurentDeriv_zero_dilatonRHS c _) hevalR]

/-! ### 2. Core Algebraic Commutators (`quadPrefactor` and `mergeLaurentOp`) -/

private lemma laurentEulerDeriv_quadPrefactor_succ {m : ℕ} (j : Fin m) :
    laurentEulerDeriv j.succ (quadPrefactor m) = 0 := by
  rw [quadPrefactor_eq, map_smul, map_sub, map_add, map_sub, map_nsmul,
    laurentEulerDeriv_pow, laurentEulerDeriv_pow, laurentEulerDeriv_pow,
    laurentEulerDeriv_laurentVar, laurentEulerDeriv_laurentInvVar,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero j),
    ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero j),
    show (3 : LaurentPoly (m + 1)) = ((3 : ℕ) : LaurentPoly (m + 1)) from rfl,
    laurentEulerDeriv_natCast]
  simp

private lemma quadPrefactor_poly_id {R : Type*} [CommRing R] (t : R) :
    (t ^ 4 - 2 * t ^ 2 + 1) * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) +
      8 * t ^ 2 * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) +
      2 * (3 * t ^ 4 + 1) * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) =
    (3 * t ^ 4 + 1) * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) +
      (t ^ 4 - 1) * (4 * t ^ 6 - 6 * t ^ 4 + 2) := by ring

/-- Dilaton commutator identity for the quadratic prefactor `quadPrefactor m`. -/
theorem quadPrefactor_dilaton_id (m : ℕ) :
    (-1 / 8 : ℚ) • ((laurentVar (0 : Fin (m + 1)) ^ 2 - 2 + laurentInvVar 0 ^ 2) *
        quadPrefactor m) -
      quadPrefactor m - eulerDerivCoeff m * quadPrefactor m =
    (-1 / 2 : ℚ) • (eulerDerivCoeff m * quadPrefactor m +
      laurentEulerDeriv 0 (quadPrefactor m)) := by
  set t := laurentVar (0 : Fin (m + 1))
  set ti := laurentInvVar (0 : Fin (m + 1))
  set L := t ^ 2 - 2 + ti ^ 2
  set P := t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2
  set Ec := 3 * t ^ 2 + ti ^ 2
  set Et := t ^ 3 - ti
  set Dp := 4 * t ^ 3 - 6 * t + 2 * ti ^ 3
  have ht : t * ti = 1 := laurentVar_mul_laurentInvVar 0
  have hQ : quadPrefactor m = (-1 / 32 : ℚ) • P := by
    rw [quadPrefactor_eq]; dsimp [P]; rw [nsmul_eq_mul, Nat.cast_ofNat]
  have hEcDef : eulerDerivCoeff m = (1 / 4 : ℚ) • Ec := by
    rw [eulerDerivCoeff]; dsimp [Ec]; rw [nsmul_eq_mul, Nat.cast_ofNat]
  have hE : laurentEulerDeriv 0 (quadPrefactor m) = (-1 / 128 : ℚ) • (Et * Dp) := by
    rw [laurentEulerDeriv_apply, quadPrefactor_eq, map_smul, map_sub, map_add, map_sub,
      map_nsmul, laurentDeriv_pow, laurentDeriv_pow, laurentDeriv_pow,
      laurentDeriv_laurentVar_same, laurentDeriv_laurentInvVar_same,
      show (3 : LaurentPoly (m + 1)) = ((3 : ℕ) : LaurentPoly (m + 1)) from rfl,
      laurentDeriv_natCast]
    simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, mul_one, add_zero, mul_neg, mul_smul_comm, smul_smul]
    congr 1; · norm_num
    · dsimp [Et, Dp]; congr 1
      simp only [qsmul_four_eq, qsmul_two_eq, nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hE, hQ, hEcDef]
  apply eq_of_qsmul_eq (show (256 : ℚ) ≠ 0 by norm_num)
  simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul]
  norm_num only
  simp only [one_smul, neg_smul, qsmul_eight_eq, qsmul_two_eq]
  apply ((isUnit_laurentVar (0 : Fin (m + 1))).pow 4).mul_left_cancel
  have hL : t ^ 2 * L = t ^ 4 - 2 * t ^ 2 + 1 := by
    dsimp [L]; linear_combination (t * ti + 1) * ht
  have hP : t ^ 2 * P = t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1 := by
    dsimp [P]; linear_combination -(t * ti + 1) * ht
  have hEc : t ^ 2 * Ec = 3 * t ^ 4 + 1 := by
    dsimp [Ec]; linear_combination (t * ti + 1) * ht
  have hEt : t * Et = t ^ 4 - 1 := by dsimp [Et]; linear_combination -ht
  have hDp : t ^ 3 * Dp = 4 * t ^ 6 - 6 * t ^ 4 + 2 := by
    dsimp [Dp]; linear_combination 2 * (t ^ 2 * ti ^ 2 + t * ti + 1) * ht
  calc t ^ 4 * (L * P - -(8 * P) - -(2 * (Ec * P)))
      = (t ^ 2 * L) * (t ^ 2 * P) + 8 * t ^ 2 * (t ^ 2 * P) + 2 * (t ^ 2 * Ec) * (t ^ 2 * P) := by
        ring
    _ = (3 * t ^ 4 + 1) * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) +
          (t ^ 4 - 1) * (4 * t ^ 6 - 6 * t ^ 4 + 2) := by
        rw [hL, hP, hEc]; exact quadPrefactor_poly_id t
    _ = (t ^ 2 * Ec) * (t ^ 2 * P) + (t * Et) * (t ^ 3 * Dp) := by rw [hEc, hP, hEt, hDp]
    _ = t ^ 4 * (Ec * P + Et * Dp) := by ring

/-- Combined `quadPrefactor` absorption identity for `dilatonDerivOp c`. -/
theorem dilatonDerivOp_quadPrefactor_mul (c : ℚ) {m : ℕ} (D : LaurentPoly (m + 1)) :
    quadPrefactor m *
      ((c - 1) • D - eulerDerivCoeff m * D -
        (1 / 2 : ℚ) • ∑ i : Fin (m + 1), laurentEulerDeriv i D) +
    (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) *
      (quadPrefactor m * D)) =
    dilatonDerivOp c (quadPrefactor m * D) := by
  have hsum : ∑ i : Fin (m + 1), laurentEulerDeriv i (quadPrefactor m * D) =
      laurentEulerDeriv 0 (quadPrefactor m) * D +
        quadPrefactor m * ∑ i : Fin (m + 1), laurentEulerDeriv i D := by
    rw [Fin.sum_univ_succ, laurentEulerDeriv_mul, Fin.sum_univ_succ, mul_add]
    have hrest : ∑ j : Fin m, laurentEulerDeriv j.succ (quadPrefactor m * D) =
        quadPrefactor m * ∑ j : Fin m, laurentEulerDeriv j.succ D := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [laurentEulerDeriv_mul, laurentEulerDeriv_quadPrefactor_succ, zero_mul, zero_add]
    rw [hrest]; abel
  have hq :
      (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) * (quadPrefactor m * D)) -
        quadPrefactor m * D - eulerDerivCoeff m * (quadPrefactor m * D) =
      (-1 / 2 : ℚ) • (eulerDerivCoeff m * (quadPrefactor m * D) +
        laurentEulerDeriv 0 (quadPrefactor m) * D) := by
    rw [← mul_assoc (laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2), ← mul_assoc (eulerDerivCoeff m),
      ← smul_mul_assoc, ← sub_mul, ← sub_mul, quadPrefactor_dilaton_id m, smul_mul_assoc, add_mul,
      mul_assoc]
  rw [dilatonDerivOp, hsum]
  have hcomm : quadPrefactor m * (eulerDerivCoeff m * D) =
      eulerDerivCoeff m * (quadPrefactor m * D) := by ring
  rw [mul_sub, mul_sub, mul_smul_comm, sub_smul, one_smul, hcomm, mul_smul_comm]
  have hstep :
      c • (quadPrefactor m * D) - quadPrefactor m * D - eulerDerivCoeff m * (quadPrefactor m * D) -
        (1 / 2 : ℚ) • (quadPrefactor m * ∑ i : Fin (m + 1), laurentEulerDeriv i D) +
      (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) * (quadPrefactor m * D)) =
      c • (quadPrefactor m * D) +
        ((-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) * (quadPrefactor m * D)) -
          quadPrefactor m * D - eulerDerivCoeff m * (quadPrefactor m * D)) -
        (1 / 2 : ℚ) • (quadPrefactor m * ∑ i : Fin (m + 1), laurentEulerDeriv i D) := by abel
  rw [hstep, hq]
  simp only [smul_add]
  module

/-- Non-zero-divisor cancellation for `t_0^2 - t_p^2` (`p ≠ 0`) in `LaurentPoly (m + 1)`. -/
theorem mul_t0_sq_sub_var_sq_eq_zero {m : ℕ} {p : Fin (m + 1)} (hp : p ≠ 0)
    {A : LaurentPoly (m + 1)} (h : (laurentVar 0 ^ 2 - laurentVar p ^ 2) * A = 0) : A = 0 := by
  by_contra hA
  have hne : A.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hA (AddMonoidAlgebra.ext (by simpa using h0))
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image A.coeff.support (fun e ↦ e 0) hne
  have hmul : ∀ (q : Fin (m + 1)) (B : LaurentPoly (m + 1)) (target : Fin (m + 1) →₀ ℤ),
      (AddMonoidAlgebra.single (Finsupp.single q 2) (1 : ℚ) * B).coeff target =
        B.coeff (target - Finsupp.single q 2) := fun q B target ↦ by
    induction B using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add A₁ A₂ h₁ h₂ => rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]; rfl
    | single a c =>
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single]
      by_cases ha : a = target - Finsupp.single q 2
      · subst ha; rw [show Finsupp.single q 2 + (target - Finsupp.single q 2) = target by abel,
          Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have ha' : Finsupp.single q 2 + a ≠ target := fun heq ↦ ha (by rw [← heq]; abel)
        rw [Finsupp.single_eq_of_ne (Ne.symm ha'), Finsupp.single_eq_of_ne (Ne.symm ha)]
  have hc := congrArg (fun P : LaurentPoly (m + 1) ↦ P.coeff (e₀ + Finsupp.single 0 2)) h
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, laurentVar_sq_eq, laurentVar_sq_eq, hmul 0 A, hmul p A,
    show e₀ + Finsupp.single 0 2 - Finsupp.single 0 2 = e₀ by abel] at hc
  have hgt : e₀ + Finsupp.single 0 2 - Finsupp.single p 2 ∉ A.coeff.support := fun hmem ↦ by
    have hle := hmax _ hmem
    simp [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hp.symm] at hle
  rw [Finsupp.notMem_support_iff.mp hgt, sub_zero] at hc
  exact Finsupp.mem_support_iff.mp he₀ hc

private lemma succAbove_succ_zero_eq {m : ℕ} (k : Fin (m + 1)) :
    k.succ.succAbove (0 : Fin (m + 1)) = 0 := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]; rfl

private lemma mul_mergeLaurentOp {m : ℕ} (k : Fin (m + 1)) {H : LaurentPoly (m + 1)}
    (hH : IsOddOrConstInVar 0 H) :
    (laurentVar 0 ^ 2 - laurentVar k.succ ^ 2) * mergeLaurentOp k H =
      (laurentVar 0 ^ 2 - laurentVar k.succ ^ 2) * linPrefactor1 (m + 1) *
          insertZeroVar k.succ (laurentDeriv 0 H) -
        laurentVar k.succ * (insertZeroVar k.succ (qOp H) - substZeroTo k.succ (qOp H)) := by
  have hsingle : ∀ (z : ℤ) (c : ℚ), Even z →
      IsEvenInVar (0 : Fin (m + 1)) (AddMonoidAlgebra.single (Finsupp.single 0 z) c) :=
    fun z c hz ↦ (isEvenInVar_iff 0 _).mpr fun e he ↦ by
      by_cases hc : c = 0
      · simp [hc] at he
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc,
          Finset.mem_singleton] at he; subst he; simpa using hz
  have hQeven : IsEvenInVar 0 (qOp H) := by
    rw [qOp_eq]
    refine isEvenInVar_smul _ (isEvenInVar_mul ?_ (isEvenInVar_laurentDeriv hH))
    refine isEvenInVar_sub (isEvenInVar_add (isEvenInVar_sub ?_ ?_) ?_) ?_
    · rw [laurentVar_pow_four_eq]; exact hsingle 4 1 ⟨2, rfl⟩
    · rw [laurentVar_sq_eq, ← Nat.cast_smul_eq_nsmul ℚ]
      exact isEvenInVar_smul _ (hsingle 2 1 ⟨1, rfl⟩)
    · rw [show (3 : LaurentPoly (m + 1)) = AddMonoidAlgebra.single (Finsupp.single 0 0) 3 by
        rw [Finsupp.single_zero]; rfl]
      exact hsingle 0 3 ⟨0, rfl⟩
    · rw [laurentInvVar_sq_eq]; exact hsingle (-2) 1 ⟨-1, rfl⟩
  rw [mergeLaurentOp_eq, mul_add, mul_divDiffTerm k hQeven]; ring

/-- Partial differentiation along an injective `Finsupp.mapDomain` algebra homomorphism. -/
theorem laurentDeriv_mapDomain_apply {a b : ℕ} (φ : LaurentPoly a →ₐ[ℚ] LaurentPoly b)
    (f : Fin a → Fin b) (hfinj : Function.Injective f)
    (hφ : ∀ e c, φ (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain f e) c)
    (u : Fin a) (A : LaurentPoly a) :
    laurentDeriv (f u) (φ A) = φ (laurentDeriv u A) := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [hφ, laurentDeriv_single, laurentDeriv_single, hφ,
      Finsupp.mapDomain_apply_of_injective hfinj]
    congr 1; rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]

/-- Partial differentiation along a coordinate outside the range of a `Finsupp.mapDomain`
algebra homomorphism vanishes. -/
theorem laurentDeriv_mapDomain_notMem {a b : ℕ} (φ : LaurentPoly a →ₐ[ℚ] LaurentPoly b)
    (f : Fin a → Fin b)
    (hφ : ∀ e c, φ (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain f e) c)
    {k : Fin b} (hk : k ∉ Set.range f) (A : LaurentPoly a) :
    laurentDeriv k (φ A) = 0 := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | single e c => rw [hφ, laurentDeriv_single, Finsupp.mapDomain_of_notMem_range _ _ hk]; simp

private lemma laurentEulerDeriv_insertZeroVar_succAbove {n : ℕ} (k : Fin (n + 1)) (j : Fin n)
    (A : LaurentPoly n) :
    laurentEulerDeriv (k.succAbove j) (insertZeroVar k A) =
      insertZeroVar k (laurentEulerDeriv j A) := by
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, map_smul, map_mul, map_sub, map_pow,
    insertZeroVar_laurentVar, insertZeroVar_laurentInvVar,
    laurentDeriv_mapDomain_apply (insertZeroVar k) k.succAbove k.succAbove_right_injective
      (insertZeroVar_single k)]

private lemma laurentEulerDeriv_insertZeroVar_self {n : ℕ} (k : Fin (n + 1)) (A : LaurentPoly n) :
    laurentEulerDeriv k (insertZeroVar k A) = 0 := by
  rw [laurentEulerDeriv_apply,
    laurentDeriv_mapDomain_notMem (insertZeroVar k) k.succAbove (insertZeroVar_single k)
      (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k j hj), mul_zero, smul_zero]

private lemma laurentEulerDeriv_substZeroTo_zero {m : ℕ} (p : Fin (m + 2)) (hp : p ≠ 0)
    (A : LaurentPoly (m + 1)) :
    laurentEulerDeriv 0 (substZeroTo p A) = 0 := by
  rw [laurentEulerDeriv_apply,
    laurentDeriv_mapDomain_notMem (substZeroTo p) (substZeroMap p) (substZeroTo_single p)
      (by
        rintro ⟨u, hu⟩
        cases u using Fin.cases with
        | zero => exact hp (by simpa [substZeroMap_zero] using hu)
        | succ j =>
          rw [substZeroMap_succ, ← show p.succAbove (0 : Fin (m + 1)) = 0 by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_iff_ne_zero.mpr hp)]; rfl] at hu
          exact Fin.succ_ne_zero j (p.succAbove_right_injective hu)),
    mul_zero, smul_zero]

private lemma laurentEulerDeriv_substZeroTo_self {m : ℕ} (p : Fin (m + 2))
    (A : LaurentPoly (m + 1)) :
    laurentEulerDeriv p (substZeroTo p A) = substZeroTo p (laurentEulerDeriv 0 A) := by
  have hd : laurentDeriv p (substZeroTo p A) = substZeroTo p (laurentDeriv 0 A) := by
    simpa [substZeroMap_zero] using laurentDeriv_mapDomain_apply (substZeroTo p) (substZeroMap p)
      (substZeroMap_injective p) (substZeroTo_single p) 0 A
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, map_smul, map_mul, map_sub, map_pow,
    substZeroTo_laurentVar_zero, substZeroTo_laurentInvVar_zero, hd]

private lemma laurentEulerDeriv_substZeroTo_succ {m : ℕ} (p : Fin (m + 2)) (j : Fin m)
    (A : LaurentPoly (m + 1)) :
    laurentEulerDeriv (p.succAbove j.succ) (substZeroTo p A) =
      substZeroTo p (laurentEulerDeriv j.succ A) := by
  have hd : laurentDeriv (p.succAbove j.succ) (substZeroTo p A) =
      substZeroTo p (laurentDeriv j.succ A) := by
    simpa [substZeroMap_succ] using laurentDeriv_mapDomain_apply (substZeroTo p) (substZeroMap p)
      (substZeroMap_injective p) (substZeroTo_single p) j.succ A
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, map_smul, map_mul, map_sub, map_pow,
    substZeroTo_laurentVar_succ, substZeroTo_laurentInvVar_succ, hd]

/-- Euler derivations in spectator variables commute with `mergeLaurentOp k`. -/
theorem laurentEulerDeriv_spectator_mergeLaurentOp {m : ℕ} (k : Fin (m + 1)) (j : Fin m)
    {H : LaurentPoly (m + 1)} (hH : IsOddOrConstInVar 0 H) :
    laurentEulerDeriv (k.succ.succAbove j.succ) (mergeLaurentOp k H) =
      mergeLaurentOp k (laurentEulerDeriv j.succ H) := by
  set p := k.succ.succAbove j.succ
  have hp0 : p ≠ 0 := by
    rw [← succAbove_succ_zero_eq k]; exact k.succ.succAbove_right_injective.ne (Fin.succ_ne_zero j)
  have hpk : p ≠ k.succ := Fin.succAbove_ne k.succ j.succ
  have hEΔ : laurentEulerDeriv p (laurentVar 0 ^ 2 - laurentVar k.succ ^ 2) = 0 := by
    rw [map_sub, laurentEulerDeriv_pow, laurentEulerDeriv_pow, laurentEulerDeriv_laurentVar,
      laurentEulerDeriv_laurentVar, ite_eq_right_iff.mpr fun h ↦ absurd h hp0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpk]; simp
  have hElin : laurentEulerDeriv p (linPrefactor1 (m + 1)) = 0 := by
    rw [linPrefactor1_eq, map_smul, map_add, map_sub, laurentEulerDeriv_pow, laurentEulerDeriv_pow,
      laurentEulerDeriv_laurentVar, laurentEulerDeriv_laurentInvVar,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp0, ite_eq_right_iff.mpr fun h ↦ absurd h hp0,
      show (2 : LaurentPoly (m + 2)) = ((2 : ℕ) : LaurentPoly (m + 2)) from rfl,
      laurentEulerDeriv_natCast]; simp
  have hEvk : laurentEulerDeriv p (laurentVar k.succ) = 0 := by
    rw [laurentEulerDeriv_laurentVar, ite_eq_right_iff.mpr fun h ↦ absurd h hpk]
  have hqComm : laurentEulerDeriv j.succ (qOp H) = qOp (laurentEulerDeriv j.succ H) := by
    have hEp : laurentEulerDeriv j.succ (laurentVar (0 : Fin (m + 1)) ^ 4 - 3 • laurentVar 0 ^ 2 +
        3 - laurentInvVar 0 ^ 2) = 0 := by
      have h := laurentEulerDeriv_quadPrefactor_succ j
      rw [quadPrefactor_eq, map_smul] at h
      exact eq_of_qsmul_eq (show (-1 / 32 : ℚ) ≠ 0 by norm_num) (by simpa using h)
    rw [qOp_eq, qOp_eq, map_smul, laurentEulerDeriv_mul, hEp, zero_mul, zero_add,
      laurentDeriv_laurentEulerDeriv_ne (Fin.succ_ne_zero j).symm]
  apply sub_eq_zero.mp; apply mul_t0_sq_sub_var_sq_eq_zero (Fin.succ_ne_zero k); rw [mul_sub]
  have h1 := congrArg (laurentEulerDeriv p) (mul_mergeLaurentOp k hH)
  rw [laurentEulerDeriv_mul, hEΔ, zero_mul, zero_add, map_sub, laurentEulerDeriv_mul,
    laurentEulerDeriv_mul, hEΔ, hElin, zero_mul, mul_zero, add_zero, zero_mul, zero_add,
    laurentEulerDeriv_mul, hEvk, zero_mul, zero_add, map_sub,
    laurentEulerDeriv_insertZeroVar_succAbove, laurentEulerDeriv_insertZeroVar_succAbove,
    laurentEulerDeriv_substZeroTo_succ, hqComm,
    ← laurentDeriv_laurentEulerDeriv_ne (Fin.succ_ne_zero j).symm] at h1
  rw [h1, mul_mergeLaurentOp k (isOddOrConstInVar_zero_laurentEulerDeriv j.succ hH), sub_self]

private lemma merge_coeff_X_id {R : Type*} [CommRing R] [Algebra ℚ R] {t ti s si : R}
    (ht : t * ti = 1) (hs : s * si = 1) :
    let A := (t ^ 2 - 2 + ti ^ 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))
    (1 / 16 : ℚ) • A + (1 / 128 : ℚ) • (A * (3 • t ^ 2 + ti ^ 2)) +
      (1 / 128 : ℚ) • ((t ^ 2 - 2 + ti ^ 2) * A) +
      (1 / 128 : ℚ) • ((t ^ 2 - s ^ 2) * (t ^ 4 - 3 • t ^ 2 + 3 - ti ^ 2) *
        ((s + 1) - ti ^ 2 * (si + 1))) =
    (1 / 128 : ℚ) • ((3 • t ^ 2 + ti ^ 2) * A) +
      (1 / 64 : ℚ) • ((t ^ 4 + ti ^ 4 - 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) +
        (t ^ 2 - 2 + ti ^ 2) * (s + 1) * (t ^ 4 - 1)) +
      (1 / 128 : ℚ) • ((t ^ 2 - 2 + ti ^ 2) *
        (-2 * s * (s ^ 3 - si) + (s ^ 3 - si) * (t ^ 2 - 1))) -
      (1 / 64 : ℚ) • ((t ^ 2 + s ^ 2) * A) := by
  intro A
  have hut : IsUnit t := isUnit_iff_exists_inv.mpr ⟨ti, ht⟩
  have hus : IsUnit s := isUnit_iff_exists_inv.mpr ⟨si, hs⟩
  apply eq_of_qsmul_eq (show (128 : ℚ) ≠ 0 by norm_num)
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_add, smul_sub, smul_smul]
  norm_num only
  simp only [one_smul, qsmul_eight_eq, qsmul_two_eq]
  apply ((hut.pow 4).mul hus).mul_left_cancel
  have hL : t ^ 2 * (t ^ 2 - 2 + ti ^ 2) = t ^ 4 - 2 * t ^ 2 + 1 := by
    linear_combination (t * ti + 1) * ht
  have hP : t ^ 2 * (t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2) = t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1 := by
    linear_combination -(t * ti + 1) * ht
  have hEc : t ^ 2 * (3 * t ^ 2 + ti ^ 2) = 3 * t ^ 4 + 1 := by
    linear_combination (t * ti + 1) * ht
  have hT4 : t ^ 4 * (t ^ 4 + ti ^ 4 - 2) = t ^ 8 - 2 * t ^ 4 + 1 := by
    have h4 : t ^ 4 * ti ^ 4 = 1 := by rw [← mul_pow, ht, one_pow]
    linear_combination h4
  have hEs : s * (s ^ 3 - si) = s ^ 4 - 1 := by linear_combination -hs
  have hW : t ^ 2 * s * (s + 1 - ti ^ 2 * (si + 1)) = t ^ 2 * s * (s + 1) - (1 + s) := by
    have h2 : t ^ 2 * ti ^ 2 = 1 := by rw [← mul_pow, ht, one_pow]
    linear_combination -(s + 1) * h2 - (t ^ 2 * ti ^ 2) * hs
  have hA : t ^ 2 * A = (t ^ 4 - 2 * t ^ 2 + 1) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) := by
    dsimp [A]; rw [← mul_assoc, hL]
  calc t ^ 4 * s * (8 * A + A * (3 * t ^ 2 + ti ^ 2) + (t ^ 2 - 2 + ti ^ 2) * A +
          (t ^ 2 - s ^ 2) * (t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2) * (s + 1 - ti ^ 2 * (si + 1)))
      = 8 * t ^ 2 * s * (t ^ 2 * A) + s * (t ^ 2 * A) * (t ^ 2 * (3 * t ^ 2 + ti ^ 2)) +
          s * (t ^ 2 * (t ^ 2 - 2 + ti ^ 2)) * (t ^ 2 * A) +
          (t ^ 2 - s ^ 2) * (t ^ 2 * (t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2)) *
            (t ^ 2 * s * (s + 1 - ti ^ 2 * (si + 1))) := by ring
    _ = 8 * t ^ 2 * s * ((t ^ 4 - 2 * t ^ 2 + 1) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))) +
          s * ((t ^ 4 - 2 * t ^ 2 + 1) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))) * (3 * t ^ 4 + 1) +
          s * (t ^ 4 - 2 * t ^ 2 + 1) *
            ((t ^ 4 - 2 * t ^ 2 + 1) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))) +
          (t ^ 2 - s ^ 2) * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) *
            (t ^ 2 * s * (s + 1) - (1 + s)) := by rw [hA, hEc, hL, hP, hW]
    _ = s * (3 * t ^ 4 + 1) * ((t ^ 4 - 2 * t ^ 2 + 1) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))) +
          2 * s * ((t ^ 8 - 2 * t ^ 4 + 1) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) +
            t ^ 2 * (t ^ 4 - 2 * t ^ 2 + 1) * (s + 1) * (t ^ 4 - 1)) +
          t ^ 2 * (t ^ 4 - 2 * t ^ 2 + 1) *
            (-2 * s * (s ^ 4 - 1) + (s ^ 4 - 1) * (t ^ 2 - 1)) -
          2 * t ^ 2 * s * (t ^ 2 + s ^ 2) *
            ((t ^ 4 - 2 * t ^ 2 + 1) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))) := by ring
    _ = s * (t ^ 2 * (3 * t ^ 2 + ti ^ 2)) * (t ^ 2 * A) +
          2 * s * ((t ^ 4 * (t ^ 4 + ti ^ 4 - 2)) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) +
            t ^ 2 * (t ^ 2 * (t ^ 2 - 2 + ti ^ 2)) * (s + 1) * (t ^ 4 - 1)) +
          t ^ 2 * (t ^ 2 * (t ^ 2 - 2 + ti ^ 2)) *
            (-2 * s * (s * (s ^ 3 - si)) + (s * (s ^ 3 - si)) * (t ^ 2 - 1)) -
          2 * t ^ 2 * s * (t ^ 2 + s ^ 2) * (t ^ 2 * A) := by rw [hEc, hA, hT4, hL, hEs]
    _ = t ^ 4 * s * ((3 * t ^ 2 + ti ^ 2) * A +
          (2 * ((t ^ 4 + ti ^ 4 - 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))) +
            2 * ((t ^ 2 - 2 + ti ^ 2) * (s + 1) * (t ^ 4 - 1))) +
          (t ^ 2 - 2 + ti ^ 2) * (-2 * s * (s ^ 3 - si) + (s ^ 3 - si) * (t ^ 2 - 1)) -
          2 * ((t ^ 2 + s ^ 2) * A)) := by ring

private lemma merge_coeff_Y_id {R : Type*} [CommRing R] [Algebra ℚ R] {t ti s si : R}
    (ht : t * ti = 1) (hs : s * si = 1) :
    let B := s * (s ^ 4 - 3 • s ^ 2 + 3 - si ^ 2);
    -(1 / 16 : ℚ) • B - (1 / 128 : ℚ) • (B * (3 • s ^ 2 + si ^ 2)) -
      (1 / 128 : ℚ) • ((t ^ 2 - 2 + ti ^ 2) * B) =
    -(1 / 128 : ℚ) • ((3 • t ^ 2 + ti ^ 2) * B) -
      (1 / 128 : ℚ) • ((s ^ 3 - si) * (5 * s ^ 4 - 9 * s ^ 2 + 3 + si ^ 2)) +
      (1 / 64 : ℚ) • ((t ^ 2 + s ^ 2) * B) := by
  intro B
  have hut : IsUnit t := isUnit_iff_exists_inv.mpr ⟨ti, ht⟩
  have hus : IsUnit s := isUnit_iff_exists_inv.mpr ⟨si, hs⟩
  apply eq_of_qsmul_eq (show (128 : ℚ) ≠ 0 by norm_num)
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_add, smul_sub, smul_smul]
  norm_num only
  simp only [one_smul, neg_smul, qsmul_eight_eq, qsmul_two_eq]
  apply ((hut.pow 2).mul (hus.pow 3)).mul_left_cancel
  have hL : t ^ 2 * (t ^ 2 - 2 + ti ^ 2) = t ^ 4 - 2 * t ^ 2 + 1 := by
    linear_combination (t * ti + 1) * ht
  have hEc : t ^ 2 * (3 * t ^ 2 + ti ^ 2) = 3 * t ^ 4 + 1 := by
    linear_combination (t * ti + 1) * ht
  have hEs : s * (s ^ 3 - si) = s ^ 4 - 1 := by linear_combination -hs
  have hS5 : s ^ 2 * (5 * s ^ 4 - 9 * s ^ 2 + 3 + si ^ 2) =
      5 * s ^ 6 - 9 * s ^ 4 + 3 * s ^ 2 + 1 := by linear_combination (s * si + 1) * hs
  have hSEc : s ^ 2 * (3 * s ^ 2 + si ^ 2) = 3 * s ^ 4 + 1 := by
    linear_combination (s * si + 1) * hs
  have hB : s * B = s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1 := by
    dsimp [B]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; linear_combination -(s * si + 1) * hs
  calc t ^ 2 * s ^ 3 * (-(8 * B) - B * (3 * s ^ 2 + si ^ 2) - (t ^ 2 - 2 + ti ^ 2) * B)
      = -(8 * t ^ 2 * s ^ 2 * (s * B)) - t ^ 2 * (s * B) * (s ^ 2 * (3 * s ^ 2 + si ^ 2)) -
          s ^ 2 * (t ^ 2 * (t ^ 2 - 2 + ti ^ 2)) * (s * B) := by ring
    _ = -(8 * t ^ 2 * s ^ 2 * (s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1)) -
          t ^ 2 * (s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1) * (3 * s ^ 4 + 1) -
          s ^ 2 * (t ^ 4 - 2 * t ^ 2 + 1) * (s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1) := by
        rw [hB, hSEc, hL]
    _ = -(s ^ 2 * (3 * t ^ 4 + 1) * (s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1)) -
          t ^ 2 * (s ^ 4 - 1) * (5 * s ^ 6 - 9 * s ^ 4 + 3 * s ^ 2 + 1) +
          2 * t ^ 2 * s ^ 2 * (t ^ 2 + s ^ 2) * (s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1) := by ring
    _ = -(s ^ 2 * (t ^ 2 * (3 * t ^ 2 + ti ^ 2)) * (s * B)) -
          t ^ 2 * (s * (s ^ 3 - si)) * (s ^ 2 * (5 * s ^ 4 - 9 * s ^ 2 + 3 + si ^ 2)) +
          2 * t ^ 2 * s ^ 2 * (t ^ 2 + s ^ 2) * (s * B) := by rw [hEc, hB, hEs, hS5]
    _ = t ^ 2 * s ^ 3 * (-((3 * t ^ 2 + ti ^ 2) * B) -
          (s ^ 3 - si) * (5 * s ^ 4 - 9 * s ^ 2 + 3 + si ^ 2) +
          2 * ((t ^ 2 + s ^ 2) * B)) := by ring

/-- Cleared-denominator factorization of `(t_0^2 - t_{k+1}^2) * mergeLaurentOp k H`. -/
theorem mul_mergeLaurentOp_factor {m : ℕ} (k : Fin (m + 1)) {H : LaurentPoly (m + 1)}
    (hH : IsOddOrConstInVar 0 H) :
    let t := laurentVar (0 : Fin (m + 2))
    let ti := laurentInvVar (0 : Fin (m + 2))
    let s := laurentVar k.succ
    let si := laurentInvVar k.succ
    (t ^ 2 - s ^ 2) * mergeLaurentOp k H =
      (-1 / 16 : ℚ) • ((t ^ 2 - 2 + ti ^ 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) *
          insertZeroVar k.succ (laurentDeriv 0 H) -
        s * (s ^ 4 - 3 • s ^ 2 + 3 - si ^ 2) * substZeroTo k.succ (laurentDeriv 0 H)) := by
  intro t ti s si
  have ht : t * ti = 1 := laurentVar_mul_laurentInvVar 0
  have h0eq : (0 : Fin (m + 2)) = k.succ.succAbove 0 := (succAbove_succ_zero_eq k).symm
  have hM := mul_mergeLaurentOp k hH
  have hqX : insertZeroVar k.succ (qOp H) =
      (1 / 16 : ℚ) • ((t ^ 4 - 3 • t ^ 2 + 3 - ti ^ 2) *
        insertZeroVar k.succ (laurentDeriv 0 H)) := by
    simp only [qOp_eq, map_smul, map_mul, map_sub, map_add, map_pow, map_nsmul, map_ofNat,
      insertZeroVar_laurentVar, insertZeroVar_laurentInvVar, ← h0eq]; rfl
  have hqY : substZeroTo k.succ (qOp H) =
      (1 / 16 : ℚ) • ((s ^ 4 - 3 • s ^ 2 + 3 - si ^ 2) *
        substZeroTo k.succ (laurentDeriv 0 H)) := by
    simp only [qOp_eq, map_smul, map_mul, map_sub, map_add, map_pow, map_nsmul, map_ofNat,
      substZeroTo_laurentVar_zero, substZeroTo_laurentInvVar_zero]; rfl
  rw [hM, hqX, hqY, linPrefactor1_eq]
  set X := insertZeroVar k.succ (laurentDeriv 0 H)
  set Y := substZeroTo k.succ (laurentDeriv 0 H)
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_mul_assoc, mul_smul_comm]
  rw [show (1 / 16 : ℚ) • ((t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2) * X) =
      -((-1 / 16 : ℚ) • ((t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2) * X)) by rw [← neg_smul]; norm_num,
    show (1 / 16 : ℚ) • ((s ^ 4 - 3 * s ^ 2 + 3 - si ^ 2) * Y) =
      -((-1 / 16 : ℚ) • ((s ^ 4 - 3 * s ^ 2 + 3 - si ^ 2) * Y)) by rw [← neg_smul]; norm_num]
  simp only [sub_neg_eq_add, mul_add, mul_neg, mul_smul_comm]
  rw [sub_add_eq_sub_sub, sub_neg_eq_add, ← smul_add, ← smul_sub]
  congr 1
  linear_combination -X * s * (t * ti + 1) * ht

private lemma merge_combine_xy {R : Type*} [CommRing R] [Algebra ℚ R]
    (A B X Y EX EY u v w p q r0 r1 r2 : R)
    (hx : (1 / 16 : ℚ) • A + (1 / 128 : ℚ) • (A * u) + (1 / 128 : ℚ) • (w * A) +
      (1 / 128 : ℚ) • p =
      (1 / 128 : ℚ) • (u * A) + (1 / 64 : ℚ) • r0 + (1 / 128 : ℚ) • r1 - (1 / 64 : ℚ) • (q * A))
    (hy : -(1 / 16 : ℚ) • B - (1 / 128 : ℚ) • (B * v) - (1 / 128 : ℚ) • (w * B) =
      -(1 / 128 : ℚ) • (u * B) - (1 / 128 : ℚ) • r2 + (1 / 64 : ℚ) • (q * B)) :
    -((-1 / 16 : ℚ) • (A * X - B * Y)) -
      (1 / 2 : ℚ) • ((-1 / 16 : ℚ) • (A * ((1 / 4 : ℚ) • (u * X) + EX) -
        B * ((1 / 4 : ℚ) • (v * Y) + EY))) +
      (-1 / 8 : ℚ) • (w * ((-1 / 16 : ℚ) • (A * X - B * Y))) +
      (1 / 128 : ℚ) • (p * X) -
    (-1 / 2 : ℚ) • (((1 / 4 : ℚ) • u) * ((-1 / 16 : ℚ) • (A * X - B * Y)) +
      ((-1 / 16 : ℚ) • ((1 / 2 : ℚ) • r0 * X + A * EX) +
      (-1 / 16 : ℚ) • ((1 / 4 : ℚ) • r1 * X - ((1 / 4 : ℚ) • r2 * Y + B * EY)) -
      (1 / 2 : ℚ) • (q * ((-1 / 16 : ℚ) • (A * X - B * Y))))) = 0 := by
  have hL :
      -((-1 / 16 : ℚ) • (A * X - B * Y)) -
      (1 / 2 : ℚ) • ((-1 / 16 : ℚ) • (A * ((1 / 4 : ℚ) • (u * X) + EX) -
        B * ((1 / 4 : ℚ) • (v * Y) + EY))) +
      (-1 / 8 : ℚ) • (w * ((-1 / 16 : ℚ) • (A * X - B * Y))) +
      (1 / 128 : ℚ) • (p * X) =
      ((1 / 16 : ℚ) • A + (1 / 128 : ℚ) • (A * u) + (1 / 128 : ℚ) • (w * A) +
        (1 / 128 : ℚ) • p) * X +
      (-(1 / 16 : ℚ) • B - (1 / 128 : ℚ) • (B * v) - (1 / 128 : ℚ) • (w * B)) * Y +
      (1 / 32 : ℚ) • (A * EX) - (1 / 32 : ℚ) • (B * EY) := by
    simp only [mul_add, mul_sub, add_mul, sub_mul, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    norm_num only
    module
  have hR :
      (-1 / 2 : ℚ) • (((1 / 4 : ℚ) • u) * ((-1 / 16 : ℚ) • (A * X - B * Y)) +
      ((-1 / 16 : ℚ) • ((1 / 2 : ℚ) • r0 * X + A * EX) +
      (-1 / 16 : ℚ) • ((1 / 4 : ℚ) • r1 * X - ((1 / 4 : ℚ) • r2 * Y + B * EY)) -
      (1 / 2 : ℚ) • (q * ((-1 / 16 : ℚ) • (A * X - B * Y))))) =
      ((1 / 128 : ℚ) • (u * A) + (1 / 64 : ℚ) • r0 + (1 / 128 : ℚ) • r1 -
        (1 / 64 : ℚ) • (q * A)) * X +
      (-(1 / 128 : ℚ) • (u * B) - (1 / 128 : ℚ) • r2 + (1 / 64 : ℚ) • (q * B)) * Y +
      (1 / 32 : ℚ) • (A * EX) - (1 / 32 : ℚ) • (B * EY) := by
    simp only [mul_sub, add_mul, sub_mul, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    norm_num only
    module
  rw [hL, hR, hx, hy, sub_self]

/-- Core Dilaton commutator identity for `mergeLaurentOp j`, including the genus-$0$ three-point
boundary correction term. -/
theorem mergeLaurentOp_dilaton_comm {r : ℕ} (j : Fin (r + 1)) {H : LaurentPoly (r + 1)}
    (hH : IsOddOrConstInVar 0 H) :
    -mergeLaurentOp j H - (1 / 2 : ℚ) • mergeLaurentOp j (laurentEulerDeriv 0 H) +
      (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) * mergeLaurentOp j H) +
      2 • (quadPrefactor (r + 1) *
        ((-1 / 8 : ℚ) • ((laurentVar j.succ + 1) -
          laurentInvVar 0 ^ 2 * (laurentInvVar j.succ + 1))) *
        insertZeroVar j.succ (laurentDeriv 0 H)) =
    (-1 / 2 : ℚ) • (eulerDerivCoeff (r + 1) * mergeLaurentOp j H +
      laurentEulerDeriv 0 (mergeLaurentOp j H) +
      laurentEulerDeriv j.succ (mergeLaurentOp j H)) := by
  set M := mergeLaurentOp j H
  set t := laurentVar (0 : Fin (r + 2))
  set ti := laurentInvVar (0 : Fin (r + 2))
  set s := laurentVar j.succ
  set si := laurentInvVar j.succ
  set Δ := t ^ 2 - s ^ 2
  have ht : t * ti = 1 := laurentVar_mul_laurentInvVar 0
  have hs : s * si = 1 := laurentVar_mul_laurentInvVar j.succ
  have h0s : (0 : Fin (r + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  have h0eq : (0 : Fin (r + 2)) = j.succ.succAbove 0 := (succAbove_succ_zero_eq j).symm
  set X := insertZeroVar j.succ (laurentDeriv 0 H)
  set Y := substZeroTo j.succ (laurentDeriv 0 H)
  set EX := insertZeroVar j.succ (laurentEulerDeriv 0 (laurentDeriv 0 H))
  set EY := substZeroTo j.succ (laurentEulerDeriv 0 (laurentDeriv 0 H))
  set A := (t ^ 2 - 2 + ti ^ 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1))
  set B := s * (s ^ 4 - 3 • s ^ 2 + 3 - si ^ 2)
  have hM' : Δ * M = (-1 / 16 : ℚ) • (A * X - B * Y) := mul_mergeLaurentOp_factor j hH
  have hME : Δ * mergeLaurentOp j (laurentEulerDeriv 0 H) =
      (-1 / 16 : ℚ) • (A * ((1 / 4 : ℚ) • ((3 • t ^ 2 + ti ^ 2) * X) + EX) -
        B * ((1 / 4 : ℚ) • ((3 • s ^ 2 + si ^ 2) * Y) + EY)) := by
    have h1 := mul_mergeLaurentOp_factor j (isOddOrConstInVar_zero_laurentEulerDeriv 0 hH)
    have hX' : insertZeroVar j.succ (laurentDeriv 0 (laurentEulerDeriv 0 H)) =
        (1 / 4 : ℚ) • ((3 • t ^ 2 + ti ^ 2) * X) + EX := by
      simp only [laurentDeriv_laurentEulerDeriv_same 0, map_add, map_mul, map_smul, map_nsmul,
        map_pow, insertZeroVar_laurentVar, insertZeroVar_laurentInvVar, ← h0eq,
        smul_mul_assoc]; rfl
    have hY' : substZeroTo j.succ (laurentDeriv 0 (laurentEulerDeriv 0 H)) =
        (1 / 4 : ℚ) • ((3 • s ^ 2 + si ^ 2) * Y) + EY := by
      simp only [laurentDeriv_laurentEulerDeriv_same 0, map_add, map_mul, map_smul, map_nsmul,
        map_pow, substZeroTo_laurentVar_zero, substZeroTo_laurentInvVar_zero,
        smul_mul_assoc]; rfl
    simpa only [hX', hY'] using h1
  have hE0_t2 : laurentEulerDeriv (0 : Fin (r + 2)) (t ^ 2) = (1 / 2 : ℚ) • (t ^ 4 - 1) :=
    laurentEulerDeriv_laurentVar_sq_same 0
  have hEs_s2 : laurentEulerDeriv j.succ (s ^ 2) = (1 / 2 : ℚ) • (s ^ 4 - 1) :=
    laurentEulerDeriv_laurentVar_sq_same j.succ
  have hE0_ti2 : laurentEulerDeriv (0 : Fin (r + 2)) (ti ^ 2) = (1 / 2 : ℚ) • (ti ^ 4 - 1) :=
    laurentEulerDeriv_laurentInvVar_sq_same 0
  have hE0_s : laurentEulerDeriv (0 : Fin (r + 2)) s = 0 := by
    rw [laurentEulerDeriv_laurentVar, ite_eq_right_iff.mpr fun h ↦ absurd h h0s]
  have hE0_si : laurentEulerDeriv (0 : Fin (r + 2)) si = 0 := by
    rw [laurentEulerDeriv_laurentInvVar, ite_eq_right_iff.mpr fun h ↦ absurd h h0s]
  have hEs_t : laurentEulerDeriv j.succ t = 0 := by
    rw [laurentEulerDeriv_laurentVar, ite_eq_right_iff.mpr fun h ↦ absurd h h0s.symm]
  have hEs_ti : laurentEulerDeriv j.succ ti = 0 := by
    rw [laurentEulerDeriv_laurentInvVar, ite_eq_right_iff.mpr fun h ↦ absurd h h0s.symm]
  have hEs_s : laurentEulerDeriv j.succ s = (1 / 4 : ℚ) • (s ^ 3 - si) := by
    rw [laurentEulerDeriv_laurentVar, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hEs_si : laurentEulerDeriv j.succ si = (1 / 4 : ℚ) • (si ^ 3 - s) := by
    rw [laurentEulerDeriv_laurentInvVar, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hEΔ : laurentEulerDeriv 0 Δ + laurentEulerDeriv j.succ Δ =
      (1 / 2 : ℚ) • ((t ^ 2 + s ^ 2) * Δ) := by
    have h0s2 : laurentEulerDeriv 0 (s ^ 2) = 0 := by rw [laurentEulerDeriv_pow, hE0_s]; simp
    have hst2 : laurentEulerDeriv j.succ (t ^ 2) = 0 := by rw [laurentEulerDeriv_pow, hEs_t]; simp
    rw [map_sub, map_sub, hE0_t2, h0s2, hst2, hEs_s2, sub_zero, zero_sub, ← sub_eq_add_neg,
      ← smul_sub]
    congr 1; dsimp [Δ]; ring
  have hE0_A : laurentEulerDeriv 0 A =
      (1 / 2 : ℚ) • ((t ^ 4 + ti ^ 4 - 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) +
        (t ^ 2 - 2 + ti ^ 2) * (s + 1) * (t ^ 4 - 1)) := by
    have h0s2 : laurentEulerDeriv (0 : Fin (r + 2)) (s ^ 2) = 0 := by
      rw [laurentEulerDeriv_pow, hE0_s]; simp
    dsimp [A]
    rw [laurentEulerDeriv_mul, map_add, map_sub, hE0_t2,
      show (2 : LaurentPoly (r + 2)) = ((2 : ℕ) : LaurentPoly (r + 2)) from rfl,
      laurentEulerDeriv_natCast, hE0_ti2, map_add, map_sub, laurentEulerDeriv_mul, hE0_s, h0s2,
      map_sub, hE0_t2, laurentEulerDeriv_one]
    simp only [sub_zero, zero_mul, zero_add, ← smul_add, smul_mul_assoc, mul_smul_comm]
    congr 1; ring
  have hEs_A : laurentEulerDeriv j.succ A =
      (1 / 4 : ℚ) • ((t ^ 2 - 2 + ti ^ 2) *
        (-2 * s * (s ^ 3 - si) + (s ^ 3 - si) * (t ^ 2 - 1))) := by
    have ht2 : laurentEulerDeriv j.succ (t ^ 2) = 0 := by rw [laurentEulerDeriv_pow, hEs_t]; simp
    have hti2 : laurentEulerDeriv j.succ (ti ^ 2) = 0 := by rw [laurentEulerDeriv_pow, hEs_ti]; simp
    dsimp [A]
    rw [laurentEulerDeriv_mul, map_add, map_sub, ht2,
      show (2 : LaurentPoly (r + 2)) = ((2 : ℕ) : LaurentPoly (r + 2)) from rfl,
      laurentEulerDeriv_natCast, hti2, sub_zero, add_zero, zero_mul, zero_add, map_add, map_sub,
      laurentEulerDeriv_mul, ht2, hEs_s2, hEs_s, map_sub, ht2, laurentEulerDeriv_one]
    simp only [zero_sub, sub_self, mul_zero, add_zero, smul_mul_assoc]
    rw [show (1 / 2 : ℚ) • (s ^ 4 - 1) = (1 / 4 : ℚ) • (2 * s * (s ^ 3 - si)) by
      have h2 : (1 / 2 : ℚ) = (1 / 4 : ℚ) * 2 := by norm_num
      rw [h2, mul_smul, qsmul_two_eq]; congr 1; linear_combination 2 * hs]
    rw [← smul_neg, ← smul_add, mul_smul_comm]; congr 1; ring
  have hE0_B : laurentEulerDeriv 0 B = 0 := by
    dsimp [B]
    rw [laurentEulerDeriv_mul, hE0_s, zero_mul, zero_add, map_sub, map_add, map_sub, map_nsmul,
      laurentEulerDeriv_pow, laurentEulerDeriv_pow, laurentEulerDeriv_pow, hE0_s, hE0_si,
      show (3 : LaurentPoly (r + 2)) = ((3 : ℕ) : LaurentPoly (r + 2)) from rfl,
      laurentEulerDeriv_natCast]
    simp
  have hEs_B : laurentEulerDeriv j.succ B =
      (1 / 4 : ℚ) • ((s ^ 3 - si) * (5 * s ^ 4 - 9 * s ^ 2 + 3 + si ^ 2)) := by
    dsimp [B]
    rw [laurentEulerDeriv_mul, hEs_s, map_sub, map_add, map_sub, map_nsmul, laurentEulerDeriv_pow,
      laurentEulerDeriv_pow, laurentEulerDeriv_pow, hEs_s, hEs_si,
      show (3 : LaurentPoly (r + 2)) = ((3 : ℕ) : LaurentPoly (r + 2)) from rfl,
      laurentEulerDeriv_natCast]
    simp only [Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, add_zero, nsmul_eq_mul, mul_smul_comm, smul_mul_assoc, qsmul_four_eq, qsmul_two_eq]
    rw [← smul_sub, ← smul_sub, mul_smul_comm, ← smul_add]
    congr 1; linear_combination (-2 * s ^ 2 * si - 2 * si ^ 3) * hs
  have hE_sum_ΔM : Δ * (laurentEulerDeriv 0 M + laurentEulerDeriv j.succ M) =
      laurentEulerDeriv 0 (Δ * M) + laurentEulerDeriv j.succ (Δ * M) -
        (1 / 2 : ℚ) • ((t ^ 2 + s ^ 2) * (Δ * M)) := by
    rw [laurentEulerDeriv_mul, laurentEulerDeriv_mul]
    have hgrp : laurentEulerDeriv 0 Δ * M + Δ * laurentEulerDeriv 0 M +
        (laurentEulerDeriv j.succ Δ * M + Δ * laurentEulerDeriv j.succ M) =
        (laurentEulerDeriv 0 Δ + laurentEulerDeriv j.succ Δ) * M +
          Δ * (laurentEulerDeriv 0 M + laurentEulerDeriv j.succ M) := by ring
    rw [hgrp, hEΔ, smul_mul_assoc, mul_assoc]; abel
  have hE0_ΔM : laurentEulerDeriv 0 (Δ * M) =
      (-1 / 16 : ℚ) • (laurentEulerDeriv 0 A * X + A * EX) := by
    have hE0_X : laurentEulerDeriv 0 X = EX := by
      dsimp [X, EX]; rw [h0eq, laurentEulerDeriv_insertZeroVar_succAbove]
    have hE0_Y : laurentEulerDeriv 0 Y = 0 :=
      laurentEulerDeriv_substZeroTo_zero j.succ (Fin.succ_ne_zero j) _
    rw [hM', map_smul, map_sub, laurentEulerDeriv_mul (F := A), laurentEulerDeriv_mul (F := B),
      hE0_X, hE0_B, hE0_Y]
    simp
  have hEs_ΔM : laurentEulerDeriv j.succ (Δ * M) =
      (-1 / 16 : ℚ) • (laurentEulerDeriv j.succ A * X -
        (laurentEulerDeriv j.succ B * Y + B * EY)) := by
    have hEs_X : laurentEulerDeriv j.succ X = 0 := laurentEulerDeriv_insertZeroVar_self j.succ _
    have hEs_Y : laurentEulerDeriv j.succ Y = EY := laurentEulerDeriv_substZeroTo_self j.succ _
    rw [hM', map_smul, map_sub, laurentEulerDeriv_mul (F := A), laurentEulerDeriv_mul (F := B),
      hEs_X, hEs_Y]
    simp
  have hbd : Δ * (2 • (quadPrefactor (r + 1) *
        ((-1 / 8 : ℚ) • (s + 1 - ti ^ 2 * (si + 1))) * X)) =
      (1 / 128 : ℚ) • ((Δ * (t ^ 4 - 3 • t ^ 2 + 3 - ti ^ 2) *
        (s + 1 - ti ^ 2 * (si + 1))) * X) := by
    rw [quadPrefactor_eq, show (2 : ℕ) • _ = (2 : ℚ) • _ by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul]]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    congr 1; norm_num
  apply sub_eq_zero.mp
  apply mul_t0_sq_sub_var_sq_eq_zero (Fin.succ_ne_zero j)
  change Δ * (-M - (1 / 2 : ℚ) • mergeLaurentOp j (laurentEulerDeriv 0 H) +
      (-1 / 8 : ℚ) • ((t ^ 2 - 2 + ti ^ 2) * M) +
      2 • (quadPrefactor (r + 1) * ((-1 / 8 : ℚ) • (s + 1 - ti ^ 2 * (si + 1))) * X) -
      (-1 / 2 : ℚ) • (eulerDerivCoeff (r + 1) * M +
        laurentEulerDeriv 0 M + laurentEulerDeriv j.succ M)) = 0
  rw [mul_sub, mul_add, mul_add, mul_sub, mul_neg, hbd, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, add_assoc (eulerDerivCoeff (r + 1) * M),
    mul_add Δ (eulerDerivCoeff (r + 1) * M), ← mul_assoc Δ (t ^ 2 - 2 + ti ^ 2) M,
    mul_comm Δ (t ^ 2 - 2 + ti ^ 2), mul_assoc (t ^ 2 - 2 + ti ^ 2) Δ M,
    ← mul_assoc Δ (eulerDerivCoeff (r + 1)) M, mul_comm Δ (eulerDerivCoeff (r + 1)),
    mul_assoc (eulerDerivCoeff (r + 1)) Δ M, hE_sum_ΔM, hE0_ΔM, hEs_ΔM, hM', hME, hE0_A,
    hEs_A, hEs_B, eulerDerivCoeff]
  exact merge_combine_xy A B X Y EX EY (3 • t ^ 2 + ti ^ 2) (3 • s ^ 2 + si ^ 2)
    (t ^ 2 - 2 + ti ^ 2) (Δ * (t ^ 4 - 3 • t ^ 2 + 3 - ti ^ 2) * (s + 1 - ti ^ 2 * (si + 1)))
    (t ^ 2 + s ^ 2)
    ((t ^ 4 + ti ^ 4 - 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) +
      (t ^ 2 - 2 + ti ^ 2) * (s + 1) * (t ^ 4 - 1))
    ((t ^ 2 - 2 + ti ^ 2) * (-2 * s * (s ^ 3 - si) + (s ^ 3 - si) * (t ^ 2 - 1)))
    ((s ^ 3 - si) * (5 * s ^ 4 - 9 * s ^ 2 + 3 + si ^ 2))
    (merge_coeff_X_id ht hs) (merge_coeff_Y_id ht hs)

/-- Combined Dilaton commutation identity for `mergeLaurentOp j` with spectator Euler derivations
and the genus-$0$ three-point boundary term absorbed into `dilatonDerivOp c`. -/
theorem dilatonDerivOp_mergeLaurentOp (c : ℚ) {r : ℕ} (j : Fin (r + 1))
    {H : LaurentPoly (r + 1)} (hH : IsOddOrConstInVar 0 H) :
    mergeLaurentOp j ((c - 1) • H -
        (1 / 2 : ℚ) • ∑ i : Fin (r + 1), laurentEulerDeriv i H) +
      (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) *
        mergeLaurentOp j H) +
      2 • (quadPrefactor (r + 1) *
        ((-1 / 8 : ℚ) • ((laurentVar j.succ + 1) -
          laurentInvVar 0 ^ 2 * (laurentInvVar j.succ + 1))) *
        insertZeroVar j.succ (laurentDeriv 0 H)) =
    dilatonDerivOp c (mergeLaurentOp j H) := by
  rw [mergeLaurentOp_sub, mergeLaurentOp_smul, mergeLaurentOp_smul, Fin.sum_univ_succ,
    mergeLaurentOp_add, mergeLaurentOp_sum, sub_smul, one_smul, smul_add]
  have hspec : ∑ a : Fin r, mergeLaurentOp j (laurentEulerDeriv a.succ H) =
      ∑ a : Fin r, laurentEulerDeriv (j.succ.succAbove a.succ) (mergeLaurentOp j H) :=
    Finset.sum_congr rfl fun a _ ↦ (laurentEulerDeriv_spectator_mergeLaurentOp j a hH).symm
  have hsum : ∑ i : Fin (r + 2), laurentEulerDeriv i (mergeLaurentOp j H) =
      laurentEulerDeriv j.succ (mergeLaurentOp j H) +
        (laurentEulerDeriv 0 (mergeLaurentOp j H) +
          ∑ a : Fin r, laurentEulerDeriv (j.succ.succAbove a.succ) (mergeLaurentOp j H)) := by
    rw [Fin.sum_univ_succAbove _ j.succ, Fin.sum_univ_succ, succAbove_succ_zero_eq]
  rw [hspec, dilatonDerivOp, hsum]
  have hcomm := mergeLaurentOp_dilaton_comm j hH
  have hre :
      c • mergeLaurentOp j H - mergeLaurentOp j H -
        ((1 / 2 : ℚ) • mergeLaurentOp j (laurentEulerDeriv 0 H) +
          (1 / 2 : ℚ) • ∑ a : Fin r,
            laurentEulerDeriv (j.succ.succAbove a.succ) (mergeLaurentOp j H)) +
        (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) * mergeLaurentOp j H) +
        2 • (quadPrefactor (r + 1) *
          ((-1 / 8 : ℚ) • ((laurentVar j.succ + 1) -
            laurentInvVar 0 ^ 2 * (laurentInvVar j.succ + 1))) *
          insertZeroVar j.succ (laurentDeriv 0 H)) =
      c • mergeLaurentOp j H +
        (-mergeLaurentOp j H - (1 / 2 : ℚ) • mergeLaurentOp j (laurentEulerDeriv 0 H) +
          (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) * mergeLaurentOp j H) +
          2 • (quadPrefactor (r + 1) *
            ((-1 / 8 : ℚ) • ((laurentVar j.succ + 1) -
              laurentInvVar 0 ^ 2 * (laurentInvVar j.succ + 1))) *
            insertZeroVar j.succ (laurentDeriv 0 H))) -
        (1 / 2 : ℚ) • ∑ a : Fin r,
          laurentEulerDeriv (j.succ.succAbove a.succ) (mergeLaurentOp j H) := by abel
  rw [hre, hcomm]
  simp only [smul_add]
  module

/-! ### 3. Evaluation-at-One Compatibility for Prefactors and Merging -/

/-- Evaluating the last variable at `1` after a `Finsupp.mapDomain` homomorphism that avoids the
last coordinate. -/
theorem laurentEvalVar_last_mapDomain_cast {a b : ℕ}
    (φ : LaurentPoly a →ₐ[ℚ] LaurentPoly (b + 1)) (ψ : LaurentPoly a →ₐ[ℚ] LaurentPoly b)
    (f : Fin a → Fin (b + 1)) (g : Fin a → Fin b)
    (hφ : ∀ e c, φ (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain f e) c)
    (hψ : ∀ e c, ψ (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain g e) c)
    (hfg : ∀ u, f u = (g u).castSucc) (A : LaurentPoly a) :
    laurentEvalVar (Fin.last b) 1 (φ A) = ψ A := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [hφ, hψ, laurentEvalVar_single, one_zpow, Units.val_one, mul_one]
    congr 1; ext x
    rw [Finsupp.comapDomain_apply, Fin.succAbove_last, show f = Fin.castSucc ∘ g from funext hfg,
      Finsupp.mapDomain_comp, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective b)]

/-- Evaluating the last variable at `1` commutes with an injective `Finsupp.mapDomain` homomorphism
that preserves the last coordinate. -/
theorem laurentEvalVar_last_mapDomain_last {a b : ℕ}
    (φ : LaurentPoly (a + 1) →ₐ[ℚ] LaurentPoly (b + 1)) (ψ : LaurentPoly a →ₐ[ℚ] LaurentPoly b)
    (f : Fin (a + 1) → Fin (b + 1)) (g : Fin a → Fin b)
    (hφ : ∀ e c, φ (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain f e) c)
    (hψ : ∀ e c, ψ (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain g e) c)
    (hfinj : Function.Injective f) (hginj : Function.Injective g)
    (hcast : ∀ u : Fin a, f u.castSucc = (g u).castSucc) (hlast : f (Fin.last a) = Fin.last b)
    (A : LaurentPoly (a + 1)) :
    laurentEvalVar (Fin.last b) 1 (φ A) = ψ (laurentEvalVar (Fin.last a) 1 A) := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [hφ, laurentEvalVar_single, laurentEvalVar_single, hψ]
    simp only [one_zpow, Units.val_one, mul_one]
    congr 1; ext x
    rw [Finsupp.comapDomain_apply, Fin.succAbove_last]
    by_cases hx : x ∈ Set.range g
    · obtain ⟨u, rfl⟩ := hx
      rw [← hcast u, Finsupp.mapDomain_apply_of_injective hfinj,
        Finsupp.mapDomain_apply_of_injective hginj, Finsupp.comapDomain_apply, Fin.succAbove_last]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hx, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨v, hv⟩
      cases v using Fin.lastCases with
      | last => rw [hlast] at hv; exact Fin.castSucc_ne_last x hv.symm
      | cast u => rw [hcast u] at hv; exact hx ⟨u, Fin.castSucc_injective _ hv⟩

/-- Evaluating the last variable of `quadPrefactor (m + 1)` at `1` gives `quadPrefactor m`. -/
theorem laurentEvalVar_last_quadPrefactor (m : ℕ) :
    laurentEvalVar (Fin.last (m + 1)) 1 (quadPrefactor (m + 1)) = quadPrefactor m := by
  have h0 : (0 : Fin (m + 2)) = (Fin.last (m + 1)).succAbove 0 := by simp
  rw [quadPrefactor_eq, quadPrefactor_eq, h0]
  simp only [map_smul, map_sub, map_add, map_pow, map_nsmul, map_ofNat,
    laurentEvalVar_laurentVar_succAbove, laurentEvalVar_laurentInvVar_succAbove]

private lemma laurentEvalVar_last_linPrefactor1 (m : ℕ) :
    laurentEvalVar (Fin.last (m + 1)) 1 (linPrefactor1 (m + 1)) = linPrefactor1 m := by
  have h0 : (0 : Fin (m + 2)) = (Fin.last (m + 1)).succAbove 0 := by simp
  rw [linPrefactor1_eq, linPrefactor1_eq, h0]
  simp only [map_smul, map_sub, map_add, map_pow, map_ofNat,
    laurentEvalVar_laurentVar_succAbove, laurentEvalVar_laurentInvVar_succAbove]

private lemma laurentEvalVar_last_qOp {m : ℕ} (H : LaurentPoly (m + 2)) :
    laurentEvalVar (Fin.last (m + 1)) 1 (qOp H) =
      qOp (laurentEvalVar (Fin.last (m + 1)) 1 H) := by
  have h0 : (0 : Fin (m + 2)) = (Fin.last (m + 1)).succAbove 0 := by simp
  rw [qOp_eq, qOp_eq]
  simp only [map_smul, map_mul, map_sub, map_add, map_pow, map_nsmul, map_ofNat]
  rw [h0, laurentEvalVar_laurentVar_succAbove, laurentEvalVar_laurentInvVar_succAbove,
    ← laurentDeriv_laurentEvalVar_succAbove]

private lemma succAbove_castSucc_succ_castSucc {r : ℕ} (j : Fin (r + 1)) (x : Fin (r + 1)) :
    j.castSucc.succ.succAbove x.castSucc = (j.succ.succAbove x).castSucc := by
  ext
  by_cases h : x.castSucc < j.succ
  · have h' : x.castSucc.castSucc < j.castSucc.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h']
  · have hle : j.succ ≤ x.castSucc := not_lt.mp h
    have hle' : j.castSucc.succ ≤ x.castSucc.castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hle ⊢; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']; simp

private lemma succAbove_castSucc_succ_last {r : ℕ} (j : Fin (r + 1)) :
    j.castSucc.succ.succAbove (Fin.last (r + 1)) = Fin.last (r + 2) := by
  ext; rw [Fin.succAbove_of_le_castSucc]
  · simp
  · simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega

private lemma laurentEvalVar_last_insertZeroVar {r : ℕ} (j : Fin (r + 1))
    (A : LaurentPoly (r + 2)) :
    laurentEvalVar (Fin.last (r + 2)) 1 (insertZeroVar j.castSucc.succ A) =
      insertZeroVar j.succ (laurentEvalVar (Fin.last (r + 1)) 1 A) :=
  laurentEvalVar_last_mapDomain_last (insertZeroVar j.castSucc.succ) (insertZeroVar j.succ)
    j.castSucc.succ.succAbove j.succ.succAbove (insertZeroVar_single _) (insertZeroVar_single _)
    j.castSucc.succ.succAbove_right_injective j.succ.succAbove_right_injective
    (succAbove_castSucc_succ_castSucc j) (succAbove_castSucc_succ_last j) A

private lemma laurentEvalVar_last_substZeroTo {r : ℕ} (j : Fin (r + 1))
    (A : LaurentPoly (r + 2)) :
    laurentEvalVar (Fin.last (r + 2)) 1 (substZeroTo j.castSucc.succ A) =
      substZeroTo j.succ (laurentEvalVar (Fin.last (r + 1)) 1 A) := by
  refine laurentEvalVar_last_mapDomain_last (substZeroTo j.castSucc.succ) (substZeroTo j.succ)
    (substZeroMap j.castSucc.succ) (substZeroMap j.succ) (substZeroTo_single _)
    (substZeroTo_single _) (substZeroMap_injective _) (substZeroMap_injective _) ?_ ?_ A
  · intro u
    cases u using Fin.cases with
    | zero => simp [Fin.castSucc_succ]
    | succ v =>
      rw [← Fin.succ_castSucc, substZeroMap_succ, substZeroMap_succ, Fin.succ_castSucc]
      exact succAbove_castSucc_succ_castSucc j v.succ
  · rw [← Fin.succ_last, substZeroMap_succ, Fin.succ_last, succAbove_castSucc_succ_last]

/-- Evaluating the last variable at `1` commutes with `mergeLaurentOp j.castSucc`. -/
theorem laurentEvalVar_last_mergeLaurentOp_castSucc {r : ℕ} (j : Fin (r + 1))
    {H : LaurentPoly (r + 2)} (hH : IsOddOrConstInVar 0 H) :
    laurentEvalVar (Fin.last (r + 2)) 1 (mergeLaurentOp j.castSucc H) =
      mergeLaurentOp j (laurentEvalVar (Fin.last (r + 1)) 1 H) := by
  have hodd : IsOddOrConstInVar 0 (laurentEvalVar (Fin.last (r + 1)) 1 H) := by
    have h0 : (Fin.last (r + 1)).succAbove (0 : Fin (r + 1)) = 0 := by simp
    exact isOddOrConstInVar_laurentEvalVar_succAbove (Fin.last (r + 1)) 1 0 (by simpa [h0] using hH)
  have h0 : (0 : Fin (r + 3)) = (Fin.last (r + 2)).succAbove 0 := by simp
  have hj : j.castSucc.succ = (Fin.last (r + 2)).succAbove j.succ := by simp [Fin.castSucc_succ]
  have h0' : (0 : Fin (r + 2)) = (Fin.last (r + 1)).succAbove 0 := by simp
  apply sub_eq_zero.mp
  apply mul_t0_sq_sub_var_sq_eq_zero (Fin.succ_ne_zero j)
  rw [mul_sub]
  have h1 := congrArg (laurentEvalVar (Fin.last (r + 2)) 1) (mul_mergeLaurentOp j.castSucc hH)
  simp only [map_mul, map_sub, map_pow] at h1
  rw [h0, hj, laurentEvalVar_laurentVar_succAbove, laurentEvalVar_laurentVar_succAbove,
    laurentEvalVar_last_linPrefactor1, ← hj, laurentEvalVar_last_insertZeroVar,
    laurentEvalVar_last_insertZeroVar, laurentEvalVar_last_substZeroTo, laurentEvalVar_last_qOp]
    at h1
  have hd : laurentEvalVar (Fin.last (r + 1)) 1 (laurentDeriv 0 H) =
      laurentDeriv 0 (laurentEvalVar (Fin.last (r + 1)) 1 H) := by
    rw [h0', ← laurentDeriv_laurentEvalVar_succAbove]
  rw [hd] at h1; rw [h1, mul_mergeLaurentOp j hodd, sub_self]

end PaperLib.CellGraph
