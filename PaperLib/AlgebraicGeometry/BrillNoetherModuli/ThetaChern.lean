module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.DiagonalRestriction
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic

/-!
# Theta Class Top Intersection and Brill–Noether Chern Roots

This module develops two algebraic pillars in `EvenCohom g n`:

1. **Theta top intersection**: decomposing `thetaClass g n = ∑ a : Fin g, thetaTerm g n a` with
   `(thetaTerm g n a) ^ 2 = 0`, we prove by induction via `topCoeff_mul_xClass` and `resPoint` that
   `topCoeff g n (thetaClass g n ^ n) = (n.factorial : ℚ) ^ 2 * (Nat.choose g n : ℚ)`
   (strictly positive whenever `n ≤ g`).
2. **Brill–Noether Chern roots**: defining `brillChernRoots g n : Fin (g + n) → EvenCohom g n`,
   we prove via telescoping sums that their power sums satisfy
   `∑ j, brillChernRoots g n j = -thetaClass g n` and
   `∑ j, brillChernRoots g n j ^ k = 0` for all `k ≥ 2`, and deduce via formal power-series
   differentiation that their complete homogeneous symmetric functions satisfy
   `PowerSeries.coeff m (∏ j, geomSeries (brillChernRoots g n j)) =
     (1 / (m.factorial : ℚ)) • (-thetaClass g n) ^ m`.

## Main declarations

In `AlgebraicGeometry.BrillNoetherModuli.CurvePowerCohom`:

* `eSum`, `fSum`, `thetaTermVal`, `thetaTerm`, `thetaTerm_sq`, `thetaClass_eq_sum_thetaTerm`:
  square-zero decomposition of `thetaClass g n` into `g` summands.
* `AvoidsIndex`, `avoidsIndex_one`, `not_avoidsIndex_eSum`,
  `exists_avoidsIndex_and_not_avoidsIndex`: index-avoidance predicate with closure lemmas and
  nontrivial positive/negative witnesses.
* `topCoeff_prod_thetaTerm`, `topCoeff_thetaClass_pow`, `topCoeff_thetaClass_pow_pos`:
  top-degree theta intersection formula `(n!)^2 * Nat.choose g n` and positivity for `n ≤ g`.
* `brillChernRoots`, `sum_brillChernRoots`, `sum_brillChernRoots_pow`:
  formal Brill–Noether Chern roots and their power-sum identities.
* `geomSeries`, `coeff_prod_geomSeries_of_powerSums`, `coeff_prod_geomSeries_brillChernRoots`:
  power-series exponential identity and complete homogeneous symmetric functions of
  `brillChernRoots g n`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherModuli

open scoped BigOperators

namespace CurvePowerCohom

variable {g n : ℕ}

/-! ### Decomposition of `thetaClass` into square-zero summands -/

/-- Sum of degree-1 classes $e_{i,a}$ over all factors $i \in \mathrm{Fin}\, n$. -/
def eSum (g n : ℕ) (a : Fin g) : CurvePowerCohom g n :=
  ∑ i : Fin n, singleElem i (BasisH.e a)

/-- Sum of degree-1 classes $f_{i,a}$ over all factors $i \in \mathrm{Fin}\, n$. -/
def fSum (g n : ℕ) (a : Fin g) : CurvePowerCohom g n :=
  ∑ i : Fin n, singleElem i (BasisH.f a)

/-- `eSum g n a` is homogeneous of degree `1` in `CurvePowerCohom g n`. -/
lemma isHomog_eSum (g n : ℕ) (a : Fin g) : (eSum g n a).IsHomog 1 :=
  isHomog_sum _ _ fun i _ ↦ isHomog_singleElem i (BasisH.e a)

/-- `fSum g n a` is homogeneous of degree `1` in `CurvePowerCohom g n`. -/
lemma isHomog_fSum (g n : ℕ) (a : Fin g) : (fSum g n a).IsHomog 1 :=
  isHomog_sum _ _ fun i _ ↦ isHomog_singleElem i (BasisH.f a)

/-- `eSum g n a` has square zero by graded anticommutativity of degree-`1` classes. -/
lemma eSum_mul_eSum (g n : ℕ) (a : Fin g) : eSum g n a * eSum g n a = 0 := by
  have h := mul_anticomm_of_isHomog_one (isHomog_eSum g n a) (isHomog_eSum g n a)
  ext w
  have hw := congrArg (fun x : CurvePowerCohom g n ↦ x.coeff w) h
  simp only [neg_coeff] at hw
  simp only [zero_coeff]
  linarith

/-- Raw $a$-th summand of the theta class: $(\sum_i e_{i,a})(\sum_j f_{j,a})$. -/
def thetaTermVal (g n : ℕ) (a : Fin g) : CurvePowerCohom g n :=
  eSum g n a * fSum g n a

/-- `thetaTermVal g n a` is homogeneous of degree `2` in `CurvePowerCohom g n`. -/
lemma isHomog_thetaTermVal (g n : ℕ) (a : Fin g) : (thetaTermVal g n a).IsHomog 2 :=
  isHomog_mul (isHomog_eSum g n a) (isHomog_fSum g n a)

/-- The $a$-th summand $\theta_{n,a} \in \mathrm{EvenCohom}(g, n)$ of $\theta_n$. -/
def thetaTerm (g n : ℕ) (a : Fin g) : EvenCohom g n :=
  ⟨thetaTermVal g n a, isEven_of_isHomog_even (d := 2) rfl (isHomog_thetaTermVal g n a)⟩

/-- Each theta summand `thetaTerm g n a` has square zero in `EvenCohom g n`. -/
lemma thetaTerm_sq (g n : ℕ) (a : Fin g) : thetaTerm g n a ^ 2 = 0 := by
  apply EvenCohom.ext
  rw [pow_two, EvenCohom.mul_val]
  change (eSum g n a * fSum g n a) * (eSum g n a * fSum g n a) = 0
  have hfe := mul_anticomm_of_isHomog_one (isHomog_fSum g n a) (isHomog_eSum g n a)
  rw [mul_assoc, ← mul_assoc (fSum g n a), hfe, neg_mul, mul_neg, neg_eq_zero,
    ← mul_assoc, ← mul_assoc, eSum_mul_eSum, zero_mul, zero_mul]

/-- Decomposition of `thetaClass g n` as the sum of the `g` square-zero summands
`thetaTerm g n a`. -/
lemma thetaClass_eq_sum_thetaTerm (g n : ℕ) :
    thetaClass g n = ∑ a : Fin g, thetaTerm g n a := by
  apply EvenCohom.ext
  rw [EvenCohom.val_sum]
  change (g : ℚ) • (sClass g n).val -
      (∑ i : Fin n, ∑ j : Fin n, if i < j then gammaClass i j else 0).val =
      ∑ a : Fin g, thetaTermVal g n a
  have hgamma_sum :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then gammaClass (g := g) i j else 0).val =
      ∑ a : Fin g, ∑ i : Fin n, ∑ j : Fin n,
        if i < j then
          (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
            singleElem i (BasisH.f a) * singleElem j (BasisH.e a))
        else 0 := by
    rw [EvenCohom.val_sum]
    simp_rw [EvenCohom.val_sum]
    have hinner : ∀ i j : Fin n,
        (if i < j then gammaClass (g := g) i j else 0).val =
        ∑ a : Fin g, if i < j then
          (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
            singleElem i (BasisH.f a) * singleElem j (BasisH.e a))
        else 0 := by
      intro i j
      by_cases hij : i < j
      · rw [ite_eq_left hij]
        simp_rw [ite_eq_left hij]
        change gammaVal i j = _
        rw [gammaVal_def, ite_eq_right (ne_of_lt hij)]
      · rw [ite_eq_right hij]
        simp_rw [ite_eq_right hij]
        simp
    simp_rw [hinner]
    have hswap1 : ∀ i : Fin n,
        (∑ j : Fin n, ∑ a : Fin g, if i < j then
          (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
            singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) else 0) =
        ∑ a : Fin g, ∑ j : Fin n, if i < j then
          (-(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) +
            singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) else 0 :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
  rw [hgamma_sum]
  have hs_sum : (g : ℚ) • (sClass g n).val = ∑ _a : Fin g, (sClass g n).val := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hs_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [thetaTermVal, eSum, fSum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) =
      (xClass i).val +
        (∑ j : Fin n, if i < j then singleElem i (BasisH.e a) * singleElem j (BasisH.f a) else 0) +
        (∑ j : Fin n,
          if j < i then singleElem i (BasisH.e a) * singleElem j (BasisH.f a) else 0) := by
    intro i
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hdiag : (xClass i).val =
        ∑ j : Fin n,
          if i = j then singleElem i (BasisH.e a) * singleElem j (BasisH.f a) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [singleElem_e_mul_f_same]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs : (∑ i : Fin n, (xClass (g := g) i).val) = (sClass g n).val := by
    rw [sClass_def, EvenCohom.val_sum]
  rw [hs]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
          if j < i then singleElem i (BasisH.e a) * singleElem j (BasisH.f a) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then -(singleElem i (BasisH.f a) * singleElem j (BasisH.e a)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · exact mul_anticomm_of_isHomog_one
        (isHomog_singleElem j (BasisH.e a)) (isHomog_singleElem i (BasisH.f a))
    · rfl
  rw [hswap, add_assoc, ← Finset.sum_add_distrib]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · abel
  · simp

/-- Point restriction at factor `i` maps `eSum g (n + 1) a` to `eSum g n a`. -/
lemma resPointVal_eSum (i : Fin (n + 1)) (a : Fin g) :
    resPointVal i (eSum g (n + 1) a) = eSum g n a := by
  rw [eSum, eSum, resPointVal_sum, Fin.sum_univ_succAbove _ i,
    resPointVal_singleElem_self i (BasisH.e a) (by simp), zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ resPointVal_singleElem_succAbove i k (BasisH.e a)

/-- Point restriction at factor `i` maps `fSum g (n + 1) a` to `fSum g n a`. -/
lemma resPointVal_fSum (i : Fin (n + 1)) (a : Fin g) :
    resPointVal i (fSum g (n + 1) a) = fSum g n a := by
  rw [fSum, fSum, resPointVal_sum, Fin.sum_univ_succAbove _ i,
    resPointVal_singleElem_self i (BasisH.f a) (by simp), zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ resPointVal_singleElem_succAbove i k (BasisH.f a)

/-- Point restriction at factor `i` maps `thetaTerm g (n + 1) a` to `thetaTerm g n a`. -/
lemma resPoint_thetaTerm (i : Fin (n + 1)) (a : Fin g) :
    resPoint i (thetaTerm g (n + 1) a) = thetaTerm g n a := by
  apply EvenCohom.ext
  change resPointVal i (eSum g (n + 1) a * fSum g (n + 1) a) = eSum g n a * fSum g n a
  rw [resPointVal_mul, resPointVal_eSum, resPointVal_fSum]

/-! ### Top coefficient of products of `thetaTerm` and `thetaClass ^ n` -/

/-- Predicate asserting that no basis word containing `e a` or `f a` appears with nonzero
coefficient in `α`. -/
def AvoidsIndex (a : Fin g) (α : CurvePowerCohom g n) : Prop :=
  ∀ w : Fin n → BasisH g, (∃ r : Fin n, w r = BasisH.e a ∨ w r = BasisH.f a) → α.coeff w = 0

/-- Zero trivially avoids every cohomology index `a : Fin g`. -/
lemma avoidsIndex_zero (a : Fin g) : AvoidsIndex a (0 : CurvePowerCohom g n) :=
  fun _ _ ↦ rfl

/-- The identity `1 : CurvePowerCohom g n` avoids every cohomology index `a : Fin g`. -/
lemma avoidsIndex_one (a : Fin g) : AvoidsIndex a (1 : CurvePowerCohom g n) := by
  intro w ⟨r, hr⟩
  rw [one_coeff, ite_eq_right]
  intro h
  have := congrFun h r
  rcases hr with h1 | h1 <;> simp [h1] at this

/-- For `0 < n` and any `a : Fin g`, `eSum g n a` does not avoid index `a`. -/
lemma not_avoidsIndex_eSum {g n : ℕ} (hn : 0 < n) (a : Fin g) :
    ¬ AvoidsIndex a (eSum g n a) := by
  intro h
  let i₀ : Fin n := ⟨0, hn⟩
  have hzero : (eSum g n a).coeff (singleWord i₀ (BasisH.e a)) = 0 :=
    h (singleWord i₀ (BasisH.e a)) ⟨i₀, Or.inl (singleWord_apply_self i₀ (BasisH.e a))⟩
  have hone : (eSum g n a).coeff (singleWord i₀ (BasisH.e a)) = 1 := by
    rw [eSum, sum_coeff, Finset.sum_eq_single i₀]
    · simp [singleElem_coeff]
    · intro i _ hi
      rw [singleElem_coeff, ite_eq_right]
      intro heq
      have hval := congrFun heq i₀
      rw [singleWord_apply_self, singleWord_apply_ne _ (Ne.symm hi)] at hval
      cases hval
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  exact one_ne_zero (hone.symm.trans hzero)

/-- Non-vacuity and non-tautology witness for `AvoidsIndex`: for any `0 < n` and `a : Fin g`,
`CurvePowerCohom g n` is nontrivial and contains both an element avoiding `a` (`1`) and an element
failing `AvoidsIndex a` (`eSum g n a`). -/
theorem exists_avoidsIndex_and_not_avoidsIndex {g n : ℕ} (hn : 0 < n) (a : Fin g) :
    Nontrivial (CurvePowerCohom g n) ∧
      (∃ α : CurvePowerCohom g n, AvoidsIndex a α) ∧
      (∃ β : CurvePowerCohom g n, ¬ AvoidsIndex a β) :=
  ⟨⟨1, eSum g n a, fun h ↦ not_avoidsIndex_eSum hn a (h ▸ avoidsIndex_one a)⟩,
    ⟨1, avoidsIndex_one a⟩, ⟨eSum g n a, not_avoidsIndex_eSum hn a⟩⟩

/-- `AvoidsIndex a` is closed under addition. -/
lemma avoidsIndex_add {a : Fin g} {α β : CurvePowerCohom g n}
    (hα : AvoidsIndex a α) (hβ : AvoidsIndex a β) : AvoidsIndex a (α + β) := by
  intro w hw
  rw [add_coeff, hα w hw, hβ w hw, add_zero]

/-- `AvoidsIndex a` is closed under finite sums. -/
lemma avoidsIndex_sum {ι : Type*} {a : Fin g} (s : Finset ι) (f : ι → CurvePowerCohom g n)
    (hf : ∀ x ∈ s, AvoidsIndex a (f x)) : AvoidsIndex a (∑ x ∈ s, f x) := by
  intro w hw
  rw [sum_coeff]
  exact Finset.sum_eq_zero fun x hx ↦ hf x hx w hw

/-- `AvoidsIndex a` is closed under multiplication in `CurvePowerCohom g n`. -/
lemma avoidsIndex_mul {a : Fin g} {α β : CurvePowerCohom g n}
    (hα : AvoidsIndex a α) (hβ : AvoidsIndex a β) : AvoidsIndex a (α * β) := by
  intro w ⟨r, hr⟩
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hwm : wordMulCoeff u v w = 0
  · rw [hwm, mul_zero]
  · have hmul : BasisH.mulCoeff (u r) (v r) (w r) ≠ 0 := by
      intro h0
      exact hwm (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r) h0))
    rcases hr with he | hf
    · rw [he] at hmul
      have hcases : u r = BasisH.e a ∨ v r = BasisH.e a := by
        cases hur : u r <;> cases hvr : v r <;> simp_all
      rcases hcases with hu | hv
      · rw [hα u ⟨r, Or.inl hu⟩, zero_mul, zero_mul]
      · rw [hβ v ⟨r, Or.inl hv⟩, mul_zero, zero_mul]
    · rw [hf] at hmul
      have hcases : u r = BasisH.f a ∨ v r = BasisH.f a := by
        cases hur : u r <;> cases hvr : v r <;> simp_all
      rcases hcases with hu | hv
      · rw [hα u ⟨r, Or.inr hu⟩, zero_mul, zero_mul]
      · rw [hβ v ⟨r, Or.inr hv⟩, mul_zero, zero_mul]

/-- `singleElem i (BasisH.e b)` avoids index `a` whenever `a ≠ b`. -/
lemma avoidsIndex_singleElem_e_of_ne {a b : Fin g} (hab : a ≠ b) (i : Fin n) :
    AvoidsIndex a (singleElem i (BasisH.e b)) := by
  intro w ⟨r, hr⟩
  rw [singleElem_def, basis_coeff, ite_eq_right]
  rintro rfl
  by_cases hri : r = i
  · subst hri
    rcases hr with h1 | h1 <;> simp [hab.symm] at h1
  · rcases hr with h1 | h1 <;>
      simp [singleWord_def, Function.update_of_ne hri] at h1

/-- `singleElem i (BasisH.f b)` avoids index `a` whenever `a ≠ b`. -/
lemma avoidsIndex_singleElem_f_of_ne {a b : Fin g} (hab : a ≠ b) (i : Fin n) :
    AvoidsIndex a (singleElem i (BasisH.f b)) := by
  intro w ⟨r, hr⟩
  rw [singleElem_def, basis_coeff, ite_eq_right]
  rintro rfl
  by_cases hri : r = i
  · subst hri
    rcases hr with h1 | h1 <;> simp [hab.symm] at h1
  · rcases hr with h1 | h1 <;>
      simp [singleWord_def, Function.update_of_ne hri] at h1

/-- The underlying class of `thetaTerm g n b` avoids index `a` whenever `a ≠ b`. -/
lemma avoidsIndex_thetaTerm_of_ne {a b : Fin g} (hab : a ≠ b) :
    AvoidsIndex a (thetaTerm g n b).val :=
  avoidsIndex_mul
    (avoidsIndex_sum _ _ fun i _ ↦ avoidsIndex_singleElem_e_of_ne hab i)
    (avoidsIndex_sum _ _ fun j _ ↦ avoidsIndex_singleElem_f_of_ne hab j)

/-- A finite product of `thetaTerm g n b` over `b ∈ S` avoids any index `a ∉ S`. -/
lemma avoidsIndex_prod_thetaTerm {a : Fin g} {S : Finset (Fin g)} (ha : a ∉ S) :
    AvoidsIndex a (∏ b ∈ S, thetaTerm g n b).val := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact avoidsIndex_one a
  | insert b S hb ih =>
    rw [Finset.prod_insert hb, EvenCohom.mul_val]
    have hab : a ≠ b := fun e ↦ ha (e ▸ Finset.mem_insert_self b S)
    have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
    exact avoidsIndex_mul (avoidsIndex_thetaTerm_of_ne hab) (ih haS)

/-- For distinct factors `i ≠ j` and any `β` avoiding index `a`, the top-word coefficient of
`(singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) * β` vanishes. -/
lemma singleElem_e_mul_singleElem_f_mul_topWord_eq_zero {a : Fin g} {i j : Fin n} (hij : i ≠ j)
    {β : CurvePowerCohom g n} (hβ : AvoidsIndex a β) :
    ((singleElem i (BasisH.e a) * singleElem j (BasisH.f a)) * β).coeff (topWord g n) = 0 := by
  rw [mul_assoc, mul_coeff]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hu : u = singleWord i (BasisH.e a)
  · subst hu
    by_cases hvi : v i = BasisH.f a
    · have hγ : (singleElem j (BasisH.f a) * β).coeff v = 0 := by
        rw [mul_coeff]
        refine Finset.sum_eq_zero fun u' _ ↦ Finset.sum_eq_zero fun v' _ ↦ ?_
        by_cases hu' : u' = singleWord j (BasisH.f a)
        · subst hu'
          by_cases hv'i : v' i = BasisH.f a
          · rw [hβ v' ⟨i, Or.inr hv'i⟩, mul_zero, zero_mul]
          · have hwm : wordMulCoeff (singleWord j (BasisH.f a)) v' v = 0 := by
              refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
              simp [singleWord_def, Function.update_of_ne hij, hvi, hv'i]
            rw [hwm, mul_zero]
        · simp [singleElem_def, basis_coeff, hu']
      rw [hγ, mul_zero, zero_mul]
    · have hwm : wordMulCoeff (singleWord i (BasisH.e a)) v (topWord g n) = 0 := by
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
        simp only [singleWord_def, Function.update_self, topWord_apply]
        cases h : v i with
        | one => simp
        | top => simp
        | e b => simp
        | f b =>
          rw [BasisH.mulCoeff_e_f_top, ite_eq_right]
          intro heq
          exact hvi (h.trans (congrArg BasisH.f heq.symm))
      rw [hwm, mul_zero]
  · simp [singleElem_def, basis_coeff, hu]

/-- Multiplying a class `β` that avoids index `a` by `thetaTerm g (n + 1) a` reduces its top
coefficient to the sum of top coefficients of its point restrictions `resPoint i β`. -/
lemma topCoeff_thetaTerm_mul_of_avoidsIndex {a : Fin g} {β : EvenCohom g (n + 1)}
    (hβ : AvoidsIndex a β.val) :
    topCoeff g (n + 1) (thetaTerm g (n + 1) a * β) =
      ∑ i : Fin (n + 1), topCoeff g n (resPoint i β) := by
  rw [topCoeff_apply, EvenCohom.mul_val]
  change ((eSum g (n + 1) a * fSum g (n + 1) a) * β.val).coeff (topWord g (n + 1)) = _
  rw [eSum, fSum, Finset.sum_mul, Finset.sum_mul, sum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, sum_coeff, Finset.sum_eq_single i]
  · rw [singleElem_e_mul_f_same, ite_eq_left rfl, ← EvenCohom.mul_val, ← topCoeff_apply,
      topCoeff_mul_xClass]
  · intro j _ hji
    exact singleElem_e_mul_singleElem_f_mul_topWord_eq_zero (Ne.symm hji) hβ
  · intro h; exact absurd (Finset.mem_univ i) h

/-- For any `n`-element subset `T : Finset (Fin g)`, the top coefficient of
`∏ a ∈ T, thetaTerm g n a` equals `n!`. -/
lemma topCoeff_prod_thetaTerm :
    ∀ (n : ℕ) (T : Finset (Fin g)), T.card = n →
      topCoeff g n (∏ a ∈ T, thetaTerm g n a) = (n.factorial : ℚ)
  | 0, T, hT => by
    have hTe : T = ∅ := Finset.card_eq_zero.mp hT
    subst hTe
    rw [Finset.prod_empty, topCoeff_one_zero, Nat.factorial_zero, Nat.cast_one]
  | n + 1, T, hT => by
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    have hT_eq : T = insert a (T.erase a) := (Finset.insert_erase ha).symm
    have hS_card : (T.erase a).card = n := by
      rw [Finset.card_erase_of_mem ha, hT]; simp
    rw [hT_eq, Finset.prod_insert (Finset.notMem_erase a T),
      topCoeff_thetaTerm_mul_of_avoidsIndex (avoidsIndex_prod_thetaTerm (Finset.notMem_erase a T))]
    have hres : ∀ i : Fin (n + 1),
        resPoint i (∏ b ∈ T.erase a, thetaTerm g (n + 1) b) =
        ∏ b ∈ T.erase a, thetaTerm g n b := by
      intro i
      rw [map_prod]
      exact Finset.prod_congr rfl fun b _ ↦ resPoint_thetaTerm i b
    simp_rw [hres, topCoeff_prod_thetaTerm n (T.erase a) hS_card]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

/-- Expansion of $(\sum_{a \in s} f(a))^k$ when $f(a)^2 = 0$ for all $a \in s$. -/
lemma sum_pow_of_sq_eq_zero {α R : Type*} [CommRing R]
    (s : Finset α) (f : α → R) (hsq : ∀ a ∈ s, f a ^ 2 = 0) :
    ∀ k : ℕ, (∑ a ∈ s, f a) ^ k =
      (k.factorial : ℕ) • ∑ T ∈ s.powersetCard k, ∏ a ∈ T, f a
  | 0 => by simp
  | k + 1 => by
    classical
    rw [pow_succ, sum_pow_of_sq_eq_zero s f hsq k, _root_.smul_mul_assoc, Finset.sum_mul,
      Nat.factorial_succ, mul_comm (k + 1), mul_smul]
    congr 1
    have hstep :
        (∑ T ∈ s.powersetCard k, (∏ a ∈ T, f a) * ∑ a ∈ s, f a) =
        ∑ T ∈ s.powersetCard k, ∑ a ∈ s \ T, ∏ b ∈ insert a T, f b := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.mul_sum]
      have hsplit : (∑ a ∈ s, (∏ b ∈ T, f b) * f a) =
          (∑ a ∈ s \ T, (∏ b ∈ T, f b) * f a) + ∑ a ∈ s ∩ T, (∏ b ∈ T, f b) * f a := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s T), Finset.sdiff_union_inter]
      rw [hsplit]
      have hzero : ∑ a ∈ s ∩ T, (∏ b ∈ T, f b) * f a = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have has : a ∈ s := (Finset.mem_inter.mp ha).1
        have haT : a ∈ T := (Finset.mem_inter.mp ha).2
        rw [← Finset.mul_prod_erase T f haT]
        calc f a * (∏ b ∈ T.erase a, f b) * f a
            = f a ^ 2 * ∏ b ∈ T.erase a, f b := by ring
          _ = 0 := by rw [hsq a has, zero_mul]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.prod_insert (Finset.mem_sdiff.mp ha).2, mul_comm]
    rw [hstep]
    have hdouble :
        (k + 1) • (∑ U ∈ s.powersetCard (k + 1), ∏ b ∈ U, f b) =
        ∑ U ∈ s.powersetCard (k + 1), ∑ _a ∈ U, ∏ b ∈ U, f b := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hU).2]
    rw [hdouble, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩)
      (fun q _ ↦ ⟨q.1.erase q.2, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro ⟨T, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
      refine ⟨⟨Finset.insert_subset hp.2.1 hp.1.1, ?_⟩, Finset.mem_insert_self a T⟩
      rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]
    · intro ⟨U, a⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq ⊢
      refine ⟨⟨(Finset.erase_subset a U).trans hq.1.1, ?_⟩,
        hq.1.1 hq.2, Finset.notMem_erase a U⟩
      rw [Finset.card_erase_of_mem hq.2, hq.1.2]; simp
    · intro ⟨T, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_sdiff] at hp
      exact Sigma.ext (Finset.erase_insert hp.2.2) (heq_of_eq rfl)
    · intro ⟨U, a⟩ hq
      simp only [Finset.mem_sigma] at hq
      exact Sigma.ext (Finset.insert_erase hq.2) (heq_of_eq rfl)
    · intro ⟨T, a⟩ _; rfl

/-- Fundamental theta intersection number on $C^n$:
$\mathrm{top}_n(\theta_n^n) = (n!)^2 \binom{g}{n}$. -/
theorem topCoeff_thetaClass_pow (g n : ℕ) :
    topCoeff g n (thetaClass g n ^ n) = (n.factorial : ℚ) ^ 2 * (Nat.choose g n : ℚ) := by
  rw [thetaClass_eq_sum_thetaTerm,
    sum_pow_of_sq_eq_zero Finset.univ (thetaTerm g n) (fun a _ ↦ thetaTerm_sq g n a) n,
    ← Nat.cast_smul_eq_nsmul ℚ, map_smul, map_sum]
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin g)).powersetCard n,
      topCoeff g n (∏ a ∈ T, thetaTerm g n a) = (n.factorial : ℚ) :=
    fun T hT ↦ topCoeff_prod_thetaTerm n T (Finset.mem_powersetCard.mp hT).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Positivity of the top-degree theta intersection number `topCoeff g n (thetaClass g n ^ n)`
whenever `n ≤ g`. -/
theorem topCoeff_thetaClass_pow_pos {g n : ℕ} (hng : n ≤ g) :
    0 < topCoeff g n (thetaClass g n ^ n) := by
  rw [topCoeff_thetaClass_pow]
  have hf : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hc : (0 : ℚ) < (Nat.choose g n : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos hng)
  positivity

/-! ### Brill–Noether Chern roots and power-sum identities -/

/-- The `g + n` formal Chern roots of the twisted universal Brill–Noether bundle $\mathcal{E}'_n$
in `EvenCohom g n`:
- For `j < g`: $-s_n$.
- For `j = g + m` ($0 \le m < n$): $m x_m - \sum_{k > m} x_k + \sum_{k < m} \gamma_{k,m}$. -/
def brillChernRoots (g n : ℕ) (j : Fin (g + n)) : EvenCohom g n :=
  if h : j.val < g then -sClass g n
  else
    let m : Fin n := ⟨j.val - g, by omega⟩
    (m.val : ℚ) • xClass m - (∑ k : Fin n, if m < k then xClass k else 0) +
      ∑ k : Fin n, if k < m then gammaClass k m else 0

/-- Evaluation of `brillChernRoots g n j` on the first `g` indices `j.val < g`, returning
`-sClass g n`. -/
@[simp]
lemma brillChernRoots_of_lt {g n : ℕ} {j : Fin (g + n)} (h : j.val < g) :
    brillChernRoots g n j = -sClass g n :=
  dite_eq_left h

/-- Evaluation of `brillChernRoots g n j` on the trailing `n` indices `¬ j.val < g`. -/
lemma brillChernRoots_of_not_lt {g n : ℕ} {j : Fin (g + n)} (h : ¬ j.val < g) :
    brillChernRoots g n j =
      let m : Fin n := ⟨j.val - g, by omega⟩
      (m.val : ℚ) • xClass m - (∑ k : Fin n, if m < k then xClass k else 0) +
        ∑ k : Fin n, if k < m then gammaClass k m else 0 :=
  dite_eq_right h

/-- Tail sum $\sum_{k \ge r} x_k$ in `EvenCohom g n`. -/
private def tailS (g n : ℕ) (r : ℕ) : EvenCohom g n :=
  ∑ k : Fin n, if r ≤ k.val then xClass k else 0

/-- Prefix theta class $g \sum_{k < r} x_k - \sum_{a < b < r} \gamma_{a,b}$ in `EvenCohom g n`. -/
private def prefixTheta (g n : ℕ) (r : ℕ) : EvenCohom g n :=
  (g : ℚ) • (∑ k : Fin n, if k.val < r then xClass k else 0) -
    ∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b.val < r then gammaClass a b else 0

/-- Cross-class sum $B_m = \sum_{k < m} \gamma_{k, m}$ in `EvenCohom g n`. -/
private def crossB (g n : ℕ) (m : Fin n) : EvenCohom g n :=
  ∑ k : Fin n, if k < m then gammaClass k m else 0

private lemma tailS_zero (g n : ℕ) : tailS g n 0 = sClass g n := by
  simp [tailS, sClass_def]

private lemma tailS_self (g n : ℕ) : tailS g n n = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [ite_eq_right (not_le.mpr k.isLt)]

private lemma tailS_succ (g n : ℕ) (m : Fin n) :
    tailS g n m.val = xClass m + tailS g n (m.val + 1) := by
  rw [tailS, tailS]
  have hxm : xClass (g := g) m = ∑ k : Fin n, if k = m then xClass k else 0 := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ m) h
  rw [hxm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · have h1 : ¬ m.val ≤ k.val := not_le.mpr hlt
    have h2 : ¬ m.val + 1 ≤ k.val := by omega
    simp [h1, h2, ne_of_lt hlt]
  · simp
  · have h1 : m.val ≤ k.val := le_of_lt hgt
    have h2 : m.val + 1 ≤ k.val := hgt
    simp [h1, h2, ne_of_gt hgt]

private lemma tailS_succ_eq (g n : ℕ) (m : Fin n) :
    tailS g n (m.val + 1) = ∑ k : Fin n, if m < k then xClass k else 0 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : m.val + 1 ≤ k.val ↔ m < k := by
    rw [Fin.lt_def]; omega
  simp [hiff]

private lemma prefixTheta_zero (g n : ℕ) : prefixTheta g n 0 = 0 := by
  simp [prefixTheta]

private lemma prefixTheta_succ_sub (g n : ℕ) (m : Fin n) :
    prefixTheta g n (m.val + 1) - prefixTheta g n m.val =
      (g : ℚ) • xClass m - crossB g n m := by
  rw [prefixTheta, prefixTheta, crossB]
  have hs : (∑ k : Fin n, if k.val < m.val + 1 then xClass (g := g) k else 0) -
      (∑ k : Fin n, if k.val < m.val then xClass k else 0) = xClass m := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      have hne : k.val ≠ m.val := fun e ↦ hk (Fin.ext e)
      by_cases hlt : k.val < m.val
      · have hlt' : k.val < m.val + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ k.val < m.val + 1 := by omega
        simp [hlt, hlt']
    · intro h; exact absurd (Finset.mem_univ m) h
  have hγ :
      (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b.val < m.val + 1 then gammaClass (g := g) a b else 0) -
      (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b.val < m.val then gammaClass a b else 0) =
      ∑ a : Fin n, if a < m then gammaClass a m else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      have hne : b.val ≠ m.val := fun e ↦ hb (Fin.ext e)
      by_cases hlt : b.val < m.val
      · have hlt' : b.val < m.val + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ b.val < m.val + 1 := by omega
        simp [hlt, hlt']
    · intro h; exact absurd (Finset.mem_univ m) h
  calc _ = (g : ℚ) • ((∑ k : Fin n, if k.val < m.val + 1 then xClass k else 0) -
            (∑ k : Fin n, if k.val < m.val then xClass k else 0)) -
          ((∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b.val < m.val + 1 then gammaClass a b else 0) -
            (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b.val < m.val then gammaClass a b else 0)) := by
        rw [smul_sub]; abel
    _ = _ := by rw [hs, hγ]

private lemma xClass_mul_crossB (g n : ℕ) (m : Fin n) :
    xClass m * crossB g n m = 0 := by
  rw [crossB, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs
  · rw [xClass_mul_gammaClass_right]
  · rw [mul_zero]

private lemma crossB_sq (g n : ℕ) (m : Fin n) :
    crossB g n m ^ 2 = (-2 : ℚ) • (xClass m * prefixTheta g n m.val) := by
  rw [crossB, pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ a : Fin n,
      (∑ b : Fin n, (if a < m then gammaClass (g := g) a m else 0) *
          (if b < m then gammaClass b m else 0)) =
      (if a < m then (-2 * (g : ℚ)) • (xClass a * xClass m) else 0) +
      (∑ b : Fin n, if a < b ∧ b < m then xClass m * gammaClass a b else 0) +
      (∑ b : Fin n, if b < a ∧ a < m then xClass m * gammaClass b a else 0) := by
    intro a
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hdiag : (if a < m then (-2 * (g : ℚ)) • (xClass (g := g) a * xClass m) else 0) =
        ∑ b : Fin n, if a = b ∧ a < m then gammaClass a m * gammaClass b m else 0 := by
      rw [Finset.sum_eq_single a]
      · by_cases ham : a < m
        · simp [ham, ← pow_two, gammaClass_sq (ne_of_lt ham)]
        · simp [ham]
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy a b with hab | rfl | hba
    · by_cases hbm : b < m
      · have ham : a < m := lt_trans hab hbm
        simp only [ham, hbm, hab, and_self, ↓reduceIte, ne_of_lt hab, false_and,
          not_lt.mpr (le_of_lt hab), zero_add, add_zero]
        rw [gammaClass_mul_gammaClass_shared (ne_of_lt hab) (ne_of_lt ham) (ne_of_lt hbm),
          mul_comm]
      · simp [hbm, ne_of_lt hab, not_lt.mpr (le_of_lt hab)]
    · by_cases ham : a < m <;> simp [ham]
    · by_cases ham : a < m
      · have hbm : b < m := lt_trans hba ham
        simp only [ham, hbm, hba, and_self, ↓reduceIte, ne_of_gt hba, false_and,
          not_lt.mpr (le_of_lt hba), zero_add]
        rw [gammaClass_mul_gammaClass_shared (ne_of_gt hba) (ne_of_lt ham) (ne_of_lt hbm),
          gammaClass_symm, mul_comm]
      · simp [ham, ne_of_gt hba, not_lt.mpr (le_of_lt hba)]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap :
      (∑ a : Fin n, ∑ b : Fin n, if b < a ∧ a < m then xClass (g := g) m * gammaClass b a else 0) =
      ∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b < m then xClass m * gammaClass a b else 0 := by
    rw [Finset.sum_comm]
  rw [hswap, prefixTheta, mul_sub, smul_sub, _root_.mul_smul_comm, smul_smul,
    Finset.mul_sum, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  have h1 :
      (∑ a : Fin n, if a < m then (-2 * (g : ℚ)) • (xClass (g := g) a * xClass m) else 0) =
      ∑ a : Fin n, ((-2 : ℚ) * (g : ℚ)) • (xClass m * if a.val < m.val then xClass a else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ham : a < m
    · have hval : a.val < m.val := ham
      rw [ite_eq_left ham, ite_eq_left hval, mul_comm (xClass a)]
    · have hval : ¬ a.val < m.val := ham
      simp [ham, hval]
  have h2 :
      (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b < m then xClass (g := g) m * gammaClass a b else 0) +
      (∑ a : Fin n, ∑ b : Fin n, if a < b ∧ b < m then xClass m * gammaClass a b else 0) =
      -(∑ a : Fin n, ∑ b : Fin n,
        (-2 : ℚ) • (xClass m * if a < b ∧ b.val < m.val then gammaClass a b else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : a < b ∧ b < m
    · have hv : a < b ∧ b.val < m.val := h
      rw [ite_eq_left h, ite_eq_left hv, ← two_smul ℚ, ← neg_smul]
      norm_num
    · simp [h]
  rw [h1, add_assoc, h2, sub_eq_add_neg]

private lemma crossB_cube (g n : ℕ) (m : Fin n) : crossB g n m ^ 3 = 0 := by
  rw [pow_succ, crossB_sq, _root_.smul_mul_assoc, mul_assoc, mul_comm (prefixTheta g n m.val),
    ← mul_assoc, xClass_mul_crossB, zero_mul, smul_zero]

private lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {a b : R} (hb : b ^ 2 = 0) :
    ∀ k : ℕ, (a + b) ^ k = a ^ k + (k : ℕ) • (b * a ^ (k - 1))
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [pow_succ, add_pow_of_sq_zero hb (k + 1), Nat.add_sub_cancel]
    have hkill : b * a ^ k * b = 0 := by
      calc b * a ^ k * b = b ^ 2 * a ^ k := by ring
        _ = 0 := by rw [hb, zero_mul]
    rw [add_mul, mul_add, mul_add, _root_.smul_mul_assoc, _root_.smul_mul_assoc, hkill, smul_zero,
      add_zero]
    have hs : k + 2 - 1 = k + 1 := by omega
    rw [hs]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma add_pow_of_cube_zero {R : Type*} [CommRing R] {a b : R} (hb : b ^ 3 = 0) :
    ∀ k : ℕ, 2 ≤ k →
      (a + b) ^ k = a ^ k + (k : ℕ) • (a ^ (k - 1) * b) +
        (Nat.choose k 2) • (a ^ (k - 2) * b ^ 2)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
    simp only [Nat.reduceSub, pow_one, pow_zero, one_mul, Nat.choose_self, one_smul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  | k + 3, _ => by
    have ih := add_pow_of_cube_zero (a := a) hb (k + 2) (by omega)
    rw [pow_succ, ih]
    have hkill : a ^ k * b ^ 2 * b = 0 := by
      calc a ^ k * b ^ 2 * b = a ^ k * b ^ 3 := by ring
        _ = 0 := by rw [hb, mul_zero]
    have hs1 : k + 2 - 1 = k + 1 := by omega
    have hs2 : k + 2 - 2 = k := by omega
    have hs3 : k + 3 - 1 = k + 2 := by omega
    have hs4 : k + 3 - 2 = k + 1 := by omega
    rw [hs1, hs2, hs3, hs4]
    rw [mul_add, add_mul, add_mul, add_mul, add_mul,
      _root_.smul_mul_assoc, _root_.smul_mul_assoc, _root_.smul_mul_assoc, _root_.smul_mul_assoc,
      hkill, smul_zero, add_zero]
    have hch : Nat.choose (k + 3) 2 = Nat.choose (k + 2) 2 + (k + 2) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hch]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    ring

private lemma brillChernRoot_tail_pow_eq (g n : ℕ) (m : Fin n) (k : ℕ) (hk : 2 ≤ k) :
    brillChernRoots g n ⟨g + m.val, by omega⟩ ^ k =
      ((m.val + 1 : ℚ) • (-tailS g n (m.val + 1)) ^ k -
        (m.val : ℚ) • (-tailS g n m.val) ^ k) +
      (g : ℚ) • ((-tailS g n (m.val + 1)) ^ k - (-tailS g n m.val) ^ k) -
      (k : ℚ) • ((-tailS g n (m.val + 1)) ^ (k - 1) * prefixTheta g n (m.val + 1) -
        (-tailS g n m.val) ^ (k - 1) * prefixTheta g n m.val) := by
  have hdef : brillChernRoots g n ⟨g + m.val, by omega⟩ =
      ((m.val : ℚ) • xClass m - tailS g n (m.val + 1)) + crossB g n m := by
    rw [brillChernRoots, dite_eq_right (show ¬ ((⟨g + m.val, by omega⟩ : Fin (g + n)).val < g) by
      dsimp; omega)]
    have hsub : g + m.val - g = m.val := Nat.add_sub_cancel_left g m.val
    simp only [hsub, tailS_succ_eq, crossB]
  set T1 := -tailS g n (m.val + 1)
  set T0 := -tailS g n m.val
  set A := (m.val : ℚ) • xClass m + T1
  set B := crossB g n m
  have hT0 : T0 = T1 + (-xClass m) := by
    simp only [T0, T1, tailS_succ]; abel
  have hneg_x_sq : (-xClass (g := g) m) ^ 2 = 0 := by
    rw [neg_sq, xClass_sq]
  have hT0_pow : ∀ r : ℕ, T0 ^ r = T1 ^ r - (r : ℚ) • (xClass m * T1 ^ (r - 1)) := by
    intro r
    rw [hT0, add_pow_of_sq_zero hneg_x_sq r, ← Nat.cast_smul_eq_nsmul ℚ, neg_mul, smul_neg,
      sub_eq_add_neg]
  have hA_pow : ∀ r : ℕ, A ^ r = T1 ^ r + ((r : ℚ) * (m.val : ℚ)) • (xClass m * T1 ^ (r - 1)) := by
    intro r
    have hmx_sq : ((m.val : ℚ) • xClass (g := g) m) ^ 2 = 0 := by
      rw [smul_pow, xClass_sq, smul_zero]
    rw [show A = T1 + (m.val : ℚ) • xClass m by simp only [A]; abel,
      add_pow_of_sq_zero hmx_sq r, ← Nat.cast_smul_eq_nsmul ℚ, _root_.smul_mul_assoc, smul_smul]
  have hA_mul_x : ∀ r : ℕ, A ^ r * xClass m = T1 ^ r * xClass m := by
    intro r
    rw [hA_pow r, add_mul, _root_.smul_mul_assoc]
    have hx : xClass m * T1 ^ (r - 1) * xClass m = 0 := by
      calc xClass m * T1 ^ (r - 1) * xClass m = xClass m ^ 2 * T1 ^ (r - 1) := by ring
        _ = 0 := by rw [xClass_sq, zero_mul]
    rw [hx, smul_zero, add_zero]
  have hA_mul_B : ∀ r : ℕ, A ^ r * B = T1 ^ r * B := by
    intro r
    rw [hA_pow r, add_mul, _root_.smul_mul_assoc]
    have hx : xClass m * T1 ^ (r - 1) * B = 0 := by
      calc xClass m * T1 ^ (r - 1) * B = T1 ^ (r - 1) * (xClass m * B) := by ring
        _ = 0 := by rw [xClass_mul_crossB, mul_zero]
    rw [hx, smul_zero, add_zero]
  have hA_tel : A ^ k = (m.val + 1 : ℚ) • T1 ^ k - (m.val : ℚ) • T0 ^ k := by
    rw [hA_pow k, hT0_pow k, smul_sub, smul_smul, add_smul, one_smul]
    rw [mul_comm (k : ℚ) (m.val : ℚ)]
    abel
  have hB_eq : B = (g : ℚ) • xClass m - (prefixTheta g n (m.val + 1) - prefixTheta g n m.val) := by
    have := prefixTheta_succ_sub g n m
    calc B = (g : ℚ) • xClass m - ((g : ℚ) • xClass m - B) := by abel
      _ = _ := by rw [this]
  have hchoose : ((Nat.choose k 2 : ℕ) : ℚ) * (-2 : ℚ) = -((k : ℚ) * ((k - 1 : ℕ) : ℚ)) := by
    have h2 : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have h2q : (2 : ℚ) * (Nat.choose k 2 : ℚ) = (k : ℚ) * ((k - 1 : ℕ) : ℚ) := by
      exact_mod_cast h2
    linarith
  have hk_sub : k - 1 - 1 = k - 2 := by omega
  have hroot_eq : brillChernRoots g n ⟨g + m.val, by omega⟩ = A + B := by
    rw [hdef]; simp only [A, T1, B, sub_eq_add_neg]
  rw [hroot_eq, add_pow_of_cube_zero (crossB_cube g n m) k hk,
    hA_mul_B (k - 1), crossB_sq g n m, _root_.mul_smul_comm, ← mul_assoc, hA_mul_x (k - 2),
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hchoose,
    hA_tel]
  have hterm1 : (k : ℚ) • (T1 ^ (k - 1) * B) =
      (g : ℚ) • (T1 ^ k - T0 ^ k) -
        (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n (m.val + 1)) +
        (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n m.val) := by
    rw [hB_eq, mul_sub, mul_sub, _root_.mul_smul_comm, smul_sub, smul_sub, smul_smul]
    have hgx : ((k : ℚ) * (g : ℚ)) • (T1 ^ (k - 1) * xClass m) =
        (g : ℚ) • (T1 ^ k - T0 ^ k) := by
      rw [hT0_pow k, sub_sub_cancel, smul_smul, mul_comm (xClass m), mul_comm (k : ℚ)]
    rw [hgx]
    abel
  have hterm2 : (-((k : ℚ) * ((k - 1 : ℕ) : ℚ))) •
      (T1 ^ (k - 2) * xClass m * prefixTheta g n m.val) +
      (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n m.val) =
      (k : ℚ) • (T0 ^ (k - 1) * prefixTheta g n m.val) := by
    rw [hT0_pow (k - 1), hk_sub, sub_mul, _root_.smul_mul_assoc, smul_sub, smul_smul, neg_smul,
      mul_comm (xClass m) (T1 ^ (k - 2))]
    abel
  rw [hterm1]
  calc ((m.val + 1 : ℚ) • T1 ^ k - (m.val : ℚ) • T0 ^ k) +
        ((g : ℚ) • (T1 ^ k - T0 ^ k) -
          (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n (m.val + 1)) +
          (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n m.val)) +
        (-((k : ℚ) * ((k - 1 : ℕ) : ℚ))) •
          (T1 ^ (k - 2) * xClass m * prefixTheta g n m.val)
      = ((m.val + 1 : ℚ) • T1 ^ k - (m.val : ℚ) • T0 ^ k) +
        (g : ℚ) • (T1 ^ k - T0 ^ k) -
        (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n (m.val + 1)) +
        ((-((k : ℚ) * ((k - 1 : ℕ) : ℚ))) •
            (T1 ^ (k - 2) * xClass m * prefixTheta g n m.val) +
          (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n m.val)) := by abel
    _ = ((m.val + 1 : ℚ) • T1 ^ k - (m.val : ℚ) • T0 ^ k) +
        (g : ℚ) • (T1 ^ k - T0 ^ k) -
        (k : ℚ) • (T1 ^ (k - 1) * prefixTheta g n (m.val + 1) -
          T0 ^ (k - 1) * prefixTheta g n m.val) := by
      simp only [hterm2, smul_sub]; abel

/-- First power sum of the Brill–Noether Chern roots: $\sum_j c_j = -\theta_n$. -/
theorem sum_brillChernRoots (g n : ℕ) :
    ∑ j : Fin (g + n), brillChernRoots g n j = -thetaClass g n := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ j : Fin g, brillChernRoots g n (Fin.castAdd n j)) =
      -(g : ℚ) • sClass g n := by
    have hterm : ∀ j : Fin g, brillChernRoots g n (Fin.castAdd n j) = -sClass g n := by
      intro j; rw [brillChernRoots, dite_eq_left (by simp)]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_neg, neg_smul]
  have h2 : (∑ m : Fin n, brillChernRoots g n (Fin.natAdd g m)) =
      ∑ a : Fin n, ∑ b : Fin n, if a < b then gammaClass a b else 0 := by
    have hterm : ∀ m : Fin n, brillChernRoots g n (Fin.natAdd g m) =
        ((m.val : ℚ) • xClass m - ∑ k : Fin n, if m < k then xClass k else 0) +
          ∑ k : Fin n, if k < m then gammaClass k m else 0 := by
      intro m
      rw [brillChernRoots, dite_eq_right (by simp)]
      simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hx_cancel :
        (∑ m : Fin n, (m.val : ℚ) • xClass (g := g) m) -
          (∑ m : Fin n, ∑ k : Fin n, if m < k then xClass k else 0) = 0 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hcard : ∀ k : Fin n,
          (∑ m : Fin n, if m < k then xClass (g := g) k else 0) = (k.val : ℚ) • xClass k := by
        intro k
        rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
        have hfc : (Finset.univ.filter fun m : Fin n ↦ m < k).card = k.val := by
          have : (Finset.univ.filter fun m : Fin n ↦ m < k) = Finset.Iio k := by ext m; simp
          rw [this, Fin.card_Iio]
        rw [hfc]
      simp_rw [hcard]
      exact sub_self _
    rw [hx_cancel, zero_add, Finset.sum_comm]
  rw [h1, h2, thetaClass_def, neg_sub, sub_eq_add_neg, neg_smul, add_comm]

/-- Higher power sums of the Brill–Noether Chern roots vanish:
$\sum_j c_j^k = 0$ for all $k \ge 2$. -/
theorem sum_brillChernRoots_pow (g n k : ℕ) (hk : 2 ≤ k) :
    ∑ j : Fin (g + n), brillChernRoots g n j ^ k = 0 := by
  rw [Fin.sum_univ_add]
  have h1 : (∑ j : Fin g, brillChernRoots g n (Fin.castAdd n j) ^ k) =
      (g : ℚ) • (-sClass g n) ^ k := by
    have hterm : ∀ j : Fin g, brillChernRoots g n (Fin.castAdd n j) ^ k = (-sClass g n) ^ k := by
      intro j; rw [brillChernRoots, dite_eq_left (by simp)]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]
  have h2 : (∑ m : Fin n, brillChernRoots g n (Fin.natAdd g m) ^ k) =
      -(g : ℚ) • (-sClass g n) ^ k := by
    have hterm : ∀ m : Fin n, brillChernRoots g n (Fin.natAdd g m) ^ k =
        (((m.val + 1 : ℕ) : ℚ) • (-tailS g n (m.val + 1)) ^ k -
          (m.val : ℚ) • (-tailS g n m.val) ^ k) +
        (g : ℚ) • ((-tailS g n (m.val + 1)) ^ k - (-tailS g n m.val) ^ k) -
        (k : ℚ) • ((-tailS g n (m.val + 1)) ^ (k - 1) * prefixTheta g n (m.val + 1) -
          (-tailS g n m.val) ^ (k - 1) * prefixTheta g n m.val) := by
      intro m
      have h := brillChernRoot_tail_pow_eq g n m k hk
      simpa [Fin.natAdd, Nat.cast_add, Nat.cast_one] using h
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    have ht1 : (∑ m : Fin n,
        (((m.val + 1 : ℕ) : ℚ) • (-tailS g n (m.val + 1)) ^ k -
          (m.val : ℚ) • (-tailS g n m.val) ^ k)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦
        (((r + 1 : ℕ) : ℚ) • (-tailS g n (r + 1)) ^ k - (r : ℚ) • (-tailS g n r) ^ k)) n,
        Finset.sum_range_sub (fun r ↦ (r : ℚ) • (-tailS g n r) ^ k) n]
      rw [tailS_self, neg_zero, zero_pow (by omega), smul_zero, Nat.cast_zero, zero_smul, sub_zero]
    have ht2 : (∑ m : Fin n, ((-tailS g n (m.val + 1)) ^ k - (-tailS g n m.val) ^ k)) =
        -(-sClass g n) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ (-tailS g n (r + 1)) ^ k - (-tailS g n r) ^ k) n,
        Finset.sum_range_sub (fun r ↦ (-tailS g n r) ^ k) n]
      rw [tailS_self, neg_zero, zero_pow (by omega), tailS_zero, zero_sub]
    have ht3 : (∑ m : Fin n,
        ((-tailS g n (m.val + 1)) ^ (k - 1) * prefixTheta g n (m.val + 1) -
          (-tailS g n m.val) ^ (k - 1) * prefixTheta g n m.val)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦
        (-tailS g n (r + 1)) ^ (k - 1) * prefixTheta g n (r + 1) -
          (-tailS g n r) ^ (k - 1) * prefixTheta g n r) n,
        Finset.sum_range_sub (fun r ↦ (-tailS g n r) ^ (k - 1) * prefixTheta g n r) n]
      rw [tailS_self, neg_zero, zero_pow (by omega), zero_mul, prefixTheta_zero, mul_zero, sub_zero]
    rw [ht1, ht2, ht3, smul_zero, sub_zero, zero_add, smul_neg, neg_smul]
  rw [h1, h2, neg_smul, add_neg_cancel]

/-! ### Complete homogeneous symmetric functions via formal power series -/

/-- Geometric power series $\sum_{m=0}^\infty a^m T^m = (1 - a T)^{-1}$ in `PowerSeries R`. -/
def geomSeries {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun m ↦ a ^ m

/-- The `m`-th coefficient of `geomSeries a` is `a ^ m`. -/
@[simp] lemma coeff_geomSeries {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    PowerSeries.coeff m (geomSeries a) = a ^ m :=
  PowerSeries.coeff_mk m _

/-- The constant coefficient of `geomSeries a` is `1`. -/
@[simp] lemma constantCoeff_geomSeries {R : Type*} [CommRing R] (a : R) :
    PowerSeries.constantCoeff (geomSeries a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomSeries, pow_zero]

/-- The formal derivative of `geomSeries a` equals `C a * (geomSeries a * geomSeries a)`. -/
lemma derivative_geomSeries {R : Type*} [CommRing R] (a : R) :
    PowerSeries.derivative (geomSeries a) = PowerSeries.C a * (geomSeries a * geomSeries a) := by
  ext m
  rw [PowerSeries.coeff_derivative, coeff_geomSeries, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul]
  simp only [coeff_geomSeries]
  have hsum : ∑ p ∈ Finset.antidiagonal m, a ^ p.1 * a ^ p.2 = (m + 1 : ℕ) • a ^ m := by
    have hterm : ∀ p ∈ Finset.antidiagonal m, a ^ p.1 * a ^ p.2 = a ^ m := by
      intro p hp
      rw [← pow_add, Finset.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal]
  rw [hsum, nsmul_eq_mul]
  push_cast
  ring

private lemma derivative_prod_geomSeries {ι R : Type*} [CommRing R]
    (s : Finset ι) (c : ι → R) :
    PowerSeries.derivative (∏ j ∈ s, geomSeries (c j)) =
      (∑ j ∈ s, PowerSeries.C (c j) * geomSeries (c j)) * ∏ j ∈ s, geomSeries (c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Derivation.leibniz, ih, derivative_geomSeries]
    simp only [smul_eq_mul]
    ring

/-- Power-series exponential theorem: if $\sum_j c_j = a$ and $\sum_j c_j^k = 0$ for all $k \ge 2$
in a commutative $\mathbb{Q}$-algebra, then
$[T^m] \prod_j (1 - c_j T)^{-1} = \frac{1}{m!} a^m$. -/
theorem coeff_prod_geomSeries_of_powerSums {ι R : Type*} [Fintype ι]
    [CommRing R] [Algebra ℚ R] (c : ι → R) (a : R)
    (h1 : ∑ j : ι, c j = a) (h2 : ∀ k : ℕ, 2 ≤ k → ∑ j : ι, c j ^ k = 0) :
    ∀ m : ℕ, PowerSeries.coeff m (∏ j : ι, geomSeries (c j)) =
      (1 / (m.factorial : ℚ)) • a ^ m := by
  classical
  set F : PowerSeries R := ∏ j : ι, geomSeries (c j)
  have hsum_eq : (∑ j : ι, PowerSeries.C (c j) * geomSeries (c j)) = PowerSeries.C a := by
    ext m
    rw [map_sum]
    simp only [PowerSeries.coeff_C_mul, coeff_geomSeries, PowerSeries.coeff_C]
    cases m with
    | zero =>
      simp only [pow_zero, mul_one, ↓reduceIte, h1]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hpow : ∀ j : ι, c j * c j ^ (m + 1) = c j ^ (m + 2) := fun j ↦ by ring
      simp_rw [hpow]
      exact h2 (m + 2) (by omega)
  have hderiv : PowerSeries.derivative F = PowerSeries.C a * F := by
    rw [derivative_prod_geomSeries, hsum_eq]
  intro m
  induction m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
    simp [constantCoeff_geomSeries]
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff m) hderiv
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, ih] at hc
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hmul : ((m + 1 : ℕ) : ℚ) • PowerSeries.coeff (m + 1) F =
        (1 / (m.factorial : ℚ)) • a ^ (m + 1) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one, hc,
        _root_.mul_smul_comm, pow_succ, mul_comm]
    have hinv := congrArg (((m + 1 : ℕ) : ℚ)⁻¹ • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_smul] at hinv
    rw [hinv]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp

/-- The complete homogeneous symmetric functions of `brillChernRoots g n` equal
$\frac{(-\theta_n)^m}{m!}$. -/
theorem coeff_prod_geomSeries_brillChernRoots (g n m : ℕ) :
    PowerSeries.coeff m (∏ j : Fin (g + n), geomSeries (brillChernRoots g n j)) =
      (1 / (m.factorial : ℚ)) • (-thetaClass g n) ^ m :=
  coeff_prod_geomSeries_of_powerSums (brillChernRoots g n) (-thetaClass g n)
    (sum_brillChernRoots g n) (fun k hk ↦ sum_brillChernRoots_pow g n k hk) m

end CurvePowerCohom

end AlgebraicGeometry.BrillNoetherModuli
