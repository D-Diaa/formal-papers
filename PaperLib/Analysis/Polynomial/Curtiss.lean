module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.List.SignVariations

/-!
# Curtiss's 1918 Polynomial Sign-Variation Theorem

Formalizes Curtiss's 1918 theorem showing that multiplying any nonzero real polynomial `P : ℝ[X]`
by `(1 + X) ^ N` eventually reduces the coefficient sign variations to the exact number of
positive real roots counted with multiplicity, together with the Poincaré–Meissner–Curtiss
nonnegative-coefficient corollaries over `ℝ[X]` and `ℤ[X]` and concrete witnesses.

## Main declarations

- `Polynomial.signVariations_X_pow_mul`, `Polynomial.signVariations_mul_X_pow`,
  `Polynomial.signVariations_eq_zero_of_forall_nonneg`,
  `Polynomial.signVariations_eq_zero_of_forall_nonpos`: invariance of coefficient sign variations
  under multiplication by `X ^ r` and vanishing for constant-sign coefficient sequences.
- `Polynomial.eventually_signVariations_one_add_X_pow_mul_eq`,
  `Polynomial.exists_nat_signVariations_one_add_X_pow_mul_eq`: Curtiss's theorem in
  `(1 + X) ^ N * P` asymptotic and existential forms.
- `Polynomial.exists_mul_signVariations_eq_roots_countP_pos`: existential nonzero polynomial
  multiplier reducing sign variations to the positive root count.
- `Polynomial.exists_nat_forall_nonneg_coeff_one_add_X_pow_mul`,
  `Polynomial.exists_nat_forall_nonneg_coeff_one_add_X_pow_mul_int`: nonnegative-coefficient
  multipliers over `ℝ[X]` and `ℤ[X]` for polynomials with positive leading coefficient and no
  positive real roots.
- `Polynomial.signVariations_X_sq_sub_two_X_add_two`,
  `Polynomial.signVariations_one_add_X_pow_mul_X_sub_one_sq`: non-vacuity and repeated-root
  witnesses.
-/

public section

namespace Polynomial

section SignVariationLemmas

private lemma signVariations_replicate_zero_append {R : Type*} [Zero R] [LinearOrder R]
    (r : ℕ) (l : List R) :
    (List.replicate r (0 : R) ++ l).signVariations = l.signVariations := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ, List.cons_append, List.signVariations_zero_cons, ih]

/-- Multiplying a polynomial on the left by `X ^ r` leaves its coefficient sign variations
unchanged. -/
theorem signVariations_X_pow_mul {R : Type*} [Semiring R] [LinearOrder R] (r : ℕ) (P : R[X]) :
    (X ^ r * P).signVariations = P.signVariations := by
  by_cases hP : P = 0
  · simp [hP]
  have hXP : X ^ r * P ≠ 0 := fun h0 ↦ leadingCoeff_ne_zero.mpr hP <| by
    have hc : (X ^ r * P).coeff (P.natDegree + r) = 0 := by simp [h0]
    simpa [coeff_X_pow_mul, coeff_natDegree] using hc
  have hdeg : (X ^ r * P).natDegree = P.natDegree + r :=
    le_antisymm (natDegree_mul_le.trans <|
      (Nat.add_le_add (natDegree_X_pow_le r) le_rfl).trans_eq (Nat.add_comm r P.natDegree))
      (le_natDegree_of_ne_zero <| by
        rw [coeff_X_pow_mul, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hP)
  rw [signVariations, signVariations, coeffList_of_ne_zero hXP, coeffList_of_ne_zero hP,
    ← List.signVariations_reverse,
    ← List.signVariations_reverse (l := (List.range (P.natDegree + 1)).reverse.map P.coeff),
    List.map_reverse, List.reverse_reverse, List.map_reverse, List.reverse_reverse, hdeg,
    show P.natDegree + r + 1 = r + (P.natDegree + 1) by omega,
    List.range_add, List.map_append, List.map_map]
  have hzeros : (List.range r).map (X ^ r * P).coeff = List.replicate r (0 : R) := by
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi₁
    simp [coeff_X_pow_mul', show ¬ r ≤ i by omega]
  have hrest : (List.range (P.natDegree + 1)).map ((X ^ r * P).coeff ∘ (r + ·)) =
      (List.range (P.natDegree + 1)).map P.coeff :=
    List.map_congr_left fun k _ ↦ by simp [Function.comp_apply, add_comm r k]
  rw [hzeros, hrest, signVariations_replicate_zero_append]

/-- Multiplying a polynomial on the right by `X ^ r` leaves its coefficient sign variations
unchanged. -/
theorem signVariations_mul_X_pow {R : Type*} [Semiring R] [LinearOrder R] (P : R[X]) (r : ℕ) :
    (P * X ^ r).signVariations = P.signVariations := by
  rw [← X_pow_mul, signVariations_X_pow_mul]

private lemma firstSign_eq_zero_or_eq_of_forall {R : Type*} [Zero R] [LinearOrder R]
    (s : SignType) : ∀ {l : List R}, (∀ x ∈ l, x ≠ 0 → SignType.sign x = s) →
    List.firstSign l = 0 ∨ List.firstSign l = s
  | [], _ => Or.inl (by simp)
  | a :: l, h => if ha : a = 0 then by
      subst ha; rw [List.firstSign_zero_cons]
      exact firstSign_eq_zero_or_eq_of_forall s fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    else Or.inr (by rw [List.firstSign_cons_of_ne_zero _ ha]; exact h a List.mem_cons_self ha)

private lemma list_signVariations_eq_zero_of_forall_sign {R : Type*} [Zero R] [LinearOrder R]
    (s : SignType) : ∀ {l : List R}, (∀ x ∈ l, x ≠ 0 → SignType.sign x = s) →
    l.signVariations = 0
  | [], _ => by simp
  | a :: l, h =>
    have htail : ∀ x ∈ l, x ≠ 0 → SignType.sign x = s := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    if ha : a = 0 then by
      subst ha; rw [List.signVariations_zero_cons]
      exact list_signVariations_eq_zero_of_forall_sign s htail
    else by
      rw [List.signVariations_cons, list_signVariations_eq_zero_of_forall_sign s htail, add_zero]
      have hsa := h a List.mem_cons_self ha
      rcases firstSign_eq_zero_or_eq_of_forall s htail with h0 | hs
      · simp [hsa, h0]
      · have hne : s * s ≠ -1 := by cases s <;> decide
        simp [hsa, hs, hne]

private lemma signVariations_eq_zero_of_forall_coeff_sign {R : Type*} [Semiring R] [LinearOrder R]
    (s : SignType) {P : R[X]} (hP : ∀ i : ℕ, P.coeff i ≠ 0 → SignType.sign (P.coeff i) = s) :
    P.signVariations = 0 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  rw [signVariations, coeffList_of_ne_zero hP0]
  refine list_signVariations_eq_zero_of_forall_sign s fun x hx hx0 ↦ ?_
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx; exact hP i hx0

/-- A polynomial whose coefficients are all nonnegative has zero sign variations. -/
theorem signVariations_eq_zero_of_forall_nonneg {R : Type*} [Semiring R] [LinearOrder R]
    {P : R[X]} (hP : ∀ i : ℕ, 0 ≤ P.coeff i) : P.signVariations = 0 :=
  signVariations_eq_zero_of_forall_coeff_sign 1 fun i hi ↦ sign_pos ((hP i).lt_of_ne' hi)

/-- A polynomial whose coefficients are all nonpositive has zero sign variations. -/
theorem signVariations_eq_zero_of_forall_nonpos {R : Type*} [Semiring R] [LinearOrder R]
    {P : R[X]} (hP : ∀ i : ℕ, P.coeff i ≤ 0) : P.signVariations = 0 :=
  signVariations_eq_zero_of_forall_coeff_sign (-1) fun i hi ↦ sign_neg ((hP i).lt_of_ne hi)

end SignVariationLemmas

section HomogPoly

private noncomputable def homogPoly (d : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), C (Q.coeff j) * X ^ j * (1 - X) ^ (d - j)

private lemma natDegree_homogPoly_le (d : ℕ) (Q : ℝ[X]) : (homogPoly d Q).natDegree ≤ d := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h1 : (C (Q.coeff j) * X ^ j).natDegree ≤ j := natDegree_mul_le.trans (by simp)
  have h2 : ((1 - X : ℝ[X]) ^ (d - j)).natDegree ≤ d - j :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left (d - j) hsub).trans_eq (mul_one _))
  exact natDegree_mul_le.trans (by omega)

private lemma eval_homogPoly_of_ne_one {d : ℕ} {Q : ℝ[X]} (hd : Q.natDegree ≤ d)
    {t : ℝ} (ht : t ≠ 1) :
    (homogPoly d Q).eval t = (1 - t) ^ d * Q.eval (t / (1 - t)) := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [homogPoly, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdiv : (t / (1 - t)) ^ j * (1 - t) ^ j = t ^ j := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j h1t)]
  have hpow : (1 - t) ^ d = (1 - t) ^ j * (1 - t) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjd]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  rw [← hdiv, hpow]; ring

private lemma eval_homogPoly_zero (d : ℕ) (Q : ℝ[X]) : (homogPoly d Q).eval 0 = Q.eval 0 := by
  rw [homogPoly, eval_finsetSum, Finset.sum_eq_single 0]
  · simp [coeff_zero_eq_eval_zero]
  · exact fun j _ hj0 ↦ by simp [hj0]
  · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos d)))

private lemma eval_homogPoly_one (d : ℕ) (Q : ℝ[X]) : (homogPoly d Q).eval 1 = Q.coeff d := by
  rw [homogPoly, eval_finsetSum, Finset.sum_eq_single d]
  · simp
  · exact fun j hj hjd ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [show d - j ≠ 0 by omega]
  · exact fun hd ↦ False.elim (hd (Finset.mem_range.mpr (Nat.lt_succ_self d)))

private lemma homogPoly_mul {dA dB : ℕ} {A B : ℝ[X]}
    (hdA : A.natDegree ≤ dA) (hdB : B.natDegree ≤ dB) :
    homogPoly (dA + dB) (A * B) = homogPoly dA A * homogPoly dB B := by
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ -(n : ℝ)) (fun a b h ↦ by exact_mod_cast neg_inj.mp h) fun n ↦ ?_
  have ht1 : -(n : ℝ) ≠ 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hAB : (A * B).natDegree ≤ dA + dB := natDegree_mul_le.trans (Nat.add_le_add hdA hdB)
  change (homogPoly (dA + dB) (A * B)).eval (-(n : ℝ)) =
    (homogPoly dA A * homogPoly dB B).eval (-(n : ℝ))
  simp only [eval_mul, eval_homogPoly_of_ne_one hAB ht1, eval_homogPoly_of_ne_one hdA ht1,
    eval_homogPoly_of_ne_one hdB ht1, pow_add]
  ring

private lemma homogPoly_multiset_prod_X_sub_C (s : Multiset ℝ) :
    homogPoly (Multiset.card s) (s.map fun r ↦ X - C r).prod =
      (s.map fun r ↦ C (1 + r) * X - C r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [homogPoly]
  | cons r s ih =>
    have h1 : homogPoly 1 (X - C r) = C (1 + r) * X - C r := by
      rw [homogPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp; ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      homogPoly_mul (natDegree_X_sub_C_le r) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]),
      h1, ih, Multiset.map_cons, Multiset.prod_cons]

private lemma prod_C_add_one_mul_X_sub_C_roots {s : Multiset ℝ} (hs : ∀ r ∈ s, 0 < r) :
    (s.map fun r ↦ C (1 + r) * X - C r).prod ≠ 0 ∧
      (s.map fun r ↦ C (1 + r) * X - C r).prod.roots = s.map fun r ↦ r / (1 + r) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr : 0 < r := hs r (Multiset.mem_cons_self r s)
    have h1r : 1 + r ≠ 0 := by linarith
    obtain ⟨ih_ne, ih_roots⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hfac : C (1 + r) * X - C r = C (1 + r) * (X - C (r / (1 + r))) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h1r]
    have hfac_ne : C (1 + r) * X - C r ≠ 0 := by
      rw [hfac]; exact mul_ne_zero (C_ne_zero.mpr h1r) (X_sub_C_ne_zero _)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons]
    refine ⟨mul_ne_zero hfac_ne ih_ne, ?_⟩
    rw [roots_mul (mul_ne_zero hfac_ne ih_ne), hfac, roots_C_mul _ h1r, roots_X_sub_C, ih_roots,
      Multiset.singleton_add]

private lemma exists_homogPoly_posRoot_factorization {Q : ℝ[X]} (hQ : Q ≠ 0)
    (hQ0 : Q.eval 0 ≠ 0) :
    let tildeQ := homogPoly Q.natDegree Q
    tildeQ ≠ 0 ∧ tildeQ.eval 0 ≠ 0 ∧ tildeQ.eval 1 ≠ 0 ∧
      ∑ t ∈ tildeQ.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1), tildeQ.rootMultiplicity t =
        Q.roots.countP (0 < ·) := by
  classical
  dsimp only
  let posRoots : Multiset ℝ := Q.roots.filter (0 < ·)
  obtain ⟨R, hQR⟩ :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots hQ posRoots).mpr (Multiset.filter_le _ _)
  have hR_ne : R ≠ 0 := fun hR0 ↦ hQ (by rw [hQR, hR0, mul_zero])
  have hdeg : Q.natDegree = Multiset.card posRoots + R.natDegree := by
    rw [hQR, (monic_multisetProd_X_sub_C posRoots).natDegree_mul' hR_ne,
      natDegree_multiset_prod_X_sub_C_eq_card]
  have hQroots : Q.roots = posRoots + R.roots := by
    rw [hQR, roots_mul (hQR ▸ hQ), roots_multiset_prod_X_sub_C]
  have hR_no_pos : ∀ x : ℝ, 0 < x → R.eval x ≠ 0 := by
    have hcount := congrArg (Multiset.countP (0 < ·)) hQroots
    rw [Multiset.countP_add] at hcount
    have hpos_count : posRoots.countP (0 < ·) = Q.roots.countP (0 < ·) := by
      simp [posRoots, Multiset.countP_eq_card_filter, Multiset.filter_filter]
    have hRcount : R.roots.countP (0 < ·) = 0 := by omega
    intro x hx hRx
    have : 0 < R.roots.countP (0 < ·) :=
      Multiset.countP_pos.mpr ⟨x, (mem_roots hR_ne).mpr hRx, hx⟩
    omega
  have hR0 : R.eval 0 ≠ 0 := fun h0 ↦ hQ0 (by rw [hQR, eval_mul, h0, mul_zero])
  have hRlead : R.coeff R.natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hR_ne
  let tildeQ := homogPoly Q.natDegree Q
  let tildeR := homogPoly R.natDegree R
  have htildeQ_eq : tildeQ = (posRoots.map fun r ↦ C (1 + r) * X - C r).prod * tildeR := by
    simp only [tildeQ, hdeg]
    rw [hQR, homogPoly_mul (by rw [natDegree_multiset_prod_X_sub_C_eq_card]) le_rfl,
      homogPoly_multiset_prod_X_sub_C]
  have htildeR_eval : ∀ t ∈ Set.Icc (0 : ℝ) 1, tildeR.eval t ≠ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [tildeR, eval_homogPoly_zero] using hR0
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [tildeR, eval_homogPoly_one] using hRlead
      · rw [eval_homogPoly_of_ne_one le_rfl (ne_of_lt ht1)]
        have h1t : 0 < 1 - t := sub_pos.mpr ht1
        exact mul_ne_zero (pow_ne_zero _ h1t.ne') (hR_no_pos _ (div_pos ht0 h1t))
  have htildeR_ne : tildeR ≠ 0 := fun h0 ↦ htildeR_eval 0 (by norm_num) (by simp [h0])
  have hpos_mem : ∀ r ∈ posRoots, 0 < r := fun r hr ↦ (Multiset.mem_filter.mp hr).2
  obtain ⟨htildeP_ne, htildeP_roots⟩ := prod_C_add_one_mul_X_sub_C_roots hpos_mem
  have htildeQ_ne : tildeQ ≠ 0 := by rw [htildeQ_eq]; exact mul_ne_zero htildeP_ne htildeR_ne
  refine ⟨htildeQ_ne, by simpa [tildeQ, eval_homogPoly_zero] using hQ0, ?_, ?_⟩
  · rw [eval_homogPoly_one, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hQ
  · have hsum_eq :
        ∑ t ∈ tildeQ.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1), tildeQ.rootMultiplicity t =
          tildeQ.roots.countP (· ∈ Set.Ioo (0 : ℝ) 1) := by
      rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq (tildeQ.roots.filter _),
        Multiset.toFinset_filter]
      exact Finset.sum_congr rfl fun t ht ↦ by
        rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp ht).2, count_roots]
    rw [hsum_eq, htildeQ_eq, roots_mul (htildeQ_eq ▸ htildeQ_ne), Multiset.countP_add,
      htildeP_roots, Multiset.countP_eq_zero.mpr fun t ht ht_ioo ↦
        htildeR_eval t (Set.Ioo_subset_Icc_self ht_ioo) ((mem_roots htildeR_ne).mp ht),
      add_zero, Multiset.countP_eq_card.mpr fun y hy ↦ by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        have hr_pos : 0 < r := hpos_mem r hr
        exact ⟨div_pos hr_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩]
    simp [posRoots, Multiset.countP_eq_card_filter]

end HomogPoly

section CurtissPoly

private noncomputable def fallingPoly (m : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∏ i ∈ Finset.range m, (P - C (i : ℝ))

private lemma nat_factorial_eq_mul_falling {a b : ℕ} (hba : b ≤ a) :
    ((a - b).factorial : ℝ) * ∏ i ∈ Finset.range b, ((a : ℝ) - (i : ℝ)) = (a.factorial : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hsub : a - b = (a - (b + 1)) + 1 := by omega
    rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm _ _ ((a : ℝ) - b)]
    have hfac : ((a - (b + 1)).factorial : ℝ) * ((a : ℝ) - (b : ℝ)) = ((a - b).factorial : ℝ) := by
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hba]
      push_cast; ring
    rw [hfac, ih (Nat.le_of_lt hba)]

private noncomputable def curtissPoly (Q : ℝ[X]) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (Q.natDegree + 1),
    C (Q.coeff j) * fallingPoly j X *
      fallingPoly (Q.natDegree - j) (C ((N + Q.natDegree : ℕ) : ℝ) - X)

private lemma coeff_one_add_X_pow_mul_eq_sum (Q : ℝ[X]) (N k : ℕ) :
    ((1 + X) ^ N * Q).coeff k =
      ∑ j ∈ Finset.range (Q.natDegree + 1),
        Q.coeff j * (if j ≤ k then (Nat.choose N (k - j) : ℝ) else 0) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let S := Finset.range (max k Q.natDegree + 1)
  have h1 : ∑ j ∈ Finset.range (k + 1), Q.coeff j * ((1 + X : ℝ[X]) ^ N).coeff (k - j) =
      ∑ j ∈ S, Q.coeff j * (if j ≤ k then (Nat.choose N (k - j) : ℝ) else 0) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), coeff_one_add_X_pow]
    · exact fun j _ hjnot ↦ by
        simp [show ¬ j ≤ k from fun h ↦ hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  have h2 : ∑ j ∈ Finset.range (Q.natDegree + 1),
        Q.coeff j * (if j ≤ k then (Nat.choose N (k - j) : ℝ) else 0) =
      ∑ j ∈ S, Q.coeff j * (if j ≤ k then (Nat.choose N (k - j) : ℝ) else 0) := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _)))]
    exact fun j _ hjnot ↦ by
      rw [coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_not_ge fun h ↦ hjnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), zero_mul]
  exact h1.trans h2.symm

private lemma mul_coeff_one_add_X_pow_mul_eq_eval_curtissPoly (Q : ℝ[X]) (N : ℕ)
    {k : ℕ} (hk : k ≤ N + Q.natDegree) :
    ((k.factorial * (N + Q.natDegree - k).factorial : ℕ) : ℝ) * ((1 + X) ^ N * Q).coeff k =
      (N.factorial : ℝ) * (curtissPoly Q N).eval (k : ℝ) := by
  set d := Q.natDegree; set D := N + d
  rw [coeff_one_add_X_pow_mul_eq_sum, curtissPoly, eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [fallingPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [show ((k.factorial * (D - k).factorial : ℕ) : ℝ) *
      (Q.coeff j * (if j ≤ k then (Nat.choose N (k - j) : ℝ) else 0)) =
      Q.coeff j * (((k.factorial : ℝ) * ((D - k).factorial : ℝ)) *
        (if j ≤ k then (Nat.choose N (k - j) : ℝ) else 0)) by push_cast; ring,
    show (N.factorial : ℝ) * (Q.coeff j * (∏ i ∈ Finset.range j, ((k : ℝ) - i)) *
      (∏ i ∈ Finset.range (d - j), ((D : ℝ) - k - i))) =
      Q.coeff j * ((N.factorial : ℝ) * (∏ i ∈ Finset.range j, ((k : ℝ) - i)) *
        (∏ i ∈ Finset.range (d - j), ((D : ℝ) - k - i))) by ring]
  congr 1
  by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte]
    by_cases hkjN : k - j ≤ N
    · have h1 := nat_factorial_eq_mul_falling hjk
      have h2 : ((N - (k - j)).factorial : ℝ) *
          ∏ i ∈ Finset.range (d - j), ((D : ℝ) - (k : ℝ) - (i : ℝ)) =
          ((D - k).factorial : ℝ) := by
        have h2a := nat_factorial_eq_mul_falling (by omega : d - j ≤ D - k)
        rw [show D - k - (d - j) = N - (k - j) by omega] at h2a
        simpa [Nat.cast_sub hk] using h2a
      have hch : (Nat.choose N (k - j) : ℝ) * ((k - j).factorial : ℝ) *
          ((N - (k - j)).factorial : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkjN
      rw [← h1, ← h2, ← hch]; ring
    · have hDk_lt : D - k < d - j := by omega
      have hzero : ∏ i ∈ Finset.range (d - j), ((D : ℝ) - k - i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hDk_lt) (by rw [Nat.cast_sub hk]; ring)
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkjN), Nat.cast_zero, mul_zero, hzero,
        mul_zero]
  · simp only [hjk, ↓reduceIte, mul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_ge hjk)) (sub_self (k : ℝ)),
      mul_zero, zero_mul]

private noncomputable def scaledCurtissPoly (Q : ℝ[X]) (N : ℕ) : ℝ[X] :=
  let D : ℝ := (N + Q.natDegree : ℕ)
  ∑ j ∈ Finset.range (Q.natDegree + 1),
    C (Q.coeff j) * (∏ i ∈ Finset.range j, (X - C ((i : ℝ) / D))) *
      (∏ i ∈ Finset.range (Q.natDegree - j), (1 - X - C ((i : ℝ) / D)))

private lemma natDegree_scaledCurtissPoly_le (Q : ℝ[X]) (N : ℕ) :
    (scaledCurtissPoly Q N).natDegree ≤ Q.natDegree := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  dsimp only [Function.comp_apply]
  have hjd : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h1 : (C (Q.coeff j) * ∏ i ∈ Finset.range j,
      (X - C ((i : ℝ) / (N + Q.natDegree : ℕ)))).natDegree ≤ j := natDegree_mul_le.trans <| by
    simp only [natDegree_C, zero_add]
    exact (natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ natDegree_X_sub_C_le _).trans (by simp))
  have h2 : (∏ i ∈ Finset.range (Q.natDegree - j),
      (1 - X - C ((i : ℝ) / (N + Q.natDegree : ℕ)))).natDegree ≤ Q.natDegree - j :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦
      (natDegree_sub_le _ _).trans (by simpa using h1X)).trans (by simp))
  exact natDegree_mul_le.trans (by omega)

private lemma pow_mul_eval_scaledCurtissPoly {Q : ℝ[X]} (hd : 1 ≤ Q.natDegree) (N : ℕ) (t : ℝ) :
    ((N + Q.natDegree : ℕ) : ℝ) ^ Q.natDegree * (scaledCurtissPoly Q N).eval t =
      (curtissPoly Q N).eval (((N + Q.natDegree : ℕ) : ℝ) * t) := by
  set d := Q.natDegree; set D : ℝ := ((N + d : ℕ) : ℝ)
  have hD0 : D ≠ 0 :=
    (show (0 : ℝ) < D by dsimp only [D]; exact_mod_cast (by omega : 0 < N + d)).ne'
  rw [scaledCurtissPoly, curtissPoly, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [fallingPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_one]
  have hDj : D ^ j * ∏ i ∈ Finset.range j, (t - (i : ℝ) / D) =
      ∏ i ∈ Finset.range j, (D * t - (i : ℝ)) := by
    rw [show D ^ j = ∏ _i ∈ Finset.range j, D by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_sub, mul_div_cancel₀ _ hD0]
  have hDdj : D ^ (d - j) * ∏ i ∈ Finset.range (d - j), (1 - t - (i : ℝ) / D) =
      ∏ i ∈ Finset.range (d - j), (D - D * t - (i : ℝ)) := by
    rw [show D ^ (d - j) = ∏ _i ∈ Finset.range (d - j), D by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hD0]
  rw [show D ^ d = D ^ j * D ^ (d - j) from by rw [← pow_add, Nat.add_sub_cancel' hjd],
    ← hDj, ← hDdj]; ring

private lemma signVariations_one_add_X_pow_mul_eq_scaledCurtissPoly {Q : ℝ[X]} (hQ : Q ≠ 0)
    (hd : 1 ≤ Q.natDegree) (N : ℕ) :
    ((1 + X) ^ N * Q).signVariations = ((List.range (N + Q.natDegree + 1)).map
      fun k : ℕ ↦
        (scaledCurtissPoly Q N).eval ((k : ℝ) / (N + Q.natDegree : ℕ))).signVariations := by
  set d := Q.natDegree; set D := N + d
  have h1X_monic : ((1 + X : ℝ[X]) ^ N).Monic := by rw [add_comm]; exact (monic_X_add_C 1).pow N
  have hprod_ne : (1 + X : ℝ[X]) ^ N * Q ≠ 0 := mul_ne_zero h1X_monic.ne_zero hQ
  have hprod_deg : ((1 + X : ℝ[X]) ^ N * Q).natDegree = D := by
    rw [h1X_monic.natDegree_mul' hQ, show (1 + X : ℝ[X]) ^ N = (X + C 1) ^ N by simp [add_comm],
      natDegree_pow_X_add_C]
  rw [signVariations, coeffList_of_ne_zero hprod_ne, hprod_deg,
    ← List.signVariations_reverse, List.map_reverse, List.reverse_reverse]
  refine List.signVariations_congr ?_
  simp only [List.map_map]
  refine List.map_congr_left fun k hk ↦ ?_
  have hkD : k ≤ D := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hLHS_pos : (0 : ℝ) < ((k.factorial * (D - k).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos k.factorial_pos (D - k).factorial_pos
  have hRHS_pos : (0 : ℝ) < (N.factorial : ℝ) * (D : ℝ) ^ d :=
    mul_pos (by exact_mod_cast N.factorial_pos) (pow_pos hD_pos d)
  have heq := mul_coeff_one_add_X_pow_mul_eq_eval_curtissPoly Q N hkD
  have hsc := pow_mul_eval_scaledCurtissPoly hd N ((k : ℝ) / (D : ℝ))
  rw [mul_div_cancel₀ _ hD_pos.ne'] at hsc; rw [← hsc] at heq
  have h1 : SignType.sign (((1 + X : ℝ[X]) ^ N * Q).coeff k) = SignType.sign
      (((k.factorial * (D - k).factorial : ℕ) : ℝ) * ((1 + X : ℝ[X]) ^ N * Q).coeff k) := by
    rw [sign_mul, sign_pos hLHS_pos, one_mul]
  have h2 : SignType.sign ((scaledCurtissPoly Q N).eval ((k : ℝ) / (D : ℝ))) = SignType.sign
      (((N.factorial : ℝ) * (D : ℝ) ^ d) * (scaledCurtissPoly Q N).eval ((k : ℝ) / (D : ℝ))) := by
    rw [sign_mul, sign_pos hRHS_pos, one_mul]
  dsimp only [Function.comp_apply]; rw [h1, h2, heq, mul_assoc]

private lemma tendsto_coeff_mul_of_tendsto_coeff {P Q : ℕ → ℝ[X]} {P₀ Q₀ : ℝ[X]}
    (hP : ∀ k, Filter.Tendsto (fun N ↦ (P N).coeff k) Filter.atTop (nhds (P₀.coeff k)))
    (hQ : ∀ k, Filter.Tendsto (fun N ↦ (Q N).coeff k) Filter.atTop (nhds (Q₀.coeff k))) :
    ∀ k, Filter.Tendsto (fun N ↦ (P N * Q N).coeff k) Filter.atTop (nhds ((P₀ * Q₀).coeff k)) :=
  fun k ↦ by simp only [coeff_mul]; exact tendsto_finsetSum _ fun x _ ↦ (hP x.1).mul (hQ x.2)

private lemma tendsto_coeff_prod_of_tendsto_coeff {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ[X]} {g : ι → ℝ[X]}
    (hf : ∀ i ∈ s, ∀ k, Filter.Tendsto (fun N ↦ (f i N).coeff k) Filter.atTop
      (nhds ((g i).coeff k))) :
    ∀ k, Filter.Tendsto (fun N ↦ (∏ i ∈ s, f i N).coeff k) Filter.atTop
      (nhds ((∏ i ∈ s, g i).coeff k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | @insert a s ha ih =>
    intro k
    have hs : ∀ i ∈ s, ∀ k, Filter.Tendsto (fun N ↦ (f i N).coeff k) Filter.atTop
        (nhds ((g i).coeff k)) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using tendsto_coeff_mul_of_tendsto_coeff
      (hf a (Finset.mem_insert_self a s)) (ih hs) k

private lemma tendsto_const_div_add_nat (c : ℝ) (d : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ c / ((N + d : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop <| Filter.tendsto_atTop_atTop.mpr fun b ↦
    let ⟨M, hM⟩ := exists_nat_ge b
    ⟨M, fun _ hn ↦ hM.trans (by exact_mod_cast (by omega : M ≤ _ + d))⟩

private lemma tendsto_coeff_scaledCurtissPoly (Q : ℝ[X]) :
    ∀ k, Filter.Tendsto (fun N ↦ (scaledCurtissPoly Q N).coeff k) Filter.atTop
      (nhds ((homogPoly Q.natDegree Q).coeff k)) := by
  set d := Q.natDegree
  have hX : ∀ i k : ℕ, Filter.Tendsto
      (fun N : ℕ ↦ (X - C ((i : ℝ) / ((N + d : ℕ) : ℝ))).coeff k)
      Filter.atTop (nhds ((X : ℝ[X]).coeff k)) := fun i k ↦ by
    rcases k with _ | _ | k <;> simp
    simpa using (tendsto_const_div_add_nat (i : ℝ) d).neg
  have h1X : ∀ i k : ℕ, Filter.Tendsto
      (fun N : ℕ ↦ (1 - X - C ((i : ℝ) / ((N + d : ℕ) : ℝ))).coeff k)
      Filter.atTop (nhds ((1 - X : ℝ[X]).coeff k)) := fun i k ↦ by
    rcases k with _ | _ | k <;> simp
    simpa using tendsto_const_nhds.sub (tendsto_const_div_add_nat (i : ℝ) d)
  intro k; simp only [scaledCurtissPoly, homogPoly, finsetSum_coeff]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hP1 : ∀ m, Filter.Tendsto (fun N ↦ (C (Q.coeff j) *
        ∏ i ∈ Finset.range j, (X - C ((i : ℝ) / ((N + d : ℕ) : ℝ)))).coeff m)
      Filter.atTop (nhds ((C (Q.coeff j) * X ^ j).coeff m)) := by
    have hprod := tendsto_coeff_prod_of_tendsto_coeff (Finset.range j)
      (g := fun _ ↦ (X : ℝ[X])) (fun i _ ↦ hX i)
    simpa [Finset.prod_const, Finset.card_range] using tendsto_coeff_mul_of_tendsto_coeff
      (fun _ ↦ tendsto_const_nhds (x := (C (Q.coeff j)).coeff _)) hprod
  exact tendsto_coeff_mul_of_tendsto_coeff hP1 (by
    simpa [Finset.prod_const, Finset.card_range] using tendsto_coeff_prod_of_tendsto_coeff
      (Finset.range (d - j)) (g := fun _ ↦ (1 - X : ℝ[X])) (fun i _ ↦ h1X i)) k

private lemma tendsto_coeff_iterate_derivative {P : ℕ → ℝ[X]} {P₀ : ℝ[X]}
    (hP : ∀ k, Filter.Tendsto (fun N ↦ (P N).coeff k) Filter.atTop (nhds (P₀.coeff k))) :
    ∀ m k, Filter.Tendsto (fun N ↦ (derivative^[m] (P N)).coeff k) Filter.atTop
      (nhds ((derivative^[m] P₀).coeff k))
  | 0, k => hP k
  | m + 1, k => by
    simp_rw [Function.iterate_succ_apply', coeff_derivative]
    exact (tendsto_coeff_iterate_derivative hP m (k + 1)).mul tendsto_const_nhds

private lemma natDegree_iterate_derivative_le (p : ℝ[X]) :
    ∀ m, (derivative^[m] p).natDegree ≤ p.natDegree
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans
      (natDegree_iterate_derivative_le p m)

private lemma eventually_abs_eval_sub_lt (Q : ℝ[X]) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(derivative^[m] (scaledCurtissPoly Q N)).eval t -
        (derivative^[m] (homogPoly Q.natDegree Q)).eval t| < η := by
  set d := Q.natDegree
  have hcoeff := tendsto_coeff_iterate_derivative (tendsto_coeff_scaledCurtissPoly Q) m
  have hsum_tendsto : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range (d + 1),
      |(derivative^[m] (scaledCurtissPoly Q N)).coeff k -
        (derivative^[m] (homogPoly d Q)).coeff k|) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range (d + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    simpa [d, sub_self, abs_zero] using
      ((hcoeff k).sub (tendsto_const_nhds (x := (derivative^[m] (homogPoly d Q)).coeff k))).abs
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_tendsto η hη
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ ?_⟩
  have hdiff_deg :
      (derivative^[m] (scaledCurtissPoly Q N) - derivative^[m] (homogPoly d Q)).natDegree < d + 1 :=
    Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le
      ((natDegree_iterate_derivative_le _ m).trans (natDegree_scaledCurtissPoly_le Q N))
      ((natDegree_iterate_derivative_le _ m).trans (natDegree_homogPoly_le d Q))))
  have hdist := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hdist
  refine lt_of_le_of_lt ?_ hdist
  rw [← eval_sub, eval_eq_sum_range' hdiff_deg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [coeff_sub, abs_mul, abs_pow, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)

end CurtissPoly

section RolleAndIVT

private lemma exists_strictMono_roots_of_signVariations_aux {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∀ (ys : List ℝ), ys.Pairwise (· < ·) → (∀ y ∈ ys, y ∈ Set.Icc a b ∧ f y ≠ 0) →
      ∀ (y₀ : ℝ) (ys' : List ℝ), ys = y₀ :: ys' →
        ∃ zs : List ℝ, zs.Pairwise (· < ·) ∧ zs.length = (ys.map f).signVariations ∧
          ∀ z ∈ zs, z ∈ Set.Ioo y₀ b ∧ f z = 0
  | [], _, _, _, _, h => by cases h
  | [_], _, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact ⟨[], by simp, by simp, fun z hz ↦ by cases hz⟩
  | y₁ :: y₂ :: ys', hpair, hmem, _, _, h => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    obtain ⟨zs', hzs'_pair, hzs'_len, hzs'_mem⟩ := exists_strictMono_roots_of_signVariations_aux hf
      (y₂ :: ys') (List.pairwise_cons.mp hpair).2
      (fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy)) y₂ ys' rfl
    have hy12 : y₁ < y₂ := (List.pairwise_cons.mp hpair).1 y₂ List.mem_cons_self
    have hy1_mem := (hmem y₁ List.mem_cons_self).1
    have hy2_mem := (hmem y₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hy1_ne := (hmem y₁ List.mem_cons_self).2
    have hy2_ne := (hmem y₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsub12 : Set.Icc y₁ y₂ ⊆ Set.Icc a b :=
      fun x hx ↦ ⟨hy1_mem.1.trans hx.1, hx.2.trans hy2_mem.2⟩
    by_cases hsgn : SignType.sign (f y₁) = SignType.sign (f y₂)
    · refine ⟨zs', hzs'_pair, ?_, fun z hz ↦ ?_⟩
      · rw [List.map_cons, List.map_cons,
          List.signVariations_cons_cons_of_ne_zero _ hy1_ne hy2_ne, hsgn]
        simpa using hzs'_len
      · have hz' := hzs'_mem z hz; exact ⟨⟨hy12.trans hz'.1.1, hz'.1.2⟩, hz'.2⟩
    · have hzw : (f y₁ < 0 ∧ 0 < f y₂) ∨ (0 < f y₁ ∧ f y₂ < 0) := by
        rcases hy1_ne.lt_or_gt with h1 | h1 <;> rcases hy2_ne.lt_or_gt with h2 | h2
        · exact False.elim (hsgn (by simp [sign_neg h1, sign_neg h2]))
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact False.elim (hsgn (by simp [sign_pos h1, sign_pos h2]))
      obtain ⟨z₀, hz₀_mem, hz₀_eval⟩ : ∃ z₀ ∈ Set.Ioo y₁ y₂, f z₀ = 0 := by
        rcases hzw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact intermediate_value_Ioo hy12.le (hf.mono hsub12) ⟨h1, h2⟩
        · exact intermediate_value_Ioo' hy12.le (hf.mono hsub12) ⟨h2, h1⟩
      refine ⟨z₀ :: zs', List.pairwise_cons.mpr ⟨fun z hz ↦ hz₀_mem.2.trans (hzs'_mem z hz).1.1,
          hzs'_pair⟩, ?_, fun z hz ↦ ?_⟩
      · conv_rhs => rw [List.map_cons, List.map_cons]
        rw [List.length_cons, hzs'_len, List.map_cons,
          List.signVariations_cons_cons_of_ne_zero _ hy1_ne hy2_ne]; simp [hsgn]
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨⟨hz₀_mem.1, hz₀_mem.2.trans_le hy2_mem.2⟩, hz₀_eval⟩
        · have hz'' := hzs'_mem z hz'; exact ⟨⟨hy12.trans hz''.1.1, hz''.1.2⟩, hz''.2⟩

private lemma exists_strictMono_roots_of_signVariations {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (xs : List ℝ) (hxs : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, x ∈ Set.Icc a b) :
    ∃ zs : List ℝ, zs.Pairwise (· < ·) ∧ zs.length = (xs.map f).signVariations ∧
      ∀ z ∈ zs, z ∈ Set.Ioo a b ∧ f z = 0 := by
  let ys := xs.filter (fun x ↦ !decide (f x = 0))
  rw [← show (ys.map f).signVariations = (xs.map f).signVariations by
    rw [show ys.map f = (xs.map f).filter (fun r ↦ !decide (r = 0)) by
      simp [ys, List.filter_map, Function.comp_def], List.signVariations_filter_ne_zero]]
  cases hy : ys with
  | nil => exact ⟨[], by simp, by simp, fun z hz ↦ by cases hz⟩
  | cons y₀ ys' =>
    have hmem' : ∀ y ∈ y₀ :: ys', y ∈ Set.Icc a b ∧ f y ≠ 0 := fun y hy' ↦ by
      have h := List.mem_filter.mp (hy ▸ hy'); exact ⟨hmem y h.1, by simpa using h.2⟩
    obtain ⟨zs, hzs_pair, hzs_len, hzs_mem⟩ := exists_strictMono_roots_of_signVariations_aux hf
      (y₀ :: ys') (hy ▸ hxs.sublist List.filter_sublist) hmem' y₀ ys' rfl
    refine ⟨zs, hzs_pair, by simpa [hy] using hzs_len, fun z hz ↦ ?_⟩
    have hz' := hzs_mem z hz
    exact ⟨⟨(hmem' y₀ List.mem_cons_self).1.1.trans_lt hz'.1.1, hz'.1.2⟩, hz'.2⟩

private lemma exists_strictMono_derivative_roots_of_roots_aux (p : ℝ[X]) {b : ℝ} :
    ∀ (l : List ℝ), l.Pairwise (· < ·) → (∀ x ∈ l, x ≤ b ∧ p.eval x = 0) →
      ∀ (x₀ : ℝ) (ls : List ℝ), l = x₀ :: ls →
        ∃ l' : List ℝ, l'.Pairwise (· < ·) ∧ l.length ≤ l'.length + 1 ∧
          ∀ y ∈ l', y ∈ Set.Ioo x₀ b ∧ p.derivative.eval y = 0
  | [], _, _, _, _, h => by cases h
  | [_], _, _, _, _, h => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h; exact ⟨[], by simp, by simp, fun y hy ↦ by cases hy⟩
  | x₁ :: x₂ :: xs, hpair, hmem, _, _, h => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    obtain ⟨l', hl'_pair, hl'_len, hl'_mem⟩ := exists_strictMono_derivative_roots_of_roots_aux p
      (x₂ :: xs) (List.pairwise_cons.mp hpair).2
      (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)) x₂ xs rfl
    have hx12 : x₁ < x₂ := (List.pairwise_cons.mp hpair).1 x₂ List.mem_cons_self
    have hx2_le := (hmem x₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    obtain ⟨y₀, hy₀_mem, hy₀_eval⟩ := exists_hasDerivAt_eq_zero hx12 p.continuous.continuousOn
      ((hmem x₁ List.mem_cons_self).2.trans
        (hmem x₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2.symm) (fun x _ ↦ p.hasDerivAt x)
    refine ⟨y₀ :: l', List.pairwise_cons.mpr ⟨fun y hy ↦ hy₀_mem.2.trans (hl'_mem y hy).1.1,
        hl'_pair⟩, by simpa using hl'_len, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨⟨hy₀_mem.1, hy₀_mem.2.trans_le hx2_le⟩, hy₀_eval⟩
    · have hy'' := hl'_mem y hy'; exact ⟨⟨hx12.trans hy''.1.1, hy''.1.2⟩, hy''.2⟩

private lemma list_length_le_of_iterate_derivative_ne_zero {a b : ℝ} :
    ∀ (k : ℕ) (p : ℝ[X]) (l : List ℝ), l.Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ Set.Icc a b ∧ p.eval x = 0) →
      (∀ x ∈ Set.Icc a b, (derivative^[k] p).eval x ≠ 0) → l.length ≤ k
  | 0, _, [], _, _, _ => by simp
  | 0, _, x :: _, _, hmem, hderiv =>
    False.elim (hderiv x (hmem x List.mem_cons_self).1 (hmem x List.mem_cons_self).2)
  | _ + 1, _, [], _, _, _ => by simp
  | k + 1, p, x₀ :: xs, hpair, hmem, hderiv => by
    have hx₀ := (hmem x₀ List.mem_cons_self).1
    obtain ⟨l', hl'_pair, hl'_len, hl'_mem⟩ := exists_strictMono_derivative_roots_of_roots_aux p
      (x₀ :: xs) hpair (fun x hx ↦ ⟨(hmem x hx).1.2, (hmem x hx).2⟩) x₀ xs rfl
    have hl'_le := list_length_le_of_iterate_derivative_ne_zero k p.derivative l' hl'_pair
      (fun y hy ↦ let hy' := hl'_mem y hy; ⟨⟨hx₀.1.trans hy'.1.1.le, hy'.1.2.le⟩, hy'.2⟩)
      (fun x hx ↦ by rw [← Function.iterate_succ_apply]; exact hderiv x hx)
    omega

private lemma list_length_le_sum_filter {α β : Type*}
    (Z : Finset β) (P : β → α → Prop) [∀ t, DecidablePred (P t)] :
    ∀ (zs : List α), (∀ z ∈ zs, ∃ t ∈ Z, P t z) →
      zs.length ≤ ∑ t ∈ Z, (zs.filter fun z ↦ decide (P t z)).length
  | [], _ => by simp
  | z :: zs, h => by
    obtain ⟨t₀, ht₀Z, ht₀z⟩ := h z List.mem_cons_self
    have ih := list_length_le_sum_filter Z P zs fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
    have hsplit : ∑ t ∈ Z, ((z :: zs).filter fun w ↦ decide (P t w)).length =
        (∑ t ∈ Z, (zs.filter fun w ↦ decide (P t w)).length) +
          ∑ t ∈ Z, (if P t z then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by by_cases htz : P t z <;> simp [htz]
    have hone : 1 ≤ ∑ t ∈ Z, (if P t z then 1 else 0) := by
      simpa [ht₀z] using Finset.single_le_sum (f := fun t ↦ if P t z then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) ht₀Z
    rw [List.length_cons, hsplit]; omega

end RolleAndIVT

section CurtissTheorem

private lemma exists_homogPoly_isolating_bounds {tildeQ : ℝ[X]} (htildeQ_ne : tildeQ ≠ 0)
    (htildeQ0 : tildeQ.eval 0 ≠ 0) (htildeQ1 : tildeQ.eval 1 ≠ 0) :
    let Z : Finset ℝ := tildeQ.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)
    let m : ℝ → ℕ := fun t ↦ tildeQ.rootMultiplicity t
    ∃ ε η : ℝ, ∃ δ : ℝ → ℝ, 0 < ε ∧ 0 < η ∧ (∀ t ∈ Z, 0 < δ t) ∧
      (∀ t ∈ Z, Set.Icc (t - ε) (t + ε) ⊆ Set.Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Z, ∀ x ∈ Set.Icc (t - ε) (t + ε), δ t ≤ |(derivative^[m t] tildeQ).eval x|) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1 \ ⋃ t ∈ Z, Set.Ioo (t - ε) (t + ε), η ≤ |tildeQ.eval x|) := by
  classical
  intro Z m
  have hm_ne : ∀ t ∈ Z, (derivative^[m t] tildeQ).eval t ≠ 0 := fun t _ ↦ by
    rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (m t).factorial_ne_zero)
      (eval_divByMonic_pow_rootMultiplicity_ne_zero t htildeQ_ne)
  have hlocal : ∀ t ∈ Z, ∃ r : ℝ, 0 < r ∧ ∀ x, |x - t| ≤ r →
      (derivative^[m t] tildeQ).eval x ≠ 0 := by
    intro t ht
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp
      ((derivative^[m t] tildeQ).continuous.continuousAt.eventually_ne (hm_ne t ht))
    exact ⟨r₀ / 2, half_pos hr₀_pos, fun x hx ↦ hr₀ (by rw [Real.dist_eq]; linarith)⟩
  choose r hr_pos hr_ne using fun t (ht : t ∈ Z) ↦ hlocal t ht
  have heps_exists : ∃ ε : ℝ, 0 < ε ∧
      ∀ t (ht : t ∈ Z), ε ≤ t / 2 ∧ ε ≤ (1 - t) / 2 ∧ ε ≤ r t ht := by
    by_cases hZ : Z.Nonempty
    · let S_all : Finset ℝ := (Z.attach.image fun t ↦ r t.1 t.2) ∪
        (Z.image fun t ↦ t / 2) ∪ (Z.image fun t ↦ (1 - t) / 2)
      obtain ⟨t₀, ht₀⟩ := hZ
      have hS_ne : S_all.Nonempty := ⟨t₀ / 2, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₀))⟩
      refine ⟨S_all.min' hS_ne, (Finset.lt_min'_iff S_all hS_ne).mpr fun y hy ↦ ?_,
          fun t ht ↦ ⟨Finset.min'_le S_all _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ ht))),
          Finset.min'_le S_all _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)),
          Finset.min'_le S_all _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem (fun t : {x // x ∈ Z} ↦ r t.1 t.2)
              (Finset.mem_attach Z ⟨t, ht⟩))))⟩⟩
      simp only [S_all, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hy
      rcases hy with ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact hr_pos t ht
      · have := (Finset.mem_filter.mp ht).2.1; linarith
      · have := (Finset.mem_filter.mp ht).2.2; linarith
    · exact ⟨1 / 4, by norm_num, fun t ht ↦ False.elim (hZ ⟨t, ht⟩)⟩
  obtain ⟨ε, hε_pos, hε⟩ := heps_exists
  have hIcc_sub : ∀ t ∈ Z, Set.Icc (t - ε) (t + ε) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht x hx ↦
    let h1 := (hε t ht).1; let h2 := (hε t ht).2.1; let ht_ioo := (Finset.mem_filter.mp ht).2
    ⟨by linarith [hx.1, ht_ioo.1], by linarith [hx.2, ht_ioo.2]⟩
  have hdelta_exists : ∀ t, ∃ d : ℝ, 0 < d ∧ (t ∈ Z → ∀ x ∈ Set.Icc (t - ε) (t + ε),
      d ≤ |(derivative^[m t] tildeQ).eval x|) := fun t ↦ by
    by_cases ht : t ∈ Z
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
        (⟨t, by linarith, by linarith⟩ : (Set.Icc (t - ε) (t + ε)).Nonempty)
        (derivative^[m t] tildeQ).continuous.abs.continuousOn
      exact ⟨|(derivative^[m t] tildeQ).eval x₀|, abs_pos.mpr <| hr_ne t ht x₀ <|
        (abs_sub_le_iff.mpr ⟨by linarith [hx₀_mem.2], by linarith [hx₀_mem.1]⟩).trans
          (hε t ht).2.2, fun _ x hx ↦ hx₀_min hx⟩
    · exact ⟨1, one_pos, fun h ↦ False.elim (ht h)⟩
  choose δ hδ_pos hδ_min using hdelta_exists
  let K : Set ℝ := Set.Icc (0 : ℝ) 1 \ ⋃ t ∈ Z, Set.Ioo (t - ε) (t + ε)
  have hK_ne : ∀ x ∈ K, tildeQ.eval x ≠ 0 := fun x hx hzx ↦ hx.2 <| Set.mem_biUnion
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots htildeQ_ne).mpr hzx), by
      rcases eq_or_lt_of_le hx.1.1 with rfl | hx0; · exact False.elim (htildeQ0 hzx)
      rcases eq_or_lt_of_le hx.1.2 with rfl | hx1; · exact False.elim (htildeQ1 hzx)
      exact ⟨hx0, hx1⟩⟩) ⟨by linarith, by linarith⟩
  obtain ⟨η, hη_pos, hη_min⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, η ≤ |tildeQ.eval x| := by
    by_cases hK : K.Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.sdiff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)) Set.sdiff_subset).exists_isMinOn
        hK tildeQ.continuous.abs.continuousOn
      exact ⟨|tildeQ.eval x₀|, abs_pos.mpr (hK_ne x₀ hx₀_mem), fun x hx ↦ hx₀_min hx⟩
    · exact ⟨1, one_pos, fun x hx ↦ False.elim (hK ⟨x, hx⟩)⟩
  exact ⟨ε, η, δ, hε_pos, hη_pos, fun t _ ↦ hδ_pos t, hIcc_sub, fun t ht ↦ hδ_min t ht, hη_min⟩

private lemma eventually_signVariations_one_add_X_pow_mul_eq_of_eval_zero_ne_zero
    {Q : ℝ[X]} (hQ : Q ≠ 0) (hQ0 : Q.eval 0 ≠ 0) (hd : 1 ≤ Q.natDegree) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((1 + X) ^ N * Q).signVariations = Q.roots.countP (0 < ·) := by
  classical
  set d := Q.natDegree; set tildeQ := homogPoly d Q
  obtain ⟨htildeQ_ne, htildeQ0, htildeQ1, hroot_sum⟩ :=
    exists_homogPoly_posRoot_factorization hQ hQ0
  let Z : Finset ℝ := tildeQ.roots.toFinset.filter (· ∈ Set.Ioo (0 : ℝ) 1)
  let m : ℝ → ℕ := fun t ↦ tildeQ.rootMultiplicity t
  obtain ⟨ε, η, δ, _, hη_pos, hδ_pos, hIcc_sub, hδ_min, hη_min⟩ :=
    exists_homogPoly_isolating_bounds htildeQ_ne htildeQ0 htildeQ1
  filter_upwards [eventually_abs_eval_sub_lt Q 0 hη_pos,
    (Filter.eventually_all_finset Z).mpr fun t ht ↦
      eventually_abs_eval_sub_lt Q (m t) (hδ_pos t ht)] with N hNK hNZ
  set D := N + d
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hdescartes : Q.roots.countP (0 < ·) ≤ ((1 + X) ^ N * Q).signVariations := by
    have h1X_ne : (1 + X : ℝ[X]) ^ N ≠ 0 := by
      rw [add_comm]; exact pow_ne_zero N (X_add_C_ne_zero 1)
    have hroots : ((1 + X : ℝ[X]) ^ N * Q).roots = N • ({-1} : Multiset ℝ) + Q.roots := by
      rw [roots_mul (mul_ne_zero h1X_ne hQ), roots_pow,
        show (1 + X : ℝ[X]) = X + C 1 by simp [add_comm], roots_X_add_C]
    rw [← show ((1 + X : ℝ[X]) ^ N * Q).roots.countP (0 < ·) = Q.roots.countP (0 < ·) by
      rw [hroots, Multiset.countP_add, Multiset.countP_eq_zero.mpr fun x hx ↦ by
        have hx_eq : x = -1 := by simpa using Multiset.mem_of_mem_nsmul hx
        linarith, zero_add]]
    exact roots_countP_pos_le_signVariations _
  have hupper : ((1 + X) ^ N * Q).signVariations ≤ Q.roots.countP (0 < ·) := by
    rw [signVariations_one_add_X_pow_mul_eq_scaledCurtissPoly hQ hd N]
    set G := scaledCurtissPoly Q N
    let xs : List ℝ := (List.range (D + 1)).map fun k : ℕ ↦ (k : ℝ) / (D : ℝ)
    obtain ⟨zs, hzs_pair, hzs_len, hzs_mem⟩ := exists_strictMono_roots_of_signVariations
      G.continuous.continuousOn xs
      (by rw [List.pairwise_map]; exact List.pairwise_lt_range.imp fun {a b} hab ↦
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hD_pos)
      fun x hx ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact ⟨div_nonneg (Nat.cast_nonneg k) hD_pos.le,
          (div_le_one hD_pos).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (List.mem_range.mp hk)))⟩
    have hzs_in_Z : ∀ z ∈ zs, ∃ t ∈ Z, z ∈ Set.Icc (t - ε) (t + ε) := fun z hz ↦ by
      have hz_icc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (hzs_mem z hz).1
      by_contra hnot; push Not at hnot
      have hdiff : |G.eval z - tildeQ.eval z| < η := by simpa using hNK z hz_icc
      rw [(hzs_mem z hz).2, zero_sub, abs_neg] at hdiff
      linarith [hη_min z ⟨hz_icc, fun hmem_union ↦ by
        obtain ⟨t, ht, htz⟩ := Set.mem_iUnion₂.mp hmem_union
        exact hnot t ht (Set.Ioo_subset_Icc_self htz)⟩]
    have hfilt_le : ∀ t ∈ Z,
        (zs.filter fun z ↦ decide (z ∈ Set.Icc (t - ε) (t + ε))).length ≤ m t := fun t ht ↦
      list_length_le_of_iterate_derivative_ne_zero (a := t - ε) (b := t + ε)
        (m t) G _ (hzs_pair.sublist List.filter_sublist)
        (fun z hz ↦ let hz' := List.mem_filter.mp hz; ⟨by simpa using hz'.2, (hzs_mem z hz'.1).2⟩)
        (fun x hx h0 ↦ by
          have hdiff := hNZ t ht x (Set.Ioo_subset_Icc_self (hIcc_sub t ht hx))
          have hmin : δ t ≤ |(derivative^[m t] tildeQ).eval x| := by
            simpa [m, tildeQ] using hδ_min t ht x hx
          rw [h0, zero_sub, abs_neg] at hdiff; linarith)
    calc
      ((List.range (D + 1)).map fun k : ℕ ↦ G.eval ((k : ℝ) / (D : ℝ))).signVariations
          = zs.length := by
            dsimp only [xs] at hzs_len; rw [List.map_map] at hzs_len; exact hzs_len.symm
      _ ≤ ∑ t ∈ Z, (zs.filter fun z ↦ decide (z ∈ Set.Icc (t - ε) (t + ε))).length :=
          list_length_le_sum_filter Z (fun t z ↦ z ∈ Set.Icc (t - ε) (t + ε)) zs hzs_in_Z
      _ ≤ ∑ t ∈ Z, m t := Finset.sum_le_sum hfilt_le
      _ = Q.roots.countP (0 < ·) := hroot_sum
  exact le_antisymm hupper hdescartes

/-- **Curtiss's Sign-Variation Theorem** (asymptotic `(1 + X) ^ N * P` form): for every nonzero
real polynomial `P : ℝ[X]`, multiplying by `(1 + X) ^ N` eventually reduces the coefficient sign
variations to the exact number of positive real roots of `P` counted with multiplicity. -/
theorem eventually_signVariations_one_add_X_pow_mul_eq {P : ℝ[X]} (hP : P ≠ 0) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((1 + X) ^ N * P).signVariations = P.roots.countP (0 < ·) := by
  let r := P.rootMultiplicity 0; let Q := P /ₘ (X - C (0 : ℝ)) ^ r
  have hPfac : X ^ r * Q = P := by
    simpa [r, Q, C_0, sub_zero] using P.pow_mul_divByMonic_rootMultiplicity_eq 0
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP (by rw [← hPfac, h0, mul_zero])
  have hQ0 : Q.eval 0 ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hP
  have hroots_eq : P.roots.countP (0 < ·) = Q.roots.countP (0 < ·) := by
    have hmul : P.roots = (X ^ r : ℝ[X]).roots + Q.roots := by
      conv_lhs => rw [← hPfac]; exact roots_mul (hPfac.symm ▸ hP)
    rw [hmul, Multiset.countP_add, roots_X_pow, Multiset.countP_eq_zero.mpr fun x hx ↦ by
      have hx0 : x = 0 := by simpa using Multiset.mem_of_mem_nsmul hx
      linarith, zero_add]
  have hsv_eq : ∀ N : ℕ, ((1 + X) ^ N * P).signVariations = ((1 + X) ^ N * Q).signVariations :=
    fun N ↦ by
      rw [← hPfac, ← mul_assoc, mul_comm ((1 + X) ^ N) (X ^ r), mul_assoc, signVariations_X_pow_mul]
  simp_rw [hsv_eq, hroots_eq]
  by_cases hd : Q.natDegree = 0
  · refine Filter.Eventually.of_forall fun N ↦ ?_
    have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hd
    have hQc0 : Q.coeff 0 ≠ 0 := by simpa [coeff_zero_eq_eval_zero] using hQ0
    rw [show Q.roots = 0 by rw [hQC, roots_C], Multiset.countP_zero, hQC, mul_comm,
      signVariations_C_mul _ hQc0]
    exact signVariations_eq_zero_of_forall_nonneg fun i ↦ by
      rw [coeff_one_add_X_pow]; exact Nat.cast_nonneg _
  · exact eventually_signVariations_one_add_X_pow_mul_eq_of_eval_zero_ne_zero hQ_ne hQ0
      (Nat.pos_of_ne_zero hd)

/-- **Curtiss's Sign-Variation Theorem** (existential `(1 + X) ^ N * P` form): for every nonzero
real polynomial `P : ℝ[X]`, there exists `N : ℕ` such that `((1 + X) ^ N * P).signVariations`
equals the number of positive real roots of `P` counted with multiplicity. -/
theorem exists_nat_signVariations_one_add_X_pow_mul_eq {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ N : ℕ, ((1 + X) ^ N * P).signVariations = P.roots.countP (0 < ·) :=
  (eventually_signVariations_one_add_X_pow_mul_eq hP).exists

/-- **Curtiss's Sign-Variation Theorem** (existential multiplier form): for every nonzero real
polynomial `P : ℝ[X]`, there exists a nonzero polynomial `μ : ℝ[X]` such that
`(μ * P).signVariations` equals the number of positive real roots of `P` counted with
multiplicity. -/
theorem exists_mul_signVariations_eq_roots_countP_pos {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ μ : ℝ[X], μ ≠ 0 ∧ (μ * P).signVariations = P.roots.countP (0 < ·) := by
  obtain ⟨N, hN⟩ := exists_nat_signVariations_one_add_X_pow_mul_eq hP
  exact ⟨(1 + X) ^ N, by rw [add_comm]; exact pow_ne_zero N (X_add_C_ne_zero 1), hN⟩

private lemma forall_nonneg_of_firstSign_eq_one_of_signVariations_eq_zero :
    ∀ {l : List ℝ}, List.firstSign l = 1 → l.signVariations = 0 → ∀ x ∈ l, 0 ≤ x
  | [], hfirst, _, _, _ => by simp at hfirst
  | a :: l, hfirst, hsv, x, hx =>
    if ha : a = 0 then by
      subst ha; rw [List.firstSign_zero_cons] at hfirst; rw [List.signVariations_zero_cons] at hsv
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact forall_nonneg_of_firstSign_eq_one_of_signVariations_eq_zero hfirst hsv x hx'
    else by
      rw [List.firstSign_cons_of_ne_zero _ ha] at hfirst
      rw [List.signVariations_cons, hfirst] at hsv
      have hl_first : List.firstSign l ≠ -1 := fun hneg ↦ by simp [hneg] at hsv
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (sign_eq_one_iff.mp hfirst).le
      · rcases (List.firstSign l).trichotomy with hneg | h0 | h1
        · exact absurd hneg hl_first
        · rw [List.firstSign_eq_zero_iff.mp h0 x hx']
        · exact forall_nonneg_of_firstSign_eq_one_of_signVariations_eq_zero h1 (by omega) x hx'

/-- **Poincaré–Meissner–Curtiss Theorem** over `ℝ[X]`: every nonzero real polynomial `P : ℝ[X]`
with positive leading coefficient and no positive real roots admits `N : ℕ` such that all
coefficients of `(1 + X) ^ N * P` are nonnegative. -/
theorem exists_nat_forall_nonneg_coeff_one_add_X_pow_mul {P : ℝ[X]} (hP : P ≠ 0)
    (hlead : 0 < P.leadingCoeff) (hpos : ∀ x : ℝ, 0 < x → P.eval x ≠ 0) :
    ∃ N : ℕ, ∀ i : ℕ, 0 ≤ ((1 + X) ^ N * P).coeff i := by
  obtain ⟨N, hN⟩ := exists_nat_signVariations_one_add_X_pow_mul_eq hP
  rw [Multiset.countP_eq_zero.mpr fun x hx hx_pos ↦ hpos x hx_pos ((mem_roots hP).mp hx)] at hN
  refine ⟨N, fun i ↦ ?_⟩
  set R := (1 + X : ℝ[X]) ^ N * P
  have h1X_monic : ((1 + X : ℝ[X]) ^ N).Monic := by rw [add_comm]; exact (monic_X_add_C 1).pow N
  have hR_ne : R ≠ 0 := mul_ne_zero h1X_monic.ne_zero hP
  have hR_lead : 0 < R.leadingCoeff := by
    dsimp only [R]; rwa [leadingCoeff_mul, h1X_monic.leadingCoeff, one_mul]
  obtain ⟨ls, hls⟩ := coeffList_eq_cons_leadingCoeff hR_ne
  have hall := forall_nonneg_of_firstSign_eq_one_of_signVariations_eq_zero
    (by rw [hls, List.firstSign_cons_of_ne_zero _ hR_lead.ne', sign_pos hR_lead]) hN
  by_cases hi : i ≤ R.natDegree
  · exact hall (R.coeff i) (by
      rw [coeffList_of_ne_zero hR_ne, List.mem_map]
      exact ⟨i, List.mem_reverse.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hi)), rfl⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)]

/-- **Poincaré–Meissner–Curtiss Theorem** over `ℤ[X]`: every nonzero integer polynomial `P : ℤ[X]`
with positive leading coefficient and no positive real roots admits `N : ℕ` such that all integer
coefficients of `(1 + X) ^ N * P` are nonnegative. -/
theorem exists_nat_forall_nonneg_coeff_one_add_X_pow_mul_int {P : ℤ[X]} (hP : P ≠ 0)
    (hlead : 0 < P.leadingCoeff)
    (hpos : ∀ x : ℝ, 0 < x → (P.map (Int.castRingHom ℝ)).eval x ≠ 0) :
    ∃ N : ℕ, ∀ i : ℕ, 0 ≤ ((1 + X) ^ N * P).coeff i := by
  let φ := Int.castRingHom ℝ; have hφ : Function.Injective φ := Int.cast_injective
  obtain ⟨N, hN⟩ := exists_nat_forall_nonneg_coeff_one_add_X_pow_mul
    ((Polynomial.map_ne_zero_iff hφ).mpr hP)
    (by rw [leadingCoeff_map_of_injective hφ]; simpa [φ] using hlead) hpos
  refine ⟨N, fun i ↦ ?_⟩
  have hi := hN i
  rw [← Polynomial.map_X (f := φ), ← Polynomial.map_one φ, ← Polynomial.map_add,
    ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map] at hi
  simpa [φ] using hi

/-- Non-vacuity witness: `X ^ 2 - 2 * X + 2 : ℝ[X]` has `signVariations = 2` despite having no
real roots, while `(1 + X) ^ 4 * (X ^ 2 - 2 * X + 2)` has all coefficients nonnegative and
`signVariations = 0`. -/
theorem signVariations_X_sq_sub_two_X_add_two :
    (X ^ 2 - 2 * X + 2 : ℝ[X]).signVariations = 2 ∧
      (∀ i : ℕ, 0 ≤ ((1 + X) ^ 4 * (X ^ 2 - 2 * X + 2 : ℝ[X])).coeff i) ∧
        ((1 + X) ^ 4 * (X ^ 2 - 2 * X + 2 : ℝ[X])).signVariations = 0 := by
  have hP_ne : (X ^ 2 - 2 * X + 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0; norm_num at h
  have hP_deg : (X ^ 2 - 2 * X + 2 : ℝ[X]).natDegree = 2 :=
    le_antisymm ((natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le 2) (natDegree_mul_le.trans (by simp)))) (by simp)))
      (le_natDegree_of_ne_zero (by simp [coeff_X]))
  have hsv2 : (X ^ 2 - 2 * X + 2 : ℝ[X]).signVariations = 2 := by
    rw [signVariations, coeffList_of_ne_zero hP_ne, hP_deg,
      show ((List.range 3).reverse.map (X ^ 2 - 2 * X + 2 : ℝ[X]).coeff) = [1, -2, 2] by
        simp [List.range_succ, coeff_X],
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]; simp
  have hnonneg : ∀ i : ℕ, 0 ≤ ((1 + X) ^ 4 * (X ^ 2 - 2 * X + 2 : ℝ[X])).coeff i := fun i ↦ by
    rw [show (1 + X : ℝ[X]) ^ 4 * (X ^ 2 - 2 * X + 2) =
      X ^ 6 + 2 * X ^ 5 + 5 * X ^ 2 + 6 * X + 2 by ring]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [coeff_X_pow, coeff_X]
  exact ⟨hsv2, hnonneg, signVariations_eq_zero_of_forall_nonneg hnonneg⟩

/-- Non-vacuity witness with a repeated positive root: there exists `N : ℕ` such that
`((1 + X) ^ N * (X - 1 : ℝ[X]) ^ 2).signVariations = 2`. -/
theorem signVariations_one_add_X_pow_mul_X_sub_one_sq :
    ∃ N : ℕ, ((1 + X) ^ N * (X - 1 : ℝ[X]) ^ 2).signVariations = 2 := by
  have hne : (X - 1 : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero 1)
  obtain ⟨N, hN⟩ := exists_nat_signVariations_one_add_X_pow_mul_eq hne
  refine ⟨N, hN.trans ?_⟩
  rw [roots_pow, show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_X_sub_C, Multiset.countP_eq_card.mpr]
  · simp
  · exact fun x hx ↦ by
      have hx1 : x = 1 := by simpa using Multiset.mem_of_mem_nsmul hx
      linarith

end CurtissTheorem

end Polynomial
