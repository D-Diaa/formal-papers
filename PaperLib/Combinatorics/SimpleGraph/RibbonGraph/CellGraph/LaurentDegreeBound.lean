module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentRecursion

/-!
# Sharp Laurent Degree Bound for Higher-Genus Catalan Polynomials

This module proves the sharp $\ell^1$-degree bound
`HasLaurentDegLE (6 * g + 3 * n - 6) (catalanRecPoly g n)` for every stable pair
`(g, n)` with `0 < n` and `2 < 2 * g + n`, using shifted and double-shifted $\ell^1$-degree
estimates propagated across formal integration, differentiation, divided differences, quadratic
and linear prefactors, diagonal specialization, and subset embeddings, under standard Lean axioms.

## Main results

* `PaperLib.CellGraph.hasLaurentDegLE_catalanRecPoly`: every stable `catalanRecPoly g n` has
  Laurent $\ell^1$-degree at most `6 * g + 3 * n - 6`.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Theorem 3.3.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315, Theorem 1.1.
-/

public section

open Finset

namespace PaperLib.CellGraph

/-! ### Shifted Degree Bounds and `hasLaurentDegLE_catalanRecPoly` -/

private def shiftedAbsDeg {m : ℕ} (e : Fin (m + 1) →₀ ℤ) : ℕ :=
  (e 0 + 1).natAbs + ∑ j : Fin m, (e j.succ).natAbs

private def HasShiftedDegLE {m : ℕ} (D : ℕ) (G : LaurentPoly (m + 1)) : Prop :=
  ∀ e ∈ G.coeff.support, shiftedAbsDeg e ≤ D

private def HasDoubleShiftedDegLE {m : ℕ} (D : ℕ) (P : LaurentPoly (m + 1)) : Prop :=
  ∀ e ∈ P.coeff.support, (e 0 + 2).natAbs + ∑ j : Fin m, (e j.succ).natAbs ≤ D

private lemma succAbove_succ_zero {m : ℕ} (k : Fin (m + 1)) :
    k.succ.succAbove (0 : Fin (m + 1)) = 0 := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]
  rfl

private lemma succ_succAbove_eq {m : ℕ} (k : Fin (m + 1)) (j : Fin m) :
    (k.succAbove j).succ = k.succ.succAbove j.succ := by
  apply Fin.ext
  simp only [Fin.val_succ, Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]; omega

private lemma hasShiftedDegLE_zero {m D : ℕ} : HasShiftedDegLE D (0 : LaurentPoly (m + 1)) :=
  fun _ he ↦ by simp at he

private lemma hasShiftedDegLE_add {m D : ℕ} {F G : LaurentPoly (m + 1)}
    (hF : HasShiftedDegLE D F) (hG : HasShiftedDegLE D G) : HasShiftedDegLE D (F + G) :=
  fun e he ↦ (Finset.mem_union.mp (Finsupp.support_add he)).elim (hF e) (hG e)

private lemma hasShiftedDegLE_smul {m D : ℕ} (c : ℚ) {F : LaurentPoly (m + 1)}
    (hF : HasShiftedDegLE D F) : HasShiftedDegLE D (c • F) :=
  fun e he ↦ hF e (Finsupp.support_smul he)

private lemma hasShiftedDegLE_sum {m D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPoly (m + 1)) (hf : ∀ a ∈ s, HasShiftedDegLE D (f a)) :
    HasShiftedDegLE D (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasShiftedDegLE_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasShiftedDegLE_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma hasDoubleShiftedDegLE_zero {m D : ℕ} :
    HasDoubleShiftedDegLE D (0 : LaurentPoly (m + 1)) := fun _ he ↦ by simp at he

private lemma hasDoubleShiftedDegLE_add {m D : ℕ} {F G : LaurentPoly (m + 1)}
    (hF : HasDoubleShiftedDegLE D F) (hG : HasDoubleShiftedDegLE D G) :
    HasDoubleShiftedDegLE D (F + G) :=
  fun e he ↦ (Finset.mem_union.mp (Finsupp.support_add he)).elim (hF e) (hG e)

private lemma hasDoubleShiftedDegLE_sum {m D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPoly (m + 1)) (hf : ∀ a ∈ s, HasDoubleShiftedDegLE D (f a)) :
    HasDoubleShiftedDegLE D (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDoubleShiftedDegLE_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasDoubleShiftedDegLE_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma hasLaurentDegLE_laurentIntFromNegOne {m D : ℕ} {G : LaurentPoly (m + 1)}
    (hG : HasShiftedDegLE D G) : HasLaurentDegLE D (laurentIntFromNegOne G) := by
  rw [laurentPoly_eq_sum_single G, Finsupp.sum, map_sum]
  have hsum : ∀ (s : Finset (Fin (m + 1) →₀ ℤ)),
      (∀ e ∈ s,
        HasLaurentDegLE D (laurentIntFromNegOne (AddMonoidAlgebra.single e (G.coeff e)))) →
      HasLaurentDegLE D
        (∑ e ∈ s, laurentIntFromNegOne (AddMonoidAlgebra.single e (G.coeff e))) := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hasLaurentDegLE_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hasLaurentDegLE_add (hs a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
  refine hsum _ fun e he ↦ ?_
  rw [laurentIntFromNegOne_single]
  split_ifs with heven
  · refine hasLaurentDegLE_smul _ (hasLaurentDegLE_add ?_ ?_)
    · refine hasLaurentDegLE_mono ?_ (hasLaurentDegLE_single _ _)
      have hdeg : expAbsDeg (e + Finsupp.single 0 1) = shiftedAbsDeg e := by
        simp [expAbsDeg_eq_sum, shiftedAbsDeg, Fin.sum_univ_succ, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)]
      rw [hdeg]; exact hG e he
    · refine hasLaurentDegLE_mono ?_ (hasLaurentDegLE_single _ _)
      have hdeg : expAbsDeg (e.erase 0) ≤ shiftedAbsDeg e := by
        simp only [expAbsDeg_eq_sum, shiftedAbsDeg, Fin.sum_univ_succ, Finsupp.erase_same,
          Int.natAbs_zero, zero_add]
        have : ∀ j : Fin m, (e.erase 0) j.succ = e j.succ := fun j ↦
          Finsupp.erase_ne (Fin.succ_ne_zero j)
        simp only [this]; omega
      exact le_trans hdeg (hG e he)
  · exact hasLaurentDegLE_zero

private lemma hasShiftedDegLE_laurentDeriv_zero {m D : ℕ} {F : LaurentPoly (m + 1)}
    (hF : HasLaurentDegLE D F) : HasShiftedDegLE D (laurentDeriv 0 F) := by
  intro a ha
  have hne : (laurentDeriv 0 F).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [coeff_laurentDeriv] at hne
  have h2 : F.coeff (a + Finsupp.single 0 1) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hle := hF (a + Finsupp.single 0 1) (Finsupp.mem_support_iff.mpr h2)
  have heq : shiftedAbsDeg a = expAbsDeg (a + Finsupp.single 0 1) := by
    simp [expAbsDeg_eq_sum, shiftedAbsDeg, Fin.sum_univ_succ, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)]
  rw [heq]; exact hle

private lemma hasShiftedDegLE_insertZeroVar {m D : ℕ} (k : Fin (m + 1)) {A : LaurentPoly (m + 1)}
    (hA : HasShiftedDegLE D A) : HasShiftedDegLE D (insertZeroVar k.succ A) := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := mem_support_insertZeroVar k.succ A he
  have hdeg : shiftedAbsDeg (Finsupp.mapDomain k.succ.succAbove a) = shiftedAbsDeg a := by
    unfold shiftedAbsDeg
    have h0 : Finsupp.mapDomain k.succ.succAbove a 0 = a 0 := by
      rw [← succAbove_succ_zero k,
        Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective]
    rw [h0]; congr 1
    have hsum : ∑ i : Fin (m + 1), (Finsupp.mapDomain k.succ.succAbove a i.succ).natAbs =
        ∑ i : Fin (m + 1), if i = k then 0 else
          (Finsupp.mapDomain k.succ.succAbove a i.succ).natAbs := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hik
      · rw [hik, Finsupp.mapDomain_of_notMem_range]
        · rfl
        · rintro ⟨j, hj⟩; exact Fin.succAbove_ne k.succ j hj
      · rfl
    rw [hsum, Fin.sum_univ_succAbove _ k]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succAbove_ne k j)]
    rw [succ_succAbove_eq k j,
      Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective]
  rw [hdeg]; exact hA a ha

private lemma mul_t0_shift_shiftedDeg {m D : ℕ} (s : ℤ) {A : LaurentPoly (m + 1)}
    (hA : HasShiftedDegLE D A) :
    HasShiftedDegLE (D + s.natAbs)
      (AddMonoidAlgebra.single (Finsupp.single 0 s) (1 : ℚ) * A) := by
  classical
  open Pointwise in
  intro e he
  obtain ⟨u, hu, a, ha, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst hu
  have h1 : shiftedAbsDeg (Finsupp.single 0 s + a) ≤ shiftedAbsDeg a + s.natAbs := by
    unfold shiftedAbsDeg
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), zero_add]
    have htri : (s + a 0 + 1).natAbs ≤ (a 0 + 1).natAbs + s.natAbs := by
      have : s + a 0 + 1 = (a 0 + 1) + s := by ring
      rw [this]; exact Int.natAbs_add_le _ _
    omega
  exact le_trans h1 (Nat.add_le_add_right (hA a ha) _)

private lemma hasShiftedDegLE_linPrefactor1_mul {m D : ℕ} {A : LaurentPoly (m + 1)}
    (hA : HasShiftedDegLE D A) : HasShiftedDegLE (D + 2) (linPrefactor1 m * A) := by
  rw [linPrefactor1_eq, smul_mul_assoc]
  refine hasShiftedDegLE_smul _ ?_
  have hsplit : (laurentVar (0 : Fin (m + 1)) ^ 2 - 2 + laurentInvVar 0 ^ 2) * A =
      AddMonoidAlgebra.single (Finsupp.single 0 2) (1 : ℚ) * A + (-2 : ℚ) • A +
        AddMonoidAlgebra.single (Finsupp.single 0 (-2)) (1 : ℚ) * A := by
    rw [← laurentVar_sq_eq 0, ← laurentInvVar_sq_eq 0, add_mul, sub_mul,
      show (-2 : ℚ) • A = -(2 * A) by
        rw [neg_smul, show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul,
          nsmul_eq_mul]; rfl]
    abel
  rw [hsplit]
  exact hasShiftedDegLE_add
    (hasShiftedDegLE_add (mul_t0_shift_shiftedDeg 2 hA)
      (hasShiftedDegLE_smul _ fun e he ↦ le_trans (hA e he) (Nat.le_add_right D 2)))
    (by simpa using mul_t0_shift_shiftedDeg (-2) hA)

private lemma hasLaurentDegLE_qOp {m D : ℕ} {H : LaurentPoly (m + 1)}
    (hH : HasLaurentDegLE D H) : HasLaurentDegLE (D + 3) (qOp H) := by
  have hd : HasShiftedDegLE D (laurentDeriv 0 H) := hasShiftedDegLE_laurentDeriv_zero hH
  have hstep : ∀ (s : ℤ), (s - 1).natAbs ≤ 3 →
      HasLaurentDegLE (D + 3)
        (AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) s) (1 : ℚ) *
          laurentDeriv 0 H) := by
    classical
    open Pointwise in
    intro s hs e he
    obtain ⟨u, hu, a, ha, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hu
    subst hu
    have hle : expAbsDeg (Finsupp.single 0 s + a) ≤ shiftedAbsDeg a + 3 := by
      rw [expAbsDeg_eq_sum, shiftedAbsDeg, Fin.sum_univ_succ]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), zero_add]
      have htri : (s + a 0).natAbs ≤ (a 0 + 1).natAbs + (s - 1).natAbs := by
        have : s + a 0 = (a 0 + 1) + (s - 1) := by ring
        rw [this]; exact Int.natAbs_add_le _ _
      omega
    exact le_trans hle (Nat.add_le_add_right (hd a ha) 3)
  have hsplit : qOp H = (1 / 16 : ℚ) • (
      AddMonoidAlgebra.single (Finsupp.single 0 4) (1 : ℚ) * laurentDeriv 0 H +
      (-3 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 2) (1 : ℚ) * laurentDeriv 0 H) +
      (3 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 (0 : ℤ)) (1 : ℚ) * laurentDeriv 0 H) +
      (-1 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 (-2)) (1 : ℚ) * laurentDeriv 0 H)) := by
    rw [qOp_eq, ← laurentVar_pow_four_eq 0, ← laurentVar_sq_eq 0, ← laurentInvVar_sq_eq 0]
    have h0 : AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) (0 : ℤ)) (1 : ℚ) = 1 := by
      simp [AddMonoidAlgebra.one_def]
    rw [h0, one_mul]
    congr 1
    rw [show (3 : ℕ) • laurentVar (0 : Fin (m + 1)) ^ 2 = (3 : ℚ) • laurentVar 0 ^ 2 by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul]]
    simp only [sub_mul, add_mul, smul_mul_assoc, neg_smul, one_smul]
    rw [show (3 : LaurentPoly (m + 1)) * laurentDeriv 0 H = (3 : ℚ) • laurentDeriv 0 H by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl]
    abel
  rw [hsplit]
  exact hasLaurentDegLE_smul _ (hasLaurentDegLE_add (hasLaurentDegLE_add
    (hasLaurentDegLE_add (hstep 4 (by decide))
      (hasLaurentDegLE_smul _ (hstep 2 (by decide))))
    (hasLaurentDegLE_smul _ (hstep 0 (by decide))))
    (hasLaurentDegLE_smul _ (hstep (-2) (by decide))))

private lemma shiftedAbsDeg_liftExp {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b : ℤ) :
    shiftedAbsDeg (liftExp k e a b) =
      (a + 1).natAbs + b.natAbs + ∑ j : Fin m, (e j.succ).natAbs := by
  unfold shiftedAbsDeg
  rw [liftExp_zero, Fin.sum_univ_succAbove _ k, liftExp_k_succ, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [succ_succAbove_eq k j, liftExp_succAbove_succ]

private lemma hasShiftedDegLE_divDiffTerm {m D : ℕ} (k : Fin (m + 1)) {Q : LaurentPoly (m + 1)}
    (hQ : HasLaurentDegLE D Q) : HasShiftedDegLE D (divDiffTerm k Q) := by
  rw [laurentPoly_eq_sum_single Q, Finsupp.sum, map_sum]
  refine hasShiftedDegLE_sum _ _ fun e he ↦ ?_
  have hle := hQ e he
  rw [expAbsDeg_eq_sum, Fin.sum_univ_succ] at hle
  rw [divDiffTerm_single]
  split_ifs with heven hpos hneg
  · refine hasShiftedDegLE_smul _ (hasShiftedDegLE_sum _ _ fun j hj ↦ ?_)
    intro x hx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hx
    subst hx
    rw [shiftedAbsDeg_liftExp]
    have hjr : j < (e 0 / 2).toNat := Finset.mem_range.mp hj
    have he0 : e 0 = 2 * ((e 0 / 2).toNat : ℤ) := by rcases heven with ⟨r, hr⟩; omega
    have habs : (e 0).natAbs = 2 * (e 0 / 2).toNat := by omega
    have h1 : (2 * (j : ℤ) + 1).natAbs = 2 * j + 1 := by omega
    have h2 : (2 * (((e 0 / 2).toNat - 1 - j : ℕ) : ℤ) + 1).natAbs =
        2 * ((e 0 / 2).toNat - 1 - j) + 1 := by omega
    omega
  · refine hasShiftedDegLE_smul _ (hasShiftedDegLE_sum _ _ fun j hj ↦ ?_)
    intro x hx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hx
    subst hx
    rw [shiftedAbsDeg_liftExp]
    have hjr : j < (-(e 0 / 2)).toNat := Finset.mem_range.mp hj
    have he0 : e 0 = -2 * ((-(e 0 / 2)).toNat : ℤ) := by rcases heven with ⟨r, hr⟩; omega
    have habs : (e 0).natAbs = 2 * (-(e 0 / 2)).toNat := by omega
    have h1 : (-2 * ((j : ℤ) + 1) + 1).natAbs = 2 * j + 1 := by omega
    have h2 : (1 - 2 * (((-(e 0 / 2)).toNat - j : ℕ) : ℤ)).natAbs =
        2 * ((-(e 0 / 2)).toNat - j) - 1 := by omega
    omega
  · exact hasShiftedDegLE_zero
  · exact hasShiftedDegLE_zero

private lemma hasShiftedDegLE_quadPrefactor_mul {m D : ℕ} {P : LaurentPoly (m + 1)}
    (hP : HasDoubleShiftedDegLE D P) : HasShiftedDegLE (D + 3) (quadPrefactor m * P) := by
  have hstep : ∀ (s : ℤ), (s - 1).natAbs ≤ 3 →
      HasShiftedDegLE (D + 3)
        (AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) s) (1 : ℚ) * P) := by
    classical
    open Pointwise in
    intro s hs e he
    obtain ⟨u, hu, a, ha, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hu
    subst hu
    have hle : shiftedAbsDeg (Finsupp.single 0 s + a) ≤
        (a 0 + 2).natAbs + ∑ j : Fin m, (a j.succ).natAbs + 3 := by
      unfold shiftedAbsDeg
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), zero_add]
      have htri : (s + a 0 + 1).natAbs ≤ (a 0 + 2).natAbs + (s - 1).natAbs := by
        have : s + a 0 + 1 = (a 0 + 2) + (s - 1) := by ring
        rw [this]; exact Int.natAbs_add_le _ _
      omega
    exact le_trans hle (Nat.add_le_add_right (hP a ha) 3)
  have hsplit : quadPrefactor m * P = (-1 / 32 : ℚ) • (
      AddMonoidAlgebra.single (Finsupp.single 0 4) (1 : ℚ) * P +
      (-3 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 2) (1 : ℚ) * P) +
      (3 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 (0 : ℤ)) (1 : ℚ) * P) +
      (-1 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 (-2)) (1 : ℚ) * P)) := by
    rw [quadPrefactor_eq, smul_mul_assoc, ← laurentVar_pow_four_eq 0, ← laurentVar_sq_eq 0,
      ← laurentInvVar_sq_eq 0]
    have h0 : AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) (0 : ℤ)) (1 : ℚ) = 1 := by
      simp [AddMonoidAlgebra.one_def]
    rw [h0, one_mul]
    congr 1
    rw [show (3 : ℕ) • laurentVar (0 : Fin (m + 1)) ^ 2 = (3 : ℚ) • laurentVar 0 ^ 2 by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul]]
    simp only [sub_mul, add_mul, smul_mul_assoc, neg_smul, one_smul]
    rw [show (3 : LaurentPoly (m + 1)) * P = (3 : ℚ) • P by
      rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl]
    abel
  rw [hsplit]
  exact hasShiftedDegLE_smul _ (hasShiftedDegLE_add (hasShiftedDegLE_add
    (hasShiftedDegLE_add (hstep 4 (by decide))
      (hasShiftedDegLE_smul _ (hstep 2 (by decide))))
    (hasShiftedDegLE_smul _ (hstep 0 (by decide))))
    (hasShiftedDegLE_smul _ (hstep (-2) (by decide))))

private lemma hasDoubleShiftedDegLE_diag_deriv01 {m D : ℕ} {F : LaurentPoly (m + 2)}
    (hF : HasLaurentDegLE D F) :
    HasDoubleShiftedDegLE D (diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F))) := by
  intro e he
  set A := laurentDeriv 0 (laurentDeriv 1 F)
  obtain ⟨a, ha, rfl⟩ := mem_support_diagFirstTwo A he
  have hne : A.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  simp only [A, coeff_laurentDeriv] at hne
  set b : Fin (m + 2) →₀ ℤ := a + Finsupp.single 0 1 + Finsupp.single 1 1
  have hFne : F.coeff b ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hle := hF b (Finsupp.mem_support_iff.mpr hFne)
  rw [expAbsDeg_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ] at hle
  rw [diagMap_mapDomain_zero]
  simp only [diagMap_mapDomain_succ]
  have h01 : b 0 = a 0 + 1 := by
    simp [b, Finsupp.add_apply]
  have h11 : b (0 : Fin (m + 1)).succ = a 1 + 1 := by
    change b 1 = a 1 + 1
    simp [b, Finsupp.add_apply]
  have hrest : ∀ j : Fin m, b j.succ.succ = a j.succ.succ := fun j ↦ by
    have hne0 : j.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have hne1 : j.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦
      Fin.succ_ne_zero j (Fin.succ_injective _ h)
    simp [b, Finsupp.add_apply, Finsupp.single_eq_of_ne hne0, Finsupp.single_eq_of_ne hne1]
  rw [h01, h11] at hle
  simp only [hrest] at hle
  have htri : (a 0 + a 1 + 2).natAbs ≤ (a 0 + 1).natAbs + (a 1 + 1).natAbs := by
    have : a 0 + a 1 + 2 = (a 0 + 1) + (a 1 + 1) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  omega

private lemma hasDoubleShiftedDegLE_subset_mul_compl {m D₁ D₂ : ℕ} (I : Finset (Fin m))
    {F₁ : LaurentPoly (I.card + 1)} {F₂ : LaurentPoly (Iᶜ.card + 1)}
    (h₁ : HasLaurentDegLE D₁ F₁) (h₂ : HasLaurentDegLE D₂ F₂) :
    HasDoubleShiftedDegLE (D₁ + D₂)
      (subsetEmbed I (laurentDeriv 0 F₁) * subsetEmbed Iᶜ (laurentDeriv 0 F₂)) := by
  classical
  open Pointwise in
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
  obtain ⟨a, ha, rfl⟩ := mem_support_subsetEmbed I (laurentDeriv 0 F₁) hx
  obtain ⟨b, hb, rfl⟩ := mem_support_subsetEmbed Iᶜ (laurentDeriv 0 F₂) hy
  have ha' := hasShiftedDegLE_laurentDeriv_zero h₁ a ha
  have hb' := hasShiftedDegLE_laurentDeriv_zero h₂ b hb
  unfold shiftedAbsDeg at ha' hb'
  have h0a : Finsupp.mapDomain (subsetEmbedMap I) a 0 = a 0 := by
    have h0 : (0 : Fin (m + 1)) = subsetEmbedMap I 0 := (subsetEmbedMap_zero I).symm
    rw [h0, Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective I)]
  have h0b : Finsupp.mapDomain (subsetEmbedMap Iᶜ) b 0 = b 0 := by
    have h0 : (0 : Fin (m + 1)) = subsetEmbedMap Iᶜ 0 := (subsetEmbedMap_zero Iᶜ).symm
    rw [h0, Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective Iᶜ)]
  have hsum_split :
      ∑ k : Fin m, ((Finsupp.mapDomain (subsetEmbedMap I) a +
          Finsupp.mapDomain (subsetEmbedMap Iᶜ) b) k.succ).natAbs =
        ∑ j : Fin I.card, (a j.succ).natAbs + ∑ j : Fin Iᶜ.card, (b j.succ).natAbs := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k ∈ I)]
    congr 1
    · have hfilt : Finset.univ.filter (fun k : Fin m ↦ k ∈ I) = I := by ext k; simp
      rw [hfilt]
      refine (Finset.sum_bij (fun (j : Fin I.card) _ ↦ I.orderEmbOfFin rfl j)
        (fun j _ ↦ Finset.orderEmbOfFin_mem I rfl j)
        (fun j₁ _ j₂ _ h ↦ (I.orderEmbOfFin rfl).injective h)
        (fun k hk ↦ by
          have : k ∈ Set.range (I.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hk
          obtain ⟨j, rfl⟩ := this; exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun j _ ↦ ?_)).symm
      simp only [Finsupp.add_apply]
      have hnot : (I.orderEmbOfFin rfl j).succ ∉ Set.range (subsetEmbedMap Iᶜ) := by
        rintro ⟨u, hu⟩
        cases u using Fin.cases with
        | zero =>
          rw [subsetEmbedMap_zero] at hu
          exact Fin.succ_ne_zero _ hu.symm
        | succ r =>
          rw [subsetEmbedMap_succ] at hu
          have hmem := Finset.orderEmbOfFin_mem Iᶜ rfl r
          rw [Fin.succ_injective _ hu] at hmem
          exact (Finset.mem_compl.mp hmem) (Finset.orderEmbOfFin_mem I rfl j)
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero]
      have hs : (I.orderEmbOfFin rfl j).succ = subsetEmbedMap I j.succ :=
        (subsetEmbedMap_succ I j).symm
      rw [hs, Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective I)]
    · have hfilt : Finset.univ.filter (fun k : Fin m ↦ k ∉ I) = Iᶜ := by ext k; simp
      rw [hfilt]
      refine (Finset.sum_bij (fun (j : Fin Iᶜ.card) _ ↦ Iᶜ.orderEmbOfFin rfl j)
        (fun j _ ↦ Finset.orderEmbOfFin_mem Iᶜ rfl j)
        (fun j₁ _ j₂ _ h ↦ (Iᶜ.orderEmbOfFin rfl).injective h)
        (fun k hk ↦ by
          have : k ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hk
          obtain ⟨j, rfl⟩ := this; exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun j _ ↦ ?_)).symm
      simp only [Finsupp.add_apply]
      have hnot : (Iᶜ.orderEmbOfFin rfl j).succ ∉ Set.range (subsetEmbedMap I) := by
        rintro ⟨u, hu⟩
        cases u using Fin.cases with
        | zero =>
          rw [subsetEmbedMap_zero] at hu
          exact Fin.succ_ne_zero _ hu.symm
        | succ r =>
          rw [subsetEmbedMap_succ] at hu
          have hmem := Finset.orderEmbOfFin_mem I rfl r
          rw [Fin.succ_injective _ hu] at hmem
          exact (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl j)) hmem
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, zero_add]
      have hs : (Iᶜ.orderEmbOfFin rfl j).succ = subsetEmbedMap Iᶜ j.succ :=
        (subsetEmbedMap_succ Iᶜ j).symm
      rw [hs, Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective Iᶜ)]
  rw [hsum_split, Finsupp.add_apply, h0a, h0b]
  have htri : (a 0 + b 0 + 2).natAbs ≤ (a 0 + 1).natAbs + (b 0 + 1).natAbs := by
    have : a 0 + b 0 + 2 = (a 0 + 1) + (b 0 + 1) := by ring
    rw [this]; exact Int.natAbs_add_le _ _
  omega

/-- **Sharp $\ell^1$-degree bound**: for every stable pair `0 < n` and `2 < 2 * g + n`,
`catalanRecPoly g n` has Laurent `ℓ¹`-degree at most `6 * g + 3 * n - 6`. -/
theorem hasLaurentDegLE_catalanRecPoly {g n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n) :
    HasLaurentDegLE (6 * g + 3 * n - 6) (catalanRecPoly g n) := by
  suffices ∀ k g n, 2 * g + n = k → 0 < n → 2 < 2 * g + n →
      HasLaurentDegLE (6 * g + 3 * n - 6) (catalanRecPoly g n) from
    this (2 * g + n) g n rfl hn hstab
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g n hk hn hstab
    rcases n with _ | m
    · omega
    · by_cases h3 : 2 * g + (m + 1) = 3
      · rcases g with _ | _ | g
        · have hm : m = 2 := by omega
          subst hm; rw [catalanRecPoly_zero_three]
          simpa using hasLaurentDegLE_laurentWitness03
        · have hm : m = 0 := by omega
          subst hm; rw [catalanRecPoly_one_one]
          simpa using hasLaurentDegLE_laurentWitness11
        · omega
      · have hgt : 3 < 2 * g + (m + 1) := by omega
        rw [catalanRecPoly_eq_int_deriv hgt]
        refine hasLaurentDegLE_laurentIntFromNegOne ?_
        rw [catalanRecDeriv_eq]
        set D : ℕ := 6 * g + 3 * (m + 1) - 6
        have hlin : HasShiftedDegLE D (match (motive := ∀ m, LaurentPoly (m + 1)) m with
            | 0 => 0
            | r + 1 => ∑ k : Fin (r + 1), mergeLaurentOp k (catalanRecPoly g (r + 1))) := by
          cases m with
          | zero => exact hasShiftedDegLE_zero
          | succ r =>
            have hrec : HasLaurentDegLE (6 * g + 3 * (r + 1) - 6)
                (catalanRecPoly g (r + 1)) :=
              ih (2 * g + (r + 1)) (by omega) g (r + 1) rfl (by omega) (by omega)
            have hD : 6 * g + 3 * (r + 1) - 6 + 3 = D := by omega
            refine hasShiftedDegLE_sum _ _ fun j _ ↦ ?_
            rw [mergeLaurentOp_eq]
            refine hasShiftedDegLE_add ?_ ?_
            · have h1 := hasShiftedDegLE_linPrefactor1_mul
                (hasShiftedDegLE_insertZeroVar j (hasShiftedDegLE_laurentDeriv_zero hrec))
              exact fun e he ↦ le_trans (h1 e he) (by omega)
            · rw [← hD]
              exact hasShiftedDegLE_divDiffTerm j (hasLaurentDegLE_qOp hrec)
        have hb1 : HasShiftedDegLE D (if 1 ≤ g then
            quadPrefactor m *
              diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
            else 0) := by
          split_ifs with hg
          · have hrec : HasLaurentDegLE (6 * (g - 1) + 3 * (m + 2) - 6)
                (catalanRecPoly (g - 1) (m + 2)) :=
              ih (2 * (g - 1) + (m + 2)) (by omega) (g - 1) (m + 2) rfl (by omega) (by omega)
            have hD : 6 * (g - 1) + 3 * (m + 2) - 6 + 3 = D := by omega
            rw [← hD]
            exact hasShiftedDegLE_quadPrefactor_mul (hasDoubleShiftedDegLE_diag_deriv01 hrec)
          · exact hasShiftedDegLE_zero
        have hb2 : HasShiftedDegLE D (quadPrefactor m *
            ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
              if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
                subsetEmbed I (laurentDeriv 0 (catalanRecPoly g₁ (I.card + 1))) *
                  subsetEmbed Iᶜ (laurentDeriv 0 (catalanRecPoly (g - g₁) (Iᶜ.card + 1)))
              else 0) := by
          have hD : (D - 3) + 3 = D := by omega
          rw [← hD]
          refine hasShiftedDegLE_quadPrefactor_mul
            (hasDoubleShiftedDegLE_sum _ _ fun g₁ hg₁ ↦
              hasDoubleShiftedDegLE_sum _ _ fun I _ ↦ ?_)
          split_ifs with hsp
          · have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
            have hcard : I.card + Iᶜ.card = m := by
              rw [Finset.card_compl, Fintype.card_fin]
              exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)
            have hrec1 : HasLaurentDegLE (6 * g₁ + 3 * (I.card + 1) - 6)
                (catalanRecPoly g₁ (I.card + 1)) :=
              ih (2 * g₁ + (I.card + 1)) (by omega) g₁ (I.card + 1) rfl (by omega) hsp.1
            have hrec2 : HasLaurentDegLE (6 * (g - g₁) + 3 * (Iᶜ.card + 1) - 6)
                (catalanRecPoly (g - g₁) (Iᶜ.card + 1)) :=
              ih (2 * (g - g₁) + (Iᶜ.card + 1)) (by omega) (g - g₁) (Iᶜ.card + 1) rfl
                (by omega) hsp.2
            have hsumD : (6 * g₁ + 3 * (I.card + 1) - 6) +
                (6 * (g - g₁) + 3 * (Iᶜ.card + 1) - 6) = D - 3 := by omega
            rw [← hsumD]
            exact hasDoubleShiftedDegLE_subset_mul_compl I hrec1 hrec2
          · exact hasDoubleShiftedDegLE_zero
        exact hasShiftedDegLE_add (hasShiftedDegLE_add hlin hb1) hb2

end PaperLib.CellGraph
