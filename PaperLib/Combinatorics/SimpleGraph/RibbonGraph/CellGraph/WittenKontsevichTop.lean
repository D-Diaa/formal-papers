module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentRecursion

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentDegreeBound

/-!
# Witten--Kontsevich Top Homogeneous Part of Higher-Genus Catalan Polynomials

This module proves that the top positive homogeneous component of total degree `6 * g + 3 * n - 6`
of the recursive higher-genus Catalan Laurent polynomial `catalanRecPoly g n` coincides with the
Witten--Kontsevich polynomial `wkTopLaurentPoly g n` for every stable pair `(g, n)` with `0 < n`
and `2 < 2 * g + n`, assuming permutation symmetry of `catalanRecPoly`, under standard Lean axioms.

## Main results

* `PaperLib.CellGraph.topPositivePart_catalanRecPoly_of_permSym`: equality of the top positive
  homogeneous degree-`(6 * g + 3 * n - 6)` part of `catalanRecPoly g n` with `wkTopLaurentPoly g n`.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Theorem 5.1.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315, Theorem 4.4.
-/

public section

open Finset
open PaperLib.AlgebraicGeometry (wittenKontsevichPsi wittenKontsevichPsiFun sortedSubmultiset)
open scoped Nat

namespace PaperLib.CellGraph

/-! ### 1. Odd Exponents and Basic `topPositivePart` Helpers -/

private noncomputable def oddExp {n : ℕ} (d : Fin n → ℕ) : Fin n →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ 2 * (d i : ℤ) + 1

private lemma oddExp_apply {n : ℕ} (d : Fin n → ℕ) (i : Fin n) :
    oddExp d i = 2 * (d i : ℤ) + 1 := rfl

private lemma oddExp_injective {n : ℕ} : Function.Injective (oddExp (n := n)) := fun d₁ d₂ h ↦ by
  ext i; have hi := congrArg (fun e : Fin n →₀ ℤ ↦ e i) h
  rw [oddExp_apply, oddExp_apply] at hi; omega

private lemma expTotalDeg_eq {n : ℕ} (e : Fin n →₀ ℤ) : expTotalDeg e = ∑ i : Fin n, e i := rfl

private lemma expTotalDeg_add {n : ℕ} (a b : Fin n →₀ ℤ) :
    expTotalDeg (a + b) = expTotalDeg a + expTotalDeg b := by
  simp [expTotalDeg_eq, Finset.sum_add_distrib]

private lemma expTotalDeg_single {n : ℕ} (i : Fin n) (s : ℤ) :
    expTotalDeg (Finsupp.single i s) = s := by
  rw [expTotalDeg_eq, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hji ↦ by simp [Finsupp.single_eq_of_ne hji]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma expTotalDeg_oddExp {n : ℕ} (d : Fin n → ℕ) :
    expTotalDeg (oddExp d) = 2 * ((∑ i : Fin n, d i : ℕ) : ℤ) + (n : ℤ) := by
  rw [expTotalDeg_eq]; simp_rw [oddExp_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]

private lemma laurentVar_pow_eq_single {n : ℕ} (i : Fin n) (k : ℕ) :
    laurentVar i ^ k = AddMonoidAlgebra.single (Finsupp.single i (k : ℤ)) 1 := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, laurentVar_eq_single, AddMonoidAlgebra.single_mul_single,
      ← Finsupp.single_add,
      mul_one, Nat.cast_add, Nat.cast_one]

private lemma prod_laurentVar_pow_odd {n : ℕ} (d : Fin n → ℕ) :
    ∏ i : Fin n, (laurentVar i) ^ (2 * d i + 1) = AddMonoidAlgebra.single (oddExp d) 1 := by
  have hprod : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (laurentVar i) ^ (2 * d i + 1) =
        AddMonoidAlgebra.single (∑ i ∈ s, Finsupp.single i (2 * (d i : ℤ) + 1)) 1 := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp [AddMonoidAlgebra.one_def]
    | cons a s ha ih =>
      rw [Finset.prod_cons, ih, laurentVar_pow_eq_single, AddMonoidAlgebra.single_mul_single,
        Finset.sum_cons, mul_one]; push_cast; rfl
  rw [hprod Finset.univ]; congr 1; ext i
  simp [oddExp_apply, Finset.sum_add_distrib, Finsupp.single_apply]

private lemma coeff_sum_single {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPoly n) (a : Fin n →₀ ℤ) :
    (∑ x ∈ s, f x).coeff a = ∑ x ∈ s, (f x).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma topPositivePart_zero {n D : ℕ} : topPositivePart D (0 : LaurentPoly n) = 0 := by
  ext e; simp [coeff_topPositivePart]

private lemma topPositivePart_sum {n D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → LaurentPoly n) :
    topPositivePart D (∑ a ∈ s, f a) = ∑ a ∈ s, topPositivePart D (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [topPositivePart_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, topPositivePart_add, ih, Finset.sum_insert ha]

private lemma topPositivePart_single_of_not {n D : ℕ} (e : Fin n →₀ ℤ) (c : ℚ)
    (h : ¬ ((∀ i : Fin n, 0 ≤ e i) ∧ expTotalDeg e = (D : ℤ))) :
    topPositivePart D (AddMonoidAlgebra.single e c) = 0 := by
  ext a; rw [coeff_topPositivePart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with ha
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by rintro rfl; exact h ha)]
  · rfl

private lemma topPositivePart_eq_sum_ite {n D : ℕ} (A : LaurentPoly n) :
    topPositivePart D A = ∑ a ∈ A.coeff.support,
      if (∀ i : Fin n, 0 ≤ a i) ∧ expTotalDeg a = (D : ℤ) then
        AddMonoidAlgebra.single a (A.coeff a)
      else 0 := by
  conv_lhs => rw [laurentPoly_eq_sum_single A, Finsupp.sum, topPositivePart_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h
  · exact topPositivePart_single_eq_self a (A.coeff a) h.1 h.2
  · exact topPositivePart_single_of_not a (A.coeff a) h

private lemma topPositivePart_eq_zero_of_expTotalDeg_lt {n D : ℕ} {F : LaurentPoly n}
    (hF : ∀ e ∈ F.coeff.support, expTotalDeg e < (D : ℤ)) : topPositivePart D F = 0 := by
  ext e; rw [coeff_topPositivePart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hcond
  · by_contra hne; have := hF e (Finsupp.mem_support_iff.mpr hne); omega
  · rfl

private lemma expTotalDeg_le_expAbsDeg {n : ℕ} (e : Fin n →₀ ℤ) :
    expTotalDeg e ≤ (expAbsDeg e : ℤ) := by
  simp only [expTotalDeg_eq, expAbsDeg, Nat.cast_sum]
  exact Finset.sum_le_sum fun _ _ ↦ Int.le_natAbs

private lemma nonneg_of_expTotalDeg_eq_of_expAbsDeg_le {n D : ℕ} {e : Fin n →₀ ℤ}
    (habs : expAbsDeg e ≤ D) (htot : expTotalDeg e = (D : ℤ)) : ∀ i : Fin n, 0 ≤ e i := by
  intro i; by_contra hlt; push Not at hlt
  have hstrict : expTotalDeg e < (expAbsDeg e : ℤ) := by
    simp only [expTotalDeg_eq, expAbsDeg_eq_sum, Nat.cast_sum]
    exact Finset.sum_lt_sum (fun _ _ ↦ Int.le_natAbs) ⟨i, Finset.mem_univ i, by omega⟩
  omega

private lemma coeff_permVarsLaurent {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : LaurentPoly n)
    (e : Fin n →₀ ℤ) : (permVarsLaurent σ F).coeff (Finsupp.domCongr σ e) = F.coeff e := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
  | single a c =>
    rw [permVarsLaurent_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : a = e
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne fun heq ↦ h ((Finsupp.domCongr σ).injective heq.symm),
        Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma domCongr_oddExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℕ) :
    Finsupp.domCongr σ (oddExp (d ∘ σ)) = oddExp d := by
  ext i; simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, oddExp_apply]

private lemma topPositivePart_permVarsLaurent {n D : ℕ} (σ : Equiv.Perm (Fin n))
    (F : LaurentPoly n) :
    topPositivePart D (permVarsLaurent σ F) = permVarsLaurent σ (topPositivePart D F) := by
  ext e; have he : e = Finsupp.domCongr σ (Finsupp.domCongr σ.symm e) := by ext i; simp
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  rw [coeff_topPositivePart, coeff_permVarsLaurent, coeff_permVarsLaurent, coeff_topPositivePart]
  have hnonneg : (∀ i : Fin n, 0 ≤ (Finsupp.domCongr σ (Finsupp.domCongr σ.symm e)) i) ↔
      ∀ i : Fin n, 0 ≤ (Finsupp.domCongr σ.symm e) i :=
    ⟨fun h i ↦ by simpa using h (σ i),
     fun h i ↦ by simpa [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using h (σ.symm i)⟩
  have htot : expTotalDeg (Finsupp.domCongr σ (Finsupp.domCongr σ.symm e)) =
      expTotalDeg (Finsupp.domCongr σ.symm e) := by
    rw [expTotalDeg_eq, expTotalDeg_eq]
    simpa [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using
      Equiv.sum_comp σ.symm (fun i ↦ (Finsupp.domCongr σ.symm e) i)
  exact if_congr (and_congr hnonneg (by rw [htot])) rfl rfl

private lemma map_univ_orderEmb {m : ℕ} (J : Finset (Fin m)) :
    Finset.univ.map (J.orderEmbOfFin rfl).toEmbedding = J := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem J rfl j, fun hx ↦
    (Set.mem_range (f := J.orderEmbOfFin rfl)).mp (by rw [Finset.range_orderEmbOfFin]; exact hx)⟩

private lemma card_add_card_compl_fin {m : ℕ} (I : Finset (Fin m)) : I.card + Iᶜ.card = m := by
  rw [Finset.card_compl, Fintype.card_fin]
  exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ I)

/-! ### 2. `topPositivePart` Commutation with Master Recursion Operators -/

private lemma laurentDeriv_topPositivePart {n D : ℕ} (hD : 1 ≤ D) (i : Fin n)
    (F : LaurentPoly n) :
    laurentDeriv i (topPositivePart D F) = topPositivePart (D - 1) (laurentDeriv i F) := by
  ext a; rw [coeff_laurentDeriv, coeff_topPositivePart, coeff_topPositivePart, coeff_laurentDeriv]
  by_cases ha0 : 0 ≤ a i
  · have hpos : (∀ j : Fin n, 0 ≤ (a + Finsupp.single i (1 : ℤ)) j) ↔ ∀ j : Fin n, 0 ≤ a j := by
      refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
      · by_cases hj : j = i
        · subst hj; exact ha0
        · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] using h j
      · by_cases hj : j = i
        · subst hj; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
        · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hj] using h j
    have htot : expTotalDeg (a + Finsupp.single i (1 : ℤ)) = (D : ℤ) ↔
        expTotalDeg a = ((D - 1 : ℕ) : ℤ) := by
      rw [expTotalDeg_add, expTotalDeg_single, Nat.cast_sub hD, Nat.cast_one]; omega
    by_cases hc : (∀ j : Fin n, 0 ≤ a j) ∧ expTotalDeg a = ((D - 1 : ℕ) : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos.mpr hc.1, htot.mpr hc.2⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨hpos.mp h.1, htot.mp h.2⟩ hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc, mul_zero]
  · conv_rhs => rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.1 i) ha0]
    by_cases hm1 : a i = -1
    · simp [hm1]
    · rw [ite_eq_right_iff.mpr fun h ↦ by
        have hi := h.1 i; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi; omega,
        mul_zero]

private lemma succ_succAbove_eq {m : ℕ} (k : Fin (m + 1)) (j : Fin m) :
    (k.succAbove j).succ = k.succ.succAbove j.succ := by
  apply Fin.ext; simp only [Fin.val_succ, Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]; omega

private lemma expTotalDeg_liftExp {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b : ℤ) :
    expTotalDeg (liftExp k e a b) = a + b + ∑ j : Fin m, e j.succ := by
  rw [expTotalDeg_eq]
  rw [Fin.sum_univ_succ, liftExp_zero, Fin.sum_univ_succAbove _ k, liftExp_k_succ, ← add_assoc]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [succ_succAbove_eq k j, liftExp_succAbove_succ]

private lemma liftExp_nonneg_iff {m : ℕ} (k : Fin (m + 1)) (e : Fin (m + 1) →₀ ℤ) (a b : ℤ) :
    (∀ x : Fin (m + 2), 0 ≤ liftExp k e a b x) ↔
      0 ≤ a ∧ 0 ≤ b ∧ ∀ j : Fin m, 0 ≤ e j.succ := by
  refine ⟨fun h ↦ ⟨by simpa only [liftExp_zero] using h 0,
      by simpa only [liftExp_k_succ] using h k.succ,
      fun j ↦ by simpa only [liftExp_succAbove_succ] using h (k.succ.succAbove j.succ)⟩,
    fun ⟨ha, hb, hrest⟩ x ↦ ?_⟩
  cases x using Fin.cases with
  | zero => simpa only [liftExp_zero] using ha
  | succ i =>
    by_cases hik : i = k
    · subst hik; simpa only [liftExp_k_succ] using hb
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [succ_succAbove_eq, liftExp_succAbove_succ]; exact hrest j

private lemma topPositivePart_divDiffTerm {m E : ℕ} (k : Fin (m + 1)) (Q : LaurentPoly (m + 1)) :
    topPositivePart E (divDiffTerm k Q) = divDiffTerm k (topPositivePart (E + 1) Q) := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp [topPositivePart_zero]
  | add Q₁ Q₂ h₁ h₂ => simp only [map_add, topPositivePart_add, h₁, h₂]
  | single e c =>
    by_cases hcond : (∀ i : Fin (m + 1), 0 ≤ e i) ∧ expTotalDeg e = ((E + 1 : ℕ) : ℤ)
    · rw [topPositivePart_single_eq_self e c hcond.1 hcond.2, divDiffTerm_single]
      split_ifs with heven hpos hneg
      · rw [topPositivePart_smul, topPositivePart_sum]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr := Finset.mem_range.mp hj
        have he0 : e 0 = 2 * ((e 0 / 2).toNat : ℤ) := by rcases heven with ⟨r, hr⟩; omega
        refine topPositivePart_single_eq_self _ _
          ((liftExp_nonneg_iff ..).mpr ⟨by omega, by omega, fun i ↦ hcond.1 i.succ⟩) ?_
        rw [expTotalDeg_liftExp]; have ht := hcond.2; rw [expTotalDeg_eq, Fin.sum_univ_succ] at ht
        omega
      · exfalso; have := hcond.1 0; omega
      · exact topPositivePart_zero
      · exact topPositivePart_zero
    · rw [topPositivePart_single_of_not e c hcond, map_zero, divDiffTerm_single]
      split_ifs with heven hpos hneg
      · rw [topPositivePart_smul, topPositivePart_sum, Finset.sum_eq_zero, smul_zero]
        intro j hj; have hjr := Finset.mem_range.mp hj
        have he0 : e 0 = 2 * ((e 0 / 2).toNat : ℤ) := by rcases heven with ⟨r, hr⟩; omega
        refine topPositivePart_single_of_not _ _ fun hgood ↦ hcond ?_
        rw [liftExp_nonneg_iff, expTotalDeg_liftExp] at hgood
        refine ⟨fun i ↦ Fin.cases (by omega) (fun r ↦ hgood.1.2.2 r) i,
          by rw [expTotalDeg_eq, Fin.sum_univ_succ]; omega⟩
      · rw [topPositivePart_smul, topPositivePart_sum, Finset.sum_eq_zero, smul_zero]
        intro j _; exact topPositivePart_single_of_not _ _ fun hgood ↦ by
          have h0 := hgood.1 0; rw [liftExp_zero] at h0; omega
      · exact topPositivePart_zero
      · exact topPositivePart_zero

private lemma expTotalDeg_le_of_mem_support_deriv {m D₀ : ℕ} {F : LaurentPoly (m + 1)}
    (hF : HasLaurentDegLE D₀ F) {a : Fin (m + 1) →₀ ℤ}
    (ha : a ∈ (laurentDeriv 0 F).coeff.support) : expTotalDeg a ≤ (D₀ : ℤ) - 1 := by
  have hne : (laurentDeriv 0 F).coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [coeff_laurentDeriv] at hne
  have habs := hF (a + Finsupp.single 0 1) (Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [h0]))
  have hle := expTotalDeg_le_expAbsDeg (a + Finsupp.single 0 1)
  rw [expTotalDeg_add, expTotalDeg_single] at hle; omega

private lemma nonneg_of_deriv_top {r D : ℕ} {F : LaurentPoly (r + 1)} (hD : 1 ≤ D)
    (hF : HasLaurentDegLE D F) {u : Fin (r + 1) →₀ ℤ} (hu : u ∈ (laurentDeriv 0 F).coeff.support)
    (htu : expTotalDeg u = ((D - 1 : ℕ) : ℤ)) : ∀ j : Fin (r + 1), 0 ≤ u j := by
  have hne : (laurentDeriv 0 F).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
  rw [coeff_laurentDeriv] at hne
  have hu0 : (u 0 + 1 : ℤ) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hnn := nonneg_of_expTotalDeg_eq_of_expAbsDeg_le
    (hF (u + Finsupp.single 0 1) (Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [h0])))
    (by rw [expTotalDeg_add, expTotalDeg_single, htu, Nat.cast_sub hD, Nat.cast_one]; ring)
  intro j; cases j using Fin.cases with
  | zero => have h0 := hnn 0; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0; omega
  | succ k =>
    simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero k), add_zero] using
      hnn k.succ

private lemma topPositivePart_t0_shift_eq_zero {m D : ℕ} {s d : ℤ} {A : LaurentPoly (m + 1)}
    (hA : ∀ a ∈ A.coeff.support, expTotalDeg a ≤ d) (hsd : s + d < (D : ℤ)) :
    topPositivePart D (AddMonoidAlgebra.single (Finsupp.single 0 s) (1 : ℚ) * A) = 0 := by
  refine topPositivePart_eq_zero_of_expTotalDeg_lt fun e he ↦ ?_
  classical
  open Pointwise in
  obtain ⟨u, hu, a, ha, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at hu
  subst hu; rw [expTotalDeg_add, expTotalDeg_single]; have := hA a ha; omega

private lemma topPositivePart_prefactor_mul {m D : ℕ} {d : ℤ} {A : LaurentPoly (m + 1)}
    (hA : ∀ a ∈ A.coeff.support, expTotalDeg a ≤ d) (hd : 2 + d < (D : ℤ)) :
    topPositivePart D ((laurentVar (0 : Fin (m + 1)) ^ 4 - 3 • laurentVar 0 ^ 2 + 3 -
        laurentInvVar 0 ^ 2) * A) = topPositivePart D (laurentVar 0 ^ 4 * A) := by
  have hsplit :
      (laurentVar (0 : Fin (m + 1)) ^ 4 - 3 • laurentVar 0 ^ 2 + 3 - laurentInvVar 0 ^ 2) * A =
      laurentVar 0 ^ 4 * A +
        ((-3 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 2) (1 : ℚ) * A) +
          (3 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 (0 : ℤ)) (1 : ℚ) * A) +
          (-1 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 (-2)) (1 : ℚ) * A)) := by
    rw [← laurentVar_sq_eq 0, ← laurentInvVar_sq_eq 0,
      show AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 1)) (0 : ℤ)) (1 : ℚ) = 1 by
        simp [AddMonoidAlgebra.one_def], one_mul,
      show (3 : ℕ) • laurentVar (0 : Fin (m + 1)) ^ 2 = (3 : ℚ) • laurentVar 0 ^ 2 from
        (Nat.cast_smul_eq_nsmul ℚ 3 _).symm]
    simp only [sub_mul, add_mul, smul_mul_assoc, neg_smul, one_smul]
    rw [show (3 : LaurentPoly (m + 1)) * A = (3 : ℚ) • A by
      rw [Algebra.smul_def, map_ofNat]]; abel
  rw [hsplit, topPositivePart_add, topPositivePart_add, topPositivePart_add, topPositivePart_smul,
    topPositivePart_smul, topPositivePart_smul, topPositivePart_t0_shift_eq_zero hA (by omega),
    topPositivePart_t0_shift_eq_zero hA (by omega),
    topPositivePart_t0_shift_eq_zero hA (by omega)]; simp

private lemma topPositivePart_t0_pow4_mul_deriv {m D₀ : ℕ} (hD₀ : 1 ≤ D₀) {F : LaurentPoly (m + 1)}
    (hF : HasLaurentDegLE D₀ F) :
    topPositivePart (D₀ + 3) (laurentVar 0 ^ 4 * laurentDeriv 0 F) =
      laurentVar 0 ^ 4 * laurentDeriv 0 (topPositivePart D₀ F) := by
  set A := laurentDeriv 0 F
  rw [laurentDeriv_topPositivePart hD₀]
  conv_lhs => rw [laurentPoly_eq_sum_single A, Finsupp.sum, Finset.mul_sum, topPositivePart_sum]
  rw [topPositivePart_eq_sum_ite A, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [laurentVar_pow_four_eq, AddMonoidAlgebra.single_mul_single, one_mul]
  have htot : expTotalDeg (Finsupp.single 0 4 + a) = expTotalDeg a + 4 := by
    rw [expTotalDeg_add, expTotalDeg_single]; ring
  split_ifs with hgood
  · rw [AddMonoidAlgebra.single_mul_single, one_mul]
    refine topPositivePart_single_eq_self _ _ (fun i ↦ ?_) (by rw [htot, hgood.2]; omega)
    cases i using Fin.cases with
    | zero => simp only [Finsupp.add_apply, Finsupp.single_eq_same]; linarith [hgood.1 0]
    | succ j =>
      simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add] using
        hgood.1 j.succ
  · rw [mul_zero]; refine topPositivePart_single_of_not _ _ fun hpos ↦ hgood ?_
    have hta : expTotalDeg a = ((D₀ - 1 : ℕ) : ℤ) := by rw [htot] at hpos; omega
    exact ⟨nonneg_of_deriv_top hD₀ hF ha hta, hta⟩

private lemma topPositivePart_mergeLaurentOp {m D₀ : ℕ} (hD₀ : 1 ≤ D₀) (k : Fin (m + 1))
    {F : LaurentPoly (m + 1)} (hF : HasLaurentDegLE D₀ F) :
    topPositivePart (D₀ + 2) (mergeLaurentOp k F) =
      (1 / 16 : ℚ) • divDiffTerm k (laurentVar 0 ^ 4 * laurentDeriv 0 (topPositivePart D₀ F)) := by
  rw [mergeLaurentOp_eq, topPositivePart_add]
  have hlin0 : topPositivePart (D₀ + 2)
      (linPrefactor1 (m + 1) * insertZeroVar k.succ (laurentDeriv 0 F)) = 0 := by
    have hins : ∀ b ∈ (insertZeroVar k.succ (laurentDeriv 0 F)).coeff.support,
        expTotalDeg b ≤ (D₀ : ℤ) - 1 := by
      intro b hb; obtain ⟨a, ha, rfl⟩ := mem_support_insertZeroVar k.succ _ hb
      have htot : expTotalDeg (Finsupp.mapDomain k.succ.succAbove a) = expTotalDeg a := by
        rw [expTotalDeg_eq, expTotalDeg_eq, Fin.sum_univ_succAbove _ k.succ,
          Finsupp.mapDomain_of_notMem_range]
        · simp only [zero_add]
          exact Finset.sum_congr rfl fun j _ ↦
            Finsupp.mapDomain_apply_of_injective k.succ.succAbove_right_injective a j
        · rintro ⟨j, hj⟩; exact Fin.succAbove_ne k.succ j hj
      rw [htot]; exact expTotalDeg_le_of_mem_support_deriv hF ha
    set A := insertZeroVar k.succ (laurentDeriv 0 F)
    have hsplit : linPrefactor1 (m + 1) * A = (-1 / 16 : ℚ) • (
        AddMonoidAlgebra.single (Finsupp.single 0 2) (1 : ℚ) * A +
        (-2 : ℚ) • (AddMonoidAlgebra.single (Finsupp.single 0 (0 : ℤ)) (1 : ℚ) * A) +
        AddMonoidAlgebra.single (Finsupp.single 0 (-2)) (1 : ℚ) * A) := by
      rw [linPrefactor1_eq, smul_mul_assoc, ← laurentVar_sq_eq 0, ← laurentInvVar_sq_eq 0,
        show AddMonoidAlgebra.single (Finsupp.single (0 : Fin (m + 2)) (0 : ℤ)) (1 : ℚ) = 1 by
          simp [AddMonoidAlgebra.one_def], one_mul]; congr 1
      rw [add_mul, sub_mul, show (-2 : ℚ) • A = -(2 * A) by
        rw [neg_smul, Algebra.smul_def, map_ofNat]]; abel
    rw [hsplit, topPositivePart_smul, topPositivePart_add, topPositivePart_add,
      topPositivePart_smul, topPositivePart_t0_shift_eq_zero hins (by omega),
      topPositivePart_t0_shift_eq_zero hins (by omega),
      topPositivePart_t0_shift_eq_zero hins (by omega)]; simp
  rw [hlin0, zero_add, topPositivePart_divDiffTerm, show D₀ + 2 + 1 = D₀ + 3 from rfl, qOp_eq,
    topPositivePart_smul,
    topPositivePart_prefactor_mul (fun a ha ↦ expTotalDeg_le_of_mem_support_deriv hF ha) (by omega),
    topPositivePart_t0_pow4_mul_deriv hD₀ hF, map_smul]

private lemma expTotalDeg_mapDomain_diagMap {m : ℕ} (a : Fin (m + 2) →₀ ℤ) :
    expTotalDeg (Finsupp.mapDomain diagMap a) = expTotalDeg a := by
  rw [expTotalDeg_eq, expTotalDeg_eq]
  rw [Fin.sum_univ_succ, diagMap_mapDomain_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [diagMap_mapDomain_succ]
  change a 0 + a 1 + ∑ x : Fin m, a x.succ.succ = a 0 + (a 1 + ∑ x : Fin m, a x.succ.succ); ring

private lemma topPositivePart_quadPrefactor_diag_deriv01 {m K : ℕ} (hK : 2 ≤ K)
    {F : LaurentPoly (m + 2)} (hF : HasLaurentDegLE K F) :
    topPositivePart (K + 2)
        (quadPrefactor m * diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F))) =
      (-1 / 32 : ℚ) • (laurentVar 0 ^ 4 *
        diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (topPositivePart K F)))) := by
  set A := laurentDeriv 0 (laurentDeriv 1 F)
  have hAdeg : ∀ b ∈ (diagFirstTwo A).coeff.support, expTotalDeg b ≤ (K : ℤ) - 2 := by
    intro b hb; obtain ⟨a, ha, rfl⟩ := mem_support_diagFirstTwo A hb
    have hne := Finsupp.mem_support_iff.mp ha; simp only [A, coeff_laurentDeriv] at hne
    set c : Fin (m + 2) →₀ ℤ := a + Finsupp.single 0 1 + Finsupp.single 1 1
    have habs := hF c (Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [c, h0]))
    have hle := expTotalDeg_le_expAbsDeg c
    rw [expTotalDeg_add, expTotalDeg_add, expTotalDeg_single, expTotalDeg_single] at hle
    rw [expTotalDeg_mapDomain_diagMap]; omega
  rw [quadPrefactor_eq, smul_mul_assoc, topPositivePart_smul,
    topPositivePart_prefactor_mul hAdeg (by omega)]; congr 1
  rw [laurentDeriv_topPositivePart (by omega), laurentDeriv_topPositivePart (by omega),
    show K - 1 - 1 = K - 2 by omega]
  conv_lhs => rw [laurentPoly_eq_sum_single A, Finsupp.sum, map_sum, Finset.mul_sum,
    topPositivePart_sum]
  rw [topPositivePart_eq_sum_ite A, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [diagFirstTwo_single, laurentVar_pow_four_eq, AddMonoidAlgebra.single_mul_single, one_mul]
  have hne := Finsupp.mem_support_iff.mp ha; simp only [A, coeff_laurentDeriv] at hne
  have ha0_ne : (a 0 + 1 : ℤ) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have ha1_ne : (a 1 + 1 : ℤ) ≠ 0 := fun h0 ↦ hne (by simp [h0, Finsupp.add_apply])
  set c : Fin (m + 2) →₀ ℤ := a + Finsupp.single 0 1 + Finsupp.single 1 1
  have habs := hF c (Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [c, h0]))
  have htot : expTotalDeg (Finsupp.single 0 4 + Finsupp.mapDomain diagMap a) =
      expTotalDeg a + 4 := by
    rw [expTotalDeg_add, expTotalDeg_single, expTotalDeg_mapDomain_diagMap]; ring
  split_ifs with hgood
  · rw [diagFirstTwo_single, AddMonoidAlgebra.single_mul_single, one_mul]
    refine topPositivePart_single_eq_self _ _ (fun i ↦ ?_) (by rw [htot, hgood.2]; omega)
    cases i using Fin.cases with
    | zero =>
      rw [Finsupp.add_apply, Finsupp.single_eq_same, diagMap_mapDomain_zero]
      linarith [hgood.1 0, hgood.1 1]
    | succ j =>
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add,
        diagMap_mapDomain_succ]; exact hgood.1 j.succ.succ
  · rw [map_zero, mul_zero]; refine topPositivePart_single_of_not _ _ fun hpos ↦ hgood ?_
    have hta : expTotalDeg a = ((K - 2 : ℕ) : ℤ) := by rw [htot] at hpos; omega
    have hc_nn := nonneg_of_expTotalDeg_eq_of_expAbsDeg_le habs
      (by simp only [c, expTotalDeg_add, expTotalDeg_single]; omega)
    refine ⟨fun i ↦ ?_, hta⟩
    cases i using Fin.cases with
    | zero =>
      have h0 := hc_nn 0; simp only [c, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne Fin.zero_ne_one, add_zero] at h0; omega
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        have h1 := hc_nn 1; simp only [c, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne Fin.zero_ne_one.symm, add_zero] at h1
        change 0 ≤ a 1; omega
      | succ j =>
        simpa only [c, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _),
          Finsupp.single_eq_of_ne (show j.succ.succ ≠ (1 : Fin (m + 2)) from
            Fin.ne_of_val_ne (by simp)),
          add_zero] using hc_nn j.succ.succ

private lemma mapDomain_subsetEmbed_zero {m : ℕ} (I : Finset (Fin m))
    (e : Fin (I.card + 1) →₀ ℤ) : Finsupp.mapDomain (subsetEmbedMap I) e 0 = e 0 := by
  conv_lhs => rw [(subsetEmbedMap_zero I).symm]
  exact Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective I) e 0

private lemma mapDomain_subsetEmbed_succ {m : ℕ} (I : Finset (Fin m))
    (e : Fin (I.card + 1) →₀ ℤ) (j : Fin I.card) :
    Finsupp.mapDomain (subsetEmbedMap I) e (I.orderEmbOfFin rfl j).succ = e j.succ := by
  conv_lhs => rw [(subsetEmbedMap_succ I j).symm]
  exact Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective I) e j.succ

private lemma mapDomain_subsetEmbed_of_notMem {m : ℕ} (I : Finset (Fin m))
    (e : Fin (I.card + 1) →₀ ℤ) {k : Fin m} (hk : k ∉ I) :
    Finsupp.mapDomain (subsetEmbedMap I) e k.succ = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩
  cases u using Fin.cases with
  | zero => rw [subsetEmbedMap_zero] at hu; exact Fin.succ_ne_zero k hu.symm
  | succ j =>
    rw [subsetEmbedMap_succ] at hu
    exact hk (Fin.succ_injective _ hu ▸ Finset.orderEmbOfFin_mem I rfl j)

private lemma expTotalDeg_mapDomain_subsetEmbed {m : ℕ} (I : Finset (Fin m))
    (a : Fin (I.card + 1) →₀ ℤ) :
    expTotalDeg (Finsupp.mapDomain (subsetEmbedMap I) a) = expTotalDeg a := by
  rw [expTotalDeg_eq, expTotalDeg_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, mapDomain_subsetEmbed_zero]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k ∈ I),
    Finset.sum_eq_zero fun k hk ↦ mapDomain_subsetEmbed_of_notMem I a (Finset.mem_filter.mp hk).2,
    add_zero, show Finset.univ.filter (fun k : Fin m ↦ k ∈ I) = I by ext; simp]
  conv_lhs => arg 1; rw [← map_univ_orderEmb I]
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ mapDomain_subsetEmbed_succ I a j

private lemma topPositivePart_quadPrefactor_subset_mul {m K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (I : Finset (Fin m)) {F₁ : LaurentPoly (I.card + 1)} {F₂ : LaurentPoly (Iᶜ.card + 1)}
    (h₁ : HasLaurentDegLE K₁ F₁) (h₂ : HasLaurentDegLE K₂ F₂) :
    topPositivePart (K₁ + K₂ + 2)
        (quadPrefactor m * (subsetEmbed I (laurentDeriv 0 F₁) *
          subsetEmbed Iᶜ (laurentDeriv 0 F₂))) =
      (-1 / 32 : ℚ) • (laurentVar 0 ^ 4 * (subsetEmbed I (laurentDeriv 0 (topPositivePart K₁ F₁)) *
        subsetEmbed Iᶜ (laurentDeriv 0 (topPositivePart K₂ F₂)))) := by
  set A₁ := laurentDeriv 0 F₁; set A₂ := laurentDeriv 0 F₂
  have hPdeg : ∀ e ∈ (subsetEmbed I A₁ * subsetEmbed Iᶜ A₂).coeff.support,
      expTotalDeg e ≤ (K₁ : ℤ) + (K₂ : ℤ) - 2 := by
    classical
    open Pointwise in
    intro e he
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ he)
    obtain ⟨a, ha, rfl⟩ := mem_support_subsetEmbed I A₁ hx
    obtain ⟨b, hb, rfl⟩ := mem_support_subsetEmbed Iᶜ A₂ hy
    rw [expTotalDeg_add, expTotalDeg_mapDomain_subsetEmbed, expTotalDeg_mapDomain_subsetEmbed]
    linarith [expTotalDeg_le_of_mem_support_deriv h₁ ha, expTotalDeg_le_of_mem_support_deriv h₂ hb]
  rw [quadPrefactor_eq, smul_mul_assoc, topPositivePart_smul,
    topPositivePart_prefactor_mul hPdeg (by omega)]; congr 1
  rw [laurentDeriv_topPositivePart hK₁, laurentDeriv_topPositivePart hK₂]
  conv_lhs =>
    rw [laurentPoly_eq_sum_single A₁, laurentPoly_eq_sum_single A₂, Finsupp.sum, Finsupp.sum,
      map_sum, map_sum, Finset.sum_mul, Finset.mul_sum, topPositivePart_sum]
  rw [topPositivePart_eq_sum_ite A₁, topPositivePart_eq_sum_ite A₂, map_sum, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, topPositivePart_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hle1 := expTotalDeg_le_of_mem_support_deriv h₁ ha
  have hle2 := expTotalDeg_le_of_mem_support_deriv h₂ hb
  have htot_ab : expTotalDeg (Finsupp.single 0 4 +
        (Finsupp.mapDomain (subsetEmbedMap I) a + Finsupp.mapDomain (subsetEmbedMap Iᶜ) b)) =
      expTotalDeg a + expTotalDeg b + 4 := by
    rw [expTotalDeg_add, expTotalDeg_single, expTotalDeg_add, expTotalDeg_mapDomain_subsetEmbed,
      expTotalDeg_mapDomain_subsetEmbed]; ring
  rw [subsetEmbed_single, subsetEmbed_single, laurentVar_pow_four_eq,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul]
  split_ifs with hga hgb
  · rw [subsetEmbed_single, subsetEmbed_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_mul]
    refine topPositivePart_single_eq_self _ _ (fun i ↦ ?_) (by rw [htot_ab, hga.2, hgb.2]; omega)
    have hmap_nn : ∀ (J : Finset (Fin m)) (u : Fin (J.card + 1) →₀ ℤ),
        (∀ j, 0 ≤ u j) → ∀ x, 0 ≤ Finsupp.mapDomain (subsetEmbedMap J) u x := fun J u hu x ↦ by
      by_cases hx : x ∈ Set.range (subsetEmbedMap J)
      · obtain ⟨j, rfl⟩ := hx
        rw [Finsupp.mapDomain_apply_of_injective (subsetEmbedMap_injective J)]; exact hu j
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hx]
    have h4 : (0 : ℤ) ≤ Finsupp.single (0 : Fin (m + 1)) (4 : ℤ) i := by
      by_cases hi : i = 0 <;> simp [hi]
    simp only [Finsupp.add_apply]; linarith [h4, hmap_nn I a hga.1 i, hmap_nn Iᶜ b hgb.1 i]
  · simp only [map_zero, mul_zero]; refine topPositivePart_single_of_not _ _ fun hpos ↦ hgb ?_
    have htb : expTotalDeg b = ((K₂ - 1 : ℕ) : ℤ) := by rw [htot_ab] at hpos; omega
    exact ⟨nonneg_of_deriv_top hK₂ h₂ hb htb, htb⟩
  all_goals
    simp only [map_zero, zero_mul, mul_zero]
    refine topPositivePart_single_of_not _ _ fun hpos ↦ hga ?_
    have hta : expTotalDeg a = ((K₁ - 1 : ℕ) : ℤ) := by rw [htot_ab] at hpos; omega
    exact ⟨nonneg_of_deriv_top hK₁ h₁ ha hta, hta⟩

/-! ### 3. Support Characterization of `topPositivePart D (catalanRecPoly g (m + 1))` -/

private lemma topPositivePart_catalanRecPoly_zero_coord_ne_zero {g m : ℕ}
    (hgt : 3 < 2 * g + (m + 1)) {e : Fin (m + 1) →₀ ℤ}
    (he : e ∈ (topPositivePart (6 * g + 3 * (m + 1) - 6)
      (catalanRecPoly g (m + 1))).coeff.support) : e 0 ≠ 0 := by
  intro he0; set D : ℕ := 6 * g + 3 * (m + 1) - 6
  have hne := Finsupp.mem_support_iff.mp he; rw [coeff_topPositivePart] at hne
  split_ifs at hne with hcond
  · have hmemF : e ∈ (catalanRecPoly g (m + 1)).coeff.support := Finsupp.mem_support_iff.mpr hne
    rw [catalanRecPoly_eq_int_deriv hgt] at hmemF; set G := catalanRecDeriv g m
    rw [laurentPoly_eq_sum_single G, Finsupp.sum, map_sum] at hmemF
    obtain ⟨b, hb, hmemB⟩ := mem_support_finset_sum hmemF
    have hGeven : Even (b 0) := (isEvenInVar_iff 0 G).mp (isEvenInVar_catalanRecDeriv g m) b hb
    rw [laurentIntFromNegOne_single, ite_eq_left_iff.mpr fun h ↦ absurd hGeven h] at hmemB
    have heq_erase : e = b.erase 0 := by
      rcases Finset.mem_union.mp (Finsupp.support_add (Finsupp.support_smul hmemB)) with h1 | h2
      · change e ∈ (AddMonoidAlgebra.single (b + Finsupp.single 0 1) (1 : ℚ)).coeff.support at h1
        rw [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero,
          Finset.mem_singleton] at h1
        have h0 := congrArg (fun x : Fin (m + 1) →₀ ℤ ↦ x 0) h1
        simp only [he0, Finsupp.add_apply, Finsupp.single_eq_same] at h0
        rcases hGeven with ⟨r, hr⟩; omega
      · change e ∈ (AddMonoidAlgebra.single (b.erase 0) (1 : ℚ)).coeff.support at h2
        simpa [AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero] using h2
    rw [show G = laurentDeriv 0 (catalanRecPoly g (m + 1)) from
      (catalanRecPoly_succ_deriv hgt).symm] at hb
    have hbd := Finsupp.mem_support_iff.mp hb; rw [coeff_laurentDeriv] at hbd
    have habs : expAbsDeg (b + Finsupp.single 0 1) ≤ D :=
      hasLaurentDegLE_catalanRecPoly (by omega) (by omega) _
        (Finsupp.mem_support_iff.mpr fun h0 ↦ hbd (by simp [h0]))
    rw [expAbsDeg_eq_sum, Fin.sum_univ_succ] at habs
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), add_zero] at habs
    have hpos1 : 1 ≤ (b 0 + 1).natAbs := by rcases hGeven with ⟨r, hr⟩; omega
    have htot_le : expTotalDeg e ≤ (D : ℤ) - 1 := by
      rw [heq_erase, expTotalDeg_eq, Fin.sum_univ_succ, Finsupp.erase_same, zero_add]
      have hrest : ∑ j : Fin m, (b.erase 0) j.succ ≤ ∑ j : Fin m, ((b j.succ).natAbs : ℤ) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Finsupp.erase_ne (Fin.succ_ne_zero j)]; exact Int.le_natAbs
      rw [← Nat.cast_sum] at hrest; omega
    omega
  · exact hne rfl

private lemma exists_wkExponent_of_mem_support_topPositivePart
    (hsym : ∀ g n, 0 < n → 2 < 2 * g + n → ∀ σ : Equiv.Perm (Fin n),
      permVarsLaurent σ (catalanRecPoly g n) = catalanRecPoly g n)
    {g m : ℕ} (hgt : 3 < 2 * g + (m + 1)) {e : Fin (m + 1) →₀ ℤ}
    (he : e ∈ (topPositivePart (6 * g + 3 * (m + 1) - 6)
      (catalanRecPoly g (m + 1))).coeff.support) :
    ∃ d ∈ wkExponentSet g (m + 1), e = oddExp d := by
  set D : ℕ := 6 * g + 3 * (m + 1) - 6
  have hne := Finsupp.mem_support_iff.mp he; rw [coeff_topPositivePart] at hne
  split_ifs at hne with hcond
  · have hmemF : e ∈ (catalanRecPoly g (m + 1)).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hne_all : ∀ i : Fin (m + 1), e i ≠ 0 := fun i ↦ by
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
      have htop_perm : topPositivePart D (catalanRecPoly g (m + 1)) =
          permVarsLaurent σ (topPositivePart D (catalanRecPoly g (m + 1))) := by
        rw [← topPositivePart_permVarsLaurent, hsym g (m + 1) (by omega) (by omega) σ]
      have hmem_perm : Finsupp.domCongr σ e ∈
          (topPositivePart D (catalanRecPoly g (m + 1))).coeff.support := by
        rw [htop_perm, Finsupp.mem_support_iff, coeff_permVarsLaurent]
        exact Finsupp.mem_support_iff.mp he
      simpa [σ, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using
        topPositivePart_catalanRecPoly_zero_coord_ne_zero hgt hmem_perm
    have hodd_all : ∀ i : Fin (m + 1), Odd (e i) := fun i ↦
      ((isOddOrConstInVar_iff i _).mp (isOddOrConst_catalanRecPoly g (m + 1) i) e
        hmemF).resolve_left (hne_all i)
    let d : Fin (m + 1) → ℕ := fun i ↦ ((e i - 1) / 2).toNat
    have he_eq : e = oddExp d := by
      ext i; rw [oddExp_apply]; have hnn := hcond.1 i; rcases hodd_all i with ⟨r, hr⟩
      dsimp only [d]; omega
    refine ⟨d, mem_wkExponentSet.mpr ?_, he_eq⟩
    have htot := hcond.2; rw [he_eq, expTotalDeg_oddExp] at htot; omega
  · exact absurd rfl hne

/-! ### 4. `wkTopLaurentPoly` Coefficients and Multiset Bridges -/

private noncomputable def wkCoeff (g n : ℕ) (d : Fin n → ℕ) : ℚ :=
  ((-1 : ℚ) ^ n / (2 : ℚ) ^ (4 * (2 * g + n - 2))) *
    wittenKontsevichPsiFun g d * ∏ i : Fin n, ((2 * d i - 1)‼ : ℚ)

private lemma wkCoeff_eq_zero_of_notMem {g n : ℕ} {d : Fin n → ℕ}
    (hd : d ∉ wkExponentSet g n) : wkCoeff g n d = 0 := by
  rw [wkCoeff, PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_of_sum_ne, mul_zero, zero_mul]
  rw [Fintype.card_fin]; intro h; exact hd (mem_wkExponentSet.mpr (by omega))

private lemma wkTopLaurentPoly_eq_sum_single {g n : ℕ} (hstab : 2 < 2 * g + n) :
    wkTopLaurentPoly g n =
      ∑ d ∈ wkExponentSet g n, AddMonoidAlgebra.single (oddExp d) (wkCoeff g n d) := by
  rw [wkTopLaurentPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hsum : ∑ i : Fin n, d i = 3 * g + n - 3 := mem_wkExponentSet.mp hd
  have hprod : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (((2 * d i - 1)‼ : ℚ) / (2 : ℚ) ^ (2 * d i + 1)) • (laurentVar i) ^ (2 * d i + 1) =
        (∏ i ∈ s, (((2 * d i - 1)‼ : ℚ) / (2 : ℚ) ^ (2 * d i + 1))) •
          ∏ i ∈ s, (laurentVar i) ^ (2 * d i + 1) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, ih, smul_mul_smul_comm]
  rw [hprod Finset.univ, prod_laurentVar_pow_odd, smul_smul, smul_smul,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]; congr 1
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp : (2 * g + n - 2) + ∑ i : Fin n, (2 * d i + 1) = 4 * (2 * g + n - 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hsum]; omega
  rw [wkCoeff, ← hexp, pow_add]; ring

private lemma coeff_wkTopLaurentPoly_oddExp {g n : ℕ} (hstab : 2 < 2 * g + n) (d : Fin n → ℕ) :
    (wkTopLaurentPoly g n).coeff (oddExp d) = wkCoeff g n d := by
  rw [wkTopLaurentPoly_eq_sum_single hstab, coeff_sum_single]
  by_cases hd : d ∈ wkExponentSet g n
  · rw [Finset.sum_eq_single d]
    · simp
    · exact fun u _ hud ↦ by rw [AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne fun heq ↦ hud (oddExp_injective heq.symm)]
    · exact fun hnot ↦ absurd hd hnot
  · rw [wkCoeff_eq_zero_of_notMem hd]
    exact Finset.sum_eq_zero fun u hu ↦ by
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne fun heq ↦ hd (by rwa [oddExp_injective heq])

private lemma mem_support_wkTopLaurentPoly {g n : ℕ} (hstab : 2 < 2 * g + n) {e : Fin n →₀ ℤ}
    (he : e ∈ (wkTopLaurentPoly g n).coeff.support) :
    ∃ d ∈ wkExponentSet g n, e = oddExp d := by
  rw [wkTopLaurentPoly_eq_sum_single hstab] at he
  obtain ⟨d, hd, hmem⟩ := mem_support_finset_sum he
  rw [AddMonoidAlgebra.coeff_single] at hmem
  by_cases hc : wkCoeff g n d = 0
  · simp [hc] at hmem
  · exact ⟨d, hd, by simpa [Finsupp.support_single _ hc] using hmem⟩

private lemma wkCoeff_comp_equiv {g n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℕ) :
    wkCoeff g n (d ∘ σ) = wkCoeff g n d := by
  unfold wkCoeff; rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_comp_equiv]
  congr 1; exact Equiv.prod_comp σ (fun i ↦ ((2 * d i - 1)‼ : ℚ))

private lemma doubleFactorial_mul_odd (k : ℕ) :
    ((2 * k + 1 : ℕ) : ℚ) * ((2 * k - 1)‼ : ℚ) = ((2 * k + 1)‼ : ℚ) := by
  cases k with
  | zero => norm_num
  | succ k =>
    exact_mod_cast (show (2 * (k + 1) + 1) * (2 * (k + 1) - 1)‼ = (2 * (k + 1) + 1)‼ by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two])

private lemma doubleFactorial_pos (n : ℕ) : 0 < n‼ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Nat.doubleFactorial_add_two]; exact Nat.mul_pos (by omega) (ih n (by omega))

private lemma doubleFactorial_odd_ne_zero (k : ℕ) : ((2 * k - 1)‼ : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (doubleFactorial_pos (2 * k - 1)))

private lemma map_univ_fin_cons {n : ℕ} (v : ℕ) (f : Fin n → ℕ) :
    (Finset.univ : Finset (Fin (n + 1))).val.map (Fin.cons v f) =
      v ::ₘ (Finset.univ : Finset (Fin n)).val.map f := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (Finset.univ.map (Fin.succEmb n)) := by ext x; cases x using Fin.cases <;> simp
  rw [huniv, Finset.insert_val_of_notMem (by simp), Multiset.map_cons, Fin.cons_zero,
    Finset.map_val, Multiset.map_map]; rfl

private lemma erase_map_univ_fin {r : ℕ} (f : Fin (r + 1) → ℕ) (k : Fin (r + 1)) :
    ((Finset.univ : Finset (Fin (r + 1))).val.map f).erase (f k) =
      (Finset.univ : Finset (Fin r)).val.map (f ∘ k.succAbove) := by
  have huniv : (Finset.univ : Finset (Fin (r + 1))) =
    insert k (Finset.univ.map k.succAboveEmb) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    by_cases hxk : x = k
    · exact Or.inl hxk
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxk; exact Or.inr ⟨j, rfl⟩
  have hnotmem : k ∉ Finset.univ.map k.succAboveEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun j hj ↦ Fin.succAbove_ne k j hj
  rw [huniv, Finset.insert_val_of_notMem hnotmem, Multiset.map_cons, Multiset.erase_cons_head,
    Finset.map_val, Multiset.map_map]; rfl

private lemma map_univ_orderEmbOfFin {m : ℕ} (I : Finset (Fin m)) (f : Fin m → ℕ) :
    (Finset.univ : Finset (Fin I.card)).val.map (f ∘ I.orderEmbOfFin rfl) = I.val.map f := by
  conv_rhs => rw [← map_univ_orderEmb I]
  rw [Finset.map_val, Multiset.map_map]; rfl

private lemma exists_perm_equiv_list {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[(e i).1] = l₁[i.1] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv l₁.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm), fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using he j
  | @swap x y l =>
    refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun i ↦ ?_⟩
    rcases i with ⟨n, hn⟩; rcases n with _ | _ | n
    · simp
    · simp
    · have hval : (Equiv.swap (⟨0, by simp⟩ : Fin (y :: x :: l).length)
          ⟨1, by simp⟩ ⟨n + 2, hn⟩).1 = n + 2 :=
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne (fun h ↦ by cases h) (fun h ↦ by cases h))
      simp only [hval]; rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private lemma multiset_ofList_ofFn_eq_map_univ {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f : Multiset ℕ) = (Finset.univ : Finset (Fin m)).val.map f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ]
    change f 0 ::ₘ (List.ofFn (fun i : Fin m ↦ f i.succ) : Multiset ℕ) = _
    rw [ih, ← map_univ_fin_cons]; congr 1; ext i; cases i using Fin.cases <;> rfl

private lemma sum_finset_wkPsi_eq_sortedSubmultiset {g m : ℕ} (a b : ℕ) (dTail : Fin m → ℕ) :
    (∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
      wittenKontsevichPsiFun g₁ (Fin.cons a (dTail ∘ I.orderEmbOfFin rfl)) *
      wittenKontsevichPsiFun (g - g₁) (Fin.cons b (dTail ∘ Iᶜ.orderEmbOfFin rfl))) =
    ∑ g₁ ∈ Finset.range (g + 1),
      ∑ T : Finset (Fin ((Finset.univ : Finset (Fin m)).val.map dTail).card),
        wittenKontsevichPsi g₁
            (a ::ₘ sortedSubmultiset ((Finset.univ : Finset (Fin m)).val.map dTail) T) *
          wittenKontsevichPsi (g - g₁)
            (b ::ₘ sortedSubmultiset ((Finset.univ : Finset (Fin m)).val.map dTail) Tᶜ) := by
  set S : Multiset ℕ := (Finset.univ : Finset (Fin m)).val.map dTail
  have hperm : (List.ofFn dTail).Perm (S.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, multiset_ofList_ofFn_eq_map_univ, Multiset.sort_eq]
  obtain ⟨e₀, he₀⟩ := exists_perm_equiv_list hperm
  let e : Fin m ≃ Fin S.card :=
    (finCongr (List.length_ofFn (f := dTail)).symm).trans
      (e₀.trans (finCongr (Multiset.length_sort (· ≤ ·))))
  have he_get : ∀ i : Fin m,
      (S.sort (· ≤ ·))[(e i).1]'(by rw [Multiset.length_sort]; exact (e i).2) = dTail i :=
    fun i ↦ by simpa [e] using he₀ (finCongr (List.length_ofFn (f := dTail)).symm i)
  have hsub : ∀ I : Finset (Fin m),
      sortedSubmultiset S (I.map e.toEmbedding) = I.val.map dTail := fun I ↦ by
    rw [PaperLib.AlgebraicGeometry.sortedSubmultiset_def, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ he_get i
  have hcompl : ∀ I : Finset (Fin m), (I.map e.toEmbedding)ᶜ = Iᶜ.map e.toEmbedding := fun I ↦ by
    ext j; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hj ↦ ⟨e.symm j, fun hm ↦ hj ⟨e.symm j, hm, e.apply_symm_apply j⟩,
      e.apply_symm_apply j⟩, fun ⟨i, hi, hji⟩ ⟨i', hi', hji'⟩ ↦
      hi (e.injective (hji'.trans hji.symm) ▸ hi')⟩
  refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_bij
    (fun (I : Finset (Fin m)) _ ↦ I.map e.toEmbedding) (fun _ _ ↦ Finset.mem_univ _)
    (fun I₁ _ I₂ _ h ↦ by ext i; simpa using Finset.ext_iff.mp h (e i))
    (fun T _ ↦ ⟨T.map e.symm.toEmbedding, Finset.mem_univ _, by
      ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨_, hj', h1⟩, h2⟩ ↦ by simpa [← h1, ← h2] using hj',
        fun hj ↦ ⟨e.symm j, ⟨j, hj, rfl⟩, e.apply_symm_apply j⟩⟩⟩)
    (fun I _ ↦ by
      rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_def,
        PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_def,
        map_univ_fin_cons, map_univ_fin_cons, map_univ_orderEmbOfFin, map_univ_orderEmbOfFin,
        hsub I, hcompl I, hsub Iᶜ])

/-! ### 5. Coefficient Extraction for the Three Recursion Terms and Main Theorem -/

private noncomputable def wkMergeDeriv (g r : ℕ) : LaurentPoly (r + 2) :=
  (1 / 16 : ℚ) • ∑ j : Fin (r + 1),
    divDiffTerm j (laurentVar 0 ^ 4 * laurentDeriv 0 (wkTopLaurentPoly g (r + 1)))

private noncomputable def wkDiagDeriv (g m : ℕ) : LaurentPoly (m + 1) :=
  if 1 ≤ g then
    (-1 / 32 : ℚ) • (laurentVar 0 ^ 4 *
      diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (wkTopLaurentPoly (g - 1) (m + 2)))))
  else 0

private noncomputable def wkSplitDeriv (g m : ℕ) : LaurentPoly (m + 1) :=
  (-1 / 32 : ℚ) • (laurentVar 0 ^ 4 *
    ∑ g₁ ∈ Finset.range (g + 1), ∑ I : Finset (Fin m),
      if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
        subsetEmbed I (laurentDeriv 0 (wkTopLaurentPoly g₁ (I.card + 1))) *
          subsetEmbed Iᶜ (laurentDeriv 0 (wkTopLaurentPoly (g - g₁) (Iᶜ.card + 1)))
      else 0)

private noncomputable def wkPref (g m : ℕ) (dTail : Fin m → ℕ) : ℚ :=
  ((-1 : ℚ) ^ (m + 1) / (2 : ℚ) ^ (4 * (2 * g + (m + 1) - 2))) *
    ∏ j : Fin m, ((2 * dTail j - 1)‼ : ℚ)

private lemma coeff_wkMergeDeriv {g r : ℕ} (hgt : 3 < 2 * g + (r + 2))
    {d : Fin (r + 2) → ℕ} (hd : d ∈ wkExponentSet g (r + 2)) :
    let dTail : Fin (r + 1) → ℕ := fun j ↦ d j.succ
    let S : Multiset ℕ := (Finset.univ : Finset (Fin (r + 1))).val.map dTail
    (wkMergeDeriv g r).coeff (oddExp d - Finsupp.single 0 1) =
      wkPref g (r + 1) dTail * ∑ k : Fin (r + 1),
        if 1 ≤ d 0 + dTail k then
          (((2 * d 0 + 2 * dTail k - 1)‼ : ℚ) / ((2 * dTail k - 1)‼ : ℚ)) *
            wittenKontsevichPsi g ((S.erase (dTail k)).cons (d 0 + dTail k - 1))
        else 0 := by
  intro dTail S; set d₀ := d 0; set a : Fin (r + 2) →₀ ℤ := oddExp d - Finsupp.single 0 1
  have hstab_m : 2 < 2 * g + (r + 1) := by omega
  have hd_sum : d₀ + ∑ j : Fin (r + 1), dTail j = 3 * g + (r + 2) - 3 := by
    have := mem_wkExponentSet.mp hd; rwa [Fin.sum_univ_succ] at this
  rw [wkMergeDeriv, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_sum_single,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wkTopLaurentPoly_eq_sum_single hstab_m, map_sum, Finset.mul_sum, map_sum, coeff_sum_single]
  have hterm : ∀ u ∈ wkExponentSet g (r + 1),
      (divDiffTerm k (laurentVar 0 ^ 4 *
        laurentDeriv 0 (AddMonoidAlgebra.single (oddExp u) (wkCoeff g (r + 1) u)))).coeff a =
      if 1 ≤ d₀ + dTail k ∧ u = Fin.cons (d₀ + dTail k - 1) (dTail ∘ k.succAbove) then
        -(((2 * u 0 + 1 : ℕ) : ℚ) * wkCoeff g (r + 1) u)
      else 0 := fun u _ ↦ by
    rw [laurentDeriv_single, laurentVar_pow_four_eq, AddMonoidAlgebra.single_mul_single, one_mul,
      divDiffTerm_single]
    set c : Fin (r + 1) →₀ ℤ := Finsupp.single 0 4 + (oddExp u - Finsupp.single 0 1)
    have hc0 : c 0 = 2 * ((u 0 + 2 : ℕ) : ℤ) := by
      simp only [c, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same, oddExp_apply]
      omega
    have hc_succ : ∀ i : Fin r, c i.succ = 2 * (u i.succ : ℤ) + 1 := fun i ↦ by
      simp only [c, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), zero_add, sub_zero, oddExp_apply]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨u 0 + 2, by omega⟩ h,
      ite_eq_left_iff.mpr fun h ↦ by omega,
      show (c 0 / 2).toNat = u 0 + 2 by omega, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      smul_eq_mul, coeff_sum_single,
      show ((oddExp u 0 : ℤ) : ℚ) * wkCoeff g (r + 1) u =
        ((2 * u 0 + 1 : ℕ) : ℚ) * wkCoeff g (r + 1) u by rw [oddExp_apply]; push_cast; rfl]
    have hlift : ∀ j : ℕ, j < u 0 + 2 →
        (liftExp k c (2 * (j : ℤ)) (2 * ((u 0 + 2 - 1 - j : ℕ) : ℤ) + 1) = a ↔
          j = d₀ ∧ 1 ≤ d₀ + dTail k ∧
            u = Fin.cons (d₀ + dTail k - 1) (dTail ∘ k.succAbove)) := fun j hj ↦ by
      refine ⟨fun heq ↦ ?_, fun ⟨hj_eq, h1le, hu_eq⟩ ↦ ?_⟩
      · have h0 := congrArg (fun x : Fin (r + 2) →₀ ℤ ↦ x 0) heq
        simp only [liftExp_zero, a, Finsupp.sub_apply, oddExp_apply, Finsupp.single_eq_same] at h0
        have hk := congrArg (fun x : Fin (r + 2) →₀ ℤ ↦ x k.succ) heq
        simp only [liftExp_k_succ, a, Finsupp.sub_apply, oddExp_apply,
          Finsupp.single_eq_of_ne (Fin.succ_ne_zero k), sub_zero] at hk
        refine ⟨by dsimp [d₀]; omega, by dsimp [dTail]; omega, ?_⟩
        ext i; cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; dsimp [d₀, dTail]; omega
        | succ i =>
          have hi := congrArg (fun x : Fin (r + 2) →₀ ℤ ↦ x (k.succ.succAbove i.succ)) heq
          rw [liftExp_succAbove_succ, hc_succ i, ← succ_succAbove_eq k i] at hi
          simp only [a, Finsupp.sub_apply, oddExp_apply,
            Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), sub_zero] at hi
          simp only [Fin.cons_succ, Function.comp_apply, dTail]; omega
      · ext x; cases x using Fin.cases with
        | zero =>
          simp only [liftExp_zero, a, Finsupp.sub_apply, oddExp_apply, Finsupp.single_eq_same]
          dsimp [d₀] at hj_eq; omega
        | succ i =>
          by_cases hik : i = k
          · subst hik; have hu0 : u 0 = d₀ + dTail i - 1 := by rw [hu_eq]; rfl
            simp only [liftExp_k_succ, a, Finsupp.sub_apply, oddExp_apply,
              Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), sub_zero, hu0]
            dsimp only [dTail] at h1le ⊢; rw [hj_eq]; omega
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hik
            have huj : u j'.succ = dTail (k.succAbove j') := by rw [hu_eq]; rfl
            rw [succ_succAbove_eq, liftExp_succAbove_succ, hc_succ j', ← succ_succAbove_eq k j',
              huj]
            simp only [a, Finsupp.sub_apply, oddExp_apply,
              Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), sub_zero, dTail]
    split_ifs with hmatch
    · have hd0_lt : d₀ < u 0 + 2 := by rw [hmatch.2]; simp; omega
      rw [Finset.sum_eq_single d₀]
      · rw [(hlift d₀ hd0_lt).mpr ⟨rfl, hmatch.1, hmatch.2⟩, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, mul_one]
      · exact fun j hj hjd ↦ by rw [AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne fun heq ↦ hjd ((hlift j (Finset.mem_range.mp hj)).mp heq.symm).1]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hd0_lt) hnot
    · rw [Finset.sum_eq_zero, mul_zero]; exact fun j hj ↦ by rw [AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne fun heq ↦
          have h := (hlift j (Finset.mem_range.mp hj)).mp heq.symm; hmatch ⟨h.2.1, h.2.2⟩]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h1le
  · set u₀ : Fin (r + 1) → ℕ := Fin.cons (d₀ + dTail k - 1) (dTail ∘ k.succAbove)
    have hu₀_mem : u₀ ∈ wkExponentSet g (r + 1) := by
      rw [mem_wkExponentSet, Fin.sum_univ_succ]
      simp only [u₀, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      have hk_sum := Fin.sum_univ_succAbove dTail k; omega
    rw [Finset.sum_eq_single u₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1le, rfl⟩ h, wkCoeff, wkPref, Fin.prod_univ_succ]
      simp only [u₀, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
      have hprod_k := Fin.prod_univ_succAbove (fun j ↦ ((2 * dTail j - 1)‼ : ℚ)) k
      have hpsi_eq : wittenKontsevichPsiFun g u₀ =
          wittenKontsevichPsi g ((S.erase (dTail k)).cons (d₀ + dTail k - 1)) := by
        rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_def, map_univ_fin_cons,
          ← erase_map_univ_fin]
      have hdf_mul : ((2 * (d₀ + dTail k - 1) + 1 : ℕ) : ℚ) *
            ((2 * (d₀ + dTail k - 1) - 1)‼ : ℚ) = ((2 * d₀ + 2 * dTail k - 1)‼ : ℚ) := by
        rw [doubleFactorial_mul_odd]; congr 2; omega
      have hpow2 : (2 : ℚ) ^ (4 * (2 * g + (r + 2) - 2)) =
          16 * (2 : ℚ) ^ (4 * (2 * g + (r + 1) - 2)) := by
        rw [show 4 * (2 * g + (r + 2) - 2) = 4 + 4 * (2 * g + (r + 1) - 2) by omega, pow_add]
        norm_num
      have hne_df := doubleFactorial_odd_ne_zero (dTail k)
      rw [hpsi_eq, hprod_k, hpow2, pow_succ (-1 : ℚ) (r + 1), ← hdf_mul]; field_simp [hne_df]
    · exact fun u _ hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hu
    · exact fun hnot ↦ absurd hu₀_mem hnot
  · rw [Finset.sum_eq_zero, mul_zero, mul_zero]
    exact fun u _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 h1le

private lemma coeff_wkDiagDeriv {g m : ℕ} (hgt : 3 < 2 * g + (m + 1))
    {d : Fin (m + 1) → ℕ} (hd : d ∈ wkExponentSet g (m + 1)) :
    let dTail : Fin m → ℕ := fun j ↦ d j.succ
    let S : Multiset ℕ := (Finset.univ : Finset (Fin m)).val.map dTail
    (wkDiagDeriv g m).coeff (oddExp d - Finsupp.single 0 1) =
      wkPref g m dTail * ((1 / 2 : ℚ) * ∑ α ∈ Finset.range (d 0 - 1),
        (((2 * α + 1)‼ : ℚ) * ((2 * (d 0 - 2 - α) + 1)‼ : ℚ)) *
          (if 1 ≤ g then wittenKontsevichPsi (g - 1) (α ::ₘ (d 0 - 2 - α) ::ₘ S) else 0)) := by
  intro dTail S; rw [wkDiagDeriv]
  split_ifs with hg
  · set d₀ := d 0; set a : Fin (m + 1) →₀ ℤ := oddExp d - Finsupp.single 0 1
    have hstab' : 2 < 2 * (g - 1) + (m + 2) := by omega
    have hd_sum : d₀ + ∑ j : Fin m, dTail j = 3 * g + (m + 1) - 3 := by
      have := mem_wkExponentSet.mp hd; rwa [Fin.sum_univ_succ] at this
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      wkTopLaurentPoly_eq_sum_single hstab', map_sum, map_sum, map_sum, Finset.mul_sum,
      coeff_sum_single]
    let fB : ℕ → Fin (m + 2) → ℕ := fun α ↦ Fin.cons α (Fin.cons (d₀ - 2 - α) dTail)
    have hterm : ∀ u ∈ wkExponentSet (g - 1) (m + 2),
        (laurentVar 0 ^ 4 * diagFirstTwo (laurentDeriv 0 (laurentDeriv 1
            (AddMonoidAlgebra.single (oddExp u) (wkCoeff (g - 1) (m + 2) u))))).coeff a =
          if u 0 < d₀ - 1 ∧ u = fB (u 0) then
            ((2 * u 0 + 1 : ℕ) : ℚ) * ((2 * u 1 + 1 : ℕ) : ℚ) * wkCoeff (g - 1) (m + 2) u
          else 0 := fun u _ ↦ by
      rw [laurentDeriv_single, laurentDeriv_single, diagFirstTwo_single, laurentVar_pow_four_eq,
        AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single]
      set u1 : Fin (m + 2) →₀ ℤ := oddExp u - Finsupp.single 1 1
      rw [show ((u1 0 : ℤ) : ℚ) * (((oddExp u 1 : ℤ) : ℚ) * wkCoeff (g - 1) (m + 2) u) =
          ((2 * u 0 + 1 : ℕ) : ℚ) * ((2 * u 1 + 1 : ℕ) : ℚ) * wkCoeff (g - 1) (m + 2) u by
        simp only [u1, Finsupp.sub_apply, Finsupp.single_eq_of_ne Fin.zero_ne_one, sub_zero,
          oddExp_apply]; push_cast; ring]
      have hexp_iff : Finsupp.single 0 4 +
            Finsupp.mapDomain diagMap (oddExp u - Finsupp.single 1 1 - Finsupp.single 0 1) = a ↔
          u 0 < d₀ - 1 ∧ u = fB (u 0) := by
        refine ⟨fun heq ↦ ?_, fun ⟨_, hu_eq⟩ ↦ ?_⟩
        · have h0 := congrArg (fun x : Fin (m + 1) →₀ ℤ ↦ x 0) heq
          rw [Finsupp.add_apply, Finsupp.single_eq_same, diagMap_mapDomain_zero] at h0
          simp only [Finsupp.sub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne Fin.zero_ne_one, Finsupp.single_eq_of_ne Fin.zero_ne_one.symm,
            oddExp_apply, a] at h0
          refine ⟨by dsimp [d₀]; omega, ?_⟩
          ext i; cases i using Fin.cases with
          | zero => simp [fB]
          | succ i =>
            cases i using Fin.cases with
            | zero => simp only [fB, Fin.cons_succ, Fin.cons_zero]; dsimp [d₀]; omega
            | succ j =>
              have hj := congrArg (fun x : Fin (m + 1) →₀ ℤ ↦ x j.succ) heq
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add,
                diagMap_mapDomain_succ] at hj
              simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _),
                Finsupp.single_eq_of_ne (show j.succ.succ ≠ (1 : Fin (m + 2)) from
                  Fin.ne_of_val_ne (by simp)),
                sub_zero, oddExp_apply, a] at hj
              simp only [fB, Fin.cons_succ]; dsimp only [dTail]; omega
        · ext i; cases i using Fin.cases with
          | zero =>
            rw [Finsupp.add_apply, Finsupp.single_eq_same, diagMap_mapDomain_zero]
            have hu1 : u 1 = d₀ - 2 - u 0 := by rw [hu_eq]; rfl
            simp only [Finsupp.sub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne Fin.zero_ne_one, Finsupp.single_eq_of_ne Fin.zero_ne_one.symm,
              oddExp_apply, a, d₀, hu1]; omega
          | succ j =>
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), zero_add,
              diagMap_mapDomain_succ]
            have huj : u j.succ.succ = dTail j := by rw [hu_eq]; rfl
            simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _),
              Finsupp.single_eq_of_ne (show j.succ.succ ≠ (1 : Fin (m + 2)) from
                Fin.ne_of_val_ne (by simp)),
              sub_zero, oddExp_apply, a, huj, dTail]
      split_ifs with hmatch
      · rw [hexp_iff.mpr hmatch, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne fun h ↦ hmatch (hexp_iff.mp h.symm)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hsum_eq :
        (∑ u ∈ (wkExponentSet (g - 1) (m + 2)).filter (fun u ↦ u 0 < d₀ - 1 ∧ u = fB (u 0)),
          ((2 * u 0 + 1 : ℕ) : ℚ) * ((2 * u 1 + 1 : ℕ) : ℚ) * wkCoeff (g - 1) (m + 2) u) =
        ∑ α ∈ Finset.range (d₀ - 1),
          ((2 * α + 1 : ℕ) : ℚ) * ((2 * (d₀ - 2 - α) + 1 : ℕ) : ℚ) *
            wkCoeff (g - 1) (m + 2) (fB α) :=
      Finset.sum_bij (fun u _ ↦ u 0)
        (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2.1)
        (fun u₁ hu₁ u₂ hu₂ h0 ↦ by
          rw [(Finset.mem_filter.mp hu₁).2.2, (Finset.mem_filter.mp hu₂).2.2, h0])
        (fun α hα ↦ ⟨fB α, Finset.mem_filter.mpr ⟨mem_wkExponentSet.mpr (by
          have := Finset.mem_range.mp hα
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [fB, Fin.cons_zero, Fin.cons_succ]
          omega), Finset.mem_range.mp hα, rfl⟩, rfl⟩)
        (fun u hu ↦ by
          have h := (Finset.mem_filter.mp hu).2.2
          have h1 : u 1 = d₀ - 2 - u 0 := by rw [h]; rfl
          rw [h1]; conv_lhs => rw [h]
          simp only [fB, Fin.cons_zero])
    rw [hsum_eq, wkPref, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [wkCoeff, Fin.prod_univ_succ, Fin.prod_univ_succ]; simp only [fB, Fin.cons_zero,
      Fin.cons_succ]
    have hpsi : wittenKontsevichPsiFun (g - 1) (fB α) =
        wittenKontsevichPsi (g - 1) (α ::ₘ (d₀ - 2 - α) ::ₘ S) := by
      rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_def, map_univ_fin_cons,
        map_univ_fin_cons]
    have hpow2 : (2 : ℚ) ^ (4 * (2 * g + (m + 1) - 2)) =
        16 * (2 : ℚ) ^ (4 * (2 * (g - 1) + (m + 2) - 2)) := by
      rw [show 4 * (2 * g + (m + 1) - 2) = 4 + 4 * (2 * (g - 1) + (m + 2) - 2) by omega, pow_add]
      norm_num
    have hsign : (-1 : ℚ) ^ (m + 2) = -((-1 : ℚ) ^ (m + 1)) := by rw [pow_succ]; ring
    rw [hpsi, hpow2, hsign, ← doubleFactorial_mul_odd α, ← doubleFactorial_mul_odd (d₀ - 2 - α)]
    ring
  · simp

private lemma alg_split_coeff (A B s₁ s₂ s d₁ d₂ w₁ w₂ f₁ f₂ p₁ p₂ : ℚ) (hs : s₁ * s₂ = -s) :
    (-1 / 32 : ℚ) * (A * B * ((s₁ / d₁) * w₁ * (f₁ * p₁)) * ((s₂ / d₂) * w₂ * (f₂ * p₂))) =
      (s / (16 * (d₁ * d₂)) * (p₁ * p₂)) * (1 / 2 * ((A * f₁) * (B * f₂) * (w₁ * w₂))) := by
  calc (-1 / 32 : ℚ) * (A * B * ((s₁ / d₁) * w₁ * (f₁ * p₁)) * ((s₂ / d₂) * w₂ * (f₂ * p₂)))
      = (s₁ * s₂) * ((-1 / 32 : ℚ) * (A * B * w₁ * w₂ * f₁ * f₂ * p₁ * p₂ / (d₁ * d₂))) := by ring
    _ = (-s) * ((-1 / 32 : ℚ) * (A * B * w₁ * w₂ * f₁ * f₂ * p₁ * p₂ / (d₁ * d₂))) := by rw [hs]
    _ = _ := by ring

private lemma coeff_pieceC_term {g m g₁ : ℕ} (hg₁ : g₁ ≤ g) (I : Finset (Fin m))
    (hsp : 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1)) {d : Fin (m + 1) → ℕ} :
    let dTail : Fin m → ℕ := fun j ↦ d j.succ
    ((-1 / 32 : ℚ) • (laurentVar 0 ^ 4 *
        (subsetEmbed I (laurentDeriv 0 (wkTopLaurentPoly g₁ (I.card + 1))) *
          subsetEmbed Iᶜ (laurentDeriv 0 (wkTopLaurentPoly (g - g₁) (Iᶜ.card + 1)))))).coeff
        (oddExp d - Finsupp.single 0 1) =
      wkPref g m dTail * ((1 / 2 : ℚ) * ∑ α ∈ Finset.range (d 0 - 1),
        (((2 * α + 1)‼ : ℚ) * ((2 * (d 0 - 2 - α) + 1)‼ : ℚ)) *
          (wittenKontsevichPsiFun g₁ (Fin.cons α (dTail ∘ I.orderEmbOfFin rfl)) *
            wittenKontsevichPsiFun (g - g₁)
              (Fin.cons (d 0 - 2 - α) (dTail ∘ Iᶜ.orderEmbOfFin rfl)))) := by
  intro dTail; set d₀ := d 0; set a : Fin (m + 1) →₀ ℤ := oddExp d - Finsupp.single 0 1
  have hcard := card_add_card_compl_fin I
  let f₁ : ℕ → Fin (I.card + 1) → ℕ := fun α ↦ Fin.cons α (dTail ∘ I.orderEmbOfFin rfl)
  let f₂ : ℕ → Fin (Iᶜ.card + 1) → ℕ := fun α ↦ Fin.cons (d₀ - 2 - α) (dTail ∘ Iᶜ.orderEmbOfFin rfl)
  let T : (Fin (I.card + 1) → ℕ) → (Fin (Iᶜ.card + 1) → ℕ) → ℚ := fun u₁ u₂ ↦
    ((2 * u₁ 0 + 1 : ℕ) : ℚ) * ((2 * u₂ 0 + 1 : ℕ) : ℚ) *
      wkCoeff g₁ (I.card + 1) u₁ * wkCoeff (g - g₁) (Iᶜ.card + 1) u₂
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    wkTopLaurentPoly_eq_sum_single hsp.1, wkTopLaurentPoly_eq_sum_single hsp.2,
    map_sum, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum, coeff_sum_single]
  have hinner : ∀ u₁ ∈ wkExponentSet g₁ (I.card + 1),
      (laurentVar 0 ^ 4 *
          (subsetEmbed I (laurentDeriv 0
              (AddMonoidAlgebra.single (oddExp u₁) (wkCoeff g₁ (I.card + 1) u₁))) *
            ∑ u₂ ∈ wkExponentSet (g - g₁) (Iᶜ.card + 1),
              subsetEmbed Iᶜ (laurentDeriv 0
                (AddMonoidAlgebra.single (oddExp u₂) (wkCoeff (g - g₁) (Iᶜ.card + 1) u₂))))).coeff
          a =
        ∑ u₂ ∈ wkExponentSet (g - g₁) (Iᶜ.card + 1),
          if u₁ 0 < d₀ - 1 ∧ u₁ = f₁ (u₁ 0) ∧ u₂ = f₂ (u₁ 0) then T u₁ u₂ else 0 := fun u₁ _ ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, coeff_sum_single]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [laurentDeriv_single, laurentDeriv_single, subsetEmbed_single, subsetEmbed_single,
      laurentVar_pow_four_eq, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      show (((oddExp u₁ 0 : ℤ) : ℚ) * wkCoeff g₁ (I.card + 1) u₁) *
          (((oddExp u₂ 0 : ℤ) : ℚ) * wkCoeff (g - g₁) (Iᶜ.card + 1) u₂) = T u₁ u₂ by
        dsimp only [T]; simp only [oddExp_apply]; push_cast; ring]
    have hexp_iff : Finsupp.single 0 4 +
          (Finsupp.mapDomain (subsetEmbedMap I) (oddExp u₁ - Finsupp.single 0 1) +
            Finsupp.mapDomain (subsetEmbedMap Iᶜ) (oddExp u₂ - Finsupp.single 0 1)) = a ↔
        u₁ 0 < d₀ - 1 ∧ u₁ = f₁ (u₁ 0) ∧ u₂ = f₂ (u₁ 0) := by
      refine ⟨fun heq ↦ ?_, fun ⟨_, hu1_eq, hu2_eq⟩ ↦ ?_⟩
      · have h0 := congrArg (fun x : Fin (m + 1) →₀ ℤ ↦ x 0) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, mapDomain_subsetEmbed_zero,
          Finsupp.sub_apply, oddExp_apply, a] at h0
        refine ⟨by dsimp [d₀]; omega, ?_, ?_⟩
        · ext j; cases j using Fin.cases with
          | zero => simp [f₁]
          | succ j =>
            have hj := congrArg (fun x : Fin (m + 1) →₀ ℤ ↦ x (I.orderEmbOfFin rfl j).succ) heq
            have hnot : I.orderEmbOfFin rfl j ∉ Iᶜ :=
              fun h ↦ (Finset.mem_compl.mp h) (Finset.orderEmbOfFin_mem I rfl j)
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), zero_add,
              mapDomain_subsetEmbed_succ, mapDomain_subsetEmbed_of_notMem Iᶜ _ hnot, add_zero,
              Finsupp.sub_apply, sub_zero, oddExp_apply, a] at hj
            simp only [f₁, Fin.cons_succ, Function.comp_apply, dTail]; omega
        · ext j; cases j using Fin.cases with
          | zero => simp only [f₂, Fin.cons_zero]; dsimp [d₀]; omega
          | succ j =>
            have hj := congrArg (fun x : Fin (m + 1) →₀ ℤ ↦ x (Iᶜ.orderEmbOfFin rfl j).succ) heq
            have hnot : Iᶜ.orderEmbOfFin rfl j ∉ I :=
              Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl j)
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), zero_add,
              mapDomain_subsetEmbed_succ, mapDomain_subsetEmbed_of_notMem I _ hnot,
              Finsupp.sub_apply, sub_zero, oddExp_apply, a] at hj
            simp only [f₂, Fin.cons_succ, Function.comp_apply, dTail]; omega
      · ext x; cases x using Fin.cases with
        | zero =>
          have hu2_0 : u₂ 0 = d₀ - 2 - u₁ 0 := by rw [hu2_eq]; rfl
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, mapDomain_subsetEmbed_zero,
            Finsupp.sub_apply, oddExp_apply, a, hu2_0, d₀]; omega
        | succ k =>
          simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero k), zero_add]
          by_cases hk : k ∈ I
          · obtain ⟨j, rfl⟩ : k ∈ Set.range (I.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hk
            have hj : u₁ j.succ = dTail (I.orderEmbOfFin rfl j) := by rw [hu1_eq]; rfl
            rw [mapDomain_subsetEmbed_succ,
              mapDomain_subsetEmbed_of_notMem Iᶜ _ (fun h ↦ (Finset.mem_compl.mp h) hk), add_zero]
            simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), sub_zero,
              oddExp_apply, a, hj, dTail]
          · obtain ⟨j, rfl⟩ : k ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hk
            have hj : u₂ j.succ = dTail (Iᶜ.orderEmbOfFin rfl j) := by rw [hu2_eq]; rfl
            rw [mapDomain_subsetEmbed_of_notMem I _ hk, mapDomain_subsetEmbed_succ, zero_add]
            simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _), sub_zero,
              oddExp_apply, a, hj, dTail]
    split_ifs with hmatch
    · rw [hexp_iff.mpr hmatch, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne fun h ↦ hmatch (hexp_iff.mp h.symm)]
  rw [Finset.sum_congr rfl hinner]
  have hstep1 : ∀ u₁ ∈ wkExponentSet g₁ (I.card + 1),
      (∑ u₂ ∈ wkExponentSet (g - g₁) (Iᶜ.card + 1),
        if u₁ 0 < d₀ - 1 ∧ u₁ = f₁ (u₁ 0) ∧ u₂ = f₂ (u₁ 0) then T u₁ u₂ else 0) =
      if u₁ 0 < d₀ - 1 ∧ u₁ = f₁ (u₁ 0) then T u₁ (f₂ (u₁ 0)) else 0 := fun u₁ _ ↦ by
    split_ifs with h1
    · by_cases hmem2 : f₂ (u₁ 0) ∈ wkExponentSet (g - g₁) (Iᶜ.card + 1)
      · rw [Finset.sum_eq_single (f₂ (u₁ 0))]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1.1, h1.2, rfl⟩ h]
        · exact fun u₂ _ hu2 ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hu2
        · exact fun hnot ↦ absurd hmem2 hnot
      · rw [show T u₁ (f₂ (u₁ 0)) = 0 by simp [T, wkCoeff_eq_zero_of_notMem hmem2]]
        exact Finset.sum_eq_zero fun u₂ hu₂ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (h.2.2 ▸ hu₂) hmem2
    · exact Finset.sum_eq_zero fun u₂ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ h1
  rw [Finset.sum_congr rfl hstep1, ← Finset.sum_filter]
  have hbij :
      (∑ u₁ ∈ (wkExponentSet g₁ (I.card + 1)).filter (fun u₁ ↦ u₁ 0 < d₀ - 1 ∧ u₁ = f₁ (u₁ 0)),
        T u₁ (f₂ (u₁ 0))) =
      ∑ α ∈ (Finset.range (d₀ - 1)).filter (fun α ↦ f₁ α ∈ wkExponentSet g₁ (I.card + 1)),
        T (f₁ α) (f₂ α) :=
    Finset.sum_bij (fun u₁ _ ↦ u₁ 0)
      (fun u₁ hu₁ ↦ by
        have h := Finset.mem_filter.mp hu₁
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1, h.2.2 ▸ h.1⟩)
      (fun u₁ hu₁ u₁' hu₁' h0 ↦ by
        rw [(Finset.mem_filter.mp hu₁).2.2, (Finset.mem_filter.mp hu₁').2.2, h0])
      (fun α hα ↦ by
        have h := Finset.mem_filter.mp hα
        exact ⟨f₁ α, Finset.mem_filter.mpr ⟨h.2, Finset.mem_range.mp h.1, rfl⟩, rfl⟩)
      (fun u₁ hu₁ ↦ by
        conv_lhs => rw [(Finset.mem_filter.mp hu₁).2.2]
        simp only [f₁, Fin.cons_zero])
  rw [hbij, Finset.sum_filter]
  have hdrop : (∑ α ∈ Finset.range (d₀ - 1),
      if f₁ α ∈ wkExponentSet g₁ (I.card + 1) then T (f₁ α) (f₂ α) else 0) =
      ∑ α ∈ Finset.range (d₀ - 1), T (f₁ α) (f₂ α) :=
    Finset.sum_congr rfl fun α _ ↦ by
      split_ifs with hm
      · rfl
      · symm; simp [T, wkCoeff_eq_zero_of_notMem hm]
  rw [hdrop, wkPref, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hprod_emb : ∀ J : Finset (Fin m),
      ∏ j : Fin J.card, ((2 * dTail (J.orderEmbOfFin rfl j) - 1)‼ : ℚ) =
        ∏ k ∈ J, ((2 * dTail k - 1)‼ : ℚ) := fun J ↦ by
    conv_rhs => rw [← map_univ_orderEmb J]
    rw [Finset.prod_map]; rfl
  have hprod_split :
      (∏ j : Fin I.card, ((2 * dTail (I.orderEmbOfFin rfl j) - 1)‼ : ℚ)) *
        (∏ j : Fin Iᶜ.card, ((2 * dTail (Iᶜ.orderEmbOfFin rfl j) - 1)‼ : ℚ)) =
      ∏ k : Fin m, ((2 * dTail k - 1)‼ : ℚ) := by
    rw [hprod_emb I, hprod_emb Iᶜ, Finset.prod_mul_prod_compl]
  have hpow2 : (2 : ℚ) ^ (4 * (2 * g + (m + 1) - 2)) =
      16 * ((2 : ℚ) ^ (4 * (2 * g₁ + (I.card + 1) - 2)) *
        (2 : ℚ) ^ (4 * (2 * (g - g₁) + (Iᶜ.card + 1) - 2))) := by
    rw [← pow_add, show 4 * (2 * g + (m + 1) - 2) =
      4 + (4 * (2 * g₁ + (I.card + 1) - 2) + 4 * (2 * (g - g₁) + (Iᶜ.card + 1) - 2)) by omega,
      pow_add]; norm_num
  have hsign : (-1 : ℚ) ^ (I.card + 1) * (-1 : ℚ) ^ (Iᶜ.card + 1) = -((-1 : ℚ) ^ (m + 1)) := by
    rw [← pow_add, show I.card + 1 + (Iᶜ.card + 1) = (m + 1) + 1 by omega, pow_succ]; ring
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [T]; rw [wkCoeff, wkCoeff, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [f₁, f₂, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  rw [← hprod_split, hpow2, ← doubleFactorial_mul_odd α, ← doubleFactorial_mul_odd (d₀ - 2 - α)]
  exact alg_split_coeff _ _ _ _ _ _ _ _ _ _ _ _ _ hsign

private lemma coeff_wkSplitDeriv {g m : ℕ} {d : Fin (m + 1) → ℕ} :
    let dTail : Fin m → ℕ := fun j ↦ d j.succ
    let S : Multiset ℕ := (Finset.univ : Finset (Fin m)).val.map dTail
    (wkSplitDeriv g m).coeff (oddExp d - Finsupp.single 0 1) =
      wkPref g m dTail * ((1 / 2 : ℚ) * ∑ α ∈ Finset.range (d 0 - 1),
        (((2 * α + 1)‼ : ℚ) * ((2 * (d 0 - 2 - α) + 1)‼ : ℚ)) *
          ∑ g₁ ∈ Finset.range (g + 1), ∑ T : Finset (Fin S.card),
            wittenKontsevichPsi g₁ (α ::ₘ sortedSubmultiset S T) *
            wittenKontsevichPsi (g - g₁) ((d 0 - 2 - α) ::ₘ sortedSubmultiset S Tᶜ)) := by
  intro dTail S; rw [wkSplitDeriv, Finset.mul_sum, Finset.smul_sum, coeff_sum_single]
  have hstep : ∀ g₁ ∈ Finset.range (g + 1),
      ((-1 / 32 : ℚ) • (laurentVar 0 ^ 4 * ∑ I : Finset (Fin m),
        if 2 < 2 * g₁ + (I.card + 1) ∧ 2 < 2 * (g - g₁) + (Iᶜ.card + 1) then
          subsetEmbed I (laurentDeriv 0 (wkTopLaurentPoly g₁ (I.card + 1))) *
            subsetEmbed Iᶜ (laurentDeriv 0 (wkTopLaurentPoly (g - g₁) (Iᶜ.card + 1)))
        else 0)).coeff (oddExp d - Finsupp.single 0 1) =
      ∑ I : Finset (Fin m), wkPref g m dTail * ((1 / 2 : ℚ) * ∑ α ∈ Finset.range (d 0 - 1),
        (((2 * α + 1)‼ : ℚ) * ((2 * (d 0 - 2 - α) + 1)‼ : ℚ)) *
          (wittenKontsevichPsiFun g₁ (Fin.cons α (dTail ∘ I.orderEmbOfFin rfl)) *
            wittenKontsevichPsiFun (g - g₁)
              (Fin.cons (d 0 - 2 - α) (dTail ∘ Iᶜ.orderEmbOfFin rfl)))) := fun g₁ hg₁ ↦ by
    have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
    rw [Finset.mul_sum, Finset.smul_sum, coeff_sum_single]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hsp
    · exact coeff_pieceC_term hg₁le I hsp
    · simp only [mul_zero, smul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; symm
      rw [mul_eq_zero]; right; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun α _ ↦ ?_; rw [mul_eq_zero]; right; push Not at hsp
      by_cases h1 : 2 < 2 * g₁ + (I.card + 1)
      · have h2 := hsp h1
        rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_of_unstable (g := g - g₁)
          (by simp; omega), mul_zero]
      · rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_of_unstable (g := g₁)
          (by simp; omega), zero_mul]
  rw [Finset.sum_congr rfl hstep]; simp_rw [← Finset.mul_sum]; congr 1; congr 1
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp_rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; exact sum_finset_wkPsi_eq_sortedSubmultiset α (d 0 - 2 - α) dTail

/-- **Witten--Kontsevich top positive homogeneous part of `catalanRecPoly`**: assuming permutation
symmetry of `catalanRecPoly`, for every stable pair `(g, n)` with `0 < n` and `2 < 2 * g + n`,
the top positive homogeneous part of degree `6 * g + 3 * n - 6` of `catalanRecPoly g n` equals
`wkTopLaurentPoly g n`. -/
theorem topPositivePart_catalanRecPoly_of_permSym
    (hsym : ∀ g n, 0 < n → 2 < 2 * g + n → ∀ σ : Equiv.Perm (Fin n),
      permVarsLaurent σ (catalanRecPoly g n) = catalanRecPoly g n)
    {g n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n) :
    topPositivePart (6 * g + 3 * n - 6) (catalanRecPoly g n) = wkTopLaurentPoly g n := by
  suffices ∀ k g n, 2 * g + n = k → 0 < n → 2 < 2 * g + n →
      topPositivePart (6 * g + 3 * n - 6) (catalanRecPoly g n) = wkTopLaurentPoly g n from
    this (2 * g + n) g n rfl hn hstab
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g n hk hn hstab; rcases n with _ | m
    · omega
    · by_cases h3 : 2 * g + (m + 1) = 3
      · rcases g with _ | _ | g
        · obtain rfl : m = 2 := by omega
          simpa [catalanRecPoly_zero_three] using topPositivePart_laurentWitness03
        · obtain rfl : m = 0 := by omega
          simpa [catalanRecPoly_one_one] using topPositivePart_laurentWitness11
        · omega
      · have hgt : 3 < 2 * g + (m + 1) := by omega
        set D : ℕ := 6 * g + 3 * (m + 1) - 6
        have htop_deriv :
            laurentDeriv 0 (topPositivePart D (catalanRecPoly g (m + 1))) =
              (match (motive := ∀ m, LaurentPoly (m + 1)) m with
                | 0 => 0
                | r + 1 => wkMergeDeriv g r) + wkDiagDeriv g m + wkSplitDeriv g m := by
          rw [laurentDeriv_topPositivePart (by omega), catalanRecPoly_succ_deriv hgt,
            catalanRecDeriv_eq, topPositivePart_add, topPositivePart_add]; congr 1
          · congr 1
            · cases m with
              | zero => exact topPositivePart_zero
              | succ r =>
                have hrec := hasLaurentDegLE_catalanRecPoly (g := g) (n := r + 1)
                  (by omega) (by omega)
                have hih := ih (2 * g + (r + 1)) (by omega) g (r + 1) rfl (by omega) (by omega)
                dsimp only
                rw [show D - 1 = (6 * g + 3 * (r + 1) - 6) + 2 by omega, topPositivePart_sum,
                  wkMergeDeriv, Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  rw [topPositivePart_mergeLaurentOp (by omega) j hrec, hih]
            · rw [wkDiagDeriv]; split_ifs with hg
              · have hrec := hasLaurentDegLE_catalanRecPoly (g := g - 1) (n := m + 2)
                  (by omega) (by omega)
                have hih := ih (2 * (g - 1) + (m + 2)) (by omega) (g - 1) (m + 2) rfl
                  (by omega) (by omega)
                rw [show D - 1 = (6 * (g - 1) + 3 * (m + 2) - 6) + 2 by omega,
                  topPositivePart_quadPrefactor_diag_deriv01 (by omega) hrec, hih]
              · exact topPositivePart_zero
          · rw [wkSplitDeriv, Finset.mul_sum, topPositivePart_sum, Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
            have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
            rw [Finset.mul_sum, topPositivePart_sum, Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            split_ifs with hsp
            · have hcard := card_add_card_compl_fin I
              have hrec1 := hasLaurentDegLE_catalanRecPoly (g := g₁) (n := I.card + 1)
                (by omega) hsp.1
              have hrec2 := hasLaurentDegLE_catalanRecPoly (g := g - g₁) (n := Iᶜ.card + 1)
                (by omega) hsp.2
              have hih1 := ih (2 * g₁ + (I.card + 1)) (by omega) g₁ (I.card + 1) rfl
                (by omega) hsp.1
              have hih2 := ih (2 * (g - g₁) + (Iᶜ.card + 1)) (by omega) (g - g₁) (Iᶜ.card + 1) rfl
                (by omega) hsp.2
              rw [show D - 1 = (6 * g₁ + 3 * (I.card + 1) - 6) +
                  (6 * (g - g₁) + 3 * (Iᶜ.card + 1) - 6) + 2 by omega,
                topPositivePart_quadPrefactor_subset_mul (by omega) (by omega) I hrec1 hrec2,
                hih1, hih2]
            · simp [topPositivePart_zero]
        have hmin_eq : ∀ d ∈ wkExponentSet g (m + 1), (∀ i : Fin (m + 1), d 0 ≤ d i) →
            (topPositivePart D (catalanRecPoly g (m + 1))).coeff (oddExp d) =
              wkCoeff g (m + 1) d := fun d hd hmin ↦ by
          let dTail : Fin m → ℕ := fun j ↦ d j.succ
          let S : Multiset ℕ := (Finset.univ : Finset (Fin m)).val.map dTail
          let a : Fin (m + 1) →₀ ℤ := oddExp d - Finsupp.single 0 1
          have hcoeff := congrArg (fun P : LaurentPoly (m + 1) ↦ P.coeff a) htop_deriv
          have hL : (laurentDeriv 0 (topPositivePart D (catalanRecPoly g (m + 1)))).coeff a =
              ((2 * d 0 + 1 : ℕ) : ℚ) *
                (topPositivePart D (catalanRecPoly g (m + 1))).coeff (oddExp d) := by
            rw [coeff_laurentDeriv, show a + Finsupp.single 0 1 = oddExp d by dsimp [a]; abel,
              show ((a 0 + 1 : ℤ) : ℚ) = ((2 * d 0 + 1 : ℕ) : ℚ) by
                simp only [a, Finsupp.sub_apply, oddExp_apply,
                  Finsupp.single_eq_same]; push_cast; ring]
          rw [hL, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, coeff_wkDiagDeriv hgt hd, coeff_wkSplitDeriv (g := g) (m :=
              m)] at hcoeff
          have htarget : ((2 * d 0 + 1 : ℕ) : ℚ) * wkCoeff g (m + 1) d =
              wkPref g m dTail * (((2 * d 0 + 1)‼ : ℚ) * wittenKontsevichPsi g (d 0 ::ₘ S)) := by
            rw [wkCoeff, wkPref, Fin.prod_univ_succ]
            have hpsi : wittenKontsevichPsiFun g d = wittenKontsevichPsi g (d 0 ::ₘ S) := by
              conv_lhs => rw [show d =
                Fin.cons (d 0) dTail by ext i; cases i using Fin.cases <;> rfl]
              rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsiFun_def, map_univ_fin_cons]
            rw [hpsi, ← doubleFactorial_mul_odd (d 0)]; dsimp only [dTail]; ring
          apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : ((2 * d 0 + 1 : ℕ) : ℚ) ≠ 0)
          rw [hcoeff, htarget]
          rcases hd0 : d 0 with _ | _ | d₀'
          · rcases m with _ | r
            · exfalso; have hsum := mem_wkExponentSet.mp hd
              rw [Fin.sum_univ_succ] at hsum; simp at hsum; omega
            · rw [coeff_wkMergeDeriv hgt hd, hd0]
              simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
                zero_add, show 1‼ = 1 from rfl, Nat.cast_one, one_mul]; congr 1
              rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsi_cons_zero (by simp [S]; omega)]
              change (∑ k : Fin (r + 1), if 1 ≤ dTail k then _ else 0) = _
              rw [show S = (Finset.univ : Finset (Fin (r + 1))).val.map dTail from rfl,
                Multiset.map_map]
              change _ = ∑ k : Fin (r + 1),
                if 1 ≤ dTail k then wittenKontsevichPsi g ((S.erase (dTail k)).cons (dTail k - 1))
                else 0
              exact Finset.sum_congr rfl fun k _ ↦ by
                split_ifs
                · rw [div_self (doubleFactorial_odd_ne_zero (dTail k)), one_mul]
                · rfl
          · rw [show (0 + 1 : ℕ) = 1 from rfl] at hd0
            rcases m with _ | r
            · exfalso; have hsum := mem_wkExponentSet.mp hd
              rw [Fin.sum_univ_succ] at hsum; simp at hsum; omega
            · rw [coeff_wkMergeDeriv hgt hd, hd0]
              simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
              congr 1
              rw [PaperLib.AlgebraicGeometry.wittenKontsevichPsi_cons_one (by simp [S]; omega),
                show S.card = r + 1 by simp [S], show (2 * 1 + 1)‼ = 3 from rfl, Nat.cast_ofNat]
              have hsum_dTail : ∑ k : Fin (r + 1), dTail k = 3 * g + (r + 1) - 3 := by
                have := mem_wkExponentSet.mp hd; rw [Fin.sum_univ_succ, hd0] at this
                change 1 + ∑ k : Fin (r + 1), dTail k = 3 * g + (r + 2) - 3 at this; omega
              have hterm1 : ∀ k : Fin (r + 1),
                  (if 1 ≤ 1 + dTail k then
                    (((2 * 1 + 2 * dTail k - 1)‼ : ℚ) / ((2 * dTail k - 1)‼ : ℚ)) *
                      wittenKontsevichPsi g ((S.erase (dTail k)).cons (1 + dTail k - 1))
                  else 0) =
                  ((2 * dTail k + 1 : ℕ) : ℚ) * wittenKontsevichPsi g S := fun k ↦ by
                rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
                  show 1 + dTail k - 1 = dTail k by omega,
                  Multiset.cons_erase (Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩),
                  show 2 * 1 + 2 * dTail k - 1 = 2 * dTail k + 1 by omega,
                  ← doubleFactorial_mul_odd (dTail k),
                  mul_div_cancel_right₀ _ (doubleFactorial_odd_ne_zero (dTail k))]
              rw [Finset.sum_congr rfl fun k _ ↦ hterm1 k, ← Finset.sum_mul, ← mul_assoc]; congr 1
              have hnat : ∑ k : Fin (r + 1), (2 * dTail k + 1) =
                  2 * (∑ k : Fin (r + 1), dTail k) + (r + 1) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_one]
              rw [show (∑ k : Fin (r + 1), ((2 * dTail k + 1 : ℕ) : ℚ)) =
                  ((∑ k : Fin (r + 1), (2 * dTail k + 1) : ℕ) : ℚ) by simp, hnat, hsum_dTail,
                Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 3 * g + (r + 1))]
              push_cast; ring
          · rw [show d₀' + 1 + 1 = d₀' + 2 from rfl] at hd0
            have hS_le : ∀ x ∈ S, d₀' + 2 ≤ x := fun x hx ↦ by
              rcases Multiset.mem_map.mp hx with ⟨j, _, rfl⟩; rw [← hd0]; exact hmin j.succ
            rw [PaperLib.AlgebraicGeometry.mul_wittenKontsevichPsi_cons_of_forall_le g (by omega)
              hS_le]
            have hA_eq :
                (match (motive := ∀ m, LaurentPoly (m + 1)) m with
                  | 0 => 0
                  | r + 1 => wkMergeDeriv g r).coeff a =
                wkPref g m dTail * (S.map fun x ↦
                    (((2 * (d₀' + 2) + 2 * x - 1)‼ : ℚ) / ((2 * x - 1)‼ : ℚ)) *
                      wittenKontsevichPsi g ((S.erase x).cons (d₀' + 2 + x - 1))).sum := by
              cases m with
              | zero => simp [S]
              | succ r =>
                rw [coeff_wkMergeDeriv hgt hd, hd0]; congr 1
                rw [show S = (Finset.univ : Finset (Fin (r + 1))).val.map dTail from rfl,
                  Multiset.map_map]
                exact Finset.sum_congr rfl fun k _ ↦ by
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; rfl
            rw [hA_eq, ← mul_add, ← mul_add]; congr 1
            rw [add_assoc, ← mul_add, ← Finset.sum_add_distrib]
            congr 1; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by ring
        ext e
        by_cases he : ∃ d ∈ wkExponentSet g (m + 1), e = oddExp d
        · rcases he with ⟨d, hd, rfl⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
          let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
          let d' : Fin (m + 1) → ℕ := d ∘ σ
          have hd' : d' ∈ wkExponentSet g (m + 1) := by
            rw [mem_wkExponentSet] at hd ⊢; simpa [d'] using (Equiv.sum_comp σ d).trans hd
          have hmin' : ∀ i : Fin (m + 1), d' 0 ≤ d' i := fun i ↦ by
            simpa [d', σ] using hi₀ (σ i) (Finset.mem_univ _)
          have hL_sym : (topPositivePart D (catalanRecPoly g (m + 1))).coeff (oddExp d) =
              (topPositivePart D (catalanRecPoly g (m + 1))).coeff (oddExp d') := by
            have htop_perm : topPositivePart D (catalanRecPoly g (m + 1)) =
                permVarsLaurent σ (topPositivePart D (catalanRecPoly g (m + 1))) := by
              rw [← topPositivePart_permVarsLaurent, hsym g (m + 1) (by omega) (by omega) σ]
            conv_lhs => rw [htop_perm, ← domCongr_oddExp σ d]
            rw [coeff_permVarsLaurent]
          rw [hL_sym, hmin_eq d' hd' hmin', coeff_wkTopLaurentPoly_oddExp hstab, wkCoeff_comp_equiv]
        · have hL0 : (topPositivePart D (catalanRecPoly g (m + 1))).coeff e = 0 := by
            by_contra hne
            exact he (exists_wkExponent_of_mem_support_topPositivePart hsym hgt
              (Finsupp.mem_support_iff.mpr hne))
          have hR0 : (wkTopLaurentPoly g (m + 1)).coeff e = 0 := by
            by_contra hne
            exact he (mem_support_wkTopLaurentPoly hstab (Finsupp.mem_support_iff.mpr hne))
          rw [hL0, hR0]

end PaperLib.CellGraph
