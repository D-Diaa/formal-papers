module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentRecursion

import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.DilatonAlgebra

/-!
# Multivariate Dilaton Equation and Euler-Characteristic Recursion for `catalanRecPoly`

This module proves the multivariate Dilaton equation for the recursive higher-genus Catalan
Laurent polynomials $F_{g,n} \in \mathbb{Q}[t_0^{\pm 1}, \dots, t_{n-1}^{\pm 1}]$
(`catalanRecPoly`), the evaluation-at-one recursion
$F_{g,n+1}(1, \dots, 1) = (2g - 2 + n)\, F_{g,n}(1, \dots, 1)$, the complete genus-$0$
Harer--Zagier Euler-characteristic evaluation
$F_{0,n}(1, \dots, 1) = (-1)^n \chi(\mathcal{M}_{0,n})$ for $n \ge 3$, and the reduction of the
higher-genus Euler-characteristic evaluation to the one-pointed case $n = 1$, under standard Lean
axioms.

## Main results

* `PaperLib.CellGraph.laurentEvalVar_last_one_catalanRecPoly`: multivariate Dilaton equation at
  $t_{n-1} = 1$.
* `PaperLib.CellGraph.evalLaurentAtOne_catalanRecPoly_succ`: evaluation-at-one recursion.
* `PaperLib.CellGraph.evalLaurentAtOne_catalanRecPoly_zero`,
  `PaperLib.CellGraph.evalLaurentAtOne_catalanRecPoly_of_one`: genus-$0$ Euler-characteristic
  evaluation and higher-genus reduction to $n = 1$.

## References

* J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math.
  **85** (1986), 457–485.
* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339, Theorem 5.1.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315.
-/

public section

open Finset

namespace PaperLib.CellGraph

/-! ### 1. Diagonal and Subset-Embedding Compatibility Helpers -/

private lemma eq_of_qsmul_eq' {n : ℕ} {c : ℚ} (hc : c ≠ 0) {A B : LaurentPoly n}
    (h : c • A = c • B) : A = B := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (fun x : LaurentPoly n ↦ c⁻¹ • x) h

private lemma nat_qsmul_eq_mul' {n : ℕ} (k : ℕ) (x : LaurentPoly n) :
    (k : ℚ) • x = (k : LaurentPoly n) * x := by rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

private lemma qsmul_two_eq' {n : ℕ} (x : LaurentPoly n) : (2 : ℚ) • x = 2 * x :=
  nat_qsmul_eq_mul' 2 x

private lemma qsmul_four_eq' {n : ℕ} (x : LaurentPoly n) : (4 : ℚ) • x = 4 * x :=
  nat_qsmul_eq_mul' 4 x

private lemma qsmul_eight_eq' {n : ℕ} (x : LaurentPoly n) : (8 : ℚ) • x = 8 * x :=
  nat_qsmul_eq_mul' 8 x

private lemma laurentDeriv_pow' {n : ℕ} (i : Fin n) (F : LaurentPoly n) (k : ℕ) :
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

private lemma laurentDeriv_natCast' {n : ℕ} (i : Fin n) (k : ℕ) :
    laurentDeriv i (k : LaurentPoly n) = 0 := by
  rw [show (k : LaurentPoly n) = (k : ℚ) • 1 by rw [nat_qsmul_eq_mul', mul_one], map_smul,
    laurentDeriv_one, smul_zero]

private lemma laurentEvalVar_last_diagFirstTwo {m : ℕ} (A : LaurentPoly (m + 3)) :
    laurentEvalVar (Fin.last (m + 1)) 1 (diagFirstTwo A) =
      diagFirstTwo (laurentEvalVar (Fin.last (m + 2)) 1 A) := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    simp only [diagFirstTwo_single, laurentEvalVar_single, one_zpow, Units.val_one, mul_one]
    congr 1; ext x; cases x using Fin.cases with
    | zero => simp only [Finsupp.comapDomain_apply, Fin.succAbove_last, Fin.castSucc_zero,
        diagMap_mapDomain_zero]; rfl
    | succ k => simp only [Finsupp.comapDomain_apply, Fin.succAbove_last, Fin.castSucc_succ,
        diagMap_mapDomain_succ]

private lemma laurentEvalVar_last_deriv_zero_deriv_one {m : ℕ} (F : LaurentPoly (m + 3)) :
    laurentEvalVar (Fin.last (m + 2)) 1 (laurentDeriv 0 (laurentDeriv 1 F)) =
      laurentDeriv 0 (laurentDeriv 1 (laurentEvalVar (Fin.last (m + 2)) 1 F)) := by
  rw [show (0 : Fin (m + 3)) = (Fin.last (m + 2)).succAbove 0 by simp,
    ← laurentDeriv_laurentEvalVar_succAbove,
    show (1 : Fin (m + 3)) = (Fin.last (m + 2)).succAbove 1 by rw [Fin.succAbove_last]; ext; simp,
    ← laurentDeriv_laurentEvalVar_succAbove]

private lemma diagFirstTwo_laurentInvVar {n : ℕ} (i : Fin (n + 2)) :
    diagFirstTwo (laurentInvVar i) = laurentInvVar (diagMap i) := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, diagFirstTwo_single,
    Finsupp.mapDomain_single]

private lemma diagFirstTwo_laurentInvVar_zero {n : ℕ} :
    diagFirstTwo (laurentInvVar (0 : Fin (n + 2))) = laurentInvVar (0 : Fin (n + 1)) := by
  rw [diagFirstTwo_laurentInvVar, diagMap_zero]

private lemma diagFirstTwo_laurentInvVar_one {n : ℕ} :
    diagFirstTwo (laurentInvVar (1 : Fin (n + 2))) = laurentInvVar (0 : Fin (n + 1)) := by
  rw [diagFirstTwo_laurentInvVar, show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl,
    diagMap_succ]

private lemma diagFirstTwo_laurentInvVar_succ_succ {n : ℕ} (j : Fin n) :
    diagFirstTwo (laurentInvVar j.succ.succ) = laurentInvVar j.succ := by
  rw [diagFirstTwo_laurentInvVar, diagMap_succ]

private lemma laurentEulerDeriv_zero_diagFirstTwo {m : ℕ} (A : LaurentPoly (m + 2)) :
    laurentEulerDeriv 0 (diagFirstTwo A) =
      diagFirstTwo (laurentEulerDeriv 0 A + laurentEulerDeriv 1 A) := by
  have hderiv : laurentDeriv 0 (diagFirstTwo A) =
      diagFirstTwo (laurentDeriv 0 A + laurentDeriv 1 A) := by
    induction A using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
    | single e c =>
      simp only [diagFirstTwo_single, map_add, laurentDeriv_single, diagMap_mapDomain_zero,
        Int.cast_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, diagMap_zero,
        show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ from rfl, diagMap_succ,
        ← AddMonoidAlgebra.single_add]
      congr 1; ring
  rw [laurentEulerDeriv_apply, hderiv, map_add, map_add, laurentEulerDeriv_apply,
    laurentEulerDeriv_apply, map_smul, map_smul, map_mul, map_mul, map_sub, map_sub, map_pow,
    map_pow, diagFirstTwo_laurentVar_zero, diagFirstTwo_laurentInvVar_zero,
    diagFirstTwo_laurentVar_one, diagFirstTwo_laurentInvVar_one, ← smul_add, ← mul_add]

private lemma laurentEulerDeriv_succ_diagFirstTwo {m : ℕ} (j : Fin m) (A : LaurentPoly (m + 2)) :
    laurentEulerDeriv j.succ (diagFirstTwo A) = diagFirstTwo (laurentEulerDeriv j.succ.succ A) := by
  have hderiv : laurentDeriv j.succ (diagFirstTwo A) =
      diagFirstTwo (laurentDeriv j.succ.succ A) := by
    induction A using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single e c =>
      simp only [diagFirstTwo_single, laurentDeriv_single, diagMap_mapDomain_succ,
        Finsupp.mapDomain_sub, Finsupp.mapDomain_single, diagMap_succ]
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, hderiv, map_smul, map_mul, map_sub,
    map_pow, diagFirstTwo_laurentVar_succ_succ, diagFirstTwo_laurentInvVar_succ_succ]

private lemma diagFirstTwo_deriv_dilaton_rhs (c : ℚ) {m : ℕ} (F : LaurentPoly (m + 2)) :
    diagFirstTwo (laurentDeriv 0 (laurentDeriv 1
      ((c - 1) • F - (1 / 2 : ℚ) • ∑ i : Fin (m + 2), laurentEulerDeriv i F))) =
    (c - 1) • diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F)) -
      eulerDerivCoeff m * diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F)) -
      (1 / 2 : ℚ) • ∑ i : Fin (m + 1),
        laurentEulerDeriv i (diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F))) := by
  set D := laurentDeriv 0 (laurentDeriv 1 F)
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  have hE0 : laurentDeriv 0 (laurentDeriv 1 (laurentEulerDeriv 0 F)) =
      (1 / 4 : ℚ) • (3 • laurentVar 0 ^ 2 + laurentInvVar 0 ^ 2) * D +
        laurentEulerDeriv 0 D := by
    rw [laurentDeriv_laurentEulerDeriv_ne h01.symm, laurentDeriv_laurentEulerDeriv_same 0]
  have hE1 : laurentDeriv 0 (laurentDeriv 1 (laurentEulerDeriv 1 F)) =
      (1 / 4 : ℚ) • (3 • laurentVar 1 ^ 2 + laurentInvVar 1 ^ 2) * D +
        laurentEulerDeriv 1 D := by
    have hd0c : laurentDeriv (0 : Fin (m + 2))
        ((1 / 4 : ℚ) • (3 • laurentVar 1 ^ 2 + laurentInvVar 1 ^ 2)) = 0 := by
      rw [map_smul, map_add, map_nsmul, laurentDeriv_pow', laurentDeriv_pow',
        laurentDeriv_laurentVar, laurentDeriv_laurentInvVar,
        ite_eq_right_iff.mpr fun h ↦ absurd h h01, ite_eq_right_iff.mpr fun h ↦ absurd h h01]
      simp
    rw [laurentDeriv_laurentEulerDeriv_same 1, map_add, laurentDeriv_mul, hd0c, zero_mul, zero_add,
      laurentDeriv_laurentEulerDeriv_ne h01]
  have hEs : ∀ j : Fin m, laurentDeriv 0 (laurentDeriv 1 (laurentEulerDeriv j.succ.succ F)) =
      laurentEulerDeriv j.succ.succ D := fun j ↦ by
    have h1j : (1 : Fin (m + 2)) ≠ j.succ.succ := fun h ↦
      Fin.succ_ne_zero j (Fin.succ_injective _ h.symm)
    rw [laurentDeriv_laurentEulerDeriv_ne h1j,
      laurentDeriv_laurentEulerDeriv_ne (Fin.succ_ne_zero _).symm]
  have hdE0 : diagFirstTwo ((1 / 4 : ℚ) • (3 • laurentVar (0 : Fin (m + 2)) ^ 2 +
      laurentInvVar 0 ^ 2)) = eulerDerivCoeff m := by
    rw [eulerDerivCoeff_eq, map_smul, map_add, map_nsmul, map_pow, map_pow,
      diagFirstTwo_laurentVar_zero, diagFirstTwo_laurentInvVar_zero]
  have hdE1 : diagFirstTwo ((1 / 4 : ℚ) • (3 • laurentVar (1 : Fin (m + 2)) ^ 2 +
      laurentInvVar 1 ^ 2)) = eulerDerivCoeff m := by
    rw [eulerDerivCoeff_eq, map_smul, map_add, map_nsmul, map_pow, map_pow,
      diagFirstTwo_laurentVar_one, diagFirstTwo_laurentInvVar_one]
  rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    map_sum, map_sum, map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [show (0 : Fin (m + 1)).succ = 1 from rfl, hE0, hE1, map_add, map_mul, hdE0, hdE1]
  have htail : ∑ j : Fin m, diagFirstTwo
        (laurentDeriv 0 (laurentDeriv 1 (laurentEulerDeriv j.succ.succ F))) =
      ∑ j : Fin m, laurentEulerDeriv j.succ (diagFirstTwo D) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hEs j, laurentEulerDeriv_succ_diagFirstTwo]
  rw [htail, Fin.sum_univ_succ, laurentEulerDeriv_zero_diagFirstTwo, map_add]
  simp only [smul_add]; module

private lemma subsetEmbed_laurentInvVar_zero {n : ℕ} (I : Finset (Fin n)) :
    subsetEmbed I (laurentInvVar 0) = laurentInvVar 0 := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, subsetEmbed_single,
    Finsupp.mapDomain_single,
    subsetEmbedMap_zero]

private lemma subsetEmbed_laurentInvVar_succ {n : ℕ} (I : Finset (Fin n)) (j : Fin I.card) :
    subsetEmbed I (laurentInvVar j.succ) = laurentInvVar (I.orderEmbOfFin rfl j).succ := by
  rw [laurentInvVar_eq_single, laurentInvVar_eq_single, subsetEmbed_single,
    Finsupp.mapDomain_single,
    subsetEmbedMap_succ]

private lemma laurentEulerDeriv_zero_subsetEmbed {n : ℕ} (I : Finset (Fin n))
    (A : LaurentPoly (I.card + 1)) :
    laurentEulerDeriv 0 (subsetEmbed I A) = subsetEmbed I (laurentEulerDeriv 0 A) := by
  have hd : laurentDeriv 0 (subsetEmbed I A) = subsetEmbed I (laurentDeriv 0 A) := by
    simpa [subsetEmbedMap_zero] using laurentDeriv_mapDomain_apply (subsetEmbed I)
      (subsetEmbedMap I) (subsetEmbedMap_injective I) (subsetEmbed_single I) 0 A
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, map_smul, map_mul, map_sub, map_pow,
    subsetEmbed_laurentVar_zero, subsetEmbed_laurentInvVar_zero, hd]

private lemma laurentEulerDeriv_succ_subsetEmbed_mem {n : ℕ} (I : Finset (Fin n))
    (a : Fin I.card) (A : LaurentPoly (I.card + 1)) :
    laurentEulerDeriv (I.orderEmbOfFin rfl a).succ (subsetEmbed I A) =
      subsetEmbed I (laurentEulerDeriv a.succ A) := by
  have hd : laurentDeriv (I.orderEmbOfFin rfl a).succ (subsetEmbed I A) =
      subsetEmbed I (laurentDeriv a.succ A) := by
    simpa [subsetEmbedMap_succ] using laurentDeriv_mapDomain_apply (subsetEmbed I)
      (subsetEmbedMap I) (subsetEmbedMap_injective I) (subsetEmbed_single I) a.succ A
  rw [laurentEulerDeriv_apply, laurentEulerDeriv_apply, map_smul, map_mul, map_sub, map_pow,
    subsetEmbed_laurentVar_succ, subsetEmbed_laurentInvVar_succ, hd]

private lemma laurentEulerDeriv_succ_subsetEmbed_notMem {n : ℕ} (I : Finset (Fin n)) {k : Fin n}
    (hk : k ∉ I) (A : LaurentPoly (I.card + 1)) :
    laurentEulerDeriv k.succ (subsetEmbed I A) = 0 := by
  rw [laurentEulerDeriv_apply,
    laurentDeriv_mapDomain_notMem (subsetEmbed I) (subsetEmbedMap I) (subsetEmbed_single I)
      (by rintro ⟨u, hu⟩; cases u using Fin.cases with
        | zero => exact Fin.succ_ne_zero k (by simpa using hu.symm)
        | succ a =>
          rw [subsetEmbedMap_succ] at hu
          exact hk (Fin.succ_injective _ hu ▸ Finset.orderEmbOfFin_mem I rfl a)),
    mul_zero, smul_zero]

private lemma sum_laurentEulerDeriv_succ_subsetEmbed {n : ℕ} (I : Finset (Fin n))
    (A : LaurentPoly (I.card + 1)) :
    ∑ k : Fin n, laurentEulerDeriv k.succ (subsetEmbed I A) =
      subsetEmbed I (∑ a : Fin I.card, laurentEulerDeriv a.succ A) := by
  rw [map_sum, ← Finset.sum_subset (Finset.subset_univ I)
    (fun _ _ hk ↦ laurentEulerDeriv_succ_subsetEmbed_notMem I hk A)]; symm
  exact Finset.sum_bij (fun a _ ↦ I.orderEmbOfFin rfl a)
    (fun a _ ↦ Finset.orderEmbOfFin_mem I rfl a) (fun _ _ _ _ h ↦ (I.orderEmbOfFin rfl).injective h)
    (fun k hk ↦ by
      have hk' : k ∈ Set.range (I.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨a, ha⟩ := hk'; exact ⟨a, Finset.mem_univ a, ha⟩)
    (fun a _ ↦ (laurentEulerDeriv_succ_subsetEmbed_mem I a A).symm)

private lemma subsetEmbed_mul_dilaton_rhs (c₁ c₂ : ℚ) {m : ℕ} (J : Finset (Fin m))
    (A : LaurentPoly (J.card + 1)) (B : LaurentPoly (Jᶜ.card + 1)) :
    subsetEmbed J (dilatonDerivOp c₁ A) * subsetEmbed Jᶜ B +
      subsetEmbed J A * subsetEmbed Jᶜ (dilatonDerivOp c₂ B) =
    (c₁ + c₂) • (subsetEmbed J A * subsetEmbed Jᶜ B) -
      eulerDerivCoeff m * (subsetEmbed J A * subsetEmbed Jᶜ B) -
      (1 / 2 : ℚ) • ∑ i : Fin (m + 1),
        laurentEulerDeriv i (subsetEmbed J A * subsetEmbed Jᶜ B) := by
  have hec : ∀ I : Finset (Fin m), subsetEmbed I (eulerDerivCoeff I.card) = eulerDerivCoeff m :=
    fun I ↦ by
      rw [eulerDerivCoeff_eq, eulerDerivCoeff_eq, map_smul, map_add, map_nsmul, map_pow, map_pow,
        subsetEmbed_laurentVar_zero, subsetEmbed_laurentInvVar_zero]
  have hsucc : ∑ k : Fin m, laurentEulerDeriv k.succ (subsetEmbed J A * subsetEmbed Jᶜ B) =
      subsetEmbed J (∑ a : Fin J.card, laurentEulerDeriv a.succ A) * subsetEmbed Jᶜ B +
      subsetEmbed J A * subsetEmbed Jᶜ (∑ b : Fin Jᶜ.card, laurentEulerDeriv b.succ B) := by
    simp only [laurentEulerDeriv_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_laurentEulerDeriv_succ_subsetEmbed, sum_laurentEulerDeriv_succ_subsetEmbed]
  rw [dilatonDerivOp_apply, dilatonDerivOp_apply]
  simp only [map_sub, map_smul, map_add, map_mul, hec, Fin.sum_univ_succ,
    ← laurentEulerDeriv_zero_subsetEmbed, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, smul_add]
  rw [laurentEulerDeriv_mul, hsucc, mul_assoc (eulerDerivCoeff m),
    mul_left_comm (subsetEmbed J A) (eulerDerivCoeff m)]
  simp only [smul_add, add_smul]; module

private noncomputable def castPoly {a b : ℕ} (h : a = b) : LaurentPoly a ≃ₐ[ℚ] LaurentPoly b :=
  AddMonoidAlgebra.domCongr ℚ ℚ (Finsupp.domCongr (finCongr h))

private lemma castPoly_single {a b : ℕ} (h : a = b) (e : Fin a →₀ ℤ) (c : ℚ) :
    castPoly h (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Finsupp.mapDomain (finCongr h) e) c := by
  simp [castPoly, Finsupp.equivMapDomain_eq_mapDomain]

private lemma castPoly_family {a b : ℕ} (h : a = b) (f : ∀ k, LaurentPoly (k + 1)) :
    castPoly (congrArg (· + 1) h) (f a) = f b := by
  subst h; induction f a using AddMonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx hy => rw [map_add, hx, hy]
  | single _ _ => rw [castPoly_single]; congr 1; ext x; simp

private lemma orderEmbOfFin_cast {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ}
    (h : s.card = k) (a : Fin k) :
    s.orderEmbOfFin rfl (finCongr h.symm a) = s.orderEmbOfFin h a := by subst h; rfl

private lemma orderEmbOfFin_map_castSucc {m : ℕ} (J : Finset (Fin m))
    (h : (J.map Fin.castSuccEmb).card = J.card) (a : Fin J.card) :
    (J.map Fin.castSuccEmb).orderEmbOfFin h a = (J.orderEmbOfFin rfl a).castSucc :=
  (congrFun (Finset.orderEmbOfFin_unique h
    (fun i ↦ Finset.mem_map.mpr ⟨J.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem J rfl i, rfl⟩)
    (fun _ _ hi ↦ Fin.castSucc_lt_castSucc_iff.mpr ((J.orderEmbOfFin rfl).strictMono hi))) a).symm

private lemma orderEmbOfFin_insert_last {m : ℕ} (J : Finset (Fin m))
    (h : (insert (Fin.last m) (J.map Fin.castSuccEmb)).card = J.card + 1) :
    (∀ a : Fin J.card,
      (insert (Fin.last m) (J.map Fin.castSuccEmb)).orderEmbOfFin h a.castSucc =
        (J.orderEmbOfFin rfl a).castSucc) ∧
    (insert (Fin.last m) (J.map Fin.castSuccEmb)).orderEmbOfFin h (Fin.last J.card) =
      Fin.last m := by
  let f : Fin (J.card + 1) → Fin (m + 1) :=
    Fin.lastCases (Fin.last m) (fun a ↦ (J.orderEmbOfFin rfl a).castSucc)
  have hf : StrictMono f := by
    intro x y hxy
    cases y using Fin.lastCases with
    | last => cases x using Fin.lastCases with
      | last => exact absurd hxy (lt_irrefl _)
      | cast a => simp [f]
    | cast b => cases x using Fin.lastCases with
      | last => exact absurd hxy (not_lt_of_ge (Fin.le_last _))
      | cast a =>
        simpa [f] using Fin.castSucc_lt_castSucc_iff.mpr
          ((J.orderEmbOfFin rfl).strictMono (Fin.castSucc_lt_castSucc_iff.mp hxy))
  have hmem : ∀ x, f x ∈ insert (Fin.last m) (J.map Fin.castSuccEmb) := fun x ↦ by
    cases x using Fin.lastCases with
    | last => simp [f]
    | cast a =>
      simp only [f, Fin.lastCases_castSucc, Finset.mem_insert, Finset.mem_map]
      exact Or.inr ⟨J.orderEmbOfFin rfl a, Finset.orderEmbOfFin_mem J rfl a, rfl⟩
  have heq := Finset.orderEmbOfFin_unique h hmem hf
  exact ⟨fun a ↦ by simpa [f] using (congrFun heq a.castSucc).symm,
    by simpa [f] using (congrFun heq (Fin.last J.card)).symm⟩

private lemma subsetEmbed_map_castSucc_eval_last {m : ℕ} (J : Finset (Fin m))
    (f : ∀ k, LaurentPoly (k + 1)) :
    laurentEvalVar (Fin.last (m + 1)) 1
      (subsetEmbed (J.map Fin.castSuccEmb) (f (J.map Fin.castSuccEmb).card)) =
      subsetEmbed J (f J.card) := by
  set I := J.map Fin.castSuccEmb; have hc : I.card = J.card := Finset.card_map _
  rw [← castPoly_family hc.symm f]
  refine laurentEvalVar_last_mapDomain_cast
    ((subsetEmbed I).comp (castPoly (congrArg (· + 1) hc.symm)).toAlgHom) (subsetEmbed J)
    (subsetEmbedMap I ∘ finCongr (congrArg (· + 1) hc.symm)) (subsetEmbedMap J)
    (fun e c ↦ by
      change subsetEmbed I (castPoly (congrArg (· + 1) hc.symm) (AddMonoidAlgebra.single e c)) = _
      rw [castPoly_single, subsetEmbed_single, ← Finsupp.mapDomain_comp])
    (subsetEmbed_single J) (fun u ↦ by
      cases u using Fin.cases with
      | zero => simp [subsetEmbedMap_zero]
      | succ a =>
        rw [Function.comp_apply, show finCongr (congrArg (· + 1) hc.symm) a.succ =
          (finCongr hc.symm a).succ from rfl, subsetEmbedMap_succ, subsetEmbedMap_succ,
          orderEmbOfFin_cast I hc a]
        exact congrArg Fin.succ (orderEmbOfFin_map_castSucc J hc a)) (f J.card)

private lemma subsetEmbed_insert_last_eval_last {m : ℕ} (J : Finset (Fin m))
    (f : ∀ k, LaurentPoly (k + 1)) :
    laurentEvalVar (Fin.last (m + 1)) 1
      (subsetEmbed (insert (Fin.last m) (J.map Fin.castSuccEmb))
        (f (insert (Fin.last m) (J.map Fin.castSuccEmb)).card)) =
      subsetEmbed J (laurentEvalVar (Fin.last (J.card + 1)) 1 (f (J.card + 1))) := by
  have hnot : Fin.last m ∉ J.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun x _ hx ↦ Fin.castSucc_ne_last x hx
  set I := insert (Fin.last m) (J.map Fin.castSuccEmb)
  have hc : I.card = J.card + 1 := by rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
  have hord := orderEmbOfFin_insert_last J hc
  rw [← castPoly_family hc.symm f]
  refine laurentEvalVar_last_mapDomain_last
    ((subsetEmbed I).comp (castPoly (congrArg (· + 1) hc.symm)).toAlgHom) (subsetEmbed J)
    (subsetEmbedMap I ∘ finCongr (congrArg (· + 1) hc.symm)) (subsetEmbedMap J)
    (fun e c ↦ by
      change subsetEmbed I (castPoly (congrArg (· + 1) hc.symm) (AddMonoidAlgebra.single e c)) = _
      rw [castPoly_single, subsetEmbed_single, ← Finsupp.mapDomain_comp])
    (subsetEmbed_single J)
    ((subsetEmbedMap_injective I).comp (finCongr _).injective) (subsetEmbedMap_injective J)
    (fun u ↦ by
      cases u using Fin.cases with
      | zero => simp [subsetEmbedMap_zero]
      | succ a =>
        rw [Function.comp_apply, show finCongr (congrArg (· + 1) hc.symm) a.succ.castSucc =
          (finCongr hc.symm a.castSucc).succ by ext; simp, subsetEmbedMap_succ,
          subsetEmbedMap_succ, orderEmbOfFin_cast I hc a.castSucc, hord.1 a, Fin.succ_castSucc])
    (by
      rw [Function.comp_apply, show finCongr (congrArg (· + 1) hc.symm) (Fin.last (J.card + 1)) =
        (finCongr hc.symm (Fin.last J.card)).succ by ext; simp [hc], subsetEmbedMap_succ,
        orderEmbOfFin_cast I hc (Fin.last J.card)]
      exact (congrArg Fin.succ hord.2).trans (Fin.succ_last m)) (f (J.card + 1))

private lemma subsetEmbed_compl_singleton {r : ℕ} (j : Fin (r + 1))
    (f : ∀ k, LaurentPoly (k + 1)) :
    subsetEmbed ({j}ᶜ : Finset (Fin (r + 1))) (f ({j}ᶜ : Finset (Fin (r + 1))).card) =
      insertZeroVar j.succ (f r) := by
  set I : Finset (Fin (r + 1)) := {j}ᶜ
  have hc : I.card = r := by rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
  have hord : ∀ a : Fin r, I.orderEmbOfFin hc a = j.succAbove a := fun a ↦
    (congrFun (Finset.orderEmbOfFin_unique hc (fun i ↦ by simp [I, Fin.succAbove_ne])
      (Fin.strictMono_succAbove j)) a).symm
  rw [← castPoly_family hc.symm f]; generalize f r = A
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | single e c =>
    rw [castPoly_single, subsetEmbed_single, insertZeroVar_single, ← Finsupp.mapDomain_comp]
    congr 2; funext u; cases u using Fin.cases with
    | zero => simp [subsetEmbedMap_zero]
    | succ a =>
      rw [Function.comp_apply, show finCongr (congrArg (· + 1) hc.symm) a.succ =
        (finCongr hc.symm a).succ from rfl, subsetEmbedMap_succ, orderEmbOfFin_cast I hc a]
      exact (congrArg Fin.succ (hord a)).trans (Fin.succ_succAbove_succ j a).symm

/-! ### 2. Base-Case Witness Identities (`laurentWitness11` and `laurentWitness03`) -/

private lemma laurentEvalVar_last_deriv_witness03 :
    laurentEvalVar (Fin.last 2) 1 (laurentDeriv 0 (catalanRecPoly 0 3)) =
      (-1 / 8 : ℚ) • ((laurentVar 1 + 1) - laurentInvVar 0 ^ 2 * (laurentInvVar 1 + 1)) := by
  rw [catalanRecPoly_zero_three, laurentWitness03_eq]
  simp only [map_add, map_smul, laurentDeriv_mul, laurentDeriv_laurentVar,
    laurentDeriv_laurentInvVar, laurentDeriv_one]; norm_num only
  simp only [↓reduceIte, Fin.zero_ne_one, add_zero, one_mul, mul_zero,
    show (0 : Fin 3) ≠ 2 by decide, map_mul, map_neg, map_pow, map_add, map_zero, map_one]
  rw [show (0 : Fin 3) = (Fin.last 2).succAbove 0 by simp,
    show (1 : Fin 3) = (Fin.last 2).succAbove 1 by decide, show (2 : Fin 3) = Fin.last 2 from rfl]
  simp only [laurentEvalVar_laurentVar_succAbove, laurentEvalVar_laurentInvVar_succAbove,
    laurentEvalVar_laurentVar_self, laurentEvalVar_laurentInvVar_self, Units.val_one, inv_one,
    map_one, show (1 : LaurentPoly 2) + 1 = (2 : ℚ) • 1 by rw [qsmul_two_eq']; norm_num,
    mul_smul_comm, smul_smul, mul_one, neg_mul]
  norm_num only; rw [← smul_add, sub_eq_add_neg]

private lemma subsetEmbed_singleton_eval_last_witness03 {m : ℕ} (j : Fin m) :
    subsetEmbed ({j} : Finset (Fin m))
      (laurentEvalVar (Fin.last (({j} : Finset (Fin m)).card + 1)) 1
        (laurentDeriv 0 (catalanRecPoly 0 (({j} : Finset (Fin m)).card + 2)))) =
      (-1 / 8 : ℚ) • ((laurentVar j.succ + 1) -
        laurentInvVar 0 ^ 2 * (laurentInvVar j.succ + 1)) := by
  set I : Finset (Fin m) := {j}; have hc : I.card = 1 := Finset.card_singleton j
  rw [← castPoly_family hc.symm (fun k ↦
      laurentEvalVar (Fin.last (k + 1)) 1 (laurentDeriv 0 (catalanRecPoly 0 (k + 2)))),
    laurentEvalVar_last_deriv_witness03]
  have hmap : ∀ u : Fin 2, subsetEmbed I (castPoly (congrArg (· + 1) hc.symm) (laurentVar u)) =
      laurentVar (subsetEmbedMap I (finCongr (congrArg (· + 1) hc.symm) u)) := fun _ ↦ by
    rw [laurentVar_eq_single, castPoly_single, subsetEmbed_single, laurentVar_eq_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  have hmapi : ∀ u : Fin 2, subsetEmbed I (castPoly (congrArg (· + 1) hc.symm) (laurentInvVar u)) =
      laurentInvVar (subsetEmbedMap I (finCongr (congrArg (· + 1) hc.symm) u)) := fun _ ↦ by
    rw [laurentInvVar_eq_single, castPoly_single, subsetEmbed_single, laurentInvVar_eq_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  simp only [map_smul, map_sub, map_add, map_mul, map_pow, map_one, hmap, hmapi]
  rw [show subsetEmbedMap I (finCongr (congrArg (· + 1) hc.symm) 0) = 0 by
      simp [subsetEmbedMap_zero],
    show subsetEmbedMap I (finCongr (congrArg (· + 1) hc.symm) 1) = j.succ by
      rw [show finCongr (congrArg (· + 1) hc.symm) (1 : Fin 2) = (finCongr hc.symm 0).succ by
        ext; simp, subsetEmbedMap_succ, Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem I rfl _)]]

private lemma witness11_calc_id {R : Type*} [CommRing R] {t ti : R} (ht : t * ti = 1) :
    let P11 := t ^ 2 - 3 + 3 * ti ^ 2 - ti ^ 4
    let L := t ^ 2 - 2 + ti ^ 2; let Qp := t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2
    let T4 := 1 + ti ^ 4; let Ec := 3 * t ^ 2 + ti ^ 2
    let Et := t ^ 3 - ti; let D11 := t - 3 * ti ^ 3 + 2 * ti ^ 5
    L * P11 + 4 * (Qp * T4) = -(8 * P11) - (-(Ec * P11) + -(2 * (Et * D11))) := by
  intro P11 L Qp T4 Ec Et D11
  apply ((isUnit_iff_exists_inv.mpr ⟨ti, ht⟩).pow 6).mul_left_cancel
  have hpow : ∀ k : ℕ, t ^ k * ti ^ k = 1 := fun k ↦ by rw [← mul_pow, ht, one_pow]
  have hL : t ^ 2 * L = t ^ 4 - 2 * t ^ 2 + 1 := by dsimp [L]; linear_combination hpow 2
  have hP11 : t ^ 4 * P11 = t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1 := by
    dsimp [P11]; linear_combination 3 * t ^ 2 * hpow 2 - hpow 4
  have hQp : t ^ 2 * Qp = t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1 := by
    dsimp [Qp]; linear_combination -hpow 2
  have hT4 : t ^ 4 * T4 = t ^ 4 + 1 := by dsimp [T4]; linear_combination hpow 4
  have hEc : t ^ 2 * Ec = 3 * t ^ 4 + 1 := by dsimp [Ec]; linear_combination hpow 2
  have hEt : t * Et = t ^ 4 - 1 := by dsimp [Et]; linear_combination -ht
  have hD11 : t ^ 5 * D11 = t ^ 6 - 3 * t ^ 2 + 2 := by
    dsimp [D11]; linear_combination -3 * t ^ 2 * hpow 3 + 2 * hpow 5
  calc t ^ 6 * (L * P11 + 4 * (Qp * T4))
      = (t ^ 2 * L) * (t ^ 4 * P11) + 4 * (t ^ 2 * Qp) * (t ^ 4 * T4) := by ring
    _ = -8 * t ^ 2 * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) -
          (-(3 * t ^ 4 + 1) * (t ^ 6 - 3 * t ^ 4 + 3 * t ^ 2 - 1) +
            -(2 * (t ^ 4 - 1) * (t ^ 6 - 3 * t ^ 2 + 2))) := by rw [hL, hP11, hQp, hT4]; ring
    _ = -8 * t ^ 2 * (t ^ 4 * P11) -
          (-(t ^ 2 * Ec) * (t ^ 4 * P11) + -(2 * (t * Et) * (t ^ 5 * D11))) := by
        rw [hP11, hEc, hEt, hD11]
    _ = t ^ 6 * (-(8 * P11) - (-(Ec * P11) + -(2 * (Et * D11)))) := by ring

private lemma witness11_dilaton_deriv_id :
    (-1 / 8 : ℚ) • ((laurentVar (0 : Fin 1) ^ 2 - 2 + laurentInvVar 0 ^ 2) *
        laurentDeriv 0 laurentWitness11) +
      quadPrefactor 0 * diagFirstTwo
        (laurentEvalVar (Fin.last 2) 1 (laurentDeriv 0 (laurentDeriv 1 laurentWitness03))) =
    dilatonDerivOp 1 (laurentDeriv 0 laurentWitness11) := by
  set t := laurentVar (0 : Fin 1); set ti := laurentInvVar (0 : Fin 1)
  have ht : t * ti = 1 := laurentVar_mul_laurentInvVar 0
  have hd01 : laurentEvalVar (Fin.last 2) 1 (laurentDeriv 0 (laurentDeriv 1 laurentWitness03)) =
      (-1 / 8 : ℚ) • (1 + laurentInvVar 0 ^ 2 * laurentInvVar 1 ^ 2) := by
    have h1 : (1 : Fin 3) = (Fin.last 2).succAbove 1 := by decide
    rw [laurentDeriv_comm, h1, ← laurentDeriv_laurentEvalVar_succAbove (Fin.last 2) 1 1]
    have hev := laurentEvalVar_last_deriv_witness03
    rw [catalanRecPoly_zero_three] at hev
    rw [hev, map_smul, map_sub, map_add, laurentDeriv_laurentVar_same, laurentDeriv_one, add_zero,
      laurentDeriv_mul, laurentDeriv_pow', laurentDeriv_laurentInvVar,
      ite_eq_right_iff.mpr fun h ↦ absurd h Fin.zero_ne_one.symm, mul_zero, smul_zero, zero_mul,
      zero_add, map_add, laurentDeriv_laurentInvVar_same, laurentDeriv_one, add_zero, mul_neg,
      sub_neg_eq_add]
  have hdiag : diagFirstTwo (laurentEvalVar (Fin.last 2) 1
      (laurentDeriv 0 (laurentDeriv 1 laurentWitness03))) = (-1 / 8 : ℚ) • (1 + ti ^ 4) := by
    rw [hd01, map_smul, map_add, map_one, map_mul, map_pow, map_pow,
      diagFirstTwo_laurentInvVar_zero, diagFirstTwo_laurentInvVar_one, ← pow_add]
  have hd11 : laurentDeriv 0 laurentWitness11 =
      (-1 / 128 : ℚ) • (t ^ 2 - 3 + 3 * ti ^ 2 - ti ^ 4) := by
    rw [laurentWitness11_eq, map_add, map_smul, map_smul, laurentDeriv_pow', laurentDeriv_pow',
      map_add, map_add, laurentDeriv_laurentVar_same, laurentDeriv_laurentInvVar_same,
      show (2 : LaurentPoly 1) = ((2 : ℕ) : LaurentPoly 1) from rfl, laurentDeriv_natCast']
    simp only [Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      pow_one, add_zero, smul_smul]; norm_num only
    apply eq_of_qsmul_eq' (show (128 : ℚ) ≠ 0 by norm_num)
    simp only [smul_add, smul_smul]; norm_num only
    simp only [one_smul, neg_smul, qsmul_four_eq']
    have hgen : ∀ {R : Type} [CommRing R] {x xi : R}, x * xi = 1 →
        -((x + xi + 2) ^ 2 * (1 + -xi ^ 2)) + 4 * ((x + xi + 2) * (1 + -xi ^ 2)) =
          -(x ^ 2 - 3 + 3 * xi ^ 2 - xi ^ 4) := fun {R} _ {x xi} hx ↦ by
      apply ((isUnit_iff_exists_inv.mpr ⟨xi, hx⟩).pow 4).mul_left_cancel
      have hx2 : x ^ 2 * xi ^ 2 = 1 := by rw [← mul_pow, hx, one_pow]
      have hx4 : x ^ 4 * xi ^ 4 = 1 := by rw [← mul_pow, hx, one_pow]
      have hs : x * (x + xi + 2) = x ^ 2 + 2 * x + 1 := by linear_combination hx
      have hd : x ^ 2 * (1 + -xi ^ 2) = x ^ 2 - 1 := by linear_combination -hx2
      have hr : x ^ 4 * (x ^ 2 - 3 + 3 * xi ^ 2 - xi ^ 4) = x ^ 6 - 3 * x ^ 4 + 3 * x ^ 2 - 1 := by
        linear_combination 3 * x ^ 2 * hx2 - hx4
      calc x ^ 4 * (-((x + xi + 2) ^ 2 * (1 + -xi ^ 2)) + 4 * ((x + xi + 2) * (1 + -xi ^ 2)))
          = -((x * (x + xi + 2)) ^ 2 * (x ^ 2 * (1 + -xi ^ 2))) +
              4 * x * (x * (x + xi + 2)) * (x ^ 2 * (1 + -xi ^ 2)) := by ring
        _ = -(x ^ 6 - 3 * x ^ 4 + 3 * x ^ 2 - 1) := by rw [hs, hd]; ring
        _ = x ^ 4 * -(x ^ 2 - 3 + 3 * xi ^ 2 - xi ^ 4) := by rw [← hr]; ring
    exact hgen ht
  have hE11 : laurentEulerDeriv 0 (laurentDeriv 0 laurentWitness11) =
      (-1 / 256 : ℚ) • ((t ^ 3 - ti) * (t - 3 * ti ^ 3 + 2 * ti ^ 5)) := by
    rw [hd11, laurentEulerDeriv_apply, map_smul, map_sub, map_add, map_sub, laurentDeriv_pow',
      show (3 : LaurentPoly 1) = ((3 : ℕ) : LaurentPoly 1) from rfl, laurentDeriv_natCast',
      laurentDeriv_mul, laurentDeriv_natCast', zero_mul, zero_add, laurentDeriv_pow',
      laurentDeriv_pow', laurentDeriv_laurentVar_same, laurentDeriv_laurentInvVar_same]
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl,
      pow_one, mul_one, sub_zero, mul_neg, mul_smul_comm, smul_smul]
    rw [show (1 / 4 : ℚ) * (-1 / 128 : ℚ) = (-1 / 256 : ℚ) * (1 / 2 : ℚ) by norm_num, mul_smul]
    congr 1; apply eq_of_qsmul_eq' (show (2 : ℚ) ≠ 0 by norm_num)
    simp only [smul_smul]; norm_num only; simp only [one_smul, qsmul_two_eq', qsmul_four_eq']
    exact (fun {R : Type} [CommRing R] (x xi : R) ↦ (by ring :
      (x ^ 3 - xi) * (2 * x + 2 * -(3 * (xi * xi ^ 2)) - 4 * -(xi ^ 3 * xi ^ 2)) =
        2 * ((x ^ 3 - xi) * (x - 3 * xi ^ 3 + 2 * xi ^ 5)))) t ti
  rw [hdiag, dilatonDerivOp_apply, Fin.sum_univ_one, hE11, hd11, quadPrefactor_eq,
    eulerDerivCoeff_eq]
  set P11 := t ^ 2 - 3 + 3 * ti ^ 2 - ti ^ 4; set L := t ^ 2 - 2 + ti ^ 2
  set Qp := t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2; set T4 := 1 + ti ^ 4
  set Ec := 3 * t ^ 2 + ti ^ 2; set Et := t ^ 3 - ti; set D11 := t - 3 * ti ^ 3 + 2 * ti ^ 5
  rw [show (t ^ 4 - 3 • t ^ 2 + 3 - ti ^ 2 : LaurentPoly 1) = Qp by
      dsimp [Qp]; rw [nsmul_eq_mul, Nat.cast_ofNat],
    show (3 • t ^ 2 + ti ^ 2 : LaurentPoly 1) = Ec by
      dsimp [Ec]; rw [nsmul_eq_mul, Nat.cast_ofNat]]
  apply eq_of_qsmul_eq' (show (1024 : ℚ) ≠ 0 by norm_num)
  simp only [smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul]; norm_num only
  simp only [one_smul, neg_smul, qsmul_two_eq', qsmul_four_eq', qsmul_eight_eq']
  exact witness11_calc_id ht

private lemma merge_witness03_calc_id {R : Type*} [CommRing R] {t ti s si : R} (u ui : R)
    (ht : t * ti = 1) (hs : s * si = 1) :
    ((t ^ 2 - 2 + ti ^ 2) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) * (u + 1 - ti ^ 2 * (ui + 1)) -
      s * (s ^ 4 - 3 * s ^ 2 + 3 - si ^ 2) * (u + 1 - si ^ 2 * (ui + 1))) -
    (t ^ 2 - s ^ 2) *
      (((t ^ 2 - 2 + ti ^ 2) + s * (t ^ 2 + s ^ 2 - 3 + ti ^ 2 * si ^ 2)) * (u + 1) -
        (ti ^ 2 * (t ^ 2 - 2 + ti ^ 2) +
          s * (1 - 3 * ti ^ 2 * si ^ 2 + ti ^ 4 * si ^ 2 + ti ^ 2 * si ^ 4)) * (ui + 1)) = 0 := by
  have hut : IsUnit t := isUnit_iff_exists_inv.mpr ⟨ti, ht⟩
  have hus : IsUnit s := isUnit_iff_exists_inv.mpr ⟨si, hs⟩
  apply ((hut.pow 4).mul (hus.pow 4)).mul_left_cancel
  rw [mul_zero]
  have ht2 : t ^ 2 * ti ^ 2 = 1 := by rw [← mul_pow, ht, one_pow]
  have ht4 : t ^ 4 * ti ^ 4 = 1 := by rw [← mul_pow, ht, one_pow]
  have hs2 : s ^ 2 * si ^ 2 = 1 := by rw [← mul_pow, hs, one_pow]
  have hs4 : s ^ 4 * si ^ 4 = 1 := by rw [← mul_pow, hs, one_pow]
  have h1 : t ^ 2 * (t ^ 2 - 2 + ti ^ 2) = t ^ 4 - 2 * t ^ 2 + 1 := by linear_combination ht2
  have h2 : s ^ 2 * (s ^ 4 - 3 * s ^ 2 + 3 - si ^ 2) = s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1 := by
    linear_combination -hs2
  have h3 : t ^ 2 * (u + 1 - ti ^ 2 * (ui + 1)) = t ^ 2 * (u + 1) - (ui + 1) := by
    linear_combination -(ui + 1) * ht2
  have h4 : s ^ 2 * (u + 1 - si ^ 2 * (ui + 1)) = s ^ 2 * (u + 1) - (ui + 1) := by
    linear_combination -(ui + 1) * hs2
  have h22 : t ^ 2 * ti ^ 2 * (s ^ 2 * si ^ 2) = 1 := by rw [ht2, hs2, mul_one]
  have h42 : t ^ 4 * ti ^ 4 * (s ^ 2 * si ^ 2) = 1 := by rw [ht4, hs2, mul_one]
  have h24 : t ^ 2 * ti ^ 2 * (s ^ 4 * si ^ 4) = 1 := by rw [ht2, hs4, mul_one]
  have h5 : t ^ 2 * s ^ 2 * (t ^ 2 + s ^ 2 - 3 + ti ^ 2 * si ^ 2) =
      t ^ 2 * s ^ 2 * (t ^ 2 + s ^ 2 - 3) + 1 := by linear_combination h22
  have h6 : t ^ 4 * s ^ 4 * (1 - 3 * ti ^ 2 * si ^ 2 + ti ^ 4 * si ^ 2 + ti ^ 2 * si ^ 4) =
      t ^ 4 * s ^ 4 - 3 * t ^ 2 * s ^ 2 + s ^ 2 + t ^ 2 := by
    linear_combination -3 * t ^ 2 * s ^ 2 * h22 + s ^ 2 * h42 + t ^ 2 * h24
  have h7 : t ^ 4 * (ti ^ 2 * (t ^ 2 - 2 + ti ^ 2)) = t ^ 4 - 2 * t ^ 2 + 1 := by
    linear_combination t ^ 4 * ht2 - 2 * t ^ 2 * ht2 + ht4
  have hu : ∀ T : R, s ^ 4 * (T ^ 2 - 2 * T + 1) * (T - s ^ 2 + s * (T - 1)) * T -
      T ^ 2 * s * (s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1) * s ^ 2 -
      (T - s ^ 2) * (T * s ^ 4 * (T ^ 2 - 2 * T + 1) +
        T * s ^ 3 * (T * s ^ 2 * (T + s ^ 2 - 3) + 1)) = 0 := fun _ ↦ by ring
  have hui : ∀ T : R, -s ^ 4 * (T ^ 2 - 2 * T + 1) * (T - s ^ 2 + s * (T - 1)) +
      T ^ 2 * s * (s ^ 6 - 3 * s ^ 4 + 3 * s ^ 2 - 1) +
      (T - s ^ 2) * (s ^ 4 * (T ^ 2 - 2 * T + 1) +
        s * (T ^ 2 * s ^ 4 - 3 * T * s ^ 2 + s ^ 2 + T)) = 0 := fun _ ↦ by ring
  calc t ^ 4 * s ^ 4 * _
      = s ^ 4 * (t ^ 2 * (t ^ 2 - 2 + ti ^ 2)) * (t ^ 2 - s ^ 2 + s * (t ^ 2 - 1)) *
            (t ^ 2 * (u + 1 - ti ^ 2 * (ui + 1))) -
          t ^ 4 * s * (s ^ 2 * (s ^ 4 - 3 * s ^ 2 + 3 - si ^ 2)) *
            (s ^ 2 * (u + 1 - si ^ 2 * (ui + 1))) -
        (t ^ 2 - s ^ 2) *
          ((t ^ 2 * s ^ 4 * (t ^ 2 * (t ^ 2 - 2 + ti ^ 2)) +
              t ^ 2 * s ^ 3 * (t ^ 2 * s ^ 2 * (t ^ 2 + s ^ 2 - 3 + ti ^ 2 * si ^ 2))) * (u + 1) -
            (s ^ 4 * (t ^ 4 * (ti ^ 2 * (t ^ 2 - 2 + ti ^ 2))) +
              s * (t ^ 4 * s ^ 4 *
                (1 - 3 * ti ^ 2 * si ^ 2 + ti ^ 4 * si ^ 2 + ti ^ 2 * si ^ 4))) * (ui + 1)) := by
        ring
    _ = 0 := by
      rw [h1, h2, h3, h4, h5, h6, h7, show t ^ 4 = (t ^ 2) ^ 2 by ring]
      linear_combination (u + 1) * hu (t ^ 2) + (ui + 1) * hui (t ^ 2)

private lemma mergeLaurentOp_eval_last_witness03 (k : Fin 2) :
    let t := laurentVar (0 : Fin 3)
    let ti := laurentInvVar (0 : Fin 3)
    let s := laurentVar k.succ
    let si := laurentInvVar k.succ
    let u := laurentVar (k.succ.succAbove 1)
    let ui := laurentInvVar (k.succ.succAbove 1)
    mergeLaurentOp k (laurentEvalVar (Fin.last 2) 1 laurentWitness03) =
      (1 / 128 : ℚ) •
        (((t ^ 2 - 2 + ti ^ 2) + s * (t ^ 2 + s ^ 2 - 3 + ti ^ 2 * si ^ 2)) * (u + 1) -
          (ti ^ 2 * (t ^ 2 - 2 + ti ^ 2) +
            s * (1 - 3 * ti ^ 2 * si ^ 2 + ti ^ 4 * si ^ 2 + ti ^ 2 * si ^ 4)) * (ui + 1)) := by
  intro t ti s si u ui
  set H := laurentEvalVar (Fin.last 2) 1 laurentWitness03
  have hHodd : IsOddOrConstInVar 0 H := by
    have h0 : (Fin.last 2).succAbove (0 : Fin 2) = 0 := by simp
    exact isOddOrConstInVar_laurentEvalVar_succAbove (Fin.last 2) 1 0
      (by simpa [h0, ← catalanRecPoly_zero_three] using isOddOrConst_catalanRecPoly 0 3 0)
  have hdH : laurentDeriv 0 H =
      (-1 / 8 : ℚ) • ((laurentVar 1 + 1) - laurentInvVar 0 ^ 2 * (laurentInvVar 1 + 1)) := by
    dsimp [H]
    rw [laurentDeriv_laurentEvalVar_succAbove, show (2 : Fin 3).succAbove (0 : Fin 2) = 0 by decide,
      ← catalanRecPoly_zero_three, show (2 : Fin 3) = Fin.last 2 from rfl,
      laurentEvalVar_last_deriv_witness03]
  have h0eq : (0 : Fin 3) = k.succ.succAbove 0 := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]; rfl
  have hX : insertZeroVar k.succ (laurentDeriv 0 H) =
      (-1 / 8 : ℚ) • ((u + 1) - ti ^ 2 * (ui + 1)) := by
    rw [hdH, map_smul, map_sub, map_add, map_mul, map_pow, map_add, map_one,
      insertZeroVar_laurentVar, insertZeroVar_laurentInvVar, insertZeroVar_laurentInvVar, ← h0eq]
  have hY : substZeroTo k.succ (laurentDeriv 0 H) =
      (-1 / 8 : ℚ) • ((u + 1) - si ^ 2 * (ui + 1)) := by
    rw [hdH, map_smul, map_sub, map_add, map_mul, map_pow, map_add, map_one,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl, substZeroTo_laurentVar_succ,
      substZeroTo_laurentInvVar_zero, substZeroTo_laurentInvVar_succ]; rfl
  apply sub_eq_zero.mp; apply mul_t0_sq_sub_var_sq_eq_zero (Fin.succ_ne_zero k)
  rw [mul_sub, mul_mergeLaurentOp_factor k hHodd, hX, hY]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_smul_comm, ← smul_sub, smul_smul]; norm_num only
  rw [← smul_sub, merge_witness03_calc_id u ui (laurentVar_mul_laurentInvVar 0)
    (laurentVar_mul_laurentInvVar k.succ), smul_zero]

private lemma witness03_calc_id {R : Type*} [CommRing R] {t ti a ai b bi : R}
    (ht : t * ti = 1) (ha : a * ai = 1) (hb : b * bi = 1) :
    let Ca := (t ^ 2 - 2 + ti ^ 2) + a * (t ^ 2 + a ^ 2 - 3 + ti ^ 2 * ai ^ 2)
    let Cma := ti ^ 2 * (t ^ 2 - 2 + ti ^ 2) +
      a * (1 - 3 * ti ^ 2 * ai ^ 2 + ti ^ 4 * ai ^ 2 + ti ^ 2 * ai ^ 4)
    let Cb := (t ^ 2 - 2 + ti ^ 2) + b * (t ^ 2 + b ^ 2 - 3 + ti ^ 2 * bi ^ 2)
    let Cmb := ti ^ 2 * (t ^ 2 - 2 + ti ^ 2) +
      b * (1 - 3 * ti ^ 2 * bi ^ 2 + ti ^ 4 * bi ^ 2 + ti ^ 2 * bi ^ 4)
    let L := t ^ 2 - 2 + ti ^ 2; let Ec := 3 * t ^ 2 + ti ^ 2
    let Dp := (a + 1) * (b + 1) - ti ^ 2 * (ai + 1) * (bi + 1)
    let E0p := (1 - ti ^ 4) * (ai + 1) * (bi + 1)
    let E1p := (a ^ 3 - ai) * (b + 1) + ti ^ 2 * (a - ai ^ 3) * (bi + 1)
    let E2p := (b ^ 3 - bi) * (a + 1) + ti ^ 2 * (b - bi ^ 3) * (ai + 1)
    Ca * (b + 1) - Cma * (bi + 1) + (Cb * (a + 1) - Cmb * (ai + 1)) + L * Dp =
      -(8 * Dp) - (-(Ec * Dp) + (-(2 * E0p) + -E1p + -E2p)) := by
  intro Ca Cma Cb Cmb L Ec Dp E0p E1p E2p
  apply (((isUnit_iff_exists_inv.mpr ⟨ti, ht⟩).pow 4).mul
    (((isUnit_iff_exists_inv.mpr ⟨ai, ha⟩).pow 3).mul
      ((isUnit_iff_exists_inv.mpr ⟨bi, hb⟩).pow 3))).mul_left_cancel
  have hti2 : t ^ 2 * ti ^ 2 = 1 := by rw [← mul_pow, ht, one_pow]
  have hti4 : t ^ 4 * ti ^ 4 = 1 := by rw [← mul_pow, ht, one_pow]
  have hclearC : ∀ {s si : R}, s * si = 1 →
      t ^ 2 * s * ((t ^ 2 - 2 + ti ^ 2) + s * (t ^ 2 + s ^ 2 - 3 + ti ^ 2 * si ^ 2)) =
        s * (t ^ 4 - 2 * t ^ 2 + 1) + s ^ 2 * t ^ 2 * (t ^ 2 + s ^ 2 - 3) + 1 ∧
      t ^ 4 * s ^ 3 * (ti ^ 2 * (t ^ 2 - 2 + ti ^ 2) +
          s * (1 - 3 * ti ^ 2 * si ^ 2 + ti ^ 4 * si ^ 2 + ti ^ 2 * si ^ 4)) =
        s ^ 3 * (t ^ 4 - 2 * t ^ 2 + 1) + t ^ 4 * s ^ 4 - 3 * t ^ 2 * s ^ 2 + s ^ 2 + t ^ 2 := by
    intro s si hs
    have hs2 : s ^ 2 * si ^ 2 = 1 := by rw [← mul_pow, hs, one_pow]
    have hs4 : s ^ 4 * si ^ 4 = 1 := by rw [← mul_pow, hs, one_pow]
    have h22 : t ^ 2 * ti ^ 2 * (s ^ 2 * si ^ 2) = 1 := by rw [hti2, hs2, mul_one]
    have h42 : t ^ 4 * ti ^ 4 * (s ^ 2 * si ^ 2) = 1 := by rw [hti4, hs2, mul_one]
    have h24 : t ^ 2 * ti ^ 2 * (s ^ 4 * si ^ 4) = 1 := by rw [hti2, hs4, mul_one]
    exact ⟨by linear_combination s * hti2 + h22,
      by linear_combination s ^ 3 * t ^ 4 * hti2 - 2 * s ^ 3 * t ^ 2 * hti2 + s ^ 3 * hti4 -
        3 * s ^ 2 * t ^ 2 * h22 + s ^ 2 * h42 + t ^ 2 * h24⟩
  have hclearE : ∀ {s si u ui : R}, s * si = 1 → u * ui = 1 →
      t ^ 2 * s ^ 3 * u * ((s ^ 3 - si) * (u + 1) + ti ^ 2 * (s - si ^ 3) * (ui + 1)) =
        t ^ 2 * u * (s ^ 6 - s ^ 2) * (u + 1) + (s ^ 4 - 1) * (1 + u) := fun {s si u ui} hs hu ↦ by
    have hs3 : s ^ 3 * si ^ 3 = 1 := by rw [← mul_pow, hs, one_pow]
    linear_combination -t ^ 2 * u * (u + 1) * s ^ 2 * hs +
      (s ^ 4 - s ^ 3 * si ^ 3) * (1 + u) * hti2 - (1 + u) * hs3 +
      (t ^ 2 * ti ^ 2) * (s ^ 4 - s ^ 3 * si ^ 3) * hu
  have hL : t ^ 2 * L = t ^ 4 - 2 * t ^ 2 + 1 := by dsimp [L]; linear_combination hti2
  have hEc : t ^ 2 * Ec = 3 * t ^ 4 + 1 := by dsimp [Ec]; linear_combination hti2
  have hCa := (hclearC ha).1; have hCma := (hclearC ha).2
  have hCb := (hclearC hb).1; have hCmb := (hclearC hb).2
  have hDp : t ^ 2 * a * b * Dp = t ^ 2 * a * b * (a + 1) * (b + 1) - (1 + a) * (1 + b) := by
    dsimp [Dp]; linear_combination -((1 + a) * (1 + b)) * hti2 -
      (t ^ 2 * ti ^ 2) * ((1 + b) * ha + a * (ai + 1) * hb)
  have hE0p : t ^ 4 * a * b * E0p = (t ^ 4 - 1) * (1 + a) * (1 + b) := by
    dsimp [E0p]; linear_combination -(1 + a) * (1 + b) * hti4 +
      (t ^ 4 - t ^ 4 * ti ^ 4) * ((1 + b) * ha + a * (ai + 1) * hb)
  have hE1p := hclearE ha hb; have hE2p := hclearE hb ha
  have hbi1 : b * (bi + 1) = 1 + b := by linear_combination hb
  have hai1 : a * (ai + 1) = 1 + a := by linear_combination ha
  have hPQ : ∀ T x y : R,
      (T * x ^ 2 * y ^ 3 * (x * (T ^ 2 - 2 * T + 1) + x ^ 2 * T * (T + x ^ 2 - 3) + 1) * (y + 1) -
        y ^ 2 * (x ^ 3 * (T ^ 2 - 2 * T + 1) + T ^ 2 * x ^ 4 - 3 * T * x ^ 2 + x ^ 2 + T) *
          (1 + y)) =
      T * y ^ 2 * (T * y * (x ^ 6 - x ^ 2) * (y + 1) + (x ^ 4 - 1) * (1 + y)) +
        x ^ 2 * y ^ 2 * (x + 1) * (y + 1) *
          (T ^ 3 * x * y - 3 * T ^ 2 * x * y - T ^ 2 * x + T ^ 2 * y - T * x + T * y + 3 * T - 1) :=
    fun _ _ _ ↦ by ring
  calc t ^ 4 * (a ^ 3 * b ^ 3) * (Ca * (b + 1) - Cma * (bi + 1) +
          (Cb * (a + 1) - Cmb * (ai + 1)) + L * Dp)
      = (t ^ 2 * a ^ 2 * b ^ 3 * (t ^ 2 * a * Ca) * (b + 1) -
            b ^ 2 * (t ^ 4 * a ^ 3 * Cma) * (b * (bi + 1))) +
          (t ^ 2 * b ^ 2 * a ^ 3 * (t ^ 2 * b * Cb) * (a + 1) -
            a ^ 2 * (t ^ 4 * b ^ 3 * Cmb) * (a * (ai + 1))) +
          a ^ 2 * b ^ 2 * (t ^ 2 * L) * (t ^ 2 * a * b * Dp) := by ring
    _ = -8 * t ^ 2 * a ^ 2 * b ^ 2 * (t ^ 2 * a * b * (a + 1) * (b + 1) - (1 + a) * (1 + b)) -
          (-(3 * t ^ 4 + 1) * a ^ 2 * b ^ 2 *
              (t ^ 2 * a * b * (a + 1) * (b + 1) - (1 + a) * (1 + b)) +
            (-(2 * a ^ 2 * b ^ 2 * ((t ^ 4 - 1) * (1 + a) * (1 + b))) +
              -(t ^ 2 * b ^ 2 * (t ^ 2 * b * (a ^ 6 - a ^ 2) * (b + 1) + (a ^ 4 - 1) * (1 + b))) +
              -(t ^ 2 * a ^ 2 * (t ^ 2 * a * (b ^ 6 - b ^ 2) * (a + 1) + (b ^ 4 - 1) * (1 +
                a))))) := by
        rw [hCa, hCma, hCb, hCmb, hL, hDp, hbi1, hai1, show t ^ 4 = (t ^ 2) ^ 2 by ring,
          hPQ (t ^ 2) a b, hPQ (t ^ 2) b a]
        generalize t ^ 2 * b ^ 2 * (t ^ 2 * b * (a ^ 6 - a ^ 2) * (b + 1) + (a ^ 4 - 1) * (1 + b)) =
          Qab
        generalize t ^ 2 * a ^ 2 * (t ^ 2 * a * (b ^ 6 - b ^ 2) * (a + 1) + (b ^ 4 - 1) * (1 + a)) =
          Qba
        generalize t ^ 2 = T; ring
    _ = -8 * t ^ 2 * a ^ 2 * b ^ 2 * (t ^ 2 * a * b * Dp) -
          (-(t ^ 2 * Ec) * a ^ 2 * b ^ 2 * (t ^ 2 * a * b * Dp) +
            (-(2 * a ^ 2 * b ^ 2 * (t ^ 4 * a * b * E0p)) +
              -(t ^ 2 * b ^ 2 * (t ^ 2 * a ^ 3 * b * E1p)) +
              -(t ^ 2 * a ^ 2 * (t ^ 2 * b ^ 3 * a * E2p)))) := by
        rw [hDp, hEc, hE0p, hE1p, hE2p]
    _ = t ^ 4 * (a ^ 3 * b ^ 3) *
          (-(8 * Dp) - (-(Ec * Dp) + (-(2 * E0p) + -E1p + -E2p))) := by ring

private lemma witness03_dilaton_deriv_id :
    mergeLaurentOp (0 : Fin 2) (laurentEvalVar (Fin.last 2) 1 laurentWitness03) +
      mergeLaurentOp (1 : Fin 2) (laurentEvalVar (Fin.last 2) 1 laurentWitness03) +
      (-1 / 8 : ℚ) • ((laurentVar (0 : Fin 3) ^ 2 - 2 + laurentInvVar 0 ^ 2) *
        laurentDeriv 0 laurentWitness03) =
    dilatonDerivOp 1 (laurentDeriv 0 laurentWitness03) := by
  set t := laurentVar (0 : Fin 3); set ti := laurentInvVar (0 : Fin 3)
  set a := laurentVar (1 : Fin 3); set ai := laurentInvVar (1 : Fin 3)
  set b := laurentVar (2 : Fin 3); set bi := laurentInvVar (2 : Fin 3)
  have ht : t * ti = 1 := laurentVar_mul_laurentInvVar 0
  have ha : a * ai = 1 := laurentVar_mul_laurentInvVar 1
  have hb : b * bi = 1 := laurentVar_mul_laurentInvVar 2
  have hD : laurentDeriv 0 laurentWitness03 =
      (-1 / 16 : ℚ) • ((a + 1) * (b + 1) - ti ^ 2 * (ai + 1) * (bi + 1)) := by
    rw [laurentWitness03_eq]
    simp only [map_add, map_smul, laurentDeriv_mul, laurentDeriv_laurentVar,
      laurentDeriv_laurentInvVar, laurentDeriv_one]
    simp only [↓reduceIte, Fin.zero_ne_one, show (0 : Fin 3) ≠ 2 by decide, add_zero, one_mul,
      mul_zero, neg_mul, ← smul_add, sub_eq_add_neg]; rfl
  have halg0 : ∀ {R : Type} [CommRing R] {x xi y z : R}, x * xi = 1 →
      (x ^ 3 - xi) * (xi * xi ^ 2 * (y + 1) * (z + 1)) = (1 - xi ^ 4) * (y + 1) * (z + 1) :=
    fun {R} _ {x xi y z} hx ↦ by
      have hx3 : x ^ 3 * xi ^ 3 = 1 := by rw [← mul_pow, hx, one_pow]
      linear_combination (y + 1) * (z + 1) * hx3
  have halg12 : ∀ {R : Type} [CommRing R] {x xi y yi w : R}, x * xi = 1 →
      (x ^ 3 - xi) * (y + 1 + w * xi ^ 2 * (yi + 1)) =
        (x ^ 3 - xi) * (y + 1) + w * (x - xi ^ 3) * (yi + 1) := fun {R} _ {x xi y yi w} hx ↦ by
    have hx2 : x ^ 2 * xi ^ 2 = 1 := by rw [← mul_pow, hx, one_pow]
    linear_combination x * w * (yi + 1) * hx2
  have hE0 : laurentEulerDeriv 0 (laurentDeriv 0 laurentWitness03) =
      (-1 / 32 : ℚ) • ((1 - ti ^ 4) * (ai + 1) * (bi + 1)) := by
    rw [hD, laurentEulerDeriv_apply, map_smul, map_sub, laurentDeriv_mul, map_add, map_add,
      laurentDeriv_laurentVar, laurentDeriv_laurentVar, laurentDeriv_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h Fin.zero_ne_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      laurentDeriv_mul, laurentDeriv_mul, laurentDeriv_pow', laurentDeriv_laurentInvVar_same,
      map_add, map_add, laurentDeriv_laurentInvVar, laurentDeriv_laurentInvVar, laurentDeriv_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h Fin.zero_ne_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, add_zero, zero_mul,
      mul_zero, zero_sub, neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc, smul_neg, neg_neg,
      smul_smul]
    exact congrArg₂ (· • ·) (by norm_num) (halg0 ht)
  have hE1 : laurentEulerDeriv 1 (laurentDeriv 0 laurentWitness03) =
      (-1 / 64 : ℚ) • ((a ^ 3 - ai) * (b + 1) + ti ^ 2 * (a - ai ^ 3) * (bi + 1)) := by
    rw [hD, laurentEulerDeriv_apply, map_smul, map_sub, laurentDeriv_mul, map_add, map_add,
      laurentDeriv_laurentVar_same, laurentDeriv_laurentVar, laurentDeriv_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      laurentDeriv_mul, laurentDeriv_mul, laurentDeriv_pow', laurentDeriv_laurentInvVar,
      ite_eq_right_iff.mpr fun h ↦ absurd h Fin.zero_ne_one.symm,
      map_add, map_add, laurentDeriv_laurentInvVar_same, laurentDeriv_laurentInvVar,
      laurentDeriv_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    simp only [add_zero, one_mul, mul_zero, smul_zero, zero_mul, zero_add, mul_neg, neg_mul,
      sub_neg_eq_add, mul_smul_comm, smul_smul]
    exact congrArg₂ (· • ·) (by norm_num) (halg12 ha)
  have hE2 : laurentEulerDeriv 2 (laurentDeriv 0 laurentWitness03) =
      (-1 / 64 : ℚ) • ((b ^ 3 - bi) * (a + 1) + ti ^ 2 * (b - bi ^ 3) * (ai + 1)) := by
    rw [hD, laurentEulerDeriv_apply, map_smul, map_sub, laurentDeriv_mul, map_add, map_add,
      laurentDeriv_laurentVar, laurentDeriv_laurentVar_same, laurentDeriv_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      laurentDeriv_mul, laurentDeriv_mul, laurentDeriv_pow', laurentDeriv_laurentInvVar,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      map_add, map_add, laurentDeriv_laurentInvVar, laurentDeriv_laurentInvVar_same,
      laurentDeriv_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    simp only [add_zero, mul_one, mul_zero, smul_zero, zero_mul, zero_add, mul_neg,
      sub_neg_eq_add, mul_smul_comm, smul_smul]
    exact congrArg₂ (· • ·) (by norm_num)
      (by rw [mul_right_comm (ti ^ 2) (ai + 1)]; exact halg12 hb)
  have hM0 := mergeLaurentOp_eval_last_witness03 0; have hM1 := mergeLaurentOp_eval_last_witness03 1
  rw [show ((0 : Fin 2).succ.succAbove 1 : Fin 3) = 2 by decide] at hM0
  rw [show ((1 : Fin 2).succ.succAbove 1 : Fin 3) = 1 by decide] at hM1
  rw [hM0, hM1, dilatonDerivOp_apply, Fin.sum_univ_three, hE0, hE1, hE2, hD, eulerDerivCoeff_eq]
  simp only [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  set Ca := (t ^ 2 - 2 + ti ^ 2) + a * (t ^ 2 + a ^ 2 - 3 + ti ^ 2 * ai ^ 2)
  set Cma := ti ^ 2 * (t ^ 2 - 2 + ti ^ 2) +
    a * (1 - 3 * ti ^ 2 * ai ^ 2 + ti ^ 4 * ai ^ 2 + ti ^ 2 * ai ^ 4)
  set Cb := (t ^ 2 - 2 + ti ^ 2) + b * (t ^ 2 + b ^ 2 - 3 + ti ^ 2 * bi ^ 2)
  set Cmb := ti ^ 2 * (t ^ 2 - 2 + ti ^ 2) +
    b * (1 - 3 * ti ^ 2 * bi ^ 2 + ti ^ 4 * bi ^ 2 + ti ^ 2 * bi ^ 4)
  set L := t ^ 2 - 2 + ti ^ 2; set Ec := 3 * t ^ 2 + ti ^ 2
  set Dp := (a + 1) * (b + 1) - ti ^ 2 * (ai + 1) * (bi + 1)
  set E0p := (1 - ti ^ 4) * (ai + 1) * (bi + 1)
  set E1p := (a ^ 3 - ai) * (b + 1) + ti ^ 2 * (a - ai ^ 3) * (bi + 1)
  set E2p := (b ^ 3 - bi) * (a + 1) + ti ^ 2 * (b - bi ^ 3) * (ai + 1)
  rw [show (3 • t ^ 2 + ti ^ 2 : LaurentPoly 3) = Ec by
    dsimp [Ec]; rw [nsmul_eq_mul, Nat.cast_ofNat]]
  apply eq_of_qsmul_eq' (show (128 : ℚ) ≠ 0 by norm_num)
  simp only [smul_add, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul]; norm_num only
  simp only [one_smul, neg_smul, qsmul_two_eq', qsmul_eight_eq']
  exact witness03_calc_id ht ha hb

/-! ### 3. Finset Decomposition and Inductive-Step Assembly -/

private lemma finset_compl_insert_last {m : ℕ} (J : Finset (Fin m)) :
    (insert (Fin.last m) (J.map Fin.castSuccEmb))ᶜ = Jᶜ.map Fin.castSuccEmb := by
  ext y; cases y using Fin.lastCases with
  | last =>
    simp only [Finset.mem_compl, Finset.mem_insert, true_or, not_true_eq_false, Finset.mem_map,
      Fin.castSuccEmb_apply, false_iff, not_exists, not_and]
    exact fun x _ hx ↦ Fin.castSucc_ne_last x hx
  | cast x => simp [Finset.mem_compl, Finset.mem_map, Fin.castSucc_ne_last]

private lemma finset_compl_map_castSucc {m : ℕ} (J : Finset (Fin m)) :
    (J.map Fin.castSuccEmb)ᶜ = insert (Fin.last m) (Jᶜ.map Fin.castSuccEmb) := by
  simpa using (congrArg compl (finset_compl_insert_last Jᶜ)).symm

private lemma sum_finset_fin_succ {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin (m + 1)) → M) :
    ∑ I : Finset (Fin (m + 1)), F I =
      ∑ J : Finset (Fin m), F (insert (Fin.last m) (J.map Fin.castSuccEmb)) +
      ∑ J : Finset (Fin m), F (J.map Fin.castSuccEmb) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Finset (Fin (m + 1)) ↦
    Fin.last m ∈ I)]
  congr 1 <;> symm
  · refine Finset.sum_bij (fun J _ ↦ insert (Fin.last m) (J.map Fin.castSuccEmb))
      (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ by
        ext x; simpa [Finset.mem_insert, Fin.castSucc_ne_last] using Finset.ext_iff.mp h x.castSucc)
      (fun I hI ↦ ⟨Finset.univ.filter (fun x : Fin m ↦ x.castSucc ∈ I), Finset.mem_univ _, by
        ext y; cases y using Fin.lastCases with
        | last => simp [(Finset.mem_filter.mp hI).2]
        | cast x => simp [Fin.castSucc_ne_last]⟩) (fun _ _ ↦ rfl)
  · refine Finset.sum_bij (fun J _ ↦ J.map Fin.castSuccEmb)
      (fun J _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply, not_exists, not_and]; exact fun x _ hx ↦ Fin.castSucc_ne_last x hx)
      (fun _ _ _ _ h ↦ by ext x; simpa using Finset.ext_iff.mp h x.castSucc)
      (fun I hI ↦ ⟨Finset.univ.filter (fun x : Fin m ↦ x.castSucc ∈ I), Finset.mem_univ _, by
        have hnot : Fin.last m ∉ I := (Finset.mem_filter.mp hI).2
        ext y; cases y using Fin.lastCases with
        | last =>
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, hnot, iff_false, not_exists, not_and]
          exact fun x _ hx ↦ Fin.castSucc_ne_last x hx
        | cast x => simp⟩) (fun _ _ ↦ rfl)

private lemma sum_finset_card_one {r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin (r + 1)) → M) :
    (∑ J : Finset (Fin (r + 1)), if J.card = 1 then f J else 0) =
      ∑ j : Fin (r + 1), f {j} := by
  rw [← Finset.sum_filter]; symm
  exact Finset.sum_bij (fun j _ ↦ ({j} : Finset (Fin (r + 1)))) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun J hJ ↦ let ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hJ).2
      ⟨j, Finset.mem_univ j, hj.symm⟩) (fun _ _ ↦ rfl)

private lemma sum_finset_compl_card_one {r : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin (r + 1)) → M) :
    (∑ J : Finset (Fin (r + 1)), if Jᶜ.card = 1 then f J else 0) =
      ∑ j : Fin (r + 1), f ({j}ᶜ) := by
  rw [← Finset.sum_filter]; symm
  exact Finset.sum_bij (fun j _ ↦ ({j}ᶜ : Finset (Fin (r + 1)))) (fun _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ Finset.singleton_injective (compl_injective h))
    (fun J hJ ↦ let ⟨j, hj⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hJ).2
      ⟨j, Finset.mem_univ j, by rw [← hj, compl_compl]⟩) (fun _ _ ↦ rfl)

private noncomputable def dF (g k : ℕ) : LaurentPoly (k + 1) :=
  laurentDeriv 0 (catalanRecPoly g (k + 1))

private lemma subsetEmbed_deriv_congr {n : ℕ} (g : ℕ) {S T : Finset (Fin n)} (h : S = T) :
    subsetEmbed S (dF g S.card) = subsetEmbed T (dF g T.card) := by subst h; rfl

private lemma card_add_card_compl_fin {m : ℕ} (J : Finset (Fin m)) : J.card + Jᶜ.card = m := by
  rw [Finset.card_compl, Fintype.card_fin]
  exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ J)

private noncomputable def splitRawSum (g m : ℕ) : LaurentPoly (m + 1) :=
  ∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin m),
    if 2 < 2 * g₁ + (J.card + 1) ∧ 2 < 2 * (g - g₁) + (Jᶜ.card + 1) then
      subsetEmbed J (dF g₁ J.card) * subsetEmbed Jᶜ (dF (g - g₁) Jᶜ.card)
    else 0

private noncomputable def splitBoundarySum (g m : ℕ) : LaurentPoly (m + 1) :=
  match m with
  | 0 => 0
  | r + 1 =>
    ∑ j : Fin (r + 1),
      2 • (quadPrefactor (r + 1) *
        ((-1 / 8 : ℚ) • ((laurentVar j.succ + 1) -
          laurentInvVar 0 ^ 2 * (laurentInvVar j.succ + 1))) *
        insertZeroVar j.succ (dF g r))

private lemma dilaton_ind_split_step {g m : ℕ} (hgt : 3 < 2 * g + (m + 1))
    (ih : ∀ g' n', 2 * g' + n' < 2 * g + (m + 1) → 0 < n' → 2 < 2 * g' + n' →
      laurentEvalVar (Fin.last n') 1 (catalanRecPoly g' (n' + 1)) =
        (2 * (g' : ℚ) - 2 + (n' : ℚ)) • catalanRecPoly g' n' -
          (1 / 2 : ℚ) • ∑ i : Fin n', laurentEulerDeriv i (catalanRecPoly g' n')) :
    laurentEvalVar (Fin.last (m + 1)) 1 (quadPrefactor (m + 1) * splitRawSum g (m + 1)) +
      (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) *
        (quadPrefactor m * splitRawSum g m)) =
    dilatonDerivOp (2 * (g : ℚ) - 2 + ((m + 1 : ℕ) : ℚ)) (quadPrefactor m * splitRawSum g m) +
      splitBoundarySum g m := by
  set c : ℚ := 2 * (g : ℚ) - 2 + ((m + 1 : ℕ) : ℚ)
  set intL : LaurentPoly (m + 1) :=
    ∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin m),
      if 2 < 2 * g₁ + (J.card + 1) ∧ 2 < 2 * (g - g₁) + (Jᶜ.card + 1) then
        subsetEmbed J (dilatonDerivOp (2 * (g₁ : ℚ) - 2 + ((J.card + 1 : ℕ) : ℚ))
            (dF g₁ J.card)) * subsetEmbed Jᶜ (dF (g - g₁) Jᶜ.card) else 0
  set intR : LaurentPoly (m + 1) :=
    ∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin m),
      if 2 < 2 * g₁ + (J.card + 1) ∧ 2 < 2 * (g - g₁) + (Jᶜ.card + 1) then
        subsetEmbed J (dF g₁ J.card) *
          subsetEmbed Jᶜ (dilatonDerivOp (2 * ((g - g₁ : ℕ) : ℚ) - 2 + ((Jᶜ.card + 1 : ℕ) : ℚ))
            (dF (g - g₁) Jᶜ.card)) else 0
  set bdL : LaurentPoly (m + 1) :=
    ∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin m),
      if g₁ = 0 ∧ J.card = 1 then
        subsetEmbed J (laurentEvalVar (Fin.last (J.card + 1)) 1 (dF 0 (J.card + 1))) *
          subsetEmbed Jᶜ (dF g Jᶜ.card) else 0
  set bdR : LaurentPoly (m + 1) :=
    ∑ g₁ ∈ Finset.range (g + 1), ∑ J : Finset (Fin m),
      if g₁ = g ∧ Jᶜ.card = 1 then
        subsetEmbed J (dF g J.card) *
          subsetEmbed Jᶜ (laurentEvalVar (Fin.last (Jᶜ.card + 1)) 1 (dF 0 (Jᶜ.card + 1))) else 0
  have hev_deriv : ∀ g' k, 2 * g' + (k + 1) < 2 * g + (m + 1) → 2 < 2 * g' + (k + 1) →
      laurentEvalVar (Fin.last (k + 1)) 1 (dF g' (k + 1)) =
        dilatonDerivOp (2 * (g' : ℚ) - 2 + ((k + 1 : ℕ) : ℚ)) (dF g' k) := fun g' k hlt hst ↦ by
    have h0 : (0 : Fin (k + 2)) = (Fin.last (k + 1)).succAbove 0 := by simp
    dsimp [dF]
    rw [h0, ← laurentDeriv_laurentEvalVar_succAbove, ih g' (k + 1) hlt (Nat.succ_pos k) hst,
      laurentDeriv_zero_dilatonRHS]
  have hcard_ins : ∀ J : Finset (Fin m),
      (insert (Fin.last m) (J.map Fin.castSuccEmb)).card = J.card + 1 := fun J ↦ by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro x _ hx; exact Fin.castSucc_ne_last x hx), Finset.card_map]
  have hsum_eval : laurentEvalVar (Fin.last (m + 1)) 1 (splitRawSum g (m + 1)) =
      (intL + intR) + (bdL + bdR) := by
    rw [splitRawSum, map_sum]; simp only [sum_finset_fin_succ, map_add, map_sum]
    rw [Finset.sum_add_distrib, show (intL + intR) + (bdL + bdR) = (intL + bdL) + (intR + bdR) by
      abel]
    congr 1
    · dsimp [intL, bdL]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
      have hcard := card_add_card_compl_fin J
      have hcc : (insert (Fin.last m) (J.map Fin.castSuccEmb))ᶜ.card = Jᶜ.card := by
        rw [finset_compl_insert_last, Finset.card_map]
      split_ifs with h1' h1 hb hb' h1'' hb''
      · rw [hcard_ins, hcc] at h1'; omega
      · rw [add_zero, map_mul, subsetEmbed_deriv_congr (g - g₁) (finset_compl_insert_last J),
          subsetEmbed_insert_last_eval_last J (dF g₁),
          subsetEmbed_map_castSucc_eval_last Jᶜ (dF (g - g₁)),
          hev_deriv g₁ J.card (by omega) h1.1]
      · rcases hb' with ⟨rfl, _⟩
        rw [zero_add, map_mul, subsetEmbed_deriv_congr (g - 0) (finset_compl_insert_last J),
          subsetEmbed_insert_last_eval_last J (dF 0),
          subsetEmbed_map_castSucc_eval_last Jᶜ (dF (g - 0)), Nat.sub_zero]
      all_goals first | (rw [hcard_ins, hcc] at h1'; omega) | simp
    · dsimp [intR, bdR]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
      have hcard := card_add_card_compl_fin J
      have hcm : (J.map Fin.castSuccEmb).card = J.card := Finset.card_map _
      have hcc : (J.map Fin.castSuccEmb)ᶜ.card = Jᶜ.card + 1 := by
        rw [finset_compl_map_castSucc, hcard_ins]
      split_ifs with h1' h1 hb hb' h1'' hb''
      · rw [hcm, hcc] at h1'; omega
      · rw [add_zero, map_mul, subsetEmbed_deriv_congr (g - g₁) (finset_compl_map_castSucc J),
          subsetEmbed_map_castSucc_eval_last J (dF g₁),
          subsetEmbed_insert_last_eval_last Jᶜ (dF (g - g₁)),
          hev_deriv (g - g₁) Jᶜ.card (by omega) h1.2]
      · have hg1eq : g₁ = g := hb'.1
        rw [hg1eq, zero_add, map_mul, subsetEmbed_deriv_congr (g - g) (finset_compl_map_castSucc J),
          subsetEmbed_map_castSucc_eval_last J (dF g),
          subsetEmbed_insert_last_eval_last Jᶜ (dF (g - g)), Nat.sub_self]
      all_goals first | (rw [hcm, hcc] at h1'; omega) | simp
  have hbd_eq : quadPrefactor m * (bdL + bdR) = splitBoundarySum g m := by
    cases m with
    | zero =>
      dsimp [bdL, bdR, splitBoundarySum]
      have h0 : ∀ J : Finset (Fin 0), J.card = 0 := fun J ↦ by
        rw [Finset.eq_empty_of_isEmpty J]; rfl
      simp [h0]
    | succ r =>
      dsimp [splitBoundarySum]
      set term : Fin (r + 1) → LaurentPoly (r + 2) := fun j ↦
        ((-1 / 8 : ℚ) • ((laurentVar j.succ + 1) -
          laurentInvVar 0 ^ 2 * (laurentInvVar j.succ + 1))) * insertZeroVar j.succ (dF g r)
      have h1 : bdL = ∑ j : Fin (r + 1), term j := by
        dsimp [bdL]; rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb]) (fun h ↦ by simp at h)]
        simp only [true_and]; rw [sum_finset_card_one]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show dF 0 (({j} : Finset (Fin (r + 1))).card + 1) =
              laurentDeriv 0 (catalanRecPoly 0 (({j} : Finset (Fin (r + 1))).card + 2)) from rfl,
            subsetEmbed_singleton_eval_last_witness03 j, subsetEmbed_compl_singleton j (dF g)]
      have h2 : bdR = ∑ j : Fin (r + 1), term j := by
        dsimp [bdR]; rw [Finset.sum_eq_single g (fun b _ hb ↦ by simp [hb]) (fun h ↦ by simp at h)]
        simp only [true_and]; rw [sum_finset_compl_card_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcc : ({j}ᶜᶜ : Finset (Fin (r + 1))) = {j} := compl_compl _
        have hcast : ∀ T : Finset (Fin (r + 1)), T = {j} →
            subsetEmbed T (laurentEvalVar (Fin.last (T.card + 1)) 1 (dF 0 (T.card + 1))) =
            subsetEmbed ({j} : Finset (Fin (r + 1)))
              (laurentEvalVar (Fin.last (({j} : Finset (Fin (r + 1))).card + 1)) 1
                (laurentDeriv 0 (catalanRecPoly 0 (({j} : Finset (Fin (r + 1))).card + 2)))) := by
          rintro _ rfl; rfl
        rw [hcast _ hcc, subsetEmbed_singleton_eval_last_witness03 j,
          subsetEmbed_compl_singleton j (dF g), mul_comm]
      rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [two_smul, mul_add, mul_assoc]
  have hint_eq : quadPrefactor m * (intL + intR) +
      (-1 / 8 : ℚ) • ((laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) *
        (quadPrefactor m * splitRawSum g m)) =
      dilatonDerivOp c (quadPrefactor m * splitRawSum g m) := by
    dsimp [intL, intR]; rw [splitRawSum]
    simp only [mul_add, Finset.mul_sum, Finset.smul_sum, dilatonDerivOp_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs with hsp
    · have hg₁le : g₁ ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
      have hcard := card_add_card_compl_fin J
      have hc : (2 * (g₁ : ℚ) - 2 + ((J.card + 1 : ℕ) : ℚ)) +
          (2 * ((g - g₁ : ℕ) : ℚ) - 2 + ((Jᶜ.card + 1 : ℕ) : ℚ)) = c - 1 := by
        dsimp [c]
        have h1 : ((g - g₁ : ℕ) : ℚ) = (g : ℚ) - (g₁ : ℚ) := Nat.cast_sub hg₁le
        have h2 : (J.card : ℚ) + (Jᶜ.card : ℚ) = (m : ℚ) := by exact_mod_cast hcard
        rw [h1]; push_cast; linarith
      rw [← mul_add, subsetEmbed_mul_dilaton_rhs, hc, dilatonDerivOp_quadPrefactor_mul]
    · simp
  rw [map_mul, laurentEvalVar_last_quadPrefactor, hsum_eval, mul_add,
    add_right_comm (quadPrefactor m * (intL + intR)), hint_eq, hbd_eq]

/-! ### 4. Public Main Theorems -/

/-- **Multivariate Dilaton equation** for the recursive higher-genus Catalan Laurent polynomials:
for every stable pair `(g, n)` with `n > 0` and `2g + n > 2`, evaluating the last variable of
`catalanRecPoly g (n + 1)` at `1` yields
`(2g - 2 + n) • catalanRecPoly g n - (1 / 2) • ∑ i, laurentEulerDeriv i (catalanRecPoly g n)`. -/
theorem laurentEvalVar_last_one_catalanRecPoly {g n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n) :
    laurentEvalVar (Fin.last n) 1 (catalanRecPoly g (n + 1)) =
      (2 * (g : ℚ) - 2 + (n : ℚ)) • catalanRecPoly g n -
        (1 / 2 : ℚ) • ∑ i : Fin n, laurentEulerDeriv i (catalanRecPoly g n) := by
  suffices ∀ k g n, 2 * g + n = k → 0 < n → 2 < 2 * g + n →
      laurentEvalVar (Fin.last n) 1 (catalanRecPoly g (n + 1)) =
        (2 * (g : ℚ) - 2 + (n : ℚ)) • catalanRecPoly g n -
          (1 / 2 : ℚ) • ∑ i : Fin n, laurentEulerDeriv i (catalanRecPoly g n) from
    this (2 * g + n) g n rfl hn hstab
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro g n hk hn hstab
    rcases n with _ | m
    · omega
    apply dilaton_eq_of_deriv_eq
    rw [catalanRecPoly_succ_deriv (by omega)]
    by_cases h3 : 2 * g + (m + 1) = 3
    · rcases g with _ | _ | g
      · have hm : m = 2 := by omega
        subst hm
        rw [catalanRecDeriv_eq, catalanRecPoly_zero_three]; dsimp only
        have hsplit0 : splitRawSum 0 3 = 0 :=
          Finset.sum_eq_zero fun g₁ hg₁ ↦ Finset.sum_eq_zero fun I _ ↦ by
            have hg₁0 : g₁ = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hg₁)
            have hcard := card_add_card_compl_fin I
            exact ite_eq_right_iff.mpr fun h ↦ by omega
        change laurentEvalVar (Fin.last 3) 1
            ((∑ k : Fin 3, mergeLaurentOp k (catalanRecPoly 0 3)) +
              (if 1 ≤ 0 then _ else 0) + quadPrefactor 3 * splitRawSum 0 3) = _
        rw [hsplit0, mul_zero, ite_eq_right_iff.mpr (by omega), add_zero, add_zero,
          Fin.sum_univ_three, map_add, map_add,
          show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
          show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          laurentEvalVar_last_mergeLaurentOp_castSucc (0 : Fin 2)
            (isOddOrConst_catalanRecPoly 0 3 0),
          laurentEvalVar_last_mergeLaurentOp_castSucc (1 : Fin 2)
            (isOddOrConst_catalanRecPoly 0 3 0),
          show Fin.last 3 = (2 : Fin 3).succ from rfl,
          laurentEvalVar_one_mergeLaurentOp (2 : Fin 3) (isOddOrConst_catalanRecPoly 0 3 0),
          catalanRecPoly_zero_three, show (2 * ((0 : ℕ) : ℚ) - 2 + ((2 + 1 : ℕ) : ℚ)) = 1 by
            norm_num]
        exact witness03_dilaton_deriv_id
      · have hm : m = 0 := by omega
        subst hm
        rw [catalanRecDeriv_eq, catalanRecPoly_one_one]; dsimp only
        have hsplit0 : splitRawSum 1 1 = 0 :=
          Finset.sum_eq_zero fun g₁ hg₁ ↦ Finset.sum_eq_zero fun I _ ↦ by
            have hg₁le : g₁ ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg₁)
            have hcard := card_add_card_compl_fin I
            exact ite_eq_right_iff.mpr fun h ↦ by omega
        change laurentEvalVar (Fin.last 1) 1
            ((∑ k : Fin 1, mergeLaurentOp k (catalanRecPoly 1 1)) +
              (if 1 ≤ 1 then quadPrefactor 1 * diagFirstTwo
                (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly 0 3))) else 0) +
              quadPrefactor 1 * splitRawSum 1 1) = _
        rw [hsplit0, mul_zero, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
          Fin.sum_univ_one, map_add, map_mul, laurentEvalVar_last_quadPrefactor 0,
          laurentEvalVar_last_diagFirstTwo, show Fin.last 1 = (0 : Fin 1).succ from rfl,
          laurentEvalVar_one_mergeLaurentOp (0 : Fin 1) (isOddOrConst_catalanRecPoly 1 1 0),
          catalanRecPoly_one_one, catalanRecPoly_zero_three,
          show (2 * ((1 : ℕ) : ℚ) - 2 + ((0 + 1 : ℕ) : ℚ)) = 1 by norm_num]
        exact witness11_dilaton_deriv_id
      · omega
    · have hgt : 3 < 2 * g + (m + 1) := by omega
      rw [catalanRecPoly_succ_deriv hgt]
      set c : ℚ := 2 * (g : ℚ) - 2 + ((m + 1 : ℕ) : ℚ)
      set L0 : LaurentPoly (m + 1) := laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2
      set M_m : LaurentPoly (m + 1) :=
        match m with
        | 0 => 0
        | r + 1 => ∑ j : Fin (r + 1), mergeLaurentOp j (catalanRecPoly g (r + 1))
      set G_m : LaurentPoly (m + 1) := if 1 ≤ g then
        quadPrefactor m *
          diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 2))))
        else 0
      set G_m1 : LaurentPoly (m + 2) := if 1 ≤ g then
        quadPrefactor (m + 1) *
          diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 (catalanRecPoly (g - 1) (m + 3))))
        else 0
      set S_m : LaurentPoly (m + 1) := quadPrefactor m * splitRawSum g m
      set EM := ∑ j : Fin m, laurentEvalVar (Fin.last (m + 1)) 1
        (mergeLaurentOp j.castSucc (catalanRecPoly g (m + 1)))
      set EG := laurentEvalVar (Fin.last (m + 1)) 1 G_m1
      set ES := laurentEvalVar (Fin.last (m + 1)) 1 (quadPrefactor (m + 1) * splitRawSum g (m + 1))
      have hDm : catalanRecDeriv g m = M_m + G_m + S_m := by rw [catalanRecDeriv_eq]; rfl
      have hDm1 : catalanRecDeriv g (m + 1) =
          (∑ k : Fin (m + 1), mergeLaurentOp k (catalanRecPoly g (m + 1))) + G_m1 +
            quadPrefactor (m + 1) * splitRawSum g (m + 1) := by rw [catalanRecDeriv_eq]; rfl
      have hM_piece : EM + (-1 / 8 : ℚ) • (L0 * M_m) + splitBoundarySum g m =
          dilatonDerivOp c M_m := by
        cases m with
        | zero => simp [EM, M_m, splitBoundarySum]
        | succ r =>
          dsimp [EM, M_m, splitBoundarySum, dF, L0]
          rw [Finset.mul_sum, Finset.smul_sum, dilatonDerivOp_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [laurentEvalVar_last_mergeLaurentOp_castSucc j
              (isOddOrConst_catalanRecPoly g (r + 2) 0),
            ih (2 * g + (r + 1)) (by omega) g (r + 1) rfl (Nat.succ_pos r) (by omega),
            show (2 * (g : ℚ) - 2 + ((r + 1 : ℕ) : ℚ)) = c - 1 by dsimp [c]; push_cast; ring]
          exact dilatonDerivOp_mergeLaurentOp c j (isOddOrConst_catalanRecPoly g (r + 1) 0)
      have hG_piece : EG + (-1 / 8 : ℚ) • (L0 * G_m) = dilatonDerivOp c G_m := by
        dsimp [EG, G_m1, G_m, L0]; split_ifs with hg
        · rw [map_mul, laurentEvalVar_last_quadPrefactor, laurentEvalVar_last_diagFirstTwo,
            laurentEvalVar_last_deriv_zero_deriv_one,
            ih (2 * (g - 1) + (m + 2)) (by omega) (g - 1) (m + 2) rfl (Nat.succ_pos _) (by omega),
            show (2 * ((g - 1 : ℕ) : ℚ) - 2 + ((m + 2 : ℕ) : ℚ)) = c - 1 by
              dsimp [c]; rw [Nat.cast_sub hg]; push_cast; ring,
            diagFirstTwo_deriv_dilaton_rhs c, dilatonDerivOp_quadPrefactor_mul c]
        · simp
      have hS_piece : ES + (-1 / 8 : ℚ) • (L0 * S_m) =
          dilatonDerivOp c S_m + splitBoundarySum g m :=
        dilaton_ind_split_step hgt (fun g' n' hlt ↦ ih (2 * g' + n') (by omega) g' n' rfl)
      rw [hDm1, map_add, map_add, Fin.sum_univ_castSucc, map_add, map_sum]
      have hlast_ev :
          laurentEvalVar (Fin.last (m + 1)) 1
            (mergeLaurentOp (Fin.last m) (catalanRecPoly g (m + 1))) =
          (-1 / 8 : ℚ) • (L0 * M_m) + (-1 / 8 : ℚ) • (L0 * G_m) + (-1 / 8 : ℚ) • (L0 * S_m) := by
        rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl,
          laurentEvalVar_one_mergeLaurentOp (Fin.last m) (isOddOrConst_catalanRecPoly g (m + 1) 0),
          catalanRecPoly_succ_deriv hgt, hDm]
        dsimp [L0]; simp only [mul_add, smul_add]
      rw [hlast_ev, hDm, dilatonDerivOp_add, dilatonDerivOp_add]
      exact add_right_cancel (by
        calc (EM + ((-1 / 8 : ℚ) • (L0 * M_m) + (-1 / 8 : ℚ) • (L0 * G_m) +
                (-1 / 8 : ℚ) • (L0 * S_m)) + EG + ES) + splitBoundarySum g m
            = (EM + (-1 / 8 : ℚ) • (L0 * M_m) + splitBoundarySum g m) +
              (EG + (-1 / 8 : ℚ) • (L0 * G_m)) + (ES + (-1 / 8 : ℚ) • (L0 * S_m)) := by abel
          _ = (dilatonDerivOp c M_m + dilatonDerivOp c G_m + dilatonDerivOp c S_m) +
                splitBoundarySum g m := by rw [hM_piece, hG_piece, hS_piece]; abel)

/-- **Evaluation-at-one Dilaton recursion**: for every stable pair `(g, n)` with `n > 0` and
`2g + n > 2`, `F_{g, n + 1}(1, ..., 1) = (2g - 2 + n) * F_{g, n}(1, ..., 1)`. -/
theorem evalLaurentAtOne_catalanRecPoly_succ {g n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n) :
    evalLaurentAtOne (catalanRecPoly g (n + 1)) =
      (2 * (g : ℚ) - 2 + (n : ℚ)) * evalLaurentAtOne (catalanRecPoly g n) := by
  rw [← evalLaurentAtOne_laurentEvalVar_one (Fin.last n),
    laurentEvalVar_last_one_catalanRecPoly hn hstab]
  simp [map_sub, map_smul, map_sum, evalLaurentAtOne_laurentEulerDeriv]

/-- **Genus-$0$ Harer--Zagier Euler-characteristic evaluation**: for all `n ≥ 3`,
`F_{0, n}(1, ..., 1) = (-1)^n * χ(M_{0, n})`. -/
theorem evalLaurentAtOne_catalanRecPoly_zero {n : ℕ} (hn : 3 ≤ n) :
    evalLaurentAtOne (catalanRecPoly 0 n) = (-1 : ℚ) ^ n * moduliCurveEulerChar 0 n := by
  induction n, hn using Nat.le_induction with
  | base => rw [catalanRecPoly_zero_three, evalLaurentAtOne_laurentWitness03]
  | succ k hk ih =>
    rw [evalLaurentAtOne_catalanRecPoly_succ (by omega) (by omega), ih,
      moduliCurveEulerChar_succ_right (by omega), pow_succ]
    ring

/-- **Higher-genus reduction to `n = 1`**: for `g ≥ 1` and `n ≥ 1`, the Euler-characteristic
evaluation `F_{g, n}(1, ..., 1) = (-1)^n * χ(M_{g, n})` follows from the one-pointed case
`n = 1`. -/
theorem evalLaurentAtOne_catalanRecPoly_of_one {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n)
    (h1 : evalLaurentAtOne (catalanRecPoly g 1) = (-1 : ℚ) ^ 1 * moduliCurveEulerChar g 1) :
    evalLaurentAtOne (catalanRecPoly g n) = (-1 : ℚ) ^ n * moduliCurveEulerChar g n := by
  induction n, hn using Nat.le_induction with
  | base => exact h1
  | succ k hk ih =>
    have hstab : 2 < 2 * g + k := by omega
    rw [evalLaurentAtOne_catalanRecPoly_succ (by omega) hstab, ih,
      moduliCurveEulerChar_succ_right hstab, pow_succ]
    ring

end PaperLib.CellGraph
