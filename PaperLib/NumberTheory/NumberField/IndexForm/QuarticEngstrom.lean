/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.NumberField.IndexForm.FieldIndex

import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Engstrom's Theorem for Quartic Number Fields

For any quartic number field $K$ ($[K : \mathbb{Q}] = 4$), Engstrom's theorem determines the exact
$p$-adic valuation $v_p(i(K))$ of the intrinsic field index $i(K)$ from the splitting type of the
rational prime $p$ in $\mathcal{O}_K$:
* For $p \ge 5$, $p \nmid i(K)$ ($v_p(i(K)) = 0$).
* For $p = 3$, $3 \mid i(K)$ iff $(3)$ splits completely into four primes of residue degree $1$;
  in that case $v_3(i(K)) = 1$, so $v_3(i(K)) \le 1$.
* For $p = 2$, $v_2(i(K)) = 2$ iff $P_1 = 4$, $v_2(i(K)) = 1$ iff $P_1 = 3$ or $P_2 = 2$, and
  $v_2(i(K)) = 0$ otherwise ($P_1 \le 2$ and $P_2 \le 1$).
Consequently, $i(K) \mid 12$ for every quartic number field $K$, so
$i(K) \in \{1, 2, 3, 4, 6, 12\}$.

## Main declarations

* `PaperLib.NumberField.sum_primesOver_ramification_inertia_eq_four`: degree-$4$
  ramification--inertia sum identity
  $\sum_{\mathfrak{P} \mid p} e_{\mathfrak{P}} f_{\mathfrak{P}} = 4$.
* `PaperLib.NumberField.ncard_primesOverOfInertiaDeg_le_four_div`: degree-$4$ bound
  $d \cdot P_d \le 4$.
* `PaperLib.NumberField.ncard_monicIrreduciblesOfDegree_zmod_two_one`,
  `PaperLib.NumberField.ncard_monicIrreduciblesOfDegree_zmod_two_two`,
  `PaperLib.NumberField.ncard_monicIrreduciblesOfDegree_zmod_three_one`,
  `PaperLib.NumberField.monicIrreduciblesOfDegree_zmod_bounds_of_five_le`: exact counts and
  lower bounds for monic irreducibles over $\mathbb{F}_p$.
* `PaperLib.NumberField.padicValNat_fieldIndex_eq_zero_of_five_le`: $v_p(i(K)) = 0$ for
  $p \ge 5$.
* `PaperLib.NumberField.three_dvd_fieldIndex_iff`,
  `PaperLib.NumberField.padicValNat_three_fieldIndex_eq`,
  `PaperLib.NumberField.padicValNat_three_fieldIndex_le_one`: characterization of $v_3(i(K))$.
* `PaperLib.NumberField.two_dvd_fieldIndex_iff`,
  `PaperLib.NumberField.padicValNat_two_fieldIndex_eq_two_iff`,
  `PaperLib.NumberField.padicValNat_two_fieldIndex_eq_one_iff`,
  `PaperLib.NumberField.padicValNat_two_fieldIndex_eq_zero_iff`,
  `PaperLib.NumberField.padicValNat_two_fieldIndex_le_two`: characterization of $v_2(i(K))$.
* `PaperLib.NumberField.fieldIndex_dvd_twelve`,
  `PaperLib.NumberField.fieldIndex_mem_of_finrank_eq_four`: Engstrom's global divisibility theorem
  $i(K) \mid 12$ for quartic number fields.
* `PaperLib.NumberField.finrank_cyclotomicField_five`,
  `PaperLib.NumberField.fieldIndex_cyclotomicField_five`: concrete quartic witness
  $\mathbb{Q}(\zeta_5)$ with $i(\mathbb{Q}(\zeta_5)) = 1$.
-/

public section

open scoped NumberField
open Ideal Polynomial TauCeti.NumberField

namespace PaperLib.NumberField

/-! ### Degree-4 splitting bounds and finite-field irreducible counts -/

section SplittingBounds

variable {K : Type*} [Field K] [_root_.NumberField K]

private lemma span_natCast_isPrime (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero) |>.mpr
    (Nat.prime_iff_prime_int.mp hp.out)

/-- For any rational prime `p` in a quartic number field `K`, the sum of `e(P) * f(P)` over all
prime ideals `P` of `𝓞 K` lying over `p` equals `4`. -/
theorem sum_primesOver_ramification_inertia_eq_four
    (hdeg : Module.finrank ℚ K = 4) (p : ℕ) [Fact p.Prime] :
    ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ = 4 := by
  have := span_natCast_isPrime p
  rw [Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K),
    _root_.NumberField.RingOfIntegers.rank K, hdeg]

/-- In a quartic number field `K`, `d` times the number of primes of `𝓞 K` above a rational
prime `p` with residue degree `d` is at most `4`. -/
theorem ncard_primesOverOfInertiaDeg_le_four_div
    (hdeg : Module.finrank ℚ K = 4) (p : ℕ) [Fact p.Prime] (d : ℕ) :
    d * (primesOverOfInertiaDeg K p d).ncard ≤ 4 := by
  classical
  have := span_natCast_isPrime p; let s := (primesOverOfInertiaDeg K p d).toFinset
  have hsub : (primesOverOfInertiaDeg K p d).ncard * d ≤
      ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := calc
    (primesOverOfInertiaDeg K p d).ncard * d = s.card * d := by rw [Set.ncard_eq_toFinset_card']
    _ = ∑ _P ∈ s, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ P ∈ s, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := Finset.sum_le_sum fun P hP ↦ by
      rw [(mem_primesOverOfInertiaDeg_iff p).mp ((Set.mem_toFinset).mp hP)]
      exact Nat.le_mul_of_pos_left d (Ideal.ramificationIdx_pos ℤ P.1)
    _ ≤ ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [mul_comm]; exact hsub.trans_eq (sum_primesOver_ramification_inertia_eq_four hdeg p)

private lemma ncard_monicIrreduciblesOfDegree_zmod_one (p : ℕ) [Fact p.Prime] :
    (monicIrreduciblesOfDegree (ZMod p) 1).ncard = p := by
  rw [Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod]

private lemma two_le_ncard_monicIrreduciblesOfDegree_zmod_two
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    2 ≤ (monicIrreduciblesOfDegree (ZMod p) 2).ncard := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  let f₁ : (ZMod p)[X] := X ^ 2 - C a; let f₂ : (ZMod p)[X] := (X - 1) ^ 2 - C a
  have hf₁d : f₁.natDegree = 2 := by dsimp only [f₁]; compute_degree!
  have hf₂d : f₂.natDegree = 2 := by dsimp only [f₂]; compute_degree!
  have hf₁irr : Irreducible f₁ := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hf₁d]; decide) fun x hx ↦ ha ⟨x, by
      simp only [f₁, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx; linear_combination -hx⟩
  have hf₂irr : Irreducible f₂ := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hf₂d]; decide) fun x hx ↦ ha ⟨x - 1, by
      simp only [f₂, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, sub_eq_zero] at hx
      linear_combination -hx⟩
  have hne : f₁ ≠ f₂ := fun h ↦ by
    have hc := congrArg (fun g : (ZMod p)[X] ↦ g.coeff 1) h
    rw [show f₂ = X ^ 2 - C (2 : ZMod p) * X + C (1 - a) by
      simp only [f₂, map_sub, map_one, map_ofNat]; ring] at hc
    simp only [f₁, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hc
    norm_num at hc; exact Ring.two_ne_zero hchar hc
  have hsub : ({f₁, f₂} : Set (ZMod p)[X]) ⊆ monicIrreduciblesOfDegree (ZMod p) 2 := by
    rintro g (rfl | rfl)
    · exact mem_monicIrreduciblesOfDegree_iff.mpr ⟨by dsimp only [f₁]; monicity!, hf₁irr, hf₁d⟩
    · exact mem_monicIrreduciblesOfDegree_iff.mpr ⟨by dsimp only [f₂]; monicity!, hf₂irr, hf₂d⟩
  calc 2 = ({f₁, f₂} : Set (ZMod p)[X]).ncard := (Set.ncard_pair hne).symm
    _ ≤ (monicIrreduciblesOfDegree (ZMod p) 2).ncard :=
      Set.ncard_le_ncard hsub (finite_monicIrreduciblesOfDegree (ZMod p) 2)

private lemma one_le_ncard_monicIrreduciblesOfDegree_zmod
    (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    1 ≤ (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
  obtain ⟨f, hmon, hirr, hdeg⟩ := TauCeti.exists_monic_irreducible_natDegree_eq (ZMod p) d hd
  rw [← Set.ncard_singleton f]
  exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr
    (mem_monicIrreduciblesOfDegree_iff.mpr ⟨hmon, hirr, hdeg⟩))
    (finite_monicIrreduciblesOfDegree (ZMod p) d)

private lemma ncard_primesOverOfInertiaDeg_le_of_three_le
    (hdeg : Module.finrank ℚ K = 4) (p : ℕ) [Fact p.Prime] {d : ℕ} (hd3 : 3 ≤ d) :
    (primesOverOfInertiaDeg K p d).ncard ≤ (monicIrreduciblesOfDegree (ZMod p) d).ncard := by
  have hdiv := ncard_primesOverOfInertiaDeg_le_four_div hdeg p d
  rcases Nat.lt_or_ge d 5 with hd5 | hd5
  · interval_cases d
    · exact (show (primesOverOfInertiaDeg K p 3).ncard ≤ 1 by omega).trans
        (one_le_ncard_monicIrreduciblesOfDegree_zmod p (by decide))
    · exact (show (primesOverOfInertiaDeg K p 4).ncard ≤ 1 by omega).trans
        (one_le_ncard_monicIrreduciblesOfDegree_zmod p (by decide))
  · have : (primesOverOfInertiaDeg K p d).ncard = 0 := by nlinarith
    rw [this]; exact Nat.zero_le _

/-- There are exactly `2` monic irreducible polynomials of degree `1` over `𝔽_2`. -/
theorem ncard_monicIrreduciblesOfDegree_zmod_two_one :
    (monicIrreduciblesOfDegree (ZMod 2) 1).ncard = 2 :=
  ncard_monicIrreduciblesOfDegree_zmod_one 2

/-- There is a unique monic irreducible polynomial of degree `2` over `𝔽_2`, namely
`X ^ 2 + X + 1`. -/
theorem ncard_monicIrreduciblesOfDegree_zmod_two_two :
    (monicIrreduciblesOfDegree (ZMod 2) 2).ncard = 1 := by
  have hirr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 by compute_degree!]; decide)
      fun x hx ↦ by
        simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one] at hx
        fin_cases x <;> exact absurd hx (by decide)
  have heq : monicIrreduciblesOfDegree (ZMod 2) 2 = {X ^ 2 + X + 1} := by
    ext g; rw [mem_monicIrreduciblesOfDegree_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hg, hgirr, hgdeg⟩ ↦ ?_, fun h ↦ h ▸ ⟨by monicity!, hirr, by compute_degree!⟩⟩
    have hquad : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
      have hs := Polynomial.as_sum_range_C_mul_X_pow g
      rw [hgdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
      have hc2 : g.coeff 2 = 1 := by simpa [hgdeg] using hg.coeff_natDegree
      simp only [hc2, pow_zero, mul_one, pow_one, C_1, one_mul] at hs; linear_combination hs
    have hroot : ∀ a : ZMod 2, g.eval a ≠ 0 := fun a ha ↦ by
      rcases hgirr.dvd_iff.mp (Polynomial.dvd_iff_isRoot.mpr ha) with hu | ⟨u, hu⟩
      · exact Polynomial.not_isUnit_X_sub_C a hu
      · have hdg := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hg.ne_zero u.ne_zero, hgdeg,
          Polynomial.natDegree_X_sub_C] at hdg; omega
    have h10 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h10 (g.coeff 1) with h1 | h1 <;> rcases h10 (g.coeff 0) with h0 | h0
    · exfalso; apply hroot 0; rw [hquad, h1, h0]; simp
    · exfalso; apply hroot 1; rw [hquad, h1, h0]
      simp only [C_0, zero_mul, add_zero, C_1, eval_add, eval_pow, eval_X, eval_one]; decide
    · exfalso; apply hroot 0; rw [hquad, h1, h0]; simp
    · rw [hquad, h1, h0]; simp
  rw [heq, Set.ncard_singleton]

/-- There are exactly `3` monic irreducible polynomials of degree `1` over `𝔽_3`. -/
theorem ncard_monicIrreduciblesOfDegree_zmod_three_one :
    (monicIrreduciblesOfDegree (ZMod 3) 1).ncard = 3 :=
  ncard_monicIrreduciblesOfDegree_zmod_one 3

/-- For any prime `p ≥ 5`, the counts of monic irreducible polynomials over `𝔽_p` satisfy
`p ≤ N₁`, `2 ≤ N₂`, `1 ≤ N₃`, and `1 ≤ N₄`. -/
theorem monicIrreduciblesOfDegree_zmod_bounds_of_five_le {p : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) :
    p ≤ (monicIrreduciblesOfDegree (ZMod p) 1).ncard ∧
      2 ≤ (monicIrreduciblesOfDegree (ZMod p) 2).ncard ∧
      1 ≤ (monicIrreduciblesOfDegree (ZMod p) 3).ncard ∧
      1 ≤ (monicIrreduciblesOfDegree (ZMod p) 4).ncard := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨(ncard_monicIrreduciblesOfDegree_zmod_one p).ge,
    two_le_ncard_monicIrreduciblesOfDegree_zmod_two p (by omega),
    one_le_ncard_monicIrreduciblesOfDegree_zmod p (by decide),
    one_le_ncard_monicIrreduciblesOfDegree_zmod p (by decide)⟩

end SplittingBounds

/-! ### Primes `p ≥ 5` do not divide the field index -/

section FiveLe

variable {K : Type*} [Field K] [_root_.NumberField K]

/-- In a quartic number field `K`, no prime `p ≥ 5` divides `fieldIndex K`. -/
theorem not_dvd_fieldIndex_of_five_le (hdeg : Module.finrank ℚ K = 4)
    {p : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) : ¬ p ∣ fieldIndex K := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [not_dvd_fieldIndex_iff_forall_ncard_le]; intro d hd
  obtain ⟨h1, h2, -, -⟩ := monicIrreduciblesOfDegree_zmod_bounds_of_five_le hp5 hp
  have hdiv := ncard_primesOverOfInertiaDeg_le_four_div hdeg p d
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · interval_cases d <;> omega
  · exact ncard_primesOverOfInertiaDeg_le_of_three_le hdeg p hd3

/-- In a quartic number field `K`, `padicValNat p (fieldIndex K) = 0` for every prime `p ≥ 5`. -/
theorem padicValNat_fieldIndex_eq_zero_of_five_le (hdeg : Module.finrank ℚ K = 4)
    {p : ℕ} (hp5 : 5 ≤ p) (hp : p.Prime) : padicValNat p (fieldIndex K) = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (not_dvd_fieldIndex_of_five_le hdeg hp5 hp)

end FiveLe

/-! ### Prime-power index reduction and Dedekind Chinese remainder helpers -/

section PrimePowerIndexHelpers

private def zsmulSubmodule (A : Type*) [AddCommGroup A] (n : ℕ) : Submodule ℤ A :=
  LinearMap.range ((n : ℤ) • LinearMap.id)

private lemma mem_zsmulSubmodule_iff {A : Type*} [AddCommGroup A] (n : ℕ) (x : A) :
    x ∈ zsmulSubmodule A n ↔ ∃ a : A, n • a = x := by simp [zsmulSubmodule]

private lemma zsmulSubmodule_antitone {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ∣ n) :
    zsmulSubmodule A n ≤ zsmulSubmodule A m := fun _ hx ↦ by
  obtain ⟨a, rfl⟩ := (mem_zsmulSubmodule_iff n _).mp hx; obtain ⟨c, rfl⟩ := h
  exact (mem_zsmulSubmodule_iff m _).mpr ⟨c • a, by rw [smul_smul, mul_comm, ← smul_smul]⟩

private lemma card_quotient_dvd_of_le {A : Type*} [AddCommGroup A]
    {S T : Submodule ℤ A} (hST : T ≤ S) : Nat.card (A ⧸ S) ∣ Nat.card (A ⧸ T) := by
  rw [← Submodule.card_quotient_mul_card_quotient S T hST]; exact dvd_mul_left _ _

private lemma card_quotient_zsmul_prime_eq_pow (A : Type*) [AddCommGroup A] [Finite A]
    (p : ℕ) [hp : Fact p.Prime] : ∃ r : ℕ, Nat.card (A ⧸ zsmulSubmodule A p) = p ^ r := by
  classical
  let Q := A ⧸ zsmulSubmodule A p
  have hfinQ : Finite Q := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  let _ : Fintype Q := Fintype.ofFinite Q
  have hprime_dvd : ∀ q : ℕ, q.Prime → q ∣ Nat.card Q → q = p := fun q hq hqd ↦ by
    let _ : Fact q.Prime := ⟨hq⟩
    have hqd' : q ∣ Fintype.card Q := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hqd'
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hpx : p • Submodule.Quotient.mk a = (0 : Q) := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_zsmulSubmodule_iff]
      exact ⟨a, rfl⟩
    exact (Nat.dvd_prime hp.out).mp (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero hpx) |>.resolve_left
      hq.ne_one
  refine ⟨(Nat.card Q).factorization p, ?_⟩
  have hsupp : (Nat.card Q).factorization.support ⊆ {p} := fun q hq ↦ Finset.mem_singleton.mpr
    (hprime_dvd q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := Q)).ne']
  exact (Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ ↦ by simp)).trans (by simp)

private lemma pow_dvd_natCard_of_pow_dvd_aux :
    ∀ n : ℕ, ∀ (A : Type*) [AddCommGroup A] [Finite A], Nat.card A = n →
      ∀ (p : ℕ) [Fact p.Prime] (k : ℕ),
        p ^ k ∣ Nat.card A → p ^ k ∣ Nat.card (A ⧸ zsmulSubmodule A (p ^ k)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ hcard p hp k hdvd
    cases k with
    | zero => simp
    | succ m =>
      have hpA : p ∣ Nat.card A := (dvd_pow_self p (Nat.succ_ne_zero m)).trans hdvd
      let B := zsmulSubmodule A p; obtain ⟨r, hr⟩ := card_quotient_zsmul_prime_eq_pow A p
      have hr_pos : 1 ≤ r := by
        by_contra hr0; have hr0' : r = 0 := by omega
        rw [hr0', pow_zero, ← Submodule.cardQuot_apply, Submodule.cardQuot_eq_one_iff] at hr
        have hinj : Function.Injective (fun a : A ↦ p • a) := Finite.injective_iff_surjective.mpr
          fun x ↦ (mem_zsmulSubmodule_iff p x).mp (hr ▸ Submodule.mem_top)
        let _ : Fintype A := Fintype.ofFinite A
        have hpA' : p ∣ Fintype.card A := by rwa [← Nat.card_eq_fintype_card]
        obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpA'
        have hx0 : x ≠ 0 :=
          fun h0 ↦ hp.out.ne_one (by rw [h0, addOrderOf_zero] at hx; exact hx.symm)
        exact hx0 (hinj (by dsimp only; rw [← hx, addOrderOf_nsmul_eq_zero, nsmul_zero]))
      have hcard_mul : Nat.card B * Nat.card (A ⧸ B) = Nat.card A :=
        (Submodule.card_eq_card_quotient_mul_card B).symm
      have hB_lt : Nat.card B < n := by
        rw [← hcard, ← hcard_mul, hr]
        exact lt_mul_of_one_lt_right Nat.card_pos (one_lt_pow₀ hp.out.one_lt (by omega))
      have hquo_mul : Nat.card (B.map (zsmulSubmodule A (p ^ (m + 1))).mkQ) * Nat.card (A ⧸ B) =
          Nat.card (A ⧸ zsmulSubmodule A (p ^ (m + 1))) :=
        Submodule.card_quotient_mul_card_quotient B (zsmulSubmodule A (p ^ (m + 1)))
          (zsmulSubmodule_antitone (dvd_pow_self p (Nat.succ_ne_zero m)))
      have hmap_equiv :
          (B ⧸ zsmulSubmodule B (p ^ m)) ≃ₗ[ℤ] B.map (zsmulSubmodule A (p ^ (m + 1))).mkQ := by
        let φ : B →ₗ[ℤ] B.map (zsmulSubmodule A (p ^ (m + 1))).mkQ :=
          ((zsmulSubmodule A (p ^ (m + 1))).mkQ.comp B.subtype).codRestrict _ fun b ↦
            Submodule.mem_map_of_mem b.2
        have hker : LinearMap.ker φ = zsmulSubmodule B (p ^ m) := by
          ext ⟨x, hx⟩; rw [LinearMap.mem_ker, mem_zsmulSubmodule_iff, Subtype.ext_iff]
          change (zsmulSubmodule A (p ^ (m + 1))).mkQ x = 0 ↔ ∃ b : B, p ^ m • b = ⟨x, hx⟩
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_zsmulSubmodule_iff]
          refine ⟨fun ⟨a, ha⟩ ↦ ⟨⟨p • a, (mem_zsmulSubmodule_iff p _).mpr ⟨a, rfl⟩⟩,
            Subtype.ext (by change p ^ m • (p • a) = x; rw [smul_smul, ← pow_succ]; exact ha)⟩,
            fun ⟨⟨b, hb⟩, hbx⟩ ↦ ?_⟩
          obtain ⟨a, rfl⟩ := (mem_zsmulSubmodule_iff p b).mp hb
          have h := congrArg Subtype.val hbx; change p ^ m • (p • a) = x at h
          rw [smul_smul, ← pow_succ] at h; exact ⟨a, h⟩
        exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
          (φ.quotKerEquivOfSurjective fun ⟨_, hy⟩ ↦
            let ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy; ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
      rw [← hquo_mul, hr, Nat.card_congr hmap_equiv.toEquiv.symm]
      by_cases hm : m + 1 ≤ r
      · exact dvd_mul_of_dvd_right (pow_dvd_pow p hm) _
      · have hdvd' : p ^ (m + 1) ∣ Nat.card B * p ^ r := by rwa [← hr, hcard_mul]
        have hpow_split : p ^ (m + 1) = p ^ (m + 1 - r) * p ^ r := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow_split, Nat.mul_dvd_mul_iff_right (pow_pos hp.out.pos r)] at hdvd'
        have hB_dvd := (ih (Nat.card B) hB_lt B rfl p (m + 1 - r) hdvd').trans
          (card_quotient_dvd_of_le (zsmulSubmodule_antitone
            (pow_dvd_pow p (show m + 1 - r ≤ m by omega))))
        rw [hpow_split]; exact mul_dvd_mul hB_dvd dvd_rfl

private lemma pow_dvd_natCard_iff_dvd_quotient {A : Type*} [AddCommGroup A] [Finite A]
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    p ^ k ∣ Nat.card A ↔ p ^ k ∣ Nat.card (A ⧸ zsmulSubmodule A (p ^ k)) :=
  ⟨pow_dvd_natCard_of_pow_dvd_aux (Nat.card A) A rfl p k, fun h ↦ by
    rw [Submodule.card_eq_card_quotient_mul_card (zsmulSubmodule A (p ^ k))]
    exact dvd_mul_of_dvd_right h _⟩

private lemma pow_dvd_index_iff_pow_dvd_card_quotient
    {K : Type*} [Field K] [_root_.NumberField K] (θ : IntegralPrimitiveElement K)
    {p : ℕ} [Fact p.Prime] {k : ℕ} {R : Type*} [CommRing R]
    (e : 𝓞 K ⧸ Ideal.span {((p ^ k : ℕ) : 𝓞 K)} ≃+* R) :
    p ^ k ∣ θ.index ↔ p ^ k ∣ Nat.card (R ⧸ (Algebra.adjoin ℤ
      {e (Ideal.Quotient.mk (Ideal.span {((p ^ k : ℕ) : 𝓞 K)}) θ.1)}).toSubmodule) := by
  classical
  have hfin : Finite θ.Quotient := θ.finite_quotient
  let S : Submodule ℤ (𝓞 K) := θ.adjoin.toSubmodule
  let I : Ideal (𝓞 K) := Ideal.span {((p ^ k : ℕ) : 𝓞 K)}
  let T : Submodule ℤ (𝓞 K) := I.restrictScalars ℤ
  have hT_map : T.map S.mkQ = zsmulSubmodule θ.Quotient (p ^ k) := by
    ext q; rw [Submodule.mem_map, mem_zsmulSubmodule_iff]
    refine ⟨fun ⟨x, hx, hxq⟩ ↦ ?_, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx; refine ⟨S.mkQ y, ?_⟩; rw [← hxq]
      simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, nsmul_eq_mul, mul_comm, hy]
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective S q₀
      refine ⟨y * ((p ^ k : ℕ) : 𝓞 K), Ideal.mul_mem_left I y (Ideal.mem_span_singleton_self _),
        ?_⟩
      rw [← hq₀]
      simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, nsmul_eq_mul, mul_comm]
  let gAlg : 𝓞 K →ₐ[ℤ] R := (RingHom.toIntAlgHom e.toRingHom).comp (Ideal.Quotient.mkₐ ℤ I)
  have hgAlg_ker : LinearMap.ker gAlg.toLinearMap = T := by
    ext x; rw [LinearMap.mem_ker]; change e (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
    rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem]
  let f : (𝓞 K ⧸ T) ≃ₗ[ℤ] R :=
    (Submodule.quotEquivOfEq T (LinearMap.ker gAlg.toLinearMap) hgAlg_ker.symm).trans
      (gAlg.toLinearMap.quotKerEquivOfSurjective (e.surjective.comp Ideal.Quotient.mk_surjective))
  have hf_map : S.map (f.toLinearMap.comp T.mkQ) =
      (Algebra.adjoin ℤ {e (Ideal.Quotient.mk I θ.1)}).toSubmodule := by
    have hcomp : f.toLinearMap.comp T.mkQ = gAlg.toLinearMap := by ext x; rfl
    rw [hcomp]; change S.map gAlg.toLinearMap = _
    rw [← Subalgebra.map_toSubmodule, θ.adjoin_def, AlgHom.map_adjoin, Set.image_singleton]; rfl
  have hcard_eq : Nat.card (θ.Quotient ⧸ zsmulSubmodule θ.Quotient (p ^ k)) =
      Nat.card (R ⧸ (Algebra.adjoin ℤ {e (Ideal.Quotient.mk I θ.1)}).toSubmodule) := by
    rw [← hT_map]
    calc Nat.card (θ.Quotient ⧸ T.map S.mkQ) = Nat.card (𝓞 K ⧸ S ⊔ T) :=
          Nat.card_congr (Submodule.quotientQuotientEquivQuotientSup S T).toEquiv
      _ = Nat.card (𝓞 K ⧸ T ⊔ S) := by rw [sup_comm]
      _ = Nat.card ((𝓞 K ⧸ T) ⧸ S.map T.mkQ) :=
          (Nat.card_congr (Submodule.quotientQuotientEquivQuotientSup T S).toEquiv).symm
      _ = Nat.card (R ⧸ (S.map T.mkQ).map f.toLinearMap) :=
          Nat.card_congr (Submodule.Quotient.equiv _ _ f rfl).toEquiv
      _ = Nat.card (R ⧸ (Algebra.adjoin ℤ {e (Ideal.Quotient.mk I θ.1)}).toSubmodule) := by
          rw [← Submodule.map_comp, hf_map]
  rw [θ.index_def, pow_dvd_natCard_iff_dvd_quotient p k, hcard_eq]

private def zmodLiftQuotientHom {R : Type*} [CommRing R] (S : Submodule ℤ R)
    (q : ℕ) (x : R) (hx : (q : ℤ) • x ∈ S) : ZMod q →+ R ⧸ S :=
  ZMod.lift q ⟨(LinearMap.toSpanSingleton ℤ (R ⧸ S) (S.mkQ x)).toAddMonoidHom, by
    change (q : ℤ) • S.mkQ x = 0
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx⟩

private lemma zmodLiftQuotientHom_coe {R : Type*} [CommRing R] (S : Submodule ℤ R)
    (q : ℕ) (x : R) (hx : (q : ℤ) • x ∈ S) (a : ℤ) :
    zmodLiftQuotientHom S q x hx (a : ZMod q) = Submodule.Quotient.mk ((a : ℤ) • x) := by
  rw [zmodLiftQuotientHom, ZMod.lift_coe]
  change (a : ℤ) • S.mkQ x = S.mkQ ((a : ℤ) • x); rw [← map_zsmul]

private lemma not_pow_dvd_of_surjective_addMonoidHom {G R : Type*} [AddCommGroup G]
    [AddCommGroup R] (S : Submodule ℤ R) (f : G →+ R ⧸ S) (hf : Function.Surjective f)
    {p k : ℕ} (hndvd : ¬ p ^ k ∣ Nat.card G) : ¬ p ^ k ∣ Nat.card (R ⧸ S) := fun hdvd ↦
  hndvd (hdvd.trans (by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]
    exact f.ker.card_quotient_dvd_card))

private lemma card_quotient_dvd_of_liftQ_surjective {R G : Type*} [AddCommGroup R]
    [AddCommGroup G] (S : Submodule ℤ R) (ψ : R →+ G) (hker : S ≤ LinearMap.ker ψ.toIntLinearMap)
    (hsurj : Function.Surjective ψ) : Nat.card G ∣ Nat.card (R ⧸ S) := by
  let qψ := S.liftQ ψ.toIntLinearMap hker
  have hqψ : Function.Surjective qψ := fun z ↦ by
    obtain ⟨x, hx⟩ := hsurj z
    exact ⟨S.mkQ x, by
      dsimp only [qψ]
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, AddMonoidHom.coe_toIntLinearMap, hx]⟩
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker qψ),
    Nat.card_congr (qψ.quotKerEquivOfSurjective hqψ).toEquiv]
  exact dvd_mul_left _ _

private def piFinTwoRingEquiv (R : Fin 2 → Type*) [∀ i, Ring (R i)] :
    (∀ i, R i) ≃+* R 0 × R 1 where
  toFun f := (f 0, f 1); invFun x i := match i with | 0 => x.1 | 1 => x.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private def piFinThreeRingEquiv (R : Fin 3 → Type*) [∀ i, Ring (R i)] :
    (∀ i, R i) ≃+* R 0 × R 1 × R 2 where
  toFun f := (f 0, f 1, f 2); invFun x i := match i with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private lemma piFinTwoRingEquiv_apply (R : Fin 2 → Type*) [∀ i, Ring (R i)] (f : ∀ i, R i) :
    piFinTwoRingEquiv R f = (f 0, f 1) := rfl

private lemma piFinThreeRingEquiv_apply (R : Fin 3 → Type*) [∀ i, Ring (R i)] (f : ∀ i, R i) :
    piFinThreeRingEquiv R f = (f 0, f 1, f 2) := rfl

private lemma natCard_quotient_primesOver_eq_pow {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    Nat.card (𝓞 K ⧸ P.1) = p ^ P.1.inertiaDeg ℤ := by
  have hover := P.2.2
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.pow_inertiaDeg p P.1]

private lemma natCast_mem_pow_iff_le_ramificationIdx {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) (k : ℕ) :
    (p : 𝓞 K) ∈ P.1 ^ k ↔ k ≤ P.1.ramificationIdx ℤ := by
  have hpZ : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  have hmap_ne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hpZ
  have hmap_eq : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
    simp [Ideal.map_span]
  have hP0 : P.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.2
  have hover := P.2.2
  have hcnt := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
    (Ideal.span {(p : ℤ)}) P.1 hmap_ne
  rw [hmap_eq] at hcnt
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero k hP0) (hmap_eq ▸ hmap_ne),
    UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime hP0 P.2.1).irreducible,
    normalize_eq P.1, Multiset.nsmul_singleton, Multiset.le_iff_count]
  refine ⟨fun h ↦ by simpa [← hcnt] using h P.1, fun hk Q ↦ ?_⟩
  by_cases hQP : Q = P.1
  · subst hQP; simpa [← hcnt] using hk
  · simp [Multiset.count_replicate, Ne.symm hQP]

private lemma pow_notMem_pow_succ_of_notMem_sq {K : Type*} [Field K] [_root_.NumberField K]
    {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) (hPp : P.IsPrime) {ϖ : 𝓞 K}
    (hmem : ϖ ∈ P) (hnot : ϖ ∉ P ^ 2) (k : ℕ) : ϖ ^ k ∉ P ^ (k + 1) := by
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, hPp, hP0⟩
  have hϖ0 : ϖ ≠ 0 := fun h0 ↦ hnot (h0 ▸ Submodule.zero_mem _)
  have hle := (v.intValuation_le_pow_iff_mem ϖ 1).mpr (by simpa using hmem)
  have hgt : ¬ v.intValuation ϖ ≤ WithZero.exp (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, v.intValuation_le_pow_iff_mem ϖ 2]; exact hnot
  have hv1 : v.intValuation ϖ = WithZero.exp (-1 : ℤ) := by
    rw [v.intValuation_if_neg hϖ0] at hle hgt ⊢; rw [WithZero.exp_le_exp] at hle hgt
    have hn : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {ϖ})).factors = 1 := by
      omega
    rw [hn, Int.ofNat_one]
  intro hpow
  have hle_k := (v.intValuation_le_pow_iff_mem (ϖ ^ k) (k + 1)).mpr hpow
  rw [map_pow, hv1, ← WithZero.exp_nsmul, smul_neg, nsmul_one, WithZero.exp_le_exp] at hle_k; omega

private noncomputable def quotientPowEquivZMod {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (he : P.1.ramificationIdx ℤ = 1) (hf : P.1.inertiaDeg ℤ = 1) (k : ℕ) :
    𝓞 K ⧸ P.1 ^ k ≃+* ZMod (p ^ k) := by
  classical
  have hP0 : P.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) P.2
  have hmemP : (p : 𝓞 K) ∈ P.1 := by
    simpa using (natCast_mem_pow_iff_le_ramificationIdx P 1).mpr (he ▸ le_rfl)
  have hnotP2 : (p : 𝓞 K) ∉ P.1 ^ 2 := by
    rw [natCast_mem_pow_iff_le_ramificationIdx P 2, he]; decide
  have hmem_pk : ((p ^ k : ℕ) : 𝓞 K) ∈ P.1 ^ k := by
    rw [Nat.cast_pow]; exact Ideal.pow_mem_pow hmemP k
  have hcardQ : Nat.card (𝓞 K ⧸ P.1 ^ k) = p ^ k := by
    rw [← Submodule.cardQuot_apply, cardQuot_pow_of_prime hP0, Submodule.cardQuot_apply,
      natCard_quotient_primesOver_eq_pow P, hf, pow_one]
  let φ : ℤ →+* 𝓞 K ⧸ P.1 ^ k := (Ideal.Quotient.mk (P.1 ^ k)).comp (algebraMap ℤ (𝓞 K))
  have hker_le : Ideal.span {((p ^ k : ℕ) : ℤ)} ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      RingHom.coe_comp, Function.comp_apply, eq_intCast, Int.cast_natCast,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hmem_pk
  let ψ : ZMod (p ^ k) →+* 𝓞 K ⧸ P.1 ^ k :=
    (Ideal.Quotient.lift (Ideal.span {((p ^ k : ℕ) : ℤ)}) φ hker_le).comp
      (Int.quotientSpanNatEquivZMod (p ^ k)).symm.toRingHom
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro x hx
    have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
    let n : ℕ := x.val; have hn_lt : n < p ^ k := ZMod.val_lt x
    have hxn : (n : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
    have hn_mem : (n : 𝓞 K) ∈ P.1 ^ k := by
      have hx' : ψ (n : ZMod (p ^ k)) = 0 := hxn ▸ hx
      rw [map_natCast] at hx'; exact Ideal.Quotient.eq_zero_iff_mem.mp hx'
    by_cases hn0 : n = 0
    · rw [← hxn, hn0, Nat.cast_zero]
    · exfalso
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp.out).mp (Nat.gcd_dvd_right n (p ^ k))
      have hr_lt : r < k := by
        by_contra hge
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ((le_antisymm hr_le (not_lt.mp hge)) ▸
          hr_eq ▸ Nat.gcd_dvd_left n (p ^ k))).not_gt hn_lt
      have hg_mem : (Nat.gcd n (p ^ k) : 𝓞 K) ∈ P.1 ^ k := by
        have hbez : (Nat.gcd n (p ^ k) : 𝓞 K) = (n : 𝓞 K) * (Nat.gcdA n (p ^ k) : 𝓞 K) +
            ((p ^ k : ℕ) : 𝓞 K) * (Nat.gcdB n (p ^ k) : 𝓞 K) := by
          exact_mod_cast Nat.gcd_eq_gcd_ab n (p ^ k)
        rw [hbez]; exact (P.1 ^ k).add_mem ((P.1 ^ k).mul_mem_right _ hn_mem)
          ((P.1 ^ k).mul_mem_right _ hmem_pk)
      obtain ⟨c, hc⟩ := pow_dvd_pow p (Nat.le_pred_of_lt hr_lt)
      have hpred_mem : (p : 𝓞 K) ^ (k - 1) ∈ P.1 ^ k := by
        rw [show (p : 𝓞 K) ^ (k - 1) = (Nat.gcd n (p ^ k) : 𝓞 K) * (c : 𝓞 K) by
          rw [hr_eq]; exact_mod_cast hc]
        exact (P.1 ^ k).mul_mem_right _ hg_mem
      rw [show k = (k - 1) + 1 by omega] at hpred_mem
      exact pow_notMem_pow_succ_of_notMem_sq hP0 P.2.1 hmemP hnotP2 (k - 1) hpred_mem
  have : NeZero (p ^ k) := ⟨(pow_pos hp.out.pos k).ne'⟩
  exact (RingEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).mpr
    ⟨hψ_inj, by rw [Nat.card_zmod, hcardQ]⟩)).symm

private lemma quotientPowEquivZMod_mk {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (he : P.1.ramificationIdx ℤ = 1) (hf : P.1.inertiaDeg ℤ = 1) (k : ℕ) (a : ℤ) :
    quotientPowEquivZMod P he hf k (Ideal.Quotient.mk (P.1 ^ k) (a : 𝓞 K)) =
      (a : ZMod (p ^ k)) := by
  have : (Ideal.Quotient.mk (P.1 ^ k) (a : 𝓞 K)) = (a : 𝓞 K ⧸ P.1 ^ k) := by simp
  rw [this, map_intCast]

private noncomputable def quotientSpanPowEquivPi {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (m : ℕ) {ι : Type*} [Fintype ι]
    (eι : ι ≃ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (k : ι → ℕ) (hk : ∀ i, k i = m * (eι i).1.ramificationIdx ℤ) :
    𝓞 K ⧸ Ideal.span {((p ^ m : ℕ) : 𝓞 K)} ≃+* ∀ i : ι, 𝓞 K ⧸ (eι i).1 ^ k i := by
  have hpZ : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  have hpZm : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hprod : ∏ i : ι, (eι i).1 ^ k i = Ideal.span {((p ^ m : ℕ) : 𝓞 K)} := by
    have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : 𝓞 K)} := by simp [Ideal.map_span]
    have h1 := Ideal.map_algebraMap_eq_finsetProd_pow (S := ℤ) (R := 𝓞 K) hpZ; rw [hmap] at h1
    have h2 : Ideal.span {(p : 𝓞 K)} =
        ∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.1 ^ P.1.ramificationIdx ℤ := by
      rw [h1, ← Finset.prod_coe_sort]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ Set.mem_toFinset) _ _ fun _ ↦ rfl
    calc ∏ i : ι, (eι i).1 ^ k i
          = ∏ i : ι, ((eι i).1 ^ (eι i).1.ramificationIdx ℤ) ^ m :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hk i, ← pow_mul, mul_comm]
      _ = (∏ i : ι, (eι i).1 ^ (eι i).1.ramificationIdx ℤ) ^ m := by rw [Finset.prod_pow]
      _ = (∏ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.1 ^ P.1.ramificationIdx ℤ) ^ m :=
            congrArg (· ^ m) (Fintype.prod_equiv eι
              (fun i ↦ (eι i).1 ^ (eι i).1.ramificationIdx ℤ)
              (fun P ↦ P.1 ^ P.1.ramificationIdx ℤ) fun _ ↦ rfl)
      _ = (Ideal.span {(p : 𝓞 K)}) ^ m := by rw [← h2]
      _ = Ideal.span {((p ^ m : ℕ) : 𝓞 K)} := by rw [Ideal.span_singleton_pow, Nat.cast_pow]
  refine IsDedekindDomain.quotientEquivPiOfProdEq (Ideal.span {((p ^ m : ℕ) : 𝓞 K)})
    (fun i ↦ (eι i).1) k (fun i ↦ ?_) (fun i j hij heq ↦ hij (eι.injective (Subtype.ext heq)))
    hprod
  exact Ideal.prime_of_isPrime
    (Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) (eι i).2) (eι i).2.1

private lemma quotientSpanPowEquivPi_mk {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [Fact p.Prime] (m : ℕ) {ι : Type*} [Fintype ι]
    (eι : ι ≃ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (k : ι → ℕ) (hk : ∀ i, k i = m * (eι i).1.ramificationIdx ℤ) (x : 𝓞 K) (i : ι) :
    quotientSpanPowEquivPi m eι k hk (Ideal.Quotient.mk _ x) i =
      Ideal.Quotient.mk ((eι i).1 ^ k i) x := rfl

private lemma exists_integralPrimitiveElement_mod_pow
    {K : Type*} [Field K] [_root_.NumberField K]
    {p : ℕ} [hp : Fact p.Prime] (m : ℕ) {ι : Type*} [Finite ι]
    (eι : ι ≃ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (k : ι → ℕ) (hk : ∀ i, k i = m * (eι i).1.ramificationIdx ℤ) (t : ι → 𝓞 K) :
    ∃ θ : IntegralPrimitiveElement K, ∀ i : ι,
      Ideal.Quotient.mk ((eι i).1 ^ k i) θ.1 = Ideal.Quotient.mk _ (t i) := by
  classical
  have hcop : Pairwise fun i j : ι ↦ IsCoprime ((eι i).1 ^ k i) ((eι j).1 ^ k j) := fun i j hij ↦
    Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top (Ideal.IsMaximal.coprime_of_ne
      ((eι i).2.1.isMaximal
        (Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) (eι i).2))
      ((eι j).2.1.isMaximal
        (Ideal.ne_bot_of_mem_primesOver (by simpa using hp.out.ne_zero) (eι j).2))
      (Subtype.coe_injective.ne (eι.injective.ne hij))))
  obtain ⟨β, hβ⟩ := Ideal.exists_forall_sub_mem_ideal hcop t
  obtain ⟨γ⟩ := nonempty_integralPrimitiveElement K
  have hfin : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K
      (Field.exists_primitive_element ℚ K)
  let c : ℤ := (p ^ m : ℕ)
  let f : ℕ → IntermediateField ℚ K := fun r ↦
    IntermediateField.adjoin ℚ {((β + (c : 𝓞 K) * (r : 𝓞 K) * γ.1 : 𝓞 K) : K)}
  obtain ⟨r₁, r₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  let E := f r₁
  have h1 : ((β + (c : 𝓞 K) * (r₁ : 𝓞 K) * γ.1 : 𝓞 K) : K) ∈ E :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  have h2 : ((β + (c : 𝓞 K) * (r₂ : 𝓞 K) * γ.1 : 𝓞 K) : K) ∈ E := by
    change _ ∈ f r₁; rw [heq]; exact IntermediateField.mem_adjoin_simple_self ℚ _
  let q : ℚ := (c : ℚ) * ((r₁ : ℚ) - (r₂ : ℚ))
  have hq0 : q ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr
    (pow_ne_zero m hp.out.ne_zero))) (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
  have hdiff : q • (γ.1 : K) ∈ E := by
    rw [show q • (γ.1 : K) = ((β + (c : 𝓞 K) * (r₁ : 𝓞 K) * γ.1 : 𝓞 K) : K) -
        ((β + (c : 𝓞 K) * (r₂ : 𝓞 K) * γ.1 : 𝓞 K) : K) by
      simp only [q, Algebra.smul_def, map_add, map_sub, map_mul,
        _root_.NumberField.RingOfIntegers.coe_eq_algebraMap, map_intCast, map_natCast]; ring]
    exact E.sub_mem h1 h2
  have hγE : (γ.1 : K) ∈ E := by
    have hinv := E.mul_mem (E.algebraMap_mem q⁻¹) hdiff
    rwa [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul] at hinv
  have htop : E = ⊤ := top_unique <| by
    have hγtop : IntermediateField.adjoin ℚ {(γ.1 : K)} = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
        (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr γ.2
    rw [← hγtop, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hγE
  refine ⟨⟨β + (c : 𝓞 K) * (r₁ : 𝓞 K) * γ.1,
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp htop⟩, fun i ↦ ?_⟩
  rw [Ideal.Quotient.eq]
  have hmem_p : (p : 𝓞 K) ∈ (eι i).1 ^ (eι i).1.ramificationIdx ℤ :=
    (natCast_mem_pow_iff_le_ramificationIdx (eι i) _).mpr le_rfl
  have hmem_c : (c : 𝓞 K) ∈ (eι i).1 ^ k i := by
    rw [show (c : 𝓞 K) = (p : 𝓞 K) ^ m by simp [c], hk i, mul_comm, pow_mul]
    exact Ideal.pow_mem_pow hmem_p m
  rw [show β + (c : 𝓞 K) * (r₁ : 𝓞 K) * γ.1 - t i =
      (β - t i) + (c : 𝓞 K) * ((r₁ : 𝓞 K) * γ.1) by ring]
  exact Ideal.add_mem _ (hβ i) (Ideal.mul_mem_right _ _ hmem_c)

private lemma primesOver_all_inertiaDeg_eq {K : Type*} [Field K] [_root_.NumberField K]
    (hdeg : Module.finrank ℚ K = 4) (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hge : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P ∉ primesOverOfInertiaDeg K p d →
      4 < (primesOverOfInertiaDeg K p d).ncard * d +
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) :
    (∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.1.inertiaDeg ℤ = d) ∧
    Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) =
      (primesOverOfInertiaDeg K p d).ncard := by
  classical
  have := span_natCast_isPrime p; have hsum := sum_primesOver_ramification_inertia_eq_four hdeg p
  let s := (primesOverOfInertiaDeg K p d).toFinset
  have hs_ge : (primesOverOfInertiaDeg K p d).ncard * d ≤
      ∑ Q ∈ s, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := calc
    (primesOverOfInertiaDeg K p d).ncard * d = s.card * d := by rw [Set.ncard_eq_toFinset_card']
    _ = ∑ _Q ∈ s, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ Q ∈ s, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := Finset.sum_le_sum fun Q hQ ↦ by
      rw [(mem_primesOverOfInertiaDeg_iff p).mp ((Set.mem_toFinset).mp hQ)]
      exact Nat.le_mul_of_pos_left d (Ideal.ramificationIdx_pos ℤ Q.1)
  have hall : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P ∈ s := fun P ↦ by
    by_contra hP
    have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ (insert P s))
      (f := fun Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
        Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ)
    rw [Finset.sum_insert hP, hsum] at hle
    have hlt := hge P (fun h ↦ hP ((Set.mem_toFinset).mpr h)); omega
  have huniv : Finset.univ = s := (Finset.eq_univ_of_forall hall).symm
  refine ⟨fun P ↦ (mem_primesOverOfInertiaDeg_iff p).mp ((Set.mem_toFinset).mp (hall P)), ?_⟩
  rw [← Finset.card_univ, huniv, Set.ncard_eq_toFinset_card']

private lemma primesOver_unramified_equiv_of_ncard_mul_eq_four
    {K : Type*} [Field K] [_root_.NumberField K]
    (hdeg : Module.finrank ℚ K = 4) (p : ℕ) [Fact p.Prime] {d n : ℕ}
    (hn : (primesOverOfInertiaDeg K p d).ncard = n) (hd4 : n * d = 4) :
    (∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.ramificationIdx ℤ = 1 ∧ P.1.inertiaDeg ℤ = d) ∧
    Nonempty (Fin n ≃ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := by
  classical
  have := span_natCast_isPrime p; have hsum := sum_primesOver_ramification_inertia_eq_four hdeg p
  obtain ⟨hall_f, hcard⟩ := primesOver_all_inertiaDeg_eq hdeg p fun P _ ↦ by
    have := Nat.mul_pos (Ideal.ramificationIdx_pos ℤ P.1) (Ideal.inertiaDeg_pos P.1 ℤ)
    rw [hn, hd4]; omega
  have hcard_n : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = n := hcard.trans hn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hd4; cases hd4
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hd4; cases hd4
  refine ⟨fun P ↦ ⟨?_, hall_f P⟩, ⟨(Fintype.equivFinOfCardEq hcard_n).symm⟩⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ↦
      Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ) (Finset.mem_univ P)
  have herase : (n - 1) * d ≤ ∑ Q ∈ Finset.univ.erase P,
      Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := calc
    (n - 1) * d = (Finset.univ.erase P).card * d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ P), Finset.card_univ, hcard_n]
    _ = ∑ _Q ∈ Finset.univ.erase P, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ Q ∈ Finset.univ.erase P, Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
      Finset.sum_le_sum fun Q _ ↦ by
        rw [hall_f Q]; exact Nat.le_mul_of_pos_left d (Ideal.ramificationIdx_pos ℤ Q.1)
  have hge1 := Ideal.ramificationIdx_pos ℤ P.1
  have hsum_nd : (n - 1) * d + d = 4 := by
    rw [← Nat.succ_mul, Nat.sub_one, Nat.succ_pred_eq_of_pos hn_pos, hd4]
  rw [hsum, hall_f P] at hsplit
  exact (Nat.mul_right_cancel_iff hd_pos).mp (by nlinarith : P.1.ramificationIdx ℤ * d = 1 * d)

private lemma step_mem_pow_succ_of_inertiaDeg_two_one
    {K : Type*} [Field K] [_root_.NumberField K]
    (P : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) (hf : P.1.inertiaDeg ℤ = 1)
    {j : ℕ} (a y : 𝓞 K) (ha_mem : a ∈ P.1 ^ j) (ha_not : a ∉ P.1 ^ (j + 1))
    (hy : y ∈ P.1 ^ j) : ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ y - c • a ∈ P.1 ^ (j + 1) := by
  classical
  have hP0 : P.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simp) P.2
  have hcardP : Nat.card (𝓞 K ⧸ P.1) = 2 := by
    rw [natCard_quotient_primesOver_eq_pow P, hf, pow_one]
  have hfinP : Finite (𝓞 K ⧸ P.1) := Ideal.finiteQuotientOfFreeOfNeBot P.1 hP0
  let _ : Fintype (𝓞 K ⧸ P.1) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (𝓞 K ⧸ P.1)) = {0, 1} := by
    symm; exact Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair (zero_ne_one' _), ← Nat.card_eq_fintype_card, hcardP])
  obtain ⟨d, e', he', hde'⟩ := Ideal.exists_mul_add_mem_pow_succ hP0 a y ha_mem ha_not hy
  have hmem : Ideal.Quotient.mk P.1 d ∈ ({0, 1} : Finset (𝓞 K ⧸ P.1)) :=
    huniv ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Ideal.Quotient.eq_zero_iff_mem,
    ← map_one (Ideal.Quotient.mk P.1), Ideal.Quotient.eq] at hmem
  rcases hmem with hd | hd1
  · refine ⟨0, Or.inl rfl, ?_⟩; rw [zero_smul, sub_zero, ← hde']
    exact (P.1 ^ (j + 1)).add_mem (by rw [pow_succ]; exact Ideal.mul_mem_mul ha_mem hd) he'
  · refine ⟨1, Or.inr rfl, ?_⟩
    rw [one_smul, show y - a = a * (d - 1) + e' by linear_combination -hde']
    exact (P.1 ^ (j + 1)).add_mem (by rw [pow_succ]; exact Ideal.mul_mem_mul ha_mem hd1) he'

end PrimePowerIndexHelpers

/-! ### Characterization of the 3-adic valuation of the field index -/

section PrimeThree

variable {K : Type*} [Field K] [_root_.NumberField K]

/-- In a quartic number field `K`, `3 ∣ fieldIndex K` if and only if `(3)` splits completely into
`4` primes of residue degree `1` in `𝓞 K`. -/
theorem three_dvd_fieldIndex_iff (hdeg : Module.finrank ℚ K = 4) :
    3 ∣ fieldIndex K ↔ (primesOverOfInertiaDeg K 3 1).ncard = 4 := by
  constructor
  · intro hdvd; by_contra hne
    have hnot : ¬ 3 ∣ fieldIndex K := by
      rw [not_dvd_fieldIndex_iff_forall_ncard_le]; intro d hd
      have hdiv := ncard_primesOverOfInertiaDeg_le_four_div hdeg 3 d
      rcases Nat.lt_or_ge d 3 with hd3 | hd3
      · interval_cases d
        · rw [ncard_monicIrreduciblesOfDegree_zmod_three_one]; omega
        · exact (show (primesOverOfInertiaDeg K 3 2).ncard ≤ 2 by omega).trans
            (two_le_ncard_monicIrreduciblesOfDegree_zmod_two 3 (by decide))
      · exact ncard_primesOverOfInertiaDeg_le_of_three_le hdeg 3 hd3
    exact hnot hdvd
  · intro h4; rw [← isCommonIndexDivisor_iff_dvd_fieldIndex]
    exact isCommonIndexDivisor_of_ncard_lt_ncard 3 (d := 1)
      (by rw [ncard_monicIrreduciblesOfDegree_zmod_three_one, h4]; decide)

private lemma exists_not_nine_dvd_index_of_ncard_three_one_eq_four
    (hdeg : Module.finrank ℚ K = 4) (h4 : (primesOverOfInertiaDeg K 3 1).ncard = 4) :
    ∃ θ : IntegralPrimitiveElement K, ¬ 3 ^ 2 ∣ θ.index := by
  classical
  obtain ⟨hef, ⟨eι⟩⟩ := primesOver_unramified_equiv_of_ncard_mul_eq_four hdeg 3 h4 (by decide)
  let t : Fin 4 → 𝓞 K := fun i ↦ (i : ℤ)
  obtain ⟨θ, hθ⟩ := exists_integralPrimitiveElement_mod_pow 2 eι
    (fun _ ↦ 2) (fun i ↦ by rw [(hef (eι i)).1, mul_one]) t
  refine ⟨θ, ?_⟩
  let e := (quotientSpanPowEquivPi (p := 3) 2 eι
    (fun _ ↦ 2) (fun i ↦ by rw [(hef (eι i)).1, mul_one])).trans
    (RingEquiv.piCongrRight fun i ↦ quotientPowEquivZMod (eι i) (hef (eι i)).1 (hef (eι i)).2 2)
  rw [pow_dvd_index_iff_pow_dvd_card_quotient θ e]
  let v : Fin 4 → ZMod 9 := e (Ideal.Quotient.mk _ θ.1)
  have hv : v = fun i : Fin 4 ↦ (i : ZMod 9) := by
    ext i; simp only [v, e, RingEquiv.trans_apply, quotientSpanPowEquivPi_mk,
      RingEquiv.piCongrRight_apply]; rw [hθ i]; simp [t]
  let S := (Algebra.adjoin ℤ {v}).toSubmodule
  have hv_mem : ∀ k : ℕ, v ^ k ∈ S := fun k ↦ Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) k
  let u2 : Fin 4 → ZMod 9 := fun i ↦ if i = 2 then 1 else 0
  let u1 : Fin 4 → ZMod 9 := fun i ↦ if i = 1 then 1 else 0
  let u03 : Fin 4 → ZMod 9 := fun i ↦ if i = 0 ∨ i = 3 then 1 else 0
  have hu2 : u2 ∈ S := by
    rw [show u2 = (7 : ℤ) • (v ^ 3 - v ^ 2) by ext i; rw [hv]; fin_cases i <;> decide]
    exact S.smul_mem 7 (S.sub_mem (hv_mem 3) (hv_mem 2))
  have hu1 : u1 ∈ S := by
    rw [show u1 = v ^ 2 - (4 : ℤ) • u2 by ext i; rw [hv]; fin_cases i <;> decide]
    exact S.sub_mem (hv_mem 2) (S.smul_mem 4 hu2)
  have hu03 : u03 ∈ S := by
    rw [show u03 = 1 - u1 - u2 by ext i; fin_cases i <;> decide]
    exact S.sub_mem (S.sub_mem (Subalgebra.one_mem _) hu1) hu2
  let g3 : Fin 4 → ZMod 9 := fun i ↦ if i = 3 then 1 else 0
  have hg3 : (3 : ℤ) • g3 ∈ S := by
    rw [show (3 : ℤ) • g3 = v - u1 - (2 : ℤ) • u2 by ext i; rw [hv]; fin_cases i <;> decide]
    exact S.sub_mem (S.sub_mem (Algebra.subset_adjoin rfl : v ∈ S) hu1) (S.smul_mem 2 hu2)
  let φ := zmodLiftQuotientHom S 3 g3 hg3
  refine not_pow_dvd_of_surjective_addMonoidHom S φ (fun q ↦ ?_) (by rw [Nat.card_zmod]; decide)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
  refine ⟨(((x 3 - x 0).val : ℤ) : ZMod 3), ?_⟩
  dsimp only [φ]; rw [zmodLiftQuotientHom_coe, Submodule.Quotient.eq]
  rw [show ((x 3 - x 0).val : ℤ) • g3 - x =
      -(((x 0).val : ℤ) • u03 + ((x 1).val : ℤ) • u1 + ((x 2).val : ℤ) • u2) by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply]
    fin_cases i <;> simp [g3, u03, u1, u2, zsmul_eq_mul]]
  exact S.neg_mem (S.add_mem (S.add_mem (S.smul_mem _ hu03) (S.smul_mem _ hu1))
    (S.smul_mem _ hu2))

/-- In a quartic number field `K`, `padicValNat 3 (fieldIndex K)` is `1` if `(3)` splits
completely into `4` primes of residue degree `1`, and `0` otherwise. -/
theorem padicValNat_three_fieldIndex_eq (hdeg : Module.finrank ℚ K = 4) :
    padicValNat 3 (fieldIndex K) =
      if (primesOverOfInertiaDeg K 3 1).ncard = 4 then 1 else 0 := by
  have hp3 : Nat.Prime 3 := by decide
  by_cases h4 : (primesOverOfInertiaDeg K 3 1).ncard = 4
  · simp only [h4, ↓reduceIte]; rw [padicValNat_fieldIndex_eq_iff hp3 1]
    refine ⟨fun θ ↦ ?_, exists_not_nine_dvd_index_of_ncard_three_one_eq_four hdeg h4⟩
    rw [pow_one]; exact ((three_dvd_fieldIndex_iff hdeg).mpr h4).trans (fieldIndex_dvd_index θ)
  · simp only [h4, ↓reduceIte, Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (mt (three_dvd_fieldIndex_iff hdeg).mp h4)

/-- In a quartic number field `K`, `padicValNat 3 (fieldIndex K) ≤ 1`. -/
theorem padicValNat_three_fieldIndex_le_one (hdeg : Module.finrank ℚ K = 4) :
    padicValNat 3 (fieldIndex K) ≤ 1 := by
  rw [padicValNat_three_fieldIndex_eq hdeg]; split_ifs <;> omega

end PrimeThree

/-! ### Characterization of the 2-adic valuation of the field index -/

section PrimeTwo

variable {K : Type*} [Field K] [_root_.NumberField K]

private lemma ncard_two_one_add_two_mul_ncard_two_two_le_four
    (hdeg : Module.finrank ℚ K = 4) :
    (primesOverOfInertiaDeg K 2 1).ncard + 2 * (primesOverOfInertiaDeg K 2 2).ncard ≤ 4 := by
  classical
  have := span_natCast_isPrime 2; have hsum := sum_primesOver_ramification_inertia_eq_four hdeg 2
  let s1 := (primesOverOfInertiaDeg K 2 1).toFinset
  let s2 := (primesOverOfInertiaDeg K 2 2).toFinset
  have hdisj : Disjoint s1 s2 := Finset.disjoint_left.mpr fun P hP1 hP2 ↦ by
    rw [Set.mem_toFinset, mem_primesOverOfInertiaDeg_iff] at hP1 hP2; omega
  have hs1 : s1.card ≤ ∑ P ∈ s1, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := calc
    s1.card = ∑ _P ∈ s1, 1 := by simp
    _ ≤ ∑ P ∈ s1, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := Finset.sum_le_sum fun P hP ↦ by
      rw [(mem_primesOverOfInertiaDeg_iff 2).mp ((Set.mem_toFinset).mp hP), mul_one]
      exact Ideal.ramificationIdx_pos ℤ P.1
  have hs2 : 2 * s2.card ≤ ∑ P ∈ s2, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := calc
    2 * s2.card = ∑ _P ∈ s2, 2 := by simp [mul_comm]
    _ ≤ ∑ P ∈ s2, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := Finset.sum_le_sum fun P hP ↦ by
      rw [(mem_primesOverOfInertiaDeg_iff 2).mp ((Set.mem_toFinset).mp hP)]
      exact Nat.le_mul_of_pos_left 2 (Ideal.ramificationIdx_pos ℤ P.1)
  have hunion : ∑ P ∈ s1 ∪ s2, P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ ≤
      ∑ P : (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K),
        P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [Finset.sum_union hdisj, hsum] at hunion
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change s1.card + 2 * s2.card ≤ 4; omega

/-- In a quartic number field `K`, `2 ∣ fieldIndex K` if and only if either `4` primes above `2`
have residue degree `1`, `3` primes above `2` have residue degree `1`, or `2` primes above `2` have
residue degree `2`. -/
theorem two_dvd_fieldIndex_iff (hdeg : Module.finrank ℚ K = 4) :
    2 ∣ fieldIndex K ↔
      (primesOverOfInertiaDeg K 2 1).ncard = 4 ∨
        (primesOverOfInertiaDeg K 2 1).ncard = 3 ∨
        (primesOverOfInertiaDeg K 2 2).ncard = 2 := by
  have hbound := ncard_two_one_add_two_mul_ncard_two_two_le_four hdeg
  constructor
  · intro hdvd; by_contra hnone
    have hnot : ¬ 2 ∣ fieldIndex K := by
      rw [not_dvd_fieldIndex_iff_forall_ncard_le]; intro d hd
      rcases Nat.lt_or_ge d 3 with hd3 | hd3
      · interval_cases d
        · rw [ncard_monicIrreduciblesOfDegree_zmod_two_one]; omega
        · rw [ncard_monicIrreduciblesOfDegree_zmod_two_two]; omega
      · exact ncard_primesOverOfInertiaDeg_le_of_three_le hdeg 2 hd3
    exact hnot hdvd
  · rintro (h4 | h3 | h2) <;> rw [← isCommonIndexDivisor_iff_dvd_fieldIndex]
    · exact isCommonIndexDivisor_of_ncard_lt_ncard 2 (d := 1)
        (by rw [ncard_monicIrreduciblesOfDegree_zmod_two_one, h4]; decide)
    · exact isCommonIndexDivisor_of_ncard_lt_ncard 2 (d := 1)
        (by rw [ncard_monicIrreduciblesOfDegree_zmod_two_one, h3]; decide)
    · exact isCommonIndexDivisor_of_ncard_lt_ncard 2 (d := 2)
        (by rw [ncard_monicIrreduciblesOfDegree_zmod_two_two, h2]; decide)

private lemma four_dvd_index_of_ncard_two_one_eq_four
    (hdeg : Module.finrank ℚ K = 4) (h4 : (primesOverOfInertiaDeg K 2 1).ncard = 4)
    (θ : IntegralPrimitiveElement K) : 2 ^ 2 ∣ θ.index := by
  classical
  obtain ⟨hef, ⟨eι⟩⟩ := primesOver_unramified_equiv_of_ncard_mul_eq_four hdeg 2 h4 (by decide)
  let e := (quotientSpanPowEquivPi (p := 2) 2 eι
    (fun _ ↦ 2) (fun i ↦ by rw [(hef (eι i)).1, mul_one])).trans
    (RingEquiv.piCongrRight fun i ↦ quotientPowEquivZMod (eι i) (hef (eι i)).1 (hef (eι i)).2 2)
  rw [pow_dvd_index_iff_pow_dvd_card_quotient θ e]
  let v : Fin 4 → ZMod 4 := e (Ideal.Quotient.mk _ θ.1)
  let S := (Algebra.adjoin ℤ {v}).toSubmodule
  change 2 ^ 2 ∣ Nat.card ((Fin 4 → ZMod 4) ⧸ S)
  have hcoord : ∀ (y : Fin 4 → ZMod 4), y ∈ S →
      ∃ G : ℤ[X], ∀ k : Fin 4, y k = aeval (v k) G := fun y hy ↦ by
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval,
      AlgHom.mem_range] at hy
    obtain ⟨G, hG⟩ := hy; refine ⟨G, fun k ↦ ?_⟩
    have hhom := Polynomial.hom_eval₂ G (algebraMap ℤ (Fin 4 → ZMod 4))
      (Pi.evalRingHom (fun _ : Fin 4 ↦ ZMod 4) k) v
    have hcomp : (Pi.evalRingHom (fun _ : Fin 4 ↦ ZMod 4) k).comp
        (algebraMap ℤ (Fin 4 → ZMod 4)) = algebraMap ℤ (ZMod 4) := RingHom.ext_int _ _
    rw [← hG, aeval_def, aeval_def]
    change (Pi.evalRingHom (fun _ : Fin 4 ↦ ZMod 4) k) (eval₂ (algebraMap ℤ _) v G) = _
    rw [hhom, hcomp]; rfl
  by_cases hinj : Function.Injective v
  · have hbij := (Fintype.bijective_iff_injective_and_card v).mpr ⟨hinj, by decide⟩
    obtain ⟨i0, hi0⟩ := hbij.2 0; obtain ⟨i1, hi1⟩ := hbij.2 1
    obtain ⟨i2, hi2⟩ := hbij.2 2; obtain ⟨i3, hi3⟩ := hbij.2 3
    have hne : ∀ {a b : ZMod 4} {i j : Fin 4}, a ≠ b → v i = a → v j = b → i ≠ j :=
      fun hab hi hj hij ↦ hab (hi ▸ hj ▸ hij ▸ rfl)
    let cast2 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    let ψ : (Fin 4 → ZMod 4) →+ ZMod 2 × ZMod 2 :=
      { toFun x := (cast2 (x i0 - x i2), cast2 (x i1 - x i3))
        map_zero' := by simp
        map_add' x y := by ext <;> simp [map_sub, map_add, add_sub_add_comm] }
    have hker : S ≤ LinearMap.ker ψ.toIntLinearMap := by
      intro y hy; obtain ⟨G, hG⟩ := hcoord y hy
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap]
      have hcast_eq : ∀ a b : ZMod 4, cast2 a = cast2 b →
          cast2 (aeval a G - aeval b G) = 0 := fun a b hab ↦ by
        have hhom := Polynomial.hom_eval₂ G (algebraMap ℤ (ZMod 4)) cast2
        have hcomp : cast2.comp (algebraMap ℤ (ZMod 4)) = algebraMap ℤ (ZMod 2) :=
          RingHom.ext_int _ _
        rw [map_sub, sub_eq_zero, aeval_def, aeval_def, hhom a, hhom b, hcomp, hab]
      refine Prod.ext ?_ ?_
      · change cast2 (y i0 - y i2) = 0; rw [hG i0, hG i2]
        exact hcast_eq _ _ (by rw [hi0, hi2]; dsimp only [cast2]; decide)
      · change cast2 (y i1 - y i3) = 0; rw [hG i1, hG i3]
        exact hcast_eq _ _ (by rw [hi1, hi3]; dsimp only [cast2]; decide)
    have hsurj : Function.Surjective ψ := fun ⟨a, b⟩ ↦ by
      refine ⟨fun i ↦ if i = i0 then (a.val : ZMod 4) else if i = i1 then (b.val : ZMod 4) else 0,
        Prod.ext ?_ ?_⟩
      · have h02 := hne (by decide : (0 : ZMod 4) ≠ 2) hi0 hi2
        have h12 := hne (by decide : (1 : ZMod 4) ≠ 2) hi1 hi2
        simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h02.symm, h12.symm, ite_true,
          ite_false, sub_zero]
        exact (by dsimp only [cast2]; decide : ∀ t : ZMod 2, cast2 (t.val : ZMod 4) = t) a
      · have h01 := hne (by decide : (0 : ZMod 4) ≠ 1) hi0 hi1
        have h03 := hne (by decide : (0 : ZMod 4) ≠ 3) hi0 hi3
        have h13 := hne (by decide : (1 : ZMod 4) ≠ 3) hi1 hi3
        simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h01.symm, h03.symm, h13.symm,
          ite_true, ite_false, sub_zero]
        exact (by dsimp only [cast2]; decide : ∀ t : ZMod 2, cast2 (t.val : ZMod 4) = t) b
    simpa [Nat.card_prod, Nat.card_zmod] using card_quotient_dvd_of_liftQ_surjective S ψ hker hsurj
  · simp only [Function.not_injective_iff] at hinj; obtain ⟨i, j, hv_eq, hij⟩ := hinj
    let ψ : (Fin 4 → ZMod 4) →+ ZMod 4 :=
      { toFun x := x i - x j
        map_zero' := by simp
        map_add' x y := by simp [add_sub_add_comm] }
    have hker : S ≤ LinearMap.ker ψ.toIntLinearMap := by
      intro y hy; obtain ⟨G, hG⟩ := hcoord y hy
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap]
      change y i - y j = 0; rw [hG i, hG j, hv_eq, sub_self]
    simpa [Nat.card_zmod] using card_quotient_dvd_of_liftQ_surjective S ψ hker
      (fun z ↦ ⟨Pi.single i z, by simp [ψ, hij.symm]⟩)

private lemma exists_not_eight_dvd_index_of_ncard_two_one_eq_four
    (hdeg : Module.finrank ℚ K = 4) (h4 : (primesOverOfInertiaDeg K 2 1).ncard = 4) :
    ∃ θ : IntegralPrimitiveElement K, ¬ 2 ^ 3 ∣ θ.index := by
  classical
  obtain ⟨hef, ⟨eι⟩⟩ := primesOver_unramified_equiv_of_ncard_mul_eq_four hdeg 2 h4 (by decide)
  let t : Fin 4 → 𝓞 K := fun i ↦ (i : ℤ)
  obtain ⟨θ, hθ⟩ := exists_integralPrimitiveElement_mod_pow 3 eι
    (fun _ ↦ 3) (fun i ↦ by rw [(hef (eι i)).1, mul_one]) t
  refine ⟨θ, ?_⟩
  let e := (quotientSpanPowEquivPi (p := 2) 3 eι
    (fun _ ↦ 3) (fun i ↦ by rw [(hef (eι i)).1, mul_one])).trans
    (RingEquiv.piCongrRight fun i ↦ quotientPowEquivZMod (eι i) (hef (eι i)).1 (hef (eι i)).2 3)
  rw [pow_dvd_index_iff_pow_dvd_card_quotient θ e]
  let v : Fin 4 → ZMod 8 := e (Ideal.Quotient.mk _ θ.1)
  have hv : v = fun i : Fin 4 ↦ (i : ZMod 8) := by
    ext i; simp only [v, e, RingEquiv.trans_apply, quotientSpanPowEquivPi_mk,
      RingEquiv.piCongrRight_apply]; rw [hθ i]; simp [t]
  let S := (Algebra.adjoin ℤ {v}).toSubmodule
  have hv_mem : ∀ k : ℕ, v ^ k ∈ S := fun k ↦ Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) k
  let b2 : Fin 4 → ZMod 8 := fun i ↦ if i = 2 then 2 else 0
  let b3 : Fin 4 → ZMod 8 := fun i ↦ if i = 3 then 2 else 0
  let b1 : Fin 4 → ZMod 8 := fun i ↦ if i = 1 ∨ i = 3 then 1 else 0
  let b0 : Fin 4 → ZMod 8 := fun i ↦ if i = 0 ∨ i = 2 then 1 else 0
  have hb2 : b2 ∈ S := by
    rw [show b2 = v - v ^ 3 by ext i; rw [hv]; fin_cases i <;> decide]
    exact S.sub_mem (Algebra.subset_adjoin rfl : v ∈ S) (hv_mem 3)
  have hb3 : b3 ∈ S := by
    rw [show b3 = v ^ 3 - v ^ 2 + (2 : ℤ) • b2 by ext i; rw [hv]; fin_cases i <;> decide]
    exact S.add_mem (S.sub_mem (hv_mem 3) (hv_mem 2)) (S.smul_mem 2 hb2)
  have hb1 : b1 ∈ S := by
    rw [show b1 = v ^ 2 - (2 : ℤ) • b2 by ext i; rw [hv]; fin_cases i <;> decide]
    exact S.sub_mem (hv_mem 2) (S.smul_mem 2 hb2)
  have hb0 : b0 ∈ S := by
    rw [show b0 = 1 - b1 by ext i; fin_cases i <;> decide]
    exact S.sub_mem (Subalgebra.one_mem _) hb1
  let g2 : Fin 4 → ZMod 8 := fun i ↦ if i = 2 then 1 else 0
  let g3 : Fin 4 → ZMod 8 := fun i ↦ if i = 3 then 1 else 0
  have hg2 : (2 : ℤ) • g2 ∈ S := by rwa [show (2 : ℤ) • g2 = b2 by ext i; fin_cases i <;> decide]
  have hg3 : (2 : ℤ) • g3 ∈ S := by rwa [show (2 : ℤ) • g3 = b3 by ext i; fin_cases i <;> decide]
  let φ := (zmodLiftQuotientHom S 2 g2 hg2).coprod (zmodLiftQuotientHom S 2 g3 hg3)
  refine not_pow_dvd_of_surjective_addMonoidHom S φ (fun q ↦ ?_)
    (by rw [Nat.card_prod, Nat.card_zmod]; decide)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q
  refine ⟨((((x 2 - x 0).val : ℤ) : ZMod 2), (((x 3 - x 1).val : ℤ) : ZMod 2)), ?_⟩
  dsimp only [φ]
  rw [AddMonoidHom.coprod_apply, zmodLiftQuotientHom_coe, zmodLiftQuotientHom_coe,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  rw [show ((x 2 - x 0).val : ℤ) • g2 + ((x 3 - x 1).val : ℤ) • g3 - x =
      -(((x 0).val : ℤ) • b0 + ((x 1).val : ℤ) • b1) by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply]
    fin_cases i <;> simp [g2, g3, b0, b1, zsmul_eq_mul]]
  exact S.neg_mem (S.add_mem (S.smul_mem _ hb0) (S.smul_mem _ hb1))

private lemma primesOver_two_split_three_equiv
    (hdeg : Module.finrank ℚ K = 4) (h3 : (primesOverOfInertiaDeg K 2 1).ncard = 3) :
    ∃ eι : Fin 3 ≃ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K),
      (∀ P : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K), P.1.inertiaDeg ℤ = 1) ∧
      (eι 0).1.ramificationIdx ℤ = 2 ∧ (eι 1).1.ramificationIdx ℤ = 1 ∧
      (eι 2).1.ramificationIdx ℤ = 1 := by
  classical
  have := span_natCast_isPrime 2; have hsum := sum_primesOver_ramification_inertia_eq_four hdeg 2
  obtain ⟨hall_f, hcard⟩ := primesOver_all_inertiaDeg_eq hdeg 2 fun P hP ↦ by
    have hf2 : 2 ≤ P.1.inertiaDeg ℤ := by
      have hne1 : P.1.inertiaDeg ℤ ≠ 1 := fun h1 ↦ hP ((mem_primesOverOfInertiaDeg_iff 2).mpr h1)
      have := Ideal.inertiaDeg_pos P.1 ℤ; omega
    have := (Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ℤ P.1)).trans' hf2; rw [h3]; omega
  let e0 := (Fintype.equivFinOfCardEq (hcard.trans h3)).symm
  have he_sum : (e0 0).1.ramificationIdx ℤ + (e0 1).1.ramificationIdx ℤ +
      (e0 2).1.ramificationIdx ℤ = 4 := by
    have h := (Fintype.sum_equiv e0 (fun i ↦ (e0 i).1.ramificationIdx ℤ * (e0 i).1.inertiaDeg ℤ)
      (fun P ↦ P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) (fun _ ↦ rfl)).trans hsum
    simpa only [hall_f, mul_one, Fin.sum_univ_three] using h
  have h0p := Ideal.ramificationIdx_pos ℤ (e0 0).1
  have h1p := Ideal.ramificationIdx_pos ℤ (e0 1).1
  have h2p := Ideal.ramificationIdx_pos ℤ (e0 2).1
  rcases show (e0 0).1.ramificationIdx ℤ = 2 ∨ (e0 1).1.ramificationIdx ℤ = 2 ∨
      (e0 2).1.ramificationIdx ℤ = 2 by omega with h0 | h1 | h2
  · exact ⟨e0, hall_f, h0, by omega, by omega⟩
  · refine ⟨(Equiv.swap 0 1).trans e0, hall_f, by simpa using h1, ?_, ?_⟩
    · dsimp only [Equiv.trans_apply]; rw [Equiv.swap_apply_right]; omega
    · dsimp only [Equiv.trans_apply]; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      omega
  · refine ⟨(Equiv.swap 0 2).trans e0, hall_f, by simpa using h2, ?_, ?_⟩
    · dsimp only [Equiv.trans_apply]; rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      omega
    · dsimp only [Equiv.trans_apply]; rw [Equiv.swap_apply_right]; omega

private lemma exists_not_four_dvd_index_of_ncard_two_one_eq_three
    (hdeg : Module.finrank ℚ K = 4) (h3 : (primesOverOfInertiaDeg K 2 1).ncard = 3) :
    ∃ θ : IntegralPrimitiveElement K, ¬ 2 ^ 2 ∣ θ.index := by
  classical
  obtain ⟨eι, hall_f, he0, he1, he2⟩ := primesOver_two_split_three_equiv hdeg h3
  have hP0_ne : (eι 0).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simp) (eι 0).2
  have hP0_max : (eι 0).1.IsMaximal := (eι 0).2.1.isMaximal hP0_ne
  obtain ⟨π0, hπ0_mem, hπ0_not⟩ :=
    Ideal.exists_mem_pow_notMem_pow_succ (eι 0).1 hP0_ne hP0_max.ne_top 1
  rw [pow_one] at hπ0_mem
  let k : Fin 3 → ℕ := fun i ↦ if i = 0 then 4 else 2
  have hk : ∀ i : Fin 3, k i = 2 * (eι i).1.ramificationIdx ℤ := fun i ↦ by
    fin_cases i <;> simp [k, he0, he1, he2]
  let t : Fin 3 → 𝓞 K := ![π0, 0, 1]
  obtain ⟨θ, hθ⟩ := exists_integralPrimitiveElement_mod_pow 2 eι k hk t
  refine ⟨θ, ?_⟩
  let R0 := 𝓞 K ⧸ (eι 0).1 ^ 4
  let f1 := quotientPowEquivZMod (eι 1) he1 (hall_f (eι 1)) 2
  let f2 := quotientPowEquivZMod (eι 2) he2 (hall_f (eι 2)) 2
  let e : 𝓞 K ⧸ Ideal.span {((2 ^ 2 : ℕ) : 𝓞 K)} ≃+* R0 × ZMod 4 × ZMod 4 :=
    (quotientSpanPowEquivPi (p := 2) 2 eι k hk).trans
      ((piFinThreeRingEquiv _).trans ((RingEquiv.refl R0).prodCongr (f1.prodCongr f2)))
  rw [pow_dvd_index_iff_pow_dvd_card_quotient θ e]
  let ϖ : R0 := Ideal.Quotient.mk ((eι 0).1 ^ 4) π0
  let v : R0 × ZMod 4 × ZMod 4 := e (Ideal.Quotient.mk _ θ.1)
  have hv : v = (ϖ, 0, 1) := by
    have hθ0 := hθ 0; have hθ1 := hθ 1; have hθ2 := hθ 2
    simp only [k, Fin.isValue, t, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hθ0 hθ1 hθ2
    dsimp only [v, e]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, piFinThreeRingEquiv_apply,
      RingEquiv.prodCongr_apply, Prod.map_apply, RingEquiv.refl_apply,
      RingEquiv.prodCongr_apply, Prod.map_apply, quotientSpanPowEquivPi_mk,
      quotientSpanPowEquivPi_mk, quotientSpanPowEquivPi_mk]
    refine Prod.ext hθ0 (Prod.ext ?_ ?_)
    · change f1 (Ideal.Quotient.mk ((eι 1).1 ^ 2) θ.1) = 0
      rw [show Ideal.Quotient.mk ((eι 1).1 ^ 2) θ.1 = Ideal.Quotient.mk _ ((0 : ℤ) : 𝓞 K) from by
        simpa using hθ1]
      exact quotientPowEquivZMod_mk (eι 1) he1 (hall_f (eι 1)) 2 0
    · change f2 (Ideal.Quotient.mk ((eι 2).1 ^ 2) θ.1) = 1
      rw [show Ideal.Quotient.mk ((eι 2).1 ^ 2) θ.1 = Ideal.Quotient.mk _ ((1 : ℤ) : 𝓞 K) from by
        simpa using hθ2]
      rw [quotientPowEquivZMod_mk]; rfl
  have hϖ4 : ϖ ^ 4 = 0 := by
    change Ideal.Quotient.mk ((eι 0).1 ^ 4) (π0 ^ 4) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hπ0_mem 4
  let S := (Algebra.adjoin ℤ {v}).toSubmodule
  have hv_mem : ∀ m : ℕ, v ^ m ∈ S := fun m ↦ Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) m
  have he2_mem : ((0 : R0), (0 : ZMod 4), (1 : ZMod 4)) ∈ S :=
    (show ((0 : R0), (0 : ZMod 4), (1 : ZMod 4)) = v ^ 4 by rw [hv]; ext <;> simp [hϖ4]) ▸
      hv_mem 4
  have h110_mem : ((1 : R0), (1 : ZMod 4), (0 : ZMod 4)) ∈ S :=
    (show ((1 : R0), (1 : ZMod 4), (0 : ZMod 4)) = 1 - v ^ 4 by rw [hv]; ext <;> simp [hϖ4]) ▸
      S.sub_mem (Subalgebra.one_mem _) (hv_mem 4)
  have hϖ1 : (ϖ, (0 : ZMod 4), (0 : ZMod 4)) ∈ S :=
    (show (ϖ, (0 : ZMod 4), (0 : ZMod 4)) = v - v ^ 4 by rw [hv]; ext <;> simp [hϖ4]) ▸
      S.sub_mem (Algebra.subset_adjoin rfl : v ∈ S) (hv_mem 4)
  have hϖ2 : (ϖ ^ 2, (0 : ZMod 4), (0 : ZMod 4)) ∈ S :=
    (show (ϖ ^ 2, (0 : ZMod 4), (0 : ZMod 4)) = v ^ 2 - v ^ 4 by rw [hv]; ext <;> simp [hϖ4]) ▸
      S.sub_mem (hv_mem 2) (hv_mem 4)
  have hϖ3 : (ϖ ^ 3, (0 : ZMod 4), (0 : ZMod 4)) ∈ S :=
    (show (ϖ ^ 3, (0 : ZMod 4), (0 : ZMod 4)) = v ^ 3 - v ^ 4 by rw [hv]; ext <;> simp [hϖ4]) ▸
      S.sub_mem (hv_mem 3) (hv_mem 4)
  have h2_mem_P02 : (2 : 𝓞 K) ∈ (eι 0).1 ^ 2 := by
    simpa using (natCast_mem_pow_iff_le_ramificationIdx (eι 0) 2).mpr (by rw [he0])
  have h2_not_P03 : (2 : 𝓞 K) ∉ (eι 0).1 ^ 3 := by
    simpa using (natCast_mem_pow_iff_le_ramificationIdx (eι 0) 3).not.mpr (by rw [he0]; decide)
  have hπ2_not := pow_notMem_pow_succ_of_notMem_sq hP0_ne (eι 0).2.1 hπ0_mem hπ0_not 2
  have hπ3_not := pow_notMem_pow_succ_of_notMem_sq hP0_ne (eι 0).2.1 hπ0_mem hπ0_not 3
  have h2_sub_π2 : (2 : 𝓞 K) - π0 ^ 2 ∈ (eι 0).1 ^ 3 := by
    obtain ⟨c, rfl | rfl, hc⟩ := step_mem_pow_succ_of_inertiaDeg_two_one (eι 0) (hall_f (eι 0))
      (π0 ^ 2) 2 (Ideal.pow_mem_pow hπ0_mem 2) hπ2_not h2_mem_P02
    · exact absurd (by simpa only [zero_smul, sub_zero] using hc) h2_not_P03
    · simpa only [one_smul] using hc
  have h200_mem : ((2 : R0), (0 : ZMod 4), (0 : ZMod 4)) ∈ S := by
    obtain ⟨c, rfl | rfl, hc⟩ := step_mem_pow_succ_of_inertiaDeg_two_one (eι 0) (hall_f (eι 0))
      (π0 ^ 3) (2 - π0 ^ 2) (Ideal.pow_mem_pow hπ0_mem 3) hπ3_not h2_sub_π2
    · rw [show (2 : R0) = ϖ ^ 2 by
        symm; rw [show (2 : R0) = Ideal.Quotient.mk _ 2 from rfl,
          show ϖ ^ 2 = Ideal.Quotient.mk _ (π0 ^ 2) from rfl, eq_comm, Ideal.Quotient.eq]
        simpa only [zero_smul, sub_zero] using hc]
      exact hϖ2
    · rw [show (2 : R0) = ϖ ^ 2 + ϖ ^ 3 by
        symm; rw [show (2 : R0) = Ideal.Quotient.mk _ 2 from rfl,
          show ϖ ^ 2 + ϖ ^ 3 = Ideal.Quotient.mk _ (π0 ^ 2 + π0 ^ 3) from rfl, eq_comm,
          Ideal.Quotient.eq]
        simpa only [one_smul, sub_sub] using hc]
      convert S.add_mem hϖ2 hϖ3 using 1; simp [Prod.add_def]
  have h020_mem : ((0 : R0), (2 : ZMod 4), (0 : ZMod 4)) ∈ S := by
    convert S.sub_mem (S.smul_mem 2 h110_mem) h200_mem using 1
    ext1
    · change (0 : R0) = (2 : ℤ) • (1 : R0) - 2; simp [zsmul_eq_mul]
    · change ((2 : ZMod 4), (0 : ZMod 4)) = ((2 : ℤ) • 1 - 0, (2 : ℤ) • 0 - 0); decide
  have hspan_P0 : ∀ z : R0, ∃ c0 c1 c2 c3 : ℤ,
      z = (c0 : R0) + c1 • ϖ + c2 • ϖ ^ 2 + c3 • ϖ ^ 3 := fun z ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c0, -, hc0⟩ := step_mem_pow_succ_of_inertiaDeg_two_one (eι 0) (hall_f (eι 0))
      1 x (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      (by rw [zero_add, pow_one]; exact (Ideal.eq_top_iff_one _).not.mp hP0_max.ne_top)
      (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    obtain ⟨c1, -, hc1⟩ := step_mem_pow_succ_of_inertiaDeg_two_one (eι 0) (hall_f (eι 0))
      π0 _ (by rw [pow_one]; exact hπ0_mem) hπ0_not (by simpa [pow_one, smul_eq_mul] using hc0)
    obtain ⟨c2, -, hc2⟩ := step_mem_pow_succ_of_inertiaDeg_two_one (eι 0) (hall_f (eι 0))
      (π0 ^ 2) _ (Ideal.pow_mem_pow hπ0_mem 2) hπ2_not hc1
    obtain ⟨c3, -, hc3⟩ := step_mem_pow_succ_of_inertiaDeg_two_one (eι 0) (hall_f (eι 0))
      (π0 ^ 3) _ (Ideal.pow_mem_pow hπ0_mem 3) hπ3_not hc2
    refine ⟨c0, c1, c2, c3, ?_⟩
    rw [show (c0 : R0) + c1 • ϖ + c2 • ϖ ^ 2 + c3 • ϖ ^ 3 =
        Ideal.Quotient.mk ((eι 0).1 ^ 4) (c0 • 1 + c1 • π0 + c2 • π0 ^ 2 + c3 • π0 ^ 3) by
      simp [ϖ, map_add, map_pow, zsmul_eq_mul], Ideal.Quotient.eq]
    simpa [sub_sub] using hc3
  let g010 : R0 × ZMod 4 × ZMod 4 := (0, 1, 0)
  have hg010 : (2 : ℤ) • g010 ∈ S := by
    convert h020_mem using 1
    ext1
    · change (2 : ℤ) • (0 : R0) = 0; simp
    · change ((2 : ℤ) • (1 : ZMod 4), (2 : ℤ) • (0 : ZMod 4)) = ((2 : ZMod 4), (0 : ZMod 4))
      decide
  let φ := zmodLiftQuotientHom S 2 g010 hg010
  refine not_pow_dvd_of_surjective_addMonoidHom S φ (fun q ↦ ?_) (by rw [Nat.card_zmod]; decide)
  obtain ⟨⟨x0, x1, x2⟩, rfl⟩ := Submodule.Quotient.mk_surjective S q
  obtain ⟨c0, c1, c2, c3, hx0⟩ := hspan_P0 x0
  refine ⟨(((x1 - (c0 : ZMod 4)).val : ℤ) : ZMod 2), ?_⟩
  dsimp only [φ]; rw [zmodLiftQuotientHom_coe, Submodule.Quotient.eq]
  have hdiff : ((x1 - (c0 : ZMod 4)).val : ℤ) • g010 - (x0, x1, x2) =
      -(c0 • ((1 : R0), (1 : ZMod 4), (0 : ZMod 4)) + c1 • (ϖ, (0 : ZMod 4), (0 : ZMod 4)) +
        c2 • (ϖ ^ 2, (0 : ZMod 4), (0 : ZMod 4)) + c3 • (ϖ ^ 3, (0 : ZMod 4), (0 : ZMod 4)) +
        (x2.val : ℤ) • ((0 : R0), (0 : ZMod 4), (1 : ZMod 4))) := by
    ext1
    · dsimp only [g010]
      simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_neg, Prod.fst_add]
      simp only [smul_zero, zero_sub, add_zero, hx0, zsmul_eq_mul]; ring
    · ext1 <;> dsimp only [g010]
      · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, Prod.snd_neg,
          Prod.fst_neg, Prod.snd_add, Prod.fst_add]
        simp only [smul_zero, add_zero, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
          mul_one]; ring
      · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_neg, Prod.snd_add]
        simp only [smul_zero, zero_sub, zero_add, zsmul_eq_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val, mul_one]
  rw [hdiff]
  exact S.neg_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem c0 h110_mem)
    (S.smul_mem c1 hϖ1)) (S.smul_mem c2 hϖ2)) (S.smul_mem c3 hϖ3)) (S.smul_mem _ he2_mem))

private lemma exists_unramified_quad_residue_generator
    (P : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)) (he : P.1.ramificationIdx ℤ = 1)
    (hf : P.1.inertiaDeg ℤ = 2) :
    ∃ ω : 𝓞 K, ω ^ 2 + ω + 1 ∈ P.1 ^ 2 ∧ ∀ x : 𝓞 K, ∃ a b : ℤ, x - (a + b • ω) ∈ P.1 := by
  classical
  have hP0 : P.1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simp) P.2
  have _ : P.1.IsMaximal := P.2.1.isMaximal hP0
  let _ : Field (𝓞 K ⧸ P.1) := Ideal.Quotient.field P.1
  have hfin : Finite (𝓞 K ⧸ P.1) := Ideal.finiteQuotientOfFreeOfNeBot P.1 hP0
  have hcard : Nat.card (𝓞 K ⧸ P.1) = 4 := by
    rw [natCard_quotient_primesOver_eq_pow P, hf]; norm_num
  obtain ⟨w, hw_sq⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective w
  let δ : 𝓞 K := α ^ 2 + α + 1
  have hδP : δ ∈ P.1 := by rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa [δ, hα] using hw_sq
  let ω : 𝓞 K := α - δ
  have h2P : (2 : 𝓞 K) ∈ P.1 := by
    simpa using (natCast_mem_pow_iff_le_ramificationIdx P 1).mpr (he ▸ le_rfl)
  refine ⟨ω, ?_, fun x ↦ ?_⟩
  · rw [show ω ^ 2 + ω + 1 = -(2 * α * δ) + δ ^ 2 by dsimp only [ω, δ]; ring]
    exact (P.1 ^ 2).add_mem ((P.1 ^ 2).neg_mem (by
      rw [sq, mul_assoc]; exact Ideal.mul_mem_mul h2P (Ideal.mul_mem_left P.1 α hδP)))
      (Ideal.pow_mem_pow hδP 2)
  · have hω_mk : Ideal.Quotient.mk P.1 ω = w := by
      rw [show ω = α - δ from rfl, map_sub, hα, (Ideal.Quotient.eq_zero_iff_mem).mpr hδP, sub_zero]
    obtain ⟨⟨a, b⟩, hab⟩ := (TauCeti.zmodTwoProdAddEquiv hcard hw_sq).surjective
      (Ideal.Quotient.mk P.1 x)
    rw [TauCeti.zmodTwoProdAddEquiv_apply] at hab
    refine ⟨(a.val : ℤ), (b.val : ℤ), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_intCast, map_zsmul, hω_mk]
    simp only [Int.cast_natCast, zsmul_eq_mul, sub_eq_zero]; exact hab.symm

private lemma exists_not_four_dvd_index_of_ncard_two_two_eq_two
    (hdeg : Module.finrank ℚ K = 4) (h2 : (primesOverOfInertiaDeg K 2 2).ncard = 2) :
    ∃ θ : IntegralPrimitiveElement K, ¬ 2 ^ 2 ∣ θ.index := by
  classical
  obtain ⟨hef, ⟨eι⟩⟩ := primesOver_unramified_equiv_of_ncard_mul_eq_four hdeg 2 h2 (by decide)
  have hex_quad : ∀ i : Fin 2, ∃ ω : 𝓞 K, ω ^ 2 + ω + 1 ∈ (eι i).1 ^ 2 ∧
      ∀ x : 𝓞 K, ∃ a b : ℤ, x - (a + b • ω) ∈ (eι i).1 := fun i ↦
    exists_unramified_quad_residue_generator (eι i) (hef (eι i)).1 (hef (eι i)).2
  choose ω hω_sq hω_span using hex_quad
  let t : Fin 2 → 𝓞 K := ![ω 0, 2 * ω 1]
  obtain ⟨θ, hθ⟩ := exists_integralPrimitiveElement_mod_pow 2 eι
    (fun _ ↦ 2) (fun i ↦ by rw [(hef (eι i)).1, mul_one]) t
  refine ⟨θ, ?_⟩
  let R0 := 𝓞 K ⧸ (eι 0).1 ^ 2; let R1 := 𝓞 K ⧸ (eι 1).1 ^ 2
  let e : 𝓞 K ⧸ Ideal.span {((2 ^ 2 : ℕ) : 𝓞 K)} ≃+* R0 × R1 :=
    (quotientSpanPowEquivPi (p := 2) 2 eι (fun _ ↦ 2)
      (fun i ↦ by rw [(hef (eι i)).1, mul_one])).trans (piFinTwoRingEquiv _)
  rw [pow_dvd_index_iff_pow_dvd_card_quotient θ e]
  let ω0Bar : R0 := Ideal.Quotient.mk _ (ω 0); let ω1Bar : R1 := Ideal.Quotient.mk _ (ω 1)
  let v : R0 × R1 := e (Ideal.Quotient.mk _ θ.1)
  have h2_mem : ∀ i : Fin 2, (2 : 𝓞 K) ∈ (eι i).1 ^ 1 := fun i ↦ by
    simpa using (natCast_mem_pow_iff_le_ramificationIdx (eι i) 1).mpr ((hef (eι i)).1 ▸ le_rfl)
  have h2_not : ∀ i : Fin 2, (2 : 𝓞 K) ∉ (eι i).1 ^ 2 := fun i ↦ by
    simpa using (natCast_mem_pow_iff_le_ramificationIdx (eι i) 2).not.mpr
      (by rw [(hef (eι i)).1]; decide)
  have hv : v = (ω0Bar, 2 * ω1Bar) := by
    dsimp only [v, e]; rw [RingEquiv.trans_apply, piFinTwoRingEquiv_apply]
    refine Prod.ext ?_ ?_
    · change (quotientSpanPowEquivPi 2 eι (fun _ ↦ 2) _) (Ideal.Quotient.mk _ θ.1) 0 = ω0Bar
      rw [quotientSpanPowEquivPi_mk]; simpa [t, ω0Bar] using hθ 0
    · change (quotientSpanPowEquivPi 2 eι (fun _ ↦ 2) _) (Ideal.Quotient.mk _ θ.1) 1 = 2 * ω1Bar
      rw [quotientSpanPowEquivPi_mk]; simpa [t, ω1Bar, map_mul, map_ofNat] using hθ 1
  have hω0_cube : ω0Bar ^ 3 = 1 := by
    rw [← sub_eq_zero]; change Ideal.Quotient.mk ((eι 0).1 ^ 2) (ω 0 ^ 3 - 1) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,
      show ω 0 ^ 3 - 1 = (ω 0 - 1) * (ω 0 ^ 2 + ω 0 + 1) by ring]
    exact Ideal.mul_mem_left _ _ (hω_sq 0)
  have h2ω1_cube : (2 * ω1Bar) ^ 3 = 0 := by
    change Ideal.Quotient.mk ((eι 1).1 ^ 2) ((2 * ω 1) ^ 3) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, show (2 * ω 1) ^ 3 = (2 : 𝓞 K) ^ 2 * (2 * ω 1 ^ 3) by ring]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (by simpa [pow_one] using h2_mem 1) 2)
  let S := (Algebra.adjoin ℤ {v}).toSubmodule
  have hv_one : v ∈ S := Algebra.subset_adjoin rfl
  have h10 : ((1 : R0), (0 : R1)) ∈ S := by
    rw [show ((1 : R0), (0 : R1)) = v ^ 3 by rw [hv]; ext <;> simp [hω0_cube, h2ω1_cube]]
    exact Subalgebra.pow_mem _ hv_one 3
  have h01 : ((0 : R0), (1 : R1)) ∈ S := by
    rw [show ((0 : R0), (1 : R1)) = 1 - v ^ 3 by rw [hv]; ext <;> simp [hω0_cube, h2ω1_cube]]
    exact S.sub_mem (Subalgebra.one_mem _) (Subalgebra.pow_mem _ hv_one 3)
  have hω0 : (ω0Bar, (0 : R1)) ∈ S := by
    rw [show (ω0Bar, (0 : R1)) = v * (1, 0) by rw [hv]; ext <;> simp]
    exact (Algebra.adjoin ℤ {v}).mul_mem hv_one h10
  have h20 : ((2 : R0), (0 : R1)) ∈ S := by
    convert S.smul_mem (2 : ℤ) h10 using 1; ext <;> simp [zsmul_eq_mul]
  have h2ω0 : (2 * ω0Bar, (0 : R1)) ∈ S := by
    convert S.smul_mem (2 : ℤ) hω0 using 1; ext <;> simp [zsmul_eq_mul]
  have h02 : ((0 : R0), (2 : R1)) ∈ S := by
    convert S.smul_mem (2 : ℤ) h01 using 1; ext <;> simp [zsmul_eq_mul]
  have h02ω1 : ((0 : R0), 2 * ω1Bar) ∈ S := by
    rw [show ((0 : R0), 2 * ω1Bar) = v * (0, 1) by rw [hv]; ext <;> simp]
    exact (Algebra.adjoin ℤ {v}).mul_mem hv_one h01
  have hdecomp : ∀ (i : Fin 2) (z : 𝓞 K ⧸ (eι i).1 ^ 2), ∃ a b c d : ℤ,
      z = (a : 𝓞 K ⧸ (eι i).1 ^ 2) + b • Ideal.Quotient.mk _ (ω i) +
        2 * ((c : 𝓞 K ⧸ (eι i).1 ^ 2) + d • Ideal.Quotient.mk _ (ω i)) := by
    intro i z; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hPi0 : (eι i).1 ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simp) (eι i).2
    obtain ⟨a, b, hab⟩ := hω_span i x
    obtain ⟨y, e2', he2', hxy⟩ := Ideal.exists_mul_add_mem_pow_succ hPi0 2
      (x - (a + b • ω i)) (h2_mem i) (h2_not i) (by rw [pow_one]; exact hab)
    obtain ⟨c, d, hcd⟩ := hω_span i y
    refine ⟨a, b, c, d, ?_⟩
    rw [show (a : 𝓞 K ⧸ (eι i).1 ^ 2) + b • Ideal.Quotient.mk _ (ω i) +
          2 * ((c : 𝓞 K ⧸ (eι i).1 ^ 2) + d • Ideal.Quotient.mk _ (ω i)) =
        Ideal.Quotient.mk ((eι i).1 ^ 2) (a + b • ω i + 2 * (c + d • ω i)) by
      simp [map_add, map_mul, map_ofNat, zsmul_eq_mul], Ideal.Quotient.eq,
      show x - (a + b • ω i + 2 * (c + d • ω i)) = 2 * (y - (c + d • ω i)) + e2' by
        linear_combination -hxy]
    exact ((eι i).1 ^ 2).add_mem
      (by rw [sq]; exact Ideal.mul_mem_mul (by simpa [pow_one] using h2_mem i) hcd) he2'
  let g : R0 × R1 := (0, ω1Bar)
  have hg : (2 : ℤ) • g ∈ S := by convert h02ω1 using 1; ext <;> simp [g, zsmul_eq_mul]
  let φ := zmodLiftQuotientHom S 2 g hg
  refine not_pow_dvd_of_surjective_addMonoidHom S φ (fun q ↦ ?_) (by rw [Nat.card_zmod]; decide)
  obtain ⟨⟨x0, x1⟩, rfl⟩ := Submodule.Quotient.mk_surjective S q
  obtain ⟨a0, b0, c0, d0, hX0⟩ := hdecomp 0 x0; obtain ⟨a1, b1, c1, d1, hX1⟩ := hdecomp 1 x1
  refine ⟨((b1 : ℤ) : ZMod 2), ?_⟩
  dsimp only [φ]; rw [zmodLiftQuotientHom_coe, Submodule.Quotient.eq]
  have hsub : b1 • g - (x0, x1) =
      -(a0 • ((1 : R0), (0 : R1)) + b0 • (ω0Bar, (0 : R1)) + c0 • ((2 : R0), (0 : R1)) +
        d0 • (2 * ω0Bar, (0 : R1)) + a1 • ((0 : R0), (1 : R1)) + c1 • ((0 : R0), (2 : R1)) +
        d1 • ((0 : R0), 2 * ω1Bar)) := by
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_neg, Prod.fst_add]
      simp only [g, hX0, ω0Bar, smul_zero, zero_sub, add_zero, zsmul_eq_mul]; ring
    · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_neg, Prod.snd_add]
      simp only [g, hX1, ω1Bar, smul_zero, zero_add, zsmul_eq_mul]; ring
  rw [hsub]
  exact S.neg_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (S.smul_mem a0 h10) (S.smul_mem b0 hω0)) (S.smul_mem c0 h20)) (S.smul_mem d0 h2ω0))
    (S.smul_mem a1 h01)) (S.smul_mem c1 h02)) (S.smul_mem d1 h02ω1))

/-- In a quartic number field `K`, `padicValNat 2 (fieldIndex K) = 2` if and only if `(2)` splits
completely into `4` primes of residue degree `1` in `𝓞 K`. -/
theorem padicValNat_two_fieldIndex_eq_two_iff (hdeg : Module.finrank ℚ K = 4) :
    padicValNat 2 (fieldIndex K) = 2 ↔ (primesOverOfInertiaDeg K 2 1).ncard = 4 := by
  have hp2 : Nat.Prime 2 := by decide
  constructor
  · intro hval; by_contra hne4
    have h4val : 2 ^ 2 ∣ fieldIndex K := by
      rw [Nat.pow_dvd_iff_le_multiplicity hp2.ne_one fieldIndex_ne_zero, ← Nat.padicValNat_def,
        hval]
    rcases (two_dvd_fieldIndex_iff hdeg).mp ((dvd_pow_self 2 (by decide)).trans h4val) with
      h4 | h3 | h2
    · exact hne4 h4
    · obtain ⟨θ, hθ⟩ := exists_not_four_dvd_index_of_ncard_two_one_eq_three hdeg h3
      exact hθ (h4val.trans (fieldIndex_dvd_index θ))
    · obtain ⟨θ, hθ⟩ := exists_not_four_dvd_index_of_ncard_two_two_eq_two hdeg h2
      exact hθ (h4val.trans (fieldIndex_dvd_index θ))
  · intro h4; rw [padicValNat_fieldIndex_eq_iff hp2 2]
    exact ⟨four_dvd_index_of_ncard_two_one_eq_four hdeg h4,
      exists_not_eight_dvd_index_of_ncard_two_one_eq_four hdeg h4⟩

/-- In a quartic number field `K`, `padicValNat 2 (fieldIndex K) = 1` if and only if either
`3` primes above `2` have residue degree `1` or `2` primes above `2` have residue degree `2`. -/
theorem padicValNat_two_fieldIndex_eq_one_iff (hdeg : Module.finrank ℚ K = 4) :
    padicValNat 2 (fieldIndex K) = 1 ↔
      (primesOverOfInertiaDeg K 2 1).ncard = 3 ∨ (primesOverOfInertiaDeg K 2 2).ncard = 2 := by
  have hp2 : Nat.Prime 2 := by decide
  constructor
  · intro hval
    have hdvd : 2 ∣ fieldIndex K := by
      simpa [← Nat.padicValNat_def, hval] using pow_multiplicity_dvd 2 (fieldIndex K)
    rcases (two_dvd_fieldIndex_iff hdeg).mp hdvd with h4 | h3 | h2
    · have := (padicValNat_two_fieldIndex_eq_two_iff hdeg).mpr h4; omega
    · exact Or.inl h3
    · exact Or.inr h2
  · rintro (h3 | h2)
    · rw [padicValNat_fieldIndex_eq_iff hp2 1]
      exact ⟨fun θ ↦ ((two_dvd_fieldIndex_iff hdeg).mpr (Or.inr (Or.inl h3))).trans
        (fieldIndex_dvd_index θ), exists_not_four_dvd_index_of_ncard_two_one_eq_three hdeg h3⟩
    · rw [padicValNat_fieldIndex_eq_iff hp2 1]
      exact ⟨fun θ ↦ ((two_dvd_fieldIndex_iff hdeg).mpr (Or.inr (Or.inr h2))).trans
        (fieldIndex_dvd_index θ), exists_not_four_dvd_index_of_ncard_two_two_eq_two hdeg h2⟩

/-- In a quartic number field `K`, `padicValNat 2 (fieldIndex K) = 0` if and only if at most `2`
primes above `2` have residue degree `1` and at most `1` prime above `2` has residue degree `2`. -/
theorem padicValNat_two_fieldIndex_eq_zero_iff (hdeg : Module.finrank ℚ K = 4) :
    padicValNat 2 (fieldIndex K) = 0 ↔
      (primesOverOfInertiaDeg K 2 1).ncard ≤ 2 ∧ (primesOverOfInertiaDeg K 2 2).ncard ≤ 1 := by
  have hbound := ncard_two_one_add_two_mul_ncard_two_two_le_four hdeg
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  simp only [show (2 : ℕ) ≠ 1 by decide, fieldIndex_ne_zero, false_or, two_dvd_fieldIndex_iff hdeg]
  omega

/-- In a quartic number field `K`, `padicValNat 2 (fieldIndex K) ≤ 2`. -/
theorem padicValNat_two_fieldIndex_le_two (hdeg : Module.finrank ℚ K = 4) :
    padicValNat 2 (fieldIndex K) ≤ 2 := by
  have hbound := ncard_two_one_add_two_mul_ncard_two_two_le_four hdeg
  by_cases h4 : (primesOverOfInertiaDeg K 2 1).ncard = 4
  · rw [(padicValNat_two_fieldIndex_eq_two_iff hdeg).mpr h4]
  · by_cases h32 : (primesOverOfInertiaDeg K 2 1).ncard = 3 ∨
        (primesOverOfInertiaDeg K 2 2).ncard = 2
    · rw [(padicValNat_two_fieldIndex_eq_one_iff hdeg).mpr h32]; decide
    · have hle : (primesOverOfInertiaDeg K 2 1).ncard ≤ 2 ∧
          (primesOverOfInertiaDeg K 2 2).ncard ≤ 1 := by omega
      rw [(padicValNat_two_fieldIndex_eq_zero_iff hdeg).mpr hle]; omega

end PrimeTwo

/-! ### Engstrom's global divisibility theorem and quartic witness -/

section GlobalAndWitness

variable {K : Type*} [Field K] [_root_.NumberField K]

/-- **Engstrom's theorem for quartic number fields:** for any quartic number field `K`,
`fieldIndex K ∣ 12`. -/
theorem fieldIndex_dvd_twelve (hdeg : Module.finrank ℚ K = 4) : fieldIndex K ∣ 12 := by
  rw [← Nat.factorization_le_iff_dvd fieldIndex_ne_zero (by decide)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide, multiplicity_mul_pow_left 2 1 (by decide),
        ← Nat.padicValNat_def]
      exact padicValNat_two_fieldIndex_le_two hdeg
    · rcases eq_or_ne p 3 with rfl | hp3
      · rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide, multiplicity_mul_pow_right 2 1 (by decide),
          ← Nat.padicValNat_def]
        exact padicValNat_three_fieldIndex_le_one hdeg
      · have hp5 : 5 ≤ p := by
          have := hp.two_le; have : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
          omega
        rw [← Nat.padicValNat_def, padicValNat_fieldIndex_eq_zero_of_five_le hdeg hp5 hp]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- For any quartic number field `K`, `fieldIndex K ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ)`. -/
theorem fieldIndex_mem_of_finrank_eq_four (hdeg : Module.finrank ℚ K = 4) :
    fieldIndex K ∈ ({1, 2, 3, 4, 6, 12} : Set ℕ) := by
  have hdvd := fieldIndex_dvd_twelve hdeg
  have hpos : 0 < fieldIndex K := fieldIndex_pos
  have hle : fieldIndex K ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  interval_cases fieldIndex K <;> simp_all

/-- The fifth cyclotomic field `ℚ(ζ₅) = CyclotomicField 5 ℚ` is a quartic number field. -/
theorem finrank_cyclotomicField_five : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  rw [IsCyclotomicExtension.Rat.finrank 5 (CyclotomicField 5 ℚ),
    Nat.totient_prime (by decide : Nat.Prime 5)]

/-- The field index of `ℚ(ζ₅) = CyclotomicField 5 ℚ` is `1`. -/
@[simp, grind =]
theorem fieldIndex_cyclotomicField_five : fieldIndex (CyclotomicField 5 ℚ) = 1 := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  exact fieldIndex_eq_one_of_isMonogenic (isMonogenic_of_isCyclotomicExtension 5)

end GlobalAndWitness

end PaperLib.NumberField
