module

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Parity
public import CslibFrontier.Logics.Propositional.Tseitin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Ideal Membership for Parity Constraints

This module proves bounded-degree ideal membership for polynomials vanishing on parity-constrained
Boolean (`{0, 1}`) and Fourier (`{±1}`) cubes of arbitrary finite width `B`, together with
width-`≤ 3`, degree-`≤ 6` specializations.

All definitions and results are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProofComplexity.exists_bool_multilinear_decomp`: reduces any polynomial supported on
  `B` to a multilinear polynomial modulo Boolean axioms `X e ^ 2 - X e` without increasing total
  degree.
* `PaperLib.ProofComplexity.pc_ideal_of_vanishes_on_parity`: arbitrary-width Lagrange interpolation
  into the `PC` ideal of `CNF.parityOnEq B c` plus Boolean axioms with degree bound
  `max P.totalDegree #B`.
* `PaperLib.ProofComplexity.local_pc_ideal_of_vanishes_on_parity`: width-`≤ 3`, degree-`≤ 6`
  specialization of `pc_ideal_of_vanishes_on_parity`.
* `PaperLib.ProofComplexity.exists_pm1_multilinear_decomp`: reduces any polynomial supported on `B`
  over any commutative ring `R` to a multilinear polynomial modulo `X e ^ 2 - 1` without increasing
  total degree.
* `PaperLib.ProofComplexity.sos_ideal_of_vanishes_on_parity`: arbitrary-width Fourier reduction
  into the `±1` ideal of `ParitySystem.parityPoly ℝ B c` plus `X e ^ 2 - 1` with degree bound
  `max Q.totalDegree (2 * #B)`.
* `PaperLib.ProofComplexity.local_sos_ideal_of_vanishes_on_parity`: width-`≤ 3`, degree-`≤ 6`
  specialization of `sos_ideal_of_vanishes_on_parity`.

## References

* S. Buss, D. Grigoriev, R. Impagliazzo, and T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*, Journal of Symbolic Logic 66(1), 2001, pp. 1–25.
* D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*, Theoretical Computer Science 259(1–2), 2001, pp. 613–622.
-/

public section

namespace PaperLib.ProofComplexity

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic MvPolynomial Finset

section LocalIdeal

private theorem totalDegree_X_le_one {E R : Type*} [CommRing R] (e : E) :
    (X e : MvPolynomial E R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem totalDegree_C_mul_le_deg {E R : Type*} [CommRing R] (c : R)
    (p : MvPolynomial E R) : (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

private theorem finsupp_apply_le_degree {E : Type*} (m : E →₀ ℕ) (e : E) :
    m e ≤ m.degree := by
  by_cases he : e ∈ m.support
  · change m e ≤ ∑ x ∈ m.support, m x
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) he
  · rw [Finsupp.notMem_support_iff.1 he]
    exact Nat.zero_le _

private theorem finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi, sum_insert hi, Finsupp.add_apply, ih]

private theorem sum_eq_toList_map_sum {α β : Type*} [AddCommMonoid β] (s : Finset α)
    (f : α → β) : ∑ x ∈ s, f x = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem prod_eq_toList_map_prod {α β : Type*} [CommMonoid β] (s : Finset α)
    (f : α → β) : ∏ x ∈ s, f x = (s.toList.map f).prod := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem list_mul_map_sum {α R : Type*} [CommRing R] (c : R) (f : α → R) (L : List α) :
    c * (L.map f).sum = (L.map fun x => c * f x).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [mul_add, ih]

private theorem list_neg_map_sum {α R : Type*} [CommRing R] (f : α → R) (L : List α) :
    -(L.map f).sum = (L.map fun x => -f x).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

private theorem prod_neg_one_pow_eq_parityOn {E : Type*} (B : Finset E) (z : E → Bool) :
    ∏ e ∈ B, (-1 : ℝ) ^ (z e).toNat = (-1 : ℝ) ^ (parityOn B z).toNat := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [parityOn]
  | @insert a s has ih =>
    rw [prod_insert has, parityOn_insert has, ih]
    cases z a <;> cases parityOn s z <;> norm_num

private theorem prod_X_eq_monomial {E R : Type*} [CommRing R] (S : Finset E) :
    (∏ e ∈ S, (X e : MvPolynomial E R)) = monomial (∑ e ∈ S, Finsupp.single e 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, sum_insert has, ih, X, monomial_mul_monomial, one_mul]

private theorem eval_congr_on_support {E R : Type*} [CommRing R] (P : MvPolynomial E R)
    {f g : E → R} (hfg : ∀ m ∈ P.support, ∀ e ∈ m.support, f e = g e) :
    MvPolynomial.eval f P = MvPolynomial.eval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, eval_monomial]
  refine sum_congr rfl fun m hm => congrArg _ (Finsupp.prod_congr fun e he => ?_)
  rw [hfg m hm e he]

/-- Any multilinear polynomial supported on `B` equals its Boolean Lagrange expansion over `B`. -/
private theorem multilinear_lagrange_eq {E R : Type*} [CommRing R] [DecidableEq E]
    (B : Finset E) (Q : MvPolynomial E R)
    (hsupp : ∀ m ∈ Q.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1) :
    Q = ∑ A ∈ B.powerset,
      C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) Q) *
        (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e)) := by
  induction B using Finset.induction_on generalizing Q with
  | empty =>
    have hconst : Q = C (Q.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, ite_eq_right_iff.mpr fun h => absurd h.symm hm]
        by_contra hne
        obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.2 hm
        exact absurd (hsupp m (mem_support_iff.2 hne) e he).1 (notMem_empty e)
    rw [hconst]
    simp [Finset.powerset_empty]
  | @insert e₀ B he₀ ih =>
    let Q₀ : MvPolynomial E R :=
      ∑ m ∈ Q.support.filter (fun m => e₀ ∉ m.support), monomial m (Q.coeff m)
    let Q₁ : MvPolynomial E R :=
      ∑ m ∈ Q.support.filter (fun m => e₀ ∈ m.support),
        monomial (m - Finsupp.single e₀ 1) (Q.coeff m)
    have hQ_split : Q = Q₀ + X e₀ * Q₁ := by
      have h1 : Q = Q₀ +
          ∑ m ∈ Q.support.filter (fun m => e₀ ∈ m.support), monomial m (Q.coeff m) := by
        have hpart := sum_filter_add_sum_filter_not Q.support (fun m => e₀ ∉ m.support)
          (fun m => monomial m (Q.coeff m))
        simpa [Q₀, not_not] using Q.as_sum.trans hpart.symm
      rw [h1]; congr 1
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hme := (mem_filter.1 hm).2
      have hme1 : m e₀ = 1 := (hsupp m (mem_filter.1 hm).1 e₀ hme).2
      rw [X, monomial_mul_monomial, one_mul]
      refine congrArg (fun d => monomial d (Q.coeff m)) ?_
      ext e
      by_cases he : e₀ = e
      · subst he; simp [hme1]
      · simp [he]
    have hQ₀_supp : ∀ m ∈ Q₀.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1 := by
      intro m hm e he
      have hmf : m ∈ Q.support.filter (fun m => e₀ ∉ m.support) := by
        obtain ⟨m', hm', hmm'⟩ := mem_biUnion.1 (MvPolynomial.support_sum hm)
        have heq : m = m' := mem_singleton.1 (MvPolynomial.support_monomial_subset hmm')
        exact heq ▸ hm'
      have h1 := hsupp m (mem_filter.1 hmf).1 e he
      have hne : e ≠ e₀ := fun h => (mem_filter.1 hmf).2 (h ▸ he)
      exact ⟨(mem_insert.1 h1.1).resolve_left hne, h1.2⟩
    have hQ₁_supp : ∀ m ∈ Q₁.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1 := by
      intro m hm e he
      obtain ⟨m', hm', hmm'⟩ := mem_biUnion.1 (MvPolynomial.support_sum hm)
      have heq : m = m' - Finsupp.single e₀ 1 := mem_singleton.1 (support_monomial_subset hmm')
      subst heq
      have hme1 : m' e₀ = 1 := (hsupp m' (mem_filter.1 hm').1 e₀ (mem_filter.1 hm').2).2
      have hne : e ≠ e₀ := by
        intro h
        rw [h] at he
        have hz : ((m' - Finsupp.single e₀ 1 : E →₀ ℕ)) e₀ = 0 := by simp [hme1]
        exact Finsupp.mem_support_iff.1 he hz
      have he' : e ∈ m'.support := by
        have hpos := Finsupp.mem_support_iff.1 he
        have hsub : ((m' - Finsupp.single e₀ 1 : E →₀ ℕ)) e = m' e := by
          simp [Ne.symm hne]
        rw [hsub] at hpos
        exact Finsupp.mem_support_iff.2 hpos
      have h1 := hsupp m' (mem_filter.1 hm').1 e he'
      refine ⟨(mem_insert.1 h1.1).resolve_left hne, ?_⟩
      simp [Ne.symm hne, h1.2]
    have hQ₀_ev : ∀ A ∈ B.powerset,
        MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) Q₀ =
        MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) Q := fun A hA => by
      have he0A : e₀ ∉ A := fun h => he₀ (mem_powerset.1 hA h)
      rw [hQ_split, map_add, map_mul, eval_X, ite_eq_right_iff.mpr (fun h => absurd h he0A),
        zero_mul, add_zero]
    have hQ₁_ev : ∀ A ∈ B.powerset,
        MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) (Q₀ + Q₁) =
        MvPolynomial.eval (fun e => if e ∈ insert e₀ A then (1 : R) else 0) Q := fun A hA => by
      have heq_f : ∀ P : MvPolynomial E R, (∀ m ∈ P.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1) →
          MvPolynomial.eval (fun e => if e ∈ insert e₀ A then (1 : R) else 0) P =
          MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P := fun P hP =>
        eval_congr_on_support P fun m hm e he => by
          have hne : e ≠ e₀ := fun h => he₀ (h ▸ (hP m hm e he).1)
          simp [mem_insert, hne]
      rw [map_add]
      conv_rhs =>
        rw [hQ_split, map_add, map_mul, eval_X,
          ite_eq_left_iff.mpr (fun h => absurd (mem_insert_self e₀ A) h), one_mul,
          heq_f Q₀ hQ₀_supp, heq_f Q₁ hQ₁_supp]
    have hQ₀1_supp : ∀ m ∈ (Q₀ + Q₁).support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1 := fun m hm e he =>
      (mem_union.1 (support_add hm)).elim (fun h => hQ₀_supp m h e he) (fun h => hQ₁_supp m h e he)
    have hsplit_pow : (insert e₀ B).powerset =
        B.powerset ∪ B.powerset.image (insert e₀) := powerset_insert B e₀
    have hdisj : Disjoint B.powerset (B.powerset.image (insert e₀)) := by
      rw [disjoint_left]
      intro A hA hAi
      obtain ⟨A', _, rfl⟩ := mem_image.1 hAi
      exact he₀ (mem_powerset.1 hA (mem_insert_self e₀ A'))
    rw [hsplit_pow, sum_union hdisj]
    have hsum1 : ∑ A ∈ B.powerset,
        C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) Q) *
          (∏ e ∈ A, X e) * (∏ e ∈ insert e₀ B \ A, (1 - X e)) = (1 - X e₀) * Q₀ := by
      have h1 := ih Q₀ hQ₀_supp
      conv_rhs => rw [h1]
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have he0A : e₀ ∉ A := fun h => he₀ (mem_powerset.1 hA h)
      have hsdiff : insert e₀ B \ A = insert e₀ (B \ A) := by
        ext e; simp only [mem_sdiff, mem_insert]; by_cases h : e = e₀ <;> simp [h, he0A]
      rw [hsdiff, prod_insert (by simp [he₀]), ← hQ₀_ev A hA]
      ring
    have hsum2 : ∑ A ∈ B.powerset.image (insert e₀),
        C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) Q) *
          (∏ e ∈ A, X e) * (∏ e ∈ insert e₀ B \ A, (1 - X e)) = X e₀ * (Q₀ + Q₁) := by
      have hinj_ins : Set.InjOn (insert e₀) (B.powerset : Set (Finset E)) := by
        intro A₁ hA₁ A₂ hA₂ heq
        have h1 : e₀ ∉ A₁ := fun h => he₀ (mem_powerset.1 hA₁ h)
        have h2 : e₀ ∉ A₂ := fun h => he₀ (mem_powerset.1 hA₂ h)
        have := congrArg (fun S => S.erase e₀) heq
        simpa [erase_insert h1, erase_insert h2] using this
      rw [sum_image hinj_ins]
      have h1 := ih (Q₀ + Q₁) hQ₀1_supp
      conv_rhs => rw [h1]
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have he0A : e₀ ∉ A := fun h => he₀ (mem_powerset.1 hA h)
      have hsdiff : insert e₀ B \ insert e₀ A = B \ A := by
        ext e; simp only [mem_sdiff, mem_insert]; by_cases h : e = e₀ <;> simp [h, he₀]
      rw [hsdiff, prod_insert he0A, ← hQ₁_ev A hA]
      ring
    rw [hsum1, hsum2, hQ_split]
    ring

private lemma scale_monomial_decomp {E R α : Type*} [CommRing R]
    (c : R) (m : E →₀ ℕ) (r : MvPolynomial E R) (L : List (MvPolynomial E R × α))
    (g : α → MvPolynomial E R)
    (h : (monomial m (1 : R) : MvPolynomial E R) = r + (L.map fun p => p.1 * g p.2).sum) :
    monomial m c = C c * r + ((L.map fun p => (C c * p.1, p.2)).map fun p => p.1 * g p.2).sum := by
  have hmul := congrArg (fun x => C c * x) h
  simp only [C_mul_monomial, mul_one, mul_add] at hmul
  rw [hmul]; congr 1
  simp only [List.map_map, Function.comp_def]
  rw [list_mul_map_sum]
  congr 1; apply List.map_congr_left; intro q _; ring

/-- Any polynomial `P` on `B` can be reduced modulo `boolAxiom e = X e ^ 2 - X e` (`e ∈ B`) to a
multilinear polynomial `P_ml` on `B` using only polynomial multiples of degree at most
`P.totalDegree`. -/
theorem exists_bool_multilinear_decomp {E R : Type*} [CommRing R]
    (B : Finset E) (P : MvPolynomial E R)
    (hvars : ∀ m ∈ P.support, ∀ e ∈ m.support, e ∈ B) :
    ∃ (P_ml : MvPolynomial E R) (L : List (MvPolynomial E R × E)),
      (∀ m ∈ P_ml.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1) ∧
      (∀ p ∈ L, p.2 ∈ B ∧ (p.1 * boolAxiom p.2).totalDegree ≤ P.totalDegree) ∧
      P = P_ml + (L.map fun p => p.1 * boolAxiom p.2).sum := by
  classical
  have hmon : ∀ (k : ℕ) (m : E →₀ ℕ), m.degree ≤ k → (∀ e ∈ m.support, e ∈ B) →
      ∃ (m' : E →₀ ℕ) (L : List (MvPolynomial E R × E)),
        (∀ e ∈ m'.support, e ∈ B ∧ m' e = 1) ∧
        (∀ p ∈ L, p.2 ∈ B ∧ (p.1 * boolAxiom p.2).totalDegree ≤ m.degree) ∧
        (monomial m (1 : R) : MvPolynomial E R) =
          monomial m' 1 + (L.map fun p => p.1 * boolAxiom p.2).sum := by
    intro k
    induction k with
    | zero =>
      intro m hdeg _
      have hm0 : m = 0 := by
        ext e
        have := finsupp_apply_le_degree m e
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hm0
      exact ⟨0, [], by simp, by simp, by simp⟩
    | succ k ih =>
      intro m hdeg hB
      by_cases hml : ∀ e ∈ m.support, m e = 1
      · exact ⟨m, [], fun e he => ⟨hB e he, hml e he⟩, by simp, by simp⟩
      · push Not at hml
        obtain ⟨e₀, he₀, hne1⟩ := hml
        have hge2 : 2 ≤ m e₀ := by
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 he₀)
          omega
        let m₁ : E →₀ ℕ := m - Finsupp.single e₀ 1
        let m₂ : E →₀ ℕ := m - Finsupp.single e₀ 2
        have hm1_eq : m₁ + Finsupp.single e₀ 1 = m := by
          ext e; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : e₀ = e
          · subst h; simp; omega
          · simp [h]
        have hm2_eq : m₂ + Finsupp.single e₀ 2 = m := by
          ext e; simp only [m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : e₀ = e
          · subst h; simp; omega
          · simp [h]
        have hm1_deg : m₁.degree + 1 = m.degree := by
          have := congrArg Finsupp.degree hm1_eq
          simpa using this
        have hm2_deg : m₂.degree + 2 = m.degree := by
          have := congrArg Finsupp.degree hm2_eq
          simpa using this
        have hm1_B : ∀ e ∈ m₁.support, e ∈ B := fun e he => by
          apply hB e
          have hpos := Finsupp.mem_support_iff.1 he
          simp only [m₁, Finsupp.tsub_apply] at hpos
          exact Finsupp.mem_support_iff.2 (by omega)
        obtain ⟨m', L, hm', hL, heq⟩ := ih m₁ (by omega) hm1_B
        refine ⟨m', (monomial m₂ 1, e₀) :: L, hm', ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · refine ⟨hB e₀ he₀, ?_⟩
            have hba : (boolAxiom e₀ : MvPolynomial E R).totalDegree ≤ 2 := by
              rw [boolAxiom]
              exact (totalDegree_sub _ _).trans
                (max_le ((totalDegree_pow _ _).trans (by
                  have := totalDegree_X_le_one (R := R) e₀; omega))
                  ((totalDegree_X_le_one (R := R) e₀).trans (by omega)))
            have hm2_le : (monomial m₂ (1 : R)).totalDegree ≤ m₂.degree :=
              totalDegree_monomial_le _ _
            exact (totalDegree_mul _ _).trans ((Nat.add_le_add hm2_le hba).trans (by omega))
          · exact ⟨(hL p hp').1, (hL p hp').2.trans (by omega)⟩
        · simp only [List.map_cons, List.sum_cons]
          have hstep : (monomial m (1 : R) : MvPolynomial E R) =
              monomial m₁ 1 + monomial m₂ 1 * boolAxiom e₀ := by
            rw [boolAxiom, mul_sub, show (X e₀ : MvPolynomial E R) ^ 2 =
                monomial (Finsupp.single e₀ 2) 1 by rw [X, monomial_pow, one_pow]; simp,
              X, monomial_mul_monomial, monomial_mul_monomial, one_mul, hm2_eq]
            have hm21 : m₂ + Finsupp.single e₀ 1 = m₁ := by
              ext e
              simp only [m₁, m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases h : e₀ = e
              · subst h; simp; omega
              · simp [h]
            rw [hm21]; ring
          rw [hstep, heq]; ring
  have hsum_step : ∀ (S : Finset (E →₀ ℕ)),
      (∀ m ∈ S, m ∈ P.support) →
      ∃ (P_ml : MvPolynomial E R) (L : List (MvPolynomial E R × E)),
        (∀ m ∈ P_ml.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1) ∧
        (∀ p ∈ L, p.2 ∈ B ∧ (p.1 * boolAxiom p.2).totalDegree ≤ P.totalDegree) ∧
        (∑ m ∈ S, monomial m (P.coeff m)) = P_ml + (L.map fun p => p.1 * boolAxiom p.2).sum := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact ⟨0, [], by simp, by simp, by simp⟩
    | @insert m S hm ih =>
      obtain ⟨P_ml, L, hP_ml, hL, hEq⟩ := ih fun m' hm' => hS m' (mem_insert_of_mem hm')
      have hmP : m ∈ P.support := hS m (mem_insert_self m S)
      obtain ⟨m', Lm, hm', hLm, hmeq⟩ := hmon m.degree m le_rfl (hvars m hmP)
      let Lm' := Lm.map fun p => (C (P.coeff m) * p.1, p.2)
      refine ⟨monomial m' (P.coeff m) + P_ml, Lm' ++ L, ?_, ?_, ?_⟩
      · intro m'' hm'' e he
        rcases mem_union.1 (support_add hm'') with h1 | h2
        · have heq' : m'' = m' := mem_singleton.1 (support_monomial_subset h1)
          subst heq'
          exact hm' e he
        · exact hP_ml m'' h2 e he
      · intro p hp
        rcases List.mem_append.1 hp with hp1 | hp2
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp1
          refine ⟨(hLm q hq).1, ?_⟩
          rw [mul_assoc]
          exact (totalDegree_C_mul_le_deg _ _).trans ((hLm q hq).2.trans (le_totalDegree hmP))
        · exact hL p hp2
      · rw [sum_insert hm, List.map_append, List.sum_append, hEq]
        have hsc : monomial m (P.coeff m) =
            monomial m' (P.coeff m) + (Lm'.map fun p => p.1 * boolAxiom p.2).sum := by
          simpa only [Lm', C_mul_monomial, mul_one] using
            scale_monomial_decomp (P.coeff m) m (monomial m' 1) Lm boolAxiom hmeq
        rw [hsc]; ring
  obtain ⟨P_ml, L, h1, h2, h3⟩ := hsum_step P.support (fun _ h => h)
  exact ⟨P_ml, L, h1, h2, P.as_sum.trans h3⟩

/-- **Local PC ideal membership for arbitrary-width parity constraints**: any polynomial `P`
supported on `B` that vanishes on all parity-valid Boolean assignments to `B` is a sum of
polynomial multiples of `(CNF.parityOnEq B c).toBoolPolys R ++ boolAxioms E R` of total degree at
most `max P.totalDegree #B`. -/
theorem pc_ideal_of_vanishes_on_parity {E R : Type*} [CommRing R] [Fintype E]
    [DecidableEq E] (B : Finset E) (c : Bool)
    (P : MvPolynomial E R)
    (hvars : ∀ m ∈ P.support, ∀ e ∈ m.support, e ∈ B)
    (hvan : ∀ x : E → Bool, parityOn B x = c →
      MvPolynomial.eval (Cslib.BitString.bitPoint x) P = 0) :
    ∃ L : List (MvPolynomial E R × MvPolynomial E R),
      (∀ p ∈ L, p.2 ∈ (CNF.parityOnEq B c).toBoolPolys R ++ boolAxioms E R ∧
        (p.1 * p.2).totalDegree ≤ max P.totalDegree #B) ∧
      P = (L.map fun p => p.1 * p.2).sum := by
  classical
  obtain ⟨P_ml, Lb, hml, hLb, hPeq⟩ := exists_bool_multilinear_decomp B P hvars
  have hPml_van : ∀ A ∈ B.powerset, parityOn B (fun e => decide (e ∈ A)) = c →
      MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml = 0 := by
    intro A _ hpar
    let x : E → Bool := fun e => decide (e ∈ A)
    have hpt : (fun e => if e ∈ A then (1 : R) else 0) = Cslib.BitString.bitPoint x := by
      ext e; simp [x, Cslib.BitString.bitPoint, Cslib.BitString.bitVal]
    rw [hpt]
    have h0 := hvan x hpar
    rw [hPeq, map_add] at h0
    have hLb0 : MvPolynomial.eval (Cslib.BitString.bitPoint x)
        (Lb.map fun p => p.1 * boolAxiom p.2).sum = 0 := by
      rw [map_list_sum, List.map_map]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
      simp only [Function.comp_apply]
      rw [map_mul, boolAxiom, map_sub, map_pow, eval_X, Cslib.BitString.bitPoint,
        Cslib.BitString.bitVal]
      cases x p.2 <;> simp
    rw [hLb0, add_zero] at h0
    exact h0
  have hlag := multilinear_lagrange_eq B P_ml hml
  let badFinset : Finset (Finset E) :=
    B.powerset.filter fun A => parityOn B (fun e => decide (e ∈ A)) ≠ c
  let badSets : List (Finset E) := badFinset.toList
  have hPml_sum : P_ml = (badSets.map fun A =>
      C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
        (Clause.exclude B (fun e => decide (e ∈ A))).toBoolPoly R).sum := by
    have hfilt : ∑ A ∈ B.powerset,
        C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
          (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e)) =
        ∑ A ∈ badFinset,
          C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
            (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e)) := by
      dsimp only [badFinset]
      rw [Finset.sum_filter]
      refine sum_congr rfl fun A hA => ?_
      split_ifs with hne
      · rfl
      · push Not at hne; rw [hPml_van A hA hne, map_zero, zero_mul, zero_mul]
    have hPml_list : P_ml = (badSets.map fun A =>
        C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
          (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e))).sum := by
      calc P_ml = ∑ A ∈ B.powerset,
            C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
              (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e)) := hlag
        _ = ∑ A ∈ badFinset,
            C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
              (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e)) := hfilt
        _ = (badSets.map fun A =>
            C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
              (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e))).sum := sum_eq_toList_map_sum badFinset _
    conv_lhs => rw [hPml_list]
    have hexcl : ∀ A ∈ badSets,
        (Clause.exclude B (fun e => decide (e ∈ A))).toBoolPoly R =
          (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e)) := fun A hA => by
      have hAB : A ⊆ B := mem_powerset.1 (mem_filter.1 (mem_toList.1 hA)).1
      have hprod : ∀ S : Finset E,
          (Clause.exclude S (fun e => decide (e ∈ A))).toBoolPoly R =
            ∏ e ∈ S, if e ∈ A then X e else (1 - X e) := fun S => by
        have hlist : ∀ l : List E,
            Clause.toBoolPoly R (l.map fun e => (e, !(decide (e ∈ A)))) =
              (l.map fun e => if e ∈ A then X e else (1 - X e)).prod := by
          intro l
          induction l with
          | nil => simp
          | cons e tl ih =>
            simp only [List.map_cons, Clause.toBoolPoly_cons, List.prod_cons, ih]
            congr 1
            by_cases he : e ∈ A <;> simp [Literal.truthPoly, he]
        rw [Clause.exclude, hlist S.toList, prod_eq_toList_map_prod]
      rw [hprod B]
      have hsplit : B = A ∪ (B \ A) := (union_sdiff_of_subset hAB).symm
      conv_lhs => rw [hsplit]
      rw [prod_union disjoint_sdiff_self_right]
      congr 1
      · refine prod_congr rfl fun e he => ite_eq_left_iff.mpr fun h => absurd he h
      · refine prod_congr rfl fun e he => ite_eq_right_iff.mpr fun h => absurd h (mem_sdiff.1 he).2
    have hmap : ∀ (l : List (Finset E)), (∀ A ∈ l, A ∈ badSets) →
        (l.map fun A => C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
          (∏ e ∈ A, X e) * (∏ e ∈ B \ A, (1 - X e))).sum =
        (l.map fun A => C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml) *
          (Clause.exclude B (fun e => decide (e ∈ A))).toBoolPoly R).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons A tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_assoc,
          hexcl A (hl A List.mem_cons_self),
          ih fun A' hA' => hl A' (List.mem_cons_of_mem _ hA')]
    exact hmap badSets fun _ h => h
  let L₁ : List (MvPolynomial E R × MvPolynomial E R) :=
    badSets.map fun A =>
      (C (MvPolynomial.eval (fun e => if e ∈ A then (1 : R) else 0) P_ml),
       (Clause.exclude B (fun e => decide (e ∈ A))).toBoolPoly R)
  let L₂ : List (MvPolynomial E R × MvPolynomial E R) :=
    Lb.map fun p => (p.1, boolAxiom p.2)
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp1 | hp2
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hp1
      refine ⟨List.mem_append_left _ (List.mem_map.2 ⟨_, ?_, rfl⟩), ?_⟩
      · exact List.mem_map.2 ⟨A, hA, rfl⟩
      · have hcl_deg : ((Clause.exclude B (fun e => decide (e ∈ A))).toBoolPoly R).totalDegree ≤
            #B := by
          have hexcl_list : ∀ l : List E,
              (Clause.toBoolPoly R (l.map fun e => (e, !(decide (e ∈ A))))).totalDegree ≤
                l.length := by
            intro l
            induction l with
            | nil => simp
            | cons e tl ih =>
              simp only [List.map_cons, Clause.toBoolPoly_cons, List.length_cons]
              have h1m : (1 - Literal.truthPoly R (e, !(decide (e ∈ A)))).totalDegree ≤ 1 := by
                by_cases he : e ∈ A
                · simp [Literal.truthPoly, he, totalDegree_X_le_one]
                · simp only [Literal.truthPoly, he, decide_false, Bool.not_false, ↓reduceIte]
                  exact (totalDegree_sub _ _).trans
                    (max_le (by rw [totalDegree_one]; omega) (totalDegree_X_le_one e))
              exact (totalDegree_mul _ _).trans (by omega)
          simpa [Clause.exclude, Finset.length_toList] using hexcl_list B.toList
        exact (totalDegree_C_mul_le_deg _ _).trans (hcl_deg.trans (le_max_right _ _))
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp2
      exact ⟨List.mem_append_right _ (boolAxiom_mem_boolAxioms q.2),
        (hLb q hq).2.trans (le_max_left _ _)⟩
  · rw [hPeq, hPml_sum, List.map_append, List.sum_append]
    simp [L₁, L₂, List.map_map, Function.comp_def]

/-- Bounded-width (`#B ≤ 3`, degree `≤ 6`) specialization of `pc_ideal_of_vanishes_on_parity`: any
polynomial `P` supported on `B` (`#B ≤ 3`) of total degree `≤ 6` that vanishes on all parity-valid
Boolean assignments to `B` is a sum of polynomial multiples of
`(CNF.parityOnEq B c).toBoolPolys R ++ boolAxioms E R` of degree at most `6`. -/
theorem local_pc_ideal_of_vanishes_on_parity {E R : Type*} [CommRing R] [Fintype E]
    [DecidableEq E] (B : Finset E) (c : Bool) (hB3 : #B ≤ 3)
    (P : MvPolynomial E R) (hdeg : P.totalDegree ≤ 6)
    (hvars : ∀ m ∈ P.support, ∀ e ∈ m.support, e ∈ B)
    (hvan : ∀ x : E → Bool, parityOn B x = c →
      MvPolynomial.eval (Cslib.BitString.bitPoint x) P = 0) :
    ∃ L : List (MvPolynomial E R × MvPolynomial E R),
      (∀ p ∈ L, p.2 ∈ (CNF.parityOnEq B c).toBoolPolys R ++ boolAxioms E R ∧
        (p.1 * p.2).totalDegree ≤ 6) ∧
      P = (L.map fun p => p.1 * p.2).sum := by
  obtain ⟨L, hL, hP⟩ := pc_ideal_of_vanishes_on_parity B c P hvars hvan
  exact ⟨L, fun p hp => ⟨(hL p hp).1, (hL p hp).2.trans (max_le hdeg (by omega))⟩, hP⟩

/-- Any polynomial `Q` on `B` over any commutative ring `R` can be reduced modulo `X e ^ 2 - 1`
(`e ∈ B`) to a multilinear polynomial `Q_ml` on `B` using only polynomial multiples of degree at
most `Q.totalDegree`. -/
theorem exists_pm1_multilinear_decomp {E R : Type*} [CommRing R]
    (B : Finset E) (Q : MvPolynomial E R)
    (hvars : ∀ m ∈ Q.support, ∀ e ∈ m.support, e ∈ B) :
    ∃ (Q_ml : MvPolynomial E R) (L : List (MvPolynomial E R × E)),
      (∀ m ∈ Q_ml.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1) ∧
      (∀ p ∈ L, p.2 ∈ B ∧ (p.1 * (X p.2 ^ 2 - 1)).totalDegree ≤ Q.totalDegree) ∧
      Q = Q_ml + (L.map fun p => p.1 * (X p.2 ^ 2 - 1)).sum := by
  classical
  have hmon : ∀ (k : ℕ) (m : E →₀ ℕ), m.degree ≤ k → (∀ e ∈ m.support, e ∈ B) →
      ∃ (m' : E →₀ ℕ) (L : List (MvPolynomial E R × E)),
        (∀ e ∈ m'.support, e ∈ B ∧ m' e = 1) ∧
        (∀ p ∈ L, p.2 ∈ B ∧ (p.1 * (X p.2 ^ 2 - 1)).totalDegree ≤ m.degree) ∧
        (monomial m (1 : R) : MvPolynomial E R) =
          monomial m' 1 + (L.map fun p => p.1 * (X p.2 ^ 2 - 1)).sum := by
    intro k
    induction k with
    | zero =>
      intro m hdeg _
      have hm0 : m = 0 := by
        ext e
        have := finsupp_apply_le_degree m e
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      subst hm0; exact ⟨0, [], by simp, by simp, by simp⟩
    | succ k ih =>
      intro m hdeg hB
      by_cases hml : ∀ e ∈ m.support, m e = 1
      · exact ⟨m, [], fun e he => ⟨hB e he, hml e he⟩, by simp, by simp⟩
      · push Not at hml
        obtain ⟨e₀, he₀, hne1⟩ := hml
        have hge2 : 2 ≤ m e₀ := by
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 he₀); omega
        let m₂ : E →₀ ℕ := m - Finsupp.single e₀ 2
        have hm2_eq : m₂ + Finsupp.single e₀ 2 = m := by
          ext e; simp only [m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h : e₀ = e
          · subst h; simp; omega
          · simp [h]
        have hm2_deg : m₂.degree + 2 = m.degree := by
          have := congrArg Finsupp.degree hm2_eq; simpa using this
        have hm2_B : ∀ e ∈ m₂.support, e ∈ B := fun e he => by
          apply hB e
          have hpos := Finsupp.mem_support_iff.1 he
          simp only [m₂, Finsupp.tsub_apply] at hpos
          exact Finsupp.mem_support_iff.2 (by omega)
        obtain ⟨m', L, hm', hL, heq⟩ := ih m₂ (by omega) hm2_B
        refine ⟨m', (monomial m₂ 1, e₀) :: L, hm', ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · refine ⟨hB e₀ he₀, ?_⟩
            have hba : (X e₀ ^ 2 - 1 : MvPolynomial E R).totalDegree ≤ 2 :=
              (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans
                (by have := totalDegree_X_le_one (R := R) e₀; omega))
                (by rw [totalDegree_one]; omega))
            have hm2_le : (monomial m₂ (1 : R)).totalDegree ≤ m₂.degree :=
              totalDegree_monomial_le _ _
            exact (totalDegree_mul _ _).trans ((Nat.add_le_add hm2_le hba).trans (by omega))
          · exact ⟨(hL p hp').1, (hL p hp').2.trans (by omega)⟩
        · simp only [List.map_cons, List.sum_cons]
          have hstep : (monomial m (1 : R) : MvPolynomial E R) =
              monomial m₂ 1 + monomial m₂ 1 * (X e₀ ^ 2 - 1) := by
            rw [mul_sub, mul_one, show (X e₀ : MvPolynomial E R) ^ 2 =
                monomial (Finsupp.single e₀ 2) 1 by rw [X, monomial_pow, one_pow]; simp,
              monomial_mul_monomial, one_mul, hm2_eq]
            ring
          rw [hstep, heq]; ring
  have hsum_step : ∀ (S : Finset (E →₀ ℕ)),
      (∀ m ∈ S, m ∈ Q.support) →
      ∃ (Q_ml : MvPolynomial E R) (L : List (MvPolynomial E R × E)),
        (∀ m ∈ Q_ml.support, ∀ e ∈ m.support, e ∈ B ∧ m e = 1) ∧
        (∀ p ∈ L, p.2 ∈ B ∧ (p.1 * (X p.2 ^ 2 - 1)).totalDegree ≤ Q.totalDegree) ∧
        (∑ m ∈ S, monomial m (Q.coeff m)) = Q_ml + (L.map fun p => p.1 * (X p.2 ^ 2 - 1)).sum := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact ⟨0, [], by simp, by simp, by simp⟩
    | @insert m S hm ih =>
      obtain ⟨Q_ml, L, hQ_ml, hL, hEq⟩ := ih fun m' hm' => hS m' (mem_insert_of_mem hm')
      have hmQ : m ∈ Q.support := hS m (mem_insert_self m S)
      obtain ⟨m', Lm, hm', hLm, hmeq⟩ := hmon m.degree m le_rfl (hvars m hmQ)
      let Lm' := Lm.map fun p => (C (Q.coeff m) * p.1, p.2)
      refine ⟨monomial m' (Q.coeff m) + Q_ml, Lm' ++ L, ?_, ?_, ?_⟩
      · intro m'' hm'' e he
        rcases mem_union.1 (support_add hm'') with h1 | h2
        · have heq' : m'' = m' := mem_singleton.1 (support_monomial_subset h1)
          subst heq'
          exact hm' e he
        · exact hQ_ml m'' h2 e he
      · intro p hp
        rcases List.mem_append.1 hp with hp1 | hp2
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp1
          refine ⟨(hLm q hq).1, ?_⟩
          rw [mul_assoc]
          exact (totalDegree_C_mul_le_deg _ _).trans ((hLm q hq).2.trans (le_totalDegree hmQ))
        · exact hL p hp2
      · rw [sum_insert hm, List.map_append, List.sum_append, hEq]
        have hsc : monomial m (Q.coeff m) =
            monomial m' (Q.coeff m) + (Lm'.map fun p => p.1 * (X p.2 ^ 2 - 1)).sum := by
          simpa only [Lm', C_mul_monomial, mul_one] using
            scale_monomial_decomp (Q.coeff m) m (monomial m' 1) Lm (fun e => X e ^ 2 - 1) hmeq
        rw [hsc]; ring
  obtain ⟨Q_ml, L, h1, h2, h3⟩ := hsum_step Q.support (fun _ h => h)
  exact ⟨Q_ml, L, h1, h2, Q.as_sum.trans h3⟩

/-- A multilinear polynomial over `ℝ` supported on `S` that vanishes at every `±1` point of `S`
is identically zero. -/
private theorem multilinear_eq_zero_of_pm1_eval_zero {E : Type*}
    (S : Finset E) (Q : MvPolynomial E ℝ)
    (hml : ∀ m ∈ Q.support, ∀ e ∈ m.support, e ∈ S ∧ m e = 1)
    (hvan : ∀ z : E → Bool, MvPolynomial.eval (fun e => (-1 : ℝ) ^ (z e).toNat) Q = 0) :
    Q = 0 := by
  classical
  induction S using Finset.induction_on generalizing Q with
  | empty =>
    have hconst : Q = C (Q.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, ite_eq_right_iff.mpr fun h => absurd h.symm hm]
        by_contra hne
        obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.2 hm
        exact absurd (hml m (mem_support_iff.2 hne) e he).1 (notMem_empty e)
    have h0 := hvan (fun _ => false)
    rw [hconst, eval_C] at h0
    rw [hconst, h0, map_zero]
  | @insert e₀ S he₀ ih =>
    let Q₀ : MvPolynomial E ℝ :=
      ∑ m ∈ Q.support.filter (fun m => e₀ ∉ m.support), monomial m (Q.coeff m)
    let Q₁ : MvPolynomial E ℝ :=
      ∑ m ∈ Q.support.filter (fun m => e₀ ∈ m.support),
        monomial (m - Finsupp.single e₀ 1) (Q.coeff m)
    have hQ_split : Q = Q₀ + X e₀ * Q₁ := by
      have h1 : Q = Q₀ +
          ∑ m ∈ Q.support.filter (fun m => e₀ ∈ m.support), monomial m (Q.coeff m) := by
        have hpart := sum_filter_add_sum_filter_not Q.support (fun m => e₀ ∉ m.support)
          (fun m => monomial m (Q.coeff m))
        simpa [Q₀, not_not] using Q.as_sum.trans hpart.symm
      rw [h1]; congr 1
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hme1 : m e₀ = 1 := (hml m (mem_filter.1 hm).1 e₀ (mem_filter.1 hm).2).2
      rw [X, monomial_mul_monomial, one_mul]
      refine congrArg (fun d => monomial d (Q.coeff m)) ?_
      ext e
      by_cases he : e₀ = e
      · subst he; simp [hme1]
      · simp [he]
    have hQ₀_ml : ∀ m ∈ Q₀.support, ∀ e ∈ m.support, e ∈ S ∧ m e = 1 := fun m hm e he => by
      obtain ⟨m', hm', hmm'⟩ := mem_biUnion.1 (support_sum hm)
      have heq : m = m' := mem_singleton.1 (support_monomial_subset hmm')
      subst heq
      have h1 := hml m (mem_filter.1 hm').1 e he
      exact ⟨(mem_insert.1 h1.1).resolve_left (fun h => (mem_filter.1 hm').2 (h ▸ he)), h1.2⟩
    have hQ₁_ml : ∀ m ∈ Q₁.support, ∀ e ∈ m.support, e ∈ S ∧ m e = 1 := fun m hm e he => by
      obtain ⟨m', hm', hmm'⟩ := mem_biUnion.1 (support_sum hm)
      have heq : m = m' - Finsupp.single e₀ 1 := mem_singleton.1 (support_monomial_subset hmm')
      subst heq
      have hme1 : m' e₀ = 1 := (hml m' (mem_filter.1 hm').1 e₀ (mem_filter.1 hm').2).2
      have hne : e ≠ e₀ := by
        intro h
        rw [h] at he
        exact Finsupp.mem_support_iff.1 he (by simp [hme1])
      have he' : e ∈ m'.support := by
        have hp := Finsupp.mem_support_iff.1 he
        have hsub : ((m' - Finsupp.single e₀ 1 : E →₀ ℕ)) e = m' e := by
          simp [Ne.symm hne]
        rw [hsub] at hp
        exact Finsupp.mem_support_iff.2 hp
      have h1 := hml m' (mem_filter.1 hm').1 e he'
      refine ⟨(mem_insert.1 h1.1).resolve_left hne, ?_⟩
      simp [Ne.symm hne, h1.2]
    have hev_indep : ∀ (P : MvPolynomial E ℝ),
        (∀ m ∈ P.support, ∀ e ∈ m.support, e ∈ S ∧ m e = 1) →
        ∀ (z : E → Bool) (b : Bool),
          MvPolynomial.eval (fun e => (-1 : ℝ) ^ (Function.update z e₀ b e).toNat) P =
          MvPolynomial.eval (fun e => (-1 : ℝ) ^ (z e).toNat) P := fun P hP z b =>
      eval_congr_on_support P fun m hm e he => by
        have hne : e ≠ e₀ := fun h => he₀ (h ▸ (hP m hm e he).1)
        simp [Function.update, hne]
    have hQ₀_zero : Q₀ = 0 := by
      refine ih Q₀ hQ₀_ml fun z => ?_
      have hpos := hvan (Function.update z e₀ false)
      have hneg := hvan (Function.update z e₀ true)
      rw [hQ_split, map_add, map_mul, eval_X, hev_indep Q₀ hQ₀_ml, hev_indep Q₁ hQ₁_ml] at hpos hneg
      simp only [Function.update_self, Bool.toNat_false, pow_zero, one_mul] at hpos
      simp only [Function.update_self, Bool.toNat_true, pow_one, neg_mul, one_mul] at hneg
      linarith
    have hQ₁_zero : Q₁ = 0 := by
      refine ih Q₁ hQ₁_ml fun z => ?_
      have hpos := hvan (Function.update z e₀ false)
      rw [hQ_split, hQ₀_zero, zero_add, map_mul, eval_X, hev_indep Q₁ hQ₁_ml] at hpos
      simpa using hpos
    rw [hQ_split, hQ₀_zero, hQ₁_zero, mul_zero, add_zero]

/-- **Local `±1` ideal membership for arbitrary-width parity constraints over `ℝ`**: any polynomial
`Q` supported on `B` that vanishes on all parity-valid `±1` assignments to `B` is a sum
`∑ g_j * h_j` with `h_j ∈ {parityPoly ℝ B c} ∪ {X e ^ 2 - 1 | e ∈ B}` and
`totalDegree (g_j * h_j) ≤ max Q.totalDegree (2 * #B)`. -/
theorem sos_ideal_of_vanishes_on_parity {E : Type*}
    (B : Finset E) (c : Bool)
    (Q : MvPolynomial E ℝ)
    (hvars : ∀ m ∈ Q.support, ∀ e ∈ m.support, e ∈ B)
    (hvan : ∀ x : E → Bool, parityOn B x = c →
      MvPolynomial.eval (fun e => (-1 : ℝ) ^ (x e).toNat) Q = 0) :
    ∃ L : List (MvPolynomial E ℝ × MvPolynomial E ℝ),
      (∀ p ∈ L, (p.2 = ParitySystem.parityPoly ℝ B c ∨ ∃ e ∈ B, p.2 = X e ^ 2 - 1) ∧
        (p.1 * p.2).totalDegree ≤ max Q.totalDegree (2 * #B)) ∧
      Q = (L.map fun p => p.1 * p.2).sum := by
  classical
  by_cases hB : B = ∅
  · subst hB
    obtain ⟨a, hconst⟩ : ∃ a : ℝ, Q = C a := by
      refine ⟨Q.coeff 0, ?_⟩
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, ite_eq_right_iff.mpr fun h => absurd h.symm hm]
        by_contra hne
        obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.2 hm
        exact notMem_empty e (hvars m (mem_support_iff.2 hne) e he)
    cases c with
    | false =>
      have h0 : a = 0 := by
        have h := hvan (fun _ => false) (by simp [parityOn])
        rwa [hconst, eval_C] at h
      exact ⟨[], by simp, by simp [hconst, h0]⟩
    | true =>
      refine ⟨[(C (a / 2), ParitySystem.parityPoly ℝ ∅ true)], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · refine ⟨Or.inl rfl, ?_⟩
          have hdeg0 :
              (ParitySystem.parityPoly ℝ (∅ : Finset E) true).totalDegree ≤ #(∅ : Finset E) :=
            ParitySystem.totalDegree_parityPoly_le ∅ true
          exact (totalDegree_C_mul_le_deg _ _).trans (hdeg0.trans (by simp))
        · cases hp'
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hconst, ParitySystem.parityPoly, prod_empty,
          show (1 : MvPolynomial E ℝ) = C 1 from (map_one C).symm, ← map_sub, ← map_mul]
        congr 1
        simp only [Bool.toNat_true, pow_one]
        ring
  obtain ⟨Q_ml, L1, hml, hL1, hQeq⟩ := exists_pm1_multilinear_decomp B Q hvars
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.2 hB
  have hstep_m : ∀ (m : E →₀ ℕ), (∀ e ∈ m.support, e ∈ B ∧ m e = 1) → e₀ ∈ m.support →
      ∃ (r : MvPolynomial E ℝ) (Lm : List (MvPolynomial E ℝ × MvPolynomial E ℝ)),
        (∀ m' ∈ r.support, ∀ e ∈ m'.support, e ∈ B.erase e₀ ∧ m' e = 1) ∧
        (∀ p ∈ Lm, (p.2 = ParitySystem.parityPoly ℝ B c ∨ ∃ e ∈ B, p.2 = X e ^ 2 - 1) ∧
          (p.1 * p.2).totalDegree ≤ 2 * #B) ∧
        (monomial m (1 : ℝ) : MvPolynomial E ℝ) = r + (Lm.map fun p => p.1 * p.2).sum := by
    intro m hm hme0
    let S := m.support
    have hSB : S ⊆ B := fun e he => (hm e he).1
    have hprod_m : (monomial m (1 : ℝ) : MvPolynomial E ℝ) = ∏ e ∈ S, X e := by
      have hm_eq : m = ∑ e ∈ S, Finsupp.single e 1 := by
        ext e
        rw [finsupp_sum_apply]
        simp only [Finsupp.single_apply, Finset.sum_ite_eq', S]
        by_cases he : e ∈ m.support
        · simp [he, (hm e he).2]
        · simp [he, Finsupp.notMem_support_iff.1 he]
      rw [prod_X_eq_monomial, hm_eq]
    let T := B \ S
    have hT_card : #T ≤ #B := card_le_card sdiff_subset
    let P_prod : MvPolynomial E ℝ := (∏ e ∈ T, X e) * (∏ e ∈ B, X e)
    have hP_deg : P_prod.totalDegree ≤ 2 * #B := by
      have hT_deg : (∏ e ∈ T, (X e : MvPolynomial E ℝ)).totalDegree ≤ #T :=
        (totalDegree_finsetProd _ _).trans (by
          calc ∑ e ∈ T, (X e : MvPolynomial E ℝ).totalDegree ≤ ∑ _ ∈ T, 1 :=
                sum_le_sum fun _ _ => totalDegree_X_le_one _
            _ = #T := by simp)
      have hB_deg : (∏ e ∈ B, (X e : MvPolynomial E ℝ)).totalDegree ≤ #B :=
        (totalDegree_finsetProd _ _).trans (by
          calc ∑ e ∈ B, (X e : MvPolynomial E ℝ).totalDegree ≤ ∑ _ ∈ B, 1 :=
                sum_le_sum fun _ _ => totalDegree_X_le_one _
            _ = #B := by simp)
      exact (totalDegree_mul _ _).trans (by omega)
    have hP_vars : ∀ m' ∈ P_prod.support, ∀ e ∈ m'.support, e ∈ B := by
      intro m' hm' e he
      have hPB : P_prod = (∏ e ∈ T, X e ^ 2) * (∏ e ∈ S, X e) := by
        have hB_eq : B = T ∪ S := (sdiff_union_of_subset hSB).symm
        dsimp only [P_prod]
        conv_lhs => rw [hB_eq, prod_union disjoint_sdiff_self_left]
        rw [← mul_assoc, ← prod_mul_distrib]
        congr 1; exact prod_congr rfl fun _ _ => (pow_two _).symm
      rw [hPB] at hm'
      have hmon_eq : (∏ e ∈ T, (X e : MvPolynomial E ℝ) ^ 2) * (∏ e ∈ S, X e) =
          monomial (∑ e ∈ T, Finsupp.single e 2 + ∑ e ∈ S, Finsupp.single e 1) 1 := by
        have h1 : (∏ e ∈ T, (X e : MvPolynomial E ℝ) ^ 2) =
            monomial (∑ e ∈ T, Finsupp.single e 2) 1 := by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [prod_insert hat, sum_insert hat, ih, X, monomial_pow, one_pow,
              monomial_mul_monomial, one_mul]; simp
        rw [h1, prod_X_eq_monomial, monomial_mul_monomial, one_mul]
      rw [hmon_eq] at hm'
      have heq := mem_singleton.1 (support_monomial_subset hm')
      subst heq
      have hpos := Finsupp.mem_support_iff.1 he
      by_contra hnotB
      have hnotT : e ∉ T := fun h => hnotB (mem_sdiff.1 h).1
      have hnotS : e ∉ S := fun h => hnotB (hSB h)
      have hz : ((∑ e' ∈ T, Finsupp.single e' 2 + ∑ e' ∈ S, Finsupp.single e' 1 : E →₀ ℕ)) e =
        0 := by
        rw [Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply]
        simp [Finsupp.single_apply, hnotT, hnotS]
      exact hpos hz
    obtain ⟨P_ml, L_red, hPml, hL_red, hP_eq⟩ := exists_pm1_multilinear_decomp B P_prod hP_vars
    have hPml_eq : P_ml = ∏ e ∈ S, X e := by
      have hdiff_zero : P_ml - ∏ e ∈ S, X e = 0 := by
        refine multilinear_eq_zero_of_pm1_eval_zero B _ (fun m' hm' e he => ?_) (fun z => ?_)
        · rw [sub_eq_add_neg] at hm'
          rcases mem_union.1 (support_add hm') with h1 | h2
          · exact hPml m' h1 e he
          · rw [support_neg, ← hprod_m] at h2
            have heq' : m' = m := mem_singleton.1 (support_monomial_subset h2)
            subst heq'
            exact hm e he
        · rw [map_sub, sub_eq_zero]
          have hPB : P_prod = (∏ e ∈ T, X e ^ 2) * (∏ e ∈ S, X e) := by
            have hB_eq : B = T ∪ S := (sdiff_union_of_subset hSB).symm
            dsimp only [P_prod]
            conv_lhs => rw [hB_eq, prod_union disjoint_sdiff_self_left]
            rw [← mul_assoc, ← prod_mul_distrib]
            congr 1; exact prod_congr rfl fun _ _ => (pow_two _).symm
          have hL0 : MvPolynomial.eval (fun e => (-1 : ℝ) ^ (z e).toNat)
              (L_red.map fun p => p.1 * (X p.2 ^ 2 - 1)).sum = 0 := by
            rw [map_list_sum, List.map_map]
            refine List.sum_eq_zero fun y hy => ?_
            obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
            simp only [Function.comp_apply]
            rw [map_mul, map_sub, map_pow, eval_X, map_one]
            cases z p.2 <;> norm_num
          have hev := congrArg (MvPolynomial.eval fun e => (-1 : ℝ) ^ (z e).toNat) hP_eq
          rw [map_add, hL0, add_zero] at hev
          rw [← hev, hPB, map_mul, map_prod]
          have hT1 : ∏ e ∈ T, MvPolynomial.eval (fun e' => (-1 : ℝ) ^ (z e').toNat)
              (X e ^ 2 : MvPolynomial E ℝ) = 1 :=
            Finset.prod_eq_one fun e _ => by
              simp only [map_pow, eval_X]
              cases z e <;> norm_num
          rw [hT1, one_mul]
      exact sub_eq_zero.1 hdiff_zero
    rw [hPml_eq] at hP_eq
    let r : MvPolynomial E ℝ := C ((-1 : ℝ) ^ c.toNat) * (∏ e ∈ T, X e)
    let L_all : List (MvPolynomial E ℝ × MvPolynomial E ℝ) :=
      (∏ e ∈ T, X e, ParitySystem.parityPoly ℝ B c) ::
        L_red.map fun p => (-p.1, X p.2 ^ 2 - 1)
    refine ⟨r, L_all, ?_, ?_, ?_⟩
    · intro m' hm' e he
      have hr_mon : r = monomial (∑ e' ∈ T, Finsupp.single e' 1) ((-1 : ℝ) ^ c.toNat) := by
        dsimp only [r]; rw [prod_X_eq_monomial, C_mul_monomial, mul_one]
      rw [hr_mon] at hm'
      have heq := mem_singleton.1 (support_monomial_subset hm')
      subst heq
      have hpos := Finsupp.mem_support_iff.1 he
      have heT : e ∈ T := by
        by_contra hnot
        refine hpos ?_
        rw [finsupp_sum_apply]
        simp [Finsupp.single_apply, hnot]
      have hne0 : e ≠ e₀ := fun h => (mem_sdiff.1 heT).2 (h ▸ hme0)
      refine ⟨mem_erase.2 ⟨hne0, (mem_sdiff.1 heT).1⟩, ?_⟩
      rw [finsupp_sum_apply]
      simp [Finsupp.single_apply, heT]
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · refine ⟨Or.inl rfl, ?_⟩
        have hT_deg : (∏ e ∈ T, (X e : MvPolynomial E ℝ)).totalDegree ≤ #T :=
          (totalDegree_finsetProd _ _).trans (by
            calc ∑ e ∈ T, (X e : MvPolynomial E ℝ).totalDegree ≤ ∑ _ ∈ T, 1 :=
                  sum_le_sum fun _ _ => totalDegree_X_le_one _
              _ = #T := by simp)
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add hT_deg (ParitySystem.totalDegree_parityPoly_le B c)).trans (by omega))
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
        refine ⟨Or.inr ⟨q.2, (hL_red q hq).1, rfl⟩, ?_⟩
        rw [neg_mul, totalDegree_neg]
        exact (hL_red q hq).2.trans hP_deg
    · rw [hprod_m]
      simp only [L_all, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, neg_mul]
      have hneg_sum : (L_red.map fun x => -(x.1 * (X x.2 ^ 2 - 1))).sum =
          -(L_red.map fun x => x.1 * (X x.2 ^ 2 - 1)).sum :=
        (list_neg_map_sum (fun x => x.1 * (X x.2 ^ 2 - 1)) L_red).symm
      rw [hneg_sum]
      have hpar : (∏ e ∈ T, (X e : MvPolynomial E ℝ)) * ParitySystem.parityPoly ℝ B c =
          P_prod - r := by
        rw [ParitySystem.parityPoly, mul_sub]; dsimp only [P_prod, r]; ring
      rw [hpar, hP_eq]; ring
  have hQml_elim : ∀ (S : Finset (E →₀ ℕ)), (∀ m ∈ S, m ∈ Q_ml.support) →
      ∃ (R_ml : MvPolynomial E ℝ) (L2 : List (MvPolynomial E ℝ × MvPolynomial E ℝ)),
        (∀ m ∈ R_ml.support, ∀ e ∈ m.support, e ∈ B.erase e₀ ∧ m e = 1) ∧
        (∀ p ∈ L2, (p.2 = ParitySystem.parityPoly ℝ B c ∨ ∃ e ∈ B, p.2 = X e ^ 2 - 1) ∧
          (p.1 * p.2).totalDegree ≤ 2 * #B) ∧
        (∑ m ∈ S, monomial m (Q_ml.coeff m)) = R_ml + (L2.map fun p => p.1 * p.2).sum := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact ⟨0, [], by simp, by simp, by simp⟩
    | @insert m S hm ih =>
      obtain ⟨R_ml, L2, hR, hL2, hEq⟩ := ih fun m' hm' => hS m' (mem_insert_of_mem hm')
      have hmQ : m ∈ Q_ml.support := hS m (mem_insert_self m S)
      by_cases hme0 : e₀ ∈ m.support
      · obtain ⟨r, Lm, hr, hLm, hmeq⟩ := hstep_m m (hml m hmQ) hme0
        let Lm' := Lm.map fun p => (C (Q_ml.coeff m) * p.1, p.2)
        refine ⟨C (Q_ml.coeff m) * r + R_ml, Lm' ++ L2, ?_, ?_, ?_⟩
        · intro m' hm' e he
          rcases mem_union.1 (support_add hm') with h1 | h2
          · exact hr m' (by rw [C_mul'] at h1; exact support_smul h1) e he
          · exact hR m' h2 e he
        · intro p hp
          rcases List.mem_append.1 hp with hp1 | hp2
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp1
            refine ⟨(hLm q hq).1, ?_⟩
            rw [mul_assoc]; exact (totalDegree_C_mul_le_deg _ _).trans (hLm q hq).2
          · exact hL2 p hp2
        · rw [sum_insert hm, List.map_append, List.sum_append, hEq]
          have hsc : monomial m (Q_ml.coeff m) =
              C (Q_ml.coeff m) * r + (Lm'.map fun p => p.1 * p.2).sum :=
            scale_monomial_decomp (Q_ml.coeff m) m r Lm id hmeq
          rw [hsc]; ring
      · refine ⟨monomial m (Q_ml.coeff m) + R_ml, L2, ?_, hL2, ?_⟩
        · intro m' hm' e he
          rcases mem_union.1 (support_add hm') with h1 | h2
          · have heq := mem_singleton.1 (support_monomial_subset h1)
            rw [heq] at he ⊢
            have h1' := hml m hmQ e he
            exact ⟨mem_erase.2 ⟨fun h => hme0 (h ▸ he), h1'.1⟩, h1'.2⟩
          · exact hR m' h2 e he
        · rw [sum_insert hm, hEq]; ring
  obtain ⟨R_ml, L2, hR, hL2, hQml_eq⟩ := hQml_elim Q_ml.support (fun _ h => h)
  rw [← Q_ml.as_sum] at hQml_eq
  have hR_zero : R_ml = 0 := by
    refine multilinear_eq_zero_of_pm1_eval_zero (B.erase e₀) R_ml hR fun z => ?_
    let b₀ : Bool := parityOn (B.erase e₀) z ^^ c
    let z' : E → Bool := Function.update z e₀ b₀
    have hpar : parityOn B z' = c := by
      have hB_eq : B = insert e₀ (B.erase e₀) := (insert_erase he₀).symm
      conv_lhs => rw [hB_eq]
      rw [parityOn_insert (notMem_erase e₀ B)]
      have hrest : parityOn (B.erase e₀) z' = parityOn (B.erase e₀) z :=
        parityOn_congr fun e he => by simp [z', (mem_erase.1 he).1]
      rw [hrest]; simp only [z', Function.update_self, b₀]
      cases parityOn (B.erase e₀) z <;> cases c <;> rfl
    have hevQ := hvan z' hpar
    have hevR : MvPolynomial.eval (fun e => (-1 : ℝ) ^ (z' e).toNat) R_ml =
        MvPolynomial.eval (fun e => (-1 : ℝ) ^ (z e).toNat) R_ml :=
      eval_congr_on_support R_ml fun m hm e he => by
        have hne : e ≠ e₀ := (mem_erase.1 (hR m hm e he).1).1
        simp [z', hne]
    rw [← hevR]
    have hL10 : MvPolynomial.eval (fun e => (-1 : ℝ) ^ (z' e).toNat)
        (L1.map fun p => p.1 * (X p.2 ^ 2 - 1)).sum = 0 := by
      rw [map_list_sum, List.map_map]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
      simp only [Function.comp_apply]
      rw [map_mul, map_sub, map_pow, eval_X, map_one]
      cases z' p.2 <;> norm_num
    have hL20 : MvPolynomial.eval (fun e => (-1 : ℝ) ^ (z' e).toNat)
        (L2.map fun p => p.1 * p.2).sum = 0 := by
      rw [map_list_sum, List.map_map]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      simp only [Function.comp_apply]
      rw [map_mul]
      rcases (hL2 p hp).1 with hp_eq | ⟨e, _, hp_eq⟩
      · rw [hp_eq, ParitySystem.parityPoly, map_sub, map_prod, eval_C]
        simp only [eval_X, prod_neg_one_pow_eq_parityOn, hpar, sub_self, mul_zero]
      · rw [hp_eq, map_sub, map_pow, eval_X, map_one]
        cases z' e <;> norm_num
    rw [hQeq, hQml_eq, map_add, map_add, hL10, hL20, add_zero, add_zero] at hevQ
    exact hevQ
  refine ⟨L2 ++ L1.map (fun p => (p.1, X p.2 ^ 2 - 1)), ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp2 | hp1
    · exact ⟨(hL2 p hp2).1, (hL2 p hp2).2.trans (le_max_right _ _)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp1
      exact ⟨Or.inr ⟨q.2, (hL1 q hq).1, rfl⟩, (hL1 q hq).2.trans (le_max_left _ _)⟩
  · rw [hQeq, hQml_eq, hR_zero, zero_add, List.map_append, List.sum_append]
    simp [List.map_map, Function.comp_def]

/-- Bounded-width (`1 ≤ #B ≤ 3`, degree `≤ 6`) specialization of
`sos_ideal_of_vanishes_on_parity`: any polynomial `Q` supported on `B` (`1 ≤ #B ≤ 3`) of total
degree `≤ 6` that vanishes on all parity-valid `±1` assignments to `B` is a sum `∑ g_j * h_j` with
`h_j ∈ {parityPoly ℝ B c} ∪ {X e ^ 2 - 1 | e ∈ B}` and `totalDegree (g_j * h_j) ≤ 6`. -/
theorem local_sos_ideal_of_vanishes_on_parity {E : Type*}
    (B : Finset E) (c : Bool) (hB1 : 1 ≤ #B) (hB3 : #B ≤ 3)
    (Q : MvPolynomial E ℝ) (hdeg : Q.totalDegree ≤ 6)
    (hvars : ∀ m ∈ Q.support, ∀ e ∈ m.support, e ∈ B)
    (hvan : ∀ x : E → Bool, parityOn B x = c →
      MvPolynomial.eval (fun e => (-1 : ℝ) ^ (x e).toNat) Q = 0) :
    ∃ L : List (MvPolynomial E ℝ × MvPolynomial E ℝ),
      (∀ p ∈ L, (p.2 = ParitySystem.parityPoly ℝ B c ∨ ∃ e ∈ B, p.2 = X e ^ 2 - 1) ∧
        (p.1 * p.2).totalDegree ≤ 6) ∧
      Q = (L.map fun p => p.1 * p.2).sum := by
  have _ := hB1
  obtain ⟨L, hL, hQ⟩ := sos_ideal_of_vanishes_on_parity B c Q hvars hvan
  exact ⟨L, fun p hp => ⟨(hL p hp).1, (hL p hp).2.trans (max_le hdeg (by omega))⟩, hQ⟩

end LocalIdeal

end PaperLib.ProofComplexity
