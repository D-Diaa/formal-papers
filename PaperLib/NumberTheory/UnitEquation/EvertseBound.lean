module

public import PaperLib.NumberTheory.UnitEquation.RatSUnit

import PaperLib.NumberTheory.UnitEquation.EvertseCell
import Mathlib.Data.Sym.Card

/-!
# Evertse's Quantitative Bound for the Rational $S$-Unit Equation

This module proves **Evertse's Theorem** (Evertse 1984, Theorem 1) for the two-term rational
$S$-unit equation $x + y = 1$ over `ℚ` under standard Lean axioms, establishing both finiteness
and the explicit
uniform bound
$$
|\{ (x, y) \in U_S \times U_S : x + y = 1 \}| \le 3 \cdot 7^{2 |S| + 3}
$$
for every finite set `S : Finset ℕ`.

## Main declarations

- `TauCeti.finite_ratSUnitAbcTripleSet`: finiteness of the reduced coprime integer $S$-unit `abc`
  triple set `TauCeti.ratSUnitAbcTripleSet S`
- `TauCeti.finite_ratSUnitSolutionSet`: finiteness of the rational $S$-unit solution set
  `TauCeti.ratSUnitSolutionSet S`
- `TauCeti.ncard_ratSUnitAbcTripleSet_le_evertse`: quantitative bound
  `(ratSUnitAbcTripleSet S).ncard ≤ 3 * 7 ^ (2 * S.card + 3)`
- `TauCeti.ncard_ratSUnitSolutionSet_le_evertse`: Evertse's quantitative bound
  `(ratSUnitSolutionSet S).ncard ≤ 3 * 7 ^ (2 * S.card + 3)` for every finite set `S : Finset ℕ`
- `TauCeti.ncard_ratSUnitSolutionSet_empty_le_evertse`,
  `TauCeti.ncard_ratSUnitSolutionSet_singleton_two_le_evertse`: small-`S` witnesses

## Proof overview

1. **Reduction to prime sets and positive ordered triples**: replace `S` by `S.filter Nat.Prime`
   (leaving `Nat.factoredNumbers S` and `ratSUnitAbcTripleSet S` unchanged), and project each
   `(u, v, w) ∈ ratSUnitAbcTripleSet S` to the ordered positive coprime triple `(a, b, c)` obtained
   by sorting `(|u|, |v|, w)` with `1 ≤ a ≤ b`, `a + b = c`, and `Nat.Coprime a b`. Each fiber has
   at most `6` elements, so `(ratSUnitSolutionSet S).ncard ≤ 6 * (PosTriples S).ncard`.
2. **Small supports (`S.card ≤ 1`)**: directly classify `PosTriples S` (`∅` for `S = ∅`, and
   `⊆ {(1, 1, 2)}` for `S = {p}`).
3. **Small solutions (`c ≤ 100000`)**: decompose `(a, b, c)` into cube-free parts and cube roots
   modulo cubes (`≤ 7 ^ |S|` cosets by pairwise coprimality); in each coset `u ≤ 36` and `v ≤ 46`,
   giving at most `1656 * 7 ^ |S|` small triples.
4. **Large solutions (`100000 < c`)**: split into `3` cases according to which of `a, b, c` has at
   most `|S| / 3` prime factors, excise `p = 3` if `v_3(x) = 1` so `|z|_3 ≤ 1/9` whenever `3 ∈ T`,
   partition by cube-free cosets on `S \ T` (`≤ 5 ^ (s - t)`), mod-`p` cube-root branches on `T`
   (`≤ 3 ^ t`), and an integer simplex cover of weight sum `8 / 9` (`≤ 3 * 24 ^ t` cells).
5. **Cell cardinality and combinatorial assembly**: by `EvertseCell.gap_principle_of_cell`,
   `EvertseCell.no_huge_gap_of_cell`, and `EvertseCell.finite_and_ncard_le_of_gap_and_bound`, each
   cell is finite of cardinality `≤ 21`. Summing over `t ≤ s / 3` yields
   `2 * (PosTriples S).ncard ≤ 7 ^ (2 * s + 3)` for all `s ≥ 2`.
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### Step 1: Prime-Support Reduction and `S_3`-Orbit Projection to Positive Triples -/

private lemma factoredNumbers_filter_prime (S : Finset ℕ) :
    Nat.factoredNumbers (S.filter Nat.Prime) = Nat.factoredNumbers S := by
  ext n
  simp only [Nat.mem_factoredNumbers_iff_primeFactors_subset, Finset.subset_iff,
    Finset.mem_filter]
  exact ⟨fun ⟨h0, hs⟩ ↦ ⟨h0, fun p hp ↦ (hs hp).1⟩,
    fun ⟨h0, hs⟩ ↦ ⟨h0, fun p hp ↦ ⟨hs hp, Nat.prime_of_mem_primeFactors hp⟩⟩⟩

private lemma ratSUnitAbcTripleSet_filter_prime (S : Finset ℕ) :
    ratSUnitAbcTripleSet (S.filter Nat.Prime) = ratSUnitAbcTripleSet S := by
  ext t; simp [mem_ratSUnitAbcTripleSet, factoredNumbers_filter_prime]

private def posTriples (S : Finset ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t : ℕ × ℕ × ℕ |
    1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      t.1 ∈ Nat.factoredNumbers S ∧ t.2.1 ∈ Nat.factoredNumbers S ∧
      t.2.2 ∈ Nat.factoredNumbers S}

private lemma coprime_of_posTriple {S : Finset ℕ} {a b c : ℕ} (h : (a, b, c) ∈ posTriples S) :
    Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c := by
  obtain ⟨_, _, habc, hcop, _, _, _⟩ := h
  dsimp only at habc hcop
  refine ⟨hcop, ?_, ?_⟩
  · rw [← habc, add_comm]; exact (Nat.coprime_add_self_left.mpr hcop.symm).symm
  · rw [← habc]; exact (Nat.coprime_add_self_left.mpr hcop).symm

private lemma primeFactors_disjoint_of_coprime {x y : ℕ} (h : Nat.Coprime x y) :
    Disjoint x.primeFactors y.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpx hpy
  exact (Nat.prime_of_mem_primeFactors hpx).not_dvd_one
    (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpx) (Nat.dvd_of_mem_primeFactors hpy))

private def tripleFiber (t : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ × ℤ) :=
  {((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)), ((t.2.1 : ℤ), (t.1 : ℤ), (t.2.2 : ℤ)),
   ((t.2.2 : ℤ), -(t.1 : ℤ), (t.2.1 : ℤ)), (-(t.1 : ℤ), (t.2.2 : ℤ), (t.2.1 : ℤ)),
   ((t.2.2 : ℤ), -(t.2.1 : ℤ), (t.1 : ℤ)), (-(t.2.1 : ℤ), (t.2.2 : ℤ), (t.1 : ℤ))}

private lemma card_tripleFiber_le (t : ℕ × ℕ × ℕ) : (tripleFiber t).card ≤ 6 := by
  unfold tripleFiber
  repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

private lemma mem_biUnion_tripleFiber_of_mem_abc {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) :
    ∃ p ∈ posTriples S, t ∈ tripleFiber p := by
  rcases t with ⟨u, v, w⟩
  have huw := Int.isCoprime_iff_nat_coprime.mp (isCoprime_fst_thd_of_mem_ratSUnitAbcTripleSet ht)
  have hvw := Int.isCoprime_iff_nat_coprime.mp (isCoprime_snd_thd_of_mem_ratSUnitAbcTripleSet ht)
  obtain ⟨huvw, hw_pos, huv, huS, hvS, hwS⟩ := ht
  dsimp only at huvw hw_pos huv huS hvS hwS huw hvw
  have huv_nat : Nat.Coprime u.natAbs v.natAbs := Int.isCoprime_iff_nat_coprime.mp huv
  have hu0 : 1 ≤ u.natAbs := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers huS)
  have hv0 : 1 ≤ v.natAbs := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hvS)
  have hw0 : 1 ≤ w.natAbs := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hwS)
  have hwn : (w.natAbs : ℤ) = w := Int.natAbs_of_nonneg hw_pos.le
  by_cases hu_pos : 0 < u
  · have hun : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu_pos.le
    by_cases hv_pos : 0 < v
    · have hvn : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv_pos.le
      have hsum : u.natAbs + v.natAbs = w.natAbs := by omega
      by_cases hle : u.natAbs ≤ v.natAbs
      · exact ⟨(u.natAbs, v.natAbs, w.natAbs), ⟨hu0, hle, hsum, huv_nat, huS, hvS, hwS⟩,
          by simp [tripleFiber, hun, hvn, hwn]⟩
      · exact ⟨(v.natAbs, u.natAbs, w.natAbs),
          ⟨hv0, le_of_not_ge hle, by rw [add_comm, hsum], huv_nat.symm, hvS, huS, hwS⟩,
          by simp [tripleFiber, hun, hvn, hwn]⟩
    · have hvn : -(v.natAbs : ℤ) = v := by omega
      have hsum : v.natAbs + w.natAbs = u.natAbs := by omega
      by_cases hle : v.natAbs ≤ w.natAbs
      · exact ⟨(v.natAbs, w.natAbs, u.natAbs), ⟨hv0, hle, hsum, hvw, hvS, hwS, huS⟩, by
          simp only [tripleFiber, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          exact Or.inr (Or.inr (Or.inl ⟨hun.symm, hvn.symm, hwn.symm⟩))⟩
      · exact ⟨(w.natAbs, v.natAbs, u.natAbs),
          ⟨hw0, le_of_not_ge hle, by rw [add_comm, hsum], hvw.symm, hwS, hvS, huS⟩, by
          simp only [tripleFiber, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hun.symm, hvn.symm, hwn.symm⟩))))⟩
  · have hun : -(u.natAbs : ℤ) = u := by omega
    have hvn : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg (by omega : 0 ≤ v)
    have hsum : u.natAbs + w.natAbs = v.natAbs := by omega
    by_cases hle : u.natAbs ≤ w.natAbs
    · exact ⟨(u.natAbs, w.natAbs, v.natAbs), ⟨hu0, hle, hsum, huw, huS, hwS, hvS⟩, by
        simp only [tripleFiber, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hun.symm, hvn.symm, hwn.symm⟩)))⟩
    · exact ⟨(w.natAbs, u.natAbs, v.natAbs),
        ⟨hw0, le_of_not_ge hle, by rw [add_comm, hsum], huw.symm, hwS, huS, hvS⟩, by
        simp only [tripleFiber, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hun.symm, hvn.symm, hwn.symm⟩))))⟩

private lemma finite_and_ncard_abc_of_posTriples {S : Finset ℕ}
    (hfin : (posTriples S).Finite) :
    (ratSUnitAbcTripleSet S).Finite ∧
      (ratSUnitAbcTripleSet S).ncard ≤ 6 * (posTriples S).ncard := by
  classical
  let P : Finset (ℕ × ℕ × ℕ) := hfin.toFinset
  have hsub : ratSUnitAbcTripleSet S ⊆ ((P.biUnion tripleFiber : Finset (ℤ × ℤ × ℤ)) : Set _) :=
    fun t ht ↦ by
      obtain ⟨p, hp, htp⟩ := mem_biUnion_tripleFiber_of_mem_abc ht
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hfin.mem_toFinset.mpr hp, htp⟩)
  refine ⟨(P.biUnion tripleFiber).finite_toSet.subset hsub, ?_⟩
  calc (ratSUnitAbcTripleSet S).ncard
      ≤ ((P.biUnion tripleFiber : Finset (ℤ × ℤ × ℤ)) : Set _).ncard :=
        Set.ncard_le_ncard hsub (P.biUnion tripleFiber).finite_toSet
    _ = (P.biUnion tripleFiber).card := Set.ncard_coe_finset _
    _ ≤ ∑ p ∈ P, (tripleFiber p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, 6 := Finset.sum_le_sum fun p _ ↦ card_tripleFiber_le p
    _ = 6 * (posTriples S).ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card _ hfin]

/-! ### Step 2: General Counting Helpers and `S.card ≤ 1` -/

private lemma finite_and_ncard_le_of_finset_sum {α β : Type*} {A : Set α} {I : Finset β}
    (f : α → β) (hf : ∀ x ∈ A, f x ∈ I) (bound : β → ℕ)
    (hfib : ∀ i ∈ I, ({x ∈ A | f x = i}).Finite ∧ ({x ∈ A | f x = i}).ncard ≤ bound i) :
    A.Finite ∧ A.ncard ≤ ∑ i ∈ I, bound i := by
  classical
  have hAeq : A = ⋃ i ∈ (I : Set β), {x ∈ A | f x = i} := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨f x, hf x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  refine ⟨hAeq ▸ I.finite_toSet.biUnion fun i hi ↦ (hfib i hi).1, ?_⟩
  let g : β → Finset α := fun i ↦ if hi : i ∈ I then (hfib i hi).1.toFinset else ∅
  have hsub : A ⊆ ((I.biUnion g : Finset α) : Set α) := fun x hx ↦ by
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨f x, hf x hx, ?_⟩)
    simp only [g, hf x hx, ↓reduceDIte, Set.Finite.mem_toFinset]; exact ⟨hx, rfl⟩
  calc A.ncard ≤ ((I.biUnion g : Finset α) : Set α).ncard :=
        Set.ncard_le_ncard hsub (I.biUnion g).finite_toSet
    _ = (I.biUnion g).card := Set.ncard_coe_finset _
    _ ≤ ∑ i ∈ I, (g i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, bound i := Finset.sum_le_sum fun i hi ↦ by
        simp only [g, hi, ↓reduceDIte]
        rw [← Set.ncard_eq_toFinset_card _ (hfib i hi).1]; exact (hfib i hi).2

private lemma finite_and_ncard_le_of_mapsTo_finset {α β : Type*} {A : Set α} {I : Finset β}
    (f : α → β) (hf : ∀ x ∈ A, f x ∈ I) {B : ℕ}
    (hfib : ∀ i ∈ I, ({x ∈ A | f x = i}).Finite ∧ ({x ∈ A | f x = i}).ncard ≤ B) :
    A.Finite ∧ A.ncard ≤ I.card * B := by
  have ⟨hfin, hle⟩ := finite_and_ncard_le_of_finset_sum f hf (fun _ ↦ B) hfib
  rw [Finset.sum_const, smul_eq_mul] at hle
  exact ⟨hfin, hle⟩

private lemma posTriples_card_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hcard : S.card ≤ 1) :
    (posTriples S).Finite ∧ 2 * (posTriples S).ncard ≤ 7 ^ (2 * S.card + 3) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · obtain rfl := Finset.card_eq_zero.mp h0
    have hempty : posTriples ∅ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ⟨a, b, c⟩ ht ↦ by
      obtain ⟨ha, hb, habc, _, haS, hbS, hcS⟩ := ht; dsimp only at ha hb habc haS hbS hcS
      rw [Nat.factoredNumbers_empty, Set.mem_singleton_iff] at haS hbS hcS; omega
    rw [hempty]; exact ⟨Set.finite_empty, by simp⟩
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hp : p.Prime := hS p (Finset.mem_singleton_self p)
    have hsub : posTriples {p} ⊆ ({(1, 1, 2)} : Set (ℕ × ℕ × ℕ)) := by
      rintro ⟨a, b, c⟩ ht
      have ⟨hab, _, hbc⟩ := coprime_of_posTriple ht
      obtain ⟨ha1, hab_le, habc, _, haS, hbS, hcS⟩ := ht
      dsimp only at ha1 hab_le habc haS hbS hcS
      obtain ⟨ka, rfl⟩ := (mem_factoredNumbers_singleton_prime_iff hp).mp haS
      obtain ⟨kb, rfl⟩ := (mem_factoredNumbers_singleton_prime_iff hp).mp hbS
      obtain ⟨kc, rfl⟩ := (mem_factoredNumbers_singleton_prime_iff hp).mp hcS
      have hnot2 : ∀ m n : ℕ, Nat.Coprime (p ^ m) (p ^ n) → m = 0 ∨ n = 0 := fun m n hcop ↦ by
        by_contra h; push Not at h
        exact hp.not_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p h.1) (dvd_pow_self p h.2))
      have hka0 : ka = 0 := by
        rcases hnot2 ka kb hab with h | rfl
        · exact h
        · rcases ka with _ | ka
          · rfl
          · have : 2 ≤ p ^ (ka + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero _) p)
            simp only [pow_zero] at hab_le; omega
      subst hka0
      have hkb0 : kb = 0 := by
        rcases hnot2 kb kc hbc with h | rfl
        · exact h
        · simp only [pow_zero] at habc hab_le
          have : 1 ≤ p ^ kb := Nat.one_le_pow _ _ hp.pos; omega
      subst hkb0
      simp only [pow_zero] at habc ⊢
      simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]; omega
    refine ⟨(Set.finite_singleton _).subset hsub, ?_⟩
    have hle : (posTriples {p}).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
    simp only [Finset.card_singleton]; omega

/-! ### Step 3: Cube-Free Decomposition (`multiplicity`) and Small Triples (`c ≤ 100000`) -/

private noncomputable def cubeFreePart (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (multiplicity p n % 3)

private noncomputable def cubeRootPart (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (multiplicity p n / 3)

private lemma prod_pow_multiplicity_eq_self {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : n ∈ Nat.factoredNumbers S) :
    ∏ p ∈ S, p ^ multiplicity p n = n := by
  refine (Finset.prod_congr rfl fun p hp ↦ ?_).trans
    (prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hS hn)
  have : Fact p.Prime := ⟨hS p hp⟩; rw [Nat.padicValNat_def]

private lemma cubeFreePart_mul_cubeRootPart_cube {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : n ∈ Nat.factoredNumbers S) :
    cubeFreePart S n * (cubeRootPart S n) ^ 3 = n := by
  unfold cubeFreePart cubeRootPart; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine (Finset.prod_congr rfl fun p _ ↦ ?_).trans (prod_pow_multiplicity_eq_self hS hn)
  rw [← pow_mul, ← pow_add, mul_comm (multiplicity p n / 3) 3, Nat.mod_add_div]

private lemma cubeFreePart_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    0 < cubeFreePart S n := Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _

private lemma cubeRootPart_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    0 < cubeRootPart S n := Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _

private lemma cubeRootPart_cube_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : n ∈ Nat.factoredNumbers S) : (cubeRootPart S n) ^ 3 ≤ n := by
  have h1 : 1 ≤ cubeFreePart S n := cubeFreePart_pos hS n
  have h2 := cubeFreePart_mul_cubeRootPart_cube hS hn; nlinarith

private lemma dvd_of_multiplicity_ne_zero {p n : ℕ} (h : multiplicity p n ≠ 0) : p ∣ n := by
  by_contra hdvd; exact h (multiplicity_eq_zero_of_not_dvd hdvd)

private lemma multiplicity_eq_zero_of_coprime {p a b : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime a b) (ha : multiplicity p a ≠ 0) : multiplicity p b = 0 := by
  by_contra hb
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
    (dvd_of_multiplicity_ne_zero ha) (dvd_of_multiplicity_ne_zero hb))

private def sevenTriples : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2)}

private lemma mod3_triple_mem_seven {p a b c : ℕ} (hp : p.Prime)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    (multiplicity p a % 3, multiplicity p b % 3, multiplicity p c % 3) ∈ sevenTriples := by
  have hlt : ∀ n : ℕ, n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := fun n ↦ by omega
  by_cases ha : multiplicity p a = 0
  · by_cases hb : multiplicity p b = 0
    · rcases hlt (multiplicity p c) with h | h | h <;> simp [sevenTriples, ha, hb, h]
    · have hc := multiplicity_eq_zero_of_coprime hp hbc hb
      rcases hlt (multiplicity p b) with h | h | h <;> simp [sevenTriples, ha, hc, h]
  · have hb := multiplicity_eq_zero_of_coprime hp hab ha
    have hc := multiplicity_eq_zero_of_coprime hp hac ha
    rcases hlt (multiplicity p a) with h | h | h <;> simp [sevenTriples, hb, hc, h]

private lemma small_posTriples_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ({t ∈ posTriples S | t.2.2 ≤ 100000}).Finite ∧
      ({t ∈ posTriples S | t.2.2 ≤ 100000}).ncard ≤ 1656 * 7 ^ S.card := by
  classical
  let I : Finset (S → ℕ × ℕ × ℕ) := Fintype.piFinset (fun _ : S ↦ sevenTriples)
  have hI_card : I.card = 7 ^ S.card := by simp [I, Fintype.card_piFinset, sevenTriples]
  let key : ℕ × ℕ × ℕ → (S → ℕ × ℕ × ℕ) := fun t p ↦
    (multiplicity p.1 t.1 % 3, multiplicity p.1 t.2.1 % 3, multiplicity p.1 t.2.2 % 3)
  have hkey_mem : ∀ t ∈ ({t ∈ posTriples S | t.2.2 ≤ 100000}), key t ∈ I := fun ⟨a, b, c⟩ ht ↦
    have ⟨hab, hac, hbc⟩ := coprime_of_posTriple ht.1
    Fintype.mem_piFinset.mpr fun p ↦ mod3_triple_mem_seven (hS p.1 p.2) hab hac hbc
  have hfib : ∀ k ∈ I,
      ({t ∈ {t ∈ posTriples S | t.2.2 ≤ 100000} | key t = k}).Finite ∧
      ({t ∈ {t ∈ posTriples S | t.2.2 ≤ 100000} | key t = k}).ncard ≤ 1656 := by
    intro k _
    let βa : ℕ := ∏ p : S, p.1 ^ (k p).1
    let βb : ℕ := ∏ p : S, p.1 ^ (k p).2.1
    let box : Finset (ℕ × ℕ) := Finset.Icc 1 36 ×ˢ Finset.Icc 1 46
    let recon : ℕ × ℕ → ℕ × ℕ × ℕ := fun uv ↦
      (βa * uv.1 ^ 3, βb * uv.2 ^ 3, βa * uv.1 ^ 3 + βb * uv.2 ^ 3)
    have hsub : {t ∈ {t ∈ posTriples S | t.2.2 ≤ 100000} | key t = k} ⊆
        ((box.image recon : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
      rintro ⟨a, b, c⟩ ⟨⟨ht, hc⟩, hkeq⟩
      obtain ⟨ha1, hab_le, habc, _, haS, hbS, _⟩ := ht
      dsimp only at ha1 hab_le habc haS hbS hc
      have hβa : cubeFreePart S a = βa := by
        unfold cubeFreePart; rw [← Finset.prod_attach S]
        exact Finset.prod_congr rfl fun p _ ↦ by
          have := congrArg (fun f ↦ (f p).1) hkeq; simp only [key] at this; rw [this]
      have hβb : cubeFreePart S b = βb := by
        unfold cubeFreePart; rw [← Finset.prod_attach S]
        exact Finset.prod_congr rfl fun p _ ↦ by
          have := congrArg (fun f ↦ (f p).2.1) hkeq; simp only [key] at this; rw [this]
      have ha_eq := hβa ▸ cubeFreePart_mul_cubeRootPart_cube hS haS
      have hb_eq := hβb ▸ cubeFreePart_mul_cubeRootPart_cube hS hbS
      have hu3 : (cubeRootPart S a) ^ 3 ≤ 50000 := (cubeRootPart_cube_le hS haS).trans (by omega)
      have hv3 : (cubeRootPart S b) ^ 3 ≤ 100000 := (cubeRootPart_cube_le hS hbS).trans (by omega)
      have hu36 : cubeRootPart S a ≤ 36 := by
        by_contra hlt; push Not at hlt
        have : 37 ^ 3 ≤ (cubeRootPart S a) ^ 3 := Nat.pow_le_pow_left hlt 3; omega
      have hv46 : cubeRootPart S b ≤ 46 := by
        by_contra hlt; push Not at hlt
        have : 47 ^ 3 ≤ (cubeRootPart S b) ^ 3 := Nat.pow_le_pow_left hlt 3; omega
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(cubeRootPart S a, cubeRootPart S b),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨cubeRootPart_pos hS a, hu36⟩,
          Finset.mem_Icc.mpr ⟨cubeRootPart_pos hS b, hv46⟩⟩, by simp [recon, ha_eq, hb_eq, habc]⟩)
    refine ⟨(box.image recon).finite_toSet.subset hsub, ?_⟩
    calc _ ≤ ((box.image recon : Finset (ℕ × ℕ × ℕ)) : Set _).ncard :=
          Set.ncard_le_ncard hsub (box.image recon).finite_toSet
      _ = (box.image recon).card := Set.ncard_coe_finset _
      _ ≤ box.card := Finset.card_image_le
      _ = 1656 := by simp [box]
  have ⟨hfin, hcard⟩ := finite_and_ncard_le_of_mapsTo_finset key hkey_mem hfib
  rw [hI_card, mul_comm] at hcard; exact ⟨hfin, hcard⟩

/-! ### Step 4: Combinatorial Bounds (Simplex Weights & Mod-`p` Cube Roots) -/

private lemma choose_nine_mul_add_eight_le (t : ℕ) :
    Nat.choose (9 * t + 8) t ≤ 3 * 24 ^ t := by
  have hbinom : Nat.choose (9 * t + 8) t * 8 ^ (8 * t + 8) ≤ 9 ^ (9 * t + 8) := by
    have h1 : 1 ^ t * 8 ^ (9 * t + 8 - t) * Nat.choose (9 * t + 8) t ≤ (1 + 8) ^ (9 * t + 8) := by
      rw [add_pow]
      exact Finset.single_le_sum
        (f := fun m ↦ 1 ^ m * 8 ^ (9 * t + 8 - m) * Nat.choose (9 * t + 8) m)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [one_pow, one_mul, show 9 * t + 8 - t = 8 * t + 8 by omega,
      show 1 + 8 = 9 by rfl, mul_comm] at h1
    exact h1
  have hpow9 : 9 ^ (9 * t + 8) ≤ (3 * 24 ^ t) * 8 ^ (8 * t + 8) := by
    calc 9 ^ (9 * t + 8) = 9 ^ 8 * (9 ^ 9) ^ t := by rw [pow_add, pow_mul, mul_comm]
      _ ≤ (3 * 8 ^ 8) * (24 * 8 ^ 8) ^ t :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) t)
      _ = (3 * 24 ^ t) * (8 ^ 8 * (8 ^ 8) ^ t) := by rw [mul_pow]; ring
      _ = (3 * 24 ^ t) * 8 ^ (8 * t + 8) := by rw [← pow_mul, ← pow_add, add_comm]
  exact Nat.le_of_mul_le_mul_right (hbinom.trans hpow9) (by positivity)

private def simplexWeightFinset (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (α → Fin (8 * Fintype.card α + 1)) :=
  Finset.univ.filter fun w ↦ ∑ x : α, (w x : ℕ) = 8 * Fintype.card α

private lemma card_simplexWeightFinset_le {α : Type*} [Fintype α] [DecidableEq α]
    (hpos : 0 < Fintype.card α) :
    (simplexWeightFinset α).card ≤ Nat.choose (9 * Fintype.card α - 1) (Fintype.card α - 1) := by
  classical
  let m := Fintype.card α
  let toSym : (α → Fin (8 * m + 1)) → Sym α (8 * m) := fun w ↦
    if hw : ∑ x : α, (w x : ℕ) = 8 * m then
      ⟨∑ x : α, Multiset.replicate (w x : ℕ) x, by simp [Multiset.card_sum, hw]⟩
    else
      ⟨Multiset.replicate (8 * m) ((Fintype.equivFin α).symm ⟨0, hpos⟩), by simp⟩
  have hinj : Set.InjOn toSym ((simplexWeightFinset α : Finset _) : Set _) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : ∑ x : α, (w₁ x : ℕ) = 8 * m := (Finset.mem_filter.mp hw₁).2
    have h2 : ∑ x : α, (w₂ x : ℕ) = 8 * m := (Finset.mem_filter.mp hw₂).2
    simp only [toSym, h1, h2, ↓reduceDIte] at heq
    have hval := congrArg Subtype.val heq
    funext x; apply Fin.ext
    have hc := congrArg (Multiset.count x) hval
    simp only [Multiset.count_sum', Multiset.count_replicate] at hc
    simpa using hc
  calc (simplexWeightFinset α).card
      ≤ (Finset.univ : Finset (Sym α (8 * m))).card :=
        Finset.card_le_card_of_injOn toSym (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = Nat.choose (m + 8 * m - 1) (8 * m) := by
        rw [Finset.card_univ, Sym.card_sym_eq_choose (8 * m)]
    _ = Nat.choose (9 * m - 1) (m - 1) := by
        rw [show m + 8 * m - 1 = 9 * m - 1 by omega,
          ← Nat.choose_symm (by omega : 8 * m ≤ 9 * m - 1), show 9 * m - 1 - 8 * m = m - 1 by omega]

private lemma exists_le_sum_eq {ι : Type*} (s : Finset ι) :
    ∀ (k : ι → ℕ) (N : ℕ), N ≤ ∑ x ∈ s, k x →
      ∃ w : ι → ℕ, (∀ x ∈ s, w x ≤ k x) ∧ ∑ x ∈ s, w x = N := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro k N hN; simp only [Finset.sum_empty] at hN
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp; omega⟩
  · intro a s ha ih k N hN
    rw [Finset.sum_insert ha] at hN
    let wa := min (k a) N
    obtain ⟨w, hw_le, hw_sum⟩ := ih k (N - wa) (by omega)
    refine ⟨Function.update w a wa, fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp [wa]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxs ha)]; exact hw_le x hxs
    · rw [Finset.sum_insert ha, Function.update_self,
        Finset.sum_congr rfl fun x hx ↦
          Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _, hw_sum]; omega

private lemma exists_simplex_weights {α : Type*} [Fintype α]
    (hpos : 0 < Fintype.card α) {R : ℝ} (hR : 1 < R) {val : α → ℝ}
    (hval_pos : ∀ i, 0 < val i) (hval_le : ∀ i, val i ≤ 1)
    (hprod : ∏ i, val i ≤ R⁻¹) :
    ∃ w : α → Fin (8 * Fintype.card α + 1),
      (∑ i, (w i : ℕ) = 8 * Fintype.card α) ∧
      ∀ i, val i ≤ R ^ (-(((w i : ℕ) : ℝ) / (9 * (Fintype.card α : ℝ)))) := by
  let m := Fintype.card α
  have hne : Nonempty α := Fintype.card_pos_iff.mp hpos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hpos
  have hlogR : 0 < Real.log R := Real.log_pos hR
  let t : α → ℝ := fun i ↦ (-Real.log (val i)) / Real.log R
  have ht_nonneg : ∀ i, 0 ≤ t i := fun i ↦
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hval_pos i).le (hval_le i))) hlogR.le
  have ht_sum : 1 ≤ ∑ i, t i := by
    have hlog_prod := Real.log_le_log (Finset.prod_pos fun i _ ↦ hval_pos i) hprod
    rw [Real.log_prod fun i _ ↦ (hval_pos i).ne', Real.log_inv] at hlog_prod
    have h1 : Real.log R ≤ ∑ i, -Real.log (val i) := by rw [Finset.sum_neg_distrib]; linarith
    have hsum_t : ∑ i, t i = (∑ i, -Real.log (val i)) / Real.log R := by
      simp only [t, ← Finset.sum_div]
    rwa [hsum_t, one_le_div hlogR]
  let k : α → ℕ := fun i ↦ Nat.floor ((9 * (m : ℝ)) * t i)
  have hk_sum : 8 * m ≤ ∑ i, k i := by
    have hreal : (8 * (m : ℝ)) < ((∑ i, k i : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      have hstep := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
        fun i _ ↦ Nat.sub_one_lt_floor ((9 * (m : ℝ)) * t i)
      have hleft : ∑ i : α, ((9 * (m : ℝ)) * t i - 1) =
          (9 * (m : ℝ)) * (∑ i, t i) - (m : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
      nlinarith
    have hnat : 8 * m < ∑ i, k i := by exact_mod_cast hreal
    omega
  obtain ⟨w, hw_le, hw_sum⟩ := exists_le_sum_eq Finset.univ k (8 * m) hk_sum
  have hw_lt : ∀ i : α, w i < 8 * m + 1 := fun i ↦ by
    have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  refine ⟨fun i ↦ ⟨w i, hw_lt i⟩, hw_sum, fun i ↦ ?_⟩
  have hwi_nat : (w i : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hw_le i (Finset.mem_univ i)
  have hwi_le : (w i : ℝ) ≤ (9 * (m : ℝ)) * t i :=
    hwi_nat.trans (Nat.floor_le (mul_nonneg (by positivity) (ht_nonneg i)))
  have hlog_le : Real.log (val i) ≤ -((w i : ℝ) / (9 * (m : ℝ))) * Real.log R := by
    have hw_div : (w i : ℝ) / (9 * (m : ℝ)) ≤ t i := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hmul := (le_div_iff₀ hlogR).mp hw_div
    linarith
  calc val i = Real.exp (Real.log (val i)) := (Real.exp_log (hval_pos i)).symm
    _ ≤ Real.exp (-((w i : ℝ) / (9 * (m : ℝ))) * Real.log R) := Real.exp_le_exp.mpr hlog_le
    _ = R ^ (-((w i : ℝ) / (9 * (m : ℝ)))) := by rw [Real.rpow_def_of_pos (by linarith), mul_comm]

private lemma card_cube_roots_zmod_le {p : ℕ} [Fact p.Prime] (α : ZMod p) :
    (Finset.univ.filter (fun r : ZMod p ↦ r ^ 3 = α)).card ≤ 3 := by
  let f : Polynomial (ZMod p) := Polynomial.X ^ 3 - Polynomial.C α
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 3) α
  have hsub : (Finset.univ.filter (fun r : ZMod p ↦ r ^ 3 = α)).val ⊆ f.roots := fun r hr ↦ by
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp [f, (Finset.mem_filter.mp hr).2]
  calc (Finset.univ.filter (fun r : ZMod p ↦ r ^ 3 = α)).card
      ≤ Multiset.card f.roots :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.filter _).nodup).mpr hsub)
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ = 3 := Polynomial.natDegree_X_pow_sub_C (R := ZMod p) (n := 3) α

private def fivePairs : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)}

private lemma card_fivePairs : fivePairs.card = 5 := by decide

private lemma mod3_pair_mem_five {p y q : ℕ} (hp : p.Prime) (hyq : Nat.Coprime y q) :
    (multiplicity p y % 3, multiplicity p q % 3) ∈ fivePairs := by
  have hlt : ∀ n : ℕ, n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := fun n ↦ by omega
  by_cases hy : multiplicity p y = 0
  · rcases hlt (multiplicity p q) with h | h | h <;> simp [fivePairs, hy, h]
  · have hq := multiplicity_eq_zero_of_coprime hp hyq hy
    rcases hlt (multiplicity p y) with h | h | h <;> simp [fivePairs, hq, h]

/-! ### Step 5: Padic Norm Utilities for Coprime Smooth Triples -/

private lemma padicNorm_nat_eq_one_of_not_dvd {p n : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ n) :
    padicNorm p (n : ℚ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := fun h ↦ hdvd (h ▸ dvd_zero p)
  rw [padicNorm.eq_zpow_of_ne_zero (by positivity : (n : ℚ) ≠ 0), padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd hdvd]; simp

private lemma padicNorm_div_eq_pow_neg {p x q : ℕ} (hp : p.Prime)
    (hx0 : x ≠ 0) (hq : ¬ p ∣ q) :
    padicNorm p ((x : ℚ) / (q : ℚ)) = ((p : ℚ) ^ multiplicity p x)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicNorm.div, padicNorm_nat_eq_one_of_not_dvd hp hq, div_one,
    padicNorm.eq_zpow_of_ne_zero (by positivity : (x : ℚ) ≠ 0), padicValRat.of_nat,
    zpow_neg, zpow_natCast]

private lemma padicNorm_div_pos {p x q : ℕ} (hp : p.Prime) (hx0 : x ≠ 0) (hq0 : q ≠ 0) :
    0 < padicNorm p ((x : ℚ) / (q : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  exact lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero (by positivity)))

private lemma padicNorm_div_lt_one_of_dvd {p x q : ℕ} (hp : p.Prime)
    (hx0 : x ≠ 0) (hpx : p ∣ x) (hpq : ¬ p ∣ q) :
    padicNorm p ((x : ℚ) / (q : ℚ)) < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicNorm_div_eq_pow_neg hp hx0 hpq]
  have hval : 1 ≤ multiplicity p x := one_le_multiplicity_of_dvd hx0 hpx
  exact inv_lt_one_of_one_lt₀ (by
    exact_mod_cast lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p))

private lemma padicNorm_sub_one_lt_one_of_zmod_eq {p v₁ w₁ v₂ w₂ : ℕ} (hp : p.Prime)
    (hw₁ : ¬ p ∣ w₁) (hv₂ : ¬ p ∣ v₂) (hw₂ : ¬ p ∣ w₂)
    (heq : (v₁ : ZMod p) * (w₁ : ZMod p)⁻¹ = (v₂ : ZMod p) * (w₂ : ZMod p)⁻¹) :
    padicNorm p ((v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ)) - 1) < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hw₁_ne : (w₁ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hw₂_ne : (w₂ : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hcross : (v₁ : ZMod p) * (w₂ : ZMod p) = (v₂ : ZMod p) * (w₁ : ZMod p) := by
    have h1 := congrArg (· * ((w₁ : ZMod p) * (w₂ : ZMod p))) heq
    rw [show (v₁ : ZMod p) * (w₁ : ZMod p)⁻¹ * ((w₁ : ZMod p) * (w₂ : ZMod p)) =
        (v₁ : ZMod p) * (w₂ : ZMod p) by field_simp [hw₁_ne],
      show (v₂ : ZMod p) * (w₂ : ZMod p)⁻¹ * ((w₁ : ZMod p) * (w₂ : ZMod p)) =
        (v₂ : ZMod p) * (w₁ : ZMod p) by field_simp [hw₂_ne]] at h1; exact h1
  have hdvd : (p : ℤ) ∣ ((v₁ : ℤ) * (w₂ : ℤ) - (w₁ : ℤ) * (v₂ : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; rw [hcross]; ring)
  have hw1q : (w₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hw₁ (h ▸ dvd_zero p)
  have hv2q : (v₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ hv₂ (h ▸ dvd_zero p)
  have hrew : (v₁ : ℚ) * (w₂ : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ)) - 1 =
      (((v₁ : ℤ) * (w₂ : ℤ) - (w₁ : ℤ) * (v₂ : ℤ) : ℤ) : ℚ) / ((w₁ : ℚ) * (v₂ : ℚ)) := by
    push_cast; field_simp [hw1q, hv2q]
  rw [hrew, padicNorm.div, padicNorm.mul, padicNorm_nat_eq_one_of_not_dvd hp hw₁,
    padicNorm_nat_eq_one_of_not_dvd hp hv₂, mul_one, div_one]
  set N : ℤ := (v₁ : ℤ) * (w₂ : ℤ) - (w₁ : ℤ) * (v₂ : ℤ)
  by_cases hN : N = 0
  · simp [hN]
  · have hval : 1 ≤ multiplicity p N.natAbs :=
      one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hN) (Int.natCast_dvd.mp hdvd)
    rw [padicNorm.eq_zpow_of_ne_zero (Int.cast_ne_zero.mpr hN), padicValRat.of_int,
      padicValInt, zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (by
      exact_mod_cast lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p))

/-! ### Step 6: Large Positive Triples (`100000 < c`) — Support Minimization and Cell Bound -/

private noncomputable def reducedSupport (x : ℕ) : Finset ℕ :=
  if multiplicity 3 x = 1 then x.primeFactors.erase 3 else x.primeFactors

private lemma reducedSupport_subset (x : ℕ) : reducedSupport x ⊆ x.primeFactors := by
  unfold reducedSupport; split_ifs <;> [exact Finset.erase_subset 3 _; exact Finset.Subset.rfl]

private lemma reducedSupport_nonempty_of_three_lt {x : ℕ} (hx : 3 < x) :
    (reducedSupport x).Nonempty := by
  unfold reducedSupport
  split_ifs with h3
  · obtain ⟨m, rfl⟩ := dvd_of_multiplicity_ne_zero (by omega : multiplicity 3 x ≠ 0)
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp3 : p ≠ 3 := by
      rintro rfl; obtain ⟨k, rfl⟩ := hpm; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hge : 2 ≤ multiplicity 3 (3 * (3 * k)) :=
        (multiplicity_dvd_iff_le (by omega : 3 * (3 * k) ≠ 0)).mp ⟨k, by ring⟩
      omega
    exact ⟨p, Finset.mem_erase.mpr ⟨hp3, Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_of_dvd_right hpm 3, by omega⟩⟩⟩
  · obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpx, by omega⟩⟩

private lemma prod_padicNorm_reducedSupport_le {x q : ℕ} (hx : 1 ≤ x) (hcop : Nat.Coprime x q) :
    ∏ p ∈ reducedSupport x, (padicNorm p ((x : ℚ) / (q : ℚ)) : ℝ) ≤
      (if 3 ∈ reducedSupport x then (1 : ℝ) else 3) / (x : ℝ) := by
  have hx0 : x ≠ 0 := by omega
  have hprod_all : ∏ p ∈ x.primeFactors, (padicNorm p ((x : ℚ) / (q : ℚ)) : ℝ) = (x : ℝ)⁻¹ := by
    have h1 : ∀ p ∈ x.primeFactors,
        (padicNorm p ((x : ℚ) / (q : ℚ)) : ℝ) = ((p : ℝ) ^ multiplicity p x)⁻¹ := fun p hp ↦ by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hnotq : ¬ p ∣ q := fun hq ↦
        hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hq)
      simpa using congrArg (Rat.cast (K := ℝ)) (padicNorm_div_eq_pow_neg hpr hx0 hnotq)
    rw [Finset.prod_congr rfl h1, Finset.prod_inv_distrib]; congr 1
    exact_mod_cast prod_pow_multiplicity_eq_self (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
      (Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨hx0, Finset.Subset.rfl⟩)
  unfold reducedSupport
  by_cases h3 : multiplicity 3 x = 1
  · have h3not : 3 ∉ x.primeFactors.erase 3 := Finset.notMem_erase 3 _
    simp only [h3, ↓reduceIte, h3not]
    have h3mem : 3 ∈ x.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_of_multiplicity_ne_zero (by omega), hx0⟩
    have hnotq3 : ¬ 3 ∣ q := fun hq ↦ Nat.prime_three.not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h3mem) hq)
    have hp3 : (padicNorm 3 ((x : ℚ) / (q : ℚ)) : ℝ) = (3 : ℝ)⁻¹ := by
      have hqeq := padicNorm_div_eq_pow_neg Nat.prime_three hx0 hnotq3
      rw [h3, pow_one] at hqeq; simpa using congrArg (Rat.cast (K := ℝ)) hqeq
    have hmul := Finset.mul_prod_erase x.primeFactors
      (fun p ↦ (padicNorm p ((x : ℚ) / (q : ℚ)) : ℝ)) h3mem
    rw [hp3, hprod_all] at hmul
    have heq : ∏ p ∈ x.primeFactors.erase 3, (padicNorm p ((x : ℚ) / (q : ℚ)) : ℝ) =
        3 / (x : ℝ) := by
      have h3ne : (3 : ℝ) ≠ 0 := by norm_num
      field_simp [h3ne] at hmul ⊢; linarith
    exact heq.le
  · simp only [h3, ↓reduceIte]; rw [hprod_all, div_eq_mul_inv]
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    split_ifs <;> nlinarith [inv_pos.mpr hxpos]

private lemma padicNorm_three_le_one_ninth_of_mem_reducedSupport {x q : ℕ}
    (hx : 1 ≤ x) (hcop : Nat.Coprime x q) (h3 : 3 ∈ reducedSupport x) :
    padicNorm 3 ((x : ℚ) / (q : ℚ)) ≤ 1 / 9 := by
  have hx0 : x ≠ 0 := by omega
  have h3dvd : 3 ∣ x := Nat.dvd_of_mem_primeFactors (reducedSupport_subset x h3)
  have hnotq3 : ¬ 3 ∣ q := fun hq ↦
    Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3dvd hq)
  have hne1 : multiplicity 3 x ≠ 1 := fun h1 ↦ by simp [reducedSupport, h1] at h3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpos : 1 ≤ multiplicity 3 x := one_le_multiplicity_of_dvd hx0 h3dvd
  rw [padicNorm_div_eq_pow_neg Nat.prime_three hx0 hnotq3, one_div]
  exact inv_anti₀ (by norm_num) (le_trans (by norm_num : (9 : ℚ) ≤ (3 : ℚ) ^ (2 : ℕ))
    (pow_le_pow_right₀ (by norm_num) (by omega)))

private def caseXYQ (cs : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match cs with
  | ⟨0, _⟩ => (t.1, t.2.1, t.2.2)
  | ⟨1, _⟩ => (t.2.1, t.1, t.2.2)
  | ⟨2, _⟩ => (t.2.2, t.1, t.2.1)

private def caseUseInf (cs : Fin 3) : Bool :=
  match cs with | ⟨0, _⟩ => true | ⟨1, _⟩ => false | ⟨2, _⟩ => false

private def caseSign (cs : Fin 3) : ℤ :=
  match cs with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1

private def caseK (cs : Fin 3) (T : Finset ℕ) : ℝ :=
  match cs with
  | ⟨0, _⟩ => if 3 ∈ T then 1 else 3
  | ⟨1, _⟩ => if 3 ∈ T then 2 else 6
  | ⟨2, _⟩ => if 3 ∈ T then 1 else 3

private lemma caseK_bounds (cs : Fin 3) (T : Finset ℕ) :
    1 ≤ caseK cs T ∧ caseK cs T ≤ 6 ∧
      (if caseUseInf cs then (2 : ℝ) else 1) * (if 3 ∈ T then (3 : ℝ) else 1) * caseK cs T ≤ 6 := by
  fin_cases cs <;> dsimp only [caseK, caseUseInf] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> norm_num

private lemma exists_case_small_support {S : Finset ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ posTriples S) :
    ∃ cs : Fin 3, reducedSupport (caseXYQ cs t).1 ⊆ S ∧
      (reducedSupport (caseXYQ cs t).1).card ≤ S.card / 3 := by
  rcases t with ⟨a, b, c⟩
  have ⟨hab, hac, hbc⟩ := coprime_of_posTriple ht
  obtain ⟨_, _, _, _, haS, hbS, hcS⟩ := ht
  dsimp only at haS hbS hcS
  have ha_sub := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp haS).2
  have hb_sub := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hbS).2
  have hc_sub := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hcS).2
  have hd_ab := primeFactors_disjoint_of_coprime hab
  have hd_ac := primeFactors_disjoint_of_coprime hac
  have hd_bc := primeFactors_disjoint_of_coprime hbc
  have hsum_le : a.primeFactors.card + b.primeFactors.card + c.primeFactors.card ≤ S.card := by
    have hdisj := Finset.disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩
    calc a.primeFactors.card + b.primeFactors.card + c.primeFactors.card
        = (a.primeFactors ∪ b.primeFactors ∪ c.primeFactors).card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd_ab]
      _ ≤ S.card := Finset.card_le_card
          (Finset.union_subset (Finset.union_subset ha_sub hb_sub) hc_sub)
  have hmin : a.primeFactors.card ≤ S.card / 3 ∨ b.primeFactors.card ≤ S.card / 3 ∨
      c.primeFactors.card ≤ S.card / 3 := by omega
  rcases hmin with ha | hb | hc
  · exact ⟨0, (reducedSupport_subset a).trans ha_sub,
      (Finset.card_le_card (reducedSupport_subset a)).trans ha⟩
  · exact ⟨1, (reducedSupport_subset b).trans hb_sub,
      (Finset.card_le_card (reducedSupport_subset b)).trans hb⟩
  · exact ⟨2, (reducedSupport_subset c).trans hc_sub,
      (Finset.card_le_card (reducedSupport_subset c)).trans hc⟩

private lemma one_sub_div_caseXYQ {S : Finset ℕ} {cs : Fin 3} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ posTriples S) :
    1 - ((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ) =
      (caseSign cs : ℚ) * (((caseXYQ cs t).2.1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) := by
  rcases t with ⟨a, b, c⟩
  obtain ⟨ha1, hab, habc, _, _, _, _⟩ := ht
  dsimp only at ha1 hab habc
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hq : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
  fin_cases cs <;> dsimp only [caseXYQ, caseSign]
  · have hc0 : (c : ℚ) ≠ 0 := by positivity
    push_cast; field_simp [hc0]; linarith
  · have hc0 : (c : ℚ) ≠ 0 := by positivity
    push_cast; field_simp [hc0]; linarith
  · have hb0 : (b : ℚ) ≠ 0 := by positivity
    push_cast; field_simp [hb0]; linarith

private lemma caseXYQ_props {S : Finset ℕ} (cs : Fin 3) {t : ℕ × ℕ × ℕ} (ht : t ∈ posTriples S) :
    Nat.Coprime (caseXYQ cs t).1 (caseXYQ cs t).2.1 ∧
      Nat.Coprime (caseXYQ cs t).1 (caseXYQ cs t).2.2 ∧
      Nat.Coprime (caseXYQ cs t).2.1 (caseXYQ cs t).2.2 ∧
      (caseXYQ cs t).2.1 ∈ Nat.factoredNumbers S ∧
      (caseXYQ cs t).2.2 ∈ Nat.factoredNumbers S ∧
      0 < (caseXYQ cs t).1 ∧ 0 < (caseXYQ cs t).2.2 ∧
      (caseXYQ cs t).1 ≤ t.2.2 ∧ (caseXYQ cs t).2.2 ≤ t.2.2 ∧ (caseXYQ cs t).2.1 ≤ t.2.2 := by
  rcases t with ⟨a, b, c⟩
  have ⟨hab, hac, hbc⟩ := coprime_of_posTriple ht
  obtain ⟨ha1, hab_le, habc, _, haS, hbS, hcS⟩ := ht
  dsimp only at ha1 hab_le habc haS hbS hcS
  rcases cs with ⟨i, hi⟩
  match i with
  | 0 =>
      dsimp only [caseXYQ]
      exact ⟨hab, hac, hbc, hbS, hcS, by omega, by omega, by omega, le_rfl, by omega⟩
  | 1 =>
      dsimp only [caseXYQ]
      exact ⟨hab.symm, hbc, hac, haS, hcS, by omega, by omega, by omega, le_rfl, by omega⟩
  | 2 =>
      dsimp only [caseXYQ]
      exact ⟨hac.symm, hbc.symm, hab, haS, hbS, by omega, by omega, le_rfl, by omega, by omega⟩

private lemma det_ne_zero_of_ne_same_coset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {cs : Fin 3} {t₁ t₂ : ℕ × ℕ × ℕ}
    (ht₁ : t₁ ∈ posTriples S) (ht₂ : t₂ ∈ posTriples S) (hne : t₁ ≠ t₂)
    (hβy : cubeFreePart S (caseXYQ cs t₁).2.1 = cubeFreePart S (caseXYQ cs t₂).2.1)
    (hβq : cubeFreePart S (caseXYQ cs t₁).2.2 = cubeFreePart S (caseXYQ cs t₂).2.2) :
    (cubeRootPart S (caseXYQ cs t₂).2.1 : ℤ) * (cubeRootPart S (caseXYQ cs t₁).2.2 : ℤ) -
      (cubeRootPart S (caseXYQ cs t₂).2.2 : ℤ) * (cubeRootPart S (caseXYQ cs t₁).2.1 : ℤ) ≠ 0 := by
  intro hzero
  have hnat : cubeRootPart S (caseXYQ cs t₂).2.1 * cubeRootPart S (caseXYQ cs t₁).2.2 =
      cubeRootPart S (caseXYQ cs t₂).2.2 * cubeRootPart S (caseXYQ cs t₁).2.1 := by
    exact_mod_cast (by omega : (cubeRootPart S (caseXYQ cs t₂).2.1 : ℤ) *
      (cubeRootPart S (caseXYQ cs t₁).2.2 : ℤ) =
      (cubeRootPart S (caseXYQ cs t₂).2.2 : ℤ) * (cubeRootPart S (caseXYQ cs t₁).2.1 : ℤ))
  have p₁ := caseXYQ_props cs ht₁; have p₂ := caseXYQ_props cs ht₂
  have hyq_eq : (caseXYQ cs t₁).2.1 * (caseXYQ cs t₂).2.2 =
      (caseXYQ cs t₂).2.1 * (caseXYQ cs t₁).2.2 := by
    rw [← cubeFreePart_mul_cubeRootPart_cube hS p₁.2.2.2.1,
      ← cubeFreePart_mul_cubeRootPart_cube hS p₂.2.2.2.2.1,
      ← cubeFreePart_mul_cubeRootPart_cube hS p₂.2.2.2.1,
      ← cubeFreePart_mul_cubeRootPart_cube hS p₁.2.2.2.2.1, hβy, hβq]
    have hcube := congrArg (· ^ 3) hnat
    rw [mul_pow, mul_pow] at hcube
    calc _ = cubeFreePart S (caseXYQ cs t₂).2.1 * cubeFreePart S (caseXYQ cs t₂).2.2 *
            (cubeRootPart S (caseXYQ cs t₂).2.2 ^ 3 * cubeRootPart S (caseXYQ cs t₁).2.1 ^ 3) := by
            ring
      _ = cubeFreePart S (caseXYQ cs t₂).2.1 * cubeFreePart S (caseXYQ cs t₂).2.2 *
            (cubeRootPart S (caseXYQ cs t₂).2.1 ^ 3 * cubeRootPart S (caseXYQ cs t₁).2.2 ^ 3) := by
            rw [← hcube]
      _ = _ := by ring
  have hy_eq : (caseXYQ cs t₁).2.1 = (caseXYQ cs t₂).2.1 :=
    Nat.dvd_antisymm (p₁.2.2.1.dvd_of_dvd_mul_right ⟨_, hyq_eq.symm⟩)
      (p₂.2.2.1.dvd_of_dvd_mul_right ⟨_, hyq_eq⟩)
  have hq_eq : (caseXYQ cs t₁).2.2 = (caseXYQ cs t₂).2.2 :=
    Nat.dvd_antisymm (p₁.2.2.1.symm.dvd_of_dvd_mul_left ⟨_, hyq_eq.trans (mul_comm _ _)⟩)
      (p₂.2.2.1.symm.dvd_of_dvd_mul_left ⟨_, hyq_eq.symm.trans (mul_comm _ _)⟩)
  rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩
  obtain ⟨_, _, habc₁, _, _, _, _⟩ := ht₁
  obtain ⟨_, _, habc₂, _, _, _, _⟩ := ht₂
  dsimp only at habc₁ habc₂
  apply hne
  rcases cs with ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    simp only [caseXYQ] at hy_eq hq_eq
  · have h1 : a₁ = a₂ := by omega
    exact Prod.ext h1 (Prod.ext hy_eq hq_eq)
  · have h1 : b₁ = b₂ := by omega
    exact Prod.ext hy_eq (Prod.ext h1 hq_eq)
  · have h1 : c₁ = c₂ := by omega
    exact Prod.ext hy_eq (Prod.ext hq_eq h1)

/-- Place index type for a case `cs` and finite prime set `T`: `Option T` when `useInf = true`,
and `T` otherwise, with canonical `Fintype` and `DecidableEq` instances. -/
private abbrev PlaceIdx (cs : Fin 3) (T : Finset ℕ) : Type :=
  match cs with | ⟨0, _⟩ => Option T | ⟨1, _⟩ => T | ⟨2, _⟩ => T

private instance instFintypePlaceIdx (cs : Fin 3) (T : Finset ℕ) : Fintype (PlaceIdx cs T) :=
  match cs with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Option T))
  | ⟨1, _⟩ => inferInstanceAs (Fintype T)
  | ⟨2, _⟩ => inferInstanceAs (Fintype T)

private instance instDecidableEqPlaceIdx (cs : Fin 3) (T : Finset ℕ) :
    DecidableEq (PlaceIdx cs T) :=
  match cs with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Option T))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq T)
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq T)

private noncomputable def placeValOf (cs : Fin 3) (T : Finset ℕ) (t : ℕ × ℕ × ℕ) :
    PlaceIdx cs T → ℝ :=
  match cs with
  | ⟨0, _⟩ => fun v ↦ match v with
      | none => (t.1 : ℝ) / (t.2.2 : ℝ)
      | some p => (padicNorm p.1 ((t.1 : ℚ) / (t.2.2 : ℚ)) : ℝ)
  | ⟨1, _⟩ => fun p ↦ (padicNorm p.1 ((t.2.1 : ℚ) / (t.2.2 : ℚ)) : ℝ)
  | ⟨2, _⟩ => fun p ↦ (padicNorm p.1 ((t.2.2 : ℚ) / (t.2.1 : ℚ)) : ℝ)

private noncomputable def wInfOf (cs : Fin 3) (T : Finset ℕ)
    (w : PlaceIdx cs T → Fin (8 * Fintype.card (PlaceIdx cs T) + 1)) : ℝ :=
  match cs with
  | ⟨0, _⟩ => ((w none : ℕ) : ℝ) / (9 * (Fintype.card (PlaceIdx 0 T) : ℝ))
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

private noncomputable def wFinOf (cs : Fin 3) (T : Finset ℕ)
    (w : PlaceIdx cs T → Fin (8 * Fintype.card (PlaceIdx cs T) + 1)) (p : ℕ) : ℝ :=
  if hp : p ∈ T then
    match cs with
    | ⟨0, _⟩ => ((w (some ⟨p, hp⟩) : ℕ) : ℝ) / (9 * (Fintype.card (PlaceIdx 0 T) : ℝ))
    | ⟨1, _⟩ => ((w ⟨p, hp⟩ : ℕ) : ℝ) / (9 * (Fintype.card (PlaceIdx 1 T) : ℝ))
    | ⟨2, _⟩ => ((w ⟨p, hp⟩ : ℕ) : ℝ) / (9 * (Fintype.card (PlaceIdx 2 T) : ℝ))
  else 0

private lemma choose_pred_le_nine_add_eight {t : ℕ} (ht : 0 < t) :
    Nat.choose (9 * t - 1) (t - 1) ≤ Nat.choose (9 * t + 8) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hstep : Nat.choose (9 * k + 8) k ≤ Nat.choose (9 * k + 9) (k + 1) := by
    rw [Nat.choose_succ_succ]; omega
  rw [show 9 * (k + 1) - 1 = 9 * k + 8 by omega, show (k + 1) - 1 = k by omega]
  exact hstep.trans (Nat.choose_le_choose (k + 1) (by omega))

private lemma placeIdx_card_and_choose_le (cs : Fin 3) (T : Finset ℕ)
    (hpos : 0 < Fintype.card (PlaceIdx cs T)) :
    (simplexWeightFinset (PlaceIdx cs T)).card ≤ 3 * 24 ^ T.card := by
  refine (card_simplexWeightFinset_le (α := PlaceIdx cs T) hpos).trans
    (le_trans ?_ (choose_nine_mul_add_eight_le T.card))
  rcases cs with ⟨i, hi⟩
  match i with
  | 0 =>
      have hc : Fintype.card (PlaceIdx ⟨0, hi⟩ T) = T.card + 1 := by
        change Fintype.card (Option T) = T.card + 1; simp
      rw [hc, show 9 * (T.card + 1) - 1 = 9 * T.card + 8 by omega,
        show T.card + 1 - 1 = T.card by omega]
  | 1 | 2 =>
      have hc : Fintype.card (PlaceIdx ⟨_, hi⟩ T) = T.card := by
        change Fintype.card T = T.card; simp
      rw [hc] at hpos ⊢; exact choose_pred_le_nine_add_eight hpos

private lemma wInf_add_sum_wFin_eq (cs : Fin 3) (T : Finset ℕ)
    (hpos : 0 < Fintype.card (PlaceIdx cs T))
    (w : PlaceIdx cs T → Fin (8 * Fintype.card (PlaceIdx cs T) + 1))
    (hw : ∑ v : PlaceIdx cs T, (w v : ℕ) = 8 * Fintype.card (PlaceIdx cs T)) :
    (if caseUseInf cs then wInfOf cs T w else 0) + ∑ p ∈ T, wFinOf cs T w p = 8 / 9 := by
  have hP0 : (Fintype.card (PlaceIdx cs T) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rcases cs with ⟨i, hi⟩
  match i with
  | 0 =>
      simp only [caseUseInf, ↓reduceIte, wInfOf]
      have hsum_r : ((w none : ℕ) : ℝ) + ∑ p : T, ((w (some p) : ℕ) : ℝ) =
          8 * (Fintype.card (PlaceIdx ⟨0, hi⟩ T) : ℝ) := by
        exact_mod_cast (by simpa [Fintype.sum_option] using hw :
          (w none : ℕ) + ∑ p : T, (w (some p) : ℕ) = 8 * Fintype.card (PlaceIdx ⟨0, hi⟩ T))
      have hfin : ∑ p ∈ T, wFinOf ⟨0, hi⟩ T w p =
          (∑ p : T, ((w (some p) : ℕ) : ℝ)) / (9 * (Fintype.card (PlaceIdx ⟨0, hi⟩ T) : ℝ)) := by
        rw [← Finset.sum_attach T, Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [wFinOf, p.2]
      rw [hfin, ← add_div, hsum_r]; field_simp [hP0]
  | 1 | 2 =>
      simp only [caseUseInf, Bool.false_eq_true, ↓reduceIte, zero_add]
      have hsum_r : ∑ p : T, ((w p : ℕ) : ℝ) = 8 * (Fintype.card (PlaceIdx ⟨_, hi⟩ T) : ℝ) := by
        exact_mod_cast hw
      have hfin : ∑ p ∈ T, wFinOf ⟨_, hi⟩ T w p =
          (∑ p : T, ((w p : ℕ) : ℝ)) / (9 * (Fintype.card (PlaceIdx ⟨_, hi⟩ T) : ℝ)) := by
        rw [← Finset.sum_attach T, Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ ↦ by simp [wFinOf, p.2]
      rw [hfin, hsum_r]; field_simp [hP0]

private lemma prod_placeValOf_le {S : Finset ℕ} (cs : Fin 3) (T : Finset ℕ)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ posTriples S) (hT_eq : reducedSupport (caseXYQ cs t).1 = T) :
    ∏ v : PlaceIdx cs T, placeValOf cs T t v ≤ ((t.2.2 : ℝ) / caseK cs T)⁻¹ := by
  rw [inv_div]
  have hcop := coprime_of_posTriple ht
  rcases t with ⟨a, b, c⟩
  obtain ⟨ha1, hab, habc, _, _, _, _⟩ := ht
  dsimp only at ha1 hab habc
  have hprod_fin : ∀ {x q : ℕ}, 1 ≤ x → Nat.Coprime x q → reducedSupport x = T →
      ∏ p : T, (padicNorm p.1 ((x : ℚ) / (q : ℚ)) : ℝ) ≤
        (if 3 ∈ T then (1 : ℝ) else 3) / (x : ℝ) := fun {x q} hx hxq hreq ↦ by
    have h1 := prod_padicNorm_reducedSupport_le hx hxq
    rw [hreq] at h1
    rwa [← Finset.prod_attach T (fun p ↦ (padicNorm p ((x : ℚ) / (q : ℚ)) : ℝ))] at h1
  rcases cs with ⟨i, hi⟩
  match i with
  | 0 =>
      have hpf := hprod_fin ha1 hcop.2.1 hT_eq
      change ∏ v : Option T, _ ≤ _
      rw [Fintype.prod_option]; dsimp only [placeValOf, caseK]
      calc ((a : ℝ) / (c : ℝ)) * ∏ p : T, (padicNorm p.1 ((a : ℚ) / (c : ℚ)) : ℝ)
          ≤ ((a : ℝ) / (c : ℝ)) * ((if 3 ∈ T then (1 : ℝ) else 3) / (a : ℝ)) :=
            mul_le_mul_of_nonneg_left hpf (by positivity)
        _ = (if 3 ∈ T then (1 : ℝ) else 3) / (c : ℝ) := by
            have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
            field_simp [ha_ne]
  | 1 =>
      have hpf := hprod_fin (by omega : 1 ≤ b) hcop.2.2 hT_eq
      change ∏ p : T, (padicNorm p.1 ((b : ℚ) / (c : ℚ)) : ℝ) ≤ caseK ⟨1, hi⟩ T / (c : ℝ)
      refine hpf.trans ?_
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      rw [div_le_div_iff₀ hb_pos hc_pos]
      have h2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
      dsimp only [caseK]; split_ifs <;> linarith
  | 2 =>
      have hpf := hprod_fin (by omega : 1 ≤ c) hcop.2.2.symm hT_eq
      simpa [placeValOf, caseK] using hpf

private lemma placeValOf_pos_and_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (cs : Fin 3) (T : Finset ℕ) (hTS : T ⊆ S) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ posTriples S) (hT_eq : reducedSupport (caseXYQ cs t).1 = T) :
    (∀ v : PlaceIdx cs T, 0 < placeValOf cs T t v) ∧
      (∀ v : PlaceIdx cs T, placeValOf cs T t v ≤ 1) := by
  have hcop := coprime_of_posTriple ht
  rcases t with ⟨a, b, c⟩
  obtain ⟨ha1, hab, habc, _, _, _, _⟩ := ht
  dsimp only at ha1 hab habc
  have hb1 : 1 ≤ b := le_trans ha1 hab
  have hc1 : 1 ≤ c := by omega
  have hfin : ∀ {x q : ℕ}, 1 ≤ x → 1 ≤ q → Nat.Coprime x q → reducedSupport x = T →
      ∀ p : T, 0 < (padicNorm p.1 ((x : ℚ) / (q : ℚ)) : ℝ) ∧
        (padicNorm p.1 ((x : ℚ) / (q : ℚ)) : ℝ) ≤ 1 := fun {x q} hx hq hxq hreq p ↦ by
    have hpr := hS p.1 (hTS p.2)
    have hpx := Nat.dvd_of_mem_primeFactors (reducedSupport_subset x (by rw [hreq]; exact p.2))
    have hnotq : ¬ p.1 ∣ q := fun hd ↦ hpr.not_dvd_one (hxq.gcd_eq_one ▸ Nat.dvd_gcd hpx hd)
    exact ⟨by exact_mod_cast padicNorm_div_pos hpr (by omega) (by omega),
      by exact_mod_cast (padicNorm_div_lt_one_of_dvd hpr (by omega) hpx hnotq).le⟩
  rcases cs with ⟨i, hi⟩
  match i with
  | 0 =>
      have hf := hfin ha1 hc1 hcop.2.1 hT_eq
      exact ⟨fun v ↦ match v with
          | none => div_pos (by exact_mod_cast ha1) (by exact_mod_cast hc1)
          | some p => (hf p).1,
        fun v ↦ match v with
          | none => by
              dsimp only [placeValOf]; rw [div_le_one (by exact_mod_cast hc1)]
              exact_mod_cast (by omega : a ≤ c)
          | some p => (hf p).2⟩
  | 1 => have hf := hfin hb1 hc1 hcop.2.2 hT_eq; exact ⟨fun p ↦ (hf p).1, fun p ↦ (hf p).2⟩
  | 2 => have hf := hfin hc1 hb1 hcop.2.2.symm hT_eq; exact ⟨fun p ↦ (hf p).1, fun p ↦ (hf p).2⟩

private lemma placeValOf_wInf_wFin_spec (cs : Fin 3) (T : Finset ℕ) (t : ℕ × ℕ × ℕ) (R : ℝ)
    (w : PlaceIdx cs T → Fin (8 * Fintype.card (PlaceIdx cs T) + 1))
    (hspec : ∀ v : PlaceIdx cs T, placeValOf cs T t v ≤
      R ^ (-(((w v : ℕ) : ℝ) / (9 * (Fintype.card (PlaceIdx cs T) : ℝ))))) :
    (caseUseInf cs = true →
      ((((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) : ℝ) ≤ R ^ (-wInfOf cs T w)) ∧
    (∀ p ∈ T, (padicNorm p (((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) : ℝ) ≤
      R ^ (-wFinOf cs T w p)) := by
  rcases cs with ⟨i, hi⟩
  match i with
  | 0 =>
      refine ⟨fun _ ↦ by simpa [placeValOf, wInfOf, caseXYQ] using hspec (none : Option T),
        fun p hp ↦ by simpa [placeValOf, wFinOf, hp, caseXYQ] using hspec (some ⟨p, hp⟩ : Option T)⟩
  | 1 =>
      exact ⟨fun h ↦ by simp [caseUseInf] at h,
        fun p hp ↦ by simpa [placeValOf, wFinOf, hp, caseXYQ] using hspec (⟨p, hp⟩ : T)⟩
  | 2 =>
      exact ⟨fun h ↦ by simp [caseUseInf] at h,
        fun p hp ↦ by simpa [placeValOf, wFinOf, hp, caseXYQ] using hspec (⟨p, hp⟩ : T)⟩

private lemma prod_le_prod_nat {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_le_mul (h a (Finset.mem_insert_self _ _))
        (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma xi_cube_eq_of_same_coset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {cs : Fin 3} {βy βq : ℕ} {t₁ t₂ : ℕ × ℕ × ℕ}
    (ht₁ : t₁ ∈ posTriples S) (ht₂ : t₂ ∈ posTriples S)
    (hβy₁ : cubeFreePart S (caseXYQ cs t₁).2.1 = βy)
    (hβq₁ : cubeFreePart S (caseXYQ cs t₁).2.2 = βq)
    (hβy₂ : cubeFreePart S (caseXYQ cs t₂).2.1 = βy)
    (hβq₂ : cubeFreePart S (caseXYQ cs t₂).2.2 = βq) :
    ((cubeRootPart S (caseXYQ cs t₁).2.1 : ℚ) * (cubeRootPart S (caseXYQ cs t₂).2.2 : ℚ) /
      ((cubeRootPart S (caseXYQ cs t₁).2.2 : ℚ) * (cubeRootPart S (caseXYQ cs t₂).2.1 : ℚ))) ^ 3 =
      (1 - ((caseXYQ cs t₁).1 : ℚ) / ((caseXYQ cs t₁).2.2 : ℚ)) /
      (1 - ((caseXYQ cs t₂).1 : ℚ) / ((caseXYQ cs t₂).2.2 : ℚ)) := by
  have p₁ := caseXYQ_props cs ht₁; have p₂ := caseXYQ_props cs ht₂
  have hy₁ : (βy : ℚ) * (cubeRootPart S (caseXYQ cs t₁).2.1 : ℚ) ^ 3 =
      ((caseXYQ cs t₁).2.1 : ℚ) := by
    exact_mod_cast (hβy₁ ▸ cubeFreePart_mul_cubeRootPart_cube hS p₁.2.2.2.1)
  have hq₁ : (βq : ℚ) * (cubeRootPart S (caseXYQ cs t₁).2.2 : ℚ) ^ 3 =
      ((caseXYQ cs t₁).2.2 : ℚ) := by
    exact_mod_cast (hβq₁ ▸ cubeFreePart_mul_cubeRootPart_cube hS p₁.2.2.2.2.1)
  have hy₂ : (βy : ℚ) * (cubeRootPart S (caseXYQ cs t₂).2.1 : ℚ) ^ 3 =
      ((caseXYQ cs t₂).2.1 : ℚ) := by
    exact_mod_cast (hβy₂ ▸ cubeFreePart_mul_cubeRootPart_cube hS p₂.2.2.2.1)
  have hq₂ : (βq : ℚ) * (cubeRootPart S (caseXYQ cs t₂).2.2 : ℚ) ^ 3 =
      ((caseXYQ cs t₂).2.2 : ℚ) := by
    exact_mod_cast (hβq₂ ▸ cubeFreePart_mul_cubeRootPart_cube hS p₂.2.2.2.2.1)
  have hβy0 : (βy : ℚ) ≠ 0 := by
    have := (cubeFreePart_pos hS (caseXYQ cs t₁).2.1).ne'; rw [hβy₁] at this; exact_mod_cast this
  have hβq0 : (βq : ℚ) ≠ 0 := by
    have := (cubeFreePart_pos hS (caseXYQ cs t₁).2.2).ne'; rw [hβq₁] at this; exact_mod_cast this
  have hv₁0 : (cubeRootPart S (caseXYQ cs t₁).2.1 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cubeRootPart_pos hS _).ne'
  have hw₁0 : (cubeRootPart S (caseXYQ cs t₁).2.2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cubeRootPart_pos hS _).ne'
  have hv₂0 : (cubeRootPart S (caseXYQ cs t₂).2.1 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cubeRootPart_pos hS _).ne'
  have hw₂0 : (cubeRootPart S (caseXYQ cs t₂).2.2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cubeRootPart_pos hS _).ne'
  have hsign0 : (caseSign cs : ℚ) ≠ 0 := by fin_cases cs <;> norm_num [caseSign]
  rw [one_sub_div_caseXYQ ht₁, one_sub_div_caseXYQ ht₂, ← hy₁, ← hq₁, ← hy₂, ← hq₂]
  field_simp [hβy0, hβq0, hv₁0, hw₁0, hv₂0, hw₂0, hsign0]

private lemma large_case_T_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (cs : Fin 3) (T : Finset ℕ) (hTS : T ⊆ S) :
    let A := {t ∈ posTriples S | 100000 < t.2.2 ∧ reducedSupport (caseXYQ cs t).1 = T}
    A.Finite ∧ A.ncard ≤ 21 * (5 ^ (S.card - T.card) * 3 ^ T.card * (3 * 24 ^ T.card)) := by
  classical
  intro A
  by_cases hAempty : A = ∅
  · rw [hAempty]; exact ⟨Set.finite_empty, by simp⟩
  obtain ⟨t0, ht0⟩ := Set.nonempty_iff_ne_empty.mpr hAempty
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (hTS hp)
  have hT_inst : ∀ p : T, Fact p.1.Prime := fun p ↦ ⟨hT_prime p.1 p.2⟩
  have hP_pos : 0 < Fintype.card (PlaceIdx cs T) := by
    obtain ⟨⟨ha1, hab, habc, _, _, _, _⟩, hc0, hTeq⟩ := ht0
    rcases cs with ⟨i, hi⟩
    match i with
    | 0 => change 0 < Fintype.card (Option T); simp
    | 1 =>
        change 0 < Fintype.card T; simp only [Fintype.card_coe]; dsimp only [caseXYQ] at hTeq
        exact Finset.card_pos.mpr (hTeq ▸ reducedSupport_nonempty_of_three_lt (by omega))
    | 2 =>
        change 0 < Fintype.card T; simp only [Fintype.card_coe]; dsimp only [caseXYQ] at hTeq
        exact Finset.card_pos.mpr (hTeq ▸ reducedSupport_nonempty_of_three_lt (by omega))
  let cosetFinset : Finset ((S \ T : Finset ℕ) → ℕ × ℕ) :=
    Fintype.piFinset (fun _ : (S \ T : Finset ℕ) ↦ fivePairs)
  have hcoset_card : cosetFinset.card = 5 ^ (S.card - T.card) := by
    rw [Fintype.card_piFinset, Finset.prod_const, card_fivePairs, Finset.card_univ,
      Fintype.card_coe, Finset.card_sdiff_of_subset hTS]
  let cosetKey : ℕ × ℕ × ℕ → ((S \ T : Finset ℕ) → ℕ × ℕ) := fun t p ↦
    (multiplicity p.1 (caseXYQ cs t).2.1 % 3, multiplicity p.1 (caseXYQ cs t).2.2 % 3)
  have hcoset_mem : ∀ t ∈ A, cosetKey t ∈ cosetFinset := fun t ht ↦
    Fintype.mem_piFinset.mpr fun p ↦
      mod3_pair_mem_five (hS p.1 (Finset.mem_sdiff.mp p.2).1) (caseXYQ_props cs ht.1).2.2.1
  have hfib_coset : ∀ κ ∈ cosetFinset,
      ({t ∈ A | cosetKey t = κ}).Finite ∧
      ({t ∈ A | cosetKey t = κ}).ncard ≤ 3 ^ T.card * (3 * 24 ^ T.card * 21) := by
    intro κ _
    let Aκ := {t ∈ A | cosetKey t = κ}
    let βy : ℕ := ∏ p : (S \ T : Finset ℕ), p.1 ^ (κ p).1
    let βq : ℕ := ∏ p : (S \ T : Finset ℕ), p.1 ^ (κ p).2
    have hβ_eq : ∀ t ∈ Aκ,
        cubeFreePart S (caseXYQ cs t).2.1 = βy ∧ cubeFreePart S (caseXYQ cs t).2.2 = βq := by
      intro t ⟨⟨ht, _, hT_eq⟩, hκ⟩
      have hp := caseXYQ_props cs ht
      have hsplit : ∀ n : ℕ, (∀ p ∈ T, ¬ p ∣ n) →
          cubeFreePart S n = ∏ p ∈ S \ T, p ^ (multiplicity p n % 3) := fun n hn ↦ by
        unfold cubeFreePart; rw [← Finset.prod_sdiff hTS]
        have hT1 : ∏ p ∈ T, p ^ (multiplicity p n % 3) = 1 :=
          Finset.prod_eq_one fun p hp ↦ by rw [multiplicity_eq_zero_of_not_dvd (hn p hp)]; simp
        rw [hT1, mul_one]
      have hndvd : ∀ {n : ℕ}, Nat.Coprime (caseXYQ cs t).1 n → ∀ p ∈ T, ¬ p ∣ n :=
        fun hcop p hpm hpn ↦ (hT_prime p hpm).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd
          (Nat.dvd_of_mem_primeFactors (reducedSupport_subset _ (by rw [hT_eq]; exact hpm))) hpn)
      exact ⟨by
          rw [hsplit _ (hndvd hp.1), ← Finset.prod_attach (S \ T)]
          exact Finset.prod_congr rfl fun p _ ↦ by
            have := congrArg (fun f ↦ (f p).1) hκ; simp only [cosetKey] at this; rw [this],
        by
          rw [hsplit _ (hndvd hp.2.1), ← Finset.prod_attach (S \ T)]
          exact Finset.prod_congr rfl fun p _ ↦ by
            have := congrArg (fun f ↦ (f p).2) hκ; simp only [cosetKey] at this; rw [this]⟩
    let branchTarget (p : T) : ZMod p.1 :=
      (caseSign cs : ZMod p.1) * (βq : ZMod p.1) * (βy : ZMod p.1)⁻¹
    let branchAllowed (p : T) : Finset (ZMod p.1) :=
      Finset.univ.filter (fun r : ZMod p.1 ↦ r ^ 3 = branchTarget p)
    let branchFinset : Finset ((p : T) → ZMod p.1) := Fintype.piFinset branchAllowed
    have hbranch_card : branchFinset.card ≤ 3 ^ T.card := by
      rw [Fintype.card_piFinset]
      have hprod : ∏ p : T, (branchAllowed p).card ≤ ∏ _p : T, 3 :=
        prod_le_prod_nat Finset.univ fun p _ ↦
          have := hT_inst p; card_cube_roots_zmod_le (branchTarget p)
      simpa using hprod
    let branchKey : ℕ × ℕ × ℕ → ((p : T) → ZMod p.1) := fun t p ↦
      ((cubeRootPart S (caseXYQ cs t).2.1 : ZMod p.1) *
        (cubeRootPart S (caseXYQ cs t).2.2 : ZMod p.1)⁻¹)
    have hbranch_mem : ∀ t ∈ Aκ, branchKey t ∈ branchFinset := by
      intro t htκ
      have ⟨⟨ht, _, hT_eq⟩, _⟩ := htκ; have ⟨hβy_t, hβq_t⟩ := hβ_eq t htκ
      have hp := caseXYQ_props cs ht
      have hy_fac := hβy_t ▸ cubeFreePart_mul_cubeRootPart_cube hS hp.2.2.2.1
      have hq_fac := hβq_t ▸ cubeFreePart_mul_cubeRootPart_cube hS hp.2.2.2.2.1
      have hq_sub_x : ((caseXYQ cs t).2.2 : ℤ) - ((caseXYQ cs t).1 : ℤ) =
          caseSign cs * ((caseXYQ cs t).2.1 : ℤ) := by
        rcases t with ⟨a, b, c⟩; obtain ⟨_, _, habc, _, _, _, _⟩ := ht
        dsimp only at habc; fin_cases cs <;> dsimp only [caseXYQ, caseSign] <;> omega
      refine Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have : Fact p.1.Prime := hT_inst p
      have hpx := Nat.dvd_of_mem_primeFactors (reducedSupport_subset _ (by rw [hT_eq]; exact p.2))
      have hnoty : ¬ p.1 ∣ (caseXYQ cs t).2.1 := fun hpy ↦
        (hT_prime p.1 p.2).not_dvd_one (hp.1.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
      have hnotq : ¬ p.1 ∣ (caseXYQ cs t).2.2 := fun hpq ↦
        (hT_prime p.1 p.2).not_dvd_one (hp.2.1.gcd_eq_one ▸ Nat.dvd_gcd hpx hpq)
      have hβy_ne : (βy : ZMod p.1) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd ↦ hnoty (hy_fac ▸ dvd_mul_of_dvd_left hd _)
      have hw_ne : (cubeRootPart S (caseXYQ cs t).2.2 : ZMod p.1) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd ↦ hnotq (hq_fac ▸ dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _)
      have hq_zmod : ((caseXYQ cs t).2.2 : ZMod p.1) =
          (caseSign cs : ZMod p.1) * ((caseXYQ cs t).2.1 : ZMod p.1) := by
        have hcast := congrArg (Int.cast (R := ZMod p.1)) hq_sub_x
        push_cast at hcast; rwa [(ZMod.natCast_eq_zero_iff _ _).mpr hpx, sub_zero] at hcast
      have hfac_zmod : (βq : ZMod p.1) * (cubeRootPart S (caseXYQ cs t).2.2 : ZMod p.1) ^ 3 =
          (caseSign cs : ZMod p.1) *
            ((βy : ZMod p.1) * (cubeRootPart S (caseXYQ cs t).2.1 : ZMod p.1) ^ 3) := by
        have hyz := congrArg (Nat.cast (R := ZMod p.1)) hy_fac
        have hqz := congrArg (Nat.cast (R := ZMod p.1)) hq_fac
        push_cast at hyz hqz; rw [hqz, hyz, hq_zmod]
      have hcs_sq : (caseSign cs : ZMod p.1) * (caseSign cs : ZMod p.1) = 1 := by
        fin_cases cs <;> simp [caseSign]
      dsimp only [branchKey, branchTarget]; rw [mul_pow, inv_pow]
      field_simp [pow_ne_zero 3 hw_ne, hβy_ne]
      calc (cubeRootPart S (caseXYQ cs t).2.1 : ZMod p.1) ^ 3 * (βy : ZMod p.1)
          = ((caseSign cs : ZMod p.1) * (caseSign cs : ZMod p.1)) *
              ((βy : ZMod p.1) * (cubeRootPart S (caseXYQ cs t).2.1 : ZMod p.1) ^ 3) := by
            rw [hcs_sq]; ring
        _ = (caseSign cs : ZMod p.1) *
              ((caseSign cs : ZMod p.1) *
                ((βy : ZMod p.1) * (cubeRootPart S (caseXYQ cs t).2.1 : ZMod p.1) ^ 3)) := by ring
        _ = (caseSign cs : ZMod p.1) *
              ((βq : ZMod p.1) * (cubeRootPart S (caseXYQ cs t).2.2 : ZMod p.1) ^ 3) := by
            rw [← hfac_zmod]
        _ = _ := by ring
    have hfib_branch : ∀ br ∈ branchFinset,
        ({t ∈ Aκ | branchKey t = br}).Finite ∧
        ({t ∈ Aκ | branchKey t = br}).ncard ≤ (3 * 24 ^ T.card) * 21 := by
      intro br _
      let Abr := {t ∈ Aκ | branchKey t = br}
      let W := simplexWeightFinset (PlaceIdx cs T)
      have hW_card : W.card ≤ 3 * 24 ^ T.card := placeIdx_card_and_choose_le cs T hP_pos
      have hex_w : ∀ t ∈ Abr, ∃ w ∈ W, ∀ v : PlaceIdx cs T,
          placeValOf cs T t v ≤
            ((t.2.2 : ℝ) / caseK cs T) ^
              (-(((w v : ℕ) : ℝ) / (9 * (Fintype.card (PlaceIdx cs T) : ℝ)))) := by
        intro t ⟨⟨⟨ht, hc_gt, hT_eq⟩, _⟩, _⟩
        have hK := caseK_bounds cs T
        have hR : (1 : ℝ) < (t.2.2 : ℝ) / caseK cs T := by
          rw [one_lt_div (by linarith)]
          have hc_r : (100000 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast hc_gt
          linarith
        have ⟨hval_pos, hval_le⟩ := placeValOf_pos_and_le_one hS cs T hTS ht hT_eq
        obtain ⟨w, hw_sum, hw_le⟩ := exists_simplex_weights hP_pos hR hval_pos hval_le
          (prod_placeValOf_le cs T ht hT_eq)
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_sum⟩, hw_le⟩
      let cellKey : ℕ × ℕ × ℕ → (PlaceIdx cs T → Fin (8 * Fintype.card (PlaceIdx cs T) + 1)) :=
        fun t ↦ if ht : t ∈ Abr then (hex_w t ht).choose else fun _ ↦ ⟨0, Nat.succ_pos _⟩
      have hcell_mem : ∀ t ∈ Abr, cellKey t ∈ W := fun t ht ↦ by
        simp only [cellKey, ht, ↓reduceDIte]; exact (hex_w t ht).choose_spec.1
      have hcell_spec : ∀ t (ht : t ∈ Abr) (v : PlaceIdx cs T),
          placeValOf cs T t v ≤ ((t.2.2 : ℝ) / caseK cs T) ^
            (-(((cellKey t v : ℕ) : ℝ) / (9 * (Fintype.card (PlaceIdx cs T) : ℝ)))) :=
        fun t ht v ↦ by simp only [cellKey, ht, ↓reduceDIte]; exact (hex_w t ht).choose_spec.2 v
      have hfib_cell : ∀ w ∈ W,
          ({t ∈ Abr | cellKey t = w}).Finite ∧ ({t ∈ Abr | cellKey t = w}).ncard ≤ 21 := by
        intro w hw
        let Cell := {t ∈ Abr | cellKey t = w}
        have hwInf_nn : 0 ≤ wInfOf cs T w := by fin_cases cs <;> dsimp only [wInfOf] <;> positivity
        have hwFin_nn : ∀ p ∈ T, 0 ≤ wFinOf cs T w p := fun p hp ↦ by
          fin_cases cs <;> simp only [wFinOf, hp, ↓reduceDIte] <;> positivity
        have hwSum := wInf_add_sum_wFin_eq cs T hP_pos w (Finset.mem_filter.mp hw).2
        have hcell_props : ∀ t ∈ Cell,
            100000 < t.2.2 ∧
            0 < (caseXYQ cs t).1 ∧ 0 < (caseXYQ cs t).2.2 ∧
            (caseXYQ cs t).1 ≤ t.2.2 ∧ (caseXYQ cs t).2.2 ≤ t.2.2 ∧
            0 < cubeRootPart S (caseXYQ cs t).2.1 ∧ 0 < cubeRootPart S (caseXYQ cs t).2.2 ∧
            (cubeRootPart S (caseXYQ cs t).2.1 : ℝ) ^ 3 ≤ (t.2.2 : ℝ) ∧
            (cubeRootPart S (caseXYQ cs t).2.2 : ℝ) ^ 3 ≤ (t.2.2 : ℝ) ∧
            (caseUseInf cs = true →
              0 ≤ ((((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) : ℝ) ∧
              ((((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) : ℝ) ≤ 1 / 2 ∧
              ((((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) : ℝ) ≤
                ((t.2.2 : ℝ) / caseK cs T) ^ (-wInfOf cs T w)) ∧
            (∀ p ∈ T, padicNorm p (((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) < 1 ∧
              padicNorm p ((caseXYQ cs t).2.2 : ℚ) = 1 ∧
              padicNorm p (cubeRootPart S (caseXYQ cs t).2.1 : ℚ) = 1 ∧
              padicNorm p (cubeRootPart S (caseXYQ cs t).2.2 : ℚ) = 1 ∧
              ¬ p ∣ cubeRootPart S (caseXYQ cs t).2.1 ∧
              ¬ p ∣ cubeRootPart S (caseXYQ cs t).2.2 ∧
              (padicNorm p (((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) : ℝ) ≤
                ((t.2.2 : ℝ) / caseK cs T) ^ (-wFinOf cs T w p)) ∧
            (3 ∈ T → padicNorm 3 (((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) ≤ 1 / 9) := by
          intro t ⟨htbr, hcw⟩
          have ⟨⟨⟨ht, hc_gt, hT_eq⟩, _⟩, _⟩ := htbr
          have hp := caseXYQ_props cs ht
          have hsp_all := placeValOf_wInf_wFin_spec cs T t ((t.2.2 : ℝ) / caseK cs T) w
            (fun v ↦ by simpa [hcw] using hcell_spec t htbr v)
          refine ⟨hc_gt, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.1, cubeRootPart_pos hS _, cubeRootPart_pos hS _,
            by exact_mod_cast (cubeRootPart_cube_le hS hp.2.2.2.1).trans hp.2.2.2.2.2.2.2.2.2,
            by exact_mod_cast (cubeRootPart_cube_le hS hp.2.2.2.2.1).trans hp.2.2.2.2.2.2.2.2.1,
            ?_, ?_, fun h3 ↦ padicNorm_three_le_one_ninth_of_mem_reducedSupport hp.2.2.2.2.2.1
              hp.2.1 (hT_eq.symm ▸ h3)⟩
          · intro hInf
            have hhalf : ((((caseXYQ cs t).1 : ℚ) / ((caseXYQ cs t).2.2 : ℚ)) : ℝ) ≤ 1 / 2 := by
              have hcs0 : cs = 0 := by fin_cases cs <;> simp [caseUseInf] at hInf ⊢
              subst hcs0
              rcases t with ⟨a, b, c⟩; obtain ⟨ha1, hab, habc, _, _, _, _⟩ := ht
              dsimp only [caseXYQ] at ha1 hab habc ⊢; push_cast
              rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < c)) (by norm_num)]
              exact_mod_cast (by omega : a * 2 ≤ 1 * c)
            exact ⟨by push_cast; positivity, hhalf, hsp_all.1 hInf⟩
          · intro p hpm
            have hpr := hT_prime p hpm
            have hpx := Nat.dvd_of_mem_primeFactors (reducedSupport_subset _ (hT_eq ▸ hpm))
            have hnoty : ¬ p ∣ (caseXYQ cs t).2.1 := fun hpy ↦
              hpr.not_dvd_one (hp.1.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
            have hnotq : ¬ p ∣ (caseXYQ cs t).2.2 := fun hpq ↦
              hpr.not_dvd_one (hp.2.1.gcd_eq_one ▸ Nat.dvd_gcd hpx hpq)
            have hnot_v : ¬ p ∣ cubeRootPart S (caseXYQ cs t).2.1 := fun hd ↦
              hnoty ((cubeFreePart_mul_cubeRootPart_cube hS hp.2.2.2.1) ▸
                dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _)
            have hnot_w : ¬ p ∣ cubeRootPart S (caseXYQ cs t).2.2 := fun hd ↦
              hnotq ((cubeFreePart_mul_cubeRootPart_cube hS hp.2.2.2.2.1) ▸
                dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _)
            exact ⟨padicNorm_div_lt_one_of_dvd hpr hp.2.2.2.2.2.1.ne' hpx hnotq,
              padicNorm_nat_eq_one_of_not_dvd hpr hnotq,
              padicNorm_nat_eq_one_of_not_dvd hpr hnot_v,
              padicNorm_nat_eq_one_of_not_dvd hpr hnot_w, hnot_v, hnot_w, hsp_all.2 p hpm⟩
        have hpair_br : ∀ {t₁ t₂}, t₁ ∈ Cell → t₂ ∈ Cell → ∀ p ∈ T,
            padicNorm p ((cubeRootPart S (caseXYQ cs t₁).2.1 : ℚ) *
              (cubeRootPart S (caseXYQ cs t₂).2.2 : ℚ) /
              ((cubeRootPart S (caseXYQ cs t₁).2.2 : ℚ) *
                (cubeRootPart S (caseXYQ cs t₂).2.1 : ℚ)) - 1) < 1 := fun ht₁ ht₂ p hp ↦
          padicNorm_sub_one_lt_one_of_zmod_eq (hT_prime p hp)
            ((hcell_props _ ht₁).2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.2.2.1
            ((hcell_props _ ht₂).2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.2.1
            ((hcell_props _ ht₂).2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.2.2.1
            (congrFun (ht₁.1.2.trans ht₂.1.2.symm) ⟨p, hp⟩)
        refine EvertseCell.finite_and_ncard_le_of_gap_and_bound (fun t : ℕ × ℕ × ℕ ↦ t.2.2)
          (fun t ht ↦ (hcell_props t ht).1) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ hne hc₁₂
          have p₁ := hcell_props t₁ ht₁; have p₂ := hcell_props t₂ ht₂
          have hK := caseK_bounds cs T; have hβ₁ := hβ_eq t₁ ht₁.1.1; have hβ₂ := hβ_eq t₂ ht₂.1.1
          exact EvertseCell.gap_principle_of_cell hT_prime hwInf_nn hwFin_nn hwSum hK.1
            p₁.1 hc₁₂ p₁.2.2.2.2.2.1 p₁.2.2.2.2.2.2.1 p₂.2.2.2.2.2.1 p₂.2.2.2.2.2.2.1
            p₁.2.2.2.2.2.2.2.1 p₁.2.2.2.2.2.2.2.2.1 p₂.2.2.2.2.2.2.2.1 p₂.2.2.2.2.2.2.2.2.1
            (det_ne_zero_of_ne_same_coset hS ht₁.1.1.1.1 ht₂.1.1.1.1 hne
              (hβ₁.1.trans hβ₂.1.symm) (hβ₁.2.trans hβ₂.2.symm))
            (xi_cube_eq_of_same_coset hS ht₁.1.1.1.1 ht₂.1.1.1.1 hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2)
            (fun hInf ↦ have a₁ := p₁.2.2.2.2.2.2.2.2.2.1 hInf;
              have a₂ := p₂.2.2.2.2.2.2.2.2.2.1 hInf
              ⟨by simpa using a₁.1, by simpa using a₁.2.1, by simpa using a₂.1,
                by simpa using a₂.2.1, by simpa using a₁.2.2, by simpa using a₂.2.2⟩)
            (fun p hp ↦ ⟨(p₁.2.2.2.2.2.2.2.2.2.2.1 p hp).1, (p₂.2.2.2.2.2.2.2.2.2.2.1 p hp).1⟩)
            (hpair_br ht₁ ht₂)
            (fun p hp ↦ ⟨(p₂.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.1,
              (p₁.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.1⟩)
            (fun p hp ↦ ⟨(p₁.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.2.2.2,
              (p₂.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.2.2.2⟩)
            hK.2.2
        · intro t₁ ht₁ t₂ ht₂ hc₁ _
          have p₁ := hcell_props t₁ ht₁; have p₂ := hcell_props t₂ ht₂
          have hK := caseK_bounds cs T; have hβ₁ := hβ_eq t₁ ht₁.1.1; have hβ₂ := hβ_eq t₂ ht₂.1.1
          exact EvertseCell.no_huge_gap_of_cell hT_prime hwInf_nn hwFin_nn hwSum hK.1 hK.2.1
            hc₁ p₁.2.1 p₁.2.2.1 p₁.2.2.2.1 p₁.2.2.2.2.1
            p₁.2.2.2.2.2.1 p₁.2.2.2.2.2.2.1 p₂.2.2.2.2.2.1 p₂.2.2.2.2.2.2.1
            p₁.2.2.2.2.2.2.2.1 p₁.2.2.2.2.2.2.2.2.1 p₂.2.2.2.2.2.2.2.1 p₂.2.2.2.2.2.2.2.2.1
            (xi_cube_eq_of_same_coset hS ht₁.1.1.1.1 ht₂.1.1.1.1 hβ₁.1 hβ₁.2 hβ₂.1 hβ₂.2)
            (fun hInf ↦ have a₁ := p₁.2.2.2.2.2.2.2.2.2.1 hInf;
              have a₂ := p₂.2.2.2.2.2.2.2.2.2.1 hInf
              ⟨by simpa using a₁.1, by simpa using a₁.2.1, by simpa using a₂.1,
                by simpa using a₂.2.1, by simpa using a₁.2.2, by simpa using a₂.2.2⟩)
            (fun p hp ↦ ⟨(p₁.2.2.2.2.2.2.2.2.2.2.1 p hp).1, (p₂.2.2.2.2.2.2.2.2.2.2.1 p hp).1⟩)
            p₁.2.2.2.2.2.2.2.2.2.2.2 (hpair_br ht₁ ht₂)
            (fun p hp ↦ ⟨(p₁.2.2.2.2.2.2.2.2.2.2.1 p hp).2.1,
              (p₂.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.1, (p₁.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.1⟩)
            (fun p hp ↦ ⟨(p₁.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.2.2.2,
              (p₂.2.2.2.2.2.2.2.2.2.2.1 p hp).2.2.2.2.2.2⟩)
      have ⟨hfin_br, hcard_br⟩ := finite_and_ncard_le_of_mapsTo_finset cellKey hcell_mem hfib_cell
      exact ⟨hfin_br, hcard_br.trans (Nat.mul_le_mul_right 21 hW_card)⟩
    have ⟨hfin_κ, hcard_κ⟩ := finite_and_ncard_le_of_mapsTo_finset branchKey hbranch_mem hfib_branch
    exact ⟨hfin_κ, hcard_κ.trans (Nat.mul_le_mul_right _ hbranch_card)⟩
  have ⟨hfin_A, hcard_A⟩ := finite_and_ncard_le_of_mapsTo_finset cosetKey hcoset_mem hfib_coset
  rw [hcoset_card] at hcard_A
  refine ⟨hfin_A, hcard_A.trans (le_of_eq ?_)⟩; ring

/-! ### Step 7: Combinatorial Summation and Final Public Theorems -/

private lemma sum_subsets_bound (S : Finset ℕ) :
    ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ S.card / 3),
      (5 ^ (S.card - T.card) * 3 ^ T.card * (3 * 24 ^ T.card)) ≤
      3 * 36 ^ (S.card / 3) * 7 ^ S.card := by
  let s := S.card
  have hterm : ∀ T ∈ S.powerset.filter (fun T ↦ T.card ≤ s / 3),
      5 ^ (s - T.card) * 3 ^ T.card * (3 * 24 ^ T.card) ≤
        (3 * 36 ^ (s / 3)) * (5 ^ (s - T.card) * 2 ^ T.card) := fun T hT ↦ by
    have h36 := Nat.pow_le_pow_right (by decide : 1 ≤ 36) (Finset.mem_filter.mp hT).2
    calc 5 ^ (s - T.card) * 3 ^ T.card * (3 * 24 ^ T.card)
        = (3 * 36 ^ T.card) * (5 ^ (s - T.card) * 2 ^ T.card) := by
          rw [show (24 : ℕ) ^ T.card = 12 ^ T.card * 2 ^ T.card by rw [← mul_pow]; norm_num,
            show (36 : ℕ) ^ T.card = 3 ^ T.card * 12 ^ T.card by rw [← mul_pow]; norm_num]; ring
      _ ≤ (3 * 36 ^ (s / 3)) * (5 ^ (s - T.card) * 2 ^ T.card) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h36)
  have hsum_all : ∑ T ∈ S.powerset, 5 ^ (s - T.card) * 2 ^ T.card = 7 ^ s := by
    have hpow_eq : S.powerset = (range (s + 1)).biUnion (fun k ↦ S.powersetCard k) := by
      ext T; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      exact ⟨fun h ↦ ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩,
        fun ⟨_, _, h, _⟩ ↦ h⟩
    have hdisj : Set.PairwiseDisjoint (range (s + 1) : Set ℕ) (fun k ↦ S.powersetCard k) :=
      fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    rw [hpow_eq, Finset.sum_biUnion hdisj]
    calc ∑ k ∈ range (s + 1), ∑ T ∈ S.powersetCard k, 5 ^ (s - T.card) * 2 ^ T.card
        = ∑ k ∈ range (s + 1), 2 ^ k * 5 ^ (s - k) * Nat.choose s k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2],
              Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]; ring
      _ = (2 + 5) ^ s := (add_pow 2 5 s).symm
      _ = 7 ^ s := by norm_num
  calc ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ s / 3),
        (5 ^ (s - T.card) * 3 ^ T.card * (3 * 24 ^ T.card))
      ≤ ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ s / 3),
          ((3 * 36 ^ (s / 3)) * (5 ^ (s - T.card) * 2 ^ T.card)) := Finset.sum_le_sum hterm
    _ = (3 * 36 ^ (s / 3)) * ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ s / 3),
          (5 ^ (s - T.card) * 2 ^ T.card) := by rw [← Finset.mul_sum]
    _ ≤ (3 * 36 ^ (s / 3)) * ∑ T ∈ S.powerset, (5 ^ (s - T.card) * 2 ^ T.card) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    _ = 3 * 36 ^ (s / 3) * 7 ^ s := by rw [hsum_all]

private lemma large_posTriples_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ({t ∈ posTriples S | 100000 < t.2.2}).Finite ∧
      ({t ∈ posTriples S | 100000 < t.2.2}).ncard ≤ 189 * 36 ^ (S.card / 3) * 7 ^ S.card := by
  classical
  let Large := {t ∈ posTriples S | 100000 < t.2.2}
  let SubT := S.powerset.filter (fun T ↦ T.card ≤ S.card / 3)
  let pick : ℕ × ℕ × ℕ → Fin 3 × Finset ℕ := fun t ↦
    if ht : t ∈ posTriples S then
      let cs := (exists_case_small_support ht).choose; (cs, reducedSupport (caseXYQ cs t).1)
    else (0, ∅)
  have hpick_mem : ∀ t ∈ Large, pick t ∈ (Finset.univ ×ˢ SubT : Finset _) := fun t ht ↦ by
    simp only [pick, ht.1, ↓reduceDIte]
    have hsp := (exists_case_small_support ht.1).choose_spec
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsp.1, hsp.2⟩⟩
  let bnd : Fin 3 × Finset ℕ → ℕ := fun i ↦
    21 * (5 ^ (S.card - i.2.card) * 3 ^ i.2.card * (3 * 24 ^ i.2.card))
  have hfib : ∀ i ∈ (Finset.univ ×ˢ SubT : Finset _), ({t ∈ Large | pick t = i}).Finite ∧
      ({t ∈ Large | pick t = i}).ncard ≤ bnd i := by
    intro ⟨cs, T⟩ hi
    have hTS := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hi).2).1
    have ⟨hfin_c, hcard_c⟩ := large_case_T_bound hS cs T hTS
    have hsub : {t ∈ Large | pick t = (cs, T)} ⊆
        {t ∈ posTriples S | 100000 < t.2.2 ∧ reducedSupport (caseXYQ cs t).1 = T} :=
      fun t ⟨⟨ht, hc⟩, hp⟩ ↦ by
        simp only [pick, ht, ↓reduceDIte, Prod.mk.injEq] at hp; exact ⟨ht, hc, hp.1 ▸ hp.2⟩
    exact ⟨hfin_c.subset hsub, (Set.ncard_le_ncard hsub hfin_c).trans hcard_c⟩
  have ⟨hfin, hcard⟩ := finite_and_ncard_le_of_finset_sum pick hpick_mem bnd hfib
  refine ⟨hfin, hcard.trans ?_⟩
  rw [Finset.sum_product]
  calc ∑ cs : Fin 3, ∑ T ∈ SubT, bnd (cs, T)
      ≤ ∑ _cs : Fin 3, (63 * 36 ^ (S.card / 3) * 7 ^ S.card) := Finset.sum_le_sum fun _ _ ↦ by
        calc ∑ T ∈ SubT, 21 * (5 ^ (S.card - T.card) * 3 ^ T.card * (3 * 24 ^ T.card))
            = 21 * ∑ T ∈ SubT, (5 ^ (S.card - T.card) * 3 ^ T.card * (3 * 24 ^ T.card)) := by
              rw [← Finset.mul_sum]
          _ ≤ 21 * (3 * 36 ^ (S.card / 3) * 7 ^ S.card) :=
              Nat.mul_le_mul_left 21 (sum_subsets_bound S)
          _ = 63 * 36 ^ (S.card / 3) * 7 ^ S.card := by ring
    _ = 189 * 36 ^ (S.card / 3) * 7 ^ S.card := by simp; ring

private lemma final_arith_bound {s : ℕ} (hs : 2 ≤ s) :
    2 * (1656 * 7 ^ s + 189 * 36 ^ (s / 3) * 7 ^ s) ≤ 7 ^ (2 * s + 3) := by
  by_cases hs2 : s = 2
  · subst hs2; norm_num
  · have h36 : 36 ^ (s / 3) ≤ 7 ^ (s - 1) := by
      calc 36 ^ (s / 3) ≤ (7 ^ 2) ^ (s / 3) := Nat.pow_le_pow_left (by norm_num) _
        _ = 7 ^ (2 * (s / 3)) := by rw [← pow_mul]
        _ ≤ 7 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 2 * 1656 ≤ 10 * 7 ^ s := le_trans (by norm_num : 2 * 1656 ≤ 10 * 7 ^ 3)
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : 2 * 189 * 36 ^ (s / 3) ≤ 54 * 7 ^ s := by
      calc 2 * 189 * 36 ^ (s / 3) = 54 * (7 * 36 ^ (s / 3)) := by ring
        _ ≤ 54 * (7 * 7 ^ (s - 1)) := Nat.mul_le_mul_left 54 (Nat.mul_le_mul_left 7 h36)
        _ = 54 * 7 ^ s := by rw [← pow_succ', show s - 1 + 1 = s by omega]
    calc 2 * (1656 * 7 ^ s + 189 * 36 ^ (s / 3) * 7 ^ s)
        = (2 * 1656 + 2 * 189 * 36 ^ (s / 3)) * 7 ^ s := by ring
      _ ≤ (10 * 7 ^ s + 54 * 7 ^ s) * 7 ^ s := Nat.mul_le_mul_right _ (Nat.add_le_add h1 h2)
      _ = 64 * (7 ^ s * 7 ^ s) := by ring
      _ ≤ 7 ^ 3 * (7 ^ s * 7 ^ s) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 7 ^ (2 * s + 3) := by rw [← pow_add, ← pow_add]; congr 1; omega

private lemma posTriples_evertse_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (posTriples S).Finite ∧ 2 * (posTriples S).ncard ≤ 7 ^ (2 * S.card + 3) := by
  by_cases hs : S.card ≤ 1
  · exact posTriples_card_le_one hS hs
  · have ⟨hfin_sm, hcard_sm⟩ := small_posTriples_bound hS
    have ⟨hfin_lg, hcard_lg⟩ := large_posTriples_bound hS
    have hunion : posTriples S =
        {t ∈ posTriples S | t.2.2 ≤ 100000} ∪ {t ∈ posTriples S | 100000 < t.2.2} := by
      ext t; simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun ht ↦ if h : t.2.2 ≤ 100000 then Or.inl ⟨ht, h⟩ else Or.inr ⟨ht, by omega⟩,
        fun h ↦ h.elim And.left And.left⟩
    refine ⟨hunion ▸ hfin_sm.union hfin_lg, ?_⟩
    have hncard : (posTriples S).ncard ≤
        1656 * 7 ^ S.card + 189 * 36 ^ (S.card / 3) * 7 ^ S.card := by
      rw [hunion]; exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hcard_sm hcard_lg)
    exact (Nat.mul_le_mul_left 2 hncard).trans (final_arith_bound (by omega))

/-- Finiteness of the reduced coprime integer $S$-unit `abc` triple set
`TauCeti.ratSUnitAbcTripleSet S` for any finite set `S : Finset ℕ` (under standard Lean axioms).
-/
theorem finite_ratSUnitAbcTripleSet (S : Finset ℕ) : (ratSUnitAbcTripleSet S).Finite := by
  rw [← ratSUnitAbcTripleSet_filter_prime S]
  exact (finite_and_ncard_abc_of_posTriples
    (posTriples_evertse_bound fun _ hp ↦ (Finset.mem_filter.mp hp).2).1).1

/-- Finiteness of the rational $S$-unit solution set `TauCeti.ratSUnitSolutionSet S` for any
finite set `S : Finset ℕ` (under standard Lean axioms). -/
theorem finite_ratSUnitSolutionSet (S : Finset ℕ) : (ratSUnitSolutionSet S).Finite := by
  have : Finite (ratSUnitAbcTripleSet S) := (finite_ratSUnitAbcTripleSet S).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (ratSUnitSolutionEquivAbcTriple S).symm)

/-- **Evertse's quantitative bound for coprime integer $S$-unit `abc` triples** (Evertse 1984,
Theorem 1): for every finite set `S : Finset ℕ`,
`(ratSUnitAbcTripleSet S).ncard ≤ 3 * 7 ^ (2 * S.card + 3)`. -/
theorem ncard_ratSUnitAbcTripleSet_le_evertse (S : Finset ℕ) :
    (ratSUnitAbcTripleSet S).ncard ≤ 3 * 7 ^ (2 * S.card + 3) := by
  let S' := S.filter Nat.Prime
  have hS' : ∀ p ∈ S', p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hcard_le : S'.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have ⟨hfin_pos, hpos_le⟩ := posTriples_evertse_bound hS'
  have ⟨_, habc_le⟩ := finite_and_ncard_abc_of_posTriples hfin_pos
  rw [← ratSUnitAbcTripleSet_filter_prime S]
  calc (ratSUnitAbcTripleSet S').ncard
      ≤ 6 * (posTriples S').ncard := habc_le
    _ = 3 * (2 * (posTriples S').ncard) := by ring
    _ ≤ 3 * 7 ^ (2 * S'.card + 3) := Nat.mul_le_mul_left 3 hpos_le
    _ ≤ 3 * 7 ^ (2 * S.card + 3) :=
        Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Evertse's quantitative bound for the rational $S$-unit equation** (Evertse 1984, Theorem 1):
for every finite set `S : Finset ℕ`, the two-term rational $S$-unit equation $x + y = 1$
has at most $3 \cdot 7^{2 |S| + 3}$ solutions `(x, y) ∈ TauCeti.ratSUnitSolutionSet S`. -/
theorem ncard_ratSUnitSolutionSet_le_evertse (S : Finset ℕ) :
    (ratSUnitSolutionSet S).ncard ≤ 3 * 7 ^ (2 * S.card + 3) := by
  rw [← Nat.card_coe_set_eq, card_ratSUnitSolutionSet, Nat.card_coe_set_eq]
  exact ncard_ratSUnitAbcTripleSet_le_evertse S

/-- Small-`S` witness for `S = ∅`: `(ratSUnitSolutionSet ∅).ncard = 0 ≤ 3 * 7 ^ 3`. -/
theorem ncard_ratSUnitSolutionSet_empty_le_evertse :
    (ratSUnitSolutionSet ∅).ncard = 0 ∧
      (ratSUnitSolutionSet ∅).ncard ≤ 3 * 7 ^ (2 * (∅ : Finset ℕ).card + 3) :=
  ⟨by simp, ncard_ratSUnitSolutionSet_le_evertse ∅⟩

/-- Small-`S` witness for `S = {2}`: `(ratSUnitSolutionSet {2}).ncard = 3 ≤ 3 * 7 ^ 5`. -/
theorem ncard_ratSUnitSolutionSet_singleton_two_le_evertse :
    (ratSUnitSolutionSet {2}).ncard = 3 ∧
      (ratSUnitSolutionSet {2}).ncard ≤ 3 * 7 ^ (2 * ({2} : Finset ℕ).card + 3) :=
  ⟨by rw [← Nat.card_coe_set_eq, card_ratSUnitSolutionSet_singleton_two],
    ncard_ratSUnitSolutionSet_le_evertse {2}⟩

end TauCeti
