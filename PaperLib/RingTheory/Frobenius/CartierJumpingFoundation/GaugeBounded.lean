module

public import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.CartierOperator
public import PaperLib.RingTheory.Frobenius.TestIdealScheme
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Skoda's Theorem, Frobenius Gauges, and Discreteness and Rationality of $F$-Jumping Numbers

This module develops the gauge-bounded Cartier framework for discreteness and rationality of
$F$-jumping numbers of generalized test ideals in prime characteristic $p$, following
Blickle–Mustață–Smith (*Michigan Math. J.* **57**, 2008):

1. **Skoda's theorem for finitely generated ideals and abstract discreteness-implies-rationality**:
   for $I = (g_1, \dots, g_r)$, $I^m = I^{[q]} I^{m-q}$ whenever $m \ge r(q - 1) + 1$, yielding
   $\tau(I^\alpha) = I \cdot \tau(I^{\alpha - 1})$ for $\alpha \ge \max(1, r)$
   (`Ideal.testIdeal_skoda`), integer downward shift of $F$-jumping numbers above $r$
   (`Ideal.sub_one_mem_fJumpingNumbers_of_card_lt`), and rationality of all $F$-jumping numbers
   whenever the set of $F$-jumping numbers is locally finite
   (`Ideal.fJumpingNumbers_rat_of_locallyFinite`).
2. **Frobenius gauges and uniform test-ideal generation bounds**: an exhaustive, submultiplicative,
   finite-dimensional $k$-filtration `Ring.FrobeniusGauge` on $R$ with a single-step Cartier
   contraction bound iterates via a geometric series to a uniform generation degree bound for
   $I^{[1/p^e]}$ (`Ring.FrobeniusGauge.frobeniusRoot_generated`) and for all test ideals
   $\tau(I^c)$ with $c \le B$ (`Ring.FrobeniusGauge.testIdeal_generated_uniform`), giving an
   explicit finite-dimensional upper bound on the number of $F$-jumping numbers in $(-\infty, B]$
   (`Ring.FrobeniusGauge.ncard_fJumpingNumbers_le`), local finiteness
   (`Ring.FrobeniusGauge.fJumpingNumbers_locallyFinite`), and rationality
   (`Ring.FrobeniusGauge.fJumpingNumbers_rat`).
3. **Instantiations for $F$-finite polynomial rings, finite-type regular $k$-algebras, and
   arbitrary localizations**: lifting a finite $k$-basis of $F_* k$ to an explicit level-$1$
   Cartier frame on `MvPolynomial σ k` yields flatness and finiteness of Frobenius
   (`MvPolynomial.flat_frobenius_of_fFinite`, `MvPolynomial.finite_frobenius_of_fFinite`),
   a total-degree `Ring.FrobeniusGauge` (`MvPolynomial.fFiniteFrobeniusGauge`), and a
   degree-contraction bound for every level-$1$ Cartier operator. Quotient lifting via
   `Ring.CartierOperator.liftOfSurjective` extends `FrobeniusGauge`, local finiteness, and
   rationality to every finite-type $k$-algebra with flat and finite Frobenius
   (`Algebra.FiniteType.exists_frobeniusGauge`,
   `Algebra.FiniteType.fJumpingNumbers_locallyFinite`,
   `Algebra.FiniteType.fJumpingNumbers_rat`), and arbitrary localization yields the same for
   essentially finite-type regular $F$-finite rings
   (`IsLocalization.fJumpingNumbers_locallyFinite_of_finiteType`,
   `IsLocalization.fJumpingNumbers_rat_of_finiteType`).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Ideal.pow_eq_bracketPow_mul_pow_of_card_le`, `Ideal.testIdeal_skoda`,
  `Ideal.sub_one_mem_fJumpingNumbers_of_card_lt`, `Ideal.fJumpingNumbers_rat_of_locallyFinite`
- `Ring.FrobeniusGauge`, `Ring.FrobeniusGauge.ofCartierFrame`,
  `Ring.FrobeniusGauge.frobeniusRoot_generated`,
  `Ring.FrobeniusGauge.testIdeal_generated_uniform`,
  `Ring.FrobeniusGauge.ncard_fJumpingNumbers_le`,
  `Ring.FrobeniusGauge.fJumpingNumbers_locallyFinite`,
  `Ring.FrobeniusGauge.fJumpingNumbers_rat`
- `MvPolynomial.flat_frobenius_of_fFinite`, `MvPolynomial.finite_frobenius_of_fFinite`,
  `MvPolynomial.fFiniteCartierFrame`, `MvPolynomial.totalDegree_cartierFrame_le`,
  `MvPolynomial.degreeFilt`, `MvPolynomial.fFiniteFrobeniusGauge`,
  `MvPolynomial.exists_totalDegree_cartierOperator_le`
- `Algebra.FiniteType.exists_frobeniusGauge`,
  `Algebra.FiniteType.fJumpingNumbers_locallyFinite`,
  `Algebra.FiniteType.fJumpingNumbers_rat`
- `IsLocalization.fJumpingNumbers_locallyFinite_of_finiteType`,
  `IsLocalization.fJumpingNumbers_rat_of_finiteType`
- `MvPolynomial.exists_frobeniusGauge_fin_two_zmod`,
  `MvPolynomial.fJumpingNumbers_maxIdeal_fin_two_zmod_locallyFinite_and_rat`
-/

public section

namespace PaperLib

/-! ### 1. Skoda's theorem for finitely generated ideals and discreteness-implies-rationality -/

namespace Ideal

open _root_.Ideal

section SkodaAndRationality

private lemma pow_span_eq_span_fin_prod {R : Type*} [CommSemiring R] (S : Set R) :
    ∀ m : ℕ, (Ideal.span S) ^ m =
      Ideal.span {x : R | ∃ f : Fin m → R, (∀ i, f i ∈ S) ∧ ∏ i, f i = x}
  | 0 => by
    rw [pow_zero, Ideal.one_eq_top]
    refine le_antisymm ?_ le_top
    rw [top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | m + 1 => by
    rw [pow_succ, pow_span_eq_span_fin_prod S m, Ideal.span_mul_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨a, ⟨f, hf, rfl⟩, b, hb, rfl⟩
      refine Ideal.subset_span ⟨Fin.snoc f b, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.snoc_last] using hb
        · simpa only [Fin.snoc_castSucc] using hf j
      · rw [Fin.prod_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
    · rintro _ ⟨f, hf, rfl⟩
      rw [Fin.prod_univ_castSucc]
      exact Ideal.subset_span
        ⟨∏ i : Fin m, f i.castSucc, ⟨fun i ↦ f i.castSucc, fun i ↦ hf i.castSucc, rfl⟩,
          f (Fin.last m), hf (Fin.last m), rfl⟩

private lemma finset_prod_mem_pow {R : Type*} [CommSemiring R] {I : Ideal R} {ι : Type*}
    (t : Finset ι) (f : ι → R) (hf : ∀ i ∈ t, f i ∈ I) :
    ∏ i ∈ t, f i ∈ I ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Ideal.one_eq_top]
    trivial
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Briançon–Skoda exponent identity for finitely generated ideals**: if `I = Ideal.span G` for a
finite set `G : Finset R`, `1 ≤ q`, `q ≤ m`, and `G.card * (q - 1) + 1 ≤ m`, then
`I ^ m = I.bracketPow q * I ^ (m - q)`. -/
theorem pow_eq_bracketPow_mul_pow_of_card_le {R : Type*} [CommSemiring R] (G : Finset R)
    {I : Ideal R} (hI : I = Ideal.span (G : Set R)) {q m : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m)
    (hm : G.card * (q - 1) + 1 ≤ m) :
    I ^ m = I.bracketPow q * I ^ (m - q) := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hG_ne
  · simp only [Finset.coe_empty, Ideal.span_empty] at hI
    subst hI
    have hm1 : 1 ≤ m := hq.trans hqm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm1
    have hq0 : q ≠ 0 := by omega
    have hbr_bot : (⊥ : Ideal R).bracketPow q = ⊥ :=
      le_bot_iff.mp (Ideal.bracketPow_le ⊥ hq0)
    rw [add_comm 1 k, pow_succ, Ideal.mul_bot, hbr_bot, Ideal.bot_mul]
  · refine le_antisymm ?_ ?_
    · rw [hI, pow_span_eq_span_fin_prod (G : Set R) m, Ideal.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum_card : ∑ g ∈ G, (Finset.univ.filter fun i : Fin m ↦ f i = g).card = m := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := G)
            (fun i _ ↦ hf i)).symm
      have hex : ∃ g ∈ G, q ≤ (Finset.univ.filter fun i : Fin m ↦ f i = g).card := by
        by_contra hall
        push Not at hall
        have hle_sum : ∑ g ∈ G, (Finset.univ.filter fun i : Fin m ↦ f i = g).card ≤
            ∑ _g ∈ G, (q - 1) :=
          Finset.sum_le_sum fun g hg ↦ Nat.le_sub_one_of_lt (hall g hg)
        rw [Finset.sum_const, smul_eq_mul, hsum_card] at hle_sum
        omega
      obtain ⟨g, hgG, hq_le⟩ := hex
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hq_le
      have hprod : ∏ i : Fin m, f i = (∏ i ∈ t, f i) * (∏ i ∈ tᶜ, f i) :=
        (Finset.prod_mul_prod_compl t f).symm
      rw [hprod]
      have hleft : ∏ i ∈ t, f i = g ^ q := by
        calc ∏ i ∈ t, f i = ∏ _i ∈ t, g :=
              Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp (ht_sub hi)).2
          _ = g ^ t.card := Finset.prod_const g
          _ = g ^ q := by rw [ht_card]
      have hright_card : tᶜ.card = m - q := by
        rw [Finset.card_compl, Fintype.card_fin, ht_card]
      have hleft_mem : ∏ i ∈ t, f i ∈ (Ideal.span (G : Set R)).bracketPow q := by
        rw [hleft]
        exact Ideal.pow_mem_bracketPow (Ideal.subset_span hgG) q
      have hright_mem : ∏ i ∈ tᶜ, f i ∈ (Ideal.span (G : Set R)) ^ (m - q) := by
        rw [← hright_card]
        exact finset_prod_mem_pow tᶜ f fun i _ ↦ Ideal.subset_span (hf i)
      exact Ideal.mul_mem_mul hleft_mem hright_mem
    · calc I.bracketPow q * I ^ (m - q)
          ≤ I ^ q * I ^ (m - q) := Ideal.mul_mono_left (Ideal.bracketPow_le_pow I q)
        _ = I ^ (q + (m - q)) := (pow_add I q (m - q)).symm
        _ = I ^ m := by rw [Nat.add_sub_of_le hqm]

/-- **Skoda's theorem for generalized test ideals of finitely generated ideals**: if `I` is
generated by a finite set `G : Finset R` and `max 1 G.card ≤ α`, then
`I.testIdeal p α = I * I.testIdeal p (α - 1)`. -/
theorem testIdeal_skoda {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (G : Finset R) {I : Ideal R} (hI : I = Ideal.span (G : Set R)) {α : ℝ}
    (hα : max 1 (G.card : ℝ) ≤ α) :
    I.testIdeal p α = I * I.testIdeal p (α - 1) := by
  have hα1 : 1 ≤ α := (le_max_left 1 (G.card : ℝ)).trans hα
  have hαG : (G.card : ℝ) ≤ α := (le_max_right 1 (G.card : ℝ)).trans hα
  have hα0 : 0 ≤ α - 1 := sub_nonneg.mpr hα1
  rw [testIdeal_def, testIdeal_def, Submodule.mul_iSup]
  refine iSup_congr fun e ↦ ?_
  have hpe_pos : 1 ≤ p ^ (e : ℕ) := Nat.one_le_pow (e : ℕ) p (Fact.out : p.Prime).pos
  have hceil : ⌈α * (p : ℝ) ^ (e : ℕ)⌉₊ = ⌈(α - 1) * (p : ℝ) ^ (e : ℕ)⌉₊ + p ^ (e : ℕ) := by
    have heq : α * (p : ℝ) ^ (e : ℕ) =
        (α - 1) * (p : ℝ) ^ (e : ℕ) + ((p ^ (e : ℕ) : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
    exact Nat.ceil_add_natCast (mul_nonneg hα0 (by positivity)) (p ^ (e : ℕ))
  have hcard_le : G.card * (p ^ (e : ℕ) - 1) + 1 ≤ ⌈α * (p : ℝ) ^ (e : ℕ)⌉₊ := by
    rcases Nat.eq_zero_or_pos G.card with h0 | hpos
    · rw [h0, zero_mul, zero_add, hceil]
      omega
    · have h1 : G.card * (p ^ (e : ℕ) - 1) + 1 ≤ G.card * p ^ (e : ℕ) := by
        zify [hpe_pos]
        nlinarith
      have h2 : ((G.card * p ^ (e : ℕ) : ℕ) : ℝ) ≤ (⌈α * (p : ℝ) ^ (e : ℕ)⌉₊ : ℝ) := by
        push_cast
        exact (mul_le_mul_of_nonneg_right hαG (by positivity)).trans (Nat.le_ceil _)
      exact h1.trans (by exact_mod_cast h2)
  have hpe_le : p ^ (e : ℕ) ≤ ⌈α * (p : ℝ) ^ (e : ℕ)⌉₊ := by omega
  rw [pow_eq_bracketPow_mul_pow_of_card_le G hI hpe_pos hpe_le hcard_le,
    hceil, Nat.add_sub_cancel, frobeniusRoot_bracketPow_mul p hflat hfin]

private lemma fJumpingNumbers_bot {R : Type*} [CommSemiring R] {p : ℕ} (hp : p ≠ 0) :
    (⊥ : Ideal R).fJumpingNumbers p = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have hhalf_pos : 0 < c / 2 := half_pos hc.1
  have hEq : (⊥ : Ideal R).testIdeal p (c / 2) = (⊥ : Ideal R).testIdeal p c := by
    rw [testIdeal_bot_of_pos hp hhalf_pos, testIdeal_bot_of_pos hp hc.1]
  exact hc.2 (c / 2) hhalf_pos.le (half_lt_self hc.1) hEq

/-- **Skoda downward shift of $F$-jumping numbers**: if `I = Ideal.span G` and `G.card < c` with
`c ∈ I.fJumpingNumbers p`, then `c - 1 ∈ I.fJumpingNumbers p`. -/
theorem sub_one_mem_fJumpingNumbers_of_card_lt {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (G : Finset R) {I : Ideal R}
    (hI : I = Ideal.span (G : Set R)) {c : ℝ} (hc_gt : (G.card : ℝ) < c)
    (hc : c ∈ I.fJumpingNumbers p) :
    c - 1 ∈ I.fJumpingNumbers p := by
  have hG_pos : 1 ≤ G.card := by
    by_contra hlt
    have h0 : G.card = 0 := by omega
    have hG_empty : G = ∅ := Finset.card_eq_zero.mp h0
    rw [hG_empty, Finset.coe_empty, Ideal.span_empty] at hI
    subst hI
    rw [fJumpingNumbers_bot (Fact.out : p.Prime).ne_zero] at hc
    exact hc
  have hG_real : (1 : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hG_pos
  have hc_sub_pos : 0 < c - 1 := by linarith
  refine ⟨hc_sub_pos, fun u hu_nonneg hu_lt hEq ↦ ?_⟩
  let u' : ℝ := max u ((G.card : ℝ) - 1)
  have hu'_ge_u : u ≤ u' := le_max_left _ _
  have hu'_lt : u' < c - 1 := max_lt hu_lt (by linarith)
  have hEq_u' : I.testIdeal p u' = I.testIdeal p (c - 1) :=
    le_antisymm ((I.testIdeal_anti p hu'_ge_u).trans hEq.le)
      (I.testIdeal_anti p hu'_lt.le)
  have hu'1_ge : max 1 (G.card : ℝ) ≤ u' + 1 := by
    rw [max_eq_right hG_real]
    linarith [le_max_right u ((G.card : ℝ) - 1)]
  have hc_ge : max 1 (G.card : ℝ) ≤ c := by
    rw [max_eq_right hG_real]
    exact hc_gt.le
  have hEq_shift : I.testIdeal p (u' + 1) = I.testIdeal p c := by
    rw [testIdeal_skoda p hflat hfin G hI hu'1_ge, add_sub_cancel_right, hEq_u',
      ← testIdeal_skoda p hflat hfin G hI hc_ge]
  exact hc.2 (u' + 1) (by linarith) (by linarith) hEq_shift

private lemma sub_nat_mem_fJumpingNumbers {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (G : Finset R) {I : Ideal R} (hI : I = Ideal.span (G : Set R)) {x : ℝ}
    (hx : x ∈ I.fJumpingNumbers p) :
    ∀ n : ℕ, n ≤ ⌈x - (G.card : ℝ)⌉₊ → x - (n : ℝ) ∈ I.fJumpingNumbers p
  | 0, _ => by simpa using hx
  | n + 1, hn => by
    have hlt_ceil : n < ⌈x - (G.card : ℝ)⌉₊ := Nat.lt_of_succ_le hn
    have hnot_le : ¬ x - (G.card : ℝ) ≤ (n : ℝ) := fun hle ↦
      not_le_of_gt hlt_ceil (Nat.ceil_le.mpr hle)
    have hgt : (G.card : ℝ) < x - (n : ℝ) := by linarith
    have ih := sub_nat_mem_fJumpingNumbers p hflat hfin G hI hx n (Nat.le_of_succ_le hn)
    have hstep := sub_one_mem_fJumpingNumbers_of_card_lt p hflat hfin G hI hgt ih
    convert hstep using 1
    push_cast
    ring

/-- **Abstract discreteness-implies-rationality**: over any Noetherian ring `R` of prime
characteristic `p` with flat and finite Frobenius, if `I.fJumpingNumbers p ∩ Set.Iic B` is finite
for every `B : ℝ`, then every $F$-jumping number of `I` is a positive rational number. -/
theorem fJumpingNumbers_rat_of_locallyFinite {R : Type*} [CommRing R] [IsNoetherianRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) (hloc : ∀ B : ℝ, (I.fJumpingNumbers p ∩ Set.Iic B).Finite) :
    ∀ c ∈ I.fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c := by
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
  intro c hc
  let k : ℕ → ℕ := fun e ↦ ⌈(p : ℝ) ^ e * c - (G.card : ℝ)⌉₊
  let S : Set ℝ := I.fJumpingNumbers p ∩ Set.Iic (G.card : ℝ)
  have hS_fin : S.Finite := hloc (G.card : ℝ)
  have hmem : ∀ e : ℕ, (p : ℝ) ^ e * c - (k e : ℝ) ∈ S := fun e ↦ by
    have hpow := pow_char_mul_mem_fJumpingNumbers p hflat hfin hc e
    refine ⟨sub_nat_mem_fJumpingNumbers p hflat hfin G hG.symm hpow (k e) le_rfl, ?_⟩
    change (p : ℝ) ^ e * c - (k e : ℝ) ≤ (G.card : ℝ)
    have hceil : (p : ℝ) ^ e * c - (G.card : ℝ) ≤ (k e : ℝ) := Nat.le_ceil _
    linarith
  have _ : Finite S := hS_fin.to_subtype
  obtain ⟨e₁, e₂, hne, hEq_sub⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun e : ℕ ↦ (⟨(p : ℝ) ^ e * c - (k e : ℝ), hmem e⟩ : S))
  have hEq : (p : ℝ) ^ e₁ * c - (k e₁ : ℝ) = (p : ℝ) ^ e₂ * c - (k e₂ : ℝ) :=
    congrArg Subtype.val hEq_sub
  wlog hlt : e₁ < e₂ generalizing e₁ e₂
  · exact this e₂ e₁ hne.symm hEq_sub.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow_lt : p ^ e₁ < p ^ e₂ := Nat.pow_lt_pow_right hp_gt1 hlt
  have hdenom_pos_q : (0 : ℚ) < (p : ℚ) ^ e₂ - (p : ℚ) ^ e₁ := by
    have hpow_q : ((p ^ e₁ : ℕ) : ℚ) < ((p ^ e₂ : ℕ) : ℚ) := by exact_mod_cast hpow_lt
    push_cast at hpow_q
    linarith
  have hdenom_ne_r : (p : ℝ) ^ e₂ - (p : ℝ) ^ e₁ ≠ 0 := by
    have hpow_r : ((p ^ e₁ : ℕ) : ℝ) < ((p ^ e₂ : ℕ) : ℝ) := by exact_mod_cast hpow_lt
    push_cast at hpow_r
    linarith
  let q : ℚ := ((k e₂ : ℚ) - (k e₁ : ℚ)) / ((p : ℚ) ^ e₂ - (p : ℚ) ^ e₁)
  have hq_eq : (q : ℝ) = c := by
    dsimp only [q]
    push_cast
    rw [div_eq_iff hdenom_ne_r]
    linarith
  refine ⟨q, ?_, hq_eq⟩
  exact Rat.cast_pos.mp (hq_eq.symm ▸ hc.1)

end SkodaAndRationality

end Ideal

/-! ### 2. Frobenius gauges, geometric-series iteration, and gauge-bounded discreteness -/

namespace Ring

/-- A *Frobenius gauge* on a `k`-algebra `R` at base `p`: an exhaustive, monotone,
submultiplicative filtration by finite-dimensional `k`-subspaces containing `1` in degree `0` such
that the level-`1` Frobenius root of any ideal generated in degree `≤ d` is generated in degree
`≤ d / p + bound`. -/
structure FrobeniusGauge (k R : Type*) [Field k] [CommRing R] [Algebra k R] (p : ℕ) where
  /-- Increasing filtration of `R` by `k`-subspaces. -/
  filt : ℕ → Submodule k R
  /-- Monotonicity of the filtration. -/
  mono : Monotone filt
  /-- Exhaustiveness of the filtration. -/
  exhaustive : ∀ x : R, ∃ d : ℕ, x ∈ filt d
  /-- Each filtered piece is finite-dimensional over `k`. -/
  finite_dim : ∀ d : ℕ, Module.Finite k (filt d)
  /-- `1` lies in filtration degree `0`. -/
  one_mem : (1 : R) ∈ filt 0
  /-- Submultiplicativity of the filtration. -/
  mul_mem : ∀ {a b : ℕ} {x y : R}, x ∈ filt a → y ∈ filt b → x * y ∈ filt (a + b)
  /-- Single-step Cartier contraction constant. -/
  bound : ℕ
  /-- Every ideal generated in degree `≤ d` has its level-`1` Frobenius root generated in degree
  `≤ d / p + bound`. -/
  frobeniusRoot_one_generated : ∀ (d : ℕ) (S : Set R), S ⊆ (filt d : Set R) →
    ∃ T : Set R, T ⊆ (filt (d / p + bound) : Set R) ∧
      (Ideal.span S).frobeniusRoot p 1 = Ideal.span T

namespace FrobeniusGauge

section Construction

private lemma div_add_le_div_add_add_one (d B₀ p : ℕ) : (d + B₀) / p ≤ d / p + B₀ + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · refine Nat.div_le_of_le_mul ?_
    have hlt : d < p * (d / p + 1) := by
      have := Nat.lt_div_mul_add (a := d) (b := p) hp
      linarith
    have hB : B₀ ≤ p * B₀ := Nat.le_mul_of_pos_left B₀ hp
    linarith

/-- Construct a `FrobeniusGauge k R p` from an exhaustive submultiplicative finite-dimensional
`k`-filtration and a level-`1` `CartierFrame R p 1` whose coordinate operators are gauge-bounded.
-/
noncomputable def ofCartierFrame {k R : Type*} [Field k] [CommRing R] [Algebra k R] {p : ℕ}
    (filt : ℕ → Submodule k R) (mono : Monotone filt) (exhaustive : ∀ x : R, ∃ d : ℕ, x ∈ filt d)
    (finite_dim : ∀ d : ℕ, Module.Finite k (filt d)) (one_mem : (1 : R) ∈ filt 0)
    (mul_mem : ∀ {a b : ℕ} {x y : R}, x ∈ filt a → y ∈ filt b → x * y ∈ filt (a + b))
    (F : CartierFrame R p 1) (M : ℕ)
    (hM : ∀ (i : Fin F.n) (d : ℕ) (x : R), x ∈ filt d → F.ops i x ∈ filt (d / p + M)) :
    FrobeniusGauge k R p := by
  choose degB hdegB using fun j : Fin F.n ↦ exhaustive (F.basis j)
  let B₀ : ℕ := Finset.univ.sup degB
  have hB₀ : ∀ j : Fin F.n, F.basis j ∈ filt B₀ := fun j ↦
    mono (Finset.le_sup (f := degB) (Finset.mem_univ j)) (hdegB j)
  refine
    { filt := filt
      mono := mono
      exhaustive := exhaustive
      finite_dim := finite_dim
      one_mem := one_mem
      mul_mem := mul_mem
      bound := B₀ + M + 1
      frobeniusRoot_one_generated := fun d S hS ↦ ?_ }
  refine ⟨{y : R | ∃ s ∈ S, ∃ i j : Fin F.n, F.ops i (F.basis j * s) = y}, ?_,
    F.frobeniusRoot_eq_span_mulRight S⟩
  rintro _ ⟨s, hs, i, j, rfl⟩
  have hmul : F.basis j * s ∈ filt (d + B₀) := by
    rw [add_comm d B₀]
    exact mul_mem (hB₀ j) (hS hs)
  have hop := hM i (d + B₀) (F.basis j * s) hmul
  have hle : (d + B₀) / p + M ≤ d / p + (B₀ + M + 1) := by
    have := div_add_le_div_add_add_one d B₀ p
    omega
  exact mono hle hop

end Construction

section BoundsAndDiscreteness

open scoped Pointwise

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {p : ℕ}

private def gaugeStep (p C d : ℕ) : ℕ := d / p + C

private lemma pow_mul_gaugeStep_iterate_le {p : ℕ} (hp : 2 ≤ p) (C d : ℕ) :
    ∀ e : ℕ, p ^ e * ((gaugeStep p C)^[e] d) ≤ d + 2 * C * (p ^ e - 1)
  | 0 => by simp
  | e + 1 => by
    have ih := pow_mul_gaugeStep_iterate_le hp C d e
    rw [Function.iterate_succ_apply', gaugeStep, pow_succ, mul_add]
    have hdiv : p ^ e * p * ((gaugeStep p C)^[e] d / p) ≤ p ^ e * ((gaugeStep p C)^[e] d) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left (p ^ e) (Nat.mul_div_le _ p)
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
    have hpe1_pos : 1 ≤ p ^ e * p := Nat.mul_pos hpe_pos (by omega)
    have hbound : 2 * C * (p ^ e - 1) + p ^ e * p * C ≤ 2 * C * (p ^ e * p - 1) := by
      have hp2 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
      have hnonneg : (0 : ℤ) ≤ (C : ℤ) * (p : ℤ) ^ e * ((p : ℤ) - 2) := by positivity
      zify [hpe_pos, hpe1_pos]
      linarith
    omega

private lemma gaugeStep_iterate_le {p : ℕ} (hp : 2 ≤ p) (C d e : ℕ) :
    (gaugeStep p C)^[e] d ≤ d / p ^ e + 2 * C := by
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by omega)
  have hmain := pow_mul_gaugeStep_iterate_le hp C d e
  have hlt : p ^ e * ((gaugeStep p C)^[e] d) < p ^ e * (d / p ^ e + 2 * C + 1) := by
    have hd_lt : d < p ^ e * (d / p ^ e + 1) := by
      have := Nat.lt_div_mul_add (a := d) (b := p ^ e) hpe_pos
      linarith
    have hsub : 2 * C * (p ^ e - 1) ≤ 2 * C * p ^ e :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    linarith
  have hlt' : (gaugeStep p C)^[e] d < d / p ^ e + 2 * C + 1 :=
    (Nat.mul_lt_mul_left hpe_pos).mp hlt
  omega

private lemma frobeniusRoot_generated_iterate [IsNoetherianRing R] [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (G : FrobeniusGauge k R p) :
    ∀ (e d : ℕ) (S : Set R), S ⊆ (G.filt d : Set R) →
      ∃ T : Set R, T ⊆ (G.filt ((gaugeStep p G.bound)^[e] d) : Set R) ∧
        (Ideal.span S).frobeniusRoot p e = Ideal.span T
  | 0, d, S, hS => ⟨S, hS, Ideal.frobeniusRoot_zero p (Ideal.span S)⟩
  | e + 1, d, S, hS => by
    obtain ⟨T₁, hT₁_sub, hT₁_eq⟩ :=
      frobeniusRoot_generated_iterate hflat hfin G e d S hS
    obtain ⟨T₂, hT₂_sub, hT₂_eq⟩ :=
      G.frobeniusRoot_one_generated ((gaugeStep p G.bound)^[e] d) T₁ hT₁_sub
    refine ⟨T₂, ?_, ?_⟩
    · rwa [Function.iterate_succ_apply']
    · rw [← Ideal.frobeniusRoot_frobeniusRoot p hflat hfin e 1, hT₁_eq, hT₂_eq]

/-- **Geometric-series iteration bound for Frobenius gauges**: if `S ⊆ G.filt d`, then for every
`e : ℕ`, `(Ideal.span S).frobeniusRoot p e` is generated by elements of
`G.filt (d / p ^ e + 2 * G.bound)`. -/
theorem frobeniusRoot_generated [IsNoetherianRing R] [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (G : FrobeniusGauge k R p) (e d : ℕ) (S : Set R) (hS : S ⊆ (G.filt d : Set R)) :
    ∃ T : Set R, T ⊆ (G.filt (d / p ^ e + 2 * G.bound) : Set R) ∧
      (Ideal.span S).frobeniusRoot p e = Ideal.span T := by
  obtain ⟨T, hT_sub, hT_eq⟩ := frobeniusRoot_generated_iterate hflat hfin G e d S hS
  refine ⟨T, hT_sub.trans ?_, hT_eq⟩
  exact G.mono (gaugeStep_iterate_le (Fact.out : p.Prime).two_le G.bound d e)

private lemma pow_span_generated (G : FrobeniusGauge k R p) {D : ℕ} {S : Set R}
    (hS : S ⊆ (G.filt D : Set R)) :
    ∀ m : ℕ, ∃ U : Set R, U ⊆ (G.filt (m * D) : Set R) ∧ (Ideal.span S) ^ m = Ideal.span U
  | 0 => by
    refine ⟨{1}, Set.singleton_subset_iff.mpr (by simpa using G.one_mem), ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.span_singleton_one]
  | m + 1 => by
    obtain ⟨U, hU_sub, hU_eq⟩ := pow_span_generated G hS m
    refine ⟨U * S, ?_, ?_⟩
    · rintro _ ⟨u, hu, s, hs, rfl⟩
      have hmul : u * s ∈ G.filt (m * D + D) := G.mul_mem (hU_sub hu) (hS hs)
      rwa [← Nat.succ_mul] at hmul
    · rw [pow_succ, hU_eq, Ideal.span_mul_span]

/-- **Uniform test-ideal generation bound**: for any ideal `I : Ideal R` and any upper threshold
`B : ℝ`, there exists `K : ℕ` such that for every `c ≤ B`, `I.testIdeal p c` is generated by its
intersection with `G.filt K`. -/
theorem testIdeal_generated_uniform [IsNoetherianRing R] [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (G : FrobeniusGauge k R p) (I : Ideal R) (B : ℝ) :
    ∃ K : ℕ, ∀ c : ℝ, c ≤ B →
      I.testIdeal p c = Ideal.span ((I.testIdeal p c : Set R) ∩ (G.filt K : Set R)) := by
  obtain ⟨S, hS_eq⟩ := IsNoetherian.noetherian I
  choose degS hdegS using fun s : S ↦ G.exhaustive s.1
  let D : ℕ := Finset.univ.sup degS
  have hS_sub : (S : Set R) ⊆ (G.filt D : Set R) := fun s hs ↦
    G.mono (Finset.le_sup (f := degS) (Finset.mem_univ (⟨s, hs⟩ : S))) (hdegS ⟨s, hs⟩)
  let K : ℕ := ⌈max B 0⌉₊ * D + 2 * G.bound
  refine ⟨K, fun c hcB ↦ ?_⟩
  rcases le_or_gt c 0 with hc0 | hc_pos
  · rw [I.testIdeal_of_nonpos (Fact.out : p.Prime).ne_zero hc0]
    refine le_antisymm ?_ le_top
    rw [top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨Submodule.mem_top, G.mono (Nat.zero_le K) G.one_mem⟩
  · obtain ⟨e₀, he₀⟩ := Ideal.exists_forall_ge_testIdeal_eq p hflat hfin I c
    have hEq := he₀ e₀ le_rfl
    let m : ℕ := ⌈c * (p : ℝ) ^ (e₀ : ℕ)⌉₊
    obtain ⟨U, hU_sub, hU_eq⟩ := pow_span_generated G hS_sub m
    obtain ⟨T, hT_sub, hT_eq⟩ := G.frobeniusRoot_generated hflat hfin (e₀ : ℕ) (m * D) U hU_sub
    have htest_eq : I.testIdeal p c = Ideal.span T := by
      rw [hEq, ← hS_eq, hU_eq, hT_eq]
    have hm_le : m ≤ ⌈max B 0⌉₊ * p ^ (e₀ : ℕ) := by
      refine Nat.ceil_le.mpr ?_
      push_cast
      have hc_le : c ≤ (⌈max B 0⌉₊ : ℝ) := (hcB.trans (le_max_left B 0)).trans (Nat.le_ceil _)
      exact mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hdeg_le : m * D / p ^ (e₀ : ℕ) + 2 * G.bound ≤ K := by
      have hpe_pos : 0 < p ^ (e₀ : ℕ) := Nat.pow_pos (Fact.out : p.Prime).pos
      have hdiv_le : m * D / p ^ (e₀ : ℕ) ≤ ⌈max B 0⌉₊ * D := by
        refine (Nat.div_le_iff_le_mul_add_pred hpe_pos).mpr ?_
        have hmul : m * D ≤ ⌈max B 0⌉₊ * p ^ (e₀ : ℕ) * D := Nat.mul_le_mul_right D hm_le
        have hring : p ^ (e₀ : ℕ) * (⌈max B 0⌉₊ * D) = ⌈max B 0⌉₊ * p ^ (e₀ : ℕ) * D := by ring
        omega
      dsimp only [K]
      omega
    have hT_filt : T ⊆ (G.filt K : Set R) := hT_sub.trans (G.mono hdeg_le)
    have hT_inter : T ⊆ (I.testIdeal p c : Set R) ∩ (G.filt K : Set R) :=
      Set.subset_inter (htest_eq ▸ Ideal.subset_span) hT_filt
    refine le_antisymm ?_ (Ideal.span_le.mpr Set.inter_subset_left)
    exact htest_eq.le.trans (Ideal.span_mono hT_inter)

/-- **Finite-dimensional cardinality bound for $F$-jumping numbers**: if every `I.testIdeal p c`
with `c ≤ B` is generated inside `G.filt K`, then `I.fJumpingNumbers p ∩ Set.Iic B` is finite and
its cardinality is at most `Module.finrank k (G.filt K)`. -/
theorem ncard_fJumpingNumbers_le
    (G : FrobeniusGauge k R p) (I : Ideal R) (B : ℝ) (K : ℕ)
    (hK : ∀ c : ℝ, c ≤ B →
      I.testIdeal p c = Ideal.span ((I.testIdeal p c : Set R) ∩ (G.filt K : Set R))) :
    (I.fJumpingNumbers p ∩ Set.Iic B).Finite ∧
      (I.fJumpingNumbers p ∩ Set.Iic B).ncard ≤ Module.finrank k (G.filt K) := by
  let _ : Module.Finite k (G.filt K) := G.finite_dim K
  let V : ℝ → Submodule k (G.filt K) :=
    fun c ↦ ((I.testIdeal p c).restrictScalars k).comap (G.filt K).subtype
  have hV_anti : Antitone V := fun c₁ c₂ hle _ hx ↦ I.testIdeal_anti p hle hx
  have hV_inj : ∀ {c₁ c₂ : ℝ}, c₁ ≤ B → c₂ ≤ B → V c₁ = V c₂ →
      I.testIdeal p c₁ = I.testIdeal p c₂ := fun {c₁ c₂} hc₁ hc₂ hEq ↦ by
    rw [hK c₁ hc₁, hK c₂ hc₂]
    congr 1
    ext x
    constructor
    · rintro ⟨hx₁, hxK⟩
      have hxV : (⟨x, hxK⟩ : G.filt K) ∈ V c₁ := hx₁
      rw [hEq] at hxV
      exact ⟨hxV, hxK⟩
    · rintro ⟨hx₂, hxK⟩
      have hxV : (⟨x, hxK⟩ : G.filt K) ∈ V c₂ := hx₂
      rw [← hEq] at hxV
      exact ⟨hxV, hxK⟩
  have hV_lt : ∀ {c₁ c₂ : ℝ}, c₁ ≤ B → c₂ ≤ B → 0 ≤ c₁ → c₁ < c₂ →
      c₂ ∈ I.fJumpingNumbers p → V c₂ < V c₁ := fun {c₁ c₂} hc₁ hc₂ hc₁_nonneg hlt hc₂_mem ↦
    lt_of_le_of_ne (hV_anti hlt.le) fun hEq ↦
      hc₂_mem.2 c₁ hc₁_nonneg hlt (hV_inj hc₁ hc₂ hEq.symm)
  have hrank_lt : ∀ x : ↑(I.fJumpingNumbers p ∩ Set.Iic B),
      Module.finrank k (V x.1) < Module.finrank k (G.filt K) := fun x ↦ by
    have hx0 : (0 : ℝ) ≤ B := le_trans x.2.1.1.le x.2.2
    have hlt_sub : V x.1 < V 0 := hV_lt hx0 x.2.2 le_rfl x.2.1.1 x.2.1
    have hlt_top : V x.1 < ⊤ := lt_of_lt_of_le hlt_sub le_top
    simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt_top
  let φ : ↑(I.fJumpingNumbers p ∩ Set.Iic B) → Fin (Module.finrank k (G.filt K)) :=
    fun x ↦ ⟨Module.finrank k (V x.1), hrank_lt x⟩
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    apply Subtype.ext
    by_contra hne
    have hval : Module.finrank k (V x.1) = Module.finrank k (V y.1) := congrArg Fin.val hxy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_r := Submodule.finrank_lt_finrank_of_lt
        (hV_lt x.2.2 y.2.2 x.2.1.1.le hlt y.2.1)
      omega
    · have hlt_r := Submodule.finrank_lt_finrank_of_lt
        (hV_lt y.2.2 x.2.2 y.2.1.1.le hgt x.2.1)
      omega
  have _ : Finite ↑(I.fJumpingNumbers p ∩ Set.Iic B) := Finite.of_injective φ hφ_inj
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_le_card_of_injective φ hφ_inj

/-- **Gauge-bounded discreteness of $F$-jumping numbers**: over a Noetherian `k`-algebra `R` with
flat and finite Frobenius admitting a `FrobeniusGauge k R p`, the $F$-jumping numbers of every
ideal `I : Ideal R` are locally finite. -/
theorem fJumpingNumbers_locallyFinite [IsNoetherianRing R] [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (G : FrobeniusGauge k R p) (I : Ideal R) (B : ℝ) :
    (I.fJumpingNumbers p ∩ Set.Iic B).Finite := by
  obtain ⟨K, hK⟩ := G.testIdeal_generated_uniform hflat hfin I B
  exact (G.ncard_fJumpingNumbers_le I B K hK).1

/-- **Gauge-bounded rationality of $F$-jumping numbers**: over a Noetherian `k`-algebra `R` with
flat and finite Frobenius admitting a `FrobeniusGauge k R p`, every $F$-jumping number of every
ideal `I : Ideal R` is a positive rational number. -/
theorem fJumpingNumbers_rat [IsNoetherianRing R] [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (G : FrobeniusGauge k R p) (I : Ideal R) :
    ∀ c ∈ I.fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c :=
  Ideal.fJumpingNumbers_rat_of_locallyFinite p hflat hfin I
    (G.fJumpingNumbers_locallyFinite hflat hfin I)

end BoundsAndDiscreteness

end FrobeniusGauge

end Ring

/-! ### 3. Polynomial rings over `F`-finite fields, finite-type algebras, and localizations -/

namespace MvPolynomial

open _root_.MvPolynomial

section DegreeFiltration

variable (k σ : Type*) [Field k]

/-- The `k`-subspace of multivariate polynomials of total degree at most `d`. -/
def degreeFilt (d : ℕ) : Submodule k (MvPolynomial σ k) where
  carrier := {f : MvPolynomial σ k | f.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (MvPolynomial.totalDegree_add f g).trans (max_le hf hg)
  smul_mem' a f hf := (MvPolynomial.totalDegree_smul_le a f).trans hf

/-- Membership characterization for `MvPolynomial.degreeFilt`. -/
@[simp, grind =]
theorem mem_degreeFilt_iff (d : ℕ) (f : MvPolynomial σ k) :
    f ∈ degreeFilt k σ d ↔ f.totalDegree ≤ d := Iff.rfl

/-- `MvPolynomial.degreeFilt` is monotone in the degree bound `d`. -/
theorem degreeFilt_mono : Monotone (degreeFilt k σ) := fun _ _ hab _ hf ↦
  hf.trans hab

/-- `MvPolynomial.degreeFilt` is exhaustive. -/
theorem degreeFilt_exhaustive (f : MvPolynomial σ k) : ∃ d : ℕ, f ∈ degreeFilt k σ d :=
  ⟨f.totalDegree, (mem_degreeFilt_iff k σ f.totalDegree f).mpr le_rfl⟩

/-- `1` lies in `MvPolynomial.degreeFilt k σ 0`. -/
theorem one_mem_degreeFilt : (1 : MvPolynomial σ k) ∈ degreeFilt k σ 0 := by
  simp [mem_degreeFilt_iff]

/-- `MvPolynomial.degreeFilt` is submultiplicative. -/
theorem mul_mem_degreeFilt {a b : ℕ} {f g : MvPolynomial σ k}
    (hf : f ∈ degreeFilt k σ a) (hg : g ∈ degreeFilt k σ b) :
    f * g ∈ degreeFilt k σ (a + b) :=
  (MvPolynomial.totalDegree_mul f g).trans (Nat.add_le_add hf hg)

/-- When the variable type `σ` is finite, each piece `MvPolynomial.degreeFilt k σ d` is
finite-dimensional over `k`. -/
theorem finite_degreeFilt [Finite σ] (d : ℕ) : Module.Finite k (degreeFilt k σ d) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let emb : (σ → Fin (d + 1)) → (σ →₀ ℕ) :=
    fun v ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (v i).val
  let S : Finset (MvPolynomial σ k) :=
    (Finset.univ.image emb).filter (fun s ↦ s.sum (fun _ e ↦ e) ≤ d) |>.image
      (fun s ↦ MvPolynomial.monomial s (1 : k))
  have hspan : degreeFilt k σ d = Submodule.span k (S : Set (MvPolynomial σ k)) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · intro f hf
      rw [f.as_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      have hs_deg : s.sum (fun _ e ↦ e) ≤ d :=
        (Finset.le_sup (f := fun u : σ →₀ ℕ ↦ u.sum (fun _ e ↦ e)) hs).trans hf
      have hs_coord : ∀ i : σ, s i < d + 1 := fun i ↦ by
        have hi : s i ≤ s.sum (fun _ e ↦ e) := by
          by_cases hsi : i ∈ s.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hsi
          · rw [Finsupp.notMem_support_iff.mp hsi]
            exact Nat.zero_le _
        omega
      have hs_mem : MvPolynomial.monomial s (1 : k) ∈ S := by
        refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨?_, hs_deg⟩, rfl⟩
        refine Finset.mem_image.mpr ⟨fun i ↦ ⟨s i, hs_coord i⟩, Finset.mem_univ _, ?_⟩
        ext i
        simp [emb]
      have hsmul : MvPolynomial.monomial s (f.coeff s) =
          f.coeff s • MvPolynomial.monomial s (1 : k) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hs_mem)
    · rintro _ hmem
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      exact (MvPolynomial.totalDegree_monomial_le s (1 : k)).trans (Finset.mem_filter.mp hs).2
  rw [Module.Finite.iff_fg, hspan]
  exact ⟨S, rfl⟩

end DegreeFiltration

section FFinitePolynomialFrame

private structure FrobOne (R : Type*) (p : ℕ) where
  val : R

private instance instCommRingFrobOne {R : Type*} [CommRing R] (p : ℕ) :
    CommRing (FrobOne R p) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := congrArg FrobOne.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg FrobOne.mk (zero_add _)
  add_zero _ := congrArg FrobOne.mk (add_zero _)
  nsmul k x := ⟨k • x.val⟩
  nsmul_zero _ := congrArg FrobOne.mk (zero_smul ℕ _)
  nsmul_succ k _ := congrArg FrobOne.mk (succ_nsmul _ k)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg _ _ := congrArg FrobOne.mk (sub_eq_add_neg _ _)
  zsmul k x := ⟨k • x.val⟩
  zsmul_zero' _ := congrArg FrobOne.mk (zero_smul ℤ _)
  zsmul_succ' k _ := congrArg FrobOne.mk (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := congrArg FrobOne.mk (SubNegMonoid.zsmul_neg' k _)
  neg_add_cancel _ := congrArg FrobOne.mk (neg_add_cancel _)
  add_comm _ _ := congrArg FrobOne.mk (add_comm _ _)
  mul x y := ⟨x.val * y.val⟩
  left_distrib _ _ _ := congrArg FrobOne.mk (mul_add _ _ _)
  right_distrib _ _ _ := congrArg FrobOne.mk (add_mul _ _ _)
  zero_mul _ := congrArg FrobOne.mk (zero_mul _)
  mul_zero _ := congrArg FrobOne.mk (mul_zero _)
  mul_assoc _ _ _ := congrArg FrobOne.mk (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := congrArg FrobOne.mk (one_mul _)
  mul_one _ := congrArg FrobOne.mk (mul_one _)
  natCast n := ⟨n⟩
  natCast_zero := congrArg FrobOne.mk Nat.cast_zero
  natCast_succ n := congrArg FrobOne.mk (Nat.cast_succ n)
  intCast n := ⟨n⟩
  intCast_ofNat n := congrArg FrobOne.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg FrobOne.mk (Int.cast_negSucc n)
  npow k x := ⟨x.val ^ k⟩
  npow_zero _ := congrArg FrobOne.mk (pow_zero _)
  npow_succ k _ := congrArg FrobOne.mk (pow_succ _ k)
  mul_comm _ _ := congrArg FrobOne.mk (mul_comm _ _)

private def FrobOne.ringEquiv {R : Type*} [CommRing R] (p : ℕ) : FrobOne R p ≃+* R where
  toFun := FrobOne.val
  invFun := FrobOne.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance instAlgebraFrobOne {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] :
    Algebra R (FrobOne R p) :=
  ((FrobOne.ringEquiv (R := R) p).symm.toRingHom.comp (frobenius R p)).toAlgebra

private structure FieldFrobFrame (k : Type*) [Field k] (p : ℕ) where
  m : ℕ
  α : Fin m → k
  coord : Fin m → Ring.CartierOperator k p 1
  sum_pow_mul : ∀ a : k, ∑ j : Fin m, (coord j a) ^ p * α j = a
  ortho : ∀ j j' : Fin m, coord j (α j') = if j = j' then 1 else 0

private noncomputable def fieldFrobFrame {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) : FieldFrobFrame k p := by
  have _ : ExpChar k p := .prime Fact.out
  have hfin_alg : (algebraMap k (FrobOne k p)).Finite :=
    RingHom.Finite.comp
      (RingHom.Finite.of_surjective _ (FrobOne.ringEquiv (R := k) p).symm.surjective) hk
  have _ : Module.Finite k (FrobOne k p) := RingHom.finite_algebraMap.mp hfin_alg
  let b := Module.finBasis k (FrobOne k p)
  let m := Module.finrank k (FrobOne k p)
  refine
    { m := m
      α := fun j ↦ (b j).val
      coord := fun j ↦
        { toFun := fun a ↦ b.repr ⟨a⟩ j
          map_zero' := by
            change b.repr (0 : FrobOne k p) j = 0
            rw [map_zero, Finsupp.zero_apply]
          map_add' := fun x y ↦ by
            change b.repr (⟨x⟩ + ⟨y⟩) j = _
            rw [map_add, Finsupp.add_apply]
          map_pow_mul' := fun r x ↦ by
            rw [pow_one]
            change b.repr (r • ⟨x⟩) j = r * b.repr ⟨x⟩ j
            rw [b.repr.map_smul, Finsupp.smul_apply, smul_eq_mul] }
      sum_pow_mul := fun a ↦ by
        have hsum := congrArg FrobOne.val (b.sum_repr ⟨a⟩)
        have hval : ∀ t : Finset (Fin m), (∑ j ∈ t, (b.repr ⟨a⟩ j) • b j).val =
            ∑ j ∈ t, (b.repr ⟨a⟩ j) ^ p * (b j).val := fun t ↦ by
          classical
          induction t using Finset.induction_on with
          | empty => rfl
          | insert j t hjt ih =>
            rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
            exact congrArg ((b.repr ⟨a⟩ j) ^ p * (b j).val + ·) ih
        exact (hval Finset.univ).symm.trans hsum
      ortho := fun j j' ↦ by
        change b.repr (b j') j = if j = j' then 1 else 0
        rw [b.repr_self, Finsupp.single_apply]
        simp [eq_comm] }

private noncomputable def liftCoordOp {k σ : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (op : Ring.CartierOperator k p 1)
    (γ : σ →₀ Fin p) : Ring.CartierOperator (MvPolynomial σ k) p 1 := by
  classical
  have _ : ExpChar (MvPolynomial σ k) p := .prime Fact.out
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let f (g : MvPolynomial σ k) : MvPolynomial σ k :=
    g.coeff.sum fun d a ↦
      if ∀ i : σ, d i % p = (γ i).val then
        MvPolynomial.monomial (d.mapRange (· / p) (Nat.zero_div p)) (op a)
      else 0
  have hf_zero : f 0 = 0 := by
    dsimp only [f]
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
  have hf_add : ∀ g₁ g₂ : MvPolynomial σ k, f (g₁ + g₂) = f g₁ + f g₂ := fun g₁ g₂ ↦ by
    dsimp only [f]
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun d ↦ by split_ifs <;> simp) (fun d a₁ a₂ ↦ ?_)
    split_ifs
    · rw [op.map_add, map_add]
    · simp
  have hf_mon : ∀ (d : σ →₀ ℕ) (a : k),
      f (MvPolynomial.monomial d a) =
        if ∀ i : σ, d i % p = (γ i).val then
          MvPolynomial.monomial (d.mapRange (· / p) (Nat.zero_div p)) (op a)
        else 0 := fun d a ↦ by
    dsimp only [f]
    have hcoeff : (MvPolynomial.monomial d a).coeff = Finsupp.single d a :=
      AddMonoidAlgebra.coeff_single d a
    rw [hcoeff]
    exact Finsupp.sum_single_index (by split_ifs <;> simp)
  exact
    { toFun := f
      map_zero' := hf_zero
      map_add' := hf_add
      map_pow_mul' := fun h g ↦ by
        rw [pow_one]
        induction h using MvPolynomial.induction_on' with
        | monomial u c =>
          induction g using MvPolynomial.induction_on' with
          | monomial d a =>
            rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, hf_mon, hf_mon]
            have hcond : (∀ i : σ, (p • u + d) i % p = (γ i).val) ↔
                ∀ i : σ, d i % p = (γ i).val := by
              refine forall_congr' fun i ↦ ?_
              simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul]
              rw [Nat.mul_add_mod]
            by_cases hγ : ∀ i : σ, d i % p = (γ i).val
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hγ) h,
                ite_eq_left_iff.mpr fun h ↦ absurd hγ h, MvPolynomial.monomial_mul_monomial]
              have hpow_c : op (c ^ p * a) = c * op a := by
                simpa only [pow_one] using op.map_pow_mul c a
              rw [hpow_c]
              refine congrArg (fun s ↦ MvPolynomial.monomial s (c * op a)) ?_
              ext i
              simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, Finsupp.mapRange_apply]
              exact Nat.mul_add_div hp_pos (u i) (d i)
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hcond.mp h) hγ,
                ite_eq_right_iff.mpr fun h ↦ absurd h hγ, mul_zero]
          | add g₁ g₂ ih₁ ih₂ =>
            rw [mul_add, hf_add, ih₁, ih₂, hf_add, mul_add]
        | add h₁ h₂ ih₁ ih₂ =>
          rw [add_pow_char, add_mul, hf_add, ih₁, ih₂, add_mul] }

private lemma liftCoordOp_monomial_of_mod_eq {k σ : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (op : Ring.CartierOperator k p 1)
    (γ : σ →₀ Fin p) {d : σ →₀ ℕ} (a : k) (hγ : ∀ i : σ, d i % p = (γ i).val) :
    liftCoordOp p op γ (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (d.mapRange (· / p) (Nat.zero_div p)) (op a) := by
  classical
  change (MvPolynomial.monomial d a).coeff.sum
      (fun m b ↦ if ∀ i : σ, m i % p = (γ i).val then
        MvPolynomial.monomial (m.mapRange (· / p) (Nat.zero_div p)) (op b) else 0) = _
  have hcoeff : (MvPolynomial.monomial d a).coeff = Finsupp.single d a :=
    AddMonoidAlgebra.coeff_single d a
  rw [hcoeff, Finsupp.sum_single_index (by split_ifs; simp)]
  split_ifs
  rfl

private lemma liftCoordOp_monomial_of_not_mod_eq {k σ : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (op : Ring.CartierOperator k p 1)
    (γ : σ →₀ Fin p) {d : σ →₀ ℕ} (a : k) (hγ : ¬ ∀ i : σ, d i % p = (γ i).val) :
    liftCoordOp p op γ (MvPolynomial.monomial d a) = 0 := by
  classical
  change (MvPolynomial.monomial d a).coeff.sum
      (fun m b ↦ if ∀ i : σ, m i % p = (γ i).val then
        MvPolynomial.monomial (m.mapRange (· / p) (Nat.zero_div p)) (op b) else 0) = 0
  have hcoeff : (MvPolynomial.monomial d a).coeff = Finsupp.single d a :=
    AddMonoidAlgebra.coeff_single d a
  rw [hcoeff, Finsupp.sum_single_index (by split_ifs; simp)]
  split_ifs
  rfl

private lemma coeff_liftCoordOp {k σ : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (op : Ring.CartierOperator k p 1)
    (γ : σ →₀ Fin p) (f : MvPolynomial σ k) (u : σ →₀ ℕ) :
    (liftCoordOp p op γ f).coeff u =
      op (f.coeff (p • u + γ.mapRange Fin.val (Fin.val_zero p))) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    by_cases hγ : ∀ i : σ, d i % p = (γ i).val
    · rw [liftCoordOp_monomial_of_mod_eq p op γ a hγ, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      have hiff : d.mapRange (· / p) (Nat.zero_div p) = u ↔
          d = p • u + γ.mapRange Fin.val (Fin.val_zero p) := by
        constructor
        · intro heq
          ext i
          have hi : d i / p = u i := by
            simpa only [Finsupp.mapRange_apply] using congrArg (fun v : σ →₀ ℕ ↦ v i) heq
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finsupp.mapRange_apply]
          rw [← hi, ← hγ i, Nat.div_add_mod]
        · intro heq
          ext i
          have hi : d i = p * u i + (γ i).val := by
            simpa only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Finsupp.mapRange_apply] using congrArg (fun v : σ →₀ ℕ ↦ v i) heq
          simp only [Finsupp.mapRange_apply, hi]
          rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (γ i).isLt, add_zero]
      by_cases hu : d.mapRange (· / p) (Nat.zero_div p) = u
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hu) h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu,
          ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hu, op.map_zero]
    · rw [liftCoordOp_monomial_of_not_mod_eq p op γ a hγ]
      have hne : d ≠ p • u + γ.mapRange Fin.val (Fin.val_zero p) := by
        intro heq
        apply hγ
        intro i
        have hi : d i = p * u i + (γ i).val := by
          simpa only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Finsupp.mapRange_apply] using congrArg (fun v : σ →₀ ℕ ↦ v i) heq
        rw [hi, Nat.mul_add_mod, Nat.mod_eq_of_lt (γ i).isLt]
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hne, op.map_zero]
      change (0 : MvPolynomial σ k).coeff u = 0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [(liftCoordOp p op γ).map_add]
    change (liftCoordOp p op γ f₁ + liftCoordOp p op γ f₂).coeff u =
      op ((f₁ + f₂).coeff (p • u + γ.mapRange Fin.val (Fin.val_zero p)))
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, op.map_add, ih₁, ih₂]

private lemma totalDegree_liftCoordOp_le {k σ : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [Finite σ] (op : Ring.CartierOperator k p 1)
    (γ : σ →₀ Fin p) (f : MvPolynomial σ k) :
    (liftCoordOp p op γ f).totalDegree ≤ f.totalDegree / p := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun u hu ↦ ?_
  have hcoeff_ne : (liftCoordOp p op γ f).coeff u ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hu
  rw [coeff_liftCoordOp] at hcoeff_ne
  have hf_ne : f.coeff (p • u + γ.mapRange Fin.val (Fin.val_zero p)) ≠ 0 := fun h0 ↦
    hcoeff_ne (by rw [h0, op.map_zero])
  have hmem : p • u + γ.mapRange Fin.val (Fin.val_zero p) ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr hf_ne
  have hdeg_le : (p • u + γ.mapRange Fin.val (Fin.val_zero p)).sum (fun _ e ↦ e) ≤
      f.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum (fun _ e ↦ e)) hmem
  have hsum_ge : p * u.sum (fun _ e ↦ e) ≤
      (p • u + γ.mapRange Fin.val (Fin.val_zero p)).sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.le_add_right _ _
  exact (Nat.le_div_iff_mul_le hp_pos).mpr ((mul_comm _ p ▸ hsum_ge).trans hdeg_le)

private structure PolyFrobData (k σ : Type*) [Field k] (p : ℕ) where
  frame : Ring.CartierFrame (MvPolynomial σ k) p 1
  ortho : ∀ i j : Fin frame.n, frame.ops i (frame.basis j) = if i = j then 1 else 0
  deg_le : ∀ (i : Fin frame.n) (f : MvPolynomial σ k),
    (frame.ops i f).totalDegree ≤ f.totalDegree / p

private noncomputable def polyFrobData {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) [Finite σ] : PolyFrobData k σ p := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have _ : ExpChar (MvPolynomial σ k) p := .prime Fact.out
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let Fk := fieldFrobFrame p hk
  let Idx := Fin Fk.m × (σ →₀ Fin p)
  let eqv := Fintype.equivFin Idx
  let bIdx : Idx → MvPolynomial σ k :=
    fun idx ↦ MvPolynomial.monomial (idx.2.mapRange Fin.val (Fin.val_zero p)) (Fk.α idx.1)
  let opIdx : Idx → Ring.CartierOperator (MvPolynomial σ k) p 1 :=
    fun idx ↦ liftCoordOp p (Fk.coord idx.1) idx.2
  have hortho_idx : ∀ idx₁ idx₂ : Idx, opIdx idx₁ (bIdx idx₂) = if idx₁ = idx₂ then 1 else 0 := by
    rintro ⟨j₁, γ₁⟩ ⟨j₂, γ₂⟩
    dsimp only [opIdx, bIdx]
    have hmod : (∀ i : σ, (γ₂.mapRange Fin.val (Fin.val_zero p)) i % p = (γ₁ i).val) ↔
        γ₂ = γ₁ := by
      constructor
      · intro h
        ext i
        have hi := h i
        simp only [Finsupp.mapRange_apply, Nat.mod_eq_of_lt (γ₂ i).isLt] at hi
        exact hi
      · rintro rfl i
        simp only [Finsupp.mapRange_apply, Nat.mod_eq_of_lt (γ₂ i).isLt]
    have hdiv0 : (γ₂.mapRange Fin.val (Fin.val_zero p)).mapRange (· / p) (Nat.zero_div p) = 0 := by
      ext i
      simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Nat.div_eq_of_lt (γ₂ i).isLt
    by_cases hγ : γ₂ = γ₁
    · subst hγ
      rw [liftCoordOp_monomial_of_mod_eq p _ _ _ (hmod.mpr rfl), hdiv0, Fk.ortho]
      by_cases hj : j₁ = j₂
      · subst hj; simp
      · have hne : (j₁, γ₂) ≠ (j₂, γ₂) := fun h ↦ hj (Prod.mk.inj h).1
        simp [hj, hne]
    · rw [liftCoordOp_monomial_of_not_mod_eq p _ _ _ (fun h ↦ hγ (hmod.mp h))]
      have hne : (j₁, γ₁) ≠ (j₂, γ₂) := fun h ↦ hγ (Prod.mk.inj h).2.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hsum_idx : ∀ f : MvPolynomial σ k,
      ∑ idx : Idx, (opIdx idx f) ^ p ^ 1 * bIdx idx = f := fun f ↦ by
    induction f using MvPolynomial.induction_on' with
    | monomial d a =>
      let γ₀ : σ →₀ Fin p := Finsupp.equivFunOnFinite.symm fun i ↦ ⟨d i % p, Nat.mod_lt _ hp_pos⟩
      let u : σ →₀ ℕ := d.mapRange (· / p) (Nat.zero_div p)
      have hd_eq : p • u + γ₀.mapRange Fin.val (Fin.val_zero p) = d := by
        ext i
        simp only [u, γ₀, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Finsupp.mapRange_apply, Finsupp.coe_equivFunOnFinite_symm]
        exact Nat.div_add_mod (d i) p
      rw [Fintype.sum_prod_type_right]
      have hgamma (γ : σ →₀ Fin p) :
          (∑ j : Fin Fk.m, (opIdx (j, γ) (MvPolynomial.monomial d a)) ^ p ^ 1 * bIdx (j, γ)) =
            if γ = γ₀ then MvPolynomial.monomial d a else 0 := by
        have hcond : (∀ i : σ, d i % p = (γ i).val) ↔ γ = γ₀ := by
          constructor
          · intro h; ext i; simp [γ₀, h i]
          · rintro rfl i; simp [γ₀]
        by_cases hγ : γ = γ₀
        · subst hγ
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hterm (j : Fin Fk.m) :
              (opIdx (j, γ₀) (MvPolynomial.monomial d a)) ^ p ^ 1 * bIdx (j, γ₀) =
                MvPolynomial.monomial d ((Fk.coord j a) ^ p * Fk.α j) := by
            dsimp only [opIdx, bIdx]
            rw [liftCoordOp_monomial_of_mod_eq p _ _ _ (hcond.mpr rfl),
              pow_one, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, hd_eq]
          simp_rw [hterm]
          rw [← map_sum, Fk.sum_pow_mul a]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hγ]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          dsimp only [opIdx]
          rw [liftCoordOp_monomial_of_not_mod_eq p _ _ _ (fun h ↦ hγ (hcond.mp h)),
            pow_one, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
      simp_rw [hgamma]
      rw [Finset.sum_ite_eq' Finset.univ γ₀]
      simp
    | add f₁ f₂ ih₁ ih₂ =>
      have hstep (idx : Idx) :
          (opIdx idx (f₁ + f₂)) ^ p ^ 1 * bIdx idx =
            (opIdx idx f₁) ^ p ^ 1 * bIdx idx + (opIdx idx f₂) ^ p ^ 1 * bIdx idx := by
        rw [(opIdx idx).map_add, pow_one, add_pow_char, add_mul]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih₁, ih₂]
  let F : Ring.CartierFrame (MvPolynomial σ k) p 1 :=
    { n := Fintype.card Idx
      basis := fun i ↦ bIdx (eqv.symm i)
      ops := fun i ↦ opIdx (eqv.symm i)
      sum_pow_mul := fun f ↦
        (Equiv.sum_comp eqv.symm fun idx : Idx ↦ (opIdx idx f) ^ p ^ 1 * bIdx idx).trans
          (hsum_idx f) }
  refine ⟨F, fun i j ↦ ?_,
    fun i f ↦ totalDegree_liftCoordOp_le p (Fk.coord (eqv.symm i).1) (eqv.symm i).2 f⟩
  change opIdx (eqv.symm i) (bIdx (eqv.symm j)) = if i = j then 1 else 0
  rw [hortho_idx]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : eqv.symm i ≠ eqv.symm j := fun h ↦ hij (eqv.symm.injective h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hij]

private noncomputable def frobOneLinearEquiv {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) [Finite σ] :
    (Fin (polyFrobData (k := k) (σ := σ) p hk).frame.n →₀ MvPolynomial σ k) ≃ₗ[MvPolynomial σ k]
      FrobOne (MvPolynomial σ k) p := by
  classical
  have _ : ExpChar (MvPolynomial σ k) p := .prime Fact.out
  let D := polyFrobData (k := k) (σ := σ) p hk
  let F := D.frame
  let S := MvPolynomial σ k
  let Φ : (Fin F.n →₀ S) →ₗ[S] FrobOne S p :=
    Finsupp.linearCombination S fun i : Fin F.n ↦ (⟨F.basis i⟩ : FrobOne S p)
  let Ψ : FrobOne S p →ₗ[S] (Fin F.n →₀ S) :=
    { toFun := fun x ↦ Finsupp.equivFunOnFinite.symm fun i ↦ F.ops i x.val
      map_add' := fun x y ↦ Finsupp.ext fun i ↦ by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm]
        exact (F.ops i).map_add x.val y.val
      map_smul' := fun r x ↦ Finsupp.ext fun i ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finsupp.coe_equivFunOnFinite_symm]
        change F.ops i (r ^ p * x.val) = r * F.ops i x.val
        simpa only [pow_one] using (F.ops i).map_pow_mul r x.val }
  have hΦΨ : ∀ x : FrobOne S p, Φ (Ψ x) = x := fun ⟨f⟩ ↦ by
    apply congrArg FrobOne.mk
    have hΦ_eval : (Φ (Ψ ⟨f⟩)).val = ∑ i : Fin F.n, (F.ops i f) ^ p ^ 1 * F.basis i := by
      have hlin : Φ (Ψ ⟨f⟩) = ∑ i : Fin F.n, (F.ops i f) • (⟨F.basis i⟩ : FrobOne S p) := by
        dsimp only [Φ]
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype (Ψ ⟨f⟩) (fun i a ↦ a • (⟨F.basis i⟩ : FrobOne S p))
            (fun _ ↦ zero_smul S _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rfl
      rw [hlin]
      have hval : ∀ t : Finset (Fin F.n),
          (∑ i ∈ t, (F.ops i f) • (⟨F.basis i⟩ : FrobOne S p)).val =
            ∑ i ∈ t, (F.ops i f) ^ p ^ 1 * F.basis i := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert i t hit ih =>
          rw [Finset.sum_insert hit, Finset.sum_insert hit]
          have hpow : ((F.ops i f) • (⟨F.basis i⟩ : FrobOne S p)).val =
              (F.ops i f) ^ p ^ 1 * F.basis i := by
            rw [pow_one]; rfl
          exact congrArg (((F.ops i f) • (⟨F.basis i⟩ : FrobOne S p)).val + ·) ih |>.trans
            (by rw [hpow])
      exact hval Finset.univ
    exact hΦ_eval.trans (F.sum_pow_mul f)
  have hΨΦ : ∀ g : Fin F.n →₀ S, Ψ (Φ g) = g := by
    have hcomp : Ψ.comp Φ = LinearMap.id := by
      refine Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring <| Finsupp.ext fun i ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, Φ, Ψ,
        Finsupp.linearCombination_single, one_smul, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.coe_equivFunOnFinite_symm]
      rw [D.ortho i j, Finsupp.single_apply]
      simp [eq_comm]
    exact fun g ↦ LinearMap.congr_fun hcomp g
  exact LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hΦΨ) (LinearMap.ext hΨΦ)

/-- **Flatness of Frobenius on polynomial rings over any `F`-finite field**: if `k` is an
`F`-finite field of prime characteristic `p` and `σ` is finite, then
`(frobenius (MvPolynomial σ k) p).Flat`. -/
theorem flat_frobenius_of_fFinite {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) [Finite σ] :
    (frobenius (MvPolynomial σ k) p).Flat := by
  have _ : ExpChar (MvPolynomial σ k) p := .prime Fact.out
  let e := frobOneLinearEquiv (k := k) (σ := σ) p hk
  have _ : Module.Flat (MvPolynomial σ k) (FrobOne (MvPolynomial σ k) p) :=
    Module.Flat.of_linearEquiv e.symm
  have hflat_alg : (algebraMap (MvPolynomial σ k) (FrobOne (MvPolynomial σ k) p)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hcomp : frobenius (MvPolynomial σ k) p =
      (FrobOne.ringEquiv (R := MvPolynomial σ k) p).toRingHom.comp
        (algebraMap (MvPolynomial σ k) (FrobOne (MvPolynomial σ k) p)) :=
    RingHom.ext fun _ ↦ rfl
  rw [hcomp]
  exact RingHom.Flat.comp hflat_alg
    (RingHom.Flat.of_bijective (FrobOne.ringEquiv (R := MvPolynomial σ k) p).bijective)

/-- **Finiteness of Frobenius on polynomial rings over any `F`-finite field**: if `k` is an
`F`-finite field of prime characteristic `p` and `σ` is finite, then
`(frobenius (MvPolynomial σ k) p).Finite`. -/
theorem finite_frobenius_of_fFinite {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) [Finite σ] :
    (frobenius (MvPolynomial σ k) p).Finite := by
  have _ : ExpChar (MvPolynomial σ k) p := .prime Fact.out
  let e := frobOneLinearEquiv (k := k) (σ := σ) p hk
  have _ : Module.Finite (MvPolynomial σ k) (FrobOne (MvPolynomial σ k) p) :=
    Module.Finite.equiv e
  have hfin_alg : (algebraMap (MvPolynomial σ k) (FrobOne (MvPolynomial σ k) p)).Finite :=
    RingHom.finite_algebraMap.mpr inferInstance
  have hcomp : frobenius (MvPolynomial σ k) p =
      (FrobOne.ringEquiv (R := MvPolynomial σ k) p).toRingHom.comp
        (algebraMap (MvPolynomial σ k) (FrobOne (MvPolynomial σ k) p)) :=
    RingHom.ext fun _ ↦ rfl
  rw [hcomp]
  exact RingHom.Finite.comp
    (RingHom.Finite.of_surjective _ (FrobOne.ringEquiv (R := MvPolynomial σ k) p).surjective)
    hfin_alg

/-- Explicit level-`1` `Ring.CartierFrame` on `MvPolynomial σ k` lifted from a finite `k`-basis
of `F_* k` over any `F`-finite field `k` of prime characteristic `p` with `[Finite σ]`. -/
noncomputable def fFiniteCartierFrame {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) [Finite σ] :
    Ring.CartierFrame (MvPolynomial σ k) p 1 :=
  (polyFrobData (k := k) (σ := σ) p hk).frame

/-- **Degree-contraction bound for the polynomial Cartier frame**: every coordinate operator of
`MvPolynomial.fFiniteCartierFrame` divides total degree by `p`. -/
theorem totalDegree_cartierFrame_le {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) [Finite σ]
    (i : Fin (fFiniteCartierFrame (k := k) (σ := σ) p hk).n) (f : MvPolynomial σ k) :
    ((fFiniteCartierFrame (k := k) (σ := σ) p hk).ops i f).totalDegree ≤ f.totalDegree / p :=
  (polyFrobData (k := k) (σ := σ) p hk).deg_le i f

/-- **Frobenius gauge on polynomial rings over any `F`-finite field**: `MvPolynomial σ k` admits a
`Ring.FrobeniusGauge k (MvPolynomial σ k) p` given by the total-degree filtration. -/
noncomputable def fFiniteFrobeniusGauge {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) [Finite σ] :
    Ring.FrobeniusGauge k (MvPolynomial σ k) p :=
  Ring.FrobeniusGauge.ofCartierFrame (degreeFilt k σ) (degreeFilt_mono k σ)
    (degreeFilt_exhaustive k σ) (finite_degreeFilt k σ) (one_mem_degreeFilt k σ)
    (mul_mem_degreeFilt k σ) (fFiniteCartierFrame (k := k) (σ := σ) p hk) 0 fun i d f hf ↦ by
      rw [mem_degreeFilt_iff, add_zero]
      exact (totalDegree_cartierFrame_le p hk i f).trans (Nat.div_le_div_right hf)

private lemma totalDegree_finset_sum_le {k σ ι : Type*} [CommSemiring k] (t : Finset ι)
    (f : ι → MvPolynomial σ k) (B : ℕ) (hB : ∀ i ∈ t, (f i).totalDegree ≤ B) :
    (∑ i ∈ t, f i).totalDegree ≤ B := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hB a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))

/-- **Degree-contraction bound for every level-`1` Cartier operator on `MvPolynomial σ k`**: over
an `F`-finite field `k` of prime characteristic `p` with `[Finite σ]`, every level-`1` Cartier
operator `ψ` satisfies `(ψ f).totalDegree ≤ f.totalDegree / p + M` for a uniform constant `M`. -/
theorem exists_totalDegree_cartierOperator_le {k σ : Type*} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) [Finite σ]
    (ψ : Ring.CartierOperator (MvPolynomial σ k) p 1) :
    ∃ M : ℕ, ∀ f : MvPolynomial σ k, (ψ f).totalDegree ≤ f.totalDegree / p + M := by
  let D := polyFrobData (k := k) (σ := σ) p hk
  let F := D.frame
  let M : ℕ := Finset.univ.sup fun i : Fin F.n ↦ (ψ (F.basis i)).totalDegree
  refine ⟨M, fun f ↦ ?_⟩
  have hdecomp : ψ f = ∑ i : Fin F.n, F.ops i f * ψ (F.basis i) := by
    conv_lhs => rw [← F.sum_pow_mul f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ψ.map_pow_mul (F.ops i f) (F.basis i)
  rw [hdecomp]
  refine totalDegree_finset_sum_le Finset.univ _ (f.totalDegree / p + M) fun i _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (D.deg_le i f) (Finset.le_sup (f := fun j ↦ (ψ (F.basis j)).totalDegree)
      (Finset.mem_univ i)))

end FFinitePolynomialFrame

end MvPolynomial

namespace Algebra.FiniteType

section FiniteTypeDiscreteness

/-- **Existence of a Frobenius gauge on finite-type regular `F`-finite `k`-algebras**: if `k` is an
`F`-finite field of prime characteristic `p` and `R` is a finite-type `k`-algebra with flat and
finite Frobenius, then `R` admits a `Ring.FrobeniusGauge k R p`. -/
theorem exists_frobeniusGauge (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) {R : Type*} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) :
    Nonempty (Ring.FrobeniusGauge k R p) := by
  classical
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k R›.out
  let n : ℕ := s.card
  let eqv := s.equivFin
  let π : MvPolynomial (Fin n) k →ₐ[k] R := MvPolynomial.aeval fun i ↦ (eqv.symm i).1
  have hπ_surj : Function.Surjective π := by
    rw [← AlgHom.range_eq_top]
    have hrange : AlgHom.range π = Algebra.adjoin k (Set.range fun i : Fin n ↦ (eqv.symm i).1) :=
      MvPolynomial.aeval_range _
    have hset : Set.range (fun i : Fin n ↦ (eqv.symm i).1) = (s : Set R) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact (eqv.symm i).2
      · intro hx; exact ⟨eqv ⟨x, hx⟩, by simp⟩
    rw [hrange, hset, hs]
  have hflat_S : (frobenius (MvPolynomial (Fin n) k) p).Flat :=
    MvPolynomial.flat_frobenius_of_fFinite p hk
  have hfin_S : (frobenius (MvPolynomial (Fin n) k) p).Finite :=
    MvPolynomial.finite_frobenius_of_fFinite p hk
  obtain ⟨F⟩ := Ring.exists_cartierFrame p hflat hfin 1
  have hlift : ∀ i : Fin F.n, ∃ ψ : Ring.CartierOperator (MvPolynomial (Fin n) k) p 1,
      ∀ f : MvPolynomial (Fin n) k, π (ψ f) = F.ops i (π f) := fun i ↦
    Ring.CartierOperator.liftOfSurjective p hflat_S hfin_S π.toRingHom hπ_surj (F.ops i)
  choose ψ hψ using hlift
  have hdeg : ∀ i : Fin F.n, ∃ M : ℕ,
      ∀ f : MvPolynomial (Fin n) k, (ψ i f).totalDegree ≤ f.totalDegree / p + M := fun i ↦
    MvPolynomial.exists_totalDegree_cartierOperator_le p hk (ψ i)
  choose M_op hM_op using hdeg
  let M : ℕ := Finset.univ.sup M_op
  let filtR : ℕ → Submodule k R :=
    fun d ↦ (MvPolynomial.degreeFilt k (Fin n) d).map π.toLinearMap
  have hmono : Monotone filtR := fun _ _ hab ↦
    Submodule.map_mono (MvPolynomial.degreeFilt_mono k (Fin n) hab)
  have hexh : ∀ x : R, ∃ d : ℕ, x ∈ filtR d := fun x ↦ by
    obtain ⟨f, rfl⟩ := hπ_surj x
    exact ⟨f.totalDegree, f, (MvPolynomial.mem_degreeFilt_iff k (Fin n) _ _).mpr le_rfl, rfl⟩
  have hfindim : ∀ d : ℕ, Module.Finite k (filtR d) := fun d ↦ by
    have _ : Module.Finite k (MvPolynomial.degreeFilt k (Fin n) d) :=
      MvPolynomial.finite_degreeFilt k (Fin n) d
    exact Module.Finite.map (MvPolynomial.degreeFilt k (Fin n) d) π.toLinearMap
  have hone : (1 : R) ∈ filtR 0 :=
    ⟨1, MvPolynomial.one_mem_degreeFilt k (Fin n), map_one π⟩
  have hmul : ∀ {a b : ℕ} {x y : R}, x ∈ filtR a → y ∈ filtR b → x * y ∈ filtR (a + b) := by
    rintro a b _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, MvPolynomial.mul_mem_degreeFilt k (Fin n) hf hg, map_mul π f g⟩
  refine ⟨Ring.FrobeniusGauge.ofCartierFrame filtR hmono hexh hfindim hone hmul F M ?_⟩
  rintro i d _ ⟨f, hf, rfl⟩
  refine ⟨ψ i f, ?_, hψ i f⟩
  have hf_deg : f.totalDegree ≤ d := (MvPolynomial.mem_degreeFilt_iff k (Fin n) d f).mp hf
  exact (MvPolynomial.mem_degreeFilt_iff k (Fin n) (d / p + M) (ψ i f)).mpr <|
    (hM_op i f).trans (Nat.add_le_add (Nat.div_le_div_right hf_deg)
      (Finset.le_sup (f := M_op) (Finset.mem_univ i)))

/-- **Discreteness of $F$-jumping numbers for finite-type regular `F`-finite `k`-algebras
(Blickle–Mustață–Smith 2008)**: if `k` is an `F`-finite field of prime characteristic `p` and `R`
is a finite-type `k`-algebra with flat and finite Frobenius, then for every ideal `I : Ideal R` and
every `B : ℝ`, `I.fJumpingNumbers p ∩ Set.Iic B` is finite. -/
theorem fJumpingNumbers_locallyFinite (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) {R : Type*} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) (B : ℝ) :
    (I.fJumpingNumbers p ∩ Set.Iic B).Finite := by
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨G⟩ := exists_frobeniusGauge k p hk hflat hfin
  exact G.fJumpingNumbers_locallyFinite hflat hfin I B

/-- **Rationality of $F$-jumping numbers for finite-type regular `F`-finite `k`-algebras
(Blickle–Mustață–Smith 2008)**: every $F$-jumping number of every ideal `I : Ideal R` is a positive
rational number. -/
theorem fJumpingNumbers_rat (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hk : (frobenius k p).Finite) {R : Type*} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [CharP R p] (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite)
    (I : Ideal R) :
    ∀ c ∈ I.fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c := by
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨G⟩ := exists_frobeniusGauge k p hk hflat hfin
  exact G.fJumpingNumbers_rat hflat hfin I

end FiniteTypeDiscreteness

end Algebra.FiniteType

namespace IsLocalization

section EssentiallyFiniteType

/-- **Discreteness of $F$-jumping numbers for essentially finite-type regular `F`-finite rings
(Blickle–Mustață–Smith 2008, Theorem 1.1)**: for any localization `S` of a finite-type `k`-algebra
`R` with flat and finite Frobenius over an `F`-finite field `k`, the $F$-jumping numbers of every
ideal `J : Ideal S` are locally finite. -/
theorem fJumpingNumbers_locallyFinite_of_finiteType (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) {R : Type*} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (W : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization W S] (J : Ideal S) (B : ℝ) :
    (J.fJumpingNumbers p ∩ Set.Iic B).Finite := by
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hsub : J.fJumpingNumbers p ⊆ (J.under R).fJumpingNumbers p := by
    have hloc := Ideal.fJumpingNumbers_localization_subset p hflat hfin W S (J.under R)
    rwa [IsLocalization.map_under W S J] at hloc
  exact (Algebra.FiniteType.fJumpingNumbers_locallyFinite k p hk hflat hfin
    (J.under R) B).subset (Set.inter_subset_inter_left (Set.Iic B) hsub)

/-- **Rationality of $F$-jumping numbers for essentially finite-type regular `F`-finite rings
(Blickle–Mustață–Smith 2008, Theorem 1.1)**: for any localization `S` of a finite-type `k`-algebra
`R` with flat and finite Frobenius over an `F`-finite field `k`, every $F$-jumping number of every
ideal `J : Ideal S` is a positive rational number. -/
theorem fJumpingNumbers_rat_of_finiteType (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hk : (frobenius k p).Finite) {R : Type*} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (W : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization W S] (J : Ideal S) :
    ∀ c ∈ J.fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c := by
  have _ : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hsub : J.fJumpingNumbers p ⊆ (J.under R).fJumpingNumbers p := by
    have hloc := Ideal.fJumpingNumbers_localization_subset p hflat hfin W S (J.under R)
    rwa [IsLocalization.map_under W S J] at hloc
  exact fun c hc ↦ Algebra.FiniteType.fJumpingNumbers_rat k p hk hflat hfin
    (J.under R) c (hsub hc)

end EssentiallyFiniteType

end IsLocalization

/-! ### 4. Non-degenerate witnesses over `MvPolynomial (Fin 2) (ZMod p)` -/

namespace MvPolynomial

open _root_.MvPolynomial

section Witnesses

private lemma finite_frobenius_zmod (p : ℕ) [Fact p.Prime] : (frobenius (ZMod p) p).Finite := by
  have _ : ExpChar (ZMod p) p := .prime Fact.out
  exact RingHom.Finite.of_surjective _
    (Finite.injective_iff_surjective.mp (frobenius (ZMod p) p).injective)

/-- Non-degeneracy witness: `MvPolynomial (Fin 2) (ZMod p)` admits a `Ring.FrobeniusGauge` for
every prime `p`. -/
theorem exists_frobeniusGauge_fin_two_zmod (p : ℕ) [Fact p.Prime] :
    Nonempty (Ring.FrobeniusGauge (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) p) :=
  ⟨fFiniteFrobeniusGauge p (finite_frobenius_zmod p)⟩

/-- Non-degeneracy witness: for every prime `p`, the maximal ideal `(X 0, X 1)` in
`MvPolynomial (Fin 2) (ZMod p)` has nonempty, locally finite, and rational $F$-jumping numbers. -/
theorem fJumpingNumbers_maxIdeal_fin_two_zmod_locallyFinite_and_rat (p : ℕ) [Fact p.Prime] :
    let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) :=
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) (ZMod p)))
    (I.fJumpingNumbers p).Nonempty ∧
      (∀ B : ℝ, (I.fJumpingNumbers p ∩ Set.Iic B).Finite) ∧
      (∀ c ∈ I.fJumpingNumbers p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) = c) := by
  intro I
  have hk : (frobenius (ZMod p) p).Finite := finite_frobenius_zmod p
  have hflat : (frobenius (MvPolynomial (Fin 2) (ZMod p)) p).Flat :=
    flat_frobenius_of_fFinite p hk
  have hfin : (frobenius (MvPolynomial (Fin 2) (ZMod p)) p).Finite :=
    finite_frobenius_of_fFinite p hk
  let G := fFiniteFrobeniusGauge (σ := Fin 2) (k := ZMod p) p hk
  have hann : (I : Submodule (MvPolynomial (Fin 2) (ZMod p))
      (MvPolynomial (Fin 2) (ZMod p))).annihilator = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have hrx : r * MvPolynomial.X (0 : Fin 2) = 0 :=
      Submodule.mem_annihilator.mp hr _ (Ideal.subset_span (Set.mem_insert _ _))
    exact (mul_eq_zero.mp hrx).resolve_right (MvPolynomial.X_ne_zero 0)
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin 2) (ZMod p)) ∈ I := htop ▸ Submodule.mem_top
    have hev : ∀ f ∈ I, MvPolynomial.eval (0 : Fin 2 → ZMod p) f = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem g hg =>
        rcases Set.mem_insert_iff.mp hg with rfl | h1'
        · simp
        · rw [Set.mem_singleton_iff.mp h1']; simp
      | zero => simp
      | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, add_zero]
      | smul a u _ ihu => rw [smul_eq_mul, map_mul, ihu, mul_zero]
    have h01 := hev 1 h1
    simp at h01
  exact ⟨⟨I.fPureThreshold p, Ideal.fPureThreshold_mem_fJumpingNumbers p hflat hfin hann hI_ne⟩,
    G.fJumpingNumbers_locallyFinite hflat hfin I,
    G.fJumpingNumbers_rat hflat hfin I⟩

end Witnesses

end MvPolynomial

end PaperLib

end
