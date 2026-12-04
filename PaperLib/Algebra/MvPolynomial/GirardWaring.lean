module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Explicit Girard--Waring Partition Formula for Symmetric Power Sums

This module proves the explicit multivariable Girard--Waring (Girard--Newton) formula expressing
each symmetric power sum `MvPolynomial.psum σ R k` (`1 ≤ k`) as a polynomial in the elementary
symmetric polynomials `MvPolynomial.esymm σ R l` (`1 ≤ l ≤ k`), indexed by integer partition
multiplicity tuples `(p₁, ..., pₖ)` satisfying `∑ l ∈ Icc 1 k, l * p l = k`.

Both the division-free integer identity over an arbitrary commutative ring `R` (via the integral
partition coefficients `PaperLib.Nat.waringPartitionCoeff k p`) and the characteristic-zero
rational/field factorial division form are established.

## Main definitions

- `PaperLib.Finset.waringTuplesUpTo`, `PaperLib.Finset.waringTuples`: finite sets of partition
  multiplicity tuples `p : ℕ →₀ ℕ` supported in `Icc 1 r` (resp. `Icc 1 k`) with
  `∑ l, l * p l = k`.
- `PaperLib.Nat.waringPartitionCoeff`: integer partition coefficient equal to
  `k * (∑ p_l - 1)! / ∏ p_l!`.

## Main results

- `PaperLib.Nat.waringPartitionCoeff_mul_prod_factorial`: factorial specification
  `(∏ l ∈ Icc 1 k, (p l)!) * waringPartitionCoeff k p = k * (∑ l ∈ Icc 1 k, p l - 1)!`.
- `PaperLib.MvPolynomial.psum_eq_sum_waringTuples`: division-free Girard--Waring identity over any
  commutative ring `R`.
- `PaperLib.MvPolynomial.psum_eq_sum_waringTuples_rat`,
  `PaperLib.MvPolynomial.aeval_psum_eq_sum_waringTuples_div`,
  `PaperLib.Finset.sum_pow_eq_sum_waringTuples_div`: factorial-denominator forms over `ℚ`-algebras
  and characteristic-zero fields.

## References

- H. W. Gould, *The Girard-Waring Power Sum Formulas for Symmetric Functions, and Fibonacci
  Sequences*, The Fibonacci Quarterly (1999), doi:10.1080/00150517.1999.12428871.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Clarendon Press, Oxford (1995),
  doi:10.1093/oso/9780198534891.001.0001.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press (1999),
  doi:10.1017/cbo9780511609589.
- N. Bourbaki, *Algebra. II. Chapters 4--7*, Springer-Verlag, Berlin (1990), ISBN 3-540-19375-8.
-/

public section

open Finset MvPolynomial
open scoped Nat

namespace PaperLib

namespace Finset

/-- The finite set of exponent-multiplicity tuples `p : ℕ →₀ ℕ` supported in `Icc 1 r`
satisfying `∑ l ∈ Icc 1 r, l * p l = k`. -/
@[expose] noncomputable def waringTuplesUpTo (r k : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin r ↦ Finset.range (k + 1)).image
    (fun f ↦ ∑ i : Fin r, Finsupp.single (i.1 + 1) (f i))).filter
    (fun p ↦ ∑ l ∈ Finset.Icc 1 r, l * p l = k)

/-- Definitional unfolding of `Finset.waringTuplesUpTo`. -/
theorem waringTuplesUpTo_def (r k : ℕ) :
    waringTuplesUpTo r k =
      ((Fintype.piFinset fun _ : Fin r ↦ Finset.range (k + 1)).image
        (fun f ↦ ∑ i : Fin r, Finsupp.single (i.1 + 1) (f i))).filter
        (fun p ↦ ∑ l ∈ Finset.Icc 1 r, l * p l = k) := rfl

private lemma finset_sum_finsupp_single_apply_aux {r : ℕ} (s : Finset (Fin r))
    (f : Fin r → ℕ) (l : ℕ) :
    (∑ i ∈ s, Finsupp.single (i.1 + 1) (f i)) l =
      ∑ i ∈ s, (Finsupp.single (i.1 + 1) (f i)) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma finset_sum_finsupp_single_apply {r : ℕ} (f : Fin r → ℕ) (l : ℕ) :
    (∑ i : Fin r, Finsupp.single (i.1 + 1) (f i)) l =
      if h : 1 ≤ l ∧ l ≤ r then f ⟨l - 1, by omega⟩ else 0 := by
  classical
  rw [finset_sum_finsupp_single_apply_aux]
  split_ifs with hl
  · have hi : ∀ i : Fin r,
        (Finsupp.single (i.1 + 1) (f i)) l =
          if i = ⟨l - 1, by omega⟩ then f ⟨l - 1, by omega⟩ else 0 := by
      intro i
      rw [Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exfalso; apply h2; ext; dsimp; omega
      · exfalso; apply h1; have := congrArg Fin.val h2; dsimp at this; omega
      · rfl
    simp [hi]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finsupp.single_apply, ite_eq_right_iff]
    intro heq
    exfalso
    apply hl
    have _hi := i.isLt
    omega

/-- Membership characterization for `Finset.waringTuplesUpTo`. -/
@[simp, grind =]
theorem mem_waringTuplesUpTo {r k : ℕ} {p : ℕ →₀ ℕ} :
    p ∈ waringTuplesUpTo r k ↔
      p.support ⊆ Finset.Icc 1 r ∧ ∑ l ∈ Finset.Icc 1 r, l * p l = k := by
  rw [waringTuplesUpTo_def, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, _, rfl⟩, hsum⟩
    refine ⟨?_, hsum⟩
    intro l hl
    rw [Finsupp.mem_support_iff, finset_sum_finsupp_single_apply] at hl
    split_ifs at hl with h
    · exact Finset.mem_Icc.mpr h
    · exact (hl rfl).elim
  · rintro ⟨hsupp, hsum⟩
    refine ⟨⟨fun i ↦ p (i.1 + 1), ?_, ?_⟩, hsum⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hi : i.1 + 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle : (i.1 + 1) * p (i.1 + 1) ≤ ∑ l ∈ Finset.Icc 1 r, l * p l :=
        Finset.single_le_sum (f := fun l ↦ l * p l) (fun _ _ ↦ Nat.zero_le _) hi
      nlinarith [show 1 ≤ i.1 + 1 by omega]
    · ext l
      rw [finset_sum_finsupp_single_apply]
      split_ifs with hl
      · exact congrArg p (by dsimp; omega)
      · by_contra hne
        exact hl (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr (Ne.symm hne))))

/-- The finite set of Waring partition multiplicity tuples `p : ℕ →₀ ℕ` supported in `Icc 1 k`
satisfying `∑ l ∈ Icc 1 k, l * p l = k`. -/
@[expose] noncomputable def waringTuples (k : ℕ) : Finset (ℕ →₀ ℕ) :=
  waringTuplesUpTo k k

/-- Definitional unfolding of `Finset.waringTuples`. -/
theorem waringTuples_def (k : ℕ) : waringTuples k = waringTuplesUpTo k k := rfl

/-- Membership characterization for `Finset.waringTuples`. -/
@[simp, grind =]
theorem mem_waringTuples {k : ℕ} {p : ℕ →₀ ℕ} :
    p ∈ waringTuples k ↔
      p.support ⊆ Finset.Icc 1 k ∧ ∑ l ∈ Finset.Icc 1 k, l * p l = k :=
  mem_waringTuplesUpTo

/-- When `k ≤ r`, `waringTuplesUpTo r k` coincides with `waringTuples k` because no positive part
`l > k` can appear in a weighted sum equal to `k`. -/
theorem waringTuplesUpTo_eq_waringTuples {r k : ℕ} (hkr : k ≤ r) :
    waringTuplesUpTo r k = waringTuples k := by
  ext p
  simp only [mem_waringTuplesUpTo, mem_waringTuples]
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 r := Finset.Icc_subset_Icc_right hkr
  constructor
  · rintro ⟨hsupp, hsum⟩
    have hzero : ∀ l ∈ Finset.Icc 1 r, l ∉ Finset.Icc 1 k → p l = 0 := by
      intro l hl hnot
      have hgt : k < l := by
        rw [Finset.mem_Icc] at hl hnot
        omega
      have hle : l * p l ≤ k :=
        hsum ▸ Finset.single_le_sum (f := fun j ↦ j * p j) (fun _ _ ↦ Nat.zero_le _) hl
      rcases Nat.eq_zero_or_pos (p l) with hp | hp
      · exact hp
      · exfalso; nlinarith
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · by_contra hnot
      exact (Finsupp.mem_support_iff.mp hl) (hzero l (hsupp hl) hnot)
    · trans ∑ l ∈ Finset.Icc 1 r, l * p l
      · exact Finset.sum_subset (f := fun l ↦ l * p l) hsub fun l hl hnot ↦ by
          rw [hzero l hl hnot, mul_zero]
      · exact hsum
  · rintro ⟨hsupp, hsum⟩
    refine ⟨hsupp.trans hsub, ?_⟩
    rw [← hsum]
    refine (Finset.sum_subset hsub fun l _ hnot ↦ ?_).symm
    by_cases hp : p l = 0
    · simp [hp]
    · exfalso; exact hnot (hsupp (Finsupp.mem_support_iff.mpr hp))

/-- For any `r` and `k`, `waringTuplesUpTo r k` equals the filter of `waringTuples k` consisting
of tuples supported on `Icc 1 r`. -/
theorem waringTuplesUpTo_eq_filter_waringTuples (r k : ℕ) :
    waringTuplesUpTo r k = (waringTuples k).filter (fun p ↦ p.support ⊆ Finset.Icc 1 r) := by
  ext p
  simp only [Finset.mem_filter, mem_waringTuplesUpTo, mem_waringTuples]
  constructor
  · rintro ⟨hsupp, hsum⟩
    have hsum_k : ∑ l ∈ Finset.Icc 1 k, l * p l = k := by
      rw [← hsum]
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ ↦ rfl)
      · intro l _ hnot
        by_contra hne
        have hp0 : p l ≠ 0 := fun h ↦ hne (by simp [h])
        have hmem := Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hp0))
        have hle : l * p l ≤ k :=
          hsum ▸ Finset.single_le_sum (f := fun j ↦ j * p j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr hmem)
        have hlt : k < l := by
          rw [Finset.mem_Icc] at hnot
          omega
        have hp1 : 1 ≤ p l := Nat.pos_of_ne_zero hp0
        nlinarith
      · intro l hl hnot
        by_cases hp0 : p l = 0
        · simp [hp0]
        · have hmem := Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hp0))
          have hle : l * p l ≤ k :=
            hsum ▸ Finset.single_le_sum (f := fun j ↦ j * p j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr hmem)
          have hlt : k < l := by
            rw [Finset.mem_Icc] at hl hnot
            omega
          have hp1 : 1 ≤ p l := Nat.pos_of_ne_zero hp0
          exfalso; nlinarith
    refine ⟨⟨?_, hsum_k⟩, hsupp⟩
    intro l hl
    have hm := Finset.mem_Icc.mp (hsupp hl)
    have hle : l * p l ≤ k :=
      hsum ▸ Finset.single_le_sum (f := fun j ↦ j * p j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr hm)
    have hp1 : 1 ≤ p l := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl)
    exact Finset.mem_Icc.mpr ⟨hm.1, by nlinarith⟩
  · rintro ⟨⟨hsupp_k, hsum_k⟩, hsupp⟩
    refine ⟨hsupp, ?_⟩
    rw [← hsum_k]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ ↦ rfl)
    · intro l _ hnot
      have hp0 : p l = 0 := by
        by_contra hne
        exact hnot (hsupp_k (Finsupp.mem_support_iff.mpr hne))
      simp [hp0]
    · intro l _ hnot
      by_cases hp0 : p l = 0
      · simp [hp0]
      · exact (hnot (hsupp (Finsupp.mem_support_iff.mpr hp0))).elim

end Finset

namespace Nat

/-- Integral Waring partition coefficient for a partition tuple `p : ℕ →₀ ℕ` of `k`:
the sum over `l ∈ Icc 1 k` with `p l ≠ 0` of
`l * Nat.multinomial (Icc 1 k) (fun j ↦ if j = l then p j - 1 else p j)`,
which equals `k * (∑ p_l - 1)! / ∏ p_l!`. -/
@[expose] def waringPartitionCoeff (k : ℕ) (p : ℕ →₀ ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 k,
    if p l = 0 then 0
    else l * Nat.multinomial (Finset.Icc 1 k) (fun j ↦ if j = l then p j - 1 else p j)

/-- Definitional unfolding of `Nat.waringPartitionCoeff`. -/
theorem waringPartitionCoeff_def (k : ℕ) (p : ℕ →₀ ℕ) :
    waringPartitionCoeff k p =
      ∑ l ∈ Finset.Icc 1 k,
        if p l = 0 then 0
        else l * Nat.multinomial (Finset.Icc 1 k) (fun j ↦ if j = l then p j - 1 else p j) :=
  rfl

/-- Evaluation of `Nat.waringPartitionCoeff` on the single-part partition `Finsupp.single k 1`. -/
@[simp, grind =]
theorem waringPartitionCoeff_single {k : ℕ} (hk : 1 ≤ k) :
    waringPartitionCoeff k (Finsupp.single k 1) = k := by
  rw [waringPartitionCoeff_def,
    Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk])
      (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).elim)]
  simp only [Finsupp.single_eq_same, one_ne_zero, ↓reduceIte]
  have hf : (fun j ↦ if j = k then (Finsupp.single k 1) j - 1 else (Finsupp.single k 1) j) =
      fun _ ↦ 0 := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hf]
  have hmult : Nat.multinomial (Finset.Icc 1 k) (fun _ ↦ 0) = 1 := by
    simp [Nat.multinomial]
  rw [hmult, mul_one]

/-- Key factorial specification of `Nat.waringPartitionCoeff`: for any tuple `p` in
`Finset.waringTuples k` with `1 ≤ k`,
`(∏ l ∈ Icc 1 k, (p l)!) * waringPartitionCoeff k p = k * (∑ l ∈ Icc 1 k, p l - 1)!`. -/
theorem waringPartitionCoeff_mul_prod_factorial {k : ℕ} (hk : 1 ≤ k) {p : ℕ →₀ ℕ}
    (hp : p ∈ Finset.waringTuples k) :
    (∏ l ∈ Finset.Icc 1 k, (p l)!) * waringPartitionCoeff k p =
      k * (∑ l ∈ Finset.Icc 1 k, p l - 1)! := by
  rw [Finset.mem_waringTuples] at hp
  have _hS_pos : 0 < ∑ l ∈ Finset.Icc 1 k, p l := by
    by_contra h0
    have hsum0 : ∑ l ∈ Finset.Icc 1 k, p l = 0 := Nat.eq_zero_of_not_pos h0
    rw [Finset.sum_eq_zero_iff] at hsum0
    have hk0 : ∑ l ∈ Finset.Icc 1 k, l * p l = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [hsum0 l hl, mul_zero]
    omega
  rw [waringPartitionCoeff_def, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.Icc 1 k,
      (∏ j ∈ Finset.Icc 1 k, (p j)!) *
          (if p l = 0 then 0
           else l * Nat.multinomial (Finset.Icc 1 k) (fun j ↦ if j = l then p j - 1 else p j)) =
        (l * p l) * (∑ j ∈ Finset.Icc 1 k, p j - 1)! := by
    intro l hl
    by_cases hpl : p l = 0
    · simp [hpl]
    · simp only [hpl, ↓reduceIte]
      let f : ℕ → ℕ := fun j ↦ if j = l then p j - 1 else p j
      have hspec := Nat.multinomial_spec (Finset.Icc 1 k) f
      have hf_sum : ∑ j ∈ Finset.Icc 1 k, f j = ∑ j ∈ Finset.Icc 1 k, p j - 1 := by
        rw [← Finset.add_sum_erase (Finset.Icc 1 k) f hl,
          ← Finset.add_sum_erase (Finset.Icc 1 k) p hl]
        have heq : ∑ j ∈ (Finset.Icc 1 k).erase l, f j = ∑ j ∈ (Finset.Icc 1 k).erase l, p j :=
          Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim
        rw [heq]
        dsimp [f]
        simp only [↓reduceIte]
        have hpl1 : 1 ≤ p l := Nat.pos_of_ne_zero hpl
        omega
      have hf_prod : p l * ∏ j ∈ Finset.Icc 1 k, (f j)! = ∏ j ∈ Finset.Icc 1 k, (p j)! := by
        rw [← Finset.mul_prod_erase (Finset.Icc 1 k) (fun j ↦ (f j)!) hl,
          ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun j ↦ (p j)!) hl]
        have heq : ∏ j ∈ (Finset.Icc 1 k).erase l, (f j)! =
            ∏ j ∈ (Finset.Icc 1 k).erase l, (p j)! :=
          Finset.prod_congr rfl fun j hj ↦ by
            dsimp [f]
            rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim]
        rw [heq, ← mul_assoc]
        congr 1
        dsimp [f]
        simp only [↓reduceIte]
        exact Nat.mul_factorial_pred hpl
      calc
        (∏ j ∈ Finset.Icc 1 k, (p j)!) * (l * Nat.multinomial (Finset.Icc 1 k) f)
            = l * ((p l * ∏ j ∈ Finset.Icc 1 k, (f j)!) * Nat.multinomial (Finset.Icc 1 k) f) := by
              rw [hf_prod]; ring
        _ = l * (p l * ((∏ j ∈ Finset.Icc 1 k, (f j)!) * Nat.multinomial (Finset.Icc 1 k) f)) := by
              ring
        _ = (l * p l) * (∑ j ∈ Finset.Icc 1 k, p j - 1)! := by
              rw [hspec, hf_sum]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hp.2]

private lemma waringPartitionCoeff_eq_sum_sub {k : ℕ} (hk : 2 ≤ k) {p : ℕ →₀ ℕ}
    (hp : p ∈ Finset.waringTuples k) (hpk : p ≠ Finsupp.single k 1) :
    waringPartitionCoeff k p =
      ∑ a ∈ (Finset.Ioo 0 k).filter (fun a ↦ p a ≠ 0),
        waringPartitionCoeff (k - a) (p - Finsupp.single a 1) := by
  have hp_mem := Finset.mem_waringTuples.mp hp
  have hpk0 : p k = 0 := by
    by_contra hk0
    have hk_le : k * p k ≤ k :=
      calc k * p k ≤ ∑ j ∈ Finset.Icc 1 k, j * p j :=
          Finset.single_le_sum (f := fun j ↦ j * p j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        _ = k := hp_mem.2
    have hpk1 : p k = 1 := by nlinarith [Nat.pos_of_ne_zero hk0]
    apply hpk
    ext l
    by_cases hlk : l = k
    · subst hlk; simp [hpk1]
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hlk h.symm).elim]
      by_contra hpl
      by_cases hl_mem : l ∈ Finset.Icc 1 k
      · have hle : l * p l + k * p k ≤ k := by
          have hpair : ({l, k} : Finset ℕ) ⊆ Finset.Icc 1 k := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hl_mem
            · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          calc l * p l + k * p k
              = ∑ x ∈ ({l, k} : Finset ℕ), x * p x := by rw [Finset.sum_pair hlk]
            _ ≤ ∑ x ∈ Finset.Icc 1 k, x * p x :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ Nat.zero_le _)
            _ = k := hp_mem.2
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl_mem).1
        have hp1 : 1 ≤ p l := Nat.pos_of_ne_zero hpl
        nlinarith
      · exact hl_mem (hp_mem.1 (Finsupp.mem_support_iff.mpr hpl))
  let S := ∑ l ∈ Finset.Icc 1 k, p l
  have hS_ge : 2 ≤ S := by
    by_contra hSlt
    have hS1 : S ≤ 1 := by omega
    have hsum_eq : ∑ l ∈ Finset.Icc 1 k, l * p l = ∑ l ∈ Finset.Icc 1 (k - 1), l * p l := by
      have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.add_sum_erase (Finset.Icc 1 k) (fun l ↦ l * p l) hk_mem, hpk0, mul_zero,
        zero_add]
      congr 1
      ext l
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    have hle : ∑ l ∈ Finset.Icc 1 (k - 1), l * p l ≤ (k - 1) * ∑ l ∈ Finset.Icc 1 (k - 1), p l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      exact Nat.mul_le_mul_right (p l) (Finset.mem_Icc.mp hl).2
    have hS_sub : ∑ l ∈ Finset.Icc 1 (k - 1), p l ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        (fun _ _ _ ↦ Nat.zero_le _)
    have : k ≤ (k - 1) * 1 := by
      calc k = ∑ l ∈ Finset.Icc 1 k, l * p l := hp_mem.2.symm
        _ ≤ (k - 1) * ∑ l ∈ Finset.Icc 1 (k - 1), p l := hsum_eq ▸ hle
        _ ≤ (k - 1) * S := Nat.mul_le_mul_left (k - 1) hS_sub
        _ ≤ (k - 1) * 1 := Nat.mul_le_mul_left (k - 1) hS1
    omega
  have hprod_pos : 0 < ∏ l ∈ Finset.Icc 1 k, (p l)! :=
    Finset.prod_pos fun l _ ↦ Nat.factorial_pos (p l)
  apply Nat.mul_left_cancel hprod_pos
  rw [waringPartitionCoeff_mul_prod_factorial (by omega) hp, Finset.mul_sum]
  have hterm : ∀ a ∈ (Finset.Ioo 0 k).filter (fun a ↦ p a ≠ 0),
      (∏ l ∈ Finset.Icc 1 k, (p l)!) *
          waringPartitionCoeff (k - a) (p - Finsupp.single a 1) =
        (k - a) * p a * (S - 2)! := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Ioo] at ha
    let q : ℕ →₀ ℕ := p - Finsupp.single a 1
    have ha_mem : a ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hq_mem : q ∈ Finset.waringTuples (k - a) := by
      rw [Finset.mem_waringTuples]
      have hsupp_q : q.support ⊆ Finset.Icc 1 k :=
        fun x hx ↦ hp_mem.1 (Finsupp.mem_support_iff.mpr fun hpx ↦
          (Finsupp.mem_support_iff.mp hx) (by simp [q, hpx]))
      have hsum_q : ∑ l ∈ Finset.Icc 1 k, l * q l = k - a := by
        rw [← Finset.add_sum_erase (Finset.Icc 1 k) (fun l ↦ l * q l) ha_mem]
        have heq : ∑ l ∈ (Finset.Icc 1 k).erase a, l * q l =
            ∑ l ∈ (Finset.Icc 1 k).erase a, l * p l := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp [q, Ne.symm (Finset.mem_erase.mp hl).1]
        rw [heq]
        have hpa_split : ∑ l ∈ (Finset.Icc 1 k).erase a, l * p l = k - a * p a := by
          have := Finset.add_sum_erase (Finset.Icc 1 k) (fun l ↦ l * p l) ha_mem
          rw [hp_mem.2] at this
          omega
        rw [hpa_split]
        have hqa : q a = p a - 1 := by simp [q]
        rw [hqa]
        have hap_le : a * p a ≤ k :=
          calc a * p a ≤ ∑ j ∈ Finset.Icc 1 k, j * p j :=
              Finset.single_le_sum (f := fun j ↦ j * p j) (fun _ _ ↦ Nat.zero_le _) ha_mem
            _ = k := hp_mem.2
        have hpa1 : 1 ≤ p a := Nat.pos_of_ne_zero ha.2
        have ha_le_ap : a ≤ a * p a := Nat.le_mul_of_pos_right a hpa1
        have _hak : a ≤ k := ha.1.2.le
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hzero_hi : ∀ l ∈ Finset.Icc 1 k, k - a < l → q l = 0 := by
        intro l hl hgt
        by_contra hql
        have hle : l * q l ≤ k - a :=
          hsum_q ▸ Finset.single_le_sum (f := fun j ↦ j * q j) (fun _ _ ↦ Nat.zero_le _) hl
        have hq1 : 1 ≤ q l := Nat.pos_of_ne_zero hql
        nlinarith
      refine ⟨fun l hl ↦ ?_, ?_⟩
      · have hmk := Finset.mem_Icc.mp (hsupp_q hl)
        refine Finset.mem_Icc.mpr ⟨hmk.1, ?_⟩
        by_contra hgt
        exact (Finsupp.mem_support_iff.mp hl) (hzero_hi l (Finset.mem_Icc.mpr hmk) (by omega))
      · rw [← hsum_q]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun l hl hnot ↦ ?_
        rw [Finset.mem_Icc] at hl hnot
        rw [hzero_hi l (Finset.mem_Icc.mpr hl) (by omega), mul_zero]
    have hq_spec := waringPartitionCoeff_mul_prod_factorial (by omega : 1 ≤ k - a) hq_mem
    have hq_sub : Finset.Icc 1 (k - a) ⊆ Finset.Icc 1 k :=
      Finset.Icc_subset_Icc_right (by omega)
    have hprod_q : ∏ l ∈ Finset.Icc 1 k, (q l)! = ∏ l ∈ Finset.Icc 1 (k - a), (q l)! := by
      refine (Finset.prod_subset hq_sub fun l _ hnot ↦ ?_).symm
      have hql : q l = 0 := by
        by_contra hne
        exact hnot ((Finset.mem_waringTuples.mp hq_mem).1 (Finsupp.mem_support_iff.mpr hne))
      simp [hql]
    have hprod_pq : p a * ∏ l ∈ Finset.Icc 1 k, (q l)! = ∏ l ∈ Finset.Icc 1 k, (p l)! := by
      rw [← Finset.mul_prod_erase (Finset.Icc 1 k) (fun l ↦ (q l)!) ha_mem,
        ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun l ↦ (p l)!) ha_mem]
      have heq : ∏ l ∈ (Finset.Icc 1 k).erase a, (q l)! =
          ∏ l ∈ (Finset.Icc 1 k).erase a, (p l)! :=
        Finset.prod_congr rfl fun l hl ↦ by
          simp [q, Ne.symm (Finset.mem_erase.mp hl).1]
      rw [heq, ← mul_assoc]
      congr 1
      have hqa : q a = p a - 1 := by simp [q]
      rw [hqa]
      exact Nat.mul_factorial_pred ha.2
    have hsum_q_S : ∑ l ∈ Finset.Icc 1 (k - a), q l = S - 1 := by
      have hS_q : ∑ l ∈ Finset.Icc 1 k, q l = S - 1 := by
        rw [← Finset.add_sum_erase (Finset.Icc 1 k) q ha_mem]
        have heq : ∑ l ∈ (Finset.Icc 1 k).erase a, q l =
            ∑ l ∈ (Finset.Icc 1 k).erase a, p l :=
          Finset.sum_congr rfl fun l hl ↦ by
            simp [q, Ne.symm (Finset.mem_erase.mp hl).1]
        have hp_split : p a + ∑ l ∈ (Finset.Icc 1 k).erase a, p l = S :=
          Finset.add_sum_erase (Finset.Icc 1 k) p ha_mem
        have hqa : q a = p a - 1 := by simp [q]
        have hpa1 : 1 ≤ p a := Nat.pos_of_ne_zero ha.2
        rw [heq, hqa]
        omega
      rw [← hS_q]
      refine Finset.sum_subset hq_sub fun l _ hnot ↦ ?_
      by_contra hne
      exact hnot ((Finset.mem_waringTuples.mp hq_mem).1 (Finsupp.mem_support_iff.mpr hne))
    have _hS_ge_a : S ≥ 2 := hS_ge
    have _ha_k : 1 ≤ k - a := by omega
    have h_calc :
        (∏ l ∈ Finset.Icc 1 k, (p l)!) * waringPartitionCoeff (k - a) q =
          (k - a) * p a * (S - 2)! := by
      calc
        (∏ l ∈ Finset.Icc 1 k, (p l)!) * waringPartitionCoeff (k - a) q
            = p a * ((∏ l ∈ Finset.Icc 1 (k - a), (q l)!) * waringPartitionCoeff (k - a) q) := by
              rw [← hprod_pq, hprod_q]; ring
        _ = (k - a) * p a * (S - 2)! := by
              rw [hq_spec, hsum_q_S, show S - 1 - 1 = S - 2 by omega]; ring
    exact h_calc
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_coeff :
      ∑ a ∈ (Finset.Ioo 0 k).filter (fun a ↦ p a ≠ 0), (k - a) * p a = k * (S - 1) := by
    have hfilter : ∑ a ∈ (Finset.Ioo 0 k).filter (fun a ↦ p a ≠ 0), (k - a) * p a =
        ∑ a ∈ Finset.Icc 1 k, (k - a) * p a := by
      rw [Finset.sum_filter]
      have hIoo : Finset.Ioo 0 k = (Finset.Icc 1 k).erase k := by
        ext a; simp only [Finset.mem_Ioo, Finset.mem_erase, Finset.mem_Icc]; omega
      rw [hIoo, ← Finset.add_sum_erase (Finset.Icc 1 k) (fun a ↦ (k - a) * p a)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), Nat.sub_self, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with hpa
      · rfl
      · simp only [not_not] at hpa; simp [hpa]
    rw [hfilter]
    have hsplit : ∀ a ∈ Finset.Icc 1 k, (k - a) * p a + a * p a = k * p a := by
      intro a ha
      rw [← Nat.add_mul, Nat.sub_add_cancel (Finset.mem_Icc.mp ha).2]
    have hadd := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, hp_mem.2, ← Finset.mul_sum] at hadd
    dsimp [S]
    have : k * 1 ≤ k * ∑ a ∈ Finset.Icc 1 k, p a := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hsum_coeff, mul_assoc, ← Nat.mul_factorial_pred (by omega : S - 1 ≠ 0),
    show S - 1 - 1 = S - 2 by omega]

end Nat

namespace MvPolynomial

private lemma waring_sub_single_mem {k a : ℕ} (ha : a ∈ Finset.Ioo 0 k) {p : ℕ →₀ ℕ}
    (hp : p ∈ Finset.waringTuples k) (hpa : p a ≠ 0) :
    p - Finsupp.single a 1 ∈ Finset.waringTuples (k - a) := by
  rw [Finset.mem_Ioo] at ha
  rw [Finset.mem_waringTuples] at hp ⊢
  let q : ℕ →₀ ℕ := p - Finsupp.single a 1
  change q.support ⊆ Finset.Icc 1 (k - a) ∧ ∑ l ∈ Finset.Icc 1 (k - a), l * q l = k - a
  have ha_mem : a ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_q : ∑ l ∈ Finset.Icc 1 k, l * q l = k - a := by
    rw [← Finset.add_sum_erase (Finset.Icc 1 k) (fun l ↦ l * q l) ha_mem]
    have heq : ∑ l ∈ (Finset.Icc 1 k).erase a, l * q l =
        ∑ l ∈ (Finset.Icc 1 k).erase a, l * p l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp [q, Ne.symm (Finset.mem_erase.mp hl).1]
    rw [heq]
    have hpa_split : ∑ l ∈ (Finset.Icc 1 k).erase a, l * p l = k - a * p a := by
      have := Finset.add_sum_erase (Finset.Icc 1 k) (fun l ↦ l * p l) ha_mem
      rw [hp.2] at this
      omega
    have hle : a * p a ≤ k :=
      hp.2 ▸ Finset.single_le_sum (f := fun j ↦ j * p j) (fun _ _ ↦ Nat.zero_le _) ha_mem
    have hpa1 : 1 ≤ p a := Nat.pos_of_ne_zero hpa
    have hqa : q a = p a - 1 := by simp [q]
    rw [hpa_split, hqa, Nat.mul_sub_left_distrib, mul_one]
    have hsub1 : a * p a - a + (k - a * p a) = k - a := by
      have : a ≤ a * p a := Nat.le_mul_of_pos_right a hpa1
      omega
    exact hsub1
  have hzero_hi : ∀ l ∈ Finset.Icc 1 k, k - a < l → q l = 0 := by
    intro l hl hgt
    by_contra hne
    have hle : l * q l ≤ k - a :=
      hsum_q ▸ Finset.single_le_sum (f := fun j ↦ j * q j) (fun _ _ ↦ Nat.zero_le _) hl
    have h1 : 1 ≤ q l := Nat.pos_of_ne_zero hne
    nlinarith
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · have hpl : p l ≠ 0 := fun h0 ↦
      (Finsupp.mem_support_iff.mp hl) (by simp [q, h0])
    have hm := Finset.mem_Icc.mp (hp.1 (Finsupp.mem_support_iff.mpr hpl))
    refine Finset.mem_Icc.mpr ⟨hm.1, ?_⟩
    by_contra hgt
    exact (Finsupp.mem_support_iff.mp hl) (hzero_hi l (Finset.mem_Icc.mpr hm) (by omega))
  · rw [← hsum_q]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun l hl hnot ↦ ?_
    rw [Finset.mem_Icc] at hl hnot
    rw [hzero_hi l (Finset.mem_Icc.mpr hl) (by omega), mul_zero]

private lemma waring_add_single_mem {k a : ℕ} (ha : a ∈ Finset.Ioo 0 k) {q : ℕ →₀ ℕ}
    (hq : q ∈ Finset.waringTuples (k - a)) :
    q + Finsupp.single a 1 ∈ Finset.waringTuples k := by
  rw [Finset.mem_Ioo] at ha
  rw [Finset.mem_waringTuples] at hq ⊢
  have hsub : Finset.Icc 1 (k - a) ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_right (by omega)
  constructor
  · intro l hl
    rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hl
    by_cases hla : l = a
    · subst hla; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hla h.symm).elim), add_zero] at hl
      exact hsub (hq.1 (Finsupp.mem_support_iff.mpr hl))
  · have ha_mem : a ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_congr rfl fun l _ ↦ by
        rw [Finsupp.coe_add, Pi.add_apply, Nat.mul_add], Finset.sum_add_distrib]
    have hq_sum : ∑ l ∈ Finset.Icc 1 k, l * q l = k - a := by
      rw [← hq.2]
      exact (Finset.sum_subset (f := fun l ↦ l * q l) hsub fun l _ hnot ↦ by
        by_cases hql : q l = 0
        · simp [hql]
        · exfalso; exact hnot (hq.1 (Finsupp.mem_support_iff.mpr hql))).symm
    have hs_sum : ∑ l ∈ Finset.Icc 1 k, l * (Finsupp.single a 1) l = a := by
      rw [Finset.sum_eq_single a (fun l _ hne ↦ by simp [Ne.symm hne])
        (fun hnot ↦ (hnot ha_mem).elim)]
      simp
    rw [hq_sum, hs_sum]
    omega

/-- **Division-free Girard--Waring formula** over an arbitrary commutative ring `R`:
for every `k ≥ 1`, the `k`-th symmetric power sum `MvPolynomial.psum σ R k` equals the signed sum
over Waring partition tuples of `Nat.waringPartitionCoeff k p` times products of negated
elementary symmetric polynomials `(-MvPolynomial.esymm σ R l) ^ p l`. -/
theorem psum_eq_sum_waringTuples (σ : Type*) [Fintype σ] (R : Type*) [CommRing R] :
    ∀ k : ℕ, 1 ≤ k →
      psum σ R k = (-1 : MvPolynomial σ R) ^ k *
        ∑ p ∈ Finset.waringTuples k,
          (Nat.waringPartitionCoeff k p : MvPolynomial σ R) *
            ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ p l := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hsingle : Finset.waringTuples 1 = {Finsupp.single 1 1} := by
        ext p
        rw [Finset.mem_waringTuples, Finset.mem_singleton]
        constructor
        · rintro ⟨hsupp, hsum⟩
          simp only [Finset.Icc_self, Finset.sum_singleton, one_mul] at hsum
          ext l
          by_cases hl1 : l = 1
          · subst hl1; simp [hsum]
          · have hpl : p l = 0 := by
              by_contra hne
              have hm := hsupp (Finsupp.mem_support_iff.mpr hne)
              simp only [Finset.Icc_self, Finset.mem_singleton] at hm
              exact hl1 hm
            simp [hpl, Ne.symm hl1]
        · rintro rfl
          refine ⟨fun l hl ↦ ?_, by simp⟩
          rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hl
          split_ifs at hl with h
          · simp [h]
          · exact (hl rfl).elim
      rw [hsingle, Finset.sum_singleton, Nat.waringPartitionCoeff_single le_rfl]
      simp [psum_one, esymm_one]
    · have hnew := psum_eq_mul_esymm_sub_sum σ R k hk
      have hfilter :
          ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
              (-1 : MvPolynomial σ R) ^ a.1 * esymm σ R a.1 * psum σ R a.2 =
            ∑ a ∈ Finset.Ioo 0 k,
              (-1 : MvPolynomial σ R) ^ a * esymm σ R a * psum σ R (k - a) := by
        refine Finset.sum_nbij' (fun a ↦ a.1) (fun a ↦ (a, k - a)) ?_ ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo,
            Finset.mem_Ioo] at ha ⊢
          exact ha.2
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo,
            Finset.mem_Ioo] at ha ⊢
          exact ⟨by omega, ha⟩
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
          exact Prod.ext rfl (by dsimp; omega)
        · intro a _
          rfl
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
          rw [show a.2 = k - a.1 by omega]
      rw [hfilter] at hnew
      have hsub :
          -∑ a ∈ Finset.Ioo 0 k,
              (-1 : MvPolynomial σ R) ^ a * esymm σ R a * psum σ R (k - a) =
            (-1 : MvPolynomial σ R) ^ k *
              ∑ a ∈ Finset.Ioo 0 k, ∑ q ∈ Finset.waringTuples (k - a),
                (Nat.waringPartitionCoeff (k - a) q : MvPolynomial σ R) *
                  ∏ l ∈ Finset.Icc 1 k,
                    (-esymm σ R l) ^ ((q + Finsupp.single a 1 : ℕ →₀ ℕ) l) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_mem := Finset.mem_Ioo.mp ha
        rw [ih (k - a) (by omega) (by omega)]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hsign : -((-1 : MvPolynomial σ R) ^ a * esymm σ R a * (-1) ^ (k - a)) =
            (-1 : MvPolynomial σ R) ^ k * (-esymm σ R a) := by
          have hpow : (-1 : MvPolynomial σ R) ^ a * (-1) ^ (k - a) = (-1) ^ k := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          calc -((-1 : MvPolynomial σ R) ^ a * esymm σ R a * (-1) ^ (k - a))
              = ((-1 : MvPolynomial σ R) ^ a * (-1) ^ (k - a)) * (-esymm σ R a) := by ring
            _ = (-1 : MvPolynomial σ R) ^ k * (-esymm σ R a) := by rw [hpow]
        have hprod :
            (-esymm σ R a) * ∏ l ∈ Finset.Icc 1 (k - a), (-esymm σ R l) ^ q l =
              ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ ((q + Finsupp.single a 1 : ℕ →₀ ℕ) l) := by
          have hsub_icc : Finset.Icc 1 (k - a) ⊆ Finset.Icc 1 k :=
            Finset.Icc_subset_Icc_right (by omega)
          have hq_ext : ∏ l ∈ Finset.Icc 1 (k - a), (-esymm σ R l) ^ q l =
              ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ q l := by
            exact Finset.prod_subset hsub_icc fun l _ hnot ↦ by
              have hql : q l = 0 := by
                by_contra hne
                exact hnot ((Finset.mem_waringTuples.mp hq).1 (Finsupp.mem_support_iff.mpr hne))
              rw [hql, pow_zero]
          have hs_prod : ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ (Finsupp.single a 1) l =
              -esymm σ R a := by
            rw [Finset.prod_eq_single a
              (fun l _ hne ↦ by simp [Ne.symm hne])
              (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim)]
            simp
          rw [hq_ext]
          calc (-esymm σ R a) * ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ q l
              = (∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ q l) *
                  (∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ (Finsupp.single a 1) l) := by
                rw [hs_prod]; ring
            _ = ∏ l ∈ Finset.Icc 1 k,
                  (-esymm σ R l) ^ (q l + (Finsupp.single a 1) l) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun l _ ↦ (pow_add _ _ _).symm
            _ = ∏ l ∈ Finset.Icc 1 k,
                  (-esymm σ R l) ^ ((q + Finsupp.single a 1 : ℕ →₀ ℕ) l) := rfl
        calc -((-1 : MvPolynomial σ R) ^ a * esymm σ R a *
                ((-1 : MvPolynomial σ R) ^ (k - a) *
                  ((Nat.waringPartitionCoeff (k - a) q : MvPolynomial σ R) *
                    ∏ l ∈ Finset.Icc 1 (k - a), (-esymm σ R l) ^ q l)))
            = (-((-1 : MvPolynomial σ R) ^ a * esymm σ R a * (-1) ^ (k - a))) *
                (Nat.waringPartitionCoeff (k - a) q : MvPolynomial σ R) *
                  ∏ l ∈ Finset.Icc 1 (k - a), (-esymm σ R l) ^ q l := by ring
          _ = (-1 : MvPolynomial σ R) ^ k *
                ((Nat.waringPartitionCoeff (k - a) q : MvPolynomial σ R) *
                  ((-esymm σ R a) * ∏ l ∈ Finset.Icc 1 (k - a), (-esymm σ R l) ^ q l)) := by
                rw [hsign]; ring
          _ = (-1 : MvPolynomial σ R) ^ k *
                ((Nat.waringPartitionCoeff (k - a) q : MvPolynomial σ R) *
                  ∏ l ∈ Finset.Icc 1 k,
                    (-esymm σ R l) ^ ((q + Finsupp.single a 1 : ℕ →₀ ℕ) l)) := by
                rw [hprod]
      let S_aq := (Finset.Ioo 0 k).sigma (fun a ↦ Finset.waringTuples (k - a))
      have hsigma :
          ∑ a ∈ Finset.Ioo 0 k, ∑ q ∈ Finset.waringTuples (k - a),
              (Nat.waringPartitionCoeff (k - a) q : MvPolynomial σ R) *
                ∏ l ∈ Finset.Icc 1 k,
                  (-esymm σ R l) ^ ((q + Finsupp.single a 1 : ℕ →₀ ℕ) l) =
            ∑ p ∈ Finset.waringTuples k with p ≠ Finsupp.single k 1,
              (Nat.waringPartitionCoeff k p : MvPolynomial σ R) *
                ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ p l := by
        rw [Finset.sum_sigma' (s := Finset.Ioo 0 k) (t := fun a ↦ Finset.waringTuples (k - a))
          (f := fun a q ↦ (Nat.waringPartitionCoeff (k - a) q : MvPolynomial σ R) *
            ∏ l ∈ Finset.Icc 1 k,
              (-esymm σ R l) ^ ((q + Finsupp.single a 1 : ℕ →₀ ℕ) l))]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := S_aq)
          (t := (Finset.waringTuples k).filter (· ≠ Finsupp.single k 1))
          (g := fun x ↦ x.2 + Finsupp.single x.1 1)
          (f := fun x ↦ (Nat.waringPartitionCoeff (k - x.1) x.2 : MvPolynomial σ R) *
            ∏ l ∈ Finset.Icc 1 k,
              (-esymm σ R l) ^ ((x.2 + Finsupp.single x.1 1 : ℕ →₀ ℕ) l)) ?_
        · rw [← hfib]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_filter] at hp
          have hsub_fib :
              ∑ x ∈ S_aq with x.2 + Finsupp.single x.1 1 = p,
                  (Nat.waringPartitionCoeff (k - x.1) x.2 : MvPolynomial σ R) *
                    ∏ l ∈ Finset.Icc 1 k,
                      (-esymm σ R l) ^ ((x.2 + Finsupp.single x.1 1 : ℕ →₀ ℕ) l) =
                ∑ a ∈ Finset.Ioo 0 k with p a ≠ 0,
                  (Nat.waringPartitionCoeff (k - a) (p - Finsupp.single a 1) : MvPolynomial σ R) *
                    ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ p l := by
            refine Finset.sum_nbij' (fun x ↦ x.1) (fun a ↦ ⟨a, p - Finsupp.single a 1⟩)
              ?_ ?_ ?_ ?_ ?_
            · rintro ⟨a, q⟩ hx
              simp only [Finset.mem_filter, Finset.mem_sigma, S_aq] at hx ⊢
              refine ⟨hx.1.1, ?_⟩
              rw [← hx.2]
              simp
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_sigma, S_aq] at ha ⊢
              refine ⟨⟨ha.1, waring_sub_single_mem ha.1 hp.1 ha.2⟩, ?_⟩
              ext l
              by_cases hla : l = a
              · subst hla
                rw [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_eq_same]
                exact Nat.sub_add_cancel (Nat.pos_of_ne_zero ha.2)
              · rw [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_eq_of_ne hla, Nat.sub_zero, add_zero]
            · rintro ⟨a, q⟩ hx
              simp only [Finset.mem_filter] at hx
              have hq_eq : p - Finsupp.single a 1 = q := by
                rw [← hx.2]; ext l; simp
              exact congrArg (Sigma.mk a) hq_eq
            · intro a _; rfl
            · rintro ⟨a, q⟩ hx
              simp only [Finset.mem_filter] at hx
              have hq_eq : q = p - Finsupp.single a 1 := by
                rw [← hx.2]; ext l; simp
              rw [hx.2, hq_eq]
          rw [hsub_fib, ← Finset.sum_mul, ← Nat.cast_sum,
            ← Nat.waringPartitionCoeff_eq_sum_sub hk2 hp.1 hp.2]
        · rintro ⟨a, q⟩ hx
          simp only [S_aq, Finset.mem_sigma] at hx
          rw [Finset.mem_filter]
          refine ⟨waring_add_single_mem hx.1 hx.2, ?_⟩
          intro heq
          have ha_k : a < k := (Finset.mem_Ioo.mp hx.1).2
          have h1 := congrArg (fun f : ℕ →₀ ℕ ↦ f a) heq
          simp [ha_k.ne] at h1
      have hlead :
          (-1 : MvPolynomial σ R) ^ (k + 1) * k * esymm σ R k =
            (-1 : MvPolynomial σ R) ^ k *
              ((Nat.waringPartitionCoeff k (Finsupp.single k 1) : MvPolynomial σ R) *
                ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ (Finsupp.single k 1) l) := by
        rw [Nat.waringPartitionCoeff_single hk]
        have hs_prod :
            ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ (Finsupp.single k 1) l = -esymm σ R k := by
          rw [Finset.prod_eq_single k
            (fun l _ hne ↦ by simp [Ne.symm hne])
            (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).elim)]
          simp
        rw [hs_prod, pow_succ]
        ring
      have hsingle_mem : Finsupp.single k 1 ∈ Finset.waringTuples k := by
        rw [Finset.mem_waringTuples]
        refine ⟨fun l hl ↦ ?_, ?_⟩
        · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hl
          split_ifs at hl with h
          · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · exact (hl rfl).elim
        · rw [Finset.sum_eq_single k (fun l _ hne ↦ by simp [Ne.symm hne])
            (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).elim)]
          simp
      rw [hnew, sub_eq_add_neg, hsub, hsigma, hlead, ← mul_add,
        ← Finset.add_sum_erase (Finset.waringTuples k) _ hsingle_mem]
      congr 2
      have herase : (Finset.waringTuples k).erase (Finsupp.single k 1) =
          (Finset.waringTuples k).filter (· ≠ Finsupp.single k 1) := by
        ext p; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [herase]

private lemma finset_prod_smul_rat {α R : Type*} [CommRing R] [Algebra ℚ R]
    (s : Finset α) (c : α → ℚ) (f : α → R) :
    ∏ l ∈ s, (c l • f l) = (∏ l ∈ s, c l) • ∏ l ∈ s, f l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Finset.prod_insert ha,
      smul_mul_smul_comm]

/-- **Girard--Waring formula with factorial denominators** over any `ℚ`-algebra `R`: for every
`k ≥ 1`, `MvPolynomial.psum σ R k` equals `k * (-1)^k` times the sum over `Finset.waringTuples k`
of `(∑ l ∈ Icc 1 k, p l - 1)! * ∏ l ∈ Icc 1 k, (p l)!⁻¹ • (-esymm σ R l) ^ p l`. -/
theorem psum_eq_sum_waringTuples_rat (σ : Type*) [Fintype σ] (R : Type*)
    [CommRing R] [Algebra ℚ R] {k : ℕ} (hk : 1 ≤ k) :
    psum σ R k = (k : MvPolynomial σ R) * (-1 : MvPolynomial σ R) ^ k *
      ∑ p ∈ Finset.waringTuples k,
        (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℚ) •
          ∏ l ∈ Finset.Icc 1 k, (((p l)! : ℚ)⁻¹ • (-esymm σ R l) ^ p l)) := by
  have hring := psum_eq_sum_waringTuples σ R k hk
  rw [hring]
  have hterm : ∀ p ∈ Finset.waringTuples k,
      (Nat.waringPartitionCoeff k p : MvPolynomial σ R) *
          ∏ l ∈ Finset.Icc 1 k, (-esymm σ R l) ^ p l =
        (k : MvPolynomial σ R) *
          (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℚ) •
            ∏ l ∈ Finset.Icc 1 k, (((p l)! : ℚ)⁻¹ • (-esymm σ R l) ^ p l)) := by
    intro p hp
    have hspec := Nat.waringPartitionCoeff_mul_prod_factorial hk hp
    have hprod_pos : (∏ l ∈ Finset.Icc 1 k, ((p l)! : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq : (Nat.waringPartitionCoeff k p : ℚ) =
        (k : ℚ) * ((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℚ) *
          ∏ l ∈ Finset.Icc 1 k, ((p l)! : ℚ)⁻¹ := by
      have hcast : (∏ l ∈ Finset.Icc 1 k, ((p l)! : ℚ)) * (Nat.waringPartitionCoeff k p : ℚ) =
          (k : ℚ) * ((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℚ) := by
        exact_mod_cast hspec
      calc (Nat.waringPartitionCoeff k p : ℚ)
          = (k : ℚ) * ((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℚ) *
              (∏ l ∈ Finset.Icc 1 k, ((p l)! : ℚ))⁻¹ :=
            (eq_mul_inv_iff_mul_eq₀ hprod_pos).mpr (by linarith)
        _ = (k : ℚ) * ((∑ l ∈ Finset.Icc 1 k, p l - 1)! : ℚ) *
              ∏ l ∈ Finset.Icc 1 k, ((p l)! : ℚ)⁻¹ := by
            rw [Finset.prod_inv_distrib]
    have hrat_nat : ∀ n : ℕ, (n : MvPolynomial σ R) =
        algebraMap ℚ (MvPolynomial σ R) (n : ℚ) := by
      intro n
      rw [← map_natCast (algebraMap ℚ (MvPolynomial σ R)) n]
    have hprod_smul := finset_prod_smul_rat (Finset.Icc 1 k)
      (fun l ↦ ((p l)! : ℚ)⁻¹) (fun l ↦ (-esymm σ R l) ^ p l)
    rw [hrat_nat (Nat.waringPartitionCoeff k p), hq, hprod_smul, smul_smul, hrat_nat k]
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

private lemma eval₂Hom_eq_aeval_map {σ R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : σ → S) (p : MvPolynomial σ R) :
    eval₂Hom f x p = aeval x (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q _ _ => simp_all
  | mul_X p i _ => simp_all

/-- Evaluation of the Girard--Waring formula in any characteristic-zero field `K` for a finite
family `x : σ → K`. -/
theorem aeval_psum_eq_sum_waringTuples_div {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    (x : σ → K) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i : σ, x i ^ k = (k : K) * (-1 : K) ^ k *
      ∑ p ∈ Finset.waringTuples k,
        (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : K) *
          ∏ l ∈ Finset.Icc 1 k,
            (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K)) := by
  have h := congrArg (MvPolynomial.eval₂Hom (Rat.castHom K) x)
    (psum_eq_sum_waringTuples_rat σ ℚ hk)
  have h_lhs : MvPolynomial.eval₂Hom (Rat.castHom K) x (psum σ ℚ k) = ∑ i : σ, x i ^ k := by
    simp [psum]
  have h_esymm : ∀ l, MvPolynomial.eval₂Hom (Rat.castHom K) x (esymm σ ℚ l) =
      (Finset.univ.val.map x).esymm l := by
    intro l
    rw [eval₂Hom_eq_aeval_map, map_esymm σ ℚ l (Rat.castHom K), aeval_esymm_eq_multiset_esymm]
  rw [h_lhs] at h
  rw [h]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, Algebra.smul_def,
    algebraMap_eq]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_prod]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, eval₂Hom_C, Rat.coe_castHom, Rat.cast_inv,
    Rat.cast_natCast, h_esymm, div_eq_mul_inv]
  ring

end MvPolynomial

/-- **Girard--Waring power-sum formula** for any family `x : σ → K` over a characteristic-zero
field `K`:
`∑ i : σ, x i ^ k = k * (-1)^k * ∑ p ∈ waringTuples k, (∑ p_l - 1)! * ∏ (-e_l)^{p_l} / p_l!`. -/
theorem Finset.sum_pow_eq_sum_waringTuples_div {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    (x : σ → K) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i : σ, x i ^ k = (k : K) * (-1 : K) ^ k *
      ∑ p ∈ Finset.waringTuples k,
        (((∑ l ∈ Finset.Icc 1 k, p l - 1)! : K) *
          ∏ l ∈ Finset.Icc 1 k,
            (-(Finset.univ.val.map x).esymm l) ^ p l / ((p l)! : K)) :=
  MvPolynomial.aeval_psum_eq_sum_waringTuples_div x hk

end PaperLib
