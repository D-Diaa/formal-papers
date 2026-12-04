module

public import PaperLib.RingTheory.MvPolynomial.WaringRank.Polarization

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorial.NatCast

/-!
# Positive-Characteristic Fischer Polarization and Tensor-to-Waring Rank Bounds

This module extends the explicit Glynn-indexed Fischer polarization decomposition and the
tensor-rank-to-Waring-rank inequality from characteristic zero to arbitrary fields `K` satisfying
`ringChar K = 0 ∨ d < ringChar K`, and proves sharpness of the characteristic threshold: when
`0 < ringChar K` and `ringChar K ≤ d`, the squarefree monomial `∏ i : Fin d, X i` admits no finite
degree-`d` Waring decomposition over `K`.

## Main declarations

* `PaperLib.MvPolynomial.prod_linearForms_eq_glynn_sum_of_ringChar`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_prod_linearForms_of_ringChar`,
  `PaperLib.MvPolynomial.waringRank_prod_linearForms_le_of_ringChar`,
  `PaperLib.MvPolynomial.waringRank_prod_X_le_of_ringChar`: explicit `2 ^ (d - 1)`-term
  Glynn-indexed Waring decomposition and Waring rank upper bound for products of `d` homogeneous
  linear forms over any field `K` with `ringChar K = 0 ∨ d < ringChar K`.
* `PaperLib.PiTensorProduct.hasWaringRankAtMost_toMvPolynomial_of_hasTensorRankAtMost_of_ringChar`,
  `PaperLib.PiTensorProduct.waringRank_toMvPolynomial_le_of_ringChar`,
  `PaperLib.PiTensorProduct.waringRank_rename_toMvPolynomial_le_of_ringChar`:
  tensor-rank-to-Waring-rank upper bound
  `waringRank d (toMvPolynomial K κ T) ≤ 2 ^ (d - 1) * tensorRank K _ T` whenever `1 ≤ d` and
  `ringChar K = 0 ∨ d < ringChar K`.
* `PaperLib.MvPolynomial.not_hasWaringRankAtMost_prod_X_of_ringChar_le`: sharpness of the
  characteristic hypothesis, showing that `∏ i : Fin d, X i` admits no degree-`d` Waring
  decomposition of any finite length when `0 < ringChar K` and `ringChar K ≤ d`.
* `PaperLib.MvPolynomial.X_zero_mul_X_one_mul_X_two_zmod_five_ne_zero`,
  `PaperLib.MvPolynomial.waringRank_prod_X_fin_three_zmod_five_le_four`,
  `PaperLib.MvPolynomial.not_exists_hasWaringRankAtMost_prod_X_zmod_three`: concrete finite-field
  witnesses over `ZMod 5` and `ZMod 3`.

## References

* I. Fischer, *Sums of Like Powers of Multivariate Linear Forms*, Math. Mag. (1994),
  `doi:10.1080/0025570x.1994.11996185`.
* D. G. Glynn, *The permanent of a square matrix*, European J. Combin. (2010),
  `doi:10.1016/j.ejc.2010.01.010`.
* A. Iarrobino and V. Kanev, *Power Sums, Gorenstein Algebras, and Determinantal Loci*,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/bfb0093426`.
* J. M. Landsberg, *Tensors: Geometry and Applications*, American Mathematical Society,
  Providence, RI, 2012, `doi:10.1090/gsm/128`.
* J. Jelisiejew, *An upper bound for the Waring rank of a form*, Arch. Math. (2014),
  `doi:10.1007/s00013-014-0632-6`.
* E. Carlini, E. Ventura, and C. Guo, *Real and complex Waring rank of reducible cubic forms*,
  J. Pure Appl. Algebra (2016), `doi:10.1016/j.jpaa.2016.05.007`.
-/

public section

open scoped TensorProduct

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Positive-Characteristic Fischer Polarization -/

section ProdLinearFormsRingChar

variable {σ K : Type*} [Field K]

private lemma two_pow_mul_factorial_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K) :
    ((2 ^ (d - 1) * d.factorial : K)) ≠ 0 := by
  rcases hchar with h0 | hlt
  · have : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp h0
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  · have : Fact (ringChar K).Prime :=
      ⟨CharP.char_is_prime_of_two_le K (ringChar K) (by omega)⟩
    have hpow : (2 : K) ^ (d - 1) ≠ 0 := by
      rcases eq_or_ne d 1 with rfl | hd1
      · simp
      · exact pow_ne_zero _ (Ring.two_ne_zero (by omega))
    exact mul_ne_zero hpow
      ((IsUnit.natCast_factorial_iff_of_charP (A := K) (ringChar K)).mpr hlt).ne_zero

/-- Over a field `K` with `ringChar K = 0` or `d < ringChar K`, for `1 ≤ d`, any product of `d`
polynomials in `MvPolynomial σ K` decomposes via Fischer's polarization identity into a
`Matrix.glynnIndexSet d` linear combination of `d`-th powers of signed sums. -/
theorem prod_linearForms_eq_glynn_sum_of_ringChar {d : ℕ} (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K) (l : Fin d → MvPolynomial σ K) :
    ∏ i : Fin d, l i =
      ∑ δ ∈ Matrix.glynnIndexSet d,
        C (((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, ((δ k : ℤ) : K)) *
          (∑ j : Fin d, C ((δ j : ℤ) : K) * l j) ^ d := by
  have hden : ((2 ^ (d - 1) * d.factorial : K)) ≠ 0 := two_pow_mul_factorial_ne_zero hd hchar
  have hfischer := Matrix.sum_glynnIndexSet_pow_eq (R := MvPolynomial σ K) hd l
  have hcast_prod : ∀ δ : Fin d → ℤˣ,
      (∏ k : Fin d, ((δ k : ℤ) : MvPolynomial σ K)) =
        C (∏ k : Fin d, ((δ k : ℤ) : K)) := fun δ ↦ by
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ ↦
      (map_intCast (C : K →+* MvPolynomial σ K) (δ k : ℤ)).symm
  have hcast_term : ∀ (δ : Fin d → ℤˣ) (j : Fin d),
      ((δ j : ℤ) : MvPolynomial σ K) * l j = C ((δ j : ℤ) : K) * l j := fun δ j ↦ by
    rw [← map_intCast (C : K →+* MvPolynomial σ K)]
  have hcast_den : ((2 ^ (d - 1) * d.factorial : MvPolynomial σ K)) =
      C (2 ^ (d - 1) * d.factorial : K) := by
    simp [map_mul, map_pow, map_ofNat, map_natCast]
  simp_rw [hcast_prod, hcast_term, hcast_den] at hfischer
  calc
    ∏ i : Fin d, l i
        = C ((2 ^ (d - 1) * d.factorial : K))⁻¹ *
            (C (2 ^ (d - 1) * d.factorial : K) * ∏ i : Fin d, l i) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hden, map_one, one_mul]
    _ = C ((2 ^ (d - 1) * d.factorial : K))⁻¹ *
          ∑ δ ∈ Matrix.glynnIndexSet d,
            C (∏ k : Fin d, ((δ k : ℤ) : K)) *
              (∑ j : Fin d, C ((δ j : ℤ) : K) * l j) ^ d := by
          rw [← hfischer]
    _ = ∑ δ ∈ Matrix.glynnIndexSet d,
          C (((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, ((δ k : ℤ) : K)) *
            (∑ j : Fin d, C ((δ j : ℤ) : K) * l j) ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [← mul_assoc, ← map_mul]

/-- Over a field `K` with `ringChar K = 0` or `d < ringChar K`, for `1 ≤ d`, the product of `d`
homogeneous linear forms in `MvPolynomial σ K` has degree-`d` Waring rank at most `2 ^ (d - 1)`. -/
theorem hasWaringRankAtMost_prod_linearForms_of_ringChar {d : ℕ} (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K)
    {l : Fin d → MvPolynomial σ K} (hl : ∀ i, (l i).IsHomogeneous 1) :
    HasWaringRankAtMost d (2 ^ (d - 1)) (∏ i : Fin d, l i) := by
  classical
  have hcard : Fintype.card (Matrix.glynnIndexSet d) = 2 ^ (d - 1) := by
    rw [Fintype.card_coe, Matrix.card_glynnIndexSet]
  let e : Fin (2 ^ (d - 1)) ≃ Matrix.glynnIndexSet d := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a ↦ ((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, (((e a).1 k : ℤ) : K),
    fun a ↦ ∑ j : Fin d, C (((e a).1 j : ℤ) : K) * l j, ?_, ?_⟩
  · intro a
    exact IsHomogeneous.sum _ _ _ fun j _ ↦ (hl j).C_mul _
  · rw [prod_linearForms_eq_glynn_sum_of_ringChar hd hchar l,
      ← Finset.sum_coe_sort (Matrix.glynnIndexSet d)]
    exact Equiv.sum_comp e fun δ ↦
      C (((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, ((δ.1 k : ℤ) : K)) *
        (∑ j : Fin d, C ((δ.1 j : ℤ) : K) * l j) ^ d

/-- Over a field `K` with `ringChar K = 0` or `d < ringChar K`, for `1 ≤ d`, the degree-`d` Waring
rank of a product of `d` homogeneous linear forms is at most `2 ^ (d - 1)`. -/
theorem waringRank_prod_linearForms_le_of_ringChar {d : ℕ} (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K)
    {l : Fin d → MvPolynomial σ K} (hl : ∀ i, (l i).IsHomogeneous 1) :
    waringRank d (∏ i : Fin d, l i) ≤ 2 ^ (d - 1) :=
  waringRank_le_of_hasWaringRankAtMost
    (hasWaringRankAtMost_prod_linearForms_of_ringChar hd hchar hl)

/-- Over a field `K` with `ringChar K = 0` or `d < ringChar K`, for `1 ≤ d`, the squarefree
monomial `∏ i : Fin d, X i` in `MvPolynomial (Fin d) K` has degree-`d` Waring rank at most
`2 ^ (d - 1)`. -/
theorem waringRank_prod_X_le_of_ringChar {d : ℕ} (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K) :
    waringRank d (∏ i : Fin d, (X i : MvPolynomial (Fin d) K)) ≤ 2 ^ (d - 1) :=
  waringRank_prod_linearForms_le_of_ringChar hd hchar fun i ↦ isHomogeneous_X K i

end ProdLinearFormsRingChar

/-! ### 2. Characteristic-Threshold Sharpness for Squarefree Monomials -/

section Sharpness

variable {K : Type*} [Field K]

private lemma prod_X_eq_monomial {K : Type*} [CommSemiring K] {ι σ : Type*}
    (s : Finset ι) (f : ι → σ) :
    (∏ j ∈ s, (X (f j) : MvPolynomial σ K)) =
      monomial (∑ j ∈ s, Finsupp.single (f j) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, X, monomial_mul_monomial, one_mul]

private lemma coeff_one_linearForm_pow {d : ℕ} {l : MvPolynomial (Fin d) K}
    (hl : l.IsHomogeneous 1) :
    (l ^ d).coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ (1 : ℕ))) =
      (d.factorial : K) * ∏ i : Fin d, l.coeff (Finsupp.single i 1) := by
  have hl_eq : l = ∑ i : Fin d, C (l.coeff (Finsupp.single i 1)) * X i := by
    ext m
    rw [coeff_sum]
    by_cases hm : Finsupp.weight (1 : Fin d → ℕ) m = 1
    · have hm_sum : ∑ i ∈ m.support, m i = 1 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hm
      have hsupp : m.support.card = 1 := by
        have hpos : 0 < m.support.card := by
          rw [Finset.card_pos]
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
          subst hemp
          simp at hm_sum
        by_contra hne
        have hge : 2 ≤ m.support.card := by omega
        have hsum : 2 ≤ ∑ i ∈ m.support, m i := by
          calc
            2 ≤ m.support.card := hge
            _ = ∑ _i ∈ m.support, 1 := by simp
            _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi ↦
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hsupp
      have hm_eq : m = Finsupp.single i₀ 1 := by
        have hsum : m i₀ = 1 := by
          rw [hi₀, Finset.sum_singleton] at hm_sum
          exact hm_sum
        ext j
        by_cases hj : j = i₀
        · subst hj; simpa using hsum
        · have hjnot : j ∉ m.support := by rw [hi₀]; simp [hj]
          rw [Finsupp.notMem_support_iff.mp hjnot, Finsupp.single_eq_of_ne hj]
      subst hm_eq
      rw [Finset.sum_eq_single i₀]
      · simp [coeff_C_mul, coeff_X]
      · intro j _ hji
        simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff, hji]
      · intro hi₀'
        exact absurd (Finset.mem_univ i₀) hi₀'
    · have hl0 : l.coeff m = 0 := by
        by_contra hne
        exact hm (hl hne)
      rw [hl0]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [coeff_C_mul, coeff_X]
      split_ifs with h
      · exfalso
        apply hm
        rw [← h]
        simp [Finsupp.weight_apply, Finsupp.sum]
      · simp
  let ones : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ (1 : ℕ))
  change (l ^ d).coeff ones = (d.factorial : K) * ∏ i : Fin d, l.coeff (Finsupp.single i 1)
  conv_lhs => rw [hl_eq, Finset.sum_pow', Fintype.piFinset_univ, coeff_sum]
  have hterm : ∀ f : Fin d → Fin d,
      (∏ j : Fin d, C (l.coeff (Finsupp.single (f j) 1)) * X (f j)).coeff ones =
        if Function.Bijective f then ∏ i : Fin d, l.coeff (Finsupp.single i 1) else 0 := by
    intro f
    rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, prod_X_eq_monomial, coeff_monomial]
    have hdeg_iff : (∑ j : Fin d, Finsupp.single (f j) 1) = ones ↔ Function.Bijective f := by
      rw [Finsupp.ext_iff]
      have hcount : ∀ i : Fin d,
          (∑ j : Fin d, Finsupp.single (f j) 1) i = (Finset.univ.filter fun j ↦ f j = i).card := by
        intro i
        rw [Finset.sum_apply', Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : f j = i
        · simp [h]
        · simp [h]
      constructor
      · intro h
        rw [Finite.injective_iff_bijective.symm]
        intro a b hab
        have h1 : (Finset.univ.filter fun j ↦ f j = f a).card = 1 := by
          rw [← hcount (f a), h (f a)]
          rfl
        have ha : a ∈ Finset.univ.filter (fun j ↦ f j = f a) := by simp
        have hb : b ∈ Finset.univ.filter (fun j ↦ f j = f a) := by simp [hab]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
        rw [hc, Finset.mem_singleton] at ha hb
        exact ha.trans hb.symm
      · intro hbij i
        rw [hcount i]
        obtain ⟨j₀, hj₀⟩ := hbij.2 i
        have hfilt : (Finset.univ.filter fun j ↦ f j = i) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj ↦ hbij.1 (hj.trans hj₀.symm), fun hj ↦ hj ▸ hj₀⟩
        rw [hfilt, Finset.card_singleton]
        rfl
    by_cases hbij : Function.Bijective f
    · have h1 : (∑ j : Fin d, Finsupp.single (f j) 1) = ones := hdeg_iff.mpr hbij
      simp only [h1, hbij, ↓reduceIte, mul_one]
      let e : Fin d ≃ Fin d := Equiv.ofBijective f hbij
      exact Fintype.prod_equiv e (fun j ↦ l.coeff (Finsupp.single (f j) 1))
        (fun i ↦ l.coeff (Finsupp.single i 1)) (fun _ ↦ rfl)
    · have h1 : (∑ j : Fin d, Finsupp.single (f j) 1) ≠ ones := fun h ↦ hbij (hdeg_iff.mp h)
      simp only [h1, hbij, ↓reduceIte, mul_zero]
  classical
  have hterm' :
      ∑ f : Fin d → Fin d,
        (∏ j : Fin d, C (l.coeff (Finsupp.single (f j) 1)) * X (f j)).coeff ones =
      ∑ f : Fin d → Fin d,
        if Function.Bijective f then ∏ i : Fin d, l.coeff (Finsupp.single i 1) else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by simp only [hterm f]
  rw [hterm', Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun f : Fin d → Fin d ↦ Function.Bijective f).card =
      d.factorial := by
    calc
      (Finset.univ.filter fun f : Fin d → Fin d ↦ Function.Bijective f).card
          = (Finset.univ : Finset (Equiv.Perm (Fin d))).card := by
        symm
        refine Finset.card_bij (fun (σ : Equiv.Perm (Fin d)) _ ↦ (σ : Fin d → Fin d))
          (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
          (fun _ _ _ _ h ↦ Equiv.coe_fn_injective h) fun f hf ↦ ?_
        exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
      _ = Fintype.card (Equiv.Perm (Fin d)) := Finset.card_univ
      _ = d.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard]

/-- Sharpness of the characteristic threshold `ringChar K = 0 ∨ d < ringChar K`: if `K` is a field
of positive characteristic `p = ringChar K ≤ d`, then the squarefree monomial
`∏ i : Fin d, X i` admits no finite degree-`d` Waring decomposition over `K`. -/
theorem not_hasWaringRankAtMost_prod_X_of_ringChar_le {d r : ℕ}
    (hpos : 0 < ringChar K) (hle : ringChar K ≤ d) :
    ¬ HasWaringRankAtMost d r (∏ i : Fin d, (X i : MvPolynomial (Fin d) K)) := by
  rintro ⟨c, l, hl, hsum⟩
  let ones : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ (1 : ℕ))
  have hfac0 : (d.factorial : K) = 0 := by
    have hdvd : ringChar K ∣ d.factorial := Nat.dvd_factorial hpos hle
    exact (CharP.cast_eq_zero_iff K (ringChar K) d.factorial).mpr hdvd
  have hlhs : (∑ a : Fin r, C (c a) * l a ^ d).coeff ones = 0 := by
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [coeff_C_mul, coeff_one_linearForm_pow (hl a), hfac0, zero_mul, mul_zero]
  have hrhs : (∏ i : Fin d, (X i : MvPolynomial (Fin d) K)).coeff ones = 1 := by
    have hsum_eq : (∑ j : Fin d, Finsupp.single j 1) = ones := by
      ext i
      rw [Finset.sum_apply', Finset.sum_eq_single i]
      · simp [ones]
      · intro j _ hji
        exact Finsupp.single_eq_of_ne (Ne.symm hji)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hprodX : (∏ i : Fin d, (X i : MvPolynomial (Fin d) K)) = monomial ones 1 := by
      rw [prod_X_eq_monomial, hsum_eq]
    rw [hprodX, coeff_monomial]
    simp
  have h01 : (0 : K) = 1 := by
    rw [← hlhs, hsum, hrhs]
  exact zero_ne_one h01

end Sharpness

end PaperLib.MvPolynomial

namespace PaperLib.PiTensorProduct

open _root_.PiTensorProduct

/-! ### 3. Positive-Characteristic Tensor-Rank-to-Waring-Rank Bridge -/

section RankBridgeRingChar

variable {K : Type*} [Field K]
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Finite (κ i)]

/-- Over a field `K` with `ringChar K = 0` or `d < ringChar K`, for `1 ≤ d`, if
`T : ⨂[K] i : Fin d, (κ i → K)` has tensor rank at most `r`, then `toMvPolynomial K κ T` has
degree-`d` Waring rank at most `2 ^ (d - 1) * r`. -/
theorem hasWaringRankAtMost_toMvPolynomial_of_hasTensorRankAtMost_of_ringChar (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K) {r : ℕ}
    {T : ⨂[K] i : Fin d, (κ i → K)}
    (hT : HasTensorRankAtMost K (fun i ↦ κ i → K) r T) :
    PaperLib.MvPolynomial.HasWaringRankAtMost d (2 ^ (d - 1) * r) (toMvPolynomial K κ T) := by
  rcases hT with ⟨f, rfl⟩
  rw [map_sum]
  have hmul : (∑ _a : Fin r, 2 ^ (d - 1)) = 2 ^ (d - 1) * r := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [← hmul]
  refine PaperLib.MvPolynomial.HasWaringRankAtMost.sum (d := d)
    (s := (Finset.univ : Finset (Fin r)))
    (f := fun a : Fin r ↦ toMvPolynomial K κ (⨂ₜ[K] i : Fin d, f a i))
    (r := fun _ : Fin r ↦ 2 ^ (d - 1)) fun a _ ↦ ?_
  rw [toMvPolynomial_tprod_eq_prod_slotLinearForm]
  exact PaperLib.MvPolynomial.hasWaringRankAtMost_prod_linearForms_of_ringChar hd hchar fun i ↦
    isHomogeneous_slotLinearForm i (f a i)

/-- Over a field `K` with `ringChar K = 0` or `d < ringChar K`, for `1 ≤ d`, the degree-`d` Waring
rank of `toMvPolynomial K κ T` is at most `2 ^ (d - 1)` times the tensor rank of `T`. -/
theorem waringRank_toMvPolynomial_le_of_ringChar (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K) (T : ⨂[K] i : Fin d, (κ i → K)) :
    PaperLib.MvPolynomial.waringRank d (toMvPolynomial K κ T) ≤
      2 ^ (d - 1) * tensorRank K (fun i ↦ κ i → K) T := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT : HasTensorRankAtMost K (fun i ↦ κ i → K) (tensorRank K (fun i ↦ κ i → K) T) T :=
    tensorRank_le_iff.mp le_rfl
  exact PaperLib.MvPolynomial.waringRank_le_of_hasWaringRankAtMost
    (hasWaringRankAtMost_toMvPolynomial_of_hasTensorRankAtMost_of_ringChar hd hchar hT)

/-- Over a field `K` with `ringChar K = 0` or `d < ringChar K`, for `1 ≤ d`, renaming variables
along any map `e : (Σ i : Fin d, κ i) → τ` preserves the upper bound
`waringRank d (rename e (toMvPolynomial K κ T)) ≤ 2 ^ (d - 1) * tensorRank K (fun i ↦ κ i → K) T`.
-/
theorem waringRank_rename_toMvPolynomial_le_of_ringChar {τ : Type*} (hd : 1 ≤ d)
    (hchar : ringChar K = 0 ∨ d < ringChar K)
    (e : (Σ i : Fin d, κ i) → τ) (T : ⨂[K] i : Fin d, (κ i → K)) :
    PaperLib.MvPolynomial.waringRank d
        (_root_.MvPolynomial.rename e (toMvPolynomial K κ T)) ≤
      2 ^ (d - 1) * tensorRank K (fun i ↦ κ i → K) T := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT : HasTensorRankAtMost K (fun i ↦ κ i → K) (tensorRank K (fun i ↦ κ i → K) T) T :=
    tensorRank_le_iff.mp le_rfl
  exact PaperLib.MvPolynomial.waringRank_le_of_hasWaringRankAtMost
    ((hasWaringRankAtMost_toMvPolynomial_of_hasTensorRankAtMost_of_ringChar hd hchar hT).rename e)

end RankBridgeRingChar

end PaperLib.PiTensorProduct

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 4. Concrete Finite-Field Witnesses -/

section Witnesses

/-- In `(ZMod 5)[X₀, X₁, X₂]`, the cubic monomial `X 0 * X 1 * X 2` is nonzero. -/
theorem X_zero_mul_X_one_mul_X_two_zmod_five_ne_zero :
    (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 5)) ≠ 0 := by
  intro h
  have hev := congrArg (eval fun _ : Fin 3 ↦ (1 : ZMod 5)) h
  exact absurd (by simpa using hev : (1 : ZMod 5) = 0) (by decide)

/-- In `(ZMod 5)[X₀, X₁, X₂]`, the cubic monomial `X 0 * X 1 * X 2` has degree-`3` Waring rank at
most `4`. -/
theorem waringRank_prod_X_fin_three_zmod_five_le_four :
    waringRank 3 (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 5)) ≤ 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hprod : (∏ i : Fin 3, (X i : MvPolynomial (Fin 3) (ZMod 5))) = X 0 * X 1 * X 2 := by
    rw [Fin.prod_univ_three]
  have hchar : ringChar (ZMod 5) = 0 ∨ 3 < ringChar (ZMod 5) := by
    rw [ZMod.ringChar_zmod_n]
    exact Or.inr (by decide)
  simpa [hprod] using
    waringRank_prod_X_le_of_ringChar (K := ZMod 5) (d := 3) (by decide : 1 ≤ 3) hchar

/-- In `(ZMod 3)[X₀, X₁, X₂]`, the cubic monomial `X 0 * X 1 * X 2` admits no finite degree-`3`
Waring decomposition, witnessing sharpness of `d < ringChar K`. -/
theorem not_exists_hasWaringRankAtMost_prod_X_zmod_three :
    ¬ ∃ r : ℕ, HasWaringRankAtMost 3 r
      (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hprod : (∏ i : Fin 3, (X i : MvPolynomial (Fin 3) (ZMod 3))) = X 0 * X 1 * X 2 := by
    rw [Fin.prod_univ_three]
  rintro ⟨r, hr⟩
  rw [← hprod] at hr
  exact not_hasWaringRankAtMost_prod_X_of_ringChar_le (K := ZMod 3) (d := 3) (r := r)
    (by rw [ZMod.ringChar_zmod_n]; decide) (by rw [ZMod.ringChar_zmod_n]) hr

end Witnesses

end PaperLib.MvPolynomial
