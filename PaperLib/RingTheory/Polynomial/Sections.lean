module

public import Mathlib.Algebra.Polynomial.Expand

/-!
# Modulo-$h$ Polynomial Sections and Expansion Divisibility

Given a polynomial $p(X) = \sum_k a_k X^k \in R[X]$ over a semiring $R$, a modulus
$h \in \mathbb{N}$, and a residue index $s \in \mathbb{N}$, the $(h, s)$-section polynomial
`PaperLib.Polynomial.sectionPoly p h s` collects the coefficients of $p$ in the arithmetic
progression $q h + s$:
$$
  \mathcal{P}_{h,s}(X) = \sum_{q = 0}^{\lfloor \deg p / h \rfloor} a_{q h + s} X^q
  \qquad (h > 0),
$$
with the convention $\mathcal{P}_{0,s} = 0$. Over a commutative semiring $R$, every polynomial
admits a unique decomposition
$$
  p(X) = \sum_{s = 0}^{h - 1} X^s \, \mathcal{P}_{h,s}(X^h)
$$
into $h$ sections expanded by `Polynomial.expand R h`, and `expand R h g = g.comp (X ^ h)` divides
`p` if and only if `g` divides every section `sectionPoly p h s` for `0 ≤ s < h`.

## Main declarations

* `PaperLib.Polynomial.sectionPoly`: the $(h, s)$-section polynomial extracting coefficients at
  exponents `q * h + s`.
* `PaperLib.Polynomial.coeff_sectionPoly`: coefficient formula
  `(sectionPoly p h s).coeff q = p.coeff (q * h + s)` for `0 < h`.
* `PaperLib.Polynomial.sectionPoly_eq_sum_sub`: finite-sum expression up to `(m - s) / h` whenever
  `p.natDegree ≤ m` and `0 < h`.
* `PaperLib.Polynomial.natDegree_sectionPoly_le` and
  `PaperLib.Polynomial.natDegree_sectionPoly_eq_of_dvd`: sharp upper bound
  `(sectionPoly p h s).natDegree ≤ (p.natDegree - s) / h` and equality when `h ∣ p.natDegree - s`.
* `PaperLib.Polynomial.sum_X_pow_mul_expand_sectionPoly_eq`: reconstruction identity
  `∑ s ∈ Finset.range h, X ^ s * expand R h (sectionPoly p h s) = p`.
* `PaperLib.Polynomial.sectionPoly_sum_X_pow_mul_expand`,
  `PaperLib.Polynomial.sum_X_pow_mul_expand_inj`, and
  `PaperLib.Polynomial.eq_zero_of_sum_X_pow_mul_expand_eq_zero`: disjoint-support projection and
  uniqueness of section decompositions.
* `PaperLib.Polynomial.sectionPoly_expand_mul`: `R[X]`-linearity with respect to `expand R h g`.
* `PaperLib.Polynomial.expand_dvd_iff_forall_dvd_sectionPoly` and
  `PaperLib.Polynomial.comp_X_pow_dvd_iff_forall_dvd_sectionPoly`: the $h$-section divisibility
  criterion over any commutative semiring `R`.

## References

* Serge Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
* Richard P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511609589`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma lt_succ_div_mul {a h : ℕ} (hh : 0 < h) : a < (a / h + 1) * h := by
  have hdiv := Nat.div_add_mod a h
  have hmod := Nat.mod_lt a hh
  rw [add_mul, one_mul, mul_comm (a / h) h]
  omega

section Semiring

variable {R : Type*} [Semiring R]

/-- The modulo-`h` section polynomial at residue offset `s`: for `0 < h`, its `q`-th coefficient is
`p.coeff (q * h + s)`; for `h = 0`, it is defined to be `0`. -/
noncomputable def sectionPoly (p : R[X]) (h s : ℕ) : R[X] :=
  if h = 0 then 0
  else ∑ q ∈ Finset.range (p.natDegree / h + 1), C (p.coeff (q * h + s)) * X ^ q

/-- Unfolding identity for `PaperLib.Polynomial.sectionPoly`. -/
theorem sectionPoly_def (p : R[X]) (h s : ℕ) :
    sectionPoly p h s =
      if h = 0 then 0
      else ∑ q ∈ Finset.range (p.natDegree / h + 1), C (p.coeff (q * h + s)) * X ^ q := by
  rfl

@[simp]
theorem sectionPoly_zero_modulus (p : R[X]) (s : ℕ) : sectionPoly p 0 s = 0 := by
  simp [sectionPoly]

@[simp, grind =]
theorem coeff_sectionPoly {p : R[X]} {h s : ℕ} (hh : 0 < h) (q : ℕ) :
    (sectionPoly p h s).coeff q = p.coeff (q * h + s) := by
  simp only [sectionPoly, hh.ne', ↓reduceIte, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, ite_eq_left_iff, not_lt]
  intro hq
  symm
  apply coeff_eq_zero_of_natDegree_lt
  calc
    p.natDegree < (p.natDegree / h + 1) * h := lt_succ_div_mul hh
    _ ≤ q * h := Nat.mul_le_mul_right h hq
    _ ≤ q * h + s := Nat.le_add_right _ _

/-- When `0 < h` and `p.natDegree ≤ m`, the section polynomial `sectionPoly p h s` agrees with the
truncated sum up to `(m - s) / h`. -/
theorem sectionPoly_eq_sum_sub {p : R[X]} {h s m : ℕ} (hh : 0 < h) (hm : p.natDegree ≤ m) :
    sectionPoly p h s =
      ∑ q ∈ Finset.range ((m - s) / h + 1), C (p.coeff (q * h + s)) * X ^ q := by
  ext q
  rw [coeff_sectionPoly hh]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hq
  · rfl
  · rw [not_lt] at hq
    apply coeff_eq_zero_of_natDegree_lt
    by_cases hsm : s ≤ m
    · have hlt : m - s < ((m - s) / h + 1) * h := lt_succ_div_mul hh
      have hmul : ((m - s) / h + 1) * h ≤ q * h := Nat.mul_le_mul_right h hq
      omega
    · omega

/-- Every section at an offset strictly exceeding `p.natDegree` vanishes. -/
theorem sectionPoly_eq_zero_of_natDegree_lt {p : R[X]} {h s : ℕ} (hs : p.natDegree < s) :
    sectionPoly p h s = 0 := by
  rcases h.eq_zero_or_pos with rfl | hh
  · exact sectionPoly_zero_modulus p s
  · ext q
    rw [coeff_sectionPoly hh, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hs (Nat.le_add_left s (q * h)))

@[simp]
theorem sectionPoly_zero (h s : ℕ) : sectionPoly (0 : R[X]) h s = 0 := by
  rcases h.eq_zero_or_pos with rfl | hh
  · exact sectionPoly_zero_modulus 0 s
  · ext q
    simp [coeff_sectionPoly hh]

@[simp]
theorem sectionPoly_C (a : R) {h : ℕ} (hh : 0 < h) (s : ℕ) :
    sectionPoly (C a) h s = if s = 0 then C a else 0 := by
  ext q
  rw [coeff_sectionPoly hh]
  split_ifs with hs
  · subst hs
    rw [add_zero, coeff_C, coeff_C]
    simp [hh.ne']
  · rw [coeff_C, coeff_zero, ite_eq_right (by omega)]

@[simp]
theorem sectionPoly_one {h : ℕ} (hh : 0 < h) (s : ℕ) :
    sectionPoly (1 : R[X]) h s = if s = 0 then 1 else 0 := by
  simpa only [map_one] using sectionPoly_C (1 : R) hh s

@[simp]
theorem sectionPoly_one_modulus (p : R[X]) : sectionPoly p 1 0 = p := by
  ext q
  simp [coeff_sectionPoly Nat.one_pos]

@[simp]
theorem sectionPoly_add (p q : R[X]) (h s : ℕ) :
    sectionPoly (p + q) h s = sectionPoly p h s + sectionPoly q h s := by
  rcases h.eq_zero_or_pos with rfl | hh
  · simp
  · ext k
    simp [coeff_sectionPoly hh]

/-- Taking a modulo-`h` section commutes with finite sums. -/
theorem sectionPoly_sum {ι : Type*} (t : Finset ι) (f : ι → R[X]) (h s : ℕ) :
    sectionPoly (∑ i ∈ t, f i) h s = ∑ i ∈ t, sectionPoly (f i) h s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, sectionPoly_add, ih, Finset.sum_insert ha]

@[simp]
theorem sectionPoly_C_mul (a : R) (p : R[X]) (h s : ℕ) :
    sectionPoly (C a * p) h s = C a * sectionPoly p h s := by
  rcases h.eq_zero_or_pos with rfl | hh
  · simp
  · ext k
    simp [coeff_sectionPoly hh]

/-- Mapping polynomial coefficients along a ring homomorphism commutes with taking sections. -/
theorem map_sectionPoly {S : Type*} [Semiring S] (f : R →+* S) (p : R[X]) (h s : ℕ) :
    (sectionPoly p h s).map f = sectionPoly (p.map f) h s := by
  rcases h.eq_zero_or_pos with rfl | hh
  · simp
  · ext k
    simp [coeff_sectionPoly hh]

/-- The natural degree of the `(h, s)`-section of `p` is bounded above by
`(p.natDegree - s) / h`. -/
theorem natDegree_sectionPoly_le (p : R[X]) (h s : ℕ) :
    (sectionPoly p h s).natDegree ≤ (p.natDegree - s) / h := by
  rcases h.eq_zero_or_pos with rfl | hh
  · simp
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro q hq
    rw [coeff_sectionPoly hh]
    apply coeff_eq_zero_of_natDegree_lt
    by_cases hs : s ≤ p.natDegree
    · have hlt : p.natDegree - s < ((p.natDegree - s) / h + 1) * h := lt_succ_div_mul hh
      have hmul : ((p.natDegree - s) / h + 1) * h ≤ q * h := Nat.mul_le_mul_right h hq
      omega
    · omega

/-- For a nonzero polynomial `p`, if `s ≤ p.natDegree` and `h` divides `p.natDegree - s`, then the
leading coefficient of `p` appears at index `(p.natDegree - s) / h` in `sectionPoly p h s`, so
the degree bound `natDegree_sectionPoly_le` is attained with equality. -/
theorem natDegree_sectionPoly_eq_of_dvd {p : R[X]} {h s : ℕ} (hp : p ≠ 0) (hh : 0 < h)
    (hs : s ≤ p.natDegree) (hdvd : h ∣ p.natDegree - s) :
    (sectionPoly p h s).natDegree = (p.natDegree - s) / h := by
  apply le_antisymm (natDegree_sectionPoly_le p h s)
  apply le_natDegree_of_ne_zero
  rw [coeff_sectionPoly hh, Nat.div_mul_cancel hdvd, Nat.sub_add_cancel hs]
  exact leadingCoeff_ne_zero.mpr hp

end Semiring

section Ring

variable {R : Type*} [Ring R]

@[simp]
theorem sectionPoly_neg (p : R[X]) (h s : ℕ) : sectionPoly (-p) h s = -(sectionPoly p h s) := by
  rcases h.eq_zero_or_pos with rfl | hh
  · simp
  · ext k
    simp [coeff_sectionPoly hh]

@[simp]
theorem sectionPoly_sub (p q : R[X]) (h s : ℕ) :
    sectionPoly (p - q) h s = sectionPoly p h s - sectionPoly q h s := by
  rw [sub_eq_add_neg, sectionPoly_add, sectionPoly_neg, ← sub_eq_add_neg]

end Ring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- For `0 < h`, the `0`-th modulo-`h` section agrees with `Polynomial.contract`. -/
theorem sectionPoly_zero_eq_contract (p : R[X]) {h : ℕ} (hh : 0 < h) :
    sectionPoly p h 0 = p.contract h := by
  ext q
  rw [coeff_sectionPoly hh, add_zero, coeff_contract hh.ne']

/-- Reconstruction identity: for `0 < h`, every polynomial `p` equals the sum over `0 ≤ s < h` of
`X ^ s * expand R h (sectionPoly p h s)`. -/
theorem sum_X_pow_mul_expand_sectionPoly_eq (p : R[X]) {h : ℕ} (hh : 0 < h) :
    ∑ s ∈ Finset.range h, X ^ s * expand R h (sectionPoly p h s) = p := by
  ext n
  rw [finsetSum_coeff, Finset.sum_eq_single (n % h)]
  · rw [coeff_X_pow_mul', ite_eq_left (Nat.mod_le n h)]
    have hdiv : (n / h) * h + n % h = n := by
      rw [mul_comm]
      exact Nat.div_add_mod n h
    have hsub : n - n % h = (n / h) * h := by omega
    rw [hsub, coeff_expand_mul hh, coeff_sectionPoly hh, hdiv]
  · intro s hs hne
    rw [Finset.mem_range] at hs
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_expand hh, ite_eq_right]
      rintro ⟨k, hk⟩
      apply hne
      have hns : n = s + h * k := by omega
      rw [hns, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    · rfl
  · intro hmem
    exact (hmem (Finset.mem_range.mpr (Nat.mod_lt n hh))).elim

/-- Taking the `t`-th modulo-`h` section of `X ^ s * expand R h q` recovers `q` when `s = t` and
vanishes otherwise (for `s, t < h`). -/
theorem sectionPoly_X_pow_mul_expand {h s t : ℕ} (hs : s < h) (ht : t < h) (q : R[X]) :
    sectionPoly (X ^ s * expand R h q) h t = if s = t then q else 0 := by
  have hh : 0 < h := lt_of_le_of_lt (Nat.zero_le s) hs
  ext k
  rw [coeff_sectionPoly hh, coeff_X_pow_mul']
  split_ifs with hle hst hst
  · subst hst
    rw [Nat.add_sub_cancel, coeff_expand_mul hh]
  · rw [coeff_expand hh, coeff_zero, ite_eq_right]
    rintro ⟨d, hd⟩
    apply hst
    have heq : s + h * d = t + h * k := by
      have hsub := Nat.sub_add_cancel hle
      rw [mul_comm k h] at hsub hd
      omega
    have hmod := congrArg (· % h) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at hmod
    exact hmod
  · exfalso
    exact hle (hst ▸ Nat.le_add_left s (k * h))
  · simp

/-- Projecting a sum `∑ s ∈ Finset.range h, X ^ s * expand R h (f s)` onto its `t`-th modulo-`h`
section recovers `f t` for every `t < h`. -/
theorem sectionPoly_sum_X_pow_mul_expand {h t : ℕ} (ht : t < h) (f : ℕ → R[X]) :
    sectionPoly (∑ s ∈ Finset.range h, X ^ s * expand R h (f s)) h t = f t := by
  rw [sectionPoly_sum, Finset.sum_eq_single t]
  · rw [sectionPoly_X_pow_mul_expand ht ht, ite_eq_left rfl]
  · intro s hs hne
    rw [Finset.mem_range] at hs
    rw [sectionPoly_X_pow_mul_expand hs ht, ite_eq_right hne]
  · intro hmem
    exact (hmem (Finset.mem_range.mpr ht)).elim

/-- Uniqueness of modulo-`h` section decompositions: two families `f, g : ℕ → R[X]` with the same
reconstructed polynomial agree on all `s < h`. -/
theorem sum_X_pow_mul_expand_inj {h : ℕ} {f g : ℕ → R[X]}
    (hfg : ∑ s ∈ Finset.range h, X ^ s * expand R h (f s) =
      ∑ s ∈ Finset.range h, X ^ s * expand R h (g s)) :
    ∀ s < h, f s = g s := by
  intro s hs
  rw [← sectionPoly_sum_X_pow_mul_expand hs f, hfg, sectionPoly_sum_X_pow_mul_expand hs g]

/-- Disjoint-support vanishing: if `∑ s ∈ Finset.range h, X ^ s * expand R h (f s) = 0`, then
`f s = 0` for every `s < h`. -/
theorem eq_zero_of_sum_X_pow_mul_expand_eq_zero {h : ℕ} {f : ℕ → R[X]}
    (hf : ∑ s ∈ Finset.range h, X ^ s * expand R h (f s) = 0) :
    ∀ s < h, f s = 0 := by
  intro s hs
  rw [← sectionPoly_sum_X_pow_mul_expand hs f, hf, sectionPoly_zero]

/-- Multiplication by an `h`-expanded polynomial commutes with taking modulo-`h` sections for
`s < h`. -/
theorem sectionPoly_expand_mul {h s : ℕ} (hs : s < h) (g p : R[X]) :
    sectionPoly (expand R h g * p) h s = g * sectionPoly p h s := by
  have hh : 0 < h := lt_of_le_of_lt (Nat.zero_le s) hs
  have hmul : expand R h g * p =
      ∑ t ∈ Finset.range h, X ^ t * expand R h (g * sectionPoly p h t) := by
    conv_lhs => rw [← sum_X_pow_mul_expand_sectionPoly_eq p hh]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_mul, mul_left_comm]
  rw [hmul, sectionPoly_sum_X_pow_mul_expand hs]

/-- The $h$-section divisibility criterion over an arbitrary commutative semiring: for `0 < h`,
`expand R h g` divides `p` if and only if `g` divides every modulo-`h` section `sectionPoly p h s`
with `s ∈ Finset.range h`. -/
theorem expand_dvd_iff_forall_dvd_sectionPoly {h : ℕ} (hh : 0 < h) (g p : R[X]) :
    expand R h g ∣ p ↔ ∀ s ∈ Finset.range h, g ∣ sectionPoly p h s := by
  constructor
  · rintro ⟨t, rfl⟩ s hs
    rw [Finset.mem_range] at hs
    exact ⟨sectionPoly t h s, sectionPoly_expand_mul hs g t⟩
  · intro hdvd
    classical
    choose q hq using fun s ↦
      show ∃ r, s ∈ Finset.range h → sectionPoly p h s = g * r from
        if hs : s ∈ Finset.range h then (hdvd s hs).imp fun _ hr _ ↦ hr
        else ⟨0, fun h' ↦ (hs h').elim⟩
    refine ⟨∑ s ∈ Finset.range h, X ^ s * expand R h (q s), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [← sum_X_pow_mul_expand_sectionPoly_eq p hh]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hq s hs, map_mul, mul_left_comm]

/-- Composition form of the $h$-section divisibility criterion: for `0 < h`, `g.comp (X ^ h)`
divides `p` if and only if `g` divides `sectionPoly p h s` for every `s < h`. -/
theorem comp_X_pow_dvd_iff_forall_dvd_sectionPoly {h : ℕ} (hh : 0 < h) (g p : R[X]) :
    g.comp (X ^ h) ∣ p ↔ ∀ s < h, g ∣ sectionPoly p h s := by
  rw [← expand_eq_comp_X_pow, expand_dvd_iff_forall_dvd_sectionPoly hh]
  simp only [Finset.mem_range]

end CommSemiring

end PaperLib.Polynomial
