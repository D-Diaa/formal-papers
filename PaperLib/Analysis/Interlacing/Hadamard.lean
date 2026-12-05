module

public import PaperLib.Analysis.Interlacing.Basic

import PaperLib.Analysis.Interlacing.Wagner
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hadamard Products and Borel Transforms of Nonpositive Real-Rooted Polynomials

Defines the coefficientwise Hadamard product `Polynomial.hadamardProd` over any semiring and the
exponential Borel transform `Polynomial.borelTransform` over `ℝ`, and proves the strict
Garloff–Wagner Hadamard product theorem for nonpositive real-rooted polynomials:

1. **Hadamard product API**: algebraic properties (`hadamardProd_comm`, `hadamardProd_assoc`,
   bilinearity, scalar/monomial/$X$-shift laws, degree bounds, `hadamardProd_map`,
   `hadamardProd_eq_sum_range`, `eval_zero_hadamardProd`, `coeff_hadamardProd_nonneg`).
2. **Borel transform**: preserves `IsNonposRealRooted` and makes every nonzero root simple
   (`borelTransform_isNonposRealRooted`, `borelTransform_rootMultiplicity_le_one`), proved via a
   one-variable Rolle root-counting lemma for `C β * P + C c * P.derivative`.
3. **Strict Garloff–Wagner theorem**: if `p` and `q` are nonpositive real-rooted with
   `p.hadamardProd q ≠ 0`, then `p.hadamardProd q` is nonpositive real-rooted and every nonzero
   root is simple (`hadamardProd_isNonposRealRooted`, `hadamardProd_rootMultiplicity_le_one`,
   `hadamardProd_roots_nodup_of_eval_zero_ne_zero`, `hadamardProd_strict_garloff_wagner`).
4. **Non-vacuity and sharpness witnesses**: simple negative roots for `(X + 1)^2 ⊙ (X + 1)^2`,
   double root at `0` for `X^2 ⊙ X^2`, failure without real-rootedness for `(X^2 + 1) ⊙ (X^2 + 1)`,
   and failure for mixed-sign real-rooted factors `(X^2 - 1) ⊙ (X^2 - 1)`.

## Main declarations

- `Polynomial.hadamardProd`, `Polynomial.hadamardProd_def`, `Polynomial.coeff_hadamardProd`,
  `Polynomial.hadamardProd_comm`, `Polynomial.hadamardProd_assoc`,
  `Polynomial.hadamardProd_zero_left`, `Polynomial.hadamardProd_zero_right`,
  `Polynomial.hadamardProd_add_left`, `Polynomial.hadamardProd_add_right`,
  `Polynomial.hadamardProd_C_mul_left`, `Polynomial.hadamardProd_C_mul_right`,
  `Polynomial.hadamardProd_monomial_left`, `Polynomial.hadamardProd_monomial_right`,
  `Polynomial.hadamardProd_X_mul_X_mul`, `Polynomial.natDegree_hadamardProd_le_left`,
  `Polynomial.natDegree_hadamardProd_le_right`, `Polynomial.hadamardProd_map`,
  `Polynomial.hadamardProd_eq_sum_range`, `Polynomial.eval_zero_hadamardProd`,
  `Polynomial.coeff_hadamardProd_nonneg`
- `Polynomial.borelTransform`, `Polynomial.borelTransform_def`, `Polynomial.coeff_borelTransform`,
  `Polynomial.natDegree_borelTransform`, `Polynomial.borelTransform_ne_zero`,
  `Polynomial.borelTransform_isNonposRealRooted`,
  `Polynomial.borelTransform_rootMultiplicity_le_one`
- `Polynomial.hadamardProd_isNonposRealRooted`, `Polynomial.hadamardProd_rootMultiplicity_le_one`,
  `Polynomial.hadamardProd_roots_nodup_of_eval_zero_ne_zero`,
  `Polynomial.hadamardProd_strict_garloff_wagner`
- `Polynomial.hadamardProd_X_add_one_sq_witness`, `Polynomial.hadamardProd_X_sq_origin_sharpness`,
  `Polynomial.not_isPosLeadRealRooted_hadamardProd_X_sq_add_one`,
  `Polynomial.not_isPosLeadRealRooted_hadamardProd_X_sq_sub_one`
-/

@[expose] public section

namespace Polynomial

/-! ### Hadamard product of polynomials -/

section HadamardProd

/-- The coefficientwise Hadamard product of two polynomials `p, q : R[X]` over a semiring `R`. -/
noncomputable def hadamardProd {R : Type*} [Semiring R] (p q : R[X]) : R[X] :=
  ∑ k ∈ p.support ∩ q.support, monomial k (p.coeff k * q.coeff k)

lemma hadamardProd_def {R : Type*} [Semiring R] (p q : R[X]) :
    p.hadamardProd q = ∑ k ∈ p.support ∩ q.support, monomial k (p.coeff k * q.coeff k) := rfl

@[simp, grind =] lemma coeff_hadamardProd {R : Type*} [Semiring R] (p q : R[X]) (k : ℕ) :
    (p.hadamardProd q).coeff k = p.coeff k * q.coeff k := by
  classical
  rw [hadamardProd_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_inter,
    mem_support_iff]
  split_ifs with h
  · rfl
  · by_cases hp : p.coeff k = 0
    · simp [hp]
    · have hq : q.coeff k = 0 := by by_contra hq; exact h ⟨hp, hq⟩
      simp [hq]

/-- The Hadamard product is associative over any semiring. -/
lemma hadamardProd_assoc {R : Type*} [Semiring R] (p q r : R[X]) :
    (p.hadamardProd q).hadamardProd r = p.hadamardProd (q.hadamardProd r) := by
  ext k; simp [mul_assoc]

@[simp] lemma hadamardProd_zero_left {R : Type*} [Semiring R] (q : R[X]) :
    (0 : R[X]).hadamardProd q = 0 := by ext k; simp

@[simp] lemma hadamardProd_zero_right {R : Type*} [Semiring R] (p : R[X]) :
    p.hadamardProd 0 = 0 := by ext k; simp

lemma hadamardProd_add_left {R : Type*} [Semiring R] (p₁ p₂ q : R[X]) :
    (p₁ + p₂).hadamardProd q = p₁.hadamardProd q + p₂.hadamardProd q := by ext k; simp [add_mul]

lemma hadamardProd_add_right {R : Type*} [Semiring R] (p q₁ q₂ : R[X]) :
    p.hadamardProd (q₁ + q₂) = p.hadamardProd q₁ + p.hadamardProd q₂ := by ext k; simp [mul_add]

lemma hadamardProd_C_mul_left {R : Type*} [Semiring R] (a : R) (p q : R[X]) :
    (C a * p).hadamardProd q = C a * (p.hadamardProd q) := by ext k; simp [mul_assoc]

lemma hadamardProd_monomial_left {R : Type*} [Semiring R] (n : ℕ) (a : R) (q : R[X]) :
    (monomial n a).hadamardProd q = monomial n (a * q.coeff n) := by
  ext k
  simp only [coeff_hadamardProd, coeff_monomial, Finsupp.single_apply]
  split_ifs with h <;> simp [h]

lemma hadamardProd_monomial_right {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) (a : R) :
    p.hadamardProd (monomial n a) = monomial n (p.coeff n * a) := by
  ext k
  simp only [coeff_hadamardProd, coeff_monomial, Finsupp.single_apply]
  split_ifs with h <;> simp [h]

lemma hadamardProd_X_mul_X_mul {R : Type*} [Semiring R] (p q : R[X]) :
    (X * p).hadamardProd (X * q) = X * (p.hadamardProd q) := by
  ext k; cases k with | zero => simp | succ k => simp

lemma natDegree_hadamardProd_le_left {R : Type*} [Semiring R] (p q : R[X]) :
    (p.hadamardProd q).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_hadamardProd, coeff_eq_zero_of_natDegree_lt hk, zero_mul]

lemma natDegree_hadamardProd_le_right {R : Type*} [Semiring R] (p q : R[X]) :
    (p.hadamardProd q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_hadamardProd, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

lemma hadamardProd_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p q : R[X]) :
    (p.hadamardProd q).map f = (p.map f).hadamardProd (q.map f) := by ext k; simp [coeff_map]

lemma hadamardProd_eq_sum_range {R : Type*} [Semiring R] (p q : R[X]) :
    p.hadamardProd q = ∑ k ∈ Finset.range (min p.natDegree q.natDegree + 1),
      monomial k (p.coeff k * q.coeff k) := by
  ext n; rw [coeff_hadamardProd, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · by_cases hp : p.natDegree < n
    · rw [coeff_eq_zero_of_natDegree_lt hp, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < n by omega), mul_zero]

lemma eval_zero_hadamardProd {R : Type*} [Semiring R] (p q : R[X]) :
    (p.hadamardProd q).eval 0 = p.eval 0 * q.eval 0 := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    coeff_hadamardProd]

lemma coeff_hadamardProd_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R[X]} (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) :
    0 ≤ (p.hadamardProd q).coeff k := by rw [coeff_hadamardProd]; exact mul_nonneg (hp k) (hq k)

/-- The Hadamard product is commutative over any commutative semiring. -/
lemma hadamardProd_comm {R : Type*} [CommSemiring R] (p q : R[X]) :
    p.hadamardProd q = q.hadamardProd p := by ext k; simp [mul_comm]

lemma hadamardProd_C_mul_right {R : Type*} [CommSemiring R] (a : R) (p q : R[X]) :
    p.hadamardProd (C a * q) = C a * (p.hadamardProd q) := by
  rw [hadamardProd_comm, hadamardProd_C_mul_left, hadamardProd_comm]

end HadamardProd

/-! ### Borel transform -/

section BorelTransform

/-- The exponential Borel transform of a real polynomial `p = ∑ a_k X^k`, defined by
`p.borelTransform = ∑ (a_k / k!) X^k`. -/
noncomputable def borelTransform (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ p.support, monomial k (p.coeff k / (k.factorial : ℝ))

lemma borelTransform_def (p : ℝ[X]) :
    p.borelTransform = ∑ k ∈ p.support, monomial k (p.coeff k / (k.factorial : ℝ)) := rfl

@[simp, grind =] lemma coeff_borelTransform (p : ℝ[X]) (k : ℕ) :
    p.borelTransform.coeff k = p.coeff k / (k.factorial : ℝ) := by
  classical
  rw [borelTransform_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h; simp [h]

@[simp] lemma borelTransform_zero : (0 : ℝ[X]).borelTransform = 0 := by ext k; simp

lemma borelTransform_add (p q : ℝ[X]) :
    (p + q).borelTransform = p.borelTransform + q.borelTransform := by ext k; simp [add_div]

lemma borelTransform_C_mul (a : ℝ) (p : ℝ[X]) :
    (C a * p).borelTransform = C a * p.borelTransform := by ext k; simp [mul_div_assoc]

lemma natDegree_borelTransform (p : ℝ[X]) : p.borelTransform.natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_borelTransform, coeff_eq_zero_of_natDegree_lt hk, zero_div])
      (le_natDegree_of_ne_zero ?_)
    rw [coeff_borelTransform]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

lemma borelTransform_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : p.borelTransform ≠ 0 := fun h ↦ by
  have hlc := congrArg (fun r : ℝ[X] ↦ r.coeff p.natDegree) h
  rw [coeff_borelTransform, coeff_zero, div_eq_zero_iff] at hlc
  exact hlc.elim (leadingCoeff_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma derivative_borelTransform_X_mul (p : ℝ[X]) :
    derivative (X * p).borelTransform = p.borelTransform := by
  ext k; rw [coeff_derivative, coeff_borelTransform, coeff_X_mul, coeff_borelTransform,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma borelTransform_X_pow (r : ℕ) :
    (X ^ r : ℝ[X]).borelTransform = C (1 / (r.factorial : ℝ)) * X ^ r := by
  ext k; rw [coeff_borelTransform, coeff_C_mul, coeff_X_pow]; split_ifs with h <;> simp [h]

end BorelTransform

/-! ### One-variable Rolle root-counting lemmas and Borel transform regularity -/

section RolleAndBorel

private lemma exists_hasDerivAt_eq_zero_Ioi {f f' : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (ha0 : f a = 0) (htop : Filter.Tendsto f Filter.atTop (nhds 0))
    (hdiff : ∀ x > a, HasDerivAt f (f' x) x) : ∃ c > a, f' c = 0 := by
  have hpos : ∀ (g g' : ℝ → ℝ) (x₀ : ℝ), Continuous g → g a = 0 →
      Filter.Tendsto g Filter.atTop (nhds 0) → (∀ x > a, HasDerivAt g (g' x) x) →
      a < x₀ → 0 < g x₀ → ∃ c > a, g' c = 0 :=
    fun g g' x₀ hg hga hgtop hgdiff hx₀a hgt ↦ by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hgtop.eventually (gt_mem_nhds hgt))
      set b := max M (x₀ + 1); have hxb : x₀ < b := by linarith [le_max_right M (x₀ + 1)]
      obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (hx₀a.trans hxb).le) hg.continuousOn
      have hcge : g x₀ ≤ g c := hcmax ⟨hx₀a.le, hxb.le⟩
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 (fun h ↦ by linarith [h ▸ hcge]),
         lt_of_le_of_ne hcIcc.2 (fun h ↦ by linarith [h ▸ hcge, hM b (le_max_left M (x₀ + 1))])⟩
      exact ⟨c, hcIoo.1,
        (hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero (hgdiff c hcIoo.1)⟩
  by_cases hzero : ∀ x > a, f x = 0
  · exact ⟨a + 1, by linarith, (hdiff (a + 1) (by linarith)).unique
      ((hasDerivAt_const (a + 1) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) fun x hx ↦ hzero x hx))⟩
  · push Not at hzero; obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hc, hfc⟩ := hpos (fun x ↦ -f x) (fun x ↦ -f' x) x₀ hf.neg (by simp [ha0])
        (by simpa using htop.neg) (fun x hx ↦ (hdiff x hx).fun_neg) hx₀a (neg_pos.mpr hneg)
      exact ⟨c, hc, neg_eq_zero.mp hfc⟩
    · exact hpos f f' x₀ hf ha0 htop hdiff hx₀a hgt

private lemma tendsto_eval_mul_exp_neg_atTop (P : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (-a * x) * P.eval x) Filter.atTop (nhds 0) := by
  have heq : (fun x : ℝ ↦ Real.exp (-a * x) * P.eval x) = fun x ↦
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (P.coeff k / a ^ k) * ((a * x) ^ k * Real.exp (-(a * x))) := by
    funext x; rw [eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha' : a ^ k ≠ 0 := pow_ne_zero k ha.ne'; rw [mul_pow, neg_mul]; field_simp
  rw [heq]
  have hsum : Filter.Tendsto
      (fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        (P.coeff k / a ^ k) * ((a * x) ^ k * Real.exp (-(a * x))))
      Filter.atTop (nhds (∑ _k ∈ Finset.range (P.natDegree + 1), (0 : ℝ))) :=
    tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun k _ ↦ by
      simpa [Function.comp_def] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)).const_mul (P.coeff k / a ^ k)
  simpa using hsum

private lemma linearComb_derivative_ne_zero_and_deg {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0)
    {β c : K} (hβ : β ≠ 0) :
    C β * P + C c * derivative P ≠ 0 ∧
      (C β * P + C c * derivative P).natDegree = P.natDegree ∧
      (C β * P + C c * derivative P).leadingCoeff = β * P.leadingCoeff := by
  have hdegβ : (C β * P).natDegree = P.natDegree := natDegree_C_mul hβ
  have hlcβ : (C β * P).leadingCoeff = β * P.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
  by_cases h0 : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, add_zero]
    have hC0 : P.coeff 0 ≠ 0 := fun hc ↦ hP (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
    exact ⟨mul_ne_zero (C_ne_zero.mpr hβ) (C_ne_zero.mpr hC0),
      by rw [← map_mul, natDegree_C, natDegree_C],
      by rw [← map_mul, leadingCoeff_C, leadingCoeff_C]⟩
  · have hlt : (C c * derivative P).natDegree < (C β * P).natDegree := by
      rw [hdegβ]
      by_cases hd : derivative P = 0
      · simp [hd]; omega
      · exact (natDegree_C_mul_le c _).trans_lt (natDegree_derivative_lt h0)
    have hdeg_lt : (C c * derivative P).degree < (C β * P).degree := degree_lt_degree hlt
    have hne : C β * P + C c * derivative P ≠ 0 := fun hzero ↦ by
      have h1 : (C β * P).degree = (-(C c * derivative P)).degree := by
        rw [eq_neg_of_add_eq_zero_left hzero]
      rw [degree_neg] at h1; exact hdeg_lt.ne h1.symm
    exact ⟨hne, by rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdegβ],
      by rw [add_comm, leadingCoeff_add_of_degree_lt hdeg_lt, hlcβ]⟩

private lemma rootMultiplicity_linearComb_derivative {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (hP : P ≠ 0) {β c : K} (hc : c ≠ 0)
    (hne : C β * P + C c * derivative P ≠ 0) {r : K} (hr : P.eval r = 0) :
    (C β * P + C c * derivative P).rootMultiplicity r = P.rootMultiplicity r - 1 := by
  set m := P.rootMultiplicity r
  have hm : 1 ≤ m := Nat.succ_le_of_lt ((rootMultiplicity_pos hP).mpr hr)
  obtain ⟨Q, hPQ, hQr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP r
  have hQne : Q.eval r ≠ 0 := fun h0 ↦ hQr (dvd_iff_isRoot.mpr h0)
  have hP1 : C β * P + C c * derivative P = (X - C r) ^ (m - 1) *
      (C β * (X - C r) * Q + C c * (C (m : K) * Q + (X - C r) * derivative Q)) := by
    have hpow : (X - C r) ^ m = (X - C r) ^ (m - 1) * (X - C r) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hder : derivative ((X - C r) ^ m) = C (m : K) * (X - C r) ^ (m - 1) := by
      rw [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
        C_eq_natCast]
    rw [hPQ, derivative_mul, hder, hpow]; ring
  set R := C β * (X - C r) * Q + C c * (C (m : K) * Q + (X - C r) * derivative Q)
  have hRr : R.eval r ≠ 0 := by
    simp only [R, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, zero_mul,
      zero_add, add_zero]
    exact mul_ne_zero hc (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQne)
  rw [hP1, rootMultiplicity_mul (hP1 ▸ hne), rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero_iff.mpr fun hr0 ↦ (hRr hr0).elim, add_zero]

private lemma finset_sort_strict {s : Finset ℝ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i < j) :
    (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] :=
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Finset.pairwise_sort s (· ≤ ·)) _ _ hi hj hij)
    fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup s (· ≤ ·))).mp heq; omega

private lemma finset_sort_le_of_le {s : Finset ℝ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (s.sort (· ≤ ·))[i] ≤ (s.sort (· ≤ ·))[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    fun h ↦ (finset_sort_strict hi hj h).le

private lemma rolle_between_roots {s : Finset ℝ} {F F' : ℝ → ℝ} {P₁ : ℝ[X]}
    (hFcont : Continuous F) (hFderiv : ∀ x, HasDerivAt F (F' x) x)
    (hFzero : ∀ r ∈ s, F r = 0) (hF'zero : ∀ {x}, F' x = 0 → P₁.eval x = 0) :
    ∃ ym : Fin ((s.sort (· ≤ ·)).length - 1) → ℝ,
      (∀ i, ym i ∈ Set.Ioo (s.sort (· ≤ ·))[i.val] (s.sort (· ≤ ·))[i.val + 1]) ∧
      (∀ i, P₁.eval (ym i) = 0) ∧ Function.Injective ym ∧
      ∀ i, ym i ∉ s := by
  have hmid : ∀ i : Fin ((s.sort (· ≤ ·)).length - 1),
      ∃ y ∈ Set.Ioo (s.sort (· ≤ ·))[i.val] (s.sort (· ≤ ·))[i.val + 1], P₁.eval y = 0 := fun i ↦ by
    have hi : i.val < (s.sort (· ≤ ·)).length := by omega
    have hi1 : i.val + 1 < (s.sort (· ≤ ·)).length := by omega
    have h1 := hFzero (s.sort (· ≤ ·))[i.val] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have h2 := hFzero (s.sort (· ≤ ·))[i.val + 1]
      ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi1))
    obtain ⟨y, hy, hFy⟩ := exists_hasDerivAt_eq_zero
      (finset_sort_strict hi hi1 (by omega)) hFcont.continuousOn
      (h1.trans h2.symm) (fun t _ ↦ hFderiv t)
    exact ⟨y, hy, hF'zero hFy⟩
  choose ym hym_Ioo hym_root using hmid
  refine ⟨ym, hym_Ioo, hym_root, fun i j hij ↦ ?_, fun i hmem ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [finset_sort_le_of_le (s := s) (by omega) (by omega) (Nat.succ_le_of_lt hlt),
        (hym_Ioo i).2, (hym_Ioo j).1]
    · linarith [finset_sort_le_of_le (s := s) (by omega) (by omega) (Nat.succ_le_of_lt hgt),
        (hym_Ioo j).2, (hym_Ioo i).1]
  · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    rcases lt_or_ge j (i.val + 1) with hlt | hge
    · linarith [finset_sort_le_of_le (s := s) hj (by omega) (Nat.le_of_lt_succ hlt), (hym_Ioo i).1]
    · linarith [finset_sort_le_of_le (s := s) (by omega) hj hge, (hym_Ioo i).2]

private lemma sum_count_sub_one {P P₁ : ℝ[X]} (hP : P ≠ 0) (hspl : P.Splits)
    (hmult : ∀ r, P.eval r = 0 → P₁.rootMultiplicity r = P.rootMultiplicity r - 1) :
    ∑ r ∈ P.roots.toFinset, P₁.roots.count r = P.natDegree - P.roots.toFinset.card := by
  classical
  have h1 : ∀ r ∈ P.roots.toFinset, P₁.roots.count r + 1 = P.roots.count r := fun r hr ↦ by
    rw [count_roots, hmult r ((mem_roots hP).mp (Multiset.mem_toFinset.mp hr)), ← count_roots]
    have hpos : 1 ≤ P.roots.count r := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
    omega
  have h2 := Finset.sum_congr rfl h1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Multiset.toFinset_sum_count_eq, ← hspl.natDegree_eq_card_roots] at h2
  omega

private lemma root_counting_tight {P₁ : ℝ[X]} {s T : Finset ℝ} (hP₁ : P₁ ≠ 0)
    (hdisj : Disjoint s T) (hT : ∀ y ∈ T, P₁.eval y = 0)
    (hsum_eq : (∑ r ∈ s, P₁.roots.count r) + T.card = P₁.natDegree) :
    P₁.Splits ∧ (∀ y ∈ T, P₁.rootMultiplicity y = 1) ∧
      (∀ y, P₁.eval y = 0 → y ∈ s ∨ y ∈ T) := by
  classical
  have hT_sub : T ⊆ P₁.roots.toFinset := fun y hy ↦
    Multiset.mem_toFinset.mpr ((mem_roots hP₁).mpr (hT y hy))
  have hT_ge : T.card ≤ ∑ y ∈ T, P₁.roots.count y := by
    calc T.card = ∑ _y ∈ T, 1 := by simp
      _ ≤ ∑ y ∈ T, P₁.roots.count y := Finset.sum_le_sum fun y hy ↦
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hT_sub hy))
  have hs_le : ∑ r ∈ s, P₁.roots.count r = ∑ r ∈ s ∩ P₁.roots.toFinset, P₁.roots.count r := by
    refine (Finset.sum_subset Finset.inter_subset_left fun r hrs hnot ↦ ?_).symm
    exact Multiset.count_eq_zero_of_notMem fun hm ↦
      hnot (Finset.mem_inter.mpr ⟨hrs, Multiset.mem_toFinset.mpr hm⟩)
  have hU_sub : (s ∩ P₁.roots.toFinset) ∪ T ⊆ P₁.roots.toFinset :=
    Finset.union_subset Finset.inter_subset_right hT_sub
  have hU_eq : ∑ a ∈ (s ∩ P₁.roots.toFinset) ∪ T, P₁.roots.count a =
      (∑ r ∈ s, P₁.roots.count r) + ∑ y ∈ T, P₁.roots.count y := by
    rw [Finset.sum_union (hdisj.mono_left Finset.inter_subset_left), ← hs_le]
  have hcard_eq : P₁.roots.card = ∑ a ∈ P₁.roots.toFinset, P₁.roots.count a :=
    (Multiset.toFinset_sum_count_eq P₁.roots).symm
  have hle_tot : ∑ a ∈ (s ∩ P₁.roots.toFinset) ∪ T, P₁.roots.count a ≤ P₁.roots.card := by
    rw [hcard_eq]; exact Finset.sum_le_sum_of_subset hU_sub
  have hcard_le : P₁.roots.card ≤ P₁.natDegree := card_roots' P₁
  have hcard_deg : P₁.roots.card = P₁.natDegree := by omega
  have hT_eq : ∑ y ∈ T, P₁.roots.count y = T.card := by omega
  have hU_sum_eq : ∑ a ∈ (s ∩ P₁.roots.toFinset) ∪ T, P₁.roots.count a =
      ∑ a ∈ P₁.roots.toFinset, P₁.roots.count a := by omega
  refine ⟨splits_iff_card_roots.mpr hcard_deg, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hge1 : 1 ≤ P₁.roots.count y :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hT_sub hy))
    have hle1 : P₁.roots.count y ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hrest : (T.erase y).card ≤ ∑ z ∈ T.erase y, P₁.roots.count z := by
        calc (T.erase y).card = ∑ _z ∈ T.erase y, 1 := by simp
          _ ≤ ∑ z ∈ T.erase y, P₁.roots.count z := Finset.sum_le_sum fun z hz ↦
              Multiset.count_pos.mpr
                (Multiset.mem_toFinset.mp (hT_sub (Finset.mem_of_mem_erase hz)))
      have := Finset.add_sum_erase T (fun z ↦ P₁.roots.count z) hy
      have := Finset.card_erase_of_mem hy; omega
    rw [← count_roots]; omega
  · have hmem : y ∈ P₁.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hP₁).mpr hy)
    by_contra hnot
    have hnotU : y ∉ (s ∩ P₁.roots.toFinset) ∪ T := by
      simp only [Finset.mem_union, Finset.mem_inter]; tauto
    have hpos : 0 < P₁.roots.count y := Multiset.count_pos.mpr ((mem_roots hP₁).mpr hy)
    have hsum_ins := Finset.sum_le_sum_of_subset (f := fun a ↦ P₁.roots.count a)
      (Finset.insert_subset hmem hU_sub)
    rw [Finset.sum_insert hnotU] at hsum_ins; omega

private lemma rolle_linearComb_derivative {P : ℝ[X]} (hP : P ≠ 0) (hspl : P.Splits)
    {β c : ℝ} (hβ : 0 < β) (hc : c ≠ 0) :
    let P₁ := C β * P + C c * derivative P
    P₁ ≠ 0 ∧ P₁.natDegree = P.natDegree ∧ P₁.leadingCoeff = β * P.leadingCoeff ∧
      P₁.Splits ∧
      (∀ r, P.eval r = 0 → P₁.rootMultiplicity r = P.rootMultiplicity r - 1) ∧
      (∀ r, P.eval r ≠ 0 → P₁.rootMultiplicity r ≤ 1) ∧
      (0 < c → (∀ r ∈ P.roots, r ≤ 0) → ∀ r ∈ P₁.roots, r ≤ 0) := by
  classical
  set P₁ := C β * P + C c * derivative P
  obtain ⟨hP₁, hdeg, hlc⟩ := linearComb_derivative_ne_zero_and_deg hP hβ.ne' (c := c)
  have hmult : ∀ r, P.eval r = 0 → P₁.rootMultiplicity r = P.rootMultiplicity r - 1 :=
    fun r hr ↦ rootMultiplicity_linearComb_derivative hP hc hP₁ hr
  by_cases hs : P.roots.toFinset = ∅
  · have hroots0 : P.roots = 0 := Multiset.toFinset_eq_empty.mp hs
    have hdeg0 : P.natDegree = 0 := by
      rw [hspl.natDegree_eq_card_roots, hroots0, Multiset.card_zero]
    have hP1eq : P₁ = C β * P := by
      rw [show P₁ = C β * P + C c * derivative P from rfl,
        eq_C_of_natDegree_eq_zero hdeg0, derivative_C, mul_zero, add_zero]
    refine ⟨hP₁, hdeg, hlc, hP1eq ▸ (Splits.C β).mul hspl, hmult, fun r _ ↦ ?_, fun _ _ r hr ↦ ?_⟩
    · rw [hP1eq, rootMultiplicity_C_mul hβ.ne', rootMultiplicity_eq_zero_iff.mpr fun hr ↦ by
        have hmem := (mem_roots hP).mpr hr; rw [hroots0] at hmem
        exact (Multiset.notMem_zero r hmem).elim]
      exact Nat.zero_le 1
    · rw [hP1eq, roots_C_mul P hβ.ne', hroots0] at hr; exact (Multiset.notMem_zero r hr).elim
  · have hs_ne : P.roots.toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    have hLlen : (P.roots.toFinset.sort (· ≤ ·)).length = P.roots.toFinset.card :=
      Finset.length_sort _
    have hk_pos : 0 < (P.roots.toFinset.sort (· ≤ ·)).length := hLlen ▸ hs_ne.card_pos
    let F : ℝ → ℝ := fun x ↦ Real.exp (β / c * x) * P.eval x
    let F' : ℝ → ℝ := fun x ↦ Real.exp (β / c * x) / c * P₁.eval x
    have hFderiv : ∀ x, HasDerivAt F (F' x) x := fun x ↦ by
      have h1 : HasDerivAt (fun t ↦ Real.exp (β / c * t)) (Real.exp (β / c * x) * (β / c)) x :=
        (by simpa using (hasDerivAt_id x).const_mul (β / c) :
          HasDerivAt (fun t ↦ β / c * t) _ x).exp
      convert h1.mul (Polynomial.hasDerivAt P x) using 1
      simp only [F', P₁, eval_add, eval_mul, eval_C]; field_simp
    have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hFderiv x).continuousAt
    have hFzero : ∀ r ∈ P.roots.toFinset, F r = 0 := fun r hr ↦ by
      have h0 : P.eval r = 0 := (mem_roots hP).mp (Multiset.mem_toFinset.mp hr)
      simp [F, h0]
    have hF'zero : ∀ {x}, F' x = 0 → P₁.eval x = 0 := fun hx ↦
      (mul_eq_zero.mp hx).resolve_left (div_ne_zero (Real.exp_pos _).ne' hc)
    obtain ⟨ym, hym_Ioo, hym_root, hym_inj, hym_not_s⟩ :=
      rolle_between_roots hFcont hFderiv hFzero hF'zero
    have hextreme : ∃ y, y ∉ P.roots.toFinset ∧ P₁.eval y = 0 ∧
        (∀ i : Fin ((P.roots.toFinset.sort (· ≤ ·)).length - 1), y ≠ ym i) ∧
        (0 < c → y < (P.roots.toFinset.sort (· ≤ ·))[0]) := by
      rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · have hlast : (P.roots.toFinset.sort (· ≤ ·)).length - 1 <
            (P.roots.toFinset.sort (· ≤ ·)).length := by omega
        obtain ⟨y, hy_gt, hFy⟩ := exists_hasDerivAt_eq_zero_Ioi
          (a := (P.roots.toFinset.sort (· ≤ ·))[(P.roots.toFinset.sort (· ≤ ·)).length - 1]) hFcont
          (hFzero _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast)))
          (by simpa [F, neg_neg] using
            tendsto_eval_mul_exp_neg_atTop P (neg_pos.mpr (div_neg_of_pos_of_neg hβ hc_neg)))
          (fun x _ ↦ hFderiv x)
        refine ⟨y, fun hmem ↦ ?_, hF'zero hFy, fun i heq ↦ ?_, fun hcp ↦ by linarith⟩
        · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
          linarith [finset_sort_le_of_le (s := P.roots.toFinset) hj hlast
            (Nat.le_sub_one_of_lt hj)]
        · linarith [finset_sort_le_of_le (s := P.roots.toFinset) (by omega) hlast
            (show i.val + 1 ≤ (P.roots.toFinset.sort (· ≤ ·)).length - 1 by omega), (hym_Ioo i).2]
      · let G : ℝ → ℝ := fun t ↦ F (-t)
        have hGtop : Filter.Tendsto G Filter.atTop (nhds 0) := by
          have hGe : G = fun t ↦ Real.exp (-(β / c) * t) * (P.comp (-X)).eval t := by
            funext t; simp only [G, F, eval_comp, eval_neg, eval_X, mul_neg, neg_mul]
          rw [hGe]; exact tendsto_eval_mul_exp_neg_atTop (P.comp (-X)) (div_pos hβ hc_pos)
        have hGa : G (-(P.roots.toFinset.sort (· ≤ ·))[0]) = 0 := by
          change F (- -(P.roots.toFinset.sort (· ≤ ·))[0]) = 0; rw [neg_neg]
          exact hFzero _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk_pos))
        obtain ⟨t, ht_gt, hGt⟩ := exists_hasDerivAt_eq_zero_Ioi
          (a := -(P.roots.toFinset.sort (· ≤ ·))[0]) (hFcont.comp continuous_neg) hGa hGtop
          (fun x _ ↦ by
            simpa [G, Function.comp_def] using (hFderiv (-x)).comp x (hasDerivAt_id x).fun_neg)
        have hlt0 : -t < (P.roots.toFinset.sort (· ≤ ·))[0] := by linarith
        refine ⟨-t, fun hmem ↦ ?_, hF'zero (neg_eq_zero.mp hGt), fun i heq ↦ ?_, fun _ ↦ hlt0⟩
        · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hmem)
          linarith [finset_sort_le_of_le (s := P.roots.toFinset) hk_pos hj (Nat.zero_le j)]
        · linarith [finset_sort_le_of_le (s := P.roots.toFinset) hk_pos (by omega)
            (Nat.zero_le i.val), (hym_Ioo i).1]
    obtain ⟨ye, hye_not_s, hye_root, hye_ne_ym, hye_lt⟩ := hextreme
    set T := insert ye (Finset.univ.image ym)
    have hTcard : T.card = P.roots.toFinset.card := by
      rw [Finset.card_insert_of_notMem (fun hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩; exact hye_ne_ym i hi.symm),
        Finset.card_image_of_injective _ hym_inj, Finset.card_fin]; omega
    have hdisj : Disjoint P.roots.toFinset T := Finset.disjoint_right.mpr fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hmem
      · exact hye_not_s
      · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩; exact hym_not_s i
    have hTroot : ∀ y ∈ T, P₁.eval y = 0 := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hmem
      · exact hye_root
      · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩; exact hym_root i
    have hs_le_deg : P.roots.toFinset.card ≤ P.natDegree := by
      rw [hspl.natDegree_eq_card_roots]; exact Multiset.toFinset_card_le _
    obtain ⟨hspl₁, hTmult, hroots_sub⟩ := root_counting_tight hP₁ hdisj hTroot
      (by rw [sum_count_sub_one hP hspl hmult, hTcard, hdeg]; omega)
    refine ⟨hP₁, hdeg, hlc, hspl₁, hmult, fun r hrne ↦ ?_, fun hc_pos hnonpos r hr ↦ ?_⟩
    · by_cases hr1 : P₁.eval r = 0
      · rcases hroots_sub r hr1 with hrs | hrT
        · exact (hrne ((mem_roots hP).mp (Multiset.mem_toFinset.mp hrs))).elim
        · exact (hTmult r hrT).le
      · rw [rootMultiplicity_eq_zero_iff.mpr fun h0 ↦ (hr1 h0).elim]; exact Nat.zero_le 1
    · rcases hroots_sub r ((mem_roots hP₁).mp hr) with hrs | hrT
      · exact hnonpos r (Multiset.mem_toFinset.mp hrs)
      · rcases Finset.mem_insert.mp hrT with rfl | hmem
        · exact (hye_lt hc_pos).le.trans (hnonpos _
            (Multiset.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk_pos))))
        · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
          exact (hym_Ioo i).2.le.trans (hnonpos _ (Multiset.mem_toFinset.mp
            ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))))

private lemma rolle_derivative {P : ℝ[X]} (hP : P ≠ 0) (hspl : P.Splits)
    (hdeg : 1 ≤ P.natDegree) :
    derivative P ≠ 0 ∧ (derivative P).natDegree = P.natDegree - 1 ∧
      (0 < P.leadingCoeff → 0 < (derivative P).leadingCoeff) ∧ (derivative P).Splits ∧
      (∀ r, P.eval r = 0 → (derivative P).rootMultiplicity r = P.rootMultiplicity r - 1) ∧
      (∀ r, P.eval r ≠ 0 → (derivative P).rootMultiplicity r ≤ 1) ∧
      ((∀ r ∈ P.roots, r ≤ 0) →
        (∀ r ∈ (derivative P).roots, r ≤ 0) ∧ (P.eval 0 ≠ 0 → (derivative P).eval 0 ≠ 0)) := by
  classical
  have hcoeff_eq : (derivative P).coeff (P.natDegree - 1) = P.leadingCoeff * (P.natDegree : ℝ) := by
    rw [coeff_derivative, Nat.sub_add_cancel hdeg, Nat.cast_sub hdeg, Nat.cast_one, sub_add_cancel]
    rfl
  have hcoeff_ne : (derivative P).coeff (P.natDegree - 1) ≠ 0 := by
    rw [hcoeff_eq]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (Nat.cast_ne_zero.mpr (by omega))
  have hd_ne : derivative P ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  have hd_deg : (derivative P).natDegree = P.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le P) (le_natDegree_of_ne_zero hcoeff_ne)
  have hlc : 0 < P.leadingCoeff → 0 < (derivative P).leadingCoeff := fun hpos ↦ by
    rw [leadingCoeff, hd_deg, hcoeff_eq]; exact mul_pos hpos (Nat.cast_pos.mpr (by omega))
  have hmult : ∀ r, P.eval r = 0 → (derivative P).rootMultiplicity r = P.rootMultiplicity r - 1 :=
    fun r hr ↦ by
      have h := rootMultiplicity_linearComb_derivative (β := (0 : ℝ)) (c := 1) hP one_ne_zero
        (by simpa using hd_ne) hr
      simpa using h
  have hs_ne : P.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr fun h0 ↦ by
    have := hspl.natDegree_eq_card_roots; rw [h0, Multiset.card_zero] at this; omega
  obtain ⟨ym, hym_Ioo, hym_root, hym_inj, hym_not_s⟩ := rolle_between_roots (s := P.roots.toFinset)
    P.continuous (fun t ↦ Polynomial.hasDerivAt P t)
    (fun r hr ↦ (mem_roots hP).mp (Multiset.mem_toFinset.mp hr)) id
  set T := Finset.univ.image ym
  have hTcard : T.card = P.roots.toFinset.card - 1 := by
    rw [Finset.card_image_of_injective _ hym_inj, Finset.card_fin, Finset.length_sort]
  have hdisj : Disjoint P.roots.toFinset T := Finset.disjoint_right.mpr fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hym_not_s i
  have hTroot : ∀ y ∈ T, (derivative P).eval y = 0 := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hym_root i
  have hs_le_deg : P.roots.toFinset.card ≤ P.natDegree := by
    rw [hspl.natDegree_eq_card_roots]; exact Multiset.toFinset_card_le _
  have hs_pos : 1 ≤ P.roots.toFinset.card := hs_ne.card_pos
  obtain ⟨hspl₁, hTmult, hroots_sub⟩ := root_counting_tight hd_ne hdisj hTroot
    (by rw [sum_count_sub_one hP hspl hmult, hTcard, hd_deg]; omega)
  refine ⟨hd_ne, hd_deg, hlc, hspl₁, hmult, fun r hrne ↦ ?_,
    fun hnonpos ↦ ⟨fun r hr ↦ ?_, fun hP0 hd0 ↦ ?_⟩⟩
  · by_cases hr1 : (derivative P).eval r = 0
    · rcases hroots_sub r hr1 with hrs | hrT
      · exact (hrne ((mem_roots hP).mp (Multiset.mem_toFinset.mp hrs))).elim
      · exact (hTmult r hrT).le
    · rw [rootMultiplicity_eq_zero_iff.mpr fun h0 ↦ (hr1 h0).elim]; exact Nat.zero_le 1
  · rcases hroots_sub r ((mem_roots hd_ne).mp hr) with hrs | hrT
    · exact hnonpos r (Multiset.mem_toFinset.mp hrs)
    · rcases Finset.mem_image.mp hrT with ⟨i, _, rfl⟩
      exact (hym_Ioo i).2.le.trans (hnonpos _ (Multiset.mem_toFinset.mp
        ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))))
  · rcases hroots_sub 0 hd0 with h0s | h0T
    · exact hP0 ((mem_roots hP).mp (Multiset.mem_toFinset.mp h0s))
    · rcases Finset.mem_image.mp h0T with ⟨i, _, hi⟩
      have hi1 : i.val + 1 < (P.roots.toFinset.sort (· ≤ ·)).length := by omega
      have hlt : (0 : ℝ) < (P.roots.toFinset.sort (· ≤ ·))[i.val + 1] := hi ▸ (hym_Ioo i).2
      linarith [hnonpos (P.roots.toFinset.sort (· ≤ ·))[i.val + 1] (Multiset.mem_toFinset.mp
        ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi1)))]

private lemma borelTransform_X_pow_mul_prod (s : Multiset ℝ) (hs : ∀ α ∈ s, 0 ≤ α) :
    ∀ r : ℕ,
      let f := (X ^ r * (s.map fun α ↦ X + C α).prod).borelTransform
      f.IsNonposRealRooted ∧ ∀ x ≠ 0, f.rootMultiplicity x ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro r
    rw [show (X ^ r * ((0 : Multiset ℝ).map fun α ↦ X + C α).prod).borelTransform =
        C (1 / (r.factorial : ℝ)) * X ^ r by simpa using borelTransform_X_pow r]
    have hc : 0 < 1 / (r.factorial : ℝ) := by positivity
    have hX : (X ^ r : ℝ[X]).IsNonposRealRooted := ⟨⟨Splits.pow Splits.X r, by simp⟩, fun x hx ↦ by
      rw [roots_pow, Multiset.mem_nsmul] at hx; simp [roots_X] at hx; linarith⟩
    refine ⟨isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hc) hX, fun x hx ↦ ?_⟩
    rw [rootMultiplicity_C_mul hc.ne', rootMultiplicity_eq_zero_iff.mpr fun hr ↦
      (pow_ne_zero r hx (by simpa [IsRoot.def] using hr)).elim]
    exact Nat.zero_le 1
  | cons α s ih =>
    intro r
    obtain ⟨hP_nr, hP_mult⟩ := ih (fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)) (r + 1)
    set g := X ^ r * (s.map fun β ↦ X + C β).prod
    set P := (X ^ (r + 1) * (s.map fun β ↦ X + C β).prod).borelTransform
    have hXg : X ^ (r + 1) * (s.map fun β ↦ X + C β).prod = X * g := by
      simp [g, pow_succ, mul_assoc, mul_left_comm]
    have hstep : (X ^ r * ((α ::ₘ s).map fun β ↦ X + C β).prod).borelTransform =
        C 1 * P + C α * derivative P := by
      have hpoly : X ^ r * ((α ::ₘ s).map fun β ↦ X + C β).prod = X * g + C α * g := by
        simp [g, Multiset.map_cons, Multiset.prod_cons]; ring
      have hderP : derivative P = g.borelTransform := by
        rw [show P = (X * g).borelTransform from congrArg borelTransform hXg,
          derivative_borelTransform_X_mul]
      rw [hpoly, borelTransform_add, borelTransform_C_mul, ← hXg, map_one, one_mul, hderP]
    rw [hstep]
    rcases eq_or_lt_of_le (hs α (Multiset.mem_cons_self α s)) with rfl | hα_pos
    · rw [map_zero, zero_mul, add_zero, map_one, one_mul]; exact ⟨hP_nr, hP_mult⟩
    · obtain ⟨_, _, hlc, hspl₁, hmult_r, hmult_nr, hnonpos⟩ :=
        rolle_linearComb_derivative hP_nr.ne_zero hP_nr.splits zero_lt_one hα_pos.ne'
      refine ⟨⟨⟨hspl₁, by rw [hlc, one_mul]; exact hP_nr.leadingCoeff_pos⟩,
        hnonpos hα_pos fun x hx ↦ hP_nr.root_le_zero hx⟩, fun x hx ↦ ?_⟩
      by_cases hPx : P.eval x = 0
      · rw [hmult_r x hPx]; have := hP_mult x hx; omega
      · exact hmult_nr x hPx

private lemma borelTransform_regularity {p : ℝ[X]} (hp : p.IsNonposRealRooted) :
    p.borelTransform.IsNonposRealRooted ∧ ∀ r ≠ 0, p.borelTransform.rootMultiplicity r ≤ 1 := by
  set s := p.roots.map Neg.neg
  have hp_eq : p = C p.leadingCoeff * (X ^ 0 * (s.map fun α ↦ X + C α).prod) := by
    conv_lhs => rw [hp.splits.eq_prod_roots]
    simp only [pow_zero, one_mul, s, Multiset.map_map, Function.comp_def, map_neg, sub_eq_add_neg]
  have hs : ∀ α ∈ s, 0 ≤ α := fun α hα ↦ by
    rcases Multiset.mem_map.mp hα with ⟨r, hr, rfl⟩; linarith [hp.root_le_zero hr]
  obtain ⟨h1, h2⟩ := borelTransform_X_pow_mul_prod s hs 0
  rw [hp_eq, borelTransform_C_mul]
  exact ⟨isNonposRealRooted_mul (isNonposRealRooted_C_of_pos hp.leadingCoeff_pos) h1,
    fun r hr ↦ by rw [rootMultiplicity_C_mul hp.leadingCoeff_pos.ne']; exact h2 r hr⟩

/-- The Borel transform of a nonpositive real-rooted polynomial is nonpositive real-rooted. -/
theorem borelTransform_isNonposRealRooted {p : ℝ[X]} (hp : p.IsNonposRealRooted) :
    p.borelTransform.IsNonposRealRooted := (borelTransform_regularity hp).1

/-- Every nonzero root of the Borel transform of a nonpositive real-rooted polynomial has
multiplicity at most `1`. -/
theorem borelTransform_rootMultiplicity_le_one {p : ℝ[X]} (hp : p.IsNonposRealRooted)
    {r : ℝ} (hr : r ≠ 0) : p.borelTransform.rootMultiplicity r ≤ 1 :=
  (borelTransform_regularity hp).2 r hr

end RolleAndBorel

/-! ### Differential operator bridge and real-rootedness of Hadamard products -/

section HadamardRealRooted

private lemma eval_zero_iterate_derivative {R : Type*} [CommRing R] (f : R[X]) (k : ℕ) :
    (derivative^[k] f).eval 0 = (k.factorial : R) * f.coeff k := by
  induction k generalizing f with
  | zero => simp [← coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_derivative, Nat.factorial_succ]; push_cast; ring

private noncomputable def diffOp {R : Type*} [CommRing R] [Algebra ℝ R]
    (q : ℝ[X]) (c : R) (f : R[X]) : R[X] :=
  ∑ k ∈ q.support, C (algebraMap ℝ R (q.coeff k) * c ^ k) * derivative^[k] f

private lemma diffOp_add {R : Type*} [CommRing R] [Algebra ℝ R]
    (q₁ q₂ : ℝ[X]) (c : R) (f : R[X]) :
    diffOp (q₁ + q₂) c f = diffOp q₁ c f + diffOp q₂ c f := by
  classical
  have hrew : ∀ p : ℝ[X], p.support ⊆ q₁.support ∪ q₂.support →
      diffOp p c f = ∑ k ∈ q₁.support ∪ q₂.support,
        C (algebraMap ℝ R (p.coeff k) * c ^ k) * derivative^[k] f :=
    fun p hp ↦ Finset.sum_subset hp fun k _ hk ↦ by simp [notMem_support_iff.mp hk]
  rw [hrew (q₁ + q₂) support_add, hrew q₁ Finset.subset_union_left,
    hrew q₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_add, map_add, add_mul, map_add, add_mul]

private lemma diffOp_monomial {R : Type*} [CommRing R] [Algebra ℝ R]
    (n : ℕ) (a : ℝ) (c : R) (f : R[X]) :
    diffOp (monomial n a) c f = C (algebraMap ℝ R a * c ^ n) * derivative^[n] f := by
  by_cases ha : a = 0 <;> simp [diffOp, ha, support_monomial]

private lemma diffOp_C {R : Type*} [CommRing R] [Algebra ℝ R] (a : ℝ) (c : R) (f : R[X]) :
    diffOp (C a) c f = C (algebraMap ℝ R a) * f := by
  rw [← monomial_zero_left, diffOp_monomial]; simp

private lemma diffOp_X {R : Type*} [CommRing R] [Algebra ℝ R] (c : R) (f : R[X]) :
    diffOp X c f = C c * derivative f := by
  rw [← monomial_one_one_eq_X, diffOp_monomial]; simp

private lemma diffOp_X_pow {R : Type*} [CommRing R] [Algebra ℝ R] (n : ℕ) (c : R) (f : R[X]) :
    diffOp (X ^ n) c f = C (c ^ n) * derivative^[n] f := by
  rw [← monomial_one_right_eq_X_pow, diffOp_monomial]; simp

private lemma diffOp_C_mul_right {R : Type*} [CommRing R] [Algebra ℝ R]
    (q : ℝ[X]) (c a : R) (f : R[X]) : diffOp q c (C a * f) = C a * diffOp q c f := by
  simp only [diffOp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_derivative_C_mul]; ring

private lemma diffOp_mul {R : Type*} [CommRing R] [Algebra ℝ R]
    (q₁ q₂ : ℝ[X]) (c : R) (f : R[X]) :
    diffOp (q₁ * q₂) c f = diffOp q₁ c (diffOp q₂ c f) := by
  have hadd_f : ∀ q : ℝ[X], ∀ g₁ g₂ : R[X],
      diffOp q c (g₁ + g₂) = diffOp q c g₁ + diffOp q c g₂ := fun q g₁ g₂ ↦ by
    simp only [diffOp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd : ∀ m, derivative^[m] (g₁ + g₂) = derivative^[m] g₁ + derivative^[m] g₂ := fun m ↦ by
      induction m with | zero => rfl | succ m ih =>
        rw [Function.iterate_succ_apply', ih, derivative_add,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hd k, mul_add]
  induction q₁ using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [add_mul, diffOp_add, diffOp_add, ih₁, ih₂]
  | monomial n a =>
    induction q₂ using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => rw [mul_add, diffOp_add, diffOp_add, hadd_f, ih₁, ih₂]
    | monomial m b =>
      rw [monomial_mul_monomial, diffOp_monomial, diffOp_monomial, diffOp_monomial,
        iterate_derivative_C_mul, ← Function.iterate_add_apply, ← mul_assoc]
      congr 1; simp only [map_mul, pow_add]; ring

private lemma eval_zero_diffOp_borelTransform {R : Type*} [CommRing R] [Algebra ℝ R]
    (p q : ℝ[X]) (c : R) :
    (diffOp q c (p.borelTransform.map (algebraMap ℝ R))).eval 0 = aeval c (p.hadamardProd q) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => rw [diffOp_add, eval_add, ih₁, ih₂, hadamardProd_add_right, map_add]
  | monomial n a =>
    rw [diffOp_monomial, eval_mul, eval_C, eval_zero_iterate_derivative, coeff_map,
      coeff_borelTransform, hadamardProd_monomial_right, aeval_monomial]
    have hmul : (n.factorial : R) * algebraMap ℝ R (p.coeff n / (n.factorial : ℝ)) =
        algebraMap ℝ R (p.coeff n) := by
      rw [← map_natCast (algebraMap ℝ R), ← map_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    rw [hmul, map_mul]; ring

private lemma rootMultiplicity_zero_borelTransform (p : ℝ[X]) :
    p.borelTransform.rootMultiplicity 0 = p.rootMultiplicity 0 := by
  by_cases hp : p = 0
  · simp [hp]
  · refine le_antisymm ?_ ?_
    · rw [le_rootMultiplicity_iff hp, map_zero, sub_zero, X_pow_dvd_iff]
      intro d hd
      have h0 :=
        (X_pow_dvd_iff.mp (by simpa using pow_rootMultiplicity_dvd p.borelTransform 0)) d hd
      rw [coeff_borelTransform, div_eq_zero_iff] at h0
      exact h0.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    · rw [le_rootMultiplicity_iff (borelTransform_ne_zero hp), map_zero, sub_zero, X_pow_dvd_iff]
      intro d hd; simp [(X_pow_dvd_iff.mp (by simpa using pow_rootMultiplicity_dvd p 0)) d hd]

private lemma iterate_derivative_borel_props {h : ℝ[X]} (hh : h.IsNonposRealRooted)
    (hmult : ∀ r ≠ 0, h.rootMultiplicity r ≤ 1) :
    ∀ s ≤ h.natDegree,
      let hs := derivative^[s] h
      hs.IsPosLeadRealRooted ∧ hs.natDegree = h.natDegree - s ∧
        (∀ r ∈ hs.roots, r ≤ 0) ∧ (∀ r ≠ 0, hs.rootMultiplicity r ≤ 1) ∧
        hs.rootMultiplicity 0 = h.rootMultiplicity 0 - s := by
  intro s; induction s with
  | zero => intro _; exact ⟨hh.1, by simp, fun r hr ↦ hh.root_le_zero hr, hmult, by simp⟩
  | succ s ih =>
    intro hle
    obtain ⟨hpos, hdeg, hnp, hmr, hm0⟩ := ih (Nat.le_of_succ_le hle)
    obtain ⟨_, hdeg', hlc', hspl', hmr_eq, hmr_ne, hnp'⟩ :=
      rolle_derivative hpos.ne_zero hpos.splits (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨⟨hspl', hlc' hpos.leadingCoeff_pos⟩, by omega, (hnp' hnp).1, fun r hr ↦ ?_, ?_⟩
    · by_cases hev : (derivative^[s] h).eval r = 0
      · rw [hmr_eq r hev]; have := hmr r hr; omega
      · exact hmr_ne r hev
    · by_cases hev : (derivative^[s] h).eval 0 = 0
      · rw [hmr_eq 0 hev, hm0, Nat.sub_sub]
      · have h0 : (derivative^[s] h).rootMultiplicity 0 = 0 :=
          rootMultiplicity_eq_zero_iff.mpr fun h0 ↦ (hev h0).elim
        rw [h0] at hm0
        rw [show h.rootMultiplicity 0 - (s + 1) = 0 by omega,
          rootMultiplicity_eq_zero_iff.mpr fun hd0 ↦ ((hnp' hnp).2 hev hd0).elim]

private lemma hadamardProd_factor_data {p q : ℝ[X]} (hp : p.IsNonposRealRooted)
    (hq : q.IsNonposRealRooted) (hne : p.hadamardProd q ≠ 0) :
    ∃ (s : ℕ) (M : Multiset ℝ),
      (∀ β ∈ M, 0 < β) ∧
      q = C q.leadingCoeff * ((M.map fun β ↦ X + C β).prod * X ^ s) ∧
      (derivative^[s] p.borelTransform).IsPosLeadRealRooted ∧
      (∀ r ≠ 0, (derivative^[s] p.borelTransform).rootMultiplicity r ≤ 1) ∧
      (derivative^[s] p.borelTransform).rootMultiplicity 0 ≤ M.card := by
  classical
  set s := q.rootMultiplicity 0
  set M := (q.roots.filter (0 ≠ ·)).map Neg.neg
  have hMpos : ∀ β ∈ M, 0 < β := fun β hβ ↦ by
    rcases Multiset.mem_map.mp hβ with ⟨r, hr, rfl⟩
    rcases Multiset.mem_filter.mp hr with ⟨hrm, hr0⟩
    linarith [lt_of_le_of_ne (hq.root_le_zero hrm) hr0.symm]
  have hsplit : q.roots = q.roots.filter (0 = ·) + q.roots.filter (0 ≠ ·) :=
    (Multiset.filter_add_not (0 = ·) q.roots).symm
  have hfilt0 : q.roots.filter (0 = ·) = Multiset.replicate s 0 := by
    rw [Multiset.filter_eq, count_roots]
  have hqdeg : q.natDegree = s + M.card := by
    rw [hq.splits.natDegree_eq_card_roots, hsplit, Multiset.card_add, hfilt0,
      Multiset.card_replicate, Multiset.card_map]
  have hqfac : q = C q.leadingCoeff * ((M.map fun β ↦ X + C β).prod * X ^ s) := by
    conv_lhs => rw [hq.splits.eq_prod_roots, hsplit, Multiset.map_add, Multiset.prod_add, hfilt0]
    simp only [Multiset.map_replicate, Multiset.prod_replicate, map_zero, M, Multiset.map_map,
      Function.comp_def, map_neg, sub_eq_add_neg]
    simp [mul_comm (X ^ s)]
  obtain ⟨k, hk⟩ : ∃ k, (p.hadamardProd q).coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by ext k; rw [hall k, coeff_zero])
  rw [coeff_hadamardProd] at hk
  have hk_le_p : k ≤ p.natDegree := le_natDegree_of_ne_zero (left_ne_zero_of_mul hk)
  have hk_le_q : k ≤ q.natDegree := le_natDegree_of_ne_zero (right_ne_zero_of_mul hk)
  have hs_le_k : s ≤ k := by
    by_contra hlt; push Not at hlt
    exact right_ne_zero_of_mul hk
      ((X_pow_dvd_iff.mp (by simpa [s] using pow_rootMultiplicity_dvd q 0)) k hlt)
  have hp0_le_k : p.rootMultiplicity 0 ≤ k := by
    by_contra hlt; push Not at hlt
    exact left_ne_zero_of_mul hk
      ((X_pow_dvd_iff.mp (by simpa using pow_rootMultiplicity_dvd p 0)) k hlt)
  obtain ⟨hhs_pos, _, _, hhs_mult, hhs_m0⟩ :=
    iterate_derivative_borel_props (borelTransform_isNonposRealRooted hp)
      (fun r hr ↦ borelTransform_rootMultiplicity_le_one hp hr) s
      (by rw [natDegree_borelTransform]; omega)
  refine ⟨s, M, hMpos, hqfac, hhs_pos, hhs_mult, ?_⟩
  rw [hhs_m0, rootMultiplicity_zero_borelTransform]; omega

private lemma eval_derivative_div_eq_sum_inv {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0)
    (hspl : P.Splits) {y : K} (hy : P.eval y ≠ 0) :
    (derivative P).eval y / P.eval y = (P.roots.map fun r ↦ (y - r)⁻¹).sum := by
  have hprod : ∀ (a : K) (s : Multiset K), a ≠ 0 →
      (C a * (s.map fun r ↦ X - C r).prod).eval y ≠ 0 →
      (derivative (C a * (s.map fun r ↦ X - C r).prod)).eval y /
        (C a * (s.map fun r ↦ X - C r).prod).eval y = (s.map fun r ↦ (y - r)⁻¹).sum := by
    intro a s ha; induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons r s ih =>
      intro hne
      set R := C a * (s.map fun t ↦ X - C t).prod
      have hQeq : C a * ((r ::ₘ s).map fun t ↦ X - C t).prod = (X - C r) * R := by
        simp only [R, Multiset.map_cons, Multiset.prod_cons]; ring
      rw [hQeq] at hne ⊢
      have hyr : y - r ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hRy : R.eval y ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hder : (derivative ((X - C r) * R)).eval y =
          R.eval y + (y - r) * (derivative R).eval y := by
        simp [derivative_mul]
      have hmul : ((X - C r) * R).eval y = (y - r) * R.eval y := by simp
      rw [hder, hmul, Multiset.map_cons, Multiset.sum_cons, ← ih hRy]
      field_simp
  have h := hprod P.leadingCoeff P.roots (leadingCoeff_ne_zero.mpr hP)
    (by rwa [← hspl.eq_prod_roots])
  rwa [← hspl.eq_prod_roots] at h

private lemma complex_step_halfPlane {P : ℂ[X]} (hP : P ≠ 0)
    (hIm : ∀ r ∈ P.roots, r.im ≤ 0)
    (hMult : ∀ r : ℂ, 0 ≤ r.im → r ≠ 0 → P.rootMultiplicity r ≤ 1)
    {β : ℝ} (hβ : 0 < β) {z : ℂ} (hz : 0 < z.im) :
    let P₁ := C (β : ℂ) * P + C z * derivative P
    P₁ ≠ 0 ∧ (∀ r ∈ P₁.roots, r.im ≤ 0) ∧
      (∀ r : ℂ, 0 ≤ r.im → r ≠ 0 → P₁.rootMultiplicity r ≤ 1) ∧
      P₁.rootMultiplicity 0 = P.rootMultiplicity 0 - 1 := by
  set P₁ := C (β : ℂ) * P + C z * derivative P
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hP₁ : P₁ ≠ 0 :=
    (linearComb_derivative_ne_zero_and_deg hP (Complex.ofReal_ne_zero.mpr hβ.ne') (c := z)).1
  have hno_new : ∀ y : ℂ, 0 ≤ y.im → P.eval y ≠ 0 → P₁.eval y ≠ 0 := fun y hyim hPy hP1y ↦ by
    have hlog : (derivative P).eval y / P.eval y = -(β : ℂ) / z := by
      have hev : (β : ℂ) * P.eval y + z * (derivative P).eval y = 0 := by simpa [P₁] using hP1y
      field_simp; linear_combination hev
    have hrhs_pos : 0 < (-(β : ℂ) / z).im := by
      rw [div_eq_mul_inv, neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im, neg_div, mul_neg, neg_neg]
      exact mul_pos hβ (div_pos hz (Complex.normSq_pos.mpr hz0))
    have hlhs_le : ((derivative P).eval y / P.eval y).im ≤ 0 := by
      rw [eval_derivative_div_eq_sum_inv hP (IsAlgClosed.splits P) hPy]
      have hsum_im : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im ≤ 0) →
          (s.map fun r ↦ (y - r)⁻¹).sum.im ≤ 0 := fun s hs ↦ by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons r s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
          have h1 : ((y - r)⁻¹).im ≤ 0 := by
            rw [Complex.inv_im, Complex.sub_im]
            exact div_nonpos_of_nonpos_of_nonneg
              (by linarith [hs r (Multiset.mem_cons_self r s)]) (Complex.normSq_nonneg _)
          exact add_nonpos h1 (ih fun t ht ↦ hs t (Multiset.mem_cons_of_mem ht))
      exact hsum_im P.roots hIm
    linarith [congrArg Complex.im hlog]
  have hmult_nonneg : ∀ y : ℂ, 0 ≤ y.im → y ≠ 0 → P₁.rootMultiplicity y = 0 := fun y hyim hy0 ↦ by
    by_cases hPy : P.eval y = 0
    · rw [rootMultiplicity_linearComb_derivative hP hz0 hP₁ hPy]
      have := hMult y hyim hy0; omega
    · exact rootMultiplicity_eq_zero_iff.mpr fun h0 ↦ (hno_new y hyim hPy h0).elim
  refine ⟨hP₁, fun r hr ↦ ?_,
    fun r hrim hr0 ↦ by rw [hmult_nonneg r hrim hr0]; exact Nat.zero_le 1, ?_⟩
  · by_contra hgt; push Not at hgt
    have h0 := hmult_nonneg r hgt.le (fun h0 ↦ by simp [h0] at hgt)
    have := (rootMultiplicity_pos hP₁).mpr ((mem_roots hP₁).mp hr); omega
  · by_cases hP0 : P.eval 0 = 0
    · exact rootMultiplicity_linearComb_derivative hP hz0 hP₁ hP0
    · rw [rootMultiplicity_eq_zero_iff.mpr fun h ↦ (hP0 h).elim,
        rootMultiplicity_eq_zero_iff.mpr fun h ↦ (hno_new 0 (by simp) hP0 h).elim]

private lemma complex_diffOp_prod_halfPlane (M : Multiset ℝ) (hM : ∀ β ∈ M, 0 < β)
    {z : ℂ} (hz : 0 < z.im) :
    ∀ P : ℂ[X], P ≠ 0 → (∀ r ∈ P.roots, r.im ≤ 0) →
      (∀ r : ℂ, 0 ≤ r.im → r ≠ 0 → P.rootMultiplicity r ≤ 1) →
      let Q := diffOp (M.map fun β ↦ X + C β).prod z P
      Q ≠ 0 ∧ Q.rootMultiplicity 0 = P.rootMultiplicity 0 - M.card := by
  induction M using Multiset.induction_on with
  | empty =>
    intro P hP _ _
    rw [show diffOp (((0 : Multiset ℝ).map fun β ↦ X + C β).prod) z P = P by
      simpa using diffOp_C (1 : ℝ) z P]
    exact ⟨hP, by simp⟩
  | cons β M ih =>
    intro P hP hIm hMult
    have hprod : ((β ::ₘ M).map fun γ ↦ X + C γ).prod =
        (M.map fun γ ↦ X + C γ).prod * (X + C β) := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    rw [hprod, diffOp_mul, diffOp_add, diffOp_X, diffOp_C, add_comm]
    obtain ⟨hP₁, hIm₁, hMult₁, hm0₁⟩ :=
      complex_step_halfPlane hP hIm hMult (hM β (Multiset.mem_cons_self β M)) hz
    obtain ⟨hQ, hmQ⟩ := ih (fun γ hγ ↦ hM γ (Multiset.mem_cons_of_mem hγ)) _ hP₁ hIm₁ hMult₁
    refine ⟨hQ, ?_⟩
    change (diffOp (M.map fun β ↦ X + C β).prod z
      (C (β : ℂ) * P + C z * derivative P)).rootMultiplicity 0 = _
    rw [hmQ, hm0₁, Nat.sub_sub, Multiset.card_cons, Nat.add_comm]

/-- **Garloff–Wagner Hadamard Product Theorem (real-rootedness)**: if `p` and `q` are nonpositive
real-rooted polynomials whose Hadamard product is nonzero, then `p.hadamardProd q` is nonpositive
real-rooted. -/
theorem hadamardProd_isNonposRealRooted {p q : ℝ[X]} (hp : p.IsNonposRealRooted)
    (hq : q.IsNonposRealRooted) (hne : p.hadamardProd q ≠ 0) :
    (p.hadamardProd q).IsNonposRealRooted := by
  have hcoeff := coeff_hadamardProd_nonneg hp.coeff_nonneg hq.coeff_nonneg
  refine IsPosLeadRealRooted.isNonposRealRooted_of_coeff_nonneg
    ⟨splits_of_aeval_complex_ne_zero hne fun z hz ↦ ?_,
      leadingCoeff_pos_of_coeff_nonneg hne hcoeff⟩ hcoeff
  obtain ⟨s, M, hMpos, hqfac, hhs_pos, hhs_mult, hm0_le_M⟩ := hadamardProd_factor_data hp hq hne
  set H₀ : ℂ[X] := (derivative^[s] p.borelTransform).map (algebraMap ℝ ℂ)
  have hH₀_ne : H₀ ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hhs_pos.ne_zero
  have hH₀_Im : ∀ r ∈ H₀.roots, r.im ≤ 0 := fun r hr ↦ by
    by_contra hgt; push Not at hgt
    have hmap : H₀ = C ((derivative^[s] p.borelTransform).leadingCoeff : ℂ) *
        ((derivative^[s] p.borelTransform).roots.map fun a : ℝ ↦ X - C (a : ℂ)).prod := by
      conv_lhs => rw [show H₀ = (derivative^[s] p.borelTransform).map (algebraMap ℝ ℂ) from rfl,
        hhs_pos.splits.eq_prod_roots]
      simp [Polynomial.map_mul, Polynomial.map_multiset_prod, Multiset.map_map]
    have h0 : H₀.eval r = 0 := (mem_roots hH₀_ne).mp hr
    rw [hmap, eval_mul, eval_C, eval_multiset_prod] at h0
    rcases mul_eq_zero.mp h0 with hlc0 | hprod0
    · exact Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hhs_pos.ne_zero) hlc0
    · rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0) with ⟨u, hu, hu0⟩
      rcases Multiset.mem_map.mp hu with ⟨a, _, rfl⟩
      simp only [eval_sub, eval_X, eval_C] at hu0
      have := congrArg Complex.im hu0; simp at this; linarith
  have hH₀_mult : ∀ r : ℂ, 0 ≤ r.im → r ≠ 0 → H₀.rootMultiplicity r ≤ 1 := fun r hrim hr0 ↦ by
    rcases eq_or_lt_of_le hrim with heq | hgt
    · have hr_real : r = (r.re : ℂ) := Complex.ext rfl (by simp [heq])
      rw [hr_real]
      change ((derivative^[s] p.borelTransform).map (algebraMap ℝ ℂ)).rootMultiplicity
        (algebraMap ℝ ℂ r.re) ≤ 1
      rw [← eq_rootMultiplicity_map Complex.ofReal_injective]
      exact hhs_mult r.re fun h0 ↦ hr0 (by rw [hr_real, h0, Complex.ofReal_zero])
    · rw [rootMultiplicity_eq_zero_iff.mpr fun hr ↦ by
        linarith [hH₀_Im r ((mem_roots hH₀_ne).mpr hr)]]
      exact Nat.zero_le 1
  have hH₀_m0 : H₀.rootMultiplicity 0 ≤ M.card := by
    change ((derivative^[s] p.borelTransform).map (algebraMap ℝ ℂ)).rootMultiplicity
      (algebraMap ℝ ℂ 0) ≤ M.card
    rw [← eq_rootMultiplicity_map Complex.ofReal_injective]; exact hm0_le_M
  obtain ⟨hQ_ne, hQ_m0⟩ := complex_diffOp_prod_halfPlane M hMpos hz H₀ hH₀_ne hH₀_Im hH₀_mult
  have hQ_eval0 : (diffOp (M.map fun β ↦ X + C β).prod z H₀).eval 0 ≠ 0 := fun h0 ↦ by
    have := (rootMultiplicity_pos hQ_ne).mpr h0; omega
  rw [← eval_zero_diffOp_borelTransform]; conv_lhs => rw [hqfac]
  rw [diffOp_mul, diffOp_C, diffOp_mul, diffOp_X_pow, iterate_derivative_map,
    diffOp_C_mul_right, eval_mul, eval_C, eval_mul, eval_C]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hq.leadingCoeff_pos.ne')
    (mul_ne_zero (pow_ne_zero s fun h0 ↦ by simp [h0] at hz) hQ_eval0)

end HadamardRealRooted

/-! ### Simplicity of nonzero roots via Wronskian sign induction -/

section HadamardSimplicity

private lemma wronskian_derivative_linear_mul (r : ℝ) (R : ℝ[X]) :
    interlacingWronskian ((X - C r) * R) (derivative ((X - C r) * R)) =
      R ^ 2 + (X - C r) ^ 2 * interlacingWronskian R (derivative R) := by
  have h1 : derivative ((X - C r) * R) = R + (X - C r) * derivative R := by
    simp [derivative_mul]
  have h2 : derivative (R + (X - C r) * derivative R) =
      C 2 * derivative R + (X - C r) * derivative (derivative R) := by
    simp [derivative_mul, map_ofNat]; ring
  rw [interlacingWronskian_def, interlacingWronskian_def, h1, h2, map_ofNat]; ring

private lemma eval_wronskian_derivative_pos {P : ℝ[X]} (hP : P ≠ 0) (hspl : P.Splits)
    (hdeg : 1 ≤ P.natDegree) {y : ℝ} (hy : P.eval y ≠ 0) :
    0 < (interlacingWronskian P (derivative P)).eval y := by
  have haux : ∀ (a : ℝ) (s : Multiset ℝ), a ≠ 0 →
      0 ≤ (interlacingWronskian (C a * (s.map fun r ↦ X - C r).prod)
        (derivative (C a * (s.map fun r ↦ X - C r).prod))).eval y ∧
      (s ≠ 0 → (C a * (s.map fun r ↦ X - C r).prod).eval y ≠ 0 →
        0 < (interlacingWronskian (C a * (s.map fun r ↦ X - C r).prod)
          (derivative (C a * (s.map fun r ↦ X - C r).prod))).eval y) := fun a s ha ↦ by
    induction s using Multiset.induction_on with
    | empty => simp [eval_interlacingWronskian]
    | cons r s ih =>
      set R := C a * (s.map fun t ↦ X - C t).prod
      have hQ : C a * ((r ::ₘ s).map fun t ↦ X - C t).prod = (X - C r) * R := by
        simp only [R, Multiset.map_cons, Multiset.prod_cons]; ring
      rw [hQ, wronskian_derivative_linear_mul]
      simp only [eval_add, eval_pow, eval_mul]
      refine ⟨add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih.1), fun _ hne ↦ ?_⟩
      have hRy : R.eval y ≠ 0 := fun h0 ↦ hne (by simp [h0])
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hRy) (mul_nonneg (sq_nonneg _) ih.1)
  have hne_roots : P.roots ≠ 0 := fun h0 ↦ by
    have := hspl.natDegree_eq_card_roots; rw [h0, Multiset.card_zero] at this; omega
  have h := (haux P.leadingCoeff P.roots (leadingCoeff_ne_zero.mpr hP)).2 hne_roots
    (by rwa [← hspl.eq_prod_roots])
  rwa [← hspl.eq_prod_roots] at h

private noncomputable def stepOp (L : List ℝ) (t : ℝ) (f : ℝ[X]) : ℝ[X] :=
  match L with
  | [] => f
  | β :: L' => stepOp L' t (C β * f + C t * derivative f)

private noncomputable def stepOpDeriv (L : List ℝ) (x : ℝ) (f g : ℝ[X]) : ℝ[X] × ℝ[X] :=
  match L with
  | [] => (f, g)
  | β :: L' =>
    stepOpDeriv L' x (C β * f + C x * derivative f)
      (C β * g + C x * derivative g + derivative f)

private lemma stepOp_eq_diffOp (L : List ℝ) (t : ℝ) (f : ℝ[X]) :
    stepOp L t f = diffOp ((L.map fun β ↦ X + C β).prod) t f := by
  induction L generalizing f with
  | nil => simp [stepOp, show diffOp (1 : ℝ[X]) t f = f by simpa using diffOp_C (1 : ℝ) t f]
  | cons β L' ih =>
    simp only [stepOp, List.map_cons, List.prod_cons]
    rw [mul_comm (X + C β), diffOp_mul, diffOp_add, diffOp_X, diffOp_C, add_comm]; exact ih _

private lemma stepOpDeriv_fst (L : List ℝ) (x : ℝ) (f g : ℝ[X]) :
    (stepOpDeriv L x f g).1 = stepOp L x f := by
  induction L generalizing f g with | nil => rfl | cons _ _ ih => exact ih _ _

private lemma hasDerivAt_coeff_stepOp (L : List ℝ) (x : ℝ) :
    ∀ (F : ℝ → ℝ[X]) (G : ℝ[X]),
      (∀ k, HasDerivAt (fun t ↦ (F t).coeff k) (G.coeff k) x) →
      ∀ k, HasDerivAt (fun t ↦ (stepOp L t (F t)).coeff k)
        ((stepOpDeriv L x (F x) G).2.coeff k) x := by
  induction L with
  | nil => intro _ _ h k; exact h k
  | cons β L' ih =>
    intro F G h k
    refine ih (fun t ↦ C β * F t + C t * derivative (F t))
      (C β * G + C x * derivative G + derivative (F x)) (fun j ↦ ?_) k
    have heq : (fun t ↦ (C β * F t + C t * derivative (F t)).coeff j) =
        fun t ↦ β * (F t).coeff j + t * ((F t).coeff (j + 1) * ((j : ℝ) + 1)) := by
      funext t; simp [coeff_derivative]
    rw [heq]
    have hderiv := ((h j).const_mul β).add
      ((hasDerivAt_id x).mul ((h (j + 1)).mul_const ((j : ℝ) + 1)))
    have hval : β * G.coeff j +
        (1 * ((F x).coeff (j + 1) * ((j : ℝ) + 1)) + x * (G.coeff (j + 1) * ((j : ℝ) + 1))) =
        (C β * G + C x * derivative G + derivative (F x)).coeff j := by
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_derivative, coeff_derivative]; ring
    exact hval ▸ hderiv

private lemma factor_X_pow_nodup {P Q : ℝ[X]} {k : ℕ}
    (hP : P.IsPosLeadRealRooted) (hmult : ∀ r ≠ 0, P.rootMultiplicity r ≤ 1)
    (hk : (0 < k → P.rootMultiplicity 0 = k) ∧ (k = 0 → P.rootMultiplicity 0 ≤ 1))
    (hdeg : Q.natDegree ≤ P.natDegree) (hXkP : X ^ k ∣ P) (hXkQ : X ^ k ∣ Q) :
    ∃ U V : ℝ[X], P = X ^ k * U ∧ Q = X ^ k * V ∧ U.IsPosLeadRealRooted ∧ U.roots.Nodup ∧
      V.natDegree ≤ U.natDegree := by
  rcases hXkP with ⟨U, hUeq⟩; rcases hXkQ with ⟨V, hVeq⟩
  have hU_lc : 0 < U.leadingCoeff := by
    have := hP.leadingCoeff_pos; rw [hUeq, leadingCoeff_mul, leadingCoeff_X_pow, one_mul] at this
    exact this
  have hU_pos : U.IsPosLeadRealRooted :=
    isPosLeadRealRooted_of_dvd hP ⟨X ^ k, by rw [hUeq, mul_comm]⟩ hU_lc
  have hUnd : U.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro r; rw [count_roots]
    by_cases hr : r = 0
    · subst hr
      by_cases hkpos : 0 < k
      · rw [rootMultiplicity_eq_zero_iff.mpr fun h0 ↦ by
          have hm := hk.1 hkpos
          have hmul : P.rootMultiplicity 0 = k + U.rootMultiplicity 0 := by
            rw [hUeq, rootMultiplicity_mul (hUeq ▸ hP.ne_zero),
              show (X : ℝ[X]) ^ k = (X - C 0) ^ k by simp, rootMultiplicity_X_sub_C_pow]
          have := (rootMultiplicity_pos hU_pos.ne_zero).mpr h0; omega]
        exact Nat.zero_le 1
      · have hk0 : k = 0 := by omega
        subst hk0; rw [pow_zero, one_mul] at hUeq; rw [← hUeq]; exact hk.2 rfl
    · have hmul : P.rootMultiplicity r = U.rootMultiplicity r := by
        rw [hUeq, rootMultiplicity_mul (hUeq ▸ hP.ne_zero),
          rootMultiplicity_eq_zero_iff.mpr fun h0 ↦
            (pow_ne_zero k hr (by simpa [IsRoot.def] using h0)).elim, zero_add]
      rw [← hmul]; exact hmult r hr
  have hVdeg : V.natDegree ≤ U.natDegree := by
    by_cases hV0 : V = 0
    · simp [hV0]
    · rw [hVeq, natDegree_mul (pow_ne_zero k X_ne_zero) hV0, natDegree_X_pow,
        hUeq, natDegree_mul (pow_ne_zero k X_ne_zero) hU_pos.ne_zero, natDegree_X_pow] at hdeg
      omega
  exact ⟨U, V, hUeq, hVeq, hU_pos, hUnd, hVdeg⟩

private lemma partial_fraction_sign_step {P Q : ℝ[X]} {k : ℕ} {β x : ℝ}
    (hβ : 0 < β) (hx : x < 0) (hP : P.IsPosLeadRealRooted)
    (hmult : ∀ r ≠ 0, P.rootMultiplicity r ≤ 1)
    (hk : (0 < k → P.rootMultiplicity 0 = k) ∧ (k = 0 → P.rootMultiplicity 0 ≤ 1))
    (hdeg : Q.natDegree ≤ P.natDegree) (hXkP : X ^ k ∣ P) (hXkQ : X ^ k ∣ Q)
    (hres : ∀ U V : ℝ[X], P = X ^ k * U → Q = X ^ k * V →
      ∀ r ∈ U.roots, 0 ≤ V.eval r / (derivative U).eval r) :
    let P₁ := C β * P + C x * derivative P
    let Q₁ := C β * Q + C x * derivative Q + derivative P
    let k₁ := k - 1
    P₁.IsPosLeadRealRooted ∧ (∀ r ≠ 0, P₁.rootMultiplicity r ≤ 1) ∧
      ((0 < k₁ → P₁.rootMultiplicity 0 = k₁) ∧ (k₁ = 0 → P₁.rootMultiplicity 0 ≤ 1)) ∧
      Q₁.natDegree ≤ P₁.natDegree ∧ X ^ k₁ ∣ P₁ ∧ X ^ k₁ ∣ Q₁ ∧
      (∀ U₁ V₁ : ℝ[X], P₁ = X ^ k₁ * U₁ → Q₁ = X ^ k₁ * V₁ →
        ∀ y ∈ U₁.roots, 0 < V₁.eval y / (derivative U₁).eval y) := by
  set P₁ := C β * P + C x * derivative P
  set Q₁ := C β * Q + C x * derivative Q + derivative P
  set k₁ := k - 1
  obtain ⟨hP₁_ne, hdeg₁, hlc₁, hspl₁, hmult_r, hmult_nr, _⟩ :=
    rolle_linearComb_derivative hP.ne_zero hP.splits hβ hx.ne
  have hP₁ : P₁.IsPosLeadRealRooted := ⟨hspl₁, by rw [hlc₁]; exact mul_pos hβ hP.leadingCoeff_pos⟩
  change P₁.natDegree = P.natDegree at hdeg₁
  change ∀ r, P.eval r = 0 → P₁.rootMultiplicity r = P.rootMultiplicity r - 1 at hmult_r
  change ∀ r, P.eval r ≠ 0 → P₁.rootMultiplicity r ≤ 1 at hmult_nr
  have hmult₁ : ∀ r ≠ 0, P₁.rootMultiplicity r ≤ 1 := fun r hr ↦ by
    by_cases hPr : P.eval r = 0
    · rw [hmult_r r hPr]; have := hmult r hr; omega
    · exact hmult_nr r hPr
  have hk₁ : (0 < k₁ → P₁.rootMultiplicity 0 = k₁) ∧ (k₁ = 0 → P₁.rootMultiplicity 0 ≤ 1) := by
    refine ⟨fun hk₁pos ↦ ?_, fun hk₁0 ↦ ?_⟩
    · have hkpos : 0 < k := by omega
      rw [hmult_r 0 ((rootMultiplicity_pos hP.ne_zero).mp (by rw [hk.1 hkpos]; exact hkpos)),
        hk.1 hkpos]
    · by_cases hP0 : P.eval 0 = 0
      · rw [hmult_r 0 hP0]
        by_cases hkpos : 0 < k
        · rw [hk.1 hkpos]; omega
        · have := hk.2 (by omega); omega
      · exact hmult_nr 0 hP0
  have hdegQ₁ : Q₁.natDegree ≤ P₁.natDegree := by
    rw [hdeg₁]
    have h1 := (natDegree_C_mul_le β Q).trans hdeg
    have h2 : (C x * derivative Q).natDegree ≤ P.natDegree :=
      (natDegree_C_mul_le x _).trans ((natDegree_derivative_le Q).trans (by omega))
    have h3 : (derivative P).natDegree ≤ P.natDegree := (natDegree_derivative_le P).trans (by omega)
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
  have hdvd_step : ∀ {f : ℝ[X]}, X ^ k ∣ f → X ^ k₁ ∣ f ∧ X ^ k₁ ∣ derivative f := fun {f} hf ↦ by
    rcases hf with ⟨g, rfl⟩
    cases k with
    | zero => exact ⟨one_dvd _, one_dvd _⟩
    | succ m =>
      refine ⟨⟨X * g, by simp [k₁, pow_succ, mul_assoc]⟩, ?_⟩
      rw [derivative_mul, derivative_pow, derivative_X, mul_one]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left (X ^ m) _) g)
        ⟨X * derivative g, by simp [k₁, pow_succ]; ring⟩
  have hXkP₁ : X ^ k₁ ∣ P₁ := dvd_add (dvd_mul_of_dvd_right (hdvd_step hXkP).1 _)
    (dvd_mul_of_dvd_right (hdvd_step hXkP).2 _)
  have hXkQ₁ : X ^ k₁ ∣ Q₁ := dvd_add (dvd_add (dvd_mul_of_dvd_right (hdvd_step hXkQ).1 _)
    (dvd_mul_of_dvd_right (hdvd_step hXkQ).2 _)) (hdvd_step hXkP).2
  obtain ⟨U, V, hUeq, hVeq, hU_pos, hUnd, hVdeg⟩ :=
    factor_X_pow_nodup hP hmult hk hdeg hXkP hXkQ
  refine ⟨hP₁, hmult₁, hk₁, hdegQ₁, hXkP₁, hXkQ₁, fun U₁ V₁ hU₁eq hV₁eq y hy ↦ ?_⟩
  have hU₁ne : U₁ ≠ 0 := fun h0 ↦ hP₁.ne_zero (by rw [hU₁eq, h0, mul_zero])
  have hy_U₁ : U₁.eval y = 0 := (mem_roots hU₁ne).mp hy
  have hy_P₁ : P₁.eval y = 0 := by rw [hU₁eq, eval_mul, hy_U₁, mul_zero]
  have hyk₁ : y ^ k₁ ≠ 0 := by
    by_cases hk₁pos : 0 < k₁
    · exact pow_ne_zero k₁ fun h0 ↦ by
        subst h0; have hm := hk₁.1 hk₁pos
        have hmul : P₁.rootMultiplicity 0 = k₁ + U₁.rootMultiplicity 0 := by
          rw [hU₁eq, rootMultiplicity_mul (hU₁eq ▸ hP₁.ne_zero),
            show (X : ℝ[X]) ^ k₁ = (X - C 0) ^ k₁ by simp, rootMultiplicity_X_sub_C_pow]
        have := (rootMultiplicity_pos hU₁ne).mpr hy_U₁; omega
    · simp [show k₁ = 0 by omega]
  have hPy : P.eval y ≠ 0 := fun hPy0 ↦ by
    by_cases hy0 : y = 0
    · subst hy0
      by_cases hkpos : 0 < k
      · have hmul : P₁.rootMultiplicity 0 = k₁ + U₁.rootMultiplicity 0 := by
          rw [hU₁eq, rootMultiplicity_mul (hU₁eq ▸ hP₁.ne_zero),
            show (X : ℝ[X]) ^ k₁ = (X - C 0) ^ k₁ by simp, rootMultiplicity_X_sub_C_pow]
        have := (rootMultiplicity_pos hU₁ne).mpr hy_U₁
        have hm1 : P₁.rootMultiplicity 0 = k - 1 := by rw [hmult_r 0 hPy0, hk.1 hkpos]
        omega
      · have hm1 : P₁.rootMultiplicity 0 = 0 := by
          rw [hmult_r 0 hPy0]; have := hk.2 (by omega); omega
        have := (rootMultiplicity_pos hP₁.ne_zero).mpr hy_P₁; omega
    · have hm1 : P₁.rootMultiplicity y = 0 := by
        rw [hmult_r y hPy0]; have := hmult y hy0; omega
      have := (rootMultiplicity_pos hP₁.ne_zero).mpr hy_P₁; omega
  have hratio_eq : V₁.eval y / (derivative U₁).eval y = Q₁.eval y / (derivative P₁).eval y := by
    have hQ1y : Q₁.eval y = y ^ k₁ * V₁.eval y := by rw [hV₁eq, eval_mul, eval_pow, eval_X]
    have hP1'y : (derivative P₁).eval y = y ^ k₁ * (derivative U₁).eval y := by
      rw [hU₁eq, derivative_mul, eval_add, eval_mul, eval_mul, hy_U₁, mul_zero, zero_add,
        eval_pow, eval_X]
    rw [hQ1y, hP1'y, mul_div_mul_left _ _ hyk₁]
  rw [hratio_eq]
  have hβ_eq : β = -x * (derivative P).eval y / P.eval y := by
    have hev : β * P.eval y + x * (derivative P).eval y = 0 := by simpa [P₁] using hy_P₁
    field_simp; linarith
  have hx0 : x ≠ 0 := hx.ne
  have hW_nn : 0 ≤ (interlacingWronskian P Q).eval y := by
    rw [hUeq, hVeq, interlacingWronskian_mul_common, eval_mul, eval_pow,
      interlacingWronskian_eq_sum_sq_of_nodup hU_pos hUnd hVdeg, eval_finsetSum]
    refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [eval_mul, eval_C, eval_pow]
    exact mul_nonneg (hres U V hUeq hVeq _ (mem_sortedRootsDesc.mp (List.getElem_mem i.isLt)))
      (sq_nonneg _)
  have hnum_pos : 0 < Q₁.eval y / P.eval y := by
    have hnum_eq :
        Q₁.eval y / P.eval y =
          (-x) * (interlacingWronskian P Q).eval y / P.eval y ^ 2 + (-β / x) := by
      have hQ1 : Q₁.eval y = β * Q.eval y + x * (derivative Q).eval y + (derivative P).eval y := by
        simp [Q₁]
      rw [hQ1, eval_interlacingWronskian, hβ_eq]; field_simp; ring
    rw [hnum_eq]
    have h1 : 0 ≤ (-x) * (interlacingWronskian P Q).eval y / P.eval y ^ 2 :=
      div_nonneg (mul_nonneg (neg_nonneg.mpr hx.le) hW_nn) (sq_nonneg _)
    linarith [div_pos_of_neg_of_neg (neg_neg_of_pos hβ) hx]
  have hPdeg1 : 1 ≤ P.natDegree := by
    by_contra h0; push Not at h0
    have hP10 : P₁.roots = 0 :=
      Multiset.card_eq_zero.mp (by rw [hP₁.card_roots_eq_natDegree]; omega)
    exact Multiset.notMem_zero y (hP10 ▸ (mem_roots hP₁.ne_zero).mpr hy_P₁)
  have hden_pos : 0 < (derivative P₁).eval y / P.eval y := by
    have hden_eq : (derivative P₁).eval y / P.eval y =
        (-x) * (interlacingWronskian P (derivative P)).eval y / P.eval y ^ 2 := by
      have hP1' : (derivative P₁).eval y =
          β * (derivative P).eval y + x * (derivative (derivative P)).eval y := by simp [P₁]
      rw [hP1', eval_interlacingWronskian, hβ_eq]; field_simp; ring
    rw [hden_eq]
    exact div_pos (mul_pos (neg_pos.mpr hx) (eval_wronskian_derivative_pos hP.ne_zero hP.splits
      hPdeg1 hPy)) (sq_pos_of_ne_zero hPy)
  simpa [div_div_div_cancel_right₀ hPy] using div_pos hnum_pos hden_pos

private lemma stepOpDeriv_sign_induction (L : List ℝ) (hL : ∀ β ∈ L, 0 < β) {x : ℝ} (hx : x < 0) :
    ∀ (P Q : ℝ[X]) (k : ℕ),
      P.IsPosLeadRealRooted → (∀ r ≠ 0, P.rootMultiplicity r ≤ 1) →
      ((0 < k → P.rootMultiplicity 0 = k) ∧ (k = 0 → P.rootMultiplicity 0 ≤ 1)) →
      Q.natDegree ≤ P.natDegree → X ^ k ∣ P → X ^ k ∣ Q →
      (∀ U V : ℝ[X], P = X ^ k * U → Q = X ^ k * V →
        ∀ r ∈ U.roots, 0 ≤ V.eval r / (derivative U).eval r) →
      L ≠ [] → k ≤ L.length →
      let res := stepOpDeriv L x P Q
      res.1 ≠ 0 ∧ ∀ r ∈ res.1.roots, 0 < res.2.eval r / (derivative res.1).eval r := by
  induction L with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hne; exact (hne rfl).elim
  | cons β L' ih =>
    intro P Q k hP hmult hk hdeg hXkP hXkQ hres _ hklen
    obtain ⟨hP₁, hmult₁, hk₁, hdeg₁, hXkP₁, hXkQ₁, hres₁⟩ :=
      partial_fraction_sign_step (hL β (List.mem_cons_self ..)) hx hP hmult hk hdeg hXkP hXkQ hres
    cases L' with
    | nil =>
      have hk10 : k - 1 = 0 := by simp at hklen; omega
      dsimp only [stepOpDeriv]
      exact ⟨hP₁.ne_zero, fun r hr ↦ hres₁ _ _ (by simp [hk10]) (by simp [hk10]) r hr⟩
    | cons β' L'' =>
      exact ih (fun γ hγ ↦ hL γ (List.mem_cons_of_mem β hγ)) _ _ (k - 1)
        hP₁ hmult₁ hk₁ hdeg₁ hXkP₁ hXkQ₁
        (fun U₁ V₁ hU₁ hV₁ r hr ↦ (hres₁ U₁ V₁ hU₁ hV₁ r hr).le)
        (List.cons_ne_nil _ _) (by simp at hklen ⊢; omega)

/-- **Garloff–Wagner Strict Hadamard Product Theorem (simplicity of nonzero roots)**: if `p` and
`q` are nonpositive real-rooted polynomials with `p.hadamardProd q ≠ 0`, then every nonzero real
number has root multiplicity at most `1` in `p.hadamardProd q`. -/
theorem hadamardProd_rootMultiplicity_le_one {p q : ℝ[X]} (hp : p.IsNonposRealRooted)
    (hq : q.IsNonposRealRooted) (hne : p.hadamardProd q ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    (p.hadamardProd q).rootMultiplicity r ≤ 1 := by
  by_cases hev : (p.hadamardProd q).eval r = 0
  swap
  · rw [rootMultiplicity_eq_zero_iff.mpr fun h0 ↦ (hev h0).elim]; exact Nat.zero_le 1
  have hr_neg : r < 0 := lt_of_le_of_ne
    ((hadamardProd_isNonposRealRooted hp hq hne).root_le_zero ((mem_roots hne).mpr hev)) hr
  suffices hder : (derivative (p.hadamardProd q)).eval r ≠ 0 by
    by_contra hgt; push Not at hgt
    rcases (pow_dvd_pow (X - C r) hgt).trans (pow_rootMultiplicity_dvd _ r) with ⟨g, hg⟩
    apply hder
    rw [hg, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      mul_one]; simp
  obtain ⟨s, M, hMpos, hqfac, hhs_pos, hhs_mult, hm0_le_M⟩ := hadamardProd_factor_data hp hq hne
  by_cases hM0 : M = 0
  · exfalso
    have hq_eq : q = monomial s q.leadingCoeff := by
      rw [← C_mul_X_pow_eq_monomial]; conv_lhs => rw [hqfac, hM0]; simp
    have hhp : p.hadamardProd q = monomial s (p.coeff s * q.leadingCoeff) := by
      conv_lhs => rw [hq_eq]; exact hadamardProd_monomial_right p s q.leadingCoeff
    have hps : p.coeff s * q.leadingCoeff ≠ 0 := fun h0 ↦ hne (by rw [hhp, h0, map_zero])
    rw [hhp, eval_monomial] at hev; exact mul_ne_zero hps (pow_ne_zero s hr) hev
  set L := M.toList
  have hLlen : L.length = M.card := Multiset.length_toList M
  have hLne : L ≠ [] := fun h0 ↦ hM0 (Multiset.card_eq_zero.mp (by rw [← hLlen, h0]; rfl))
  have hLpos : ∀ β ∈ L, 0 < β := fun β hβ ↦ hMpos β ((Multiset.mem_toList).mp hβ)
  have hLprod : (L.map fun β ↦ X + C β).prod = (M.map fun β ↦ X + C β).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have heval_all : ∀ t : ℝ, (p.hadamardProd q).eval t =
      q.leadingCoeff * t ^ s * (stepOp L t (derivative^[s] p.borelTransform)).eval 0 := fun t ↦ by
    have h1 := eval_zero_diffOp_borelTransform (R := ℝ) p q t
    rw [show p.borelTransform.map (algebraMap ℝ ℝ) = p.borelTransform from Polynomial.map_id] at h1
    change (diffOp q t p.borelTransform).eval 0 = (p.hadamardProd q).eval t at h1
    rw [← h1]; conv_lhs => rw [hqfac, ← hLprod]
    rw [diffOp_mul, diffOp_C, diffOp_mul, diffOp_X_pow, diffOp_C_mul_right, ← stepOp_eq_diffOp,
      eval_mul, eval_C, eval_mul, eval_C]
    simp [mul_assoc]
  have hPm0 : (stepOp L r (derivative^[s] p.borelTransform)).eval 0 = 0 := by
    have h0 := heval_all r; rw [hev] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left
      (mul_ne_zero hq.leadingCoeff_pos.ne' (pow_ne_zero s hr))
  have hderiv_step : HasDerivAt (fun t ↦ (stepOp L t (derivative^[s] p.borelTransform)).eval 0)
      ((stepOpDeriv L r (derivative^[s] p.borelTransform) 0).2.eval 0) r := by
    have h0 := hasDerivAt_coeff_stepOp L r (fun _ ↦ derivative^[s] p.borelTransform) 0
      (fun j ↦ by simpa using hasDerivAt_const r ((derivative^[s] p.borelTransform).coeff j)) 0
    simpa [coeff_zero_eq_eval_zero] using h0
  have hderiv_eq : (derivative (p.hadamardProd q)).eval r =
      q.leadingCoeff * r ^ s * (stepOpDeriv L r (derivative^[s] p.borelTransform) 0).2.eval 0 := by
    have hd_lhs : HasDerivAt
        (fun t ↦ q.leadingCoeff * t ^ s * (stepOp L t (derivative^[s] p.borelTransform)).eval 0)
        ((derivative (p.hadamardProd q)).eval r) r :=
      (Polynomial.hasDerivAt (p.hadamardProd q) r).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ (heval_all t).symm)
    have heq := hd_lhs.unique (((hasDerivAt_pow s r).const_mul q.leadingCoeff).mul hderiv_step)
    rw [hPm0, mul_zero, zero_add] at heq; exact heq
  set k₀ := (derivative^[s] p.borelTransform).rootMultiplicity 0
  obtain ⟨hres1_ne, hres_pos⟩ := stepOpDeriv_sign_induction L hLpos hr_neg
    (derivative^[s] p.borelTransform) 0 k₀ hhs_pos hhs_mult
    ⟨fun _ ↦ rfl, fun h0 ↦ by omega⟩ (by simp)
    (by simpa [k₀] using pow_rootMultiplicity_dvd (derivative^[s] p.borelTransform) 0) (dvd_zero _)
    (fun U V _ hV _ _ ↦ by
      have hV0 : V = 0 := (mul_eq_zero.mp hV.symm).resolve_left (pow_ne_zero k₀ X_ne_zero)
      simp [hV0])
    hLne (by rw [hLlen]; exact hm0_le_M)
  have h0_mem : (0 : ℝ) ∈ (stepOpDeriv L r (derivative^[s] p.borelTransform) 0).1.roots := by
    rw [mem_roots hres1_ne, IsRoot.def, stepOpDeriv_fst]; exact hPm0
  have hQ0_pos := hres_pos 0 h0_mem
  rw [hderiv_eq]
  exact mul_ne_zero (mul_ne_zero hq.leadingCoeff_pos.ne' (pow_ne_zero s hr))
    fun h0 ↦ by rw [h0, zero_div] at hQ0_pos; exact lt_irrefl 0 hQ0_pos

/-- If `p` and `q` are nonpositive real-rooted polynomials with `(p.hadamardProd q).eval 0 ≠ 0`,
then all roots of `p.hadamardProd q` are simple (`Nodup`). -/
theorem hadamardProd_roots_nodup_of_eval_zero_ne_zero {p q : ℝ[X]}
    (hp : p.IsNonposRealRooted) (hq : q.IsNonposRealRooted)
    (h0 : (p.hadamardProd q).eval 0 ≠ 0) : (p.hadamardProd q).roots.Nodup := by
  have hne : p.hadamardProd q ≠ 0 := fun hz ↦ h0 (by simp [hz])
  rw [Multiset.nodup_iff_count_le_one]; intro r; rw [count_roots]
  by_cases hr : r = 0
  · subst hr; rw [rootMultiplicity_eq_zero_iff.mpr fun h ↦ (h0 h).elim]; exact Nat.zero_le 1
  · exact hadamardProd_rootMultiplicity_le_one hp hq hne hr

/-- **Strict Garloff–Wagner Hadamard Product Theorem**: if `p` and `q` are nonpositive real-rooted
polynomials with `p.hadamardProd q ≠ 0`, then `p.hadamardProd q` is nonpositive real-rooted and
every nonzero root has multiplicity exactly `1`. -/
theorem hadamardProd_strict_garloff_wagner {p q : ℝ[X]} (hp : p.IsNonposRealRooted)
    (hq : q.IsNonposRealRooted) (hne : p.hadamardProd q ≠ 0) :
    (p.hadamardProd q).IsNonposRealRooted ∧
      ∀ r ∈ (p.hadamardProd q).roots, r ≠ 0 → (p.hadamardProd q).rootMultiplicity r = 1 :=
  ⟨hadamardProd_isNonposRealRooted hp hq hne, fun _ hr hr0 ↦
    le_antisymm (hadamardProd_rootMultiplicity_le_one hp hq hne hr0)
      (Nat.succ_le_of_lt ((rootMultiplicity_pos hne).mpr ((mem_roots hne).mp hr)))⟩

end HadamardSimplicity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `(X + 1)^2 ⊙ (X + 1)^2 = X^2 + 4 X + 1` is nonpositive real-rooted with
simple roots. -/
theorem hadamardProd_X_add_one_sq_witness :
    ((X + 1 : ℝ[X]) ^ 2).hadamardProd ((X + 1) ^ 2) = X ^ 2 + C 4 * X + 1 ∧
      (((X + 1 : ℝ[X]) ^ 2).hadamardProd ((X + 1) ^ 2)).IsNonposRealRooted ∧
      (((X + 1 : ℝ[X]) ^ 2).hadamardProd ((X + 1) ^ 2)).roots.Nodup := by
  have heq : ((X + 1 : ℝ[X]) ^ 2).hadamardProd ((X + 1) ^ 2) = X ^ 2 + C 4 * X + 1 := by
    have hsq : (X + 1 : ℝ[X]) ^ 2 = X ^ 2 + C 2 * X + 1 := by rw [sq]; simp only [map_ofNat]; ring
    ext k; rw [hsq, coeff_hadamardProd]
    rcases k with _ | _ | _ | k
    · simp [coeff_X_pow]
    · simp [coeff_X_pow, coeff_one]; norm_num
    · simp [coeff_X_pow, coeff_one]
    · simp [coeff_X_pow, coeff_one]
  have hp : ((X + 1 : ℝ[X]) ^ 2).IsNonposRealRooted := by
    rw [sq]; exact isNonposRealRooted_mul isNonposRealRooted_X_add_one isNonposRealRooted_X_add_one
  have h0 : (((X + 1 : ℝ[X]) ^ 2).hadamardProd ((X + 1) ^ 2)).eval 0 ≠ 0 := by rw [heq]; norm_num
  exact ⟨heq, hadamardProd_isNonposRealRooted hp hp (fun h ↦ h0 (by simp [h])),
    hadamardProd_roots_nodup_of_eval_zero_ne_zero hp hp h0⟩

/-- Origin-multiplicity sharpness witness: `X^2 ⊙ X^2 = X^2` has a double root at `0`, showing that
simplicity in the Garloff–Wagner theorem cannot be extended to the origin. -/
theorem hadamardProd_X_sq_origin_sharpness :
    (X ^ 2 : ℝ[X]).hadamardProd (X ^ 2) = X ^ 2 ∧
      ((X ^ 2 : ℝ[X]).hadamardProd (X ^ 2)).rootMultiplicity 0 = 2 := by
  have heq : (X ^ 2 : ℝ[X]).hadamardProd (X ^ 2) = X ^ 2 := by
    ext k; rw [coeff_hadamardProd, coeff_X_pow]; split_ifs <;> norm_num
  refine ⟨heq, ?_⟩
  rw [heq, show (X ^ 2 : ℝ[X]) = (X - C 0) ^ 2 by simp, rootMultiplicity_X_sub_C_pow]

/-- Sharpness witness without real-rootedness: `(X^2 + 1) ⊙ (X^2 + 1) = X^2 + 1` is not
positive-leading real-rooted. -/
theorem not_isPosLeadRealRooted_hadamardProd_X_sq_add_one :
    (X ^ 2 + 1 : ℝ[X]).hadamardProd (X ^ 2 + 1) = X ^ 2 + 1 ∧
      ¬ ((X ^ 2 + 1 : ℝ[X]).hadamardProd (X ^ 2 + 1)).IsPosLeadRealRooted := by
  have heq : (X ^ 2 + 1 : ℝ[X]).hadamardProd (X ^ 2 + 1) = X ^ 2 + 1 := by
    ext k; rw [coeff_hadamardProd, coeff_add, coeff_X_pow, coeff_one]
    rcases k with _ | _ | _ | k <;> norm_num
  exact ⟨heq, by rw [heq]; exact not_isPosLeadRealRooted_X_sq_add_one⟩

/-- Sharpness witness for the nonpositive-root hypothesis: `X^2 - 1` is positive-leading
real-rooted (with mixed-sign roots `±1`), yet `(X^2 - 1) ⊙ (X^2 - 1) = X^2 + 1` fails to be
real-rooted. -/
theorem not_isPosLeadRealRooted_hadamardProd_X_sq_sub_one :
    (X ^ 2 - 1 : ℝ[X]).IsPosLeadRealRooted ∧
      (X ^ 2 - 1 : ℝ[X]).hadamardProd (X ^ 2 - 1) = X ^ 2 + 1 ∧
      ¬ ((X ^ 2 - 1 : ℝ[X]).hadamardProd (X ^ 2 - 1)).IsPosLeadRealRooted := by
  have hreal : (X ^ 2 - 1 : ℝ[X]).IsPosLeadRealRooted := by
    rw [show (X ^ 2 - 1 : ℝ[X]) = (X - 1) * (X + 1) by ring]
    exact isPosLeadRealRooted_mul isPosLeadRealRooted_X_sub_one
      isNonposRealRooted_X_add_one.isPosLeadRealRooted
  have heq : (X ^ 2 - 1 : ℝ[X]).hadamardProd (X ^ 2 - 1) = X ^ 2 + 1 := by
    ext k; rw [coeff_hadamardProd, coeff_sub, coeff_add, coeff_X_pow, coeff_one]
    rcases k with _ | _ | _ | k <;> norm_num
  exact ⟨hreal, heq, by rw [heq]; exact not_isPosLeadRealRooted_X_sq_add_one⟩

end Witnesses

end Polynomial

