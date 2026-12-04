module

public import PaperLib.Analysis.PolyaSchur.Basic
public import PaperLib.Analysis.Polynomial.PolarDerivative
public import PaperLib.Probability.FiniteFreeProbability.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Basic

import PaperLib.Analysis.Polynomial.Stable.Basic
import PaperLib.Analysis.Polynomial.Stable.Symbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Polynomial Reflection, Polar Derivatives, and Differential Operators for Finite Free Convolution

Develops the differential-operator and reflection tools connecting real-rootedness
(`Polynomial.Splits`) with the degree-`d` finite free additive convolution
`Polynomial.finiteFreeAddConv`:

1. **Degree-`n` polynomial reflection and polar derivatives** (`Polynomial.splits_reflect`,
   `Polynomial.polarDeriv_zero_eq_reflect_derivative`, `Polynomial.splits_polarDeriv`):
   Mathlib's reciprocal reflection `Polynomial.reflect` preserves real-rootedness and reduces
   `polarDeriv n 0 p` to reflecting `(p.reflect n)'`, proving real-rootedness of
   `polarDeriv n ζ p` for all `ζ : ℝ` and `p.Splits` with `p.natDegree ≤ n`.
2. **Bilinearity and differential-operator expansion** (`Polynomial.finiteFreeAddConv_add_left`,
   `Polynomial.finiteFreeAddConv_C_mul_left`,
   `Polynomial.finiteFreeAddConv_eq_sum_iterate_derivative`,
   `Polynomial.derivative_finiteFreeAddConv_left`, `Polynomial.derivative_finiteFreeAddConv_right`):
   `p ⊞_d q` is bilinear, commutes with differentiation, and equals
   `∑_{k=0}^d ((-1)^k / k!) (a_k^q / binom(d, k)) p^{(k)}`.
3. **Leake–Ryder characterization on `degreeLE`**
   (`Polynomial.linearMap_commute_derivative_eq_finiteFreeAddConv`,
   `Polynomial.splits_finiteFreeAddConv_degreeLE`,
   `Polynomial.linearMap_commute_derivative_splits_iff`): an endomorphism of `degreeLE K d`
   commutes with differentiation iff it has the form `p ↦ p ⊞_d q` (and over `ℝ`, preserves
   real-rootedness iff `q` splits).
-/

public section

noncomputable section

open Finset
open scoped Nat ComplexConjugate

namespace Polynomial

/-! ### 1. Degree-n polynomial reflection and polar-derivative real-rootedness -/

section PolarDerivativeReflection

private lemma aeval_conj_real_poly (f : ℝ[X]) (z : ℂ) :
    aeval (conj z) f = conj (aeval z f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [aeval_monomial]

/-- Degree-`n` polynomial reflection `Polynomial.reflect n p` preserves real-rootedness
(`Splits` over `ℝ`) whenever `p.natDegree ≤ n`. -/
theorem splits_reflect {n : ℕ} {p : ℝ[X]} (hp : p.Splits) (hdeg : p.natDegree ≤ n) :
    (p.reflect n).Splits := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [reflect_zero]
    exact Splits.zero
  refine isRealHyperbolic_iff_splits.mp
    (isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ ?_)
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have him_neg : (z⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (Complex.normSq_pos.mpr hz0)
  have hconj_pos : 0 < (conj z⁻¹).im := by
    rw [Complex.conj_im]; exact neg_pos.mpr him_neg
  have hne_conj : aeval (conj z⁻¹) p ≠ 0 :=
    (isRealHyperbolic_iff_splits.mpr hp).aeval_ne_zero_of_im_pos hp0 hconj_pos
  have hne_inv : aeval z⁻¹ p ≠ 0 := by
    intro h0
    apply hne_conj
    rw [aeval_conj_real_poly, h0, map_zero]
  have heq := eval₂_inv_reflect_eq_zero_iff p (algebraMap ℝ ℂ) (inv_ne_zero hz0) hdeg
  rw [inv_inv] at heq
  simpa only [aeval_def] using mt heq.mp (by simpa only [aeval_def] using hne_inv)

/-- Over any commutative ring, `polarDeriv n 0 p` is the reflection of `(p.reflect n)'`. -/
theorem polarDeriv_zero_eq_reflect_derivative {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {p : R[X]} (hp : p.natDegree ≤ n) :
    (p.reflect n).derivative.reflect (n - 1) = polarDeriv n 0 p := by
  ext k
  rw [coeff_reflect, coeff_polarDeriv]
  simp only [mul_zero, zero_mul, add_zero]
  by_cases hk : k ≤ n - 1
  · rw [revAt_le hk, coeff_derivative, coeff_reflect]
    have hidx_le : n - 1 - k + 1 ≤ n := by omega
    have hidx1 : n - (n - 1 - k + 1) = k := by omega
    have hidx2 : n - 1 - k + 1 = n - k := by omega
    rw [revAt_le hidx_le, hidx1]
    have hcast1 : ((n - 1 - k : ℕ) : R) + 1 = ((n - k : ℕ) : R) := by
      have hcast_nat : ((n - 1 - k + 1 : ℕ) : R) = ((n - k : ℕ) : R) := by rw [hidx2]
      push_cast at hcast_nat; exact hcast_nat
    have hcast2 : ((n : ℤ) - (k : ℤ) : R) = ((n - k : ℕ) : R) := by
      have hk' : k ≤ n := by omega
      push_cast [hk']; rfl
    rw [hcast1, hcast2, mul_comm]
  · have hnk : n - 1 < k := not_le.mp hk
    rw [revAt_eq_self_of_lt hnk, coeff_derivative, coeff_reflect,
      revAt_eq_self_of_lt (by omega : n < k + 1),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by omega)), zero_mul]
    rcases eq_or_lt_of_le (by omega : n ≤ k) with rfl | hkn
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hkn), mul_zero]

private lemma polarDeriv_comp_X_add_C {R : Type*} [CommRing R] (n : ℕ) (ζ c : R) (p : R[X]) :
    (polarDeriv n ζ p).comp (X + C c) = polarDeriv n (ζ - c) (p.comp (X + C c)) := by
  rw [polarDeriv_apply, polarDeriv_apply, add_comp, mul_comp, mul_comp, ← C_eq_natCast,
    C_comp, sub_comp, X_comp, C_comp, derivative_comp, derivative_add, derivative_X,
    derivative_C, add_zero, C_sub]
  ring

/-- The polar derivative `polarDeriv n ζ p` preserves real-rootedness (`Splits` over `ℝ`) for
every `ζ : ℝ` and every polynomial `p` with `p.Splits` and `p.natDegree ≤ n`. -/
theorem splits_polarDeriv (n : ℕ) (ζ : ℝ) {p : ℝ[X]} (hp : p.Splits) (hdeg : p.natDegree ≤ n) :
    (polarDeriv n ζ p).Splits := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdeg0 : p.natDegree = 0 := Nat.le_zero.mp hdeg
    rw [eq_C_of_natDegree_eq_zero hdeg0, polarDeriv_C, Nat.cast_zero, zero_mul, C_0]
    exact Splits.zero
  · let q : ℝ[X] := p.comp (X + C ζ)
    have hq_splits : q.Splits := by
      simpa [q] using hp.comp_X_add_C ζ
    have hq_deg : q.natDegree ≤ n := by
      simpa [q, natDegree_comp, natDegree_X_add_C] using hdeg
    have h0 : (polarDeriv n 0 q).Splits := by
      rw [← polarDeriv_zero_eq_reflect_derivative hn hq_deg]
      refine splits_reflect ?_ (by
        have hdeg_q : (q.reflect n).natDegree ≤ n := natDegree_reflect_le_of_natDegree_le hq_deg
        by_cases h0 : (q.reflect n).natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, natDegree_zero]; omega
        · have hlt := natDegree_derivative_lt h0
          omega)
      exact (isRealHyperbolic_iff_splits.mp
        (isRealHyperbolic_iff_splits.mpr (splits_reflect hq_splits hq_deg)).derivative)
    have hcomp := polarDeriv_comp_X_add_C n ζ ζ p
    rw [sub_self] at hcomp
    have heq : polarDeriv n ζ p = (polarDeriv n 0 q).comp (X - C ζ) := by
      rw [← hcomp, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
    rw [heq]
    exact h0.comp_X_sub_C ζ

end PolarDerivativeReflection

/-! ### 2. Bilinearity, differential expansion, and Leake–Ryder classification -/

section DiffOpAndConv

variable {K : Type*} [Field K]

@[simp]
theorem finiteFreeAddConv_add_left (d : ℕ) (p₁ p₂ q : K[X]) :
    finiteFreeAddConv d (p₁ + p₂) q = finiteFreeAddConv d p₁ q + finiteFreeAddConv d p₂ q := by
  simp only [finiteFreeAddConv_def, signedCoeff_def, coeff_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsum : (∑ i ∈ range (r + 1),
      (((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * (d - r)! : ℕ) : K) *
        ((-1 : K) ^ i * (p₁.coeff (d - i) + p₂.coeff (d - i))) *
        ((-1 : K) ^ (r - i) * q.coeff (d - (r - i)))) =
      (∑ i ∈ range (r + 1),
        (((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * (d - r)! : ℕ) : K) *
          ((-1 : K) ^ i * p₁.coeff (d - i)) *
          ((-1 : K) ^ (r - i) * q.coeff (d - (r - i)))) +
      (∑ i ∈ range (r + 1),
        (((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * (d - r)! : ℕ) : K) *
          ((-1 : K) ^ i * p₂.coeff (d - i)) *
          ((-1 : K) ^ (r - i) * q.coeff (d - (r - i)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, mul_add, C_add, add_mul]

@[simp]
theorem finiteFreeAddConv_C_mul_left (d : ℕ) (a : K) (p q : K[X]) :
    finiteFreeAddConv d (C a * p) q = C a * finiteFreeAddConv d p q := by
  simp only [finiteFreeAddConv_def, signedCoeff_def, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsum : (∑ i ∈ range (r + 1), (-1 : K) ^ r *
      ((((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * (d - r)! : ℕ) : K) *
        ((-1 : K) ^ i * (a * p.coeff (d - i))) *
        ((-1 : K) ^ (r - i) * q.coeff (d - (r - i))))) =
      a * ∑ i ∈ range (r + 1), (-1 : K) ^ r *
        ((((d - i)! * (d - (r - i))! : ℕ) : K) / ((d ! * (d - r)! : ℕ) : K) *
          ((-1 : K) ^ i * p.coeff (d - i)) *
          ((-1 : K) ^ (r - i) * q.coeff (d - (r - i)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, C_mul]; ring

section CharZeroField

variable [CharZero K]

@[simp]
theorem finiteFreeAddConv_add_right (d : ℕ) (p q₁ q₂ : K[X]) :
    finiteFreeAddConv d p (q₁ + q₂) = finiteFreeAddConv d p q₁ + finiteFreeAddConv d p q₂ := by
  rw [finiteFreeAddConv_comm, finiteFreeAddConv_add_left,
    finiteFreeAddConv_comm d q₁ p, finiteFreeAddConv_comm d q₂ p]

@[simp]
theorem finiteFreeAddConv_C_mul_right (d : ℕ) (a : K) (p q : K[X]) :
    finiteFreeAddConv d p (C a * q) = C a * finiteFreeAddConv d p q := by
  rw [finiteFreeAddConv_comm, finiteFreeAddConv_C_mul_left, finiteFreeAddConv_comm]

private lemma mul_descFactorial_eq_succ (m k : ℕ) :
    (m + 1) * m.descFactorial k = (m + 1).descFactorial (k + 1) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hm : m + 1 - (k + 1) = m - k := by omega
    rw [hm, ← ih m]; ring

private lemma iterate_derivative_X_pow (m k : ℕ) :
    (Polynomial.derivative^[k] (X ^ m : K[X])) =
      if k ≤ m then C ((m.descFactorial k : ℕ) : K) * X ^ (m - k) else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, derivative_X_pow, map_natCast]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel, ← C_eq_natCast]
      have hlin : Polynomial.derivative^[k] (C ((m' + 1 : ℕ) : K) * X ^ m') =
          C ((m' + 1 : ℕ) : K) * Polynomial.derivative^[k] (X ^ m') := by
        rw [← smul_eq_C_mul, ← smul_eq_C_mul,
          ← pow_apply_eq_iterate (Polynomial.derivative : Module.End K K[X]),
          ← pow_apply_eq_iterate (Polynomial.derivative : Module.End K K[X]), map_smul]
      rw [hlin, ih m']
      split_ifs with hk1 hk2 hk2
      · rw [← mul_assoc, ← C_mul, ← Nat.cast_mul, mul_descFactorial_eq_succ]
        have hsub : m' + 1 - (k + 1) = m' - k := by omega
        rw [hsub]
      · omega
      · omega
      · rw [mul_zero]

/-- **Differential-operator formula for finite free additive convolution**: for `p.natDegree ≤ d`,
`p ⊞_d q = ∑_{k=0}^d ((-1)^k / k!) * (a_k^q / binom(d, k)) * p^{(k)}`. -/
theorem finiteFreeAddConv_eq_sum_iterate_derivative {d : ℕ} {p : K[X]} (hp : p.natDegree ≤ d)
    (q : K[X]) :
    finiteFreeAddConv d p q =
      ∑ k ∈ range (d + 1),
        C ((-1 : K) ^ k / (k ! : K) * (signedCoeff d q k / (d.choose k : K))) *
          (Polynomial.derivative^[k] p) := by
  have hbasis : ∀ m ≤ d,
      finiteFreeAddConv d (X ^ m : K[X]) q =
        ∑ k ∈ range (d + 1),
          C ((-1 : K) ^ k / (k ! : K) * (signedCoeff d q k / (d.choose k : K))) *
            (Polynomial.derivative^[k] (X ^ m : K[X])) := fun m hm ↦ by
    ext j
    rw [finsetSum_coeff]
    by_cases hj : j ≤ d
    · have hLHS : (finiteFreeAddConv d (X ^ m : K[X]) q).coeff j =
          (-1 : K) ^ (d - j) * signedCoeff d (finiteFreeAddConv d (X ^ m : K[X]) q) (d - j) := by
        rw [signedCoeff_def, Nat.sub_sub_self hj, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
          one_pow, one_mul]
      rw [hLHS, signedCoeff_finiteFreeAddConv d _ q (Nat.sub_le d j)]
      have hsc_Xm : ∀ i ≤ d, signedCoeff d (X ^ m : K[X]) i =
          if i = d - m then (-1 : K) ^ (d - m) else 0 := fun i hi ↦ by
        rw [signedCoeff_def, coeff_X_pow]
        split_ifs with hi1 hi2 hi2
        · have heq : i = d - m := by omega
          rw [heq, mul_one]
        · exfalso; omega
        · exfalso; omega
        · rw [mul_zero]
      have hRHS : (∑ k ∈ range (d + 1),
          (C ((-1 : K) ^ k / (k ! : K) * (signedCoeff d q k / (d.choose k : K))) *
            (Polynomial.derivative^[k] (X ^ m : K[X]))).coeff j) =
          if j ≤ m then
            (-1 : K) ^ (m - j) / ((m - j)! : K) *
              (signedCoeff d q (m - j) / (d.choose (m - j) : K)) *
              ((m.descFactorial (m - j) : ℕ) : K)
          else 0 := by
        have hterm : ∀ k ∈ range (d + 1),
            (C ((-1 : K) ^ k / (k ! : K) * (signedCoeff d q k / (d.choose k : K))) *
              (Polynomial.derivative^[k] (X ^ m : K[X]))).coeff j =
              if k ≤ m ∧ m - k = j then
                (-1 : K) ^ k / (k ! : K) * (signedCoeff d q k / (d.choose k : K)) *
                  ((m.descFactorial k : ℕ) : K)
              else 0 := fun k _ ↦ by
          rw [iterate_derivative_X_pow, coeff_C_mul]
          split_ifs with hk hkm hkm
          · rw [coeff_C_mul_X_pow]; simp [hkm.2.symm]
          · rw [coeff_C_mul_X_pow]; simp [show j ≠ m - k from fun h ↦ hkm ⟨hk, h.symm⟩]
          · exfalso; exact hk hkm.1
          · simp
        rw [Finset.sum_congr rfl hterm]
        split_ifs with hjm
        · rw [Finset.sum_eq_single (m - j)]
          · simp [Nat.sub_le m j, show m - (m - j) = j by omega]
          · intro b _ hne
            simp [show ¬(b ≤ m ∧ m - b = j) from fun h ↦ hne (by omega)]
          · intro hmem
            exact False.elim (hmem (mem_range.mpr (by omega)))
        · refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [show ¬(k ≤ m ∧ m - k = j) from fun h ↦ hjm (by omega)]
      rw [hRHS]
      by_cases hjm : j ≤ m
      · simp only [hjm, ↓reduceIte]
        rw [Finset.sum_eq_single (d - m)]
        · rw [hsc_Xm (d - m) (Nat.sub_le d m)]
          simp only [↓reduceIte]
          have hdsub : d - j - (d - m) = m - j := by omega
          rw [hdsub]
          have hmjd : m - j ≤ d := by omega
          have hchoose_ne : (d.choose (m - j) : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hmjd))
          have hk_ne : ((m - j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hdf_ne : (d ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hdj_ne : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hch_eq : (d.choose (m - j) : K) * ((m - j)! : K) * ((d - (m - j))! : K) =
              (d ! : K) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmjd
          have hm_desc : ((m.descFactorial (m - j) : ℕ) : K) * (j ! : K) = (m ! : K) := by
            have h1 := Nat.descFactorial_eq_factorial_mul_choose m (m - j)
            have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le m j)
            have h3 : m - (m - j) = j := by omega
            rw [h3] at h2
            exact_mod_cast (by
              calc m.descFactorial (m - j) * j !
                  = m.choose (m - j) * (m - j)! * j ! := by rw [h1]; ring
                _ = m ! := by rw [h2])
          have hd_sub_sub : d - (d - j) = j := by omega
          have hd_sub_dm : d - (d - m) = m := by omega
          rw [hd_sub_sub, hd_sub_dm]
          have hsign : (-1 : K) ^ (d - j) * (-1 : K) ^ (d - m) = (-1 : K) ^ (m - j) := by
            have : ((-1 : K) ^ (d - j)) * ((-1 : K) ^ (d - m)) =
                (-1 : K) ^ (d - j + (d - m)) := (pow_add (-1 : K) _ _).symm
            rw [this]
            have hpar : ∃ t, d - j + (d - m) = 2 * t + (m - j) := ⟨d - m, by omega⟩
            rcases hpar with ⟨t, ht⟩
            rw [ht, pow_add, pow_mul, neg_one_pow_two, one_pow, one_mul]
          field_simp [hchoose_ne, hk_ne, hdf_ne, hdj_ne]
          push_cast
          calc
            (-1 : K) ^ (d - j) * ((m ! : K) * ((d - (m - j))! : K)) * (-1 : K) ^ (d - m) *
                signedCoeff d q (m - j) * ((m - j)! : K) * (d.choose (m - j) : K)
                = ((-1 : K) ^ (d - j) * (-1 : K) ^ (d - m)) * (m ! : K) *
                    ((d.choose (m - j) : K) * ((m - j)! : K) * ((d - (m - j))! : K)) *
                    signedCoeff d q (m - j) := by ring
            _ = (d ! : K) * (j ! : K) * signedCoeff d q (m - j) * (-1 : K) ^ (m - j) *
                  ((m.descFactorial (m - j) : ℕ) : K) := by
                rw [hsign, hch_eq, ← hm_desc]; ring
        · intro i hi hne
          have hid : i ≤ d := by
            have hi' := mem_range.mp hi
            omega
          simp [hsc_Xm i hid, hne]
        · intro hmem
          exact False.elim (hmem (mem_range.mpr (by omega)))
      · simp only [hjm, ↓reduceIte]
        rw [Finset.sum_eq_zero, mul_zero]
        intro i hi
        have hid : i ≤ d := by
          have hi' := mem_range.mp hi
          omega
        rw [hsc_Xm i hid]
        split_ifs with hidm
        · exfalso
          have hi_le : i ≤ d - j := Nat.lt_succ_iff.mp (mem_range.mp hi)
          omega
        · simp
    · have hdeg1 : (finiteFreeAddConv d (X ^ m : K[X]) q).natDegree ≤ d :=
        natDegree_finiteFreeAddConv_le d _ q
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1 (not_le.mp hj))]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [coeff_C_mul, iterate_derivative_X_pow]
      split_ifs with hk
      · rw [coeff_C_mul_X_pow]; simp [show j ≠ m - k by omega]
      · simp
  have hp_sum : p = ∑ i ∈ range (d + 1), C ((-1 : K) ^ i * signedCoeff d p i) * X ^ (d - i) :=
    eq_sum_signedCoeff hp
  conv_lhs => rw [hp_sum]
  conv_rhs => rw [hp_sum]
  have hlin_conv : ∀ s : Finset ℕ, ∀ f : ℕ → K[X],
      finiteFreeAddConv d (∑ i ∈ s, f i) q = ∑ i ∈ s, finiteFreeAddConv d (f i) q := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [finiteFreeAddConv_def, signedCoeff_def]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, finiteFreeAddConv_add_left, ih]
  rw [hlin_conv]
  have hconv_eq :
      (∑ i ∈ range (d + 1),
        finiteFreeAddConv d (C ((-1 : K) ^ i * signedCoeff d p i) * X ^ (d - i)) q) =
      ∑ i ∈ range (d + 1),
        C ((-1 : K) ^ i * signedCoeff d p i) *
          ∑ k ∈ range (d + 1),
            C ((-1 : K) ^ k / (k ! : K) * (signedCoeff d q k / (d.choose k : K))) *
              (Polynomial.derivative^[k] (X ^ (d - i) : K[X])) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [finiteFreeAddConv_C_mul_left, hbasis (d - i) (Nat.sub_le d i)]
  rw [hconv_eq]
  have hlin_iter : ∀ (k : ℕ) (f : K[X]) (c : K),
      Polynomial.derivative^[k] (C c * f) = C c * Polynomial.derivative^[k] f := by
    intro k f c
    rw [← smul_eq_C_mul, ← smul_eq_C_mul,
      ← pow_apply_eq_iterate (Polynomial.derivative : Module.End K K[X]),
      ← pow_apply_eq_iterate (Polynomial.derivative : Module.End K K[X]), map_smul]
  have hlin_iter_sum : ∀ (k : ℕ) (s : Finset ℕ) (f : ℕ → K[X]),
      Polynomial.derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[k] (f i) := by
    intro k s f
    rw [← pow_apply_eq_iterate (Polynomial.derivative : Module.End K K[X]), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_apply_eq_iterate]
  simp_rw [hlin_iter_sum, hlin_iter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Differentiation commutes with finite free additive convolution on the left whenever
`p.natDegree ≤ d`. -/
theorem derivative_finiteFreeAddConv_left {d : ℕ} {p : K[X]} (hp : p.natDegree ≤ d) (q : K[X]) :
    (finiteFreeAddConv d p q).derivative = finiteFreeAddConv d p.derivative q := by
  have hp' : p.derivative.natDegree ≤ d :=
    natDegree_le_of_degree_le (degree_derivative_le.trans (degree_le_of_natDegree_le hp))
  rw [finiteFreeAddConv_eq_sum_iterate_derivative hp q,
    finiteFreeAddConv_eq_sum_iterate_derivative hp' q, derivative_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [derivative_mul, derivative_C, zero_mul, zero_add]
  congr 1
  exact (Function.iterate_succ_apply' Polynomial.derivative k p).symm.trans
    (Function.iterate_succ_apply Polynomial.derivative k p)

/-- Differentiation commutes with finite free additive convolution on the right whenever
`q.natDegree ≤ d`. -/
theorem derivative_finiteFreeAddConv_right {d : ℕ} {p q : K[X]} (hq : q.natDegree ≤ d) :
    (finiteFreeAddConv d p q).derivative = finiteFreeAddConv d p q.derivative := by
  rw [finiteFreeAddConv_comm, derivative_finiteFreeAddConv_left hq, finiteFreeAddConv_comm]

/-- **Differential-operator classification**: any `K`-linear endomorphism `T` of
`Polynomial.degreeLE K d` commuting with differentiation satisfies `T(p) = p ⊞_d T(X^d)`. -/
theorem linearMap_commute_derivative_eq_finiteFreeAddConv {d : ℕ}
    (T : Module.End K (Polynomial.degreeLE K d))
    (hcomm : ∀ p : Polynomial.degreeLE K d,
      (T ⟨(p : K[X]).derivative,
          mem_degreeLE.mpr (degree_derivative_le.trans (mem_degreeLE.mp p.2))⟩ : K[X]) =
        (T p : K[X]).derivative)
    (p : Polynomial.degreeLE K d) :
    (T p : K[X]) =
      finiteFreeAddConv d (p : K[X])
        (T ⟨X ^ d, mem_degreeLE.mpr
          (degree_le_of_natDegree_le (natDegree_X_pow_le d))⟩ : K[X]) := by
  let q₀ : Polynomial.degreeLE K d :=
    T ⟨X ^ d, mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_X_pow_le d))⟩
  let diff : Polynomial.degreeLE K d → K[X] := fun u ↦
    (T u : K[X]) - finiteFreeAddConv d (u : K[X]) (q₀ : K[X])
  have hdiff_congr : ∀ {a b : Polynomial.degreeLE K d}, (a : K[X]) = (b : K[X]) → diff a = diff b :=
    fun h ↦ congrArg diff (Subtype.ext h)
  have hdiff_deriv : ∀ u : Polynomial.degreeLE K d,
      diff ⟨(u : K[X]).derivative,
          mem_degreeLE.mpr (degree_derivative_le.trans (mem_degreeLE.mp u.2))⟩ =
        (diff u).derivative := fun u ↦ by
    have hu_deg : (u : K[X]).natDegree ≤ d := natDegree_le_of_degree_le (mem_degreeLE.mp u.2)
    dsimp [diff]
    rw [derivative_sub, hcomm u, derivative_finiteFreeAddConv_left hu_deg]
  have hdiff_pow : ∀ j m : ℕ, d - m = j → (hm : m ≤ d) →
      diff ⟨X ^ m, mem_degreeLE.mpr (degree_le_of_natDegree_le
        ((natDegree_X_pow_le m).trans hm))⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro m hjm hm
      have hm_eq : m = d := by omega
      subst hm_eq
      dsimp [diff, q₀]
      have hcon : (⟨X ^ m, mem_degreeLE.mpr (degree_le_of_natDegree_le
          ((natDegree_X_pow_le m).trans hm))⟩ : Polynomial.degreeLE K m) =
          ⟨X ^ m, mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_X_pow_le m))⟩ := rfl
      rw [hcon, X_pow_finiteFreeAddConv (natDegree_le_of_degree_le (mem_degreeLE.mp q₀.2)),
        sub_self]
    | succ j ih =>
      intro m hjm hm
      have hm_lt : m < d := by omega
      have hsucc := ih (m + 1) (by omega) (by omega)
      have hm_mem : (X ^ m : K[X]) ∈ Polynomial.degreeLE K d :=
        mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_X_pow_le m).trans hm))
      have hm1_mem : (X ^ (m + 1) : K[X]) ∈ Polynomial.degreeLE K d :=
        mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_X_pow_le (m + 1)).trans (by omega)))
      have hderiv_X : ((X ^ (m + 1) : K[X])).derivative = ((m + 1 : ℕ) : K) • X ^ m := by
        rw [derivative_X_pow, Nat.add_sub_cancel, smul_eq_C_mul, C_eq_natCast]
      have hsub_eq : (⟨((X ^ (m + 1) : K[X])).derivative,
            mem_degreeLE.mpr (degree_derivative_le.trans (mem_degreeLE.mp hm1_mem))⟩ :
          Polynomial.degreeLE K d) = ((m + 1 : ℕ) : K) • ⟨X ^ m, hm_mem⟩ := by
        ext1
        simp [hderiv_X]
      have hlin_diff : ∀ c : K, ∀ u : Polynomial.degreeLE K d, diff (c • u) = C c * diff u := by
        intro c u
        dsimp [diff]
        rw [map_smul, SetLike.val_smul, smul_eq_C_mul, smul_eq_C_mul,
          finiteFreeAddConv_C_mul_left, mul_sub]
      have hzero : C ((m + 1 : ℕ) : K) * diff ⟨X ^ m, hm_mem⟩ = 0 := by
        rw [← hlin_diff, ← hsub_eq, hdiff_deriv ⟨X ^ (m + 1), hm1_mem⟩,
          hdiff_congr (show (⟨X ^ (m + 1), hm1_mem⟩ : Polynomial.degreeLE K d).1 =
            (⟨X ^ (m + 1), _⟩ : Polynomial.degreeLE K d).1 from rfl), hsucc, derivative_zero]
      have hc0 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hc0_poly : C ((m + 1 : ℕ) : K) ≠ 0 := C_ne_zero.mpr hc0
      rcases mul_eq_zero.mp hzero with hc | hres
      · exact False.elim (hc0_poly hc)
      · exact hres
  have hp_deg : (p : K[X]).natDegree ≤ d := natDegree_le_of_degree_le (mem_degreeLE.mp p.2)
  have hp_repr : p = ∑ i ∈ range (d + 1),
      ((-1 : K) ^ i * signedCoeff d (p : K[X]) i) •
        (⟨X ^ (d - i), mem_degreeLE.mpr (degree_le_of_natDegree_le
          ((natDegree_X_pow_le (d - i)).trans (Nat.sub_le d i)))⟩ :
          Polynomial.degreeLE K d) := by
    ext1
    simp only [Submodule.coe_sum, SetLike.val_smul, smul_eq_C_mul]
    exact eq_sum_signedCoeff hp_deg
  have hdiff_zero : diff p = 0 := by
    rw [hp_repr]
    have hdiff_sum : ∀ s : Finset ℕ,
        ∀ f : ℕ → Polynomial.degreeLE K d,
        diff (∑ i ∈ s, f i) = ∑ i ∈ s, diff (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => dsimp [diff]; simp [finiteFreeAddConv_def, signedCoeff_def]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : ∀ u v : Polynomial.degreeLE K d, diff (u + v) = diff u + diff v := by
          intro u v
          dsimp [diff]
          rw [map_add, Submodule.coe_add, finiteFreeAddConv_add_left]
          ring
        rw [hadd, ih]
    have hdiff_smul : ∀ (c : K) (u : Polynomial.degreeLE K d), diff (c • u) = C c * diff u := by
      intro c u
      dsimp [diff]
      rw [map_smul, SetLike.val_smul, smul_eq_C_mul, smul_eq_C_mul, finiteFreeAddConv_C_mul_left]
      ring
    rw [hdiff_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hdiff_smul, hdiff_pow i (d - i) (by omega) (Nat.sub_le d i), mul_zero]
  exact sub_eq_zero.mp hdiff_zero

end CharZeroField

open PaperLib.Polynomial in
/-- **Real-rootedness preservation on `degreeLE ℝ d`**: `finiteFreeAddConv d p q` splits over `ℝ`
whenever `p, q ∈ degreeLE ℝ d` both split over `ℝ` (without requiring monicity or degree `d`). -/
theorem splits_finiteFreeAddConv_degreeLE {d : ℕ} {p q : ℝ[X]} (hp_deg : p.natDegree ≤ d)
    (hps : p.Splits) (hq_deg : q.natDegree ≤ d) (hqs : q.Splits) :
    (finiteFreeAddConv d p q).Splits := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [finiteFreeAddConv_def, signedCoeff_def, coeff_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, C_0, Splits.zero]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [finiteFreeAddConv_def, signedCoeff_def, coeff_zero, mul_zero,
      Finset.sum_const_zero, C_0, zero_mul, Splits.zero]
  let αN : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j / (j ! : ℂ) * (Complex.ofReal (signedCoeff d q j) / (d.choose j : ℂ))
  let α : Fin (d + 1) → ℂ := fun j ↦ αN (j : ℕ)
  let T : Module.End ℂ (Polynomial.degreeLE ℂ d) := sumIterateDerivativeEnd d α
  have hT_eq : ∀ u : Polynomial.degreeLE ℂ d,
      (T u : ℂ[X]) = finiteFreeAddConv d (u : ℂ[X]) (q.map (algebraMap ℝ ℂ)) := fun u ↦ by
    have hu_deg : (u : ℂ[X]).natDegree ≤ d := natDegree_le_of_degree_le (mem_degreeLE.mp u.2)
    rw [coe_sumIterateDerivativeEnd_apply,
      Fin.sum_univ_eq_sum_range (fun j ↦ C (αN j) * (Polynomial.derivative^[j] (u : ℂ[X]))),
      finiteFreeAddConv_eq_sum_iterate_derivative hu_deg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [signedCoeff_map]
    rfl
  let pC : Polynomial.degreeLE ℂ d :=
    ⟨p.map (algebraMap ℝ ℂ),
      mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_map_le.trans hp_deg))⟩
  have hconvC :
      (finiteFreeAddConv d p q).map (algebraMap ℝ ℂ) = (T pC : ℂ[X]) := by
    rw [hT_eq pC, map_finiteFreeAddConv]
  have hTXd :
      (T ⟨X ^ d, X_pow_mem_degreeLE le_rfl⟩ : ℂ[X]) = q.map (algebraMap ℝ ℂ) := by
    rw [hT_eq, X_pow_finiteFreeAddConv (natDegree_map_le.trans hq_deg)]
  have hsym_eq :
      borceaBrandenSymbol d ((Polynomial.degreeLE ℂ d).subtype.comp T) =
        Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)
          (q.map (algebraMap ℝ ℂ)) := by
    rw [borceaBrandenSymbol_sum_iterate_derivative, hTXd]
  have hqC_stab : IsUpperHalfPlaneStable (q.map (algebraMap ℝ ℂ)) :=
    isUpperHalfPlaneStable_map_complex_iff_splits.mpr ⟨hq0, hqs⟩
  have hpC_stab : IsUpperHalfPlaneStable (pC : ℂ[X]) :=
    isUpperHalfPlaneStable_map_complex_iff_splits.mpr ⟨hp0, hps⟩
  have hG_stab :
      PaperLib.MvPolynomial.IsUpperHalfPlaneStableOrZero
        (borceaBrandenSymbol d ((Polynomial.degreeLE ℂ d).subtype.comp T)) := by
    rw [hsym_eq]
    exact hqC_stab.aeval_add_fin_two.isUpperHalfPlaneStableOrZero
  have hres := isUpperHalfPlaneStableOrZero_of_borceaBrandenSymbol
    hG_stab hpC_stab.isUpperHalfPlaneStableOrZero
  change IsUpperHalfPlaneStableOrZero (T pC : ℂ[X]) at hres
  rw [← hconvC] at hres
  rcases hres with hzero | hstab
  · have hzeroR : finiteFreeAddConv d p q = 0 :=
      Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
        (by simpa using hzero)
    rw [hzeroR]
    exact Splits.zero
  · exact (isUpperHalfPlaneStable_map_complex_iff_splits.mp hstab).2

/-- **Leake–Ryder characterization**: an `ℝ`-linear endomorphism `T` of `Polynomial.degreeLE ℝ d`
commutes with differentiation and preserves real-rootedness if and only if
`T(p) = p ⊞_d q` for some real-rooted `q ∈ Polynomial.degreeLE ℝ d`. -/
theorem linearMap_commute_derivative_splits_iff {d : ℕ}
    (T : Module.End ℝ (Polynomial.degreeLE ℝ d)) :
    ((∀ p : Polynomial.degreeLE ℝ d,
        (T ⟨(p : ℝ[X]).derivative,
            mem_degreeLE.mpr (degree_derivative_le.trans (mem_degreeLE.mp p.2))⟩ : ℝ[X]) =
          (T p : ℝ[X]).derivative) ∧
      (∀ p : Polynomial.degreeLE ℝ d, (p : ℝ[X]).Splits → (T p : ℝ[X]).Splits)) ↔
      ∃ q ∈ Polynomial.degreeLE ℝ d, q.Splits ∧
        ∀ p : Polynomial.degreeLE ℝ d, (T p : ℝ[X]) = finiteFreeAddConv d (p : ℝ[X]) q := by
  constructor
  · rintro ⟨hcomm, hpres⟩
    let xd : Polynomial.degreeLE ℝ d :=
      ⟨X ^ d, mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_X_pow_le d))⟩
    have hxd_splits : (xd : ℝ[X]).Splits := by
      change (X ^ d : ℝ[X]).Splits
      clear hpres hcomm T
      induction d with
      | zero => simp [Splits.one]
      | succ k ih => rw [pow_succ]; exact Splits.mul ih Splits.X
    refine ⟨(T xd : ℝ[X]), (T xd).2, hpres xd hxd_splits, fun p ↦ ?_⟩
    exact linearMap_commute_derivative_eq_finiteFreeAddConv T hcomm p
  · rintro ⟨q, hq_mem, hq_splits, hT⟩
    have hq_deg : q.natDegree ≤ d := natDegree_le_of_degree_le (mem_degreeLE.mp hq_mem)
    refine ⟨fun p ↦ ?_, fun p hp_splits ↦ ?_⟩
    · have hp_deg : (p : ℝ[X]).natDegree ≤ d := natDegree_le_of_degree_le (mem_degreeLE.mp p.2)
      rw [hT, hT p, derivative_finiteFreeAddConv_left hp_deg]
    · have hp_deg : (p : ℝ[X]).natDegree ≤ d := natDegree_le_of_degree_le (mem_degreeLE.mp p.2)
      rw [hT p]
      exact splits_finiteFreeAddConv_degreeLE hp_deg hp_splits hq_deg hq_splits

end DiffOpAndConv

end Polynomial
