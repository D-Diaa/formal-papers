module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
import PaperLib.Analysis.SpecialFunctions.LogSineBinomial

/-!
# Generalized Real Binomial Multisection

This module extends the boundary binomial series to all real exponents $\gamma \ge 0$, proves
discrete orthogonality for complex roots of unity and the principal-branch evaluation of
$(1 + e^{i\theta})^\gamma$ on $(-\pi, \pi)$, and establishes the generalized binomial multisection
and alternating multisection identities for $\binom{\gamma}{t + k s}$ ($0 \le t < s$), together with
sharpness counterexamples showing that neither $t < s$ nor $\gamma \ge 0$ can be relaxed.

## Main results

* `PaperLib.Real.summable_abs_ringChoose_of_nonneg`:
  $\sum_{m=0}^\infty \left|\binom{\gamma}{m}\right| < \infty$ for all $\gamma \ge 0$.
* `PaperLib.Real.hasSum_ringChoose_mul_cpow_of_nonneg`: boundary binomial series
  $\sum_{m=0}^\infty \binom{\gamma}{m} z^m = (1 + z)^\gamma$ for $\gamma \ge 0$ and $\|z\| \le 1$.
* `PaperLib.Complex.sum_rootOfUnity_pow_eq_ite`: discrete orthogonality of $s$-th roots of unity.
* `PaperLib.Complex.one_add_exp_I_mul_cpow`: evaluation of $(1 + e^{i\theta})^\gamma$ for
  $\theta \in (-\pi, \pi)$.
* `PaperLib.Real.summable_abs_ringChoose_add_mul_of_nonneg`,
  `PaperLib.Real.summable_ringChoose_add_mul_of_nonneg`:
  absolute and ordinary summability of the multisected coefficients $\binom{\gamma}{t + k s}$.
* `PaperLib.Real.hasSum_ringChoose_add_mul_complex`,
  `PaperLib.Real.tsum_ringChoose_add_mul_complex`,
  `PaperLib.Real.hasSum_ringChoose_add_mul`, `PaperLib.Real.tsum_ringChoose_add_mul`: complex and
  real-valued generalized binomial multisection for $\gamma \ge 0$ and $t < s$.
* `PaperLib.Real.hasSum_neg_one_pow_mul_ringChoose_add_mul_complex`,
  `PaperLib.Real.tsum_neg_one_pow_mul_ringChoose_add_mul_complex`,
  `PaperLib.Real.hasSum_neg_one_pow_mul_ringChoose_add_mul`,
  `PaperLib.Real.tsum_neg_one_pow_mul_ringChoose_add_mul`: alternating binomial multisection
  $\sum_{k=0}^\infty (-1)^k \binom{\gamma}{t + k s}$ for $\gamma \ge 0$ and $t < s$.
* `PaperLib.Real.tsum_ringChoose_add_mul_ne_of_le`,
  `PaperLib.Real.not_summable_ringChoose_neg_one`: sharpness counterexamples at $t = s$
  ($\gamma = 1, s = t = 2$) and $\gamma = -1$.

## References

* Louis Comtet, *Advanced Combinatorics*, Springer, 1974.
  DOI: `10.1007/978-94-010-2196-8`.
* George E. Andrews, Richard Askey, and Ranjan Roy, *Special Functions*,
  Cambridge University Press, 1999.
  DOI: `10.1017/cbo9781107325937`.
* Francesco Brenti, *Unimodal, log-concave and Pólya frequency sequences in combinatorics*,
  Memoirs of the American Mathematical Society, 1989.
  DOI: `10.1090/memo/0413`.
* Wilhelm Magnus, Fritz Oberhettinger, and Raj Pal Soni,
  *Formulas and Theorems for the Special Functions of Mathematical Physics*, Springer, 1966.
  DOI: `10.1007/978-3-662-11761-3`.
-/

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Boundary binomial series for nonnegative exponents -/

/-- For every real $\gamma \ge 0$, the generalized binomial coefficients $\binom{\gamma}{m}$
are absolutely summable: $\sum_{m=0}^\infty \left|\binom{\gamma}{m}\right| < \infty$. -/
theorem summable_abs_ringChoose_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    Summable fun m : ℕ ↦ |Ring.choose γ m| := by
  rcases hγ.eq_or_lt with rfl | hγ
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    rw [Finset.mem_singleton] at hm
    simp [Ring.choose_zero_ite ℝ m, hm]
  · exact summable_abs_ringChoose_of_pos hγ

/-- Boundary binomial series on the closed unit disk: for every real $\gamma \ge 0$ and every
$z \in \mathbb{C}$ with $\|z\| \le 1$,
$$\sum_{m=0}^\infty \binom{\gamma}{m} z^m = (1 + z)^\gamma.$$ -/
theorem hasSum_ringChoose_mul_cpow_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ ((Ring.choose γ m : ℝ) : ℂ) * z ^ m) ((1 + z) ^ (γ : ℂ)) := by
  rcases hγ.eq_or_lt with rfl | hγ
  · rw [_root_.Complex.ofReal_zero, _root_.Complex.cpow_zero]
    have h0 : ((Ring.choose (0 : ℝ) 0 : ℝ) : ℂ) * z ^ 0 = 1 := by
      simp [Ring.choose_zero_ite ℝ 0]
    rw [← h0]
    exact hasSum_single 0 fun m hm ↦ by simp [Ring.choose_zero_ite ℝ m, hm]
  · have hz' : ‖-z‖ ≤ 1 := by simpa only [norm_neg] using hz
    have hhs := hasSum_ringChoose_mul_pow_of_pos hγ hz'
    rw [sub_neg_eq_add] at hhs
    refine hhs.congr_fun fun m ↦ ?_
    rw [show (-z) ^ m = (-1 : ℂ) ^ m * z ^ m by rw [← neg_one_mul z, mul_pow]]
    calc
      ((Ring.choose γ m : ℝ) : ℂ) * z ^ m
          = (-1 : ℂ) ^ (m + m) * (((Ring.choose γ m : ℝ) : ℂ) * z ^ m) := by
        rw [Even.neg_one_pow ⟨m, rfl⟩, one_mul]
      _ = (-1 : ℂ) ^ m * ((Ring.choose γ m : ℝ) : ℂ) * ((-1 : ℂ) ^ m * z ^ m) := by
        rw [pow_add]; ring

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex

/-! ### Root-of-unity orthogonality and unit-circle power evaluation -/

/-- Discrete orthogonality of $s$-th roots of unity: for every natural number $s > 0$ and every
$m \in \mathbb{Z}$,
$$\frac{1}{s} \sum_{j=0}^{s-1} \exp\!\left(\frac{2\pi i j m}{s}\right)
  = \begin{cases} 1 & \text{if } s \mid m, \\ 0 & \text{otherwise.} \end{cases}$$ -/
theorem sum_rootOfUnity_pow_eq_ite {s : ℕ} (hs : 0 < s) (m : ℤ) :
    (1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (m : ℂ) / (s : ℂ)) =
      if (s : ℤ) ∣ m then 1 else 0 := by
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  let w : ℂ := _root_.Complex.exp (2 * _root_.Real.pi * _root_.Complex.I * (m : ℂ) / (s : ℂ))
  have hpow (j : ℕ) :
      _root_.Complex.exp
          (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (m : ℂ) / (s : ℂ)) = w ^ j := by
    dsimp only [w]
    rw [← _root_.Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    have hw : w = 1 := by
      dsimp only [w]
      rw [show 2 * (_root_.Real.pi : ℂ) * _root_.Complex.I * (((s : ℤ) * k : ℤ) : ℂ) / (s : ℂ) =
          (k : ℂ) * (2 * _root_.Real.pi * _root_.Complex.I) by push_cast; field_simp [hsC]]
      exact _root_.Complex.exp_int_mul_two_pi_mul_I k
    simp [hw, hsC]
  · have hw : w ≠ 1 := by
      intro hw1
      obtain ⟨k, hk⟩ := _root_.Complex.exp_eq_one_iff.mp hw1
      have h2piI : (2 * (_root_.Real.pi : ℂ) * _root_.Complex.I) ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero two_ne_zero (_root_.Complex.ofReal_ne_zero.mpr _root_.Real.pi_ne_zero))
          _root_.Complex.I_ne_zero
      have hmc : (m : ℂ) = ((s : ℤ) * k : ℤ) := by
        push_cast
        have hmul := congrArg (· * (s : ℂ)) hk
        rw [div_mul_cancel₀ _ hsC] at hmul
        exact mul_left_cancel₀ h2piI (by linear_combination hmul)
      exact hm ⟨k, Int.cast_injective hmc⟩
    have hws : w ^ s = 1 := by
      dsimp only [w]
      rw [← _root_.Complex.exp_nat_mul,
        show (s : ℂ) * (2 * _root_.Real.pi * _root_.Complex.I * (m : ℂ) / (s : ℂ)) =
          (m : ℂ) * (2 * _root_.Real.pi * _root_.Complex.I) by field_simp [hsC]]
      exact _root_.Complex.exp_int_mul_two_pi_mul_I m
    rw [geom_sum_eq hw s, hws, sub_self, zero_div, mul_zero]

/-- Principal-branch evaluation of $(1 + e^{i\theta})^\gamma$ on the open arc
$\theta \in (-\pi, \pi)$:
$$(1 + e^{i\theta})^\gamma
  = \left(2 \cos \frac{\theta}{2}\right)^\gamma e^{i \theta \gamma / 2}.$$ -/
theorem one_add_exp_I_mul_cpow {θ : ℝ} (hθ : θ ∈ Set.Ioo (-_root_.Real.pi) _root_.Real.pi)
    (γ : ℝ) :
    (1 + _root_.Complex.exp (_root_.Complex.I * (θ : ℂ))) ^ (γ : ℂ) =
      ((2 * _root_.Real.cos (θ / 2)) ^ γ : ℝ) *
        _root_.Complex.exp (_root_.Complex.I * ((θ / 2 * γ : ℝ) : ℂ)) := by
  have hcos : 0 < 2 * _root_.Real.cos (θ / 2) :=
    mul_pos two_pos (_root_.Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have hfac : 1 + _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)) =
      ((2 * _root_.Real.cos (θ / 2) : ℝ) : ℂ) *
        _root_.Complex.exp (_root_.Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    have he1 : _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)) =
        _root_.Complex.exp (_root_.Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          _root_.Complex.exp (_root_.Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [← _root_.Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcosC : ((2 * _root_.Real.cos (θ / 2) : ℝ) : ℂ) =
        _root_.Complex.exp (_root_.Complex.I * ((θ / 2 : ℝ) : ℂ)) +
          _root_.Complex.exp (-_root_.Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [_root_.Complex.ofReal_mul, _root_.Complex.ofReal_ofNat, _root_.Complex.ofReal_cos,
        _root_.Complex.cos]
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      field_simp [h2]
    have hprod : _root_.Complex.exp (-_root_.Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        _root_.Complex.exp (_root_.Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
      rw [← _root_.Complex.exp_add]
      simp
    rw [he1, hcosC, add_mul, hprod]
    ring
  have hne : 1 + _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)) ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (_root_.Complex.ofReal_ne_zero.mpr hcos.ne') (_root_.Complex.exp_ne_zero _)
  have hlog : _root_.Complex.log (1 + _root_.Complex.exp (_root_.Complex.I * (θ : ℂ))) =
      (_root_.Real.log (2 * _root_.Real.cos (θ / 2)) : ℂ) +
        _root_.Complex.I * ((θ / 2 : ℝ) : ℂ) := by
    rw [hfac, _root_.Complex.log_ofReal_mul hcos (_root_.Complex.exp_ne_zero _),
      _root_.Complex.log_exp (by simp; linarith [hθ.1, _root_.Real.pi_pos])
        (by simp; linarith [hθ.2, _root_.Real.pi_pos]),
      _root_.Complex.ofReal_log hcos.le]
  rw [_root_.Complex.cpow_def_of_ne_zero hne, hlog, _root_.Complex.ofReal_cpow hcos.le,
    _root_.Complex.cpow_def_of_ne_zero (_root_.Complex.ofReal_ne_zero.mpr hcos.ne'),
    _root_.Complex.ofReal_log hcos.le, ← _root_.Complex.exp_add]
  congr 1
  push_cast
  ring

end PaperLib.Complex

namespace PaperLib.Real

open _root_.Real

/-! ### Generalized binomial multisection -/

/-- For every real $\gamma \ge 0$, offset $t \in \mathbb{N}$, and modulus $s > 0$, the multisected
generalized binomial coefficients $\binom{\gamma}{t + k s}$ are absolutely summable. -/
theorem summable_abs_ringChoose_add_mul_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) {s : ℕ}
    (hs : 0 < s) : Summable fun k : ℕ ↦ |Ring.choose γ (t + k * s)| := by
  have hinj : Function.Injective (fun k : ℕ ↦ t + k * s) :=
    fun k₁ k₂ h ↦ mul_right_cancel₀ hs.ne' (add_left_cancel h)
  exact (summable_abs_ringChoose_of_nonneg hγ).comp_injective hinj

/-- For every real $\gamma \ge 0$, offset $t \in \mathbb{N}$, and modulus $s > 0$, the multisection
series $\sum_{k=0}^\infty \binom{\gamma}{t + k s}$ is summable. -/
theorem summable_ringChoose_add_mul_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) {s : ℕ}
    (hs : 0 < s) : Summable fun k : ℕ ↦ Ring.choose γ (t + k * s) :=
  (summable_abs_ringChoose_add_mul_of_nonneg hγ t hs).of_norm

/-- Generalized complex binomial multisection: for every real $\gamma \ge 0$ and integers
$0 \le t < s$,
$$\sum_{k=0}^\infty \binom{\gamma}{t + k s}
  = \frac{1}{s} \sum_{j=0}^{s-1} e^{-2\pi i j t / s}
    \left(1 + e^{2\pi i j / s}\right)^\gamma.$$ -/
theorem hasSum_ringChoose_add_mul_complex {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ} (hts : t < s) :
    HasSum (fun k : ℕ ↦ ((Ring.choose γ (t + k * s) : ℝ) : ℂ))
      ((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ))) ^ (γ : ℂ)) := by
  have hs : 0 < s := Nat.zero_lt_of_lt hts
  let ω : ℕ → ℂ := fun j ↦
    _root_.Complex.exp (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ))
  have hω_norm (j : ℕ) : ‖ω j‖ ≤ 1 := by
    have harg : 2 * (_root_.Real.pi : ℂ) * _root_.Complex.I * (j : ℂ) / (s : ℂ) =
        ((2 * _root_.Real.pi * (j : ℝ) / (s : ℝ) : ℝ) : ℂ) * _root_.Complex.I := by
      push_cast
      ring
    dsimp only [ω]
    rw [harg, _root_.Complex.norm_exp_ofReal_mul_I]
  have hsum_j : ∀ j ∈ Finset.range s,
      HasSum (fun m : ℕ ↦
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
            (((Ring.choose γ m : ℝ) : ℂ) * (ω j) ^ m))
        (_root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
          (1 + ω j) ^ (γ : ℂ)) := fun j _ ↦
    (hasSum_ringChoose_mul_cpow_of_nonneg hγ (hω_norm j)).mul_left _
  have htotal := (hasSum_sum hsum_j).mul_left (1 / (s : ℂ))
  have hterm (m : ℕ) :
      (1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
            (((Ring.choose γ m : ℝ) : ℂ) * (ω j) ^ m) =
        if (s : ℤ) ∣ (m : ℤ) - (t : ℤ) then ((Ring.choose γ m : ℝ) : ℂ) else 0 := by
    have hcongr : ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
          (((Ring.choose γ m : ℝ) : ℂ) * (ω j) ^ m) =
        ((Ring.choose γ m : ℝ) : ℂ) * ∑ j ∈ Finset.range s,
          _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) *
              (((m : ℤ) - (t : ℤ) : ℤ) : ℂ) / (s : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ω]
      rw [← _root_.Complex.exp_nat_mul]
      have hexp :
          _root_.Complex.exp
              (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
            _root_.Complex.exp
              ((m : ℂ) * (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ))) =
          _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) *
              (((m : ℤ) - (t : ℤ) : ℤ) : ℂ) / (s : ℂ)) := by
        rw [← _root_.Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination ((Ring.choose γ m : ℝ) : ℂ) * hexp
    rw [hcongr, mul_left_comm,
      PaperLib.Complex.sum_rootOfUnity_pow_eq_ite hs ((m : ℤ) - (t : ℤ))]
    split_ifs <;> simp
  have htotal' :
      HasSum (fun m : ℕ ↦
          if (s : ℤ) ∣ (m : ℤ) - (t : ℤ) then ((Ring.choose γ m : ℝ) : ℂ) else 0)
        ((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
            (1 + ω j) ^ (γ : ℂ)) :=
    htotal.congr_fun fun m ↦ (hterm m).symm
  let φ : ℕ → ℕ := fun k ↦ t + k * s
  have hφ : Function.Injective φ := fun k₁ k₂ h ↦ mul_right_cancel₀ hs.ne' (add_left_cancel h)
  have hdvd_iff (m : ℕ) : (s : ℤ) ∣ (m : ℤ) - (t : ℤ) ↔ m ∈ Set.range φ := by
    constructor
    · rintro ⟨q, hq⟩
      have hq0 : 0 ≤ q := by
        by_contra hlt
        have hqle : q ≤ -1 := Int.le_sub_one_of_lt (not_le.mp hlt)
        have hmul : (s : ℤ) * q ≤ -(s : ℤ) := by
          have := Int.mul_le_mul_of_nonneg_left hqle (Int.natCast_nonneg s)
          simpa using this
        linarith [Int.natCast_nonneg m, hmul, Int.ofNat_lt.mpr hts]
      lift q to ℕ using hq0 with k
      refine ⟨k, Int.ofNat.inj ?_⟩
      dsimp only [φ]
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
      push_cast
      linear_combination -hq + mul_comm (s : ℤ) (k : ℤ)
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      dsimp only [φ]
      push_cast
      ring
  have hcomp :
      HasSum ((fun m : ℕ ↦
          if (s : ℤ) ∣ (m : ℤ) - (t : ℤ) then ((Ring.choose γ m : ℝ) : ℂ) else 0) ∘ φ)
        ((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
            (1 + ω j) ^ (γ : ℂ)) := by
    rw [hφ.hasSum_iff]
    · exact htotal'
    · intro m hm
      rw [ite_eq_right (mt (hdvd_iff m).mp hm)]
  refine hcomp.congr_fun fun k ↦ ?_
  rw [Function.comp_apply, ite_eq_left ((hdvd_iff (φ k)).mpr ⟨k, rfl⟩)]

/-- `tsum` form of `PaperLib.Real.hasSum_ringChoose_add_mul_complex`. -/
theorem tsum_ringChoose_add_mul_complex {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ} (hts : t < s) :
    ∑' k : ℕ, ((Ring.choose γ (t + k * s) : ℝ) : ℂ) =
      (1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ))) ^ (γ : ℂ) :=
  (hasSum_ringChoose_add_mul_complex hγ hts).tsum_eq

/-- Real-valued generalized binomial multisection (`HasSum` form): for every real $\gamma \ge 0$
and integers $0 \le t < s$,
$$\sum_{k=0}^\infty \binom{\gamma}{t + k s}
  = \mathrm{Re}\!\left(\frac{1}{s} \sum_{j=0}^{s-1} e^{-2\pi i j t / s}
    \left(1 + e^{2\pi i j / s}\right)^\gamma\right).$$ -/
theorem hasSum_ringChoose_add_mul {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ} (hts : t < s) :
    HasSum (fun k : ℕ ↦ Ring.choose γ (t + k * s))
      (((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ))) ^ (γ : ℂ)).re) := by
  simpa only [_root_.Complex.ofReal_re] using
    _root_.Complex.hasSum_re (hasSum_ringChoose_add_mul_complex hγ hts)

/-- Real-valued generalized binomial multisection (`tsum` form). -/
theorem tsum_ringChoose_add_mul {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ} (hts : t < s) :
    ∑' k : ℕ, Ring.choose γ (t + k * s) =
      ((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ))) ^ (γ : ℂ)).re :=
  (hasSum_ringChoose_add_mul hγ hts).tsum_eq

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.range (2 * s), g j = ∑ j ∈ Finset.range s, (g (2 * j) + g (2 * j + 1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

/-- Alternating complex binomial multisection: for every real $\gamma \ge 0$ and integers
$0 \le t < s$,
$$\sum_{k=0}^\infty (-1)^k \binom{\gamma}{t + k s}
  = \frac{1}{s} \sum_{j=0}^{s-1} e^{-\pi i (2j + 1) t / s}
    \left(1 + e^{\pi i (2j + 1) / s}\right)^\gamma.$$ -/
theorem hasSum_neg_one_pow_mul_ringChoose_add_mul_complex {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ}
    (hts : t < s) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * ((Ring.choose γ (t + k * s) : ℝ) : ℂ))
      ((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) / (s : ℂ))) ^ (γ : ℂ)) := by
  have heven := hasSum_ringChoose_add_mul_complex hγ (show t < 2 * s by omega)
  have hodd := (hasSum_ringChoose_add_mul_complex hγ (show t + s < 2 * s by omega)).neg
  have heven' :
      HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ (2 * m) * ((Ring.choose γ (t + (2 * m) * s) : ℝ) : ℂ))
        ((1 / ((2 * s : ℕ) : ℂ)) * ∑ j ∈ Finset.range (2 * s),
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / ((2 * s : ℕ) : ℂ)) *
            (1 + _root_.Complex.exp
              (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / ((2 * s : ℕ) : ℂ))) ^
              (γ : ℂ)) := by
    refine heven.congr_fun fun m ↦ ?_
    rw [Even.neg_one_pow ⟨m, by ring⟩, one_mul, show t + 2 * m * s = t + m * (2 * s) by ring]
  have hodd' :
      HasSum (fun m : ℕ ↦
          (-1 : ℂ) ^ (2 * m + 1) * ((Ring.choose γ (t + (2 * m + 1) * s) : ℝ) : ℂ))
        (-((1 / ((2 * s : ℕ) : ℂ)) * ∑ j ∈ Finset.range (2 * s),
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * ((t + s : ℕ) : ℂ) /
              ((2 * s : ℕ) : ℂ)) *
            (1 + _root_.Complex.exp
              (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / ((2 * s : ℕ) : ℂ))) ^
              (γ : ℂ))) := by
    refine hodd.congr_fun fun m ↦ ?_
    rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul,
      show t + (2 * m + 1) * s = t + s + m * (2 * s) by ring]
  have hcomb := HasSum.even_add_odd
    (f := fun k ↦ (-1 : ℂ) ^ k * ((Ring.choose γ (t + k * s) : ℝ) : ℂ)) heven' hodd'
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℕ → ℂ := fun j ↦
    (1 - (-1 : ℂ) ^ j) *
      _root_.Complex.exp (-_root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) *
      (1 + _root_.Complex.exp (_root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ))) ^ (γ : ℂ)
  have hrhs :
      (1 / ((2 * s : ℕ) : ℂ)) * ∑ j ∈ Finset.range (2 * s),
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / ((2 * s : ℕ) : ℂ)) *
            (1 + _root_.Complex.exp
              (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / ((2 * s : ℕ) : ℂ))) ^
              (γ : ℂ) +
        -((1 / ((2 * s : ℕ) : ℂ)) * ∑ j ∈ Finset.range (2 * s),
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * ((t + s : ℕ) : ℂ) /
              ((2 * s : ℕ) : ℂ)) *
            (1 + _root_.Complex.exp
              (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / ((2 * s : ℕ) : ℂ))) ^
              (γ : ℂ)) =
      (1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) / (s : ℂ))) ^ (γ : ℂ) := by
    rw [← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    have hcongr :
        ∑ j ∈ Finset.range (2 * s),
          (_root_.Complex.exp
              (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / ((2 * s : ℕ) : ℂ)) *
              (1 + _root_.Complex.exp
                (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / ((2 * s : ℕ) : ℂ))) ^
                (γ : ℂ) -
            _root_.Complex.exp
              (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * ((t + s : ℕ) : ℂ) /
                ((2 * s : ℕ) : ℂ)) *
              (1 + _root_.Complex.exp
                (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / ((2 * s : ℕ) : ℂ))) ^
                (γ : ℂ)) =
        ∑ j ∈ Finset.range (2 * s), F j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg1 :
          2 * (_root_.Real.pi : ℂ) * _root_.Complex.I * (j : ℂ) / ((2 * s : ℕ) : ℂ) =
          _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (s : ℂ) := by
        push_cast
        field_simp [hsC]
      have harg2 :
          -2 * (_root_.Real.pi : ℂ) * _root_.Complex.I * (j : ℂ) * (t : ℂ) / ((2 * s : ℕ) : ℂ) =
          -_root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ) := by
        push_cast
        field_simp [hsC]
      have harg3 :
          _root_.Complex.exp
            (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * ((t + s : ℕ) : ℂ) /
              ((2 * s : ℕ) : ℂ)) =
          (-1 : ℂ) ^ j * _root_.Complex.exp
            (-_root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) := by
        have hsplit :
            -2 * (_root_.Real.pi : ℂ) * _root_.Complex.I * (j : ℂ) * ((t + s : ℕ) : ℂ) /
              ((2 * s : ℕ) : ℂ) =
              -((j : ℂ) * (_root_.Real.pi * _root_.Complex.I)) +
                (-_root_.Real.pi * _root_.Complex.I * (j : ℂ) * (t : ℂ) / (s : ℂ)) := by
          push_cast
          field_simp [hsC]
          ring
        rw [hsplit, _root_.Complex.exp_add, _root_.Complex.exp_neg, _root_.Complex.exp_nat_mul,
          _root_.Complex.exp_pi_mul_I, ← inv_pow, inv_neg, inv_one]
      rw [harg1, harg2, harg3]
      dsimp only [F]
      ring
    rw [hcongr, sum_range_two_mul]
    have hF_even (j : ℕ) : F (2 * j) = 0 := by
      dsimp only [F]
      rw [Even.neg_one_pow ⟨j, by ring⟩, sub_self, zero_mul, zero_mul]
    have hF_odd (j : ℕ) :
        F (2 * j + 1) =
          2 * (_root_.Complex.exp
              (-_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) * (t : ℂ) / (s : ℂ)) *
            (1 + _root_.Complex.exp
              (_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) / (s : ℂ))) ^ (γ : ℂ)) := by
      dsimp only [F]
      rw [Odd.neg_one_pow ⟨j, rfl⟩, sub_neg_eq_add, one_add_one_eq_two]
      push_cast
      ring
    simp_rw [hF_even, zero_add, hF_odd, ← Finset.mul_sum]
    rw [← mul_assoc,
      show (1 / ((2 * s : ℕ) : ℂ)) * 2 = 1 / (s : ℂ) by push_cast; field_simp [hsC]]
  exact hrhs ▸ hcomb

/-- `tsum` form of `PaperLib.Real.hasSum_neg_one_pow_mul_ringChoose_add_mul_complex`. -/
theorem tsum_neg_one_pow_mul_ringChoose_add_mul_complex {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ}
    (hts : t < s) :
    ∑' k : ℕ, (-1 : ℂ) ^ k * ((Ring.choose γ (t + k * s) : ℝ) : ℂ) =
      (1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) / (s : ℂ))) ^ (γ : ℂ) :=
  (hasSum_neg_one_pow_mul_ringChoose_add_mul_complex hγ hts).tsum_eq

/-- Real-valued alternating binomial multisection (`HasSum` form): for every real $\gamma \ge 0$
and integers $0 \le t < s$,
$$\sum_{k=0}^\infty (-1)^k \binom{\gamma}{t + k s}
  = \mathrm{Re}\!\left(\frac{1}{s} \sum_{j=0}^{s-1} e^{-\pi i (2j + 1) t / s}
    \left(1 + e^{\pi i (2j + 1) / s}\right)^\gamma\right).$$ -/
theorem hasSum_neg_one_pow_mul_ringChoose_add_mul {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ} (hts : t < s) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * Ring.choose γ (t + k * s))
      (((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) / (s : ℂ))) ^
            (γ : ℂ)).re) := by
  have hre := _root_.Complex.hasSum_re (hasSum_neg_one_pow_mul_ringChoose_add_mul_complex hγ hts)
  refine hre.congr_fun fun k ↦ ?_
  rw [show (-1 : ℂ) ^ k * ((Ring.choose γ (t + k * s) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ k * Ring.choose γ (t + k * s) : ℝ) : ℂ) by push_cast; rfl,
    _root_.Complex.ofReal_re]

/-- Real-valued alternating binomial multisection (`tsum` form). -/
theorem tsum_neg_one_pow_mul_ringChoose_add_mul {γ : ℝ} (hγ : 0 ≤ γ) {t s : ℕ} (hts : t < s) :
    ∑' k : ℕ, (-1 : ℝ) ^ k * Ring.choose γ (t + k * s) =
      ((1 / (s : ℂ)) * ∑ j ∈ Finset.range s,
        _root_.Complex.exp
          (-_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) * (t : ℂ) / (s : ℂ)) *
          (1 + _root_.Complex.exp
            (_root_.Real.pi * _root_.Complex.I * (2 * (j : ℂ) + 1) / (s : ℂ))) ^
            (γ : ℂ)).re :=
  (hasSum_neg_one_pow_mul_ringChoose_add_mul hγ hts).tsum_eq

/-! ### Sharpness counterexamples -/

/-- Sharpness of the offset bound $t < s$ in binomial multisection: at $\gamma = 1$ and
$s = t = 2$, $\sum_{k=0}^\infty \binom{1}{2 + 2k} = 0$, whereas the multisection formula
evaluates to $1$. -/
theorem tsum_ringChoose_add_mul_ne_of_le :
    ∑' k : ℕ, Ring.choose (1 : ℝ) (2 + k * 2) ≠
      ((1 / (2 : ℂ)) * ∑ j ∈ Finset.range 2,
        _root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (2 : ℂ) / (2 : ℂ)) *
          (1 + _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (2 : ℂ))) ^ (1 : ℂ)).re := by
  have hLHS : ∑' k : ℕ, Ring.choose (1 : ℝ) (2 + k * 2) = 0 := by
    have hzero (k : ℕ) : Ring.choose (1 : ℝ) (2 + k * 2) = 0 := by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
      norm_num
    simp [hzero]
  have hRHS :
      ((1 / (2 : ℂ)) * ∑ j ∈ Finset.range 2,
        _root_.Complex.exp
          (-2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) * (2 : ℂ) / (2 : ℂ)) *
          (1 + _root_.Complex.exp
            (2 * _root_.Real.pi * _root_.Complex.I * (j : ℂ) / (2 : ℂ))) ^ (1 : ℂ)).re = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one]
    have h0 :
        _root_.Complex.exp (-2 * _root_.Real.pi * _root_.Complex.I * 0 * 2 / 2) *
          (1 + _root_.Complex.exp (2 * _root_.Real.pi * _root_.Complex.I * 0 / 2)) ^ (1 : ℂ) =
          2 := by
      simp [one_add_one_eq_two]
    have h1 :
        _root_.Complex.exp (-2 * _root_.Real.pi * _root_.Complex.I * 1 * 2 / 2) *
          (1 + _root_.Complex.exp (2 * _root_.Real.pi * _root_.Complex.I * 1 / 2)) ^ (1 : ℂ) =
          0 := by
      have hexp :
          _root_.Complex.exp (2 * _root_.Real.pi * _root_.Complex.I * 1 / 2) = -1 := by
        rw [show 2 * (_root_.Real.pi : ℂ) * _root_.Complex.I * 1 / 2 =
            _root_.Real.pi * _root_.Complex.I by ring,
          _root_.Complex.exp_pi_mul_I]
      rw [hexp, add_neg_cancel, _root_.Complex.zero_cpow one_ne_zero, mul_zero]
    rw [h0, h1, add_zero, one_div, inv_mul_cancel₀ two_ne_zero, _root_.Complex.one_re]
  rw [hLHS, hRHS]
  norm_num

/-- Sharpness of the exponent bound $0 \le \gamma$: at $\gamma = -1$, the binomial sequence
$\binom{-1}{m} = (-1)^m$ fails to tend to $0$ and is therefore not summable. -/
theorem not_summable_ringChoose_neg_one : ¬ Summable fun m : ℕ ↦ Ring.choose (-1 : ℝ) m := by
  intro hs
  have hterm (m : ℕ) : Ring.choose (-1 : ℝ) m = (-1 : ℝ) ^ m := by
    rw [Ring.choose_neg (1 : ℝ) m, add_sub_cancel_left, ← Nat.cast_id m, Ring.choose_natCast,
      Nat.choose_self, Nat.cast_one, Units.smul_def, zsmul_one, Int.cast_negOnePow, zpow_natCast]
  have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖Ring.choose (-1 : ℝ) m‖) Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  have hconst : (fun m : ℕ ↦ ‖Ring.choose (-1 : ℝ) m‖) = fun _ ↦ 1 := by
    funext m
    rw [hterm m, _root_.Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow]
  rw [hconst] at hlim
  exact absurd (tendsto_nhds_unique tendsto_const_nhds hlim) one_ne_zero

end PaperLib.Real
