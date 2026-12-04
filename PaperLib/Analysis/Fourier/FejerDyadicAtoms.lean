module

public import PaperLib.Analysis.Fourier.HyperbolicCross
public import TauCeti.Analysis.Fourier.Fejer

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Shifted Fejér Kernel Dyadic Atoms on the Multivariate Torus

This module constructs localized trigonometric atoms supported in each dyadic frequency block
$\rho(\mathbf{s}) \subseteq \mathbb{Z}^d$ by modulating and translating normalized Fejér kernels
onto a regular grid of size $\asymp_d 2^{|\mathbf{s}|_1}$. These atoms form an exact pointwise
partition of unity in absolute value and satisfy two-sided $L_2(\mathbb{T}^d)$ frame inequalities
and sharp $L_p(\mathbb{T}^d)$ norm bounds, providing a self-contained elementary toolkit for
Kolmogorov width lower bounds in periodic mixed-smoothness Besov spaces.

## Main definitions

* `PaperLib.Fourier.fejerBlockSize`, `PaperLib.Fourier.fejerCenter`: univariate dyadic Fejér order
  $N(s) \asymp 2^s$ and frequency center $c(s)$ with $[c(s) - N(s) + 1, c(s) + N(s) - 1] \subseteq
  \rho(s)$.
* `PaperLib.Fourier.fejerDyadicAtom1D`: modulated, shifted normalized Fejér atom on
  `UnitAddCircle`.
* `PaperLib.Fourier.FejerGrid`, `PaperLib.Fourier.fejerDyadicAtom`,
  `PaperLib.Fourier.fejerDyadicAtomLp`: multivariate tensor-product dyadic Fejér atoms on
  `UnitAddTorus (Fin d)` and their $L_2(\mathbb{T}^d)$ classes.

## Main results

* `PaperLib.Fourier.sum_norm_fejerDyadicAtom`: exact pointwise partition of unity
  $\sum_{\nu \in \Gamma_{\mathbf{s}}} |\psi_{\mathbf{s}, \nu}(x)| = 1$.
* `PaperLib.Fourier.eLpNorm_fejerDyadicAtom_le`: sharp $L_p$ norm bound
  $\|\psi_{\mathbf{s}, \nu}\|_{L_p(\mathbb{T}^d)} \le |\Gamma_{\mathbf{s}}|^{-1/p}$ for all
  $1 \le p < \infty$.
* `PaperLib.Fourier.norm_sq_sum_fejerDyadicAtomLp_bounds`: two-sided $L_2(\mathbb{T}^d)$ frame
  inequality
  $2^{-d} |\Gamma_{\mathbf{s}}|^{-1} \sum_\nu |v_\nu|^2 \le \|\sum_\nu v_\nu \psi_{\mathbf{s},
  \nu}\|_{L_2}^2 \le |\Gamma_{\mathbf{s}}|^{-1} \sum_\nu |v_\nu|^2$.
* `PaperLib.Fourier.sum_norm_inner_fejerDyadicAtomLp_sq_le`: block Bessel inequality
  $\sum_{\nu \in \Gamma_{\mathbf{s}}} |\langle h, \psi_{\mathbf{s}, \nu} \rangle|^2 \le
  |\Gamma_{\mathbf{s}}|^{-1} \|P_{\rho(\mathbf{s})} h\|_{L_2}^2$.

## References

* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser/Springer, Cham, 2018, Chapter 4,
  `doi:10.1007/978-3-319-92240-9`.
* V. N. Temlyakov, *Approximation of Periodic Functions*, Computational Mathematics and Analysis
  Series, Nova Science Publishers, Commack, NY, 1993.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.Fourier

/-! ### 1. Univariate Fejér grid parameters and character orthogonality -/

/-- Univariate Fejér grid size $N(s)$ inside the dyadic block `dyadicIntBlock s`:
`1` for `s ≤ 1` and `2 ^ (s - 2)` for `s ≥ 2`. -/
@[expose]
def fejerBlockSize : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | s + 2 => 2 ^ s

/-- Positivity `0 < fejerBlockSize s`. -/
theorem fejerBlockSize_pos (s : ℕ) : 0 < fejerBlockSize s := by
  match s with
  | 0 => decide
  | 1 => decide
  | s + 2 => exact Nat.two_pow_pos s

/-- Upper bound `fejerBlockSize s ≤ 2 ^ s`. -/
theorem fejerBlockSize_le_two_pow (s : ℕ) : fejerBlockSize s ≤ 2 ^ s := by
  match s with
  | 0 => decide
  | 1 => decide
  | s + 2 =>
    change 2 ^ s ≤ 2 ^ (s + 2)
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Lower bound `2 ^ s ≤ 4 * fejerBlockSize s`. -/
theorem two_pow_le_four_mul_fejerBlockSize (s : ℕ) : 2 ^ s ≤ 4 * fejerBlockSize s := by
  match s with
  | 0 => decide
  | 1 => decide
  | s + 2 =>
    change 2 ^ (s + 2) ≤ 4 * 2 ^ s
    rw [pow_add]
    ring_nf
    exact le_rfl

/-- Frequency center $c(s) \in \mathbb{Z}$ so that $c(s) + (-N(s), N(s)) \subseteq \rho(s)$. -/
@[expose]
def fejerCenter : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | s + 2 => (2 ^ (s + 1) : ℤ) + (2 ^ s : ℤ) - 1

/-- Every frequency within distance `< fejerBlockSize s` of `fejerCenter s` lies in
`dyadicIntBlock s`. -/
theorem fejerCenter_add_mem_dyadicIntBlock {s : ℕ} {n : ℤ} (hn : n.natAbs < fejerBlockSize s) :
    fejerCenter s + n ∈ dyadicIntBlock s := by
  match s with
  | 0 =>
    have hn0 : n = 0 := Int.natAbs_eq_zero.mp (by change n.natAbs < 1 at hn; omega)
    simp only [fejerCenter, hn0, add_zero]
    have hcard : 0 < (dyadicIntBlock 0).card := by simp
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
    have hbd := (int_bounds_of_mem_dyadicIntBlock hz).2.2
    have hz0 : z.natAbs = 0 := by
      have : (1 + z.natAbs : ℝ) ≤ 1 := by simpa using hbd
      have : 1 + z.natAbs ≤ 1 := by exact_mod_cast this
      omega
    exact Int.natAbs_eq_zero.mp hz0 ▸ hz
  | 1 =>
    have hn0 : n = 0 := Int.natAbs_eq_zero.mp (by change n.natAbs < 1 at hn; omega)
    simp only [fejerCenter, hn0, add_zero]
    rw [mem_dyadicIntBlock_iff]
    set r := intFreqLevel 1
    have hr : (1 : ℤ) ∈ dyadicIntBlock r := (mem_dyadicIntBlock_iff r 1).mpr rfl
    have hbd := int_bounds_of_mem_dyadicIntBlock hr
    have h1 : (2 : ℝ) ^ r ≤ 2 := by simpa using hbd.1
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
      have := hbd.2.2; norm_num at this; linarith
    have heq : (2 : ℕ) ^ r = 2 ^ 1 := by
      have h' : ((2 ^ r : ℕ) : ℝ) = ((2 ^ 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h'
    exact Nat.pow_right_injective (by decide : 1 < 2) heq
  | s + 2 =>
    change n.natAbs < 2 ^ s at hn
    have hn_abs_z : (n.natAbs : ℤ) < (2 ^ s : ℤ) := by exact_mod_cast hn
    have hn_lo : -((2 ^ s : ℤ) - 1) ≤ n := by
      rcases le_or_gt 0 n with h | h
      · have : (0 : ℤ) < (2 ^ s : ℤ) := by positivity
        omega
      · have hneg := Int.ofNat_natAbs_of_nonpos h.le
        omega
    have hn_hi : n ≤ (2 ^ s : ℤ) - 1 := by
      rcases le_or_gt 0 n with h | h
      · have hpos := Int.natAbs_of_nonneg h
        omega
      · have : (0 : ℤ) < (2 ^ s : ℤ) := by positivity
        omega
    set k : ℤ := fejerCenter (s + 2) + n
    have hlo : (2 ^ (s + 1) : ℤ) ≤ k := by
      dsimp only [k, fejerCenter]
      omega
    have hhi : k < (2 ^ (s + 2) : ℤ) := by
      have h2 : (2 ^ (s + 2) : ℤ) = 2 ^ (s + 1) + 2 ^ s + 2 ^ s := by
        rw [show s + 2 = (s + 1) + 1 by ring, pow_succ, pow_succ]; ring
      dsimp only [k, fejerCenter]
      omega
    have hpos : (0 : ℤ) < k := lt_of_lt_of_le (by positivity) hlo
    have hnat_lo : 2 ^ (s + 1) ≤ k.natAbs := by
      have : ((2 ^ (s + 1) : ℕ) : ℤ) ≤ (k.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos.le]; exact_mod_cast hlo
      exact_mod_cast this
    have hnat_hi : k.natAbs < 2 ^ (s + 2) := by
      have : (k.natAbs : ℤ) < ((2 ^ (s + 2) : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hpos.le]; exact_mod_cast hhi
      exact_mod_cast this
    rw [mem_dyadicIntBlock_iff]
    set r := intFreqLevel k
    have hr : k ∈ dyadicIntBlock r := (mem_dyadicIntBlock_iff r k).mpr rfl
    have hbd := int_bounds_of_mem_dyadicIntBlock hr
    have hk_ge1 : 1 ≤ k.natAbs := le_trans (Nat.one_le_two_pow) hnat_lo
    have hmax : (max 1 (k.natAbs : ℝ)) = (k.natAbs : ℝ) :=
      max_eq_right (by exact_mod_cast hk_ge1)
    have hpow_gt : (2 : ℕ) ^ (s + 1) < 2 ^ r := by
      have h1 : (2 : ℝ) ^ (s + 1) < (1 + k.natAbs : ℝ) := by
        have : (2 : ℝ) ^ (s + 1) ≤ (k.natAbs : ℝ) := by exact_mod_cast hnat_lo
        linarith
      have h2 : ((2 ^ (s + 1) : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by
        push_cast; linarith [hbd.2.2]
      exact_mod_cast h2
    have hpow_lt : 2 ^ r < 2 ^ (s + 3) := by
      have h1 : (2 : ℝ) ^ r ≤ 2 * (k.natAbs : ℝ) := by
        have hb1 := hbd.1
        rw [hmax] at hb1
        exact hb1
      have h2 : (k.natAbs : ℝ) < (2 : ℝ) ^ (s + 2) := by exact_mod_cast hnat_hi
      have h3 : ((2 ^ r : ℕ) : ℝ) < ((2 ^ (s + 3) : ℕ) : ℝ) := by
        push_cast
        have : (2 : ℝ) ^ (s + 3) = 2 * (2 : ℝ) ^ (s + 2) := by rw [pow_succ']
        linarith
      exact_mod_cast h3
    have hr_gt : s + 1 < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_gt
    have hr_lt : r < s + 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega

/-- Regular grid point $\nu / N \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
@[expose]
def fejerGridPoint (N : ℕ) (ν : Fin N) : UnitAddCircle :=
  (((ν : ℕ) : ℝ) / (N : ℝ) : UnitAddCircle)

private lemma fourier_apply_neg (n : ℤ) (x : UnitAddCircle) :
    fourier n (-x) = fourier (-n) x := by
  have h := TauCeti.fourier_apply_add n (-x) x
  rw [neg_add_cancel, fourier_eval_zero] at h
  have h2 : fourier (-n + n) x = fourier (-n) x * fourier n x := fourier_add
  rw [neg_add_cancel, fourier_zero] at h2
  have hu : fourier n x ≠ 0 := by
    intro hz
    have := TauCeti.norm_fourier_apply n x
    rw [hz, norm_zero] at this
    exact zero_ne_one this
  exact mul_right_cancel₀ hu (h.symm.trans h2)

private lemma fourier_apply_sub (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x - y) = fourier n x * fourier (-n) y := by
  rw [sub_eq_add_neg, TauCeti.fourier_apply_add, fourier_apply_neg]

private lemma fourier_fejerGridPoint_periodic (N : ℕ) (ν : Fin N) (m : ℤ) :
    fourier (m - (N : ℤ)) (fejerGridPoint N ν) = fourier m (fejerGridPoint N ν) := by
  by_cases hN : N = 0
  · exact Fin.elim0 (hN ▸ ν)
  · have hmul : fourier (-(N : ℤ)) (fejerGridPoint N ν) = 1 := by
      rw [fourier_neg, fejerGridPoint, fourier_coe_apply]
      have harg : (2 * (Real.pi : ℂ) * Complex.I * ((N : ℤ) : ℂ) *
          ((((ν : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
          ((ν : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        field_simp [hNc]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, map_one]
    rw [sub_eq_add_neg, fourier_add, hmul, mul_one]

private lemma fourier_fejerGridPoint_emod (N : ℕ) (hN : 0 < N) (ν : Fin N) (m : ℤ) :
    fourier (m % (N : ℤ)) (fejerGridPoint N ν) = fourier m (fejerGridPoint N ν) := by
  have hmul : fourier ((N : ℤ) * (m / (N : ℤ))) (fejerGridPoint N ν) = 1 := by
    rw [fejerGridPoint, fourier_coe_apply]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have harg : (2 * (Real.pi : ℂ) * Complex.I * (((N : ℤ) * (m / (N : ℤ)) : ℤ) : ℂ) *
        ((((ν : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) / ((1 : ℝ) : ℂ)) =
        (((m / (N : ℤ)) * (ν : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Int.cast_mul, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_natCast, Complex.ofReal_one, div_one, Int.cast_mul, Int.cast_natCast]
      field_simp [hNc]
    rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have hdiv : m = (N : ℤ) * (m / (N : ℤ)) + m % (N : ℤ) := (Int.mul_ediv_add_emod m (N : ℤ)).symm
  conv_rhs => rw [hdiv, fourier_add, hmul, one_mul]

private lemma fourier_fejerGridPoint_pow (N : ℕ) (m : ℤ) (ν : Fin N) :
    fourier m (fejerGridPoint N ν) =
      (fourier m (((1 : ℝ) / (N : ℝ) : UnitAddCircle))) ^ (ν : ℕ) := by
  rw [fejerGridPoint, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma fourier_one_div_ne_one {N : ℕ} (hN : 0 < N) {m : ℤ} (hm0 : m ≠ 0)
    (hmN : m.natAbs < N) :
    fourier m (((1 : ℝ) / (N : ℝ) : UnitAddCircle)) ≠ 1 := by
  simp only [fourier_coe_apply, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have heq : (m : ℂ) / (N : ℂ) = (k : ℂ) := by
    apply mul_right_cancel₀ h2piI
    have h1 : (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℂ) / (N : ℂ)) / (1 : ℂ)) =
        ((m : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) := by ring
    rw [← h1]
    simpa [div_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using hk
  have hint_c : (m : ℂ) = (k : ℂ) * (N : ℂ) := (div_eq_iff hNc).mp heq
  have hint : m = k * (N : ℤ) := by exact_mod_cast hint_c
  have hdvd : (N : ℤ) ∣ m := ⟨k, by linarith⟩
  have hndvd : N ∣ m.natAbs := Int.natCast_dvd.mp hdvd
  have hle : N ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) hndvd
  omega

/-- Discrete character orthogonality on the regular $N$-point grid on $\mathbb{T}$. -/
theorem sum_fourier_fejerGridPoint {N : ℕ} (hN : 0 < N) {m : ℤ} (hmN : m.natAbs < N) :
    ∑ ν : Fin N, fourier m (fejerGridPoint N ν) = if m = 0 then (N : ℂ) else 0 := by
  by_cases hm0 : m = 0
  · simp [hm0]
  · simp only [hm0, ↓reduceIte]
    let z : ℂ := fourier m (((1 : ℝ) / (N : ℝ) : UnitAddCircle))
    have hz_ne : z ≠ 1 := fourier_one_div_ne_one hN hm0 hmN
    have hz_pow : z ^ N = 1 := by
      dsimp only [z]
      rw [fourier_coe_apply, ← Complex.exp_nat_mul]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) *
          (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) / (1 : ℝ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNc]
      rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hsum_eq : ∑ ν : Fin N, fourier m (fejerGridPoint N ν) =
        ∑ ν ∈ Finset.range N, z ^ ν := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun ν _ ↦ fourier_fejerGridPoint_pow N m ν
    rw [hsum_eq]
    have hg := geom_sum_mul z N
    rw [hz_pow, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz_ne)

/-- Dual discrete character orthogonality summing over frequencies `a : Fin N`. -/
theorem sum_fourier_sub_fejerGridPoint {N : ℕ} (hN : 0 < N) (ν₁ ν₂ : Fin N) :
    ∑ a : Fin N, fourier (a : ℤ) (fejerGridPoint N ν₁) *
        conj (fourier (a : ℤ) (fejerGridPoint N ν₂)) =
      if ν₁ = ν₂ then (N : ℂ) else 0 := by
  have hrew : ∀ a : Fin N,
      fourier (a : ℤ) (fejerGridPoint N ν₁) * conj (fourier (a : ℤ) (fejerGridPoint N ν₂)) =
        fourier ((ν₁ : ℤ) - (ν₂ : ℤ)) (fejerGridPoint N a) := fun a ↦ by
    rw [← fourier_neg, fejerGridPoint, fejerGridPoint, fejerGridPoint,
      fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hrew]
  have hlt : ((ν₁ : ℤ) - (ν₂ : ℤ)).natAbs < N := by omega
  rw [sum_fourier_fejerGridPoint hN hlt]
  have hiff : ((ν₁ : ℤ) - (ν₂ : ℤ) = 0) ↔ ν₁ = ν₂ := by
    constructor
    · intro h; exact Fin.ext (by omega)
    · intro h; subst h; simp
  simp [hiff]

/-! ### 2. Univariate shifted Fejér dyadic atoms -/

/-- Fourier coefficient of `fejerDyadicAtom1D s ν` at integer frequency `k`. -/
@[expose]
def fejerDyadicAtom1DCoeff (s : ℕ) (ν : Fin (fejerBlockSize s)) (k : ℤ) : ℂ :=
  let N := fejerBlockSize s
  let n := k - fejerCenter s
  (((N - n.natAbs : ℕ) : ℂ) / (N : ℂ) ^ 2) * fourier (-n) (fejerGridPoint N ν)

/-- Modulated, shifted normalized Fejér atom on `UnitAddCircle` supported in `dyadicIntBlock s`. -/
@[expose]
def fejerDyadicAtom1D (s : ℕ) (ν : Fin (fejerBlockSize s)) (t : UnitAddCircle) : ℂ :=
  fourier (fejerCenter s) t *
    (((fejerBlockSize s : ℂ)⁻¹) *
      (TauCeti.fejerKernel (fejerBlockSize s)
        (t - fejerGridPoint (fejerBlockSize s) ν) : ℂ))

/-- Continuity of `fejerDyadicAtom1D s ν`. -/
@[fun_prop]
theorem continuous_fejerDyadicAtom1D (s : ℕ) (ν : Fin (fejerBlockSize s)) :
    Continuous (fejerDyadicAtom1D s ν) := by
  unfold fejerDyadicAtom1D
  have hfk : Continuous (TauCeti.fejerKernel (T := (1 : ℝ)) (fejerBlockSize s)) :=
    TauCeti.continuous_fejerKernel _
  fun_prop

/-- Explicit trigonometric polynomial expansion of `fejerDyadicAtom1D s ν` over
`dyadicIntBlock s`. -/
theorem fejerDyadicAtom1D_eq_sum_fourier (s : ℕ) (ν : Fin (fejerBlockSize s))
    (t : UnitAddCircle) :
    fejerDyadicAtom1D s ν t =
      ∑ k ∈ dyadicIntBlock s, fejerDyadicAtom1DCoeff s ν k * fourier k t := by
  let N := fejerBlockSize s
  let c := fejerCenter s
  let xν := fejerGridPoint N ν
  rw [fejerDyadicAtom1D, TauCeti.ofReal_fejerKernel]
  have h1 : fourier c t * ((N : ℂ)⁻¹ * ((N : ℂ)⁻¹ *
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, fourier ((i : ℤ) - j) (t - xν))) =
      ((N : ℂ) ^ 2)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        fourier (-((i : ℤ) - j)) xν * fourier (c + ((i : ℤ) - j)) t := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourier_apply_sub, fourier_add]
    ring
  rw [h1]
  have hfib : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      fourier (-((i : ℤ) - j)) xν * fourier (c + ((i : ℤ) - j)) t) =
      ∑ k ∈ dyadicIntBlock s,
        (((N - (k - c).natAbs : ℕ) : ℂ) * fourier (-(k - c)) xν * fourier k t) := by
    have hpair : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
        c + ((i : ℤ) - j) ∈ dyadicIntBlock s := fun i hi j hj ↦ by
      rw [Finset.mem_range] at hi hj
      exact fejerCenter_add_mem_dyadicIntBlock (s := s) (n := (i : ℤ) - j) (by omega)
    have hsplit : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        fourier (-((i : ℤ) - j)) xν * fourier (c + ((i : ℤ) - j)) t) =
        ∑ k ∈ dyadicIntBlock s, ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          if (i : ℤ) - j = k - c then
            fourier (-(k - c)) xν * fourier k t
          else 0 := by
      conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext i
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hmem := hpair i hi j hj
      have hite : ∀ k ∈ dyadicIntBlock s,
          (if (i : ℤ) - j = k - c then fourier (-(k - c)) xν * fourier k t else 0) =
            if k = c + ((i : ℤ) - j) then
              fourier (-((i : ℤ) - j)) xν * fourier (c + ((i : ℤ) - j)) t
            else 0 := fun k _ ↦ by
        by_cases hk : k = c + ((i : ℤ) - j)
        · subst hk; simp
        · have hk' : (i : ℤ) - j ≠ k - c := by omega
          simp [hk, hk']
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
      simp [hmem]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcnt : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if (i : ℤ) - j = k - c then (1 : ℂ) else 0) = ((N - (k - c).natAbs : ℕ) : ℂ) := by
      let d0 : ℤ := k - c
      have hinner : ∀ i ∈ Finset.range N,
          (∑ j ∈ Finset.range N, if (i : ℤ) - j = d0 then (1 : ℂ) else 0) =
            if 0 ≤ (i : ℤ) - d0 ∧ (i : ℤ) - d0 < N then 1 else 0 := fun i _ ↦ by
        by_cases h : 0 ≤ (i : ℤ) - d0 ∧ (i : ℤ) - d0 < N
        · simp only [h]
          rw [Finset.sum_eq_single ((i : ℤ) - d0).toNat]
          · simp [show (((i : ℤ) - d0).toNat : ℤ) = (i : ℤ) - d0 by omega]
          · intro j _ hne
            have hne' : (i : ℤ) - j ≠ d0 := by omega
            simp [hne']
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hne' : (i : ℤ) - j ≠ d0 := by omega
          simp [hne']
      rw [Finset.sum_congr rfl hinner, Finset.sum_boole]
      by_cases hd0 : 0 ≤ d0
      · have hfilt : (Finset.range N).filter (fun i : ℕ ↦ 0 ≤ (i : ℤ) - d0 ∧ (i : ℤ) - d0 < N) =
            Finset.Ico d0.natAbs N := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hfilt, Nat.card_Ico]
      · have hfilt : (Finset.range N).filter (fun i : ℕ ↦ 0 ≤ (i : ℤ) - d0 ∧ (i : ℤ) - d0 < N) =
            Finset.range (N - d0.natAbs) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
    calc
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          if (i : ℤ) - j = k - c then fourier (-(k - c)) xν * fourier k t else 0)
          = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              (if (i : ℤ) - j = k - c then (1 : ℂ) else 0)) *
              (fourier (-(k - c)) xν * fourier k t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      _ = ((N - (k - c).natAbs : ℕ) : ℂ) * fourier (-(k - c)) xν * fourier k t := by
        rw [hcnt]; ring
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [fejerDyadicAtom1DCoeff, N, c, xν]
  ring

/-- Pointwise norm of `fejerDyadicAtom1D s ν t`. -/
theorem norm_fejerDyadicAtom1D (s : ℕ) (ν : Fin (fejerBlockSize s)) (t : UnitAddCircle) :
    ‖fejerDyadicAtom1D s ν t‖ =
      (fejerBlockSize s : ℝ)⁻¹ *
        TauCeti.fejerKernel (fejerBlockSize s) (t - fejerGridPoint (fejerBlockSize s) ν) := by
  rw [fejerDyadicAtom1D, norm_mul, norm_mul, TauCeti.norm_fourier_apply, one_mul,
    norm_inv, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (TauCeti.fejerKernel_nonneg _ _)]

/-- Exact 1D partition of unity: $\sum_{\nu=0}^{N(s)-1} |\phi_{s, \nu}(t)| = 1$ for all $t$. -/
theorem sum_norm_fejerDyadicAtom1D (s : ℕ) (t : UnitAddCircle) :
    ∑ ν : Fin (fejerBlockSize s), ‖fejerDyadicAtom1D s ν t‖ = 1 := by
  let N := fejerBlockSize s
  have hN : 0 < N := fejerBlockSize_pos s
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_one]
  have hterm : ∀ ν : Fin N, ((‖fejerDyadicAtom1D s ν t‖ : ℝ) : ℂ) =
      ((N : ℂ) ^ 2)⁻¹ * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        fourier ((i : ℤ) - j) t * fourier (-((i : ℤ) - j)) (fejerGridPoint N ν) := fun ν ↦ by
    rw [norm_fejerDyadicAtom1D, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      TauCeti.ofReal_fejerKernel, ← mul_assoc, ← mul_inv_rev, ← pow_two]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact fourier_apply_sub _ _ _
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range N,
      (∑ ν : Fin N, ∑ j ∈ Finset.range N,
        fourier ((i : ℤ) - j) t * fourier (-((i : ℤ) - j)) (fejerGridPoint N ν)) = (N : ℂ) := by
    intro i hi
    rw [Finset.sum_comm]
    have hj_term : ∀ j ∈ Finset.range N,
        (∑ ν : Fin N, fourier ((i : ℤ) - j) t * fourier (-((i : ℤ) - j)) (fejerGridPoint N ν)) =
          if j = i then (N : ℂ) else 0 := by
      intro j hj
      rw [← Finset.mul_sum]
      rw [Finset.mem_range] at hi hj
      have hlt : (-((i : ℤ) - j)).natAbs < N := by omega
      rw [sum_fourier_fejerGridPoint hN hlt]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : -((i : ℤ) - j) ≠ 0 := by omega
        simp only [hji, hne, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hj_term, Finset.sum_ite_eq']
    simp [hi]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNc]

/-- Uniform bound `‖fejerDyadicAtom1D s ν t‖ ≤ 1`. -/
theorem norm_fejerDyadicAtom1D_le_one (s : ℕ) (ν : Fin (fejerBlockSize s)) (t : UnitAddCircle) :
    ‖fejerDyadicAtom1D s ν t‖ ≤ 1 := by
  rw [← sum_norm_fejerDyadicAtom1D s t]
  exact Finset.single_le_sum (f := fun μ : Fin (fejerBlockSize s) ↦ ‖fejerDyadicAtom1D s μ t‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ν)

/-- $L_p$ moment bound for a single 1D Fejér dyadic atom ($1 \le p < \infty$). -/
theorem lintegral_eNorm_rpow_fejerDyadicAtom1D_le (s : ℕ) (ν : Fin (fejerBlockSize s)) {p : ℝ}
    (hp : 1 ≤ p) :
    ∫⁻ t : UnitAddCircle, ‖fejerDyadicAtom1D s ν t‖ₑ ^ p ∂AddCircle.haarAddCircle ≤
      ENNReal.ofReal ((fejerBlockSize s : ℝ)⁻¹) := by
  have hpt : ∀ t : UnitAddCircle, ‖fejerDyadicAtom1D s ν t‖ₑ ^ p ≤ ‖fejerDyadicAtom1D s ν t‖ₑ :=
    fun t ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact Real.rpow_le_self_of_le_one (norm_nonneg _) (norm_fejerDyadicAtom1D_le_one s ν t) hp
  refine (lintegral_mono hpt).trans ?_
  have hint_eq : ∫⁻ t : UnitAddCircle, ‖fejerDyadicAtom1D s ν t‖ₑ ∂AddCircle.haarAddCircle =
      ENNReal.ofReal (∫ t : UnitAddCircle, ‖fejerDyadicAtom1D s ν t‖ ∂AddCircle.haarAddCircle) := by
    have hc : Continuous (fun t ↦ ‖fejerDyadicAtom1D s ν t‖) := by fun_prop
    have hint : Integrable (fun t ↦ ‖fejerDyadicAtom1D s ν t‖) AddCircle.haarAddCircle :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcongr : ∫⁻ t : UnitAddCircle, ‖fejerDyadicAtom1D s ν t‖ₑ ∂AddCircle.haarAddCircle =
        ∫⁻ t : UnitAddCircle, ENNReal.ofReal ‖fejerDyadicAtom1D s ν t‖ ∂AddCircle.haarAddCircle :=
      lintegral_congr fun t ↦ (ofReal_norm (fejerDyadicAtom1D s ν t)).symm
    rw [hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  rw [hint_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [norm_fejerDyadicAtom1D]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := AddCircle.haarAddCircle)
      (f := TauCeti.fejerKernel (fejerBlockSize s)) (fejerGridPoint (fejerBlockSize s) ν),
    TauCeti.integral_fejerKernel (fejerBlockSize s) (fejerBlockSize_pos s), mul_one]

/-! ### 3. Multivariate product Fejér dyadic atoms and two-sided $L_2$ frame bounds -/

/-- Index grid $\Gamma_{\mathbf{s}} = \prod_{j=1}^d \mathrm{Fin}(N(s_j))$ of translated Fejér
atoms in dyadic block $\rho(\mathbf{s})$. -/
abbrev FejerGrid {d : ℕ} (s : Fin d → ℕ) : Type :=
  ∀ j : Fin d, Fin (fejerBlockSize (s j))

/-- Cardinality of `FejerGrid s` is strictly positive. -/
theorem card_fejerGrid_pos {d : ℕ} (s : Fin d → ℕ) : 0 < Fintype.card (FejerGrid s) := by
  rw [Fintype.card_pi]
  exact Finset.prod_pos fun j _ ↦ by simpa using fejerBlockSize_pos (s j)

/-- Upper cardinality bound `|FejerGrid s| ≤ 2 ^ |s|_1`. -/
theorem card_fejerGrid_le {d : ℕ} (s : Fin d → ℕ) :
    Fintype.card (FejerGrid s) ≤ 2 ^ (∑ j : Fin d, s j) := by
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ ↦ by simpa using fejerBlockSize_le_two_pow (s j)

/-- Lower cardinality bound `2 ^ |s|_1 ≤ 4 ^ d * |FejerGrid s|`. -/
theorem two_pow_le_four_pow_mul_card_fejerGrid {d : ℕ} (s : Fin d → ℕ) :
    2 ^ (∑ j : Fin d, s j) ≤ 4 ^ d * Fintype.card (FejerGrid s) := by
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  calc
    ∏ j : Fin d, 2 ^ s j ≤ ∏ j : Fin d, (4 * fejerBlockSize (s j)) :=
      Finset.prod_le_prod fun j _ ↦ two_pow_le_four_mul_fejerBlockSize (s j)
    _ = 4 ^ d * ∏ j : Fin d, Fintype.card (Fin (fejerBlockSize (s j))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp

/-- Multivariate tensor-product Fejér dyadic atom $\psi_{\mathbf{s}, \nu}$ on
`UnitAddTorus (Fin d)`. -/
@[expose]
def fejerDyadicAtom {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∏ j : Fin d, fejerDyadicAtom1D (s j) (ν j) (x j)

/-- Continuity of `fejerDyadicAtom s ν`. -/
@[fun_prop]
theorem continuous_fejerDyadicAtom {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s) :
    Continuous (fejerDyadicAtom s ν) := by
  unfold fejerDyadicAtom
  fun_prop

/-- Exact $d$-dimensional pointwise partition of unity
$\sum_{\nu \in \Gamma_{\mathbf{s}}} |\psi_{\mathbf{s}, \nu}(x)| = 1$. -/
theorem sum_norm_fejerDyadicAtom {d : ℕ} (s : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    ∑ ν : FejerGrid s, ‖fejerDyadicAtom s ν x‖ = 1 := by
  simp_rw [fejerDyadicAtom, norm_prod]
  rw [← Fintype.prod_sum (fun j (ν_j : Fin (fejerBlockSize (s j))) ↦
    ‖fejerDyadicAtom1D (s j) ν_j (x j)‖)]
  simp [sum_norm_fejerDyadicAtom1D]

/-- Sharp $L_p(\mathbb{T}^d)$ norm bound for a single multivariate Fejér dyadic atom
($1 \le p < \infty$):
$\|\psi_{\mathbf{s}, \nu}\|_{L_p(\mathbb{T}^d)} \le |\Gamma_{\mathbf{s}}|^{-1/p}$. -/
theorem eLpNorm_fejerDyadicAtom_le {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fejerDyadicAtom s ν) (ENNReal.ofReal p) (torusHaarMeasure d) ≤
      ENNReal.ofReal ((Fintype.card (FejerGrid s) : ℝ) ^ (-(1 / p))) := by
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
    (continuous_fejerDyadicAtom s ν).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  have hprod_eNorm : (fun x : UnitAddTorus (Fin d) ↦ ‖fejerDyadicAtom s ν x‖ₑ ^ p) =
      fun x ↦ ∏ j : Fin d, ‖fejerDyadicAtom1D (s j) (ν j) (x j)‖ₑ ^ p := by
    ext x
    have hprod_rpow : ∀ (F : Finset (Fin d)) (f : Fin d → ℝ), (∀ j ∈ F, 0 ≤ f j) →
        (∏ j ∈ F, f j) ^ p = ∏ j ∈ F, (f j) ^ p := fun F f hf ↦ by
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a F ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a F))
            (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
          ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
    rw [fejerDyadicAtom, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hp_pos.le,
      hprod_rpow Finset.univ (fun j ↦ ‖fejerDyadicAtom1D (s j) (ν j) (x j)‖)
        (fun _ _ ↦ norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  rw [hprod_eNorm]
  have hlint_prod : (∫⁻ x : UnitAddTorus (Fin d),
      ∏ j : Fin d, ‖fejerDyadicAtom1D (s j) (ν j) (x j)‖ₑ ^ p ∂torusHaarMeasure d) =
      ∏ j : Fin d, ∫⁻ t : UnitAddCircle,
        ‖fejerDyadicAtom1D (s j) (ν j) t‖ₑ ^ p ∂AddCircle.haarAddCircle :=
    TauCeti.lintegral_fintype_prod_eq_prod _ (fun j ↦
      ((continuous_fejerDyadicAtom1D (s j) (ν j)).measurable.eNorm).pow_const p)
  rw [hlint_prod]
  have hprod_le : (∏ j : Fin d, ∫⁻ t : UnitAddCircle,
      ‖fejerDyadicAtom1D (s j) (ν j) t‖ₑ ^ p ∂AddCircle.haarAddCircle) ≤
      ENNReal.ofReal ((Fintype.card (FejerGrid s) : ℝ)⁻¹) := by
    calc
      (∏ j : Fin d, ∫⁻ t : UnitAddCircle,
          ‖fejerDyadicAtom1D (s j) (ν j) t‖ₑ ^ p ∂AddCircle.haarAddCircle)
          ≤ ∏ j : Fin d, ENNReal.ofReal ((fejerBlockSize (s j) : ℝ)⁻¹) :=
        Finset.prod_le_prod fun j _ ↦ lintegral_eNorm_rpow_fejerDyadicAtom1D_le (s j) (ν j) hp
      _ = ENNReal.ofReal (∏ j : Fin d, (fejerBlockSize (s j) : ℝ)⁻¹) :=
        (ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)).symm
      _ = ENNReal.ofReal ((Fintype.card (FejerGrid s) : ℝ)⁻¹) := by
        congr 1
        rw [Fintype.card_pi, Finset.prod_inv_distrib, Nat.cast_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ by simp
  refine (ENNReal.rpow_le_rpow hprod_le (by positivity : 0 ≤ 1 / p)).trans ?_
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card (FejerGrid s) : ℝ) := Nat.cast_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hcard_nn) (by positivity),
    Real.inv_rpow hcard_nn, ← Real.rpow_neg hcard_nn]

/-- Explicit Fourier expansion of `fejerDyadicAtom s ν` supported strictly inside
`dyadicFreqBlock s`. -/
theorem fejerDyadicAtom_eq_sum_mFourier {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s)
    (x : UnitAddTorus (Fin d)) :
    fejerDyadicAtom s ν x =
      ∑ k ∈ dyadicFreqBlock s,
        (∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)) * UnitAddTorus.mFourier k x := by
  unfold fejerDyadicAtom
  simp_rw [fejerDyadicAtom1D_eq_sum_fourier]
  rw [Finset.prod_univ_sum]
  have hblk : Fintype.piFinset (fun j : Fin d ↦ dyadicIntBlock (s j)) = dyadicFreqBlock s := by
    ext k
    rw [Fintype.mem_piFinset, mem_dyadicFreqBlock_pi_iff]
  rw [hblk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  rfl

private lemma mFourierCoeff_finset_sum_local {d : ℕ} (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x ↦ ∑ m ∈ S, c m * UnitAddTorus.mFourier m x) k =
      if k ∈ S then c k else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, ↓reduceIte]
    have h0 := UnitAddTorus.mFourierCoeff_smul (d := Fin d) (0 : ℂ) (UnitAddTorus.mFourier 0) k
    change UnitAddTorus.mFourierCoeff (0 : UnitAddTorus (Fin d) → ℂ) k = 0
    simpa using h0
  | @insert a S ha ih =>
    have hfun : (fun x ↦ ∑ m ∈ insert a S, c m * UnitAddTorus.mFourier m x) =
        (c a • fun x ↦ UnitAddTorus.mFourier a x) +
          fun x ↦ ∑ m ∈ S, c m * UnitAddTorus.mFourier m x := by
      ext x; simp [Finset.sum_insert ha]
    have hint1 : Integrable (c a • fun x ↦ UnitAddTorus.mFourier a x) :=
      ((UnitAddTorus.mFourier a).continuous.const_smul (c a)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ ∑ m ∈ S, c m * UnitAddTorus.mFourier m x) := by
      have hc : Continuous (fun x ↦ ∑ m ∈ S, c m * UnitAddTorus.mFourier m x) := by
        have := fun m : Fin d → ℤ ↦ (UnitAddTorus.mFourier m).continuous
        fun_prop
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hfun, UnitAddTorus.mFourierCoeff_add hint1 hint2, UnitAddTorus.mFourierCoeff_smul,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, ih]
    by_cases hka : k = a
    · subst hka; simp [ha]
    · simp [hka]

/-- Fourier coefficients of `fejerDyadicAtom s ν`: supported on `dyadicFreqBlock s` and given by
products of the 1D triangular Fejér coefficients. -/
theorem mFourierCoeff_fejerDyadicAtom {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fejerDyadicAtom s ν) k =
      if k ∈ dyadicFreqBlock s then
        ∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)
      else 0 := by
  have heq : fejerDyadicAtom s ν = fun x ↦
      ∑ m ∈ dyadicFreqBlock s,
        (∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (m j)) * UnitAddTorus.mFourier m x :=
    funext (fejerDyadicAtom_eq_sum_mFourier s ν)
  rw [heq]
  exact mFourierCoeff_finset_sum_local (dyadicFreqBlock s)
    (fun m ↦ ∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (m j)) k

/-- The $L_2(\mathbb{T}^d)$ class of `fejerDyadicAtom s ν`, constructed explicitly inside the
finite-dimensional span of `{mFourierLp 2 k | k ∈ dyadicFreqBlock s}`. -/
@[expose]
def fejerDyadicAtomLp {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s) :
    Lp ℂ 2 (torusHaarMeasure d) :=
  ∑ k ∈ dyadicFreqBlock s,
    (∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)) •
      UnitAddTorus.mFourierLp (d := Fin d) 2 k

private lemma lp_coeFn_finset_sum_local {ι : Type*} {d : ℕ} (F : Finset ι)
    (f : ι → Lp ℂ 2 (torusHaarMeasure d)) :
    ((∑ i ∈ F, f i : Lp ℂ 2 (torusHaarMeasure d)) : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaarMeasure d]
      fun t ↦ ∑ i ∈ F, (f i : UnitAddTorus (Fin d) → ℂ) t := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (torusHaarMeasure d)] with t ht
    simp
  | @insert a F ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ F, f i), ih] with t h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- `fejerDyadicAtomLp s ν` agrees almost everywhere with `fejerDyadicAtom s ν`. -/
theorem coeFn_fejerDyadicAtomLp {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s) :
    (fejerDyadicAtomLp s ν : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaarMeasure d]
      fejerDyadicAtom s ν := by
  have h1 := lp_coeFn_finset_sum_local (dyadicFreqBlock s) fun k ↦
    (∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)) •
      UnitAddTorus.mFourierLp (d := Fin d) 2 k
  have h2 : ∀ᵐ t ∂torusHaarMeasure d, ∀ k ∈ dyadicFreqBlock s,
      (((∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)) •
        UnitAddTorus.mFourierLp (d := Fin d) 2 k : Lp ℂ 2 (torusHaarMeasure d)) :
          UnitAddTorus (Fin d) → ℂ) t =
        (∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)) * UnitAddTorus.mFourier k t := by
    rw [eventually_all_finset]
    intro k _
    filter_upwards [Lp.coeFn_smul (∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j))
      (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
      UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k] with t hsm hmF
    rw [hsm, Pi.smul_apply, hmF, smul_eq_mul]
  filter_upwards [h1, h2] with t ht1 ht2
  change ((∑ k ∈ dyadicFreqBlock s, (∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)) •
    UnitAddTorus.mFourierLp (d := Fin d) 2 k : Lp ℂ 2 (torusHaarMeasure d)) :
      UnitAddTorus (Fin d) → ℂ) t = fejerDyadicAtom s ν t
  rw [ht1, Finset.sum_congr rfl ht2, ← fejerDyadicAtom_eq_sum_mFourier]

/-- Orthogonal blocks: any linear combinations of `fejerDyadicAtomLp s₁` and
`fejerDyadicAtomLp s₂` for distinct profiles `s₁ ≠ s₂` are orthogonal in $L_2(\mathbb{T}^d)$. -/
theorem inner_fejerDyadicAtomLp_eq_zero_of_ne {d : ℕ} {s₁ s₂ : Fin d → ℕ} (hne : s₁ ≠ s₂)
    (ν₁ : FejerGrid s₁) (ν₂ : FejerGrid s₂) :
    ⟪fejerDyadicAtomLp s₁ ν₁, fejerDyadicAtomLp s₂ ν₂⟫_ℂ = 0 := by
  simp only [fejerDyadicAtomLp, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_eq_zero fun k₂ hk₂ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_)
  have hkne : k₁ ≠ k₂ := by
    intro h
    subst h
    rw [mem_dyadicFreqBlock_iff] at hk₁ hk₂
    exact hne (hk₁.symm.trans hk₂)
  rw [orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) k₁ k₂]
  simp [hkne]

/-- Univariate Fejér fiber weight sum bounds: summing `((N - |k - c|) / N^2)^2` over frequencies
`k ∈ dyadicIntBlock s` congruent to `a` modulo `N` lies in `[1 / (2 * N^2), 1 / N^2]`. -/
private lemma fejer1D_fiber_weight_bounds (s : ℕ) (a : Fin (fejerBlockSize s)) :
    let N := fejerBlockSize s
    let c := fejerCenter s
    let F := (dyadicIntBlock s).filter fun k ↦ (k - c) % (N : ℤ) = (a : ℤ)
    (2 * (N : ℝ) ^ 2)⁻¹ ≤
      ∑ k ∈ F, (((N - (k - c).natAbs : ℕ) : ℝ) / (N : ℝ) ^ 2) ^ 2 ∧
    ∑ k ∈ F, (((N - (k - c).natAbs : ℕ) : ℝ) / (N : ℝ) ^ 2) ^ 2 ≤
      ((N : ℝ) ^ 2)⁻¹ := by
  intro N c F
  have hN : 0 < N := fejerBlockSize_pos s
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases ha0 : (a : ℕ) = 0
  · have hk0_mem : c ∈ F := by
      simp only [F, Finset.mem_filter, ha0, Nat.cast_zero, sub_self, Int.zero_emod, and_true]
      simpa using fejerCenter_add_mem_dyadicIntBlock (s := s) (n := 0) (by simpa using hN)
    have hsum_eq : ∑ k ∈ F, (((N - (k - c).natAbs : ℕ) : ℝ) / (N : ℝ) ^ 2) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_eq_single c]
      · simp only [sub_self, Int.natAbs_zero, Nat.sub_zero]
        field_simp [hN_pos.ne']
      · intro k hk hkc
        have hmod : (k - c) % (N : ℤ) = 0 := by
          simpa [ha0] using (Finset.mem_filter.mp hk).2
        have hdvd : (N : ℤ) ∣ k - c := Int.dvd_of_emod_eq_zero hmod
        have hndvd : N ∣ (k - c).natAbs := Int.natCast_dvd.mp hdvd
        have hpos : 0 < (k - c).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hkc)
        have hge : N ≤ (k - c).natAbs := Nat.le_of_dvd hpos hndvd
        rw [Nat.sub_eq_zero_of_le hge]; simp
      · intro hc_not; exact absurd hk0_mem hc_not
    rw [hsum_eq]
    constructor
    · refine inv_anti₀ (by positivity) ?_; nlinarith [sq_pos_of_pos hN_pos]
    · exact le_rfl
  · have ha_pos : 0 < (a : ℕ) := Nat.pos_of_ne_zero ha0
    have ha_lt : (a : ℕ) < N := a.isLt
    let k₁ : ℤ := c + (a : ℤ)
    let k₂ : ℤ := c + ((a : ℤ) - (N : ℤ))
    have hk1_ne_k2 : k₁ ≠ k₂ := by dsimp only [k₁, k₂]; omega
    have hk1_mem : k₁ ∈ F := by
      simp only [F, Finset.mem_filter]
      refine ⟨fejerCenter_add_mem_dyadicIntBlock (s := s) (n := (a : ℤ)) (by simp), ?_⟩
      dsimp only [k₁]
      rw [add_sub_cancel_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hk2_mem : k₂ ∈ F := by
      simp only [F, Finset.mem_filter]
      refine ⟨fejerCenter_add_mem_dyadicIntBlock (s := s) (n := (a : ℤ) - (N : ℤ))
        (by omega), ?_⟩
      dsimp only [k₂]
      rw [add_sub_cancel_left, Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hsum_eq : ∑ k ∈ F, (((N - (k - c).natAbs : ℕ) : ℝ) / (N : ℝ) ^ 2) ^ 2 =
        ((((N - (a : ℕ) : ℕ) : ℝ) ^ 2 + ((a : ℕ) : ℝ) ^ 2) / (N : ℝ) ^ 4) := by
      have hsub : ({k₁, k₂} : Finset ℤ) ⊆ F := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hk1_ne_k2]
        have h1 : (k₁ - c).natAbs = (a : ℕ) := by dsimp only [k₁]; omega
        have h2 : (k₂ - c).natAbs = N - (a : ℕ) := by dsimp only [k₂]; omega
        have h3 : N - (N - (a : ℕ)) = (a : ℕ) := Nat.sub_sub_self ha_lt.le
        rw [h1, h2, h3]
        ring
      · intro k hk hk_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
        have hmod : (k - c) % (N : ℤ) = (a : ℤ) := (Finset.mem_filter.mp hk).2
        have hge : N ≤ (k - c).natAbs := by
          by_contra hlt
          push Not at hlt
          set q : ℤ := (k - c) / (N : ℤ)
          have hq : k - c = (N : ℤ) * q + (a : ℤ) := by
            rw [← hmod]; exact (Int.mul_ediv_add_emod (k - c) (N : ℤ)).symm
          have hkc_lo : -(N : ℤ) < k - c := by omega
          have hkc_hi : k - c < (N : ℤ) := by omega
          have hq_le : q ≤ 0 := by nlinarith
          have hq_ge : -1 ≤ q := by nlinarith
          have hdiv_cases : q = 0 ∨ q = -1 := by omega
          rcases hdiv_cases with h0 | hm1
          · exact hk_not.1 (by dsimp only [k₁]; rw [h0] at hq; omega)
          · exact hk_not.2 (by dsimp only [k₂]; rw [hm1] at hq; omega)
        rw [Nat.sub_eq_zero_of_le hge]; simp
    rw [hsum_eq]
    have ha_real : ((N - (a : ℕ) : ℕ) : ℝ) = (N : ℝ) - ((a : ℕ) : ℝ) :=
      Nat.cast_sub ha_lt.le
    rw [ha_real]
    have hsq_lo : (N : ℝ) ^ 2 ≤ 2 * (((N : ℝ) - ((a : ℕ) : ℝ)) ^ 2 + ((a : ℕ) : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((N : ℝ) - 2 * ((a : ℕ) : ℝ))]
    have hsq_hi : ((N : ℝ) - ((a : ℕ) : ℝ)) ^ 2 + ((a : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have ha_le_r : ((a : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast ha_lt.le
      nlinarith [mul_nonneg (Nat.cast_nonneg (a : ℕ)) (sub_nonneg.mpr ha_le_r)]
    constructor
    · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hN_pos]
    · rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hN_pos]

/-- **Two-sided $L_2(\mathbb{T}^d)$ frame inequality for multivariate Fejér dyadic atoms**:
for any profile `s : Fin d → ℕ` and coefficients `v : FejerGrid s → ℂ`,
$$2^{-d} |\Gamma_{\mathbf{s}}|^{-1} \sum_{\nu \in \Gamma_{\mathbf{s}}} |v_\nu|^2
  \le \Big\|\sum_{\nu \in \Gamma_{\mathbf{s}}} v_\nu \psi_{\mathbf{s}, \nu}\Big\|_{L_2}^2
  \le |\Gamma_{\mathbf{s}}|^{-1} \sum_{\nu \in \Gamma_{\mathbf{s}}} |v_\nu|^2.$$ -/
theorem norm_sq_sum_fejerDyadicAtomLp_bounds {d : ℕ} (s : Fin d → ℕ) (v : FejerGrid s → ℂ) :
    ((2 : ℝ) ^ d * (Fintype.card (FejerGrid s) : ℝ))⁻¹ *
        (∑ ν : FejerGrid s, ‖v ν‖ ^ 2) ≤
      ‖∑ ν : FejerGrid s, v ν • fejerDyadicAtomLp s ν‖ ^ 2 ∧
    ‖∑ ν : FejerGrid s, v ν • fejerDyadicAtomLp s ν‖ ^ 2 ≤
      (Fintype.card (FejerGrid s) : ℝ)⁻¹ * (∑ ν : FejerGrid s, ‖v ν‖ ^ 2) := by
  classical
  -- Expand in the orthonormal basis `{mFourierLp 2 k | k ∈ dyadicFreqBlock s}`
  let coeff (k : Fin d → ℤ) : ℂ :=
    ∑ ν : FejerGrid s, v ν * ∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j)
  have hcomb : (∑ ν : FejerGrid s, v ν • fejerDyadicAtomLp s ν) =
      ∑ k ∈ dyadicFreqBlock s, coeff k • UnitAddTorus.mFourierLp (d := Fin d) 2 k := by
    simp only [fejerDyadicAtomLp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_smul]
  have hnorm_parseval : ‖∑ ν : FejerGrid s, v ν • fejerDyadicAtomLp s ν‖ ^ 2 =
      ∑ k ∈ dyadicFreqBlock s, ‖coeff k‖ ^ 2 := by
    rw [hcomb]
    have h := congrArg RCLike.re
      ((UnitAddTorus.orthonormal_mFourier (d := Fin d)).inner_sum coeff coeff (dyadicFreqBlock s))
    rw [inner_self_eq_norm_sq, map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.conj_mul]; simp [sq])
  rw [hnorm_parseval]
  -- Factor `coeff k` into real triangular weight times periodic DFT `V (π k)`
  let w1D (j : Fin d) (kj : ℤ) : ℝ :=
    (((fejerBlockSize (s j) - (kj - fejerCenter (s j)).natAbs : ℕ) : ℝ) /
      (fejerBlockSize (s j) : ℝ) ^ 2)
  let V (a : FejerGrid s) : ℂ :=
    ∑ ν : FejerGrid s, v ν * ∏ j : Fin d,
      fourier (-((a j : ℕ) : ℤ)) (fejerGridPoint (fejerBlockSize (s j)) (ν j))
  let proj (k : Fin d → ℤ) : FejerGrid s := fun j ↦
    ⟨((k j - fejerCenter (s j)) % (fejerBlockSize (s j) : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (fejerBlockSize (s j) : ℤ) :=
        Nat.cast_pos.mpr (fejerBlockSize_pos (s j))
      have h0 := Int.emod_nonneg (k j - fejerCenter (s j)) hpos.ne'
      have hlt := Int.emod_lt_of_pos (k j - fejerCenter (s j)) hpos
      omega⟩
  have hcoeff_norm_sq : ∀ k ∈ dyadicFreqBlock s,
      ‖coeff k‖ ^ 2 = (∏ j : Fin d, (w1D j (k j)) ^ 2) * ‖V (proj k)‖ ^ 2 := by
    intro k _
    have hfact : coeff k = ((∏ j : Fin d, w1D j (k j) : ℝ) : ℂ) * V (proj k) := by
      dsimp only [coeff, V]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← mul_assoc, mul_comm ((∏ j : Fin d, w1D j (k j) : ℝ) : ℂ), mul_assoc]
      congr 1
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [fejerDyadicAtom1DCoeff, w1D, proj]
      push_cast
      congr 1
      have hpos : (0 : ℤ) < (fejerBlockSize (s j) : ℤ) :=
        Nat.cast_pos.mpr (fejerBlockSize_pos (s j))
      have h0 := Int.emod_nonneg (k j - fejerCenter (s j)) hpos.ne'
      have hcast : ((((k j - fejerCenter (s j)) % (fejerBlockSize (s j) : ℤ)).toNat : ℕ) : ℤ) =
          (k j - fejerCenter (s j)) % (fejerBlockSize (s j) : ℤ) := Int.toNat_of_nonneg h0
      rw [hcast, fourier_neg, fourier_neg,
        fourier_fejerGridPoint_emod (fejerBlockSize (s j)) (fejerBlockSize_pos (s j)) (ν j)]
    rw [hfact, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
  -- Group `∑ k ∈ dyadicFreqBlock s` by fibers of `proj : (Fin d → ℤ) → FejerGrid s`
  let fiber1D (j : Fin d) (aj : Fin (fejerBlockSize (s j))) : Finset ℤ :=
    (dyadicIntBlock (s j)).filter fun kj ↦
      (kj - fejerCenter (s j)) % (fejerBlockSize (s j) : ℤ) = (aj : ℤ)
  have hsum_fib : (∑ k ∈ dyadicFreqBlock s, ‖coeff k‖ ^ 2) =
      ∑ a : FejerGrid s,
        (∏ j : Fin d, ∑ kj ∈ fiber1D j (a j), (w1D j kj) ^ 2) * ‖V a‖ ^ 2 := by
    rw [Finset.sum_congr rfl hcoeff_norm_sq,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := proj)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hfilt_eq : (dyadicFreqBlock s).filter (fun k ↦ proj k = a) =
        Fintype.piFinset fun j ↦ fiber1D j (a j) := by
      ext k
      simp only [Finset.mem_filter, mem_dyadicFreqBlock_pi_iff, Fintype.mem_piFinset, fiber1D,
        funext_iff, Fin.ext_iff, proj]
      constructor
      · rintro ⟨hk, hpa⟩ j
        refine ⟨hk j, ?_⟩
        have hpos : (0 : ℤ) < (fejerBlockSize (s j) : ℤ) :=
          Nat.cast_pos.mpr (fejerBlockSize_pos (s j))
        have h0 := Int.emod_nonneg (k j - fejerCenter (s j)) hpos.ne'
        have := hpa j
        omega
      · intro h
        refine ⟨fun j ↦ (h j).1, fun j ↦ ?_⟩
        have := (h j).2
        omega
    rw [hfilt_eq]
    have hconst : ∑ k ∈ Fintype.piFinset (fun j ↦ fiber1D j (a j)),
        (∏ j : Fin d, (w1D j (k j)) ^ 2) * ‖V (proj k)‖ ^ 2 =
        (∑ k ∈ Fintype.piFinset (fun j ↦ fiber1D j (a j)), ∏ j : Fin d, (w1D j (k j)) ^ 2) *
          ‖V a‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hpa : proj k = a := by
        rw [← hfilt_eq, Finset.mem_filter] at hk
        exact hk.2
      rw [hpa]
    rw [hconst]
    congr 1
    exact (Finset.prod_univ_sum (t := fun j ↦ fiber1D j (a j))
      (f := fun j kj ↦ (w1D j kj) ^ 2)).symm
  -- Discrete $d$-dimensional Parseval: `∑ a : FejerGrid s, ‖V a‖^2 = |FejerGrid s| * ∑ ν, ‖v ν‖^2`
  have hparseval_V : ∑ a : FejerGrid s, ‖V a‖ ^ 2 =
      (Fintype.card (FejerGrid s) : ℝ) * ∑ ν : FejerGrid s, ‖v ν‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    have hnorm_c : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = conj z * z := fun z ↦ (RCLike.conj_mul z).symm
    simp_rw [hnorm_c]
    have hexp : ∑ a : FejerGrid s, conj (V a) * V a =
        ∑ ν₁ : FejerGrid s, ∑ ν₂ : FejerGrid s,
          (conj (v ν₁) * v ν₂) *
            ∏ j : Fin d, ∑ aj : Fin (fejerBlockSize (s j)),
              fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)) *
                conj (fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j))) := by
      have h1 : ∀ a : FejerGrid s, conj (V a) * V a =
          ∑ ν₁ : FejerGrid s, ∑ ν₂ : FejerGrid s,
            (conj (v ν₁) * v ν₂) *
              ∏ j : Fin d, (fourier (a j : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)) *
                conj (fourier (a j : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j)))) := by
        intro a
        dsimp only [V]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν₂ _ ↦ ?_
        rw [map_mul, map_prod, Finset.prod_mul_distrib]
        have hconj : (∏ j : Fin d,
            conj (fourier (-((a j : ℕ) : ℤ)) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)))) *
            (∏ j : Fin d,
              fourier (-((a j : ℕ) : ℤ)) (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j))) =
            (∏ j : Fin d, fourier (a j : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j))) *
            (∏ j : Fin d,
              conj (fourier (a j : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j)))) := by
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [fourier_neg, starRingEnd_self_apply]
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [fourier_neg]
        calc
          conj (v ν₁) * (∏ j, conj (fourier (-((a j : ℕ) : ℤ))
              (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)))) *
            (v ν₂ * ∏ j, fourier (-((a j : ℕ) : ℤ))
              (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j)))
              = (conj (v ν₁) * v ν₂) *
                ((∏ j, conj (fourier (-((a j : ℕ) : ℤ))
                  (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)))) *
                (∏ j, fourier (-((a j : ℕ) : ℤ))
                  (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j)))) := by ring
          _ = (conj (v ν₁) * v ν₂) *
                ((∏ j, fourier (a j : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j))) *
                (∏ j, conj (fourier (a j : ℤ)
                  (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j))))) := by
            rw [hconj]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν₂ _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      exact (Fintype.prod_sum fun j (aj : Fin (fejerBlockSize (s j))) ↦
        fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)) *
          conj (fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j)))).symm
    rw [hexp]
    have horth : ∀ ν₁ ν₂ : FejerGrid s,
        (∏ j : Fin d, ∑ aj : Fin (fejerBlockSize (s j)),
          fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)) *
            conj (fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j)))) =
          if ν₁ = ν₂ then (Fintype.card (FejerGrid s) : ℂ) else 0 := fun ν₁ ν₂ ↦ by
      have hprod : (∏ j : Fin d, ∑ aj : Fin (fejerBlockSize (s j)),
          fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₁ j)) *
            conj (fourier (aj : ℤ) (fejerGridPoint (fejerBlockSize (s j)) (ν₂ j)))) =
          ∏ j : Fin d, if ν₁ j = ν₂ j then (fejerBlockSize (s j) : ℂ) else 0 :=
        Finset.prod_congr rfl fun j _ ↦
          sum_fourier_sub_fejerGridPoint (fejerBlockSize_pos (s j)) (ν₁ j) (ν₂ j)
      rw [hprod]
      by_cases hν : ν₁ = ν₂
      · subst hν
        simp only [↓reduceIte, Fintype.card_pi, Nat.cast_prod, Fintype.card_fin]
      · simp only [hν, ↓reduceIte]
        have hex : ∃ j : Fin d, ν₁ j ≠ ν₂ j := by
          by_contra hall; push Not at hall; exact hν (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_mul, mul_comm]
  -- Combine fiber weight bounds with `hparseval_V`
  have hcard_pos : (0 : ℝ) < (Fintype.card (FejerGrid s) : ℝ) :=
    Nat.cast_pos.mpr (card_fejerGrid_pos s)
  have hprod_lo : ∀ a : FejerGrid s,
      ((2 : ℝ) ^ d * (Fintype.card (FejerGrid s) : ℝ) ^ 2)⁻¹ ≤
        ∏ j : Fin d, ∑ kj ∈ fiber1D j (a j), (w1D j kj) ^ 2 := fun a ↦ by
    have h1 : ∏ j : Fin d, (2 * (fejerBlockSize (s j) : ℝ) ^ 2)⁻¹ ≤
        ∏ j : Fin d, ∑ kj ∈ fiber1D j (a j), (w1D j kj) ^ 2 := by
      gcongr with j _
      exact (fejer1D_fiber_weight_bounds (s j) (a j)).1
    refine le_trans ?_ h1
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow, Fintype.card_pi, Nat.cast_prod]
    simp
  have hprod_hi : ∀ a : FejerGrid s,
      (∏ j : Fin d, ∑ kj ∈ fiber1D j (a j), (w1D j kj) ^ 2) ≤
        ((Fintype.card (FejerGrid s) : ℝ) ^ 2)⁻¹ := fun a ↦ by
    have h1 : ∏ j : Fin d, ∑ kj ∈ fiber1D j (a j), (w1D j kj) ^ 2 ≤
        ∏ j : Fin d, ((fejerBlockSize (s j) : ℝ) ^ 2)⁻¹ := by
      gcongr with j _
      exact (fejer1D_fiber_weight_bounds (s j) (a j)).2
    refine h1.trans_eq ?_
    rw [Finset.prod_inv_distrib, Finset.prod_pow, Fintype.card_pi, Nat.cast_prod]
    simp
  rw [hsum_fib]
  constructor
  · calc
      ((2 : ℝ) ^ d * (Fintype.card (FejerGrid s) : ℝ))⁻¹ * (∑ ν : FejerGrid s, ‖v ν‖ ^ 2)
          = ((2 : ℝ) ^ d * (Fintype.card (FejerGrid s) : ℝ) ^ 2)⁻¹ *
              ((Fintype.card (FejerGrid s) : ℝ) * ∑ ν : FejerGrid s, ‖v ν‖ ^ 2) := by
        field_simp [hcard_pos.ne']
      _ = ∑ a : FejerGrid s,
            ((2 : ℝ) ^ d * (Fintype.card (FejerGrid s) : ℝ) ^ 2)⁻¹ * ‖V a‖ ^ 2 := by
        rw [← hparseval_V, Finset.mul_sum]
      _ ≤ ∑ a : FejerGrid s,
            (∏ j : Fin d, ∑ kj ∈ fiber1D j (a j), (w1D j kj) ^ 2) * ‖V a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hprod_lo a) (sq_nonneg _)
  · calc
      ∑ a : FejerGrid s,
          (∏ j : Fin d, ∑ kj ∈ fiber1D j (a j), (w1D j kj) ^ 2) * ‖V a‖ ^ 2
          ≤ ∑ a : FejerGrid s, ((Fintype.card (FejerGrid s) : ℝ) ^ 2)⁻¹ * ‖V a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hprod_hi a) (sq_nonneg _)
      _ = ((Fintype.card (FejerGrid s) : ℝ) ^ 2)⁻¹ *
            ((Fintype.card (FejerGrid s) : ℝ) * ∑ ν : FejerGrid s, ‖v ν‖ ^ 2) := by
        rw [← Finset.mul_sum, hparseval_V]
      _ = (Fintype.card (FejerGrid s) : ℝ)⁻¹ * (∑ ν : FejerGrid s, ‖v ν‖ ^ 2) := by
        field_simp [hcard_pos.ne']

/-- Single-atom $L_2(\mathbb{T}^d)$ norm lower bound:
`‖fejerDyadicAtomLp s ν‖ ^ 2 ≥ (2 ^ d * |FejerGrid s|)⁻¹`. -/
theorem norm_sq_fejerDyadicAtomLp_ge {d : ℕ} (s : Fin d → ℕ) (ν : FejerGrid s) :
    ((2 : ℝ) ^ d * (Fintype.card (FejerGrid s) : ℝ))⁻¹ ≤ ‖fejerDyadicAtomLp s ν‖ ^ 2 := by
  classical
  have h := (norm_sq_sum_fejerDyadicAtomLp_bounds s (fun μ ↦ if μ = ν then (1 : ℂ) else 0)).1
  have hsum_v : ∑ μ : FejerGrid s, ‖if μ = ν then (1 : ℂ) else 0‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ ν) hnot
  have hsum_f : (∑ μ : FejerGrid s, (if μ = ν then (1 : ℂ) else 0) • fejerDyadicAtomLp s μ) =
      fejerDyadicAtomLp s ν := by
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ ν) hnot
  simpa [hsum_v, hsum_f] using h

/-- **Block Bessel inequality for Fejér dyadic atoms**: for any $h \in L_2(\mathbb{T}^d)$,
$$\sum_{\nu \in \Gamma_{\mathbf{s}}} |\langle h, \psi_{\mathbf{s}, \nu} \rangle|^2 \le
  |\Gamma_{\mathbf{s}}|^{-1} \sum_{\mathbf{k} \in \rho(\mathbf{s})}
  |\langle e_{\mathbf{k}}, h \rangle|^2.$$ -/
theorem sum_norm_inner_fejerDyadicAtomLp_sq_le {d : ℕ} (s : Fin d → ℕ)
    (h : Lp ℂ 2 (torusHaarMeasure d)) :
    ∑ ν : FejerGrid s, ‖⟪h, fejerDyadicAtomLp s ν⟫_ℂ‖ ^ 2 ≤
      (Fintype.card (FejerGrid s) : ℝ)⁻¹ *
        ∑ k ∈ dyadicFreqBlock s, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k, h⟫_ℂ‖ ^ 2 := by
  classical
  let Ps_h : Lp ℂ 2 (torusHaarMeasure d) :=
    ∑ k ∈ dyadicFreqBlock s,
      ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k, h⟫_ℂ • UnitAddTorus.mFourierLp (d := Fin d) 2 k
  have hinner_eq : ∀ ν : FejerGrid s,
      ⟪h, fejerDyadicAtomLp s ν⟫_ℂ = ⟪Ps_h, fejerDyadicAtomLp s ν⟫_ℂ := fun ν ↦ by
    simp only [fejerDyadicAtomLp, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1
    dsimp only [Ps_h]
    rw [sum_inner]
    have hterm : ∀ k' ∈ dyadicFreqBlock s,
        ⟪⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k', h⟫_ℂ •
          UnitAddTorus.mFourierLp (d := Fin d) 2 k',
          UnitAddTorus.mFourierLp (d := Fin d) 2 k⟫_ℂ =
          if k' = k then ⟪h, UnitAddTorus.mFourierLp (d := Fin d) 2 k⟫_ℂ else 0 := fun k' _ ↦ by
      rw [inner_smul_left,
        orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) k' k]
      split_ifs with heq
      · subst heq; simp [inner_conj_symm]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hk]
  have hPs_norm_sq : ‖Ps_h‖ ^ 2 =
      ∑ k ∈ dyadicFreqBlock s, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k, h⟫_ℂ‖ ^ 2 := by
    have hp := congrArg RCLike.re
      ((UnitAddTorus.orthonormal_mFourier (d := Fin d)).inner_sum
        (fun k ↦ ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k, h⟫_ℂ)
        (fun k ↦ ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k, h⟫_ℂ)
        (dyadicFreqBlock s))
    rw [inner_self_eq_norm_sq, map_sum] at hp
    exact hp.trans (Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.conj_mul]; simp [sq])
  let S : ℝ := ∑ ν : FejerGrid s, ‖⟪h, fejerDyadicAtomLp s ν⟫_ℂ‖ ^ 2
  by_cases hS0 : S = 0
  · rw [show (∑ ν : FejerGrid s, ‖⟪h, fejerDyadicAtomLp s ν⟫_ℂ‖ ^ 2) = 0 from hS0]
    positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS0)
    let v : FejerGrid s → ℂ := fun ν ↦ conj ⟪h, fejerDyadicAtomLp s ν⟫_ℂ
    let T : Lp ℂ 2 (torusHaarMeasure d) := ∑ ν : FejerGrid s, v ν • fejerDyadicAtomLp s ν
    have hS_eq_inner : (S : ℂ) = ⟪Ps_h, T⟫_ℂ := by
      dsimp only [S, T, v]
      rw [inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [inner_smul_right, ← hinner_eq ν, Complex.ofReal_pow, RCLike.conj_mul]
      rfl
    have hCS : S ≤ ‖Ps_h‖ * ‖T‖ := by
      have h1 : ‖(S : ℂ)‖ ≤ ‖Ps_h‖ * ‖T‖ := by
        rw [hS_eq_inner]; exact norm_inner_le_norm Ps_h T
      rwa [Complex.norm_real, Real.norm_of_nonneg hS_pos.le] at h1
    have hT_sq : ‖T‖ ^ 2 ≤ (Fintype.card (FejerGrid s) : ℝ)⁻¹ * S := by
      have h := (norm_sq_sum_fejerDyadicAtomLp_bounds s v).2
      have hv : ∑ ν : FejerGrid s, ‖v ν‖ ^ 2 = S :=
        Finset.sum_congr rfl fun ν _ ↦ by simp [v, norm_inner_symm]
      rwa [hv] at h
    have hS_sq : S ^ 2 ≤ ‖Ps_h‖ ^ 2 * ((Fintype.card (FejerGrid s) : ℝ)⁻¹ * S) := by
      calc
        S ^ 2 ≤ (‖Ps_h‖ * ‖T‖) ^ 2 := by nlinarith
        _ = ‖Ps_h‖ ^ 2 * ‖T‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖Ps_h‖ ^ 2 * ((Fintype.card (FejerGrid s) : ℝ)⁻¹ * S) :=
          mul_le_mul_of_nonneg_left hT_sq (sq_nonneg _)
    rw [← hPs_norm_sq]
    have hdiv : S * S ≤ ((Fintype.card (FejerGrid s) : ℝ)⁻¹ * ‖Ps_h‖ ^ 2) * S := by
      linarith [show S ^ 2 = S * S by ring,
        show ‖Ps_h‖ ^ 2 * ((Fintype.card (FejerGrid s) : ℝ)⁻¹ * S) =
          ((Fintype.card (FejerGrid s) : ℝ)⁻¹ * ‖Ps_h‖ ^ 2) * S by ring]
    exact le_of_mul_le_mul_right hdiv hS_pos

end PaperLib.Fourier
