module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.SubintervalOriginBound
import PaperLib.Analysis.Polynomial.Norm
import PaperLib.Combinatorics.Words.SubwordSeparation.CyclotomicProduct
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Polynomial

/-!
# Short-Arc Lower Bounds for Sparse-Prefix Coefficient-Bounded Polynomials

This module proves Zachary Chase's complex-analytic short-arc lower bound for polynomials
$Q \in \mathbb{C}[X]$ of degree $\le n$ with $Q(0) = 1$, bounded coefficients $\| [X^j] Q \| \le
1$, and sparse low-degree prefix $Q(X) \equiv 1 - \sigma X^d \pmod{X^L}$ ($\sigma \in \{0, 1\}$,
$1 \le d < L$, $n^{1/5} \le L$, $d \le n^{1/5}$):

1. **Six-fold Möbius disk-to-arc transfer**
   (`PaperLib.Polynomial.exists_arc_eval_lower_bound_of_disk_near_one`):
   pulling $Q$ back along $\Psi_{w_0}(\zeta) = (\zeta + w_0) / (1 + \overline{w_0} \zeta)$ for an
   interior point $w_0$ satisfying $\|w_0 - (1 - a)\| \le a / 4$ ($a \in (0, 1 / 8]$) and taking a
   $6$-fold rotational product transfers $|Q(w_0)|^6$ to $(n + 1)^5 \sup_{|\theta| \le \delta}
   |Q(e^{i\theta})|$ whenever $\delta \ge 4 a$.
2. **Cyclotomic peaking-pullback synthesis**
   (`PaperLib.Polynomial.exists_sparse_lowDegree_arc_lower_bound`):
   pulling $Q$ back along $h_a(\zeta_m^k X)$ in the asymptotic regime and bridging bounded $n$ via
   `Polynomial.norm_eval_zero_rpow_le_exp_mul_sSup_Icc` yields an absolute constant $C > 0$ such
   that $\sup_{|\theta| \le n^{-2/5}} |Q(e^{i\theta})| \ge \exp(-C n^{1/5} (\log n)^5)$ for all
   $n \ge 2$.
3. **Hypothesis sharpness**
   (`PaperLib.Polynomial.not_exists_sparse_arc_lower_bound_without_coeff_zero`):
   dropping the unit constant-term normalization $Q(0) = 1$ allows $Q = 0$, violating every
   positive short-arc lower bound.

## Main declarations

* `PaperLib.Polynomial.norm_eval_le_natDegree_add_one`:
  closed-unit-disk modulus bound $\|Q(z)\| \le n + 1$ for $\deg Q \le n$ and $\|[X^j] Q\| \le 1$.
* `PaperLib.Polynomial.exists_arc_eval_lower_bound_of_disk_near_one`:
  six-fold Möbius maximum-modulus transfer from $\|w_0 - (1 - a)\| \le a / 4$ to
  $|\theta| \le \delta$.
* `PaperLib.Polynomial.exists_sparse_lowDegree_arc_lower_bound`:
  uniform $\exp(-C n^{1/5} (\log n)^5)$ lower bound on $|\theta| \le n^{-2/5}$ for sparse-prefix
  unit-constant polynomials.
* `PaperLib.Polynomial.not_exists_sparse_arc_lower_bound_without_coeff_zero`:
  sharpness of the constant-term hypothesis `[X^0] Q = 1`.

## References

* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995,
  DOI `10.1007/978-1-4612-0793-1`.
* P. Borwein and T. Erdélyi, *On the zeros of polynomials with restricted coefficients*,
  Illinois J. Math. **41** (1997), DOI `10.1215/ijm/1256068987`.
* P. Borwein, T. Erdélyi, and G. Kós, *Littlewood-Type Problems on $[0, 1]$*,
  Proc. London Math. Soc. (1999), DOI `10.1112/s0024611599011831`.
* Z. Chase, *Separating words and trace reconstruction*,
  Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021),
  ACM, 2021, DOI `10.1145/3406325.3451118`.
-/

public section

open Metric Set
open scoped Polynomial Real

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Closed-Disk Trivial Bound and Cyclic Root-of-Unity Re-centering -/

/-- On the closed unit disk `‖z‖ ≤ 1`, any `Q : ℂ[X]` with `Q.natDegree ≤ n` and
`∀ j, ‖Q.coeff j‖ ≤ 1` satisfies `‖Q.eval z‖ ≤ n + 1`. -/
theorem norm_eval_le_natDegree_add_one {Q : ℂ[X]} {n : ℕ} (hdeg : Q.natDegree ≤ n)
    (hcoeff : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Q.eval z‖ ≤ (n : ℝ) + 1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc
    ‖∑ j ∈ Finset.range (n + 1), Q.coeff j * z ^ j‖
      ≤ ∑ j ∈ Finset.range (n + 1), ‖Q.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg z) hz)).trans (hcoeff j)
    _ = (n : ℝ) + 1 := by simp [Nat.cast_add]

private lemma exists_mod_shift_abs_le {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    ∃ (δ₀ : ℝ) (idx : ℕ → ℕ),
      |δ₀| ≤ 1 / (2 * (m : ℝ)) ∧
      (∀ k : ℕ, idx k ∈ Finset.range m) ∧
      (∀ k : ℕ,
        Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * (idx k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)) ∧
      (∀ g : ℂ → ℝ,
        ∏ k ∈ Finset.range m,
            g (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)) =
          ∏ j ∈ Finset.range m,
            g (Complex.exp (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_int_pos : (0 : ℤ) < (m : ℤ) := by omega
  let q : ℤ := ⌊(m : ℝ) * α + 1 / 2⌋
  let δ₀ : ℝ := α - (q : ℝ) / (m : ℝ)
  let idx : ℕ → ℕ := fun k ↦ (((k : ℤ) - q) % (m : ℤ)).toNat
  have hδ₀ : |δ₀| ≤ 1 / (2 * (m : ℝ)) := by
    have hlo : (q : ℝ) ≤ (m : ℝ) * α + 1 / 2 := Int.floor_le _
    have hhi : (m : ℝ) * α + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
    have heq : δ₀ = ((m : ℝ) * α - (q : ℝ)) / (m : ℝ) := by dsimp [δ₀]; field_simp [hm_pos.ne']
    rw [heq, abs_div, abs_of_pos hm_pos, show 1 / (2 * (m : ℝ)) = (1 / 2 : ℝ) / (m : ℝ) by ring]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm_pos.le
  have hidx_mem : ∀ k : ℕ, idx k ∈ Finset.range m := by
    intro k
    have hnn : 0 ≤ ((k : ℤ) - q) % (m : ℤ) := Int.emod_nonneg _ hm_int_pos.ne'
    have hlt : ((k : ℤ) - q) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hm_int_pos
    rw [Finset.mem_range]
    exact (Int.toNat_lt hnn).mpr hlt
  have hidx_cast : ∀ k : ℕ, (idx k : ℤ) = ((k : ℤ) - q) % (m : ℤ) := fun k ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm_int_pos.ne')
  have hexp : ∀ k : ℕ,
      Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (idx k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
    intro k
    let dk : ℤ := ((k : ℤ) - q) / (m : ℤ)
    have hdiv_int : (m : ℤ) * dk + (idx k : ℤ) = (k : ℤ) - q := by
      rw [hidx_cast k]
      exact Int.mul_ediv_add_emod ((k : ℤ) - q) (m : ℤ)
    have hdiv_real : (m : ℝ) * (dk : ℝ) + (idx k : ℝ) = (k : ℝ) - (q : ℝ) := by
      exact_mod_cast hdiv_int
    have harg :
        ((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I =
          (((2 * Real.pi * (idx k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) +
            (dk : ℂ) * (2 * Real.pi * Complex.I) := by
      have hδk : δ₀ + (k : ℝ) / (m : ℝ) = (idx k : ℝ) / (m : ℝ) + α + (dk : ℝ) := by
        dsimp [δ₀]
        field_simp [hm_pos.ne']
        linarith [hdiv_real]
      rw [hδk]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨δ₀, idx, hδ₀, hidx_mem, hexp, fun g ↦ ?_⟩
  refine Finset.prod_bij (fun k _ ↦ idx k) (fun k _ ↦ hidx_mem k) ?_ ?_ fun k _ ↦ by rw [hexp k]
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_lt : (k₁ : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hk₁
    have hk₂_lt : (k₂ : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hk₂
    have hmod_eq : ((k₁ : ℤ) - q) % (m : ℤ) = ((k₂ : ℤ) - q) % (m : ℤ) := by
      rw [← hidx_cast k₁, ← hidx_cast k₂, heq]
    have h1 : (((k₁ : ℤ) - q) % (m : ℤ) + q) % (m : ℤ) = (k₁ : ℤ) := by
      rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt (Nat.cast_nonneg k₁) hk₁_lt]
    have h2 : (((k₂ : ℤ) - q) % (m : ℤ) + q) % (m : ℤ) = (k₂ : ℤ) := by
      rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt (Nat.cast_nonneg k₂) hk₂_lt]
    have hk_eq : (k₁ : ℤ) = (k₂ : ℤ) := by rw [← h1, hmod_eq, h2]
    exact_mod_cast hk_eq
  · intro j hj
    let k : ℕ := (((j : ℤ) + q) % (m : ℤ)).toNat
    have hk_nn : 0 ≤ ((j : ℤ) + q) % (m : ℤ) := Int.emod_nonneg _ hm_int_pos.ne'
    have hk_lt : ((j : ℤ) + q) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hm_int_pos
    have hk_mem : k ∈ Finset.range m := Finset.mem_range.mpr ((Int.toNat_lt hk_nn).mpr hk_lt)
    refine ⟨k, hk_mem, ?_⟩
    have hj_lt : (j : ℤ) < (m : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
    have hmod : ((k : ℤ) - q) % (m : ℤ) = (j : ℤ) := by
      rw [Int.toNat_of_nonneg hk_nn, Int.emod_sub_emod, add_sub_cancel_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg j) hj_lt]
    have hidx_k : (idx k : ℤ) = (j : ℤ) := by rw [hidx_cast k, hmod]
    exact_mod_cast hidx_k

/-! ### Six-Fold Möbius Maximum-Modulus Disk-to-Arc Transfer -/

private noncomputable def complexMoebius (w₀ ζ : ℂ) : ℂ :=
  (ζ + w₀) / (1 + starRingEnd ℂ w₀ * ζ)

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {U : Set ℂ}
    (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) U) :
    DifferentiableOn ℂ (fun ζ ↦ ∏ i ∈ s, g i ζ) U := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiableOn_const]
  | @insert i s hi ih =>
    have hfun : (fun ζ ↦ ∏ j ∈ insert i s, g j ζ) = fun ζ ↦ g i ζ * ∏ j ∈ s, g j ζ := by
      ext ζ; exact Finset.prod_insert hi
    rw [hfun]
    exact (hg i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma complexMoebius_properties {a : ℝ} (ha : a ∈ Ioc 0 (1 / 8)) {w₀ : ℂ}
    (hw₀ : ‖w₀ - ((1 - a : ℝ) : ℂ)‖ ≤ a / 4) :
    ‖w₀‖ ≤ 1 - 3 * a / 4 ∧
    ‖1 - w₀‖ ≤ 5 * a / 4 ∧
    |w₀.im| ≤ a / 4 ∧
    (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → 1 + starRingEnd ℂ w₀ * ζ ≠ 0) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 → ‖complexMoebius w₀ ζ‖ = 1) := by
  have ha1 : 0 ≤ 1 - a := by linarith [ha.2]
  have hw₀_norm : ‖w₀‖ ≤ 1 - 3 * a / 4 := by
    have hsplit : w₀ = ((1 - a : ℝ) : ℂ) + (w₀ - ((1 - a : ℝ) : ℂ)) := by ring
    have h1a_norm : ‖((1 - a : ℝ) : ℂ)‖ = 1 - a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha1]
    calc
      ‖w₀‖ ≤ ‖((1 - a : ℝ) : ℂ)‖ + ‖w₀ - ((1 - a : ℝ) : ℂ)‖ := by
        conv_lhs => rw [hsplit]
        exact norm_add_le _ _
      _ ≤ (1 - a) + a / 4 := by rw [h1a_norm]; linarith
      _ = 1 - 3 * a / 4 := by ring
  have h1w₀_norm : ‖1 - w₀‖ ≤ 5 * a / 4 := by
    have hsplit : 1 - w₀ = (a : ℂ) - (w₀ - ((1 - a : ℝ) : ℂ)) := by push_cast; ring
    have ha_norm : ‖(a : ℂ)‖ = a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1]
    calc
      ‖1 - w₀‖ ≤ ‖(a : ℂ)‖ + ‖w₀ - ((1 - a : ℝ) : ℂ)‖ := by
        conv_lhs => rw [hsplit]
        exact norm_sub_le _ _
      _ ≤ a + a / 4 := by rw [ha_norm]; linarith
      _ = 5 * a / 4 := by ring
  have hw₀_im : |w₀.im| ≤ a / 4 := by
    have him : (w₀ - ((1 - a : ℝ) : ℂ)).im = w₀.im := by simp
    rw [← him]
    exact (Complex.abs_im_le_norm _).trans hw₀
  have hden_ne : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → 1 + starRingEnd ℂ w₀ * ζ ≠ 0 := by
    intro ζ hζ h0
    have hprod : ‖starRingEnd ℂ w₀ * ζ‖ ≤ 1 - 3 * a / 4 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg w₀) hζ).trans hw₀_norm
    have htri : (1 : ℝ) ≤ ‖1 + starRingEnd ℂ w₀ * ζ‖ + ‖starRingEnd ℂ w₀ * ζ‖ := by
      simpa using norm_sub_le (1 + starRingEnd ℂ w₀ * ζ) (starRingEnd ℂ w₀ * ζ)
    rw [h0, norm_zero, zero_add] at htri
    linarith [ha.1]
  refine ⟨hw₀_norm, h1w₀_norm, hw₀_im, hden_ne, fun ζ hζ ↦ ?_⟩
  have hζ_mul : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj', hζ, Complex.ofReal_one, one_pow]
  have hden_eq : 1 + starRingEnd ℂ w₀ * ζ = ζ * starRingEnd ℂ (ζ + w₀) := by
    rw [map_add, mul_add, hζ_mul, mul_comm ζ]
  have hnorm_eq : ‖1 + starRingEnd ℂ w₀ * ζ‖ = ‖ζ + w₀‖ := by
    rw [hden_eq, norm_mul, hζ, one_mul, Complex.norm_conj]
  dsimp [complexMoebius]
  rw [norm_div, ← hnorm_eq]
  exact div_self (norm_ne_zero_iff.mpr (hden_ne ζ hζ.le))

private lemma exists_sector_moebius_arc {a : ℝ} (ha : a ∈ Ioc 0 (1 / 8)) {w₀ : ℂ}
    (hw₀ : ‖w₀ - ((1 - a : ℝ) : ℂ)‖ ≤ a / 4) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 6) :
    ∃ θ : ℝ, |θ| ≤ 4 * a ∧
      Complex.exp ((θ : ℂ) * Complex.I) =
        complexMoebius w₀ (Complex.exp ((φ : ℂ) * Complex.I)) := by
  obtain ⟨_, h1w₀, hw₀_im, _, hunit⟩ := complexMoebius_properties ha hw₀
  let u : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  let z₀ : ℂ := complexMoebius w₀ u
  have hz₀_norm : ‖z₀‖ = 1 := hunit u hu_norm
  have hcos_ge : 1 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_abs]
    calc
      (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos |φ| :=
          Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos, hφ])
  have hu_add_ge : 3 / 2 ≤ ‖1 + u‖ := by
    have hsq : (3 / 2 : ℝ) ^ 2 ≤ ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [u, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.add_im,
        Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    nlinarith [norm_nonneg (1 + u)]
  have hu_sub_le : ‖u - 1‖ ≤ 1 := by
    have hsq : ‖u - 1‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [u, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
        Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    nlinarith [norm_nonneg (u - 1)]
  have hden_ge : (1 : ℝ) ≤ ‖1 + starRingEnd ℂ w₀ * u‖ := by
    have hsplit : 1 + u = (1 + starRingEnd ℂ w₀ * u) + starRingEnd ℂ (1 - w₀) * u := by
      simp only [map_sub, map_one]; ring
    have hrem : ‖starRingEnd ℂ (1 - w₀) * u‖ ≤ 5 / 32 := by
      rw [norm_mul, Complex.norm_conj, hu_norm, mul_one]
      linarith [ha.2]
    have htri : ‖1 + u‖ ≤ ‖1 + starRingEnd ℂ w₀ * u‖ + ‖starRingEnd ℂ (1 - w₀) * u‖ := by
      conv_lhs => rw [hsplit]
      exact norm_add_le _ _
    linarith
  have hz₀_sub_le : ‖z₀ - 1‖ ≤ 2 * a := by
    have hden_ne : 1 + starRingEnd ℂ w₀ * u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_ge; norm_num at hden_ge
    have hdiff_eq :
        z₀ - 1 =
          ((u - 1) * starRingEnd ℂ (1 - w₀) + (w₀ - starRingEnd ℂ w₀)) /
            (1 + starRingEnd ℂ w₀ * u) := by
      dsimp [z₀, complexMoebius]
      rw [div_sub_one hden_ne]
      congr 1
      simp only [map_sub, map_one]
      ring
    have him_diff : ‖w₀ - starRingEnd ℂ w₀‖ ≤ a / 2 := by
      have heq : w₀ - starRingEnd ℂ w₀ = ((2 * w₀.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [two_mul]
      rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos zero_lt_two]
      linarith
    have hnum_le : ‖(u - 1) * starRingEnd ℂ (1 - w₀) + (w₀ - starRingEnd ℂ w₀)‖ ≤ 2 * a := by
      calc
        ‖(u - 1) * starRingEnd ℂ (1 - w₀) + (w₀ - starRingEnd ℂ w₀)‖
          ≤ ‖(u - 1) * starRingEnd ℂ (1 - w₀)‖ + ‖w₀ - starRingEnd ℂ w₀‖ := norm_add_le _ _
        _ = ‖u - 1‖ * ‖1 - w₀‖ + ‖w₀ - starRingEnd ℂ w₀‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ 1 * (5 * a / 4) + a / 2 :=
            add_le_add (mul_le_mul hu_sub_le h1w₀ (norm_nonneg _) zero_le_one) him_diff
        _ ≤ 2 * a := by linarith [ha.1]
    rw [hdiff_eq, norm_div]
    exact (div_le_self (norm_nonneg _) hden_ge).trans hnum_le
  let θ : ℝ := z₀.arg
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = z₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rwa [hz₀_norm, Complex.ofReal_one, one_mul] at h
  have hθ_abs_pi : |θ| ≤ Real.pi := by
    have hmem := Complex.arg_mem_Ioc z₀
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hsin_sq : 4 * Real.sin (|θ| / 2) ^ 2 = ‖z₀ - 1‖ ^ 2 := by
    have hsin_abs : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      rcases abs_cases θ with ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [h1]
      · rw [h2, neg_div, Real.sin_neg, neg_sq]
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring, Real.cos_add]
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith
    rw [hsin_abs, ← hexp_θ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (|θ| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (|θ| / 2) ≤ a := by
    have hsq : Real.sin (|θ| / 2) ^ 2 ≤ a ^ 2 := by
      have : ‖z₀ - 1‖ ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz₀_sub_le 2
      linarith
    nlinarith [ha.1]
  have hmul_sin :=
    Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith : |θ| / 2 ≤ Real.pi / 2)
  have hθ_le : |θ| ≤ 4 * a := by
    have hdiv : |θ| / Real.pi ≤ a := by
      have : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
      linarith
    have hpi_mul : |θ| ≤ Real.pi * a := by
      have := (div_le_iff₀ Real.pi_pos).mp hdiv
      linarith
    nlinarith [Real.pi_le_four, ha.1]
  exact ⟨θ, hθ_le, hexp_θ⟩

/-- Six-fold Möbius maximum-modulus transfer from an interior disk point near `1` to a unit-circle
arc around `1`: if `Q : ℂ[X]` has `Q.natDegree ≤ n` and `∀ j, ‖Q.coeff j‖ ≤ 1`, and if
`a ∈ (0, 1 / 8]`, `4 * a ≤ δ`, and `w₀ : ℂ` satisfies `‖w₀ - (1 - a)‖ ≤ a / 4`, then there exists
`θ : ℝ` with `|θ| ≤ δ` and
`‖Q.eval w₀‖ ^ 6 ≤ ((n : ℝ) + 1) ^ 5 * ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖`. -/
theorem exists_arc_eval_lower_bound_of_disk_near_one {Q : ℂ[X]} {n : ℕ} (hdeg : Q.natDegree ≤ n)
    (hcoeff : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) {a δ : ℝ} (ha : a ∈ Ioc 0 (1 / 8)) (hδ : 4 * a ≤ δ)
    {w₀ : ℂ} (hw₀ : ‖w₀ - ((1 - a : ℝ) : ℂ)‖ ≤ a / 4) :
    ∃ θ : ℝ, |θ| ≤ δ ∧
      ‖Q.eval w₀‖ ^ 6 ≤ ((n : ℝ) + 1) ^ 5 * ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  obtain ⟨_, _, _, hden_ne, hunit⟩ := complexMoebius_properties ha hw₀
  have hδ_pos : 0 < δ := by linarith [ha.1]
  have hcont_arc : ContinuousOn (fun θ : ℝ ↦ ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖)
      (Icc (-δ) δ) := by
    refine Continuous.continuousOn ?_
    exact continuous_norm.comp (Q.continuous.comp
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  obtain ⟨θ_max, hθ_max_mem, hθ_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hcont_arc
  let M_arc : ℝ := ‖Q.eval (Complex.exp ((θ_max : ℂ) * Complex.I))‖
  let ω : ℕ → ℂ := fun j ↦ Complex.exp (((2 * Real.pi * (j : ℝ) / 6 : ℝ) : ℂ) * Complex.I)
  let F : ℂ → ℂ := fun ζ ↦ ∏ j ∈ Finset.range 6, Q.eval (complexMoebius w₀ (ω j * ζ))
  have hF_diff : DifferentiableOn ℂ F (closedBall (0 : ℂ) 1) := by
    refine differentiableOn_finset_prod (Finset.range 6) fun j _ ζ hζ ↦ ?_
    have hζ_le : ‖ω j * ζ‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      simpa using hζ
    have hrot : DifferentiableAt ℂ (fun z : ℂ ↦ ω j * z) ζ :=
      differentiableAt_id.const_mul (ω j)
    have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ ω j * z + w₀) ζ :=
      hrot.add (differentiableAt_const w₀)
    have hden : DifferentiableAt ℂ (fun z : ℂ ↦ 1 + starRingEnd ℂ w₀ * (ω j * z)) ζ :=
      (differentiableAt_const (1 : ℂ)).add (hrot.const_mul (starRingEnd ℂ w₀))
    have hmoeb : DifferentiableAt ℂ (fun z : ℂ ↦ complexMoebius w₀ (ω j * z)) ζ :=
      hnum.mul (hden.inv (hden_ne (ω j * ζ) hζ_le))
    exact (Q.differentiableAt.comp ζ hmoeb).differentiableWithinAt
  have hF_dc : DiffContOnCl ℂ F (ball (0 : ℂ) 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball (0 : ℂ) one_ne_zero]
  have hF_bd : ∀ ζ ∈ frontier (ball (0 : ℂ) 1), ‖F ζ‖ ≤ ((n : ℝ) + 1) ^ 5 * M_arc := by
    intro ζ hζ_fr
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ_fr
    let α : ℝ := ζ.arg / (2 * Real.pi)
    have hζ_exp : ζ = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ_fr, Complex.ofReal_one, one_mul] at h
      have hmul : 2 * Real.pi * α = ζ.arg := by dsimp [α]; field_simp [Real.two_pi_pos.ne']
      rw [hmul, h]
    obtain ⟨δ₀, idx, hδ₀, hidx_mem, hexp_shift, _⟩ := exists_mod_shift_abs_le (m := 6) (by decide) α
    let j₀ : ℕ := idx 0
    have hj₀_mem : j₀ ∈ Finset.range 6 := hidx_mem 0
    have hφ_bound : |2 * Real.pi * δ₀| ≤ Real.pi / 6 := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      have h12 : |δ₀| ≤ 1 / 12 := by norm_num at hδ₀; exact hδ₀
      nlinarith [Real.pi_pos]
    obtain ⟨θ, hθ_le, hθ_eq⟩ := exists_sector_moebius_arc ha hw₀ hφ_bound
    have hj₀_eval : ‖Q.eval (complexMoebius w₀ (ω j₀ * ζ))‖ ≤ M_arc := by
      have hωζ : ω j₀ * ζ = Complex.exp (((2 * Real.pi * δ₀ : ℝ) : ℂ) * Complex.I) := by
        have h0 := hexp_shift 0
        simp only [Nat.cast_zero, zero_div, add_zero] at h0
        rw [hζ_exp]
        exact h0.symm
      rw [hωζ, ← hθ_eq]
      have hθ_mem : θ ∈ Icc (-δ) δ := abs_le.mp (hθ_le.trans hδ)
      exact hθ_max hθ_mem
    have hsplit_prod :
        ‖F ζ‖ =
          (∏ j ∈ (Finset.range 6).erase j₀, ‖Q.eval (complexMoebius w₀ (ω j * ζ))‖) *
            ‖Q.eval (complexMoebius w₀ (ω j₀ * ζ))‖ := by
      dsimp [F]
      rw [norm_prod, ← Finset.prod_erase_mul (Finset.range 6) _ hj₀_mem]
    have herase_le :
        ∏ j ∈ (Finset.range 6).erase j₀, ‖Q.eval (complexMoebius w₀ (ω j * ζ))‖ ≤
          ((n : ℝ) + 1) ^ 5 := by
      have hcard : ((Finset.range 6).erase j₀).card = 5 := by
        rw [Finset.card_erase_of_mem hj₀_mem, Finset.card_range]
      calc
        ∏ j ∈ (Finset.range 6).erase j₀, ‖Q.eval (complexMoebius w₀ (ω j * ζ))‖
          ≤ ∏ _j ∈ (Finset.range 6).erase j₀, ((n : ℝ) + 1) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
            have hnorm1 : ‖complexMoebius w₀ (ω j * ζ)‖ = 1 :=
              hunit (ω j * ζ) (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hζ_fr, one_mul])
            exact norm_eval_le_natDegree_add_one hdeg hcoeff hnorm1.le
        _ = ((n : ℝ) + 1) ^ 5 := by rw [Finset.prod_const, hcard]
    rw [hsplit_prod]
    exact mul_le_mul herase_le hj₀_eval (norm_nonneg _) (by positivity)
  have h0_mem : (0 : ℂ) ∈ closure (ball (0 : ℂ) 1) :=
    subset_closure (mem_ball_self zero_lt_one)
  have hF0_le := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_dc hF_bd h0_mem
  have hF0_eq : ‖F 0‖ = ‖Q.eval w₀‖ ^ 6 := by
    dsimp [F, complexMoebius]
    simp
  rw [hF0_eq] at hF0_le
  exact ⟨θ_max, abs_le.mpr ⟨hθ_max_mem.1, hθ_max_mem.2⟩, hF0_le⟩

/-! ### Cyclotomic Product Synthesis for Large `n` -/

private lemma sparse_eval_sub_le {Q : ℂ[X]} {n L d σ : ℕ} (hdeg : Q.natDegree ≤ n)
    (hQ0 : Q.coeff 0 = 1) (hd : 1 ≤ d) (hd_lt : d < L)
    (hsparse : ∀ j : ℕ, 1 ≤ j → j < L → Q.coeff j = if j = d then -(σ : ℂ) else 0)
    (hcoeff : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Q.eval z - (1 - (σ : ℂ) * z ^ d)‖ ≤ ((n : ℝ) + 1) * ‖z‖ ^ L := by
  let N : ℕ := max (n + 1) L
  have hdeg_lt : Q.natDegree < N :=
    lt_of_le_of_lt hdeg (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left (n + 1) L))
  have hrange_split : Finset.range N = Finset.range L ∪ Finset.Ico L N := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have : L ≤ N := le_max_right _ _
    omega
  have hdisj : Disjoint (Finset.range L) (Finset.Ico L N) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have := Finset.mem_range.mp hj1
    have := (Finset.mem_Ico.mp hj2).1
    omega
  have hhead : ∑ j ∈ Finset.range L, Q.coeff j * z ^ j = 1 - (σ : ℂ) * z ^ d := by
    have h0_mem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hd_mem : d ∈ (Finset.range L).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hd_lt⟩
    rw [← Finset.add_sum_erase (Finset.range L) _ h0_mem, hQ0, pow_zero, mul_one,
      ← Finset.add_sum_erase ((Finset.range L).erase 0) _ hd_mem,
      hsparse d hd hd_lt]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ (((Finset.range L).erase 0).erase d), Q.coeff j * z ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨hjd, hj0_mem⟩ := Finset.mem_erase.mp hj
      obtain ⟨hj0, hjL⟩ := Finset.mem_erase.mp hj0_mem
      rw [hsparse j (by omega) (Finset.mem_range.mp hjL)]
      simp [hjd]
    rw [hrest, add_zero]
    ring
  have heval_sub :
      Q.eval z - (1 - (σ : ℂ) * z ^ d) = ∑ j ∈ Finset.Ico L N, Q.coeff j * z ^ j := by
    rw [Polynomial.eval_eq_sum_range' hdeg_lt, hrange_split, Finset.sum_union hdisj, hhead]
    ring
  rw [heval_sub]
  by_cases hLN : L ≤ n + 1
  · have hN_eq : N = n + 1 := max_eq_left hLN
    rw [hN_eq]
    calc
      ‖∑ j ∈ Finset.Ico L (n + 1), Q.coeff j * z ^ j‖
        ≤ ∑ j ∈ Finset.Ico L (n + 1), ‖Q.coeff j * z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Ico L (n + 1), ‖z‖ ^ L := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_mul, norm_pow]
          have hj_pow : ‖z‖ ^ j ≤ ‖z‖ ^ L :=
            pow_le_pow_of_le_one (norm_nonneg z) hz (Finset.mem_Ico.mp hj).1
          exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) j) (hcoeff j)).trans hj_pow
      _ ≤ ((n : ℝ) + 1) * ‖z‖ ^ L := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.Ico L (n + 1)).card : ℝ) ≤ (n : ℝ) + 1 := by
            rw [Nat.card_Ico]
            exact_mod_cast (Nat.sub_le (n + 1) L)
          exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (norm_nonneg z) L)
  · have hN_eq : N = L := max_eq_right (by omega)
    rw [hN_eq, Finset.Ico_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (norm_nonneg z) L)

private lemma one_le_log_four_aux : (1 : ℝ) ≤ Real.log 4 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos zero_lt_two
    linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma far_factor_norm_eval_le {Q : ℂ[X]} {n L d σ m J₁ k : ℕ} {a δ₀ : ℝ}
    (hdeg : Q.natDegree ≤ n) (hQ0 : Q.coeff 0 = 1) (hd : 1 ≤ d) (hd_lt : d < L)
    (hσ : σ = 0 ∨ σ = 1)
    (hsparse : ∀ j : ℕ, 1 ≤ j → j < L → Q.coeff j = if j = d then -(σ : ℂ) else 0)
    (hcoeff : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1)
    (ha : a ∈ Ioc 0 (1 / 16)) (hm_pos : 0 < (m : ℝ))
    (hJ₁ : 4 ≤ J₁) (hm_gt : 2 * J₁ < m) (hk : k ∈ Finset.Icc J₁ (m - J₁))
    (hδ₀ : |δ₀| ≤ 1 / (2 * (m : ℝ)))
    {X Λ : ℝ} (hX_ge : (10 : ℝ) ^ 50 ≤ X) (hΛ_ge : 80 ≤ Λ)
    (hn_eq : (n : ℝ) = X ^ 5) (hL_ge : X ≤ (L : ℝ)) (hlog_X : Real.log X = Λ)
    (hm_le : (m : ℝ) ≤ X ^ 3) (hlog_ainv_le : Real.log (a⁻¹) ≤ 3 * Λ)
    (ha_le_T : a ≤ 147456 * Λ ^ 4 / X)
    (hJ₁_ge : 2 * (m : ℝ) * (147456 * Λ ^ 4 / X) ≤ (J₁ : ℝ)) :
    ‖Q.eval ((chasePeakingPoly a).eval
        (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)))‖ ≤
      Real.exp (1 / (m : ℝ)) *
        ‖1 - (σ : ℂ) * ((chasePeakingPoly a).eval
          (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I))) ^ d‖ := by
  obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  let t₀ : ℝ := δ₀ + (k : ℝ) / (m : ℝ)
  let s : ℝ := if t₀ ≤ 1 / 2 then t₀ else t₀ - 1
  have hexp_eq :
      Complex.exp (((2 * Real.pi * t₀ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    dsimp [s]
    split_ifs with hle
    · rfl
    · have hadd :
          ((2 * Real.pi * t₀ : ℝ) : ℂ) * Complex.I =
            ((2 * Real.pi * (t₀ - 1) : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hδ₀_b := abs_le.mp hδ₀
  have hs_bounds : 147456 * Λ ^ 4 / X ≤ |s| ∧ |s| ≤ 1 / 2 := by
    have hJ₁_4 : (4 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hJ₁
    have hT_le : 147456 * Λ ^ 4 / X ≤ ((J₁ : ℝ) / 2) / (m : ℝ) := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    dsimp [s]
    split_ifs with hle
    · have hk_ge : (J₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
      have ht₀_ge : ((J₁ : ℝ) - 1 / 2) / (m : ℝ) ≤ t₀ := by
        dsimp [t₀]
        have h1 : -(1 / (2 * (m : ℝ))) + (J₁ : ℝ) / (m : ℝ) = ((J₁ : ℝ) - 1 / 2) / (m : ℝ) := by
          ring
        have hkm : (J₁ : ℝ) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right hk_ge hm_pos.le
        linarith [hδ₀_b.1]
      rw [abs_of_nonneg (le_trans (div_nonneg (by linarith) hm_pos.le) ht₀_ge)]
      exact ⟨hT_le.trans ((div_le_div_of_nonneg_right (by linarith) hm_pos.le).trans ht₀_ge), hle⟩
    · push Not at hle
      have hmk_ge : J₁ ≤ m - k := by omega
      have hmk_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) :=
        Nat.cast_sub (hk_hi.trans (Nat.sub_le m J₁))
      have hmk_real : (J₁ : ℝ) ≤ (m : ℝ) - (k : ℝ) := by rw [← hmk_cast]; exact_mod_cast hmk_ge
      have ht₀_le : t₀ ≤ ((m : ℝ) - (J₁ : ℝ) + 1 / 2) / (m : ℝ) := by
        dsimp [t₀]
        have hkm : (k : ℝ) / (m : ℝ) ≤ ((m : ℝ) - (J₁ : ℝ)) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hm_pos.le
        have h1 : 1 / (2 * (m : ℝ)) + ((m : ℝ) - (J₁ : ℝ)) / (m : ℝ) =
            ((m : ℝ) - (J₁ : ℝ) + 1 / 2) / (m : ℝ) := by ring
        linarith [hδ₀_b.2]
      have hs_neg : t₀ - 1 ≤ 0 := by
        have : ((m : ℝ) - (J₁ : ℝ) + 1 / 2) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
        linarith
      rw [abs_of_nonpos hs_neg, neg_sub]
      refine ⟨?_, by linarith⟩
      have h1_sub : ((J₁ : ℝ) - 1 / 2) / (m : ℝ) ≤ 1 - t₀ := by
        have heq : 1 - ((m : ℝ) - (J₁ : ℝ) + 1 / 2) / (m : ℝ) = ((J₁ : ℝ) - 1 / 2) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        linarith
      exact hT_le.trans ((div_le_div_of_nonneg_right (by linarith) hm_pos.le).trans h1_sub)
  let wk : ℂ := (chasePeakingPoly a).eval
    (Complex.exp (((2 * Real.pi * t₀ : ℝ) : ℂ) * Complex.I))
  have hwk_le_one : ‖wk‖ ≤ 1 :=
    (norm_eval_chasePeakingPoly_le ⟨ha.1, ha.2.trans (by norm_num)⟩
      (by rw [Complex.norm_exp_ofReal_mul_I])).trans (by linarith [ha.1])
  have hwk_drop : ‖wk‖ ≤ 1 - 4 * Λ ^ 2 / X := by
    have hdrop := norm_eval_chasePeakingPoly_exp_le_sub ha hs_bounds.2 (ha_le_T.trans hs_bounds.1)
    have hwk_eq : ‖wk‖ =
        ‖(chasePeakingPoly a).eval (Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))‖ := by
      dsimp [wk]; rw [hexp_eq]
    have hlog_pos : 0 < Real.log (a⁻¹) :=
      Real.log_pos (by
        have : (16 : ℝ) ≤ a⁻¹ :=
          (le_inv_comm₀ (by positivity) ha.1).mpr (by simpa only [one_div] using ha.2)
        linarith)
    have hden_le : 4096 * Real.log (a⁻¹) ^ 2 ≤ 36864 * Λ ^ 2 := by
      have hsq : Real.log (a⁻¹) ^ 2 ≤ (3 * Λ) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_ainv_le 2
      linarith
    have hquot_ge : 4 * Λ ^ 2 / X ≤ |s| / (4096 * Real.log (a⁻¹) ^ 2) := by
      calc
        4 * Λ ^ 2 / X = (147456 * Λ ^ 4 / X) / (36864 * Λ ^ 2) := by
          field_simp [hX_pos.ne', (show Λ ≠ 0 by linarith)]; ring
        _ ≤ |s| / (36864 * Λ ^ 2) := div_le_div_of_nonneg_right hs_bounds.1 (by positivity)
        _ ≤ |s| / (4096 * Real.log (a⁻¹) ^ 2) :=
            div_le_div_of_nonneg_left (abs_nonneg s) (by positivity) hden_le
    rw [hwk_eq]
    linarith
  have hhead_ge : 1 / X ≤ ‖1 - (σ : ℂ) * wk ^ d‖ := by
    have h1_wk : 4 * Λ ^ 2 / X ≤ 1 - ‖wk‖ := by linarith
    have h4 : 1 / X ≤ 4 * Λ ^ 2 / X :=
      div_le_div_of_nonneg_right (by nlinarith) hX_pos.le
    rcases hσ with rfl | rfl
    · simp only [Nat.cast_zero, zero_mul, sub_zero, norm_one]
      exact one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans (by norm_num)
    · simp only [Nat.cast_one, one_mul]
      have hpow : ‖wk ^ d‖ ≤ ‖wk‖ := by
        rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg wk) hwk_le_one (by omega)
      have htri : (1 : ℝ) ≤ ‖1 - wk ^ d‖ + ‖wk ^ d‖ := by
        simpa using norm_add_le (1 - wk ^ d) (wk ^ d)
      linarith
  have htail_le :
      ‖Q.eval wk - (1 - (σ : ℂ) * wk ^ d)‖ ≤ (1 / (m : ℝ)) * ‖1 - (σ : ℂ) * wk ^ d‖ := by
    have hsp := sparse_eval_sub_le hdeg hQ0 hd hd_lt hsparse hcoeff hwk_le_one
    have hwk_exp : ‖wk‖ ^ L ≤ Real.exp (-4 * Λ ^ 2) := by
      have hexp1 : ‖wk‖ ≤ Real.exp (-(4 * Λ ^ 2 / X)) :=
        hwk_drop.trans (by linarith [Real.add_one_le_exp (-(4 * Λ ^ 2 / X))])
      calc
        ‖wk‖ ^ L ≤ Real.exp (-(4 * Λ ^ 2 / X)) ^ L :=
          pow_le_pow_left₀ (norm_nonneg wk) hexp1 L
        _ = Real.exp (-((L : ℝ) * (4 * Λ ^ 2 / X))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-4 * Λ ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmul : 4 * Λ ^ 2 ≤ (L : ℝ) * (4 * Λ ^ 2 / X) := by
              rw [mul_div_assoc', le_div_iff₀ hX_pos]
              nlinarith
            linarith
    have hn1_exp : (n : ℝ) + 1 ≤ Real.exp (6 * Λ) := by
      have hn1_le : (n : ℝ) + 1 ≤ X ^ 6 := by
        rw [hn_eq]
        have hX5_ge1 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ (by linarith [hX_ge])
        have : X ^ 5 + 1 ≤ 2 * X ^ 5 := by linarith
        have : 2 * X ^ 5 ≤ X * X ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith [show X * X ^ 5 = X ^ 6 by ring]
      have hX6_exp : X ^ 6 = Real.exp (6 * Λ) := by
        rw [← hlog_X, show (6 : ℝ) * Real.log X = (6 : ℕ) * Real.log X by norm_num,
          Real.exp_nat_mul, Real.exp_log hX_pos]
      exact hn1_le.trans_eq hX6_exp
    have hprod_exp : ((n : ℝ) + 1) * ‖wk‖ ^ L ≤ 1 / X ^ 4 := by
      have hX4_eq : 1 / X ^ 4 = Real.exp (-4 * Λ) := by
        have hX4 : X ^ 4 = Real.exp (4 * Λ) := by
          rw [← hlog_X, show (4 : ℝ) * Real.log X = (4 : ℕ) * Real.log X by norm_num,
            Real.exp_nat_mul, Real.exp_log hX_pos]
        rw [hX4, one_div, ← Real.exp_neg, neg_mul]
      calc
        ((n : ℝ) + 1) * ‖wk‖ ^ L
          ≤ Real.exp (6 * Λ) * Real.exp (-4 * Λ ^ 2) :=
            mul_le_mul hn1_exp hwk_exp (pow_nonneg (norm_nonneg wk) L) (Real.exp_pos _).le
        _ = Real.exp (6 * Λ - 4 * Λ ^ 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-4 * Λ) := Real.exp_le_exp.mpr (by nlinarith)
        _ = 1 / X ^ 4 := hX4_eq.symm
    have hmX_ge : 1 / X ^ 4 ≤ (1 / (m : ℝ)) * (1 / X) := by
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        ((mul_le_mul_of_nonneg_right hm_le hX_pos.le).trans_eq (by ring))
    exact hsp.trans (hprod_exp.trans (hmX_ge.trans
      (mul_le_mul_of_nonneg_left hhead_ge (by positivity))))
  have htri : ‖Q.eval wk‖ ≤ ‖1 - (σ : ℂ) * wk ^ d‖ + ‖Q.eval wk - (1 - (σ : ℂ) * wk ^ d)‖ := by
    simpa using norm_add_le (1 - (σ : ℂ) * wk ^ d) (Q.eval wk - (1 - (σ : ℂ) * wk ^ d))
  have h1m_exp : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (m : ℝ))]
  calc
    ‖Q.eval wk‖ ≤ (1 + 1 / (m : ℝ)) * ‖1 - (σ : ℂ) * wk ^ d‖ := by linarith
    _ ≤ Real.exp (1 / (m : ℝ)) * ‖1 - (σ : ℂ) * wk ^ d‖ :=
        mul_le_mul_of_nonneg_right h1m_exp (norm_nonneg _)

private lemma cyclotomic_pullback_one_le_prod {Q : ℂ[X]} (hQ0 : Q.coeff 0 = 1) (a : ℝ) {m : ℕ}
    (hm1 : 1 ≤ m) :
    ∃ δ₀ : ℝ, |δ₀| ≤ 1 / (2 * (m : ℝ)) ∧
      (1 : ℝ) ≤ ∏ k ∈ Finset.range m,
        ‖Q.eval ((chasePeakingPoly a).eval
          (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I)))‖ := by
  let rotPoly : ℕ → ℂ[X] := fun j ↦
    Q.comp ((chasePeakingPoly a).comp
      (Polynomial.C (Complex.exp (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I)) *
        Polynomial.X))
  let G : ℂ[X] := ∏ j ∈ Finset.range m, rotPoly j
  have hG0 : G.eval 0 = 1 := by
    dsimp [G, rotPoly]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, hQ0]
  obtain ⟨z₀, hz₀_norm, hz₀_sup⟩ := G.exists_norm_eq_one_norm_eval_eq_circleSupNorm
  have h1_le_Gz₀ : (1 : ℝ) ≤ ‖G.eval z₀‖ := by
    have h0_le := norm_eval_le_circleSupNorm_of_norm_le_one (p := G) (z := 0) (by simp)
    rwa [hG0, norm_one, ← hz₀_sup] at h0_le
  let α : ℝ := z₀.arg / (2 * Real.pi)
  have hz₀_exp : z₀ = Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hz₀_norm, Complex.ofReal_one, one_mul] at h
    have hmul : 2 * Real.pi * α = z₀.arg := by dsimp [α]; field_simp [Real.two_pi_pos.ne']
    rw [hmul, h]
  obtain ⟨δ₀, _, hδ₀, _, _, hprod_shift⟩ := exists_mod_shift_abs_le hm1 α
  refine ⟨δ₀, hδ₀, ?_⟩
  have hGz₀_eq :
      ‖G.eval z₀‖ =
        ∏ j ∈ Finset.range m,
          ‖Q.eval ((chasePeakingPoly a).eval
            (Complex.exp (((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)))‖ := by
    dsimp [G, rotPoly]
    rw [hz₀_exp, Polynomial.eval_prod, norm_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Polynomial.eval_comp]
  rw [hGz₀_eq, ← hprod_shift (fun u ↦ ‖Q.eval ((chasePeakingPoly a).eval u)‖)] at h1_le_Gz₀
  exact h1_le_Gz₀

private lemma large_regime_params {n : ℕ}
    (hu_ge : (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (1 / 25 : ℝ)) :
    ∃ (v Λ a : ℝ) (m J₁ : ℕ),
      v = (n : ℝ) ^ (1 / 5 : ℝ) ∧
      Real.log v = Λ ∧
      (10 : ℝ) ^ 50 ≤ v ∧
      80 ≤ Λ ∧
      (n : ℝ) = v ^ 5 ∧
      Real.log (n : ℝ) = 5 * Λ ∧
      a ∈ Ioc 0 (1 / 16) ∧
      4 * a ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
      384 / a ≤ (m : ℝ) ∧
      (m : ℝ) ≤ v ^ 3 ∧
      1 ≤ m ∧
      Real.log (a⁻¹) ≤ 3 * Λ ∧
      1 + Real.log (m : ℝ) ≤ 4 * Λ ∧
      a ≤ 147456 * Λ ^ 4 / v ∧
      4 ≤ J₁ ∧
      2 * J₁ < m ∧
      2 * (m : ℝ) * (147456 * Λ ^ 4 / v) ≤ (J₁ : ℝ) ∧
      a ≤ (J₁ : ℝ) / (2 * (m : ℝ)) ∧
      (J₁ : ℝ) ≤ 1812234241 * v * Λ ^ 4 ∧
      (n : ℝ) + 1 ≤ Real.exp (6 * Λ) := by
  set u : ℝ := (n : ℝ) ^ (1 / 25 : ℝ)
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hn0
    push Not at hn0
    have hn_eq0 : n = 0 := by exact_mod_cast (le_antisymm (by exact_mod_cast hn0) (Nat.zero_le n))
    subst hn_eq0
    have hu0 : u = 0 := by dsimp [u]; norm_num
    linarith only [hu_pos, hu0]
  set v : ℝ := (n : ℝ) ^ (1 / 5 : ℝ)
  have hv_eq_u5 : v = u ^ 5 := by
    dsimp [v, u]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 25 : ℝ)) 5, ← Real.rpow_mul hn_pos.le,
      show (1 / 25 : ℝ) * ((5 : ℕ) : ℝ) = 1 / 5 by norm_num]
  have hn_eq_v5 : (n : ℝ) = v ^ 5 := by
    dsimp [v]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hn_pos.le,
      show (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hv_ge : (10 : ℝ) ^ 50 ≤ v := by
    rw [hv_eq_u5]
    exact (by norm_num : (10 : ℝ) ^ 50 = ((10 : ℝ) ^ 10) ^ 5).trans_le
      (pow_le_pow_left₀ (by positivity) hu_ge 5)
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hv2_ge1 : (1 : ℝ) ≤ v ^ 2 := one_le_pow₀ (by linarith only [hv_ge])
  set Λ : ℝ := Real.log v
  have hlogu_ge : 16 ≤ Real.log u := by
    have h4_16 : (4 : ℝ) ^ 16 ≤ u := le_trans (by norm_num) hu_ge
    have hlog4 := one_le_log_four_aux
    have h16 : Real.log ((4 : ℝ) ^ 16) = 16 * Real.log 4 := by rw [Real.log_pow]; norm_num
    have hmono := Real.log_le_log (by positivity) h4_16
    linarith only [hlog4, h16, hmono]
  have hΛ_eq_u : Λ = 5 * Real.log u := by dsimp [Λ]; rw [hv_eq_u5, Real.log_pow]; norm_num
  have hΛ_ge : 80 ≤ Λ := by linarith only [hlogu_ge, hΛ_eq_u]
  have hΛ4_ge1 : (1 : ℝ) ≤ Λ ^ 4 := one_le_pow₀ (by linarith only [hΛ_ge])
  have h1_vΛ4 : (1 : ℝ) ≤ v * Λ ^ 4 :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hv_ge]) hΛ4_ge1
  have hlogn_eq : Real.log (n : ℝ) = 5 * Λ := by dsimp [Λ]; rw [hn_eq_v5, Real.log_pow]; norm_num
  have hΛ4_div_v : Λ ^ 4 / v ≤ 625 / (10 : ℝ) ^ 10 := by
    have hlogu_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hΛ_le : Λ ≤ 5 * u := by linarith only [hΛ_eq_u, hlogu_le]
    have hΛ4_le : Λ ^ 4 ≤ 625 * u ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hΛ_le 4).trans_eq (by ring)
    rw [hv_eq_u5]
    calc
      Λ ^ 4 / u ^ 5 ≤ (625 * u ^ 4) / u ^ 5 := div_le_div_of_nonneg_right hΛ4_le (by positivity)
      _ = 625 / u := by field_simp [hu_pos.ne']
      _ ≤ 625 / (10 : ℝ) ^ 10 := div_le_div_of_nonneg_left (by positivity) (by positivity) hu_ge
  let a : ℝ := 1 / (16 * v ^ 2)
  have ha_pos : 0 < a := by positivity
  have ha_inv : a⁻¹ = 16 * v ^ 2 := by dsimp [a]; field_simp [hv_pos.ne']
  have ha_mem16 : a ∈ Ioc 0 (1 / 16) :=
    ⟨ha_pos, one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) hv2_ge1)⟩
  have h4a_le_arc : 4 * a ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
    have hn_rpow : (n : ℝ) ^ (-(2 / 5 : ℝ)) = 1 / v ^ 2 := by
      rw [hn_eq_v5, ← Real.rpow_natCast v 5, ← Real.rpow_mul hv_pos.le,
        show ((5 : ℕ) : ℝ) * -(2 / 5 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
        zpow_neg, zpow_two, one_div]
      ring
    rw [hn_rpow]
    calc
      4 * a = 1 / (4 * v ^ 2) := by dsimp [a]; field_simp [hv_pos.ne']; ring
      _ ≤ 1 / v ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hv_pos) (by linarith only [hv2_ge1])
  have hlog_v3 : Real.log (v ^ 3) = 3 * Λ := by rw [Real.log_pow]; dsimp [Λ]
  have hlog_ainv_le : Real.log (a⁻¹) ≤ 3 * Λ := by
    rw [ha_inv]
    have hle : 16 * v ^ 2 ≤ v ^ 3 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hv_ge] : (16 : ℝ) ≤ v)
        (sq_nonneg v)).trans_eq (by ring)
    exact (Real.log_le_log (by positivity) hle).trans_eq hlog_v3
  let m : ℕ := ⌈384 * a⁻¹⌉₊
  have hm_a : 384 / a ≤ (m : ℝ) := by rw [div_eq_mul_inv]; exact Nat.le_ceil _
  have h384_eq : 384 * a⁻¹ = 6144 * v ^ 2 := by rw [ha_inv]; ring
  have hm_ge_real : 6144 * v ^ 2 ≤ (m : ℝ) := h384_eq ▸ Nat.le_ceil _
  have hm_le_real : (m : ℝ) ≤ 6145 * v ^ 2 := by
    have hlt : (m : ℝ) < 384 * a⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, h384_eq, hv2_ge1]
  have hm_le_v3 : (m : ℝ) ≤ v ^ 3 :=
    hm_le_real.trans
      ((mul_le_mul_of_nonneg_right (by linarith only [hv_ge] : (6145 : ℝ) ≤ v)
        (sq_nonneg v)).trans_eq (by ring))
  have hm1 : 1 ≤ m := by
    exact_mod_cast (by linarith only [hm_ge_real, hv2_ge1] : (1 : ℝ) ≤ (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlogm_le : 1 + Real.log (m : ℝ) ≤ 4 * Λ := by
    have h3 : Real.log (m : ℝ) ≤ 3 * Λ := (Real.log_le_log hm_pos hm_le_v3).trans_eq hlog_v3
    linarith only [h3, hΛ_ge]
  let T₁ : ℝ := 147456 * Λ ^ 4 / v
  have hT₁_le : T₁ ≤ 1 / 100 := by
    dsimp [T₁]
    calc
      147456 * Λ ^ 4 / v = 147456 * (Λ ^ 4 / v) := by ring
      _ ≤ 147456 * (625 / (10 : ℝ) ^ 10) := mul_le_mul_of_nonneg_left hΛ4_div_v (by positivity)
      _ ≤ 1 / 100 := by norm_num
  have ha_le_T₁ : a ≤ T₁ := by
    dsimp [a, T₁]
    rw [div_le_div_iff₀ (by positivity) hv_pos]
    have hv_le_16v2 : v ≤ 16 * v ^ 2 :=
      (one_mul v).symm.trans_le ((mul_le_mul_of_nonneg_right
        (by linarith only [hv_ge] : (1 : ℝ) ≤ 16 * v) hv_pos.le).trans_eq (by ring))
    exact mul_le_mul (by linarith only [hΛ4_ge1]) hv_le_16v2 hv_pos.le (by positivity)
  let J₁ : ℕ := ⌈2 * (m : ℝ) * T₁⌉₊
  have hJ₁_ge_real : 2 * (m : ℝ) * T₁ ≤ (J₁ : ℝ) := Nat.le_ceil _
  have hJ₁_4 : 4 ≤ J₁ := by
    have h2mT_ge : 4 ≤ 2 * (m : ℝ) * T₁ := by
      have hid : 2 * (6144 * v ^ 2) * T₁ = 1811939328 * (v * Λ ^ 4) := by
        dsimp [T₁]; field_simp [hv_pos.ne']; ring
      have hmul : 2 * (6144 * v ^ 2) * T₁ ≤ 2 * (m : ℝ) * T₁ :=
        mul_le_mul_of_nonneg_right (by linarith only [hm_ge_real]) (by positivity)
      linarith only [hid, hmul, h1_vΛ4]
    exact_mod_cast h2mT_ge.trans hJ₁_ge_real
  have hJ₁_lt_real : (J₁ : ℝ) < 2 * (m : ℝ) * T₁ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_gt : 2 * J₁ < m := by
    have hmT_100 : 2 * (m : ℝ) * T₁ ≤ 2 * (m : ℝ) * (1 / 100) :=
      mul_le_mul_of_nonneg_left hT₁_le (by positivity)
    have hlt : 2 * (J₁ : ℝ) < (m : ℝ) := by
      linarith only [hJ₁_lt_real, hmT_100, hm_ge_real, hv2_ge1]
    exact_mod_cast hlt
  have ha_le_J₁ : a ≤ (J₁ : ℝ) / (2 * (m : ℝ)) :=
    ha_le_T₁.trans ((le_div_iff₀ (by positivity)).mpr (by linarith only [hJ₁_ge_real]))
  have hJ₁_bound : (J₁ : ℝ) ≤ 1812234241 * v * Λ ^ 4 := by
    have h2mT_le : 2 * (m : ℝ) * T₁ ≤ 1812234240 * v * Λ ^ 4 := by
      calc
        2 * (m : ℝ) * T₁ ≤ 2 * (6145 * v ^ 2) * T₁ :=
          mul_le_mul_of_nonneg_right (by linarith only [hm_le_real]) (by positivity)
        _ = 1812234240 * v * Λ ^ 4 := by dsimp [T₁]; field_simp [hv_pos.ne']; ring
    have hmul_eq : 1812234240 * v * Λ ^ 4 + v * Λ ^ 4 = 1812234241 * v * Λ ^ 4 := by ring
    linarith only [hJ₁_lt_real, h2mT_le, h1_vΛ4, hmul_eq]
  have hn1_exp : (n : ℝ) + 1 ≤ Real.exp (6 * Λ) := by
    have hn1_le_v6 : (n : ℝ) + 1 ≤ v ^ 6 := by
      rw [hn_eq_v5]
      have hv5_ge1 : (1 : ℝ) ≤ v ^ 5 := one_le_pow₀ (by linarith only [hv_ge])
      have h1 : v ^ 5 + 1 ≤ 2 * v ^ 5 := by linarith only [hv5_ge1]
      have h2 : 2 * v ^ 5 ≤ v * v ^ 5 :=
        mul_le_mul_of_nonneg_right (by linarith only [hv_ge]) (by positivity)
      linarith only [h1, h2, show v * v ^ 5 = v ^ 6 by ring]
    exact hn1_le_v6.trans_eq (by
      dsimp [Λ]
      rw [show (6 : ℝ) * Real.log v = (6 : ℕ) * Real.log v by norm_num, Real.exp_nat_mul,
        Real.exp_log hv_pos])
  exact ⟨v, Λ, a, m, J₁, rfl, rfl, hv_ge, hΛ_ge, hn_eq_v5, hlogn_eq, ha_mem16, h4a_le_arc,
    hm_a, hm_le_v3, hm1, hlog_ainv_le, hlogm_le, ha_le_T₁, hJ₁_4, hm_gt, hJ₁_ge_real,
    ha_le_J₁, hJ₁_bound, hn1_exp⟩

private lemma exists_disk_point_of_large_params {Q : ℂ[X]} {n L d σ m J₁ : ℕ} {v Λ a : ℝ}
    (hdeg : Q.natDegree ≤ n) (hQ0 : Q.coeff 0 = 1) (hd : 1 ≤ d) (hd_lt : d < L)
    (hσ : σ = 0 ∨ σ = 1)
    (hsparse : ∀ j : ℕ, 1 ≤ j → j < L → Q.coeff j = if j = d then -(σ : ℂ) else 0)
    (hcoeff : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1)
    (hL : v ≤ (L : ℝ)) (hd_le : (d : ℝ) ≤ v) (hlog_v : Real.log v = Λ)
    (hv_ge : (10 : ℝ) ^ 50 ≤ v) (hΛ_ge : 80 ≤ Λ) (hn_eq_v5 : (n : ℝ) = v ^ 5)
    (ha_mem16 : a ∈ Ioc 0 (1 / 16)) (hm_a : 384 / a ≤ (m : ℝ)) (hm_le_v3 : (m : ℝ) ≤ v ^ 3)
    (hm1 : 1 ≤ m) (hlog_ainv_le : Real.log (a⁻¹) ≤ 3 * Λ)
    (hlogm_le : 1 + Real.log (m : ℝ) ≤ 4 * Λ) (ha_le_T₁ : a ≤ 147456 * Λ ^ 4 / v)
    (hJ₁_4 : 4 ≤ J₁) (hm_gt : 2 * J₁ < m)
    (hJ₁_ge_real : 2 * (m : ℝ) * (147456 * Λ ^ 4 / v) ≤ (J₁ : ℝ))
    (ha_le_J₁ : a ≤ (J₁ : ℝ) / (2 * (m : ℝ)))
    (hJ₁_bound : (J₁ : ℝ) ≤ 1812234241 * v * Λ ^ 4)
    (hn1_exp : (n : ℝ) + 1 ≤ Real.exp (6 * Λ)) :
    ∃ w₀ : ℂ, ‖w₀ - ((1 - a : ℝ) : ℂ)‖ ≤ a / 4 ∧
      (1 : ℝ) ≤ ‖Q.eval w₀‖ * Real.exp (34000000000 * v * Λ ^ 5) := by
  have ha_pos : 0 < a := ha_mem16.1
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  obtain ⟨δ₀, hδ₀, h1_le_prod⟩ := cyclotomic_pullback_one_le_prod hQ0 a hm1
  let w : ℕ → ℂ := fun k ↦
    (chasePeakingPoly a).eval
      (Complex.exp (((2 * Real.pi * (δ₀ + (k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I))
  let S_far : Finset ℕ := Finset.Icc J₁ (m - J₁)
  let S_near : Finset ℕ := ((Finset.range m).erase 0) \ S_far
  have hfar_sub : S_far ⊆ (Finset.range m).erase 0 := fun k hk ↦ by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hprod_part :
      ∏ k ∈ Finset.range m, ‖Q.eval (w k)‖ =
        ‖Q.eval (w 0)‖ * (∏ k ∈ S_near, ‖Q.eval (w k)‖) * (∏ k ∈ S_far, ‖Q.eval (w k)‖) := by
    rw [← Finset.mul_prod_erase (Finset.range m) _ h0_mem,
      ← Finset.prod_sdiff hfar_sub, mul_assoc]
  have hnear_prod_le : ∏ k ∈ S_near, ‖Q.eval (w k)‖ ≤ Real.exp (22000000000 * v * Λ ^ 5) := by
    have hnear_card : S_near.card ≤ 2 * J₁ := by
      have hsub : S_near ⊆ Finset.Ico 1 J₁ ∪ Finset.Ico (m - J₁ + 1) m := fun k hk ↦ by
        simp only [S_near, S_far, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_range,
          Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico] at hk ⊢; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (by rw [Nat.card_Ico, Nat.card_Ico]; omega))
    calc
      ∏ k ∈ S_near, ‖Q.eval (w k)‖
        ≤ ∏ _k ∈ S_near, Real.exp (6 * Λ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
          have hwk1 : ‖w k‖ ≤ 1 :=
            (norm_eval_chasePeakingPoly_le ⟨ha_pos, ha_mem16.2.trans (by norm_num)⟩
              (by rw [Complex.norm_exp_ofReal_mul_I])).trans (by linarith only [ha_pos])
          exact (norm_eval_le_natDegree_add_one hdeg hcoeff hwk1).trans hn1_exp
      _ = Real.exp (6 * Λ) ^ S_near.card := Finset.prod_const _
      _ ≤ Real.exp (6 * Λ) ^ (2 * J₁) :=
          pow_le_pow_right₀ (Real.one_le_exp (by linarith only [hΛ_ge])) hnear_card
      _ = Real.exp ((2 * J₁ : ℕ) * (6 * Λ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (22000000000 * v * Λ ^ 5) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hmul := mul_le_mul_of_nonneg_right hJ₁_bound (by linarith only [hΛ_ge] : 0 ≤ 12 * Λ)
          have hnn : 0 ≤ v * Λ ^ 5 := mul_nonneg hv_pos.le (pow_nonneg (by linarith only [hΛ_ge]) 5)
          have heq1 : 2 * (J₁ : ℝ) * (6 * Λ) = (J₁ : ℝ) * (12 * Λ) := by ring
          have heq2 : 1812234241 * v * Λ ^ 4 * (12 * Λ) = 21746810892 * (v * Λ ^ 5) := by ring
          have heq3 : 22000000000 * v * Λ ^ 5 = 22000000000 * (v * Λ ^ 5) := by ring
          linarith only [hmul, hnn, heq1, heq2, heq3]
  have hlog_nn : 0 ≤ Real.log (a⁻¹) := by
    refine Real.log_nonneg ?_
    have : (16 : ℝ) ≤ a⁻¹ :=
      (le_inv_comm₀ (by positivity) ha_pos).mpr (by simpa only [one_div] using ha_mem16.2)
    linarith only [this]
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hfar_prod_le : ∏ k ∈ S_far, ‖Q.eval (w k)‖ ≤ Real.exp (12000000000 * v * Λ ^ 5) := by
    have hstep1 :
        ∏ k ∈ S_far, ‖Q.eval (w k)‖ ≤
          (∏ _k ∈ S_far, Real.exp (1 / (m : ℝ))) *
            ∏ k ∈ S_far, ‖1 - (σ : ℂ) * w k ^ d‖ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦
        far_factor_norm_eval_le hdeg hQ0 hd hd_lt hσ hsparse hcoeff ha_mem16 hm_pos hJ₁_4
          hm_gt hk hδ₀ hv_ge hΛ_ge hn_eq_v5 hL hlog_v hm_le_v3 hlog_ainv_le ha_le_T₁ hJ₁_ge_real
    have hexp_m : ∏ _k ∈ S_far, Real.exp (1 / (m : ℝ)) ≤ Real.exp 1 := by
      have hcard_le : S_far.card ≤ m :=
        (Finset.card_le_card (hfar_sub.trans (Finset.erase_subset 0 _))).trans
          (by rw [Finset.card_range])
      calc
        ∏ _k ∈ S_far, Real.exp (1 / (m : ℝ))
          = Real.exp (1 / (m : ℝ)) ^ S_far.card := Finset.prod_const _
        _ ≤ Real.exp (1 / (m : ℝ)) ^ m :=
            pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hcard_le
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hm_pos.ne']
    have hcyc_le :
        ∏ k ∈ S_far, ‖1 - (σ : ℂ) * w k ^ d‖ ≤
          Real.exp (2 * (J₁ : ℝ) * Real.log (a⁻¹) +
            3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 * (1 + Real.log (m : ℝ))) := by
      rcases hσ with rfl | rfl
      · simp only [Nat.cast_zero, zero_mul, sub_zero, norm_one, Finset.prod_const_one]
        exact Real.one_le_exp (by positivity)
      · simp only [Nat.cast_one, one_mul]
        exact prod_norm_one_sub_chasePeakingPoly_pow_le ha_mem16 hd hJ₁_4 hm_gt hδ₀ ha_le_J₁
    have hexp_sum_le :
        1 + (2 * (J₁ : ℝ) * Real.log (a⁻¹) +
            3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 * (1 + Real.log (m : ℝ))) ≤
          12000000000 * v * Λ ^ 5 := by
      have h2J₁ : 2 * (J₁ : ℝ) ≤ 3624468482 * v * Λ ^ 4 := by linarith only [hJ₁_bound]
      have hterm1 : 2 * (J₁ : ℝ) * Real.log (a⁻¹) ≤ 10873405446 * v * Λ ^ 5 :=
        (mul_le_mul h2J₁ hlog_ainv_le hlog_nn
          (mul_nonneg (by positivity) (pow_nonneg (by linarith only [hΛ_ge]) 4))).trans_eq
          (by ring)
      have hterm2 :
          3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 * (1 + Real.log (m : ℝ)) ≤
            113246208 * v * Λ ^ 5 := by
        have hsq : Real.log (a⁻¹) ^ 2 ≤ 9 * Λ ^ 2 :=
          (pow_le_pow_left₀ hlog_nn hlog_ainv_le 2).trans_eq (by ring)
        have h1m_nn : 0 ≤ 1 + Real.log (m : ℝ) := add_nonneg zero_le_one hlogm_nn
        have hprod1 : 3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 ≤ 3145728 * v * (9 * Λ ^ 2) :=
          mul_le_mul (by linarith only [hd_le]) hsq (sq_nonneg _) (by positivity)
        have hprod2 := (mul_le_mul hprod1 hlogm_le h1m_nn (by positivity)).trans_eq
          (show 3145728 * v * (9 * Λ ^ 2) * (4 * Λ) = 113246208 * v * Λ ^ 3 by ring)
        have hΛ35 : Λ ^ 3 ≤ Λ ^ 5 :=
          (le_mul_of_one_le_right (pow_nonneg (by linarith only [hΛ_ge]) 3)
            (one_le_pow₀ (by linarith only [hΛ_ge]) : (1 : ℝ) ≤ Λ ^ 2)).trans_eq (by ring)
        exact hprod2.trans (mul_le_mul_of_nonneg_left hΛ35 (by positivity))
      have hΛ5_ge1 : (1 : ℝ) ≤ Λ ^ 5 := one_le_pow₀ (by linarith only [hΛ_ge])
      have h1_le : (1 : ℝ) ≤ v * Λ ^ 5 :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hv_ge]) hΛ5_ge1
      have heq_sum :
          10873405446 * v * Λ ^ 5 + 113246208 * v * Λ ^ 5 = 10986651654 * (v * Λ ^ 5) := by ring
      have heq_rhs : 12000000000 * v * Λ ^ 5 = 12000000000 * (v * Λ ^ 5) := by ring
      linarith only [hterm1, hterm2, h1_le, heq_sum, heq_rhs]
    calc
      ∏ k ∈ S_far, ‖Q.eval (w k)‖
        ≤ Real.exp 1 * Real.exp (2 * (J₁ : ℝ) * Real.log (a⁻¹) +
            3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 * (1 + Real.log (m : ℝ))) :=
          hstep1.trans (mul_le_mul hexp_m hcyc_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (Real.exp_pos 1).le)
      _ = Real.exp (1 + (2 * (J₁ : ℝ) * Real.log (a⁻¹) +
            3145728 * (d : ℝ) * Real.log (a⁻¹) ^ 2 * (1 + Real.log (m : ℝ)))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (12000000000 * v * Λ ^ 5) := Real.exp_le_exp.mpr hexp_sum_le
  have h1_le_w0_mul : (1 : ℝ) ≤ ‖Q.eval (w 0)‖ * Real.exp (34000000000 * v * Λ ^ 5) := by
    have hmul_nf :
        (∏ k ∈ S_near, ‖Q.eval (w k)‖) * (∏ k ∈ S_far, ‖Q.eval (w k)‖) ≤
          Real.exp (34000000000 * v * Λ ^ 5) :=
      (mul_le_mul hnear_prod_le hfar_prod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
    rw [hprod_part, mul_assoc] at h1_le_prod
    exact h1_le_prod.trans (mul_le_mul_of_nonneg_left hmul_nf (norm_nonneg _))
  have hw0_near : ‖w 0 - ((1 - a : ℝ) : ℂ)‖ ≤ a / 4 := by
    have hlip := norm_eval_chasePeakingPoly_exp_sub_one_sub_le
      ⟨ha_pos, ha_mem16.2.trans (by norm_num)⟩ δ₀
    have h0_eq : w 0 = (chasePeakingPoly a).eval
        (Complex.exp (((2 * Real.pi * δ₀ : ℝ) : ℂ) * Complex.I)) := by
      dsimp [w]; simp
    have h192 : 192 * |δ₀| ≤ a / 4 := by
      have hδ_le : |δ₀| ≤ a / 768 := by
        calc
          |δ₀| ≤ 1 / (2 * (m : ℝ)) := hδ₀
          _ ≤ 1 / (2 * (384 / a)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith only [hm_a])
          _ = a / 768 := by field_simp [ha_pos.ne']; ring
      linarith only [hδ_le]
    rw [h0_eq]
    exact hlip.trans h192
  exact ⟨w 0, hw0_near, h1_le_w0_mul⟩

private lemma exists_sparse_arc_lower_bound_large {n L d σ : ℕ}
    (hu_ge : (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (1 / 25 : ℝ))
    (hL : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (L : ℝ)) (hd : 1 ≤ d) (hd_lt : d < L)
    (hd_le : (d : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ)) (hσ : σ = 0 ∨ σ = 1)
    {Q : ℂ[X]} (hdeg : Q.natDegree ≤ n) (hQ0 : Q.coeff 0 = 1)
    (hsparse : ∀ j : ℕ, 1 ≤ j → j < L → Q.coeff j = if j = d then -(σ : ℂ) else 0)
    (hcoeff : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) :
    ∃ θ : ℝ, |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
      Real.exp (-300000000000 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
        ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  obtain ⟨v, Λ, a, m, J₁, hv_eq, hlog_v, hv_ge, hΛ_ge, hn_eq_v5, hlogn_eq, ha_mem16,
    h4a_le_arc, hm_a, hm_le_v3, hm1, hlog_ainv_le, hlogm_le, ha_le_T₁, hJ₁_4, hm_gt,
    hJ₁_ge_real, ha_le_J₁, hJ₁_bound, hn1_exp⟩ := large_regime_params hu_ge
  rw [← hv_eq] at hL hd_le ⊢
  obtain ⟨w₀, hw0_near, h1_le_w0_mul⟩ :=
    exists_disk_point_of_large_params hdeg hQ0 hd hd_lt hσ hsparse hcoeff hL hd_le hlog_v
      hv_ge hΛ_ge hn_eq_v5 ha_mem16 hm_a hm_le_v3 hm1 hlog_ainv_le hlogm_le ha_le_T₁
      hJ₁_4 hm_gt hJ₁_ge_real ha_le_J₁ hJ₁_bound hn1_exp
  obtain ⟨θ, hθ_abs, hmoeb⟩ :=
    exists_arc_eval_lower_bound_of_disk_near_one hdeg hcoeff
      ⟨ha_mem16.1, ha_mem16.2.trans (by norm_num)⟩ h4a_le_arc hw0_near
  refine ⟨θ, hθ_abs, ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have h1_le_pow6 : (1 : ℝ) ≤ ‖Q.eval w₀‖ ^ 6 * Real.exp (204000000000 * v * Λ ^ 5) := by
    have hp := pow_le_pow_left₀ zero_le_one h1_le_w0_mul 6
    rw [one_pow, mul_pow, ← Real.exp_nat_mul] at hp
    exact hp.trans_eq (by congr 2; push_cast; ring)
  have hn1_5 : ((n : ℝ) + 1) ^ 5 ≤ Real.exp (30 * Λ) :=
    (pow_le_pow_left₀ (by positivity) hn1_exp 5).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have h1_le_arc :
      (1 : ℝ) ≤ ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
        Real.exp (300000000000 * v * Real.log (n : ℝ) ^ 5) := by
    have hstep :
        ‖Q.eval w₀‖ ^ 6 * Real.exp (204000000000 * v * Λ ^ 5) ≤
          ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
            (Real.exp (30 * Λ) * Real.exp (204000000000 * v * Λ ^ 5)) := by
      have hm_step1 :=
        mul_le_mul_of_nonneg_right hmoeb (Real.exp_pos (204000000000 * v * Λ ^ 5)).le
      have hm2 :
          ((n : ℝ) + 1) ^ 5 * ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
              Real.exp (204000000000 * v * Λ ^ 5) ≤
            Real.exp (30 * Λ) * ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
              Real.exp (204000000000 * v * Λ ^ 5) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hn1_5 (norm_nonneg _)) (Real.exp_pos _).le
      exact hm_step1.trans (hm2.trans_eq (by ring))
    have hexp_le :
        Real.exp (30 * Λ) * Real.exp (204000000000 * v * Λ ^ 5) ≤
          Real.exp (300000000000 * v * Real.log (n : ℝ) ^ 5) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hΛ_le_logn : Λ ≤ Real.log (n : ℝ) := by linarith only [hlogn_eq, hΛ_ge]
      have hΛ5_le : Λ ^ 5 ≤ Real.log (n : ℝ) ^ 5 :=
        pow_le_pow_left₀ (by linarith only [hΛ_ge]) hΛ_le_logn 5
      have hvΛ5_le : v * Λ ^ 5 ≤ v * Real.log (n : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_left hΛ5_le hv_pos.le
      have hΛ4_ge1 : (1 : ℝ) ≤ Λ ^ 4 := one_le_pow₀ (by linarith only [hΛ_ge])
      have h30_vΛ4 : (30 : ℝ) ≤ v * Λ ^ 4 :=
        (by linarith only [hv_ge] : (30 : ℝ) ≤ v).trans
          (le_mul_of_one_le_right hv_pos.le hΛ4_ge1)
      have h30 : 30 * Λ ≤ v * Λ ^ 5 :=
        (mul_le_mul_of_nonneg_right h30_vΛ4 (by linarith only [hΛ_ge] : 0 ≤ Λ)).trans_eq
          (by ring)
      have hvlog_nn : 0 ≤ v * Real.log (n : ℝ) ^ 5 :=
        mul_nonneg hv_pos.le (pow_nonneg (by linarith only [hΛ_le_logn, hΛ_ge]) 5)
      have heq1 : 204000000000 * v * Λ ^ 5 = 204000000000 * (v * Λ ^ 5) := by ring
      have heq2 : 300000000000 * v * Real.log (n : ℝ) ^ 5 =
        300000000000 * (v * Real.log (n : ℝ) ^ 5) := by ring
      linarith only [h30, hvΛ5_le, hvlog_nn, heq1, heq2]
    exact h1_le_pow6.trans (hstep.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)))
  have hexp_pos : 0 < Real.exp (300000000000 * v * Real.log (n : ℝ) ^ 5) := Real.exp_pos _
  have hrew :
      -300000000000 * v * Real.log (n : ℝ) ^ 5 =
        -(300000000000 * v * Real.log (n : ℝ) ^ 5) := by ring
  rw [hrew, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexp_pos]
  exact h1_le_arc

/-! ### Small-`n` Bridge via Subinterval-to-Origin Bounds and Main Synthesis -/

private lemma exists_sparse_arc_lower_bound_small {n : ℕ} (hn : 2 ≤ n)
    (hu_lt : (n : ℝ) ^ (1 / 25 : ℝ) < (10 : ℝ) ^ 10)
    {Q : ℂ[X]} (hdeg : Q.natDegree ≤ n) (hQ0 : Q.coeff 0 = 1)
    (hcoeff : ∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) :
    ∃ θ : ℝ, |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
      Real.exp (-(10 : ℝ) ^ 55 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
        ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set u : ℝ := (n : ℝ) ^ (1 / 25 : ℝ)
  set v : ℝ := (n : ℝ) ^ (1 / 5 : ℝ)
  have hv_ge1 : (1 : ℝ) ≤ v := Real.one_le_rpow (by linarith) (by positivity)
  have hv_lt : v < (10 : ℝ) ^ 50 := by
    have hv_eq : v = u ^ 5 := by
      dsimp [v, u]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 25 : ℝ)) 5, ← Real.rpow_mul hn_pos.le,
        show (1 / 25 : ℝ) * ((5 : ℕ) : ℝ) = 1 / 5 by norm_num]
    rw [hv_eq]
    exact (pow_lt_pow_left₀ hu_lt (Real.rpow_nonneg hn_pos.le _) (by decide)).trans_eq
      (by norm_num)
  have hn25_eq : (n : ℝ) ^ (2 / 5 : ℝ) = v ^ 2 := by
    dsimp [v]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      show (1 / 5 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 5 by norm_num]
  have hn_neg25 : (n : ℝ) ^ (-(2 / 5 : ℝ)) = ((n : ℝ) ^ (2 / 5 : ℝ))⁻¹ :=
    Real.rpow_neg hn_pos.le _
  have hn25_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by rw [hn25_eq]; nlinarith
  let a₀ : ℝ := (1 / 8 : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ))
  have ha₀_pos : 0 < a₀ := mul_pos (by positivity) (Real.rpow_pos_of_pos hn_pos _)
  have ha₀_le : a₀ ≤ 1 / 8 := by
    dsimp [a₀]
    rw [hn_neg25]
    have hinv_le : ((n : ℝ) ^ (2 / 5 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn25_ge1
    linarith
  have ha₀_Ioc : a₀ ∈ Ioc 0 1 := ⟨ha₀_pos, ha₀_le.trans (by norm_num)⟩
  have hsub := Polynomial.norm_eval_zero_rpow_le_exp_mul_sSup_Icc hcoeff ha₀_Ioc
  have hQ_eval0 : ‖Q.eval 0‖ = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0, norm_one]
  rw [hQ_eval0, Real.one_rpow] at hsub
  have hcont_Icc : ContinuousOn (fun t : ℝ ↦ ‖Q.eval (t : ℂ)‖) (Icc (1 - a₀) 1) :=
    (continuous_norm.comp (Q.continuous.comp Complex.continuous_ofReal)).continuousOn
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, by linarith, le_rfl⟩ hcont_Icc
  have hsSup_le : sSup ((fun t : ℝ ↦ ‖Q.eval (t : ℂ)‖) '' Icc (1 - a₀) 1) ≤ ‖Q.eval (x₀ : ℂ)‖ := by
    refine csSup_le ⟨‖Q.eval (1 : ℂ)‖, ⟨1, ⟨by linarith, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hx₀_max ht
  have h1_le_x₀ : (1 : ℝ) ≤ Real.exp (16 * Real.log 16 / a₀) * ‖Q.eval (x₀ : ℂ)‖ :=
    hsub.trans (mul_le_mul_of_nonneg_left hsSup_le (Real.exp_pos _).le)
  have h16_div_a₀ : 16 * Real.log 16 / a₀ = 128 * Real.log 16 * v ^ 2 := by
    dsimp [a₀]
    rw [hn_neg25, hn25_eq]
    field_simp [(show v ≠ 0 by linarith)]
    ring
  rw [h16_div_a₀] at h1_le_x₀
  have hexists_arc :
      ∃ θ : ℝ, |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        (1 : ℝ) ≤ Real.exp (768 * Real.log 16 * v ^ 2) * ((n : ℝ) + 1) ^ 5 *
          ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    rcases eq_or_lt_of_le hx₀_mem.2 with rfl | hx₀_lt
    · refine ⟨0, by rw [abs_zero]; exact Real.rpow_nonneg hn_pos.le _, ?_⟩
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one] at h1_le_x₀ ⊢
      have hexp_le : Real.exp (128 * Real.log 16 * v ^ 2) ≤ Real.exp (768 * Real.log 16 * v ^ 2) :=
        Real.exp_le_exp.mpr (by
          have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
          nlinarith)
      have hn1_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := one_le_pow₀ (by linarith)
      calc
        (1 : ℝ) ≤ Real.exp (128 * Real.log 16 * v ^ 2) * ‖Q.eval 1‖ := h1_le_x₀
        _ ≤ (Real.exp (768 * Real.log 16 * v ^ 2) * ((n : ℝ) + 1) ^ 5) * ‖Q.eval 1‖ :=
            mul_le_mul_of_nonneg_right
              (hexp_le.trans (le_mul_of_one_le_right (Real.exp_pos _).le hn1_ge1))
              (norm_nonneg _)
    · let a' : ℝ := 1 - x₀
      have ha'_pos : 0 < a' := sub_pos.mpr hx₀_lt
      have ha'_le_a₀ : a' ≤ a₀ := by dsimp [a']; linarith [hx₀_mem.1]
      have ha'_Ioc : a' ∈ Ioc 0 (1 / 8) := ⟨ha'_pos, ha'_le_a₀.trans ha₀_le⟩
      have h4a'_le : 4 * a' ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
        have h4a₀ : 4 * a₀ = (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ)) := by dsimp [a₀]; ring
        have hnn : 0 ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) := Real.rpow_nonneg hn_pos.le _
        linarith
      have hw₀_eq : ‖(x₀ : ℂ) - ((1 - a' : ℝ) : ℂ)‖ ≤ a' / 4 := by
        have : (1 - a' : ℝ) = x₀ := by dsimp [a']; ring
        rw [this, sub_self, norm_zero]
        linarith
      obtain ⟨θ, hθ_abs, hmoeb⟩ :=
        exists_arc_eval_lower_bound_of_disk_near_one hdeg hcoeff ha'_Ioc h4a'_le hw₀_eq
      refine ⟨θ, hθ_abs, ?_⟩
      have hp6 := pow_le_pow_left₀ zero_le_one h1_le_x₀ 6
      rw [one_pow, mul_pow, ← Real.exp_nat_mul] at hp6
      have hp6' : (1 : ℝ) ≤ Real.exp (768 * Real.log 16 * v ^ 2) * ‖Q.eval (x₀ : ℂ)‖ ^ 6 :=
        hp6.trans_eq (by congr 2; push_cast; ring)
      exact hp6'.trans ((mul_le_mul_of_nonneg_left hmoeb (Real.exp_pos _).le).trans_eq (by ring))
  obtain ⟨θ, hθ_abs, h1_arc⟩ := hexists_arc
  refine ⟨θ, hθ_abs, ?_⟩
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos zero_lt_two; linarith
    exact h2.trans (Real.log_le_log zero_lt_two hn_ge2)
  have hlogn5_ge : (1 / 32 : ℝ) ≤ Real.log (n : ℝ) ^ 5 :=
    (by norm_num : (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ 5).trans_le
      (pow_le_pow_left₀ (by positivity) hlog2_ge 5)
  have hlog16_le : Real.log 16 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hn1_5_exp : ((n : ℝ) + 1) ^ 5 ≤ Real.exp (10 * Real.log (n : ℝ)) := by
    have hn1_sq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn1_10 : ((n : ℝ) + 1) ^ 5 ≤ (n : ℝ) ^ 10 :=
      (pow_le_pow_left₀ (by positivity) hn1_sq 5).trans_eq (by ring)
    have hn10_exp : (n : ℝ) ^ 10 = Real.exp (10 * Real.log (n : ℝ)) := by
      rw [show (10 : ℝ) * Real.log (n : ℝ) = (10 : ℕ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    exact hn1_10.trans_eq hn10_exp
  have hexp_prod_le :
      Real.exp (768 * Real.log 16 * v ^ 2) * ((n : ℝ) + 1) ^ 5 ≤
        Real.exp ((10 : ℝ) ^ 55 * v * Real.log (n : ℝ) ^ 5) := by
    calc
      Real.exp (768 * Real.log 16 * v ^ 2) * ((n : ℝ) + 1) ^ 5
        ≤ Real.exp (768 * Real.log 16 * v ^ 2) * Real.exp (10 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn1_5_exp (Real.exp_pos _).le
      _ = Real.exp (768 * Real.log 16 * v ^ 2 + 10 * Real.log (n : ℝ)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp ((10 : ℝ) ^ 55 * v * Real.log (n : ℝ) ^ 5) := by
          apply Real.exp_le_exp.mpr
          have hterm1 :
              768 * Real.log 16 * v ^ 2 ≤
                (98304 * (10 : ℝ) ^ 50) * v * Real.log (n : ℝ) ^ 5 := by
            have hv2 : v ^ 2 ≤ (10 : ℝ) ^ 50 * v := by nlinarith [hv_ge1, hv_lt]
            have h3072 : 768 * Real.log 16 ≤ 3072 := by linarith
            have h1 : 768 * Real.log 16 * v ^ 2 ≤ (3072 * (10 : ℝ) ^ 50) * v := by
              calc
                768 * Real.log 16 * v ^ 2 ≤ 3072 * ((10 : ℝ) ^ 50 * v) :=
                  mul_le_mul h3072 hv2 (sq_nonneg v) (by positivity)
                _ = (3072 * (10 : ℝ) ^ 50) * v := by ring
            have h32 : (1 : ℝ) ≤ 32 * Real.log (n : ℝ) ^ 5 := by linarith
            have h2 := mul_le_mul_of_nonneg_left h32
              (by positivity : 0 ≤ (3072 * (10 : ℝ) ^ 50) * v)
            exact h1.trans ((by ring : (3072 * (10 : ℝ) ^ 50) * v =
              (3072 * (10 : ℝ) ^ 50) * v * 1).trans_le
              (h2.trans_eq (by ring)))
          have hterm2 : 10 * Real.log (n : ℝ) ≤ 160 * v * Real.log (n : ℝ) ^ 5 := by
            have hlog4_ge : (1 / 16 : ℝ) ≤ Real.log (n : ℝ) ^ 4 :=
              (by norm_num : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4).trans_le
                (pow_le_pow_left₀ (by positivity) hlog2_ge 4)
            have h16 : Real.log (n : ℝ) ≤ 16 * Real.log (n : ℝ) ^ 5 := by
              have : (1 : ℝ) ≤ 16 * Real.log (n : ℝ) ^ 4 := by linarith
              have hmul := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ Real.log (n : ℝ))
              linarith [show Real.log (n : ℝ) * (16 * Real.log (n : ℝ) ^ 4) =
                16 * Real.log (n : ℝ) ^ 5 by ring]
            have h160 : 10 * Real.log (n : ℝ) ≤ 160 * Real.log (n : ℝ) ^ 5 := by linarith
            have hv_mul : 160 * Real.log (n : ℝ) ^ 5 ≤ 160 * v * Real.log (n : ℝ) ^ 5 :=
              (le_mul_of_one_le_left (by positivity) hv_ge1).trans_eq (by ring)
            exact h160.trans hv_mul
          have hsum_coeff : 98304 * (10 : ℝ) ^ 50 + 160 ≤ (10 : ℝ) ^ 55 := by norm_num
          have hvlog_nn : 0 ≤ v * Real.log (n : ℝ) ^ 5 :=
            mul_nonneg (by positivity) (by positivity)
          have hsum_mul := mul_le_mul_of_nonneg_right hsum_coeff hvlog_nn
          linarith [show (98304 * (10 : ℝ) ^ 50 + 160) * (v * Real.log (n : ℝ) ^ 5) =
            (98304 * (10 : ℝ) ^ 50) * v * Real.log (n : ℝ) ^ 5 +
              160 * v * Real.log (n : ℝ) ^ 5 by ring,
            show (10 : ℝ) ^ 55 * (v * Real.log (n : ℝ) ^ 5) =
              (10 : ℝ) ^ 55 * v * Real.log (n : ℝ) ^ 5 by ring]
  have h1_le_final :
      (1 : ℝ) ≤ ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
        Real.exp ((10 : ℝ) ^ 55 * v * Real.log (n : ℝ) ^ 5) :=
    h1_arc.trans ((mul_le_mul_of_nonneg_right hexp_prod_le (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hexp_pos : 0 < Real.exp ((10 : ℝ) ^ 55 * v * Real.log (n : ℝ) ^ 5) := Real.exp_pos _
  rw [show -(10 : ℝ) ^ 55 * v * Real.log (n : ℝ) ^ 5 =
      -((10 : ℝ) ^ 55 * v * Real.log (n : ℝ) ^ 5) by ring,
    Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexp_pos]
  exact h1_le_final

/-- Quantitative short-arc separation for sparse-prefix unit-constant polynomials:
there exists an absolute constant `C > 0` such that for every `n ≥ 2`, every `L : ℕ` with
`(n : ℝ) ^ (1 / 5 : ℝ) ≤ (L : ℝ)`, every `d : ℕ` with `1 ≤ d`, `d < L`, and
`(d : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ)`, every `σ : ℕ` with `σ = 0 ∨ σ = 1`, and every `Q : ℂ[X]`
satisfying `Q.natDegree ≤ n`, `Q.coeff 0 = 1`,
`∀ j, 1 ≤ j → j < L → Q.coeff j = if j = d then -(σ : ℂ) else 0`, and `∀ j, ‖Q.coeff j‖ ≤ 1`,
there exists `θ : ℝ` with `|θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ))` and
`Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
  ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖`. -/
theorem exists_sparse_lowDegree_arc_lower_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ ⦃n L d σ : ℕ⦄, 2 ≤ n →
      (n : ℝ) ^ (1 / 5 : ℝ) ≤ (L : ℝ) →
      1 ≤ d →
      d < L →
      (d : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) →
      (σ = 0 ∨ σ = 1) →
      ∀ Q : ℂ[X], Q.natDegree ≤ n →
      Q.coeff 0 = 1 →
      (∀ j : ℕ, 1 ≤ j → j < L → Q.coeff j = if j = d then -(σ : ℂ) else 0) →
      (∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) →
      ∃ θ : ℝ, |θ| ≤ (n : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        Real.exp (-C * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  refine ⟨(10 : ℝ) ^ 55, by positivity, ?_⟩
  intro n L d σ hn hL hd hd_lt hd_le hσ Q hdeg hQ0 hsparse hcoeff
  by_cases hu : (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (1 / 25 : ℝ)
  · obtain ⟨θ, hθ_abs, hθ_ge⟩ :=
      exists_sparse_arc_lower_bound_large hu hL hd hd_lt hd_le hσ hdeg hQ0 hsparse hcoeff
    refine ⟨θ, hθ_abs, ?_⟩
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hv_nn : 0 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hlog_nn : 0 ≤ Real.log (n : ℝ) ^ 5 :=
      pow_nonneg (Real.log_nonneg (by linarith)) 5
    have hC_le : (300000000000 : ℝ) ≤ (10 : ℝ) ^ 55 := by norm_num
    have hexp_mono :
        Real.exp (-(10 : ℝ) ^ 55 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) ≤
          Real.exp (-300000000000 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) ^ 5) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hv_nn hlog_nn])
    exact hexp_mono.trans hθ_ge
  · push Not at hu
    exact exists_sparse_arc_lower_bound_small hn hu hdeg hQ0 hcoeff

/-- Hypothesis sharpness for `PaperLib.Polynomial.exists_sparse_lowDegree_arc_lower_bound`:
when the unit constant-term hypothesis `Q.coeff 0 = 1` is omitted, `Q = 0` satisfies all degree,
sparse-prefix (`σ = 0`), and unit-coefficient bounds for `n = 2`, `L = 2`, `d = 1`, yet vanishes
identically on the unit circle. -/
theorem not_exists_sparse_arc_lower_bound_without_coeff_zero :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ Q : ℂ[X], Q.natDegree ≤ 2 →
      (∀ j : ℕ, 1 ≤ j → j < 2 → Q.coeff j = if j = 1 then -(0 : ℂ) else 0) →
      (∀ j : ℕ, ‖Q.coeff j‖ ≤ 1) →
      ∃ θ : ℝ, |θ| ≤ (2 : ℝ) ^ (-(2 / 5 : ℝ)) ∧
        Real.exp (-C * (2 : ℝ) ^ (1 / 5 : ℝ) * Real.log (2 : ℝ) ^ 5) ≤
          ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  rintro ⟨C, _, hC⟩
  obtain ⟨θ, _, hle⟩ := hC 0 (by simp) (by intro j _ _; simp) (by intro j; simp)
  simp only [Polynomial.eval_zero, norm_zero] at hle
  linarith [Real.exp_pos (-C * (2 : ℝ) ^ (1 / 5 : ℝ) * Real.log (2 : ℝ) ^ 5)]

end PaperLib.Polynomial
