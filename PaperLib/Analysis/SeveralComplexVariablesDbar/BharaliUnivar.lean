module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliAverage

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Univariate Mixed Homogeneous Polynomials for Bharali–Stensønes Bumping

Studies single-variable `d`-homogeneous pluriharmonic-free mixed polynomials
`univarMixedEval d c ζ = (∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)).re`
with conjugate-symmetric coefficients `c (d - j) = conj (c j)`. Using discrete averages of the
polar Laplacian `F''(θ) + d² F(θ)` at `2 * d`-th roots of unity (avoiding continuous integrals),
we prove:
- `univarMixedEval_even_diag_pos`: any nonzero subharmonic `univarMixedEval d c` has even degree
  `d = 2 * l` (`1 ≤ l`) and strictly positive diagonal coefficient `(c l).re > 0`.
- `univarMixedEval_no_harmonic_line`: any `univarMixedEval (2 * l) c` with `(c l).re > 0` has NO
  harmonic complex lines on `ℂ¹` (so `NoellPerturb` applies directly to it in 1D!).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Topology

namespace Complex

section UnivarMixed

/-- A single-variable mixed homogeneous polynomial evaluation on `ℂ` of degree `d`. -/
noncomputable def univarMixedEval (d : ℕ) (c : ℕ → ℂ) (ζ : ℂ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)).re

theorem univarMixedEval_def (d : ℕ) (c : ℕ → ℂ) (ζ : ℂ) :
    univarMixedEval d c ζ = (∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)).re := rfl

/-- If `c` is conjugate-symmetric (`c (d - j) = conj (c j)`), the mixed sum is real. -/
theorem univarMixedEval_sum_eq_real {d : ℕ} {c : ℕ → ℂ}
    (hc_sym : ∀ j ∈ Finset.Ico 1 d, c (d - j) = conj (c j)) (ζ : ℂ) :
    (∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)) =
      ((univarMixedEval d c ζ : ℝ) : ℂ) := by
  have hconj : conj (∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)) =
      ∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j) := by
    rw [map_sum]
    have hbij : Finset.sum (Finset.Ico 1 d) (fun j ↦ conj (c j * ζ ^ j * conj ζ ^ (d - j))) =
        Finset.sum (Finset.Ico 1 d) (fun j ↦ c (d - j) * ζ ^ (d - j) * conj ζ ^ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [map_mul, map_pow, starRingEnd_self_apply, hc_sym j hj]
      ring
    rw [hbij]
    refine Finset.sum_nbij (fun j ↦ d - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj ⊢; omega
    · rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂; dsimp only at heq; omega
    · refine ⟨d - j, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_Ico] at hj ⊢; omega
      · rw [Finset.mem_coe, Finset.mem_Ico] at hj; dsimp only; omega
    · have hjle : j ≤ d := (Finset.mem_Ico.mp hj).2.le
      rw [Nat.sub_sub_self hjle]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Smoothness of `univarMixedEval d c`. -/
theorem contDiff_univarMixedEval (d : ℕ) (c : ℕ → ℂ) :
    ContDiff ℝ ∞ (univarMixedEval d c) := by
  have heq : univarMixedEval d c =
      fun ζ ↦ (∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j)).re := rfl
  rw [heq]
  exact Complex.reCLM.contDiff.comp (ContDiff.sum fun j _ ↦
    (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow j)).mul
      ((Complex.conjCLE.contDiff).pow (d - j)))

/-- Homogeneity of `univarMixedEval d c` under real scaling. -/
theorem univarMixedEval_real_smul (d : ℕ) (c : ℕ → ℂ) (t : ℝ) (ζ : ℂ) :
    univarMixedEval d c (t • ζ) = t ^ d * univarMixedEval d c ζ := by
  dsimp only [univarMixedEval]
  have hsm : ∑ j ∈ Finset.Ico 1 d, c j * (t • ζ) ^ j * conj (t • ζ) ^ (d - j) =
      ((t ^ d : ℝ) : ℂ) * ∑ j ∈ Finset.Ico 1 d, c j * ζ ^ j * conj ζ ^ (d - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ d := (Finset.mem_Ico.mp hj).2.le
    rw [Complex.real_smul, map_mul, conj_ofReal, mul_pow, mul_pow]
    have htd : (t : ℂ) ^ j * (t : ℂ) ^ (d - j) = ((t ^ d : ℝ) : ℂ) := by
      rw [← pow_add, Nat.add_sub_of_le hjle, Complex.ofReal_pow]
    calc c j * ((t : ℂ) ^ j * ζ ^ j) * ((t : ℂ) ^ (d - j) * conj ζ ^ (d - j))
        = ((t : ℂ) ^ j * (t : ℂ) ^ (d - j)) * (c j * ζ ^ j * conj ζ ^ (d - j)) := by ring
      _ = _ := by rw [htd]
  rw [hsm, Complex.re_ofReal_mul]

/-- Exact radial-angular Laplacian formula for `F θ := univarMixedEval d c (exp (i θ))`:
`L θ := deriv (deriv F) θ + d^2 * F θ` equals the exponential sum with weights
`d^2 - (2 * j - d)^2 = 4 * j * (d - j) > 0`. -/
private lemma univarMixedEval_laplacian_eq {d : ℕ} {c : ℕ → ℂ}
    (hc_sym : ∀ j ∈ Finset.Ico 1 d, c (d - j) = conj (c j)) (θ : ℝ) :
    let F : ℝ → ℝ := fun t ↦ univarMixedEval d c (Complex.exp (↑t * I))
    (((deriv (deriv F) θ + (d : ℝ) ^ 2 * F θ : ℝ) : ℂ)) =
      ∑ j ∈ Finset.Ico 1 d,
        c j * ((d : ℂ) ^ 2 - ((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2) *
          Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ) * I) := by
  intro F
  have hF_c2 : ContDiff ℝ 2 F :=
    ((contDiff_univarMixedEval d c).of_le (by simp)).comp
      (((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ).comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hFc : ∀ t : ℝ, ((F t : ℝ) : ℂ) =
      ∑ j ∈ Finset.Ico 1 d,
        c j * Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * t : ℝ) : ℂ) * I) := fun t ↦ by
    rw [← univarMixedEval_sum_eq_real hc_sym (Complex.exp (↑t * I))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hconj : conj (Complex.exp (↑t * I)) = Complex.exp (-(↑t * I)) := by
      rw [← Complex.exp_conj]; simp
    rw [hconj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    have hjle : j ≤ d := (Finset.mem_Ico.mp hj).2.le
    push_cast [Nat.cast_sub hjle]; ring
  have hlin_deriv : ∀ (μ t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (((μ * s : ℝ) : ℂ) * I)) ((μ : ℂ) * I) t := fun μ t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ((μ * s : ℝ) : ℂ)) (μ : ℂ) t := by
      have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).const_mul μ)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_one, id_eq] using hd
    exact h1.mul_const I
  have hd_term : ∀ (j : ℕ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ c j *
          Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * s : ℝ) : ℂ) * I))
        (c j * (((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) * I) *
          Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * t : ℝ) : ℂ) * I)) t := fun j t ↦ by
    have := ((hlin_deriv (2 * (j : ℝ) - (d : ℝ)) t).cexp).const_mul (c j)
    convert this using 1; ring
  have hd1 : deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ)) = fun t ↦
      ∑ j ∈ Finset.Ico 1 d,
        c j * (((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) * I) *
          Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * t : ℝ) : ℂ) * I) := by
    ext t
    rw [show (fun s : ℝ ↦ ((F s : ℝ) : ℂ)) = fun s : ℝ ↦
        ∑ j ∈ Finset.Ico 1 d,
          c j * Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * s : ℝ) : ℂ) * I) from funext hFc]
    exact (HasDerivAt.fun_sum fun j _ ↦ hd_term j t).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ))) θ =
      ∑ j ∈ Finset.Ico 1 d,
        c j * (-((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2) *
          Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ) * I) := by
    rw [hd1]
    refine (HasDerivAt.fun_sum fun j _ ↦ ?_).deriv
    set μ : ℝ := 2 * (j : ℝ) - (d : ℝ)
    have := ((hlin_deriv μ θ).cexp).const_mul (c j * ((μ : ℂ) * I))
    convert this using 1; ring_nf; simp [I_sq]
  have hd_ofR : deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ)) = fun t ↦ ((deriv F t : ℝ) : ℂ) := by
    ext t
    have h1 : HasDerivAt F (deriv F t) t := (hF_c2.differentiable (by norm_num) t).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hd2_ofR : deriv (deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ))) θ =
      ((deriv (deriv F) θ : ℝ) : ℂ) := by
    rw [hd_ofR]
    have h1 : HasDerivAt (deriv F) (deriv (deriv F) θ) θ :=
      ((contDiff_deriv_of_two hF_c2).differentiable (by norm_num) θ).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ h1).deriv
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← hd2_ofR, hd2, hFc θ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma univarMixedEval_laplacian_zero_imp {d : ℕ} (hd : 1 ≤ d) {c : ℕ → ℂ}
    (hc_sym : ∀ j ∈ Finset.Ico 1 d, c (d - j) = conj (c j))
    (hL0 : ∀ θ : ℝ,
      let F : ℝ → ℝ := fun t ↦ univarMixedEval d c (Complex.exp (↑t * I))
      deriv (deriv F) θ + (d : ℝ) ^ 2 * F θ = 0) :
    ∀ j ∈ Finset.Ico 1 d, c j = 0 := by
  intro j₀ hj₀
  have hj₀_lo : 1 ≤ j₀ := (Finset.mem_Ico.mp hj₀).1
  have hj₀_hi : j₀ < d := (Finset.mem_Ico.mp hj₀).2
  let N : ℕ := 2 * d
  have hN_pos : 1 ≤ N := by omega
  let m : ℤ := 2 * (j₀ : ℤ) - (d : ℤ)
  have havg : ∑ n ∈ Finset.range N,
      (∑ j ∈ Finset.Ico 1 d,
        c j * ((d : ℂ) ^ 2 - ((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2) *
          Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) *
            ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I)) *
        Complex.exp (-(((m : ℝ) * ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hθ := univarMixedEval_laplacian_eq hc_sym ((n : ℝ) * (2 * Real.pi / (N : ℝ)))
    rw [← hθ, hL0 _, Complex.ofReal_zero, zero_mul]
  have hswap : ∑ j ∈ Finset.Ico 1 d,
      c j * ((d : ℂ) ^ 2 - ((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2) *
        (∑ n ∈ Finset.range N,
          Complex.exp (((((2 * (j : ℤ) - 2 * (j₀ : ℤ) : ℤ) : ℝ) *
            (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ n) = 0 := by
    rw [← havg]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    have hexp : Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) *
          ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) *
        Complex.exp (-(((m : ℝ) * ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) =
        Complex.exp ((n : ℂ) * (((((2 * (j : ℤ) - 2 * (j₀ : ℤ) : ℤ) : ℝ) *
          (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [m]; push_cast; ring
    rw [← hexp]; ring
  have hgeom : ∀ j ∈ Finset.Ico 1 d,
      (∑ n ∈ Finset.range N,
        Complex.exp (((((2 * (j : ℤ) - 2 * (j₀ : ℤ) : ℤ) : ℝ) *
          (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ n) = if j = j₀ then (N : ℂ) else 0 := by
    intro j hj
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hj2 := (Finset.mem_Ico.mp hj).2
    have habs : |(2 * (j : ℤ) - 2 * (j₀ : ℤ) : ℤ)| < (N : ℤ) := by
      rw [abs_lt]; dsimp only [N]; constructor <;> omega
    rw [geom_sum_exp_root hN_pos (2 * (j : ℤ) - 2 * (j₀ : ℤ)) habs]
    have hiff : (2 * (j : ℤ) - 2 * (j₀ : ℤ) : ℤ) = 0 ↔ j = j₀ := by omega
    by_cases hjj : j = j₀
    · simp [hjj]
    · simp [show ¬ ((2 * (j : ℤ) - 2 * (j₀ : ℤ) : ℤ) = 0) from fun h ↦ hjj (hiff.mp h), hjj]
  rw [Finset.sum_eq_single j₀] at hswap
  · simp only [hgeom j₀ hj₀, ite_true] at hswap
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : (d : ℂ) ^ 2 - ((2 * (j₀ : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2 ≠ 0 := by
      have hreal : (d : ℝ) ^ 2 - (2 * (j₀ : ℝ) - (d : ℝ)) ^ 2 > 0 := by
        have : (d : ℝ) ^ 2 - (2 * (j₀ : ℝ) - (d : ℝ)) ^ 2 =
            4 * (j₀ : ℝ) * ((d : ℝ) - (j₀ : ℝ)) := by ring
        have h1 : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
        have h2 : (0 : ℝ) < (d : ℝ) - (j₀ : ℝ) := by
          have : (j₀ : ℝ) < (d : ℝ) := by exact_mod_cast hj₀_hi
          linarith
        nlinarith
      intro h0
      have heq : (d : ℂ) ^ 2 - ((2 * (j₀ : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2 =
          (((d : ℝ) ^ 2 - (2 * (j₀ : ℝ) - (d : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq] at h0
      have := Complex.ofReal_eq_zero.mp h0
      linarith
    have h1 := (mul_eq_zero.mp hswap).resolve_right hN_ne
    exact (mul_eq_zero.mp h1).resolve_right hfac_ne
  · intro j hj hjj; simp only [hgeom j hj, hjj, ite_false, mul_zero]
  · intro hnot; exact absurd hj₀ hnot

private lemma univarMixedEval_laplacian_sum {d : ℕ} (hd : 1 ≤ d) {c : ℕ → ℂ}
    (hc_sym : ∀ j ∈ Finset.Ico 1 d, c (d - j) = conj (c j)) (θ₀ : ℝ) :
    let F : ℝ → ℝ := fun t ↦ univarMixedEval d c (Complex.exp (↑t * I))
    ∑ s ∈ Finset.range (2 * d),
      (deriv (deriv F) (θ₀ + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ))) +
        (d : ℝ) ^ 2 * F (θ₀ + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ)))) =
      if 2 ∣ d then (2 * d : ℝ) * (d : ℝ) ^ 2 * (c (d / 2)).re else 0 := by
  intro F
  have hC : ((∑ s ∈ Finset.range (2 * d),
      (deriv (deriv F) (θ₀ + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ))) +
        (d : ℝ) ^ 2 * F (θ₀ + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ)))) : ℝ) : ℂ) =
      if 2 ∣ d then (2 * d : ℂ) * (d : ℂ) ^ 2 * c (d / 2) else 0 := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ s ∈ Finset.range (2 * d),
        ((deriv (deriv F) (θ₀ + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ))) +
          (d : ℝ) ^ 2 * F (θ₀ + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ))) : ℝ) : ℂ) =
        ∑ j ∈ Finset.Ico 1 d,
          c j * ((d : ℂ) ^ 2 - ((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2) *
            Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * θ₀ : ℝ) : ℂ) * I) *
            Complex.exp (((((2 * (j : ℤ) - (d : ℤ) : ℤ) : ℝ) *
              (2 * Real.pi / ((2 * d : ℕ) : ℝ)) : ℝ) : ℂ) * I) ^ s := by
      intro s _
      rw [univarMixedEval_laplacian_eq hc_sym]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      rw [mul_assoc (c j * ((d : ℂ) ^ 2 - ((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2)),
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Ico 1 d,
        ∑ s ∈ Finset.range (2 * d),
          c j * ((d : ℂ) ^ 2 - ((2 * (j : ℝ) - (d : ℝ) : ℝ) : ℂ) ^ 2) *
            Complex.exp ((((2 * (j : ℝ) - (d : ℝ)) * θ₀ : ℝ) : ℂ) * I) *
            Complex.exp (((((2 * (j : ℤ) - (d : ℤ) : ℤ) : ℝ) *
              (2 * Real.pi / ((2 * d : ℕ) : ℝ)) : ℝ) : ℂ) * I) ^ s =
        if 2 * j = d then (2 * d : ℂ) * (d : ℂ) ^ 2 * c j else 0 := by
      intro j hj
      rw [← Finset.mul_sum]
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hj2 := (Finset.mem_Ico.mp hj).2
      have habs : |(2 * (j : ℤ) - (d : ℤ) : ℤ)| < ((2 * d : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [geom_sum_exp_root (N := 2 * d) (by omega) (2 * (j : ℤ) - (d : ℤ)) habs]
      by_cases h2j : 2 * j = d
      · have h0 : (2 * (j : ℤ) - (d : ℤ) : ℤ) = 0 := by omega
        have h0r : (2 * (j : ℝ) - (d : ℝ)) = 0 := by exact_mod_cast h0
        simp [h0, h2j, h0r]; ring
      · have hne : (2 * (j : ℤ) - (d : ℤ) : ℤ) ≠ 0 := by omega
        simp [hne, h2j]
    rw [Finset.sum_congr rfl hinner]
    by_cases hdiv : 2 ∣ d
    · obtain ⟨l, hl⟩ := hdiv
      have hdiv_true : 2 ∣ d := ⟨l, hl⟩
      simp only [hdiv_true, ite_true]
      by_cases hl0 : l = 0
      · omega
      · have hl_mem : l ∈ Finset.Ico 1 d := by rw [Finset.mem_Ico]; omega
        rw [Finset.sum_eq_single l]
        · simp [hl]
        · intro j _ hjl
          have hne : 2 * j ≠ d := by omega
          simp [hne]
        · intro hnot; exact absurd hl_mem hnot
    · simp only [hdiv, ite_false]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : 2 * j ≠ d := fun heq ↦ hdiv ⟨j, heq.symm⟩
      simp [hne]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  rw [hre]
  by_cases hdiv : 2 ∣ d
  · simp only [hdiv, ite_true]
    have heq : (2 * (d : ℂ)) * (d : ℂ) ^ 2 * c (d / 2) =
        (((2 * (d : ℝ)) * (d : ℝ) ^ 2 : ℝ) : ℂ) * c (d / 2) := by push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
  · simp [hdiv]

/-- Polar Laplacian nonnegativity for a subharmonic homogeneous `univarMixedEval d c`. -/
private lemma univarMixedEval_laplacian_nonneg {d : ℕ} {c : ℕ → ℂ}
    (hh_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (univarMixedEval d c ζ : EReal)) univ) (θ : ℝ) :
    let F : ℝ → ℝ := fun t ↦ univarMixedEval d c (Complex.exp (↑t * I))
    0 ≤ deriv (deriv F) θ + (d : ℝ) ^ 2 * F θ := by
  intro F
  let h := univarMixedEval d c
  have hh_c2 : ContDiff ℝ 2 h := (contDiff_univarMixedEval d c).of_le (by simp)
  let g : ℂ → ℝ := fun z ↦ h (Complex.exp z)
  have hg_eq : ∀ z : ℂ, g z = Real.exp ((d : ℝ) * z.re) * F z.im := fun z ↦ by
    dsimp only [g, F, h]
    have hexp : Complex.exp z = ((Real.exp z.re : ℝ) : ℂ) * Complex.exp (↑z.im * I) := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [Complex.exp_add, Complex.ofReal_exp]
    rw [hexp, ← Complex.real_smul, univarMixedEval_real_smul, ← Real.exp_nat_mul]
  have hg_c2 : ContDiff ℝ 2 g :=
    hh_c2.comp ((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ)
  have hg_nn : 0 ≤ (TauCeti.leviForm g (↑θ * I) 1 1).re := by
    have hcomp : g = h ∘ Complex.exp := rfl
    rw [hcomp, TauCeti.leviForm_comp_apply (g := Complex.exp) hh_c2.contDiffAt
      Complex.contDiff_exp.contDiffAt]
    exact (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hh_c2.contDiffOn).1
      hh_psh _ (mem_univ _) _
  have hgx : (fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I)) = fun x : ℝ ↦ Real.exp ((d : ℝ) * x) * F θ := by
    ext x; rw [hg_eq]; simp
  have hgy : (fun y : ℝ ↦ g (↑(θ + y) * I)) = fun y : ℝ ↦ F (θ + y) := by
    ext y; rw [hg_eq]; simp
  have hdx2 : iteratedDeriv 2 (fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I)) 0 = (d : ℝ) ^ 2 * F θ := by
    rw [hgx]
    have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp ((d : ℝ) * t) * F θ)
        ((d : ℝ) * Real.exp ((d : ℝ) * x) * F θ) x := fun x ↦ by
      have hd := ((hasDerivAt_id' x).const_mul (d : ℝ)).exp.mul_const (F θ)
      convert hd using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (d : ℝ) * Real.exp ((d : ℝ) * t) * F θ)
        ((d : ℝ) ^ 2 * Real.exp ((d : ℝ) * 0) * F θ) 0 := by
      have hd := ((((hasDerivAt_id' (0 : ℝ)).const_mul (d : ℝ)).exp).const_mul (d : ℝ)).mul_const
        (F θ)
      convert hd using 1; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t : ℝ ↦ Real.exp ((d : ℝ) * t) * F θ) =
        fun t ↦ (d : ℝ) * Real.exp ((d : ℝ) * t) * F θ from funext fun x ↦ (h1 x).deriv,
      h2.deriv]
    simp
  have hdy2 : iteratedDeriv 2 (fun y : ℝ ↦ g (↑(θ + y) * I)) 0 = deriv (deriv F) θ := by
    rw [hgy, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun y : ℝ ↦ F (θ + y)) = fun y ↦ deriv F (θ + y) := by
      ext y; simpa [add_comm] using deriv_comp_const_add F θ y
    rw [h1]; simpa [add_comm] using deriv_comp_const_add (deriv F) θ 0
  have h4 : 4 * (TauCeti.leviForm g (↑θ * I) 1 1).re =
      iteratedDeriv 2 (fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I)) 0 +
        iteratedDeriv 2 (fun y : ℝ ↦ g (↑(θ + y) * I)) 0 := by
    have hre := TauCeti.re_leviForm_apply g (↑θ * I) 1 1
    have hx_eq : (fun t : ℝ ↦ g (↑θ * I + t • (1 : ℂ))) =
        fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I) := by
      ext x; congr 1; simp [Complex.real_smul, add_comm]
    have hy_eq : (fun t : ℝ ↦ g (↑θ * I + t • I)) = fun y : ℝ ↦ g (↑(θ + y) * I) := by
      ext y; congr 1; simp [Complex.real_smul]; ring
    rw [← hx_eq, ← hy_eq, ← fderiv_fderiv_eq_iteratedDeriv hg_c2 (↑θ * I) 1,
      ← fderiv_fderiv_eq_iteratedDeriv hg_c2 (↑θ * I) I]
    have hI : (Complex.I • (1 : ℂ)) = I := by simp
    rw [hre, hI]; ring
  rw [hdx2, hdy2] at h4
  linarith

/-- Any nonzero, conjugate-symmetric, pluriharmonic-free `d`-homogeneous subharmonic polynomial on
`ℂ` has even degree `d = 2 * l` (`1 ≤ l`) and strictly positive diagonal coefficient `(c l).re`. -/
theorem univarMixedEval_even_diag_pos {d : ℕ} (hd : 1 ≤ d) {c : ℕ → ℂ}
    (hc_sym : ∀ j ∈ Finset.Ico 1 d, c (d - j) = conj (c j))
    (hc_ne : ∃ j ∈ Finset.Ico 1 d, c j ≠ 0)
    (hh_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (univarMixedEval d c ζ : EReal)) univ) :
    ∃ l : ℕ, 1 ≤ l ∧ d = 2 * l ∧ 0 < (c l).re := by
  let F : ℝ → ℝ := fun t ↦ univarMixedEval d c (Complex.exp (↑t * I))
  have hL_nn : ∀ θ : ℝ, 0 ≤ deriv (deriv F) θ + (d : ℝ) ^ 2 * F θ :=
    univarMixedEval_laplacian_nonneg hh_psh
  have hnot_all0 : ¬ (∀ θ : ℝ, deriv (deriv F) θ + (d : ℝ) ^ 2 * F θ = 0) := by
    intro h0
    obtain ⟨j, hj, hcj⟩ := hc_ne
    exact hcj (univarMixedEval_laplacian_zero_imp hd hc_sym h0 j hj)
  have hdiv : 2 ∣ d := by
    by_contra hodd
    apply hnot_all0
    intro θ₀
    have hsum := univarMixedEval_laplacian_sum hd hc_sym θ₀
    simp only [hodd, ite_false] at hsum
    have hmem : (0 : ℕ) ∈ Finset.range (2 * d) := Finset.mem_range.mpr (by omega)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hL_nn _).mp hsum 0 hmem
    simpa [F] using h0
  obtain ⟨l, hl⟩ := hdiv
  have hl_pos : 1 ≤ l := by
    obtain ⟨j, hj, _⟩ := hc_ne
    rw [Finset.mem_Ico] at hj; omega
  have hcl_nn : 0 ≤ (c l).re := by
    have hsum := univarMixedEval_laplacian_sum hd hc_sym 0
    have hdiv' : 2 ∣ d := ⟨l, hl⟩
    simp only [hdiv', ite_true, show d / 2 = l by omega] at hsum
    have hnn : 0 ≤ ∑ s ∈ Finset.range (2 * d),
        (deriv (deriv F) (0 + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ))) +
          (d : ℝ) ^ 2 * F (0 + (s : ℝ) * (2 * Real.pi / (2 * d : ℝ)))) :=
      Finset.sum_nonneg fun s _ ↦ hL_nn _
    rw [hsum] at hnn
    have hfac : 0 < (2 * (d : ℝ)) * (d : ℝ) ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right hnn hfac
  have hcl_pos : 0 < (c l).re := by
    rcases lt_or_eq_of_le hcl_nn with hlt | heq
    · exact hlt
    · exfalso; apply hnot_all0; intro θ₀
      have hsum := univarMixedEval_laplacian_sum hd hc_sym θ₀
      have hdiv' : 2 ∣ d := ⟨l, hl⟩
      simp only [hdiv', ite_true, show d / 2 = l by omega, ← heq, mul_zero] at hsum
      have hmem : (0 : ℕ) ∈ Finset.range (2 * d) := Finset.mem_range.mpr (by omega)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hL_nn _).mp hsum 0 hmem
      simpa [F] using h0
  exact ⟨l, hl_pos, hl, hcl_pos⟩

/-- A `2 * l`-homogeneous univariate mixed polynomial with positive diagonal coefficient `(c l).re`
has NO harmonic complex lines on `ℂ¹`. -/
theorem univarMixedEval_no_harmonic_line {l : ℕ} (hl : 1 ≤ l) {c : ℕ → ℂ}
    (hc_sym : ∀ j ∈ Finset.Ico 1 (2 * l), c (2 * l - j) = conj (c j))
    (hcl : 0 < (c l).re) (v : EuclideanSpace ℂ (Fin 1)) :
    ¬ IsHarmonicOnComplexLine 1 (fun z ↦ univarMixedEval (2 * l) c (z.ofLp 0)) v := by
  intro hharm
  have hv0 : v.ofLp 0 ≠ 0 := by
    intro h0; apply hharm.1; ext i; fin_cases i; exact h0
  set v₀ : ℂ := v.ofLp 0
  let c' : ℕ → ℂ := fun j ↦ c j * v₀ ^ j * conj v₀ ^ (2 * l - j)
  have hc'_sym : ∀ j ∈ Finset.Ico 1 (2 * l), c' (2 * l - j) = conj (c' j) := fun j hj ↦ by
    have hjle : j ≤ 2 * l := (Finset.mem_Ico.mp hj).2.le
    dsimp only [c']
    rw [Nat.sub_sub_self hjle, hc_sym j hj]
    simp only [map_mul, map_pow, starRingEnd_self_apply]
    ring
  have hfeq : ∀ ζ : ℂ, univarMixedEval (2 * l) c ((ζ • v).ofLp 0) =
      univarMixedEval (2 * l) c' ζ := fun ζ ↦ by
    dsimp only [univarMixedEval, c']
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, mul_pow]
    ring
  have hneg_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (univarMixedEval (2 * l) (-c') ζ : EReal))
      univ := by
    have heq : ∀ ζ : ℂ, univarMixedEval (2 * l) (-c') ζ =
        -(univarMixedEval (2 * l) c ((ζ • v).ofLp 0)) := fun ζ ↦ by
      rw [hfeq ζ]; dsimp only [univarMixedEval]
      rw [← Complex.neg_re, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp
    exact hharm.2.2.congr fun ζ _ ↦ by dsimp only; rw [heq ζ, EReal.coe_neg]
  have hpos_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (univarMixedEval (2 * l) c' ζ : EReal))
      univ := hharm.2.1.congr fun ζ _ ↦ by dsimp only; rw [hfeq ζ]
  have hL0 : ∀ θ : ℝ,
      let F : ℝ → ℝ := fun t ↦ univarMixedEval (2 * l) c' (Complex.exp (↑t * I))
      deriv (deriv F) θ + ((2 * l : ℕ) : ℝ) ^ 2 * F θ = 0 := by
    intro θ F
    have hge := univarMixedEval_laplacian_nonneg hpos_psh θ
    have hle_neg := univarMixedEval_laplacian_nonneg hneg_psh θ
    have hFneg : (fun t : ℝ ↦ univarMixedEval (2 * l) (-c') (Complex.exp (↑t * I))) = -F := by
      ext t; dsimp only [F, Pi.neg_apply, univarMixedEval]
      rw [← Complex.neg_re, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hFneg] at hle_neg
    have hd_neg : deriv (deriv (-F)) θ = -deriv (deriv F) θ := by
      have : deriv (-F) = -deriv F := funext fun t ↦ deriv.neg
      rw [this, deriv.neg]
    simp only [Pi.neg_apply] at hle_neg
    rw [hd_neg] at hle_neg
    linarith
  have hc'l_zero : c' l = 0 :=
    univarMixedEval_laplacian_zero_imp (d := 2 * l) (by omega) hc'_sym hL0 l
      (Finset.mem_Ico.mpr ⟨hl, by omega⟩)
  have hc'l_re : (c' l).re = (c l).re * ‖v₀‖ ^ (2 * l) := by
    have hpow : v₀ ^ l * conj v₀ ^ (2 * l - l) = ((‖v₀‖ ^ (2 * l) : ℝ) : ℂ) := by
      rw [show 2 * l - l = l by omega, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow, ← pow_mul]
    dsimp only [c']
    rw [mul_assoc, hpow, mul_comm, Complex.re_ofReal_mul, mul_comm]
  have hre0 : (c' l).re = 0 := by rw [hc'l_zero]; rfl
  have hpos : 0 < (c l).re * ‖v₀‖ ^ (2 * l) :=
    mul_pos hcl (pow_pos (norm_pos_iff.mpr hv0) _)
  linarith

end UnivarMixed

end Complex
