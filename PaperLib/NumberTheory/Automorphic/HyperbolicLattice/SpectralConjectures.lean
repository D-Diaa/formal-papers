/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Hyperbolic Laplace Spectral Parameters, Weyl Laws, and Spectral Conjectures

Formalizes, under standard Lean axioms, hyperbolic Laplace spectral parameters, Global and Local
Weyl laws, spectral exponential sums, canonical open spectral conjectures (guarded by
`IsHypLaplaceSpectrum`), separation and non-contradiction witnesses, and unified dyadic Local Weyl
partial summation bounds across all dimensions `1 ≤ n`.

## Main definitions

* `PaperLib.HyperbolicLattice.hypSpectralParam`, `PaperLib.HyperbolicLattice.hypSpectralS`,
  `PaperLib.HyperbolicLattice.IsHypLaplaceSpectrum`: hyperbolic spectral parameters and
  eigenvalue sequence predicate.
* `PaperLib.HyperbolicLattice.HasHypWeylLaw`,
  `PaperLib.HyperbolicLattice.HasHypLocalWeylLaw`,
  `PaperLib.HyperbolicLattice.hypSpectralExpSum`: Global/Local Weyl laws and spectral exponential
  sums.
* `PaperLib.HyperbolicLattice.HasQuantumVarianceBound`,
  `PaperLib.HyperbolicLattice.HasQuantumVarianceWithExp`,
  `PaperLib.HyperbolicLattice.QuantumVarianceConjecture`,
  `PaperLib.HyperbolicLattice.HasSpectralExpSumBound`,
  `PaperLib.HyperbolicLattice.SpectralExpSumConjecture`: canonical open spectral conjectures
  and quantitative bounds.

## Main results

* `PaperLib.HyperbolicLattice.hypSpectralParam_sq_add`,
  `PaperLib.HyperbolicLattice.hypSpectralS_mul_sub`,
  `PaperLib.HyperbolicLattice.IsHypLaplaceSpectrum.finite_norm_le`,
  `PaperLib.HyperbolicLattice.IsHypLaplaceSpectrum.finite_small`: quadratic identities and
  truncation finiteness.
* `PaperLib.HyperbolicLattice.HasHypWeylLaw.exists_card_le`,
  `PaperLib.HyperbolicLattice.HasHypLocalWeylLaw.exists_bounds`,
  `PaperLib.HyperbolicLattice.HasHypLocalWeylLaw.exists_shell_lower_bound`,
  `PaperLib.HyperbolicLattice.norm_hypSpectralExpSum_le_card`,
  `PaperLib.HyperbolicLattice.hasSpectralExpSumBound_zero_of_hasHypWeylLaw`: Weyl bounds,
  dyadic shell lower bounds, and the trivial Weyl exponential-sum bound.
* `PaperLib.HyperbolicLattice.QuantumVarianceConjecture.hasQuantumVarianceWithExp_of_one_le`,
  `PaperLib.HyperbolicLattice.not_spectralExpSumConjecture_two_resonant`,
  `PaperLib.HyperbolicLattice.exists_hypSpectralExpSum_one_sq_bound_of_two_le`,
  `PaperLib.HyperbolicLattice.exists_hypSpectralExpSum_one_sq_bound_at_two`: monotonicity,
  resonant `X = 2` counterexample, and fixed-`X` cancellation for the `n = 1` Weyl model.
* `PaperLib.HyperbolicLattice.exists_localWeyl_tail_sum_le`,
  `PaperLib.HyperbolicLattice.exists_localWeyl_sum_rpow_log_lower`,
  `PaperLib.HyperbolicLattice.exists_localWeyl_shell_sum_rpow_lower`,
  `PaperLib.HyperbolicLattice.exists_localWeyl_sum_rpow_lower`: unified dyadic Local Weyl tail
  upper bounds (`n < α`), critical logarithmic lower bounds (`α = n`), and `U ^ (n - α)` lower
  bounds for every real `α : ℝ` (nontrivial polynomial growth in the subcritical regime `α < n`)
  for all `1 ≤ n`.

## References

* A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87,
  DOI: `10.18311/jims/1956/16985`.
* H. Huber, *Zur analytischen Theorie hyperbolischer Raumformen und Bewegungsgruppen*, Math. Ann.
  **138** (1959), 1–26, DOI: `10.1007/bf01369663`.
* P. D. Lax and R. S. Phillips, *The asymptotic distribution of lattice points in Euclidean and
  non-Euclidean spaces*, J. Funct. Anal. **46** (1982), 280–350,
  DOI: `10.1016/0022-1236(82)90050-7`.
* H. Iwaniec, *Prime geodesic theorem*, J. Reine Angew. Math. **349** (1984), 136–159,
  DOI: `10.1515/crll.1984.349.136`.
* W. Luo and P. Sarnak, *Quantum ergodicity of Eigenfunctions on `PSL_2(Z)/H^2`*, Publ. Math.
  IHÉS **81** (1995), 207–237, DOI: `10.1007/bf02699377`.
* J. Elstrodt, F. Grunewald, and J. Mennicke, *Groups Acting on Hyperbolic Space*,
  Springer-Verlag, Berlin, 1998, DOI: `10.1007/978-3-662-03626-6`.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Grad. Stud. Math. **53**,
  Amer. Math. Soc., Providence, RI, 2002, DOI: `10.1090/gsm/053`.
* W. Luo and P. Sarnak, *Quantum variance for Hecke eigenforms*, Ann. Sci. Éc. Norm. Supér. (4)
  **37** (2004), 769–799, DOI: `10.1016/j.ansens.2004.08.001`.
* P. Zhao, *Quantum Variance of Maass-Hecke Cusp Forms*, Comm. Math. Phys. **297** (2010),
  475–514, DOI: `10.1007/s00220-009-0943-9`.
* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Birkhäuser, Boston, 2010,
  DOI: `10.1007/978-0-8176-4992-0`.
-/

public section

open Complex Filter Real Set Topology

namespace PaperLib.HyperbolicLattice

private lemma tsum_ite_mem_eq_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (P : ℕ → Prop) [DecidablePred P] (hP : {j : ℕ | P j}.Finite) (g : ℕ → α) :
    (∑' j : ℕ, if P j then g j else 0) = ∑ j ∈ hP.toFinset, g j :=
  (tsum_eq_sum fun _ hj ↦
    ite_eq_right_iff.mpr fun hc ↦ (hj (hP.mem_toFinset.mpr hc)).elim).trans
    (Finset.sum_congr rfl fun _ hj ↦
      ite_eq_left_iff.mpr fun hc ↦ (hc (hP.mem_toFinset.mp hj)).elim)

private lemma tsum_ite_subset_eq_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (P : ℕ → Prop) [DecidablePred P] {F : Finset ℕ} (hsub : ∀ j, P j → j ∈ F)
    (g : ℕ → α) :
    (∑' j : ℕ, if P j then g j else 0) = ∑ j ∈ F, if P j then g j else 0 :=
  tsum_eq_sum fun j hj ↦ ite_eq_right_iff.mpr fun hc ↦ (hj (hsub j hc)).elim

/-! ### 1. Hyperbolic Laplace Spectral Parameters -/

/-- The hyperbolic spectral parameter $t \in \mathbb{C}$ with $((n - 1) / 2)^2 + t^2 = \lambda$. -/
@[expose] noncomputable def hypSpectralParam (n : ℕ) (lam : ℝ) : ℂ :=
  if ((n - 1 : ℝ) / 2) ^ 2 ≤ lam then (Real.sqrt (lam - ((n - 1 : ℝ) / 2) ^ 2) : ℂ)
  else -Complex.I * (Real.sqrt (((n - 1 : ℝ) / 2) ^ 2 - lam) : ℂ)

/-- The Selberg spectral parameter $s = (n - 1)/2 + i t$ satisfying $s (n - 1 - s) = \lambda$. -/
@[expose] noncomputable def hypSpectralS (n : ℕ) (lam : ℝ) : ℂ :=
  ((n - 1 : ℝ) / 2 : ℂ) + Complex.I * hypSpectralParam n lam

lemma hypSpectralParam_def (n : ℕ) (lam : ℝ) : hypSpectralParam n lam =
    if ((n - 1 : ℝ) / 2) ^ 2 ≤ lam then (Real.sqrt (lam - ((n - 1 : ℝ) / 2) ^ 2) : ℂ)
    else -Complex.I * (Real.sqrt (((n - 1 : ℝ) / 2) ^ 2 - lam) : ℂ) := rfl

lemma hypSpectralS_def (n : ℕ) (lam : ℝ) :
    hypSpectralS n lam = ((n - 1 : ℝ) / 2 : ℂ) + Complex.I * hypSpectralParam n lam := rfl

@[simp] theorem hypSpectralParam_of_ge {n : ℕ} {lam : ℝ} (h : ((n - 1 : ℝ) / 2) ^ 2 ≤ lam) :
    hypSpectralParam n lam = (Real.sqrt (lam - ((n - 1 : ℝ) / 2) ^ 2) : ℂ) :=
  ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

@[simp] theorem hypSpectralParam_of_lt {n : ℕ} {lam : ℝ} (h : lam < ((n - 1 : ℝ) / 2) ^ 2) :
    hypSpectralParam n lam = -Complex.I * (Real.sqrt (((n - 1 : ℝ) / 2) ^ 2 - lam) : ℂ) :=
  ite_eq_right_iff.mpr fun h' ↦ (not_le.mpr h h').elim

/-- Fundamental quadratic identity $((n - 1)/2)^2 + t^2 = \lambda$. -/
theorem hypSpectralParam_sq_add (n : ℕ) (lam : ℝ) :
    (((n - 1 : ℝ) / 2 : ℂ)) ^ 2 + (hypSpectralParam n lam) ^ 2 = (lam : ℂ) := by
  by_cases h : ((n - 1 : ℝ) / 2) ^ 2 ≤ lam
  · rw [hypSpectralParam_of_ge h, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr h)]
    push_cast; ring
  · rw [hypSpectralParam_of_lt (not_le.mp h), mul_pow, neg_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (not_le.mp h).le)]; push_cast; ring

/-- Fundamental eigenvalue identity $s (n - 1 - s) = \lambda$. -/
theorem hypSpectralS_mul_sub (n : ℕ) (lam : ℝ) :
    hypSpectralS n lam * ((n - 1 : ℂ) - hypSpectralS n lam) = (lam : ℂ) := by
  rw [hypSpectralS_def, ← hypSpectralParam_sq_add n lam,
    show (n - 1 : ℂ) = 2 * (((n - 1 : ℝ) / 2 : ℂ)) by push_cast; ring]
  linear_combination -Complex.I_sq * (hypSpectralParam n lam) ^ 2

/-- Modulus of `hypSpectralParam` in the temperate regime `((n - 1) / 2) ^ 2 ≤ lam`. -/
theorem norm_hypSpectralParam_of_ge {n : ℕ} {lam : ℝ}
    (h : ((n - 1 : ℝ) / 2) ^ 2 ≤ lam) :
    ‖hypSpectralParam n lam‖ = Real.sqrt (lam - ((n - 1 : ℝ) / 2) ^ 2) := by
  rw [hypSpectralParam_of_ge h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Modulus of `hypSpectralParam` in the exceptional regime `lam < ((n - 1) / 2) ^ 2`. -/
theorem norm_hypSpectralParam_of_lt {n : ℕ} {lam : ℝ}
    (h : lam < ((n - 1 : ℝ) / 2) ^ 2) :
    ‖hypSpectralParam n lam‖ = Real.sqrt (((n - 1 : ℝ) / 2) ^ 2 - lam) := by
  rw [hypSpectralParam_of_lt h, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

@[simp] theorem hypSpectralParam_im_eq_zero_iff (n : ℕ) (lam : ℝ) :
    (hypSpectralParam n lam).im = 0 ↔ ((n - 1 : ℝ) / 2) ^ 2 ≤ lam := by
  refine ⟨fun him ↦ ?_, fun h ↦ by rw [hypSpectralParam_of_ge h, Complex.ofReal_im]⟩
  by_contra h; rw [hypSpectralParam_of_lt (not_le.mp h), neg_mul, Complex.neg_im,
    Complex.I_mul_im, Complex.ofReal_re] at him
  linarith [Real.sqrt_pos.mpr (sub_pos.mpr (not_le.mp h))]

/-- In the exceptional regime `lam < ((n - 1) / 2) ^ 2`, `hypSpectralParam` is purely imaginary. -/
theorem hypSpectralParam_re_eq_zero_of_lt {n : ℕ} {lam : ℝ}
    (h : lam < ((n - 1 : ℝ) / 2) ^ 2) : (hypSpectralParam n lam).re = 0 := by
  simp [hypSpectralParam_of_lt h]

/-- In the exceptional regime `lam < ((n - 1) / 2) ^ 2`, `hypSpectralS` is real and equals
`(n - 1) / 2 + sqrt (((n - 1) / 2) ^ 2 - lam)`. -/
theorem hypSpectralS_of_lt {n : ℕ} {lam : ℝ} (h : lam < ((n - 1 : ℝ) / 2) ^ 2) :
    hypSpectralS n lam =
      (((n - 1 : ℝ) / 2 + Real.sqrt (((n - 1 : ℝ) / 2) ^ 2 - lam) : ℝ) : ℂ) := by
  rw [hypSpectralS_def, hypSpectralParam_of_lt h, ← mul_assoc, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul]; push_cast; ring

/-- A sequence of Laplace eigenvalues `lam : ℕ → ℝ` on a compact hyperbolic orbifold. -/
@[expose] def IsHypLaplaceSpectrum (lam : ℕ → ℝ) : Prop :=
  lam 0 = 0 ∧ Monotone lam ∧ Filter.Tendsto lam Filter.atTop Filter.atTop

lemma isHypLaplaceSpectrum_def (lam : ℕ → ℝ) : IsHypLaplaceSpectrum lam =
    (lam 0 = 0 ∧ Monotone lam ∧ Filter.Tendsto lam Filter.atTop Filter.atTop) := rfl

theorem isHypLaplaceSpectrum_iff (lam : ℕ → ℝ) : IsHypLaplaceSpectrum lam ↔
    lam 0 = 0 ∧ Monotone lam ∧ Filter.Tendsto lam Filter.atTop Filter.atTop := Iff.rfl

/-- Every eigenvalue in a hyperbolic Laplace spectrum is nonnegative. -/
theorem IsHypLaplaceSpectrum.nonneg {lam : ℕ → ℝ} (h : IsHypLaplaceSpectrum lam) (j : ℕ) :
    0 ≤ lam j := h.1 ▸ h.2.1 (Nat.zero_le j)

/-- Only finitely many eigenvalues lie below any threshold `B`. -/
theorem IsHypLaplaceSpectrum.finite_le {lam : ℕ → ℝ} (h : IsHypLaplaceSpectrum lam)
    (B : ℝ) : {j : ℕ | lam j ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := (h.2.2.eventually_gt_atTop B).exists_forall_of_atTop
  exact (Set.finite_lt_nat N).subset fun j hj ↦ not_le.mp fun hge ↦ not_lt.mpr hj (hN j hge)

/-- Only finitely many spectral parameters satisfy `‖t_j‖ ≤ T`. -/
theorem IsHypLaplaceSpectrum.finite_norm_le {lam : ℕ → ℝ} (h : IsHypLaplaceSpectrum lam)
    (n : ℕ) (T : ℝ) : {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T}.Finite := by
  refine (h.finite_le (((n - 1 : ℝ) / 2) ^ 2 + T ^ 2)).subset fun j hj ↦ ?_
  rw [Set.mem_ofPred_eq] at hj ⊢
  by_cases hge : ((n - 1 : ℝ) / 2) ^ 2 ≤ lam j
  · rw [norm_hypSpectralParam_of_ge hge] at hj; linarith [(Real.sqrt_le_iff.mp hj).2]
  · linarith [not_le.mp hge, sq_nonneg T]

/-- Only finitely many temperate spectral parameters satisfy `0 ≤ t_j ≤ T`. -/
theorem IsHypLaplaceSpectrum.finite_large_le {lam : ℕ → ℝ} (h : IsHypLaplaceSpectrum lam)
    (n : ℕ) (T : ℝ) : {j : ℕ | ((n - 1 : ℝ) / 2) ^ 2 ≤ lam j ∧
      Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ T}.Finite :=
  (h.finite_norm_le n T).subset fun _ hj ↦ by
    rw [Set.mem_ofPred_eq] at hj ⊢; rw [norm_hypSpectralParam_of_ge hj.1]; exact hj.2

/-- Only finitely many exceptional eigenvalues satisfy `lam j ≤ ((n - 1) / 2) ^ 2`. -/
theorem IsHypLaplaceSpectrum.finite_small {lam : ℕ → ℝ} (h : IsHypLaplaceSpectrum lam)
    (n : ℕ) : {j : ℕ | lam j ≤ ((n - 1 : ℝ) / 2) ^ 2}.Finite :=
  h.finite_le (((n - 1 : ℝ) / 2) ^ 2)

/-- Positive witness for `IsHypLaplaceSpectrum`: `j ↦ j ^ 2`. -/
theorem isHypLaplaceSpectrum_sq : IsHypLaplaceSpectrum (fun j : ℕ ↦ (j : ℝ) ^ 2) :=
  ⟨by norm_num, fun _ _ hab ↦ by dsimp only; gcongr,
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop⟩

/-- Negative witness for `IsHypLaplaceSpectrum`: the zero sequence fails divergence. -/
theorem not_isHypLaplaceSpectrum_zero : ¬ IsHypLaplaceSpectrum (fun _ : ℕ ↦ (0 : ℝ)) :=
  fun h ↦ by obtain ⟨_, hj⟩ := (h.2.2.eventually_gt_atTop 1).exists; linarith

/-! ### 2. Weyl Laws, Spectral Exponential Sums, and Canonical Open Conjectures -/

/-- Global Weyl's law in dimension `n` for a hyperbolic spectrum `lam` with volume `vol > 0`. -/
@[expose] def HasHypWeylLaw (n : ℕ) (vol : ℝ) (lam : ℕ → ℝ) : Prop :=
  0 < vol ∧ IsHypLaplaceSpectrum lam ∧ Filter.Tendsto
    (fun T : ℝ ↦ (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T} : ℝ) / T ^ n)
    Filter.atTop (𝓝 (vol / ((4 * Real.pi) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1))))

lemma hasHypWeylLaw_def (n : ℕ) (vol : ℝ) (lam : ℕ → ℝ) :
    HasHypWeylLaw n vol lam = (0 < vol ∧ IsHypLaplaceSpectrum lam ∧ Filter.Tendsto
      (fun T : ℝ ↦ (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T} : ℝ) / T ^ n)
      Filter.atTop
      (𝓝 (vol / ((4 * Real.pi) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1))))) := rfl

theorem hasHypWeylLaw_iff (n : ℕ) (vol : ℝ) (lam : ℕ → ℝ) :
    HasHypWeylLaw n vol lam ↔ 0 < vol ∧ IsHypLaplaceSpectrum lam ∧ Filter.Tendsto
      (fun T : ℝ ↦ (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T} : ℝ) / T ^ n)
      Filter.atTop
      (𝓝 (vol / ((4 * Real.pi) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)))) := Iff.rfl

/-- Polynomial upper bound `#{j | ‖t_j‖ ≤ T} ≤ C * T ^ n` for all `T ≥ 1`. -/
theorem HasHypWeylLaw.exists_card_le {n : ℕ} {vol : ℝ} {lam : ℕ → ℝ}
    (h : HasHypWeylLaw n vol lam) : ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
      (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T} : ℝ) ≤ C * T ^ n := by
  set c := vol / ((4 * Real.pi) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1))
  have hc : 0 ≤ c :=
    div_nonneg h.1.le (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
  obtain ⟨T₀, hT₀⟩ := ((h.2.2.eventually_le_const (by linarith : c < c + 1)).and
    (eventually_ge_atTop (1 : ℝ))).exists_forall_of_atTop
  set M := (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T₀} : ℝ) + 1
  refine ⟨max (c + 1) M, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun T hT ↦ ?_⟩
  by_cases hle : T₀ ≤ T
  · exact ((div_le_iff₀ (pow_pos (by linarith) n)).mp (hT₀ T hle).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) n))
  · have hnc : (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T} : ℝ) ≤
        (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T₀} : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard (fun _ hj ↦ le_trans hj (le_of_not_ge hle))
        (h.2.1.finite_norm_le n T₀)
    exact (hnc.trans (by linarith)).trans ((le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hT)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Local Weyl's law in dimension `n` for weights `w : ℕ → ℝ`. -/
@[expose] def HasHypLocalWeylLaw (n : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) : Prop :=
  IsHypLaplaceSpectrum lam ∧ (∀ j, 0 ≤ w j) ∧ ∃ c > 0, Filter.Tendsto
    (fun T : ℝ ↦
      (∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) / T ^ n)
    Filter.atTop (𝓝 c)

lemma hasHypLocalWeylLaw_def (n : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) :
    HasHypLocalWeylLaw n lam w = (IsHypLaplaceSpectrum lam ∧ (∀ j, 0 ≤ w j) ∧ ∃ c > 0,
      Filter.Tendsto (fun T : ℝ ↦
        (∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) / T ^ n)
        Filter.atTop (𝓝 c)) := rfl

theorem hasHypLocalWeylLaw_iff (n : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℝ) :
    HasHypLocalWeylLaw n lam w ↔ IsHypLaplaceSpectrum lam ∧ (∀ j, 0 ≤ w j) ∧ ∃ c > 0,
      Filter.Tendsto (fun T : ℝ ↦
        (∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) / T ^ n)
        Filter.atTop (𝓝 c) := Iff.rfl

private lemma localWeyl_sum_mono {n : ℕ} {lam : ℕ → ℝ} {w : ℕ → ℝ}
    (hs : IsHypLaplaceSpectrum lam) (hw : ∀ j, 0 ≤ w j) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    (∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ T₁ then w j else 0) ≤
      ∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ T₂ then w j else 0 := by
  rw [tsum_ite_subset_eq_sum (fun j ↦ ‖hypSpectralParam n (lam j)‖ ≤ T₁) (fun _ h ↦
      (hs.finite_norm_le n T₂).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr (h.trans hT))),
    tsum_ite_subset_eq_sum (fun j ↦ ‖hypSpectralParam n (lam j)‖ ≤ T₂) (fun _ h ↦
      (hs.finite_norm_le n T₂).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr h))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2; exacts [le_rfl, (h2 (h1.trans hT)).elim, hw j, le_rfl]

/-- Upper and lower `T ^ n` bounds implied by `HasHypLocalWeylLaw`. -/
theorem HasHypLocalWeylLaw.exists_bounds {n : ℕ} {lam : ℕ → ℝ} {w : ℕ → ℝ}
    (h : HasHypLocalWeylLaw n lam w) : ∃ c₁ > 0, ∃ c₂ > 0, ∃ T₀ ≥ 1,
      (∀ T : ℝ, 1 ≤ T →
        (∑' j, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) ≤ c₂ * T ^ n) ∧
      (∀ T : ℝ, T₀ ≤ T →
        c₁ * T ^ n ≤ ∑' j, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) := by
  obtain ⟨c, hc, htend⟩ := h.2.2
  obtain ⟨T₀, hT₀⟩ := ((htend.eventually_const_lt (by linarith : c / 2 < c)).and
    ((htend.eventually_lt_const (by linarith : c < 3 * c / 2)).and
      (eventually_ge_atTop (1 : ℝ)))).exists_forall_of_atTop
  have hT₀ge : 1 ≤ T₀ := (hT₀ T₀ le_rfl).2.2
  refine ⟨c / 2, by linarith, (3 * c / 2) * T₀ ^ n, by positivity, T₀, hT₀ge,
    fun T hT ↦ ?_,
    fun T hT ↦ ((lt_div_iff₀ (pow_pos (by linarith) n)).mp (hT₀ T hT).1).le⟩
  by_cases hle : T₀ ≤ T
  · exact (((div_lt_iff₀ (pow_pos (by linarith) n)).mp (hT₀ T hle).2.1).le).trans <|
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT₀ge))
        (pow_nonneg (by linarith) n)
  · exact ((localWeyl_sum_mono h.1 h.2.1 (le_of_not_ge hle)).trans
      ((div_lt_iff₀ (pow_pos (by linarith) n)).mp (hT₀ T₀ le_rfl).2.1).le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT))

/-- Dyadic-shell lower bound `c' * U ^ n` for `HasHypLocalWeylLaw` when `1 ≤ n`. -/
theorem HasHypLocalWeylLaw.exists_shell_lower_bound {n : ℕ} (hn : 1 ≤ n) {lam : ℕ → ℝ}
    {w : ℕ → ℝ} (h : HasHypLocalWeylLaw n lam w) :
    ∃ c' > 0, ∃ U₀ ≥ 2, ∀ U : ℝ, U₀ ≤ U →
      c' * U ^ n ≤ ∑' j : ℕ, if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧
        U / 2 < Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ∧
        Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ U then w j else 0 := by
  obtain ⟨c, hc, htend⟩ := h.2.2
  set r : ℝ := ((2 : ℝ)⁻¹) ^ n
  have hr_lt : r < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  set δ : ℝ := c * (1 - r) / 4; have hδ : 0 < δ := by positivity
  obtain ⟨T₀, hT₀⟩ := ((htend.eventually_const_lt (by linarith : c - δ < c)).and
    ((htend.eventually_lt_const (by linarith : c < c + δ)).and
      (eventually_ge_atTop (max 1 ((n - 1 : ℝ) / 2))))).exists_forall_of_atTop
  have hT₀gen : (n - 1 : ℝ) / 2 ≤ T₀ := le_trans (le_max_right _ _) (hT₀ T₀ le_rfl).2.2
  refine ⟨c * (1 - r) / 2, by positivity, max (2 * T₀) 2, le_max_right _ _, fun U hU ↦ ?_⟩
  have hUhalf_ge : T₀ ≤ U / 2 := by linarith [le_max_left (2 * T₀) 2]
  have hUpos : 0 < U := by linarith [le_max_right (2 * T₀) 2]
  have hS_up := ((lt_div_iff₀ (pow_pos hUpos n)).mp (hT₀ U (by linarith)).1).le
  have hS_half := ((div_lt_iff₀ (pow_pos (by linarith) n)).mp (hT₀ (U / 2) hUhalf_ge).2.1).le
  rw [show (U / 2) ^ n = r * U ^ n by rw [div_eq_mul_inv, mul_pow, mul_comm (U ^ n) r]] at hS_half
  have hcoeff : c * (1 - r) / 2 ≤ (c - δ) - (c + δ) * r := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 + r ≤ 2) hδ.le
    nlinarith [show (c - δ) - (c + δ) * r = c * (1 - r) - δ * (1 + r) by ring,
      show δ = c * (1 - r) / 4 from rfl]
  have hdiff_lb : c * (1 - r) / 2 * U ^ n ≤
      (∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ U then w j else 0) -
        ∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ U / 2 then w j else 0 :=
    (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hUpos.le n)).trans (by linarith)
  refine hdiff_lb.trans_eq ?_
  rw [tsum_ite_subset_eq_sum (fun j ↦ ‖hypSpectralParam n (lam j)‖ ≤ U)
      (fun _ hj ↦ (h.1.finite_norm_le n U).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr hj)),
    tsum_ite_subset_eq_sum (fun j ↦ ‖hypSpectralParam n (lam j)‖ ≤ U / 2) (fun _ hj ↦
      (h.1.finite_norm_le n U).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr (hj.trans (by linarith)))),
    tsum_ite_subset_eq_sum (fun j ↦ ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧
        U / 2 < Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ∧
        Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ U)
      (fun _ hj ↦ (h.1.finite_norm_le n U).mem_toFinset.mpr
        (Set.mem_ofPred_eq.mpr (by rw [norm_hypSpectralParam_of_ge hj.1.le]; exact hj.2.2))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hgt : ((n - 1 : ℝ) / 2) ^ 2 < lam j
  · rw [norm_hypSpectralParam_of_ge hgt.le]
    by_cases hUle : Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ U
    · by_cases hhalf : U / 2 < Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)
      · simp [hgt, hUle, hhalf, not_le.mpr hhalf]
      · simp [hgt, hUle, hhalf, not_lt.mp hhalf]
    · have hU2 : ¬ Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ U / 2 :=
        fun h' ↦ hUle (h'.trans (half_le_self hUpos.le))
      simp [hgt, hUle, hU2]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnorm_le : ‖hypSpectralParam n (lam j)‖ ≤ U / 2 := by
      by_cases heq : lam j = ((n - 1 : ℝ) / 2) ^ 2
      · rw [heq, norm_hypSpectralParam_of_ge le_rfl, sub_self, Real.sqrt_zero]; linarith
      · rw [norm_hypSpectralParam_of_lt (lt_of_le_of_ne (not_lt.mp hgt) heq)]
        exact (Real.sqrt_le_sqrt (sub_le_self _ (h.1.nonneg j))).trans
          ((Real.sqrt_sq (by linarith)).le.trans (hT₀gen.trans hUhalf_ge))
    have hleU : ‖hypSpectralParam n (lam j)‖ ≤ U := hnorm_le.trans (half_le_self hUpos.le)
    simp [hgt, hnorm_le, hleU]

/-- The spectral exponential sum $\sum_{0 \le t_j \le T} X^{i t_j}$. -/
@[expose] noncomputable def hypSpectralExpSum (n : ℕ) (lam : ℕ → ℝ) (T X : ℝ) : ℂ :=
  ∑' j : ℕ, if ((n - 1 : ℝ) / 2) ^ 2 ≤ lam j ∧
    Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ T then
      Complex.exp (Complex.I * Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) * Real.log X) else 0

lemma hypSpectralExpSum_def (n : ℕ) (lam : ℕ → ℝ) (T X : ℝ) :
    hypSpectralExpSum n lam T X = ∑' j : ℕ, if ((n - 1 : ℝ) / 2) ^ 2 ≤ lam j ∧
      Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ T then
        Complex.exp (Complex.I * Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) * Real.log X)
      else 0 := rfl

/-- Under `IsHypLaplaceSpectrum`, `hypSpectralExpSum` equals a finite sum over `finite_large_le`. -/
theorem hypSpectralExpSum_eq_finset_sum {n : ℕ} {lam : ℕ → ℝ}
    (hspec : IsHypLaplaceSpectrum lam) (T X : ℝ) :
    hypSpectralExpSum n lam T X = ∑ j ∈ (hspec.finite_large_le n T).toFinset,
      Complex.exp (Complex.I * Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) * Real.log X) :=
  tsum_ite_mem_eq_sum _ (hspec.finite_large_le n T) _

/-- Trivial triangle-inequality bound `‖hypSpectralExpSum n lam T X‖ ≤ #{j | ‖t_j‖ ≤ T}`. -/
theorem norm_hypSpectralExpSum_le_card {n : ℕ} {lam : ℕ → ℝ}
    (hspec : IsHypLaplaceSpectrum lam) (T X : ℝ) :
    ‖hypSpectralExpSum n lam T X‖ ≤
      (Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T} : ℝ) := by
  rw [hypSpectralExpSum_eq_finset_sum hspec T X]
  have hle : ‖∑ j ∈ (hspec.finite_large_le n T).toFinset,
        Complex.exp (Complex.I * Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) * Real.log X)‖ ≤
      ((hspec.finite_large_le n T).toFinset.card : ℝ) :=
    (norm_sum_le _ _).trans_eq <| (Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.norm_exp, show (Complex.I * (Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) : ℂ) *
        (Real.log X : ℂ)).re = 0 by
          rw [mul_assoc, Complex.I_mul_re, ← Complex.ofReal_mul, Complex.ofReal_im, neg_zero],
        Real.exp_zero]).trans (by simp)
  have hsub : (hspec.finite_large_le n T).toFinset.card ≤
      Set.ncard {j : ℕ | ‖hypSpectralParam n (lam j)‖ ≤ T} := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact Set.ncard_le_ncard (fun _ hj ↦ by
      rw [Set.mem_ofPred_eq] at hj ⊢; rw [norm_hypSpectralParam_of_ge hj.1]; exact hj.2)
      (hspec.finite_norm_le n T)
  exact hle.trans (by exact_mod_cast hsub)

/-- Quantum variance bound `IsHypLaplaceSpectrum lam` and
`∑_{0 ≤ t_j ≤ T} ‖dev j‖^2 ≤ C * T ^ q` for `T ≥ 1`. -/
@[expose] def HasQuantumVarianceBound (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ) (q : ℝ) : Prop :=
  IsHypLaplaceSpectrum lam ∧ ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
    (∑' j : ℕ, if ((n - 1 : ℝ) / 2) ^ 2 ≤ lam j ∧
      Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ T then ‖dev j‖ ^ 2 else 0) ≤ C * T ^ q

lemma hasQuantumVarianceBound_def (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ) (q : ℝ) :
    HasQuantumVarianceBound n lam dev q = (IsHypLaplaceSpectrum lam ∧ ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
      (∑' j : ℕ, if ((n - 1 : ℝ) / 2) ^ 2 ≤ lam j ∧
        Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ T then ‖dev j‖ ^ 2 else 0) ≤
          C * T ^ q) := rfl

theorem hasQuantumVarianceBound_iff (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ) (q : ℝ) :
    HasQuantumVarianceBound n lam dev q ↔ IsHypLaplaceSpectrum lam ∧ ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
      (∑' j : ℕ, if ((n - 1 : ℝ) / 2) ^ 2 ≤ lam j ∧
        Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ T then ‖dev j‖ ^ 2 else 0) ≤
          C * T ^ q := Iff.rfl

/-- Extract the underlying hyperbolic Laplace spectrum hypothesis from
`HasQuantumVarianceBound`. -/
theorem HasQuantumVarianceBound.isHypLaplaceSpectrum {n : ℕ} {lam : ℕ → ℝ} {dev : ℕ → ℂ} {q : ℝ}
    (h : HasQuantumVarianceBound n lam dev q) : IsHypLaplaceSpectrum lam := h.1

/-- Monotonicity of `HasQuantumVarianceBound` in the exponent `q`. -/
theorem HasQuantumVarianceBound.mono {n : ℕ} {lam : ℕ → ℝ} {dev : ℕ → ℂ}
    {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    HasQuantumVarianceBound n lam dev q₁ → HasQuantumVarianceBound n lam dev q₂ :=
  fun ⟨hs, C, hC, hbd⟩ ↦ ⟨hs, C, hC, fun T hT ↦ (hbd T hT).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT hq) hC.le)⟩

/-- Quantum variance estimate with threshold exponent `q₀`. -/
@[expose] def HasQuantumVarianceWithExp (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ)
    (q₀ : ℝ) : Prop :=
  IsHypLaplaceSpectrum lam ∧ ∀ ε > 0, HasQuantumVarianceBound n lam dev (q₀ + ε)

lemma hasQuantumVarianceWithExp_def (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ) (q₀ : ℝ) :
    HasQuantumVarianceWithExp n lam dev q₀ =
      (IsHypLaplaceSpectrum lam ∧ ∀ ε > 0, HasQuantumVarianceBound n lam dev (q₀ + ε)) := rfl

theorem hasQuantumVarianceWithExp_iff (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ)
    (q₀ : ℝ) : HasQuantumVarianceWithExp n lam dev q₀ ↔
      IsHypLaplaceSpectrum lam ∧ ∀ ε > 0, HasQuantumVarianceBound n lam dev (q₀ + ε) := Iff.rfl

/-- Extract the underlying hyperbolic Laplace spectrum hypothesis from
`HasQuantumVarianceWithExp`. -/
theorem HasQuantumVarianceWithExp.isHypLaplaceSpectrum {n : ℕ} {lam : ℕ → ℝ} {dev : ℕ → ℂ}
    {q₀ : ℝ} (h : HasQuantumVarianceWithExp n lam dev q₀) : IsHypLaplaceSpectrum lam := h.1

/-- Monotonicity of `HasQuantumVarianceWithExp` in the threshold exponent `q₀`. -/
theorem HasQuantumVarianceWithExp.mono {n : ℕ} {lam : ℕ → ℝ} {dev : ℕ → ℂ}
    {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (h : HasQuantumVarianceWithExp n lam dev q₁) :
    HasQuantumVarianceWithExp n lam dev q₂ := ⟨h.1, fun ε hε ↦ (h.2 ε hε).mono (by linarith)⟩

/-- **Canonical Open Conjecture (Quantum Variance Conjecture)**:
`IsHypLaplaceSpectrum lam` and `∑_{0 ≤ t_j ≤ T} ‖dev j‖^2 = O_ε(T^{1 + ε})` for every `ε > 0`.
See Luo–Sarnak (2004), *Ann. Sci. Éc. Norm. Supér.*, DOI `10.1016/j.ansens.2004.08.001`. -/
@[expose] def QuantumVarianceConjecture (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ) : Prop :=
  HasQuantumVarianceWithExp n lam dev 1

lemma quantumVarianceConjecture_def (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ) :
    QuantumVarianceConjecture n lam dev = HasQuantumVarianceWithExp n lam dev 1 := rfl

theorem quantumVarianceConjecture_iff (n : ℕ) (lam : ℕ → ℝ) (dev : ℕ → ℂ) :
    QuantumVarianceConjecture n lam dev ↔ HasQuantumVarianceWithExp n lam dev 1 := Iff.rfl

/-- Extract the underlying hyperbolic Laplace spectrum hypothesis from
`QuantumVarianceConjecture`. -/
theorem QuantumVarianceConjecture.isHypLaplaceSpectrum {n : ℕ} {lam : ℕ → ℝ} {dev : ℕ → ℂ}
    (h : QuantumVarianceConjecture n lam dev) : IsHypLaplaceSpectrum lam := h.1

/-- For any `q ≥ 1`, the Quantum Variance Conjecture implies
`HasQuantumVarianceWithExp n lam dev q`. -/
theorem QuantumVarianceConjecture.hasQuantumVarianceWithExp_of_one_le {n : ℕ} {lam : ℕ → ℝ}
    {dev : ℕ → ℂ} {q : ℝ} (hq : 1 ≤ q) (h : QuantumVarianceConjecture n lam dev) :
    HasQuantumVarianceWithExp n lam dev q :=
  h.mono hq

/-- Spectral exponential sum bound `IsHypLaplaceSpectrum lam` and
`‖hypSpectralExpSum n lam T X‖ ≤ C * X ^ a * T ^ b` for `T ≥ 1` and `X ≥ 2`. -/
@[expose] def HasSpectralExpSumBound (n : ℕ) (lam : ℕ → ℝ) (a b : ℝ) : Prop :=
  IsHypLaplaceSpectrum lam ∧ ∃ C > 0, ∀ T : ℝ, 1 ≤ T → ∀ X : ℝ, 2 ≤ X →
    ‖hypSpectralExpSum n lam T X‖ ≤ C * X ^ a * T ^ b

lemma hasSpectralExpSumBound_def (n : ℕ) (lam : ℕ → ℝ) (a b : ℝ) :
    HasSpectralExpSumBound n lam a b =
      (IsHypLaplaceSpectrum lam ∧ ∃ C > 0, ∀ T : ℝ, 1 ≤ T → ∀ X : ℝ, 2 ≤ X →
        ‖hypSpectralExpSum n lam T X‖ ≤ C * X ^ a * T ^ b) := rfl

theorem hasSpectralExpSumBound_iff (n : ℕ) (lam : ℕ → ℝ) (a b : ℝ) :
    HasSpectralExpSumBound n lam a b ↔
      IsHypLaplaceSpectrum lam ∧ ∃ C > 0, ∀ T : ℝ, 1 ≤ T → ∀ X : ℝ, 2 ≤ X →
        ‖hypSpectralExpSum n lam T X‖ ≤ C * X ^ a * T ^ b := Iff.rfl

/-- Extract the underlying hyperbolic Laplace spectrum hypothesis from `HasSpectralExpSumBound`. -/
theorem HasSpectralExpSumBound.isHypLaplaceSpectrum {n : ℕ} {lam : ℕ → ℝ} {a b : ℝ}
    (h : HasSpectralExpSumBound n lam a b) : IsHypLaplaceSpectrum lam := h.1

/-- **Canonical Open Conjecture (Spectral Exponential Sum Conjecture)**:
`IsHypLaplaceSpectrum lam` and `‖hypSpectralExpSum n lam T X‖ = O_ε(X ^ ε * T ^ (n - 1 + ε))` for
every `ε > 0`, `T ≥ 1`, and `X ≥ 2`.
See Iwaniec (1984), *J. Reine Angew. Math.*, DOI `10.1515/crll.1984.349.136`, and Luo–Sarnak
(1995), *Publ. Math. IHÉS*, DOI `10.1007/bf02699377`. -/
@[expose] def SpectralExpSumConjecture (n : ℕ) (lam : ℕ → ℝ) : Prop :=
  IsHypLaplaceSpectrum lam ∧ ∀ ε > 0, HasSpectralExpSumBound n lam ε ((n : ℝ) - 1 + ε)

lemma spectralExpSumConjecture_def (n : ℕ) (lam : ℕ → ℝ) : SpectralExpSumConjecture n lam =
    (IsHypLaplaceSpectrum lam ∧
      ∀ ε > 0, HasSpectralExpSumBound n lam ε ((n : ℝ) - 1 + ε)) := rfl

theorem spectralExpSumConjecture_iff (n : ℕ) (lam : ℕ → ℝ) :
    SpectralExpSumConjecture n lam ↔
      IsHypLaplaceSpectrum lam ∧
        ∀ ε > 0, HasSpectralExpSumBound n lam ε ((n : ℝ) - 1 + ε) := Iff.rfl

/-- Extract the underlying hyperbolic Laplace spectrum hypothesis from `SpectralExpSumConjecture`.
-/
theorem SpectralExpSumConjecture.isHypLaplaceSpectrum {n : ℕ} {lam : ℕ → ℝ}
    (h : SpectralExpSumConjecture n lam) : IsHypLaplaceSpectrum lam := h.1

/-- Unconditional trivial Weyl bound: `HasHypWeylLaw → HasSpectralExpSumBound n lam 0 n`. -/
theorem hasSpectralExpSumBound_zero_of_hasHypWeylLaw {n : ℕ} {vol : ℝ} {lam : ℕ → ℝ}
    (h : HasHypWeylLaw n vol lam) : HasSpectralExpSumBound n lam 0 n := by
  obtain ⟨C, hC, hcard⟩ := h.exists_card_le
  refine ⟨h.2.1, C, hC, fun T hT _ _ ↦ ?_⟩
  rw [Real.rpow_zero, mul_one, Real.rpow_natCast]
  exact (norm_hypSpectralExpSum_le_card h.2.1 T _).trans (hcard T hT)

/-! ### 2a. Positive and Negative Witnesses for Spectral Laws and Conjectures -/

private lemma ncard_le_real_sq_add_one (T : ℝ) (hT : 0 ≤ T) :
    (Set.ncard {j : ℕ | ‖hypSpectralParam 1 ((j : ℝ) ^ 2)‖ ≤ T} : ℝ) =
      (Nat.floor T : ℝ) + 1 := by
  have hset : {j : ℕ | ‖hypSpectralParam 1 ((j : ℝ) ^ 2)‖ ≤ T} =
      ↑(Finset.range (Nat.floor T + 1)) := by
    ext j; rw [Set.mem_ofPred_eq, norm_hypSpectralParam_of_ge (by norm_num)]
    simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_add_one_iff]
    norm_num [Real.sqrt_sq (Nat.cast_nonneg j)]; exact (Nat.le_floor_iff hT).symm
  rw [hset, Set.ncard_coe_finset, Finset.card_range]; push_cast; ring

private lemma tendsto_floor_add_one_div_self :
    Filter.Tendsto (fun T : ℝ ↦ ((Nat.floor T : ℝ) + 1) / T) Filter.atTop (𝓝 1) := by
  have hle : ∀ᶠ T : ℝ in Filter.atTop, 1 - 1 / T ≤ ((Nat.floor T : ℝ) + 1) / T ∧
      ((Nat.floor T : ℝ) + 1) / T ≤ 1 + 1 / T :=
    (eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
      ⟨(le_div_iff₀ hT).mpr (by rw [sub_mul, one_div_mul_cancel hT.ne']
                                linarith [Nat.sub_one_lt_floor T]),
       (div_le_iff₀ hT).mpr (by rw [add_mul, one_div_mul_cancel hT.ne']
                                linarith [Nat.floor_le hT.le])⟩
  have hlo : Filter.Tendsto (fun T : ℝ ↦ 1 - 1 / T) Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hhi : Filter.Tendsto (fun T : ℝ ↦ 1 + 1 / T) Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

private lemma weyl_const_one :
    ((4 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) * Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1)) =
      Real.pi := by
  rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
  linear_combination Real.mul_self_sqrt Real.pi_pos.le

/-- Positive witness for `HasHypWeylLaw`: `j ↦ j ^ 2` in dimension `1` with volume `π`. -/
theorem hasHypWeylLaw_one_pi_sq : HasHypWeylLaw 1 Real.pi (fun j : ℕ ↦ (j : ℝ) ^ 2) := by
  refine ⟨Real.pi_pos, isHypLaplaceSpectrum_sq, ?_⟩
  rw [weyl_const_one, div_self Real.pi_pos.ne']
  exact tendsto_floor_add_one_div_self.congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
      simp only [pow_one, ncard_le_real_sq_add_one T hT]

/-- Negative witness for `HasHypWeylLaw`: mismatched volume `1 ≠ π` violates Weyl's law. -/
theorem not_hasHypWeylLaw_one_one_sq :
    ¬ HasHypWeylLaw 1 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) := fun h ↦ by
  have heq := tendsto_nhds_unique hasHypWeylLaw_one_pi_sq.2.2 h.2.2
  rw [weyl_const_one, div_self Real.pi_pos.ne', one_div] at heq
  have hpi := congrArg (· * Real.pi) heq
  field_simp at hpi; linarith [Real.two_le_pi]

/-- Positive witness for `HasHypLocalWeylLaw`: unit weights on `j ↦ j ^ 2` in `n = 1`. -/
theorem hasHypLocalWeylLaw_one_sq_one :
    HasHypLocalWeylLaw 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) (fun _ ↦ 1) :=
  ⟨isHypLaplaceSpectrum_sq, fun _ ↦ zero_le_one, 1, one_pos,
    tendsto_floor_add_one_div_self.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
      dsimp only
      rw [tsum_ite_mem_eq_sum _ (isHypLaplaceSpectrum_sq.finite_norm_le 1 T), Finset.sum_const,
        nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
        ncard_le_real_sq_add_one T hT, pow_one]⟩

/-- Negative witness for `HasHypLocalWeylLaw`: zero weights fail positivity `c > 0`. -/
theorem not_hasHypLocalWeylLaw_zero_weights :
    ¬ HasHypLocalWeylLaw 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) (fun _ ↦ 0) :=
  fun ⟨_, _, c, hc, htend⟩ ↦ by
    have h0 : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) Filter.atTop (𝓝 c) :=
      htend.congr fun _ ↦ by simp only [ite_self, tsum_zero, zero_div]
    linarith [tendsto_nhds_unique h0 tendsto_const_nhds]

/-- Positive witness for `QuantumVarianceConjecture`: summable deviations `1 / (j + 1)`. -/
theorem quantumVarianceConjecture_inv_add_one :
    QuantumVarianceConjecture 2 (fun j : ℕ ↦ (j : ℝ) ^ 2)
      (fun j : ℕ ↦ 1 / ((j : ℂ) + 1)) := by
  have hsum : Summable (fun j : ℕ ↦ ‖(1 : ℂ) / ((j : ℂ) + 1)‖ ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun j ↦ by
      simp only [one_div, norm_inv, inv_pow]
      rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_cast
  set S := ∑' j : ℕ, ‖(1 : ℂ) / ((j : ℂ) + 1)‖ ^ 2
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  have h0 : HasQuantumVarianceBound 2 (fun j : ℕ ↦ (j : ℝ) ^ 2)
      (fun j : ℕ ↦ 1 / ((j : ℂ) + 1)) 0 := by
    refine ⟨isHypLaplaceSpectrum_sq, S + 1, by linarith, fun T _ ↦ ?_⟩
    rw [Real.rpow_zero, mul_one]; dsimp only
    rw [tsum_ite_mem_eq_sum _ (isHypLaplaceSpectrum_sq.finite_large_le 2 T)]
    exact (hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans (by linarith)
  exact ⟨isHypLaplaceSpectrum_sq, fun _ _ ↦ h0.mono (by linarith)⟩

/-- Negative witness for `QuantumVarianceConjecture`: `j ^ 2` violates `O(T^{1+ε})`. -/
theorem not_quantumVarianceConjecture_sq :
    ¬ QuantumVarianceConjecture 2 (fun j : ℕ ↦ (j : ℝ) ^ 2)
      (fun j : ℕ ↦ ((j : ℂ) ^ 2)) := fun h ↦ by
  obtain ⟨_, C, _, hbd⟩ := h.2 1 one_pos; obtain ⟨k, hk⟩ := exists_nat_gt (max C 1)
  have hk1 : (1 : ℝ) ≤ k := le_trans (le_max_right C 1) hk.le
  have hCk : C < k := lt_of_le_of_lt (le_max_left C 1) hk
  have hklt : C * (k : ℝ) ^ ((1 : ℝ) + 1) < (k : ℝ) ^ 4 := by
    calc C * (k : ℝ) ^ ((1 : ℝ) + 1) = C * (k : ℝ) ^ (2 : ℕ) := by norm_num
      _ < (k : ℝ) * (k : ℝ) ^ (2 : ℕ) := mul_lt_mul_of_pos_right hCk (by positivity)
      _ = (k : ℝ) ^ 3 * 1 := by ring
      _ ≤ (k : ℝ) ^ 3 * (k : ℝ) := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = (k : ℝ) ^ 4 := by ring
  have hfin := isHypLaplaceSpectrum_sq.finite_large_le 2 (k : ℝ)
  have hup := hbd (k : ℝ) hk1; rw [tsum_ite_mem_eq_sum _ hfin] at hup
  have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr
    (by simpa using ⟨(by nlinarith : ((2 - 1 : ℝ) / 2) ^ 2 ≤ (k : ℝ) ^ 2),
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg k, by nlinarith⟩⟩)
  have hterm : (k : ℝ) ^ 4 ≤
      ∑ j ∈ hfin.toFinset, ‖(fun j : ℕ ↦ (j : ℂ) ^ 2) j‖ ^ 2 := by
    rw [show (k : ℝ) ^ 4 = ‖(k : ℂ) ^ 2‖ ^ 2 by rw [norm_pow, Complex.norm_natCast]; ring]
    exact Finset.single_le_sum (f := fun j : ℕ ↦ ‖(fun j : ℕ ↦ (j : ℂ) ^ 2) j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
  exact lt_irrefl _ (hklt.trans_le (hterm.trans hup))

/-- Negative witness showing the `IsHypLaplaceSpectrum` guard is active in
`QuantumVarianceConjecture`: the identically zero sequence fails it for every `n` and `dev`. -/
theorem not_quantumVarianceConjecture_zero (n : ℕ) (dev : ℕ → ℂ) :
    ¬ QuantumVarianceConjecture n (fun _ : ℕ ↦ (0 : ℝ)) dev :=
  fun h ↦ not_isHypLaplaceSpectrum_zero h.isHypLaplaceSpectrum

/-- Positive witness for `SpectralExpSumConjecture`: `j ↦ j ^ 2` in dimension `2`. -/
theorem spectralExpSumConjecture_two_sq :
    SpectralExpSumConjecture 2 (fun j : ℕ ↦ (j : ℝ) ^ 2) :=
  ⟨isHypLaplaceSpectrum_sq, fun ε hε ↦ by
    refine ⟨isHypLaplaceSpectrum_sq, 3, by norm_num, fun T hT X hX ↦ ?_⟩
    have hsub : {j : ℕ | ‖hypSpectralParam 2 ((j : ℝ) ^ 2)‖ ≤ T} ⊆
        ↑(Finset.range (Nat.floor (T + 1) + 1)) := fun j hj ↦ by
      rw [Set.mem_ofPred_eq] at hj
      rw [Finset.coe_range, Set.mem_Iio, Nat.lt_add_one_iff, Nat.le_floor_iff (by linarith)]
      by_cases hge : ((2 - 1 : ℝ) / 2) ^ 2 ≤ (j : ℝ) ^ 2
      · rw [norm_hypSpectralParam_of_ge hge] at hj
        nlinarith [(Real.sqrt_le_iff.mp hj).2, Nat.cast_nonneg (α := ℝ) j]
      · nlinarith [not_le.mp hge, Nat.cast_nonneg (α := ℝ) j]
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at hle
    have hcard :
        (Set.ncard {j : ℕ | ‖hypSpectralParam 2 ((j : ℝ) ^ 2)‖ ≤ T} : ℝ) ≤ 3 * T := by
      have hfloor : (Set.ncard {j : ℕ | ‖hypSpectralParam 2 ((j : ℝ) ^ 2)‖ ≤ T} : ℝ) ≤
          (Nat.floor (T + 1) : ℝ) + 1 := by exact_mod_cast hle
      linarith [Nat.floor_le (by linarith : 0 ≤ T + 1)]
    have hTε : T ≤ T ^ ((2 : ℝ) - 1 + ε) := by
      conv_lhs => rw [← Real.rpow_one T]
      exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    calc ‖hypSpectralExpSum 2 (fun j : ℕ ↦ (j : ℝ) ^ 2) T X‖ ≤ 3 * T :=
          (norm_hypSpectralExpSum_le_card isHypLaplaceSpectrum_sq T X).trans hcard
      _ ≤ 3 * T * X ^ ε :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) hε.le)
      _ ≤ 3 * X ^ ε * T ^ ((2 : ℝ) - 1 + ε) := by
          rw [mul_assoc, mul_comm T (X ^ ε), ← mul_assoc]; gcongr⟩

/-- Negative witness showing the `IsHypLaplaceSpectrum` guard is active in
`SpectralExpSumConjecture`: the identically zero sequence fails it for every `n`. -/
theorem not_spectralExpSumConjecture_zero (n : ℕ) :
    ¬ SpectralExpSumConjecture n (fun _ : ℕ ↦ (0 : ℝ)) :=
  fun h ↦ not_isHypLaplaceSpectrum_zero h.isHypLaplaceSpectrum

/-- Genuine `X = 2` counterexample to `SpectralExpSumConjecture` in dimension `2`: the resonant
hyperbolic Laplace spectrum `lam j = ((2 - 1)/2)^2 + ((2 * π / log 2) * Nat.sqrt j)^2` (for
`j ≥ 1`, with `lam 0 = 0`) satisfies `IsHypLaplaceSpectrum` yet exhibits quadratic `c * T ^ 2`
growth at `X = 2`. -/
theorem not_spectralExpSumConjecture_two_resonant :
    ¬ SpectralExpSumConjecture 2 (fun j : ℕ ↦
      if j = 0 then 0 else
        ((2 - 1 : ℝ) / 2) ^ 2 + ((2 * Real.pi / Real.log 2) * (Nat.sqrt j : ℝ)) ^ 2) := by
  set α : ℝ := 2 * Real.pi / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα_pos : 0 < α := div_pos Real.two_pi_pos hlog2_pos
  let lam : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else ((2 - 1 : ℝ) / 2) ^ 2 + (α * (Nat.sqrt j : ℝ)) ^ 2
  have hspec : IsHypLaplaceSpectrum lam := by
    refine ⟨by simp [lam], fun a b hab ↦ ?_, tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
    · by_cases ha : a = 0
      · subst ha; simp only [lam, ↓reduceIte]; split_ifs <;> positivity
      · have hb : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero ha) hab)
        simp only [lam, ha, hb, ↓reduceIte]
        have hsq : (Nat.sqrt a : ℝ) ≤ Nat.sqrt b := by exact_mod_cast Nat.sqrt_le_sqrt hab
        gcongr
    · obtain ⟨K, hK⟩ := exists_nat_gt (max B 1 / α)
      refine ⟨K * K + 1, fun j hj ↦ ?_⟩
      have hj0 : j ≠ 0 := by omega
      have hK_le : K ≤ Nat.sqrt j := Nat.le_sqrt.mpr (by omega)
      have hαK_gt : max B 1 < α * (K : ℝ) := by
        simpa [mul_comm] using (div_lt_iff₀ hα_pos).mp hK
      have hB_le : B ≤ (α * (K : ℝ)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ α * (K : ℝ) := (le_max_right B 1).trans hαK_gt.le
        have hB : B ≤ α * (K : ℝ) := (le_max_left B 1).trans hαK_gt.le
        nlinarith
      simp only [lam, hj0, ↓reduceIte]
      have hsq_le : (α * (K : ℝ)) ^ 2 ≤ (α * (Nat.sqrt j : ℝ)) ^ 2 := by
        have hKN : (K : ℝ) ≤ Nat.sqrt j := by exact_mod_cast hK_le
        gcongr
      nlinarith
  intro hconj
  obtain ⟨_, C, hC, hbd⟩ := hconj.2 (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * α) (max 1 (32 * α ^ 4 * C ^ 2)))
  set T : ℝ := (k : ℝ)
  have hT2α : 2 * α < T := lt_of_le_of_lt (le_max_left _ _) hk
  have hT1 : 1 < T := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk
  have hT32 : 32 * α ^ 4 * C ^ 2 < T :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk
  have hTpos : 0 < T := by linarith
  have hsum_eq : ‖hypSpectralExpSum 2 lam T 2‖ =
      ((hspec.finite_large_le 2 T).toFinset.card : ℝ) := by
    rw [hypSpectralExpSum_eq_finset_sum hspec T 2]
    have hlog2C : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
    have hterm : ∀ j ∈ (hspec.finite_large_le 2 T).toFinset,
        Complex.exp (Complex.I * Real.sqrt (lam j - ((2 - 1 : ℝ) / 2) ^ 2) * Real.log 2) = 1 :=
      fun j hj ↦ by
        have hj_mem := (hspec.finite_large_le 2 T).mem_toFinset.mp hj
        have hj0 : j ≠ 0 := fun h0 ↦ by
          have h0_ge := hj_mem.1
          simp only [lam, h0, ↓reduceIte] at h0_ge; norm_num at h0_ge
        have hsqrt : Real.sqrt (lam j - ((2 - 1 : ℝ) / 2) ^ 2) = α * (Nat.sqrt j : ℝ) := by
          simp only [lam, hj0, ↓reduceIte, add_sub_cancel_left]
          exact Real.sqrt_sq (by positivity)
        rw [hsqrt, show Complex.I * ((α * (Nat.sqrt j : ℝ) : ℝ) : ℂ) * (Real.log 2 : ℂ) =
            ((Nat.sqrt j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          simp only [α]; push_cast; field_simp [hlog2C]]
        exact Complex.exp_int_mul_two_pi_mul_I (Nat.sqrt j)
    simp only [Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
  set M : ℕ := Nat.floor (T / α)
  have hcard_lb : T ^ 2 / (4 * α ^ 2) ≤ ((hspec.finite_large_le 2 T).toFinset.card : ℝ) := by
    have hsub : Finset.Icc 1 (M ^ 2) ⊆ (hspec.finite_large_le 2 T).toFinset := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [(hspec.finite_large_le 2 T).mem_toFinset, Set.mem_ofPred_eq]
      simp only [Nat.cast_ofNat]
      have hj0 : j ≠ 0 := by omega
      have hsqrt_le_M : Nat.sqrt j ≤ M := by
        by_contra hlt
        have hM1 : M + 1 ≤ Nat.sqrt j := Nat.lt_of_not_ge hlt
        have hsq_le : (M + 1) * (M + 1) ≤ j := Nat.le_sqrt.mp hM1
        nlinarith [hj.2, show M ^ 2 = M * M by ring]
      have hsqrt_eq : Real.sqrt (lam j - ((2 - 1 : ℝ) / 2) ^ 2) = α * (Nat.sqrt j : ℝ) := by
        simp only [lam, hj0, ↓reduceIte, add_sub_cancel_left]
        exact Real.sqrt_sq (by positivity)
      refine ⟨by simp only [lam, hj0, ↓reduceIte]; linarith [sq_nonneg (α * (Nat.sqrt j : ℝ))], ?_⟩
      rw [hsqrt_eq]
      have hM_le : (Nat.sqrt j : ℝ) ≤ T / α :=
        (by exact_mod_cast hsqrt_le_M : (Nat.sqrt j : ℝ) ≤ M).trans
          (Nat.floor_le (div_nonneg hTpos.le hα_pos.le))
      exact (mul_le_mul_of_nonneg_left hM_le hα_pos.le).trans_eq
        (mul_div_cancel₀ T hα_pos.ne')
    have hle := Finset.card_le_card hsub; rw [Nat.card_Icc] at hle
    have hM_sq : (M : ℝ) ^ 2 ≤ ((hspec.finite_large_le 2 T).toFinset.card : ℝ) := by
      exact_mod_cast hle
    have hM_gt : T / (2 * α) ≤ (M : ℝ) := by
      have hsub1 := Nat.sub_one_lt_floor (T / α)
      have hTdiv : 2 ≤ T / α := (le_div_iff₀ hα_pos).mpr (by linarith)
      have hlin : T / (2 * α) ≤ T / α - 1 := by
        have hdiff : T / α - 1 - T / (2 * α) = (T - 2 * α) / (2 * α) := by
          field_simp [hα_pos.ne']; ring
        linarith [div_nonneg (sub_nonneg.mpr hT2α.le) (by positivity : (0 : ℝ) ≤ 2 * α)]
      linarith
    have hsq : (T / (2 * α)) ^ 2 ≤ (M : ℝ) ^ 2 := by
      nlinarith [div_nonneg hTpos.le (by positivity : (0 : ℝ) ≤ 2 * α)]
    linarith [show (T / (2 * α)) ^ 2 = T ^ 2 / (4 * α ^ 2) by ring]
  have hup := hbd T hT1.le 2 le_rfl
  change ‖hypSpectralExpSum 2 lam T 2‖ ≤ C * (2 : ℝ) ^ (1 / 2 : ℝ) *
    T ^ (((2 : ℕ) : ℝ) - 1 + 1 / 2) at hup
  rw [hsum_eq] at hup
  have h32 : T ^ (((2 : ℕ) : ℝ) - 1 + 1 / 2) = T * Real.sqrt T := by
    rw [show (((2 : ℕ) : ℝ) - 1 + 1 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hTpos, Real.rpow_one, Real.sqrt_eq_rpow]
  have h2_sqrt : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hsqrt_lt : 4 * α ^ 2 * C * Real.sqrt 2 < Real.sqrt T := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hsq2 : (4 * α ^ 2 * C * Real.sqrt 2) ^ 2 = 32 * α ^ 4 * C ^ 2 := by
      calc (4 * α ^ 2 * C * Real.sqrt 2) ^ 2
          = 16 * α ^ 4 * C ^ 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 16 * α ^ 4 * C ^ 2 * 2 := by rw [Real.mul_self_sqrt zero_le_two]
        _ = 32 * α ^ 4 * C ^ 2 := by ring
    linarith
  have hCT : C * (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (((2 : ℕ) : ℝ) - 1 + 1 / 2) <
      T ^ 2 / (4 * α ^ 2) := by
    rw [h32, h2_sqrt]
    calc C * Real.sqrt 2 * (T * Real.sqrt T)
        = (4 * α ^ 2 * C * Real.sqrt 2) * (T * Real.sqrt T / (4 * α ^ 2)) := by
          field_simp [hα_pos.ne']
      _ < Real.sqrt T * (T * Real.sqrt T / (4 * α ^ 2)) := by gcongr
      _ = (Real.sqrt T * Real.sqrt T) * T / (4 * α ^ 2) := by ring
      _ = T ^ 2 / (4 * α ^ 2) := by rw [Real.mul_self_sqrt hTpos.le]; ring
  linarith

/-- Positive non-contradiction witness for `SpectralExpSumConjecture` at fixed `X ≥ 2` on the
`n = 1` Weyl-law model `lam j = j ^ 2` (`hasHypWeylLaw_one_pi_sq`): whenever `Real.log X` is not
an integer multiple of `2 * π`, geometric summation yields `‖S_{1, lam}(T, X)‖ ≤ C * X ^ ε * T ^ ε`
with `C = 2 / ‖exp (I * Real.log X) - 1‖`. -/
theorem exists_hypSpectralExpSum_one_sq_bound_of_two_le {X : ℝ} (hX : 2 ≤ X)
    (hlog : ∀ k : ℤ, Real.log X ≠ 2 * Real.pi * k) :
    ∀ ε > 0, ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
      ‖hypSpectralExpSum 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) T X‖ ≤
        C * X ^ ε * T ^ ((1 : ℝ) - 1 + ε) := by
  set z : ℂ := Complex.exp (Complex.I * (Real.log X : ℂ))
  have hz_ne : z ≠ 1 := fun hz ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat] at him
    have hmul : Real.log X = 2 * Real.pi * (k : ℝ) := by linarith
    exact hlog k hmul
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_exp, Complex.I_mul_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
  set C : ℝ := 2 / ‖z - 1‖
  have hC : 0 < C := div_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne))
  intro ε hε
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  have hfin : (hasHypWeylLaw_one_pi_sq.2.1.finite_large_le 1 T).toFinset =
      Finset.range (Nat.floor T + 1) := by
    ext j
    rw [(hasHypWeylLaw_one_pi_sq.2.1.finite_large_le 1 T).mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_range, Nat.lt_add_one_iff, Nat.le_floor_iff (by linarith)]
    norm_num [Real.sqrt_sq (Nat.cast_nonneg j)]
  have hsum_eq : hypSpectralExpSum 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) T X =
      ∑ j ∈ Finset.range (Nat.floor T + 1), z ^ j := by
    rw [hypSpectralExpSum_eq_finset_sum hasHypWeylLaw_one_pi_sq.2.1 T X, hfin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    norm_num [Real.sqrt_sq (Nat.cast_nonneg j)]
    rw [show Complex.I * (j : ℂ) * (Real.log X : ℂ) =
        (j : ℕ) * (Complex.I * (Real.log X : ℂ)) by ring,
      Complex.exp_nat_mul]
  have hgeom_le : ‖hypSpectralExpSum 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) T X‖ ≤ C := by
    rw [hsum_eq, geom_sum_eq hz_ne, norm_div]
    have hnum : ‖z ^ (Nat.floor T + 1) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num)
    exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  have hXε : 1 ≤ X ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hTε : 1 ≤ T ^ ((1 : ℝ) - 1 + ε) := Real.one_le_rpow hT (by linarith)
  calc ‖hypSpectralExpSum 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) T X‖ ≤ C := hgeom_le
    _ ≤ C * X ^ ε := le_mul_of_one_le_right hC.le hXε
    _ ≤ C * X ^ ε * T ^ ((1 : ℝ) - 1 + ε) := le_mul_of_one_le_right (by positivity) hTε

/-- Specialization of `exists_hypSpectralExpSum_one_sq_bound_of_two_le` at `X = 2`. -/
theorem exists_hypSpectralExpSum_one_sq_bound_at_two :
    ∀ ε > 0, ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
      ‖hypSpectralExpSum 1 (fun j : ℕ ↦ (j : ℝ) ^ 2) T 2‖ ≤
        C * (2 : ℝ) ^ ε * T ^ ((1 : ℝ) - 1 + ε) := by
  refine exists_hypSpectralExpSum_one_sq_bound_of_two_le le_rfl fun k hk ↦ ?_
  have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : Real.log 2 < 2 * Real.pi :=
    (Real.log_le_sub_one_of_pos two_pos).trans_lt (by linarith [Real.two_le_pi])
  rcases le_or_gt k 0 with hk0 | hk1
  · have hle : 2 * Real.pi * (k : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le (by exact_mod_cast hk0)
    linarith
  · have hge : 2 * Real.pi ≤ 2 * Real.pi * (k : ℝ) :=
      le_mul_of_one_le_right Real.two_pi_pos.le (by exact_mod_cast hk1)
    linarith

/-! ### 3. Local Weyl Partial Summation -/

private lemma exists_dyadic_shell_of_lt_le {A x : ℝ} (hA : 0 < A) (hxA : A < x) :
    ∀ K : ℕ, x ≤ (2 : ℝ) ^ K * A →
      ∃ k ∈ Finset.range K, (2 : ℝ) ^ k * A < x ∧ x ≤ (2 : ℝ) ^ (k + 1) * A
  | 0, hx0 => by simp only [pow_zero, one_mul] at hx0; linarith
  | k + 1, hxk => by
    by_cases hk : (2 : ℝ) ^ k * A < x
    · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hk, hxk⟩
    · obtain ⟨m, hm, h1, h2⟩ := exists_dyadic_shell_of_lt_le hA hxA k (not_lt.mp hk)
      exact ⟨m, Finset.mem_range.mpr ((Finset.mem_range.mp hm).trans (Nat.lt_succ_self k)),
        h1, h2⟩

/-- Dyadic tail upper bound under `HasHypLocalWeylLaw`: for `1 ≤ n` and `α > n`, the tail sum
over `t_j > A` is summable for all `A` and `O(A^{n - α})` for `A ≥ 1`. -/
theorem exists_localWeyl_tail_sum_le {n : ℕ} (hn : 1 ≤ n) {lam : ℕ → ℝ} {w : ℕ → ℝ}
    (hw : HasHypLocalWeylLaw n lam w) {α : ℝ} (hα : (n : ℝ) < α) :
    (∀ A : ℝ, Summable fun j : ℕ ↦
      if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ A < Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) then
        w j / (1 + Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)) ^ α else 0) ∧
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      (∑' j : ℕ, if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧
          A < Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) then
        w j / (1 + Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)) ^ α else 0) ≤
        C * A ^ ((n : ℝ) - α) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα_pos : 0 < α := hn_pos.trans hα
  obtain ⟨_, _, c₂, hc₂, _, _, hup, _⟩ := hw.exists_bounds
  set r : ℝ := (2 : ℝ) ^ ((n : ℝ) - α)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C : ℝ := c₂ * (2 : ℝ) ^ n / (1 - r)
  let t : ℕ → ℝ := fun j ↦ Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)
  let f : ℝ → ℕ → ℝ := fun A j ↦
    if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ A < t j then w j / (1 + t j) ^ α else 0
  have hterm_nn : ∀ j, 0 ≤ w j / (1 + t j) ^ α := fun j ↦
    div_nonneg (hw.2.1 j) (Real.rpow_nonneg (by positivity) _)
  have hf_nn : ∀ A j, 0 ≤ f A j := fun A j ↦ by
    dsimp only [f]; split_ifs <;> [exact hterm_nn j; rfl]
  have hfin_bd : ∀ A : ℝ, 1 ≤ A → ∀ s : Finset ℕ,
      ∑ j ∈ s, f A j ≤ C * A ^ ((n : ℝ) - α) := by
    intro A hA s; have hApos : 0 < A := by linarith
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j ∈ s, t j ≤ (2 : ℝ) ^ K * A := by
      by_cases hs : s.Nonempty
      · obtain ⟨K, hK⟩ := exists_nat_gt (s.sup' hs t)
        exact ⟨K, fun j hj ↦ (Finset.le_sup' t hj).trans (hK.le.trans <|
          (by exact_mod_cast Nat.lt_two_pow_self.le : (K : ℝ) ≤ (2 : ℝ) ^ K).trans
            (le_mul_of_one_le_right (by positivity) hA))⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; exact ⟨0, by simp⟩
    let shell : ℕ → ℕ → ℝ := fun k j ↦ if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧
      (2 : ℝ) ^ k * A < t j ∧ t j ≤ (2 : ℝ) ^ (k + 1) * A then w j / (1 + t j) ^ α else 0
    have hsh_nn : ∀ m j, 0 ≤ shell m j := fun m j ↦ by
      dsimp only [shell]; split_ifs <;> [exact hterm_nn j; rfl]
    have hpoint : ∀ j ∈ s, f A j ≤ ∑ k ∈ Finset.range K, shell k j := fun j hj ↦ by
      dsimp only [f]; split_ifs with hc
      · obtain ⟨k, hk, hk1, hk2⟩ := exists_dyadic_shell_of_lt_le hApos hc.2 K (hK j hj)
        exact (ite_eq_left_iff.mpr fun h' ↦ (h' ⟨hc.1, hk1, hk2⟩).elim).symm.le.trans
          (Finset.single_le_sum (fun m _ ↦ hsh_nn m j) hk)
      · exact Finset.sum_nonneg fun m _ ↦ hsh_nn m j
    have hsh_bd : ∀ k ∈ Finset.range K, ∑ j ∈ s, shell k j ≤
        c₂ * (2 : ℝ) ^ n * A ^ ((n : ℝ) - α) * r ^ k := fun k _ ↦ by
      set T := (2 : ℝ) ^ (k + 1) * A
      have hT1 : 1 ≤ T := by
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast Nat.one_le_pow (k + 1) 2 (by decide)
        nlinarith
      have hsum1 : (∑ j ∈ s, shell k j) ≤
          (∑ j ∈ s, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) /
            ((2 : ℝ) ^ k * A) ^ α := by
        rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [shell]; split_ifs with hc hnorm
        · exact div_le_div_of_nonneg_left (hw.2.1 j) (by positivity)
            (Real.rpow_le_rpow (by positivity) (by linarith [hc.2.1]) hα_pos.le)
        · exact (hnorm (by rw [norm_hypSpectralParam_of_ge hc.1.le]; exact hc.2.2)).elim
        · exact div_nonneg (hw.2.1 j) (by positivity)
        · positivity
      let F := (hw.1.finite_norm_le n T).toFinset
      have hsum_w : (∑ j ∈ s, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) ≤
          ∑' j : ℕ, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0 := by
        rw [tsum_ite_subset_eq_sum (fun j ↦ ‖hypSpectralParam n (lam j)‖ ≤ T)
            (fun _ hj ↦ (hw.1.finite_norm_le n T).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr hj)),
          show (∑ j ∈ s, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0) =
              ∑ j ∈ s ∩ F, if ‖hypSpectralParam n (lam j)‖ ≤ T then w j else 0 from
            (Finset.sum_subset Finset.inter_subset_left fun j hjs hjnot ↦
              ite_eq_right_iff.mpr fun hle ↦ (hjnot (Finset.mem_inter.mpr
                ⟨hjs, (hw.1.finite_norm_le n T).mem_toFinset.mpr
                  (Set.mem_ofPred_eq.mpr hle)⟩)).elim).symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ by
          split_ifs <;> [exact hw.2.1 j; rfl]
      have hcalc : c₂ * T ^ n / ((2 : ℝ) ^ k * A) ^ α =
          c₂ * (2 : ℝ) ^ n * A ^ ((n : ℝ) - α) * r ^ k := by
        have hTn : T ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (n : ℝ) * A ^ (n : ℝ) := by
          simp only [T]; rw [mul_pow, pow_succ, mul_pow, Real.rpow_natCast, Real.rpow_natCast]; ring
        have hrk : r ^ k = ((2 : ℝ) ^ k) ^ ((n : ℝ) - α) := by
          simp only [r]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) - α)) k, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
            mul_comm ((n : ℝ) - α) k]
        rw [hTn, Real.mul_rpow (by positivity) hApos.le, hrk,
          show c₂ * ((2 : ℝ) ^ n * ((2 : ℝ) ^ k) ^ (n : ℝ) * A ^ (n : ℝ)) /
              (((2 : ℝ) ^ k) ^ α * A ^ α) = c₂ * (2 : ℝ) ^ n * (A ^ (n : ℝ) / A ^ α) *
              (((2 : ℝ) ^ k) ^ (n : ℝ) / ((2 : ℝ) ^ k) ^ α) by ring,
          ← Real.rpow_sub (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) (n : ℝ) α,
          ← Real.rpow_sub hApos]
      exact (hsum1.trans (div_le_div_of_nonneg_right (hsum_w.trans (hup T hT1))
        (by positivity))).trans_eq hcalc
    have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt.ne, show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
        field_simp [sub_ne_zero.mpr hr_lt.ne, sub_ne_zero.mpr hr_lt.ne']; ring]
      exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le K))
        (sub_nonneg.mpr hr_lt.le)).trans_eq (one_div _)
    calc ∑ j ∈ s, f A j ≤ ∑ k ∈ Finset.range K, ∑ j ∈ s, shell k j :=
          (Finset.sum_le_sum hpoint).trans_eq Finset.sum_comm
      _ ≤ c₂ * (2 : ℝ) ^ n * A ^ ((n : ℝ) - α) * ∑ k ∈ Finset.range K, r ^ k :=
          (Finset.sum_le_sum hsh_bd).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ C * A ^ ((n : ℝ) - α) :=
          (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by simp only [C]; ring)
  have hsum_ge1 : ∀ A : ℝ, 1 ≤ A → Summable (f A) := fun A hA ↦
    summable_of_sum_le (hf_nn A) (hfin_bd A hA)
  refine ⟨fun A ↦ ?_, C, div_pos (mul_pos hc₂ (by positivity)) (sub_pos.mpr hr_lt),
    fun A hA ↦ Real.tsum_le_of_sum_le (hf_nn A) (hfin_bd A hA)⟩
  by_cases hA : 1 ≤ A
  · exact hsum_ge1 A hA
  · let F := (hw.1.finite_large_le n 1).toFinset
    let g : ℕ → ℝ := fun j ↦ if j ∈ F then w j / (1 + t j) ^ α else 0
    have hg_sum : Summable g :=
      summable_of_ne_finset_zero (s := F) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj h).elim
    refine Summable.of_nonneg_of_le (hf_nn A) (fun j ↦ ?_) ((hsum_ge1 1 le_rfl).add hg_sum)
    have hg0 : 0 ≤ g j := by dsimp only [g]; split_ifs <;> [exact hterm_nn j; rfl]
    change f A j ≤ f 1 j + g j
    by_cases hc : ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ A < t j
    · rw [show f A j = w j / (1 + t j) ^ α from ite_eq_left_iff.mpr fun h' ↦ (h' hc).elim]
      by_cases h1 : 1 < t j
      · exact le_add_of_le_of_nonneg
          (show w j / (1 + t j) ^ α = f 1 j from
            (ite_eq_left_iff.mpr fun h' ↦ (h' ⟨hc.1, h1⟩).elim).symm).le hg0
      · have hm : j ∈ F :=
          (hw.1.finite_large_le n 1).mem_toFinset.mpr ⟨hc.1.le, not_lt.mp h1⟩
        exact le_add_of_nonneg_of_le (hf_nn 1 j)
          (show w j / (1 + t j) ^ α = g j from
            (ite_eq_left_iff.mpr fun h' ↦ (h' hm).elim).symm).le
    · rw [show f A j = 0 from ite_eq_right_iff.mpr fun h' ↦ (hc h').elim]
      exact add_nonneg (hf_nn 1 j) hg0

/-- Critical-exponent Local Weyl partial summation lower bound `c * log U` for all `1 ≤ n`
at `α = n`. -/
theorem exists_localWeyl_sum_rpow_log_lower {n : ℕ} (hn : 1 ≤ n) {lam w : ℕ → ℝ}
    (hw : HasHypLocalWeylLaw n lam w) :
    ∃ c > 0, ∃ U₀ ≥ 2, ∀ U : ℝ, U₀ ≤ U →
      c * Real.log U ≤ ∑' j : ℕ,
        if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧
            Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ U then
          w j / (1 + Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)) ^ (n : ℝ)
        else 0 := by
  obtain ⟨c', hc', U₁, _, hshell⟩ := hw.exists_shell_lower_bound hn
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt U₁
  have hk₀_pow : U₁ ≤ (2 : ℝ) ^ (k₀ + 1) := by
    have hk_le : (k₀ : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1) := by
      exact_mod_cast Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k₀))
    linarith
  set U₀ : ℝ := (2 : ℝ) ^ (2 * k₀ + 2)
  have hU₀2 : 2 ≤ U₀ := by
    have hpow2 : (2 : ℝ) ^ 1 ≤ U₀ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨c' / (2 * (2 : ℝ) ^ n * Real.log 2), by positivity, U₀, hU₀2, fun U hU ↦ ?_⟩
  set N : ℕ := Nat.floor U
  have hUpos : 0 < U := by linarith
  have hN_ge : 2 ^ (2 * k₀ + 2) ≤ N := Nat.le_floor (by simpa [U₀] using hU)
  have hN_ne : N ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hN_ge)
  set M : ℕ := Nat.log 2 N
  have hM_ge : 2 * k₀ + 2 ≤ M := (Nat.le_log_iff_pow_le (by decide) hN_ne).mpr hN_ge
  have h2M_le : (2 : ℝ) ^ M ≤ U :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hN_ne : (2 : ℝ) ^ M ≤ N).trans
      (Nat.floor_le hUpos.le)
  have hlogU_lt : Real.log U < (M + 1 : ℝ) * Real.log 2 := by
    have hN1 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
    exact (Real.log_lt_log hUpos (by linarith [Nat.lt_floor_add_one U])).trans_eq
      (by rw [Real.log_pow]; push_cast; ring)
  have hkM : (M + 1 : ℝ) ≤ 2 * ((M - k₀ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : M + 1 ≤ 2 * (M - k₀))
  let t : ℕ → ℝ := fun j ↦ Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)
  let F := (hw.1.finite_large_le n U).toFinset
  let shellSum : ℕ → ℝ := fun k ↦
    ∑ j ∈ F, if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ (2 : ℝ) ^ k < t j ∧
        t j ≤ (2 : ℝ) ^ (k + 1) then
      w j / (1 + t j) ^ (n : ℝ) else 0
  have hshell_ge : ∀ k ∈ Finset.Ico k₀ M, c' / (2 : ℝ) ^ n ≤ shellSum k := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk; set V : ℝ := (2 : ℝ) ^ (k + 1)
    have hV_le_U : V ≤ U :=
      (pow_le_pow_right₀ (by norm_num) (by omega) : V ≤ (2 : ℝ) ^ M).trans h2M_le
    have hVpos : 0 < V := by positivity
    have hV1 : 1 ≤ V := one_le_pow₀ (by norm_num)
    have h0 := hshell V (hk₀_pow.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    rw [show V / 2 = (2 : ℝ) ^ k by simp only [V, pow_succ]; ring] at h0
    rw [tsum_ite_subset_eq_sum
      (fun j ↦ ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ (2 : ℝ) ^ k < t j ∧ t j ≤ V)
      fun _ hc ↦ (hw.1.finite_large_le n U).mem_toFinset.mpr
        (Set.mem_ofPred_eq.mpr ⟨hc.1.le, hc.2.2.trans hV_le_U⟩)] at h0
    calc c' / (2 : ℝ) ^ n = (c' * V ^ n) / (2 * V) ^ n := by
          rw [mul_pow]; field_simp [hVpos.ne']
      _ ≤ ∑ j ∈ F,
            (if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ (2 : ℝ) ^ k < t j ∧ t j ≤ V then
              w j else 0) / (2 * V) ^ n :=
          (div_le_div_of_nonneg_right h0 (by positivity)).trans_eq (Finset.sum_div _ _ _)
      _ ≤ shellSum k := Finset.sum_le_sum fun j _ ↦ by
          split_ifs with hc
          · rw [Real.rpow_natCast]
            exact div_le_div_of_nonneg_left (hw.2.1 j) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith [hc.2.2]) n)
          · simp
  have hsum_le : ∑ k ∈ Finset.Ico k₀ M, shellSum k ≤
      ∑ j ∈ F, if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ t j ≤ U then
        w j / (1 + t j) ^ (n : ℝ) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hc
    · by_cases hex : ∃ k ∈ Finset.Ico k₀ M,
          ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ (2 : ℝ) ^ k < t j ∧ t j ≤ (2 : ℝ) ^ (k + 1)
      · obtain ⟨k, hk, hkc⟩ := hex
        rw [Finset.sum_eq_single_of_mem k hk fun m _ hne ↦
          ite_eq_right_iff.mpr fun hmc ↦ False.elim <| hne <| by
            by_contra hmne; rcases lt_or_gt_of_ne hmne with hlt | hlt
            · have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k :=
                pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
              linarith [hmc.2.2, hkc.2.1]
            · have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m :=
                pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
              linarith [hkc.2.2, hmc.2.1]]
        exact (ite_eq_left_iff.mpr fun h' ↦ (h' hkc).elim).le
      · push Not at hex
        rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hkc ↦
          (not_le.mpr (hex k hk hkc.1 hkc.2.1) hkc.2.2).elim]
        exact div_nonneg (hw.2.1 j) (Real.rpow_nonneg (by positivity) _)
    · exact (Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hkc ↦ by
        rw [Finset.mem_Ico] at hk
        exact (hc ⟨hkc.1, hkc.2.2.trans ((pow_le_pow_right₀ (by norm_num) (by omega) :
          (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ M).trans h2M_le)⟩).elim).le
  rw [tsum_ite_subset_eq_sum (fun j ↦ ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ t j ≤ U) fun _ hc ↦
    (hw.1.finite_large_le n U).mem_toFinset.mpr (Set.mem_ofPred_eq.mpr ⟨hc.1.le, hc.2⟩)]
  calc c' / (2 * (2 : ℝ) ^ n * Real.log 2) * Real.log U ≤
        c' / (2 * (2 : ℝ) ^ n * Real.log 2) * ((M + 1 : ℝ) * Real.log 2) := by gcongr
    _ = ((M + 1 : ℝ) / 2) * (c' / (2 : ℝ) ^ n) := by
        field_simp [(Real.log_pos one_lt_two).ne']
    _ ≤ ((M - k₀ : ℕ) : ℝ) * (c' / (2 : ℝ) ^ n) := by gcongr; linarith
    _ = ∑ _k ∈ Finset.Ico k₀ M, (c' / (2 : ℝ) ^ n) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ j ∈ F, if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ t j ≤ U then
          w j / (1 + t j) ^ (n : ℝ) else 0 :=
        (Finset.sum_le_sum hshell_ge).trans hsum_le

/-- Dyadic-shell Local Weyl lower bound for all `1 ≤ n` and every real exponent `α : ℝ`
(nontrivial polynomial growth in the subcritical regime `α < n`). -/
theorem exists_localWeyl_shell_sum_rpow_lower {n : ℕ} (hn : 1 ≤ n) {lam w : ℕ → ℝ}
    (hw : HasHypLocalWeylLaw n lam w) (α : ℝ) :
    ∃ c > 0, ∃ U₀ ≥ 2, ∀ U : ℝ, U₀ ≤ U →
      c * U ^ ((n : ℝ) - α) ≤ ∑' j : ℕ,
        if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧
            U / 2 < Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ∧
            Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ U then
          w j / (1 + Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)) ^ α
        else 0 := by
  obtain ⟨c', hc', U₀, hU₀, hshell⟩ := hw.exists_shell_lower_bound hn
  set κ : ℝ := min ((2 : ℝ) ^ (-α)) ((2 : ℝ) ^ α)
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  refine ⟨c' * κ, mul_pos hc' hκ, U₀, hU₀, fun U hU ↦ ?_⟩
  have hU2 : 2 ≤ U := hU₀.trans hU
  have hUpos : 0 < U := by linarith
  let t : ℕ → ℝ := fun j ↦ Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)
  let F := (hw.1.finite_large_le n U).toFinset
  have hsub : ∀ j, ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ U / 2 < t j ∧ t j ≤ U → j ∈ F :=
    fun _ hc ↦ (hw.1.finite_large_le n U).mem_toFinset.mpr
      (Set.mem_ofPred_eq.mpr ⟨hc.1.le, hc.2.2⟩)
  have hpow_eq : c' * κ * U ^ ((n : ℝ) - α) = (κ / U ^ α) * (c' * U ^ n) := by
    rw [Real.rpow_sub hUpos, Real.rpow_natCast]; ring
  have hlb := hshell U hU
  rw [tsum_ite_subset_eq_sum _ hsub] at hlb
  rw [hpow_eq, tsum_ite_subset_eq_sum _ hsub]
  refine ((mul_le_mul_of_nonneg_left hlb (by positivity)).trans_eq
    (Finset.mul_sum _ _ _)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  split_ifs with hc
  · have hmul : κ / U ^ α * w j = κ * (w j / U ^ α) := by ring
    rw [hmul]
    have hw_div_nn : 0 ≤ w j / U ^ α := div_nonneg (hw.2.1 j) (by positivity)
    rcases le_or_gt 0 α with hα0 | hαneg
    · have hdenom : (1 + t j) ^ α ≤ (2 : ℝ) ^ α * U ^ α :=
        (Real.rpow_le_rpow (by positivity) (by linarith [hc.2.2]) hα0).trans_eq
          (Real.mul_rpow two_pos.le hUpos.le)
      have hκ_le : κ * (w j / U ^ α) ≤ (2 : ℝ) ^ (-α) * (w j / U ^ α) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hw_div_nn
      have hdiv_eq : (2 : ℝ) ^ (-α) * (w j / U ^ α) = w j / ((2 : ℝ) ^ α * U ^ α) := by
        rw [Real.rpow_neg two_pos.le]; ring
      exact hκ_le.trans (hdiv_eq.le.trans (div_le_div_of_nonneg_left (hw.2.1 j) (by positivity)
        hdenom))
    · have hdenom : (1 + t j) ^ α ≤ (U / 2) ^ α :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hc.2.1]) (by linarith [hc.2.1]) hαneg.le
      have hhalf_eq : (U / 2) ^ α = (2 : ℝ) ^ (-α) * U ^ α := by
        rw [div_eq_mul_inv, Real.mul_rpow hUpos.le (by positivity), Real.inv_rpow two_pos.le,
          ← Real.rpow_neg two_pos.le, mul_comm]
      have hκ_le : κ * (w j / U ^ α) ≤ (2 : ℝ) ^ α * (w j / U ^ α) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hw_div_nn
      have hdiv_eq : (2 : ℝ) ^ α * (w j / U ^ α) = w j / (U / 2) ^ α := by
        rw [hhalf_eq, Real.rpow_neg two_pos.le]; field_simp
      exact hκ_le.trans (hdiv_eq.le.trans (div_le_div_of_nonneg_left (hw.2.1 j) (by positivity)
        hdenom))
  · simp

/-- Full cumulative Local Weyl lower bound for all `1 ≤ n` and every real exponent `α : ℝ`
(nontrivial polynomial growth in the subcritical regime `α < n`). -/
theorem exists_localWeyl_sum_rpow_lower {n : ℕ} (hn : 1 ≤ n) {lam w : ℕ → ℝ}
    (hw : HasHypLocalWeylLaw n lam w) (α : ℝ) :
    ∃ c > 0, ∃ U₀ ≥ 2, ∀ U : ℝ, U₀ ≤ U →
      c * U ^ ((n : ℝ) - α) ≤ ∑' j : ℕ,
        if ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧
            Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2) ≤ U then
          w j / (1 + Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)) ^ α
        else 0 := by
  obtain ⟨c, hc, U₀, hU₀, hdy⟩ := exists_localWeyl_shell_sum_rpow_lower hn hw α
  refine ⟨c, hc, U₀, hU₀, fun U hU ↦ (hdy U hU).trans ?_⟩
  let t : ℕ → ℝ := fun j ↦ Real.sqrt (lam j - ((n - 1 : ℝ) / 2) ^ 2)
  rw [tsum_ite_subset_eq_sum
      (fun j ↦ ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ U / 2 < t j ∧ t j ≤ U)
      (fun _ hc ↦ (hw.1.finite_large_le n U).mem_toFinset.mpr
        (Set.mem_ofPred_eq.mpr ⟨hc.1.le, hc.2.2⟩)),
    tsum_ite_subset_eq_sum (fun j ↦ ((n - 1 : ℝ) / 2) ^ 2 < lam j ∧ t j ≤ U)
      (fun _ hc ↦ (hw.1.finite_large_le n U).mem_toFinset.mpr
        (Set.mem_ofPred_eq.mpr ⟨hc.1.le, hc.2⟩))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  exacts [le_rfl, (h2 ⟨h1.1, h1.2.2⟩).elim,
    div_nonneg (hw.2.1 j) (Real.rpow_nonneg (by positivity) _), le_rfl]

end PaperLib.HyperbolicLattice

end
