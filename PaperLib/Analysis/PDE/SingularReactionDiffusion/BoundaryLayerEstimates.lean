/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SingularReactionDiffusion.BoundaryLayerProfile

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Stretched Derivative Estimates for Boundary-Layer Profiles and Asymptotic Series

Establishes $\varepsilon$-explicit stretched exponential derivative bounds for the individual
Vishik--Lyusternik profiles `bdyLayerTerm` and the truncated series `bdyLayerSeries`:

* `PaperLib.SingularReactionDiffusion.exists_bdyLayerTerm_deriv_bound`
* `PaperLib.SingularReactionDiffusion.exists_bdyLayerSeries_deriv_bound`

## References

* J. M. Melenk and C. Schwab, *hp FEM for reaction-diffusion equations I: Robust exponential
  convergence*, SIAM J. Numer. Anal. **35** (1998), no. 4, 1520--1557,
  DOI: `10.1137/S0036142997317602`.
* J. M. Melenk, *hp-Finite Element Methods for Singular Perturbations*, Lecture Notes in
  Mathematics, vol. 1796, Springer, 2002, ISBN: `978-3-540-44201-1`, DOI: `10.1007/b84212`.
-/

public section

noncomputable section

namespace PaperLib.SingularReactionDiffusion

open PaperLib.PDE _root_.MeasureTheory Metric Set Filter Topology
open scoped ContDiff

private lemma nat_le_top_enat_bl (k : ℕ) : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp

private lemma iteratedDeriv_sum_bl {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i)) (p : ℕ) (θ : ℝ) :
    iteratedDeriv p (fun t ↦ ∑ i ∈ s, F i t) θ = ∑ i ∈ s, iteratedDeriv p (F i) θ :=
  iteratedDeriv_fun_sum fun i hi ↦ ((hF i hi).contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p)

private lemma choose_le_two_pow_bl (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.choose_le_two_pow n k

private lemma add_factorial_le_two_pow_mul_bl (a b : ℕ) :
    ((a + b).factorial : ℝ) ≤ (2 : ℝ) ^ (a + b) * (a.factorial : ℝ) * (b.factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hle : (a + b).factorial ≤ 2 ^ (a + b) * a.factorial * b.factorial := by
    rw [← h]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  exact_mod_cast hle

private lemma choose_mul_factorial_shifted_le_bl {n m : ℕ} (hm : m ≤ n) (N : ℕ) :
    n.choose m * m.factorial * (n - m + N).factorial ≤ (n + N).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left N (n - m))
  have h2 := Nat.choose_mul_factorial_mul_factorial hm
  have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left N n)
  rw [Nat.add_sub_cancel_right] at h1 h3
  calc n.choose m * m.factorial * (n - m + N).factorial
      = (n - m + N).choose N * N.factorial *
          (n.choose m * m.factorial * (n - m).factorial) := by rw [← h1]; ring
    _ ≤ (n + N).choose N * N.factorial * n.factorial := by
        rw [h2]; exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.choose_le_choose N (by omega)))
    _ = (n + N).factorial := h3

private lemma sum_half_pow_le_bl (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 / 2 : ℝ)) ^ i ≤ 2 := by
  have hid : (1 / 2 : ℝ) * ∑ i ∈ Finset.range m, ((1 / 2 : ℝ)) ^ i =
      1 - ((1 / 2 : ℝ)) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  linarith [show 0 ≤ ((1 / 2 : ℝ)) ^ m by positivity]

private lemma abs_iteratedDeriv_mul_le_shifted {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {Cφ γφ Cψ Bψ : ℝ} (hCφ : 0 ≤ Cφ) (hγφ : 0 ≤ γφ) (hCψ : 0 ≤ Cψ) (hBψ : 0 ≤ Bψ)
    (hγB : 2 * γφ ≤ Bψ) (N p : ℕ) {θ : ℝ}
    (hφ_bd : ∀ r ≤ p, |iteratedDeriv r φ θ| ≤ Cφ * γφ ^ r * (r.factorial : ℝ))
    (hψ_bd : ∀ r ≤ p, |iteratedDeriv r ψ θ| ≤ Cψ * Bψ ^ r * ((r + N).factorial : ℝ)) :
    |iteratedDeriv p (fun s ↦ φ s * ψ s) θ| ≤
      2 * Cφ * Cψ * Bψ ^ p * ((p + N).factorial : ℝ) := by
  rw [iteratedDeriv_fun_mul ((hφ.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))
    ((hψ.contDiffAt (x := θ)).of_le (nat_le_top_enat_bl p))]
  let M_c : ℝ := Cφ * Cψ * Bψ ^ p * ((p + N).factorial : ℝ)
  have hterm : ∀ r ∈ Finset.range (p + 1),
      |(p.choose r : ℝ) * iteratedDeriv r φ θ * iteratedDeriv (p - r) ψ θ| ≤
        M_c * ((1 / 2 : ℝ)) ^ r := fun r hr ↦ by
    have hle : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have hpow : γφ ^ r * Bψ ^ (p - r) ≤ ((1 / 2 : ℝ)) ^ r * Bψ ^ p :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγφ (show γφ ≤ (1 / 2 : ℝ) * Bψ by linarith) r)
        (pow_nonneg hBψ _)).trans_eq (by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hle])
    have hfac : (p.choose r : ℝ) * (r.factorial : ℝ) * ((p - r + N).factorial : ℝ) ≤
        ((p + N).factorial : ℝ) := by exact_mod_cast choose_mul_factorial_shifted_le_bl hle N
    have hmul := mul_le_mul (hφ_bd r hle) (hψ_bd (p - r) (Nat.sub_le p r)) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hCφ (pow_nonneg hγφ _)) (Nat.cast_nonneg _))
    have h1 : (p.choose r : ℝ) * |iteratedDeriv r φ θ| * |iteratedDeriv (p - r) ψ θ| ≤
        (Cφ * Cψ) * (γφ ^ r * Bψ ^ (p - r)) *
          ((p.choose r : ℝ) * (r.factorial : ℝ) * ((p - r + N).factorial : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (p.choose r))
      rw [← mul_assoc] at h2
      exact h2.trans_eq (by ring)
    exact h1.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCφ hCψ))
      hfac (by positivity) (by positivity)).trans_eq (by dsimp [M_c]; ring)
  calc |∑ r ∈ Finset.range (p + 1),
          (p.choose r : ℝ) * iteratedDeriv r φ θ * iteratedDeriv (p - r) ψ θ|
      ≤ ∑ r ∈ Finset.range (p + 1), M_c * ((1 / 2 : ℝ)) ^ r :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ M_c * 2 := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          (sum_half_pow_le_bl (p + 1)) (by positivity)
    _ = 2 * Cφ * Cψ * Bψ ^ p * ((p + N).factorial : ℝ) := by dsimp [M_c]; ring

private lemma abs_iteratedDeriv_pow_succ_le {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {Ch γh : ℝ} (hCh : 0 ≤ Ch) (hγh : 0 ≤ γh) {θ : ℝ}
    (hh_bd : ∀ r : ℕ, |iteratedDeriv r h θ| ≤ Ch * γh ^ r * (r.factorial : ℝ))
    (m p : ℕ) :
    |iteratedDeriv p (fun s ↦ h s ^ (m + 1)) θ| ≤
      (2 * Ch) ^ (m + 1) * (2 * γh) ^ p * (p.factorial : ℝ) := by
  induction m generalizing p with
  | zero =>
      simp only [Nat.zero_add, pow_one]
      exact (hh_bd p).trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
        (pow_le_pow_left₀ hγh (by linarith) p) (by positivity) (by positivity))
        (Nat.cast_nonneg _))
  | succ m ih =>
      rw [show (fun s ↦ h s ^ (m + 1 + 1)) = fun s ↦ h s * h s ^ (m + 1) from
        funext fun s ↦ pow_succ' (h s) (m + 1)]
      simpa only [Nat.add_zero, pow_succ' (2 * Ch) (m + 1), mul_assoc] using
        abs_iteratedDeriv_mul_le_shifted hh (hh.pow (m + 1)) hCh hγh
          (pow_nonneg (by positivity) (m + 1)) (by positivity) le_rfl 0 p
          (fun r _ ↦ hh_bd r)
          (fun r _ ↦ by simpa only [Nat.add_zero] using ih r)

private lemma abs_iteratedDeriv_pow_le {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {Ch γh : ℝ} (hCh : 1 ≤ Ch) (hγh : 0 ≤ γh) {θ : ℝ}
    (hh_bd : ∀ r : ℕ, |iteratedDeriv r h θ| ≤ Ch * γh ^ r * (r.factorial : ℝ))
    (k p : ℕ) :
    |iteratedDeriv p (fun s ↦ h s ^ k) θ| ≤
      (2 * Ch) ^ k * (2 * γh) ^ p * (p.factorial : ℝ) := by
  rcases k with _ | m
  · rcases p with _ | p
    · simp
    · simp only [pow_zero, iteratedDeriv_const, Nat.succ_ne_zero, ↓reduceIte, abs_zero]
      positivity
  · exact abs_iteratedDeriv_pow_succ_le hh (by linarith) hγh hh_bd m p

private lemma comp_1d_cauchy_bound (g f : ℝ → ℝ) {θ : ℝ} {q : ℕ}
    (hg : ContDiffAt ℝ q g (f θ)) (hf : ContDiffAt ℝ q f θ)
    {Cg Ag Cf Bf : ℝ} (hCg : 0 ≤ Cg) (hAg : 0 ≤ Ag) (hCf : 0 ≤ Cf) (hBf : 0 ≤ Bf)
    (hg_bd : ∀ l ≤ q, |iteratedDeriv l g (f θ)| ≤ Cg * Ag ^ l * (l.factorial : ℝ))
    (hf_bd : ∀ s, 1 ≤ s → s ≤ q → |iteratedDeriv s f θ| ≤ Cf * Bf ^ s * (s.factorial : ℝ)) :
    |iteratedDeriv q (g ∘ f) θ| ≤
      Cg * (Ag * Cf * Bf + 2 * Bf) ^ q * (q.factorial : ℝ) := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa only [Nat.add_zero] using norm_iteratedFDeriv_comp_le_factorial (N := 0) hg hf
    hCg hAg hCf hBf
    (fun l hl ↦ by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hg_bd l hl)
    (fun s hs1 hs2 ↦ by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hf_bd s hs1 hs2)


private lemma iteratedDeriv_snd_planarIteratedPartial_fst {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (m q : ℕ) (x y : ℝ) :
    iteratedDeriv q (fun s ↦ planarIteratedPartial m 0 u x s) y =
      planarIteratedPartial m q u x y := by
  have hv := contDiff_planarIteratedPartial hu m 0
  have haux : ∀ r x' y',
      planarIteratedPartial 0 r (fun p ↦ planarIteratedPartial m 0 u p.1 p.2) x' y' =
        planarIteratedPartial m r u x' y' := fun r ↦ by
    induction r with
    | zero => intro x' y'; simp
    | succ r ih =>
        intro x' y'
        rw [planarIteratedPartial_succ_right hv 0 r x' y',
          show (fun p : ℝ × ℝ ↦ planarIteratedPartial 0 r
            (fun z ↦ planarIteratedPartial m 0 u z.1 z.2) p.1 p.2) =
            fun p ↦ planarIteratedPartial m r u p.1 p.2 from funext fun p ↦ ih p.1 p.2,
          ← planarIteratedPartial_succ_right hu m r x' y']
  rw [show iteratedDeriv q (fun s ↦ planarIteratedPartial m 0 u x s) y =
      planarIteratedPartial 0 q (fun p ↦ planarIteratedPartial m 0 u p.1 p.2) x y by
    simp [planarIteratedPartial_def], haux q x y]

/-! ### 5. Stretched Derivative Bounds for `bdyLayerTerm` and `bdyLayerSeries` -/

section StretchedDerivativeBounds

private lemma abs_iteratedDeriv_exp_decay_le {μ : ℝ → ℝ} (hμ : ContDiff ℝ (⊤ : ℕ∞) μ)
    {C0 γ0 δ β' ρ_hat : ℝ} (hC0 : 0 ≤ C0) (hγ0 : 0 ≤ γ0) (hδ : 0 < δ)
    (hμ_lo : ∀ θ, β' + δ ≤ μ θ)
    (hμ_bd : ∀ p θ, |iteratedDeriv p μ θ| ≤ C0 * γ0 ^ p * (p.factorial : ℝ))
    (hρ : 0 ≤ ρ_hat) (p : ℕ) (θ₀ : ℝ) :
    |iteratedDeriv p (fun s ↦ Real.exp (-μ s * ρ_hat)) θ₀| ≤
      ((2 * C0 / δ) * γ0 + 2 * γ0) ^ p * (p.factorial : ℝ) *
        Real.exp (-(β' + δ / 2) * ρ_hat) := by
  let ftilde : ℝ → ℝ := fun θ ↦ (μ θ - μ θ₀) / (δ / 2)
  let gtilde : ℝ → ℝ := fun y ↦ Real.exp (-μ θ₀ * ρ_hat - (δ / 2) * ρ_hat * y)
  have hcomp : (fun s ↦ Real.exp (-μ s * ρ_hat)) = gtilde ∘ ftilde := funext fun s ↦ by
    dsimp only [Function.comp_apply, gtilde, ftilde]
    have hδ_ne : (δ / 2) ≠ 0 := by positivity
    congr 1; field_simp [hδ_ne]; ring
  have hft0 : ftilde θ₀ = 0 := by dsimp [ftilde]; simp
  have hgt_bd : ∀ l ≤ p, |iteratedDeriv l gtilde (ftilde θ₀)| ≤
      Real.exp (-(β' + δ / 2) * ρ_hat) * (1 : ℝ) ^ l * (l.factorial : ℝ) := fun l _ ↦ by
    rw [hft0, show gtilde = fun y ↦ Real.exp (-μ θ₀ * ρ_hat) * Real.exp (-(δ / 2) * ρ_hat * y) from
        funext fun y ↦ by dsimp [gtilde]; rw [← Real.exp_add]; congr 1; ring,
      iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
    simp only [mul_zero, Real.exp_zero, mul_one, one_pow]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, abs_mul, abs_neg,
      abs_of_pos (by positivity), abs_of_nonneg hρ]
    have hpow_exp : ((δ / 2) * ρ_hat) ^ l ≤ (l.factorial : ℝ) * Real.exp ((δ / 2) * ρ_hat) := by
      have h1 := Real.pow_div_factorial_le_exp ((δ / 2) * ρ_hat) (mul_nonneg (by positivity) hρ) l
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos l))] at h1
      linarith
    have hexp_mul : Real.exp (-μ θ₀ * ρ_hat) * Real.exp ((δ / 2) * ρ_hat) ≤
        Real.exp (-(β' + δ / 2) * ρ_hat) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; have hlo := hμ_lo θ₀; nlinarith
    calc Real.exp (-μ θ₀ * ρ_hat) * ((δ / 2) * ρ_hat) ^ l
        ≤ Real.exp (-μ θ₀ * ρ_hat) * ((l.factorial : ℝ) * Real.exp ((δ / 2) * ρ_hat)) :=
          mul_le_mul_of_nonneg_left hpow_exp (Real.exp_pos _).le
      _ = (Real.exp (-μ θ₀ * ρ_hat) * Real.exp ((δ / 2) * ρ_hat)) * (l.factorial : ℝ) := by ring
      _ ≤ Real.exp (-(β' + δ / 2) * ρ_hat) * (l.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_mul (Nat.cast_nonneg _)
  have hft_bd : ∀ s, 1 ≤ s → s ≤ p → |iteratedDeriv s ftilde θ₀| ≤
      (2 * C0 / δ) * γ0 ^ s * (s.factorial : ℝ) := fun s hs1 _ ↦ by
    rw [show ftilde = fun θ ↦ (2 / δ) * (μ θ - μ θ₀) from funext fun θ ↦ by dsimp [ftilde]; ring,
      iteratedDeriv_const_mul_field, show (fun θ ↦ μ θ - μ θ₀) = fun θ ↦ μ θ + (-μ θ₀) from rfl,
      iteratedDeriv_fun_add ((hμ.contDiffAt (x := θ₀)).of_le (nat_le_top_enat_bl s))
        contDiffAt_const,
      show iteratedDeriv s (fun _ : ℝ ↦ -μ θ₀) θ₀ = 0 from by
        rcases s with _ | s'
        · omega
        · rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero s' h).elim],
      add_zero, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hμ_bd s θ₀) (by positivity)).trans_eq (by ring)
  rw [hcomp]
  have hc := comp_1d_cauchy_bound gtilde ftilde
    (((contDiff_const.sub (contDiff_const.mul contDiff_id)).exp.contDiffAt (x := ftilde θ₀)).of_le
      (nat_le_top_enat_bl p))
    ((((hμ.sub contDiff_const).div_const (δ / 2)).contDiffAt (x := θ₀)).of_le
      (nat_le_top_enat_bl p))
    (Real.exp_pos _).le zero_le_one (by positivity) hγ0 hgt_bd hft_bd
  simpa only [one_mul] using hc.trans_eq (by ring)

private lemma iteratedDeriv_dividedPower_exp_eq {μ : ℝ → ℝ} (l m : ℕ) (ρ_hat s : ℝ) :
    iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat =
      ∑ a ∈ Finset.range (min m l + 1),
        ((m.choose a : ℝ) * (ρ_hat ^ (l - a) / ((l - a).factorial : ℝ))) *
          ((-μ s) ^ (m - a) * Real.exp (-μ s * ρ_hat)) := by
  have hpoly_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x ^ l / (l.factorial : ℝ)) :=
    (contDiff_id.pow l).div_const _
  have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.exp (-μ s * x)) :=
    (contDiff_const.mul contDiff_id).exp
  rw [iteratedDeriv_fun_mul ((hpoly_cd.contDiffAt (x := ρ_hat)).of_le (nat_le_top_enat_bl m))
    ((hexp_cd.contDiffAt (x := ρ_hat)).of_le (nat_le_top_enat_bl m))]
  have hdp : ∀ a, iteratedDeriv a (fun x : ℝ ↦ x ^ l / (l.factorial : ℝ)) ρ_hat =
      if a ≤ l then ρ_hat ^ (l - a) / ((l - a).factorial : ℝ) else 0 := fun a ↦ by
    rw [show (fun x : ℝ ↦ x ^ l / (l.factorial : ℝ)) =
        fun x ↦ ((l.factorial : ℝ))⁻¹ * x ^ l from funext fun _ ↦ by ring,
      iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    by_cases ha : a ≤ l
    · simp only [ha, ↓reduceIte]
      have hdesc : (l.descFactorial a : ℝ) * ((l - a).factorial : ℝ) = (l.factorial : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.factorial_mul_descFactorial ha)
      have hl_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hla_ne : ((l - a).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hl_ne, hla_ne]; linear_combination ρ_hat ^ (l - a) * hdesc
    · simp only [ha, ↓reduceIte]; rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp ha)]; simp
  have hsplit := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left m l)))
    (f := fun a ↦ (m.choose a : ℝ) *
      iteratedDeriv a (fun x ↦ x ^ l / (l.factorial : ℝ)) ρ_hat *
      iteratedDeriv (m - a) (fun x ↦ Real.exp (-μ s * x)) ρ_hat)
    (fun a ha hna ↦ by
      have hal : l < a := by simp only [Finset.mem_range] at ha hna; omega
      have hna_le : ¬ a ≤ l := not_le.mpr hal
      rw [hdp a, ite_eq_right_iff.mpr fun h ↦ (hna_le h).elim, mul_zero, zero_mul])
  rw [← hsplit]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_le : a ≤ l := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans (min_le_right m l)
  simp only [hdp a, ha_le, ↓reduceIte]
  rw [iteratedDeriv_exp_const_mul]

private lemma pow_div_factorial_mul_exp_neg_le (k : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (x ^ k / (k.factorial : ℝ)) * Real.exp (-c * x) ≤ (c⁻¹) ^ k := by
  have h1 : (c * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) k
  have he : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
    rw [← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]
  have h2 : (c ^ k * (x ^ k / (k.factorial : ℝ))) * Real.exp (-c * x) ≤ 1 := by
    calc (c ^ k * (x ^ k / (k.factorial : ℝ))) * Real.exp (-c * x)
        = ((c * x) ^ k / (k.factorial : ℝ)) * Real.exp (-c * x) := by rw [mul_pow]; ring
      _ ≤ Real.exp (c * x) * Real.exp (-c * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := he
  calc (x ^ k / (k.factorial : ℝ)) * Real.exp (-c * x)
      = (c⁻¹) ^ k * ((c ^ k * (x ^ k / (k.factorial : ℝ))) * Real.exp (-c * x)) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    _ ≤ (c⁻¹) ^ k * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (c⁻¹) ^ k := mul_one _

/-- **Stretched derivative bounds for individual boundary-layer profiles**
$U_j(\hat{\rho}, \theta)$: for every $0 < \beta' < \sqrt{c_b}$, there exist
$C_U, A_U, K_1, K_2 > 0$ such that $|\partial_{\hat{\rho}}^m \partial_\theta^q U_j(\hat{\rho},
\theta)| \le C_U A_U^j j!\, q!\, K_2^q K_1^m e^{-\beta' \hat{\rho}}$ for all $\hat{\rho} \ge 0$
and $\theta \in \mathbb{R}$. -/
theorem exists_bdyLayerTerm_deriv_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {β' : ℝ} (_hβ'_pos : 0 < β')
    (hβ'_lt : β' < Real.sqrt cb) :
    ∃ CU > 0, ∃ AU > 0, ∃ K1 > 0, ∃ K2 > 0,
      ∀ j m q : ℕ, ∀ ρ_hat : ℝ, 0 ≤ ρ_hat → ∀ θ : ℝ,
        |planarIteratedPartial m q (bdyLayerTerm cb b f X Y j) ρ_hat θ| ≤
          CU * AU ^ j * (j.factorial : ℝ) * (q.factorial : ℝ) * K2 ^ q * K1 ^ m *
            Real.exp (-β' * ρ_hat) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  rcases hbf with
    ⟨Cf, hCf, γf, hγf, Cb, hCb, γb, hγb, cb', hcb', hb_cd, hf_cd, hf_bd, hb_bd, hb_lo'⟩
  have hbf' : IsAnalyticReactionDiffusion2D Ω b f :=
    ⟨Cf, hCf, γf, hγf, Cb, hCb, γb, hγb, cb', hcb', hb_cd, hf_cd, hf_bd, hb_bd, hb_lo'⟩
  obtain ⟨C0_raw, _, γ0, hγ0, _, hμh_bd⟩ := exists_collarCoeff_factorial_bound hcol hbf' hcb hb_lo
  obtain ⟨Ca, hCa, R1, hR1, R2, hR2, R3, hR3, hc_bd⟩ :=
    exists_bdyLayerCoeff_factorial_bound hcol hbf' hcb hb_lo
  let C0 : ℝ := max C0_raw 1; have hC0_1 : 1 ≤ C0 := le_max_right _ _
  have hC0_pos : 0 < C0 := by linarith
  let δ : ℝ := Real.sqrt cb - β'; have hδ_pos : 0 < δ := sub_pos.mpr hβ'_lt
  let μ := collarDecayRate cb b X Y; have hμ_cd := contDiff_collarDecayRate hcb hb_cd hX_cd hY_cd
  have hμ_lo : ∀ θ, β' + δ ≤ μ θ := fun θ ↦ by
    have := sqrt_le_collarDecayRate hcol hb_cd hcb hb_lo θ; dsimp [δ]; linarith
  have hμ_bd : ∀ p θ, |iteratedDeriv p μ θ| ≤ C0 * γ0 ^ p * (p.factorial : ℝ) := fun p θ ↦
    (hμh_bd p θ).1.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Nat.cast_nonneg _)
  let BE : ℝ := (2 * C0 / δ) * γ0 + 2 * γ0
  let K2 : ℝ := max (max (4 * R2) (8 * γ0)) (4 * BE)
  have hK2_pos : 0 < K2 := by positivity
  have h4R2_K2 : 4 * R2 ≤ K2 := (le_max_left _ _).trans (le_max_left _ _)
  have h8γ0_K2 : 8 * γ0 ≤ K2 := (le_max_right _ _).trans (le_max_left _ _)
  have h4BE_K2 : 4 * BE ≤ K2 := le_max_right _ _
  let K1 : ℝ := max (4 * C0) 2; have hK1_pos : 0 < K1 := by positivity
  have h4C0_K1 : 4 * C0 ≤ K1 := le_max_left _ _
  let S_decay : ℝ := R3 * max (2 / δ) 1; have hS_pos : 0 < S_decay := by positivity
  let AU : ℝ := 8 * R1 * (1 + S_decay) ^ 2; let CU : ℝ := 8 * Ca
  refine ⟨CU, by positivity, AU, by positivity, K1, hK1_pos, K2, hK2_pos,
    fun j m q ρ_hat hρ θ ↦ ?_⟩
  have hU_cd := contDiff_bdyLayerTerm hcb hb_cd hf_cd hX_cd hY_cd j
  rw [← iteratedDeriv_snd_planarIteratedPartial_fst hU_cd m q ρ_hat θ]
  have hU_m : (fun s ↦ planarIteratedPartial m 0 (bdyLayerTerm cb b f X Y j) ρ_hat s) =
      fun s ↦ ∑ l ∈ Finset.range (2 * j + 1),
        bdyLayerCoeff cb b f X Y j l s *
          iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat :=
    funext fun s ↦ by
      rw [planarIteratedPartial_def]; simp only [iteratedDeriv_zero]
      rw [show (fun x ↦ bdyLayerTerm cb b f X Y j (x, s)) =
          fun x ↦ ∑ l ∈ Finset.range (2 * j + 1), bdyLayerCoeff cb b f X Y j l s *
            ((x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) from funext fun x ↦ by
        rw [bdyLayerTerm_apply, bdyLayerPoly_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring]
      rw [iteratedDeriv_sum_bl (Finset.range (2 * j + 1))
        (fun l x ↦ bdyLayerCoeff cb b f X Y j l s *
          (x ^ l / (l.factorial : ℝ) * Real.exp (-μ s * x)))
        (fun l _ ↦ contDiff_const.mul
          (((contDiff_id.pow l).div_const _).mul ((contDiff_const.mul contDiff_id).exp)))
        m ρ_hat]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [iteratedDeriv_const_mul_field]
  rw [hU_m]
  have hexp_m_eq : ∀ l s,
      iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat =
      ∑ a ∈ Finset.range (min m l + 1),
        ((m.choose a : ℝ) * (ρ_hat ^ (l - a) / ((l - a).factorial : ℝ))) *
          ((-μ s) ^ (m - a) * Real.exp (-μ s * ρ_hat)) :=
    fun l s ↦ iteratedDeriv_dividedPower_exp_eq l m ρ_hat s
  have hterm_cd : ∀ l ∈ Finset.range (2 * j + 1), ContDiff ℝ (⊤ : ℕ∞) fun s ↦
      bdyLayerCoeff cb b f X Y j l s *
        iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat :=
    fun l _ ↦ by
      simp_rw [hexp_m_eq l]
      exact (contDiff_bdyLayerCoeff hcb hb_cd hf_cd hX_cd hY_cd j l).mul <|
        ContDiff.sum fun a _ ↦ contDiff_const.mul
          (((hμ_cd.neg).pow _).mul ((hμ_cd.neg.mul contDiff_const).exp))
  rw [iteratedDeriv_sum_bl (Finset.range (2 * j + 1)) _ hterm_cd q θ]
  have hpow_exp_bd : ∀ k r : ℕ,
      |iteratedDeriv r (fun s ↦ (-μ s) ^ k * Real.exp (-μ s * ρ_hat)) θ| ≤
        2 * (2 * C0) ^ k * (K2 / 2) ^ r * (r.factorial : ℝ) *
          Real.exp (-(β' + δ / 2) * ρ_hat) := fun k r ↦ by
    have hμ_neg : ∀ p, |iteratedDeriv p (fun s ↦ -μ s) θ| ≤ C0 * γ0 ^ p * (p.factorial : ℝ) :=
      fun p ↦ by
        rw [show (fun s ↦ -μ s) = fun s ↦ (-1 : ℝ) * μ s from funext fun _ ↦ by ring,
          iteratedDeriv_const_mul_field, abs_mul, abs_neg, abs_one, one_mul]; exact hμ_bd p θ
    have hpow_b := abs_iteratedDeriv_pow_le hμ_cd.neg hC0_1 hγ0.le hμ_neg k
    have hexp_b : ∀ p, |iteratedDeriv p (fun s ↦ Real.exp (-μ s * ρ_hat)) θ| ≤
        Real.exp (-(β' + δ / 2) * ρ_hat) * (K2 / 2) ^ p * (p.factorial : ℝ) := fun p ↦ by
      have h1 := abs_iteratedDeriv_exp_decay_le hμ_cd hC0_pos.le hγ0.le hδ_pos hμ_lo hμ_bd hρ p θ
      have hBE_K2 : BE ≤ K2 / 2 := by linarith
      calc |iteratedDeriv p (fun s ↦ Real.exp (-μ s * ρ_hat)) θ|
          ≤ BE ^ p * (p.factorial : ℝ) * Real.exp (-(β' + δ / 2) * ρ_hat) := h1
        _ ≤ (K2 / 2) ^ p * (p.factorial : ℝ) * Real.exp (-(β' + δ / 2) * ρ_hat) := by gcongr
        _ = _ := by ring
    have hmul := abs_iteratedDeriv_mul_le_shifted (hμ_cd.neg.pow k)
      ((hμ_cd.neg.mul contDiff_const).exp)
      (Cφ := (2 * C0) ^ k) (γφ := 2 * γ0)
      (Cψ := Real.exp (-(β' + δ / 2) * ρ_hat)) (Bψ := K2 / 2)
      (by positivity) (by positivity) (Real.exp_pos _).le (by positivity) (by linarith) 0 r
      (fun p _ ↦ hpow_b p) (fun p _ ↦ by simpa only [Nat.add_zero] using hexp_b p)
    simp only [Nat.add_zero] at hmul; exact hmul.trans_eq (by ring)
  let M_del : ℝ := max (2 / δ) 1
  have hM_del_1 : 1 ≤ M_del := le_max_right _ _; have h2δ_M : 2 / δ ≤ M_del := le_max_left _ _
  have hL_bd : ∀ l ∈ Finset.range (2 * j + 1),
      |iteratedDeriv q (fun s ↦ bdyLayerCoeff cb b f X Y j l s *
        iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat) θ| ≤
      4 * Ca * (2 * R1) ^ j * (j.factorial : ℝ) * (q.factorial : ℝ) * K2 ^ q * K1 ^ m *
        Real.exp (-β' * ρ_hat) * S_decay ^ l := fun l _ ↦ by
    have hD_cd : ContDiff ℝ (⊤ : ℕ∞) fun s ↦
        iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat := by
      simp_rw [hexp_m_eq l]
      exact ContDiff.sum fun a _ ↦ contDiff_const.mul
        (((hμ_cd.neg).pow _).mul ((hμ_cd.neg.mul contDiff_const).exp))
    have hD_bd : ∀ r : ℕ, |iteratedDeriv r (fun s ↦
          iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat) θ| ≤
        (2 * K1 ^ m * Real.exp (-β' * ρ_hat) * M_del ^ l) * (K2 / 2) ^ r *
          (r.factorial : ℝ) := fun r ↦ by
      simp_rw [hexp_m_eq l]
      have hcd_a : ∀ a ∈ Finset.range (min m l + 1), ContDiff ℝ (⊤ : ℕ∞) fun s ↦
          ((m.choose a : ℝ) * (ρ_hat ^ (l - a) / ((l - a).factorial : ℝ))) *
            ((-μ s) ^ (m - a) * Real.exp (-μ s * ρ_hat)) := fun a _ ↦
        contDiff_const.mul (((hμ_cd.neg).pow _).mul ((hμ_cd.neg.mul contDiff_const).exp))
      rw [iteratedDeriv_sum_bl (Finset.range (min m l + 1)) _ hcd_a r θ]
      have ha_bd : ∀ a ∈ Finset.range (min m l + 1),
          |iteratedDeriv r (fun s ↦
            ((m.choose a : ℝ) * (ρ_hat ^ (l - a) / ((l - a).factorial : ℝ))) *
              ((-μ s) ^ (m - a) * Real.exp (-μ s * ρ_hat))) θ| ≤
          (2 * (m.choose a : ℝ) * (2 * C0) ^ (m - a) * (K2 / 2) ^ r * (r.factorial : ℝ) *
            Real.exp (-β' * ρ_hat) * M_del ^ l) := fun a _ ↦ by
        rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
        have hexp_fac : (ρ_hat ^ (l - a) / ((l - a).factorial : ℝ)) *
            Real.exp (-(β' + δ / 2) * ρ_hat) ≤ Real.exp (-β' * ρ_hat) * M_del ^ l := by
          rw [show Real.exp (-(β' + δ / 2) * ρ_hat) =
              Real.exp (-β' * ρ_hat) * Real.exp (-(δ / 2) * ρ_hat) from by
            rw [← Real.exp_add]; congr 1; ring,
            ← mul_assoc, mul_comm (ρ_hat ^ (l - a) / _), mul_assoc]
          have hpd := pow_div_factorial_mul_exp_neg_le (l - a) (c := δ / 2) (by positivity) hρ
          rw [show (δ / 2)⁻¹ = 2 / δ by field_simp [hδ_pos.ne']] at hpd
          exact mul_le_mul_of_nonneg_left (hpd.trans <| (pow_le_pow_left₀ (by positivity) h2δ_M _)
            |>.trans (pow_le_pow_right₀ hM_del_1 (Nat.sub_le l a))) (Real.exp_pos _).le
        calc (m.choose a : ℝ) * (ρ_hat ^ (l - a) / ((l - a).factorial : ℝ)) *
              |iteratedDeriv r (fun s ↦ (-μ s) ^ (m - a) * Real.exp (-μ s * ρ_hat)) θ|
            ≤ (m.choose a : ℝ) * (ρ_hat ^ (l - a) / ((l - a).factorial : ℝ)) *
                (2 * (2 * C0) ^ (m - a) * (K2 / 2) ^ r * (r.factorial : ℝ) *
                  Real.exp (-(β' + δ / 2) * ρ_hat)) :=
              mul_le_mul_of_nonneg_left (hpow_exp_bd (m - a) r) (by positivity)
          _ = 2 * (m.choose a : ℝ) * (2 * C0) ^ (m - a) * (K2 / 2) ^ r * (r.factorial : ℝ) *
                ((ρ_hat ^ (l - a) / ((l - a).factorial : ℝ)) *
                  Real.exp (-(β' + δ / 2) * ρ_hat)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp_fac (by positivity)
          _ = _ := by ring
      have hfact : ∀ a, 2 * (m.choose a : ℝ) * (2 * C0) ^ (m - a) * (K2 / 2) ^ r *
            (r.factorial : ℝ) * Real.exp (-β' * ρ_hat) * M_del ^ l =
          (2 * (K2 / 2) ^ r * (r.factorial : ℝ) * Real.exp (-β' * ρ_hat) * M_del ^ l) *
            ((m.choose a : ℝ) * (2 * C0) ^ (m - a)) := fun _ ↦ by ring
      have hsub : ∑ a ∈ Finset.range (min m l + 1), (m.choose a : ℝ) * (2 * C0) ^ (m - a) ≤
          K1 ^ m := by
        calc ∑ a ∈ Finset.range (min m l + 1), (m.choose a : ℝ) * (2 * C0) ^ (m - a)
            ≤ ∑ a ∈ Finset.range (m + 1), (m.choose a : ℝ) * (K1 / 2) ^ (m - a) * (1 : ℝ) ^ a :=
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ (min_le_left m l)))
                fun _ _ _ ↦ by positivity)
              |>.trans (Finset.sum_le_sum fun a _ ↦ by
                rw [one_pow, mul_one]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
                  (Nat.cast_nonneg _))
          _ = (1 + K1 / 2) ^ m := by
              rw [add_pow (1 : ℝ) (K1 / 2) m]; exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ ≤ K1 ^ m := pow_le_pow_left₀ (by positivity) (by linarith [le_max_right (4 * C0) 2]) m
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ha_bd)).trans ?_
      simp_rw [hfact, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by ring)
    have hc_cd := contDiff_bdyLayerCoeff hcb hb_cd hf_cd hX_cd hY_cd j l
    have hc_b : ∀ r : ℕ, r ≤ q → |iteratedDeriv r (bdyLayerCoeff cb b f X Y j l) θ| ≤
        (Ca * (2 * R1) ^ j * (j.factorial : ℝ) * R3 ^ l) * K2 ^ r * (r.factorial : ℝ) :=
      fun r _ ↦ by
        have hfac := add_factorial_le_two_pow_mul_bl j r
        have hpow : R2 ^ r * (2 : ℝ) ^ (j + r) ≤ (2 : ℝ) ^ j * K2 ^ r := by
          rw [pow_add (2 : ℝ) j r]
          calc R2 ^ r * ((2 : ℝ) ^ j * (2 : ℝ) ^ r) = (2 : ℝ) ^ j * (2 * R2) ^ r := by
                rw [mul_pow]; ring
            _ ≤ (2 : ℝ) ^ j * K2 ^ r :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) (by linarith) r) (by positivity)
        calc |iteratedDeriv r (bdyLayerCoeff cb b f X Y j l) θ|
            ≤ Ca * R1 ^ j * R2 ^ r * R3 ^ l * ((j + r).factorial : ℝ) := hc_bd j l r θ
          _ ≤ Ca * R1 ^ j * R2 ^ r * R3 ^ l *
                ((2 : ℝ) ^ (j + r) * (j.factorial : ℝ) * (r.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = Ca * R1 ^ j * (j.factorial : ℝ) * R3 ^ l *
                (R2 ^ r * (2 : ℝ) ^ (j + r)) * (r.factorial : ℝ) := by ring
          _ ≤ Ca * R1 ^ j * (j.factorial : ℝ) * R3 ^ l *
                ((2 : ℝ) ^ j * K2 ^ r) * (r.factorial : ℝ) := by gcongr
          _ = (Ca * (2 * R1) ^ j * (j.factorial : ℝ) * R3 ^ l) * K2 ^ r *
                (r.factorial : ℝ) := by rw [mul_pow]; ring
    have hmul := abs_iteratedDeriv_mul_le_shifted hD_cd hc_cd
      (Cφ := 2 * K1 ^ m * Real.exp (-β' * ρ_hat) * M_del ^ l) (γφ := K2 / 2)
      (Cψ := Ca * (2 * R1) ^ j * (j.factorial : ℝ) * R3 ^ l) (Bψ := K2)
      (by positivity) (by positivity) (by positivity) hK2_pos.le
      (by linarith : 2 * (K2 / 2) ≤ K2) 0 q (fun r _ ↦ hD_bd r)
      (fun r hr ↦ by simpa only [Nat.add_zero] using hc_b r hr)
    rw [show (fun s ↦ bdyLayerCoeff cb b f X Y j l s *
          iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat) =
        fun s ↦ iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat *
          bdyLayerCoeff cb b f X Y j l s from funext fun _ ↦ mul_comm _ _]
    simp only [Nat.add_zero] at hmul
    exact hmul.trans_eq <| by dsimp only [S_decay, M_del]; ring
  have hsum_S : ∑ l ∈ Finset.range (2 * j + 1), S_decay ^ l ≤
      2 * (4 : ℝ) ^ j * (1 + S_decay) ^ (2 * j) := by
    have hle : ∀ l ∈ Finset.range (2 * j + 1), S_decay ^ l ≤ (1 + S_decay) ^ (2 * j) := fun l hl ↦
      (pow_le_pow_left₀ hS_pos.le (by linarith) l).trans
        (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
    have h2j_aux : ∀ n : ℕ, 2 * n + 1 ≤ 2 * 4 ^ n := fun n ↦ by
      induction n with
      | zero => norm_num
      | succ k ihk =>
          have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
          rw [Nat.pow_succ]
          calc 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
            _ ≤ 2 * 4 ^ k + 2 * 4 ^ k := Nat.add_le_add ihk (by omega)
            _ ≤ 2 * (4 ^ k * 4) := by omega
    have h2j : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * (4 : ℝ) ^ j := by
      exact_mod_cast h2j_aux j
    calc ∑ l ∈ Finset.range (2 * j + 1), S_decay ^ l
        ≤ ∑ _l ∈ Finset.range (2 * j + 1), (1 + S_decay) ^ (2 * j) := Finset.sum_le_sum hle
      _ = ((2 * j + 1 : ℕ) : ℝ) * (1 + S_decay) ^ (2 * j) := by simp [Finset.sum_const]
      _ ≤ (2 * (4 : ℝ) ^ j) * (1 + S_decay) ^ (2 * j) :=
          mul_le_mul_of_nonneg_right h2j (by positivity)
      _ = 2 * (4 : ℝ) ^ j * (1 + S_decay) ^ (2 * j) := by ring
  let base_bd : ℝ := 4 * Ca * (2 * R1) ^ j * (j.factorial : ℝ) * (q.factorial : ℝ) *
    K2 ^ q * K1 ^ m * Real.exp (-β' * ρ_hat)
  calc |∑ l ∈ Finset.range (2 * j + 1), iteratedDeriv q (fun s ↦
        bdyLayerCoeff cb b f X Y j l s *
          iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x)) ρ_hat) θ|
      ≤ ∑ l ∈ Finset.range (2 * j + 1), |iteratedDeriv q (fun s ↦
          bdyLayerCoeff cb b f X Y j l s *
            iteratedDeriv m (fun x ↦ (x ^ l / (l.factorial : ℝ)) * Real.exp (-μ s * x))
              ρ_hat) θ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (2 * j + 1), base_bd * S_decay ^ l := Finset.sum_le_sum hL_bd
    _ = base_bd * ∑ l ∈ Finset.range (2 * j + 1), S_decay ^ l := by rw [← Finset.mul_sum]
    _ ≤ base_bd * (2 * (4 : ℝ) ^ j * (1 + S_decay) ^ (2 * j)) :=
        mul_le_mul_of_nonneg_left hsum_S (by dsimp [base_bd]; positivity)
    _ = CU * AU ^ j * (j.factorial : ℝ) * (q.factorial : ℝ) * K2 ^ q * K1 ^ m *
          Real.exp (-β' * ρ_hat) := by
        dsimp only [base_bd, CU, AU]
        rw [pow_mul (1 + S_decay) 2 j, mul_pow, mul_pow, mul_pow,
          show (8 : ℝ) ^ j = (2 * 4 : ℝ) ^ j by norm_num, mul_pow]; ring

/-- **Uniform derivative bounds for the boundary-layer asymptotic series** $u_{\mathrm{BL}, M}$:
for every $0 < \beta < \sqrt{c_b}$, there exist constants $C, K_1, K_2, K_3 > 0$ such that for all
$\varepsilon > 0$ and $M \in \mathbb{N}$ satisfying $\varepsilon (2M + 2) < K_3$, all
$m, q \in \mathbb{N}$, $\rho \ge 0$, and $\theta \in \mathbb{R}$,
$|\partial_\rho^m \partial_\theta^q u_{\mathrm{BL}, M}(\rho, \theta)| \le
C q!\, K_2^q K_1^m \varepsilon^{-m} e^{-\beta \rho / \varepsilon}$. -/
theorem exists_bdyLayerSeries_deriv_bound {Ω : Set (ℝ × ℝ)} {L ρ₀ : ℝ} {X Y χ : ℝ → ℝ}
    (hcol : IsAnalyticCollarExtension2D Ω L ρ₀ X Y χ) {b f : ℝ × ℝ → ℝ}
    (hbf : IsAnalyticReactionDiffusion2D Ω b f) {cb : ℝ} (hcb : 0 < cb)
    (hb_lo : ∀ pt ∈ Ω, cb ≤ b pt) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt cb) :
    ∃ C > 0, ∃ K1 > 0, ∃ K2 > 0, ∃ K3 > 0,
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ε * ((2 * M + 2 : ℕ) : ℝ) < K3 →
        ∀ m q : ℕ, ∀ ρ : ℝ, 0 ≤ ρ → ∀ θ : ℝ,
          |planarIteratedPartial m q (bdyLayerSeries cb b f X Y ε M) ρ θ| ≤
            C * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m *
              Real.exp (-β * ρ / ε) := by
  have hchart := isBoundaryCollarChart2D_iff.mp (isAnalyticCollarExtension2D_iff.mp hcol).1
  have hX_cd := hchart.2.2.2.2.1; have hY_cd := hchart.2.2.2.2.2.1
  rcases hbf with
    ⟨Cf, hCf, γf, hγf, Cb, hCb, γb, hγb, cb', hcb', hb_cd, hf_cd, hf_bd, hb_bd, hb_lo'⟩
  have hbf' : IsAnalyticReactionDiffusion2D Ω b f :=
    ⟨Cf, hCf, γf, hγf, Cb, hCb, γb, hγb, cb', hcb', hb_cd, hf_cd, hf_bd, hb_bd, hb_lo'⟩
  obtain ⟨CU, hCU, AU, hAU, K1, hK1, K2, hK2, hU_bd⟩ :=
    exists_bdyLayerTerm_deriv_bound hcol hbf' hcb hb_lo hβ_pos hβ_lt
  let K3 : ℝ := (2 * AU)⁻¹
  refine ⟨2 * CU, by positivity, K1, hK1, K2, hK2, K3, by positivity,
    fun ε hε M hεM m q ρ hρ θ ↦ ?_⟩
  rw [funext (bdyLayerSeries_apply cb b f X Y ε M)]
  have hsum_partial : ∀ α₁ α₂ : ℕ, ∀ x y : ℝ,
      planarIteratedPartial α₁ α₂ (fun p : ℝ × ℝ ↦ ∑ j ∈ Finset.range (2 * M + 2),
        ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) x y =
      ∑ j ∈ Finset.range (2 * M + 2),
        planarIteratedPartial α₁ α₂ (fun p : ℝ × ℝ ↦
          ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) x y :=
    fun α₁ α₂ x y ↦ planarIteratedPartial_fun_sum (Finset.range (2 * M + 2))
      (fun j _ ↦ contDiff_const.mul ((contDiff_bdyLayerTerm hcb hb_cd hf_cd hX_cd hY_cd j).comp
        ((contDiff_fst.div_const ε).prodMk contDiff_snd))) α₁ α₂ x y
  have hscale_m : ∀ j m' : ℕ, ∀ x y : ℝ,
      planarIteratedPartial m' 0 (fun p : ℝ × ℝ ↦
        bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) x y =
      (ε⁻¹) ^ m' * planarIteratedPartial m' 0 (bdyLayerTerm cb b f X Y j) (x / ε) y := by
    intro j m'; induction m' with
    | zero => intro x y; simp
    | succ m' ih =>
        intro x y
        have hU_cd := contDiff_bdyLayerTerm hcb hb_cd hf_cd hX_cd hY_cd j
        have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦
            bdyLayerTerm cb b f X Y j (p.1 / ε, p.2) :=
          hU_cd.comp ((contDiff_fst.div_const ε).prodMk contDiff_snd)
        rw [planarIteratedPartial_succ_left hcomp_cd m' 0 x y, planarPartialX_def,
          show (fun t ↦ planarIteratedPartial m' 0 (fun p : ℝ × ℝ ↦
            bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) t y) = fun t ↦ (ε⁻¹) ^ m' *
            planarIteratedPartial m' 0 (bdyLayerTerm cb b f X Y j) (t / ε) y from
            funext fun t ↦ ih t y]
        have hd1 : HasDerivAt (fun t ↦ planarIteratedPartial m' 0 (bdyLayerTerm cb b f X Y j) t y)
            (planarIteratedPartial (m' + 1) 0 (bdyLayerTerm cb b f X Y j) (x / ε) y) (x / ε) := by
          rw [planarIteratedPartial_succ_left hU_cd m' 0 (x / ε) y, planarPartialX_def]
          exact (((contDiff_planarIteratedPartial hU_cd m' 0).comp
            (contDiff_id.prodMk contDiff_const)).differentiable (by decide) (x / ε)).hasDerivAt
        have hd2 : HasDerivAt (fun t : ℝ ↦ t / ε) (ε⁻¹) x := by
          simpa using (hasDerivAt_id x).div_const ε
        have hdc := ((hd1.comp x hd2).const_mul ((ε⁻¹) ^ m')).deriv
        simpa only [Function.comp_apply, smul_eq_mul] using
          hdc.trans (by rw [pow_succ']; ring)
  have hterm_scale : ∀ j : ℕ,
      planarIteratedPartial m q (fun p : ℝ × ℝ ↦ ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2))
        ρ θ =
      ε ^ j * (ε⁻¹) ^ m * planarIteratedPartial m q (bdyLayerTerm cb b f X Y j) (ρ / ε) θ := by
    intro j
    have hU_cd := contDiff_bdyLayerTerm hcb hb_cd hf_cd hX_cd hY_cd j
    have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦
        bdyLayerTerm cb b f X Y j (p.1 / ε, p.2) :=
      hU_cd.comp ((contDiff_fst.div_const ε).prodMk contDiff_snd)
    rw [planarIteratedPartial_const_mul (ε ^ j)
        (fun p : ℝ × ℝ ↦ bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) m q ρ θ,
      ← iteratedDeriv_snd_planarIteratedPartial_fst hcomp_cd m q ρ θ,
      ← iteratedDeriv_snd_planarIteratedPartial_fst hU_cd m q (ρ / ε) θ,
      show (fun s ↦ planarIteratedPartial m 0 (fun p : ℝ × ℝ ↦
        bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) ρ s) = fun s ↦ (ε⁻¹) ^ m *
        planarIteratedPartial m 0 (bdyLayerTerm cb b f X Y j) (ρ / ε) s from
        funext fun s ↦ hscale_m j m ρ s,
      iteratedDeriv_const_mul_field]; ring
  rw [hsum_partial m q ρ θ]
  have hratio : ∀ j ∈ Finset.range (2 * M + 2),
      ε ^ j * AU ^ j * (j.factorial : ℝ) ≤ ((1 / 2 : ℝ)) ^ j := fun j hj ↦ by
    have hj_lt : j < 2 * M + 2 := Finset.mem_range.mp hj
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep1 : ε ^ (j + 1) * AU ^ (j + 1) * ((j + 1).factorial : ℝ) =
            (ε * AU * ((j + 1 : ℕ) : ℝ)) * (ε ^ j * AU ^ j * (j.factorial : ℝ)) := by
          rw [pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
        have hεj1 : ε * ((j + 1 : ℕ) : ℝ) ≤ K3 :=
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j + 1 ≤ 2 * M + 2 by omega))
            hε.le).trans hεM.le
        have hmul1 : ε * AU * ((j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          calc ε * AU * ((j + 1 : ℕ) : ℝ) = (ε * ((j + 1 : ℕ) : ℝ)) * AU := by ring
            _ ≤ K3 * AU := mul_le_mul_of_nonneg_right hεj1 hAU.le
            _ = 1 / 2 := by dsimp [K3]; field_simp [hAU.ne']
        rw [hstep1, pow_succ']
        exact mul_le_mul hmul1 (ih (Finset.mem_range.mpr (Nat.lt_of_succ_lt hj_lt))
          (Nat.lt_of_succ_lt hj_lt)) (by positivity) (by norm_num)
  have hterm_bd : ∀ j ∈ Finset.range (2 * M + 2),
      |planarIteratedPartial m q (fun p : ℝ × ℝ ↦
        ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) ρ θ| ≤
      (CU * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m * Real.exp (-β * ρ / ε)) *
        ((1 / 2 : ℝ)) ^ j := fun j hj ↦ by
    rw [hterm_scale j, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hε,
      abs_of_pos (inv_pos.mpr hε)]
    have hU := hU_bd j m q (ρ / ε) (div_nonneg hρ hε.le) θ
    rw [show Real.exp (-β * (ρ / ε)) = Real.exp (-β * ρ / ε) from by congr 1; ring] at hU
    calc ε ^ j * (ε⁻¹) ^ m *
          |planarIteratedPartial m q (bdyLayerTerm cb b f X Y j) (ρ / ε) θ|
        ≤ ε ^ j * (ε⁻¹) ^ m * (CU * AU ^ j * (j.factorial : ℝ) * (q.factorial : ℝ) *
            K2 ^ q * K1 ^ m * Real.exp (-β * ρ / ε)) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = (CU * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m * Real.exp (-β * ρ / ε)) *
            (ε ^ j * AU ^ j * (j.factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hratio j hj) (by positivity)
  let B_ser : ℝ := CU * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m * Real.exp (-β * ρ / ε)
  calc |∑ j ∈ Finset.range (2 * M + 2), planarIteratedPartial m q
        (fun p : ℝ × ℝ ↦ ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) ρ θ|
      ≤ ∑ j ∈ Finset.range (2 * M + 2), |planarIteratedPartial m q
          (fun p : ℝ × ℝ ↦ ε ^ j * bdyLayerTerm cb b f X Y j (p.1 / ε, p.2)) ρ θ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 * M + 2), B_ser * ((1 / 2 : ℝ)) ^ j := Finset.sum_le_sum hterm_bd
    _ = B_ser * ∑ j ∈ Finset.range (2 * M + 2), ((1 / 2 : ℝ)) ^ j := by rw [← Finset.mul_sum]
    _ ≤ B_ser * 2 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_le_bl (2 * M + 2)) (by dsimp [B_ser]; positivity)
    _ = 2 * CU * (q.factorial : ℝ) * K2 ^ q * K1 ^ m * (ε⁻¹) ^ m * Real.exp (-β * ρ / ε) := by
        dsimp [B_ser]; ring

end StretchedDerivativeBounds

end PaperLib.SingularReactionDiffusion

end
