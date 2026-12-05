/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.OddPart

/-!
# Conductor-Uniform Logarithmic-Derivative Bounds for Abelian Dirichlet Characters

Unconditional conductor-uniform bounds at `s = 1` for `|(logDeriv χ.LFunction 1).re|` across all
non-principal primitive and imprimitive Dirichlet characters modulo `cond` under
`IsArtinFrobeniusLift` (Davenport, *Multiplicative Number Theory*, 3rd ed., 2000, Ch. 14;
Colmez, *Ann. of Math.* (2) **138** (1993), 625–683).
-/

public section

open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura
open Complex Filter IsDedekindDomain Metric NumberField
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open scoped BigOperators NumberField Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.AbelianLogDeriv

/-! ### 1. De la Vallée Poussin Trigonometric Positivity and Coefficient Optimality -/

/-- Hadamard–de la Vallée Poussin cosine polynomial `3 + 4 cos θ + cos (2θ)`. -/
@[expose] noncomputable def threeFourOneCosine (θ : ℝ) : ℝ := 3 + 4 * Real.cos θ + Real.cos (2 * θ)

/-- Exact double-angle square factorization `threeFourOneCosine θ = 2 * (1 + cos θ)^2`. -/
theorem threeFourOneCosine_eq_sq (θ : ℝ) : threeFourOneCosine θ = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [threeFourOneCosine, Real.cos_two_mul]
  ring

/-- Global nonnegativity `0 ≤ threeFourOneCosine θ` for every real angle `θ`. -/
theorem threeFourOneCosine_nonneg (θ : ℝ) : 0 ≤ threeFourOneCosine θ := by
  rw [threeFourOneCosine_eq_sq]
  positivity

/-- Closed ground evaluations at `0`, `π`, and `π / 2`. -/
theorem threeFourOneCosine_evals : threeFourOneCosine 0 = 8 ∧ threeFourOneCosine Real.pi = 0 ∧
    threeFourOneCosine (Real.pi / 2) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [threeFourOneCosine_eq_sq, Real.cos_zero]
  · norm_num [threeFourOneCosine_eq_sq, Real.cos_pi]
  · norm_num [threeFourOneCosine_eq_sq, Real.cos_pi_div_two]

/-- Unit-circle complex lifting: for `‖z‖ = 1`, `0 ≤ 3 + 4 * z.re + (z ^ 2).re`. -/
theorem three_four_one_unit_nonneg {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  set θ : ℝ := z.arg
  have hz_exp : z = Complex.exp (θ * I) := by
    simpa [hz, θ] using (Complex.norm_mul_exp_arg_mul_I z).symm
  have hz_re : z.re = Real.cos θ := by
    rw [hz_exp, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz2_re : (z ^ 2).re = Real.cos (2 * θ) := by
    have h1 : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
    have hnsq : z.re * z.re + z.im * z.im = 1 := by simpa [Complex.normSq_apply] using h1
    rw [Real.cos_two_mul, ← hz_re, sq, Complex.mul_re]
    linarith
  rw [hz_re, hz2_re]
  exact threeFourOneCosine_nonneg θ

/-- **Constant-Weight Optimality Sharpness**: for `c < 3`, `c + 4 cos π + cos (2π) < 0`. -/
theorem exists_neg_of_const_lt_three {c : ℝ} (hc : c < 3) : ∃ θ : ℝ, c + 4 * Real.cos θ + Real.cos
    (2 * θ) < 0 := by
  refine ⟨Real.pi, ?_⟩
  rw [Real.cos_pi, Real.cos_two_mul, Real.cos_pi]
  linarith

/-- **Linear-Weight Optimality Sharpness**: for `4 < b`, `3 + b cos π + cos (2π) < 0`. -/
theorem exists_neg_of_four_lt_linear {b : ℝ} (hb : 4 < b) : ∃ θ : ℝ, 3 + b * Real.cos θ + Real.cos
    (2 * θ) < 0 := by
  refine ⟨Real.pi, ?_⟩
  rw [Real.cos_pi, Real.cos_two_mul, Real.cos_pi]
  linarith

/-! ### 2. Zero-Free Holomorphic Disks, Borel–Carathéodory, and Landau's Disk Lemma -/

/-- Holomorphic zero-free logarithmic growth certificate on `ball c r₀`. -/
@[expose] def IsZeroFreeLogDisk (g : ℂ → ℂ) (c : ℂ) (r₀ M : ℝ) : Prop :=
  0 < r₀ ∧ 0 < M ∧ DifferentiableOn ℂ g
    (ball c r₀) ∧ (∀ z ∈ ball c r₀, g z ≠ 0) ∧ (∀ z ∈ ball c r₀, ‖g z / g c‖ ≤ Real.exp M)

/-- Concrete ground witness certifying `IsZeroFreeLogDisk Complex.exp 0 1 1`. -/
theorem isZeroFreeLogDisk_exp : IsZeroFreeLogDisk Complex.exp 0 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, Complex.differentiable_exp.differentiableOn,
    fun z _ ↦ Complex.exp_ne_zero z, fun z hz ↦ ?_⟩
  rw [Complex.exp_zero, div_one, Complex.norm_exp, Real.exp_le_exp]
  linarith [mem_ball_zero_iff.mp hz, Complex.re_le_norm z]

private theorem cauchy_deriv_bound {f : ℂ → ℂ} {z : ℂ} {r B : ℝ} (hr : 0 < r) (hf : DifferentiableOn
    ℂ f (closedBall z r)) (hb : ∀ w ∈ sphere z r, ‖f w‖ ≤ B) : ‖deriv f z‖ ≤ B / r := by
  have hnorm_rhs : ‖(2 * Real.pi * I : ℂ) • deriv f z‖ = 2 * Real.pi * ‖deriv f z‖ := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg
      Real.pi_pos.le, norm_I, mul_one]
  have hbound_int : ‖∮ w in C(z, r), (1 / (w - z) ^ 2) • f w‖ ≤ 2 * Real.pi * r * (B / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_dist : ‖w - z‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_dist, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hb w hw) (by positivity)
  rw [hf.deriv_eq_smul_circleIntegral hr, hnorm_rhs,
    show 2 * Real.pi * r * (B / r ^ 2) = 2 * Real.pi * (B / r) by field_simp [hr.ne']] at hbound_int
  exact le_of_mul_le_mul_left hbound_int Real.two_pi_pos

/-- **Borel–Carathéodory Logarithmic-Derivative Bound on a Zero-Free Disk**. -/
theorem norm_logDeriv_of_zeroFreeDisk {g : ℂ → ℂ} {c : ℂ} {r₀ M : ℝ} (hdisk : IsZeroFreeLogDisk g c
    r₀ M) : ∀ z ∈ closedBall c (r₀ / 2), ‖logDeriv g z‖ ≤ 24 * M / r₀ := by
  obtain ⟨hr₀, hM, hg, h0, hb⟩ := hdisk
  have hgc_ne : g c ≠ 0 := h0 c (mem_ball_self hr₀)
  set U : Set ℂ := ball 0 r₀
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U := Metric.contractibleSpace_ball hr₀
    exact SimplyConnectedSpace.ofContractible U
  set G : ℂ → ℂ := fun w ↦ g (c + w) / g c
  have hmem_add : ∀ w ∈ U, c + w ∈ ball c r₀ := fun w hw ↦ by
    simpa [U, mem_ball, dist_eq_norm] using hw
  have hGd : DifferentiableOn ℂ G U := fun w hw ↦
    (((hg (c + w) (hmem_add w hw)).differentiableAt
      (isOpen_ball.mem_nhds (hmem_add w hw))).comp w
      (differentiableAt_id.const_add c) |>.div_const (g c)).differentiableWithinAt
  have hG0 : (0 : ℂ) ∉ G '' U := fun ⟨w, hw, hw0⟩ ↦
    div_ne_zero (h0 (c + w) (hmem_add w hw)) hgc_ne hw0
  obtain ⟨L₀, hL₀d, hL₀exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hGd hG0
  set L : ℂ → ℂ := fun w ↦ L₀ w - L₀ 0
  have hLd : DifferentiableOn ℂ L U := hL₀d.sub_const (L₀ 0)
  have hexpL0 : Complex.exp (L₀ 0) = 1 := by
    simpa [G, div_self hgc_ne] using hL₀exp (mem_ball_self hr₀)
  have hLexp : Set.EqOn (Complex.exp ∘ L) G U := fun w hw ↦ by
    simp only [Function.comp_apply, L, Complex.exp_sub, hexpL0, div_one]
    exact hL₀exp hw
  have hLmaps : Set.MapsTo L U {w : ℂ | w.re ≤ M} := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq]
    rw [← Real.exp_le_exp, ← Complex.norm_exp, show Complex.exp (L w) = G w from hLexp hw]
    exact hb (c + w) (hmem_add w hw)
  have hL_bound : ∀ w ∈ closedBall (0 : ℂ) (3 * r₀ / 4), ‖L w‖ ≤ 6 * M := fun w hw ↦ by
    have hw_norm : ‖w‖ ≤ 3 * r₀ / 4 := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hbc := Complex.borelCaratheodory_zero hM hLd hLmaps hr₀
      (mem_ball_zero_iff.mpr (by linarith)) (sub_self (L₀ 0))
    have hden : r₀ / 4 ≤ r₀ - ‖w‖ := by linarith
    calc ‖L w‖ ≤ 2 * M * ‖w‖ / (r₀ - ‖w‖) := hbc
      _ ≤ 2 * M * (3 * r₀ / 4) / (r₀ / 4) := by gcongr
      _ = 6 * M := by
          field_simp [hr₀.ne']
          ring
  intro z hz
  set w₀ : ℂ := z - c
  have hw₀_norm : ‖w₀‖ ≤ r₀ / 2 := by simpa [w₀, mem_closedBall, dist_eq_norm] using hz
  have hsub_cb : closedBall w₀ (r₀ / 4) ⊆ closedBall 0 (3 * r₀ / 4) := fun w hw ↦ by
    have hw_dist : ‖w - w₀‖ ≤ r₀ / 4 := by simpa [mem_closedBall, dist_eq_norm] using hw
    rw [mem_closedBall, dist_zero_right]
    have htri := norm_add_le (w - w₀) w₀
    rw [sub_add_cancel] at htri
    linarith
  have hsub_U : closedBall (0 : ℂ) (3 * r₀ / 4) ⊆ U := closedBall_subset_ball (by linarith)
  have hderiv_le : ‖deriv L w₀‖ ≤ 24 * M / r₀ :=
    (cauchy_deriv_bound (by positivity : 0 < r₀ / 4) (hLd.mono (hsub_cb.trans hsub_U))
      fun w hw ↦ hL_bound w (hsub_cb (sphere_subset_closedBall hw))).trans_eq (by ring)
  have hw₀U : w₀ ∈ U := hsub_U (hsub_cb (mem_closedBall_self (by positivity)))
  have hcw₀ : c + w₀ = z := by simp [w₀]
  have hgz_ne : g z ≠ 0 := h0 z (by simpa [hcw₀] using hmem_add w₀ hw₀U)
  have hcomp : HasDerivAt (fun w ↦ g (c + w)) (deriv g (c + w₀) * 1) w₀ :=
    (hg (c + w₀) (hmem_add w₀ hw₀U) |>.differentiableAt
      (isOpen_ball.mem_nhds (hmem_add w₀ hw₀U))).hasDerivAt.comp w₀
      ((hasDerivAt_id w₀).const_add c)
  rw [hcw₀, mul_one] at hcomp
  have hlogG : logDeriv G w₀ = logDeriv g z := by
    rw [logDeriv_apply, logDeriv_apply, (hcomp.div_const (g c)).deriv]
    dsimp [G]
    rw [hcw₀]
    field_simp [hgc_ne, hgz_ne]
  rwa [TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLexp hw₀U, hlogG] at hderiv_le

private theorem differentiable_dslope_entire {q : ℂ → ℂ} (hq : Differentiable ℂ q) (ρ : ℂ) :
    Differentiable ℂ (dslope q ρ) := by
  rw [← differentiableOn_univ] at hq ⊢
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hq

private theorem list_prod_norm_ge_pow {L : List ℂ} {z c : ℂ} {R : ℝ} (hz : z ∈ sphere c R) (hL : ∀ ρ
    ∈ L, ρ ∈ closedBall c (R / 3)) : (2 * R / 3) ^ L.length ≤ ‖(L.map (fun ρ ↦ z - ρ)).prod‖ := by
  induction L with
  | nil => simp
  | cons ρ t ih =>
      have hzR : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
      have hρR : ‖ρ - c‖ ≤ R / 3 := by
        simpa [mem_closedBall, dist_eq_norm] using hL ρ List.mem_cons_self
      have hdiff : 2 * R / 3 ≤ ‖z - ρ‖ := by
        have htri := norm_sub_norm_le (z - c) (ρ - c)
        rw [show (z - c) - (ρ - c) = z - ρ by ring, hzR] at htri
        linarith
      simp only [List.length_cons, List.map_cons, List.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul hdiff (ih fun ρ' hρ' ↦ hL ρ' (List.mem_cons_of_mem ρ hρ'))
        (pow_nonneg (by linarith [norm_nonneg (ρ - c)]) _) (norm_nonneg _)

private theorem list_prod_norm_le_pow {L : List ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hL : ∀ ρ ∈ L, ρ ∈
    closedBall c (R / 3)) : ‖(L.map (fun ρ ↦ c - ρ)).prod‖ ≤ (R / 3) ^ L.length := by
  induction L with
  | nil => simp
  | cons ρ t ih =>
      have hρR : ‖c - ρ‖ ≤ R / 3 := by
        rw [norm_sub_rev]
        simpa [mem_closedBall, dist_eq_norm] using hL ρ List.mem_cons_self
      simp only [List.length_cons, List.map_cons, List.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul hρR (ih fun ρ' hρ' ↦ hL ρ' (List.mem_cons_of_mem ρ hρ'))
        (norm_nonneg _) (by positivity)

private theorem factor_quotient_bound {g q : ℂ → ℂ} {L : List ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg_ne : g c ≠ 0) (hq : Differentiable ℂ q) (hb : ∀ z ∈ sphere c R, ‖g z‖ ≤ ‖g c‖ * Real.exp M)
    (hL : ∀ ρ ∈ L, ρ ∈ closedBall c (R / 3))
    (hfac : ∀ z : ℂ, g z = (L.map (fun ρ ↦ z - ρ)).prod * q z) :
    q c ≠ 0 ∧ (2 : ℝ) ^ L.length ≤ Real.exp M ∧ ∀ z ∈ ball c R, ‖q z / q c‖ ≤ Real.exp M := by
  have hqc_ne : q c ≠ 0 := fun h0 ↦ hg_ne (by rw [hfac c, h0, mul_zero])
  have hqc_pos : 0 < ‖q c‖ := norm_pos_iff.mpr hqc_ne
  have hgc_le : ‖g c‖ ≤ (R / 3) ^ L.length * ‖q c‖ := by
    rw [hfac c, norm_mul]
    exact mul_le_mul_of_nonneg_right (list_prod_norm_le_pow hR hL) hqc_pos.le
  have hqsphere : ∀ z ∈ sphere c R, ‖q z‖ ≤ ‖q c‖ * Real.exp M / (2 : ℝ) ^ L.length := fun z hz ↦ by
    have hmul : (2 * R / 3) ^ L.length * ‖q z‖ ≤ ((R / 3) ^ L.length * ‖q c‖) * Real.exp M :=
      calc (2 * R / 3) ^ L.length * ‖q z‖
          ≤ ‖(L.map (fun ρ ↦ z - ρ)).prod‖ * ‖q z‖ :=
            mul_le_mul_of_nonneg_right (list_prod_norm_ge_pow hz hL) (norm_nonneg _)
        _ = ‖g z‖ := by rw [hfac z, norm_mul]
        _ ≤ ‖g c‖ * Real.exp M := hb z hz
        _ ≤ ((R / 3) ^ L.length * ‖q c‖) * Real.exp M :=
            mul_le_mul_of_nonneg_right hgc_le (Real.exp_pos M).le
    have h2R : (2 * R / 3) ^ L.length = (2 : ℝ) ^ L.length * (R / 3) ^ L.length := by
      rw [← mul_pow]
      ring_nf
    refine ((le_div_iff₀' (pow_pos (by positivity : 0 < 2 * R / 3) L.length)).mpr hmul).trans_eq ?_
    rw [h2R]
    field_simp [pow_ne_zero L.length (by positivity : R / 3 ≠ 0)]
  have hqball : ∀ z ∈ ball c R, ‖q z‖ ≤ ‖q c‖ * Real.exp M / (2 : ℝ) ^ L.length := fun z hz ↦
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      ⟨hq.differentiableOn, hq.continuous.continuousOn⟩
      (fun w hw ↦ hqsphere w (Metric.frontier_ball_subset_sphere hw)) (subset_closure hz)
  have h1 := (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) L.length)).mp
    (hqball c (mem_ball_self hR))
  refine ⟨hqc_ne, le_of_mul_le_mul_left (by linarith) hqc_pos, fun z hz ↦ ?_⟩
  rw [norm_div, div_le_iff₀ hqc_pos]
  exact (hqball z hz).trans ((div_le_div_of_nonneg_left (by positivity) zero_lt_one
    (one_le_pow₀ (by norm_num))).trans_eq (by ring))

private theorem exists_zero_free_factorization_aux {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hg_ne
    : g c ≠ 0) (hb : ∀ z ∈ sphere c R, ‖g z‖ ≤ ‖g c‖ * Real.exp M) : ∀ (n : ℕ) (L₀ : List ℂ) (q₀ : ℂ
    → ℂ), Differentiable ℂ q₀ → (∀ ρ ∈ L₀, ρ ∈ closedBall c (R / 3)) →
      (∀ z : ℂ, g z = (L₀.map (fun ρ ↦ z - ρ)).prod * q₀ z) →
      Nat.floor (Real.exp M) + 1 ≤ L₀.length + n →
      ∃ (L : List ℂ) (q : ℂ → ℂ), Differentiable ℂ q ∧ (∀ ρ ∈ L, ρ ∈ closedBall c (R / 3)) ∧
        (∀ z ∈ closedBall c (R / 3), q z ≠ 0) ∧
        (∀ z : ℂ, g z = (L.map (fun ρ ↦ z - ρ)).prod * q z) := by
  intro n
  induction n with
  | zero =>
      intro L₀ q₀ hq₀ hL₀ hfac hlen
      exfalso
      have ⟨_, h2pow, _⟩ := factor_quotient_bound hR hg_ne hq₀ hb hL₀ hfac
      have hpow : ∀ m : ℕ, (m : ℝ) < (2 : ℝ) ^ m := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih =>
            rw [Nat.cast_succ, pow_succ]
            linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
      have hlt_exp : Real.exp M < ((Nat.floor (Real.exp M) + 1 : ℕ) : ℝ) := by
        simpa using Nat.lt_floor_add_one (Real.exp M)
      have hle_len : ((Nat.floor (Real.exp M) + 1 : ℕ) : ℝ) ≤ (L₀.length : ℝ) := by
        exact_mod_cast (by omega : Nat.floor (Real.exp M) + 1 ≤ L₀.length)
      linarith [hpow L₀.length]
  | succ n ih =>
      intro L₀ q₀ hq₀ hL₀ hfac hlen
      by_cases hzf : ∀ z ∈ closedBall c (R / 3), q₀ z ≠ 0
      · exact ⟨L₀, q₀, hq₀, hL₀, hzf, hfac⟩
      · push Not at hzf
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hzf
        have hlen' : Nat.floor (Real.exp M) + 1 ≤ (ρ :: L₀).length + n := by
          simp only [List.length_cons]
          omega
        refine ih (ρ :: L₀) (dslope q₀ ρ) (differentiable_dslope_entire hq₀ ρ)
          (fun r hr ↦ (List.mem_cons.mp hr).elim (· ▸ hρ_mem) (hL₀ r)) (fun z ↦ ?_) hlen'
        have h := sub_smul_dslope q₀ ρ z
        rw [smul_eq_mul, hρ_zero, sub_zero] at h
        simp only [List.map_cons, List.prod_cons]
        rw [mul_comm (z - ρ), mul_assoc, h, ← hfac z]

private theorem logDeriv_list_prod_mul {L : List ℂ} {q : ℂ → ℂ} {c : ℂ} (hq : Differentiable ℂ q)
    (hqc : q c ≠ 0) (hL : ∀ ρ ∈ L, c - ρ ≠ 0) :
    logDeriv (fun z ↦ (L.map (fun ρ ↦ z - ρ)).prod * q z) c =
      (L.map (fun ρ ↦ (c - ρ)⁻¹)).sum + logDeriv q c := by
  induction L with
  | nil => simp
  | cons ρ t ih =>
      have hρ_ne : c - ρ ≠ 0 := hL ρ List.mem_cons_self
      have ht_ne : ∀ r ∈ t, c - r ≠ 0 := fun r hr ↦ hL r (List.mem_cons_of_mem ρ hr)
      have ht_prod_ne : (t.map (fun r ↦ c - r)).prod ≠ 0 := fun hp0 ↦ by
        obtain ⟨r, hr, hr0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hp0)
        exact ht_ne r hr hr0
      have ht_diff : Differentiable ℂ (fun z ↦ (t.map (fun r ↦ z - r)).prod * q z) := by
        refine Differentiable.mul ?_ hq
        clear ih hL ht_ne ht_prod_ne
        induction t with
        | nil => simp
        | cons r _ iht => exact (differentiable_id.sub_const r).mul iht
      have hrew : (fun z ↦ ((ρ :: t).map (fun r ↦ z - r)).prod * q z) =
          fun z ↦ (z - ρ) * ((t.map (fun r ↦ z - r)).prod * q z) :=
        funext fun _ ↦ by simp [mul_assoc]
      rw [hrew, logDeriv_fun_mul (f := fun z ↦ z - ρ)
        (g := fun z ↦ (t.map (fun r ↦ z - r)).prod * q z) c hρ_ne (mul_ne_zero ht_prod_ne hqc)
        (differentiableAt_id.sub_const ρ) (ht_diff c), ih ht_ne]
      have hld_lin : logDeriv (fun z ↦ z - ρ) c = (c - ρ)⁻¹ := by
        rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
      simp [hld_lin, add_assoc]

/-- **Landau's Logarithmic-Derivative Disk Inequality at the Center**. -/
theorem landau_neg_re_logDeriv_center {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (hg :
    Differentiable ℂ g) (hg_ne : g c ≠ 0) (hzeros_left : ∀ ρ : ℂ, g ρ = 0 → ρ.re ≤ c.re) (hb : ∀ z ∈
    sphere c R, ‖g z‖ ≤ ‖g c‖ * Real.exp M) : ((-logDeriv g c).re ≤ 72 * M / R) ∧ (∀ ρ₀ ∈ closedBall
    c (R / 3), g ρ₀ = 0 → (-logDeriv g c).re ≤ -((c - ρ₀)⁻¹).re + 72 * M / R) := by
  obtain ⟨L, q, hq, hL_ball, hq_zf, hfac⟩ := exists_zero_free_factorization_aux hR hg_ne hb
    (Nat.floor (Real.exp M) + 1) [] g hg (fun _ h ↦ False.elim (List.not_mem_nil h))
    (fun _ ↦ by simp) (by simp)
  have ⟨hqc_ne, _, hq_div⟩ := factor_quotient_bound hR hg_ne hq hb hL_ball hfac
  have hL_zero : ∀ ρ ∈ L, g ρ = 0 := fun ρ hρ ↦ by
    rw [hfac ρ, List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩), zero_mul]
  have hL_ne : ∀ ρ ∈ L, c - ρ ≠ 0 := fun ρ hρ h0 ↦ hg_ne ((sub_eq_zero.mp h0).symm ▸ hL_zero ρ hρ)
  have hsub_nn : ∀ M_l : List ℂ, (∀ ρ ∈ M_l, ρ ∈ L) →
      0 ≤ (M_l.map (fun ρ ↦ ((c - ρ)⁻¹).re)).sum := fun M_l hM_l ↦
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
      rw [Complex.inv_re]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      rw [Complex.sub_re]
      linarith [hzeros_left ρ (hL_zero ρ (hM_l ρ hρ))]
  have hq_disk : IsZeroFreeLogDisk q c (R / 3) M :=
    ⟨by positivity, hM, hq.differentiableOn, fun z hz ↦ hq_zf z (ball_subset_closedBall hz),
      fun z hz ↦ hq_div z (ball_subset_ball (by linarith) hz)⟩
  have hq_re_le : (-logDeriv q c).re ≤ 72 * M / R := by
    have h1 := Complex.re_le_norm (-logDeriv q c)
    rw [norm_neg] at h1
    exact h1.trans ((norm_logDeriv_of_zeroFreeDisk hq_disk c
      (mem_closedBall_self (by positivity))).trans_eq (by ring))
  have hsum_re : ((L.map (fun ρ ↦ (c - ρ)⁻¹)).sum).re = (L.map (fun ρ ↦ ((c - ρ)⁻¹).re)).sum := by
    have haux : ∀ S_l : List ℂ, S_l.sum.re = (S_l.map Complex.re).sum := fun S_l ↦ by
      induction S_l with
      | nil => simp
      | cons _ _ iht => simp [iht]
    rw [haux, List.map_map]
    rfl
  have hneg_ld : (-logDeriv g c).re =
      -(L.map (fun ρ ↦ ((c - ρ)⁻¹).re)).sum + (-logDeriv q c).re := by
    rw [funext hfac, logDeriv_list_prod_mul hq hqc_ne hL_ne, neg_add, Complex.add_re,
      Complex.neg_re, hsum_re]
  refine ⟨by linarith [hsub_nn L fun _ h ↦ h], fun ρ₀ hρ₀_mem hρ₀_zero ↦ ?_⟩
  have hprod0 : (L.map (fun ρ ↦ ρ₀ - ρ)).prod = 0 := by
    have h0 := hfac ρ₀
    rw [hρ₀_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right (hq_zf ρ₀ hρ₀_mem)
  obtain ⟨r, hr, hr0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0)
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem (sub_eq_zero.mp hr0 ▸ hr)
  rw [hneg_ld, show ((L₁ ++ ρ₀ :: L₂).map (fun ρ ↦ ((c - ρ)⁻¹).re)).sum =
    (L₁.map (fun ρ ↦ ((c - ρ)⁻¹).re)).sum + ((c - ρ₀)⁻¹).re +
      (L₂.map (fun ρ ↦ ((c - ρ)⁻¹).re)).sum by simp [add_assoc]]
  linarith [hsub_nn L₁ fun ρ hρ ↦ by simp [hρ], hsub_nn L₂ fun ρ hρ ↦ by simp [hρ]]

/-! ### 3. Hadamard–de la Vallée Poussin Bound for Complex Non-Quadratic Characters -/

private theorem char_partial_sum_norm_le {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠
    1) (n : ℕ) : ‖∑ k ∈ Finset.range n, ψ (k + 1 : ℕ)‖ ≤ f := by
  set S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range m, ψ (k + 1 : ℕ)
  have hrange_zero : ∑ k ∈ Finset.range f, ψ (k : ℕ) = 0 := by
    rw [← ψ.sum_eq_zero_of_ne_one hψ]
    exact (Finset.sum_bij (fun (j : ZMod f) _ ↦ j.val)
      (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j)) (fun _ _ _ _ h ↦ ZMod.val_injective f h)
      (fun b hb ↦ ⟨(b : ZMod f), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩)
      (fun _ _ ↦ by simp)).symm
  have hper_S : ∀ m : ℕ, S (m + f) = S m := fun m ↦ by
    induction m with
    | zero =>
        have h12 : (∑ k ∈ Finset.range f, ψ (k + 1 : ℕ)) + ψ (0 : ℕ) =
            (∑ k ∈ Finset.range f, ψ (k : ℕ)) + ψ (f : ℕ) :=
          (Finset.sum_range_succ' (fun k ↦ ψ (k : ℕ)) f).symm.trans
            (Finset.sum_range_succ (fun k ↦ ψ (k : ℕ)) f)
        have hp0 : ψ (f : ℕ) = ψ (0 : ℕ) := by simp
        rw [hrange_zero, zero_add, hp0] at h12
        dsimp only [S]
        rw [Nat.zero_add, Finset.sum_range_zero]
        exact add_right_cancel (h12.trans (zero_add (ψ (0 : ℕ))).symm)
    | succ m ih =>
        dsimp only [S] at ih ⊢
        rw [Nat.succ_add, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        simp
  have hmod_S : ∀ r q : ℕ, S (r + f * q) = S r := fun r q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper_S, ih]
  change ‖S n‖ ≤ f
  conv_lhs => rw [← Nat.mod_add_div n f, hmod_S]
  calc ‖S (n % f)‖ ≤ ∑ k ∈ Finset.range (n % f), ‖ψ (k + 1 : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n % f), (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ ψ.norm_le_one _
    _ = ((n % f : ℕ) : ℝ) := by simp
    _ ≤ (f : ℝ) := by exact_mod_cast (Nat.mod_lt n (NeZero.pos f)).le

private theorem norm_cpow_nat_succ_sub_le {w : ℂ} (hw : 0 < w.re) (n : ℕ) : ‖((n + 1 : ℕ) : ℂ) ^
    (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ)
  set b : ℝ := ((n + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    exact_mod_cast Nat.le_succ (n + 1)
  have hsub : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hnw : -w ≠ 0 := neg_ne_zero.mpr fun h0 ↦ by simp [h0] at hw
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) t :=
    fun t ht ↦ hasDerivAt_ofReal_cpow_const (ha_pos.trans_le ht.1).ne' hnw
  have hbound : ∀ t ∈ Set.Icc a b, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * a ^ (-w.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [sub_re, neg_re, one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    rw [show -w.re - 1 = -(w.re + 1) by ring, Real.rpow_neg ht_pos.le, Real.rpow_neg ha_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _)
      (Real.rpow_le_rpow ha_pos.le ht.1 (by linarith))
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun t ht ↦ (hderiv t ht).differentiableAt)
    (fun t ht ↦ (hderiv t ht).deriv.symm ▸ hbound t ht)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a), hsub, mul_one, norm_sub_rev]
    at hmvt
  simpa [a, b] using hmvt

private theorem norm_LFunction_le_of_re_ge_quarter : ∃ C_box : ℝ, 1 ≤ C_box ∧ ∀ {f : ℕ} [NeZero f]
    {ψ : DirichletCharacter ℂ f} (_hψ : ψ ≠ 1) {s : ℂ} (_hs : 1 / 4 ≤ s.re), ‖ψ.LFunction s‖ ≤ C_box
    * (1 + ‖s‖) * (f : ℝ) := by
  have hs98 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(9 / 8 : ℝ))) := by
    simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum_98 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) :=
    (summable_nat_add_iff 1).mpr hs98
  set C_box : ℝ := 1 + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))
  refine ⟨C_box, le_add_of_nonneg_right (tsum_nonneg fun _ ↦ by positivity),
    fun {f} _ {ψ} hψ {s} hs ↦ ?_⟩
  set S : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.range m, ψ (k + 1 : ℕ)
  have hS_le : ∀ m : ℕ, ‖S m‖ ≤ f := char_partial_sum_norm_le hψ
  set F : ℕ → ℂ → ℂ := fun n w ↦
    S (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))
  set R : ℝ := ‖s‖ + 3
  set U : Set ℂ := {w : ℂ | 1 / 8 < w.re} ∩ ball 0 R
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hU_pre : IsPreconnected U := ((convex_halfSpace_re_gt (1 / 8)).inter (convex_ball 0
    R)).isPreconnected
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n ↦ by
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hd1 : Differentiable ℂ (fun w : ℂ ↦ ((n + 1 : ℕ) : ℂ) ^ (-w)) :=
      fun _ ↦ differentiableAt_id.neg.const_cpow (.inl hn1)
    have hd2 : Differentiable ℂ (fun w : ℂ ↦ ((n + 2 : ℕ) : ℂ) ^ (-w)) :=
      fun _ ↦ differentiableAt_id.neg.const_cpow (.inl hn2)
    exact ((hd1.sub hd2).const_mul (S (n + 1))).differentiableOn
  have hF_term_le : ∀ (n : ℕ) {w : ℂ}, 1 / 8 < w.re →
      ‖F n w‖ ≤ (f : ℝ) * ‖w‖ * ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := fun n {w} hw0 ↦ by
    dsimp [F]
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hS_le (n + 1)) ((norm_cpow_nat_succ_sub_le (by linarith) n).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg w))) (norm_nonneg _) (Nat.cast_nonneg f)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n) (by linarith)
  have hF_le_U : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖F n w‖ ≤ (f : ℝ) * R * ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := fun n w hw ↦ by
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw.2).le
    exact (hF_term_le n hw.1).trans (by gcongr)
  have hG_diff : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, F n w) U :=
    Complex.differentiableOn_tsum_of_summable_norm (hsum_98.mul_left ((f : ℝ) * R))
      hF_diff hU_open hF_le_U
  have heq_gt_one : ∀ w : ℂ, 1 < w.re → ψ.LFunction w = ∑' n : ℕ, F n w := fun w hw ↦ by
    rw [ψ.LFunction_eq_LSeries hw]
    have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, ψ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-w) =
        (∑ k ∈ Finset.range N, F k w) + S N * ((N + 1 : ℕ) : ℂ) ^ (-w) := fun N ↦ by
      induction N with
      | zero => simp [S]
      | succ N ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          dsimp [F]
          rw [show S (N + 1) = S N + ψ (N + 1 : ℕ) from Finset.sum_range_succ _ N]
          ring
    have hF_sum : Summable (fun n : ℕ ↦ F n w) := Summable.of_norm_bounded
      (hsum_98.mul_left ((f : ℝ) * ‖w‖)) fun n ↦ hF_term_le n (by linarith)
    have hrem_zero : Tendsto (fun N : ℕ ↦ S N * ((N + 1 : ℕ) : ℂ) ^ (-w)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ ↦ (f : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-w.re))
        (fun N ↦ ?_) ?_
      · rw [norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.succ_pos N), neg_re]
        exact mul_le_mul_of_nonneg_right (hS_le N) (by positivity)
      · rw [show (0 : ℝ) = (f : ℝ) * 0 by ring]
        exact Tendsto.const_mul (f : ℝ) ((tendsto_rpow_neg_atTop (by linarith)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have h1 : HasSum (fun k : ℕ ↦ LSeries.term (ψ ·) w (k + 1))
        (LSeries (ψ ·) w - ∑ i ∈ Finset.range 1, LSeries.term (ψ ·) w i) :=
      (hasSum_nat_add_iff' 1).mpr (DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hw).hasSum
    rw [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h1
    have hterm : ∀ k : ℕ, LSeries.term (ψ ·) w (k + 1) =
        ψ (k + 1 : ℕ) * ((k + 1 : ℕ) : ℂ) ^ (-w) := fun k ↦ by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), Complex.cpow_neg, div_eq_mul_inv]
    have hlhs := (h1.congr_fun fun k ↦ (hterm k).symm).tendsto_sum_nat
    have hrhs : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, F k w) + S N * ((N + 1 : ℕ) : ℂ) ^ (-w))
        atTop (𝓝 (∑' k : ℕ, F k w)) := by simpa using hF_sum.hasSum.tendsto_sum_nat.add hrem_zero
    exact tendsto_nhds_unique hlhs (hrhs.congr fun N ↦ (htele N).symm)
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, mem_ball_zero_iff.mpr (by
    dsimp [R]
    linarith [norm_nonneg s, show ‖(2 : ℂ)‖ = 2 by norm_num])⟩
  have hsU : s ∈ U := ⟨show (1 : ℝ) / 8 < s.re by linarith, mem_ball_zero_iff.mpr (by
    dsimp [R]
    linarith)⟩
  have heq_s : ψ.LFunction s = ∑' n : ℕ, F n s := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((ψ.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hU_open) (hG_diff.analyticOnNhd
    hU_open) hU_pre h2U
      (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (2 : ℂ) ∈ {b : ℂ | (1 : ℝ) < b.re} by simp)] with w hw
        exact heq_gt_one w hw) hsU
  have hFs_le : ∀ n : ℕ, ‖F n s‖ ≤ (f : ℝ) * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) :=
    fun n ↦ hF_term_le n (by linarith)
  have hdom := hsum_98.mul_left ((f : ℝ) * ‖s‖)
  rw [heq_s]
  calc ‖∑' n : ℕ, F n s‖ ≤ ∑' n : ℕ, ‖F n s‖ :=
        norm_tsum_le_tsum_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFs_le)
    _ ≤ ∑' n : ℕ, (f : ℝ) * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) :=
        (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFs_le).tsum_le_tsum hFs_le hdom
    _ = ((f : ℝ) * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := tsum_mul_left
    _ ≤ C_box * (1 + ‖s‖) * (f : ℝ) := by
        have hT : 0 ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) :=
          tsum_nonneg fun _ ↦ by positivity
        dsimp [C_box]
        nlinarith [hT, Nat.cast_nonneg (α := ℝ) f, norm_nonneg s]

private theorem norm_LFunction_one_add_ge : ∃ c_ζ : ℝ, 0 < c_ζ ∧ ∀ {f : ℕ} [NeZero f] (ψ :
    DirichletCharacter ℂ f) {η : ℝ} (_hη₀ : 0 < η) (_hη₁ : η ≤ 1) (t : ℝ), c_ζ * η ≤ ‖ψ.LFunction (1
    + η + I * t)‖ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 1 2)
    (continuous_norm.comp ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous.comp
      Complex.continuous_ofReal)).continuousOn
  set C_ζ : ℝ := max B 1
  have hC_pos : 0 < C_ζ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine ⟨C_ζ⁻¹, inv_pos.mpr hC_pos, fun {f} _ ψ {η} hη₀ hη₁ t ↦ ?_⟩
  set s : ℂ := 1 + η + I * t
  have hs_re : s.re = 1 + η := by simp [s]
  have hs_gt : 1 < s.re := by linarith
  have hx_gt : 1 < 1 + η := by linarith
  rw [ψ.LFunction_eq_LSeries hs_gt, ← DirichletCharacter.LSeries_eq_exp_LSeries ψ hs_gt,
    Complex.norm_exp]
  set gψ : ℕ → ℂ := fun n ↦ ψ n * ArithmeticFunction.vonMangoldt n / Real.log n
  have hterm_le : ∀ n : ℕ, ‖LSeries.term gψ s n‖ ≤
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + η) * Real.log n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      dsimp [gψ]
      rw [norm_div, norm_div, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), hs_re,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg n), div_div,
        mul_comm (Real.log (n : ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
        (ψ.norm_le_one n)) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (Real.log_natCast_nonneg n))
  have hsum_rhs : Summable
      (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + η) * Real.log n)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_natCast_nonneg n)))
      (fun n ↦ ?_) (Real.summable_nat_rpow_inv.mpr hx_gt)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Real.zero_rpow (by linarith : 1 + η ≠ 0)]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        exact (div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (mul_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_pos.le)).trans_eq
          (by field_simp [hlog_pos.ne'])
  have hnorm_LS : ‖LSeries gψ s‖ ≤ Real.log (riemannZeta ((1 + η : ℝ) : ℂ)).re := by
    rw [log_riemannZeta_eq hx_gt]
    exact (norm_tsum_le_tsum_norm (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)).trans
      ((hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum hterm_le hsum_rhs)
  have hzeta_pos : 0 < (riemannZeta ((1 + η : ℝ) : ℂ)).re := riemannZeta_re_pos_of_one_lt hx_gt
  have hzeta_inv_le : ((riemannZeta ((1 + η : ℝ) : ℂ)).re)⁻¹ ≤ Real.exp ((LSeries gψ s).re) := by
    rw [← Real.exp_log (inv_pos.mpr hzeta_pos), Real.log_inv, Real.exp_le_exp]
    linarith [Complex.abs_re_le_norm (LSeries gψ s), neg_abs_le (LSeries gψ s).re]
  have hzeta_le : η * (riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ C_ζ := by
    have h1 := hB (1 + η) ⟨by linarith, by linarith⟩
    dsimp only [Function.comp_apply] at h1
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    have hne1 : ((1 + η : ℝ) : ℂ) ≠ 1 := fun h ↦ by
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
    have htriv_eq : DirichletCharacter.LFunctionTrivChar₁ 1 ((1 + η : ℝ) : ℂ) =
        (η : ℂ) * riemannZeta ((1 + η : ℝ) : ℂ) := by
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hne1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
      push_cast
      ring
    rw [htriv_eq, norm_mul, Complex.norm_of_nonneg hη₀.le] at h1
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hη₀.le).trans (h1.trans (le_max_left B
      1))
  have hinv_ge : C_ζ⁻¹ * η ≤ ((riemannZeta ((1 + η : ℝ) : ℂ)).re)⁻¹ := by
    rw [inv_mul_eq_div, div_le_iff₀ hC_pos, le_inv_mul_iff₀ hzeta_pos, mul_comm]
    exact hzeta_le
  exact hinv_ge.trans hzeta_inv_le

private theorem neg_logDeriv_trivChar_near_one (cond : ℕ) [NeZero cond] : ∃ C_t : ℝ, 0 ≤ C_t ∧ ∀ {η
    : ℝ} (_hη₀ : 0 < η) (_hη₁ : η ≤ 1), ‖(-logDeriv (1 : DirichletCharacter ℂ cond).LFunction ((1 +
    η : ℝ) : ℂ)) - (η : ℂ)⁻¹‖ ≤ C_t := by
  set F₁ : ℂ → ℂ := fun s ↦
    -deriv (DirichletCharacter.LFunctionTrivChar₁ cond) s /
      DirichletCharacter.LFunctionTrivChar₁ cond s
  have hcont_F₁ : ContinuousOn (fun x : ℝ ↦ ‖F₁ (x : ℂ)‖) (Set.Icc 1 2) := by
    refine continuous_norm.continuousOn.comp
      ((DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ cond).comp
        Complex.continuous_ofReal.continuousOn fun x hx ↦ ?_) (Set.mapsTo_univ _ _)
    rcases eq_or_ne (x : ℂ) 1 with h1 | hne1
    · exact Or.inl h1
    · exact Or.inr (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hne1)
        (by simpa using hx.1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_F₁
  refine ⟨max B 0, le_max_right B 0, fun {η} hη₀ hη₁ ↦ ?_⟩
  set s : ℂ := ((1 + η : ℝ) : ℂ)
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp [s] at hre
    linarith
  have hL_ne : DirichletCharacter.LFunctionTrivChar cond s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne1) (by simp [s, hη₀.le])
  have hs_sub : s - 1 = (η : ℂ) := by
    dsimp [s]
    push_cast
    ring
  have hrel : -logDeriv (1 : DirichletCharacter ℂ cond).LFunction s - (η : ℂ)⁻¹ = F₁ s := by
    dsimp [F₁]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one cond hs_ne1,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
      DirichletCharacter.LFunctionTrivChar, logDeriv_apply, ← hs_sub]
    field_simp [sub_ne_zero.mpr hs_ne1, hL_ne]
    ring
  rw [hrel]
  have hnorm := hB (1 + η) ⟨by linarith, by linarith⟩
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hnorm
  exact hnorm.trans (le_max_left B 0)

private theorem re_neg_logDeriv_riemannZeta_le : ∃ C_ζ1 : ℝ, 0 ≤ C_ζ1 ∧ ∀ {η : ℝ} (_hη₀ : 0 < η)
    (_hη₁ : η ≤ 1), (-logDeriv riemannZeta (1 + η)).re ≤ η⁻¹ + C_ζ1 := by
  obtain ⟨C_t, hC_t, hb⟩ := neg_logDeriv_trivChar_near_one 1
  refine ⟨C_t, hC_t, fun {η} hη₀ hη₁ ↦ ?_⟩
  have h1 := hb hη₀ hη₁
  rw [DirichletCharacter.LFunction_modOne_eq] at h1
  have hre := (Complex.re_le_norm _).trans h1
  simp only [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_add,
    Complex.ofReal_one] at hre
  linarith

private theorem three_four_one_neg_re_logDeriv_nonneg {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ
    f) {η : ℝ} (hη : 0 < η) (γ : ℝ) : 0 ≤ 3 * (-logDeriv riemannZeta (1 + η)).re + 4 * (-logDeriv
    ψ.LFunction (1 + η + I * γ)).re + (-logDeriv (ψ ^ 2).LFunction (1 + η + 2 * I * γ)).re := by
  set s₀ : ℂ := 1 + η
  set s₁ : ℂ := 1 + η + I * γ
  set s₂ : ℂ := 1 + η + 2 * I * γ
  have hs₀ : 1 < s₀.re := by simp [s₀, hη]
  set vΛ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
  have hld_char : ∀ (ϕ : DirichletCharacter ℂ f) {w : ℂ}, 1 < w.re →
      -logDeriv ϕ.LFunction w = LSeries ((fun n : ℕ ↦ ϕ n) * vΛ) w := fun ϕ {w} hw ↦ by
    rw [logDeriv_apply, ← neg_div, ϕ.deriv_LFunction_eq_deriv_LSeries hw, ϕ.LFunction_eq_LSeries hw,
      (DirichletCharacter.LSeries_twist_vonMangoldt_eq ϕ hw).symm]
  have hs₁ : 1 < s₁.re := by simp [s₁, hη]
  have hs₂ : 1 < s₂.re := by simp [s₂, hη]
  rw [show -logDeriv riemannZeta s₀ = LSeries vΛ s₀ by
      rw [logDeriv_apply, ← neg_div,
        (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs₀).symm],
    hld_char ψ hs₁, hld_char (ψ ^ 2) hs₂]
  have hS₀ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs₀
  have hS₁ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs₁
  have hS₂ := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (ψ ^ 2) hs₂
  have hS₀_re := (Complex.hasSum_re hS₀.hasSum).summable
  have hS₁_re := (Complex.hasSum_re hS₁.hasSum).summable
  have hS₂_re := (Complex.hasSum_re hS₂.hasSum).summable
  rw [LSeries, LSeries, LSeries, Complex.re_tsum hS₀, Complex.re_tsum hS₁, Complex.re_tsum hS₂, ←
    tsum_mul_left, ← tsum_mul_left, ← (hS₀_re.mul_left 3).tsum_add (hS₁_re.mul_left 4), ←
    ((hS₀_re.mul_left 3).add (hS₁_re.mul_left 4)).tsum_add hS₂_re]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    set a : ℝ := ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + η)
    have ha_nn : 0 ≤ a := by positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    have hterm₀ : (LSeries.term vΛ s₀ n).re = a := by
      rw [LSeries.term_of_ne_zero hn, show s₀ = ((1 + η : ℝ) : ℂ) by simp [s₀],
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_div,
        Complex.ofReal_re]
    by_cases hu : IsUnit (n : ZMod f)
    · set z : ℂ := ψ n * (n : ℂ) ^ (-(I * γ))
      have hz_norm : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_mul, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one ψ hu.unit, one_mul, ←
          Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      have hterm_c : ∀ (ϕ : DirichletCharacter ℂ f) (t : ℝ),
          LSeries.term ((fun k : ℕ ↦ ϕ k) * vΛ) (1 + η + I * t) n =
            (a : ℂ) * (ϕ n * (n : ℂ) ^ (-(I * t))) := fun ϕ t ↦ by
        have hs_neg : -(1 + (η : ℂ) + I * t) = -((1 + η : ℝ) : ℂ) + -(I * t) := by
          push_cast
          ring
        rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg, hs_neg,
          Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_neg, ← Complex.ofReal_natCast, ←
          Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast]
        dsimp [a, vΛ]
        rw [Real.rpow_neg hn_pos.le]
        push_cast
        ring
      have hs₂_eq : s₂ = 1 + η + I * ((2 * γ : ℝ) : ℂ) := by
        dsimp [s₂]
        push_cast
        ring
      have hz₂_eq : (ψ ^ 2) n * (n : ℂ) ^ (-(I * ((2 * γ : ℝ) : ℂ))) = z ^ 2 := by
        have h2γ : -(I * ((2 * γ : ℝ) : ℂ)) = (2 : ℕ) * -(I * γ) := by
          push_cast
          ring
        rw [h2γ, Complex.cpow_nat_mul, ψ.pow_apply' two_ne_zero]
        dsimp [z]
        ring
      rw [hterm₀, show s₁ = 1 + η + I * γ from rfl, hterm_c ψ γ, hs₂_eq, hterm_c (ψ ^ 2) (2 * γ),
        hz₂_eq]
      simp only [Complex.re_ofReal_mul]
      rw [show 3 * a + 4 * (a * z.re) + a * (z ^ 2).re = a * (3 + 4 * z.re + (z ^ 2).re) by ring]
      exact mul_nonneg ha_nn (three_four_one_unit_nonneg hz_norm)
    · rw [hterm₀, LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.mul_apply,
        Pi.mul_apply, MulChar.map_nonunit ψ hu, MulChar.map_nonunit (ψ ^ 2) hu]
      simp [ha_nn]

/-- **Zero-Free Holomorphic Disk Certificate for Complex Non-Quadratic Characters**. -/
theorem exists_nonquad_zeroFreeDisk : ∃ (K_rad M_scale : ℝ), 8 ≤ K_rad ∧ 0 < M_scale ∧ ∀ {f : ℕ}
    [NeZero f] {ψ : DirichletCharacter ℂ f} (_hψ : ψ ≠ 1) (_hψ2 : ψ ^ 2 ≠ 1),
        let Lf : ℝ := 1 + Real.log (f : ℝ)
        let δ : ℝ := (14 * K_rad * Lf)⁻¹
        IsZeroFreeLogDisk ψ.LFunction (1 + (2 * δ : ℝ)) (4 * δ) (M_scale * Lf) := by
  obtain ⟨C_box, hC_box, h_up⟩ := norm_LFunction_le_of_re_ge_quarter
  obtain ⟨c_ζ, hc_ζ, h_lo⟩ := norm_LFunction_one_add_ge
  obtain ⟨C_ζ1, hC_ζ1, h_zld⟩ := re_neg_logDeriv_riemannZeta_le
  set A₀ : ℝ := 5 * C_box / c_ζ
  have hA₀_pos : 0 < A₀ := by positivity
  set K_rad : ℝ := 4 * (3 * C_ζ1 + 480 * (A₀ + 2000) + 480)
  have hK_ge : 8 ≤ K_rad := by
    dsimp [K_rad]
    linarith
  have hK_pos : 0 < K_rad := by linarith
  set M_scale : ℝ := A₀ * (7 * K_rad) + 1
  refine ⟨K_rad, M_scale, hK_ge, by positivity, fun {f} _ {ψ} hψ hψ2 ↦ ?_⟩
  dsimp only
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast NeZero.pos f
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  set Lf : ℝ := 1 + Real.log (f : ℝ)
  have hLf_ge1 : 1 ≤ Lf := by
    dsimp [Lf]
    linarith
  have hLf_pos : 0 < Lf := by linarith
  set η : ℝ := (K_rad * Lf)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr (by positivity)
  have hη_inv : η⁻¹ = K_rad * Lf := inv_inv (K_rad * Lf)
  have hη_le_eighth : η ≤ 1 / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have h1 : η * (K_rad * Lf) = 1 := inv_mul_cancel₀ (mul_pos hK_pos hLf_pos).ne'
    have h8 : 8 ≤ K_rad * Lf := by nlinarith
    nlinarith
  set M : ℝ := A₀ + Real.log (f : ℝ) + 2000 + η⁻¹ / 2000
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hexp_le : ∀ x : ℝ, x ≤ Real.exp x := fun x ↦ by linarith [Real.add_one_le_exp x]
  have hz_lt1 : ∀ {ϕ : DirichletCharacter ℂ f}, ϕ ≠ 1 → ∀ {ρ : ℂ},
      ϕ.LFunction ρ = 0 → ρ.re < 1 := fun {ϕ} hϕ {ρ} h0 ↦ by
    by_contra hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inl hϕ) (by linarith) h0
  have hratio : ∀ {ϕ : DirichletCharacter ℂ f}, ϕ ≠ 1 → ∀ {r t : ℝ}, 0 < r → r ≤ 1 / 4 → |t| ≤ 2 → ∀
    {z : ℂ}, ‖z - ((1 + r : ℝ) + I * t)‖ ≤ 3 / 4 →
        ‖ϕ.LFunction z‖ ≤ ‖ϕ.LFunction ((1 + r : ℝ) + I * t)‖ * (A₀ * (f : ℝ) * r⁻¹) := by
    intro ϕ hϕ r t hr₀ hr₄ ht z hzc
    set c : ℂ := ((1 + r : ℝ) : ℂ) + I * t
    have hz_re : 1 / 4 ≤ z.re := by
      have hre := (Complex.abs_re_le_norm (z - c)).trans hzc
      simp only [Complex.sub_re, c, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul,
        ofReal_im, sub_zero, add_zero] at hre
      linarith [(abs_le.mp hre).1]
    have hz_norm1 : 1 + ‖z‖ ≤ 5 := by
      have h1 := norm_add_le ((1 + r : ℝ) : ℂ) (I * (t : ℂ))
      rw [Complex.norm_of_nonneg (by positivity), norm_mul, norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] at h1
      have htri := norm_add_le (z - c) c
      rw [sub_add_cancel] at htri
      linarith
    calc ‖ϕ.LFunction z‖ ≤ 5 * C_box * (f : ℝ) := (h_up hϕ hz_re).trans
          ((by gcongr : C_box * (1 + ‖z‖) * f ≤ C_box * 5 * f).trans_eq (by ring))
      _ = (c_ζ * r) * (A₀ * (f : ℝ) * r⁻¹) := by
          dsimp [A₀]
          field_simp [hc_ζ.ne', hr₀.ne']
      _ ≤ ‖ϕ.LFunction c‖ * (A₀ * (f : ℝ) * r⁻¹) := mul_le_mul_of_nonneg_right
          (by simpa [c] using h_lo ϕ hr₀ (hr₄.trans (by norm_num)) t) (by positivity)
  have hsphere : ∀ {ϕ : DirichletCharacter ℂ f}, ϕ ≠ 1 → ∀ {t : ℝ}, |t| ≤ 2 →
      ∀ z ∈ sphere ((1 + η : ℂ) + I * t) (3 / 4),
        ‖ϕ.LFunction z‖ ≤ ‖ϕ.LFunction ((1 + η : ℂ) + I * t)‖ * Real.exp M := by
    intro ϕ hϕ t ht z hz
    have hexp_η : η⁻¹ ≤ Real.exp (2000 + η⁻¹ / 2000) := by
      conv_lhs => rw [show η⁻¹ = 2000 * (η⁻¹ / 2000) by ring]
      rw [Real.exp_add]
      exact mul_le_mul (hexp_le 2000) (hexp_le (η⁻¹ / 2000)) (by positivity) (Real.exp_pos 2000).le
    have hm1 : A₀ * (f : ℝ) ≤ Real.exp A₀ * Real.exp (Real.log (f : ℝ)) := by
      rw [Real.exp_log hf_pos]
      exact mul_le_mul_of_nonneg_right (hexp_le A₀) hf_pos.le
    have hprod_exp : A₀ * (f : ℝ) * η⁻¹ ≤ Real.exp M := by
      simpa [M, Real.exp_add, mul_assoc, add_assoc] using
        mul_le_mul hm1 hexp_η (by positivity) (by positivity)
    simpa using (hratio hϕ hη_pos (hη_le_eighth.trans (by norm_num)) ht
      (by simpa [mem_sphere, dist_eq_norm] using hz.le)).trans
      (mul_le_mul_of_nonneg_left hprod_exp (norm_nonneg _))
  have hzero_strip : ∀ ρ₀ : ℂ, ψ.LFunction ρ₀ = 0 → |ρ₀.im| ≤ 1 → η / 7 ≤ 1 - ρ₀.re := by
    intro ρ₀ hρ₀_zero hγ_abs
    set β : ℝ := ρ₀.re
    set γ : ℝ := ρ₀.im
    have hβ_lt1 : β < 1 := hz_lt1 hψ hρ₀_zero
    by_cases hfar : 1 / 8 < 1 - β
    · linarith
    · push Not at hfar
      set c₁ : ℂ := (1 + η : ℂ) + I * γ
      set c₂ : ℂ := (1 + η : ℂ) + 2 * I * γ
      have hc₂_eq : c₂ = (1 + η : ℂ) + I * (2 * γ : ℝ) := by
        dsimp [c₂]
        push_cast
        ring
      have h2γ : |2 * γ| ≤ 2 := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        linarith
      have hc₁_sub_ρ₀ : c₁ - ρ₀ = ((1 + η - β : ℝ) : ℂ) :=
        Complex.ext (by simp [c₁, β]) (by simp [c₁, γ])
      have hρ₀_mem : ρ₀ ∈ closedBall c₁ ((3 / 4 : ℝ) / 3) := by
        rw [mem_closedBall, dist_comm, dist_eq_norm, hc₁_sub_ρ₀,
          Complex.norm_of_nonneg (by linarith)]
        linarith
      have hld₁_ub := (landau_neg_re_logDeriv_center (R := 3 / 4) (by norm_num) hM_pos
        (ψ.differentiable_LFunction hψ)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inl hψ) (by simp [hη_pos.le]))
        (fun ρ h0 ↦ (hz_lt1 hψ h0).le.trans (by simp [hη_pos.le]))
        (hsphere hψ (hγ_abs.trans (by norm_num)))).2 ρ₀ hρ₀_mem hρ₀_zero
      have hlandau₂ := (landau_neg_re_logDeriv_center (R := 3 / 4) (by norm_num) hM_pos
        ((ψ ^ 2).differentiable_LFunction hψ2)
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re (ψ ^ 2) (.inl hψ2)
          (by simp [c₂, hη_pos.le]))
        (fun ρ h0 ↦ (hz_lt1 hψ2 h0).le.trans (by simp [c₂, hη_pos.le]))
        (hc₂_eq.symm ▸ hsphere hψ2 h2γ)).1
      rw [hc₁_sub_ρ₀, ← Complex.ofReal_inv, Complex.ofReal_re] at hld₁_ub
      have hld₀_ub := h_zld hη_pos (hη_le_eighth.trans (by norm_num))
      have hpos_341 := three_four_one_neg_re_logDeriv_nonneg ψ hη_pos γ
      rw [show 72 * M / (3 / 4 : ℝ) = 96 * M by ring] at hld₁_ub hlandau₂
      have hineq1 : 4 * (1 + η - β)⁻¹ ≤ 3 * (η⁻¹ + C_ζ1) + 480 * M := by
        dsimp [c₁, c₂] at hld₁_ub hlandau₂
        simp only [Complex.neg_re] at hpos_341 hld₀_ub hld₁_ub hlandau₂
        linarith
      have h480M : 3 * C_ζ1 + 480 * M ≤ (1 / 4 + 6 / 25) * η⁻¹ := by
        have hK_part : 3 * C_ζ1 + 480 * (A₀ + 2000) + 480 * Real.log (f : ℝ) ≤ (1 / 4) * η⁻¹ := by
          rw [hη_inv]
          dsimp [K_rad, Lf]
          nlinarith
        dsimp [M]
        linarith
      have hden_pos : 0 < 1 + η - β := by linarith
      have hm1 := mul_le_mul_of_nonneg_right (by linarith : 4 * (1 + η - β)⁻¹ ≤ (7 / 2) * η⁻¹)
        (mul_nonneg hden_pos.le hη_pos.le)
      rw [show 4 * (1 + η - β)⁻¹ * ((1 + η - β) * η) = 4 * η by field_simp [hden_pos.ne'],
        show (7 / 2) * η⁻¹ * ((1 + η - β) * η) = (7 / 2) * (1 + η - β) by
          field_simp [hη_pos.ne']] at hm1
      linarith
  set δ : ℝ := (14 * K_rad * Lf)⁻¹
  have hδ_eq : δ = η / 14 := by
    dsimp [δ, η]
    field_simp [hK_pos.ne', hLf_pos.ne']
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 112 := by linarith
  set c₀ : ℂ := 1 + (2 * δ : ℝ)
  refine ⟨by positivity, by positivity, (ψ.differentiable_LFunction hψ).differentiableOn,
    fun z hz h0 ↦ ?_, fun z hz ↦ ?_⟩
  · have hzn : ‖z - c₀‖ < 4 * δ := by simpa [mem_ball, dist_eq_norm] using hz
    have hz_im : |z.im| ≤ 1 := by
      have him := (Complex.abs_im_le_norm (z - c₀)).trans hzn.le
      simp only [Complex.sub_im, c₀, add_im, one_im, ofReal_im, add_zero, sub_zero] at him
      linarith
    have hz_re : 1 - 2 * δ < z.re := by
      have hre := lt_of_le_of_lt (Complex.abs_re_le_norm (z - c₀)) hzn
      simp only [Complex.sub_re, c₀, add_re, one_re, ofReal_re] at hre
      linarith [(abs_lt.mp hre).1]
    linarith [hzero_strip z h0 hz_im]
  · have hzn : ‖z - (((1 + 2 * δ : ℝ) : ℂ) + I * (0 : ℝ))‖ ≤ 3 / 4 := by
      have hlt : ‖z - c₀‖ < 4 * δ := by simpa [mem_ball, dist_eq_norm] using hz
      rw [show (((1 + 2 * δ : ℝ) : ℂ) + I * (0 : ℝ)) = c₀ by simp [c₀]]
      linarith
    have hr_ub := hratio hψ (by positivity : 0 < 2 * δ) (by linarith)
      (by norm_num : |(0 : ℝ)| ≤ 2) hzn
    rw [show (((1 + 2 * δ : ℝ) : ℂ) + I * (0 : ℝ)) = c₀ by simp [c₀]] at hr_ub
    have hLc₀_pos : 0 < ‖ψ.LFunction c₀‖ := norm_pos_iff.mpr
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inl hψ)
        (by simp [c₀, hδ_pos.le]))
    rw [norm_div, div_le_iff₀ hLc₀_pos, mul_comm]
    have h2δ_inv : (2 * δ)⁻¹ = 7 * K_rad * Lf := by
      dsimp [δ]
      field_simp [hK_pos.ne', hLf_pos.ne']
      ring
    have hprod_exp : A₀ * (f : ℝ) * (2 * δ)⁻¹ ≤ Real.exp (M_scale * Lf) := by
      rw [h2δ_inv, mul_right_comm]
      refine (show A₀ * (7 * K_rad * Lf) * f ≤ Real.exp (A₀ * (7 * K_rad * Lf) + Real.log f) by
        rw [Real.exp_add, Real.exp_log hf_pos]
        exact mul_le_mul_of_nonneg_right (hexp_le _) hf_pos.le).trans (Real.exp_le_exp.mpr ?_)
      dsimp [M_scale, Lf]
      nlinarith
    exact hr_ub.trans (mul_le_mul_of_nonneg_left hprod_exp hLc₀_pos.le)

/-- **Quadratic-Logarithmic Bound at `s = 1` for Complex Non-Quadratic Characters**. -/
theorem norm_logDeriv_one_le_sq_log : ∃ C_nq : ℝ, 1 ≤ C_nq ∧ ∀ {f : ℕ} [NeZero f] {ψ :
    DirichletCharacter ℂ f} (_hψ : ψ ≠ 1) (_hψ2 : ψ ^ 2 ≠ 1), ‖logDeriv ψ.LFunction 1‖ ≤ C_nq * (1 +
    Real.log (f : ℝ)) ^ 2 := by
  obtain ⟨K_rad, M_scale, hK_ge, hM_pos, hdisk_all⟩ := exists_nonquad_zeroFreeDisk
  have hK_pos : 0 < K_rad := by linarith
  refine ⟨max 1 (84 * M_scale * K_rad), le_max_left 1 _, fun {f} _ {ψ} hψ hψ2 ↦ ?_⟩
  set Lf : ℝ := 1 + Real.log (f : ℝ)
  have hLf_pos : 0 < Lf := by
    linarith [Real.log_nonneg (by exact_mod_cast NeZero.one_le : (1 : ℝ) ≤ f)]
  set δ : ℝ := (14 * K_rad * Lf)⁻¹
  have hδ_pos : 0 < δ := by positivity
  set c₀ : ℂ := 1 + (2 * δ : ℝ)
  have hsub_c₀ : (1 : ℂ) - c₀ = -(2 * δ : ℝ) := by
    dsimp [c₀]
    ring
  have h1_mem : (1 : ℂ) ∈ closedBall c₀ ((4 * δ) / 2) := by
    rw [mem_closedBall, dist_eq_norm, hsub_c₀, norm_neg, Complex.norm_of_nonneg (by positivity)]
    linarith
  have hb := norm_logDeriv_of_zeroFreeDisk (hdisk_all hψ hψ2) 1 h1_mem
  have hcalc : 24 * (M_scale * Lf) / (4 * δ) = (84 * M_scale * K_rad) * Lf ^ 2 := by
    dsimp [δ]
    field_simp [hK_pos.ne', hLf_pos.ne']
    ring
  rw [hcalc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (sq_nonneg Lf))

/-! ### 4. Imprimitive Level-Change Shift and Quadratic Conductor Divisibility -/

/-- Finite Euler-factor logarithmic-derivative shift at `s = 1` when raising level to `cond`. -/
@[expose] noncomputable def eulerFactorShift {f : ℕ} (χ₀ : DirichletCharacter ℂ f) (cond : ℕ) : ℂ :=
  ∑ p ∈
    cond.primeFactors, (χ₀ p * (p : ℂ)⁻¹ * (Real.log p : ℂ)) / (1 - χ₀ p * (p : ℂ)⁻¹)

/-- Vanishing of `eulerFactorShift χ₀ cond` at `cond = 1` and `cond = f`. -/
theorem eulerFactorShift_evals {f : ℕ} (χ₀ : DirichletCharacter ℂ f) : eulerFactorShift χ₀ 1 = 0 ∧
    eulerFactorShift χ₀ f = 0 := by
  refine ⟨by simp [eulerFactorShift], Finset.sum_eq_zero fun p hp ↦ ?_⟩
  obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
  have hnu : ¬ IsUnit (p : ZMod f) := fun hu ↦ hp_prime.ne_one
    (Nat.dvd_one.mp (((ZMod.isUnit_iff_coprime p f).mp hu).gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl hp_dvd))
  rw [MulChar.map_nonunit χ₀ hnu]
  simp

private theorem euler_factor_ne_zero {f : ℕ} (χ₀ : DirichletCharacter ℂ f) {p : ℕ} (hp : p.Prime) :
    1 - χ₀ p * (p : ℂ)⁻¹ ≠ 0 := by
  intro h0
  have hnorm : ‖χ₀ p * (p : ℂ)⁻¹‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, norm_inv, Complex.norm_natCast] at hnorm
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by exact_mod_cast hp.two_le)
  have hmul_le : ‖χ₀ p‖ * (p : ℝ)⁻¹ ≤ 1 / 2 :=
    (mul_le_mul (χ₀.norm_le_one p) hinv_le (by positivity) zero_le_one).trans (by norm_num)
  linarith

private theorem hasDerivAt_euler_factor {f : ℕ} (χ₀ : DirichletCharacter ℂ f) {p : ℕ}
    (hp : p.Prime) : HasDerivAt (fun s : ℂ ↦ 1 - χ₀ p * (p : ℂ) ^ (-s))
      (χ₀ p * (p : ℂ)⁻¹ * (Real.log p : ℂ)) 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd_neg : HasDerivAt (fun s : ℂ ↦ -s) (-1) 1 := (hasDerivAt_id (1 : ℂ)).neg
  have hmul := ((hd_neg.const_cpow (.inl hp_ne)).const_mul (χ₀ p)).const_sub 1
  have hval : -(χ₀ p * ((p : ℂ) ^ (-1 : ℂ) * Complex.log (p : ℂ) * (-1))) =
      χ₀ p * (p : ℂ)⁻¹ * (Real.log p : ℂ) := by
    rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
    ring
  rwa [hval] at hmul

/-- **Exact Level-Change Logarithmic-Derivative Identity at `s = 1`**. -/
theorem logDeriv_changeLevel_one {f cond : ℕ} [NeZero f] [NeZero cond] (hdvd : f ∣ cond) {χ₀ :
    DirichletCharacter ℂ f} (hχ₀ : χ₀ ≠ 1) : logDeriv (DirichletCharacter.changeLevel hdvd
    χ₀).LFunction 1 = logDeriv χ₀.LFunction 1 + eulerFactorShift χ₀ cond := by
  set E : ℕ → ℂ → ℂ := fun p s ↦ 1 - χ₀ p * (p : ℂ) ^ (-s)
  have hfun_eq : (DirichletCharacter.changeLevel hdvd χ₀).LFunction =
      fun s ↦ χ₀.LFunction s * ∏ p ∈ cond.primeFactors, E p s :=
    funext fun _ ↦ DirichletCharacter.LFunction_changeLevel hdvd χ₀ (.inl hχ₀)
  have hE_d : ∀ p ∈ cond.primeFactors, DifferentiableAt ℂ (E p) 1 :=
    fun p hp ↦ (hasDerivAt_euler_factor χ₀ (Nat.prime_of_mem_primeFactors hp)).differentiableAt
  have hE_ne : ∀ p ∈ cond.primeFactors, E p 1 ≠ 0 := fun p hp ↦ by
    dsimp [E]
    rw [Complex.cpow_neg_one]
    exact euler_factor_ne_zero χ₀ (Nat.prime_of_mem_primeFactors hp)
  rw [hfun_eq, logDeriv_fun_mul 1 (DirichletCharacter.LFunction_apply_one_ne_zero hχ₀)
    (Finset.prod_ne_zero_iff.mpr hE_ne) (χ₀.differentiableAt_LFunction 1 (.inr hχ₀))
    (DifferentiableAt.fun_finsetProd hE_d), logDeriv_fun_prod hE_ne hE_d]
  congr 1
  unfold eulerFactorShift
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [logDeriv_apply, (hasDerivAt_euler_factor χ₀ (Nat.prime_of_mem_primeFactors hp)).deriv]
  dsimp [E]
  rw [Complex.cpow_neg_one]

local instance instNeZeroDirichletConductor {cond : ℕ} [NeZero cond]
    (χ : DirichletCharacter ℂ cond) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

/-- Decomposition of `logDeriv χ.LFunction 1` into its primitive character plus Euler shift. -/
theorem logDeriv_one_eq_prim_add_shift {cond : ℕ} [NeZero cond] {χ : DirichletCharacter ℂ cond} (hχ
    : χ ≠ 1) : logDeriv χ.LFunction 1 = logDeriv χ.primitiveCharacter.LFunction 1 + eulerFactorShift
    χ.primitiveCharacter cond := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim_ne : χ.primitiveCharacter ≠ 1 := fun h1 ↦
    hχ (by rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one])
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  exact logDeriv_changeLevel_one χ.conductor_dvd_level hprim_ne

/-- Radical logarithmic upper bound `‖eulerFactorShift χ₀ cond‖ ≤ log (natRadical cond)`. -/
theorem norm_eulerShift_le_log_rad {f : ℕ} (χ₀ : DirichletCharacter ℂ f) (cond : ℕ) :
    ‖eulerFactorShift χ₀ cond‖ ≤ Real.log (natRadical cond : ℝ) := by
  rw [natRadical_def]
  simp only [id_eq]
  rw [Nat.cast_prod, Real.log_prod fun p hp ↦
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
  unfold eulerFactorShift
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hnum : ‖χ₀ p * (p : ℂ)⁻¹ * (Real.log p : ℂ)‖ ≤ Real.log (p : ℝ) / p := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg
      hlog_nn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (χ₀.norm_le_one p)) hlog_nn
  have hden : ((p : ℝ) - 1) / p ≤ ‖1 - χ₀ p * (p : ℂ)⁻¹‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (χ₀ p * (p : ℂ)⁻¹)
    rw [norm_one, norm_mul, norm_inv, Complex.norm_natCast] at htri
    have hprod_le := mul_le_of_le_one_left (by positivity : 0 ≤ (p : ℝ)⁻¹) (χ₀.norm_le_one p)
    have h1sub : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp [(by linarith : (p : ℝ) ≠ 0)]
    linarith
  rw [norm_div]
  calc ‖χ₀ p * (p : ℂ)⁻¹ * (Real.log p : ℂ)‖ / ‖1 - χ₀ p * (p : ℂ)⁻¹‖
      ≤ (Real.log (p : ℝ) / p) / (((p : ℝ) - 1) / p) :=
        div_le_div₀ (by positivity) hnum (div_pos (by linarith) (by linarith)) hden
    _ = Real.log (p : ℝ) / ((p : ℝ) - 1) := by
        field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    _ ≤ Real.log (p : ℝ) / 1 := div_le_div_of_nonneg_left hlog_nn zero_lt_one (by linarith)
    _ = Real.log (p : ℝ) := div_one _

/-- Primitive quadratic characters modulo `f ∣ N_lvl` (`1 ≤ N_lvl`) satisfy `f ∣ 4 *
natRadical (2 * N_lvl)`. -/
theorem conductor_dvd_four_rad_of_sq {f N_lvl : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hprim :
    ψ.IsPrimitive) (hsq : ψ ^ 2 = 1) (hN : 1 ≤ N_lvl) (hdvd : f ∣ N_lvl) : f ∣ 4 *
    natRadical (2 * N_lvl) := by
  rw [natRadical_def]
  simp only [id_eq]
  set R : ℕ := ∏ p ∈ (2 * N_lvl).primeFactors, p
  have h4R_ne : 4 * R ≠ 0 := mul_ne_zero (by norm_num)
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← Nat.factorization_le_iff_dvd (NeZero.ne f) h4R_ne]
  intro p
  by_cases hp : p.Prime
  · rcases eq_or_ne p 2 with rfl | hp2
    · have hf2 : f.factorization 2 ≤ 3 := hprim.factorization_two_le_three_of_sq_eq_one hsq
      obtain ⟨k, hk⟩ : 2 ∣ R := Finset.dvd_prod_of_mem _
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 N_lvl, by omega⟩)
      have h3le := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h4R_ne).mp
        (show 2 ^ 3 ∣ 4 * R from ⟨k, by linarith⟩)
      omega
    · by_cases hpf : p ∣ f
      · have hfp : f.factorization p ≤ 1 := hprim.factorization_le_one_of_sq_eq_one hsq hp hp2
        have hpmem : p ∈ (2 * N_lvl).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right (hpf.trans hdvd) 2, by omega⟩
        have h1le := (Nat.Prime.pow_dvd_iff_le_factorization hp h4R_ne).mp (show p ^ 1 ∣ 4 * R by
          rw [pow_one]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpmem) 4)
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hpf]
  · simp [Nat.factorization_eq_zero_of_not_prime f hp]

/-! ### 5. Modulo-3 Ground Evaluations, Envelope Scale, and Boundary Sharpness -/

/-- Modulo-`3` quadratic Dirichlet character `χ_{-3}` induced by `quadraticChar (ZMod 3)`. -/
@[expose] noncomputable def chiModThree : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp
    (Int.castRingHom ℂ)

/-- Closed ground evaluations and primitivity of `chiModThree`. -/
theorem chiModThree_apply_values : chiModThree 0 = 0 ∧ chiModThree 1 = 1 ∧ chiModThree 2 = -1 ∧
    chiModThree ≠ 1 ∧ chiModThree ^ 2 = 1 ∧ chiModThree.IsPrimitive := by
  have h2 : chiModThree 2 = -1 := by
    have hne0 : (2 : ZMod 3) ≠ 0 := fun h ↦ by
      have hv : (2 : Fin 3).val = (0 : Fin 3).val := congr_arg Fin.val h
      norm_num at hv
    have hnsq : ¬ IsSquare (2 : ZMod 3) := by
      rintro ⟨x, hx⟩
      fin_cases x
      · change (2 : ZMod 3) = (0 : ZMod 3) * (0 : ZMod 3) at hx
        rw [zero_mul] at hx
        exact hne0 hx
      · change (2 : ZMod 3) = (1 : ZMod 3) * (1 : ZMod 3) at hx
        rw [one_mul] at hx
        have hv : (2 : Fin 3).val = (1 : Fin 3).val := congr_arg Fin.val hx
        norm_num at hv
      · change (2 : ZMod 3) = (2 : ZMod 3) * (2 : ZMod 3) at hx
        have h4 : (2 : ZMod 3) * (2 : ZMod 3) = (1 : ZMod 3) := Fin.ext rfl
        have hv : (2 : Fin 3).val = (1 : Fin 3).val := congr_arg Fin.val (hx.trans h4)
        norm_num at hv
    rw [chiModThree, MulChar.ringHomComp_apply, quadraticChar_apply, quadraticCharFun]
    simp [hne0, hnsq]
  have hne1 : chiModThree ≠ 1 := fun h1 ↦ by
    have hval := congr_fun (congr_arg DFunLike.coe h1) 2
    have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, Fin.ext rfl, Fin.ext rfl⟩, rfl⟩
    rw [h2, MulChar.one_apply hu2] at hval
    norm_num at hval
  have hsq : chiModThree ^ 2 = 1 := by
    ext x
    rw [MulChar.pow_apply' chiModThree two_ne_zero, MulChar.one_apply x.isUnit, chiModThree,
      MulChar.ringHomComp_apply, Int.coe_castRingHom, ← Int.cast_pow, quadraticChar_sq_one
      x.ne_zero, Int.cast_one]
  refine ⟨chiModThree.map_zero' (by norm_num), by simp [chiModThree], h2, hne1, hsq, ?_⟩
  rw [DirichletCharacter.isPrimitive_def]
  exact ((Nat.dvd_prime Nat.prime_three).mp chiModThree.conductor_dvd_level).resolve_left
    fun h1 ↦ hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)

/-- Exact closed dyadic shift `eulerFactorShift chiModThree 6 = -(Real.log 2 / 3)` at level `6`. -/
@[scoped simp]
theorem eulerFactorShift_chiThree_six : eulerFactorShift chiModThree 6 = -((Real.log 2 / 3 : ℝ) : ℂ)
    := by
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton, ne_eq]
    refine ⟨fun ⟨hp, hd, _⟩ ↦ ?_, ?_⟩
    · rcases hp.dvd_mul.mp (show p ∣ 2 * 3 by omega) with h2 | h3
      · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
      · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one)
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
      · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
  obtain ⟨h0, _, h2, _, _, _⟩ := chiModThree_apply_values
  rw [eulerFactorShift, hpf6, Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3),
    show chiModThree (3 : ℕ) = 0 from ZMod.natCast_self 3 ▸ h0,
    show chiModThree (2 : ℕ) = -1 from h2]
  push_cast
  ring

/-- **Imprimitive Level-Raise Sharpness**: raising `chiModThree` from `3` to `6` shifts `logDeriv`
at `s = 1` strictly away from its primitive value. -/
theorem imprimitive_logDeriv_ne_prim :
    logDeriv (DirichletCharacter.changeLevel (show 3 ∣ 6 by norm_num) chiModThree).LFunction 1 ≠
      logDeriv chiModThree.LFunction 1 := by
  rw [logDeriv_changeLevel_one (show 3 ∣ 6 by norm_num) chiModThree_apply_values.2.2.2.1,
    eulerFactorShift_chiThree_six]
  intro heq
  have h0 : -((Real.log 2 / 3 : ℝ) : ℂ) = 0 := by linear_combination heq
  have hre := congr_arg Complex.re h0
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- **Principal-Character Pole Sharpness**: for every `cond` (`[NeZero cond]`) and `B : ℝ`, there
exists `1 < σ` where `|(logDeriv (1 : DirichletCharacter ℂ cond).LFunction σ).re| > B`. -/
theorem exists_trivChar_logDeriv_gt (cond : ℕ) [NeZero cond] (B : ℝ) : ∃ σ : ℝ, 1 < σ ∧ B <
    |(logDeriv (1 : DirichletCharacter ℂ cond).LFunction σ).re| := by
  obtain ⟨C_t, hC_t, hb⟩ := neg_logDeriv_trivChar_near_one cond
  set M : ℝ := max (B + C_t + 2) 2
  have hM_ge2 : 2 ≤ M := le_max_right (B + C_t + 2) 2
  have hM_pos : 0 < M := by linarith
  set η : ℝ := M⁻¹
  have hη_pos : 0 < η := inv_pos.mpr hM_pos
  have hη_le1 : η ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨1 + η, by linarith, ?_⟩
  have hre := (Complex.abs_re_le_norm _).trans (hb hη_pos hη_le1)
  simp only [Complex.sub_re, Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
  rw [show η⁻¹ = M from inv_inv M] at hre
  set s : ℂ := ((1 + η : ℝ) : ℂ)
  have hge : B + 2 ≤ -(logDeriv (1 : DirichletCharacter ℂ cond).LFunction s).re := by
    linarith [(abs_le.mp hre).1, le_max_left (B + C_t + 2) 2]
  linarith [neg_le_abs (logDeriv (1 : DirichletCharacter ℂ cond).LFunction s).re]

/-- Conductor-uniform logarithmic-derivative envelope scale in `(N_lvl, d_desc)`. -/
@[expose] noncomputable def condLogDerivEnvelope (N_lvl d_desc : ℕ) : ℝ :=
  quadLogDerivScale N_lvl + (1 +
    Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)) ^ 2 + (1 + Real.log ((d_desc + 1 :
    ℕ) : ℝ)) ^ 2

/-- Equivalence between `IsBoundedCondLogDeriv` and `C_char * condLogDerivEnvelope`. -/
theorem isBoundedCondLogDeriv_iff_env (C_char : ℝ) (cond N_lvl d_desc : ℕ) [NeZero cond] :
    IsBoundedCondLogDeriv C_char cond N_lvl d_desc ↔ ∀ (χ : DirichletCharacter ℂ cond), χ ≠ 1 →
    |(logDeriv χ.LFunction 1).re| ≤ C_char * condLogDerivEnvelope N_lvl d_desc := Iff.rfl

/-- Positivity `2 ≤ condLogDerivEnvelope N_lvl d_desc` and closed ground evaluation at `(1, 1)`. -/
theorem two_le_condEnvelope_and_eval (N_lvl d_desc : ℕ) : 2 ≤ condLogDerivEnvelope N_lvl d_desc ∧
    condLogDerivEnvelope 1 1 = quadLogDerivScale 1 + (1 + Real.log 8) ^ 2 + (1 + Real.log 2) ^ 2 :=
    by
  refine ⟨?_, ?_⟩
  · have hr1 : (1 : ℝ) ≤ ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 1 ≤ 4 * 1)
        (Nat.mul_le_mul_left 4 (one_le_natRadical (2 * N_lvl)))
    have hd1 : (1 : ℝ) ≤ ((d_desc + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 d_desc
    dsimp [condLogDerivEnvelope]
    nlinarith [quadLogDerivScale_nonneg N_lvl, Real.log_nonneg hr1, Real.log_nonneg hd1]
  · dsimp [condLogDerivEnvelope]
    rw [natRadical_def]
    simp only [id_eq, Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton]
    norm_num

/-- **Negative-Constant Sharpness**: for `C_char < 0`, the bound fails at `cond = 3`. -/
theorem not_isBoundedCond_of_neg {C_char : ℝ} (hneg : C_char < 0) (N_lvl d_desc : ℕ) : ¬
    IsBoundedCondLogDeriv C_char 3 N_lvl d_desc := by
  rw [isBoundedCondLogDeriv_iff_env]
  intro h
  have hbd := h chiModThree chiModThree_apply_values.2.2.2.1
  nlinarith [(two_le_condEnvelope_and_eval N_lvl d_desc).1, abs_nonneg (logDeriv
    chiModThree.LFunction 1).re]

/-- **Unbounded-Modulus Sharpness**: without Colmez conductor divisibility, no `C_char : ℝ`
satisfies `IsBoundedCondLogDeriv C_char cond N_lvl d_desc` uniformly across all `3 ≤ cond`. -/
theorem not_forall_cond_isBounded (C_char : ℝ) (N_lvl d_desc : ℕ) : ¬ ∀ (cond : ℕ) [NeZero cond], 3
    ≤ cond → IsBoundedCondLogDeriv C_char cond N_lvl d_desc := by
  intro hall
  obtain ⟨h0, _, h2, hne1, _, hprim3⟩ := chiModThree_apply_values
  have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, Fin.ext rfl, Fin.ext rfl⟩, rfl⟩
  set u : ℕ → ℝ := fun n ↦ if n.Prime ∧ (n : ZMod 3) = 2 then Real.log n / (n + 1) else 0
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
    dsimp [u]
    split_ifs with h
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.1.pos)) (by positivity)
    · exact le_rfl
  have hu_not_sum : ¬ Summable u := fun hu_sum ↦
    ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div hu2
      ((hu_sum.mul_left 2).of_nonneg_of_le (fun n ↦ div_nonneg (by
        split_ifs
        exacts [ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _, le_rfl])
        (Nat.cast_nonneg n)) fun n ↦ by
          dsimp [u]
          by_cases hp : n.Prime
          · by_cases hm : (n : ZMod 3) = 2
            · have hcond : n.Prime ∧ (n : ZMod 3) = 2 := ⟨hp, hm⟩
              rw [ite_eq_left hp, ite_eq_left hcond, show
                ArithmeticFunction.vonMangoldt.residueClass (2 : ZMod 3) n = Real.log (n : ℝ) by
                  simp [ArithmeticFunction.vonMangoldt.residueClass, hm,
                    ArithmeticFunction.vonMangoldt_apply_prime hp],
                mul_div_assoc', le_div_iff₀ (by exact_mod_cast Nat.succ_pos n), div_mul_eq_mul_div,
                div_le_iff₀ (by exact_mod_cast hp.pos)]
              have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
              nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)]
            · rw [ite_eq_left hp, ite_eq_right (fun hc ↦ hm hc.2)]
              simp [ArithmeticFunction.vonMangoldt.residueClass, hm]
          · rw [ite_eq_right hp, ite_eq_right (fun hc ↦ hp hc.1)]
            simp)
  set B : ℝ := |C_char * condLogDerivEnvelope N_lvl d_desc| + |(logDeriv chiModThree.LFunction
    1).re| + 1
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp (not_summable_iff_tendsto_nat_atTop_of_nonneg hu_nn |>.mp
    hu_not_sum) B).exists
  set S : Finset ℕ := (Finset.range M).filter (fun p ↦ p.Prime ∧ (p : ZMod 3) = 2)
  set cond : ℕ := 3 * ∏ p ∈ S, p
  have hcond3 : 3 ≤ cond :=
    Nat.le_mul_of_pos_right 3 (Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.1.pos)
  have : NeZero cond := ⟨by omega⟩
  have hdvd : 3 ∣ cond := dvd_mul_right 3 _
  have hpf_sub : S ⊆ cond.primeFactors := fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨(Finset.mem_filter.mp hp).2.1, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) 3, by omega⟩
  have hshift_eq : eulerFactorShift chiModThree cond = ∑ p ∈ S,
      (chiModThree p * (p : ℂ)⁻¹ * (Real.log p : ℂ)) / (1 - chiModThree p * (p : ℂ)⁻¹) := by
    unfold eulerFactorShift
    refine (Finset.sum_subset hpf_sub fun q hq_pf hq_not_S ↦ ?_).symm
    obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq_pf
    rcases hq_prime.dvd_mul.mp hq_dvd with hq3 | hq_prod
    · have hq_eq3 : q = 3 := (Nat.dvd_prime Nat.prime_three).mp hq3 |>.resolve_left hq_prime.ne_one
      subst hq_eq3
      rw [ZMod.natCast_self 3, h0, zero_mul, zero_mul, zero_div]
    · have hdvd_mem : ∀ (T : Finset ℕ), q ∣ ∏ p ∈ T, p → ∃ p ∈ T, q ∣ p := by
        refine Finset.induction
          (fun h1 ↦ absurd (Nat.dvd_one.mp h1) hq_prime.ne_one) fun a s ha ih hmul ↦ ?_
        rw [Finset.prod_insert ha] at hmul
        rcases hq_prime.dvd_mul.mp hmul with hqa | hqs
        · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
        · obtain ⟨p, hp, hqp⟩ := ih hqs
          exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
      obtain ⟨p, hpS, hqp⟩ := hdvd_mem S hq_prod
      have hqp_eq : q = p := (Nat.dvd_prime (Finset.mem_filter.mp hpS).2.1).mp hqp |>.resolve_left
        hq_prime.ne_one
      exact absurd (hqp_eq ▸ hpS) hq_not_S
  have hsum_re : (eulerFactorShift chiModThree cond).re = -(∑ n ∈ Finset.range M, u n) := by
    rw [hshift_eq, Finset.sum_filter, Complex.re_sum]
    have hterm_eq : ∀ p ∈ Finset.range M, (if p.Prime ∧ (p : ZMod 3) = 2 then
        (chiModThree p * (p : ℂ)⁻¹ * (Real.log p : ℂ)) / (1 - chiModThree p * (p : ℂ)⁻¹)
        else 0).re = -u p := fun p _ ↦ by
      dsimp [u]
      split_ifs with h
      · have hchi : chiModThree p = -1 := h.2 ▸ h2
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne_zero
        have hp1_ne : (p : ℂ) + 1 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < (p : ℝ) + 1).ne'
        have hval : (chiModThree p * (p : ℂ)⁻¹ * (Real.log p : ℂ)) /
            (1 - chiModThree p * (p : ℂ)⁻¹) = -((Real.log p / (p + 1) : ℝ) : ℂ) := by
          rw [hchi]
          push_cast
          field_simp [hp_ne, hp1_ne]
          ring
        rw [hval, Complex.neg_re, Complex.ofReal_re]
      · simp
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_neg_distrib]
  set χ : DirichletCharacter ℂ cond := DirichletCharacter.changeLevel hdvd chiModThree
  have hχ_ne1 : χ ≠ 1 := by
    refine DirichletCharacter.eq_one_iff_conductor_eq_one.not.mpr ?_
    rw [chiModThree.conductor_changeLevel hdvd, (DirichletCharacter.isPrimitive_def _).mp hprim3]
    norm_num
  have hbd := (isBoundedCondLogDeriv_iff_env C_char cond N_lvl d_desc).mp (hall cond hcond3) χ
    hχ_ne1
  have hld : (logDeriv χ.LFunction 1).re =
      (logDeriv chiModThree.LFunction 1).re + (eulerFactorShift chiModThree cond).re := by
    rw [logDeriv_changeLevel_one hdvd hne1, Complex.add_re]
  linarith [hM, le_abs_self (C_char * condLogDerivEnvelope N_lvl d_desc), le_abs_self (logDeriv
    chiModThree.LFunction 1).re, neg_le_abs (logDeriv χ.LFunction 1).re]

/-! ### 6. Hasse–Arf Conductor Domination and Main Theorem -/

/-- **Hasse–Arf Conductor Domination by `condLogDerivEnvelope`**. -/
theorem cond_le_condEnvelope_of_dvd.{u} {K E : Type u} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {H_sub : Subgroup (E ≃ₐ[ℚ] E)}
    (hH_sub : H_sub ≤ cmInflatedSubgroup ιK) {cond : ℕ} (h3 : 3 ≤ cond)
    (hcond_discr : cond ∣ (NumberField.discr E).natAbs)
    (hcond_wild : cond ∣ 8 * descendedCmDegree ιK H_sub *
      natRadical (2 * (NumberField.discr E).natAbs))
    {N_lvl : ℕ} (hN_lvl : 1 ≤ N_lvl) (hdisc_dvd : (NumberField.discr E).natAbs ∣ N_lvl) :
    cond ∣ N_lvl ∧
      (1 + Real.log (cond : ℝ)) ^ 2 ≤ 8 * condLogDerivEnvelope N_lvl (descendedCmDegree ιK H_sub) ∧
      Real.log (natRadical cond : ℝ) ≤ condLogDerivEnvelope N_lvl (descendedCmDegree ιK H_sub) := by
  have hcond_N : cond ∣ N_lvl := hcond_discr.trans hdisc_dvd
  set d_desc : ℕ := descendedCmDegree ιK H_sub
  have hd_pos : 1 ≤ d_desc := one_le_descendedCmDegree ιK hH_sub
  have hrad_pos : 1 ≤ natRadical (2 * N_lvl) := one_le_natRadical (2 * N_lvl)
  have hrad_mono : ∀ {a b : ℕ}, a ∣ b → b ≠ 0 → natRadical a ∣ natRadical b := fun hd hb0 ↦ by
    rw [natRadical_def, natRadical_def]
    exact Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono hd hb0)
  have hcond_dvd_bd : cond ∣ 8 * d_desc * natRadical (2 * N_lvl) := hcond_wild.trans
    (Nat.mul_dvd_mul_left (8 * d_desc)
      (hrad_mono (Nat.mul_dvd_mul_left 2 hdisc_dvd) (by omega)))
  have hcond_le_nat : cond ≤ 2 * (d_desc + 1) * (4 * natRadical (2 * N_lvl)) := by
    have hle := Nat.le_of_dvd (by positivity) hcond_dvd_bd
    nlinarith
  set A : ℝ := ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)
  set B : ℝ := ((d_desc + 1 : ℕ) : ℝ)
  set X : ℝ := 1 + Real.log A
  set Y : ℝ := 1 + Real.log B
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by
    dsimp [A]
    exact_mod_cast le_trans (by norm_num : 1 ≤ 4 * 1) (Nat.mul_le_mul_left 4 hrad_pos))
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by
    dsimp [B]
    exact_mod_cast Nat.le_add_left 1 d_desc)
  refine ⟨hcond_N, ?_, ?_⟩
  · have hcond_le_real : (cond : ℝ) ≤ 2 * B * A := by
      dsimp [A, B]
      exact_mod_cast hcond_le_nat
    have hlog_cond : Real.log (cond : ℝ) ≤ 1 + Real.log B + Real.log A := by
      calc Real.log (cond : ℝ) ≤ Real.log (2 * B * A) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < cond)) hcond_le_real
        _ = Real.log 2 + Real.log B + Real.log A := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul two_ne_zero (by positivity)]
        _ ≤ 1 + Real.log B + Real.log A := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlin : 1 + Real.log (cond : ℝ) ≤ 2 * X + Y := by
      dsimp [X, Y]
      linarith
    have hsq1 : (1 + Real.log (cond : ℝ)) ^ 2 ≤ (2 * X + Y) ^ 2 := pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cond)))) hlin 2
    dsimp [condLogDerivEnvelope]
    change (1 + Real.log (cond : ℝ)) ^ 2 ≤ 8 * (quadLogDerivScale N_lvl + X ^ 2 + Y ^ 2)
    nlinarith [sq_nonneg (2 * X - Y), sq_nonneg Y, quadLogDerivScale_nonneg N_lvl]
  · have hrad_c_dvd := hrad_mono (hcond_N.trans (dvd_mul_left N_lvl 2)) (by omega)
    have hlog_rad : Real.log (natRadical cond : ℝ) ≤ Real.log A := Real.log_le_log
      (by exact_mod_cast one_le_natRadical cond) (by
        dsimp [A]
        exact_mod_cast (Nat.le_of_dvd hrad_pos hrad_c_dvd).trans
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    dsimp [condLogDerivEnvelope]
    change Real.log (natRadical cond : ℝ) ≤ quadLogDerivScale N_lvl + X ^ 2 + Y ^ 2
    dsimp [X]
    nlinarith [quadLogDerivScale_nonneg N_lvl, sq_nonneg Y]

/-- **Uniform Abelian Dirichlet Character Logarithmic-Derivative Bound at `s = 1`**. -/
theorem exists_isBoundedCondLogDeriv_of_hasse_dvd.{u} :
    ∃ C_char : ℝ, 1 ≤ C_char ∧ ∀ {K E : Type u} [Field K] [Field E]
      [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E)
      {H_sub : Subgroup (E ≃ₐ[ℚ] E)} (_hH_sub : H_sub ≤ cmInflatedSubgroup ιK)
      {cond : ℕ} [NeZero cond] (_h3 : 3 ≤ cond)
      (_hcond_discr : cond ∣ (NumberField.discr E).natAbs)
      (_hcond_wild : cond ∣ 8 * descendedCmDegree ιK H_sub *
        natRadical (2 * (NumberField.discr E).natAbs))
      {N_lvl : ℕ} (_hN_lvl : 1 ≤ N_lvl) (_hdisc_dvd : (NumberField.discr E).natAbs ∣ N_lvl),
      IsBoundedCondLogDeriv C_char cond N_lvl (descendedCmDegree ιK H_sub) := by
  obtain ⟨C_nq, hC_nq, hnq_bd⟩ := norm_logDeriv_one_le_sq_log
  refine ⟨8 * C_nq + 1, by linarith,
    fun {K E} _ _ _ _ ιK {H_sub} hH_sub {cond} _ h3 hcond_discr hcond_wild
      {N_lvl} hN_lvl hdisc_dvd ↦ ?_⟩
  obtain ⟨hcond_N, hlog_sq_le, hrad_le⟩ := cond_le_condEnvelope_of_dvd ιK hH_sub h3
    hcond_discr hcond_wild hN_lvl hdisc_dvd
  rw [isBoundedCondLogDeriv_iff_env]
  intro χ hχ
  set E_env : ℝ := condLogDerivEnvelope N_lvl (descendedCmDegree ιK H_sub)
  have hE_ge2 : 2 ≤ E_env := (two_le_condEnvelope_and_eval N_lvl (descendedCmDegree ιK H_sub)).1
  set f : ℕ := χ.conductor
  have : NeZero f := ⟨χ.conductor_ne_zero⟩
  have hf_ge2 : 2 ≤ f := by
    have hf0 : f ≠ 0 := χ.conductor_ne_zero
    have hf1 : f ≠ 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.not.mp hχ
    omega
  have hf_dvd_cond : f ∣ cond := χ.conductor_dvd_level
  set χ₀ : DirichletCharacter ℂ f := χ.primitiveCharacter
  have hχ₀_ne1 : χ₀ ≠ 1 := fun h1 ↦ hχ (by
    rw [← χ.changeLevel_primitiveCharacter, show χ.primitiveCharacter = 1 from h1,
      DirichletCharacter.changeLevel_one])
  have hshift_re : |(eulerFactorShift χ₀ cond).re| ≤ E_env := (Complex.abs_re_le_norm _).trans
    ((norm_eulerShift_le_log_rad χ₀ cond).trans hrad_le)
  have htri : |(logDeriv χ.LFunction 1).re| ≤ |(logDeriv χ₀.LFunction 1).re| + E_env := by
    rw [logDeriv_one_eq_prim_add_shift hχ, Complex.add_re]
    linarith [abs_add_le (logDeriv χ₀.LFunction 1).re (eulerFactorShift χ₀ cond).re]
  by_cases hsq : χ₀ ^ 2 = 1
  · have hq_bd := abs_re_logDeriv_le_quadLogDerivScale hf_ge2 (conductor_dvd_four_rad_of_sq
      χ.primitiveCharacter_isPrimitive hsq hN_lvl (hf_dvd_cond.trans hcond_N))
      χ.primitiveCharacter_isPrimitive hsq
    have hq_le_E : quadLogDerivScale N_lvl ≤ E_env := by
      dsimp [E_env, condLogDerivEnvelope]
      nlinarith [sq_nonneg (1 + Real.log ((4 * natRadical (2 * N_lvl) : ℕ) : ℝ)),
        sq_nonneg (1 + Real.log ((descendedCmDegree ιK H_sub + 1 : ℕ) : ℝ))]
    nlinarith
  · have hlog_le : 1 + Real.log (f : ℝ) ≤ 1 + Real.log (cond : ℝ) := by
      linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < f))
        (by exact_mod_cast Nat.le_of_dvd (by omega) hf_dvd_cond : (f : ℝ) ≤ cond)]
    have hsq_le : (1 + Real.log (f : ℝ)) ^ 2 ≤ (1 + Real.log (cond : ℝ)) ^ 2 := pow_le_pow_left₀
      (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ f)))) hlog_le 2
    have hprim_bd : |(logDeriv χ₀.LFunction 1).re| ≤ 8 * C_nq * E_env :=
      (Complex.abs_re_le_norm _).trans ((hnq_bd hχ₀_ne1 hsq).trans
        ((mul_le_mul_of_nonneg_left hsq_le (by linarith)).trans
          ((mul_le_mul_of_nonneg_left hlog_sq_le (by linarith)).trans_eq (by ring))))
    linarith

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.AbelianLogDeriv
