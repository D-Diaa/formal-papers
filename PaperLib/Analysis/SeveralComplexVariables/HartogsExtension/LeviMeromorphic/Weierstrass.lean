/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

/-!
# Complex-Analytic Weierstrass Preparation, Division, and Polynomial Multipliers

This module provides the open-product-neighborhood forms of the complex-analytic Weierstrass
preparation and division theorems on `ℂ × F` for any finite-dimensional complex normed space `F`
(including `dim_ℂ F = 0`), together with the uniform-degree polynomial-multiplier lemma on
meromorphic functions extending across an annulus.

## Main results

* `PaperLib.SeveralComplexVariables.weierstrassPreparation_on_prod`: Weierstrass preparation on an
  open product neighborhood `Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ ⊆ Ω` in `ℂ × F`.
* `PaperLib.SeveralComplexVariables.weierstrassDivision_monic_on_prod`: Weierstrass division by a
  Weierstrass polynomial on `Metric.ball w₀ R ×ˢ Metric.ball z'₀ δ` for every `R ∈ Set.Ioo 0 R₀`.
* `PaperLib.SeveralComplexVariables.weierstrassDivision_on_prod`: general Weierstrass division on an
  open product neighborhood in `ℂ × F`.
* `PaperLib.SeveralComplexVariables.exists_polynomial_multiplier_of_isMeromorphicExtOn`: local
  existence of uniformly bounded-degree polynomial multipliers holomorphic across
  `Metric.ball c₂ rPos` for meromorphic functions regular on an annulus product.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, North-Holland, 1990,
  §6.1.
* R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
  Springer, 1986, `doi:10.1007/978-1-4757-1918-5`.
-/

public section

noncomputable section

open Complex Filter Function Metric Polynomial Real Set Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Weierstrass Preparation on Open Product Neighborhoods -/

section WeierstrassPrep

/-- **Complex-analytic Weierstrass preparation on open product neighborhoods**: if `h` is analytic
on an open set `Ω ⊆ ℂ × F` with `F` finite-dimensional over `ℂ`, and `w₁ ↦ h (w₁, z'₀)` has finite
vanishing order `d : ℕ` at `w₀`, then on a product ball `Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ ⊆ Ω`,
`h` factors as `((w₁ - w₀) ^ d + ∑ m : Fin d, c m z' * (w₁ - w₀) ^ (m : ℕ)) * u (w₁, z')` with
`c m` analytic on `Metric.ball z'₀ δ` vanishing at `z'₀` and `u` analytic and nonvanishing on the
product ball. -/
theorem weierstrassPreparation_on_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Ω : Set (ℂ × F)} {w₀ : ℂ} {z'₀ : F} {h : ℂ × F → ℂ} {d : ℕ}
    (hΩo : IsOpen Ω) (hp₀ : (w₀, z'₀) ∈ Ω) (hh : AnalyticOnNhd ℂ h Ω)
    (hd : analyticOrderAt (fun w₁ ↦ h (w₁, z'₀)) w₀ = d) :
    ∃ (ε δ : ℝ) (_ : 0 < ε) (_ : 0 < δ) (c : Fin d → F → ℂ) (u : ℂ × F → ℂ),
      Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ ⊆ Ω ∧
      (∀ m : Fin d, AnalyticOnNhd ℂ (c m) (Metric.ball z'₀ δ)) ∧
      (∀ m : Fin d, c m z'₀ = 0) ∧
      AnalyticOnNhd ℂ u (Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ) ∧
      (∀ p ∈ Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ, u p ≠ 0) ∧
      ∀ w₁ ∈ Metric.ball w₀ ε, ∀ z' ∈ Metric.ball z'₀ δ,
        h (w₁, z') = ((w₁ - w₀) ^ d + ∑ m : Fin d, c m z' * (w₁ - w₀) ^ (m : ℕ)) * u (w₁, z') := by
  let f : F × ℂ → ℂ := fun q ↦ h (q.2, q.1)
  have hf_at : AnalyticAt ℂ f (z'₀, w₀) :=
    (hh (w₀, z'₀) hp₀).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  have hd_eq : analyticOrderAt (fun w ↦ f (z'₀, w)) w₀ = d := hd
  obtain ⟨c, u', hc_at, hc0, hu'_at, hu'0, hprep⟩ := hf_at.exists_weierstrassPreparation hd_eq
  have hc_nhds : ∀ᶠ z' in 𝓝 z'₀, ∀ m : Fin d, AnalyticAt ℂ (c m) z' :=
    eventually_all.mpr fun m ↦ (isOpen_analyticAt ℂ (c m)).mem_nhds (hc_at m)
  obtain ⟨δ_c, hδ_c, hδ_c_an⟩ := Metric.mem_nhds_iff.mp hc_nhds
  obtain ⟨r_ua, hr_ua, hr_ua_an⟩ :=
    Metric.mem_nhds_iff.mp ((isOpen_analyticAt ℂ u').mem_nhds hu'_at)
  obtain ⟨r_ub, hr_ub, hr_ub_ne⟩ :=
    Metric.mem_nhds_iff.mp (hu'_at.continuousAt.eventually_ne hu'0)
  obtain ⟨r_eq, hr_eq, hr_eq_prop⟩ := Metric.mem_nhds_iff.mp hprep
  obtain ⟨r_Ω, hr_Ω, hr_Ω_sub⟩ := Metric.isOpen_iff.mp hΩo (w₀, z'₀) hp₀
  let ε : ℝ := min (min r_ua r_ub) (min r_eq r_Ω)
  let δ : ℝ := min δ_c ε
  have hε : 0 < ε := lt_min (lt_min hr_ua hr_ub) (lt_min hr_eq hr_Ω)
  have hδ : 0 < δ := lt_min hδ_c hε
  have hδε : δ ≤ ε := min_le_right _ _
  let u : ℂ × F → ℂ := fun p ↦ u' (p.2, p.1)
  refine ⟨ε, δ, hε, hδ, c, u, ?_, ?_, hc0, ?_, ?_, ?_⟩
  · intro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    refine hr_Ω_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hw₁).trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      (Metric.mem_ball.mp hz').trans_le
        (hδε.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  · intro m z' hz'
    exact hδ_c_an (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz').trans_le (min_le_left _ _))) m
  · intro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    have hmem : (z', w₁) ∈ Metric.ball (z'₀, w₀) r_ua := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hz').trans_le
          (hδε.trans ((min_le_left _ _).trans (min_le_left _ _))),
        (Metric.mem_ball.mp hw₁).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    exact (hr_ua_an hmem).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  · intro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    have hmem : (z', w₁) ∈ Metric.ball (z'₀, w₀) r_ub := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hz').trans_le
          (hδε.trans ((min_le_left _ _).trans (min_le_right _ _))),
        (Metric.mem_ball.mp hw₁).trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    exact hr_ub_ne hmem
  · intro w₁ hw₁ z' hz'
    have hmem : (z', w₁) ∈ Metric.ball (z'₀, w₀) r_eq := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hz').trans_le
          (hδε.trans ((min_le_right _ _).trans (min_le_left _ _))),
        (Metric.mem_ball.mp hw₁).trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hval := hr_eq_prop hmem
    change h (w₁, z') =
      (TauCeti.Polynomial.monicOfCoeff fun m ↦ c m z').eval (w₁ - w₀) * u (w₁, z') at hval
    rw [hval, TauCeti.Polynomial.eval_monicOfCoeff]

end WeierstrassPrep

/-! ### Weierstrass Division on Open Product Neighborhoods -/

section WeierstrassDiv

/-- The division kernel polynomial `K_j(ζ; c) = ζ ^ (d - 1 - j) + ∑_{m > j} c_m * ζ ^ (m - 1 - j)`
for dividing by a monic polynomial of degree `d` with lower coefficients `c : Fin d → ℂ`. -/
private def divKernel {d : ℕ} (c : Fin d → ℂ) (j : Fin d) (ζ : ℂ) : ℂ :=
  ζ ^ (d - 1 - (j : ℕ)) +
    ∑ m : Fin d, if (j : ℕ) < (m : ℕ) then c m * ζ ^ ((m : ℕ) - 1 - (j : ℕ)) else 0

private theorem analyticOnNhd_divKernel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {d : ℕ} {c : Fin d → F → ℂ} {Δ : Set F} (hc : ∀ m, AnalyticOnNhd ℂ (c m) Δ) (j : Fin d) :
    AnalyticOnNhd ℂ (fun q : F × ℂ ↦ divKernel (fun m ↦ c m q.1) j q.2) (Δ ×ˢ Set.univ) := by
  intro ⟨z', ζ⟩ ⟨hz', _⟩
  simp only [divKernel]
  refine (analyticAt_snd.fun_pow _).fun_add (Finset.analyticAt_fun_sum _ fun m _ ↦ ?_)
  split_ifs
  · exact ((hc m z' hz').comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow _)
  · exact analyticAt_const

private theorem continuousOn_divKernel_slice {d : ℕ} (c : Fin d → ℂ) (j : Fin d) (s : Set ℂ) :
    ContinuousOn (fun ζ ↦ divKernel c j ζ) s := by
  simp only [divKernel]
  refine (continuousOn_id.pow _).add (continuousOn_finsetSum _ fun m _ ↦ ?_)
  split_ifs
  · exact continuousOn_const.mul (continuousOn_id.pow _)
  · exact continuousOn_const

private theorem sub_mul_sum_divKernel {d : ℕ} (c : Fin d → ℂ) (ζ w : ℂ) :
    (ζ - w) * ∑ j : Fin d, divKernel c j ζ * w ^ (j : ℕ) =
      (ζ ^ d + ∑ m : Fin d, c m * ζ ^ (m : ℕ)) - (w ^ d + ∑ m : Fin d, c m * w ^ (m : ℕ)) := by
  have hpow {n : ℕ} (hn : n ≤ d) :
      (ζ - w) * ∑ j : Fin d, (if (j : ℕ) < n then ζ ^ (n - 1 - (j : ℕ)) else 0) * w ^ (j : ℕ) =
        ζ ^ n - w ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j < n then ζ ^ (n - 1 - j) else 0) * w ^ j) d,
      ← Finset.sum_subset (Finset.range_mono hn)
        fun j _ hjn ↦ by simp [Finset.mem_range.not.1 hjn],
      Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_range.1 hj), mul_comm]]
    linear_combination -(geom_sum₂_mul w ζ n)
  have hlower : (ζ - w) * ∑ j : Fin d,
      (∑ m : Fin d, if (j : ℕ) < (m : ℕ) then c m * ζ ^ ((m : ℕ) - 1 - (j : ℕ)) else 0) *
        w ^ (j : ℕ) = ∑ m : Fin d, c m * (ζ ^ (m : ℕ) - w ^ (m : ℕ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← hpow m.2.le, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have htop : (ζ - w) * ∑ j : Fin d, ζ ^ (d - 1 - (j : ℕ)) * w ^ (j : ℕ) = ζ ^ d - w ^ d := by
    simpa only [Fin.is_lt, ↓reduceIte] using hpow le_rfl
  simp only [divKernel, add_mul, Finset.sum_add_distrib, mul_add, hlower, htop,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Complex-analytic Weierstrass division by a Weierstrass polynomial on open product
neighborhoods**: given analytic coefficients `c : Fin d → F → ℂ` on `Δ₀` vanishing at `z'₀` and `g`
analytic on `Metric.ball w₀ R₀ ×ˢ Δ₀`, division holds on `Metric.ball w₀ R ×ˢ Metric.ball z'₀ δ`
for **every** radius `R ∈ Set.Ioo 0 R₀`. -/
theorem weierstrassDivision_monic_on_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {w₀ : ℂ} {R₀ : ℝ} {Δ₀ : Set F} {z'₀ : F} {g : ℂ × F → ℂ} {d : ℕ}
    {c : Fin d → F → ℂ} (_hR₀ : 0 < R₀) (hΔ₀o : IsOpen Δ₀) (hz'₀ : z'₀ ∈ Δ₀)
    (hg : AnalyticOnNhd ℂ g (Metric.ball w₀ R₀ ×ˢ Δ₀))
    (hc : ∀ m : Fin d, AnalyticOnNhd ℂ (c m) Δ₀) (hc₀ : ∀ m : Fin d, c m z'₀ = 0)
    {R : ℝ} (hR : R ∈ Set.Ioo 0 R₀) :
    ∃ (δ : ℝ) (_ : 0 < δ) (q : ℂ × F → ℂ) (r : Fin d → F → ℂ),
      Metric.ball z'₀ δ ⊆ Δ₀ ∧
      AnalyticOnNhd ℂ q (Metric.ball w₀ R ×ˢ Metric.ball z'₀ δ) ∧
      (∀ j : Fin d, AnalyticOnNhd ℂ (r j) (Metric.ball z'₀ δ)) ∧
      ∀ w₁ ∈ Metric.ball w₀ R, ∀ z' ∈ Metric.ball z'₀ δ,
        g (w₁, z') = ((w₁ - w₀) ^ d + ∑ m : Fin d, c m z' * (w₁ - w₀) ^ (m : ℕ)) * q (w₁, z') +
          ∑ j : Fin d, r j z' * (w₁ - w₀) ^ (j : ℕ) := by
  rcases hR with ⟨hR_pos, hR_lt⟩
  rcases Nat.eq_zero_or_pos d with rfl | _hd_pos
  · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hΔ₀o z'₀ hz'₀
    refine ⟨δ, hδ, g, fun j ↦ j.elim0, hδ_sub, ?_, fun j ↦ j.elim0, fun w₁ hw₁ z' hz' ↦ ?_⟩
    · exact hg.mono (Set.prod_mono (Metric.ball_subset_ball hR_lt.le) hδ_sub)
    · simp
  · let g_tr : F × ℂ → ℂ := fun p ↦ g (w₀ + p.2, p.1)
    have hg_tr_an : AnalyticOnNhd ℂ g_tr (Δ₀ ×ˢ Metric.ball (0 : ℂ) R₀) := by
      intro ⟨z', w⟩ ⟨hz', hw⟩
      have hmem : (w₀ + w, z') ∈ Metric.ball w₀ R₀ ×ˢ Δ₀ := by
        refine ⟨?_, hz'⟩
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      exact (hg _ hmem).comp_of_eq ((analyticAt_const.add analyticAt_snd).prod analyticAt_fst) rfl
    let normSum : F → ℝ := fun z' ↦ ∑ m : Fin d, ‖c m z'‖ * R ^ (m : ℕ)
    have hnormSum_cont : ContinuousOn normSum Δ₀ :=
      continuousOn_finsetSum _ fun m _ ↦ ((hc m).continuousOn.norm).mul continuousOn_const
    have hnormSum_zero : normSum z'₀ = 0 := by
      simp [normSum, hc₀]
    have hnormSum_lt : ∀ᶠ z' in 𝓝 z'₀, normSum z' < R ^ d := by
      have hcontAt : ContinuousAt normSum z'₀ := hnormSum_cont.continuousAt (hΔ₀o.mem_nhds hz'₀)
      exact hcontAt.eventually (Iio_mem_nhds (by rw [hnormSum_zero]; positivity))
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp hΔ₀o z'₀ hz'₀
    obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.mem_nhds_iff.mp hnormSum_lt
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    let Δ : Set F := Metric.ball z'₀ δ
    have hΔ_sub : Δ ⊆ Δ₀ := (Metric.ball_subset_ball (min_le_left _ _)).trans hδ₁_sub
    have hΔ_lt : ∀ z' ∈ Δ, normSum z' < R ^ d := fun z' hz' ↦
      hδ₂_lt ((Metric.mem_ball.mp hz').trans_le (min_le_right _ _))
    let P_val : F → ℂ → ℂ := fun z' ζ ↦ ζ ^ d + ∑ m : Fin d, c m z' * ζ ^ (m : ℕ)
    have hP_an : AnalyticOnNhd ℂ (fun q : F × ℂ ↦ P_val q.1 q.2) (Δ₀ ×ˢ Set.univ) := by
      intro ⟨z', ζ⟩ ⟨hz', _⟩
      refine (analyticAt_snd.fun_pow _).fun_add (Finset.analyticAt_fun_sum _ fun m _ ↦ ?_)
      exact ((hc m z' hz').comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow _)
    have hP_sphere : ∀ z' ∈ Δ, ∀ ζ ∈ Metric.sphere (0 : ℂ) R, P_val z' ζ ≠ 0 := by
      intro z' hz' ζ hζ h0
      have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
      have hbound : ‖∑ m : Fin d, c m z' * ζ ^ (m : ℕ)‖ ≤ normSum z' := by
        calc
          ‖∑ m : Fin d, c m z' * ζ ^ (m : ℕ)‖ ≤ ∑ m : Fin d, ‖c m z' * ζ ^ (m : ℕ)‖ :=
            norm_sum_le _ _
          _ = normSum z' := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [norm_mul, norm_pow, hζR]
      have hnorm0 : ‖ζ ^ d‖ = ‖∑ m : Fin d, c m z' * ζ ^ (m : ℕ)‖ := by
        have : ζ ^ d = -∑ m : Fin d, c m z' * ζ ^ (m : ℕ) := eq_neg_of_add_eq_zero_left h0
        rw [this, norm_neg]
      rw [norm_pow, hζR] at hnorm0
      linarith [hΔ_lt z' hz']
    have hsphere_sub : Metric.sphere (0 : ℂ) |R| ⊆ Metric.ball (0 : ℂ) R₀ := by
      rw [abs_of_pos hR_pos]
      exact Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hR_lt)
    let q_tr : F × ℂ → ℂ := fun p ↦ (2 * π * I)⁻¹ * ∮ ζ in C(0, R),
      (ζ - p.2)⁻¹ * (g_tr (p.1, ζ) / P_val p.1 ζ)
    let r : Fin d → F → ℂ := fun j z' ↦ (2 * π * I)⁻¹ * ∮ ζ in C(0, R),
      divKernel (fun m ↦ c m z') j ζ * (g_tr (z', ζ) / P_val z' ζ)
    have hq_tr_an : AnalyticOnNhd ℂ q_tr ((Δ ×ˢ Metric.ball (0 : ℂ) R) : Set (F × ℂ)) := by
      refine AnalyticOnNhd.mul analyticOnNhd_const ?_
      refine TauCeti.analyticOnNhd_circleIntegral
        (f := fun q : (F × ℂ) × ℂ ↦ (q.2 - q.1.2)⁻¹ * (g_tr (q.1.1, q.2) / P_val q.1.1 q.2)) ?_
      intro ⟨⟨z', w⟩, ζ⟩ ⟨⟨hz', hw⟩, hζ⟩
      rw [abs_of_pos hR_pos] at hζ
      have hzw_ne : ζ - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [h, Metric.mem_sphere] at hζ
        exact (Metric.mem_ball.mp hw).ne hζ
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) R₀ :=
        hsphere_sub (by simpa [abs_of_pos hR_pos] using hζ)
      refine ((analyticAt_snd.fun_sub (analyticAt_snd.comp_of_eq analyticAt_fst rfl)).inv
        hzw_ne).fun_mul ?_
      refine ((hg_tr_an (z', ζ) ⟨hΔ_sub hz', hζ_ball⟩).comp_of_eq
        ((analyticAt_fst.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl).fun_div ?_
          (hP_sphere z' hz' ζ hζ)
      exact (hP_an (z', ζ) ⟨hΔ_sub hz', trivial⟩).comp_of_eq
        ((analyticAt_fst.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
    have hr_an : ∀ j : Fin d, AnalyticOnNhd ℂ (r j) Δ := by
      intro j
      refine AnalyticOnNhd.mul analyticOnNhd_const ?_
      refine TauCeti.analyticOnNhd_circleIntegral
        (f := fun q : F × ℂ ↦
          divKernel (fun m ↦ c m q.1) j q.2 * (g_tr (q.1, q.2) / P_val q.1 q.2)) ?_
      intro ⟨z', ζ⟩ ⟨hz', hζ⟩
      rw [abs_of_pos hR_pos] at hζ
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) R₀ :=
        hsphere_sub (by simpa [abs_of_pos hR_pos] using hζ)
      refine (analyticOnNhd_divKernel hc j (z', ζ) ⟨hΔ_sub hz', trivial⟩).fun_mul ?_
      exact (hg_tr_an (z', ζ) ⟨hΔ_sub hz', hζ_ball⟩).fun_div
        (hP_an (z', ζ) ⟨hΔ_sub hz', trivial⟩) (hP_sphere z' hz' ζ hζ)
    let q : ℂ × F → ℂ := fun p ↦ q_tr (p.2, p.1 - w₀)
    have hq_an : AnalyticOnNhd ℂ q (Metric.ball w₀ R ×ˢ Δ) := by
      intro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
      have hmem : (z', w₁ - w₀) ∈ Δ ×ˢ Metric.ball (0 : ℂ) R := by
        refine ⟨hz', ?_⟩
        simpa [Metric.mem_ball, dist_eq_norm] using hw₁
      exact (hq_tr_an _ hmem).comp_of_eq
        (analyticAt_snd.prod (analyticAt_fst.fun_sub analyticAt_const)) rfl
    refine ⟨δ, hδ, q, r, hΔ_sub, hq_an, hr_an, fun w₁ hw₁ z' hz' ↦ ?_⟩
    have hw : w₁ - w₀ ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw₁
    have hg_slice : AnalyticOnNhd ℂ (fun ζ ↦ g_tr (z', ζ)) (Metric.closedBall 0 R) := by
      intro ζ hζ
      exact (hg_tr_an (z', ζ) ⟨hΔ_sub hz', Metric.closedBall_subset_ball hR_lt hζ⟩).curry_right
    have hcauchy := hg_slice.differentiableOn.circleIntegral_sub_inv_smul hw
    simp only [smul_eq_mul] at hcauchy
    have hP_cont : ContinuousOn (P_val z') (Metric.sphere 0 R) := by
      intro ζ _
      exact (hP_an (z', ζ) ⟨hΔ_sub hz', trivial⟩).curry_right.continuousAt.continuousWithinAt
    have hquot_cont : ContinuousOn (fun ζ ↦ g_tr (z', ζ) / P_val z' ζ) (Metric.sphere 0 R) :=
      ((hg_slice.continuousOn.mono Metric.sphere_subset_closedBall).div hP_cont (hP_sphere z' hz'))
    have hzw_ne : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ζ - (w₁ - w₀) ≠ 0 := fun ζ hζ h ↦
      (Metric.mem_ball.mp hw).ne ((sub_eq_zero.mp h) ▸ Metric.mem_sphere.mp hζ)
    have hint1 : CircleIntegrable (fun ζ ↦
        P_val z' (w₁ - w₀) * ((ζ - (w₁ - w₀))⁻¹ * (g_tr (z', ζ) / P_val z' ζ))) 0 R :=
      (continuousOn_const.mul
        (((continuousOn_id.sub continuousOn_const).inv₀ hzw_ne).mul hquot_cont)).circleIntegrable
          hR_pos.le
    have hint_j (j : Fin d) : CircleIntegrable (fun ζ ↦ (w₁ - w₀) ^ (j : ℕ) *
        (divKernel (fun m ↦ c m z') j ζ * (g_tr (z', ζ) / P_val z' ζ))) 0 R :=
      (continuousOn_const.mul ((continuousOn_divKernel_slice (fun m ↦ c m z') j _).mul
        hquot_cont)).circleIntegrable hR_pos.le
    have hpointwise : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
        (ζ - (w₁ - w₀))⁻¹ * g_tr (z', ζ) =
          P_val z' (w₁ - w₀) * ((ζ - (w₁ - w₀))⁻¹ * (g_tr (z', ζ) / P_val z' ζ)) +
            ∑ j : Fin d, (w₁ - w₀) ^ (j : ℕ) *
              (divKernel (fun m ↦ c m z') j ζ * (g_tr (z', ζ) / P_val z' ζ)) := by
      intro ζ hζ
      have hdiff := sub_mul_sum_divKernel (fun m ↦ c m z') ζ (w₁ - w₀)
      have hPζ : P_val z' ζ ≠ 0 := hP_sphere z' hz' ζ hζ
      have hζw : ζ - (w₁ - w₀) ≠ 0 := hzw_ne ζ hζ
      have hsum_rw : ∑ j : Fin d, (w₁ - w₀) ^ (j : ℕ) *
          (divKernel (fun m ↦ c m z') j ζ * (g_tr (z', ζ) / P_val z' ζ)) =
          (g_tr (z', ζ) / P_val z' ζ) *
            ∑ j : Fin d, divKernel (fun m ↦ c m z') j ζ * (w₁ - w₀) ^ (j : ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_rw]
      field_simp
      linear_combination -g_tr (z', ζ) * hdiff
    have hint_eq := circleIntegral.integral_congr hR_pos.le hpointwise
    rw [circleIntegral.integral_add hint1 (CircleIntegrable.fun_sum Finset.univ fun j _ ↦ hint_j j),
      circleIntegral.integral_const_mul,
      circleIntegral.integral_fun_sum fun j _ ↦ hint_j j] at hint_eq
    have hg_eq : g (w₁, z') = g_tr (z', w₁ - w₀) := by simp [g_tr]
    rw [hg_eq, ← inv_mul_cancel_left₀ two_pi_I_ne_zero (g_tr (z', w₁ - w₀)), ← hcauchy, hint_eq,
      mul_add, ← mul_left_comm (P_val z' (w₁ - w₀)), Finset.mul_sum]
    have hrem_eq :
        ∑ j : Fin d, (2 * π * I)⁻¹ * ∮ ζ in C(0, R), (w₁ - w₀) ^ (j : ℕ) *
          (divKernel (fun m ↦ c m z') j ζ * (g_tr (z', ζ) / P_val z' ζ)) =
        ∑ j : Fin d, r j z' * (w₁ - w₀) ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [r, circleIntegral.integral_const_mul]
      ring
    rw [hrem_eq]

/-- **General Weierstrass division on open product neighborhoods**: if `g, h` are analytic on
`Metric.ball w₀ R₀ ×ˢ Δ₀` and `w₁ ↦ h (w₁, z'₀)` has finite vanishing order `d : ℕ` at `w₀`, then
on a smaller product ball `Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ`,
`g = h * q + ∑ j < d, r_j * (w₁ - w₀)^j` with `q` and `r_j` analytic. -/
theorem weierstrassDivision_on_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {w₀ : ℂ} {R₀ : ℝ} {Δ₀ : Set F} {z'₀ : F} {g h : ℂ × F → ℂ} {d : ℕ}
    (hR₀ : 0 < R₀) (hΔ₀o : IsOpen Δ₀) (hz'₀ : z'₀ ∈ Δ₀)
    (hg : AnalyticOnNhd ℂ g (Metric.ball w₀ R₀ ×ˢ Δ₀))
    (hh : AnalyticOnNhd ℂ h (Metric.ball w₀ R₀ ×ˢ Δ₀))
    (hd : analyticOrderAt (fun w₁ ↦ h (w₁, z'₀)) w₀ = d) :
    ∃ (ε δ : ℝ) (_ : 0 < ε) (_ : ε ≤ R₀) (_ : 0 < δ) (q : ℂ × F → ℂ) (r : Fin d → F → ℂ),
      Metric.ball z'₀ δ ⊆ Δ₀ ∧
      AnalyticOnNhd ℂ q (Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ) ∧
      (∀ j : Fin d, AnalyticOnNhd ℂ (r j) (Metric.ball z'₀ δ)) ∧
      ∀ w₁ ∈ Metric.ball w₀ ε, ∀ z' ∈ Metric.ball z'₀ δ,
        g (w₁, z') = h (w₁, z') * q (w₁, z') + ∑ j : Fin d, r j z' * (w₁ - w₀) ^ (j : ℕ) := by
  obtain ⟨ε₁, δ₁, hε₁, hδ₁, c, u, hsub₁, hc, hc₀, hu, hu_ne, hprep⟩ :=
    weierstrassPreparation_on_prod (isOpen_ball.prod hΔ₀o) ⟨Metric.mem_ball_self hR₀, hz'₀⟩ hh hd
  have hε₁_le : ε₁ ≤ R₀ := by
    by_contra hlt
    push Not at hlt
    have hmem : (w₀ + (R₀ : ℂ), z'₀) ∈ Metric.ball w₀ ε₁ ×ˢ Metric.ball z'₀ δ₁ := by
      refine ⟨?_, Metric.mem_ball_self hδ₁⟩
      simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos hR₀] using hlt
    have hmem' := hsub₁ hmem
    simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hR₀] at hmem'
  let ε : ℝ := ε₁ / 2
  have hε_pos : 0 < ε := half_pos hε₁
  have hε_Ioo : ε ∈ Set.Ioo 0 ε₁ := ⟨hε_pos, half_lt_self hε₁⟩
  have hsub_Δ₁ : Metric.ball z'₀ δ₁ ⊆ Δ₀ := fun z' hz' ↦
    (hsub₁ (show (w₀, z') ∈ Metric.ball w₀ ε₁ ×ˢ Metric.ball z'₀ δ₁ from
      ⟨Metric.mem_ball_self hε₁, hz'⟩)).2
  have hg_sub : AnalyticOnNhd ℂ g (Metric.ball w₀ ε₁ ×ˢ Metric.ball z'₀ δ₁) :=
    hg.mono fun p hp ↦ ⟨Metric.ball_subset_ball hε₁_le hp.1, hsub_Δ₁ hp.2⟩
  obtain ⟨δ, hδ, q₀, r, hδ_sub, hq₀, hr, hdiv⟩ := weierstrassDivision_monic_on_prod
    hε₁ isOpen_ball (Metric.mem_ball_self hδ₁) hg_sub hc hc₀ hε_Ioo
  let q : ℂ × F → ℂ := fun p ↦ q₀ p / u p
  have hq : AnalyticOnNhd ℂ q (Metric.ball w₀ ε ×ˢ Metric.ball z'₀ δ) := by
    intro p ⟨hp₁, hp₂⟩
    have hp' : p ∈ Metric.ball w₀ ε₁ ×ˢ Metric.ball z'₀ δ₁ :=
      ⟨Metric.ball_subset_ball (half_lt_self hε₁).le hp₁, hδ_sub hp₂⟩
    exact (hq₀ p ⟨hp₁, hp₂⟩).div (hu p hp') (hu_ne p hp')
  refine ⟨ε, δ, hε_pos, hε_Ioo.2.le.trans hε₁_le, hδ, q, r, hδ_sub.trans hsub_Δ₁, hq, hr, ?_⟩
  intro w₁ hw₁ z' hz'
  have hw₁' : w₁ ∈ Metric.ball w₀ ε₁ := Metric.ball_subset_ball (half_lt_self hε₁).le hw₁
  have hz'₁ : z' ∈ Metric.ball z'₀ δ₁ := hδ_sub hz'
  rw [hdiv w₁ hw₁ z' hz', hprep w₁ hw₁' z' hz'₁]
  have hu_nz : u (w₁, z') ≠ 0 := hu_ne (w₁, z') ⟨hw₁', hz'₁⟩
  dsimp only [q]
  field_simp

end WeierstrassDiv

/-! ### Uniform-Degree Polynomial Multipliers -/

section Multiplier

private structure MultiplierPiece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω Sig₀' : Set (ℂ × (ℂ × E))) (f₀_reg : ℂ × (ℂ × E) → ℂ) (z'₁ : ℂ × E) where
  x : ℂ
  ε : ℝ
  δ : ℝ
  hε : 0 < ε
  hδ : 0 < δ
  d : ℕ
  c : Fin d → (ℂ × E) → ℂ
  u : ℂ × (ℂ × E) → ℂ
  g : ℂ × (ℂ × E) → ℂ
  h : ℂ × (ℂ × E) → ℂ
  hsub_Ω : Metric.ball x ε ×ˢ Metric.ball z'₁ δ ⊆ Ω
  hg : AnalyticOnNhd ℂ g (Metric.ball x ε ×ˢ Metric.ball z'₁ δ)
  hh : AnalyticOnNhd ℂ h (Metric.ball x ε ×ˢ Metric.ball z'₁ δ)
  hc : ∀ m : Fin d, AnalyticOnNhd ℂ (c m) (Metric.ball z'₁ δ)
  hc0 : ∀ m : Fin d, c m z'₁ = 0
  hu : AnalyticOnNhd ℂ u (Metric.ball x ε ×ˢ Metric.ball z'₁ δ)
  hu_ne : ∀ p ∈ Metric.ball x ε ×ˢ Metric.ball z'₁ δ, u p ≠ 0
  hSig : Sig₀' ∩ (Metric.ball x ε ×ˢ Metric.ball z'₁ δ) ⊆
    {z ∈ Metric.ball x ε ×ˢ Metric.ball z'₁ δ | h z = 0}
  hmul : ∀ z ∈ (Metric.ball x ε ×ˢ Metric.ball z'₁ δ) \ Sig₀', h z * f₀_reg z = g z
  hfac : ∀ w₁ ∈ Metric.ball x ε, ∀ z' ∈ Metric.ball z'₁ δ,
    h (w₁, z') = ((w₁ - x) ^ d + ∑ m : Fin d, c m z' * (w₁ - x) ^ (m : ℕ)) * u (w₁, z')

private theorem exists_multiplierPieces_cover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U₀ : Set (ℂ × E)} {c₂ : ℂ} {ρ r₂ : ℝ} {S₀' : Set (ℂ × (ℂ × E))} {f₀ : ℂ × (ℂ × E) → ℂ}
    (hU₀ne : U₀.Nonempty) (hρ_pos : 0 < ρ) (hρ_lt : ρ < r₂)
    (hS₀'_nd : interior S₀' = ∅)
    (hf₀ : Complex.IsMeromorphicExtOn f₀ S₀' (Metric.ball c₂ r₂ ×ˢ U₀)) :
    ∃ z'₁ ∈ U₀, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
        (p : ι → MultiplierPiece (Metric.ball c₂ r₂ ×ˢ U₀)
          (intrinsicSingularLocus f₀ S₀' (Metric.ball c₂ r₂ ×ˢ U₀))
          (regularize f₀ S₀' (Metric.ball c₂ r₂ ×ˢ U₀)) z'₁),
      Metric.closedBall c₂ ρ ⊆ ⋃ i : ι, Metric.ball (p i).x (p i).ε := by
  classical
  let Ω : Set (ℂ × (ℂ × E)) := Metric.ball c₂ r₂ ×ˢ U₀
  let Sig₀' : Set (ℂ × (ℂ × E)) := intrinsicSingularLocus f₀ S₀' Ω
  let f₀_reg : ℂ × (ℂ × E) → ℂ := regularize f₀ S₀' Ω
  obtain ⟨z'_star, hz'_star⟩ := hU₀ne
  have hcov_ball : ∀ w ∈ Metric.closedBall c₂ ρ, ∃ r_w > 0,
      Metric.ball w r_w ×ˢ Metric.ball z'_star r_w ⊆ Ω ∧
      ∃ g_w h_w : ℂ × (ℂ × E) → ℂ,
        AnalyticOnNhd ℂ g_w (Metric.ball w r_w ×ˢ Metric.ball z'_star r_w) ∧
        AnalyticOnNhd ℂ h_w (Metric.ball w r_w ×ˢ Metric.ball z'_star r_w) ∧
        (∃ q ∈ Metric.ball w r_w ×ˢ Metric.ball z'_star r_w, h_w q ≠ 0) ∧
        (Sig₀' ∩ (Metric.ball w r_w ×ˢ Metric.ball z'_star r_w) ⊆
          {z ∈ Metric.ball w r_w ×ˢ Metric.ball z'_star r_w | h_w z = 0}) ∧
        (∀ z ∈ (Metric.ball w r_w ×ˢ Metric.ball z'_star r_w) \ Sig₀',
          h_w z * f₀_reg z = g_w z) := by
    intro w hw
    have hw_ball : w ∈ Metric.ball c₂ r₂ := Metric.closedBall_subset_ball hρ_lt hw
    rcases hf₀.2 (w, z'_star) ⟨hw_ball, hz'_star⟩ with
      ⟨_, r_w, hr_w, hball_w, g_w, h_w, hg_w, hh_w, hq_w, heq_w⟩
    obtain ⟨hSig_w, hmul_w⟩ := intrinsicSingularLocus_inter_ball_subset_zeroSet
      (p := (w, z'_star)) (r := r_w) hS₀'_nd hball_w hg_w hh_w hq_w heq_w
    rw [← ball_prod_same (x := w) (y := z'_star)] at hball_w hg_w hh_w hq_w hSig_w hmul_w
    exact ⟨r_w, hr_w, hball_w, g_w, h_w, hg_w, hh_w, hq_w, hSig_w, hmul_w⟩
  choose r_w hr_w hball_w g_w h_w hg_w hh_w hq_w hSig_w hmul_w using hcov_ball
  have hcomp_K : IsCompact (Metric.closedBall c₂ ρ) := isCompact_closedBall c₂ ρ
  let ball_w : ℂ → Set ℂ := fun w ↦
    if hw : w ∈ Metric.closedBall c₂ ρ then Metric.ball w (r_w w hw / 2) else ∅
  obtain ⟨s_set, hs_set_sub, hs_fin, hs_set_cov⟩ := hcomp_K.elim_finite_subcover_image
    (c := ball_w) (fun w hw ↦ by
      dsimp only [ball_w]
      rw [dite_eq_left_of_eq_true (eq_true hw)]
      exact isOpen_ball)
    fun w hw ↦ Set.mem_iUnion₂.mpr ⟨w, hw, by
      dsimp only [ball_w]
      rw [dite_eq_left_of_eq_true (eq_true hw)]
      exact Metric.mem_ball_self (half_pos (hr_w w hw))⟩
  let s : Finset ℂ := hs_fin.toFinset
  have hs_sub : ∀ w ∈ s, w ∈ Metric.closedBall c₂ ρ := fun w hw ↦
    hs_set_sub (hs_fin.mem_toFinset.mp hw)
  have hs_cov : Metric.closedBall c₂ ρ ⊆ ⋃ w ∈ s, ball_w w := fun z hz ↦ by
    rcases Set.mem_iUnion₂.mp (hs_set_cov hz) with ⟨w, hw, hzw⟩
    exact Set.mem_iUnion₂.mpr ⟨w, hs_fin.mem_toFinset.mpr hw, hzw⟩
  have hs_ne : s.Nonempty := by
    have hc₂ : c₂ ∈ Metric.closedBall c₂ ρ := Metric.mem_closedBall_self hρ_pos.le
    rcases Set.mem_iUnion₂.mp (hs_cov hc₂) with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  let η₀ : ℝ := s.inf' hs_ne fun w ↦
    if hw : w ∈ Metric.closedBall c₂ ρ then r_w w hw else 1
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff _).mpr fun w hw ↦ by
    rw [dite_eq_left_of_eq_true (eq_true (hs_sub w hw))]
    exact hr_w w (hs_sub w hw)
  let Δ₀ : Set (ℂ × E) := Metric.ball z'_star η₀
  have hΔ₀_sub : ∀ w (hw : w ∈ s), Δ₀ ⊆ Metric.ball z'_star (r_w w (hs_sub w hw)) := by
    intro w hw
    refine Metric.ball_subset_ball ?_
    calc
      η₀ ≤ if hw' : w ∈ Metric.closedBall c₂ ρ then r_w w hw' else 1 := Finset.inf'_le _ hw
      _ = r_w w (hs_sub w hw) := dite_eq_left_of_eq_true (eq_true (hs_sub w hw))
  have hΔ₀_U₀ : Δ₀ ⊆ U₀ := by
    obtain ⟨w₀, hw₀⟩ := hs_ne
    intro z' hz'
    exact (hball_w w₀ (hs_sub w₀ hw₀)
      (show (w₀, z') ∈ Metric.ball w₀ (r_w w₀ (hs_sub w₀ hw₀)) ×ˢ
        Metric.ball z'_star (r_w w₀ (hs_sub w₀ hw₀)) from
      ⟨Metric.mem_ball_self (hr_w w₀ (hs_sub w₀ hw₀)), hΔ₀_sub w₀ hw₀ hz'⟩)).2
  have h_pt_ne : ∀ w (hw : w ∈ s), ∃ ζ_star ∈ Metric.ball w (r_w w (hs_sub w hw)),
      ∃ z'_w ∈ Δ₀, h_w w (hs_sub w hw) (ζ_star, z'_w) ≠ 0 := by
    intro w hw
    have hw' := hs_sub w hw
    have hconn : IsPreconnected (Metric.ball w (r_w w hw') ×ˢ Metric.ball z'_star (r_w w hw')) :=
      ((convex_ball w (r_w w hw')).prod (convex_ball z'_star (r_w w hw'))).isPreconnected
    have hsub_o : IsOpen (Metric.ball w (r_w w hw') ×ˢ Δ₀) := isOpen_ball.prod isOpen_ball
    have hsub_ne : (Metric.ball w (r_w w hw') ×ˢ Δ₀).Nonempty :=
      ⟨(w, z'_star), Metric.mem_ball_self (hr_w w hw'), Metric.mem_ball_self hη₀_pos⟩
    have hsub_in : Metric.ball w (r_w w hw') ×ˢ Δ₀ ⊆
        Metric.ball w (r_w w hw') ×ˢ Metric.ball z'_star (r_w w hw') :=
      Set.prod_mono Subset.rfl (hΔ₀_sub w hw)
    obtain ⟨⟨ζ_star, z'_w⟩, ⟨hζ, hz'⟩, hne⟩ :=
      exists_ne_zero_of_isPreconnected (hh_w w hw') hconn (hq_w w hw') hsub_o hsub_ne hsub_in
    exact ⟨ζ_star, hζ, z'_w, hz', hne⟩
  choose ζ_star hζ_star z'_w hz'_w hne_star using fun w : {w // w ∈ s} ↦ h_pt_ne w.1 w.2
  have hprod_ne : ∃ z'₁ ∈ Δ₀, ∀ w : {w // w ∈ s},
      h_w w.1 (hs_sub w.1 w.2) (ζ_star w, z'₁) ≠ 0 := by
    obtain ⟨z'₁, hz'₁_mem, hprod⟩ := exists_finset_prod_ne_zero_of_isOpen_isConnected
      (U := Δ₀) (s := (Finset.univ : Finset {w // w ∈ s}))
      (h := fun w z' ↦ h_w w.1 (hs_sub w.1 w.2) (ζ_star w, z'))
      isOpen_ball ((convex_ball z'_star η₀).isConnected (nonempty_ball.mpr hη₀_pos))
      (fun w _ z' hz' ↦ (hh_w w.1 (hs_sub w.1 w.2) (ζ_star w, z')
        ⟨hζ_star w, hΔ₀_sub w.1 w.2 hz'⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (fun w _ ↦ ⟨z'_w w, hz'_w w, hne_star w⟩)
    exact ⟨z'₁, hz'₁_mem, fun w ↦ Finset.prod_ne_zero_iff.mp hprod w (Finset.mem_univ w)⟩
  obtain ⟨z'₁, hz'₁_Δ₀, hz'₁_ne⟩ := hprod_ne
  have hpiece_at : ∀ x ∈ Metric.closedBall c₂ ρ,
      ∃ p : MultiplierPiece Ω Sig₀' f₀_reg z'₁, p.x = x := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hs_cov hx) with ⟨w, hws, hmem_w⟩
    dsimp only [ball_w] at hmem_w
    rw [dite_eq_left_of_eq_true (eq_true (hs_sub w hws))] at hmem_w
    have hw' := hs_sub w hws
    have hx_ball : x ∈ Metric.ball w (r_w w hw') :=
      Metric.ball_subset_ball (half_le_self (hr_w w hw').le) hmem_w
    have hslice_an : AnalyticOnNhd ℂ (fun w₁ ↦ h_w w hw' (w₁, z'₁)) (Metric.ball w (r_w w hw')) :=
      fun w₁ hw₁ ↦ (hh_w w hw' (w₁, z'₁) ⟨hw₁, hΔ₀_sub w hws hz'₁_Δ₀⟩).curry_left
    have hord_ne_top : analyticOrderAt (fun w₁ ↦ h_w w hw' (w₁, z'₁)) x ≠ ⊤ := by
      intro htop
      have hev0 : (fun w₁ ↦ h_w w hw' (w₁, z'₁)) =ᶠ[𝓝 x] 0 := analyticOrderAt_eq_top.mp htop
      have hzero := hslice_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball w (r_w w hw')).isPreconnected hx_ball hev0
      exact hz'₁_ne ⟨w, hws⟩ (hzero (hζ_star ⟨w, hws⟩))
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
    have hhh_sub : AnalyticOnNhd ℂ (h_w w hw') (Metric.ball w (r_w w hw') ×ˢ Δ₀) :=
      (hh_w w hw').mono (Set.prod_mono Subset.rfl (hΔ₀_sub w hws))
    obtain ⟨ε, δ', hε, hδ', c, u, hsub, hc, hc0, hu, hu_ne, hfac⟩ :=
      weierstrassPreparation_on_prod (isOpen_ball.prod isOpen_ball) ⟨hx_ball, hz'₁_Δ₀⟩ hhh_sub
        hd.symm
    have hsub_outer : Metric.ball x ε ×ˢ Metric.ball z'₁ δ' ⊆
        Metric.ball w (r_w w hw') ×ˢ Metric.ball z'_star (r_w w hw') := by
      intro q hq
      have h1 := hsub hq
      exact ⟨h1.1, hΔ₀_sub w hws h1.2⟩
    refine ⟨⟨x, ε, δ', hε, hδ', d, c, u, g_w w hw', h_w w hw',
      hsub_outer.trans (hball_w w hw'), (hg_w w hw').mono hsub_outer, (hh_w w hw').mono hsub_outer,
      hc, hc0, hu, hu_ne, ?_, ?_, hfac⟩, rfl⟩
    · intro z ⟨hzSig, hz_ball⟩
      exact ⟨hz_ball, (hSig_w w hw' ⟨hzSig, hsub_outer hz_ball⟩).2⟩
    · intro z ⟨hz_ball, hzSig⟩
      exact hmul_w w hw' z ⟨hsub_outer hz_ball, hzSig⟩
  choose piece hpiece_x using hpiece_at
  let ball_x : ℂ → Set ℂ := fun x ↦
    if hx : x ∈ Metric.closedBall c₂ ρ then Metric.ball x (piece x hx).ε else ∅
  obtain ⟨t_set, ht_set_sub, ht_fin, ht_set_cov⟩ := hcomp_K.elim_finite_subcover_image
    (c := ball_x) (fun x hx ↦ by
      dsimp only [ball_x]
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      exact isOpen_ball)
    fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, by
      dsimp only [ball_x]
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      exact Metric.mem_ball_self (piece x hx).hε⟩
  let t : Finset ℂ := ht_fin.toFinset
  have ht_sub : ∀ x ∈ t, x ∈ Metric.closedBall c₂ ρ := fun x hx ↦
    ht_set_sub (ht_fin.mem_toFinset.mp hx)
  have ht_ne : t.Nonempty := by
    have hc₂ : c₂ ∈ Metric.closedBall c₂ ρ := Metric.mem_closedBall_self hρ_pos.le
    rcases Set.mem_iUnion₂.mp (ht_set_cov hc₂) with ⟨x, hx, _⟩
    exact ⟨x, ht_fin.mem_toFinset.mpr hx⟩
  let ι := {x : ℂ // x ∈ t}
  have hι_ne : Nonempty ι := let ⟨x, hx⟩ := ht_ne; ⟨⟨x, hx⟩⟩
  refine ⟨z'₁, hΔ₀_U₀ hz'₁_Δ₀, ι, inferInstance, hι_ne,
    fun i ↦ piece i.1 (ht_sub i.1 i.2), ?_⟩
  intro w hw
  rcases Set.mem_iUnion₂.mp (ht_set_cov hw) with ⟨x, hx, hwx⟩
  dsimp only [ball_x] at hwx
  have hx_mem : x ∈ t := ht_fin.mem_toFinset.mpr hx
  rw [dite_eq_left_of_eq_true (eq_true (ht_sub x hx_mem))] at hwx
  refine Set.mem_iUnion.mpr ⟨⟨x, hx_mem⟩, ?_⟩
  dsimp only
  rwa [hpiece_x x (ht_sub x hx_mem)]

/-- **Uniform-degree polynomial multipliers via Weierstrass preparation**: if `f₀` is meromorphic
on `Metric.ball c₂ r₂ ×ˢ U₀` off `S₀'` and its regularization `f₀_reg` is analytic on the annulus
product `{w₁ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U₀` (with `0 < rNeg < ρ < rPos < r₂`), then
there exist a nonempty open subset `U₁ ⊆ U₀` and `k : ℕ` such that for every `z' ∈ U₁`, a nonzero
polynomial `Q` of degree `≤ k` makes `w₁ ↦ Q.eval (w₁ - c₂) * f₀_reg (w₁, z')` extend
holomorphically from the annulus to `Metric.ball c₂ rPos`. -/
theorem exists_polynomial_multiplier_of_isMeromorphicExtOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U₀ : Set (ℂ × E)} {c₂ : ℂ} {rNeg ρ rPos r₂ : ℝ} {S₀' : Set (ℂ × (ℂ × E))}
    {f₀ : ℂ × (ℂ × E) → ℂ}
    (_hU₀o : IsOpen U₀) (hU₀ne : U₀.Nonempty) (hrNeg : 0 < rNeg) (hrNeg_ρ : rNeg < ρ)
    (hρrPos : ρ < rPos) (hrPos_r₂ : rPos < r₂) (_hS₀'_sub : S₀' ⊆ Metric.ball c₂ r₂ ×ˢ U₀)
    (_hS₀'_closed : IsOpen ((Metric.ball c₂ r₂ ×ˢ U₀) \ S₀')) (hS₀'_nd : interior S₀' = ∅)
    (hf₀ : Complex.IsMeromorphicExtOn f₀ S₀' (Metric.ball c₂ r₂ ×ˢ U₀))
    (hf₀_ann : AnalyticOnNhd ℂ (regularize f₀ S₀' (Metric.ball c₂ r₂ ×ˢ U₀))
      ({w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos} ×ˢ U₀)) :
    ∃ U₁ ⊆ U₀, IsOpen U₁ ∧ U₁.Nonempty ∧ ∃ k : ℕ,
      ∀ z' ∈ U₁, ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree ≤ k ∧
        ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ (Metric.ball c₂ rPos) ∧
          ∀ w₁, rNeg < ‖w₁ - c₂‖ → ‖w₁ - c₂‖ < rPos →
            ψ w₁ = Q.eval (w₁ - c₂) * regularize f₀ S₀' (Metric.ball c₂ r₂ ×ˢ U₀) (w₁, z') := by
  classical
  let Ω : Set (ℂ × (ℂ × E)) := Metric.ball c₂ r₂ ×ˢ U₀
  let Sig₀' : Set (ℂ × (ℂ × E)) := intrinsicSingularLocus f₀ S₀' Ω
  let f₀_reg : ℂ × (ℂ × E) → ℂ := regularize f₀ S₀' Ω
  have hρ_pos : 0 < ρ := hrNeg.trans hrNeg_ρ
  have hρ_lt : ρ < r₂ := hρrPos.trans hrPos_r₂
  obtain ⟨z'₁, _, ι, _, hι_ne, p, hK_sub_cov⟩ :=
    exists_multiplierPieces_cover hU₀ne hρ_pos hρ_lt hS₀'_nd hf₀
  let δ_fin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ (p i).δ)
  have hδ_fin_pos : 0 < δ_fin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ (p i).hδ
  let U₁ : Set (ℂ × E) := Metric.ball z'₁ δ_fin
  have hU₁_sub_ball : ∀ i : ι, U₁ ⊆ Metric.ball z'₁ (p i).δ := fun i ↦
    Metric.ball_subset_ball (Finset.inf'_le (fun j : ι ↦ (p j).δ) (Finset.mem_univ i))
  have hU₁_sub_U₀ : U₁ ⊆ U₀ := fun z' hz' ↦ by
    obtain ⟨i₀⟩ := hι_ne
    exact ((p i₀).hsub_Ω (show ((p i₀).x, z') ∈
      Metric.ball (p i₀).x (p i₀).ε ×ˢ Metric.ball z'₁ (p i₀).δ from
      ⟨Metric.mem_ball_self (p i₀).hε, hU₁_sub_ball i₀ hz'⟩)).2
  let U_cov : Set ℂ := ⋃ i : ι, Metric.ball (p i).x (p i).ε
  have hU_cov_open : IsOpen U_cov := isOpen_iUnion fun _ ↦ isOpen_ball
  obtain ⟨ε_cov, hε_cov_pos, hthick_sub⟩ :=
    (isCompact_closedBall c₂ ρ).exists_thickening_subset_open hU_cov_open hK_sub_cov
  let ρ' : ℝ := (ρ + min (ρ + ε_cov) rPos) / 2
  have hρ_lt_ρ' : ρ < ρ' := by
    have : ρ < min (ρ + ε_cov) rPos := lt_min (lt_add_of_pos_right ρ hε_cov_pos) hρrPos
    dsimp only [ρ']; linarith
  have hρ'_lt_cov : ρ' < ρ + ε_cov := by
    have : min (ρ + ε_cov) rPos ≤ ρ + ε_cov := min_le_left _ _
    dsimp only [ρ']; linarith [lt_min (lt_add_of_pos_right ρ hε_cov_pos) hρrPos]
  have hball_ρ'_sub : Metric.ball c₂ ρ' ⊆ U_cov := by
    intro w₁ hw₁
    refine hthick_sub ?_
    rw [Metric.mem_thickening_iff]
    by_cases hw₁K : w₁ ∈ Metric.closedBall c₂ ρ
    · exact ⟨w₁, hw₁K, by simpa using hε_cov_pos⟩
    · rw [Metric.mem_closedBall, not_le] at hw₁K
      have hne : w₁ - c₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [h, dist_self] at hw₁K
        linarith
      let y : ℂ := c₂ + (ρ / ‖w₁ - c₂‖ : ℂ) * (w₁ - c₂)
      have hyK : y ∈ Metric.closedBall c₂ ρ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          Real.norm_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
      have hdist_y : dist w₁ y < ε_cov := by
        have hsub_y : w₁ - y = ((1 - ρ / ‖w₁ - c₂‖ : ℝ) : ℂ) * (w₁ - c₂) := by
          dsimp only [y]
          push_cast
          ring
        have hratio_pos : 0 ≤ 1 - ρ / ‖w₁ - c₂‖ := by
          rw [sub_nonneg, div_le_one (norm_pos_iff.mpr hne)]
          simpa [dist_eq_norm] using hw₁K.le
        rw [dist_eq_norm, hsub_y, norm_mul, Complex.norm_real, Real.norm_of_nonneg hratio_pos,
          sub_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
        have hw₁' : ‖w₁ - c₂‖ < ρ' := by simpa [Metric.mem_ball, dist_eq_norm] using hw₁
        linarith
      exact ⟨y, hyK, hdist_y⟩
  let k : ℕ := ∑ i : ι, (p i).d
  refine ⟨U₁, hU₁_sub_U₀, isOpen_ball, ⟨z'₁, Metric.mem_ball_self hδ_fin_pos⟩, k, ?_⟩
  intro z' hz'
  let P_poly : ι → Polynomial ℂ := fun i ↦
    (TauCeti.Polynomial.monicOfCoeff (fun m ↦ (p i).c m z')).comp (Polynomial.X + C (c₂ - (p i).x))
  have hP_monic : ∀ i : ι, (P_poly i).Monic := fun i ↦
    (TauCeti.Polynomial.monic_monicOfCoeff _).comp_X_add_C (c₂ - (p i).x)
  have hP_deg : ∀ i : ι, (P_poly i).natDegree = (p i).d := fun i ↦ by
    dsimp only [P_poly]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
      TauCeti.Polynomial.natDegree_monicOfCoeff]
  have hP_eval : ∀ i : ι, ∀ w₁ : ℂ, (P_poly i).eval (w₁ - c₂) =
      (w₁ - (p i).x) ^ (p i).d +
        ∑ m : Fin (p i).d, (p i).c m z' * (w₁ - (p i).x) ^ (m : ℕ) := by
    intro i w₁
    dsimp only [P_poly]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hlin : (w₁ - c₂) + (c₂ - (p i).x) = w₁ - (p i).x := by ring
    rw [hlin, TauCeti.Polynomial.eval_monicOfCoeff]
  let Q : Polynomial ℂ := ∏ i : ι, P_poly i
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hP_monic i
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_deg : Q.natDegree ≤ k := by
    calc
      Q.natDegree ≤ ∑ i : ι, (P_poly i).natDegree := Polynomial.natDegree_prod_le _ _
      _ = k := by simp only [k, hP_deg]
  let R_poly : ι → Polynomial ℂ := fun i ↦ ∏ j ∈ Finset.univ.erase i, P_poly j
  have hQ_split : ∀ i : ι, ∀ w₁ : ℂ, Q.eval (w₁ - c₂) =
      (P_poly i).eval (w₁ - c₂) * (R_poly i).eval (w₁ - c₂) := by
    intro i w₁
    dsimp only [Q, R_poly]
    rw [← Finset.mul_prod_erase Finset.univ P_poly (Finset.mem_univ i), Polynomial.eval_mul]
  let ψ_piece : ι → ℂ → ℂ := fun i w₁ ↦
    (R_poly i).eval (w₁ - c₂) * ((p i).g (w₁, z') / (p i).u (w₁, z'))
  have hψ_piece_an : ∀ i : ι, AnalyticOnNhd ℂ (ψ_piece i) (Metric.ball (p i).x (p i).ε) := by
    intro i w₁ hw₁
    have hR_an : AnalyticAt ℂ (fun w ↦ (R_poly i).eval (w - c₂)) w₁ :=
      ((AnalyticOnNhd.eval_polynomial (R_poly i)) (w₁ - c₂) trivial).comp_of_eq
        (analyticAt_id.sub analyticAt_const) rfl
    have hmem : (w₁, z') ∈ Metric.ball (p i).x (p i).ε ×ˢ Metric.ball z'₁ (p i).δ :=
      ⟨hw₁, hU₁_sub_ball i hz'⟩
    have hg_at : AnalyticAt ℂ (fun w ↦ (p i).g (w, z')) w₁ := ((p i).hg (w₁, z') hmem).curry_left
    have hu_at : AnalyticAt ℂ (fun w ↦ (p i).u (w, z')) w₁ := ((p i).hu (w₁, z') hmem).curry_left
    exact hR_an.mul (hg_at.div hu_at ((p i).hu_ne (w₁, z') hmem))
  have hpiece_eq_reg : ∀ i : ι, ∀ w₁ ∈ Metric.ball (p i).x (p i).ε,
      (p i).h (w₁, z') ≠ 0 → ψ_piece i w₁ = Q.eval (w₁ - c₂) * f₀_reg (w₁, z') := by
    intro i w₁ hw₁ h_ne
    have hmem : (w₁, z') ∈ Metric.ball (p i).x (p i).ε ×ˢ Metric.ball z'₁ (p i).δ :=
      ⟨hw₁, hU₁_sub_ball i hz'⟩
    have hnotSig : (w₁, z') ∉ Sig₀' := fun hs ↦ h_ne ((p i).hSig ⟨hs, hmem⟩).2
    have hmul := (p i).hmul (w₁, z') ⟨hmem, hnotSig⟩
    have hfac := (p i).hfac w₁ hw₁ z' (hU₁_sub_ball i hz')
    have hu_ne : (p i).u (w₁, z') ≠ 0 := (p i).hu_ne (w₁, z') hmem
    dsimp only [ψ_piece]
    rw [hQ_split i w₁]
    have hg_val : (p i).g (w₁, z') =
        (P_poly i).eval (w₁ - c₂) * (p i).u (w₁, z') * f₀_reg (w₁, z') := by
      rw [hP_eval i w₁, ← hfac]; exact hmul.symm
    rw [hg_val]
    field_simp [hu_ne]
  have hpiece_zero_int : ∀ i : ι,
      interior {w₁ ∈ Metric.ball (p i).x (p i).ε | (p i).h (w₁, z') = 0} = ∅ := by
    intro i
    refine zeroSet_interior_eq_empty (f := fun w₁ ↦ (p i).h (w₁, z'))
      (fun w₁ hw₁ ↦ ((p i).hh (w₁, z') ⟨hw₁, hU₁_sub_ball i hz'⟩).curry_left)
      (convex_ball (p i).x (p i).ε).isPreconnected ?_
    let pts : ℕ → ℂ := fun n ↦ (p i).x + (((p i).ε / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hpts_inj : Function.Injective pts := by
      intro a b hab
      have h1 : (((p i).ε / ((a : ℝ) + 2) : ℝ) : ℂ) =
          (((p i).ε / ((b : ℝ) + 2) : ℝ) : ℂ) := add_left_cancel hab
      have h2 : (p i).ε / ((a : ℝ) + 2) = (p i).ε / ((b : ℝ) + 2) :=
        Complex.ofReal_injective h1
      have h2_inv : ((a : ℝ) + 2)⁻¹ = ((b : ℝ) + 2)⁻¹ :=
        mul_left_cancel₀ (p i).hε.ne' (by simpa [div_eq_mul_inv] using h2)
      exact_mod_cast add_right_cancel (inv_injective h2_inv)
    have hpts_mem : ∀ n : ℕ, pts n ∈ Metric.ball (p i).x (p i).ε := fun n ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [pts, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (p i).hε.le (by positivity))]
      exact div_lt_self (p i).hε (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    let rootsFinset : Finset ℂ :=
      (P_poly i).roots.toFinset.map ⟨(· + c₂), add_left_injective c₂⟩
    obtain ⟨q, ⟨n, rfl⟩, hq_not_mem⟩ :=
      (Set.infinite_range_of_injective hpts_inj).exists_notMem_finset rootsFinset
    refine ⟨pts n, hpts_mem n, ?_⟩
    have hu_ne : (p i).u (pts n, z') ≠ 0 := (p i).hu_ne (pts n, z') ⟨hpts_mem n, hU₁_sub_ball i hz'⟩
    have hP_ne0 : (P_poly i).eval (pts n - c₂) ≠ 0 := by
      intro hp0
      apply hq_not_mem
      rw [Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨pts n - c₂, ?_, by ring⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_monic i).ne_zero]
      exact hp0
    rw [(p i).hfac (pts n) (hpts_mem n) z' (hU₁_sub_ball i hz'), ← hP_eval i (pts n)]
    exact mul_ne_zero hP_ne0 hu_ne
  have hpiece_overlap : ∀ i j : ι,
      EqOn (ψ_piece i) (ψ_piece j)
        (Metric.ball (p i).x (p i).ε ∩ Metric.ball (p j).x (p j).ε) := by
    intro i j
    let O := Metric.ball (p i).x (p i).ε ∩ Metric.ball (p j).x (p j).ε
    let Z_i := {w₁ ∈ O | (p i).h (w₁, z') = 0}
    let Z_j := {w₁ ∈ O | (p j).h (w₁, z') = 0}
    have hZ_i_int : interior Z_i = ∅ := by
      have hsub : Z_i ⊆ {w₁ ∈ Metric.ball (p i).x (p i).ε | (p i).h (w₁, z') = 0} :=
        fun w₁ hw₁ ↦ ⟨hw₁.1.1, hw₁.2⟩
      exact Set.eq_empty_of_subset_empty ((interior_mono hsub).trans (hpiece_zero_int i).le)
    have hZ_j_int : interior Z_j = ∅ := by
      have hsub : Z_j ⊆ {w₁ ∈ Metric.ball (p j).x (p j).ε | (p j).h (w₁, z') = 0} :=
        fun w₁ hw₁ ↦ ⟨hw₁.1.2, hw₁.2⟩
      exact Set.eq_empty_of_subset_empty ((interior_mono hsub).trans (hpiece_zero_int j).le)
    have hZ_ij_int : interior (Z_i ∪ Z_j) = ∅ := by
      refine interior_union_eq_empty_of_isOpen_sdiff ?_ (Set.sep_subset _ _) hZ_i_int hZ_j_int
      have heq : O \ Z_i = {w₁ ∈ O | (p i).h (w₁, z') ≠ 0} := by
        ext w₁
        simp only [Z_i, Set.mem_sdiff, Set.mem_sep_iff]
        exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, fun h0 ↦ h ⟨hb, h0⟩⟩, fun ⟨hb, h⟩ ↦ ⟨hb, fun h0 ↦ h h0.2⟩⟩
      rw [heq]
      have h_an : AnalyticOnNhd ℂ (fun w₁ ↦ (p i).h (w₁, z')) O := fun w₁ hw₁ ↦
        ((p i).hh (w₁, z') ⟨hw₁.1, hU₁_sub_ball i hz'⟩).curry_left
      exact h_an.continuousOn.isOpen_inter_preimage (isOpen_ball.inter isOpen_ball) isOpen_ne
    have hdense : O ⊆ closure (O \ (Z_i ∪ Z_j)) :=
      subset_closure_sdiff_of_isOpen_of_interior_eq_empty (isOpen_ball.inter isOpen_ball) hZ_ij_int
    have heq_good : EqOn (ψ_piece i) (ψ_piece j) (O \ (Z_i ∪ Z_j)) := by
      intro w₁ ⟨⟨hwi, hwj⟩, hw_not_Z⟩
      have hi_ne : (p i).h (w₁, z') ≠ 0 := fun h0 ↦ hw_not_Z (Or.inl ⟨⟨hwi, hwj⟩, h0⟩)
      have hj_ne : (p j).h (w₁, z') ≠ 0 := fun h0 ↦ hw_not_Z (Or.inr ⟨⟨hwi, hwj⟩, h0⟩)
      exact (hpiece_eq_reg i w₁ hwi hi_ne).trans (hpiece_eq_reg j w₁ hwj hj_ne).symm
    exact heq_good.of_subset_closure
      ((hψ_piece_an i).continuousOn.mono Set.inter_subset_left)
      ((hψ_piece_an j).continuousOn.mono Set.inter_subset_right)
      Set.sdiff_subset hdense
  let ψ_cov : ℂ → ℂ := fun w₁ ↦
    if h : ∃ i : ι, w₁ ∈ Metric.ball (p i).x (p i).ε then ψ_piece h.choose w₁ else 0
  have hψ_cov_eq : ∀ i : ι, EqOn ψ_cov (ψ_piece i) (Metric.ball (p i).x (p i).ε) := by
    intro i w₁ hw₁
    have hex : ∃ j : ι, w₁ ∈ Metric.ball (p j).x (p j).ε := ⟨i, hw₁⟩
    dsimp only [ψ_cov]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hpiece_overlap hex.choose i ⟨hex.choose_spec, hw₁⟩
  have hψ_cov_an : AnalyticOnNhd ℂ ψ_cov U_cov := by
    intro w₁ hw₁
    rcases Set.mem_iUnion.mp hw₁ with ⟨i, hwi⟩
    exact ((hψ_piece_an i) w₁ hwi).congr
      ((hψ_cov_eq i).symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hwi))
  let ann : Set ℂ := {w₁ : ℂ | rNeg < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < rPos}
  have hann_open : IsOpen ann :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hf₀_slice_an : AnalyticOnNhd ℂ (fun w₁ ↦ Q.eval (w₁ - c₂) * f₀_reg (w₁, z')) ann := by
    intro w₁ hw₁
    have hQ_at : AnalyticAt ℂ (fun w ↦ Q.eval (w - c₂)) w₁ :=
      ((AnalyticOnNhd.eval_polynomial Q) (w₁ - c₂) trivial).comp_of_eq
        (analyticAt_id.sub analyticAt_const) rfl
    have hf_at : AnalyticAt ℂ (fun w ↦ f₀_reg (w, z')) w₁ :=
      (hf₀_ann (w₁, z') ⟨hw₁, hU₁_sub_U₀ hz'⟩).curry_left
    exact hQ_at.mul hf_at
  have hoverlap_ann : EqOn ψ_cov (fun w₁ ↦ Q.eval (w₁ - c₂) * f₀_reg (w₁, z'))
      (Metric.ball c₂ ρ' ∩ ann) := by
    intro w₁ ⟨hw₁_ball, hw₁_ann⟩
    rcases Set.mem_iUnion.mp (hball_ρ'_sub hw₁_ball) with ⟨i, hwi⟩
    let O_i := Metric.ball (p i).x (p i).ε ∩ ann
    let Z_i := {w ∈ Metric.ball (p i).x (p i).ε | (p i).h (w, z') = 0}
    have hdense_i : O_i ⊆ closure (O_i \ Z_i) :=
      subset_closure_sdiff_of_isOpen_of_interior_eq_empty (isOpen_ball.inter hann_open)
        (hpiece_zero_int i)
    have heq_good : EqOn (ψ_piece i) (fun w ↦ Q.eval (w - c₂) * f₀_reg (w, z')) (O_i \ Z_i) := by
      intro w ⟨⟨hw_i, _⟩, hw_not_Z⟩
      have hw_ne : (p i).h (w, z') ≠ 0 := fun h0 ↦ hw_not_Z ⟨hw_i, h0⟩
      exact hpiece_eq_reg i w hw_i hw_ne
    have heq_O : EqOn (ψ_piece i) (fun w ↦ Q.eval (w - c₂) * f₀_reg (w, z')) O_i :=
      heq_good.of_subset_closure
        ((hψ_piece_an i).continuousOn.mono Set.inter_subset_left)
        (hf₀_slice_an.continuousOn.mono Set.inter_subset_right)
        Set.sdiff_subset hdense_i
    exact (hψ_cov_eq i hwi).trans (heq_O ⟨hwi, hw₁_ann⟩)
  let ψ : ℂ → ℂ := fun w₁ ↦
    if w₁ ∈ Metric.ball c₂ ρ' then ψ_cov w₁ else Q.eval (w₁ - c₂) * f₀_reg (w₁, z')
  have hψ_eq_ball : EqOn ψ ψ_cov (Metric.ball c₂ ρ') := fun w₁ hw₁ ↦ by
    simp only [ψ, ite_eq_left_iff]
    intro h
    exact absurd hw₁ h
  have hψ_eq_ann : EqOn ψ (fun w₁ ↦ Q.eval (w₁ - c₂) * f₀_reg (w₁, z')) ann := fun w₁ hw₁ ↦ by
    dsimp only [ψ]
    split_ifs with hmem
    · exact hoverlap_ann ⟨hmem, hw₁⟩
    · rfl
  refine ⟨Q, hQ_ne, hQ_deg, ψ, ?_, fun w₁ hr_lt hlt_rPos ↦ hψ_eq_ann ⟨hr_lt, hlt_rPos⟩⟩
  intro w₁ hw₁
  by_cases hmem : w₁ ∈ Metric.ball c₂ ρ'
  · exact (hψ_cov_an w₁ (hball_ρ'_sub hmem)).congr
      (hψ_eq_ball.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hmem))
  · have hw₁_ann : w₁ ∈ ann := by
      rw [Metric.mem_ball, dist_eq_norm] at hmem hw₁
      push Not at hmem
      exact ⟨by linarith, hw₁⟩
    exact (hf₀_slice_an w₁ hw₁_ann).congr
      (hψ_eq_ann.symm.eventuallyEq_of_mem (hann_open.mem_nhds hw₁_ann))

end Multiplier

end PaperLib.SeveralComplexVariables
