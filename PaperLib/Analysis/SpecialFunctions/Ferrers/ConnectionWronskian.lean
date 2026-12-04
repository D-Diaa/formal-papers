module

public import PaperLib.Analysis.SpecialFunctions.Ferrers.FerrersP

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexConnection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Connection Formula and Wronskian for Ferrers Functions of the First Kind

Extends the complex-analytic theory of the Ferrers function of the first kind
`PaperLib.Complex.ferrersP` from `PaperLib.Analysis.SpecialFunctions.Ferrers.FerrersP` with:

1. **Degree reflection and unregularized `${}_2F_1$` representation**:
   - `PaperLib.Complex.ferrersP_neg_degree_sub_one`: $\mathsf{P}_{-\nu - 1}^\mu(x) =
     \mathsf{P}_\nu^\mu(x)$ throughout `PaperLib.Complex.ferrersDomain`;
   - `PaperLib.Complex.ferrersP_eq_ordinaryHypergeometric` and
     `PaperLib.Complex.ferrersP_ofReal_eq_ordinaryHypergeometric`: equivalence with the
     unregularized Gauss series $\Gamma(1 - \mu)^{-1} ((1 + x)/(1 - x))^{\mu/2}
     {}_2F_1(-\nu, \nu + 1; 1 - \mu; (1 - x)/2)$ when $\|(1 - x)/2\| < 1$ and
     $(1 - \mu) + n \neq 0$ ($\forall n \in \mathbb{N}$).
2. **Real-interval restriction calculus on `(-1, 1)`**:
   - `PaperLib.Complex.hasDerivAt_ferrersP_ofReal`,
     `PaperLib.Complex.differentiableAt_ferrersP_ofReal`, `PaperLib.Complex.deriv_ferrersP_ofReal`,
     `PaperLib.Complex.hasDerivAt_deriv_ferrersP_ofReal`,
     `PaperLib.Complex.differentiableAt_deriv_ferrersP_ofReal`,
     `PaperLib.Complex.deriv2_ferrersP_ofReal`, and `PaperLib.Complex.ferrersP_ofReal_ode` for all
     $\nu, \mu \in \mathbb{C}$ and $\xi \in (-1, 1)$.
3. **Two-branch hypergeometric connection formula around `ξ = -1`**:
   - `PaperLib.Complex.ferrersP_connection` expressing $\mathsf{P}_\nu^\mu(\xi)$ on $(-1, 1)$ for
     $\mu \notin \mathbb{Z}$ as a linear combination of branches at $(1 + \xi)/2$.
4. **Abel–Liouville Wronskian on `PaperLib.Complex.ferrersDomain` and `(-1, 1)`**:
   - `PaperLib.Complex.ferrersP_wronskian` and `PaperLib.Complex.ferrersP_ofReal_wronskian` proving
     $\mathcal{W}\{\mathsf{P}_\nu^\mu, \mathsf{P}_\nu^{-\mu}\}(x) =
     \frac{2 \sin(\mu\pi)}{\pi(x^2 - 1)}$ for all $\nu, \mu \in \mathbb{C}$, together with the
     integer-order degeneracy `PaperLib.Complex.ferrersP_wronskian_int_eq_zero`.

## Main declarations

* `PaperLib.Complex.ferrersP_neg_degree_sub_one`,
  `PaperLib.Complex.ferrersP_eq_ordinaryHypergeometric`,
  `PaperLib.Complex.ferrersP_ofReal_eq_ordinaryHypergeometric`.
* `PaperLib.Complex.hasDerivAt_ferrersP_ofReal`,
  `PaperLib.Complex.differentiableAt_ferrersP_ofReal`, `PaperLib.Complex.deriv_ferrersP_ofReal`,
  `PaperLib.Complex.hasDerivAt_deriv_ferrersP_ofReal`,
  `PaperLib.Complex.differentiableAt_deriv_ferrersP_ofReal`,
  `PaperLib.Complex.deriv2_ferrersP_ofReal`, `PaperLib.Complex.ferrersP_ofReal_ode`.
* `PaperLib.Complex.ferrersP_connection`.
* `PaperLib.Complex.ferrersP_wronskian`, `PaperLib.Complex.ferrersP_ofReal_wronskian`,
  `PaperLib.Complex.ferrersP_wronskian_int_eq_zero`.

## References

* F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark (eds.),
  *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, §14.2–14.3.
* F. W. J. Olver and J. M. Smith, "Associated Legendre functions on the cut",
  *J. Comput. Phys.* 51 (1983), no. 3, 502–518.
-/

public section

noncomputable section

open Filter Polynomial
open scoped Nat Real Topology

namespace PaperLib.Complex

open _root_.Complex

section SymmetryAndRealRestriction

/-- Degree reflection symmetry $\mathsf{P}_{-\nu - 1}^\mu(x) = \mathsf{P}_\nu^\mu(x)$ throughout
`PaperLib.Complex.ferrersDomain`. -/
theorem ferrersP_neg_degree_sub_one (ν μ : ℂ) {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersP (-ν - 1) μ x = ferrersP ν μ x := by
  rw [ferrersP_def, ferrersP_def]
  have h1 : -ν - 1 + 1 = -ν := by ring
  have h2 : -(-ν - 1) = ν + 1 := by ring
  rw [h1, h2,
    regularizedGaussHGFunCut_symm (-ν) (ν + 1) (1 - μ) (one_sub_div_two_mem_cutPlane hx)]

/-- Unregularized Gauss hypergeometric representation of `PaperLib.Complex.ferrersP` whenever
`‖(1 - x) / 2‖ < 1` and `(1 - μ) + n ≠ 0` for all `n : ℕ`. -/
theorem ferrersP_eq_ordinaryHypergeometric (ν μ : ℂ) (hμ : ∀ n : ℕ, (1 - μ) + n ≠ 0)
    {x : ℂ} (hx : ‖(1 - x) / 2‖ < 1) :
    ferrersP ν μ x =
      (Gamma (1 - μ))⁻¹ * ((1 + x) / (1 - x)) ^ (μ / 2) *
        ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) ((1 - x) / 2) := by
  have hc : ∀ k : ℕ, 1 - μ ≠ -(k : ℂ) := fun k hk ↦ hμ k (by linear_combination hk)
  rw [ferrersP_def, regularizedGaussHGFunCut_eq_regularizedGaussHGFun (ν + 1) (-ν) (1 - μ) hx,
    ← ordinaryHypergeometric_div_Gamma_eq hc, ordinaryHypergeometric_symm, div_eq_mul_inv]
  ring

/-- Real-interval unregularized Gauss hypergeometric representation of `PaperLib.Complex.ferrersP`
for `ξ ∈ (-1, 1)` and `(1 - μ) + n ≠ 0` (`∀ n : ℕ`). -/
theorem ferrersP_ofReal_eq_ordinaryHypergeometric (ν μ : ℂ) (hμ : ∀ n : ℕ, (1 - μ) + n ≠ 0)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersP ν μ ξ =
      (Gamma (1 - μ))⁻¹ * (((1 + ξ) / (1 - ξ) : ℝ) : ℂ) ^ (μ / 2) *
        ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) (((1 - ξ) / 2 : ℝ) : ℂ) := by
  have hz_eq : (1 - (ξ : ℂ)) / 2 = (((1 - ξ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hr_eq : (1 + (ξ : ℂ)) / (1 - (ξ : ℂ)) = (((1 + ξ) / (1 - ξ) : ℝ) : ℂ) := by
    push_cast; rfl
  have hz_norm : ‖(1 - (ξ : ℂ)) / 2‖ < 1 := by
    rw [hz_eq, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hξ.2])]
    linarith [hξ.1]
  rw [ferrersP_eq_ordinaryHypergeometric ν μ hμ hz_norm, hz_eq, hr_eq]

/-- Real derivative of `t ↦ PaperLib.Complex.ferrersP ν μ t` at `ξ ∈ (-1, 1)` agrees with the
complex derivative `deriv (PaperLib.Complex.ferrersP ν μ) (ξ : ℂ)`. -/
theorem hasDerivAt_ferrersP_ofReal (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ ferrersP ν μ t) (deriv (ferrersP ν μ) (ξ : ℂ)) ξ :=
  ((analyticOnNhd_ferrersP ν μ (ξ : ℂ)
    (ofReal_mem_ferrersDomain hξ)).differentiableAt.hasDerivAt).comp_ofReal

/-- Differentiability over `ℝ` of `t ↦ PaperLib.Complex.ferrersP ν μ t` at `ξ ∈ (-1, 1)`. -/
theorem differentiableAt_ferrersP_ofReal (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (fun t : ℝ ↦ ferrersP ν μ t) ξ :=
  (hasDerivAt_ferrersP_ofReal ν μ hξ).differentiableAt

/-- First real derivative of `t ↦ PaperLib.Complex.ferrersP ν μ t` on `(-1, 1)` equals the
complex derivative at `(ξ : ℂ)`. -/
theorem deriv_ferrersP_ofReal (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun t : ℝ ↦ ferrersP ν μ t) ξ = deriv (ferrersP ν μ) (ξ : ℂ) :=
  (hasDerivAt_ferrersP_ofReal ν μ hξ).deriv

/-- Second real derivative `HasDerivAt` for `t ↦ PaperLib.Complex.ferrersP ν μ t` on `(-1, 1)`. -/
theorem hasDerivAt_deriv_ferrersP_ofReal (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (fun t : ℝ ↦ ferrersP ν μ t))
      (deriv (deriv (ferrersP ν μ)) (ξ : ℂ)) ξ := by
  have hev : deriv (fun t : ℝ ↦ ferrersP ν μ t) =ᶠ[𝓝 ξ]
      fun t : ℝ ↦ deriv (ferrersP ν μ) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with t ht
    exact deriv_ferrersP_ofReal ν μ ht
  exact (((analyticOnNhd_ferrersP ν μ).deriv (ξ : ℂ)
    (ofReal_mem_ferrersDomain hξ)).differentiableAt.hasDerivAt.comp_ofReal).congr_of_eventuallyEq
    hev

/-- Differentiability over `ℝ` of `deriv (fun t : ℝ ↦ PaperLib.Complex.ferrersP ν μ t)` on
`(-1, 1)`. -/
theorem differentiableAt_deriv_ferrersP_ofReal (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (fun t : ℝ ↦ ferrersP ν μ t)) ξ :=
  (hasDerivAt_deriv_ferrersP_ofReal ν μ hξ).differentiableAt

/-- Second real derivative of `t ↦ PaperLib.Complex.ferrersP ν μ t` on `(-1, 1)` equals the
second complex derivative at `(ξ : ℂ)`. -/
theorem deriv2_ferrersP_ofReal (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (fun t : ℝ ↦ ferrersP ν μ t)) ξ = deriv (deriv (ferrersP ν μ)) (ξ : ℂ) :=
  (hasDerivAt_deriv_ferrersP_ofReal ν μ hξ).deriv

/-- **Associated Legendre differential equation on `(-1, 1)`** for the real-variable restriction
`t ↦ PaperLib.Complex.ferrersP ν μ t`, valid unconditionally for all `ν, μ : ℂ` and `ξ ∈ (-1, 1)`.
-/
theorem ferrersP_ofReal_ode (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - (ξ : ℂ) ^ 2) * deriv (deriv (fun t : ℝ ↦ ferrersP ν μ t)) ξ -
      2 * (ξ : ℂ) * deriv (fun t : ℝ ↦ ferrersP ν μ t) ξ +
      (ν * (ν + 1) - μ ^ 2 / (1 - (ξ : ℂ) ^ 2)) * ferrersP ν μ ξ = 0 := by
  rw [deriv_ferrersP_ofReal ν μ hξ, deriv2_ferrersP_ofReal ν μ hξ]
  exact ferrersP_ode ν μ (ofReal_mem_ferrersDomain hξ)

end SymmetryAndRealRestriction

section ConnectionFormula

private def eulerRHS (a b c : ℂ) (x : ℝ) : ℂ :=
  ((1 - x : ℝ) : ℂ) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c (x : ℂ)

private lemma eulerRHS_ofReal (a b c x : ℝ) (hx : x < 1) :
    eulerRHS (a : ℂ) (b : ℂ) (c : ℂ) x =
      (((1 - x) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c x : ℝ) : ℂ) := by
  have h1x : 0 ≤ 1 - x := (sub_pos.mpr hx).le
  have hpow : (((1 - x : ℝ) : ℂ) ^ ((c : ℂ) - a - b)) = (((1 - x) ^ (c - a - b) : ℝ) : ℂ) := by
    rw [← ofReal_sub, ← ofReal_sub, ofReal_cpow h1x]
  simp only [eulerRHS, ← ofReal_sub, ordinaryHypergeometric_ofReal]
  simp only [← ofReal_sub] at hpow
  rw [hpow, ofReal_mul]

private lemma isClosed_range_neg_natCast :
    IsClosed (Set.range (fun n : ℕ ↦ -(n : ℂ))) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  by_cases hzre : 0 < z.re
  · refine ⟨{w : ℂ | 0 < w.re}, fun w hw ↦ ?_, isOpen_lt continuous_const continuous_re, hzre⟩
    rintro ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, neg_re, natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · let m : ℕ := ⌊-z.re⌋₊
    have h0 : z ≠ -(m : ℂ) := fun h ↦ hz ⟨m, h.symm⟩
    have h1 : z ≠ -((m + 1 : ℕ) : ℂ) := fun h ↦ hz ⟨m + 1, h.symm⟩
    set δ : ℝ := min ‖z - -(m : ℂ)‖ ‖z - -((m + 1 : ℕ) : ℂ)‖
    have hδ : 0 < δ := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr h0))
      (norm_pos_iff.mpr (sub_ne_zero.mpr h1))
    refine ⟨Metric.ball z (min δ 1 / 2), fun u hu ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    rintro ⟨n, rfl⟩
    dsimp only at hu
    rw [Metric.mem_ball, _root_.Complex.dist_eq] at hu
    have hle : ‖z - -(n : ℂ)‖ < min δ 1 / 2 := by simpa [norm_sub_rev] using hu
    have hre_dist : |(n : ℝ) + z.re| ≤ ‖z - -(n : ℂ)‖ := by
      have h := _root_.Complex.abs_re_le_norm (z - -(n : ℂ))
      simpa [sub_re, neg_re, natCast_re, sub_eq_add_neg, add_comm] using h
    have hre_lt : |(n : ℝ) + z.re| < 1 / 2 :=
      hre_dist.trans_lt (hle.trans_le (by linarith [min_le_right δ 1]))
    have hm_le : (m : ℝ) ≤ -z.re := Nat.floor_le (by linarith)
    have hm_lt : -z.re < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rcases le_or_gt n m with hnm | hmn
    · rcases eq_or_lt_of_le hnm with rfl | hlt
      · have hle_d : δ ≤ ‖z - -(m : ℂ)‖ := min_le_left _ _
        linarith [min_le_left δ 1]
      · have hn1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
        linarith [(abs_lt.mp hre_lt).1]
    · have hmn1 : m + 1 ≤ n := hmn
      rcases eq_or_lt_of_le hmn1 with rfl | hlt
      · have hle_d : δ ≤ ‖z - -((m + 1 : ℕ) : ℂ)‖ := min_le_right _ _
        linarith [min_le_left δ 1]
      · have hn2 : (m : ℝ) + 2 ≤ n := by
          have h' : ((m + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hlt
          push_cast at h'; linarith
        linarith [(abs_lt.mp hre_lt).2]

private lemma exists_real_not_mem_countable (S : Set ℂ) (hS : S.Countable) :
    ∃ r : ℝ, (r : ℂ) ∉ S := by
  have hpre : ((fun r : ℝ ↦ (r : ℂ)) ⁻¹' S).Countable := hS.preimage ofReal_injective
  have huniv : ¬ (Set.univ : Set ℝ).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ, Cardinal.mk_real, not_le]
    exact Cardinal.aleph0_lt_continuum
  by_contra h; push Not at h
  exact huniv (hpre.mono fun r _ ↦ h r)

private lemma frequently_ofReal_mem {U : Set ℂ} (hU : IsOpen U) {c₀ : ℝ} (hc₀ : (c₀ : ℂ) ∈ U)
    {P : ℂ → Prop} (hP : ∀ c : ℝ, (c : ℂ) ∈ U → P (c : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (c₀ : ℂ), P z := by
  rw [Filter.frequently_iff]
  intro s hs
  rw [mem_nhdsWithin] at hs
  obtain ⟨t, ht_open, htc₀, hts⟩ := hs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hU.inter ht_open) (c₀ : ℂ) ⟨hc₀, htc₀⟩
  have hball : dist ((c₀ + δ / 2 : ℝ) : ℂ) (c₀ : ℂ) < δ := by
    rw [_root_.Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have hsub : c₀ + δ / 2 - c₀ = δ / 2 := by ring
    rw [hsub, abs_div, abs_of_pos hδ_pos]
    norm_num; linarith
  have hmem : ((c₀ + δ / 2 : ℝ) : ℂ) ∈ U ∩ t := hδ hball
  have hne : ((c₀ + δ / 2 : ℝ) : ℂ) ≠ (c₀ : ℂ) := fun h ↦ by
    have := ofReal_injective h; linarith
  exact ⟨((c₀ + δ / 2 : ℝ) : ℂ), hts ⟨hmem.2, hne⟩, hP (c₀ + δ / 2) hmem.1⟩

private lemma analyticAt_cpow_const_of_pos {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w : ℂ ↦ (r : ℂ) ^ (f w)) z := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have heq : (fun w : ℂ ↦ (r : ℂ) ^ (f w)) = fun w ↦ exp (log (r : ℂ) * f w) :=
    funext fun w ↦ cpow_def_of_ne_zero hr_ne (f w)
  rw [heq]
  exact (analyticAt_const.mul hf).cexp

private lemma euler_real_ab_complex_c (a b : ℝ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric (a : ℂ) (b : ℂ) c (x : ℂ) = eulerRHS (a : ℂ) (b : ℂ) c x := by
  let S : Set ℂ := Set.range (fun n : ℕ ↦ -(n : ℂ))
  let U : Set ℂ := Sᶜ
  have hS_count : S.Countable := Set.countable_range _
  have hU_open : IsOpen U := isClosed_range_neg_natCast.isOpen_compl
  have hU_pre : IsPreconnected U :=
    (hS_count.isConnected_compl_of_one_lt_rank
      (by simp [_root_.Complex.rank_real_complex])).isPreconnected
  have hcU : c ∈ U := fun ⟨n, hn⟩ ↦ hc n (by linear_combination -hn)
  obtain ⟨c₀, hc₀⟩ := exists_real_not_mem_countable S hS_count
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hL_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric (a : ℂ) (b : ℂ) w (x : ℂ)) U :=
    analyticOnNhd_ordinaryHypergeometric_param hU_open (differentiableOn_const _)
      (differentiableOn_const _) differentiableOn_id
      (fun w hw n hn ↦ by simp only [id_eq] at hn; exact hw ⟨n, by linear_combination -hn⟩)
      hx_norm
  have hR_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ eulerRHS (a : ℂ) (b : ℂ) w x) U := by
    intro w hw
    have hg : AnalyticAt ℂ
        (fun u : ℂ ↦ ordinaryHypergeometric (u - a) (u - b) u (x : ℂ)) w :=
      analyticOnNhd_ordinaryHypergeometric_param hU_open
        (differentiableOn_id.sub (differentiableOn_const _))
        (differentiableOn_id.sub (differentiableOn_const _))
        differentiableOn_id
        (fun u hu n hn ↦ by simp only [id_eq] at hn; exact hu ⟨n, by linear_combination -hn⟩)
        hx_norm w hw
    have hp : AnalyticAt ℂ (fun u : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (u - a - b)) w :=
      analyticAt_cpow_const_of_pos (sub_pos.mpr hx.2)
        ((analyticAt_id.sub analyticAt_const).sub analyticAt_const)
    exact hp.mul hg
  have hfreq : ∃ᶠ w in 𝓝[≠] (c₀ : ℂ),
      ordinaryHypergeometric (a : ℂ) (b : ℂ) w (x : ℂ) = eulerRHS (a : ℂ) (b : ℂ) w x := by
    refine frequently_ofReal_mem hU_open hc₀ fun r hr ↦ ?_
    have hr_nat : ∀ n : ℕ, r + n ≠ 0 := fun n hn ↦
      hr ⟨n, by dsimp only; exact_mod_cast (by linarith : -(n : ℝ) = r)⟩
    have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
    rw [ordinaryHypergeometric_ofReal, eulerRHS_ofReal a b r x hx.2,
      Real.ordinaryHypergeometric_euler_transform a b hr_nat hx_abs]
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hU_pre hc₀ hfreq hcU

private lemma euler_complex_a_real_b_complex_c (a : ℂ) (b : ℝ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a (b : ℂ) c (x : ℂ) = eulerRHS a (b : ℂ) c x := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hL_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric w (b : ℂ) c (x : ℂ)) Set.univ :=
    analyticOnNhd_ordinaryHypergeometric_param isOpen_univ differentiableOn_id
      (differentiableOn_const _) (differentiableOn_const _) (fun _ _ n ↦ hc n) hx_norm
  have hR_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ eulerRHS w (b : ℂ) c x) Set.univ := by
    intro w _
    have hg : AnalyticAt ℂ
        (fun u : ℂ ↦ ordinaryHypergeometric (c - u) (c - (b : ℂ)) c (x : ℂ)) w :=
      analyticOnNhd_ordinaryHypergeometric_param isOpen_univ
        ((differentiableOn_const _).sub differentiableOn_id)
        (differentiableOn_const _) (differentiableOn_const _)
        (fun _ _ n ↦ hc n) hx_norm w trivial
    have hp : AnalyticAt ℂ (fun u : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (c - u - (b : ℂ))) w :=
      analyticAt_cpow_const_of_pos (sub_pos.mpr hx.2)
        ((analyticAt_const.sub analyticAt_id).sub analyticAt_const)
    exact hp.mul hg
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
      ordinaryHypergeometric w (b : ℂ) c (x : ℂ) = eulerRHS w (b : ℂ) c x :=
    frequently_ofReal_mem isOpen_univ trivial fun r _ ↦ euler_real_ab_complex_c r b hc hx
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana isPreconnected_univ trivial
    hfreq trivial

private lemma ordinaryHypergeometric_euler_transform_real (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c (x : ℂ) =
      ((1 - x : ℝ) : ℂ) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c (x : ℂ) := by
  change ordinaryHypergeometric a b c (x : ℂ) = eulerRHS a b c x
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hL_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ordinaryHypergeometric a w c (x : ℂ)) Set.univ :=
    analyticOnNhd_ordinaryHypergeometric_param isOpen_univ (differentiableOn_const _)
      differentiableOn_id (differentiableOn_const _) (fun _ _ n ↦ hc n) hx_norm
  have hR_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ eulerRHS a w c x) Set.univ := by
    intro w _
    have hg : AnalyticAt ℂ
        (fun u : ℂ ↦ ordinaryHypergeometric (c - a) (c - u) c (x : ℂ)) w :=
      analyticOnNhd_ordinaryHypergeometric_param isOpen_univ
        (differentiableOn_const _) ((differentiableOn_const _).sub differentiableOn_id)
        (differentiableOn_const _) (fun _ _ n ↦ hc n) hx_norm w trivial
    have hp : AnalyticAt ℂ (fun u : ℂ ↦ ((1 - x : ℝ) : ℂ) ^ (c - a - u)) w :=
      analyticAt_cpow_const_of_pos (sub_pos.mpr hx.2)
        ((analyticAt_const.sub analyticAt_const).sub analyticAt_id)
    exact hp.mul hg
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
      ordinaryHypergeometric a w c (x : ℂ) = eulerRHS a w c x :=
    frequently_ofReal_mem isOpen_univ trivial fun r _ ↦
      euler_complex_a_real_b_complex_c a r hc hx
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana isPreconnected_univ trivial
    hfreq trivial

private lemma inv_Gamma_neg_mul_Gamma_add_one (ν : ℂ) :
    (Gamma (-ν) * Gamma (ν + 1))⁻¹ = -(_root_.Complex.sin (Real.pi * ν) / Real.pi) := by
  have hrefl := _root_.Complex.Gamma_mul_Gamma_one_sub (-ν)
  have h1 : 1 - -ν = ν + 1 := by ring
  have h2 : Real.pi * -ν = -(Real.pi * ν) := by ring
  rw [h1, h2, _root_.Complex.sin_neg] at hrefl
  rw [hrefl, inv_div, neg_div]

private lemma cpow_ratio_identity (μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    (((1 + ξ) / (1 - ξ) : ℝ) : ℂ) ^ (μ / 2) *
      ((((1 + ξ) / 2 : ℝ) : ℂ) ^ (-μ) * (((1 - ξ) / 2 : ℝ) : ℂ) ^ μ) =
      (((1 - ξ) / (1 + ξ) : ℝ) : ℂ) ^ (μ / 2) := by
  have hp : 0 < 1 + ξ := by linarith [hξ.1]
  have hq : 0 < 1 - ξ := by linarith [hξ.2]
  have hr1 : 0 < (1 + ξ) / (1 - ξ) := div_pos hp hq
  have hr2 : 0 < (1 + ξ) / 2 := half_pos hp
  have hr3 : 0 < (1 - ξ) / 2 := half_pos hq
  have hr4 : 0 < (1 - ξ) / (1 + ξ) := div_pos hq hp
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr1.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr2.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr3.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr4.ne'),
    ← exp_add, ← exp_add]
  congr 1
  rw [← ofReal_log hr1.le, ← ofReal_log hr2.le, ← ofReal_log hr3.le, ← ofReal_log hr4.le,
    Real.log_div hp.ne' hq.ne', Real.log_div hp.ne' two_ne_zero,
    Real.log_div hq.ne' two_ne_zero, Real.log_div hq.ne' hp.ne']
  push_cast
  ring

/-- **Two-branch hypergeometric connection formula for `PaperLib.Complex.ferrersP` on
`(-1, 1)`**: for all `ν, μ : ℂ` with `μ ∉ ℤ` and every `ξ ∈ (-1, 1)`,
$$\mathsf{P}_\nu^\mu(\xi) =
  \frac{\Gamma(-\mu)}{\Gamma(1 + \nu - \mu)\,\Gamma(-\nu - \mu)}
  \left(\frac{1 + \xi}{1 - \xi}\right)^{\mu/2}
  {}_2F_1\!\left(-\nu, \nu + 1; 1 + \mu; \frac{1 + \xi}{2}\right) -
  \frac{\sin(\pi\nu)}{\pi}\,\Gamma(\mu)
  \left(\frac{1 - \xi}{1 + \xi}\right)^{\mu/2}
  {}_2F_1\!\left(-\nu, \nu + 1; 1 - \mu; \frac{1 + \xi}{2}\right).$$ -/
theorem ferrersP_connection (ν μ : ℂ) (hμ : ∀ k : ℤ, μ ≠ k)
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersP ν μ ξ =
      (Gamma (-μ) / (Gamma (1 + ν - μ) * Gamma (-ν - μ))) *
        (((1 + ξ) / (1 - ξ) : ℝ) : ℂ) ^ (μ / 2) *
        ordinaryHypergeometric (-ν) (ν + 1) (1 + μ) (((1 + ξ) / 2 : ℝ) : ℂ) -
      (_root_.Complex.sin (Real.pi * ν) / Real.pi) * Gamma μ *
        (((1 - ξ) / (1 + ξ) : ℝ) : ℂ) ^ (μ / 2) *
        ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) (((1 + ξ) / 2 : ℝ) : ℂ) := by
  have hc : ∀ n : ℕ, (1 - μ) + n ≠ 0 := fun n hn ↦
    hμ ((n : ℤ) + 1) (by push_cast; linear_combination -hn)
  have hcab : ∀ k : ℤ, (1 - μ) - (-ν) - (ν + 1) ≠ k := fun k hk ↦
    hμ (-k) (by push_cast; linear_combination -hk)
  have hx : (1 - ξ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  have h1x : (1 + ξ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hconn := ordinaryHypergeometric_connection_one_sub (a := -ν) (b := ν + 1) hc hcab hx
  have heuler := ordinaryHypergeometric_euler_transform_real (-ν) (ν + 1) hc h1x
  have h1x_cast : 1 - (((1 - ξ) / 2 : ℝ) : ℂ) = (((1 + ξ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have h1x_sub : ((1 - (1 - ξ) / 2 : ℝ) : ℂ) = (((1 + ξ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have h1y_sub : ((1 - (1 + ξ) / 2 : ℝ) : ℂ) = (((1 - ξ) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hparam1 : (1 - μ) - (-ν) - (ν + 1) = -μ := by ring
  have hparam2 : -ν + (ν + 1) - (1 - μ) + 1 = 1 + μ := by ring
  have hparam3 : -ν + (ν + 1) - (1 - μ) = μ := by ring
  have hparam4 : (1 - μ) - (-ν) = 1 + ν - μ := by ring
  have hparam5 : (1 - μ) - (ν + 1) = -ν - μ := by ring
  have hparam6 : -μ + 1 = 1 - μ := by ring
  rw [h1x_cast, h1x_sub, hparam1, hparam2, hparam3, hparam4, hparam5, hparam6] at hconn
  rw [h1y_sub, hparam1, hparam4, hparam5] at heuler
  have hGamma_ne : Gamma (1 - μ) ≠ 0 := Gamma_ne_zero fun m hm ↦
    hμ ((m : ℤ) + 1) (by push_cast; linear_combination -hm)
  have h1m_ne : (((1 - ξ) / 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by linarith [hξ.2] : (1 - ξ) / 2 ≠ 0)
  have heuler' : ordinaryHypergeometric (1 + ν - μ) (-ν - μ) (1 - μ) (((1 + ξ) / 2 : ℝ) : ℂ) =
      (((1 - ξ) / 2 : ℝ) : ℂ) ^ μ *
        ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) (((1 + ξ) / 2 : ℝ) : ℂ) := by
    rw [heuler, ← mul_assoc, ← cpow_add _ _ h1m_ne, add_neg_cancel, cpow_zero, one_mul]
  rw [ferrersP_ofReal_eq_ordinaryHypergeometric ν μ hc hξ, hconn, heuler']
  have hcpow := cpow_ratio_identity μ hξ
  have hrefl := inv_Gamma_neg_mul_Gamma_add_one ν
  have hdecomp : (Gamma (1 - μ))⁻¹ * (((1 + ξ) / (1 - ξ) : ℝ) : ℂ) ^ (μ / 2) *
      ((Gamma (1 - μ) * Gamma (-μ) / (Gamma (1 + ν - μ) * Gamma (-ν - μ))) *
          ordinaryHypergeometric (-ν) (ν + 1) (1 + μ) (((1 + ξ) / 2 : ℝ) : ℂ) +
        (((1 + ξ) / 2 : ℝ) : ℂ) ^ (-μ) *
          (Gamma (1 - μ) * Gamma μ / (Gamma (-ν) * Gamma (ν + 1))) *
          ((((1 - ξ) / 2 : ℝ) : ℂ) ^ μ *
            ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) (((1 + ξ) / 2 : ℝ) : ℂ))) =
      (Gamma (1 - μ) * (Gamma (1 - μ))⁻¹) *
        ((Gamma (-μ) / (Gamma (1 + ν - μ) * Gamma (-ν - μ))) *
          (((1 + ξ) / (1 - ξ) : ℝ) : ℂ) ^ (μ / 2) *
          ordinaryHypergeometric (-ν) (ν + 1) (1 + μ) (((1 + ξ) / 2 : ℝ) : ℂ) +
        ((Gamma (-ν) * Gamma (ν + 1))⁻¹ * Gamma μ) *
          ((((1 + ξ) / (1 - ξ) : ℝ) : ℂ) ^ (μ / 2) *
            ((((1 + ξ) / 2 : ℝ) : ℂ) ^ (-μ) * (((1 - ξ) / 2 : ℝ) : ℂ) ^ μ)) *
          ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) (((1 + ξ) / 2 : ℝ) : ℂ)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hdecomp, mul_inv_cancel₀ hGamma_ne, one_mul, hcpow, hrefl]
  ring

end ConnectionFormula

section Wronskian

private def ferrersWronskian (ν μ x : ℂ) : ℂ :=
  ferrersP ν μ x * deriv (ferrersP ν (-μ)) x - deriv (ferrersP ν μ) x * ferrersP ν (-μ) x

private lemma deriv_ferrersP_eq (ν m : ℂ) {w : ℂ} (hw : w ∈ ferrersDomain) :
    deriv (ferrersP ν m) w =
      (m / (1 - w ^ 2)) * ((1 + w) / (1 - w)) ^ (m / 2) *
          regularizedGaussHGFunCut (ν + 1) (-ν) (1 - m) ((1 - w) / 2) +
        ((1 + w) / (1 - w)) ^ (m / 2) *
          (-(1 / 2 : ℂ) *
            deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - m)) ((1 - w) / 2)) := by
  obtain ⟨hw1, hw2⟩ := mem_ferrersDomain_iff.mp hw
  have h1w : 1 - w ≠ 0 := slitPlane_ne_zero hw2
  have h1pw : 1 + w ≠ 0 := slitPlane_ne_zero hw1
  have hq : HasDerivAt (fun t : ℂ ↦ (1 + t) / (1 - t)) (2 / (1 - w) ^ 2) w := by
    refine (((hasDerivAt_id w).const_add 1).div ((hasDerivAt_id w).const_sub 1) h1w).congr_deriv ?_
    simp only [id_eq]
    field_simp [h1w]
    ring
  have hP : HasDerivAt (fun t : ℂ ↦ ((1 + t) / (1 - t)) ^ (m / 2))
      ((m / (1 - w ^ 2)) * ((1 + w) / (1 - w)) ^ (m / 2)) w := by
    refine (hq.cpow_const (c := m / 2) (one_add_div_one_sub_mem_slitPlane hw)).congr_deriv ?_
    have hq_ne : (1 + w) / (1 - w) ≠ 0 := slitPlane_ne_zero (one_add_div_one_sub_mem_slitPlane hw)
    have hcp_rel : ((1 + w) / (1 - w)) ^ (m / 2 - 1) =
        ((1 + w) / (1 - w)) ^ (m / 2) * ((1 - w) / (1 + w)) := by
      rw [show m / 2 - 1 = m / 2 + (-1 : ℂ) by ring, cpow_add _ _ hq_ne, cpow_neg_one, inv_div]
    rw [hcp_rel, show 1 - w ^ 2 = (1 + w) * (1 - w) by ring]
    field_simp [h1w, h1pw]
  have hG : HasDerivAt
      (fun t : ℂ ↦ regularizedGaussHGFunCut (ν + 1) (-ν) (1 - m) ((1 - t) / 2))
      (-(1 / 2 : ℂ) * deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - m)) ((1 - w) / 2)) w := by
    have hF := ((analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - m) ((1 - w) / 2)
      (one_sub_div_two_mem_cutPlane hw)).differentiableAt).hasDerivAt
    have hz : HasDerivAt (fun t : ℂ ↦ (1 - t) / 2) (-(1 / 2 : ℂ)) w :=
      (((hasDerivAt_id w).const_sub 1).div_const (2 : ℂ)).congr_deriv (by ring)
    exact (hF.comp w hz).congr_deriv (by ring)
  exact ((hP.mul hG).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ferrersP_def ν m t)).deriv

private lemma hasDerivAt_weighted_wronskian (ν μ : ℂ) {w : ℂ} (hw : w ∈ ferrersDomain) :
    HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) * ferrersWronskian ν μ z) 0 w := by
  have hu := (analyticOnNhd_ferrersP ν μ w hw).differentiableAt.hasDerivAt
  have hu' := ((analyticOnNhd_ferrersP ν μ).deriv w hw).differentiableAt.hasDerivAt
  have hv := (analyticOnNhd_ferrersP ν (-μ) w hw).differentiableAt.hasDerivAt
  have hv' := ((analyticOnNhd_ferrersP ν (-μ)).deriv w hw).differentiableAt.hasDerivAt
  have hW : HasDerivAt (ferrersWronskian ν μ)
      (ferrersP ν μ w * deriv (deriv (ferrersP ν (-μ))) w -
        deriv (deriv (ferrersP ν μ)) w * ferrersP ν (-μ) w) w :=
    ((hu.mul hv').sub (hu'.mul hv)).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-2 * w) w := by
    simpa using ((hasDerivAt_id w).pow 2).const_sub (1 : ℂ)
  refine (hpoly.mul hW).congr_deriv ?_
  have hode1 := ferrersP_ode ν μ hw
  have hode2 := ferrersP_ode ν (-μ) hw
  rw [neg_sq] at hode2
  dsimp only [ferrersWronskian]
  linear_combination ferrersP ν μ w * hode2 - ferrersP ν (-μ) w * hode1

private lemma weighted_wronskian_eq_cut (ν μ : ℂ) {w : ℂ} (hw : w ∈ ferrersDomain) :
    (1 - w ^ 2) * ferrersWronskian ν μ w =
      -2 * μ *
          regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - w) / 2) *
          regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ) ((1 - w) / 2) +
        (1 - w ^ 2) *
          (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - w) / 2) *
              (-(1 / 2 : ℂ) *
                deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ)) ((1 - w) / 2)) -
            (-(1 / 2 : ℂ) *
                deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)) ((1 - w) / 2)) *
              regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ) ((1 - w) / 2)) := by
  have h1w2 : 1 - w ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane hw)
  have hq_ne : (1 + w) / (1 - w) ≠ 0 := slitPlane_ne_zero (one_add_div_one_sub_mem_slitPlane hw)
  have hcpow_cancel : ((1 + w) / (1 - w)) ^ (μ / 2) * ((1 + w) / (1 - w)) ^ (-μ / 2) = 1 := by
    rw [← cpow_add _ _ hq_ne, show μ / 2 + -μ / 2 = 0 by ring, cpow_zero]
  dsimp only [ferrersWronskian]
  rw [deriv_ferrersP_eq ν μ hw, deriv_ferrersP_eq ν (-μ) hw, ferrersP_def, ferrersP_def]
  simp only [sub_neg_eq_add]
  let A : ℂ := ((1 + w) / (1 - w)) ^ (μ / 2)
  let B : ℂ := ((1 + w) / (1 - w)) ^ (-μ / 2)
  let F₁ : ℂ := regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - w) / 2)
  let F₂ : ℂ := regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ) ((1 - w) / 2)
  let dF₁ : ℂ := -(1 / 2 : ℂ) *
    deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)) ((1 - w) / 2)
  let dF₂ : ℂ := -(1 / 2 : ℂ) *
    deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ)) ((1 - w) / 2)
  change (1 - w ^ 2) *
      ((A * F₁) * ((-μ / (1 - w ^ 2)) * B * F₂ + B * dF₂) -
        ((μ / (1 - w ^ 2)) * A * F₁ + A * dF₁) * (B * F₂)) =
      -2 * μ * F₁ * F₂ + (1 - w ^ 2) * (F₁ * dF₂ - dF₁ * F₂)
  have hfactor : (1 - w ^ 2) *
      ((A * F₁) * ((-μ / (1 - w ^ 2)) * B * F₂ + B * dF₂) -
        ((μ / (1 - w ^ 2)) * A * F₁ + A * dF₁) * (B * F₂)) =
      (A * B) * (-2 * μ * F₁ * F₂ + (1 - w ^ 2) * (F₁ * dF₂ - dF₁ * F₂)) := by
    field_simp [h1w2]
    ring
  rw [hfactor, show A * B = 1 from hcpow_cancel, one_mul]

private lemma inv_Gamma_one_sub_mul_Gamma_one_add (μ : ℂ) :
    -2 * μ * (Gamma (1 - μ))⁻¹ * (Gamma (1 + μ))⁻¹ =
      -2 * _root_.Complex.sin (μ * Real.pi) / Real.pi := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  · rw [show 1 + μ = μ + 1 by ring, Gamma_add_one μ hμ]
    have hrefl := _root_.Complex.Gamma_mul_Gamma_one_sub μ
    rw [mul_comm (Real.pi : ℂ) μ] at hrefl
    have hprod : Gamma (1 - μ) * (μ * Gamma μ) =
        μ * ((Real.pi : ℂ) / _root_.Complex.sin (μ * Real.pi)) := by
      linear_combination μ * hrefl
    have hinv : (Gamma (1 - μ))⁻¹ * (μ * Gamma μ)⁻¹ =
        _root_.Complex.sin (μ * Real.pi) / (μ * Real.pi) := by
      rw [← mul_inv, hprod]
      field_simp [hμ]
    calc -2 * μ * (Gamma (1 - μ))⁻¹ * (μ * Gamma μ)⁻¹
        = -2 * μ * ((Gamma (1 - μ))⁻¹ * (μ * Gamma μ)⁻¹) := by ring
      _ = -2 * μ * (_root_.Complex.sin (μ * Real.pi) / (μ * Real.pi)) := by rw [hinv]
      _ = -2 * _root_.Complex.sin (μ * Real.pi) / Real.pi := by field_simp [hμ]

/-- **Abel–Liouville Wronskian identity for `PaperLib.Complex.ferrersP`** on
`PaperLib.Complex.ferrersDomain`, valid unconditionally for all complex degrees `ν : ℂ` and
complex orders `μ : ℂ`:
$$\mathsf{P}_\nu^\mu(x)\,\frac{d}{dx}\mathsf{P}_\nu^{-\mu}(x) -
  \left(\frac{d}{dx}\mathsf{P}_\nu^\mu(x)\right)\mathsf{P}_\nu^{-\mu}(x) =
  \frac{2 \sin(\mu\pi)}{\pi(x^2 - 1)}.$$ -/
theorem ferrersP_wronskian (ν μ : ℂ) {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersP ν μ x * deriv (ferrersP ν (-μ)) x -
      deriv (ferrersP ν μ) x * ferrersP ν (-μ) x =
      2 * _root_.Complex.sin (μ * Real.pi) / (Real.pi * (x ^ 2 - 1)) := by
  have hconst : ∀ y ∈ ferrersDomain,
      (1 - y ^ 2) * ferrersWronskian ν μ y = (1 - x ^ 2) * ferrersWronskian ν μ x := fun y hy ↦
    isOpen_ferrersDomain.is_const_of_deriv_eq_zero isConnected_ferrersDomain.isPreconnected
      (fun z hz ↦ (hasDerivAt_weighted_wronskian ν μ hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hasDerivAt_weighted_wronskian ν μ hz).deriv)
      hy hx
  let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, (seq n : ℂ) ∈ ferrersDomain := fun n ↦ by
    refine ofReal_mem_ferrersDomain ⟨?_, ?_⟩
    · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn]; linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [seq]; linarith
    · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      dsimp only [seq]; linarith [div_pos one_pos hn]
  have hseq_lim : Tendsto seq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  have hz_lim : Tendsto (fun n : ℕ ↦ (1 - (seq n : ℂ)) / 2) atTop (𝓝 (0 : ℂ)) := by
    have hcont : Continuous (fun r : ℝ ↦ (1 - (r : ℂ)) / 2) :=
      (continuous_const.sub continuous_ofReal).div_const 2
    simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hseq_lim
  have h0_cut : (0 : ℂ) ∈ cutPlane := mem_cutPlane_of_norm_lt_one (by simp)
  have hF₁_cont : ContinuousAt (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)) 0 :=
    (analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) 0 h0_cut).continuousAt
  have hF₂_cont : ContinuousAt (regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ)) 0 :=
    (analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ) 0 h0_cut).continuousAt
  have hdF₁_cont : ContinuousAt (deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ))) 0 :=
    ((analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)).deriv 0 h0_cut).continuousAt
  have hdF₂_cont : ContinuousAt (deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ))) 0 :=
    ((analyticOnNhd_regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ)).deriv 0 h0_cut).continuousAt
  have hF₁ : Tendsto
      (fun n : ℕ ↦ regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ) ((1 - (seq n : ℂ)) / 2))
      atTop (𝓝 (Gamma (1 - μ))⁻¹) := by
    simpa [Function.comp_def, regularizedGaussHGFunCut_zero] using hF₁_cont.tendsto.comp hz_lim
  have hF₂ : Tendsto
      (fun n : ℕ ↦ regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ) ((1 - (seq n : ℂ)) / 2))
      atTop (𝓝 (Gamma (1 + μ))⁻¹) := by
    simpa [Function.comp_def, regularizedGaussHGFunCut_zero] using hF₂_cont.tendsto.comp hz_lim
  have hdF₁ : Tendsto
      (fun n : ℕ ↦ -(1 / 2 : ℂ) *
        deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)) ((1 - (seq n : ℂ)) / 2))
      atTop (𝓝 (-(1 / 2 : ℂ) * deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)) 0)) :=
    tendsto_const_nhds.mul (hdF₁_cont.tendsto.comp hz_lim)
  have hdF₂ : Tendsto
      (fun n : ℕ ↦ -(1 / 2 : ℂ) *
        deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ)) ((1 - (seq n : ℂ)) / 2))
      atTop (𝓝 (-(1 / 2 : ℂ) * deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ)) 0)) :=
    tendsto_const_nhds.mul (hdF₂_cont.tendsto.comp hz_lim)
  have h1s2 : Tendsto (fun n : ℕ ↦ 1 - (seq n : ℂ) ^ 2) atTop (𝓝 (0 : ℂ)) := by
    have hcont : Continuous (fun r : ℝ ↦ 1 - (r : ℂ) ^ 2) :=
      continuous_const.sub (continuous_ofReal.pow 2)
    simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hseq_lim
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (1 - (seq n : ℂ) ^ 2) * ferrersWronskian ν μ (seq n))
      atTop (𝓝 (-2 * μ * (Gamma (1 - μ))⁻¹ * (Gamma (1 + μ))⁻¹)) := by
    have hraw := (((tendsto_const_nhds (x := -2 * μ)).mul hF₁).mul hF₂).add
      (h1s2.mul ((hF₁.mul hdF₂).sub (hdF₁.mul hF₂)))
    have hval : -2 * μ * (Gamma (1 - μ))⁻¹ * (Gamma (1 + μ))⁻¹ +
        0 * ((Gamma (1 - μ))⁻¹ *
            (-(1 / 2 : ℂ) * deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 + μ)) 0) -
          (-(1 / 2 : ℂ) * deriv (regularizedGaussHGFunCut (ν + 1) (-ν) (1 - μ)) 0) *
            (Gamma (1 + μ))⁻¹) =
        -2 * μ * (Gamma (1 - μ))⁻¹ * (Gamma (1 + μ))⁻¹ := by ring
    rw [hval] at hraw
    exact hraw.congr fun n ↦ (weighted_wronskian_eq_cut ν μ (hseq_mem n)).symm
  have hlim_lhs : Tendsto (fun n : ℕ ↦ (1 - (seq n : ℂ) ^ 2) * ferrersWronskian ν μ (seq n))
      atTop (𝓝 ((1 - x ^ 2) * ferrersWronskian ν μ x)) :=
    tendsto_const_nhds.congr fun n ↦ (hconst (seq n) (hseq_mem n)).symm
  have heq_const : (1 - x ^ 2) * ferrersWronskian ν μ x =
      -2 * _root_.Complex.sin (μ * Real.pi) / Real.pi :=
    (tendsto_nhds_unique hlim_lhs hlim_rhs).trans (inv_Gamma_one_sub_mul_Gamma_one_add μ)
  have h1x2 : 1 - x ^ 2 ≠ 0 := slitPlane_ne_zero (one_sub_sq_mem_slitPlane hx)
  have h2m1 : x ^ 2 - 1 ≠ 0 := fun h ↦ h1x2 (by linear_combination -h)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  change ferrersWronskian ν μ x =
    2 * _root_.Complex.sin (μ * Real.pi) / (Real.pi * (x ^ 2 - 1))
  rw [eq_div_iff (mul_ne_zero hpi h2m1)]
  have hpi_mul : (Real.pi : ℂ) * ((1 - x ^ 2) * ferrersWronskian ν μ x) =
      -2 * _root_.Complex.sin (μ * Real.pi) := by
    rw [heq_const]; field_simp [hpi]
  linear_combination -hpi_mul

/-- Real-interval specialization of `PaperLib.Complex.ferrersP_wronskian` on `(-1, 1)` for all
`ν, μ : ℂ` and `ξ ∈ (-1, 1)`. -/
theorem ferrersP_ofReal_wronskian (ν μ : ℂ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersP ν μ ξ * deriv (fun t : ℝ ↦ ferrersP ν (-μ) t) ξ -
      deriv (fun t : ℝ ↦ ferrersP ν μ t) ξ * ferrersP ν (-μ) ξ =
      2 * _root_.Complex.sin (μ * Real.pi) / (Real.pi * ((ξ : ℂ) ^ 2 - 1)) := by
  rw [deriv_ferrersP_ofReal ν (-μ) hξ, deriv_ferrersP_ofReal ν μ hξ]
  exact ferrersP_wronskian ν μ (ofReal_mem_ferrersDomain hξ)

/-- **Integer-order degeneracy**: at integer order `μ = (k : ℤ)`, the Wronskian of
`PaperLib.Complex.ferrersP ν k` and `PaperLib.Complex.ferrersP ν (-k)` vanishes identically on
`PaperLib.Complex.ferrersDomain`. -/
theorem ferrersP_wronskian_int_eq_zero (ν : ℂ) (k : ℤ) {x : ℂ} (hx : x ∈ ferrersDomain) :
    ferrersP ν k x * deriv (ferrersP ν (-(k : ℂ))) x -
      deriv (ferrersP ν k) x * ferrersP ν (-(k : ℂ)) x = 0 := by
  rw [ferrersP_wronskian ν k hx, _root_.Complex.sin_int_mul_pi, mul_zero, zero_div]

/-- Concrete non-vacuity witness for `PaperLib.Complex.ferrersP_ofReal_ode`,
`PaperLib.Complex.ferrersP_connection`, and `PaperLib.Complex.ferrersP_ofReal_wronskian` at
`ν = -1 / 2 + I`, `μ = I`, and `ξ = 0`. -/
private theorem ferrersP_connection_wronskian_witness :
    (∀ k : ℤ, I ≠ k) ∧
    (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
    ((1 - ((0 : ℝ) : ℂ) ^ 2) * deriv (deriv (fun t : ℝ ↦ ferrersP (-1 / 2 + I) I t)) 0 -
      2 * ((0 : ℝ) : ℂ) * deriv (fun t : ℝ ↦ ferrersP (-1 / 2 + I) I t) 0 +
      ((-1 / 2 + I) * (-1 / 2 + I + 1) - I ^ 2 / (1 - ((0 : ℝ) : ℂ) ^ 2)) *
        ferrersP (-1 / 2 + I) I 0 = 0) ∧
    (ferrersP (-1 / 2 + I) I 0 =
      (Gamma (-I) / (Gamma (1 + (-1 / 2 + I) - I) * Gamma (-(-1 / 2 + I) - I))) *
        (((1 + (0 : ℝ)) / (1 - (0 : ℝ)) : ℝ) : ℂ) ^ (I / 2) *
        ordinaryHypergeometric (-(-1 / 2 + I)) ((-1 / 2 + I) + 1) (1 + I)
          (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) -
      (_root_.Complex.sin (Real.pi * (-1 / 2 + I)) / Real.pi) * Gamma I *
        (((1 - (0 : ℝ)) / (1 + (0 : ℝ)) : ℝ) : ℂ) ^ (I / 2) *
        ordinaryHypergeometric (-(-1 / 2 + I)) ((-1 / 2 + I) + 1) (1 - I)
          (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ)) ∧
    (ferrersP (-1 / 2 + I) I 0 * deriv (fun t : ℝ ↦ ferrersP (-1 / 2 + I) (-I) t) 0 -
      deriv (fun t : ℝ ↦ ferrersP (-1 / 2 + I) I t) 0 * ferrersP (-1 / 2 + I) (-I) 0 =
      2 * _root_.Complex.sin (I * Real.pi) / (Real.pi * (((0 : ℝ) : ℂ) ^ 2 - 1))) := by
  have hμ : ∀ k : ℤ, I ≠ k := fun k hk ↦ by
    have him := congr_arg _root_.Complex.im hk; simp at him
  have hξ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨hμ, hξ, ferrersP_ofReal_ode (-1 / 2 + I) I hξ,
    ferrersP_connection (-1 / 2 + I) I hμ hξ,
    ferrersP_ofReal_wronskian (-1 / 2 + I) I hξ⟩

end Wronskian

end PaperLib.Complex

end
