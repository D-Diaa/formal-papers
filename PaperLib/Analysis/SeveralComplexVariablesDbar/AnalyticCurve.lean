/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.RingTheory.Polynomial.Subresultant.FirstNonzero
import PaperLib.Analysis.SeveralComplexVariablesDbar.PuiseuxBranch

/-!
# Complex Analytic Curves, Surjective Projection, and Boundary Escape in `ℂ²`

This module builds on `PuiseuxBranch` to prove the three geometric consequences needed for
Diederich–Fornæss (1978, Theorem 2) in `ℂ³`:

1. **Complex curve selection in `ℂ²` (`exists_holoCurve_of_nonisolated_zeroSet`)**: any common
   zero set of holomorphic functions on `ball (0 : ℂ × ℂ) r₀` with `0` non-isolated contains a
   nonconstant holomorphic curve through `0`.
2. **Surjective projection (`proj_eq_ball_of_holoCurve_in_zeroSet`)**: if a common zero set `V`
   in `ball 0 ρ₁ ×ˢ ball 0 ρ₂` contains a nonconstant holomorphic curve and one defining function
   is nonvanishing on `ball 0 ρ₁ ×ˢ sphere 0 ρ₂`, then `Prod.fst  V = ball 0 ρ₁`.
3. **Boundary escape (`exists_mem_euclidSphere_of_holoCurve_in_zeroSet`)**: if a common zero set
   in `ℂ²` contains a nonconstant holomorphic curve through a point of Euclidean norm `< r₀`, then
   it meets the Euclidean sphere `‖p.1‖² + ‖p.2‖² = r₀²`.
-/

public section

open Complex Filter Function Metric Polynomial Real Set Topology
open scoped Matrix ComplexConjugate

namespace Complex

section AnalyticCurveSec
/-- **Complex curve selection in `ℂ²`.**
If `F : I → ℂ × ℂ → ℂ` is a family of holomorphic functions on `ball (0 : ℂ × ℂ) r₀` whose common
zero set `Z` contains `0` as a non-isolated point, then there is a nonconstant holomorphic curve
`σ : ℂ → ℂ × ℂ` on `ball 0 ε` with `σ 0 = 0` and `σ '' ball 0 ε ⊆ Z`. -/
theorem exists_holoCurve_of_nonisolated_zeroSet {I : Type*} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {F : I → ℂ × ℂ → ℂ} (hF : ∀ α, AnalyticOnNhd ℂ (F α) (ball (0 : ℂ × ℂ) r₀))
    (h0 : ∀ α, F α (0, 0) = 0)
    (hacc : (0 : ℂ × ℂ) ∈ closure ({p ∈ ball (0 : ℂ × ℂ) r₀ | ∀ α, F α p = 0} \ {0})) :
    ∃ (ε : ℝ) (σ : ℂ → ℂ × ℂ), 0 < ε ∧ AnalyticOnNhd ℂ σ (ball 0 ε) ∧ σ 0 = 0 ∧
      (∀ t ∈ ball (0 : ℂ) ε, σ t ∈ ball (0 : ℂ × ℂ) r₀ ∧ ∀ α, F α (σ t) = 0) ∧
      ∃ t ∈ ball (0 : ℂ) ε, σ t ≠ 0 := by
  classical
  -- If every `F α` vanishes identically on `ball 0 r₀`, take the coordinate line `t ↦ (t, 0)`.
  by_cases hall : ∀ α, ∀ p ∈ ball (0 : ℂ × ℂ) r₀, F α p = 0
  · refine ⟨r₀, fun t ↦ (t, 0), hr₀,
      fun t _ ↦ analyticAt_id.prod analyticAt_const, rfl, fun t ht ↦ ?_,
      ⟨(r₀ / 2 : ℝ), ?_, ?_⟩⟩
    · have ht' : (t, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) r₀ := by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg t)]
        exact mem_ball_zero_iff.mp ht
      exact ⟨ht', fun α ↦ hall α _ ht'⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · intro h; have := congrArg Prod.fst h; simp at this; linarith
  push Not at hall
  obtain ⟨α₀, p₀, hp₀_ball, hp₀_ne⟩ := hall
  have hp₀0 : p₀ ≠ 0 := fun h ↦ hp₀_ne (h ▸ h0 α₀)
  -- Unitary/invertible linear map
  -- `L(u, v) = (u * (-conj p₀.2) + v * p₀.1, u * conj p₀.1 + v * p₀.2)` sending `(0, 1)` to `p₀`.
  let L : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (-conj p₀.2) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight p₀.1).prod
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (conj p₀.1) +
      (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight p₀.2)
  have hL_apply (u v : ℂ) : L (u, v) = (u * (-conj p₀.2) + v * p₀.1, u * conj p₀.1 + v * p₀.2) := by
    simp [L, smul_eq_mul]
  let Δ : ℂ := ((Complex.normSq p₀.1 + Complex.normSq p₀.2 : ℝ) : ℂ)
  have hΔ_pos : 0 < Complex.normSq p₀.1 + Complex.normSq p₀.2 := by
    by_contra hle
    push Not at hle
    have h1 : Complex.normSq p₀.1 = 0 := by
      linarith [Complex.normSq_nonneg p₀.1, Complex.normSq_nonneg p₀.2]
    have h2 : Complex.normSq p₀.2 = 0 := by
      linarith [Complex.normSq_nonneg p₀.1, Complex.normSq_nonneg p₀.2]
    exact hp₀0 (Prod.ext (Complex.normSq_eq_zero.mp h1) (Complex.normSq_eq_zero.mp h2))
  have hΔ_ne : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  let Linv : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    Δ⁻¹ • (((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (-p₀.2) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight p₀.1).prod
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (conj p₀.1) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (conj p₀.2)))
  have hLinv_apply (x y : ℂ) :
      Linv (x, y) = (Δ⁻¹ * (x * (-p₀.2) + y * p₀.1), Δ⁻¹ * (x * conj p₀.1 + y * conj p₀.2)) := by
    simp [Linv, smul_eq_mul]
  have hL_inv : ∀ q : ℂ × ℂ, L (Linv q) = q := fun ⟨x, y⟩ ↦ by
    have h1 : p₀.1 * conj p₀.1 = (Complex.normSq p₀.1 : ℂ) := Complex.mul_conj p₀.1
    have h2 : p₀.2 * conj p₀.2 = (Complex.normSq p₀.2 : ℂ) := Complex.mul_conj p₀.2
    have hΔeq : p₀.1 * conj p₀.1 + p₀.2 * conj p₀.2 = Δ := by
      rw [h1, h2]; simp [Δ]
    rw [hLinv_apply, hL_apply, Prod.mk.injEq]
    constructor
    · field_simp [hΔ_ne]; linear_combination x * hΔeq
    · field_simp [hΔ_ne]; linear_combination y * hΔeq
  have hLinv_L : ∀ q : ℂ × ℂ, Linv (L q) = q := fun ⟨u, v⟩ ↦ by
    have h1 : p₀.1 * conj p₀.1 = (Complex.normSq p₀.1 : ℂ) := Complex.mul_conj p₀.1
    have h2 : p₀.2 * conj p₀.2 = (Complex.normSq p₀.2 : ℂ) := Complex.mul_conj p₀.2
    have hΔeq : p₀.1 * conj p₀.1 + p₀.2 * conj p₀.2 = Δ := by
      rw [h1, h2]; simp [Δ]
    rw [hL_apply, hLinv_apply, Prod.mk.injEq]
    constructor
    · field_simp [hΔ_ne]; linear_combination u * hΔeq
    · field_simp [hΔ_ne]; linear_combination v * hΔeq
  -- `g := F α₀ ∘ L` has finite positive vertical order at `(0, 0)` since `g (0, 1) = F α₀ p₀ ≠ 0`.
  let g : ℂ × ℂ → ℂ := fun q ↦ F α₀ (L q)
  have hslice_an : AnalyticOnNhd ℂ (fun v ↦ g (0, v)) (ball 0 (r₀ / ‖p₀‖)) := by
    have hp₀_norm_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀0
    intro v hv
    have hv_mem : L (0, v) ∈ ball (0 : ℂ × ℂ) r₀ := by
      have hLv : L (0, v) = v • p₀ := by ext <;> simp [hL_apply]
      rw [hLv, mem_ball_zero_iff, norm_smul]
      rw [mem_ball_zero_iff] at hv
      exact (lt_div_iff₀ hp₀_norm_pos).mp hv
    exact ((hF α₀ _ hv_mem).comp (L.analyticAt (0, v))).comp
      (analyticAt_const.prod analyticAt_id)
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) (r₀ / ‖p₀‖) := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (norm_pos_iff.mpr hp₀0), one_mul]
    exact mem_ball_zero_iff.mp hp₀_ball
  have hg01 : g (0, 1) ≠ 0 := by
    have hL01 : L (0, 1) = p₀ := by simp [hL_apply]
    simpa only [g, hL01] using hp₀_ne
  have hord_ne_top : analyticOrderAt (fun v ↦ g (0, v)) 0 ≠ ⊤ := by
    intro htop
    have hev0 := analyticOrderAt_eq_top.mp htop
    have hzero := hslice_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 (r₀ / ‖p₀‖)).isPreconnected
      (mem_ball_self (div_pos hr₀ (norm_pos_iff.mpr hp₀0))) hev0 h1_mem
    exact hg01 hzero
  set d : ℕ := (analyticOrderAt (fun v ↦ g (0, v)) 0).toNat
  have hd_eq : analyticOrderAt (fun v ↦ g (0, v)) 0 = d := (ENat.natCast_toNat hord_ne_top).symm
  have hd_pos : 1 ≤ d := by
    by_contra h0d
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.cast_zero] at hd_eq
    have hne0 := (hslice_an 0 (mem_ball_self (div_pos hr₀ (norm_pos_iff.mpr hp₀0))))
      |>.analyticOrderAt_eq_zero.mp hd_eq
    exact hne0 (by simp [g, hL_apply, h0 α₀])
  have hg_an0 : AnalyticAt ℂ g (0, 0) :=
    (hF α₀ 0 (mem_ball_self hr₀)).comp_of_eq (L.analyticAt 0) (by simp [L])
  -- Weierstrass preparation of `g` at `(0, 0)`.
  obtain ⟨c, u, hc_an, hc0, hu_an, hu0, hprep⟩ :=
    hg_an0.exists_weierstrassPreparation (d := d) hd_eq
  -- Choose a ball on which `c` is analytic, `hprep` holds, `u ≠ 0`, and `L` maps into `ball 0 r₀`.
  have hball_prep : ∀ᶠ q : ℂ × ℂ in 𝓝 (0 : ℂ × ℂ),
      (∀ i, AnalyticAt ℂ (c i) q.1) ∧ u q ≠ 0 ∧ L q ∈ ball (0 : ℂ × ℂ) r₀ ∧
      g q = (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i q.1)).eval q.2 * u q := by
    have hc_ev : ∀ᶠ q : ℂ × ℂ in 𝓝 (0 : ℂ × ℂ), ∀ i : Fin d, AnalyticAt ℂ (c i) q.1 :=
      Filter.eventually_all.mpr fun i ↦
        continuousAt_fst.tendsto.eventually (hc_an i).eventually_analyticAt
    have hu_ev : ∀ᶠ q : ℂ × ℂ in 𝓝 (0 : ℂ × ℂ), u q ≠ 0 := hu_an.continuousAt.eventually_ne hu0
    have hL_ev : ∀ᶠ q : ℂ × ℂ in 𝓝 (0 : ℂ × ℂ), L q ∈ ball (0 : ℂ × ℂ) r₀ :=
      L.continuous.continuousAt.eventually (by rw [map_zero]; exact ball_mem_nhds (0 : ℂ × ℂ) hr₀)
    filter_upwards [hc_ev, hu_ev, hL_ev, hprep] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, by simpa [sub_zero] using h4⟩
  obtain ⟨ρ, hρ, hρ_prop⟩ := Metric.mem_nhds_iff.mp hball_prep
  have hc_on : ∀ i, AnalyticOnNhd ℂ (c i) (ball 0 ρ) := fun i x hx ↦
    (hρ_prop (show (x, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
      exact mem_ball_zero_iff.mp hx)).1 i
  -- Puiseux branches of the Weierstrass polynomial.
  obtain ⟨m, r, η, hm1, _, hr, hr_fit, hη_an, hη_iff⟩ := exists_puiseux_branches hd_pos hρ hc_on
  have hη0 : ∀ i : Fin m, η i 0 = 0 := fun i ↦ by
    have h0_root : (TauCeti.Polynomial.monicOfCoeff (fun j ↦ c j ((0 : ℂ) ^ m.factorial))).eval
        (η i 0) = 0 := (hη_iff 0 (mem_ball_self hr) (η i 0)).mpr ⟨i, rfl⟩
    rw [zero_pow m.factorial_ne_zero, TauCeti.Polynomial.eval_monicOfCoeff] at h0_root
    simp only [hc0, zero_mul, Finset.sum_const_zero, add_zero] at h0_root
    exact eq_zero_of_pow_eq_zero h0_root
  -- Shrink `ε ≤ r` so `(t ^ m!, η i t) ∈ ball 0 ρ` for all `i` and `t ∈ ball 0 ε`.
  have hev_in : ∀ᶠ t : ℂ in 𝓝 0,
      t ∈ ball 0 r ∧ ∀ i : Fin m, (t ^ m.factorial, η i t) ∈ ball (0 : ℂ × ℂ) ρ := by
    refine Filter.Eventually.and (ball_mem_nhds (0 : ℂ) hr) (Filter.eventually_all.mpr fun i ↦ ?_)
    have hcont : ContinuousAt (fun t : ℂ ↦ (t ^ m.factorial, η i t)) 0 :=
      (continuous_pow m.factorial).continuousAt.prodMk (hη_an i 0 (mem_ball_self hr)).continuousAt
    exact hcont.eventually (by
      have h0p : ((0 : ℂ) ^ m.factorial, η i 0) = (0 : ℂ × ℂ) := by
        simp [zero_pow m.factorial_ne_zero, hη0 i]
      dsimp only; rw [h0p]; exact ball_mem_nhds (0 : ℂ × ℂ) hρ)
  obtain ⟨ε, hε, hε_prop⟩ := Metric.mem_nhds_iff.mp hev_in
  -- Extract a sequence `q_n → 0` in `Linv '' (Z \ {0})` with `q_n.1 ≠ 0` eventually.
  have hacc_L : (0 : ℂ × ℂ) ∈ closure ({q ∈ ball (0 : ℂ × ℂ) ρ | q ≠ 0 ∧
      L q ∈ ball (0 : ℂ × ℂ) r₀ ∧ ∀ α, F α (L q) = 0}) := by
    rw [Metric.mem_closure_iff] at hacc ⊢
    intro δ hδ
    have hcont_inv : ContinuousAt Linv 0 := Linv.continuous.continuousAt
    have hnear : ∀ᶠ p : ℂ × ℂ in 𝓝 0, Linv p ∈ ball (0 : ℂ × ℂ) (min δ ρ) :=
      hcont_inv.eventually (by rw [map_zero]; exact ball_mem_nhds (0 : ℂ × ℂ) (lt_min hδ hρ))
    obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.mem_nhds_iff.mp hnear
    obtain ⟨p, ⟨⟨hp_ball, hp_F⟩, hp_ne⟩, hp_dist⟩ := hacc δ' hδ'
    refine ⟨Linv p, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact ball_subset_ball (min_le_right _ _) (hδ'_sub (by rwa [mem_ball, dist_comm]))
    · intro h0'; exact hp_ne (Set.mem_singleton_iff.mpr (by rw [← hL_inv p, h0', map_zero]))
    · rwa [hL_inv p]
    · intro α; rw [hL_inv p]; exact hp_F α
    · rw [dist_comm]
      exact mem_ball.mp (ball_subset_ball (min_le_left _ _)
        (hδ'_sub (by rwa [mem_ball, dist_comm])))
  -- Find an index `i₀ : Fin m` whose branch hits `Z` at arbitrarily small nonzero `t`.
  have hbranch_acc : ∃ i₀ : Fin m, (0 : ℂ) ∈ closure
      {t ∈ ball (0 : ℂ) ε | t ≠ 0 ∧ ∀ α, F α (L (t ^ m.factorial, η i₀ t)) = 0} := by
    by_contra hno
    push Not at hno
    have hopen_avoid : ∀ i : Fin m, ∃ δ_i > 0,
        ∀ t ∈ ball (0 : ℂ) δ_i, t ∈ ball 0 ε → t ≠ 0 →
          ∃ α, F α (L (t ^ m.factorial, η i t)) ≠ 0 := by
      intro i
      have hi := hno i
      rw [Metric.mem_closure_iff] at hi
      push Not at hi
      obtain ⟨δ_i, hδ_i, hδ_prop⟩ := hi
      refine ⟨δ_i, hδ_i, fun t ht hte ht0 ↦ ?_⟩
      by_contra hallF
      push Not at hallF
      have := hδ_prop t ⟨hte, ht0, hallF⟩
      rw [dist_comm] at this
      exact not_lt_of_ge this (mem_ball.mp ht)
    choose δ_i hδ_i hδ_avoid using hopen_avoid
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm1⟩⟩
    let δ_min : ℝ := min ε (Finset.univ.inf' huniv_ne fun i : Fin m ↦ δ_i i)
    have hδ_min_pos : 0 < δ_min :=
      lt_min hε ((Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hδ_i i)
    have hδ_min_pow : 0 < δ_min ^ m.factorial := pow_pos hδ_min_pos _
    -- Pick a nonzero `q` with `‖q‖ < min ρ (δ_min ^ m!)` in the pulled-back zero set.
    -- Also `q.1 ≠ 0` because `g (0, q.2) = 0` has `0` as an isolated zero (`q.2^d * u(0,q.2) = 0`).
    rw [Metric.mem_closure_iff] at hacc_L
    obtain ⟨q, ⟨hq_ρ, hq_ne0, _, hq_F⟩, hq_dist⟩ :=
      hacc_L (min ρ (δ_min ^ m.factorial)) (lt_min hρ hδ_min_pow)
    have hq_norm : ‖q‖ < min ρ (δ_min ^ m.factorial) := by
      simpa [dist_eq_norm] using hq_dist
    have hq1_ne : q.1 ≠ 0 := by
      intro hq1
      have hpr := (hρ_prop hq_ρ).2.2.2
      have hgq0 : g q = 0 := hq_F α₀
      rw [hgq0, hq1, TauCeti.Polynomial.eval_monicOfCoeff] at hpr
      simp only [hc0, zero_mul, Finset.sum_const_zero, add_zero] at hpr
      have hq2 : q.2 = 0 :=
        eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hpr.symm).resolve_right (hρ_prop hq_ρ).2.1)
      exact hq_ne0 (Prod.ext hq1 hq2)
    -- Extract an `m!`-th root `t` of `q.1` in `ℂ` via polar form `‖q.1‖^(1/m!) * exp(i arg / m!)`.
    let N : ℕ := m.factorial
    have hN_pos : 0 < N := Nat.factorial_pos m
    let t : ℂ := ((‖q.1‖ ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) *
      Complex.exp ((Complex.arg q.1 : ℂ) * Complex.I / (N : ℂ))
    have ht_pow : t ^ N = q.1 := by
      dsimp only [t]
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg q.1), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'),
        Real.rpow_one, ← Complex.exp_nat_mul]
      have harg : (N : ℂ) * ((Complex.arg q.1 : ℂ) * Complex.I / (N : ℂ)) =
          (Complex.arg q.1 : ℂ) * Complex.I := by
        field_simp [Nat.cast_ne_zero.mpr hN_pos.ne']
      rw [harg]
      exact Complex.norm_mul_exp_arg_mul_I q.1
    have ht_ne : t ≠ 0 := fun ht0 ↦ hq1_ne (by rw [← ht_pow, ht0, zero_pow hN_pos.ne'])
    have ht_norm : ‖t‖ < δ_min := by
      have hq1_lt : ‖q.1‖ < δ_min ^ N :=
        (le_max_left ‖q.1‖ ‖q.2‖).trans_lt (hq_norm.trans_le (min_le_right _ _))
      have htp : ‖t‖ ^ N < δ_min ^ N := by rwa [← norm_pow, ht_pow]
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ hδ_min_pos.le hge N) htp
    have ht_ε : t ∈ ball (0 : ℂ) ε :=
      mem_ball_zero_iff.mpr (ht_norm.trans_le (min_le_left _ _))
    have ht_r : t ∈ ball (0 : ℂ) r := (hε_prop ht_ε).1
    have hroot_q2 :
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (t ^ m.factorial))).eval q.2 = 0 := by
      have hpr := (hρ_prop hq_ρ).2.2.2
      dsimp only [g] at hpr
      rw [hq_F α₀, ← ht_pow] at hpr
      exact (mul_eq_zero.mp hpr.symm).resolve_right (hρ_prop hq_ρ).2.1
    obtain ⟨i, hi_eq⟩ := (hη_iff t ht_r q.2).mp hroot_q2
    have ht_δi : t ∈ ball (0 : ℂ) (δ_i i) := mem_ball_zero_iff.mpr
      (ht_norm.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))))
    obtain ⟨α, hαne⟩ := hδ_avoid i t ht_δi ht_ε ht_ne
    have hq_eq : (t ^ m.factorial, η i t) = q := Prod.ext ht_pow hi_eq.symm
    exact hαne (hq_eq ▸ hq_F α)
  obtain ⟨i₀, hi₀_acc⟩ := hbranch_acc
  let σ : ℂ → ℂ × ℂ := fun t ↦ L (t ^ m.factorial, η i₀ t)
  have hσ_an : AnalyticOnNhd ℂ σ (ball 0 ε) := fun t ht ↦
    (L.analyticAt _).comp ((analyticAt_id.pow m.factorial).prod (hη_an i₀ t (hε_prop ht).1))
  have hσ_ball : ∀ t ∈ ball (0 : ℂ) ε, σ t ∈ ball (0 : ℂ × ℂ) r₀ := fun t ht ↦
    (hρ_prop ((hε_prop ht).2 i₀)).2.2.1
  have hσ_F : ∀ α, ∀ t ∈ ball (0 : ℂ) ε, F α (σ t) = 0 := by
    intro α
    have hcomp_an : AnalyticOnNhd ℂ (fun t ↦ F α (σ t)) (ball 0 ε) := fun t ht ↦
      (hF α (σ t) (hσ_ball t ht)).comp (hσ_an t ht)
    have hev0 : (fun t ↦ F α (σ t)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      refine (hcomp_an 0 (mem_ball_self hε)).eventually_eq_zero_or_eventually_ne_zero.resolve_right
        fun hne ↦ ?_
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      rw [Metric.mem_closure_iff] at hi₀_acc
      obtain ⟨t, ⟨_, ht0, htF⟩, htd⟩ := hi₀_acc δ hδ
      exact hδ_sub (by rwa [mem_ball, dist_comm]) ht0 (htF α)
    exact fun t ht ↦ hcomp_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 ε).isPreconnected (mem_ball_self hε) hev0 ht
  refine ⟨ε, σ, hε, hσ_an, by simp [σ, hL_apply, zero_pow m.factorial_ne_zero, hη0 i₀],
    fun t ht ↦ ⟨hσ_ball t ht, fun α ↦ hσ_F α t ht⟩, ⟨(ε / 2 : ℝ), ?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  · intro h0'
    have h1 := congrArg (fun p ↦ (Linv p).1) h0'
    simp only [σ, hLinv_L, map_zero] at h1
    have hpow0 : ((ε / 2 : ℝ) : ℂ) ^ m.factorial = 0 := h1
    have := eq_zero_of_pow_eq_zero hpow0
    rw [Complex.ofReal_eq_zero] at this
    linarith

/-- Deleting the zeros of a non-identically-zero analytic function from an open complex disc leaves
a preconnected open set. -/
theorem isPreconnected_ball_sdiff_zeros {ρ : ℝ} {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 ρ)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) ρ) (hhz₀ : h z₀ ≠ 0) :
    IsPreconnected {z ∈ ball (0 : ℂ) ρ | h z ≠ 0} := by
  set U : Set ℂ := {z ∈ ball (0 : ℂ) ρ | h z ≠ 0}
  suffices hpc : IsPathConnected U from hpc.isConnected.isPreconnected
  refine ⟨z₀, ⟨hz₀, hhz₀⟩, fun y hy ↦ ?_⟩
  by_cases hyz : y = z₀
  · subst hyz; exact JoinedIn.refl ⟨hz₀, hhz₀⟩
  -- Build a two-segment path `z₀ → mid + s * I * (y - z₀) → y` for small real `s` avoiding the
  -- finitely many zeros in a compact convex hull around `[z₀, y]`.
  let mid : ℂ := ((2 : ℂ)⁻¹) * (z₀ + y)
  let dir : ℂ := I * (y - z₀)
  have hdir_ne : dir ≠ 0 := mul_ne_zero I_ne_zero (sub_ne_zero.mpr hyz)
  have hmid_mem : mid ∈ ball (0 : ℂ) ρ := by
    have h := (convex_ball (0 : ℂ) ρ) hz₀ hy.1 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • y = mid := by
      simp [mid, Complex.real_smul]; ring
    rwa [heq] at h
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_ball mid hmid_mem
  let ε : ℝ := (δ / 2) / ‖dir‖
  have hε : 0 < ε := div_pos (half_pos hδ) (norm_pos_iff.mpr hdir_ne)
  -- The closed convex hull of `{z₀, y, mid + ε * dir, mid - ε * dir}` lies in `ball 0 ρ`.
  let p₁ : ℂ := mid + (ε : ℂ) * dir
  let p₂ : ℂ := mid - (ε : ℂ) * dir
  have hp₁_mem : p₁ ∈ ball (0 : ℂ) ρ := hδ_ball (by
    rw [mem_ball, dist_eq_norm]
    have hsub : p₁ - mid = (ε : ℂ) * dir := by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdir_ne)]
    linarith)
  have hp₂_mem : p₂ ∈ ball (0 : ℂ) ρ := hδ_ball (by
    rw [mem_ball, dist_eq_norm]
    have hsub : p₂ - mid = -((ε : ℂ) * dir) := by ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hdir_ne)]
    linarith)
  let r_max : ℝ := max (max ‖z₀‖ ‖y‖) (max ‖p₁‖ ‖p₂‖)
  have hr_max_lt : r_max < ρ := max_lt
    (max_lt (mem_ball_zero_iff.mp hz₀) (mem_ball_zero_iff.mp hy.1))
    (max_lt (mem_ball_zero_iff.mp hp₁_mem) (mem_ball_zero_iff.mp hp₂_mem))
  have hK_sub : closedBall (0 : ℂ) r_max ⊆ ball (0 : ℂ) ρ := closedBall_subset_ball hr_max_lt
  have hZ_fin : {w ∈ closedBall (0 : ℂ) r_max | h w = 0}.Finite :=
    hh.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball 0 ρ).isPreconnected hz₀ hhz₀
      (isCompact_closedBall 0 r_max) hK_sub
  -- Any `w ≠ z₀, y` lies on at most one `[z₀, mid + s * dir]` and at most one `[mid + s * dir, y]`.
  have hseg_hit : ∀ w : ℂ, w ≠ z₀ → w ≠ y →
      {s : ℝ | s ∈ Icc (-ε) ε ∧ (w ∈ segment ℝ z₀ (mid + (s : ℂ) * dir) ∨
        w ∈ segment ℝ (mid + (s : ℂ) * dir) y)}.Finite := by
    intro w hwz hwy
    have hrew : {s : ℝ | s ∈ Icc (-ε) ε ∧ (w ∈ segment ℝ z₀ (mid + (s : ℂ) * dir) ∨
        w ∈ segment ℝ (mid + (s : ℂ) * dir) y)} =
        {s : ℝ | s ∈ Icc (-ε) ε ∧ w ∈ segment ℝ z₀ (mid + (s : ℂ) * dir)} ∪
        {s : ℝ | s ∈ Icc (-ε) ε ∧ w ∈ segment ℝ (mid + (s : ℂ) * dir) y} := by
      ext s; simp [and_or_left]
    rw [hrew]
    refine Set.Finite.union ?_ ?_
    · -- On `segment ℝ z₀ (mid + s * dir)`, `w - z₀ = t * (mid - z₀ + s * dir)` with `t ∈ (0, 1]`.
      -- Hence `Im ((w - z₀)/(y - z₀)) = t * s` and `Re ((w - z₀)/(y - z₀)) = t / 2`, fixing `s`.
      refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ ↦ ?_
      rcases hs₁.2 with ⟨a₁, b₁, ha₁, hb₁, hab₁, hw₁⟩
      rcases hs₂.2 with ⟨a₂, b₂, ha₂, hb₂, hab₂, hw₂⟩
      have hsub1 : w - z₀ = (b₁ : ℂ) * (((2 : ℂ)⁻¹ + (s₁ : ℂ) * I) * (y - z₀)) := by
        have h1 : a₁ • z₀ + b₁ • (mid + (s₁ : ℂ) * dir) = w := hw₁
        have ha1 : (a₁ : ℂ) = 1 - (b₁ : ℂ) := by exact_mod_cast (by linarith : a₁ = 1 - b₁)
        simp only [Complex.real_smul, ha1, mid, dir] at h1
        linear_combination -h1
      have hsub2 : w - z₀ = (b₂ : ℂ) * (((2 : ℂ)⁻¹ + (s₂ : ℂ) * I) * (y - z₀)) := by
        have h2 : a₂ • z₀ + b₂ • (mid + (s₂ : ℂ) * dir) = w := hw₂
        have ha2 : (a₂ : ℂ) = 1 - (b₂ : ℂ) := by exact_mod_cast (by linarith : a₂ = 1 - b₂)
        simp only [Complex.real_smul, ha2, mid, dir] at h2
        linear_combination -h2
      have hdiv_eq :
          (b₁ : ℂ) * ((2 : ℂ)⁻¹ + (s₁ : ℂ) * I) = (b₂ : ℂ) * ((2 : ℂ)⁻¹ + (s₂ : ℂ) * I) :=
        mul_right_cancel₀ (sub_ne_zero.mpr hyz) (by rw [mul_assoc, ← hsub1, hsub2, mul_assoc])
      have hre := congrArg Complex.re hdiv_eq
      have him := congrArg Complex.im hdiv_eq
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one] at hre him
      have hb1_ne : b₁ ≠ 0 := by
        intro hb0
        rw [hb0, Complex.ofReal_zero, zero_mul] at hsub1
        exact hwz (sub_eq_zero.mp hsub1)
      have hb_eq : b₁ = b₂ := by norm_num at hre; linarith
      rw [hb_eq] at him
      norm_num at him
      exact him.resolve_right (hb_eq ▸ hb1_ne)
    · refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ ↦ ?_
      rcases hs₁.2 with ⟨a₁, b₁, ha₁, hb₁, hab₁, hw₁⟩
      rcases hs₂.2 with ⟨a₂, b₂, ha₂, hb₂, hab₂, hw₂⟩
      have hsub1 : w - y = (a₁ : ℂ) * (-((2 : ℂ)⁻¹) + (s₁ : ℂ) * I) * (y - z₀) := by
        have h1 : a₁ • (mid + (s₁ : ℂ) * dir) + b₁ • y = w := hw₁
        have hb1 : (b₁ : ℂ) = 1 - (a₁ : ℂ) := by exact_mod_cast (by linarith : b₁ = 1 - a₁)
        simp only [Complex.real_smul, hb1, mid, dir] at h1
        linear_combination -h1
      have hsub2 : w - y = (a₂ : ℂ) * (-((2 : ℂ)⁻¹) + (s₂ : ℂ) * I) * (y - z₀) := by
        have h2 : a₂ • (mid + (s₂ : ℂ) * dir) + b₂ • y = w := hw₂
        have hb2 : (b₂ : ℂ) = 1 - (a₂ : ℂ) := by exact_mod_cast (by linarith : b₂ = 1 - a₂)
        simp only [Complex.real_smul, hb2, mid, dir] at h2
        linear_combination -h2
      have hdiv_eq : (a₁ : ℂ) * (-((2 : ℂ)⁻¹) + (s₁ : ℂ) * I) =
          (a₂ : ℂ) * (-((2 : ℂ)⁻¹) + (s₂ : ℂ) * I) :=
        mul_right_cancel₀ (sub_ne_zero.mpr hyz) (by rw [← hsub1, hsub2])
      have hre := congrArg Complex.re hdiv_eq
      have him := congrArg Complex.im hdiv_eq
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.inv_re,
        Complex.inv_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
        mul_one] at hre him
      have ha1_ne : a₁ ≠ 0 := by
        intro ha0
        rw [ha0, Complex.ofReal_zero, zero_mul, zero_mul] at hsub1
        exact hwy (sub_eq_zero.mp hsub1)
      have ha_eq : a₁ = a₂ := by norm_num at hre; linarith
      rw [ha_eq] at him
      norm_num at him
      exact him.resolve_right (ha_eq ▸ ha1_ne)
  -- Only finitely many `s ∈ [-ε, ε]` hit a zero of `h` in `closedBall 0 r_max`.
  have hbad_fin : (⋃ w ∈ {w ∈ closedBall (0 : ℂ) r_max | h w = 0},
      {s : ℝ | s ∈ Icc (-ε) ε ∧ (w ∈ segment ℝ z₀ (mid + (s : ℂ) * dir) ∨
        w ∈ segment ℝ (mid + (s : ℂ) * dir) y)}).Finite :=
    hZ_fin.biUnion fun w hw ↦ hseg_hit w (fun h1 ↦ hhz₀ (h1 ▸ hw.2)) (fun h2 ↦ hy.2 (h2 ▸ hw.2))
  have hIcc_inf : (Icc (-ε) ε).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨s, hs_Icc, hs_good⟩ := (hIcc_inf.sdiff hbad_fin).nonempty
  -- Verify that `mid + s * dir ∈ closedBall 0 r_max`, hence both segments lie in `U`.
  have hcs_mem : mid + (s : ℂ) * dir ∈ closedBall (0 : ℂ) r_max := by
    have ht : (s + ε) / (2 * ε) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hs_Icc.1]) (by linarith)
      · exact (div_le_one (by linarith)).mpr (by linarith [hs_Icc.2])
    have hconv := (convex_closedBall (0 : ℂ) r_max)
      (mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (le_max_right _ _)))
      (mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans (le_max_right _ _)))
      (a := (s + ε) / (2 * ε)) (b := (ε - s) / (2 * ε))
      ht.1 (div_nonneg (by linarith [hs_Icc.2]) (by linarith))
      (by field_simp; ring)
    have heq : ((s + ε) / (2 * ε)) • p₁ + ((ε - s) / (2 * ε)) • p₂ = mid + (s : ℂ) * dir := by
      simp only [p₁, p₂, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
      ring
    rwa [heq] at hconv
  have hseg1 : segment ℝ z₀ (mid + (s : ℂ) * dir) ⊆ U := fun w hw ↦ by
    have hwK : w ∈ closedBall (0 : ℂ) r_max := (convex_closedBall (0 : ℂ) r_max).segment_subset
      (mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (le_max_left _ _))) hcs_mem hw
    refine ⟨hK_sub hwK, fun hh0 ↦ hs_good ?_⟩
    exact mem_biUnion ⟨hwK, hh0⟩ ⟨hs_Icc, Or.inl hw⟩
  have hseg2 : segment ℝ (mid + (s : ℂ) * dir) y ⊆ U := fun w hw ↦ by
    have hwK : w ∈ closedBall (0 : ℂ) r_max := (convex_closedBall (0 : ℂ) r_max).segment_subset
      hcs_mem (mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans (le_max_left _ _))) hw
    refine ⟨hK_sub hwK, fun hh0 ↦ hs_good ?_⟩
    exact mem_biUnion ⟨hwK, hh0⟩ ⟨hs_Icc, Or.inr hw⟩
  have hjoin1 : JoinedIn U z₀ (mid + (s : ℂ) * dir) := JoinedIn.of_segment_subset hseg1
  have hjoin2 : JoinedIn U (mid + (s : ℂ) * dir) y := JoinedIn.of_segment_subset hseg2
  exact hjoin1.trans hjoin2

/-- **Surjective projection of a `ℂ²` analytic curve onto the base disc.**
Let `F : I → ℂ × ℂ → ℂ` be analytic on `ball 0 ρ₁ ×ˢ closedBall 0 ρ₂`, with `F α₀` nonvanishing
on `ball 0 ρ₁ ×ˢ sphere 0 ρ₂`. If the common zero set `V ⊆ ball 0 ρ₁ ×ˢ ball 0 ρ₂` contains a
nonconstant holomorphic curve, then `Prod.fst '' V = ball 0 ρ₁`. -/
theorem proj_eq_ball_of_holoCurve_in_zeroSet {I : Type*} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) {F : I → ℂ × ℂ → ℂ}
    (hF : ∀ α, ∀ x ∈ ball (0 : ℂ) ρ₁, ∀ w ∈ closedBall (0 : ℂ) ρ₂, AnalyticAt ℂ (F α) (x, w))
    {α₀ : I} (hα₀ : ∀ x ∈ ball (0 : ℂ) ρ₁, ∀ ζ ∈ sphere (0 : ℂ) ρ₂, F α₀ (x, ζ) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → ℂ × ℂ} (hγ_an : AnalyticOnNhd ℂ γ (ball 0 δ))
    (hγ_mem : ∀ t ∈ ball (0 : ℂ) δ, γ t ∈ ball (0 : ℂ) ρ₁ ×ˢ ball (0 : ℂ) ρ₂ ∧
      ∀ α, F α (γ t) = 0)
    (hγ_nc : ∃ t ∈ ball (0 : ℂ) δ, γ t ≠ γ 0) :
    ∀ x ∈ ball (0 : ℂ) ρ₁, ∃ w ∈ ball (0 : ℂ) ρ₂, ∀ α, F α (x, w) = 0 := by
  classical
  -- Step 1: Global Weierstrass zero polynomial `P` for `F α₀` on `ball 0 ρ₁`.
  obtain ⟨d, c, hc_an, hP_ball, hP_iff⟩ := exists_global_weierstrass_poly hρ₁ hρ₂ (hF α₀) hα₀
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have h0' := (hP_iff (γ 0).1 (hγ_mem 0 (mem_ball_self hδ)).1.1
      (γ 0).2 (hγ_mem 0 (mem_ball_self hδ)).1.2).mp ((hγ_mem 0 (mem_ball_self hδ)).2 α₀)
    simp [TauCeti.Polynomial.eval_monicOfCoeff] at h0'
  -- Step 2: Square-free analytic reduction `Q` of `P` on `ball 0 ρ₁`.
  obtain ⟨m, q, hm1, _, hq_an, ⟨z₀, hz₀, hsep₀⟩, hQ_iff⟩ :=
    exists_squarefree_analytic_factor hd_pos hρ₁ hc_an
  let Q : ℂ → ℂ[X] := fun x ↦ TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i x)
  have hQ_mon (x : ℂ) : (Q x).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
  have hQ_deg (x : ℂ) : (Q x).natDegree = m := TauCeti.Polynomial.natDegree_monicOfCoeff _
  have hQ_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun x ↦ (Q x).coeff i) (ball 0 ρ₁) :=
    analyticOnNhd_coeff_monicOfCoeff hq_an i
  obtain ⟨disc, hdisc_an, hdisc_z₀, hdisc_sep⟩ :=
    exists_discriminant_of_separable_monicOfCoeff hm1 hq_an hsep₀
  let Ustar : Set ℂ := {x ∈ ball (0 : ℂ) ρ₁ | disc x ≠ 0}
  have hUstar_open : IsOpen Ustar :=
    hdisc_an.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hUstar_conn : IsPreconnected Ustar :=
    isPreconnected_ball_sdiff_zeros hdisc_an hz₀ hdisc_z₀
  have hUstar_sep : ∀ x ∈ Ustar, (Q x).Separable := fun x hx ↦ hdisc_sep x hx.1 hx.2
  -- Step 3: Local analytic sheets of `Q` around any `x₀ ∈ Ustar`.
  have hsheets : ∀ x₀ ∈ Ustar, ∃ r > 0, ball x₀ r ⊆ Ustar ∧
      ∃ σ : Fin m → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (σ i) (ball x₀ r)) ∧
        ∀ x ∈ ball x₀ r, Function.Injective (fun i ↦ σ i x) ∧
          (∀ i, σ i x ∈ ball (0 : ℂ) ρ₂) ∧
          ∀ w : ℂ, (Q x).IsRoot w ↔ ∃ i, σ i x = w := by
    intro x₀ hx₀
    let Qsub : Ustar → ℂ[X] := fun u ↦ Q u.1
    have hQsub_cont : ∀ i ≤ m, Continuous fun u : Ustar ↦ (Qsub u).coeff i := fun i _ ↦
      (hQ_coeff i).continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2.1
    obtain ⟨W, hW_open, hx₀W, τ, hτ_cont, hτ_spec⟩ :=
      TauCeti.Polynomial.exists_continuousOn_isRoot_iff (F := Qsub) (b₀ := ⟨x₀, hx₀⟩) hQsub_cont
        (fun u ↦ hQ_deg u.1) (hUstar_sep x₀ hx₀)
    obtain ⟨W₀, hW₀_open, hW_eq⟩ := isOpen_induced_iff.mp hW_open
    have hx₀_int : x₀ ∈ W₀ ∩ Ustar := ⟨by
      have : (⟨x₀, hx₀⟩ : Ustar) ∈ (Subtype.val ⁻¹' W₀ : Set Ustar) := hW_eq ▸ hx₀W
      exact this, hx₀⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (hW₀_open.inter hUstar_open) x₀ hx₀_int
    have hrU : ball x₀ r ⊆ Ustar := fun x hx ↦ (hr_sub hx).2
    let σ : Fin m → ℂ → ℂ := fun i x ↦ if hx : x ∈ Ustar then τ i ⟨x, hx⟩ else 0
    have hσ_cont : ∀ i, ContinuousOn (σ i) (ball x₀ r) := fun i x hx ↦ by
      have hxU : x ∈ Ustar := hrU hx
      have hxW : (⟨x, hxU⟩ : Ustar) ∈ W := by rw [← hW_eq]; exact (hr_sub hx).1
      have hct : ContinuousAt (τ i) ⟨x, hxU⟩ := (hτ_cont i).continuousAt (hW_open.mem_nhds hxW)
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hnhds : (fun u : Ustar ↦ τ i u) ⁻¹' ball (τ i ⟨x, hxU⟩) ε ∈ 𝓝 (⟨x, hxU⟩ : Ustar) :=
        hct.preimage_mem_nhds (ball_mem_nhds _ hε)
      rw [nhds_induced] at hnhds
      obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds
      obtain ⟨s, hs, hs_sub⟩ := Metric.mem_nhds_iff.mp
        (inter_mem hV_nhds (isOpen_ball.mem_nhds hx))
      refine ⟨s, hs, fun y hy hys ↦ ?_⟩
      have hyU : y ∈ Ustar := hrU hy
      have hmem : y ∈ V := (hs_sub hys).1
      have h1 : τ i ⟨y, hyU⟩ ∈ ball (τ i ⟨x, hxU⟩) ε := hV_sub hmem
      simpa [σ, hxU, hyU, mem_ball] using h1
    have hσ_root : ∀ i, ∀ x ∈ ball x₀ r, (Q x).IsRoot (σ i x) := fun i x hx ↦ by
      have hxU := hrU hx
      have hxW : (⟨x, hxU⟩ : Ustar) ∈ W := by rw [← hW_eq]; exact (hr_sub hx).1
      simpa [σ, hxU] using ((hτ_spec ⟨x, hxU⟩ hxW).2 (τ i ⟨x, hxU⟩)).mpr ⟨i, rfl⟩
    have hσ_an : ∀ i, AnalyticOnNhd ℂ (σ i) (ball x₀ r) := fun i ↦
      TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot isOpen_ball
        (fun j _ ↦ (hQ_coeff j).mono fun x hx ↦ (hrU hx).1)
        (fun x _ ↦ (hQ_deg x).le) (hσ_cont i) (hσ_root i)
        (fun x hx ↦ by
          simpa only [eval₂_id] using
            (hUstar_sep x (hrU hx)).eval₂_derivative_ne_zero (RingHom.id ℂ) (hσ_root i x hx))
    refine ⟨r, hr, hrU, σ, hσ_an, fun x hx ↦ ?_⟩
    have hxU := hrU hx
    have hxW : (⟨x, hxU⟩ : Ustar) ∈ W := by rw [← hW_eq]; exact (hr_sub hx).1
    refine ⟨fun i j hij ↦ (hτ_spec ⟨x, hxU⟩ hxW).1 (by simpa [σ, hxU] using hij),
      fun i ↦ hP_ball x hxU.1 (σ i x) ((hQ_iff x hxU.1 (σ i x)).mpr (hσ_root i x hx)),
      fun w ↦ ?_⟩
    simpa [σ, hxU] using (hτ_spec ⟨x, hxU⟩ hxW).2 w
  -- Step 4: Define the locus `A ⊆ Ustar` of points admitting a local analytic sheet in `V`.
  let A : Set ℂ := {x ∈ Ustar | ∃ r > 0, ball x r ⊆ Ustar ∧ ∃ τ : ℂ → ℂ,
    AnalyticOnNhd ℂ τ (ball x r) ∧
      ∀ ζ ∈ ball x r, τ ζ ∈ ball (0 : ℂ) ρ₂ ∧ ∀ α, F α (ζ, τ ζ) = 0}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, r, hr, hrU, τ, hτ_an, hτ_F⟩
    refine ⟨ball x r, fun y hy ↦ ?_, isOpen_ball, mem_ball_self hr⟩
    obtain ⟨s, hs, hs_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
    exact ⟨hrU hy, s, hs, hs_sub.trans hrU, τ, hτ_an.mono hs_sub, fun ζ hζ ↦ hτ_F ζ (hs_sub hζ)⟩
  -- `A` is closed in `Ustar`.
  have hA_closed : ∀ x ∈ Ustar, x ∈ closure A → x ∈ A := by
    intro x hxU hx_cl
    obtain ⟨r, hr, hrU, σ, hσ_an, hσ_spec⟩ := hsheets x hxU
    obtain ⟨y, hyA, hy_ball⟩ := (Metric.mem_closure_iff.mp hx_cl) r hr
    rw [dist_comm] at hy_ball
    have hy_in : y ∈ ball x r := mem_ball.mpr hy_ball
    rcases hyA with ⟨_, s, hs, _, τ, hτ_an, hτ_F⟩
    -- At `y`, `τ y = σ i₀ y` for a unique `i₀`; by continuity, `τ = σ i₀` near `y`.
    have hτy_root : (Q y).IsRoot (τ y) := by
      have h1 := (hP_iff y (hrU hy_in).1 (τ y) (hτ_F y (mem_ball_self hs)).1).mp
        ((hτ_F y (mem_ball_self hs)).2 α₀)
      exact (hQ_iff y (hrU hy_in).1 (τ y)).mp h1
    obtain ⟨i₀, hi₀⟩ := ((hσ_spec y hy_in).2.2 (τ y)).mp hτy_root
    have hev_eq : τ =ᶠ[𝓝 y] σ i₀ := by
      have hsep_ne : ∀ j : Fin m, j ≠ i₀ → σ j y ≠ τ y := fun j hj heq ↦
        hj ((hσ_spec y hy_in).1 (heq.trans hi₀.symm))
      have hev_ne : ∀ᶠ ζ in 𝓝 y, ∀ j : Fin m, j ≠ i₀ → σ j ζ ≠ τ ζ :=
        Filter.eventually_all.mpr fun j ↦ by
          by_cases hj : j = i₀
          · exact Eventually.of_forall fun _ h ↦ absurd hj h
          · have hc1 := (hσ_an j y hy_in).continuousAt
            have hc2 := (hτ_an y (mem_ball_self hs)).continuousAt
            exact ((hc1.sub hc2).eventually_ne (sub_ne_zero.mpr (hsep_ne j hj))).mono
              fun _ h _ ↦ sub_ne_zero.mp h
      filter_upwards [isOpen_ball.mem_nhds hy_in, ball_mem_nhds y hs, hev_ne] with ζ hζr hζs hne
      have hζ_root : (Q ζ).IsRoot (τ ζ) :=
        (hQ_iff ζ (hrU hζr).1 (τ ζ)).mp
          ((hP_iff ζ (hrU hζr).1 (τ ζ) (hτ_F ζ hζs).1).mp ((hτ_F ζ hζs).2 α₀))
      obtain ⟨j, hj⟩ := ((hσ_spec ζ hζr).2.2 (τ ζ)).mp hζ_root
      have hji : j = i₀ := by
        by_contra hne'
        exact hne j hne' hj
      exact (hji ▸ hj).symm
    -- For every `α`, `ζ ↦ F α (ζ, σ i₀ ζ)` vanishes near `y`, hence on all of `ball x r`.
    refine ⟨hxU, r, hr, hrU, σ i₀, hσ_an i₀, fun ζ hζ ↦ ⟨(hσ_spec ζ hζ).2.1 i₀, fun α ↦ ?_⟩⟩
    have hcomp_an : AnalyticOnNhd ℂ (fun u ↦ F α (u, σ i₀ u)) (ball x r) := fun u hu ↦
      AnalyticAt.comp (g := F α) (f := fun ζ ↦ (ζ, σ i₀ ζ))
        (hF α u (hrU hu).1 (σ i₀ u) (ball_subset_closedBall ((hσ_spec u hu).2.1 i₀)))
        (analyticAt_id.prod (hσ_an i₀ u hu))
    have hev0 : (fun u ↦ F α (u, σ i₀ u)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hev_eq, ball_mem_nhds y hs] with u hu hus
      rw [← hu]
      exact (hτ_F u hus).2 α
    exact hcomp_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball x r).isPreconnected hy_in hev0 hζ
  -- Step 5: `A` is nonempty (from the nonconstant curve `γ`).
  have hA_ne : A.Nonempty := by
    have hγ1_an : AnalyticOnNhd ℂ (fun t ↦ (γ t).1) (ball 0 δ) := fun t ht ↦
      analyticAt_fst.comp (hγ_an t ht)
    have hγ2_an : AnalyticOnNhd ℂ (fun t ↦ (γ t).2) (ball 0 δ) := fun t ht ↦
      analyticAt_snd.comp (hγ_an t ht)
    -- `γ.1` cannot be constant, otherwise `γ.2` would take infinitely many roots of `Q (γ 0).1`.
    have hγ1_nc : ∃ t ∈ ball (0 : ℂ) δ, (γ t).1 ≠ (γ 0).1 := by
      by_contra hconst
      push Not at hconst
      obtain ⟨t₁, ht₁, hne₁⟩ := hγ_nc
      have hγ2_ne : (γ t₁).2 ≠ (γ 0).2 := fun h2 ↦
        hne₁ (Prod.ext (hconst t₁ ht₁) h2)
      -- `t ↦ (γ t).2` is nonconstant on `ball 0 δ` yet every value is a root of `Q (γ 0).1`.
      have hroot_all : ∀ t ∈ ball (0 : ℂ) δ, (Q (γ 0).1).IsRoot (γ t).2 := fun t ht ↦ by
        have hm := hγ_mem t ht
        rw [← hconst t ht]
        exact (hQ_iff _ hm.1.1 _).mp ((hP_iff _ hm.1.1 _ hm.1.2).mp (hm.2 α₀))
      -- A nonconstant analytic function on `ball 0 δ` cannot map into a finite root set.
      have hfin : ((Q (γ 0).1).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hinf : (Set.range fun t : ball (0 : ℂ) δ ↦ (γ t.1).2).Infinite := by
        -- If finite, by Pigeonhole some value `c` is hit infinitely often in a compact subball,
        -- forcing `γ.2 ≡ c` by identity theorem.
        intro hfin_img
        have hball_inf : (closedBall (0 : ℂ) (δ / 2)).Infinite := by
          refine Set.Infinite.mono (s := Set.range fun n : ℕ ↦
              (((δ / 2) / (n + 2 : ℝ) : ℝ) : ℂ))
            (fun z hz ↦ ?_) ?_
          · rcases hz with ⟨n, rfl⟩
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact div_le_self (by linarith) (by linarith)
          · refine Set.infinite_range_of_injective fun a b hab ↦ ?_
            have h1 : (δ / 2) / (a + 2 : ℝ) = (δ / 2) / (b + 2 : ℝ) := by
              exact_mod_cast hab
            have h2 : (a + 2 : ℝ) = (b + 2 : ℝ) := by
              have hne : δ / 2 ≠ 0 := by linarith
              field_simp [hne] at h1
              linarith
            exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
        have hsub_fin : ((fun t ↦ (γ t).2) '' closedBall (0 : ℂ) (δ / 2)).Finite :=
          hfin_img.subset fun w hw ↦ by
            rcases hw with ⟨t, ht, rfl⟩
            exact ⟨⟨t, closedBall_subset_ball (by linarith) ht⟩, rfl⟩
        have ⟨c, hc_inf⟩ : ∃ c : ℂ, {t ∈ closedBall (0 : ℂ) (δ / 2) | (γ t).2 = c}.Infinite := by
          by_contra hall_fin
          push Not at hall_fin
          have hcov : closedBall (0 : ℂ) (δ / 2) ⊆
              ⋃ c ∈ (fun t ↦ (γ t).2) '' closedBall (0 : ℂ) (δ / 2),
                {t ∈ closedBall (0 : ℂ) (δ / 2) | (γ t).2 = c} :=
            fun t ht ↦ mem_biUnion ⟨t, ht, rfl⟩ ⟨ht, rfl⟩
          exact hball_inf ((hsub_fin.biUnion fun c _ ↦ hall_fin c).subset hcov)
        have hsub_zero : ∀ t ∈ ball (0 : ℂ) δ, (γ t).2 - c = 0 := fun t ht ↦ by
          by_contra hne_c
          have hfin_z := (hγ2_an.sub analyticOnNhd_const).finite_setOf_mem_and_eq_zero_of_isCompact
            (convex_ball 0 δ).isPreconnected ht hne_c (isCompact_closedBall 0 (δ / 2))
            (closedBall_subset_ball (by linarith))
          exact hc_inf (hfin_z.subset fun u hu ↦ ⟨hu.1, sub_eq_zero.mpr hu.2⟩)
        have h0c : (γ 0).2 = c := sub_eq_zero.mp (hsub_zero 0 (mem_ball_self hδ))
        have h1c : (γ t₁).2 = c := sub_eq_zero.mp (hsub_zero t₁ ht₁)
        exact hγ2_ne (h1c.trans h0c.symm)
      exact hinf (hfin.subset fun w hw ↦ by
        rcases hw with ⟨⟨t, ht⟩, rfl⟩
        exact Multiset.mem_toFinset.mpr ((mem_roots (hQ_mon _).ne_zero).mpr (hroot_all t ht)))
    -- Therefore `deriv (fun t ↦ (γ t).1)` is not identically zero on `ball 0 δ`.
    have hderiv_nz : ∃ t₁ ∈ ball (0 : ℂ) δ, deriv (fun t ↦ (γ t).1) t₁ ≠ 0 := by
      by_contra hzero
      push Not at hzero
      obtain ⟨t₁, ht₁, hne₁⟩ := hγ1_nc
      have hdiff : DifferentiableOn ℂ (fun t ↦ (γ t).1) (ball 0 δ) := hγ1_an.differentiableOn
      have hconst := (convex_ball (0 : ℂ) δ).is_const_of_fderivWithin_eq_zero hdiff
        (fun t ht ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt ht)
            ((hγ1_an t ht).differentiableAt),
            (hγ1_an t ht).differentiableAt.hasDerivAt.hasFDerivAt.fderiv, hzero t ht]
          simp)
        ht₁ (mem_ball_self hδ)
      exact hne₁ hconst
    obtain ⟨t₁, ht₁, hderiv_t₁⟩ := hderiv_nz
    -- Also `t ↦ disc (γ t).1` is not identically zero (`γ.1` has open image near `t₁`).
    have hopen_img : (fun t ↦ (γ t).1) '' ball (0 : ℂ) δ ∈ 𝓝 ((γ t₁).1) := by
      have hstrict : HasStrictDerivAt (fun t ↦ (γ t).1) (deriv (fun t ↦ (γ t).1) t₁) t₁ :=
        (hγ1_an t₁ ht₁).hasStrictDerivAt
      exact hstrict.map_nhds_eq hderiv_t₁ ▸ Filter.image_mem_map (isOpen_ball.mem_nhds ht₁)
    have hdisc_nz : ∃ t₂ ∈ ball (0 : ℂ) δ, disc (γ t₂).1 ≠ 0 := by
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
        (inter_mem hopen_img (isOpen_ball.mem_nhds (hγ_mem t₁ ht₁).1.1))
      by_contra hall0
      push Not at hall0
      have hev0 : disc =ᶠ[𝓝 (γ t₁).1] 0 := by
        filter_upwards [ball_mem_nhds (γ t₁).1 hr₁] with x hx
        rcases (hr₁_sub hx).1 with ⟨t, ht, rfl⟩
        exact hall0 t ht
      exact hdisc_z₀ (hdisc_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ρ₁).isPreconnected (hγ_mem t₁ ht₁).1.1 hev0 hz₀)
    obtain ⟨t₂, ht₂, hdisc_t₂⟩ := hdisc_nz
    -- Find `t₃ ∈ ball 0 δ` where BOTH `deriv (γ.1) t₃ ≠ 0` and `disc (γ t₃).1 ≠ 0`.
    have hboth : ∃ t₃ ∈ ball (0 : ℂ) δ, deriv (fun t ↦ (γ t).1) t₃ ≠ 0 ∧ disc (γ t₃).1 ≠ 0 := by
      have hder_an : AnalyticOnNhd ℂ (deriv fun t ↦ (γ t).1) (ball 0 δ) := hγ1_an.deriv
      have hdisc_comp : AnalyticOnNhd ℂ (fun t ↦ disc (γ t).1) (ball 0 δ) := fun t ht ↦
        AnalyticAt.comp (g := disc) (f := fun u ↦ (γ u).1)
          (hdisc_an _ (hγ_mem t ht).1.1) (hγ1_an t ht)
      have hprod_nz : ∃ t₃ ∈ ball (0 : ℂ) δ,
          deriv (fun t ↦ (γ t).1) t₃ * disc (γ t₃).1 ≠ 0 := by
        by_contra h0
        push Not at h0
        have hev : (fun t ↦ deriv (fun u ↦ (γ u).1) t * disc (γ t).1) =ᶠ[𝓝 t₁] 0 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds ht₁) h0
        have hev_ne : ∀ᶠ t in 𝓝 t₁, deriv (fun u ↦ (γ u).1) t ≠ 0 :=
          (hder_an t₁ ht₁).continuousAt.eventually_ne hderiv_t₁
        have hev_disc0 : (fun t ↦ disc (γ t).1) =ᶠ[𝓝 t₁] 0 := by
          filter_upwards [hev, hev_ne] with t ht1 ht2
          exact (mul_eq_zero.mp ht1).resolve_left ht2
        exact hdisc_t₂ (hdisc_comp.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball 0 δ).isPreconnected ht₁ hev_disc0 ht₂)
      obtain ⟨t₃, ht₃, hne3⟩ := hprod_nz
      exact ⟨t₃, ht₃, (mul_ne_zero_iff.mp hne3).1, (mul_ne_zero_iff.mp hne3).2⟩
    obtain ⟨t₃, ht₃, hder₃, hdisc₃⟩ := hboth
    -- Local holomorphic inverse of `γ.1` at `t₃` yields a local analytic sheet at `(γ t₃).1`.
    have hstrict := (hγ1_an t₃ ht₃).hasStrictDerivAt
    let φ := hstrict.localInverse (fun t ↦ (γ t).1) _ t₃ hder₃
    have hφ_right := hstrict.eventually_right_inverse hder₃
    have hφ_an : AnalyticAt ℂ φ ((γ t₃).1) :=
      (hγ1_an t₃ ht₃).analyticAt_localInverse hder₃
    have hφ_in : ∀ᶠ x in 𝓝 ((γ t₃).1), φ x ∈ ball (0 : ℂ) δ ∧ (γ (φ x)).1 = x ∧
        x ∈ Ustar ∧ AnalyticAt ℂ φ x := by
      have hmem0 : φ ((γ t₃).1) = t₃ := (hstrict.eventually_left_inverse hder₃).self_of_nhds
      filter_upwards [hφ_an.continuousAt.eventually (hmem0.symm ▸ isOpen_ball.mem_nhds ht₃),
        hφ_right, hUstar_open.mem_nhds ⟨(hγ_mem t₃ ht₃).1.1, hdisc₃⟩,
        hφ_an.eventually_analyticAt] with x h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨r, hr, hr_prop⟩ := Metric.mem_nhds_iff.mp hφ_in
    refine ⟨(γ t₃).1, ⟨(hγ_mem t₃ ht₃).1.1, hdisc₃⟩, r, hr, fun x hx ↦ (hr_prop hx).2.2.1,
      fun x ↦ (γ (φ x)).2, fun x hx ↦ AnalyticAt.comp (g := fun t ↦ (γ t).2) (f := φ)
        (hγ2_an _ (hr_prop hx).1) (hr_prop hx).2.2.2,
      fun x hx ↦ ?_⟩
    have hm := hγ_mem (φ x) (hr_prop hx).1
    refine ⟨hm.1.2, fun α ↦ ?_⟩
    have hpair : (x, (γ (φ x)).2) = γ (φ x) := Prod.ext (hr_prop hx).2.1.symm rfl
    rw [hpair]
    exact hm.2 α
  -- Step 6: `A` is clopen and nonempty in connected `Ustar`, so `A = Ustar ⊆ fst '' V`.
  have hUstar_sub : Ustar ⊆ A := by
    have hopen2 : IsOpen (Ustar \ A) := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨hxU, hxnotA⟩
      have hnotcl : x ∉ closure A := fun hcl ↦ hxnotA (hA_closed x hxU hcl)
      refine ⟨Ustar ∩ (closure A)ᶜ, fun y hy ↦ ⟨hy.1, fun hA ↦ hy.2 (subset_closure hA)⟩,
        hUstar_open.inter isClosed_closure.isOpen_compl, ⟨hxU, hnotcl⟩⟩
    have hcov : Ustar ⊆ A ∪ (Ustar \ A) := fun x hx ↦ by
      by_cases hA : x ∈ A
      · exact Or.inl hA
      · exact Or.inr ⟨hx, hA⟩
    obtain ⟨x, hxA⟩ := hA_ne
    exact hUstar_conn.subset_left_of_subset_union hA_open hopen2 disjoint_sdiff_self_right hcov
      ⟨x, hxA.1, hxA⟩
  -- Step 7: Density of `Ustar` + compactness of `closedBall 0 ρ₂` gives `ball 0 ρ₁ ⊆ fst '' V`.
  intro x hx
  have hx_cl : x ∈ closure Ustar := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
    have hne : ∃ y ∈ ball x (min ε r), disc y ≠ 0 := by
      by_contra h0
      push Not at h0
      have hev : disc =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (ball_mem_nhds x (lt_min hε hr)) h0
      exact hdisc_z₀ (hdisc_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ρ₁).isPreconnected hx hev hz₀)
    obtain ⟨y, hy_ball, hy_ne⟩ := hne
    refine ⟨y, ⟨hr_sub (ball_subset_ball (min_le_right _ _) hy_ball), hy_ne⟩, ?_⟩
    rw [dist_comm]
    exact mem_ball.mp (ball_subset_ball (min_le_left _ _) hy_ball)
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
  have hw_ex : ∀ n : ℕ, ∃ w ∈ ball (0 : ℂ) ρ₂, ∀ α, F α (u n, w) = 0 := fun n ↦ by
    rcases hUstar_sub (hu_mem n) with ⟨_, r, hr, _, τ, _, hτ⟩
    exact ⟨τ (u n), hτ (u n) (mem_ball_self hr)⟩
  choose w hw_ball hw_F using hw_ex
  obtain ⟨w₀, hw₀_cl, φ, hφ_mono, hw_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) ρ₂).tendsto_subseq fun n ↦ ball_subset_closedBall (hw_ball n)
  have hpair_lim : Tendsto (fun n ↦ (u (φ n), w (φ n))) atTop (𝓝 (x, w₀)) :=
    (hu_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hw_lim
  have hw₀_F : ∀ α, F α (x, w₀) = 0 := fun α ↦ by
    have hcont := (hF α x hx w₀ hw₀_cl).continuousAt
    exact tendsto_nhds_unique (hcont.tendsto.comp hpair_lim)
      (tendsto_const_nhds.congr fun n ↦ (hw_F (φ n) α).symm)
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) ρ₂ := by
    rcases (ball_union_sphere (x := (0 : ℂ)) (ε := ρ₂) ▸ hw₀_cl) with hb | hs
    · exact hb
    · exact absurd (hw₀_F α₀) (hα₀ x hx w₀ hs)
  exact ⟨w₀, hw₀_ball, hw₀_F⟩

/-- Strict maximum principle for the squared Euclidean norm `‖σ₁ t‖² + ‖σ₂ t‖²` of a holomorphic
curve `σ : ℂ → ℂ × ℂ`: if `t ↦ ‖(σ t).1‖² + ‖(σ t).2‖²` attains a maximum at `0` on `ball 0 ε`,
then `σ` is constant on `ball 0 ε`. -/
private lemma holoCurve_const_of_normSq_max {ε : ℝ} {σ : ℂ → ℂ × ℂ}
    (hσ : AnalyticOnNhd ℂ σ (ball 0 ε))
    (hmax : ∀ t ∈ ball (0 : ℂ) ε,
      ‖(σ t).1‖ ^ 2 + ‖(σ t).2‖ ^ 2 ≤ ‖(σ 0).1‖ ^ 2 + ‖(σ 0).2‖ ^ 2) :
    ∀ t ∈ ball (0 : ℂ) ε, σ t = σ 0 := by
  -- Mean value property for a holomorphic function `f : ℂ → ℂ` on `ball 0 ε`:
  -- `∫ θ in 0..2π, f (circleMap 0 r θ) = (2 * π) * f 0` for `0 < r < ε`.
  have hmvp : ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (ball 0 ε) → ∀ {r : ℝ}, 0 < r → r < ε →
      ∫ θ in (0 : ℝ)..(2 * π), f (circleMap 0 r θ) = ((2 * π : ℝ) : ℂ) * f 0 := by
    intro f hf r hr hre
    have hc := (hf.mono (closedBall_subset_ball hre)).differentiableOn.circleIntegral_sub_inv_smul
      (mem_ball_self hr)
    simp only [sub_zero, smul_eq_mul] at hc
    have hrew : ∮ z in C(0, r), z⁻¹ * f z = I * ∫ θ in (0 : ℝ)..(2 * π), f (circleMap 0 r θ) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [deriv_circleMap]
      have hne : circleMap 0 r θ ≠ 0 := by
        simp [circleMap, hr.ne', Complex.exp_ne_zero]
      have hcm : circleMap 0 r θ * I * ((circleMap 0 r θ)⁻¹ * f (circleMap 0 r θ)) =
          I * f (circleMap 0 r θ) := by
        field_simp [hne]
      simpa [circleMap, smul_eq_mul] using hcm
    rw [hrew] at hc
    have hmul : I * ∫ θ in (0 : ℝ)..(2 * π), f (circleMap 0 r θ) =
        I * (((2 * π : ℝ) : ℂ) * f 0) := by
      rw [hc]; push_cast; ring
    exact mul_left_cancel₀ I_ne_zero hmul
  have hre_mvp : ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (ball 0 ε) → ∀ {r : ℝ}, 0 < r → r < ε →
      ∫ θ in (0 : ℝ)..(2 * π), (conj (f 0) * f (circleMap 0 r θ)).re = (2 * π) * ‖f 0‖ ^ 2 := by
    intro f hf r hr hre
    have h1 := congrArg Complex.re
      (hmvp (f := fun z ↦ conj (f 0) * f z) (analyticOnNhd_const.mul hf) hr hre)
    have hint : IntervalIntegrable (fun θ ↦ conj (f 0) * f (circleMap 0 r θ))
        MeasureTheory.volume 0 (2 * π) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * π)
      refine continuous_const.mul
        ((hf.continuousOn.mono (closedBall_subset_ball hre)).comp_continuous
          (continuous_circleMap 0 r) fun θ ↦
            sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ))
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm] at h1
    have h2 : (((2 * π : ℝ) : ℂ) * (conj (f 0) * f 0)).re = (2 * π) * ‖f 0‖ ^ 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact h1.trans h2
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; rfl
  set r : ℝ := ‖t‖
  have hr : 0 < r := norm_pos_iff.mpr ht0
  have hre : r < ε := mem_ball_zero_iff.mp ht
  have hf1 : AnalyticOnNhd ℂ (fun z ↦ (σ z).1) (ball 0 ε) := fun z hz ↦
    analyticAt_fst.comp (hσ z hz)
  have hf2 : AnalyticOnNhd ℂ (fun z ↦ (σ z).2) (ball 0 ε) := fun z hz ↦
    analyticAt_snd.comp (hσ z hz)
  have hc1 : Continuous fun θ ↦ (σ (circleMap 0 r θ)).1 :=
    (hf1.continuousOn.mono (closedBall_subset_ball hre)).comp_continuous (continuous_circleMap 0 r)
      fun θ ↦ sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ)
  have hc2 : Continuous fun θ ↦ (σ (circleMap 0 r θ)).2 :=
    (hf2.continuousOn.mono (closedBall_subset_ball hre)).comp_continuous (continuous_circleMap 0 r)
      fun θ ↦ sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ)
  let g : ℝ → ℝ := fun θ ↦
    ‖(σ (circleMap 0 r θ)).1 - (σ 0).1‖ ^ 2 + ‖(σ (circleMap 0 r θ)).2 - (σ 0).2‖ ^ 2
  have hg_cont : Continuous g :=
    ((hc1.sub continuous_const).norm.pow 2).add ((hc2.sub continuous_const).norm.pow 2)
  -- Express `g θ` via `‖z - a‖² = ‖z‖² - 2 Re(conj a * z) + ‖a‖²`.
  have hnorm_sub_sq : ∀ a z : ℂ, ‖z - a‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj a * z).re + ‖a‖ ^ 2 := by
    intro a z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have hg_int_le : ∫ θ in (0 : ℝ)..(2 * π), g θ ≤ 0 := by
    have hint1 : IntervalIntegrable (fun θ ↦ ‖(σ (circleMap 0 r θ)).1‖ ^ 2 +
        ‖(σ (circleMap 0 r θ)).2‖ ^ 2) MeasureTheory.volume 0 (2 * π) :=
      ((hc1.norm.pow 2).add (hc2.norm.pow 2)).intervalIntegrable 0 (2 * π)
    have hint2 : IntervalIntegrable (fun θ ↦ (conj (σ 0).1 * (σ (circleMap 0 r θ)).1).re)
        MeasureTheory.volume 0 (2 * π) :=
      (Complex.continuous_re.comp (continuous_const.mul hc1)).intervalIntegrable 0 (2 * π)
    have hint3 : IntervalIntegrable (fun θ ↦ (conj (σ 0).2 * (σ (circleMap 0 r θ)).2).re)
        MeasureTheory.volume 0 (2 * π) :=
      (Complex.continuous_re.comp (continuous_const.mul hc2)).intervalIntegrable 0 (2 * π)
    have hg_eq : ∀ θ, g θ = (‖(σ (circleMap 0 r θ)).1‖ ^ 2 + ‖(σ (circleMap 0 r θ)).2‖ ^ 2) -
        2 * (conj (σ 0).1 * (σ (circleMap 0 r θ)).1).re -
        2 * (conj (σ 0).2 * (σ (circleMap 0 r θ)).2).re +
        (‖(σ 0).1‖ ^ 2 + ‖(σ 0).2‖ ^ 2) := fun θ ↦ by
      dsimp only [g]
      rw [hnorm_sub_sq, hnorm_sub_sq]; ring
    have hsplit : ∫ θ in (0 : ℝ)..(2 * π), g θ =
        (∫ θ in (0 : ℝ)..(2 * π), (‖(σ (circleMap 0 r θ)).1‖ ^ 2 + ‖(σ (circleMap 0 r θ)).2‖ ^ 2)) -
        2 * (∫ θ in (0 : ℝ)..(2 * π), (conj (σ 0).1 * (σ (circleMap 0 r θ)).1).re) -
        2 * (∫ θ in (0 : ℝ)..(2 * π), (conj (σ 0).2 * (σ (circleMap 0 r θ)).2).re) +
        (2 * π) * (‖(σ 0).1‖ ^ 2 + ‖(σ 0).2‖ ^ 2) := by
      simp_rw [hg_eq]
      rw [intervalIntegral.integral_add ((hint1.sub (hint2.const_mul 2)).sub (hint3.const_mul 2))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hint1.sub (hint2.const_mul 2)) (hint3.const_mul 2),
        intervalIntegral.integral_sub hint1 (hint2.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hsplit, hre_mvp hf1 hr hre, hre_mvp hf2 hr hre]
    have hle_int : ∫ θ in (0 : ℝ)..(2 * π),
        (‖(σ (circleMap 0 r θ)).1‖ ^ 2 + ‖(σ (circleMap 0 r θ)).2‖ ^ 2) ≤
        ∫ _ in (0 : ℝ)..(2 * π), (‖(σ 0).1‖ ^ 2 + ‖(σ 0).2‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by positivity) hint1 intervalIntegrable_const
        fun θ _ ↦ hmax (circleMap 0 r θ) ?_
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hre
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    linarith
  have hg_eq0 : ∀ θ ∈ Icc (0 : ℝ) (2 * π), g θ = 0 := by
    have hge0 : ∀ θ ∈ Icc (0 : ℝ) (2 * π), 0 ≤ g θ := fun θ _ ↦ by dsimp only [g]; positivity
    have hint_eq0 : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0 :=
      le_antisymm hg_int_le (intervalIntegral.integral_nonneg (by positivity) hge0)
    intro θ hθ
    -- Continuous nonnegative function with zero integral vanishes everywhere on `[0, 2π]`.
    by_contra hne
    have hpos : 0 < g θ := lt_of_le_of_ne (hge0 θ hθ) (Ne.symm hne)
    have hnhds := hg_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    -- Pick an open interval `(a, b) ⊆ [0, 2π] ∩ ball θ δ₁` of positive length.
    let a : ℝ := max 0 (θ - δ₁ / 2)
    let b : ℝ := min (2 * π) (θ + δ₁ / 2)
    have hab : a < b := by
      dsimp only [a, b]
      refine max_lt (lt_min (by positivity) (by linarith [hθ.1]))
        (lt_min (by linarith [hθ.2]) (by linarith))
    have hpos_int : 0 < ∫ x in a..b, g x := by
      have hsub : ∀ x ∈ Icc a b, g θ / 2 ≤ g x := fun x hx ↦ by
        have hx_ball : x ∈ ball θ δ₁ := by
          rw [mem_ball, Real.dist_eq, abs_lt]
          have ha' : θ - δ₁ / 2 ≤ x := (le_max_right _ _).trans hx.1
          have hb' : x ≤ θ + δ₁ / 2 := hx.2.trans (min_le_right _ _)
          constructor <;> linarith
        exact le_of_lt (hδ₁_sub hx_ball)
      have hlo : (b - a) * (g θ / 2) ≤ ∫ x in a..b, g x := by
        have := intervalIntegral.integral_mono_on hab.le
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          (hg_cont.intervalIntegrable a b) hsub
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        exact this
      nlinarith
    have hle_tot : ∫ x in a..b, g x ≤ ∫ x in (0 : ℝ)..(2 * π), g x := by
      have ha0 : 0 ≤ a := le_max_left _ _
      have hb2 : b ≤ 2 * π := min_le_left _ _
      have h1 : ∫ x in (0 : ℝ)..a, g x ≥ 0 :=
        intervalIntegral.integral_nonneg ha0 fun x hx ↦
          hge0 x ⟨hx.1, hx.2.trans (hab.le.trans hb2)⟩
      have h2 : ∫ x in b..(2 * π), g x ≥ 0 :=
        intervalIntegral.integral_nonneg hb2 fun x hx ↦
          hge0 x ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) a b)
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) b (2 * π))
      linarith
    linarith
  -- Find `θ ∈ [0, 2π]` with `circleMap 0 r θ = t`.
  let θ₀ : ℝ := if 0 ≤ Complex.arg t then Complex.arg t else Complex.arg t + 2 * π
  have hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) (2 * π) := by
    have harg := Complex.neg_pi_lt_arg t
    have harg2 := Complex.arg_le_pi t
    dsimp only [θ₀]
    split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · constructor <;> linarith [Real.pi_pos]
  have hcm_eq : circleMap 0 r θ₀ = t := by
    simp only [circleMap, zero_add]
    have hexp : Complex.exp (θ₀ * I) = Complex.exp (Complex.arg t * I) := by
      dsimp only [θ₀]
      split_ifs
      · rfl
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
    exact Complex.norm_mul_exp_arg_mul_I t
  have hg0 := hg_eq0 θ₀ hθ₀_mem
  dsimp only [g] at hg0
  rw [hcm_eq] at hg0
  have h1 : ‖(σ t).1 - (σ 0).1‖ = 0 := by
    nlinarith [sq_nonneg ‖(σ t).1 - (σ 0).1‖, sq_nonneg ‖(σ t).2 - (σ 0).2‖]
  have h2 : ‖(σ t).2 - (σ 0).2‖ = 0 := by
    nlinarith [sq_nonneg ‖(σ t).1 - (σ 0).1‖, sq_nonneg ‖(σ t).2 - (σ 0).2‖]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h1)) (sub_eq_zero.mp (norm_eq_zero.mp h2))

/-- **Boundary escape for `ℂ²` analytic sets containing a holomorphic curve.**
Let `0 < r₀ < R` and let `F : I → ℂ × ℂ → ℂ` be holomorphic on `{p | ‖p.1‖² + ‖p.2‖² < R²}`.
If the common zero set `V` contains a nonconstant holomorphic curve through a point `a` with
`‖a.1‖² + ‖a.2‖² < r₀²`, then `V` meets the Euclidean sphere `{p | ‖p.1‖² + ‖p.2‖² = r₀²}`. -/
theorem exists_mem_euclidSphere_of_holoCurve_in_zeroSet {I : Type*} {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) {F : I → ℂ × ℂ → ℂ}
    (hF : ∀ α, AnalyticOnNhd ℂ (F α) {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2})
    {δ : ℝ} (hδ : 0 < δ) {γ : ℂ → ℂ × ℂ} (hγ_an : AnalyticOnNhd ℂ γ (ball 0 δ))
    (hγ_ball : ∀ t ∈ ball (0 : ℂ) δ, ‖(γ t).1‖ ^ 2 + ‖(γ t).2‖ ^ 2 < R ^ 2)
    (hγ_F : ∀ t ∈ ball (0 : ℂ) δ, ∀ α, F α (γ t) = 0)
    (hγ_0 : ‖(γ 0).1‖ ^ 2 + ‖(γ 0).2‖ ^ 2 < r₀ ^ 2)
    (hγ_nc : ∃ t ∈ ball (0 : ℂ) δ, γ t ≠ γ 0) :
    ∃ c : ℂ × ℂ, ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 = r₀ ^ 2 ∧ ∀ α, F α c = 0 := by
  by_contra hno
  push Not at hno
  let B_cl : Set (ℂ × ℂ) := {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ r₀ ^ 2}
  let B_op : Set (ℂ × ℂ) := {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < r₀ ^ 2}
  let V : Set (ℂ × ℂ) := {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2 ∧ ∀ α, F α p = 0}
  -- `K := closure {p ∈ V ∩ B_op | p is non-isolated in V}` is compact, nonempty, inside `V ∩ B_op`.
  let S : Set (ℂ × ℂ) := {p ∈ V ∩ B_op | p ∈ closure (V \ {p})}
  let K : Set (ℂ × ℂ) := closure S
  have hB_cl_sub : B_cl ⊆ {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2} := fun p hp ↦
    (show ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ r₀ ^ 2 from hp).trans_lt (by nlinarith)
  have hB_cl_compact : IsCompact B_cl := by
    have hsub : B_cl ⊆ closedBall (0 : ℂ × ℂ) r₀ := fun p hp ↦ by
      have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ r₀ ^ 2 := hp
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (by nlinarith [sq_nonneg ‖p.2‖, norm_nonneg p.1])
        (by nlinarith [sq_nonneg ‖p.1‖, norm_nonneg p.2])
    have hcl : IsClosed B_cl := isClosed_le
      (((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2))) continuous_const
    exact (isCompact_closedBall (0 : ℂ × ℂ) r₀).of_isClosed_subset hcl hsub
  have hS_sub_Bcl : S ⊆ B_cl := fun p hp ↦ (show ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < r₀ ^ 2 from hp.1.2).le
  have hK_sub_Bcl : K ⊆ B_cl :=
    closure_minimal hS_sub_Bcl (isClosed_le ((continuous_fst.norm.pow 2).add
      (continuous_snd.norm.pow 2)) continuous_const)
  have hK_compact : IsCompact K := hB_cl_compact.of_isClosed_subset isClosed_closure hK_sub_Bcl
  have hK_sub_V : K ⊆ V := fun p hp ↦ by
    have hpR : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2 := hB_cl_sub (hK_sub_Bcl hp)
    refine ⟨hpR, fun α ↦ ?_⟩
    obtain ⟨u, huS, hu_lim⟩ := mem_closure_iff_seq_limit.mp hp
    have hcont := (hF α p hpR).continuousAt
    exact tendsto_nhds_unique (hcont.tendsto.comp hu_lim)
      (tendsto_const_nhds.congr fun n ↦ ((huS n).1.1.2 α).symm)
  have hK_sub_Bop : K ⊆ B_op := fun p hp ↦ by
    have hle : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ r₀ ^ 2 := hK_sub_Bcl hp
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨α, hαne⟩ := hno p heq
    exact hαne ((hK_sub_V hp).2 α)
  -- `γ 0 ∈ S ⊆ K`, so `K` is nonempty.
  have hγ0_S : γ 0 ∈ S := by
    refine ⟨⟨⟨hγ_ball 0 (mem_ball_self hδ), hγ_F 0 (mem_ball_self hδ)⟩, hγ_0⟩, ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont := (hγ_an 0 (mem_ball_self hδ)).continuousAt
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (ball_mem_nhds 0 hδ) (hcont.eventually (ball_mem_nhds (γ 0) hε)))
    have hne_pt : ∃ t ∈ ball (0 : ℂ) δ₁, γ t ≠ γ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨t₁, ht₁, hne₁⟩ := hγ_nc
      have hev : (fun t ↦ γ t - γ 0) =ᶠ[𝓝 0] 0 :=
        Filter.eventually_of_mem (ball_mem_nhds 0 hδ₁) fun t ht ↦ sub_eq_zero.mpr (hall t ht)
      have h0 := (hγ_an.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 δ).isPreconnected (mem_ball_self hδ) hev ht₁
      exact hne₁ (sub_eq_zero.mp h0)
    obtain ⟨t, ht, hne⟩ := hne_pt
    exact ⟨γ t, ⟨⟨hγ_ball t (hδ₁_sub ht).1, hγ_F t (hδ₁_sub ht).1⟩, hne⟩,
      by rw [dist_comm]; exact mem_ball.mp (hδ₁_sub ht).2⟩
  have hK_ne : K.Nonempty := ⟨γ 0, subset_closure hγ0_S⟩
  -- Maximize `‖p.1‖² + ‖p.2‖²` on `K` at some `p* ∈ K`.
  obtain ⟨pstar, hpstar_K, hpstar_max⟩ := hK_compact.exists_isMaxOn hK_ne
    ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).continuousOn
  have hpstar_acc : pstar ∈ closure (V \ {pstar}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hqS, hqd⟩ := Metric.mem_closure_iff.mp hpstar_K (ε / 2) (half_pos hε)
    by_cases hqp : q = pstar
    · subst hqp
      exact Metric.mem_closure_iff.mp hqS.2 ε hε
    · exact ⟨q, ⟨hqS.1.1, hqp⟩, hqd.trans (half_lt_self hε)⟩
  -- Apply Curve Selection (`exists_holoCurve_of_nonisolated_zeroSet`) centered at `pstar`!
  have hpstar_R : ‖pstar.1‖ ^ 2 + ‖pstar.2‖ ^ 2 < R ^ 2 := (hK_sub_V hpstar_K).1
  have hopen_R : IsOpen {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < R ^ 2} :=
    isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
  have hopen_r0 : IsOpen B_op :=
    isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp (hopen_R.inter hopen_r0) pstar
    ⟨hpstar_R, hK_sub_Bop hpstar_K⟩
  let F_shift : I → ℂ × ℂ → ℂ := fun α q ↦ F α (pstar + q)
  have hF_shift : ∀ α, AnalyticOnNhd ℂ (F_shift α) (ball (0 : ℂ × ℂ) ρ) := fun α q hq ↦
    AnalyticAt.comp (g := F α) (f := fun u ↦ pstar + u)
      (hF α (pstar + q) (hρ_sub (by simpa [mem_ball, dist_eq_norm] using hq)).1)
      (analyticAt_const.add analyticAt_id)
  have hacc_shift : (0 : ℂ × ℂ) ∈ closure
      ({q ∈ ball (0 : ℂ × ℂ) ρ | ∀ α, F_shift α q = 0} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro δ₁ hδ₁
    obtain ⟨q, ⟨hqV, hqne⟩, hqd⟩ := Metric.mem_closure_iff.mp hpstar_acc (min δ₁ ρ) (lt_min hδ₁ hρ)
    refine ⟨q - pstar, ⟨⟨?_, ?_⟩, sub_ne_zero.mpr hqne⟩, ?_⟩
    · rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
      exact hqd.trans_le (min_le_right _ _)
    · intro α; simpa [F_shift, add_sub_cancel] using hqV.2 α
    · rw [dist_zero_left, ← dist_eq_norm, dist_comm]
      exact hqd.trans_le (min_le_left _ _)
  obtain ⟨ε, σ, hε, hσ_an, hσ0, hσ_mem, ⟨t₁, ht₁, hσt₁⟩⟩ :=
    exists_holoCurve_of_nonisolated_zeroSet hρ hF_shift
      (fun α ↦ by simpa [F_shift, Prod.mk_zero_zero] using (hK_sub_V hpstar_K).2 α) hacc_shift
  -- Every `pstar + σ t` lies in `S ⊆ K`, contradicting `holoCurve_const_of_normSq_max`!
  let τ : ℂ → ℂ × ℂ := fun t ↦ pstar + σ t
  have hτ_an : AnalyticOnNhd ℂ τ (ball 0 ε) := fun t ht ↦ analyticAt_const.add (hσ_an t ht)
  have hτ_in_K : ∀ t ∈ ball (0 : ℂ) ε, τ t ∈ K := fun t ht ↦ by
    have hpt_ball : τ t ∈ ball pstar ρ := by
      simpa [τ, mem_ball, dist_eq_norm] using (hσ_mem t ht).1
    have hpt_V : τ t ∈ V := ⟨(hρ_sub hpt_ball).1, (hσ_mem t ht).2⟩
    have hpt_Bop : τ t ∈ B_op := (hρ_sub hpt_ball).2
    refine subset_closure ⟨⟨hpt_V, hpt_Bop⟩, ?_⟩
    rw [Metric.mem_closure_iff]
    intro δ₁ hδ₁
    have hcont := (hτ_an t ht).continuousAt
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (isOpen_ball.mem_nhds ht) (hcont.eventually (ball_mem_nhds (τ t) hδ₁)))
    have hne_pt : ∃ u ∈ ball t δ₂, τ u ≠ τ t := by
      by_contra hall
      push Not at hall
      have hev : (fun u ↦ τ u - τ t) =ᶠ[𝓝 t] 0 :=
        Filter.eventually_of_mem (ball_mem_nhds t hδ₂) fun u hu ↦ sub_eq_zero.mpr (hall u hu)
      have h0 := (hτ_an.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ε).isPreconnected ht hev (mem_ball_self hε)
      have h1 := (hτ_an.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ε).isPreconnected ht hev ht₁
      have heq01 : τ t₁ = τ 0 := (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h0).symm
      exact hσt₁ (by simpa [τ, hσ0] using heq01)
    obtain ⟨u, hu, hune⟩ := hne_pt
    have hu_ball : τ u ∈ ball pstar ρ := by
      simpa [τ, mem_ball, dist_eq_norm] using (hσ_mem u (hδ₂_sub hu).1).1
    exact ⟨τ u, ⟨⟨(hρ_sub hu_ball).1, (hσ_mem u (hδ₂_sub hu).1).2⟩, hune⟩,
      by rw [dist_comm]; exact mem_ball.mp (hδ₂_sub hu).2⟩
  have hτ_const := holoCurve_const_of_normSq_max hτ_an fun t ht ↦ by
    have h0 : τ 0 = pstar := by simp [τ, hσ0]
    rw [h0]
    exact hpstar_max (hτ_in_K t ht)
  have heq := hτ_const t₁ ht₁
  exact hσt₁ (by simpa [τ, hσ0] using heq)

end AnalyticCurveSec

end Complex
