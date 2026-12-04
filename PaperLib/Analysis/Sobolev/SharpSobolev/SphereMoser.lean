/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Nonlinear

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Brezis–Kato / Moser Iteration on Closed Riemannian Manifolds

Let `(M, g)` be a compact smooth Riemannian manifold without boundary carrying a continuous
Riemannian metric and a global Sobolev bound `H¹(M) → Lᵖ(M)` for some `p > 2`:
`∃ C > 0, ∀ v : SobolevH1 I M, MemLp (toLp v) (ENNReal.ofReal p) dV ∧
  (∫ |toLp v| ^ p dV) ^ (2 / p) ≤ C * (∫ (toLp v) ^ 2 dV + dirichletForm v v)`.

Suppose `u ∈ H¹(M)` is a nonnegative weak solution (or subsolution) of a critical-exponent
elliptic inequality: for every nonnegative test function `φ ∈ H¹(M)`,
`β * dirichletForm u φ ≤ ∫ (a * toLp u + M₀ * (toLp u) ^ (p - 1)) * toLp φ dV`
with `β > 0`.

Testing with the Moser truncated power test function
`w = truncPowTestH1 hs hL u =ᵐ u * min(u, L)^{2s - 2}` and estimating the Dirichlet energy of
`v = truncPowH1 hs hL u =ᵐ u * min(u, L)^{s - 1}` via `dirichletForm_truncPowH1_le`, we split the
critical right-hand side `M₀ u^{p - 2} v²` into `{u ≤ K}` (bounded by `M₀ K^{p - 2} ∫ v²`) and
`{u > K}` (controlled by Hölder's inequality with exponents `(p / (p - 2), p / 2)` and absorbed
into the left-hand side `(∫ |v| ^ p) ^ (2 / p)` once `K` is chosen large enough via dominated
convergence of `∫_{u > K} u ^ p`). Passing to the monotone limit `L → ∞` upgrades `u ∈ L^{2s}` to
`u ∈ L^{ps}`; iterating along `s_k = (p / 2) ^ k` yields `MemLp (toLp u) q dV` for every finite
exponent `q : ℝ≥0∞` (`q ≠ ⊤`).

## Main declarations

* `TauCeti.Manifold.SobolevH1.memLp_of_moser_step`: single Brezis–Kato / Moser gain step
  `MemLp (toLp u) (ENNReal.ofReal (2 * s)) dV → MemLp (toLp u) (ENNReal.ofReal (p * s)) dV`.
* `TauCeti.Manifold.SobolevH1.memLp_forall_of_subsolution`: full `L^q` integrability for all
  finite `q ≠ ⊤` for nonnegative weak subsolutions of critical-exponent elliptic inequalities.
* `TauCeti.Manifold.SobolevH1.memLp_forall_of_weak_pde`: specialization to weak solutions of
  `∫ u φ dV + β * D(u, φ) = ∫ V * u ^ (p - 1) * φ dV` with continuous potential `V`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold.SobolevH1

/-! ### Measure-theoretic helpers for `L^q` and `rpow` -/

section Helpers

variable {α : Type*} [MeasurableSpace α]

private theorem integrable_rpow_of_memLp {μ : Measure α} {f : α → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ |f x| ^ q) μ := by
  have hq0 : 0 < q := by linarith
  have h1 : eLpNorm (fun x ↦ ‖f x‖ ^ q) 1 μ < ⊤ := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable hq0, one_mul]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le hf.eLpNorm_ne_top
  have hm : AEStronglyMeasurable (fun x ↦ |f x| ^ q) μ :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const q).aestronglyMeasurable
  exact ⟨hm, by
    rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm hm]
    simpa only [Real.norm_eq_abs] using h1⟩

private theorem memLp_of_lintegral_rpow_lt_top {μ : Measure α} {f : α → ℝ} {q : ℝ} (hq : 0 < q)
    (hfm : AEStronglyMeasurable f μ)
    (hint : ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂μ < ⊤) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hqp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp ENNReal.ofReal_ne_top hfm,
    ENNReal.toReal_ofReal hq.le]
  have heq : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) = ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [heq]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hint.ne

private theorem holderConjugate_div_sub_two {p : ℝ} (hp : 2 < p) :
    (p / (p - 2)).HolderConjugate (p / 2) := by
  rw [Real.holderConjugate_iff]
  have hp2 : 0 < p - 2 := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨(one_lt_div hp2).2 (by linarith), ?_⟩
  field_simp
  ring

/-- Tail smallness: if `f` is measurable and `f ∈ L^p(μ)` (`p > 2`), then for every `δ > 0`
there exists `K ≥ 1` such that `(∫_{f > K} |f|^p dμ)^((p - 2)/p) ≤ δ`. -/
private theorem exists_tail_integral_rpow_le {μ : Measure α} {f : α → ℝ} {p : ℝ} (hp : 2 < p)
    (hfm : Measurable f) (hfp : MemLp f (ENNReal.ofReal p) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∫ x in {x | K < f x}, |f x| ^ p ∂μ) ^ ((p - 2) / p) ≤ δ := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hexp : 0 < (p - 2) / p := div_pos (by linarith) hp0
  have hint : Integrable (fun x ↦ |f x| ^ p) μ := integrable_rpow_of_memLp hp1 hfp
  have hms (k : ℕ) : MeasurableSet {x : α | (k + 1 : ℝ) < f x} :=
    measurableSet_lt measurable_const hfm
  let g (k : ℕ) (x : α) : ℝ := ({x | (k + 1 : ℝ) < f x}).indicator (fun y ↦ |f y| ^ p) x
  have hlim : Tendsto (fun k : ℕ ↦ ∫ x, g k x ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (F := g) (fun x ↦ |f x| ^ p)
      (fun k ↦ hint.1.indicator (hms k)) hint
      (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
        change ‖({y | (k + 1 : ℝ) < f y}).indicator (fun y ↦ |f y| ^ p) x‖ ≤ |f x| ^ p
        by_cases hx : (k + 1 : ℝ) < f x
        · rw [indicator_of_mem hx, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        · rw [indicator_of_notMem hx, norm_zero]
          exact Real.rpow_nonneg (abs_nonneg _) _)
      (Filter.Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (f x)
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun k hk ↦ ?_)
        have hnot : ¬((k + 1 : ℝ) < f x) := not_lt.2 (hN.le.trans (by
          exact_mod_cast hk.trans (Nat.le_succ k)))
        exact (indicator_of_notMem hnot _).symm)
    rwa [integral_zero] at hdom
  have hlim_pow : Tendsto (fun k : ℕ ↦ (∫ x, g k x ∂μ) ^ ((p - 2) / p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hexp.ne'] using
      ((Real.continuous_rpow_const hexp.le).tendsto 0).comp hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim_pow) δ hδ
  refine ⟨(N + 1 : ℝ), by linarith [Nat.cast_nonneg (α := ℝ) N], ?_⟩
  have h1 := hN N le_rfl
  have hgN0 : 0 ≤ ∫ x, g N x ∂μ := integral_nonneg fun x ↦ by
    change 0 ≤ ({y | (N + 1 : ℝ) < f y}).indicator (fun y ↦ |f y| ^ p) x
    by_cases hx : (N + 1 : ℝ) < f x
    · rw [indicator_of_mem hx]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · rw [indicator_of_notMem hx]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hgN0 _)] at h1
  rw [← integral_indicator (hms N)]
  exact h1.le

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### Single Brezis–Kato / Moser Step and Full `L^q` Bootstrap -/

/-- **Single Brezis–Kato / Moser integrability step on `H¹(M)`.**
Suppose `H¹(M) ↪ L^p(M)` (`p > 2`) and `u ∈ H¹(M)` is a.e. nonnegative and satisfies, for every
a.e. nonnegative `φ ∈ H¹(M)` for which the right-hand side is integrable,
`β * dirichletForm u φ ≤ ∫ (a * toLp u + M₀ * (toLp u) ^ (p - 1)) * toLp φ dV`.
If `toLp u ∈ L^{2s}(dV)` for some `s ≥ 1`, then `toLp u ∈ L^{ps}(dV)`. -/
theorem memLp_of_moser_step {p β a M₀ s : ℝ} (hp : 2 < p) (hβ : 0 < β) (ha : 0 ≤ a)
    (hM₀ : 0 ≤ M₀) (hs : 1 ≤ s)
    (hSob : ∃ C > 0, ∀ v : SobolevH1 I M,
      MemLp (toLp v) (ENNReal.ofReal p) (riemannianVolume I M) ∧
        (∫ x, |toLp v x| ^ p ∂riemannianVolume I M) ^ (2 / p) ≤
          C * (∫ x, (toLp v x) ^ 2 ∂riemannianVolume I M + dirichletForm v v))
    {u : SobolevH1 I M} (hu0 : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ toLp u x)
    (hu_sub : ∀ φ : SobolevH1 I M, (∀ᵐ x ∂riemannianVolume I M, 0 ≤ toLp φ x) →
      Integrable (fun x ↦ (a * toLp u x + M₀ * (toLp u x) ^ (p - 1)) * toLp φ x)
        (riemannianVolume I M) →
      β * dirichletForm u φ ≤
        ∫ x, (a * toLp u x + M₀ * (toLp u x) ^ (p - 1)) * toLp φ x ∂riemannianVolume I M)
    (hus : MemLp (toLp u) (ENNReal.ofReal (2 * s)) (riemannianVolume I M)) :
    MemLp (toLp u) (ENNReal.ofReal (p * s)) (riemannianVolume I M) := by
  set μ := riemannianVolume I M
  obtain ⟨C, hC, hSobC⟩ := hSob
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have h2s1 : 1 ≤ 2 * s := by linarith
  have hup : MemLp (toLp u) (ENNReal.ofReal p) μ := (hSobC u).1
  -- Use a measurable representative `f =ᵐ toLp u` with `f ≥ 0` everywhere.
  set f : M → ℝ := fun x ↦ max ((Lp.aestronglyMeasurable (toLp u)).aemeasurable.mk (toLp u) x) 0
  have hfm : Measurable f :=
    (Lp.aestronglyMeasurable (toLp u)).aemeasurable.measurable_mk.max measurable_const
  have hfu : f =ᵐ[μ] toLp u := by
    filter_upwards [(Lp.aestronglyMeasurable (toLp u)).aemeasurable.ae_eq_mk, hu0] with x hmk hx0
    dsimp only [f]; rw [← hmk, max_eq_left hx0]
  have hf0 (x : M) : 0 ≤ f x := le_max_right _ _
  have hfp : MemLp f (ENNReal.ofReal p) μ := hup.ae_eq hfu.symm
  have hfs : MemLp f (ENNReal.ofReal (2 * s)) μ := hus.ae_eq hfu.symm
  have hint_2s : Integrable (fun x ↦ |f x| ^ (2 * s)) μ := integrable_rpow_of_memLp h2s1 hfs
  -- Choose `K ≥ 1` so that the `{f > K}` tail absorbs half of `(∫ |v|^p)^(2/p)`.
  set δ : ℝ := β / (2 * C * s ^ 2 * (M₀ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK1, hKtail⟩ := exists_tail_integral_rpow_le hp hfm hfp hδ
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hmsK : MeasurableSet {x : M | K < f x} := measurableSet_lt measurable_const hfm
  -- Uniform bound on `(∫ |v_L|^p)^(2/p)` for every truncation level `L = m + 1`.
  set B_const : ℝ := 2 * C * (1 + s ^ 2 / β * (a + M₀ * K ^ (p - 2))) *
      ∫ x, |f x| ^ (2 * s) ∂μ
  have hL_bound (m : ℕ) :
      ∫⁻ x, ENNReal.ofReal ((f x * (min (f x) (m + 1 : ℝ)) ^ (s - 1)) ^ p) ∂μ ≤
        ENNReal.ofReal (B_const ^ (p / 2)) := by
    set L : ℝ := (m : ℝ) + 1
    have hL : 0 < L := by dsimp only [L]; positivity
    let v := truncPowH1 hs hL u
    let w := truncPowTestH1 hs hL u
    have hv_ae : toLp v =ᵐ[μ] fun x ↦ f x * (min (f x) L) ^ (s - 1) := by
      filter_upwards [toLp_truncPowH1_ae hs hL u, hfu] with x hv hx
      rw [hv, ← hx, max_eq_left (hf0 x)]
    have hw_ae : toLp w =ᵐ[μ] fun x ↦ f x * (min (f x) L) ^ (2 * s - 2) := by
      filter_upwards [toLp_truncPowTestH1_ae hs hL u, hfu] with x hw hx
      rw [hw, ← hx, max_eq_left (hf0 x)]
    have hw0 : ∀ᵐ x ∂μ, 0 ≤ toLp w x :=
      hw_ae.mono fun x hx ↦ hx ▸ mul_nonneg (hf0 x) (Real.rpow_nonneg (le_min (hf0 x) hL.le) _)
    -- Key pointwise algebraic identities for `vf x = f x * min(f x, L)^(s-1)` and `wf x`.
    let vf (x : M) : ℝ := f x * (min (f x) L) ^ (s - 1)
    let wf (x : M) : ℝ := f x * (min (f x) L) ^ (2 * s - 2)
    have hvf0 (x : M) : 0 ≤ vf x :=
      mul_nonneg (hf0 x) (Real.rpow_nonneg (le_min (hf0 x) hL.le) _)
    have hwf_eq (x : M) : f x * wf x = (vf x) ^ 2 := by
      dsimp only [vf, wf]
      have hm0 : 0 ≤ min (f x) L := le_min (hf0 x) hL.le
      have hpow : ((min (f x) L) ^ (s - 1)) ^ 2 = (min (f x) L) ^ (2 * s - 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm0]; congr 1; push_cast; ring
      rw [mul_pow, hpow]; ring
    have hvf_sq_le (x : M) : (vf x) ^ 2 ≤ |f x| ^ (2 * s) := by
      dsimp only [vf]
      rw [abs_of_nonneg (hf0 x)]
      rcases eq_or_lt_of_le (hf0 x) with hf_zero | hf_pos
      · rw [← hf_zero, zero_mul, zero_pow two_ne_zero, Real.zero_rpow (by positivity)]
      · have hle : min (f x) L ≤ f x := min_le_left _ _
        have h1 : (min (f x) L) ^ (s - 1) ≤ (f x) ^ (s - 1) :=
          Real.rpow_le_rpow (le_min hf_pos.le hL.le) hle (by linarith)
        have h2 : f x * (min (f x) L) ^ (s - 1) ≤ (f x) ^ s := by
          calc f x * (min (f x) L) ^ (s - 1)
              ≤ f x * (f x) ^ (s - 1) := mul_le_mul_of_nonneg_left h1 hf_pos.le
            _ = (f x) ^ s := by
              rw [← Real.rpow_one_add' hf_pos.le (by linarith : 1 + (s - 1) ≠ 0), add_sub_cancel]
        calc (f x * (min (f x) L) ^ (s - 1)) ^ 2
            ≤ ((f x) ^ s) ^ 2 := pow_le_pow_left₀ (hvf0 x) h2 2
          _ = (f x) ^ (2 * s) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hf_pos.le]; congr 1; push_cast; ring
    have hfp_wf (x : M) : (f x) ^ (p - 1) * wf x = (f x) ^ (p - 2) * (vf x) ^ 2 := by
      rcases eq_or_lt_of_le (hf0 x) with hf_zero | hf_pos
      · rw [← hf_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul,
          zero_mul]
      · have hsplit : (f x) ^ (p - 1) = (f x) ^ (p - 2) * f x := by
          rw [← Real.rpow_add_one hf_pos.ne' (p - 2)]; congr 1; ring
        rw [hsplit, mul_assoc, hwf_eq]
    have hwf_le_f (x : M) : wf x ≤ L ^ (2 * s - 2) * f x := by
      dsimp only [wf]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (le_min (hf0 x) hL.le) (min_le_right _ _) (by linarith)) (hf0 x)
    have hint_f2 : Integrable (fun x ↦ (f x) ^ 2) μ := by
      simpa only [sq_abs] using (Lp.memLp (toLp u)).integrable_sq.congr
        (hfu.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    have hint_fp : Integrable (fun x ↦ |f x| ^ p) μ := integrable_rpow_of_memLp hp1 hfp
    have hint_rhs_f : Integrable (fun x ↦ (a * f x + M₀ * (f x) ^ (p - 1)) * wf x) μ := by
      have hm_rhs : AEStronglyMeasurable (fun x ↦ (a * f x + M₀ * (f x) ^ (p - 1)) * wf x) μ :=
        (((hfm.const_mul a).add ((hfm.pow_const (p - 1)).const_mul M₀)).mul
          (hfm.mul ((hfm.min measurable_const).pow_const
            (2 * s - 2)))).aestronglyMeasurable
      refine (((hint_f2.const_mul (a * L ^ (2 * s - 2))).add
          (hint_fp.const_mul (M₀ * L ^ (2 * s - 2))))).mono' hm_rhs
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have h0_val : 0 ≤ (a * f x + M₀ * (f x) ^ (p - 1)) * wf x :=
        mul_nonneg (add_nonneg (mul_nonneg ha (hf0 x))
          (mul_nonneg hM₀ (Real.rpow_nonneg (hf0 x) _)))
          (mul_nonneg (hf0 x) (Real.rpow_nonneg (le_min (hf0 x) hL.le) _))
      rw [Real.norm_of_nonneg h0_val, add_mul]
      dsimp only [Pi.add_apply]
      refine add_le_add ?_ ?_
      · calc a * f x * wf x ≤ a * f x * (L ^ (2 * s - 2) * f x) :=
              mul_le_mul_of_nonneg_left (hwf_le_f x) (mul_nonneg ha (hf0 x))
          _ = a * L ^ (2 * s - 2) * (f x) ^ 2 := by ring
      · have hpow_p : (f x) ^ (p - 1) * f x = |f x| ^ p := by
          rw [abs_of_nonneg (hf0 x)]
          rcases eq_or_lt_of_le (hf0 x) with hf_zero | hf_pos
          · rw [← hf_zero, mul_zero, Real.zero_rpow hp0.ne']
          · rw [← Real.rpow_add_one hf_pos.ne' (p - 1)]; congr 1; ring
        calc M₀ * (f x) ^ (p - 1) * wf x
            ≤ M₀ * (f x) ^ (p - 1) * (L ^ (2 * s - 2) * f x) :=
              mul_le_mul_of_nonneg_left (hwf_le_f x)
                (mul_nonneg hM₀ (Real.rpow_nonneg (hf0 x) _))
          _ = M₀ * L ^ (2 * s - 2) * ((f x) ^ (p - 1) * f x) := by ring
          _ = M₀ * L ^ (2 * s - 2) * |f x| ^ p := by rw [hpow_p]
    have hae_rhs : (fun x ↦ (a * f x + M₀ * (f x) ^ (p - 1)) * wf x) =ᵐ[μ]
        fun x ↦ (a * toLp u x + M₀ * (toLp u x) ^ (p - 1)) * toLp w x := by
      filter_upwards [hfu, hw_ae] with x hux hwx
      rw [hux, hwx]
    have hD_uw : β * dirichletForm u w ≤
        ∫ x, (a * (vf x) ^ 2 + M₀ * (f x) ^ (p - 2) * (vf x) ^ 2) ∂μ := by
      calc β * dirichletForm u w
          ≤ ∫ x, (a * toLp u x + M₀ * (toLp u x) ^ (p - 1)) * toLp w x ∂μ :=
            hu_sub w hw0 (hint_rhs_f.congr hae_rhs)
        _ = ∫ x, (a * f x + M₀ * (f x) ^ (p - 1)) * wf x ∂μ :=
            integral_congr_ae hae_rhs.symm
        _ = ∫ x, (a * (vf x) ^ 2 + M₀ * (f x) ^ (p - 2) * (vf x) ^ 2) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [add_mul, mul_assoc a, hwf_eq x, mul_assoc M₀, hfp_wf x, mul_assoc]
    have hint_vf2 : Integrable (fun x ↦ (vf x) ^ 2) μ := by
      refine (Lp.memLp (toLp v)).integrable_sq.congr ?_
      filter_upwards [hv_ae] with x hx; dsimp only [vf]; rw [hx]
    have hint_f_vf2 : Integrable (fun x ↦ (f x) ^ (p - 2) * (vf x) ^ 2) μ := by
      have heq : (fun x ↦ (f x) ^ (p - 2) * (vf x) ^ 2) = fun x ↦ (f x) ^ (p - 1) * wf x :=
        funext fun x ↦ (hfp_wf x).symm
      rw [heq]
      refine (hint_fp.const_mul (L ^ (2 * s - 2))).mono'
        (((hfm.pow_const (p - 1)).mul
          (hfm.mul ((hfm.min measurable_const).pow_const (2 * s - 2))))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have h0_v : 0 ≤ (f x) ^ (p - 1) * wf x :=
        mul_nonneg (Real.rpow_nonneg (hf0 x) _)
          (mul_nonneg (hf0 x) (Real.rpow_nonneg (le_min (hf0 x) hL.le) _))
      rw [Real.norm_of_nonneg h0_v]
      have hpow_p : (f x) ^ (p - 1) * f x = |f x| ^ p := by
        rw [abs_of_nonneg (hf0 x)]
        rcases eq_or_lt_of_le (hf0 x) with hf_zero | hf_pos
        · rw [← hf_zero, mul_zero, Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_add_one hf_pos.ne' (p - 1)]; congr 1; ring
      calc (f x) ^ (p - 1) * wf x ≤ (f x) ^ (p - 1) * (L ^ (2 * s - 2) * f x) :=
            mul_le_mul_of_nonneg_left (hwf_le_f x) (Real.rpow_nonneg (hf0 x) _)
        _ = L ^ (2 * s - 2) * |f x| ^ p := by rw [← hpow_p]; ring
    -- Hölder on `{f > K}` for `f^(p-2)` and `vf^2` with conjugate exponents `(p/(p-2), p/2)`.
    have hvp : MemLp vf (ENNReal.ofReal p) μ := (hSobC v).1.ae_eq hv_ae
    have hint_vfp : Integrable (fun x ↦ |vf x| ^ p) μ := integrable_rpow_of_memLp hp1 hvp
    have htail_holder :
        ∫ x in {x | K < f x}, (f x) ^ (p - 2) * (vf x) ^ 2 ∂μ ≤
          δ * (∫ x, |vf x| ^ p ∂μ) ^ (2 / p) := by
      let g₁ (x : M) : ℝ := ({x | K < f x}).indicator (fun y ↦ (f y) ^ (p - 2)) x
      let g₂ (x : M) : ℝ := (vf x) ^ 2
      have hg₁_mem : MemLp g₁ (ENNReal.ofReal (p / (p - 2))) μ := by
        have hm₁ : AEStronglyMeasurable g₁ μ :=
          ((hfm.pow_const (p - 2)).indicator hmsK).aestronglyMeasurable
        refine memLp_of_lintegral_rpow_lt_top (div_pos hp0 hp2) hm₁ ?_
        have hle_lint : (∫⁻ x, ENNReal.ofReal (|g₁ x| ^ (p / (p - 2))) ∂μ) ≤
            ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          dsimp only [g₁]
          by_cases hx : K < f x
          · rw [indicator_of_mem hx, abs_of_nonneg (Real.rpow_nonneg (hf0 x) _),
              ← Real.rpow_mul (hf0 x), mul_div_cancel₀ _ hp2.ne', abs_of_nonneg (hf0 x)]
          · rw [indicator_of_notMem hx, abs_zero, Real.zero_rpow (div_pos hp0 hp2).ne',
              ENNReal.ofReal_zero]
            exact zero_le
        exact hle_lint.trans_lt (by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_fp
            (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
          exact ENNReal.ofReal_lt_top)
      have hg₂_mem : MemLp g₂ (ENNReal.ofReal (p / 2)) μ := by
        have hm₂ : AEStronglyMeasurable g₂ μ := hint_vf2.1
        refine memLp_of_lintegral_rpow_lt_top (by positivity) hm₂ ?_
        have heq_lint : (∫⁻ x, ENNReal.ofReal (|g₂ x| ^ (p / 2)) ∂μ) =
            ∫⁻ x, ENNReal.ofReal (|vf x| ^ p) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          dsimp only [g₂]
          rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (vf x) 2,
            ← Real.rpow_mul (hvf0 x), abs_of_nonneg (hvf0 x)]
          congr 2; push_cast; ring
        rw [heq_lint, ← ofReal_integral_eq_lintegral_ofReal hint_vfp
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        exact ENNReal.ofReal_lt_top
      have hhold := integral_mul_norm_le_Lp_mul_Lq (holderConjugate_div_sub_two hp) hg₁_mem hg₂_mem
      have hLHS : ∫ x in {x | K < f x}, (f x) ^ (p - 2) * (vf x) ^ 2 ∂μ =
          ∫ x, ‖g₁ x‖ * ‖g₂ x‖ ∂μ := by
        rw [← integral_indicator hmsK]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [g₁, g₂]
        by_cases hx : K < f x
        · rw [indicator_of_mem hx, indicator_of_mem hx,
            Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _),
            Real.norm_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, zero_mul]
      have hRHS1 : (∫ x, ‖g₁ x‖ ^ (p / (p - 2)) ∂μ) ^ (1 / (p / (p - 2))) =
          (∫ x in {x | K < f x}, |f x| ^ p ∂μ) ^ ((p - 2) / p) := by
        rw [one_div_div, ← integral_indicator hmsK]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [g₁]
        by_cases hx : K < f x
        · rw [indicator_of_mem hx, indicator_of_mem hx,
            Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _),
            ← Real.rpow_mul (hf0 x), mul_div_cancel₀ _ hp2.ne', abs_of_nonneg (hf0 x)]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero,
            Real.zero_rpow (div_pos hp0 hp2).ne']
      have hRHS2 : (∫ x, ‖g₂ x‖ ^ (p / 2) ∂μ) ^ (1 / (p / 2)) =
          (∫ x, |vf x| ^ p ∂μ) ^ (2 / p) := by
        rw [one_div_div]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [g₂]
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (vf x) 2,
          ← Real.rpow_mul (hvf0 x), abs_of_nonneg (hvf0 x)]
        congr 1; push_cast; ring
      rw [hLHS]
      exact hhold.trans (by
        rw [hRHS1, hRHS2]
        exact mul_le_mul_of_nonneg_right hKtail
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
    have hsplit_int : ∫ x, (f x) ^ (p - 2) * (vf x) ^ 2 ∂μ ≤
        K ^ (p - 2) * (∫ x, (vf x) ^ 2 ∂μ) + δ * (∫ x, |vf x| ^ p ∂μ) ^ (2 / p) := by
      have hdecomp : ∀ x, (f x) ^ (p - 2) * (vf x) ^ 2 =
          ({y | K < f y}ᶜ).indicator (fun y ↦ (f y) ^ (p - 2) * (vf y) ^ 2) x +
          ({y | K < f y}).indicator (fun y ↦ (f y) ^ (p - 2) * (vf y) ^ 2) x := fun x ↦ by
        by_cases hx : K < f x
        · rw [indicator_of_notMem (not_not.2 hx), indicator_of_mem hx, zero_add]
        · rw [indicator_of_mem hx, indicator_of_notMem hx, add_zero]
      rw [integral_congr_ae (Filter.Eventually.of_forall hdecomp),
        integral_add (hint_f_vf2.indicator hmsK.compl) (hint_f_vf2.indicator hmsK),
        integral_indicator hmsK]
      refine add_le_add ?_ htail_holder
      rw [← integral_const_mul]
      refine integral_mono (hint_f_vf2.indicator hmsK.compl) (hint_vf2.const_mul _) fun x ↦ ?_
      dsimp only
      by_cases hx : x ∈ ({y | K < f y}ᶜ)
      · rw [indicator_of_mem hx]
        have hleK : f x ≤ K := not_lt.1 hx
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf0 x) hleK hp2.le) (sq_nonneg _)
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (Real.rpow_nonneg hK0.le _) (sq_nonneg _)
    -- Combine Sobolev inequality for `v`, `D(v, v) ≤ s^2 D(u, w)`, and `hD_uw`.
    set Ip : ℝ := (∫ x, |vf x| ^ p ∂μ) ^ (2 / p)
    have hIp_eq : (∫ x, |toLp v x| ^ p ∂μ) ^ (2 / p) = Ip := by
      dsimp only [Ip]
      congr 1
      refine integral_congr_ae (hv_ae.mono fun x hx ↦ ?_)
      dsimp only [vf]; rw [hx]
    have hIv2_eq : ∫ x, (toLp v x) ^ 2 ∂μ = ∫ x, (vf x) ^ 2 ∂μ :=
      integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only [vf]; rw [hx])
    have hSob_v : Ip ≤ C * (∫ x, (vf x) ^ 2 ∂μ + dirichletForm v v) := by
      rw [← hIp_eq, ← hIv2_eq]; exact hSobC v |>.2
    have hDv : dirichletForm v v ≤ s ^ 2 / β *
        (a * (∫ x, (vf x) ^ 2 ∂μ) +
          M₀ * (K ^ (p - 2) * (∫ x, (vf x) ^ 2 ∂μ) + δ * Ip)) := by
      have h1 := dirichletForm_truncPowH1_le hs hL u
      have h2 : ∫ x, (a * (vf x) ^ 2 + M₀ * (f x) ^ (p - 2) * (vf x) ^ 2) ∂μ =
          a * (∫ x, (vf x) ^ 2 ∂μ) + M₀ * ∫ x, (f x) ^ (p - 2) * (vf x) ^ 2 ∂μ := by
        have hfun : ∀ x, a * (vf x) ^ 2 + M₀ * (f x) ^ (p - 2) * (vf x) ^ 2 =
            a * (vf x) ^ 2 + M₀ * ((f x) ^ (p - 2) * (vf x) ^ 2) := fun _ ↦ by ring
        rw [integral_congr_ae (Filter.Eventually.of_forall hfun),
          integral_add (hint_vf2.const_mul a) (hint_f_vf2.const_mul M₀),
          integral_const_mul, integral_const_mul]
      rw [h2] at hD_uw
      have h3 : β * dirichletForm u w ≤
          a * (∫ x, (vf x) ^ 2 ∂μ) +
            M₀ * (K ^ (p - 2) * (∫ x, (vf x) ^ 2 ∂μ) + δ * Ip) :=
        hD_uw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsplit_int hM₀))
      have h4 : dirichletForm u w ≤ (1 / β) *
          (a * (∫ x, (vf x) ^ 2 ∂μ) +
            M₀ * (K ^ (p - 2) * (∫ x, (vf x) ^ 2 ∂μ) + δ * Ip)) := by
        rw [one_div, le_inv_mul_iff₀ hβ]; exact h3
      calc dirichletForm v v ≤ s ^ 2 * dirichletForm u w := h1
        _ ≤ s ^ 2 * ((1 / β) * (a * (∫ x, (vf x) ^ 2 ∂μ) +
              M₀ * (K ^ (p - 2) * (∫ x, (vf x) ^ 2 ∂μ) + δ * Ip))) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg s)
        _ = _ := by ring
    have hIp_nonneg : 0 ≤ Ip :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have habsorb : C * (s ^ 2 / β * (M₀ * (δ * Ip))) ≤ (1 / 2) * Ip := by
      have hcoeff : C * (s ^ 2 / β * (M₀ * δ)) ≤ 1 / 2 := by
        dsimp only [δ]
        have hden : 0 < 2 * C * s ^ 2 * (M₀ + 1) := by positivity
        rw [show C * (s ^ 2 / β * (M₀ * (β / (2 * C * s ^ 2 * (M₀ + 1))))) =
            M₀ / (2 * (M₀ + 1)) by field_simp]
        rw [div_le_div_iff₀ (by positivity) two_pos]
        linarith
      calc C * (s ^ 2 / β * (M₀ * (δ * Ip)))
          = (C * (s ^ 2 / β * (M₀ * δ))) * Ip := by ring
        _ ≤ (1 / 2) * Ip := mul_le_mul_of_nonneg_right hcoeff hIp_nonneg
    have hvf2_le_2s : ∫ x, (vf x) ^ 2 ∂μ ≤ ∫ x, |f x| ^ (2 * s) ∂μ :=
      integral_mono hint_vf2 hint_2s hvf_sq_le
    have hIp_bound : Ip ≤ B_const := by
      have h1 : Ip ≤ C * (1 + s ^ 2 / β * (a + M₀ * K ^ (p - 2))) * (∫ x, (vf x) ^ 2 ∂μ) +
          (1 / 2) * Ip := by
        have hlin : C * (∫ x, (vf x) ^ 2 ∂μ + dirichletForm v v) ≤
            C * (1 + s ^ 2 / β * (a + M₀ * K ^ (p - 2))) * (∫ x, (vf x) ^ 2 ∂μ) +
              C * (s ^ 2 / β * (M₀ * (δ * Ip))) := by
          have hmul := mul_le_mul_of_nonneg_left
            (add_le_add_right hDv (∫ x, (vf x) ^ 2 ∂μ)) hC.le
          linarith
        exact hSob_v.trans (hlin.trans (add_le_add le_rfl habsorb))
      have h2 : Ip ≤ 2 * C * (1 + s ^ 2 / β * (a + M₀ * K ^ (p - 2))) *
          (∫ x, (vf x) ^ 2 ∂μ) := by linarith
      dsimp only [B_const]
      exact h2.trans (mul_le_mul_of_nonneg_left hvf2_le_2s (by positivity))
    have hint_le : ∫ x, |vf x| ^ p ∂μ ≤ B_const ^ (p / 2) := by
      have hint0 : 0 ≤ ∫ x, |vf x| ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hexp1 : 2 / p * (p / 2) = 1 := by field_simp
      calc ∫ x, |vf x| ^ p ∂μ = Ip ^ (p / 2) := by
            dsimp only [Ip]
            rw [← Real.rpow_mul hint0, hexp1, Real.rpow_one]
        _ ≤ B_const ^ (p / 2) := Real.rpow_le_rpow hIp_nonneg hIp_bound (by positivity)
    rw [show (∫⁻ x, ENNReal.ofReal ((f x * (min (f x) L) ^ (s - 1)) ^ p) ∂μ) =
        ENNReal.ofReal (∫ x, |vf x| ^ p ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal hint_vfp
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [vf]
      rw [abs_of_nonneg (hvf0 x)]]
    exact ENNReal.ofReal_le_ofReal hint_le
  -- Pass to the monotone limit `m → ∞` using `lintegral_iSup_directed`.
  let F_seq (m : ℕ) (x : M) : ℝ≥0∞ :=
    ENNReal.ofReal ((f x * (min (f x) (m + 1 : ℝ)) ^ (s - 1)) ^ p)
  have hF_meas (m : ℕ) : AEMeasurable (F_seq m) μ :=
    (((hfm.mul ((hfm.min measurable_const).pow_const
      (s - 1))).pow_const p).ennreal_ofReal).aemeasurable
  have hF_mono : Monotone F_seq := fun m₁ m₂ hm x ↦ by
    dsimp only [F_seq]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg (hf0 x) (Real.rpow_nonneg (le_min (hf0 x) (by positivity)) _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min (hf0 x) (by positivity))
        (min_le_min_left (f x) (by exact_mod_cast Nat.add_le_add_right hm 1)) (by linarith))
        (hf0 x)) hp0.le)
  have hF_sup (x : M) : (⨆ m : ℕ, F_seq m x) = ENNReal.ofReal (|f x| ^ (p * s)) := by
    rw [abs_of_nonneg (hf0 x)]
    rcases eq_or_lt_of_le (hf0 x) with hf_zero | hf_pos
    · simp [F_seq, ← hf_zero, Real.zero_rpow hp0.ne',
        Real.zero_rpow (mul_pos hp0 (by linarith : 0 < s)).ne']
    · apply le_antisymm
      · refine iSup_le fun m ↦ ENNReal.ofReal_le_ofReal ?_
        have h1 : f x * (min (f x) (m + 1 : ℝ)) ^ (s - 1) ≤ (f x) ^ s := by
          calc f x * (min (f x) (m + 1 : ℝ)) ^ (s - 1)
              ≤ f x * (f x) ^ (s - 1) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (le_min hf_pos.le (by positivity)) (min_le_left _ _)
                  (by linarith)) hf_pos.le
            _ = (f x) ^ s := by
              rw [← Real.rpow_one_add' hf_pos.le (by linarith : 1 + (s - 1) ≠ 0), add_sub_cancel]
        calc (f x * (min (f x) (m + 1 : ℝ)) ^ (s - 1)) ^ p
            ≤ ((f x) ^ s) ^ p := Real.rpow_le_rpow
              (mul_nonneg hf_pos.le (Real.rpow_nonneg (le_min hf_pos.le (by positivity)) _))
              h1 hp0.le
          _ = (f x) ^ (p * s) := by rw [← Real.rpow_mul hf_pos.le, mul_comm]
      · obtain ⟨N, hN⟩ := exists_nat_gt (f x)
        refine le_iSup_of_le N ?_
        dsimp only [F_seq]
        have hmin : min (f x) (N + 1 : ℝ) = f x :=
          min_eq_left (hN.le.trans (by linarith))
        rw [hmin, show f x * (f x) ^ (s - 1) = (f x) ^ s by
            rw [← Real.rpow_one_add' hf_pos.le (by linarith : 1 + (s - 1) ≠ 0), add_sub_cancel],
          ← Real.rpow_mul hf_pos.le, mul_comm s p]
  have hlint_ps : ∫⁻ x, ENNReal.ofReal (|f x| ^ (p * s)) ∂μ < ⊤ := by
    have heq : (∫⁻ x, ENNReal.ofReal (|f x| ^ (p * s)) ∂μ) = ∫⁻ x, ⨆ m, F_seq m x ∂μ :=
      lintegral_congr fun x ↦ (hF_sup x).symm
    rw [heq, lintegral_iSup_directed hF_meas hF_mono.directed_le]
    exact (iSup_le hL_bound).trans_lt ENNReal.ofReal_lt_top
  exact (memLp_of_lintegral_rpow_lt_top (mul_pos hp0 (by linarith)) hfm.aestronglyMeasurable
    hlint_ps).ae_eq hfu

/-- **Full Brezis–Kato / Moser `L^q` integrability for nonnegative critical subsolutions.** -/
theorem memLp_forall_of_subsolution {p β a M₀ : ℝ} (hp : 2 < p) (hβ : 0 < β) (ha : 0 ≤ a)
    (hM₀ : 0 ≤ M₀)
    (hSob : ∃ C > 0, ∀ v : SobolevH1 I M,
      MemLp (toLp v) (ENNReal.ofReal p) (riemannianVolume I M) ∧
        (∫ x, |toLp v x| ^ p ∂riemannianVolume I M) ^ (2 / p) ≤
          C * (∫ x, (toLp v x) ^ 2 ∂riemannianVolume I M + dirichletForm v v))
    {u : SobolevH1 I M} (hu0 : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ toLp u x)
    (hu_sub : ∀ φ : SobolevH1 I M, (∀ᵐ x ∂riemannianVolume I M, 0 ≤ toLp φ x) →
      Integrable (fun x ↦ (a * toLp u x + M₀ * (toLp u x) ^ (p - 1)) * toLp φ x)
        (riemannianVolume I M) →
      β * dirichletForm u φ ≤
        ∫ x, (a * toLp u x + M₀ * (toLp u x) ^ (p - 1)) * toLp φ x ∂riemannianVolume I M)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (toLp u) q (riemannianVolume I M) := by
  have hratio : 1 < p / 2 := (one_lt_div two_pos).2 hp
  have hiter : ∀ k : ℕ,
      MemLp (toLp u) (ENNReal.ofReal (2 * (p / 2) ^ k)) (riemannianVolume I M) := by
    intro k
    induction k with
    | zero =>
      simpa only [pow_zero, mul_one, ENNReal.ofReal_ofNat] using Lp.memLp (toLp u)
    | succ k ih =>
      have hsk : 1 ≤ (p / 2) ^ k := one_le_pow₀ hratio.le
      have hstep := memLp_of_moser_step hp hβ ha hM₀ hsk hSob hu0 hu_sub ih
      have hexp : p * (p / 2) ^ k = 2 * (p / 2) ^ (k + 1) := by rw [pow_succ]; ring
      rwa [hexp] at hstep
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (q.toReal / 2 + 1) hratio
  have hqk : q ≤ ENNReal.ofReal (2 * (p / 2) ^ k) := by
    rw [← ENNReal.ofReal_toReal hq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (hiter k).mono_exponent hqk

/-- **Full `L^q` integrability (`∀ q < ⊤`) for nonnegative weak solutions of critical-exponent
elliptic equations** `∫ u φ dV + β * D(u, φ) = ∫ V * u ^ (p - 1) * φ dV` on a closed Riemannian
manifold `(M, g)`. -/
theorem memLp_forall_of_weak_pde {p β : ℝ} (hp : 2 < p) (hβ : 0 < β)
    (hSob : ∃ C > 0, ∀ v : SobolevH1 I M,
      MemLp (toLp v) (ENNReal.ofReal p) (riemannianVolume I M) ∧
        (∫ x, |toLp v x| ^ p ∂riemannianVolume I M) ^ (2 / p) ≤
          C * (∫ x, (toLp v x) ^ 2 ∂riemannianVolume I M + dirichletForm v v))
    {V : M → ℝ} (hV : Continuous V)
    {u : SobolevH1 I M} (hu0 : ∀ᵐ x ∂riemannianVolume I M, 0 ≤ toLp u x)
    (hPDE : ∀ φ : SobolevH1 I M,
      ∫ x, toLp u x * toLp φ x ∂riemannianVolume I M + β * dirichletForm u φ =
        ∫ x, V x * (toLp u x) ^ (p - 1) * toLp φ x ∂riemannianVolume I M)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (toLp u) q (riemannianVolume I M) := by
  set μ := riemannianVolume I M
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
  refine memLp_forall_of_subsolution (a := 0) hp hβ le_rfl hM₀_nn hSob hu0
    (fun φ hφ0 hint ↦ ?_) q hq
  simp only [zero_mul, zero_add] at hint ⊢
  have huφ_nonneg : 0 ≤ ∫ x, toLp u x * toLp φ x ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu0, hφ0] with x hux hφx
    exact mul_nonneg hux hφx
  have hint_V : Integrable (fun x ↦ V x * (toLp u x) ^ (p - 1) * toLp φ x) μ := by
    have hup_meas : AEStronglyMeasurable (fun x ↦ (toLp u x) ^ (p - 1)) μ :=
      ((Lp.aestronglyMeasurable (toLp u)).aemeasurable.pow_const (p - 1)).aestronglyMeasurable
    refine hint.mono'
      ((hV.aestronglyMeasurable.mul hup_meas).mul (Lp.aestronglyMeasurable (toLp φ))) ?_
    filter_upwards [hu0, hφ0] with x hux hφx
    have hVm : ‖V x‖ ≤ M₀ := hM₀ x (mem_univ x)
    have hVx : |V x| ≤ max M₀ 0 := (Real.norm_eq_abs (V x) ▸ hVm).trans (le_max_left M₀ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hux _),
      abs_of_nonneg hφx]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hVx (Real.rpow_nonneg hux _)) hφx
  calc β * dirichletForm u φ
      ≤ ∫ x, toLp u x * toLp φ x ∂μ + β * dirichletForm u φ :=
        le_add_of_nonneg_left huφ_nonneg
    _ = ∫ x, V x * (toLp u x) ^ (p - 1) * toLp φ x ∂μ := hPDE φ
    _ ≤ ∫ x, max M₀ 0 * (toLp u x) ^ (p - 1) * toLp φ x ∂μ := by
        refine integral_mono_ae hint_V hint ?_
        filter_upwards [hu0, hφ0] with x hux hφx
        have hVm : ‖V x‖ ≤ M₀ := hM₀ x (mem_univ x)
        have hVx : V x ≤ max M₀ 0 :=
          (le_abs_self _).trans ((Real.norm_eq_abs (V x) ▸ hVm).trans (le_max_left M₀ 0))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hVx (Real.rpow_nonneg hux _)) hφx

end TauCeti.Manifold.SobolevH1

end
