module

public import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Leshno–Lin–Pinkus–Schocken Compact $C^k$ Density for Non-Polynomial Activations

Proves under standard Lean axioms Pinkus's / Leshno–Lin–Pinkus–Schocken's compact $C^k$
universal approximation theorem for shallow neural networks on `EuclideanSpace ℝ (Fin d)` with
**arbitrary (possibly unbounded) non-polynomial** $C^k(\mathbb{R})$ activations, extending
`PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis`.

## Main declarations

* `ShallowNetwork.exists_smooth_mollification_iteratedDeriv_ne_zero`: for every non-polynomial
  `σ ∈ C^k(ℝ)` and every `m : ℕ`, there exists a shrinking-bump smooth mollification `ρ ∈ C^∞(ℝ)`
  with nonvanishing `m`-th derivative (`∃ b, iteratedDeriv m ρ b ≠ 0`) that is approximated in
  `C^k([-R, R])` by finite linear combinations of translates of `σ`, without assuming boundedness
  of `σ`.
* `ShallowNetwork.exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_not_poly`,
  `ShallowNetwork.exists_eval_iteratedFDeriv_sub_mvPoly_lt_of_not_poly`: ridge-power and
  multivariate polynomial synthesis for arbitrary non-polynomial `C^k(ℝ)` activations.
* `ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn_of_not_poly`,
  `ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_not_poly`,
  `ShallowNetwork.exists_mem_hypothesisSpace_iteratedFDeriv_sub_lt_of_not_poly`: Pinkus /
  Leshno–Lin–Pinkus–Schocken compact `C^k` universal approximation theorem.
* `ShallowNetwork.not_dense_eval_of_polynomial`: sharp converse barrier showing that no shallow
  network with a polynomial activation `p` approximates `y ↦ (y.ofLp ⟨0, hd⟩) ^ (p.natDegree + 1)`
  within `(p.natDegree + 1)!` in `C^{p.natDegree + 1}` on `Metric.closedBall 0 1` when `1 ≤ d`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution InnerProductSpace Interval

namespace ShallowNetwork

private lemma cdOfTop {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {n : ℕ∞} :
    ContDiff ℝ (n : WithTop ℕ∞) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)

/-! ### Section 1: Smooth mollification of unbounded non-polynomial activations -/

private lemma abs_intervalIntegral_lt_mul {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hbound : ∀ x ∈ Icc a b, |f x| < C) :
    |∫ x in a..b, f x| < C * (b - a) := by
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.abs
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := |f xm|)
    (f := f) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using
        hmax ⟨(uIoc_of_le hab.le ▸ hx).1.le, (uIoc_of_le hab.le ▸ hx).2⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint
  exact hint.trans_lt (mul_lt_mul_of_pos_right (hbound xm hxm) (sub_pos.mpr hab))

private lemma iteratedDeriv_intervalIntegral_eq {a b : ℝ} {k : ℕ} {G : ℝ → ℝ → ℝ}
    (hG : ∀ s, ContDiff ℝ (k : ℕ∞) (G s))
    (hcont : ∀ j ≤ k, Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2))
    {j : ℕ} (hj : j ≤ k) (t : ℝ) :
    iteratedDeriv j (fun u ↦ ∫ s in a..b, G s u) t = ∫ s in a..b, iteratedDeriv j (G s) t := by
  induction j generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun u ↦ ∫ s in a..b, G s u) =
      fun u ↦ ∫ s in a..b, iteratedDeriv j (G s) u from funext fun u ↦ ih (by omega) u]
    obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall t 1)).exists_bound_of_continuousOn
      (hcont (j + 1) hj).continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u s ↦ iteratedDeriv j (G s) u) (F' := fun u s ↦ iteratedDeriv (j + 1) (G s) u)
      (ball_mem_nhds t one_pos)
      (Eventually.of_forall fun _ ↦
        ((hcont j (by omega)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (((hcont j (by omega)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
      (((hcont (j + 1) hj).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun s hs u hu ↦
        hC (s, u) ⟨uIoc_subset_uIcc hs, ball_subset_closedBall hu⟩) intervalIntegrable_const
      (Eventually.of_forall fun s _ u _ ↦ by
        rw [iteratedDeriv_succ]
        have hGs : ContDiff ℝ (j + 1 : ℕ) (G s) := (hG s).of_le (by exact_mod_cast hj)
        exact (hGs.differentiable_iteratedDeriv j
          (by exact_mod_cast Nat.lt_succ_self j) u).hasDerivAt)).2.deriv

private lemma exists_common_delta_uniformContinuousOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {k : ℕ} (F : ℕ → X → Y)
    (hF : ∀ j ≤ k, ContinuousOn (F j) K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ≤ k, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (F j x) (F j y) < η := by
  choose d hd hdb using fun j : Fin (k + 1) ↦ Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hF j.1 (Nat.lt_succ_iff.mp j.2))) η hη
  exact ⟨Finset.univ.inf' Finset.univ_nonempty d,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hd j, fun j hj x hx y hy hxy ↦
      hdb ⟨j, Nat.lt_succ_of_le hj⟩ x hx y hy (hxy.trans_le (Finset.inf'_le d (Finset.mem_univ _)))⟩

private lemma exists_riemann_sum_iteratedDeriv_sub_lt {k : ℕ} {r : ℝ} (hr : 0 < r)
    {φ σ : ℝ → ℝ} (hφ : Continuous φ) (hσ : ContDiff ℝ (k : ℕ∞) σ)
    (hρ_cd : ContDiff ℝ (k : ℕ∞) (fun u ↦ ∫ y in (-r)..r, φ y * σ (u - y))) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (c s : Fin N → ℝ), ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
      |iteratedDeriv j (fun u ↦ (∑ i : Fin N, c i * σ (u - s i)) -
        ∫ y in (-r)..r, φ y * σ (u - y)) t| < ε := by
  let G : ℝ → ℝ → ℝ := fun y u ↦ φ y * σ (u - y)
  have hGcd (y : ℝ) : ContDiff ℝ (k : ℕ∞) (G y) :=
    contDiff_const.mul (hσ.comp (contDiff_id.sub contDiff_const))
  have hGderiv (j : ℕ) (y u : ℝ) : iteratedDeriv j (G y) u = φ y * iteratedDeriv j σ (u - y) := by
    rw [show G y = fun x ↦ φ y * σ (x - y) from rfl, iteratedDeriv_const_mul_field (φ y),
      iteratedDeriv_comp_sub_const]
  have hGcont (j : ℕ) (hj : j ≤ k) : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2 := by
    rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2) = fun p ↦
        φ p.1 * iteratedDeriv j σ (p.2 - p.1) from funext fun p ↦ hGderiv j p.1 p.2]
    exact (hφ.comp continuous_fst).mul ((hσ.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
      (continuous_snd.sub continuous_fst))
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-max R 0) (max R 0)
  obtain ⟨δ, hδpos, hδ⟩ := exists_common_delta_uniformContinuousOn (K := K)
    (isCompact_Icc.prod isCompact_Icc) (fun j (p : ℝ × ℝ) ↦ iteratedDeriv j (G p.1) p.2)
    (fun j hj ↦ (hGcont j hj).continuousOn) (by positivity : 0 < ε / (2 * r))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * r / δ)
  let N := N₀ + 1; let h := 2 * r / (N : ℝ)
  have hNpos : 0 < N := Nat.succ_pos N₀; have hhpos : 0 < h := by positivity
  have hhlt : h < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
    (by linarith [(div_lt_iff₀ hδpos).mp (hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀)))])
  let pt (i : ℕ) : ℝ := -r + (i : ℝ) * h
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = h := by simp [pt, Nat.cast_add]; ring
  have hptN : pt N = r := by simp only [pt, h]; field_simp [Nat.cast_ne_zero.mpr hNpos.ne']; ring
  refine ⟨N, fun i ↦ h * φ (pt i.1), fun i ↦ pt i.1, fun j hj t ht ↦ ?_⟩
  have ht' : t ∈ Icc (-max R 0) (max R 0) :=
    ⟨by linarith [ht.1, le_max_left R 0], ht.2.trans (le_max_left R 0)⟩
  have hcd_i (i : Fin N) : ContDiffAt ℝ j (fun u ↦ h * φ (pt i.1) * σ (u - pt i.1)) t :=
    contDiffAt_const.mul ((hσ.comp (contDiff_id.sub contDiff_const)).of_le
      (by exact_mod_cast hj)).contDiffAt
  have hint_g (a b : ℝ) : IntervalIntegrable (fun y ↦ iteratedDeriv j (G y) t) volume a b :=
    ((hGcont j hj).comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hsub : iteratedDeriv j (fun u ↦ (∑ i : Fin N, h * φ (pt i.1) * σ (u - pt i.1)) -
        ∫ y in (-r)..r, G y u) t = ∑ i : Fin N, ∫ y in pt i.1..pt (i.1 + 1),
        (iteratedDeriv j (G (pt i.1)) t - iteratedDeriv j (G y) t) := by
    rw [iteratedDeriv_fun_sub (ContDiffAt.sum fun i _ ↦ hcd_i i)
      (hρ_cd.of_le (by exact_mod_cast hj)).contDiffAt,
      iteratedDeriv_intervalIntegral_eq hGcd hGcont hj t, iteratedDeriv_fun_sum fun i _ ↦ hcd_i i]
    have hsp : ∫ y in (-r)..r, iteratedDeriv j (G y) t =
        ∑ i : Fin N, ∫ y in pt i.1..pt (i.1 + 1), iteratedDeriv j (G y) t := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in pt i..pt (i + 1), iteratedDeriv j (G y) t),
        intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ hint_g _ _]; simp [pt, hptN]
    rw [hsp, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const,
      intervalIntegral.integral_sub intervalIntegrable_const (hint_g _ _),
      intervalIntegral.integral_const, smul_eq_mul, hpt_sub, hGderiv j (pt i.1) t]; ring
  change |iteratedDeriv j (fun u ↦
    (∑ i : Fin N, h * φ (pt i.1) * σ (u - pt i.1)) - ∫ y in (-r)..r, G y u) t| < ε
  rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i : Fin N, |∫ y in pt i.1..pt (i.1 + 1),
          (iteratedDeriv j (G (pt i.1)) t - iteratedDeriv j (G y) t)|
      < ∑ _i : Fin N, (ε / (2 * r)) * h := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hNpos⟩⟩) fun i _ ↦ by
        have hlt_pt : pt i.1 < pt (i.1 + 1) := by linarith [hpt_sub i.1]
        have hmem {u : ℝ} (h1 : pt i.1 ≤ u) (h2 : u ≤ pt (i.1 + 1)) : (u, t) ∈ K := by
          have hiN : (i.1 + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.2
          have : -r ≤ pt i.1 := by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
          have : -r + (N : ℝ) * h = r := by simpa [pt] using hptN
          have : pt (i.1 + 1) = -r + (i.1 + 1 : ℝ) * h := by simp [pt]
          exact ⟨⟨by linarith, by nlinarith⟩, ht'⟩
        have hlt_i := abs_intervalIntegral_lt_mul hlt_pt (continuous_const.sub ((hGcont j hj).comp
          (continuous_id.prodMk continuous_const))).continuousOn fun y hy ↦ by
            have hd : dist (pt i.1, t) (y, t) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              exact (abs_le.mpr ⟨by linarith [hy.2, hpt_sub i.1], by linarith [hy.1]⟩).trans_lt hhlt
            simpa [Real.dist_eq] using
              hδ j hj (pt i.1, t) (hmem le_rfl hlt_pt.le) (y, t) (hmem hy.1 hy.2) hd
        rwa [hpt_sub i.1] at hlt_i
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
        field_simp [Nat.cast_ne_zero.mpr hNpos.ne', (show (2 * r : ℝ) ≠ 0 by linarith)]

private lemma eq_lagrange_sum_of_iteratedDeriv_succ_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {m' : ℕ} (hf0 : ∀ t : ℝ, iteratedDeriv (m' + 1) f t = 0) (t : ℝ) :
    f t = ∑ i : Fin (m' + 1), f (i : ℝ) *
      (Lagrange.basis Finset.univ (fun j : Fin (m' + 1) ↦ (j : ℝ)) i).eval t := by
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (m' + 1),
    Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i f 0) * Polynomial.X ^ i
  have hP (u : ℝ) : f u = P.eval u := by
    have hev : P.eval u = ∑ i ∈ Finset.range (m' + 1),
        (i.factorial : ℝ)⁻¹ * iteratedDeriv i f 0 * u ^ i := by
      change Polynomial.evalRingHom u P = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hev]; rcases eq_or_ne (0 : ℝ) u with rfl | hu
    · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m')) h0)]; simp [iteratedDeriv_zero]
    · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hu
        (cdOfTop (n := (m' + 1 : ℕ)) hf).contDiffOn
      rw [hf0 x', zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hx'
      rw [hx']; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hu)
        (cdOfTop (n := (i : ℕ)) hf).contDiffAt left_mem_uIcc]; simp [smul_eq_mul]; ring
  let v : Fin (m' + 1) → ℝ := fun j ↦ (j : ℝ)
  have hv : Set.InjOn v (↑(Finset.univ : Finset (Fin (m' + 1)))) := fun i _ j _ hij ↦
    Fin.ext (Nat.cast_injective hij)
  have hdeg : P.degree < ((Finset.univ : Finset (Fin (m' + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hle : P.degree ≤ (m' : WithBot ℕ) := (Polynomial.degree_sum_le _ _).trans
      (Finset.sup_le fun i hi ↦ (Polynomial.degree_C_mul_X_pow_le i _).trans
        (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m'))
  have hint := Lagrange.eq_interpolate (s := Finset.univ) (v := v) hv hdeg
  rw [hP t]; conv_lhs => rw [hint]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hP (v i)]

/-- **Smooth mollification with nonvanishing `m`-th derivative for arbitrary non-polynomial `C^k`
activations.** Without any boundedness hypothesis on `σ`, shrinking-bump mollification produces a
`C^∞` activation `ρ` with `∃ b, iteratedDeriv m ρ b ≠ 0` that is approximated in `C^k([-R, R])`
by finite linear combinations of translates of `σ`. -/
theorem exists_smooth_mollification_iteratedDeriv_ne_zero {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hnp : ∀ p : Polynomial ℝ, ∃ t : ℝ, σ t ≠ p.eval t)
    (m : ℕ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∃ b : ℝ, iteratedDeriv m ρ b ≠ 0) ∧
      ∀ (R : ℝ) {ε : ℝ}, 0 < ε → ∃ (N : ℕ) (c s : Fin N → ℝ), ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
        |iteratedDeriv j (fun u ↦ (∑ i : Fin N, c i * σ (u - s i)) - ρ u) t| < ε := by
  let b (n : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos n
  let ρ (n : ℕ) : ℝ → ℝ := (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ
  have hρ_cd (n : ℕ) : ContDiff ℝ ∞ (ρ n) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left _
      (b n).contDiff_normed hσ.continuous.locallyIntegrable
  have hlim (t : ℝ) : Tendsto (fun n ↦ ρ n t) atTop (𝓝 (σ t)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) one_pos) hσ.continuous t
  have hex : ∃ n₀ : ℕ, ∃ t₀ : ℝ, iteratedDeriv m (ρ n₀) t₀ ≠ 0 := by
    by_contra h; push Not at h
    cases m with
    | zero =>
      obtain ⟨t₀, ht₀⟩ := hnp 0
      have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (σ t₀)) :=
        (hlim t₀).congr fun n ↦ by simpa [iteratedDeriv_zero] using h n t₀
      exact ht₀ (by simpa using (tendsto_const_nhds_iff.mp h0).symm)
    | succ m' =>
      let v : Fin (m' + 1) → ℝ := fun j ↦ (j : ℝ)
      let q : Polynomial ℝ := Lagrange.interpolate Finset.univ v (fun i ↦ σ (v i))
      obtain ⟨t₀, ht₀⟩ := hnp q
      have heq (n : ℕ) : ρ n t₀ = ∑ i : Fin (m' + 1), ρ n (v i) *
          (Lagrange.basis Finset.univ v i).eval t₀ :=
        eq_lagrange_sum_of_iteratedDeriv_succ_eq_zero (hρ_cd n) (h n) t₀
      have hsum_lim : Tendsto (fun n ↦ ρ n t₀) atTop (𝓝 (q.eval t₀)) := by
        have hq : q.eval t₀ = ∑ i : Fin (m' + 1),
            σ (v i) * (Lagrange.basis Finset.univ v i).eval t₀ := by
          simp [q, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
        rw [hq]; simp_rw [heq]
        exact tendsto_finsetSum Finset.univ fun i _ ↦ (hlim (v i)).mul_const _
      exact ht₀ (tendsto_nhds_unique (hlim t₀) hsum_lim)
  obtain ⟨n₀, t₀, ht₀⟩ := hex
  have hρ_fun : ρ n₀ = fun u ↦ ∫ y in (-(b n₀).rOut)..(b n₀).rOut,
      (b n₀).normed volume y * σ (u - y) :=
    funext fun u ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [(b n₀).rOut_pos])]; symm
      have hsupp : Function.support (fun y ↦ (b n₀).normed volume y * σ (u - y)) ⊆
          Ioc (-(b n₀).rOut) (b n₀).rOut := fun y hy ↦ by
        have hb : y ∈ ball (0 : ℝ) (b n₀).rOut :=
          (b n₀).support_normed_eq.subset (left_ne_zero_of_mul hy)
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hb; exact ⟨hb.1, hb.2.le⟩
      simpa [ρ, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦ by_contra fun hz ↦ hy (hsupp hz)
  refine ⟨ρ n₀, hρ_cd n₀, ⟨t₀, ht₀⟩, fun R {ε} hε ↦ ?_⟩
  simpa [hρ_fun] using exists_riemann_sum_iteratedDeriv_sub_lt (b n₀).rOut_pos
    ((b n₀).contDiff_normed (n := (0 : ℕ∞))).continuous hσ (hρ_fun ▸ cdOfTop (hρ_cd n₀)) R hε

/-! ### Section 2: Ridge-power, polynomial, and Pinkus compact $C^k$ density -/

section Multivariate
variable {d : ℕ}

private lemma ridge_approx_transfer {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    {K : Set (EuclideanSpace ℝ (Fin d))} (w : EuclideanSpace ℝ (Fin d)) (b R ε : ℝ)
    (hR : ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R)
    (h1 : ∀ j ≤ k, ∀ t ∈ Icc (-R) R, |iteratedDeriv j f t| < ε / (max 1 ‖w‖) ^ k) :
    ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖ < ε := by
  set Cw : ℝ := (max 1 ‖w‖) ^ k
  have hCw : 0 < Cw := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)) k
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ w
  have hL : ‖L‖ ≤ ‖w‖ := (ContinuousLinearMap.opNorm_le_iff (norm_nonneg w)).mpr fun y ↦ by
    simpa [L, Real.norm_eq_abs] using abs_real_inner_le_norm w y
  intro j hj x hx
  have hcomp := L.norm_iteratedFDeriv_comp_right_le (f := fun t ↦ f (t + b))
    (hf.comp (contDiff_id.add contDiff_const)) x (by exact_mod_cast hj)
  have hnm : iteratedDeriv j (fun t ↦ f (t + b)) (L x) = iteratedDeriv j f (⟪w, x⟫_ℝ + b) := by
    simp [L, iteratedDeriv_comp_add_const]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hnm] at hcomp
  have hpow : ‖L‖ ^ j ≤ Cw := (pow_le_pow_left₀ (norm_nonneg L) hL j).trans
    ((pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 ‖w‖) j).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖w‖) hj))
  calc ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖
      ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * ‖L‖ ^ j := hcomp
    _ ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * Cw := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ < (ε / Cw) * Cw := mul_lt_mul_of_pos_right (h1 j hj _ (hR x hx)) hCw
    _ = ε := div_mul_cancel₀ ε hCw.ne'

private lemma compact_inner_add_bound {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const.inner continuous_id).add continuous_const : Continuous
      fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b).continuousOn
  exact ⟨max R 0, le_max_right _ _, fun x hx ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using (hR x hx).trans (le_max_left R 0))⟩

private lemma norm_iteratedFDeriv_sub_triangle {j : ℕ}
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hfg : ContDiffAt ℝ j (fun y ↦ f y - g y) x) (hgh : ContDiffAt ℝ j (fun y ↦ g y - h y) x)
    {ε₁ ε₂ : ℝ} (h1 : ‖iteratedFDeriv ℝ j (fun y ↦ f y - g y) x‖ < ε₁)
    (h2 : ‖iteratedFDeriv ℝ j (fun y ↦ g y - h y) x‖ < ε₂) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y - h y) x‖ < ε₁ + ε₂ := by
  rw [show (fun y ↦ f y - h y) = (fun y ↦ f y - g y) + (fun y ↦ g y - h y) from
    funext fun _ ↦ by simp only [Pi.add_apply]; ring, iteratedFDeriv_add_apply hfg hgh]
  exact (norm_add_le _ _).trans_lt (add_lt_add h1 h2)

private lemma exists_mem_hypothesisSpace_approx_span {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ)
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hS_cd : ∀ f ∈ S, ContDiff ℝ (k : ℕ∞) f)
    (hS_approx : ∀ f ∈ S, ∀ ε > 0, ∃ g ∈ hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - f y) x‖ < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Submodule.span ℝ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - f y) x‖ < ε := by
  have hmem_cd : ∀ {u}, u ∈ Submodule.span ℝ S → ContDiff ℝ (k : ℕ∞) u := fun hu ↦ by
    induction hu using Submodule.span_induction with
    | mem v hv => exact hS_cd v hv | zero => exact contDiff_const
    | add _ _ _ _ h1 h2 => exact h1.add h2 | smul _ _ _ ih => exact contDiff_const.mul ih
  have hhyp_cd : ∀ {g}, g ∈ hypothesisSpace d σ → ContDiff ℝ (k : ℕ∞) g := fun hg ↦ by
    obtain ⟨N, P, rfl⟩ := mem_hypothesisSpace_iff_exists_params.mp hg; exact contDiff_eval hσ P
  induction hf using Submodule.span_induction generalizing ε with
  | mem v hv => exact hS_approx v hv ε hε
  | zero =>
    refine ⟨0, zero_mem _, fun j _ x _ ↦ ?_⟩
    change ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) - (0 : ℝ)) x‖ < ε
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) - (0 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ sub_self 0, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]; exact hε
  | add v₁ v₂ hv₁ hv₂ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, h1⟩ := ih₁ (half_pos hε); obtain ⟨g₂, hg₂, h2⟩ := ih₂ (half_pos hε)
    refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun j hj x hx ↦ ?_⟩
    rw [show (fun y ↦ (g₁ + g₂) y - (v₁ + v₂) y) = (fun y ↦ g₁ y - v₁ y) + (fun y ↦ g₂ y - v₂ y)
        from funext fun _ ↦ by simp; ring,
      iteratedFDeriv_add_apply
        (((hhyp_cd hg₁).sub (hmem_cd hv₁)).of_le (by exact_mod_cast hj)).contDiffAt
        (((hhyp_cd hg₂).sub (hmem_cd hv₂)).of_le (by exact_mod_cast hj)).contDiffAt]
    exact (norm_add_le _ _).trans_lt (by linarith [h1 j hj x hx, h2 j hj x hx])
  | smul c v hv ih =>
    have hcden : 0 < |c| + 1 := by positivity
    obtain ⟨g, hg, h1⟩ := ih (div_pos hε hcden)
    refine ⟨c • g, Submodule.smul_mem _ c hg, fun j hj x hx ↦ ?_⟩
    rw [show (fun y ↦ (c • g) y - (c • v) y) = c • (fun y ↦ g y - v y) from
        funext fun _ ↦ by simp [smul_eq_mul]; ring,
      iteratedFDeriv_const_smul_apply
        (((hhyp_cd hg).sub (hmem_cd hv)).of_le (by exact_mod_cast hj)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
    calc |c| * ‖iteratedFDeriv ℝ j (fun y ↦ g y - v y) x‖
        ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (h1 j hj x hx).le (abs_nonneg c)
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_right (lt_add_one |c|) (div_pos hε hcden)
      _ = ε := mul_div_cancel₀ ε hcden.ne'

private lemma mvPoly_eval_linComb (v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x.ofLp (∑ i : Fin d, v i • MvPolynomial.X i) = ⟪WithLp.toLp 2 v, x⟫_ℝ := by
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_comm]

private lemma mvPoly_mem_span_ridgePowers (p : MvPolynomial (Fin d) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) ∈
      Submodule.span ℝ {f : EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ (w : EuclideanSpace ℝ (Fin d)) (m : ℕ), f = fun x ↦ ⟪w, x⟫_ℝ ^ m} := by
  let ev : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun q x ↦ MvPolynomial.eval x.ofLp q
      map_add' := fun q₁ q₂ ↦ funext fun _ ↦ map_add _ q₁ q₂
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  change ev p ∈ _; rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hdense : ∀ q : MvPolynomial (Fin d) ℝ,
      (∀ x ∈ (Set.univ : Set (Fin d → ℝ)), MvPolynomial.eval x q = 0) → q = 0 :=
    fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x (mem_univ x)
  have hmem : MvPolynomial.homogeneousComponent m p ∈ Submodule.span ℝ
      ((fun v : Fin d → ℝ ↦ (∑ i : Fin d, v i • MvPolynomial.X i) ^ m) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ hdense m]
    exact MvPolynomial.homogeneousComponent_isHomogeneous m p
  have hmap := Submodule.mem_map_of_mem (f := ev) hmem; rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap; rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
  exact ⟨WithLp.toLp 2 v, m, funext fun x ↦ by
    change MvPolynomial.eval x.ofLp ((∑ i : Fin d, v i • MvPolynomial.X i) ^ m) = _
    rw [map_pow, mvPoly_eval_linComb]⟩

private lemma contDiff_mvPoly (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ a))
  | add _ _ h1 h2 => simpa [map_add] using h1.add h2
  | mul_X _ i ih =>
    simpa [map_mul, MvPolynomial.eval_X] using ih.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- **Ridge-power synthesis for arbitrary non-polynomial `C^k` activations.** -/
theorem exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_not_poly {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hnp : ∀ p : Polynomial ℝ, ∃ t : ℝ, σ t ≠ p.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - ⟪w, y⟫_ℝ ^ m) x‖ < ε := by
  obtain ⟨ρ, hρ_cd, hρ_m, hρ_approx⟩ :=
    exists_smooth_mollification_iteratedDeriv_ne_zero hσ hnp m
  obtain ⟨N₁, P₁, hP₁⟩ := exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_iteratedDeriv_ne_zero
    hρ_cd hρ_m k hK w (half_pos hε)
  have hS_approx : ∀ g ∈ {g | ∃ (v : EuclideanSpace ℝ (Fin d)) (b : ℝ), g = ridgeAtom ρ v b},
      ∀ η > 0, ∃ u ∈ hypothesisSpace d σ,
        ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ u y - g y) x‖ < η := by
    rintro _ ⟨v, b, rfl⟩ η hη; obtain ⟨R, _, hR⟩ := compact_inner_add_bound hK v b
    obtain ⟨M, c, s, hM⟩ := hρ_approx R (div_pos hη
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)) k))
    let Q : Params d M := ⟨c, fun _ ↦ v, fun i ↦ b - s i⟩
    refine ⟨eval σ Q, eval_mem_hypothesisSpace σ Q, fun j hj x hx ↦ ?_⟩
    have hdiff_cd : ContDiff ℝ (k : ℕ∞) (fun u ↦ (∑ i : Fin M, c i * σ (u - s i)) - ρ u) :=
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (hσ.comp (contDiff_id.sub contDiff_const))).sub
        (cdOfTop hρ_cd)
    have heq : (fun y ↦ eval σ Q y - ridgeAtom ρ v b y) =
        fun y ↦ (fun u ↦ (∑ i : Fin M, c i * σ (u - s i)) - ρ u) (⟪v, y⟫_ℝ + b) :=
      funext fun y ↦ by
        simp only [eval_def, ridgeAtom_def, Q]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
    rw [heq]; exact ridge_approx_transfer hdiff_cd v b R η hR hM j hj x hx
  have hmem : eval ρ P₁ ∈ Submodule.span ℝ
      {g | ∃ (v : EuclideanSpace ℝ (Fin d)) (b : ℝ), g = ridgeAtom ρ v b} := by
    rw [← hypothesisSpace_def]; exact eval_mem_hypothesisSpace ρ P₁
  obtain ⟨u, hu, happrox⟩ := exists_mem_hypothesisSpace_approx_span hσ
    (by rintro _ ⟨v, b, rfl⟩; exact cdOfTop (contDiff_ridgeAtom hρ_cd v b))
    hS_approx hmem (half_pos hε)
  obtain ⟨N, P, rfl⟩ := mem_hypothesisSpace_iff_exists_params.mp hu
  refine ⟨N, P, fun j hj x hx ↦ ?_⟩
  simpa [add_halves] using norm_iteratedFDeriv_sub_triangle
    (((contDiff_eval hσ P).sub (cdOfTop (contDiff_eval hρ_cd P₁))).of_le
      (by exact_mod_cast hj)).contDiffAt
    ((cdOfTop (contDiff_eval hρ_cd P₁)).contDiffAt.sub
      (cdOfTop ((contDiff_const.inner ℝ contDiff_id).pow m)).contDiffAt)
    (happrox j hj x hx) (hP₁ j hj x hx)

/-- **Multivariate polynomial synthesis for arbitrary non-polynomial `C^k` activations.** -/
theorem exists_eval_iteratedFDeriv_sub_mvPoly_lt_of_not_poly {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hnp : ∀ p : Polynomial ℝ, ∃ t : ℝ, σ t ≠ p.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (p : MvPolynomial (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - MvPolynomial.eval y.ofLp p) x‖ < ε := by
  obtain ⟨g, hg, happrox⟩ := exists_mem_hypothesisSpace_approx_span hσ
    (by rintro _ ⟨w, m, rfl⟩; exact cdOfTop ((contDiff_const.inner ℝ contDiff_id).pow m))
    (by rintro _ ⟨w, m, rfl⟩ η hη
        obtain ⟨N, P, hP⟩ := exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_not_poly
          hσ hnp hK w m hη
        exact ⟨eval σ P, eval_mem_hypothesisSpace σ P, hP⟩)
    (mvPoly_mem_span_ridgePowers p) hε
  obtain ⟨N, P, rfl⟩ := mem_hypothesisSpace_iff_exists_params.mp hg; exact ⟨N, P, happrox⟩

/-- **Pinkus / Leshno–Lin–Pinkus–Schocken compact `C^k` density (open-neighborhood version).**
For any (possibly unbounded) non-polynomial activation `σ ∈ C^k(ℝ)`, compact `K ⊆ U` with `U`
open, and `ψ ∈ C^k(U)`, finite-width shallow networks with activation `σ` approximate `ψ` in
`C^k(K)` to arbitrary precision. -/
theorem exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn_of_not_poly {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hnp : ∀ p : Polynomial ℝ, ∃ t : ℝ, σ t ≠ p.eval t)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (k : ℕ∞) ψ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - ψ y) x‖ < ε := by
  obtain ⟨p, hp⟩ :=
    exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn hU hK hKU hψ (half_pos hε)
  obtain ⟨N, P, hP⟩ :=
    exists_eval_iteratedFDeriv_sub_mvPoly_lt_of_not_poly hσ hnp hK p (half_pos hε)
  refine ⟨N, P, fun j hj x hx ↦ ?_⟩
  simpa [add_halves] using norm_iteratedFDeriv_sub_triangle
    (((contDiff_eval hσ P).sub (cdOfTop (contDiff_mvPoly p))).of_le
      (by exact_mod_cast hj)).contDiffAt
    ((cdOfTop (contDiff_mvPoly p)).contDiffAt.sub
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds (hKU hx))))
    (hP j hj x hx) (hp j hj x hx)

/-- **Pinkus / Leshno–Lin–Pinkus–Schocken compact `C^k` universal approximation theorem.** -/
theorem exists_eval_iteratedFDeriv_sub_lt_of_not_poly {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hnp : ∀ p : Polynomial ℝ, ∃ t : ℝ, σ t ≠ p.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - ψ y) x‖ < ε :=
  exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn_of_not_poly hσ hnp isOpen_univ hK
    (subset_univ K) hψ.contDiffOn hε

/-- Submodule formulation: for arbitrary non-polynomial `σ ∈ C^k(ℝ)`, `hypothesisSpace d σ` is
dense in `C^k(K)`. -/
theorem exists_mem_hypothesisSpace_iteratedFDeriv_sub_lt_of_not_poly {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hnp : ∀ p : Polynomial ℝ, ∃ t : ℝ, σ t ≠ p.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - ψ y) x‖ < ε := by
  obtain ⟨N, P, hP⟩ := exists_eval_iteratedFDeriv_sub_lt_of_not_poly hσ hnp hK hψ hε
  exact ⟨eval σ P, eval_mem_hypothesisSpace σ P, hP⟩

end Multivariate

/-! ### Section 3: Polynomial non-density converse -/

/-- **Sharpness converse for non-polynomiality:** if `1 ≤ d` and `σ` agrees everywhere with a
polynomial `p : Polynomial ℝ`, then no shallow network `eval σ P` approximates
`y ↦ (y.ofLp ⟨0, hd⟩) ^ (p.natDegree + 1)` within `(p.natDegree + 1)!` in `C^{p.natDegree + 1}` on
`Metric.closedBall 0 1`. -/
theorem not_dense_eval_of_polynomial {d : ℕ} (hd : 1 ≤ d) {σ : ℝ → ℝ} {p : Polynomial ℝ}
    (hσ : ∀ t : ℝ, σ t = p.eval t) :
    ¬ ∃ (N : ℕ) (P : Params d N), ∀ j ≤ p.natDegree + 1,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - (y.ofLp ⟨0, hd⟩) ^ (p.natDegree + 1)) x‖ <
          ((p.natDegree + 1).factorial : ℝ) := by
  rintro ⟨N, P, hP⟩
  set m := p.natDegree + 1
  have hlt := hP m le_rfl 0 (mem_closedBall_self zero_le_one)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr
    fun t ↦ by simp [L, norm_smul, he₀]
  have hp_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ p.eval t) := by
    have heq : (fun t : ℝ ↦ p.eval t) =
        fun t ↦ ∑ r ∈ Finset.range m, p.coeff r * t ^ r := funext fun t ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self p.natDegree)]
    rw [heq]; exact ContDiff.sum fun r _ ↦ contDiff_const.mul (contDiff_id.pow r)
  have hnet : ContDiff ℝ ∞ (eval σ P) := by
    have hσ_cd : ContDiff ℝ ∞ σ := (funext hσ) ▸ hp_cd
    exact contDiff_eval hσ_cd P
  have hpow_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp ⟨0, hd⟩) ^ m) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hd⟩ : Fin d)).contDiff.pow m
  let g : ℝ → ℝ := fun t ↦ eval σ P (t • e₀) - ((t • e₀).ofLp ⟨0, hd⟩) ^ m
  have hnorm_g : |iteratedDeriv m g 0| ≤
      ‖iteratedFDeriv ℝ m (fun y ↦ eval σ P y - (y.ofLp ⟨0, hd⟩) ^ m) 0‖ := by
    have hcomp : g = (fun y ↦ eval σ P y - (y.ofLp ⟨0, hd⟩) ^ m) ∘ L :=
      funext fun t ↦ by simp [g, L]
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hcomp]
    have h1 := L.norm_iteratedFDeriv_comp_right_le (i := m) (hnet.sub hpow_cd) 0 (by simp)
    rw [map_zero L] at h1
    have hp : ‖L‖ ^ m ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg L) hL m
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have hg_zero : iteratedDeriv m (fun t : ℝ ↦ eval σ P (t • e₀)) 0 = 0 := by
    have hsum : (fun t : ℝ ↦ eval σ P (t • e₀)) = fun t : ℝ ↦
        ∑ i : Fin N, P.weights i * ∑ r ∈ Finset.range m,
          p.coeff r * (⟪P.dirs i, e₀⟫_ℝ * t + P.biases i) ^ r := funext fun t ↦ by
      simp only [eval_def, ridgeAtom_def, hσ, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self p.natDegree), mul_comm ⟪P.dirs i, e₀⟫_ℝ t]
    have hcd_i (i : Fin N) : ContDiffAt ℝ m
        (fun t : ℝ ↦ P.weights i * ∑ r ∈ Finset.range m,
          p.coeff r * (⟪P.dirs i, e₀⟫_ℝ * t + P.biases i) ^ r) 0 :=
      (cdOfTop (contDiff_const.mul (ContDiff.sum fun r _ ↦ contDiff_const.mul
        (((contDiff_const.mul contDiff_id).add contDiff_const).pow r)))).contDiffAt
    have hcd_r (i : Fin N) (r : ℕ) : ContDiffAt ℝ m
        (fun t : ℝ ↦ p.coeff r * (⟪P.dirs i, e₀⟫_ℝ * t + P.biases i) ^ r) 0 :=
      (cdOfTop (contDiff_const.mul
        (((contDiff_const.mul contDiff_id).add contDiff_const).pow r))).contDiffAt
    rw [hsum, iteratedDeriv_fun_sum fun i _ ↦ hcd_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum fun r _ ↦ hcd_r i r]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r hr ↦ ?_)
    have hpow_r : ContDiff ℝ (m : ℕ) (fun z : ℝ ↦ (z + P.biases i) ^ r) :=
      cdOfTop ((contDiff_id.add contDiff_const).pow r)
    rw [iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_mul hpow_r ⟪P.dirs i, e₀⟫_ℝ) 0,
      iteratedDeriv_comp_add_const (f := fun z : ℝ ↦ z ^ r)]
    dsimp only
    rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hr)]
    simp
  have hg_pow : iteratedDeriv m (fun t : ℝ ↦ ((t • e₀).ofLp ⟨0, hd⟩) ^ m) 0 =
      (m.factorial : ℝ) := by
    have heq : (fun t : ℝ ↦ ((t • e₀).ofLp ⟨0, hd⟩) ^ m) = fun t ↦ t ^ m :=
      funext fun t ↦ by simp [e₀]
    rw [heq, iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  have hg_val : iteratedDeriv m g 0 = -(m.factorial : ℝ) := by
    have hnet_cd : ContDiffAt ℝ m (fun t : ℝ ↦ eval σ P (t • e₀)) 0 :=
      (cdOfTop (hnet.comp L.contDiff)).contDiffAt
    have hpow_cd' : ContDiffAt ℝ m (fun t : ℝ ↦ ((t • e₀).ofLp ⟨0, hd⟩) ^ m) 0 :=
      (cdOfTop (hpow_cd.comp L.contDiff)).contDiffAt
    rw [show g = fun t ↦ eval σ P (t • e₀) - ((t • e₀).ofLp ⟨0, hd⟩) ^ m from rfl,
      iteratedDeriv_fun_sub hnet_cd hpow_cd', hg_zero, hg_pow, zero_sub]
  rw [hg_val, abs_neg, abs_of_nonneg (Nat.cast_nonneg m.factorial)] at hnorm_g
  linarith

end ShallowNetwork
