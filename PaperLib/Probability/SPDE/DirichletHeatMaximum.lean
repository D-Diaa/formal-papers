module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.ReactionDiffusion

import PaperLib.Probability.SPDE.RdL2Bridge
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Maximum Principle, Positivity, and Contraction of the 1D Dirichlet Heat Semigroup

Elementary standard-axiom proofs of the classical parabolic maximum principle, kernel
positivity, sub-Markov contraction, and semigroup identity for the one-dimensional Dirichlet heat
kernel `dirichletHeatKernel` and heat semigroup `rdHeatSemigroupMap` on `RDStateSpace r`.

## Main results

- `PaperLib.ProbabilityTheory.rdDirichletHeatKernel_nonneg`: pointwise nonnegativity
  $G_D(t, \xi, \eta) \ge 0$ for all $t > 0$ and $\xi, \eta \in [0, 1]$.
- `PaperLib.ProbabilityTheory.integral_rdDirichletHeatKernel_le_one`: sub-Markov integral bound
  $\int_0^1 G_D(t, \xi, \eta)\,\mathrm{d}\eta \le 1$ for all $t > 0$ and $\xi \in [0, 1]$.
- `PaperLib.ProbabilityTheory.dirichletHeatKernel_semigroup`: Chapman–Kolmogorov semigroup identity
  $\int_0^1 G_D(t_1, \xi, \zeta) G_D(t_2, \zeta, \eta)\,\mathrm{d}\zeta = G_D(t_1 + t_2, \xi, \eta)$
  for $t_1, t_2 > 0$.
- `PaperLib.ProbabilityTheory.abs_rdHeatSemigroupMap_le_norm`: uniform pointwise contraction
  $|(S_D(t) x)_i(\xi)| \le \|x_i\|_\infty$ for all $t \in \mathbb{R}$ (proved for $t > 0$ from
  kernel positivity and sub-Markovianity, and trivially for $t \le 0$ from the totalized
  definition of `rdHeatSemigroupMap`).
- `PaperLib.ProbabilityTheory.norm_rdHeatSemigroupMap_le`: operator contraction
  $\|S_D(t) x\|_{H_0} \le \|x\|_{H_0}$ on `RDStateSpace r` for all $t \in \mathbb{R}$ (with the
  same totalized convention for $t \le 0$).

## References

- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, Ch. 2 & Ch. 7, ISBN `978-0-8218-4974-3`.
- S. Cerrai, *Second Order PDE's in Finite and Infinite Dimension*, LNM 1762, Springer, 2001,
  DOI `10.1007/b80743`.
- S. Cerrai, *Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term*, Probab. Theory Related Fields 125 (2003), no. 2, 271–304, Section 2.
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Classical 1D Parabolic Minimum Principle on `[0, T] × [0, 1]` -/

private lemma second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {a f'' : ℝ}
    (hmin : IsLocalMin f a) (hd1 : ∀ᶠ x in 𝓝 a, HasDerivAt f (f' x) x)
    (hd2 : HasDerivAt f' f'' a) : 0 ≤ f'' := by
  by_contra hneg
  push Not at hneg
  have hf'0 : f' a = 0 := hmin.hasDerivAt_eq_zero hd1.self_of_nhds
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd2).eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hmin.and hd1)
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hslope)
  set ε : ℝ := min δ δ' / 2
  have hε_pos : 0 < ε := half_pos (lt_min hδ_pos hδ'_pos)
  have hε_lt_δ : ε < δ := (half_lt_self (lt_min hδ_pos hδ'_pos)).trans_le (min_le_left _ _)
  have hε_lt_δ' : ε < δ' := (half_lt_self (lt_min hδ_pos hδ'_pos)).trans_le (min_le_right _ _)
  have hcont : ContinuousOn f (Icc a (a + ε)) := fun x hx ↦ by
    have hdist : dist x a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact (sub_le_iff_le_add'.mpr hx.2).trans_lt hε_lt_δ
    exact (hδ hdist).2.continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo a (a + ε), HasDerivAt f (f' x) x := fun x hx ↦ by
    have hdist : dist x a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      exact (sub_le_iff_le_add'.mpr hx.2.le).trans_lt hε_lt_δ
    exact (hδ hdist).2
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_of_pos_right a hε_pos) hcont hdiff
  have hc_dist : dist c a < δ' := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
    exact (sub_le_iff_le_add'.mpr hc.2.le).trans_lt hε_lt_δ'
  have hc_neg : slope f' a c < 0 := hδ' hc_dist hc.1.ne'
  rw [slope_def_field, hf'0, sub_zero, div_neg_iff] at hc_neg
  have hf'c_neg : f' c < 0 := by
    rcases hc_neg with ⟨_, hca⟩ | ⟨hfc', _⟩
    · linarith [hc.1]
    · exact hfc'
  have hfa_le : f a ≤ f (a + ε) := (hδ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]; exact hε_lt_δ)).1
  have hslope_nn : 0 ≤ (f (a + ε) - f a) / ((a + ε) - a) :=
    div_nonneg (sub_nonneg.mpr hfa_le) (by linarith)
  linarith

private lemma deriv_nonpos_of_isMinOn_Icc {g : ℝ → ℝ} {t₀ g' : ℝ} (ht₀ : 0 < t₀)
    (hmin : ∀ t ∈ Icc (0 : ℝ) t₀, g t₀ ≤ g t) (hd : HasDerivAt g g' t₀) : g' ≤ 0 := by
  have hsub : Iio t₀ ⊆ ({t₀} : Set ℝ)ᶜ := fun y hy ↦ ne_of_lt hy
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).comp
    (tendsto_nhdsWithin_mono_left hsub tendsto_id)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  rw [Function.comp_apply, slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin t ⟨ht.1.le, ht.2.le⟩))
    (sub_nonpos.mpr ht.2.le)

private lemma parabolic_min_principle {T : ℝ} (hT : 0 < T) {u ut ux uxx : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T ×ˢ Icc 0 1))
    (hut : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ u s x) (ut t x) t)
    (hux : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ u t y) (ux t x) x)
    (huxx : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ ux t y) (uxx t x) x)
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) 1, ut t x = uxx t x)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u 0 x)
    (hb0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ u t 0)
    (hb1 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ u t 1) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ u t x := by
  intro t ht x hx
  suffices hε : ∀ ε > (0 : ℝ), 0 ≤ u t x + ε * t by
    by_contra hneg
    push Not at hneg
    have h1 := hε (-(u t x) / (2 * T)) (div_pos (neg_pos.mpr hneg) (by positivity))
    have hmul : -(u t x) / (2 * T) * t ≤ -(u t x) / 2 := by
      have htT : t / T ≤ 1 := (div_le_one hT).mpr ht.2
      have heq : -(u t x) / (2 * T) * t = (-(u t x) / 2) * (t / T) := by ring
      rw [heq]; exact mul_le_of_le_one_right (by linarith) htT
    linarith
  intro ε hε
  let v : ℝ × ℝ → ℝ := fun p ↦ u p.1 p.2 + ε * p.1
  have hv_cont : ContinuousOn v (Icc 0 T ×ˢ Icc 0 1) :=
    hu_cont.add (continuousOn_const.mul continuous_fst.continuousOn)
  have hK_ne : (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT.le⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨⟨t₀, x₀⟩, hmem₀, hmin₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hK_ne hv_cont
  have hle : v (t₀, x₀) ≤ v (t, x) := hmin₀ ⟨ht, hx⟩
  suffices h0 : 0 ≤ v (t₀, x₀) from h0.trans hle
  by_cases ht₀ : t₀ = 0
  · subst ht₀; simp only [v, mul_zero, add_zero]; exact hinit x₀ hmem₀.2
  by_cases hx₀0 : x₀ = 0
  · subst hx₀0; dsimp [v]; linarith [hb0 t₀ hmem₀.1, mul_nonneg hε.le hmem₀.1.1]
  by_cases hx₀1 : x₀ = 1
  · subst hx₀1; dsimp [v]; linarith [hb1 t₀ hmem₀.1, mul_nonneg hε.le hmem₀.1.1]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne hmem₀.1.1 (Ne.symm ht₀)
  have hx₀_mem : x₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hmem₀.2.1 (Ne.symm hx₀0), lt_of_le_of_ne hmem₀.2.2 hx₀1⟩
  have ht₀_mem : t₀ ∈ Ioc (0 : ℝ) T := ⟨ht₀_pos, hmem₀.1.2⟩
  have hmin_x : IsLocalMin (fun y ↦ u t₀ y) x₀ := by
    filter_upwards [Ioo_mem_nhds hx₀_mem.1 hx₀_mem.2] with y hy
    have hvy : v (t₀, x₀) ≤ v (t₀, y) := hmin₀ ⟨hmem₀.1, ⟨hy.1.le, hy.2.le⟩⟩
    dsimp [v] at hvy; linarith
  have hd1_x : ∀ᶠ y in 𝓝 x₀, HasDerivAt (fun z ↦ u t₀ z) (ux t₀ y) y := by
    filter_upwards [Ioo_mem_nhds hx₀_mem.1 hx₀_mem.2] with y hy
    exact hux t₀ ht₀_mem y hy
  have huxx_nn : 0 ≤ uxx t₀ x₀ :=
    second_deriv_nonneg_of_isLocalMin hmin_x hd1_x (huxx t₀ ht₀_mem x₀ hx₀_mem)
  have hdt_v : HasDerivAt (fun s ↦ v (s, x₀)) (ut t₀ x₀ + ε) t₀ := by
    have h1 := (hut t₀ ht₀_mem x₀ hx₀_mem).add ((hasDerivAt_id' t₀).const_mul ε)
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdt_np : ut t₀ x₀ + ε ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht₀_pos
      (fun s hs ↦ isMinOn_iff.mp hmin₀ (s, x₀) ⟨⟨hs.1, hs.2.trans hmem₀.1.2⟩, hmem₀.2⟩) hdt_v
  linarith [hpde t₀ ht₀_mem x₀ hx₀_mem]

/-! ### 2. Unified Sine-Series Regularity and Minimum Principle -/

private lemma one_le_omega (k : ℕ) : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.pi := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  nlinarith

private lemma omega_le_eigenvalue (k : ℕ) :
    ((k : ℝ) + 1) * Real.pi ≤ dirichletEigenvalue k := by
  rw [dirichletEigenvalue_apply]
  have h1 := one_le_omega k
  nlinarith

private lemma summable_exp_mul_eigenvalue {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ dirichletEigenvalue k * Real.exp (-dirichletEigenvalue k * δ)) := by
  have hpoly : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-y * δ) ≤
      (2 / δ) * Real.exp (-(δ / 2) * y) := by
    intro y hy
    have h1 : (δ / 2) * y ≤ Real.exp ((δ / 2) * y) := by
      linarith [Real.add_one_le_exp ((δ / 2) * y)]
    have h2 : y ≤ (2 / δ) * Real.exp ((δ / 2) * y) := by
      have : (δ / 2) * y ≤ (δ / 2) * ((2 / δ) * Real.exp ((δ / 2) * y)) := by
        have hmul : (δ / 2) * (2 / δ) = 1 := by field_simp
        rw [← mul_assoc, hmul, one_mul]; exact h1
      exact le_of_mul_le_mul_left this (half_pos hδ)
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-y * δ))).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hgeom : Summable (fun k : ℕ ↦ (2 / δ) * (Real.exp (-(δ / 2))) ^ k) :=
    Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith)))
  refine hgeom.of_nonneg_of_le (fun k ↦ mul_nonneg (dirichletEigenvalue_pos k).le
    (Real.exp_nonneg _)) fun k ↦ ?_
  refine (hpoly _ (dirichletEigenvalue_pos k).le).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hk : (k : ℝ) ≤ dirichletEigenvalue k := by
    have h1 := omega_le_eigenvalue k
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  nlinarith

private noncomputable def sineSeriesHeat (c : ℕ → ℝ) (t x : ℝ) : ℝ :=
  ∑' k : ℕ, c k * Real.exp (-dirichletEigenvalue k * t) *
    (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))

private lemma sineSeriesHeat_term_bd (c : ℕ → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖c k * Real.exp (-dirichletEigenvalue k * t) *
      (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))‖ ≤ |c k| * Real.sqrt 2 := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hexp : Real.exp (-dirichletEigenvalue k * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (dirichletEigenvalue_pos k).le) ht)
  calc |c k| * Real.exp (-dirichletEigenvalue k * t) *
        (Real.sqrt 2 * |Real.sin (((k : ℝ) + 1) * Real.pi * x)|)
      ≤ |c k| * 1 * (Real.sqrt 2 * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2))
          (by positivity) (by positivity)
    _ = |c k| * Real.sqrt 2 := by ring

private lemma hasDerivAt_sineSeriesHeat_time {c : ℕ → ℝ} (hc : Summable fun k ↦ |c k|)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ sineSeriesHeat c s x)
      (∑' k : ℕ, (-dirichletEigenvalue k) * c k * Real.exp (-dirichletEigenvalue k * t) *
        (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))) t := by
  set B : ℝ := ∑' k, |c k|
  have hB (k : ℕ) : |c k| ≤ B := hc.le_tsum k fun _ _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ abs_nonneg _
  have hδ : 0 < t / 2 := half_pos ht
  have ht_mem : t ∈ Ioi (t / 2) := half_lt_self ht
  let f : ℕ → ℝ → ℝ := fun k s ↦ c k * Real.exp (-dirichletEigenvalue k * s) *
    (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))
  let f' : ℕ → ℝ → ℝ := fun k s ↦ (-dirichletEigenvalue k) * c k *
    Real.exp (-dirichletEigenvalue k * s) *
      (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))
  have hsum_t : Summable (fun k ↦ f k t) :=
    Summable.of_norm ((hc.mul_right (Real.sqrt 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ sineSeriesHeat_term_bd c k ht.le x)
  exact hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (t := Ioi (t / 2))
    (u := fun k ↦ B * Real.sqrt 2 * (dirichletEigenvalue k *
      Real.exp (-dirichletEigenvalue k * (t / 2))))
    ((summable_exp_mul_eigenvalue hδ).mul_left (B * Real.sqrt 2))
    isOpen_Ioi isPreconnected_Ioi (fun k s _ ↦ by
      have h1 := ((((hasDerivAt_id' s).const_mul (-dirichletEigenvalue k)).exp).const_mul
        (c k)).mul_const (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))
      exact h1.congr_deriv (by dsimp [f']; ring))
    (fun k s hs ↦ by
      dsimp [f']
      rw [abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (dirichletEigenvalue_pos k), abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hev_nn : 0 ≤ dirichletEigenvalue k := (dirichletEigenvalue_pos k).le
      have hexp : Real.exp (-dirichletEigenvalue k * s) ≤
          Real.exp (-dirichletEigenvalue k * (t / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [dirichletEigenvalue_pos k, hs.out])
      have h1 : dirichletEigenvalue k * |c k| * Real.exp (-dirichletEigenvalue k * s) *
          (Real.sqrt 2 * |Real.sin (((k : ℝ) + 1) * Real.pi * x)|) ≤
          dirichletEigenvalue k * B * Real.exp (-dirichletEigenvalue k * (t / 2)) *
            (Real.sqrt 2 * 1) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hB k) hev_nn)
          hexp (Real.exp_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2))
          (by positivity) (by positivity)
      linarith)
    ht_mem hsum_t ht_mem

private lemma hasDerivAt_sineSeriesHeat_space {c : ℕ → ℝ} (hc : Summable fun k ↦ |c k|)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ sineSeriesHeat c t y)
      (∑' k : ℕ, c k * Real.exp (-dirichletEigenvalue k * t) *
        (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * x))) x := by
  set B : ℝ := ∑' k, |c k|
  have hB (k : ℕ) : |c k| ≤ B := hc.le_tsum k fun _ _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ abs_nonneg _
  let f : ℕ → ℝ → ℝ := fun k y ↦ c k * Real.exp (-dirichletEigenvalue k * t) *
    (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * y))
  let f' : ℕ → ℝ → ℝ := fun k y ↦ c k * Real.exp (-dirichletEigenvalue k * t) *
    (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * y))
  have hsum_x : Summable (fun k ↦ f k x) :=
    Summable.of_norm ((hc.mul_right (Real.sqrt 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ sineSeriesHeat_term_bd c k ht.le x)
  exact hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (t := Ioo (0 : ℝ) 1)
    (u := fun k ↦ B * Real.sqrt 2 * (dirichletEigenvalue k *
      Real.exp (-dirichletEigenvalue k * t)))
    ((summable_exp_mul_eigenvalue ht).mul_left (B * Real.sqrt 2))
    isOpen_Ioo isPreconnected_Ioo (fun k y _ ↦ by
      have h1 := ((((hasDerivAt_id' y).const_mul (((k : ℝ) + 1) * Real.pi)).sin).const_mul
        (Real.sqrt 2)).const_mul (c k * Real.exp (-dirichletEigenvalue k * t))
      exact h1.congr_deriv (by dsimp [f']; ring))
    (fun k y _ ↦ by
      dsimp [f']
      have hev_nn : 0 ≤ dirichletEigenvalue k := (dirichletEigenvalue_pos k).le
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg 2),
        abs_of_pos (by positivity : 0 < ((k : ℝ) + 1) * Real.pi)]
      have h1 : |c k| * Real.exp (-dirichletEigenvalue k * t) *
          (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
            |Real.cos (((k : ℝ) + 1) * Real.pi * y)|) ≤
          B * Real.exp (-dirichletEigenvalue k * t) *
            (Real.sqrt 2 * dirichletEigenvalue k * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hB k) (Real.exp_nonneg _))
          (mul_le_mul (mul_le_mul_of_nonneg_left (omega_le_eigenvalue k) (Real.sqrt_nonneg 2))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      linarith)
    hx hsum_x hx

private lemma hasDerivAt_sineSeriesHeat_space2 {c : ℕ → ℝ} (hc : Summable fun k ↦ |c k|)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun y ↦ ∑' k : ℕ, c k * Real.exp (-dirichletEigenvalue k * t) *
        (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * y)))
      (∑' k : ℕ, (-dirichletEigenvalue k) * c k * Real.exp (-dirichletEigenvalue k * t) *
        (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * x))) x := by
  set B : ℝ := ∑' k, |c k|
  have hB (k : ℕ) : |c k| ≤ B := hc.le_tsum k fun _ _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ abs_nonneg _
  let f : ℕ → ℝ → ℝ := fun k y ↦ c k * Real.exp (-dirichletEigenvalue k * t) *
    (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * y))
  let f' : ℕ → ℝ → ℝ := fun k y ↦ (-dirichletEigenvalue k) * c k *
    Real.exp (-dirichletEigenvalue k * t) *
      (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * y))
  have hsum_x : Summable (fun k ↦ f k x) :=
    Summable.of_norm (((summable_exp_mul_eigenvalue ht).mul_left
      (B * Real.sqrt 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        dsimp [f]
        have hev_nn : 0 ≤ dirichletEigenvalue k := (dirichletEigenvalue_pos k).le
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg 2),
          abs_of_pos (by positivity : 0 < ((k : ℝ) + 1) * Real.pi)]
        have h1 : |c k| * Real.exp (-dirichletEigenvalue k * t) *
            (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
              |Real.cos (((k : ℝ) + 1) * Real.pi * x)|) ≤
            B * Real.exp (-dirichletEigenvalue k * t) *
              (Real.sqrt 2 * dirichletEigenvalue k * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hB k) (Real.exp_nonneg _))
            (mul_le_mul (mul_le_mul_of_nonneg_left (omega_le_eigenvalue k) (Real.sqrt_nonneg 2))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
            (by positivity) (by positivity)
        linarith)
  exact hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (t := Ioo (0 : ℝ) 1)
    (u := fun k ↦ B * Real.sqrt 2 * (dirichletEigenvalue k *
      Real.exp (-dirichletEigenvalue k * t)))
    ((summable_exp_mul_eigenvalue ht).mul_left (B * Real.sqrt 2))
    isOpen_Ioo isPreconnected_Ioo (fun k y _ ↦ by
      have h1 := ((((hasDerivAt_id' y).const_mul (((k : ℝ) + 1) * Real.pi)).cos).const_mul
        (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi))).const_mul
        (c k * Real.exp (-dirichletEigenvalue k * t))
      exact h1.congr_deriv (by dsimp [f']; rw [dirichletEigenvalue_apply]; ring))
    (fun k y _ ↦ by
      dsimp [f']
      have hev_nn : 0 ≤ dirichletEigenvalue k := (dirichletEigenvalue_pos k).le
      rw [abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (dirichletEigenvalue_pos k), abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
      have h1 : dirichletEigenvalue k * |c k| * Real.exp (-dirichletEigenvalue k * t) *
          (Real.sqrt 2 * |Real.sin (((k : ℝ) + 1) * Real.pi * y)|) ≤
          dirichletEigenvalue k * B * Real.exp (-dirichletEigenvalue k * t) *
            (Real.sqrt 2 * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB k) hev_nn)
          (Real.exp_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2))
          (by positivity) (by positivity)
      linarith)
    hx hsum_x hx

private lemma parabolic_min_principle_affine_sineSeries (a : ℝ) (ha : 0 ≤ a)
    {c : ℕ → ℝ} (hc : Summable fun k ↦ |c k|) {T : ℝ} (hT : 0 < T)
    (hinit : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a + sineSeriesHeat c 0 x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a + sineSeriesHeat c t x := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ a + sineSeriesHeat c p.1 p.2)
      (Icc 0 T ×ˢ Icc 0 1) := by
    have hsc : Continuous fun p : (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) ↦
        sineSeriesHeat c p.1.1 p.1.2 :=
      continuous_tsum (fun k ↦ by fun_prop) (hc.mul_right (Real.sqrt 2))
        fun k p ↦ sineSeriesHeat_term_bd c k p.2.1.1 p.1.2
    exact continuousOn_const.add (continuousOn_iff_continuous_domRestrict.mpr hsc)
  have hb0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ a + sineSeriesHeat c t 0 := fun t _ ↦ by
    simpa [sineSeriesHeat] using ha
  have hb1 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ a + sineSeriesHeat c t 1 := fun t _ ↦ by
    have hsin (k : ℕ) : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
      rw [show ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (k + 1)
    simpa [sineSeriesHeat, hsin] using ha
  exact parabolic_min_principle hT hcont
    (fun t ht x _ ↦ (hasDerivAt_sineSeriesHeat_time hc ht.1 x).const_add a)
    (fun t ht x hx ↦ (hasDerivAt_sineSeriesHeat_space hc ht.1 hx).const_add a)
    (fun t ht x hx ↦ hasDerivAt_sineSeriesHeat_space2 hc ht.1 hx)
    (fun _ _ _ _ ↦ rfl) hinit hb0 hb1

/-! ### 3. Fourier Sine Expansion of `C²` Functions Vanishing at `0` and `1` -/

private lemma sine_coeff_summable_of_C2 {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Icc (0 : ℝ) 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    let c : ℕ → ℝ := fun k ↦ ∫ η in Ioo (0 : ℝ) 1,
      φ η * (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * η))
    Summable (fun k ↦ |c k|) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, sineSeriesHeat c 0 x = φ x) ∧
      (∀ t > 0, ∀ ξ : unitInterval,
        sineSeriesHeat c t ξ =
          ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η) * φ η) := by
  intro c
  have hφ'_cont : ContinuousOn φ' (Icc (0 : ℝ) 1) :=
    fun x hx ↦ (h2 x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ''_cont
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hc_ibp (k : ℕ) : c k = -(1 / dirichletEigenvalue k) *
      ∫ η in (0 : ℝ)..1, φ'' η * (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * η)) := by
    set ω : ℝ := ((k : ℝ) + 1) * Real.pi
    have hω_pos : 0 < ω := by positivity
    have hsin1 : Real.sin (ω * 1) = 0 := by
      rw [mul_one, show ω = ((k + 1 : ℕ) : ℝ) * Real.pi by dsimp [ω]; push_cast; ring]
      exact Real.sin_nat_mul_pi (k + 1)
    have h01 : c k = ∫ η in (0 : ℝ)..1, φ η * (Real.sqrt 2 * Real.sin (ω * η)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [h01]
    have hv1 (x : ℝ) : HasDerivAt (fun y ↦ -(Real.sqrt 2 / ω) * Real.cos (ω * y))
        (Real.sqrt 2 * Real.sin (ω * x)) x := by
      have hd := (((hasDerivAt_id' x).const_mul ω).cos).const_mul (-(Real.sqrt 2 / ω))
      exact hd.congr_deriv (by field_simp)
    have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := φ) (v := fun y ↦ -(Real.sqrt 2 / ω) * Real.cos (ω * y))
      (u' := φ') (v' := fun y ↦ Real.sqrt 2 * Real.sin (ω * y))
      (fun x hx ↦ h1 x (huIcc ▸ hx)) (fun x _ ↦ hv1 x)
      (hφ'_cont.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        continuous_id))).intervalIntegrable 0 1)
    rw [hφ0, hφ1, zero_mul, zero_mul, sub_self, zero_sub] at hibp1
    have hrew1 : ∫ x in (0 : ℝ)..1, φ' x * (-(Real.sqrt 2 / ω) * Real.cos (ω * x)) =
        -(∫ x in (0 : ℝ)..1, φ' x * ((Real.sqrt 2 / ω) * Real.cos (ω * x))) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
    rw [hrew1, neg_neg] at hibp1
    have hv2 (x : ℝ) : HasDerivAt (fun y ↦ (Real.sqrt 2 / ω ^ 2) * Real.sin (ω * y))
        ((Real.sqrt 2 / ω) * Real.cos (ω * x)) x := by
      have hd := (((hasDerivAt_id' x).const_mul ω).sin).const_mul (Real.sqrt 2 / ω ^ 2)
      exact hd.congr_deriv (by field_simp)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := φ') (v := fun y ↦ (Real.sqrt 2 / ω ^ 2) * Real.sin (ω * y))
      (u' := φ'') (v' := fun y ↦ (Real.sqrt 2 / ω) * Real.cos (ω * y))
      (fun x hx ↦ h2 x (huIcc ▸ hx)) (fun x _ ↦ hv2 x)
      (hφ''_cont.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
        continuous_id))).intervalIntegrable 0 1)
    rw [hsin1, mul_zero, mul_zero, mul_zero, Real.sin_zero, mul_zero, mul_zero, sub_self,
      zero_sub] at hibp2
    rw [hibp1, hibp2]
    have hrew2 : ∫ x in (0 : ℝ)..1, φ'' x * (Real.sqrt 2 / ω ^ 2 * Real.sin (ω * x)) =
        (1 / dirichletEigenvalue k) *
          ∫ x in (0 : ℝ)..1, φ'' x * (Real.sqrt 2 * Real.sin (ω * x)) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x
      rw [dirichletEigenvalue_apply]; dsimp [ω]; ring
    rw [hrew2]; ring
  have hc_sum : Summable (fun k ↦ |c k|) := by
    have hbase : Summable (fun k : ℕ ↦ (max M 0 * Real.sqrt 2) * (1 / dirichletEigenvalue k)) := by
      have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
        simpa [Function.comp_def, Nat.cast_succ] using
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
            Nat.succ_injective
      have heq : (fun k : ℕ ↦ (max M 0 * Real.sqrt 2) * (1 / dirichletEigenvalue k)) =
          fun k : ℕ ↦ (max M 0 * Real.sqrt 2 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
        ext k; rw [dirichletEigenvalue_apply]; field_simp
      rw [heq]; exact hp.mul_left _
    refine hbase.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
    rw [hc_ibp k, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (dirichletEigenvalue_pos k))]
    have hint : |∫ η in (0 : ℝ)..1,
        φ'' η * (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * η))| ≤
        max M 0 * Real.sqrt 2 := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := max M 0 * Real.sqrt 2)
        (f := fun η ↦ φ'' η * (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * η)))
        (fun x hx ↦ by
          have hx' : x ∈ Icc (0 : ℝ) 1 := by
            rw [uIoc_of_le zero_le_one] at hx; exact ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
          have hM' : |φ'' x| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM x hx').trans (le_max_left _ _)
          calc |φ'' x| * (Real.sqrt 2 * |Real.sin (((k : ℝ) + 1) * Real.pi * x)|)
              ≤ max M 0 * (Real.sqrt 2 * 1) :=
                mul_le_mul hM' (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                  (Real.sqrt_nonneg 2)) (by positivity) hM_nn
            _ = max M 0 * Real.sqrt 2 := by ring)
      simpa [Real.norm_eq_abs] using hbd
    nlinarith [one_div_pos.mpr (dirichletEigenvalue_pos k)]
  refine ⟨hc_sum, ?_, ?_⟩
  · let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
    have hcont_p : Continuous p := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    have hsum_cont : Continuous (fun ξ : unitInterval ↦ sineSeriesHeat c 0 ξ) := by
      simp only [sineSeriesHeat, mul_zero, Real.exp_zero, mul_one]
      refine continuous_tsum (fun k ↦ by fun_prop) (hc_sum.mul_right (Real.sqrt 2)) fun k ξ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)) (abs_nonneg _)
    let x_sum : RDStateSpace 1 := WithLp.toLp 2 fun _ ↦ ⟨fun ξ ↦ sineSeriesHeat c 0 ξ, hsum_cont⟩
    let x_φ : RDStateSpace 1 := WithLp.toLp 2 fun _ ↦
      ⟨fun ξ ↦ φ ξ, hφ_cont.comp_continuous continuous_subtype_val fun ξ ↦ ξ.2⟩
    have hL2 : rdEmbedL2 1 x_sum = rdEmbedL2 1 x_φ := by
      have hr : (0 : ℕ) < 1 := zero_lt_one
      apply (rdDirichletBasis hr).repr.injective; ext j
      rw [(rdDirichletBasis hr).repr_apply_apply, (rdDirichletBasis hr).repr_apply_apply,
        rdDirichletBasis_apply, real_inner_comm (rdEmbedL2 1 x_sum),
        real_inner_comm (rdEmbedL2 1 x_φ), inner_rdEmbedL2_rdDirichletMode,
        inner_rdEmbedL2_rdDirichletMode]
      set k := (rdIdxEquiv hr j).2
      have h_rhs : ∫ η in Ioo (0 : ℝ) 1, x_φ.ofLp (rdIdxEquiv hr j).1 (p η) *
          dirichletSineMode k (p η) = c k := by
        refine setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
        have hpeq : (p η : ℝ) = η :=
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hη.1.le, hη.2.le⟩)
        simp [x_φ, dirichletSineMode_apply, hpeq]
      have h_lhs : ∫ η in Ioo (0 : ℝ) 1, x_sum.ofLp (rdIdxEquiv hr j).1 (p η) *
          dirichletSineMode k (p η) = c k := by
        have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
        let F : ℕ → ℝ → ℝ := fun N η ↦
          (∑ n ∈ Finset.range N, c n * dirichletSineMode n (p η)) * dirichletSineMode k (p η)
        have hF_lim := tendsto_integral_of_dominated_convergence
          (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := F)
          (fun _ ↦ (∑' n, |c n| * Real.sqrt 2) * Real.sqrt 2)
          (fun N ↦ ((Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
            ((continuous_dirichletSineMode n).comp hcont_p).measurable).mul
            ((continuous_dirichletSineMode k).comp hcont_p).measurable).aestronglyMeasurable)
          (integrable_const _)
          (fun N ↦ Eventually.of_forall fun η ↦ by
            dsimp [F]; rw [abs_mul]
            refine mul_le_mul ?_ (abs_dirichletSineMode_le k (p η)) (abs_nonneg _)
              (tsum_nonneg fun _ ↦ by positivity)
            rw [← Real.norm_eq_abs]
            refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
              ((hc_sum.mul_right (Real.sqrt 2)).sum_le_tsum (Finset.range N)
                fun _ _ ↦ by positivity))
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_dirichletSineMode_le n (p η)) (abs_nonneg _))
          (Eventually.of_forall fun η ↦ by
            have htsum : HasSum (fun n ↦ c n * dirichletSineMode n (p η))
                (x_sum.ofLp (rdIdxEquiv hr j).1 (p η)) := by
              have hs : Summable fun n ↦ c n * dirichletSineMode n (p η) :=
                Summable.of_norm ((hc_sum.mul_right (Real.sqrt 2)).of_nonneg_of_le
                  (fun _ ↦ norm_nonneg _) fun n ↦ by
                    rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_left (abs_dirichletSineMode_le n (p η))
                      (abs_nonneg _))
              simpa [x_sum, sineSeriesHeat, dirichletSineMode_apply] using hs.hasSum
            exact htsum.tendsto_sum_nat.mul_const _)
        have hF_eq (N : ℕ) (hN : k < N) : ∫ η in Ioo (0 : ℝ) 1, F N η = c k := by
          have hrew : F N = fun η ↦ ∑ n ∈ Finset.range N,
              c n * (dirichletSineMode n (p η) * dirichletSineMode k (p η)) := by
            ext η; dsimp [F]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hrew, integral_finsetSum]
          · dsimp only [p]; simp_rw [integral_const_mul, integral_dirichletSineMode_mul]
            rw [Finset.sum_eq_single k (fun _ _ hnk ↦ by simp [hnk])
              (fun hk ↦ absurd (Finset.mem_range.mpr hN) hk)]; simp
          · intro n _
            exact ((continuous_const.mul (((continuous_dirichletSineMode n).comp hcont_p).mul
              ((continuous_dirichletSineMode k).comp hcont_p))).continuousOn.integrableOn_Icc
              (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
        exact tendsto_nhds_unique hF_lim (tendsto_const_nhds.congr'
          (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ (hF_eq N (by omega)).symm⟩))
      have h_lhs' : ∫ ξ in Ioo (0 : ℝ) 1,
          ((rdEmbedL2 1 x_sum : ℝ → EuclideanSpace ℝ (Fin 1)) ξ).ofLp (rdIdxEquiv hr j).1 *
            dirichletSineMode k (p ξ) = c k := by
        rw [← h_lhs]; refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
          (rdEmbedL2_ae_eq 1 x_sum)] with ξ hξ
        rw [hξ]
      have h_rhs' : ∫ ξ in Ioo (0 : ℝ) 1,
          ((rdEmbedL2 1 x_φ : ℝ → EuclideanSpace ℝ (Fin 1)) ξ).ofLp (rdIdxEquiv hr j).1 *
            dirichletSineMode k (p ξ) = c k := by
        rw [← h_rhs]; refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
          (rdEmbedL2_ae_eq 1 x_φ)] with ξ hξ
        rw [hξ]
      exact h_lhs'.trans h_rhs'.symm
    have hst : x_sum = x_φ := injective_rdEmbedL2 hL2
    intro x hx
    exact congr_arg (fun u : RDStateSpace 1 ↦ u.ofLp 0 ⟨x, hx⟩) hst
  · intro t ht ξ
    let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
    have hcont_p : Continuous p := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
    have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
    have hm_sum : Summable (fun k : ℕ ↦ 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k) :=
      Summable.mul_left 2 (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith [mul_pos (sq_pos_of_pos Real.pi_pos) ht])))
    let F : ℕ → ℝ → ℝ := fun N η ↦
      (∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * t) *
        dirichletSineMode k ξ * dirichletSineMode k (p η)) * φ η
    have hF_lim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := F)
      (fun _ ↦ (∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k) * max M₀ 0)
      (fun N ↦ (((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        ((continuous_dirichletSineMode k).comp hcont_p).measurable).aestronglyMeasurable).mul
        ((hφ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)))
      (integrable_const _)
      (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun η hη ↦ by
        dsimp [F]; rw [abs_mul]
        have hφ_bd : |φ η| ≤ max M₀ 0 :=
          (Real.norm_eq_abs _ ▸ hM₀ η ⟨hη.1.le, hη.2.le⟩).trans (le_max_left _ _)
        refine mul_le_mul ?_ hφ_bd (abs_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
        rw [← Real.norm_eq_abs]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
          (hm_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hmode : |dirichletSineMode k ξ| * |dirichletSineMode k (p η)| ≤ 2 :=
          (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k (p η))
            (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
        have hexp : Real.exp (-dirichletEigenvalue k * t) ≤
            (Real.exp (-(Real.pi ^ 2 * t))) ^ k := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
          have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg Real.pi) ht.le)]
        linarith [mul_le_mul hexp hmode (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)])
      (Eventually.of_forall fun η ↦
        ((tendstoUniformly_dirichletHeatKernel_of_pos ht).tendsto_at (ξ, p η)).mul_const _)
    have hF_eq (N : ℕ) : ∫ η in Ioo (0 : ℝ) 1, F N η =
        ∑ k ∈ Finset.range N, c k * Real.exp (-dirichletEigenvalue k * t) *
          (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ)) := by
      have hrew : F N = fun η ↦ ∑ k ∈ Finset.range N,
          (Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ) *
            (φ η * dirichletSineMode k (p η)) := by
        ext η; dsimp [F]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul]
        have hc_eq : ∫ η in Ioo (0 : ℝ) 1, φ η * dirichletSineMode k (p η) = c k :=
          setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ by
            dsimp only [p]
            rw [dirichletSineMode_apply, Set.projIcc_of_mem zero_le_one ⟨hη.1.le, hη.2.le⟩]
        rw [hc_eq, dirichletSineMode_apply]; ring
      · intro k _
        refine Integrable.mono' (integrable_const (Real.exp (-dirichletEigenvalue k * t) *
          Real.sqrt 2 * (max M₀ 0 * Real.sqrt 2)))
          (aestronglyMeasurable_const.mul ((hφ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo |>.mul
            ((continuous_dirichletSineMode k).comp hcont_p).aestronglyMeasurable))
          (ae_restrict_of_forall_mem measurableSet_Ioo fun η hη ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hφ_bd : |φ η| ≤ max M₀ 0 :=
          (Real.norm_eq_abs _ ▸ hM₀ η ⟨hη.1.le, hη.2.le⟩).trans (le_max_left _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_dirichletSineMode_le k ξ)
          (Real.exp_nonneg _)) (mul_le_mul hφ_bd (abs_dirichletSineMode_le k (p η))
            (abs_nonneg _) hM₀_nn) (by positivity) (by positivity)
    have hsum_t : Summable fun k : ℕ ↦ c k * Real.exp (-dirichletEigenvalue k * t) *
        (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ)) :=
      Summable.of_norm ((hc_sum.mul_right (Real.sqrt 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg 2)]
          have hexp : Real.exp (-dirichletEigenvalue k * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [dirichletEigenvalue_pos k, ht])
          calc |c k| * Real.exp (-dirichletEigenvalue k * t) *
                (Real.sqrt 2 * |Real.sin (((k : ℝ) + 1) * Real.pi * ξ)|)
              ≤ |c k| * 1 * (Real.sqrt 2 * 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2))
                  (by positivity) (by positivity)
            _ = |c k| * Real.sqrt 2 := by ring)
    exact tendsto_nhds_unique hsum_t.hasSum.tendsto_sum_nat
      (hF_lim.congr fun N ↦ hF_eq N)

/-! ### 4. Positivity, Sub-Markov Contraction, and Semigroup Identity -/

/-- **Pointwise nonnegativity of the 1D Dirichlet heat kernel** (proved under standard Lean
axioms): `0 ≤ dirichletHeatKernel t ξ η` for all `t > 0` and `ξ, η ∈ [0, 1]`. -/
theorem rdDirichletHeatKernel_nonneg {t : ℝ} (ht : 0 < t) (ξ η : unitInterval) :
    0 ≤ dirichletHeatKernel t ξ η := by
  by_contra hneg
  push Not at hneg
  have hcont_η : Continuous fun y : unitInterval ↦ dirichletHeatKernel t ξ y :=
    (continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk continuous_id)
  have hopen : IsOpen {y : unitInterval | dirichletHeatKernel t ξ y < 0} :=
    isOpen_lt hcont_η continuous_const
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hopen η hneg
  set a : ℝ := max ((η : ℝ) - ε / 2) 0
  set b : ℝ := min ((η : ℝ) + ε / 2) 1
  have hab : a < b := by
    have hη0 : (0 : ℝ) ≤ η := η.2.1
    have hη1 : (η : ℝ) ≤ 1 := η.2.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by norm_num⟩⟩
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb1 : b ≤ 1 := min_le_right _ _
  set a' : ℝ := a + (b - a) / 4
  set b' : ℝ := b - (b - a) / 4
  have ha'0 : 0 < a' := by dsimp only [a']; linarith
  have hb'1 : b' < 1 := by dsimp only [b']; linarith
  have ha'b' : a' < b' := by dsimp only [a', b']; linarith
  have hK_neg : ∀ y : ℝ, y ∈ Icc a' b' →
      dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one y) < 0 := by
    intro y hy
    have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdist : dist (Set.projIcc (0 : ℝ) 1 zero_le_one y) η < ε := by
      change |((Set.projIcc (0 : ℝ) 1 zero_le_one y : unitInterval) : ℝ) - (η : ℝ)| < ε
      rw [Set.projIcc_of_mem zero_le_one hy01, Subtype.coe_mk, abs_lt]
      have ha_ge : (η : ℝ) - ε / 2 ≤ a := le_max_left _ _
      have hb_le : b ≤ (η : ℝ) + ε / 2 := min_le_left _ _
      have ha_lt : a < a' := by dsimp only [a']; linarith
      have hb_gt : b' < b := by dsimp only [b']; linarith
      constructor <;> linarith [hy.1, hy.2]
    exact hε hdist
  -- Explicit `C²` bump `φ(y) = ((y - a') * (b' - y)) ^ 3` on `[a', b']` and `0` outside.
  let q : ℝ → ℝ := fun y ↦ (y - a') * (b' - y)
  let q' : ℝ → ℝ := fun y ↦ (b' - y) - (y - a')
  let φ : ℝ → ℝ := fun y ↦ if y ∈ Icc a' b' then q y ^ 3 else 0
  let φ' : ℝ → ℝ := fun y ↦ if y ∈ Icc a' b' then 3 * q y ^ 2 * q' y else 0
  let φ'' : ℝ → ℝ := fun y ↦ if y ∈ Icc a' b' then 6 * q y * q' y ^ 2 - 6 * q y ^ 2 else 0
  have hq_deriv (y : ℝ) : HasDerivAt q (q' y) y := by
    have h1 := ((hasDerivAt_id' y).sub_const a').mul
      ((hasDerivAt_const y b').sub (hasDerivAt_id' y))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp [q']; ring)
  have hq'_deriv (y : ℝ) : HasDerivAt q' (-2) y := by
    have h1 := ((hasDerivAt_const y b').sub (hasDerivAt_id' y)).sub
      ((hasDerivAt_id' y).sub_const a')
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hφ_d1 (y : ℝ) : HasDerivAt φ (φ' y) y := by
    by_cases hy_in : y ∈ Ioo a' b'
    · have hev : φ =ᶠ[𝓝 y] fun z ↦ q z ^ 3 := by
        filter_upwards [Ioo_mem_nhds hy_in.1 hy_in.2] with z hz
        simp [φ, hz.1.le, hz.2.le]
      have hd := ((hq_deriv y).pow 3).congr_of_eventuallyEq hev
      have hval : φ' y = 3 * q y ^ 2 * q' y := by simp [φ', hy_in.1.le, hy_in.2.le]
      rw [hval]; exact hd.congr_deriv (by ring)
    · by_cases hy_out : y < a' ∨ b' < y
      · have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          rcases hy_out with hlt | hgt
          · filter_upwards [Iio_mem_nhds hlt] with z hz
            exact ite_eq_right fun h ↦ not_le.mpr hz h.1
          · filter_upwards [Ioi_mem_nhds hgt] with z hz
            exact ite_eq_right fun h ↦ not_le.mpr hz h.2
        have hval : φ' y = 0 := by
          rcases hy_out with hlt | hgt
          · exact ite_eq_right fun h ↦ not_le.mpr hlt h.1
          · exact ite_eq_right fun h ↦ not_le.mpr hgt h.2
        rw [hval]; exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
      · have hy_end : y = a' ∨ y = b' := by
          push Not at hy_out
          rcases eq_or_lt_of_le hy_out.1 with rfl | hgt
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hy_out.2 with rfl | hlt
            · exact Or.inr rfl
            · exact absurd ⟨hgt, hlt⟩ hy_in
        have hqy : q y = 0 := by rcases hy_end with rfl | rfl <;> simp [q]
        have hφy : φ y = 0 := by simp [φ, hqy]
        have hφ'y : φ' y = 0 := by simp [φ', hqy]
        rw [hφ'y, hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Tendsto (fun s : ℝ ↦ s⁻¹ • (q (y + s) ^ 3 - 0)) (𝓝[≠] 0) (𝓝 0) := by
          simpa [hqy] using hasDerivAt_iff_tendsto_slope_zero.mp ((hq_deriv y).pow 3)
        refine squeeze_zero_norm' ?_ (by simpa using hlim.norm)
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [hφy, sub_zero, smul_eq_mul, Real.norm_eq_abs]; dsimp [φ]
        split_ifs
        · simp [abs_mul, abs_pow]
        · simp only [mul_zero, abs_zero]; positivity
  have hφ_d2 (y : ℝ) : HasDerivAt φ' (φ'' y) y := by
    by_cases hy_in : y ∈ Ioo a' b'
    · have hev : φ' =ᶠ[𝓝 y] fun z ↦ 3 * q z ^ 2 * q' z := by
        filter_upwards [Ioo_mem_nhds hy_in.1 hy_in.2] with z hz
        simp [φ', hz.1.le, hz.2.le]
      have hd := ((((hq_deriv y).pow 2).const_mul 3).mul (hq'_deriv y)).congr_of_eventuallyEq hev
      have hval : φ'' y = 6 * q y * q' y ^ 2 - 6 * q y ^ 2 := by
        simp [φ'', hy_in.1.le, hy_in.2.le]
      rw [hval]; exact hd.congr_deriv (by rw [Pi.pow_apply]; ring)
    · by_cases hy_out : y < a' ∨ b' < y
      · have hev : φ' =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          rcases hy_out with hlt | hgt
          · filter_upwards [Iio_mem_nhds hlt] with z hz
            exact ite_eq_right fun h ↦ not_le.mpr hz h.1
          · filter_upwards [Ioi_mem_nhds hgt] with z hz
            exact ite_eq_right fun h ↦ not_le.mpr hz h.2
        have hval : φ'' y = 0 := by
          rcases hy_out with hlt | hgt
          · exact ite_eq_right fun h ↦ not_le.mpr hlt h.1
          · exact ite_eq_right fun h ↦ not_le.mpr hgt h.2
        rw [hval]; exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
      · have hy_end : y = a' ∨ y = b' := by
          push Not at hy_out
          rcases eq_or_lt_of_le hy_out.1 with rfl | hgt
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hy_out.2 with rfl | hlt
            · exact Or.inr rfl
            · exact absurd ⟨hgt, hlt⟩ hy_in
        have hqy : q y = 0 := by rcases hy_end with rfl | rfl <;> simp [q]
        have hφ'y : φ' y = 0 := by simp [φ', hqy]
        have hφ''y : φ'' y = 0 := by simp [φ'', hqy]
        rw [hφ''y, hasDerivAt_iff_tendsto_slope_zero]
        have hlim : Tendsto (fun s : ℝ ↦ s⁻¹ • (3 * q (y + s) ^ 2 * q' (y + s) - 0))
            (𝓝[≠] 0) (𝓝 0) := by
          simpa [hqy] using hasDerivAt_iff_tendsto_slope_zero.mp
            ((((hq_deriv y).pow 2).const_mul 3).mul (hq'_deriv y))
        refine squeeze_zero_norm' ?_ (by simpa using hlim.norm)
        filter_upwards [self_mem_nhdsWithin] with s _
        rw [hφ'y, sub_zero, smul_eq_mul, Real.norm_eq_abs]; dsimp [φ']
        split_ifs
        · simp [abs_mul, abs_pow]
        · simp only [mul_zero, abs_zero]; positivity
  have hφ''_cont : Continuous φ'' := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy_in : y ∈ Ioo a' b'
    · have hev : φ'' =ᶠ[𝓝 y] fun z ↦ 6 * q z * q' z ^ 2 - 6 * q z ^ 2 := by
        filter_upwards [Ioo_mem_nhds hy_in.1 hy_in.2] with z hz
        simp [φ'', hz.1.le, hz.2.le]
      exact ContinuousAt.congr (by fun_prop) hev.symm
    · by_cases hy_out : y < a' ∨ b' < y
      · have hev : φ'' =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          rcases hy_out with hlt | hgt
          · filter_upwards [Iio_mem_nhds hlt] with z hz
            exact ite_eq_right fun h ↦ not_le.mpr hz h.1
          · filter_upwards [Ioi_mem_nhds hgt] with z hz
            exact ite_eq_right fun h ↦ not_le.mpr hz h.2
        exact continuousAt_const.congr hev.symm
      · have hy_end : y = a' ∨ y = b' := by
          push Not at hy_out
          rcases eq_or_lt_of_le hy_out.1 with rfl | hgt
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hy_out.2 with rfl | hlt
            · exact Or.inr rfl
            · exact absurd ⟨hgt, hlt⟩ hy_in
        have hqy : q y = 0 := by rcases hy_end with rfl | rfl <;> simp [q]
        have hφ''y : φ'' y = 0 := by simp [φ'', hqy]
        rw [ContinuousAt, hφ''y]
        have hlim : Tendsto (fun z ↦ 6 * q z * q' z ^ 2 - 6 * q z ^ 2) (𝓝 y) (𝓝 0) := by
          have hc : Continuous (fun z ↦ 6 * q z * q' z ^ 2 - 6 * q z ^ 2) := by fun_prop
          simpa [hqy] using (hc.continuousAt (x := y)).tendsto
        refine squeeze_zero_norm' (Filter.Eventually.of_forall fun z ↦ ?_)
          (by simpa using hlim.norm)
        rw [Real.norm_eq_abs]; dsimp [φ'']; split_ifs <;> simp
  have hφ0 : φ 0 = 0 := ite_eq_right fun h ↦ not_le.mpr ha'0 h.1
  have hφ1 : φ 1 = 0 := ite_eq_right fun h ↦ not_le.mpr hb'1 h.2
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ by
    dsimp [φ]; split_ifs with hx
    · exact pow_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) 3
    · exact le_rfl
  obtain ⟨hc_sum, hinit_eq, hheat_eq⟩ :=
    sine_coeff_summable_of_C2 (fun x _ ↦ hφ_d1 x) (fun x _ ↦ hφ_d2 x) hφ''_cont.continuousOn hφ0 hφ1
  have hge0 : 0 ≤ ∫ y in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one y) * φ y := by
    rw [← hheat_eq t ht ξ]
    have hres := parabolic_min_principle_affine_sineSeries 0 le_rfl hc_sum ht
      (fun x hx ↦ by rw [zero_add, hinit_eq x hx]; exact hφ_nn x) t ⟨ht.le, le_rfl⟩ ξ ξ.2
    linarith
  let f : ℝ → ℝ := fun y ↦ -(dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one y) * φ y)
  have hf_cont : Continuous f := by
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y ↦ (hφ_d1 y).continuousAt
    exact (((continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))).mul hφ_cont).neg
  have hf_nn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f y := fun y _ ↦ by
    dsimp [f, φ]; split_ifs with hy
    · have h1 := hK_neg y hy
      have h2 : 0 ≤ q y ^ 3 :=
        pow_nonneg (mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)) 3
      linarith [mul_nonpos_of_nonpos_of_nonneg h1.le h2]
    · simp
  have hmid_mem : (a' + b') / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < f ((a' + b') / 2) := by
    have hmem : (a' + b') / 2 ∈ Icc a' b' := ⟨by linarith, by linarith⟩
    have hK := hK_neg ((a' + b') / 2) hmem
    have hq_pos : 0 < q ((a' + b') / 2) ^ 3 := by
      dsimp [q]; exact pow_pos (mul_pos (by linarith) (by linarith)) 3
    dsimp [f, φ]; simp only [hmem, ↓reduceIte]; nlinarith
  have hpos : 0 < ∫ y in Ioo (0 : ℝ) 1, f y :=
    (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)
      ((hf_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
        Ioo_subset_Icc_self)).mpr <| by
      obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp
        (isOpen_Ioo.inter (isOpen_lt continuous_const hf_cont)) ((a' + b') / 2)
        ⟨hmid_mem, hmid_pos⟩
      have hsub : Ioo ((a' + b') / 2 - r) ((a' + b') / 2 + r) ⊆
          Function.support f ∩ Ioo (0 : ℝ) 1 := fun y hy ↦ by
        have hdist : dist y ((a' + b') / 2) < r := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
        exact ⟨(hr hdist).2.ne', (hr hdist).1⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
        (measure_mono hsub)
  have hneg_int : ∫ y in Ioo (0 : ℝ) 1, f y =
      -(∫ y in Ioo (0 : ℝ) 1, dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one y) * φ y) :=
    integral_neg _
  linarith

/-- **Sub-Markov integral contraction of the 1D Dirichlet heat kernel** (proved under standard Lean
axioms): `∫ η in Ioo 0 1, dirichletHeatKernel t ξ (projIcc η) ≤ 1` for `t > 0`. -/
theorem integral_rdDirichletHeatKernel_le_one {t : ℝ} (ht : 0 < t) (ξ : unitInterval) :
    (∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η)) ≤ 1 := by
  -- Smooth polynomials `φ_n(x) = 1 - (1 - 4 x (1 - x)) ^ (n + 1)` vanish at `0, 1`, satisfy
  -- `0 ≤ φ_n ≤ 1` on `[0, 1]`, and converge pointwise to `1` on `(0, 1)`.
  let g : ℝ → ℝ := fun x ↦ 1 - 4 * x * (1 - x)
  let g' : ℝ → ℝ := fun x ↦ 8 * x - 4
  have hg_d1 (x : ℝ) : HasDerivAt g (g' x) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub
      (((hasDerivAt_id' x).const_mul 4).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp [g']; ring)
  have hg'_d1 (x : ℝ) : HasDerivAt g' 8 x := by
    have h1 := ((hasDerivAt_id' x).const_mul 8).sub_const 4
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hg_bounds (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ g x ∧ g x ≤ 1 := by
    dsimp [g]; constructor <;> nlinarith [sq_nonneg (2 * x - 1), hx.1, hx.2]
  let φ : ℕ → ℝ → ℝ := fun n x ↦ 1 - g x ^ (n + 1)
  have hφ_le_one (n : ℕ) :
      (∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η) * φ n η) ≤ 1 := by
    let φ' : ℝ → ℝ := fun x ↦ -(((n + 1 : ℕ) : ℝ) * g x ^ n * g' x)
    let φ'' : ℝ → ℝ := fun x ↦ -(((n + 1 : ℕ) : ℝ) *
      (((n : ℝ) * g x ^ (n - 1) * g' x) * g' x + g x ^ n * 8))
    have h1 (x : ℝ) : HasDerivAt (φ n) (φ' x) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).sub ((hg_d1 x).pow (n + 1))
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by dsimp [φ']; ring)
    have h2 (x : ℝ) : HasDerivAt φ' (φ'' x) x := by
      have hpow : HasDerivAt (fun y ↦ g y ^ n) ((n : ℝ) * g x ^ (n - 1) * g' x) x :=
        (hg_d1 x).pow n
      have hd := ((hpow.mul (hg'_d1 x)).const_mul ((n + 1 : ℕ) : ℝ)).neg
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [φ']; ring)
    have hφ''_cont : Continuous φ'' := by dsimp [φ'', g, g']; fun_prop
    have hφ0 : φ n 0 = 0 := by simp [φ, g]
    have hφ1 : φ n 1 = 0 := by simp [φ, g]
    obtain ⟨hc_sum, hinit_eq, hheat_eq⟩ :=
      sine_coeff_summable_of_C2 (fun x _ ↦ h1 x) (fun x _ ↦ h2 x) hφ''_cont.continuousOn hφ0 hφ1
    set c : ℕ → ℝ := fun k ↦ ∫ η in Ioo (0 : ℝ) 1,
      φ n η * (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * η))
    have hc_neg : Summable (fun k ↦ |-(c k)|) := by simpa only [abs_neg] using hc_sum
    have hneg_heat (s x : ℝ) : sineSeriesHeat (fun k ↦ -c k) s x = -sineSeriesHeat c s x := by
      simp only [sineSeriesHeat, neg_mul, tsum_neg]
    have hres := parabolic_min_principle_affine_sineSeries 1 zero_le_one hc_neg ht
      (fun x hx ↦ by
        rw [hneg_heat, hinit_eq x hx]
        have hgnn : 0 ≤ g x ^ (n + 1) := pow_nonneg (hg_bounds x hx).1 (n + 1)
        dsimp [φ]; linarith) t ⟨ht.le, le_rfl⟩ ξ ξ.2
    rw [hneg_heat, hheat_eq t ht ξ] at hres
    linarith
  have hK_cont : Continuous fun η : ℝ ↦ dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η) :=
    (continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk
      (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
  have hK_int : IntegrableOn (fun η : ℝ ↦ dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η))
      (Ioo (0 : ℝ) 1) :=
    (hK_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  have hlim : Tendsto (fun n : ℕ ↦ ∫ η in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η) * φ n η) atTop
      (𝓝 (∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun η ↦ dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η))
      (fun n ↦ (hK_cont.mul (by dsimp [φ, g]; fun_prop)).aestronglyMeasurable) hK_int
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun η hη ↦ ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun η hη ↦ ?_)
    · have hgb := hg_bounds η ⟨hη.1.le, hη.2.le⟩
      have hφ_nn : 0 ≤ φ n η := sub_nonneg.mpr (pow_le_one₀ hgb.1 hgb.2)
      have hφ_le : φ n η ≤ 1 := sub_le_self 1 (pow_nonneg hgb.1 _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rdDirichletHeatKernel_nonneg ht ξ _),
        abs_of_nonneg hφ_nn]
      exact mul_le_of_le_one_right (rdDirichletHeatKernel_nonneg ht ξ _) hφ_le
    · have hgb := hg_bounds η ⟨hη.1.le, hη.2.le⟩
      have hg_lt : g η < 1 := by
        dsimp [g]; nlinarith [mul_pos hη.1 (sub_pos.mpr hη.2)]
      have hpow_lim : Tendsto (fun n : ℕ ↦ g η ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hgb.1 hg_lt).comp (tendsto_add_atTop_nat 1)
      have hφ_lim : Tendsto (fun n : ℕ ↦ φ n η) atTop (𝓝 1) := by
        simpa [φ] using tendsto_const_nhds.sub hpow_lim
      simpa using hφ_lim.const_mul (dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η))
  exact le_of_tendsto' hlim hφ_le_one

/-- **Chapman–Kolmogorov semigroup identity for the 1D Dirichlet heat kernel** (proved under
standard Lean axioms). -/
theorem dirichletHeatKernel_semigroup {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ξ η : unitInterval) :
    (∫ ζ in Ioo (0 : ℝ) 1,
      dirichletHeatKernel t₁ ξ (Set.projIcc 0 1 zero_le_one ζ) *
        dirichletHeatKernel t₂ (Set.projIcc 0 1 zero_le_one ζ) η) =
      dirichletHeatKernel (t₁ + t₂) ξ η := by
  let p : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hcont_p : Continuous p := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hM₂ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ζ : unitInterval, |dirichletHeatKernel t₂ ζ η| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_dirichletHeatKernel_of_pos ht₂).comp
        (continuous_id.prodMk continuous_const)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun ζ ↦
      (Real.norm_eq_abs _ ▸ hM ζ trivial).trans (le_max_left _ _)⟩
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hM₂
  have hm_sum : Summable (fun k : ℕ ↦ 2 * (Real.exp (-(Real.pi ^ 2 * t₁))) ^ k) :=
    Summable.mul_left 2 (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith [mul_pos (sq_pos_of_pos Real.pi_pos) ht₁])))
  have hmode_int (k : ℕ) : (∫ ζ in Ioo (0 : ℝ) 1,
      dirichletSineMode k (p ζ) * dirichletHeatKernel t₂ (p ζ) η) =
      Real.exp (-dirichletEigenvalue k * t₂) * dirichletSineMode k η := by
    have hm₂ : Summable (fun n : ℕ ↦ 2 * (Real.exp (-(Real.pi ^ 2 * t₂))) ^ n) :=
      Summable.mul_left 2 (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith [mul_pos (sq_pos_of_pos Real.pi_pos) ht₂])))
    let G : ℕ → ℝ → ℝ := fun N ζ ↦ dirichletSineMode k (p ζ) *
      ∑ n ∈ Finset.range N, Real.exp (-dirichletEigenvalue n * t₂) *
        dirichletSineMode n (p ζ) * dirichletSineMode n η
    have hG_lim := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := G)
      (fun _ ↦ Real.sqrt 2 * ∑' n : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t₂))) ^ n)
      (fun N ↦ (((continuous_dirichletSineMode k).comp hcont_p).measurable.mul
        (Finset.measurable_sum _ fun n _ ↦ (measurable_const.mul
          ((continuous_dirichletSineMode n).comp hcont_p).measurable).mul
          measurable_const)).aestronglyMeasurable)
      (integrable_const _)
      (fun N ↦ Eventually.of_forall fun ζ ↦ by
        dsimp [G]; rw [abs_mul]
        refine mul_le_mul (abs_dirichletSineMode_le k (p ζ)) ?_ (abs_nonneg _) (Real.sqrt_nonneg 2)
        rw [← Real.norm_eq_abs]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
          (hm₂.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hmode : |dirichletSineMode n (p ζ)| * |dirichletSineMode n η| ≤ 2 :=
          (mul_le_mul (abs_dirichletSineMode_le n (p ζ)) (abs_dirichletSineMode_le n η)
            (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
        have hexp : Real.exp (-dirichletEigenvalue n * t₂) ≤
            (Real.exp (-(Real.pi ^ 2 * t₂))) ^ n := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
          have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [mul_le_mul_of_nonneg_right hn (mul_nonneg (sq_nonneg Real.pi) ht₂.le)]
        linarith [mul_le_mul hexp hmode (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)])
      (Eventually.of_forall fun ζ ↦
        ((tendstoUniformly_dirichletHeatKernel_of_pos ht₂).tendsto_at (p ζ, η)).const_mul _)
    have hG_eq (N : ℕ) (hN : k < N) : ∫ ζ in Ioo (0 : ℝ) 1, G N ζ =
        Real.exp (-dirichletEigenvalue k * t₂) * dirichletSineMode k η := by
      have hrew : G N = fun ζ ↦ ∑ n ∈ Finset.range N,
          (Real.exp (-dirichletEigenvalue n * t₂) * dirichletSineMode n η) *
            (dirichletSineMode k (p ζ) * dirichletSineMode n (p ζ)) := by
        ext ζ; dsimp [G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew, integral_finsetSum]
      · dsimp only [p]; simp_rw [integral_const_mul, integral_dirichletSineMode_mul]
        rw [Finset.sum_eq_single k (fun _ _ hnk ↦ by simp [Ne.symm hnk])
          (fun hk ↦ absurd (Finset.mem_range.mpr hN) hk)]; simp
      · intro n _
        exact ((continuous_const.mul (((continuous_dirichletSineMode k).comp hcont_p).mul
          ((continuous_dirichletSineMode n).comp hcont_p))).continuousOn.integrableOn_Icc
          (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
    exact tendsto_nhds_unique hG_lim (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ (hG_eq N (by omega)).symm⟩))
  let F : ℕ → ℝ → ℝ := fun N ζ ↦
    (∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * t₁) *
      dirichletSineMode k ξ * dirichletSineMode k (p ζ)) * dirichletHeatKernel t₂ (p ζ) η
  have hF_lim := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (F := F)
    (fun _ ↦ (∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t₁))) ^ k) * M₂)
    (fun N ↦ ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
      ((continuous_dirichletSineMode k).comp hcont_p).measurable).mul
      (((continuous_dirichletHeatKernel_of_pos ht₂).comp
        (hcont_p.prodMk continuous_const)).measurable)).aestronglyMeasurable)
    (integrable_const _)
    (fun N ↦ Eventually.of_forall fun ζ ↦ by
      dsimp [F]; rw [abs_mul]
      refine mul_le_mul ?_ (hM₂ (p ζ)) (abs_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
      rw [← Real.norm_eq_abs]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
        (hm_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hmode : |dirichletSineMode k ξ| * |dirichletSineMode k (p ζ)| ≤ 2 :=
        (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k (p ζ))
          (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
      have hexp : Real.exp (-dirichletEigenvalue k * t₁) ≤
          (Real.exp (-(Real.pi ^ 2 * t₁))) ^ k := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
        have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg Real.pi) ht₁.le)]
      linarith [mul_le_mul hexp hmode (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)])
    (Eventually.of_forall fun ζ ↦
      ((tendstoUniformly_dirichletHeatKernel_of_pos ht₁).tendsto_at (ξ, p ζ)).mul_const _)
  have hF_eq (N : ℕ) : ∫ ζ in Ioo (0 : ℝ) 1, F N ζ =
      ∑ k ∈ Finset.range N, Real.exp (-dirichletEigenvalue k * (t₁ + t₂)) *
        dirichletSineMode k ξ * dirichletSineMode k η := by
    have hrew : F N = fun ζ ↦ ∑ k ∈ Finset.range N,
        (Real.exp (-dirichletEigenvalue k * t₁) * dirichletSineMode k ξ) *
          (dirichletSineMode k (p ζ) * dirichletHeatKernel t₂ (p ζ) η) := by
      ext ζ; dsimp [F]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, hmode_int k, mul_add, Real.exp_add]; ring
    · intro k _
      exact ((continuous_const.mul (((continuous_dirichletSineMode k).comp hcont_p).mul
        ((continuous_dirichletHeatKernel_of_pos ht₂).comp
          (hcont_p.prodMk continuous_const)))).continuousOn.integrableOn_Icc
        (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  exact tendsto_nhds_unique hF_lim
    (((tendstoUniformly_dirichletHeatKernel_of_pos (add_pos ht₁ ht₂)).tendsto_at (ξ, η)).congr
      fun N ↦ (hF_eq N).symm)

/-- **Uniform pointwise contraction of the 1D Dirichlet heat semigroup** (proved under standard
Lean axioms): `|rdHeatSemigroup r t x i ξ| ≤ ‖x.ofLp i‖` for all `t : ℝ`. -/
theorem abs_rdHeatSemigroupMap_le_norm (r : ℕ) (t : ℝ) (x : RDStateSpace r) (i : Fin r)
    (ξ : unitInterval) : |rdHeatSemigroup r t x i ξ| ≤ ‖x.ofLp i‖ := by
  by_cases ht : 0 < t
  · simp only [rdHeatSemigroup_def, ht, ↓reduceIte, ← Real.norm_eq_abs]
    have hK_cont : Continuous fun η : ℝ ↦
        dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) :=
      (continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk
        (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
    have hK_int : IntegrableOn (fun η : ℝ ↦
        dirichletHeatKernel t ξ (Set.projIcc 0 1 zero_le_one η) * ‖x.ofLp i‖) (Ioo (0 : ℝ) 1) :=
      ((hK_cont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set
        Ioo_subset_Icc_self).mul_const _
    refine (norm_integral_le_of_norm_le hK_int (Eventually.of_forall fun η ↦ ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rdDirichletHeatKernel_nonneg ht ξ _)]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (x.ofLp i) _)
        (rdDirichletHeatKernel_nonneg ht ξ _)
    · rw [integral_mul_const]
      exact mul_le_of_le_one_left (norm_nonneg _) (integral_rdDirichletHeatKernel_le_one ht ξ)
  · simp only [rdHeatSemigroup_def, ht, ↓reduceIte]
    exact ContinuousMap.norm_coe_le_norm (x.ofLp i) ξ

/-- **Operator contraction of `rdHeatSemigroupMap r t` on `RDStateSpace r`** (proved under standard
Lean axioms): `‖rdHeatSemigroupMap r t x‖ ≤ ‖x‖` for all `t : ℝ`. -/
theorem norm_rdHeatSemigroupMap_le (r : ℕ) (t : ℝ) (x : RDStateSpace r) :
    ‖rdHeatSemigroupMap r t x‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ξ ↦ by
    simpa [rdHeatSemigroupMap_apply, Real.norm_eq_abs] using
      abs_rdHeatSemigroupMap_le_norm r t x i ξ

end PaperLib.ProbabilityTheory
