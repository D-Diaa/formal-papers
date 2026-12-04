module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# One-Dimensional Brownian Dirichlet Heat Kernel on `(-a, a)`

Method-of-images construction of the 1D Brownian Dirichlet heat kernel $K_a(t, x, y)$ on $(-a, a)$:

* Exact parabolic scaling, spatial symmetry, measurability, and joint continuity on
  $(0, \infty) \times \mathbb{R}^2$.
* Pointwise domination $K_a(t, x, y) \le g_t(x - y)$ on $(-a, a)^2$.
* Exact Chapman–Kolmogorov identity on $(-a, a)$.
* Pointwise nonnegativity via the 1D parabolic minimum principle, explicit lower bound on
  $[-1/2, 1/2]^2$ at $t = 1/4$, and strict positivity for all $t > 0$ and $x, y \in (-a, a)$.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory Convolution

namespace ProbabilityTheory

section OneDimDirichletKernel

/-- One-dimensional Brownian heat kernel $g_t(u) = (2\pi t)^{-1/2} e^{-u^2 / (2 t)}$ for $t > 0$
and $0$ for $t \le 0$. -/
noncomputable def gauss1D (t u : ℝ) : ℝ :=
  if 0 < t then TauCeti.heatKernel (t / 2) u else 0

private lemma gauss1D_of_pos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    gauss1D t u = TauCeti.heatKernel (t / 2) u := by simp [gauss1D, ht]

/-- Explicit closed formula for `gauss1D t u` when $t > 0$. -/
theorem gauss1D_formula {t : ℝ} (ht : 0 < t) (u : ℝ) :
    gauss1D t u = (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 2 / (2 * t)) := by
  rw [gauss1D_of_pos ht, TauCeti.heatKernel_apply, Module.finrank_self, Real.norm_eq_abs, sq_abs]
  congr 2 <;> ring

private lemma gauss1D_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < gauss1D t u := by
  rw [gauss1D_of_pos ht]; exact TauCeti.heatKernel_pos (half_pos ht) u

private lemma gauss1D_nonneg (t u : ℝ) : 0 ≤ gauss1D t u := by
  by_cases ht : 0 < t
  · exact (gauss1D_pos ht u).le
  · simp [gauss1D, ht]

/-- Evenness of the 1D Brownian heat kernel: $g_t(-u) = g_t(u)$. -/
@[simp] theorem gauss1D_neg (t u : ℝ) : gauss1D t (-u) = gauss1D t u := by
  by_cases ht : 0 < t
  · rw [gauss1D_of_pos ht, gauss1D_of_pos ht, TauCeti.heatKernel_neg]
  · simp [gauss1D, ht]

private lemma gauss1D_le_of_abs_le {t u v : ℝ} (ht : 0 < t) (huv : |u| ≤ |v|) :
    gauss1D t v ≤ gauss1D t u := by
  rw [gauss1D_formula ht, gauss1D_formula ht]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]
  exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)

private lemma gauss1D_scale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (u : ℝ) :
    gauss1D t (a * u) = a⁻¹ * gauss1D (t / a ^ 2) u := by
  have hta : 0 < t / a ^ 2 := div_pos ht (sq_pos_of_pos ha)
  rw [gauss1D_formula ht, gauss1D_formula hta]
  have hpow : (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) =
      a⁻¹ * (2 * Real.pi * (t / a ^ 2)) ^ (-(1 : ℝ) / 2) := by
    have h1 : 2 * Real.pi * t = a ^ 2 * (2 * Real.pi * (t / a ^ 2)) := by field_simp [ha.ne']
    rw [h1, Real.mul_rpow (sq_nonneg a) (by positivity), ← Real.rpow_natCast a 2,
      ← Real.rpow_mul ha.le, show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 by push_cast; ring,
      Real.rpow_neg_one]
  rw [hpow, mul_assoc]
  congr 2; field_simp [ha.ne', ht.ne']

private lemma gauss1D_exp_tail_le {a t : ℝ} (ht : 0 < t)
    {M : ℝ} (hM : 0 ≤ M) {u : ℝ} (hu : |u| ≤ M) (k : ℤ) :
    gauss1D t (u + (4 * k : ℝ) * a) ≤
      (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (M ^ 2 / (2 * t)) *
        Real.exp (-((2 * a) ^ 2 / t) * (k : ℝ) ^ 2) := by
  rw [gauss1D_formula ht, mul_assoc ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : (4 * (k : ℝ) * a) ^ 2 ≤ 2 * (u + 4 * (k : ℝ) * a) ^ 2 + 2 * u ^ 2 := by
    nlinarith [sq_nonneg (2 * u + 4 * (k : ℝ) * a)]
  have hu2 : u ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have hcomb : -((u + 4 * (k : ℝ) * a) ^ 2) / (2 * t) ≤
      M ^ 2 / (2 * t) + -((2 * a) ^ 2 / t) * (k : ℝ) ^ 2 := by
    have hnum : -((u + 4 * (k : ℝ) * a) ^ 2) ≤ M ^ 2 - 8 * a ^ 2 * (k : ℝ) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * t)
    refine hdiv.trans_eq ?_
    field_simp [ht.ne']
    ring
  simpa only [neg_div] using hcomb

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  convert hnat using 1; ext n; push_cast; ring_nf

private lemma summable_gauss1D_shift {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (u : ℝ) :
    Summable (fun k : ℤ ↦ gauss1D t (u + (4 * k : ℝ) * a)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ gauss1D_nonneg _ _)
    (fun k ↦ gauss1D_exp_tail_le ht (abs_nonneg u) le_rfl k) ?_
  exact (summable_exp_neg_mul_int_sq (c := (2 * a) ^ 2 / t) (by positivity)).mul_left _

private lemma periodic_sub_int {f : ℝ → ℝ} {p : ℝ} (hf : ∀ z, f (z + p) = f z) :
    ∀ (k : ℤ) (w : ℝ), f (w - (k : ℝ) * p) = f w := by
  intro k w
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      push_cast at ih ⊢
      rw [← hf (w - ((n : ℝ) + 1) * p), show w - ((n : ℝ) + 1) * p + p = w - (n : ℝ) * p by ring]
      exact ih
  | pred n ih =>
      push_cast at ih ⊢
      rw [show w - (-(n : ℝ) - 1) * p = (w - -(n : ℝ) * p) + p by ring, hf]
      exact ih

private lemma interval_split_Ioo {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
    Ioo a b ∪ Ico b c = Ioo a c := by
  ext z; simp only [mem_union, mem_Ioo, mem_Ico]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge z b with hlt | hge
    · exact Or.inl ⟨h1, hlt⟩
    · exact Or.inr ⟨hge, h2⟩

/-- Periodic $4a$-periodized 1D Brownian heat kernel $\sum_{k \in \mathbb{Z}} g_t(u + 4ka)$. -/
noncomputable def periodicGauss1D (a t u : ℝ) : ℝ :=
  ∑' k : ℤ, gauss1D t (u + (4 * k : ℝ) * a)

private lemma periodicGauss1D_nonneg (a t u : ℝ) : 0 ≤ periodicGauss1D a t u :=
  tsum_nonneg fun _ ↦ gauss1D_nonneg _ _

/-- One-dimensional Brownian Dirichlet heat kernel on $(-a, a)$ via the method of images:
$K_a(t, x, y) = \sum_{k \in \mathbb{Z}} (g_t(x - y + 4ka) - g_t(x + y + (4k + 2)a))$. -/
noncomputable def dirichlet1DKernel (a t x y : ℝ) : ℝ :=
  periodicGauss1D a t (x - y) - periodicGauss1D a t (x + y + 2 * a)

private lemma periodicGauss1D_neg (a t u : ℝ) :
    periodicGauss1D a t (-u) = periodicGauss1D a t u := by
  unfold periodicGauss1D
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  congr 1; ext k
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [← gauss1D_neg]; congr 1; ring

private lemma periodicGauss1D_add_period (a t u : ℝ) :
    periodicGauss1D a t (u + 4 * a) = periodicGauss1D a t u := by
  unfold periodicGauss1D
  rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun k : ℤ ↦ gauss1D t (u + (4 * k : ℝ) * a))]
  congr 1; ext k
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  congr 1; ring

private lemma periodicGauss1D_scale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (u : ℝ) :
    periodicGauss1D a t (a * u) = a⁻¹ * periodicGauss1D 1 (t / a ^ 2) u := by
  unfold periodicGauss1D
  rw [← tsum_mul_left]
  congr 1; ext k
  rw [show a * u + (4 * k : ℝ) * a = a * (u + (4 * k : ℝ) * 1) by ring, gauss1D_scale ha ht]

/-- Parabolic scaling identity $K_a(t, a u, a v) = a^{-1} K_1(t / a^2, u, v)$. -/
theorem dirichlet1DKernel_scale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (u v : ℝ) :
    dirichlet1DKernel a t (a * u) (a * v) = a⁻¹ * dirichlet1DKernel 1 (t / a ^ 2) u v := by
  unfold dirichlet1DKernel
  rw [show a * u - a * v = a * (u - v) by ring,
    show a * u + a * v + 2 * a = a * (u + v + 2 * 1) by ring,
    periodicGauss1D_scale ha ht, periodicGauss1D_scale ha ht, mul_sub]

/-- Spatial symmetry $K_a(t, x, y) = K_a(t, y, x)$. -/
theorem dirichlet1DKernel_symm (a t x y : ℝ) :
    dirichlet1DKernel a t x y = dirichlet1DKernel a t y x := by
  unfold dirichlet1DKernel
  rw [show y - x = -(x - y) by ring, periodicGauss1D_neg, add_comm y x]

/-- Joint measurability of $(t, x, y) \mapsto K_a(t, x, y)$ on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem measurable_dirichlet1DKernel {a : ℝ} (ha : 0 < a) :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ dirichlet1DKernel a q.1 q.2.1 q.2.2) := by
  have hg_meas : Measurable (fun q : ℝ × ℝ ↦ gauss1D q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ gauss1D q.1 q.2) = fun q ↦
        if 0 < q.1 then (2 * Real.pi * q.1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-q.2 ^ 2 / (2 * q.1)) else 0 := by
      ext ⟨t, u⟩
      by_cases ht : 0 < t
      · simp only [ht, ↓reduceIte]; exact gauss1D_formula ht u
      · simp [gauss1D, ht]
    rw [heq]
    exact Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
      (((measurable_const.mul measurable_fst).pow_const _).mul
        (Real.continuous_exp.measurable.comp
          ((measurable_snd.pow_const 2).neg.div (measurable_const.mul measurable_fst))))
      measurable_const
  have hper_meas : Measurable (fun q : ℝ × ℝ ↦ periodicGauss1D a q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ periodicGauss1D a q.1 q.2) = fun q ↦
        (∑' k : ℤ, ENNReal.ofReal (gauss1D q.1 (q.2 + (4 * k : ℝ) * a))).toReal := by
      ext ⟨t, u⟩
      have hsum : Summable (fun k : ℤ ↦ gauss1D t (u + (4 * k : ℝ) * a)) := by
        by_cases ht : 0 < t
        · exact summable_gauss1D_shift ha ht u
        · simp [gauss1D, ht]
      unfold periodicGauss1D
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ gauss1D_nonneg _ _) hsum,
        ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ gauss1D_nonneg _ _)]
    rw [heq]
    exact (Measurable.tsum fun k ↦
      (hg_meas.comp (measurable_fst.prodMk
        (measurable_snd.add measurable_const))).ennreal_ofReal).ennreal_toReal
  unfold dirichlet1DKernel
  exact (hper_meas.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).sub
    (hper_meas.comp (measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)).add
        measurable_const)))

/-- Pointwise domination $K_a(t, x, y) \le g_t(x - y)$ for all $a > 0$, $t > 0$, and
$x, y \in (-a, a)$. -/
theorem dirichlet1DKernel_le_gauss1D {a t x y : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hx : x ∈ Ioo (-a) a) (hy : y ∈ Ioo (-a) a) :
    dirichlet1DKernel a t x y ≤ gauss1D t (x - y) := by
  have h1 : ∀ u v : ℝ, u ∈ Ioo (-1) 1 → v ∈ Ioo (-1) 1 →
      ∀ s > 0, dirichlet1DKernel 1 s u v ≤ gauss1D s (u - v) := by
    intro u v hu hv s hs
    unfold dirichlet1DKernel periodicGauss1D
    have hsum1 := summable_gauss1D_shift zero_lt_one hs (u - v)
    have hsum2 := summable_gauss1D_shift zero_lt_one hs (u + v + 2 * 1)
    have hsplit : (∑' k : ℤ, gauss1D s (u - v + (4 * k : ℝ) * 1)) =
        gauss1D s (u - v) +
          ∑' k : {k : ℤ // k ≠ 0}, gauss1D s (u - v + (4 * (k : ℤ) : ℝ) * 1) := by
      have h0 := hsum1.tsum_eq_add_tsum_ite (0 : ℤ)
      rw [h0]
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
      congr 1
      symm
      refine (tsum_subtype ({k : ℤ | k ≠ 0})
        (fun k ↦ gauss1D s (u - v + (4 * k : ℝ) * 1))).trans ?_
      congr 1; ext k; by_cases hk : k = 0 <;> simp [hk]
    rw [hsplit]
    suffices hle : (∑' k : {k : ℤ // k ≠ 0}, gauss1D s (u - v + (4 * (k : ℤ) : ℝ) * 1)) ≤
        ∑' m : ℤ, gauss1D s (u + v + 2 * 1 + (4 * m : ℝ) * 1) by linarith
    let e : {k : ℤ // k ≠ 0} ≃ ℤ :=
      { toFun := fun k ↦ if 0 < (k : ℤ) then (k : ℤ) - 1 else (k : ℤ)
        invFun := fun m ↦ if h : 0 ≤ m then ⟨m + 1, by omega⟩ else ⟨m, by omega⟩
        left_inv := fun ⟨k, hk⟩ ↦ by
          by_cases h : 0 < k
          · have h1 : 0 ≤ k - 1 := by omega
            simp only [h, ↓reduceIte, h1, ↓reduceDIte, Subtype.mk.injEq]; omega
          · have h1 : ¬ (0 ≤ k) := by omega
            simp only [h, ↓reduceIte, h1, ↓reduceDIte]
        right_inv := fun m ↦ by
          by_cases h : 0 ≤ m
          · have h1 : 0 < m + 1 := by omega
            simp only [h, ↓reduceDIte, h1, ↓reduceIte]; omega
          · have h1 : ¬ (0 < m) := by omega
            simp only [h, ↓reduceDIte, h1, ↓reduceIte] }
    rw [← Equiv.tsum_eq e]
    refine Summable.tsum_le_tsum (fun ⟨k, hk⟩ ↦ ?_) (hsum1.subtype _)
      (hsum2.comp_injective e.injective)
    change gauss1D s (u - v + (4 * k : ℝ) * 1) ≤
      gauss1D s (u + v + 2 * 1 + (4 * (if 0 < k then k - 1 else k : ℤ) : ℝ) * 1)
    refine gauss1D_le_of_abs_le hs ?_
    by_cases hpos : 0 < k
    · simp only [hpos, ↓reduceIte, Int.cast_sub, Int.cast_one]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      rw [abs_of_nonneg (by linarith [hu.1, hv.1]), abs_of_nonneg (by linarith [hu.1, hv.2])]
      linarith [hv.2]
    · simp only [hpos, ↓reduceIte]
      have hkn1 : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := by omega
        exact_mod_cast this
      rw [abs_of_nonpos (by linarith [hu.2, hv.2]), abs_of_nonpos (by linarith [hu.2, hv.1])]
      linarith [hv.1]
  have hx' : x / a ∈ Ioo (-1) 1 := ⟨by rw [lt_div_iff₀ ha]; linarith [hx.1],
    by rw [div_lt_iff₀ ha]; linarith [hx.2]⟩
  have hy' : y / a ∈ Ioo (-1) 1 := ⟨by rw [lt_div_iff₀ ha]; linarith [hy.1],
    by rw [div_lt_iff₀ ha]; linarith [hy.2]⟩
  have hsc := dirichlet1DKernel_scale ha ht (x / a) (y / a)
  rw [mul_div_cancel₀ x ha.ne', mul_div_cancel₀ y ha.ne'] at hsc
  rw [hsc, show x - y = a * (x / a - y / a) by field_simp [ha.ne'], gauss1D_scale ha ht]
  exact mul_le_mul_of_nonneg_left (h1 _ _ hx' hy' (t / a ^ 2) (div_pos ht (sq_pos_of_pos ha)))
    (inv_nonneg.mpr ha.le)

private lemma continuousOn_periodicGauss1D {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × ℝ ↦ periodicGauss1D a q.1 q.2) (Ioi 0 ×ˢ univ) := by
  intro ⟨t₀, u₀⟩ ⟨ht₀, _⟩
  have ht₀_pos : 0 < t₀ := ht₀
  have hmem : Ioo (t₀ / 2) (2 * t₀) ×ˢ Ioo (u₀ - 1) (u₀ + 1) ∈ 𝓝 (t₀, u₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨half_lt_self ht₀_pos, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦ periodicGauss1D a q.1 q.2) (t₀, u₀) := by
    let M : ℝ := |u₀| + 1
    let c₀ : ℝ := (2 * a) ^ 2 / (2 * t₀)
    let C₀ : ℝ := (2 * Real.pi * (t₀ / 2)) ^ (-(1 : ℝ) / 2) * Real.exp (M ^ 2 / (2 * (t₀ / 2)))
    have hbound : Summable (fun k : ℤ ↦ C₀ * Real.exp (-c₀ * (k : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_int_sq (by positivity)).mul_left C₀
    have hcont_on : ContinuousOn (fun q : ℝ × ℝ ↦ periodicGauss1D a q.1 q.2)
        (Ioo (t₀ / 2) (2 * t₀) ×ˢ Ioo (u₀ - 1) (u₀ + 1)) := by
      refine continuousOn_tsum (u := fun k : ℤ ↦ C₀ * Real.exp (-c₀ * (k : ℝ) ^ 2)) (fun k ↦ ?_)
        hbound (fun k ⟨t, u⟩ ⟨ht, hu⟩ ↦ ?_)
      · have h_eq : EqOn (fun q : ℝ × ℝ ↦ gauss1D q.1 (q.2 + (4 * k : ℝ) * a))
            (fun q : ℝ × ℝ ↦ (2 * Real.pi * q.1) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(q.2 + (4 * k : ℝ) * a) ^ 2 / (2 * q.1)))
            (Ioo (t₀ / 2) (2 * t₀) ×ˢ Ioo (u₀ - 1) (u₀ + 1)) :=
          fun q hq ↦ gauss1D_formula (by linarith [hq.1.1]) _
        refine ContinuousOn.congr ?_ h_eq
        refine ContinuousOn.mul ?_ ?_
        · exact ((continuousOn_const.mul continuousOn_fst).rpow_const fun q hq ↦
            Or.inl (mul_pos (mul_pos two_pos Real.pi_pos) (by linarith [hq.1.1])).ne')
        · exact Real.continuous_exp.comp_continuousOn <|
            (((continuousOn_snd.add continuousOn_const).pow 2).neg).div
              (continuousOn_const.mul continuousOn_fst) (fun q hq ↦
                (mul_pos two_pos (by linarith [hq.1.1])).ne')
      · have ht1 : t₀ / 2 < t := ht.1
        have ht2 : t < 2 * t₀ := ht.2
        have ht_pos : 0 < t := by linarith
        have hu1 : u₀ - 1 < u := hu.1
        have hu2 : u < u₀ + 1 := hu.2
        have hu_abs : |u| ≤ M := by
          rw [abs_le]; constructor <;> linarith [neg_abs_le u₀, le_abs_self u₀]
        rw [Real.norm_of_nonneg (gauss1D_nonneg _ _)]
        refine (gauss1D_exp_tail_le ht_pos (by positivity) hu_abs k).trans ?_
        have h1 : (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) ≤
            (2 * Real.pi * (t₀ / 2)) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
        have h2 : Real.exp (M ^ 2 / (2 * t)) ≤ Real.exp (M ^ 2 / (2 * (t₀ / 2))) :=
          Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
        have h3 : Real.exp (-((2 * a) ^ 2 / t) * (k : ℝ) ^ 2) ≤ Real.exp (-c₀ * (k : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv : c₀ ≤ (2 * a) ^ 2 / t :=
            div_le_div_of_nonneg_left (sq_nonneg _) ht_pos (by linarith)
          nlinarith [sq_nonneg (k : ℝ)]
        exact mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) h3
          (Real.exp_pos _).le (by positivity)
    exact hcont_on.continuousAt hmem
  exact hcont_at.continuousWithinAt

/-- Joint continuity of $(t, x, y) \mapsto K_a(t, x, y)$ on $(0, \infty) \times \mathbb{R}^2$. -/
theorem continuousOn_dirichlet1DKernel {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ dirichlet1DKernel a q.1 q.2.1 q.2.2)
      (Ioi 0 ×ˢ (univ ×ˢ univ)) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ periodicGauss1D a q.1 (q.2.1 - q.2.2))
      (Ioi 0 ×ˢ (univ ×ˢ univ)) :=
    (continuousOn_periodicGauss1D ha).comp
      (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd))).continuousOn
      (fun q hq ↦ ⟨hq.1, trivial⟩)
  have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ periodicGauss1D a q.1 (q.2.1 + q.2.2 + 2 * a))
      (Ioi 0 ×ˢ (univ ×ˢ univ)) :=
    (continuousOn_periodicGauss1D ha).comp
      (continuous_fst.prodMk
        (((continuous_fst.comp continuous_snd).add
          (continuous_snd.comp continuous_snd)).add continuous_const)).continuousOn
      (fun q hq ↦ ⟨hq.1, trivial⟩)
  exact h1.sub h2

private lemma periodicGauss1D_conv {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t)
    (u v : ℝ) :
    ∫ z in Ioo (-3 * a) a, periodicGauss1D a s (u - z) * periodicGauss1D a t (z - v) =
      periodicGauss1D a (s + t) (u - v) := by
  have hper_t : ∀ z (k : ℤ), periodicGauss1D a t (z - (4 * k : ℝ) * a - v) =
      periodicGauss1D a t (z - v) := fun z k ↦ by
    have := periodic_sub_int (periodicGauss1D_add_period a t) k (z - v)
    simpa [show z - v - (k : ℝ) * (4 * a) = z - (4 * k : ℝ) * a - v by ring] using this
  have hbound_t : ∃ C > 0, ∀ w : ℝ, periodicGauss1D a t w ≤ C := by
    let C := ∑' k : ℤ, ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
      Real.exp ((4 * a) ^ 2 / (2 * t)) * Real.exp (-((2 * a) ^ 2 / t) * (k : ℝ) ^ 2))
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w ↦ ?_⟩
    let m : ℤ := ⌊w / (4 * a)⌋
    let w' : ℝ := w - (m : ℝ) * (4 * a)
    have hw'_eq : periodicGauss1D a t w' = periodicGauss1D a t w :=
      periodic_sub_int (periodicGauss1D_add_period a t) m w
    have hw'_abs : |w'| ≤ 4 * a := by
      have h4a : 0 < 4 * a := by positivity
      have hlo : (m : ℝ) * (4 * a) ≤ w := (le_div_iff₀ h4a).mp (Int.floor_le _)
      have hhi : w < ((m : ℝ) + 1) * (4 * a) := (div_lt_iff₀ h4a).mp (Int.lt_floor_add_one _)
      rw [abs_le]; constructor <;> simp only [w'] <;> linarith
    rw [← hw'_eq]
    refine (Summable.tsum_le_tsum (fun k ↦ gauss1D_exp_tail_le ht (by positivity) hw'_abs k)
      (summable_gauss1D_shift ha ht w')
      ((summable_exp_neg_mul_int_sq (by positivity)).mul_left _)).trans (le_max_left _ _)
  obtain ⟨Ct, hCt_pos, hCt⟩ := hbound_t
  have hmeas_t : Measurable (fun z : ℝ ↦ periodicGauss1D a t (z - v)) :=
    (continuousOn_univ.mp ((continuousOn_periodicGauss1D ha).comp
      (continuousOn_const.prodMk (continuousOn_id.sub continuousOn_const))
      (fun _ _ ↦ ⟨ht, trivial⟩))).measurable
  have hsum_int : ∀ k : ℤ, IntegrableOn
      (fun z ↦ gauss1D s (u - z + (4 * k : ℝ) * a) * periodicGauss1D a t (z - v))
      (Ioo (-3 * a) a) volume := fun k ↦ by
    have hcont : Continuous (fun z : ℝ ↦ gauss1D s (u - z + (4 * k : ℝ) * a)) := by
      simp_rw [gauss1D_of_pos hs]
      exact (TauCeti.contDiff_heatKernel (k := 0) (s / 2)).continuous.comp
        ((continuous_const.sub continuous_id).add continuous_const)
    refine (integrableOn_const (C := (2 * Real.pi * s) ^ (-(1 : ℝ) / 2) * Ct)
      measure_Ioo_lt_top.ne).mono' (hcont.aestronglyMeasurable.mul hmeas_t.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg _ _) (periodicGauss1D_nonneg _ _ _))]
    have hg : gauss1D s (u - z + (4 * k : ℝ) * a) ≤ (2 * Real.pi * s) ^ (-(1 : ℝ) / 2) := by
      rw [gauss1D_formula hs]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    exact mul_le_mul hg (hCt _) (periodicGauss1D_nonneg _ _ _) (by positivity)
  have hshift_int : ∀ k : ℤ,
      ∫ z in Ioo (-3 * a) a, gauss1D s (u - z + (4 * k : ℝ) * a) * periodicGauss1D a t (z - v) =
      ∫ w in Ioo (-3 * a - (4 * k : ℝ) * a) (a - (4 * k : ℝ) * a),
        gauss1D s (u - w) * periodicGauss1D a t (w - v) := fun k ↦ by
    have hsub := integral_sub_right_eq_self (μ := volume) (fun w ↦ (Ioo (-3 * a - (4 * k : ℝ) * a)
      (a - (4 * k : ℝ) * a)).indicator (fun w ↦ gauss1D s (u - w) * periodicGauss1D a t (w - v)) w)
      ((4 * k : ℝ) * a)
    rw [integral_indicator measurableSet_Ioo] at hsub
    rw [← hsub, ← integral_indicator measurableSet_Ioo]
    congr 1; ext z
    by_cases hz : z ∈ Ioo (-3 * a) a
    · have hz' : z - (4 * k : ℝ) * a ∈ Ioo (-3 * a - (4 * k : ℝ) * a) (a - (4 * k : ℝ) * a) :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      simp only [indicator_of_mem hz, indicator_of_mem hz', hper_t z k]
      congr 2; ring
    · have hz' : z - (4 * k : ℝ) * a ∉ Ioo (-3 * a - (4 * k : ℝ) * a) (a - (4 * k : ℝ) * a) :=
        fun h ↦ hz ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [indicator_of_notMem hz, indicator_of_notMem hz']
  have hfull_int : Integrable
      (fun w : ℝ ↦ gauss1D s (u - w) * periodicGauss1D a t (w - v)) volume := by
    have hg_int : Integrable (fun w : ℝ ↦ gauss1D s (u - w)) volume := by
      have hfn : (fun w : ℝ ↦ gauss1D s (u - w)) = fun w ↦ TauCeti.heatKernel (s / 2) (w - u) := by
        ext w; rw [gauss1D_of_pos hs, ← TauCeti.heatKernel_neg, neg_sub]
      rw [hfn]
      exact (TauCeti.integrable_heatKernel (half_pos hs)).comp_sub_right u
    refine (hg_int.const_mul Ct).mono'
      (hg_int.aestronglyMeasurable.mul hmeas_t.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg _ _) (periodicGauss1D_nonneg _ _ _)),
      mul_comm Ct]
    exact mul_le_mul_of_nonneg_left (hCt _) (gauss1D_nonneg _ _)
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      Ico (-3 * a - (4 * k : ℝ) * a) (a - (4 * k : ℝ) * a)) := by
    intro k₁ k₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have h1 : (k₁ - k₂ : ℤ) < 1 := by
      have : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by push_cast; nlinarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
      exact_mod_cast this
    have h2 : -1 < (k₁ - k₂ : ℤ) := by
      have : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; nlinarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
      exact_mod_cast this
    omega
  have hunion : (⋃ k : ℤ, Ico (-3 * a - (4 * k : ℝ) * a) (a - (4 * k : ℝ) * a)) = univ := by
    ext w; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    let m : ℤ := ⌊(w + 3 * a) / (4 * a)⌋
    have h4a : 0 < 4 * a := by positivity
    have hfl : (m : ℝ) * (4 * a) ≤ w + 3 * a := (le_div_iff₀ h4a).mp (Int.floor_le _)
    have hlt : w + 3 * a < ((m : ℝ) + 1) * (4 * a) :=
      (div_lt_iff₀ h4a).mp (Int.lt_floor_add_one _)
    refine ⟨-m, ?_, ?_⟩ <;> push_cast <;> linarith
  have hstep1 : (∫ z in Ioo (-3 * a) a, periodicGauss1D a s (u - z) * periodicGauss1D a t (z - v)) =
      ∑' k : ℤ, ∫ z in Ioo (-3 * a) a,
        gauss1D s (u - z + (4 * k : ℝ) * a) * periodicGauss1D a t (z - v) := by
    have hrewrite : (fun z ↦ periodicGauss1D a s (u - z) * periodicGauss1D a t (z - v)) =
        fun z ↦ ∑' k : ℤ, gauss1D s (u - z + (4 * k : ℝ) * a) * periodicGauss1D a t (z - v) := by
      ext z; unfold periodicGauss1D; rw [tsum_mul_right]
    rw [hrewrite]
    refine (integral_tsum_of_summable_integral_norm hsum_int ?_).symm
    have hsum_norm : Summable (fun k : ℤ ↦
        ∫ w in Ico (-3 * a - (4 * k : ℝ) * a) (a - (4 * k : ℝ) * a),
          ‖gauss1D s (u - w) * periodicGauss1D a t (w - v)‖) :=
      (hasSum_integral_iUnion (μ := volume)
        (fun _ ↦ measurableSet_Ico) hdisj hfull_int.norm.integrableOn).summable
    refine hsum_norm.congr fun k ↦ ?_
    rw [integral_Ico_eq_integral_Ioo]
    have hpos_int : ∀ x, ‖gauss1D s (u - x) * periodicGauss1D a t (x - v)‖ =
        gauss1D s (u - x) * periodicGauss1D a t (x - v) := fun x ↦
      Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg _ _) (tsum_nonneg fun _ ↦ gauss1D_nonneg _ _))
    simp_rw [hpos_int, ← hshift_int k]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    exact (Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg _ _)
      (tsum_nonneg fun _ ↦ gauss1D_nonneg _ _))).symm
  have hstep2 : (∑' k : ℤ, ∫ z in Ioo (-3 * a) a,
        gauss1D s (u - z + (4 * k : ℝ) * a) * periodicGauss1D a t (z - v)) =
      ∫ w, gauss1D s (u - w) * periodicGauss1D a t (w - v) := by
    have h_eq := hasSum_integral_iUnion (μ := volume)
      (fun _ ↦ measurableSet_Ico) hdisj hfull_int.integrableOn
    rw [hunion, setIntegral_univ] at h_eq
    rw [← h_eq.tsum_eq]
    congr 1; ext k
    rw [hshift_int k, integral_Ico_eq_integral_Ioo]
  have hstep3 : (∫ w, gauss1D s (u - w) * periodicGauss1D a t (w - v)) =
      periodicGauss1D a (s + t) (u - v) := by
    have hconv_k : ∀ k : ℤ,
        ∫ w, gauss1D s (u - w) * gauss1D t (w - v + (4 * k : ℝ) * a) =
        gauss1D (s + t) (u - v + (4 * k : ℝ) * a) := fun k ↦ by
      have hck := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := ℝ)
        (half_pos hs) (half_pos ht)) (u - v + (4 * k : ℝ) * a)
      rw [MeasureTheory.convolution_def] at hck
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hck
      rw [show s / 2 + t / 2 = (s + t) / 2 by ring] at hck
      rw [gauss1D_of_pos (add_pos hs ht), ← hck]
      have hshift := integral_sub_left_eq_self
        (fun w ↦ TauCeti.heatKernel (s / 2) w *
          TauCeti.heatKernel (t / 2) ((u - v + (4 * k : ℝ) * a) - w)) volume u
      rw [← hshift]
      congr 1; ext w
      simp only [gauss1D_of_pos hs, gauss1D_of_pos ht]
      rw [show (u - v + (4 * k : ℝ) * a) - (u - w) = w - v + (4 * k : ℝ) * a by ring]
    have hrewrite : (fun w ↦ gauss1D s (u - w) * periodicGauss1D a t (w - v)) =
        fun w ↦ ∑' k : ℤ, gauss1D s (u - w) * gauss1D t (w - v + (4 * k : ℝ) * a) := by
      ext w; unfold periodicGauss1D; rw [tsum_mul_left]
    rw [hrewrite]
    have hint_k : ∀ k : ℤ,
        Integrable (fun w ↦ gauss1D s (u - w) * gauss1D t (w - v + (4 * k : ℝ) * a)) volume := by
      intro k
      have hg_int : Integrable (fun w : ℝ ↦ gauss1D s (u - w)) volume := by
        have hfn : (fun w : ℝ ↦ gauss1D s (u - w)) =
            fun w ↦ TauCeti.heatKernel (s / 2) (w - u) := by
          ext w; rw [gauss1D_of_pos hs, ← TauCeti.heatKernel_neg, neg_sub]
        rw [hfn]
        exact (TauCeti.integrable_heatKernel (half_pos hs)).comp_sub_right u
      have hcont : Continuous (fun w : ℝ ↦ gauss1D t (w - v + (4 * k : ℝ) * a)) := by
        simp_rw [gauss1D_of_pos ht]
        exact (TauCeti.contDiff_heatKernel (k := 0) (t / 2)).continuous.comp
          ((continuous_id.sub continuous_const).add continuous_const)
      refine (hg_int.const_mul ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2))).mono'
        (hg_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg _ _) (gauss1D_nonneg _ _)), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (gauss1D_nonneg _ _)
      rw [gauss1D_formula ht]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    rw [← integral_tsum_of_summable_integral_norm hint_k]
    · unfold periodicGauss1D; congr 1; ext k; exact hconv_k k
    · refine (summable_gauss1D_shift ha (add_pos hs ht) (u - v)).congr fun k ↦ ?_
      rw [← hconv_k k]
      congr 1; ext w
      exact (Real.norm_of_nonneg (mul_nonneg (gauss1D_nonneg _ _) (gauss1D_nonneg _ _))).symm
  rw [hstep1, hstep2, hstep3]

/-- Exact Chapman–Kolmogorov identity for `dirichlet1DKernel` on $(-a, a)$. -/
theorem dirichlet1DKernel_chapmanKolmogorov {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t)
    (x y : ℝ) :
    ∫ z in Ioo (-a) a, dirichlet1DKernel a s x z * dirichlet1DKernel a t z y =
      dirichlet1DKernel a (s + t) x y := by
  have hrefl : ∀ r w z : ℝ, dirichlet1DKernel a r w (-z - 2 * a) = -dirichlet1DKernel a r w z := by
    intro r w z; unfold dirichlet1DKernel
    rw [show w - (-z - 2 * a) = w + z + 2 * a by ring,
      show w + (-z - 2 * a) + 2 * a = w - z by ring]; ring
  have hprod_refl : ∀ z : ℝ,
      dirichlet1DKernel a s x (-z - 2 * a) * dirichlet1DKernel a t (-z - 2 * a) y =
      dirichlet1DKernel a s x z * dirichlet1DKernel a t z y := fun z ↦ by
    rw [dirichlet1DKernel_symm a t (-z - 2 * a) y, hrefl, hrefl,
      dirichlet1DKernel_symm a t y z]; ring
  have hint_refl : ∫ z in Ioo (-3 * a) (-a),
      dirichlet1DKernel a s x z * dirichlet1DKernel a t z y =
      ∫ z in Ioo (-a) a, dirichlet1DKernel a s x z * dirichlet1DKernel a t z y := by
    have hch := integral_sub_left_eq_self (fun z ↦ (Ioo (-a) a).indicator
      (fun w ↦ dirichlet1DKernel a s x w * dirichlet1DKernel a t w y) z) volume (-2 * a)
    rw [integral_indicator measurableSet_Ioo] at hch
    rw [← hch, ← integral_indicator measurableSet_Ioo]
    congr 1; ext z
    by_cases hz : z ∈ Ioo (-3 * a) (-a)
    · have hz' : -2 * a - z ∈ Ioo (-a) a := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simp only [indicator_of_mem hz, indicator_of_mem hz']
      rw [show -2 * a - z = -z - 2 * a by ring]
      exact (hprod_refl z).symm
    · have hz' : -2 * a - z ∉ Ioo (-a) a := fun h ↦ hz ⟨by linarith [h.2], by linarith [h.1]⟩
      simp only [indicator_of_notMem hz, indicator_of_notMem hz']
  have hcont_per_sub : ContinuousOn (fun z : ℝ ↦ periodicGauss1D a s (x - z)) (Icc (-3 * a) a) :=
    (continuousOn_periodicGauss1D ha).comp
      (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
      (fun _ _ ↦ ⟨hs, trivial⟩)
  have hcont_per_add : ContinuousOn (fun z : ℝ ↦ periodicGauss1D a s (x + z + 2 * a))
      (Icc (-3 * a) a) :=
    (continuousOn_periodicGauss1D ha).comp
      (continuousOn_const.prodMk ((continuousOn_const.add continuousOn_id).add continuousOn_const))
      (fun _ _ ↦ ⟨hs, trivial⟩)
  have hcont_per_zy : ContinuousOn (fun z : ℝ ↦ periodicGauss1D a t (z - y)) (Icc (-3 * a) a) :=
    (continuousOn_periodicGauss1D ha).comp
      (continuousOn_const.prodMk (continuousOn_id.sub continuousOn_const))
      (fun _ _ ↦ ⟨ht, trivial⟩)
  have hcont_per_zy2 : ContinuousOn (fun z : ℝ ↦ periodicGauss1D a t (z + y + 2 * a))
      (Icc (-3 * a) a) :=
    (continuousOn_periodicGauss1D ha).comp
      (continuousOn_const.prodMk ((continuousOn_id.add continuousOn_const).add continuousOn_const))
      (fun _ _ ↦ ⟨ht, trivial⟩)
  have hint_prod : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc (-3 * a) a) →
      ContinuousOn g (Icc (-3 * a) a) → IntegrableOn (fun z ↦ f z * g z) (Ioo (-3 * a) a) volume :=
    fun hf hg ↦ (hf.mul hg).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1' := hint_prod hcont_per_sub hcont_per_zy
  have h2' := hint_prod hcont_per_sub hcont_per_zy2
  have h3' := hint_prod hcont_per_add hcont_per_zy
  have h4' := hint_prod hcont_per_add hcont_per_zy2
  have hcont_D : ContinuousOn (fun z ↦ dirichlet1DKernel a s x z * dirichlet1DKernel a t z y)
      (Icc (-3 * a) a) := by
    have hs1 : ContinuousOn (fun z ↦ dirichlet1DKernel a s x z) (Icc (-3 * a) a) :=
      hcont_per_sub.sub hcont_per_add
    have ht1 : ContinuousOn (fun z ↦ dirichlet1DKernel a t z y) (Icc (-3 * a) a) :=
      hcont_per_zy.sub hcont_per_zy2
    exact hs1.mul ht1
  have hdouble : 2 * (∫ z in Ioo (-a) a, dirichlet1DKernel a s x z * dirichlet1DKernel a t z y) =
      ∫ z in Ioo (-3 * a) a, dirichlet1DKernel a s x z * dirichlet1DKernel a t z y := by
    have hdisj : Disjoint (Ioo (-3 * a) (-a)) (Ico (-a) a) :=
      Set.disjoint_left.mpr fun z h1 h2 ↦ not_lt.mpr h2.1 h1.2
    rw [← interval_split_Ioo (by linarith : -3 * a < -a) (by linarith : -a ≤ a),
      setIntegral_union hdisj measurableSet_Ico
        (hcont_D.integrableOn_Icc.mono_set (fun z hz ↦ ⟨hz.1.le, by linarith [hz.2]⟩))
        (hcont_D.integrableOn_Icc.mono_set (fun z hz ↦ ⟨by linarith [hz.1], hz.2.le⟩)),
      integral_Ico_eq_integral_Ioo, hint_refl]; ring
  have hexp : ∫ z in Ioo (-3 * a) a, dirichlet1DKernel a s x z * dirichlet1DKernel a t z y =
      2 * dirichlet1DKernel a (s + t) x y := by
    have hfn : (fun z ↦ dirichlet1DKernel a s x z * dirichlet1DKernel a t z y) =
        fun z ↦
          (periodicGauss1D a s (x - z) * periodicGauss1D a t (z - y) -
           periodicGauss1D a s (x - z) * periodicGauss1D a t (z + y + 2 * a)) -
          (periodicGauss1D a s (x + z + 2 * a) * periodicGauss1D a t (z - y) -
           periodicGauss1D a s (x + z + 2 * a) * periodicGauss1D a t (z + y + 2 * a)) := by
      ext z; unfold dirichlet1DKernel; ring
    have h12 : IntegrableOn (fun z ↦
        periodicGauss1D a s (x - z) * periodicGauss1D a t (z - y) -
        periodicGauss1D a s (x - z) * periodicGauss1D a t (z + y + 2 * a))
        (Ioo (-3 * a) a) volume := h1'.sub h2'
    have h34 : IntegrableOn (fun z ↦
        periodicGauss1D a s (x + z + 2 * a) * periodicGauss1D a t (z - y) -
        periodicGauss1D a s (x + z + 2 * a) * periodicGauss1D a t (z + y + 2 * a))
        (Ioo (-3 * a) a) volume := h3'.sub h4'
    rw [hfn, integral_sub h12 h34, integral_sub h1' h2', integral_sub h3' h4']
    have hc1 := periodicGauss1D_conv ha hs ht x y
    have hc2 : ∫ z in Ioo (-3 * a) a,
        periodicGauss1D a s (x - z) * periodicGauss1D a t (z + y + 2 * a) =
        periodicGauss1D a (s + t) (x + y + 2 * a) := by
      simpa only [show ∀ z, z - (-y - 2 * a) = z + y + 2 * a by intro z; ring,
        show x - (-y - 2 * a) = x + y + 2 * a by ring] using
        periodicGauss1D_conv ha hs ht x (-y - 2 * a)
    have hch_inv : ∀ f : ℝ → ℝ, (∫ z in Ioo (-3 * a) a, f (-z - 2 * a)) =
        ∫ z in Ioo (-3 * a) a, f z := fun f ↦ by
      have hsub := integral_sub_left_eq_self
        (fun z ↦ (Ioo (-3 * a) a).indicator f z) volume (-2 * a)
      rw [integral_indicator measurableSet_Ioo] at hsub
      rw [← hsub, ← integral_indicator measurableSet_Ioo]
      congr 1; ext z
      by_cases hz : z ∈ Ioo (-3 * a) a
      · have hz' : -2 * a - z ∈ Ioo (-3 * a) a := ⟨by linarith [hz.2], by linarith [hz.1]⟩
        rw [indicator_of_mem hz, indicator_of_mem hz', show -2 * a - z = -z - 2 * a by ring]
      · have hz' : -2 * a - z ∉ Ioo (-3 * a) a := fun h ↦ hz ⟨by linarith [h.2], by linarith [h.1]⟩
        simp only [indicator_of_notMem hz, indicator_of_notMem hz']
    have hc3 : ∫ z in Ioo (-3 * a) a,
        periodicGauss1D a s (x + z + 2 * a) * periodicGauss1D a t (z - y) =
        periodicGauss1D a (s + t) (x + y + 2 * a) := by
      rw [← hch_inv (fun z ↦ periodicGauss1D a s (x + z + 2 * a) * periodicGauss1D a t (z - y))]
      have hpt : (fun z ↦ periodicGauss1D a s (x + (-z - 2 * a) + 2 * a) *
            periodicGauss1D a t ((-z - 2 * a) - y)) =
          fun z ↦ periodicGauss1D a s (x - z) * periodicGauss1D a t (z + y + 2 * a) := by
        ext z
        rw [show x + (-z - 2 * a) + 2 * a = x - z by ring,
          show (-z - 2 * a) - y = -(z + y + 2 * a) by ring, periodicGauss1D_neg]
      rw [hpt, hc2]
    have hc4 : ∫ z in Ioo (-3 * a) a,
        periodicGauss1D a s (x + z + 2 * a) * periodicGauss1D a t (z + y + 2 * a) =
        periodicGauss1D a (s + t) (x - y) := by
      rw [← hch_inv (fun z ↦ periodicGauss1D a s (x + z + 2 * a) *
        periodicGauss1D a t (z + y + 2 * a))]
      have hpt : (fun z ↦ periodicGauss1D a s (x + (-z - 2 * a) + 2 * a) *
            periodicGauss1D a t ((-z - 2 * a) + y + 2 * a)) =
          fun z ↦ periodicGauss1D a s (x - z) * periodicGauss1D a t (z - y) := by
        ext z
        rw [show x + (-z - 2 * a) + 2 * a = x - z by ring,
          show (-z - 2 * a) + y + 2 * a = -(z - y) by ring, periodicGauss1D_neg]
      rw [hpt, hc1]
    rw [hc1, hc2, hc3, hc4]; unfold dirichlet1DKernel; ring
  linarith

private lemma oddPeriodicExt_props {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ x, x ∉ Ioo (-1 : ℝ) 1 → ψ x = 0) :
    let ψt : ℝ → ℝ := fun z ↦ ∑' k : ℤ, (ψ (z + 4 * (k : ℝ)) - ψ (-z - 2 + 4 * (k : ℝ)))
    Continuous ψt ∧ (∃ M : ℝ, ∀ z, ‖ψt z‖ ≤ M) ∧
      (∀ z, ψt (z + 4) = ψt z) ∧ (∀ z, ψt (-z - 2) = -ψt z) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, ψt z = ψ z) ∧
      (∀ s > 0, ∀ x, (TauCeti.heatKernel s ⋆ ψt) x =
        ∫ y in Ioo (-1 : ℝ) 1, dirichlet1DKernel 1 (2 * s) x y * ψ y) := by
  intro ψt
  have hdisj_sign : ∀ z (k₁ k₂ : ℤ), z + 4 * (k₁ : ℝ) ∈ Ioo (-1 : ℝ) 1 →
      -z - 2 + 4 * (k₂ : ℝ) ∈ Ioo (-1 : ℝ) 1 → False := fun z k₁ k₂ h₁ h₂ ↦ by
    have h1 : (0 : ℤ) < k₁ + k₂ := by
      have : (0 : ℝ) < ((k₁ + k₂ : ℤ) : ℝ) := by push_cast; linarith [h₁.1, h₂.1]
      exact_mod_cast this
    have h2 : k₁ + k₂ < 1 := by
      have : ((k₁ + k₂ : ℤ) : ℝ) < 1 := by push_cast; linarith [h₁.2, h₂.2]
      exact_mod_cast this
    omega
  have hloc_fin : ∀ z₀ : ℝ, ∃ S : Finset ℤ, ∀ z ∈ Metric.ball z₀ 1, ∀ k ∉ S,
      ψ (z + 4 * (k : ℝ)) - ψ (-z - 2 + 4 * (k : ℝ)) = 0 := fun z₀ ↦ by
    let N : ℕ := Nat.ceil (|z₀| + 4)
    refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), fun z hz k hk ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    have hN : |z₀| + 4 ≤ (N : ℝ) := Nat.le_ceil _
    have hk_abs : (N : ℝ) + 1 ≤ |(k : ℝ)| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hlt | hgt
      · have h1 : (k : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ -(N : ℤ) - 1)
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (N : ℤ) + 1 ≤ k)
        have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
        rw [abs_of_nonneg (by linarith)]; linarith
    have hz_le : |z| ≤ |z₀| + 1 := by
      rw [abs_le]; constructor <;> linarith [hz.1, hz.2, neg_abs_le z₀, le_abs_self z₀]
    have h1 : z + 4 * (k : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by
      have habs : |4 * (k : ℝ)| < |z| + 1 := by
        have := abs_sub_abs_le_abs_sub (4 * (k : ℝ)) (-z)
        rw [sub_neg_eq_add, add_comm, abs_neg] at this
        linarith [abs_lt.mpr h]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs; linarith
    have h2 : -z - 2 + 4 * (k : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by
      have habs : |4 * (k : ℝ)| < |z| + 3 := by
        have htri : |4 * (k : ℝ)| ≤ |-z - 2 + 4 * (k : ℝ)| + |z + 2| := by
          convert abs_add_le (-z - 2 + 4 * (k : ℝ)) (z + 2) using 1
          congr 1; ring
        have htri2 : |z + 2| ≤ |z| + 2 := by
          simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using abs_add_le z 2
        linarith [abs_lt.mpr h]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs; linarith
    rw [hψ_supp _ h1, hψ_supp _ h2, sub_self]
  have hcont : Continuous ψt := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨S, hS⟩ := hloc_fin z₀
    have hfun : (fun z ↦ ∑ k ∈ S,
        (ψ (z + 4 * (k : ℝ)) - ψ (-z - 2 + 4 * (k : ℝ)))) =ᶠ[𝓝 z₀] ψt := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
      exact (tsum_eq_sum (fun k hk ↦ hS z hz k hk)).symm
    refine ContinuousAt.congr ?_ hfun
    have hsum_cont : ∀ T : Finset ℤ, Continuous (fun z ↦ ∑ k ∈ T,
        (ψ (z + 4 * (k : ℝ)) - ψ (-z - 2 + 4 * (k : ℝ)))) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hψ_cont.comp (continuous_id.add continuous_const)).sub
          (hψ_cont.comp ((continuous_id.neg.sub continuous_const).add continuous_const))).add ih
    exact (hsum_cont S).continuousAt
  have hper : ∀ z, ψt (z + 4) = ψt z := fun z ↦ by
    dsimp only [ψt]
    obtain ⟨S, hS⟩ := hloc_fin (z + 4)
    have hsum1 : Summable (fun k : ℤ ↦ ψ (z + 4 + 4 * (k : ℝ))) := by
      refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
      have h0 := hS (z + 4) (Metric.mem_ball_self zero_lt_one) k hk
      by_cases hmem : z + 4 + 4 * (k : ℝ) ∈ Ioo (-1 : ℝ) 1
      · have hnot : -(z + 4) - 2 + 4 * (k : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h2 ↦ hdisj_sign _ _ _ hmem h2
        rw [hψ_supp _ hnot, sub_zero] at h0; exact h0
      · exact hψ_supp _ hmem
    have hsum2 : Summable (fun k : ℤ ↦ ψ (-(z + 4) - 2 + 4 * (k : ℝ))) := by
      refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
      have h0 := hS (z + 4) (Metric.mem_ball_self zero_lt_one) k hk
      by_cases hmem : -(z + 4) - 2 + 4 * (k : ℝ) ∈ Ioo (-1 : ℝ) 1
      · have hnot : z + 4 + 4 * (k : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h1 ↦ hdisj_sign _ _ _ h1 hmem
        rw [hψ_supp _ hnot, zero_sub, neg_eq_zero] at h0; exact h0
      · exact hψ_supp _ hmem
    have hsum1' : Summable (fun k : ℤ ↦ ψ (z + 4 * (k : ℝ))) := by
      refine (hsum1.comp_injective (Equiv.addRight (-1 : ℤ)).injective).congr fun k ↦ ?_
      simp only [Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]
      congr 1; ring
    have hsum2' : Summable (fun k : ℤ ↦ ψ (-z - 2 + 4 * (k : ℝ))) := by
      refine (hsum2.comp_injective (Equiv.addRight (1 : ℤ)).injective).congr fun k ↦ ?_
      simp only [Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_one]
      congr 1; ring
    rw [hsum1.tsum_sub hsum2, hsum1'.tsum_sub hsum2']
    congr 1
    · rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun k : ℤ ↦ ψ (z + 4 * (k : ℝ)))]
      congr 1; ext k; simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]; congr 1; ring
    · rw [← Equiv.tsum_eq (Equiv.addRight (-1 : ℤ)) (fun k : ℤ ↦ ψ (-z - 2 + 4 * (k : ℝ)))]
      congr 1; ext k
      simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]; congr 1; ring
  have hodd : ∀ z, ψt (-z - 2) = -ψt z := fun z ↦ by
    dsimp only [ψt]
    rw [← tsum_neg]
    congr 1; ext k
    rw [show -(-z - 2) - 2 + 4 * (k : ℝ) = z + 4 * (k : ℝ) by ring]; ring
  have honIcc : ∀ z ∈ Icc (-1 : ℝ) 1, ψt z = ψ z := fun z hz ↦ by
    dsimp only [ψt]
    rw [tsum_eq_single (0 : ℤ)]
    · simp only [Int.cast_zero, mul_zero, add_zero]
      rw [hψ_supp (-z - 2) (fun h ↦ by linarith [h.1, hz.1, hz.2]), sub_zero]
    · intro k hk
      have h1 : z + 4 * (k : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by
        rcases le_or_gt (0 : ℤ) k with hge | hlt
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
          linarith [h.2, hz.1]
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          linarith [h.1, hz.2]
      have h2 : -z - 2 + 4 * (k : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by
        rcases le_or_gt (0 : ℤ) k with hge | hlt
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
          linarith [h.2, hz.2]
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          linarith [h.1, hz.1]
      rw [hψ_supp _ h1, hψ_supp _ h2, sub_self]
  have hper_k : ∀ (k : ℤ) (w : ℝ), ψt (w - 4 * (k : ℝ)) = ψt w := fun k w ↦ by
    simpa [mul_comm (k : ℝ) 4] using periodic_sub_int hper k w
  have hbdd : ∃ M : ℝ, ∀ z, ‖ψt z‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc (a := (-3 : ℝ)) (b := 1).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨M, fun z ↦ ?_⟩
    let k : ℤ := ⌊(z + 3) / 4⌋
    rw [← hper_k k z]
    refine hM (z - 4 * (k : ℝ)) ⟨?_, ?_⟩
    · linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (Int.floor_le ((z + 3) / 4))]
    · linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (Int.lt_floor_add_one ((z + 3) / 4))]
  have hconv : ∀ s > 0, ∀ x, (TauCeti.heatKernel s ⋆ ψt) x =
      ∫ y in Ioo (-1 : ℝ) 1, dirichlet1DKernel 1 (2 * s) x y * ψ y := by
    intro s hs x
    obtain ⟨M, hM⟩ := hbdd
    have h2s : 0 < 2 * s := by positivity
    rw [MeasureTheory.convolution_def]
    have hchg := integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel s y * ψt (x - y)) volume x
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← hchg]
    have hpt : (fun y ↦ TauCeti.heatKernel s (x - y) * ψt (x - (x - y))) =
        fun y ↦ gauss1D (2 * s) (x - y) * ψt y := by
      ext y; rw [sub_sub_cancel, gauss1D_of_pos h2s, show 2 * s / 2 = s by ring]
    rw [hpt]
    have hfull_int : Integrable (fun y ↦ gauss1D (2 * s) (x - y) * ψt y) volume := by
      have hg_int : Integrable (fun y : ℝ ↦ gauss1D (2 * s) (x - y)) volume := by
        have hfn : (fun y : ℝ ↦ gauss1D (2 * s) (x - y)) =
            fun y ↦ TauCeti.heatKernel s (y - x) := by
          ext y; rw [gauss1D_of_pos h2s, show 2 * s / 2 = s by ring, ← TauCeti.heatKernel_neg,
            neg_sub]
        rw [hfn]; exact (TauCeti.integrable_heatKernel hs).comp_sub_right x
      refine (hg_int.const_mul (max M 0)).mono'
        (hg_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (gauss1D_nonneg _ _), mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left ((hM y).trans (le_max_left _ _)) (gauss1D_nonneg _ _)
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦
        Ico (-3 - 4 * (k : ℝ)) (1 - 4 * (k : ℝ))) := by
      intro k₁ k₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro w hw₁ hw₂
      have h1 : (k₁ - k₂ : ℤ) < 1 := by
        have : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by push_cast; linarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
        exact_mod_cast this
      have h2 : (-1 : ℤ) < k₁ - k₂ := by
        have : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; linarith [hw₁.1, hw₁.2, hw₂.1, hw₂.2]
        exact_mod_cast this
      omega
    have hunion : (⋃ k : ℤ, Ico (-3 - 4 * (k : ℝ)) (1 - 4 * (k : ℝ))) = univ := by
      ext w; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
      let m : ℤ := ⌊(w + 3) / 4⌋
      have h1 : (m : ℝ) * 4 ≤ w + 3 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (Int.floor_le _)
      have h2 : w + 3 < ((m : ℝ) + 1) * 4 :=
        (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (Int.lt_floor_add_one _)
      refine ⟨-m, ?_, ?_⟩ <;> push_cast <;> linarith
    have h_tsum := hasSum_integral_iUnion (μ := volume) (fun _ ↦ measurableSet_Ico) hdisj
      hfull_int.integrableOn
    rw [hunion, setIntegral_univ] at h_tsum
    rw [← h_tsum.tsum_eq]
    have hshift : ∀ k : ℤ,
        ∫ y in Ico (-3 - 4 * (k : ℝ)) (1 - 4 * (k : ℝ)), gauss1D (2 * s) (x - y) * ψt y =
        ∫ y in Ioo (-3 : ℝ) 1, gauss1D (2 * s) (x - y + (4 * k : ℝ) * 1) * ψt y := fun k ↦ by
      rw [integral_Ico_eq_integral_Ioo]
      have hsub := integral_sub_right_eq_self (μ := volume) (fun y ↦ (Ioo (-3 - 4 * (k : ℝ))
        (1 - 4 * (k : ℝ))).indicator (fun w ↦ gauss1D (2 * s) (x - w) * ψt w) y) (4 * (k : ℝ))
      rw [integral_indicator measurableSet_Ioo] at hsub
      rw [← hsub, ← integral_indicator measurableSet_Ioo]
      congr 1; ext y
      by_cases hy : y ∈ Ioo (-3 : ℝ) 1
      · have hy' : y - 4 * (k : ℝ) ∈ Ioo (-3 - 4 * (k : ℝ)) (1 - 4 * (k : ℝ)) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        simp only [indicator_of_mem hy, indicator_of_mem hy', hper_k k y]
        congr 2; ring
      · have hy' : y - 4 * (k : ℝ) ∉ Ioo (-3 - 4 * (k : ℝ)) (1 - 4 * (k : ℝ)) :=
          fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
        simp only [indicator_of_notMem hy, indicator_of_notMem hy']
    simp_rw [hshift]
    have hsum_int : ∀ k : ℤ, IntegrableOn
        (fun y ↦ gauss1D (2 * s) (x - y + (4 * k : ℝ) * 1) * ψt y) (Ioo (-3 : ℝ) 1) volume := by
      intro k
      have hcont_g : Continuous (fun y : ℝ ↦ gauss1D (2 * s) (x - y + (4 * k : ℝ) * 1)) := by
        simp_rw [gauss1D_of_pos h2s]
        exact (TauCeti.contDiff_heatKernel (k := 0) (2 * s / 2)).continuous.comp
          ((continuous_const.sub continuous_id).add continuous_const)
      exact (hcont_g.mul hcont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hsum_norm : Summable (fun k : ℤ ↦
        ∫ y in Ioo (-3 : ℝ) 1, ‖gauss1D (2 * s) (x - y + (4 * k : ℝ) * 1) * ψt y‖) := by
      have h_norm := hasSum_integral_iUnion (μ := volume) (fun _ ↦ measurableSet_Ico) hdisj
        hfull_int.norm.integrableOn
      refine h_norm.summable.congr fun k ↦ ?_
      rw [integral_Ico_eq_integral_Ioo]
      have hsub := integral_sub_right_eq_self (μ := volume) (fun y ↦ (Ioo (-3 - 4 * (k : ℝ))
        (1 - 4 * (k : ℝ))).indicator (fun w ↦ ‖gauss1D (2 * s) (x - w) * ψt w‖) y) (4 * (k : ℝ))
      rw [integral_indicator measurableSet_Ioo] at hsub
      rw [← hsub, ← integral_indicator measurableSet_Ioo]
      congr 1; ext y
      by_cases hy : y ∈ Ioo (-3 : ℝ) 1
      · have hy' : y - 4 * (k : ℝ) ∈ Ioo (-3 - 4 * (k : ℝ)) (1 - 4 * (k : ℝ)) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        simp only [indicator_of_mem hy, indicator_of_mem hy', hper_k k y]
        congr 3; ring
      · have hy' : y - 4 * (k : ℝ) ∉ Ioo (-3 - 4 * (k : ℝ)) (1 - 4 * (k : ℝ)) :=
          fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
        simp only [indicator_of_notMem hy, indicator_of_notMem hy']
    rw [integral_tsum_of_summable_integral_norm hsum_int hsum_norm]
    have hrewrite : (fun y ↦ ∑' k : ℤ, gauss1D (2 * s) (x - y + (4 * k : ℝ) * 1) * ψt y) =
        fun y ↦ periodicGauss1D 1 (2 * s) (x - y) * ψt y := by
      ext y; unfold periodicGauss1D; rw [tsum_mul_right]
    rw [hrewrite]
    have hdisj2 : Disjoint (Ioo (-3 : ℝ) (-1)) (Ico (-1 : ℝ) 1) :=
      Set.disjoint_left.mpr fun y h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have hcont_P : ContinuousOn (fun y ↦ periodicGauss1D 1 (2 * s) (x - y) * ψt y) (Icc (-3) 1) :=
      ((continuousOn_periodicGauss1D zero_lt_one).comp
        (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
        (fun _ _ ↦ ⟨h2s, trivial⟩)).mul hcont.continuousOn
    rw [← interval_split_Ioo (by norm_num : (-3 : ℝ) < -1) (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_union hdisj2 measurableSet_Ico
        (hcont_P.integrableOn_Icc.mono_set (fun y hy ↦ ⟨hy.1.le, by linarith [hy.2]⟩))
        (hcont_P.integrableOn_Icc.mono_set (fun y hy ↦ ⟨by linarith [hy.1], hy.2.le⟩)),
      integral_Ico_eq_integral_Ioo]
    have hleft : ∫ y in Ioo (-3 : ℝ) (-1), periodicGauss1D 1 (2 * s) (x - y) * ψt y =
        ∫ y in Ioo (-1 : ℝ) 1, -(periodicGauss1D 1 (2 * s) (x + y + 2 * 1) * ψ y) := by
      have hsub := integral_sub_left_eq_self (fun y ↦ (Ioo (-1 : ℝ) 1).indicator
        (fun w ↦ -(periodicGauss1D 1 (2 * s) (x + w + 2 * 1) * ψ w)) y) volume (-2 : ℝ)
      rw [integral_indicator measurableSet_Ioo] at hsub
      rw [← hsub, ← integral_indicator measurableSet_Ioo]
      congr 1; ext y
      by_cases hy : y ∈ Ioo (-3 : ℝ) (-1)
      · have hy' : -2 - y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        simp only [indicator_of_mem hy, indicator_of_mem hy']
        have hodd_y := hodd (-2 - y)
        rw [show -(-2 - y) - 2 = y by ring, honIcc (-2 - y) ⟨hy'.1.le, hy'.2.le⟩] at hodd_y
        rw [hodd_y, show x + (-2 - y) + 2 * 1 = x - y by ring]; ring
      · have hy' : -2 - y ∉ Ioo (-1 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
        simp only [indicator_of_notMem hy, indicator_of_notMem hy']
    have hright : ∫ y in Ioo (-1 : ℝ) 1, periodicGauss1D 1 (2 * s) (x - y) * ψt y =
        ∫ y in Ioo (-1 : ℝ) 1, periodicGauss1D 1 (2 * s) (x - y) * ψ y :=
      setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by rw [honIcc y ⟨hy.1.le, hy.2.le⟩]
    rw [hleft, hright, ← integral_add]
    · refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      unfold dirichlet1DKernel; ring
    · exact (((continuousOn_periodicGauss1D zero_lt_one).comp
        (continuousOn_const.prodMk
          ((continuousOn_const.add continuousOn_id).add continuousOn_const))
        (fun _ _ ↦ ⟨h2s, trivial⟩)).mul hψ_cont.continuousOn).neg.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    · exact (((continuousOn_periodicGauss1D zero_lt_one).comp
        (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
        (fun _ _ ↦ ⟨h2s, trivial⟩)).mul hψ_cont.continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  exact ⟨hcont, hbdd, hper, hodd, honIcc, hconv⟩

/-- Pointwise nonnegativity $0 \le K_a(t, x, y)$ for all $a > 0$, $t > 0$, and $x, y \in (-a, a)$,
proved via the 1D parabolic minimum principle on $[0, T] \times [-1, 1]$. -/
theorem dirichlet1DKernel_nonneg {a t x y : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hx : x ∈ Ioo (-a) a) (hy : y ∈ Ioo (-a) a) :
    0 ≤ dirichlet1DKernel a t x y := by
  suffices h1 : ∀ {s u v : ℝ}, 0 < s → u ∈ Ioo (-1 : ℝ) 1 → v ∈ Ioo (-1 : ℝ) 1 →
      0 ≤ dirichlet1DKernel 1 s u v by
    have hsc := dirichlet1DKernel_scale ha ht (x / a) (y / a)
    rw [mul_div_cancel₀ x ha.ne', mul_div_cancel₀ y ha.ne'] at hsc
    rw [hsc]
    exact mul_nonneg (inv_nonneg.mpr ha.le)
      (h1 (div_pos ht (sq_pos_of_pos ha))
        ⟨by rw [lt_div_iff₀ ha]; linarith [hx.1], by rw [div_lt_iff₀ ha]; linarith [hx.2]⟩
        ⟨by rw [lt_div_iff₀ ha]; linarith [hy.1], by rw [div_lt_iff₀ ha]; linarith [hy.2]⟩)
  intro s u v hs hu hv
  have hconv_nonneg : ∀ {ψ : ℝ → ℝ}, Continuous ψ → (∀ z, 0 ≤ ψ z) →
      (∀ z, z ∉ Ioo (-1 : ℝ) 1 → ψ z = 0) →
      0 ≤ ∫ y in Ioo (-1 : ℝ) 1, dirichlet1DKernel 1 s u y * ψ y := by
    intro ψ hψ_cont hψ_nn hψ_supp
    obtain ⟨hψt_cont, ⟨M, hM⟩, _, _, hψt_Icc, hψt_conv⟩ :=
      oddPeriodicExt_props hψ_cont hψ_supp
    set ψt : ℝ → ℝ := fun z ↦ ∑' k : ℤ, (ψ (z + 4 * (k : ℝ)) - ψ (-z - 2 + 4 * (k : ℝ)))
    let T : ℝ := s / 2
    have hT : 0 < T := half_pos hs
    let U : ℝ × ℝ → ℝ := fun q ↦ if 0 < q.1 then (TauCeti.heatKernel q.1 ⋆ ψt) q.2 else ψt q.2
    have hU_cont : ContinuousOn U (Icc 0 T ×ˢ Icc (-1) 1) := by
      intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
      rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
      · have htend := TauCeti.tendsto_heatKernel_convolution hψt_cont.aestronglyMeasurable
          (ae_of_all _ hM) (x₀ := x₀) hψt_cont.continuousAt
        rw [← nhdsWithin_univ (a := x₀), ← nhdsWithin_prod_eq] at htend
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
        obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hψt_cont.continuousAt ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t₁, x₁⟩ ⟨ht₁, _⟩ hdist ↦ ?_⟩
        rw [show U (0, x₀) = ψt x₀ by simp [U]]
        rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
        · simp only [U, lt_irrefl, ↓reduceIte]
          rw [Prod.dist_eq] at hdist
          exact hδ₂_bd ((le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _)))
        · simp only [U, ht₁_pos, ↓reduceIte]
          exact hδ₁_bd ⟨ht₁_pos, trivial⟩ (hdist.trans_le (min_le_left _ _))
      · dsimp only at ht₀_pos
        have hU_eq : EqOn U (fun q ↦ ∫ y in Ioo (-1 : ℝ) 1,
            dirichlet1DKernel 1 (2 * q.1) q.2 y * ψ y) (Ioi 0 ×ˢ univ) :=
          fun q hq ↦ by
            simp only [U, show 0 < q.1 from hq.1, ↓reduceIte]; exact hψt_conv q.1 hq.1 q.2
        have hcont_pos : ContinuousAt (fun q : ℝ × ℝ ↦
            ∫ y in Ioo (-1 : ℝ) 1, dirichlet1DKernel 1 (2 * q.1) q.2 y * ψ y) (t₀, x₀) := by
          obtain ⟨Mψ, hMψ⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1).exists_bound_of_continuousOn
            hψ_cont.continuousOn
          let s₀ : Set (ℝ × ℝ) := Ioo (t₀ / 2) (2 * t₀) ×ˢ Ioo (x₀ - 1) (x₀ + 1)
          have hs₀_nhds : s₀ ∈ 𝓝 (t₀, x₀) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
            ⟨⟨half_lt_self ht₀_pos, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          let Kbox : Set (ℝ × ℝ × ℝ) :=
            (Icc (t₀ / 2) (2 * t₀)) ×ˢ ((Icc (x₀ - 1) (x₀ + 1)) ×ˢ Icc (-1) 1)
          have hK_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
              dirichlet1DKernel 1 (2 * p.1) p.2.1 p.2.2) Kbox :=
            (continuousOn_dirichlet1DKernel zero_lt_one).comp
              ((continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd)
              (fun p hp ↦ ⟨show 0 < 2 * p.1 by have hp1 : t₀ / 2 ≤ p.1 := hp.1.1; linarith,
                trivial, trivial⟩)
          obtain ⟨MK, hMK⟩ :=
            (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
              hK_cont
          refine continuousAt_of_dominated
            (bound := fun _ ↦ max MK 0 * max Mψ 0) ?_ ?_
            (integrableOn_const measure_Ioo_lt_top.ne) ?_
          · filter_upwards [hs₀_nhds] with q hq
            have hq1 : t₀ / 2 < q.1 := hq.1.1
            have hcq : ContinuousOn (fun y ↦ dirichlet1DKernel 1 (2 * q.1) q.2 y * ψ y)
                (Icc (-1) 1) :=
              ((continuousOn_dirichlet1DKernel zero_lt_one).comp
                (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
                (fun _ _ ↦ ⟨show 0 < 2 * q.1 by linarith, trivial, trivial⟩)).mul
                  hψ_cont.continuousOn
            exact (hcq.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [hs₀_nhds] with q hq
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            rw [norm_mul]
            refine mul_le_mul ((hMK (q.1, q.2, y) ⟨⟨hq.1.1.le, hq.1.2.le⟩,
              ⟨hq.2.1.le, hq.2.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩).trans (le_max_left _ _))
              ((hMψ y ⟨hy.1.le, hy.2.le⟩).trans (le_max_left _ _))
              (norm_nonneg _) (le_max_right _ _)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
            have hopen_mem : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∈ 𝓝 (t₀, x₀) :=
              (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀_pos, trivial⟩
            exact ((continuousOn_dirichlet1DKernel zero_lt_one).comp
              ((continuousOn_const.mul continuousOn_fst).prodMk
                (continuousOn_snd.prodMk continuousOn_const))
              (fun q hq ↦ ⟨show 0 < 2 * q.1 by have hq1 : 0 < q.1 := hq.1; linarith,
                trivial, trivial⟩) |>.continuousAt hopen_mem).mul continuousAt_const
        exact (hcont_pos.congr (Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds
          ⟨ht₀_pos, trivial⟩) fun q hq ↦ (hU_eq hq).symm)).continuousWithinAt
    have hU_bdry_neg1 : ∀ t > 0, U (t, -1) = 0 := fun t ht' ↦ by
      simp only [U, ht', ↓reduceIte, hψt_conv t ht']
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
      have h0 : dirichlet1DKernel 1 (2 * t) (-1) y = 0 := by
        unfold dirichlet1DKernel
        rw [show (-1 : ℝ) + y + 2 * 1 = -(-1 - y) by ring, periodicGauss1D_neg, sub_self]
      rw [h0, zero_mul]
    have hU_bdry_pos1 : ∀ t > 0, U (t, 1) = 0 := fun t ht' ↦ by
      simp only [U, ht', ↓reduceIte, hψt_conv t ht']
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
      have h0 : dirichlet1DKernel 1 (2 * t) 1 y = 0 := by
        unfold dirichlet1DKernel
        rw [show (1 : ℝ) + y + 2 * 1 = -(1 - y) + 4 * 1 by ring,
          periodicGauss1D_add_period, periodicGauss1D_neg, sub_self]
      rw [h0, zero_mul]
    have hU_ge : ∀ ε > 0, 0 ≤ U (T, u) + ε * T := fun ε hε ↦ by
      let V : ℝ × ℝ → ℝ := fun q ↦ U q + ε * q.1
      have hV_cont : ContinuousOn V (Icc 0 T ×ˢ Icc (-1) 1) :=
        hU_cont.add (continuousOn_const.mul continuousOn_fst)
      have hne : (Icc 0 T ×ˢ Icc (-1 : ℝ) 1).Nonempty := ⟨(0, 0), ⟨le_rfl, hT.le⟩, by norm_num⟩
      obtain ⟨⟨t₁, x₁⟩, hmem₁, hmin⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hV_cont
      have hV_le : V (t₁, x₁) ≤ V (T, u) :=
        hmin ⟨⟨hT.le, le_rfl⟩, ⟨hu.1.le, hu.2.le⟩⟩
      suffices hV_nn : 0 ≤ V (t₁, x₁) from hV_nn.trans hV_le
      rcases eq_or_lt_of_le hmem₁.1.1 with rfl | ht₁_pos
      · simp only [V, U, lt_irrefl, ↓reduceIte, mul_zero, add_zero, hψt_Icc x₁ hmem₁.2]
        exact hψ_nn x₁
      · dsimp only at ht₁_pos
        rcases eq_or_lt_of_le hmem₁.2.1 with rfl | hx₁_gt
        · simp only [V, hU_bdry_neg1 t₁ ht₁_pos, zero_add]; positivity
        · rcases eq_or_lt_of_le hmem₁.2.2 with rfl | hx₁_lt
          · simp only [V, hU_bdry_pos1 t₁ ht₁_pos, zero_add]; positivity
          · dsimp only at hx₁_gt hx₁_lt
            exfalso
            have hd_t : HasDerivAt (fun r ↦ V (r, x₁))
                (Laplacian.laplacian (TauCeti.heatKernel t₁ ⋆ ψt) x₁ + ε) t₁ := by
              have h1 := TauCeti.hasDerivAt_heatKernel_convolution ht₁_pos (ae_of_all _ hM) x₁
              have h2 := (hasDerivAt_id t₁).const_mul ε
              have h3 : (fun r ↦ V (r, x₁)) =ᶠ[𝓝 t₁]
                  fun r ↦ (TauCeti.heatKernel r ⋆ ψt) x₁ + ε * r := by
                filter_upwards [Ioi_mem_nhds ht₁_pos] with r hr
                simp only [V, U, show 0 < r from hr, ↓reduceIte]
              simpa only [mul_one] using (h1.add h2).congr_of_eventuallyEq h3
            have hdt_le :
                Laplacian.laplacian (TauCeti.heatKernel t₁ ⋆ ψt) x₁ + ε ≤ 0 := by
              have hsub_le : ∀ᶠ r in 𝓝[<] t₁, (V (r, x₁) - V (t₁, x₁)) / (r - t₁) ≤ 0 := by
                filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
                have hVr : V (t₁, x₁) ≤ V (r, x₁) :=
                  hmin ⟨⟨hr.1.le, hr.2.le.trans hmem₁.1.2⟩, hmem₁.2⟩
                exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hVr) (sub_neg.mpr hr.2).le
              have htend' : Tendsto (fun r ↦ (V (r, x₁) - V (t₁, x₁)) / (r - t₁)) (𝓝[<] t₁)
                  (𝓝 (Laplacian.laplacian (TauCeti.heatKernel t₁ ⋆ ψt) x₁ + ε)) := by
                have hlim := (hasDerivAt_iff_tendsto_slope.mp hd_t).mono_left
                  (nhdsWithin_mono t₁ fun r (hr : r ∈ Iio t₁) ↦ ne_of_lt hr)
                exact hlim.congr fun r ↦ slope_def_field (fun s ↦ V (s, x₁)) t₁ r
              exact le_of_tendsto htend' hsub_le
            have hx_min : IsLocalMin (TauCeti.heatKernel t₁ ⋆ ψt) x₁ := by
              refine Filter.eventually_of_mem (Ioo_mem_nhds hx₁_gt hx₁_lt) fun x hx ↦ ?_
              have hVx : V (t₁, x₁) ≤ V (t₁, x) := hmin ⟨hmem₁.1, ⟨hx.1.le, hx.2.le⟩⟩
              simp only [V, U, ht₁_pos, ↓reduceIte] at hVx
              linarith
            have hcd2 : ContDiffAt ℝ 2 (TauCeti.heatKernel t₁ ⋆ ψt) x₁ :=
              ((TauCeti.contDiff_heatKernel_convolution ht₁_pos
                (ae_of_all _ hM)).of_le (by norm_cast)).contDiffAt
            have hlap_nn :
                0 ≤ Laplacian.laplacian (TauCeti.heatKernel t₁ ⋆ ψt) x₁ :=
              TauCeti.laplacian_nonneg_of_isLocalMin hcd2 hx_min
            linarith
    have hUT_nn : 0 ≤ U (T, u) := by
      by_contra hneg; push Not at hneg
      have := hU_ge (-U (T, u) / (2 * T)) (div_pos (neg_pos.mpr hneg) (by positivity))
      have heq : -U (T, u) / (2 * T) * T = -U (T, u) / 2 := by field_simp [hT.ne']
      linarith
    simpa only [U, hT, ↓reduceIte, hψt_conv T hT u, show 2 * T = s by dsimp [T]; ring] using hUT_nn
  by_contra hneg; push Not at hneg
  have hcont_y : ContinuousOn (fun y ↦ dirichlet1DKernel 1 s u y) (Ioo (-1 : ℝ) 1) :=
    (continuousOn_dirichlet1DKernel zero_lt_one).comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      (fun _ _ ↦ ⟨hs, trivial, trivial⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hcont_y.continuousAt (isOpen_Ioo.mem_nhds hv)) (-dirichlet1DKernel 1 s u v / 2)
    (by linarith)
  let r : ℝ := min δ (min (v + 1) (1 - v)) / 2
  have hr_pos : 0 < r := by
    have : 0 < min (v + 1) (1 - v) := lt_min (by linarith [hv.1]) (by linarith [hv.2])
    positivity
  let ψ : ℝ → ℝ := fun y ↦ max (r - |y - v|) 0
  have hψ_cont : Continuous ψ :=
    (continuous_const.sub (continuous_id.sub continuous_const).abs).max continuous_const
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦ le_max_right _ _
  have hr1 : r ≤ (v + 1) / 2 := by
    dsimp only [r]; linarith [min_le_right δ (min (v + 1) (1 - v)), min_le_left (v + 1) (1 - v)]
  have hr2 : r ≤ (1 - v) / 2 := by
    dsimp only [r]; linarith [min_le_right δ (min (v + 1) (1 - v)), min_le_right (v + 1) (1 - v)]
  have hψ_supp : ∀ y, y ∉ Ioo (-1 : ℝ) 1 → ψ y = 0 := fun y hy ↦ by
    dsimp only [ψ]
    rw [max_eq_right_iff, sub_nonpos]
    by_contra hlt; push Not at hlt
    rw [abs_lt] at hlt
    exact hy ⟨by linarith, by linarith⟩
  have hint_nn := hconv_nonneg hψ_cont hψ_nn hψ_supp
  have hint_neg : ∫ y in Ioo (-1 : ℝ) 1, dirichlet1DKernel 1 s u y * ψ y < 0 := by
    let c₀ : ℝ := dirichlet1DKernel 1 s u v / 2
    have hc₀_neg : c₀ < 0 := by dsimp [c₀]; linarith
    have hpt : ∀ y ∈ Ioo (-1 : ℝ) 1, dirichlet1DKernel 1 s u y * ψ y ≤ c₀ * ψ y := fun y _ ↦ by
      by_cases hy : |y - v| < r
      · have hdist : dist y v < δ := by
          rw [Real.dist_eq]
          exact hy.trans_le (by dsimp [r]; linarith [min_le_left δ (min (v + 1) (1 - v))])
        have hdiff := hδ hdist
        rw [Real.dist_eq, abs_lt] at hdiff
        exact mul_le_mul_of_nonneg_right (by dsimp [c₀]; linarith [hdiff.2]) (hψ_nn y)
      · have h0 : ψ y = 0 := by dsimp [ψ]; rw [max_eq_right_iff]; linarith [not_lt.mp hy]
        rw [h0, mul_zero, mul_zero]
    have hI_int : IntegrableOn (fun y ↦ dirichlet1DKernel 1 s u y * ψ y) (Ioo (-1 : ℝ) 1) volume :=
      (((continuousOn_dirichlet1DKernel zero_lt_one).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        (fun _ _ ↦ ⟨hs, trivial, trivial⟩)).mul hψ_cont.continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hψ_int : IntegrableOn ψ (Ioo (-1 : ℝ) 1) volume :=
      hψ_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hle := setIntegral_mono_on hI_int (hψ_int.const_mul c₀) measurableSet_Ioo hpt
    rw [integral_const_mul] at hle
    have hψ_pos_int : 0 < ∫ y in Ioo (-1 : ℝ) 1, ψ y := by
      have hsub : Ioo (v - r / 2) (v + r / 2) ⊆ Ioo (-1 : ℝ) 1 := fun y hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hge : ∫ y in Ioo (v - r / 2) (v + r / 2), (r / 2 : ℝ) ≤ ∫ y in Ioo (-1 : ℝ) 1, ψ y := by
        calc ∫ y in Ioo (v - r / 2) (v + r / 2), (r / 2 : ℝ)
            ≤ ∫ y in Ioo (v - r / 2) (v + r / 2), ψ y :=
              setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
                (hψ_int.mono_set hsub) measurableSet_Ioo fun y hy ↦ by
                dsimp only [ψ]; refine le_max_of_le_left ?_
                have : |y - v| < r / 2 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
                linarith
          _ ≤ ∫ y in Ioo (-1 : ℝ) 1, ψ y :=
              setIntegral_mono_set hψ_int (ae_of_all _ hψ_nn) hsub.eventuallySubset
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hge
      nlinarith
    exact hle.trans_lt (mul_neg_of_neg_of_pos hc₀_neg hψ_pos_int)
  linarith

private lemma dirichlet1DKernel_small_time_lower {δ s u v : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hu : |u| ≤ 1 - δ) (hv : |v| ≤ 1 - δ) :
    gauss1D s (u - v) * (1 - 2 * Real.exp (-2 * δ ^ 2 / s) -
      2 * (Real.exp (-6 / s) / (1 - Real.exp (-6 / s)))) ≤
      dirichlet1DKernel 1 s u v := by
  have hu1 : -1 + δ ≤ u ∧ u ≤ 1 - δ := by rw [abs_le] at hu; exact ⟨by linarith [hu.1], hu.2⟩
  have hv1 : -1 + δ ≤ v ∧ v ≤ 1 - δ := by rw [abs_le] at hv; exact ⟨by linarith [hv.1], hv.2⟩
  have hsum1 := summable_gauss1D_shift zero_lt_one hs (u - v)
  have hsum2 := summable_gauss1D_shift zero_lt_one hs (u + v + 2 * 1)
  have hpos_ge : gauss1D s (u - v) ≤ periodicGauss1D 1 s (u - v) := by
    unfold periodicGauss1D
    simpa only [Int.cast_zero, mul_zero, zero_mul, add_zero] using
      hsum1.le_tsum (0 : ℤ) (fun k _ ↦ gauss1D_nonneg _ _)
  have hterm_ratio : ∀ m : ℤ,
      gauss1D s (u + v + 2 * 1 + (4 * m : ℝ) * 1) =
        gauss1D s (u - v) *
          Real.exp (-(((u + v + 2 + 4 * (m : ℝ)) ^ 2 - (u - v) ^ 2) / (2 * s))) := fun m ↦ by
    rw [gauss1D_formula hs, gauss1D_formula hs,
      mul_assoc ((2 * Real.pi * s) ^ (-(1 : ℝ) / 2)), ← Real.exp_add]
    congr 2; field_simp [hs.ne']; ring
  have hsq0 : 4 * δ ^ 2 ≤ (u + v + 2 + 4 * ((0 : ℤ) : ℝ)) ^ 2 - (u - v) ^ 2 := by
    rw [show (u + v + 2 + 4 * ((0 : ℤ) : ℝ)) ^ 2 - (u - v) ^ 2 = 4 * (1 + u) * (1 + v) by
      push_cast; ring]
    nlinarith [hu1.1, hv1.1]
  have hsqn1 : 4 * δ ^ 2 ≤ (u + v + 2 + 4 * ((-1 : ℤ) : ℝ)) ^ 2 - (u - v) ^ 2 := by
    rw [show (u + v + 2 + 4 * ((-1 : ℤ) : ℝ)) ^ 2 - (u - v) ^ 2 = 4 * (1 - u) * (1 - v) by
      push_cast; ring]
    nlinarith [hu1.2, hv1.2]
  have hdiff : (u - v) ^ 2 ≤ 4 := by
    have : |u - v| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hu1.1, hu1.2, hv1.1, hv1.2]
    nlinarith [sq_abs (u - v)]
  have hsq_pos : ∀ j : ℕ, 1 ≤ j →
      12 * (j : ℝ) ≤ (u + v + 2 + 4 * ((j : ℤ) : ℝ)) ^ 2 - (u - v) ^ 2 := fun j hj ↦ by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hge : 4 * (j : ℝ) ≤ u + v + 2 + 4 * ((j : ℤ) : ℝ) := by
      push_cast; linarith [hu1.1, hv1.1]
    nlinarith [sq_nonneg ((j : ℝ) - 1)]
  have hsq_neg : ∀ j : ℕ, 1 ≤ j →
      12 * (j : ℝ) ≤ (u + v + 2 + 4 * ((-(j : ℤ) - 1 : ℤ) : ℝ)) ^ 2 - (u - v) ^ 2 := fun j hj ↦ by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hle : u + v + 2 + 4 * ((-(j : ℤ) - 1 : ℤ) : ℝ) ≤ -4 * (j : ℝ) := by
      push_cast; linarith [hu1.2, hv1.2]
    nlinarith [sq_nonneg ((j : ℝ) - 1)]
  have hneg_le : periodicGauss1D 1 s (u + v + 2 * 1) ≤
      gauss1D s (u - v) * (2 * Real.exp (-2 * δ ^ 2 / s) +
        2 * (Real.exp (-6 / s) / (1 - Real.exp (-6 / s)))) := by
    unfold periodicGauss1D
    set F : ℤ → ℝ := fun m ↦ gauss1D s (u + v + 2 * 1 + (4 * m : ℝ) * 1)
    have hF_sum : Summable F := hsum2
    have hnat_pos : Summable (fun n : ℕ ↦ F (n : ℤ)) :=
      (summable_int_iff_summable_nat_and_neg.mp hF_sum).1
    have hnat_neg_raw :=
      (summable_int_iff_summable_nat_and_neg.mp hF_sum).2.comp_injective Nat.succ_injective
    have hnat_neg_add : Summable (fun n : ℕ ↦ F (-((n : ℤ) + 1))) :=
      hnat_neg_raw.congr fun n ↦ by
        simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    have hnat_neg : Summable (fun n : ℕ ↦ F (-(n : ℤ) - 1)) :=
      hnat_neg_add.congr fun n ↦ by congr 1; omega
    have hsplit_int : (∑' m : ℤ, F m) =
        (∑' n : ℕ, F (n : ℤ)) + (∑' n : ℕ, F (-(n : ℤ) - 1)) := by
      rw [tsum_of_nat_of_neg_add_one hnat_pos hnat_neg_add]
      congr 1; congr 1; ext n; congr 1; omega
    rw [hsplit_int]
    have hgeom_sum : HasSum (fun n : ℕ ↦ Real.exp (-6 / s) ^ (n + 1))
        (Real.exp (-6 / s) / (1 - Real.exp (-6 / s))) := by
      have hlt : Real.exp (-6 / s) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hs, neg_div s 6])
      simpa only [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left (Real.exp (-6 / s))
    have hhalf_bound : ∀ (f : ℕ → ℤ),
        Summable (fun n : ℕ ↦ gauss1D s (u + v + 2 * 1 + (4 * (f n : ℤ) : ℝ) * 1)) →
        4 * δ ^ 2 ≤ (u + v + 2 + 4 * (f 0 : ℝ)) ^ 2 - (u - v) ^ 2 →
        (∀ n : ℕ, 12 * ((n + 1 : ℕ) : ℝ) ≤
          (u + v + 2 + 4 * (f (n + 1) : ℝ)) ^ 2 - (u - v) ^ 2) →
        (∑' n : ℕ, gauss1D s (u + v + 2 * 1 + (4 * (f n : ℤ) : ℝ) * 1)) ≤
          gauss1D s (u - v) * (Real.exp (-2 * δ ^ 2 / s) +
            Real.exp (-6 / s) / (1 - Real.exp (-6 / s))) := by
      intro f hf_sum hf0 hfn
      rw [hf_sum.tsum_eq_zero_add]
      have h0_le : gauss1D s (u + v + 2 * 1 + (4 * (f 0 : ℤ) : ℝ) * 1) ≤
          gauss1D s (u - v) * Real.exp (-2 * δ ^ 2 / s) := by
        rw [hterm_ratio (f 0)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (gauss1D_nonneg _ _)
        have := div_le_div_of_nonneg_right hf0 (by positivity : (0 : ℝ) ≤ 2 * s)
        linarith [show 4 * δ ^ 2 / (2 * s) = 2 * δ ^ 2 / s by ring,
          show -2 * δ ^ 2 / s = -(2 * δ ^ 2 / s) by ring]
      have htail_le : (∑' n : ℕ, gauss1D s (u + v + 2 * 1 + (4 * (f (n + 1) : ℤ) : ℝ) * 1)) ≤
          gauss1D s (u - v) * (Real.exp (-6 / s) / (1 - Real.exp (-6 / s))) := by
        rw [← hgeom_sum.tsum_eq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hf_sum)
          (hgeom_sum.summable.mul_left _)
        rw [hterm_ratio (f (n + 1))]
        refine mul_le_mul_of_nonneg_left ?_ (gauss1D_nonneg _ _)
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hdiv := div_le_div_of_nonneg_right (hfn n) (by positivity : (0 : ℝ) ≤ 2 * s)
        have heq : 12 * ((n + 1 : ℕ) : ℝ) / (2 * s) = ((n + 1 : ℕ) : ℝ) * (6 / s) := by ring
        linarith [show ((n + 1 : ℕ) : ℝ) * (-6 / s) = -(((n + 1 : ℕ) : ℝ) * (6 / s)) by ring]
      linarith
    have hb1 := hhalf_bound (fun n : ℕ ↦ (n : ℤ)) hnat_pos hsq0
      (fun n ↦ hsq_pos (n + 1) (Nat.succ_pos n))
    have hb2 := hhalf_bound (fun n : ℕ ↦ -(n : ℤ) - 1) hnat_neg (by simpa using hsqn1)
      (fun n ↦ hsq_neg (n + 1) (Nat.succ_pos n))
    dsimp only [F]
    linarith
  unfold dirichlet1DKernel
  linarith

private lemma exp_neg_two_lt_fifth : Real.exp (-2 : ℝ) < 1 / 5 := by
  have he := Real.exp_one_gt_d9
  have hsq : (5 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith

private lemma exp_neg_six_lt_hundredth : Real.exp (-6 : ℝ) < 1 / 100 := by
  have he := Real.exp_one_gt_d9
  have h3 : (10 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]; nlinarith
  have h6 : (100 : ℝ) < Real.exp 6 := by
    rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add]; nlinarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith

/-- Explicit positive lower bound for `dirichlet1DKernel 1 (1 / 4)` on $[-1/2, 1/2]^2$. -/
theorem exists_dirichlet1DKernel_quarter_lower :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      c₁ ≤ dirichlet1DKernel 1 (1 / 4) u v := by
  have h1 : Real.exp (-2 : ℝ) < 1 / 5 := exp_neg_two_lt_fifth
  have h2 : Real.exp (-24 : ℝ) < 1 / 100 :=
    (Real.exp_lt_exp.mpr (by norm_num : (-24 : ℝ) < -6)).trans exp_neg_six_lt_hundredth
  have hfactor : (1 / 2 : ℝ) ≤ 1 - 2 * Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / (1 / 4)) -
      2 * (Real.exp (-6 / (1 / 4 : ℝ)) / (1 - Real.exp (-6 / (1 / 4 : ℝ)))) := by
    rw [show -2 * (1 / 2 : ℝ) ^ 2 / (1 / 4) = -2 by norm_num,
      show -6 / (1 / 4 : ℝ) = -24 by norm_num]
    have hdiv : Real.exp (-24) / (1 - Real.exp (-24)) < 1 / 50 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  refine ⟨(1 / 2) * gauss1D (1 / 4) 1, mul_pos (by norm_num) (gauss1D_pos (by norm_num) 1),
    fun u hu v hv ↦ ?_⟩
  have hlo := dirichlet1DKernel_small_time_lower (δ := 1 / 2) (s := 1 / 4) (u := u) (v := v)
    (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hg_ge : gauss1D (1 / 4) 1 ≤ gauss1D (1 / 4) (u - v) :=
    gauss1D_le_of_abs_le (by norm_num) (by
      rw [abs_of_pos zero_lt_one, abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2])
  calc (1 / 2) * gauss1D (1 / 4) 1
      ≤ (1 / 2) * gauss1D (1 / 4) (u - v) := mul_le_mul_of_nonneg_left hg_ge (by norm_num)
    _ = gauss1D (1 / 4) (u - v) * (1 / 2) := mul_comm _ _
    _ ≤ gauss1D (1 / 4) (u - v) * (1 - 2 * Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / (1 / 4)) -
          2 * (Real.exp (-6 / (1 / 4 : ℝ)) / (1 - Real.exp (-6 / (1 / 4 : ℝ))))) :=
        mul_le_mul_of_nonneg_left hfactor (gauss1D_nonneg _ _)
    _ ≤ dirichlet1DKernel 1 (1 / 4) u v := hlo

/-- Strict positivity $0 < K_a(t, x, y)$ for all $a > 0$, $t > 0$, and $x, y \in (-a, a)$. -/
theorem dirichlet1DKernel_pos {a t x y : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hx : x ∈ Ioo (-a) a) (hy : y ∈ Ioo (-a) a) :
    0 < dirichlet1DKernel a t x y := by
  suffices h1 : ∀ {s u v : ℝ}, 0 < s → u ∈ Ioo (-1 : ℝ) 1 → v ∈ Ioo (-1 : ℝ) 1 →
      0 < dirichlet1DKernel 1 s u v by
    have hsc := dirichlet1DKernel_scale ha ht (x / a) (y / a)
    rw [mul_div_cancel₀ x ha.ne', mul_div_cancel₀ y ha.ne'] at hsc
    rw [hsc]
    exact mul_pos (inv_pos.mpr ha)
      (h1 (div_pos ht (sq_pos_of_pos ha))
        ⟨by rw [lt_div_iff₀ ha]; linarith [hx.1], by rw [div_lt_iff₀ ha]; linarith [hx.2]⟩
        ⟨by rw [lt_div_iff₀ ha]; linarith [hy.1], by rw [div_lt_iff₀ ha]; linarith [hy.2]⟩)
  intro s u v hs hu hv
  let δ : ℝ := min (1 - |u|) (1 - |v|) / 2
  have hδ_def : δ = min (1 - |u|) (1 - |v|) / 2 := rfl
  have hδ_pos : 0 < δ := by
    have h1 : |u| < 1 := abs_lt.mpr hu
    have h2 : |v| < 1 := abs_lt.mpr hv
    positivity
  have hδ_lt1 : δ < 1 := by
    have hle : min (1 - |u|) (1 - |v|) ≤ 1 := (min_le_left _ _).trans (by linarith [abs_nonneg u])
    linarith
  let s₀ : ℝ := min (δ ^ 2) 1
  have hs₀_pos : 0 < s₀ := lt_min (sq_pos_of_pos hδ_pos) zero_lt_one
  have hs₀ : ∀ r ∈ Ioc 0 s₀, ∀ w₁ ∈ Icc (-1 + δ) (1 - δ),
      ∀ w₂ ∈ Icc (-1 + δ) (1 - δ), 0 < dirichlet1DKernel 1 r w₁ w₂ := fun r hr w₁ hw₁ w₂ hw₂ ↦ by
    have hlo := dirichlet1DKernel_small_time_lower hδ_pos hr.1
      (abs_le.mpr ⟨by linarith [hw₁.1], hw₁.2⟩) (abs_le.mpr ⟨by linarith [hw₂.1], hw₂.2⟩)
    have hr1 : r ≤ δ ^ 2 := hr.2.trans (min_le_left _ _)
    have hr2 : r ≤ 1 := hr.2.trans (min_le_right _ _)
    have he1 : Real.exp (-2 * δ ^ 2 / r) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ hr.1).mpr (by nlinarith))
    have he2 : Real.exp (-6 / r) ≤ Real.exp (-6) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ hr.1).mpr (by linarith))
    have h2v := exp_neg_two_lt_fifth
    have h6v := exp_neg_six_lt_hundredth
    have hfac : 0 < 1 - 2 * Real.exp (-2 * δ ^ 2 / r) -
        2 * (Real.exp (-6 / r) / (1 - Real.exp (-6 / r))) := by
      have hdiv : Real.exp (-6 / r) / (1 - Real.exp (-6 / r)) < 1 / 50 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    exact (mul_pos (gauss1D_pos hr.1 _) hfac).trans_le hlo
  obtain ⟨n, hn⟩ := exists_nat_gt (s / s₀)
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  let dt : ℝ := s / (n + 1 : ℕ)
  have hdt_pos : 0 < dt := div_pos hs hn_pos
  have hdt_le : dt ≤ s₀ := by
    rw [div_le_iff₀ hn_pos]
    have h1 : s < (n : ℝ) * s₀ := (div_lt_iff₀ hs₀_pos).mp hn
    push_cast; nlinarith
  have hrec : ∀ k : ℕ, 1 ≤ k → ∀ w₁ ∈ Icc (-1 + δ) (1 - δ), ∀ w₂ ∈ Icc (-1 + δ) (1 - δ),
      0 < dirichlet1DKernel 1 ((k : ℝ) * dt) w₁ w₂ := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
        rcases eq_or_ne m 0 with rfl | hm0
        · intro w₁ hw₁ w₂ hw₂
          simpa using hs₀ dt ⟨hdt_pos, hdt_le⟩ w₁ hw₁ w₂ hw₂
        · intro w₁ hw₁ w₂ hw₂
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hm_pos : 0 < (m : ℝ) * dt := mul_pos (by exact_mod_cast hm1) hdt_pos
          rw [Nat.cast_succ, add_mul, one_mul,
            ← dirichlet1DKernel_chapmanKolmogorov zero_lt_one hm_pos hdt_pos w₁ w₂]
          have hsub : Ioo (-1 + δ) (1 - δ) ⊆ Ioo (-1 : ℝ) 1 :=
            fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
          have hcont_K : ContinuousOn
              (fun z ↦ dirichlet1DKernel 1 ((m : ℝ) * dt) w₁ z * dirichlet1DKernel 1 dt z w₂)
              (Icc (-1) 1) :=
            ((continuousOn_dirichlet1DKernel zero_lt_one).comp
              (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
              (fun _ _ ↦ ⟨hm_pos, trivial, trivial⟩)).mul
              ((continuousOn_dirichlet1DKernel zero_lt_one).comp
                (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
                (fun _ _ ↦ ⟨hdt_pos, trivial, trivial⟩))
          have hint_full : IntegrableOn
              (fun z ↦ dirichlet1DKernel 1 ((m : ℝ) * dt) w₁ z * dirichlet1DKernel 1 dt z w₂)
              (Ioo (-1 : ℝ) 1) volume := hcont_K.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          have hge := setIntegral_mono_set hint_full
            (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
              mul_nonneg (dirichlet1DKernel_nonneg zero_lt_one hm_pos
                ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ hz)
                (dirichlet1DKernel_nonneg zero_lt_one hdt_pos hz
                  ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩))
            hsub.eventuallySubset
          refine lt_of_lt_of_le ?_ hge
          have hne : (Ioo (-1 + δ) (1 - δ)).Nonempty := ⟨0, by linarith, by linarith⟩
          exact (setIntegral_pos_iff_support_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
              (mul_pos (ih hm1 w₁ hw₁ z ⟨hz.1.le, hz.2.le⟩)
                (hs₀ dt ⟨hdt_pos, hdt_le⟩ z ⟨hz.1.le, hz.2.le⟩ w₂ hw₂)).le)
            (hint_full.mono_set hsub)).mpr (by
              have hsupp : Ioo (-1 + δ) (1 - δ) ⊆ Function.support
                  (fun z ↦ dirichlet1DKernel 1 ((m : ℝ) * dt) w₁ z * dirichlet1DKernel 1 dt z w₂) :=
                fun z hz ↦ (mul_pos (ih hm1 w₁ hw₁ z ⟨hz.1.le, hz.2.le⟩)
                  (hs₀ dt ⟨hdt_pos, hdt_le⟩ z ⟨hz.1.le, hz.2.le⟩ w₂ hw₂)).ne'
              rw [inter_eq_right.mpr hsupp]
              exact isOpen_Ioo.measure_pos volume hne)
  have hu_mem : u ∈ Icc (-1 + δ) (1 - δ) := by
    have hle : δ ≤ 1 - |u| := by linarith [min_le_left (1 - |u|) (1 - |v|), hδ_pos]
    exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  have hv_mem : v ∈ Icc (-1 + δ) (1 - δ) := by
    have hle : δ ≤ 1 - |v| := by linarith [min_le_right (1 - |u|) (1 - |v|), hδ_pos]
    exact ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩
  have heq : ((n + 1 : ℕ) : ℝ) * dt = s := by dsimp [dt]; field_simp [hn_pos.ne']
  simpa only [heq] using hrec (n + 1) (Nat.succ_pos n) u hu_mem v hv_mem

end OneDimDirichletKernel

end ProbabilityTheory
