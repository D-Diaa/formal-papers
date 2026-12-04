module

public import PaperLib.Analysis.PDE.ParabolicBMO.PropagatorPositivity

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chapman–Kolmogorov Semigroup Identity and Mild-Solution Representation

For the whole-space linear parabolic potential propagator
`PaperLib.ParabolicBMO.dampedHeatPropagator` of `∂ₜ w - ν Δ w + a(t, x) w = 0`, this module proves
the termwise and summed Chapman–Kolmogorov semigroup identities across intermediate times
`s < r₀ < t` and establishes the integral representation
`u t x = ∫ y, dampedHeatPropagator ν a t x s y * u s y` for bounded mild solutions.

## Main declarations

* `PaperLib.ParabolicBMO.propagatorTerm_chapman_kolmogorov`: Cauchy-convolution identity for
  Volterra Dyson iterates across an intermediate time `r₀ ∈ (s, t)`.
* `PaperLib.ParabolicBMO.dampedHeatPropagator_chapman_kolmogorov`: Chapman–Kolmogorov semigroup
  identity `Γ(t, x; s, y) = ∫ z, Γ(t, x; r₀, z) * Γ(r₀, z; s, y)`.
* `PaperLib.ParabolicBMO.mild_eq_integral_dampedHeatPropagator`: integral representation of bounded
  mild solutions on `(s, t]`.
-/

public section

noncomputable section

namespace PaperLib.ParabolicBMO

open Filter MeasureTheory Real Set
open scoped Convolution ENNReal RealInnerProductSpace Topology

private lemma heatKernel_convolution_eq_integral {d : ℕ} (τ : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.heatKernel τ ⋆ g) x = ∫ y, TauCeti.heatKernel τ (x - y) * g y := by
  rw [convolution_lsmul_swap]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [mul_comm]

private lemma continuous_integrableOn_Ioo {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) :
    IntegrableOn f (Set.Ioo s t) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrableOn_const_Ioo (C s t : ℝ) :
    IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioo s t) :=
  continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma hasDerivAt_pow_div_factorial (M s : ℝ) (k : ℕ) (r : ℝ) :
    HasDerivAt (fun r ↦ (M * (r - s)) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) r := by
  have hd : HasDerivAt (fun r ↦ M * (r - s)) M r := by
    simpa using ((hasDerivAt_id r).sub_const s).const_mul M
  refine ((hd.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]

private lemma integral_Ioo_pow_div_factorial (M : ℝ) {s t : ℝ} (hst : s ≤ t) (k : ℕ) :
    (∫ r in Set.Ioo s t, M * ((M * (r - s)) ^ k / (k.factorial : ℝ))) =
      (M * (t - s)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_pow_div_factorial M s k r)
      ((continuous_const.mul
        (((continuous_const.mul (continuous_id.sub continuous_const)).pow k).div_const
          _)).intervalIntegrable s t)]
  simp


private lemma nonneg_of_abs_le_on_Ioo {d : ℕ} {M s t : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M) :
    0 ≤ M :=
  (abs_nonneg _).trans (haM ((s + t) / 2) ⟨by linarith, by linarith⟩ 0)

private lemma setIntegral_Ioo_split {s r₀ t : ℝ} {f : ℝ → ℝ}
    (hsr₀ : s < r₀) (hr₀t : r₀ < t) (hf : IntegrableOn f (Set.Ioo s t)) :
    (∫ r in Set.Ioo s t, f r) =
      (∫ r in Set.Ioo s r₀, f r) + ∫ r in Set.Ioo r₀ t, f r := by
  have hst : s < t := hsr₀.trans hr₀t
  have hi₁ : IntervalIntegrable f volume s r₀ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hsr₀.le).mpr
      (hf.mono_set (Ioo_subset_Ioo_right hr₀t.le))
  have hi₂ : IntervalIntegrable f volume r₀ t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr₀t.le).mpr
      (hf.mono_set (Ioo_subset_Ioo_left hsr₀.le))
  rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hst.le,
    ← intervalIntegral.integral_of_le hsr₀.le, ← intervalIntegral.integral_of_le hr₀t.le,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]


private lemma measurable_heatKernel_uncurry {d : ℕ} :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 p.2 := by
  have h : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel p.1 p.2) =
      fun p ↦ (4 * π * p.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * p.1)) :=
    funext fun p ↦ TauCeti.heatKernel_apply p.1 p.2
  rw [h]
  fun_prop

private lemma measurable_heatKernel_sub {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} {u v : α → EuclideanSpace ℝ (Fin d)} (ν : ℝ)
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a ↦ TauCeti.heatKernel (ν * (f a - g a)) (u a - v a) :=
  measurable_heatKernel_uncurry.comp ((measurable_const.mul (hf.sub hg)).prodMk (hu.sub hv))


/-! ### Chapman–Kolmogorov semigroup identity -/

section ChapmanKolmogorov

private lemma propagatorTerm_chapman_part1 {d : ℕ} {ν M t r₀ s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hsr₀ : s < r₀) (hr₀t : r₀ < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    -(∫ r in Set.Ioo s r₀, ∫ w,
        TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w * propagatorTerm ν a n r w s y) =
      ∫ z, propagatorTerm ν a 0 t x r₀ z * propagatorTerm ν a (n + 1) r₀ z s y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hst : s < t := hsr₀.trans hr₀t
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  let φ : ℝ → E → ℝ := fun r w ↦ a r w * propagatorTerm ν a n r w s y
  have hφ_meas : Measurable (Function.uncurry φ) :=
    ha.fun_mul ((measurable_propagatorTerm ha n).comp
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const))))
  set C₁ : ℝ := M * ((M * (r₀ - s)) ^ n / (n.factorial : ℝ))
  have hφ_bdd : ∀ r ∈ Set.Ioo s r₀, ∀ w : E,
      |φ r w| ≤ C₁ * TauCeti.heatKernel (ν * (r - s)) (w - y) := by
    intro r hr w
    rw [abs_mul]
    have h1 := haM r ⟨hr.1, hr.2.trans hr₀t⟩ w
    have h2 := abs_propagatorTerm_le hν hr.1
      (fun σ hσ u ↦ haM σ ⟨hσ.1, hσ.2.trans (hr.2.trans hr₀t)⟩ u) n w y
    have hpow_le : (M * (r - s)) ^ n / (n.factorial : ℝ) ≤
        (M * (r₀ - s)) ^ n / (n.factorial : ℝ) := by
      have hr_nn : 0 ≤ M * (r - s) := mul_nonneg hM (sub_pos.mpr hr.1).le
      have hr₀_le : M * (r - s) ≤ M * (r₀ - s) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le s) hM
      gcongr
    calc |a r w| * |propagatorTerm ν a n r w s y|
        ≤ M * (((M * (r - s)) ^ n / (n.factorial : ℝ)) *
            TauCeti.heatKernel (ν * (r - s)) (w - y)) :=
          mul_le_mul h1 h2 (abs_nonneg _) hM
      _ ≤ M * (((M * (r₀ - s)) ^ n / (n.factorial : ℝ)) *
            TauCeti.heatKernel (ν * (r - s)) (w - y)) := by
          have hr_nn : 0 ≤ M * (r - s) := mul_nonneg hM (sub_pos.mpr hr.1).le
          have hr₀_le : M * (r - s) ≤ M * (r₀ - s) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le s) hM
          gcongr
          exact (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (w - y)).le
      _ = C₁ * TauCeti.heatKernel (ν * (r - s)) (w - y) := by simp only [C₁]; ring
  have hcol := heatKernel_volterra_collapse hν hsr₀ hr₀t hφ_meas hφ_bdd x
  have hrhs_eq :
      (∫ z : E, propagatorTerm ν a 0 t x r₀ z * propagatorTerm ν a (n + 1) r₀ z s y) =
        -(∫ z : E, TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
          ∫ r in Set.Ioo s r₀, ∫ w : E,
            TauCeti.heatKernel (ν * (r₀ - r)) (z - w) * φ r w) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    change propagatorTerm ν a 0 t x r₀ z * propagatorTerm ν a (n + 1) r₀ z s y = _
    rw [propagatorTerm_zero_of_lt ν a hr₀t, propagatorTerm_succ_of_lt ν a n hsr₀, mul_neg]
    dsimp only [φ]
    congr 1
    refine congrArg (TauCeti.heatKernel (ν * (t - r₀)) (x - z) * ·) ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦
      integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    ring
  rw [hrhs_eq, hcol]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only [φ]
  ring

private lemma propagatorTerm_chapman_part2_term {d : ℕ} {ν M t r₀ s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hsr₀ : s < r₀) (hr₀t : r₀ < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (m k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    -(∫ r in Set.Ioo r₀ t, ∫ w,
        TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
          ∫ z, propagatorTerm ν a m r w r₀ z * propagatorTerm ν a k r₀ z s y) =
      ∫ z, propagatorTerm ν a (m + 1) t x r₀ z * propagatorTerm ν a k r₀ z s y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hst : s < t := hsr₀.trans hr₀t
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  set Dk : ℝ := M * ((M * (t - r₀)) ^ m / (m.factorial : ℝ)) *
    ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))
  have hDk : 0 ≤ Dk := by positivity
  have h_swap_wz : ∀ r ∈ Set.Ioo r₀ t,
      (∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
          ∫ z : E, propagatorTerm ν a m r w r₀ z * propagatorTerm ν a k r₀ z s y) =
        ∫ z : E, (∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
          propagatorTerm ν a m r w r₀ z) * propagatorTerm ν a k r₀ z s y := by
    intro r hr
    let G : E × E → ℝ := fun wz ↦
      TauCeti.heatKernel (ν * (t - r)) (x - wz.1) * a r wz.1 *
        (propagatorTerm ν a m r wz.1 r₀ wz.2 * propagatorTerm ν a k r₀ wz.2 s y)
    have hG_meas : Measurable G :=
      (((measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
        measurable_fst).fun_mul (ha.comp (measurable_const.prodMk measurable_fst))).fun_mul
        (((measurable_propagatorTerm ha m).comp
          (measurable_const.prodMk (measurable_fst.prodMk
            (measurable_const.prodMk measurable_snd)))).fun_mul
          ((measurable_propagatorTerm ha k).comp
            (measurable_const.prodMk (measurable_snd.prodMk
              (measurable_const.prodMk measurable_const))))))
    have hG_int : Integrable G (volume.prod volume) := by
      rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
      · have hmaj_w := (integrable_heatKernel_mul_heatKernel hν hr.1 hr.2 x z).const_mul
          (M * ((M * (r - r₀)) ^ m / (m.factorial : ℝ)) *
            |propagatorTerm ν a k r₀ z s y|)
        refine hmaj_w.mono' (hG_meas.comp measurable_prodMk_right).aestronglyMeasurable
          (ae_of_all _ fun w ↦ ?_)
        have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - w)
        rw [Real.norm_eq_abs]
        dsimp only [G]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hKpos]
        have h1 : TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| ≤
            TauCeti.heatKernel (ν * (t - r)) (x - w) * M :=
          mul_le_mul_of_nonneg_left (haM r ⟨hsr₀.trans hr.1, hr.2⟩ w) hKpos.le
        have h2 := abs_propagatorTerm_le hν hr.1
          (fun σ hσ u ↦ haM σ ⟨hsr₀.trans hσ.1, hσ.2.trans hr.2⟩ u) m w z
        have h12 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
        have h123 := mul_le_mul_of_nonneg_right h12 (abs_nonneg (propagatorTerm ν a k r₀ z s y))
        change TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| *
          (|propagatorTerm ν a m r w r₀ z| * |propagatorTerm ν a k r₀ z s y|) ≤ _
        exact (le_of_eq (by ring)).trans (h123.trans (le_of_eq (by ring)))
      · have hmaj_z := (integrable_heatKernel_mul_heatKernel hν hsr₀ hr₀t x y).const_mul Dk
        refine hmaj_z.mono'
          (hG_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hmaj_w := (integrable_heatKernel_mul_heatKernel hν hr.1 hr.2 x z).const_mul
          (M * ((M * (t - r₀)) ^ m / (m.factorial : ℝ)) *
            (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
              TauCeti.heatKernel (ν * (r₀ - s)) (z - y)))
        have hGz_int : Integrable (fun w : E ↦ G (w, z)) := by
          have hmaj_w0 := (integrable_heatKernel_mul_heatKernel hν hr.1 hr.2 x z).const_mul
            (M * ((M * (r - r₀)) ^ m / (m.factorial : ℝ)) *
              |propagatorTerm ν a k r₀ z s y|)
          refine hmaj_w0.mono' (hG_meas.comp measurable_prodMk_right).aestronglyMeasurable
            (ae_of_all _ fun w ↦ ?_)
          have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - w)
          rw [Real.norm_eq_abs]
          dsimp only [G]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| ≤
              TauCeti.heatKernel (ν * (t - r)) (x - w) * M :=
            mul_le_mul_of_nonneg_left (haM r ⟨hsr₀.trans hr.1, hr.2⟩ w) hKpos.le
          have h2 := abs_propagatorTerm_le hν hr.1
            (fun σ hσ u ↦ haM σ ⟨hsr₀.trans hσ.1, hσ.2.trans hr.2⟩ u) m w z
          have h12 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
          have h123 := mul_le_mul_of_nonneg_right h12 (abs_nonneg (propagatorTerm ν a k r₀ z s y))
          change TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| *
            (|propagatorTerm ν a m r w r₀ z| * |propagatorTerm ν a k r₀ z s y|) ≤ _
          exact (le_of_eq (by ring)).trans (h123.trans (le_of_eq (by ring)))
        refine (integral_mono hGz_int.norm hmaj_w (fun w ↦ ?_)).trans_eq ?_
        · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - w)
          rw [Real.norm_eq_abs]
          dsimp only [G]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| ≤
              TauCeti.heatKernel (ν * (t - r)) (x - w) * M :=
            mul_le_mul_of_nonneg_left (haM r ⟨hsr₀.trans hr.1, hr.2⟩ w) hKpos.le
          have h2 : |propagatorTerm ν a m r w r₀ z| ≤
              ((M * (t - r₀)) ^ m / (m.factorial : ℝ)) *
                TauCeti.heatKernel (ν * (r - r₀)) (w - z) := by
            refine (abs_propagatorTerm_le hν hr.1
              (fun σ hσ u ↦ haM σ ⟨hsr₀.trans hσ.1, hσ.2.trans hr.2⟩ u) m w z).trans ?_
            have hr_nn : 0 ≤ M * (r - r₀) := mul_nonneg hM (sub_pos.mpr hr.1).le
            have hr_le : M * (r - r₀) ≤ M * (t - r₀) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le r₀) hM
            gcongr
            exact (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (w - z)).le
          have h3 := abs_propagatorTerm_le hν hsr₀
            (fun σ hσ u ↦ haM σ ⟨hσ.1, hσ.2.trans hr₀t⟩ u) k z y
          have h12 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
          have h123 := mul_le_mul h12 h3 (abs_nonneg _)
            (mul_nonneg (mul_nonneg hKpos.le hM)
              (mul_nonneg (by positivity)
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (w - z)).le))
          change TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| *
            (|propagatorTerm ν a m r w r₀ z| * |propagatorTerm ν a k r₀ z s y|) ≤ _
          exact (le_of_eq (by ring)).trans (h123.trans (le_of_eq (by ring)))
        · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hr.1 hr.2 x z]
          simp only [Dk]; ring
    calc (∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
            ∫ z : E, propagatorTerm ν a m r w r₀ z * propagatorTerm ν a k r₀ z s y)
        = ∫ w : E, ∫ z : E, G (w, z) := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          simp only [G, ← integral_const_mul]
      _ = ∫ z : E, ∫ w : E, G (w, z) := integral_integral_swap hG_int
      _ = ∫ z : E, (∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
            propagatorTerm ν a m r w r₀ z) * propagatorTerm ν a k r₀ z s y := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [← integral_mul_const (propagatorTerm ν a k r₀ z s y)]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          simp only [G]; ring
  let μr : Measure ℝ := volume.restrict (Set.Ioo r₀ t)
  let B_fn : ℝ × E → ℝ := fun rz ↦
    (∫ w : E, TauCeti.heatKernel (ν * (t - rz.1)) (x - w) * a rz.1 w *
      propagatorTerm ν a m rz.1 w r₀ rz.2) *
    propagatorTerm ν a k r₀ rz.2 s y
  have hB_meas : Measurable B_fn := by
    let Q := (ℝ × E) × E
    have h_in : Measurable fun q : Q ↦
        TauCeti.heatKernel (ν * (t - q.1.1)) (x - q.2) * a q.1.1 q.2 *
          propagatorTerm ν a m q.1.1 q.2 r₀ q.1.2 :=
      ((measurable_heatKernel_sub ν measurable_const (measurable_fst.comp measurable_fst)
        measurable_const measurable_snd).fun_mul
        (ha.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).fun_mul
        ((measurable_propagatorTerm ha m).comp
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_const.prodMk
              (measurable_snd.comp measurable_fst)))))
    exact (h_in.stronglyMeasurable.integral_prod_right').measurable.fun_mul
      ((measurable_propagatorTerm ha k).comp
        (measurable_const.prodMk (measurable_snd.prodMk
          (measurable_const.prodMk measurable_const))))
  have hB_pt : ∀ r ∈ Set.Ioo r₀ t, ∀ z : E,
      ‖B_fn (r, z)‖ ≤ Dk * (TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
        TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by
    intro r hr z
    rw [Real.norm_eq_abs, abs_mul]
    have h_w_le : |∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
          propagatorTerm ν a m r w r₀ z| ≤
        (M * ((M * (t - r₀)) ^ m / (m.factorial : ℝ))) *
          TauCeti.heatKernel (ν * (t - r₀)) (x - z) := by
      rw [← Real.norm_eq_abs]
      have hmaj_w := (integrable_heatKernel_mul_heatKernel hν hr.1 hr.2 x z).const_mul
        (M * ((M * (t - r₀)) ^ m / (m.factorial : ℝ)))
      refine (norm_integral_le_of_norm_le hmaj_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
      · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - w)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
        have h1 : TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| ≤
            TauCeti.heatKernel (ν * (t - r)) (x - w) * M :=
          mul_le_mul_of_nonneg_left (haM r ⟨hsr₀.trans hr.1, hr.2⟩ w) hKpos.le
        have h2 : |propagatorTerm ν a m r w r₀ z| ≤
            ((M * (t - r₀)) ^ m / (m.factorial : ℝ)) *
              TauCeti.heatKernel (ν * (r - r₀)) (w - z) := by
          refine (abs_propagatorTerm_le hν hr.1
            (fun σ hσ u ↦ haM σ ⟨hsr₀.trans hσ.1, hσ.2.trans hr.2⟩ u) m w z).trans ?_
          have hr_nn : 0 ≤ M * (r - r₀) := mul_nonneg hM (sub_pos.mpr hr.1).le
          have hr_le : M * (r - r₀) ≤ M * (t - r₀) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le r₀) hM
          gcongr
          exact (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (w - z)).le
        have h12 := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
        exact h12.trans_eq (by ring)
      · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hr.1 hr.2 x z]
    have h_z_le := abs_propagatorTerm_le hν hsr₀
      (fun σ hσ u ↦ haM σ ⟨hσ.1, hσ.2.trans hr₀t⟩ u) k z y
    calc |∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
            propagatorTerm ν a m r w r₀ z| * |propagatorTerm ν a k r₀ z s y|
        ≤ ((M * ((M * (t - r₀)) ^ m / (m.factorial : ℝ))) *
            TauCeti.heatKernel (ν * (t - r₀)) (x - z)) *
          (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
            TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) :=
          mul_le_mul h_w_le h_z_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg hM (by positivity))
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr₀t)) (x - z)).le)
      _ = Dk * (TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
            TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by simp only [Dk]; ring
  have hB_int : Integrable B_fn (μr.prod volume) := by
    rw [integrable_prod_iff hB_meas.aestronglyMeasurable]
    have hmaj_z := (integrable_heatKernel_mul_heatKernel hν hsr₀ hr₀t x y).const_mul Dk
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hmaj_z.mono' (hB_meas.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ (hB_pt r hr))
    · refine (integrableOn_const_Ioo (Dk * TauCeti.heatKernel (ν * (t - s)) (x - y)) r₀ t).mono'
        (hB_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hBr_int : Integrable (fun z : E ↦ B_fn (r, z)) :=
        hmaj_z.mono' (hB_meas.comp measurable_prodMk_left).aestronglyMeasurable
          (ae_of_all _ (hB_pt r hr))
      refine (integral_mono hBr_int.norm hmaj_z (hB_pt r hr)).trans_eq ?_
      rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hsr₀ hr₀t x y]
  rw [setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ h_swap_wz r hr)]
  change -(∫ r : ℝ, ∫ z : E, B_fn (r, z) ∂volume ∂μr) = _
  rw [integral_integral_swap hB_int, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  change -(∫ r : ℝ, (∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
    propagatorTerm ν a m r w r₀ z) * propagatorTerm ν a k r₀ z s y ∂μr) = _
  rw [integral_mul_const, ← neg_mul]
  congr 1
  exact (propagatorTerm_succ_of_lt ν a m hr₀t x z).symm

/-- **Order-by-order Chapman–Kolmogorov identity** for the Volterra Dyson iterates across an
intermediate time `s < r₀ < t`. -/
theorem propagatorTerm_chapman_kolmogorov {d : ℕ} {ν M t r₀ s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hsr₀ : s < r₀) (hr₀t : r₀ < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    propagatorTerm ν a n t x s y =
      ∑ k ∈ Finset.range (n + 1), ∫ z,
        propagatorTerm ν a (n - k) t x r₀ z * propagatorTerm ν a k r₀ z s y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hst : s < t := hsr₀.trans hr₀t
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  induction n generalizing t x with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_zero]
    refine Eq.trans (propagatorTerm_zero_of_lt ν a hst x y) ?_
    rw [← integral_heatKernel_mul_heatKernel hν hsr₀ hr₀t x y]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    change TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
      TauCeti.heatKernel (ν * (r₀ - s)) (z - y) =
      propagatorTerm ν a 0 t x r₀ z * propagatorTerm ν a 0 r₀ z s y
    rw [propagatorTerm_zero_of_lt ν a hr₀t x z, propagatorTerm_zero_of_lt ν a hsr₀ z y]
  | succ n ih =>
    have hst' : s < t := hsr₀.trans hr₀t
    rw [propagatorTerm_succ_of_lt ν a n hst']
    let h_slice : ℝ → ℝ := fun r ↦ ∫ w : E,
      TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w * propagatorTerm ν a n r w s y
    have hh_meas : Measurable h_slice := by
      have hm : Measurable fun p : ℝ × E ↦
          TauCeti.heatKernel (ν * (t - p.1)) (x - p.2) * a p.1 p.2 *
            propagatorTerm ν a n p.1 p.2 s y :=
        ((measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
          measurable_snd).fun_mul ha).fun_mul
          ((measurable_propagatorTerm ha n).comp
            (measurable_fst.prodMk (measurable_snd.prodMk
              (measurable_const.prodMk measurable_const))))
      exact (hm.stronglyMeasurable.integral_prod_right').measurable
    have hh_int : IntegrableOn h_slice (Set.Ioo s t) := by
      have hg_cont : Continuous fun r : ℝ ↦
          (M * ((M * (r - s)) ^ n / (n.factorial : ℝ))) *
            TauCeti.heatKernel (ν * (t - s)) (x - y) := by fun_prop
      refine (continuous_integrableOn_Ioo hg_cont s t).mono' hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      set c : ℝ := M * ((M * (r - s)) ^ n / (n.factorial : ℝ))
      have hmaj := (integrable_heatKernel_mul_heatKernel hν hr.1 hr.2 x y).const_mul c
      refine (norm_integral_le_of_norm_le hmaj (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
      · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - w)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
        have h1 : TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| ≤
            TauCeti.heatKernel (ν * (t - r)) (x - w) * M :=
          mul_le_mul_of_nonneg_left (haM r hr w) hKpos.le
        have h2 := abs_propagatorTerm_le hν hr.1
          (fun σ hσ u ↦ haM σ ⟨hσ.1, hσ.2.trans hr.2⟩ u) n w y
        calc TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| *
                |propagatorTerm ν a n r w s y|
            ≤ (TauCeti.heatKernel (ν * (t - r)) (x - w) * M) *
                (((M * (r - s)) ^ n / (n.factorial : ℝ)) *
                  TauCeti.heatKernel (ν * (r - s)) (w - y)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
          _ = c * (TauCeti.heatKernel (ν * (t - r)) (x - w) *
                TauCeti.heatKernel (ν * (r - s)) (w - y)) := by simp only [c]; ring
      · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hr.1 hr.2 x y]
    change -∫ r in Set.Ioo s t, h_slice r = _
    rw [setIntegral_Ioo_split hsr₀ hr₀t hh_int, neg_add]
    have hpart1 : -(∫ r in Set.Ioo s r₀, h_slice r) =
        ∫ z : E, propagatorTerm ν a 0 t x r₀ z * propagatorTerm ν a (n + 1) r₀ z s y :=
      propagatorTerm_chapman_part1 hν ha hsr₀ hr₀t haM n x y
    have hpart2 : -(∫ r in Set.Ioo r₀ t, h_slice r) =
        ∑ k ∈ Finset.range (n + 1), ∫ z : E,
          propagatorTerm ν a (n + 1 - k) t x r₀ z * propagatorTerm ν a k r₀ z s y := by
      have h_slice_sum : ∀ r ∈ Set.Ioo r₀ t, h_slice r =
          ∑ k ∈ Finset.range (n + 1), ∫ w : E,
            TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
              ∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                propagatorTerm ν a k r₀ z s y := by
        intro r hr
        have h_w_sum : ∀ w : E,
            TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
                propagatorTerm ν a n r w s y =
              ∑ k ∈ Finset.range (n + 1),
                TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
                  ∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                    propagatorTerm ν a k r₀ z s y := by
          intro w
          rw [ih hr.1 (fun σ hσ u ↦ haM σ ⟨hσ.1, hσ.2.trans hr.2⟩ u) w (hsr₀.trans hr.1),
            Finset.mul_sum]
        have hw_int_each : ∀ k ∈ Finset.range (n + 1), Integrable fun w : E ↦
            TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
              ∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                propagatorTerm ν a k r₀ z s y := by
          intro k _
          let Q := E × E
          have hm_wz : Measurable fun q : Q ↦
              propagatorTerm ν a (n - k) r q.1 r₀ q.2 * propagatorTerm ν a k r₀ q.2 s y :=
            ((measurable_propagatorTerm ha (n - k)).comp
              (measurable_const.prodMk (measurable_fst.prodMk
                (measurable_const.prodMk measurable_snd)))).fun_mul
              ((measurable_propagatorTerm ha k).comp
                (measurable_const.prodMk (measurable_snd.prodMk
                  (measurable_const.prodMk measurable_const))))
          have hm_w : Measurable fun w : E ↦
              TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
                ∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                  propagatorTerm ν a k r₀ z s y :=
            ((measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
              measurable_id).fun_mul (ha.comp (measurable_const.prodMk measurable_id))).fun_mul
              (hm_wz.stronglyMeasurable.integral_prod_right').measurable
          set Ck : ℝ := M * ((M * (r - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
            ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))
          refine ((integrable_heatKernel_mul_heatKernel hν (hsr₀.trans hr.1) hr.2 x y).const_mul
            Ck).mono' hm_w.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
          have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| ≤
              TauCeti.heatKernel (ν * (t - r)) (x - w) * M :=
            mul_le_mul_of_nonneg_left (haM r ⟨hsr₀.trans hr.1, hr.2⟩ w) hKpos.le
          have h2 : |∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                propagatorTerm ν a k r₀ z s y| ≤
              (((M * (r - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))) *
                TauCeti.heatKernel (ν * (r - s)) (w - y) := by
            rw [← Real.norm_eq_abs]
            set ck' : ℝ := ((M * (r - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
              ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))
            have hmaj_z := (integrable_heatKernel_mul_heatKernel hν hsr₀ hr.1 w y).const_mul ck'
            refine (norm_integral_le_of_norm_le hmaj_z (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
            · rw [Real.norm_eq_abs, abs_mul]
              have hb1 := abs_propagatorTerm_le hν hr.1
                (fun σ hσ u ↦ haM σ ⟨hsr₀.trans hσ.1, hσ.2.trans hr.2⟩ u) (n - k) w z
              have hb2 := abs_propagatorTerm_le hν hsr₀
                (fun σ hσ u ↦ haM σ ⟨hσ.1, hσ.2.trans hr₀t⟩ u) k z y
              calc |propagatorTerm ν a (n - k) r w r₀ z| * |propagatorTerm ν a k r₀ z s y|
                  ≤ (((M * (r - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                      TauCeti.heatKernel (ν * (r - r₀)) (w - z)) *
                    (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
                      TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) :=
                    mul_le_mul hb1 hb2 (abs_nonneg _)
                      (mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hM (sub_pos.mpr hr.1).le) _)
                          (Nat.cast_nonneg _))
                        (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (w - z)).le)
                _ = ck' * (TauCeti.heatKernel (ν * (r - r₀)) (w - z) *
                      TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by simp only [ck']; ring
            · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hsr₀ hr.1 w y]
          calc TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| *
                  |∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                    propagatorTerm ν a k r₀ z s y|
              ≤ (TauCeti.heatKernel (ν * (t - r)) (x - w) * M) *
                  ((((M * (r - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                    ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))) *
                    TauCeti.heatKernel (ν * (r - s)) (w - y)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
            _ = Ck * (TauCeti.heatKernel (ν * (t - r)) (x - w) *
                  TauCeti.heatKernel (ν * (r - s)) (w - y)) := by simp only [Ck]; ring
        simp only [h_slice]
        rw [integral_congr_ae (ae_of_all _ h_w_sum), integral_finsetSum _ hw_int_each]
      have hr_int_each : ∀ k ∈ Finset.range (n + 1), IntegrableOn
          (fun r ↦ ∫ w : E, TauCeti.heatKernel (ν * (t - r)) (x - w) * a r w *
            ∫ z : E, propagatorTerm ν a (n - k) r w r₀ z * propagatorTerm ν a k r₀ z s y)
          (Set.Ioo r₀ t) := by
        intro k _
        let Q1 := (ℝ × E) × E
        have hm_wz : Measurable fun q : Q1 ↦
            propagatorTerm ν a (n - k) q.1.1 q.1.2 r₀ q.2 *
              propagatorTerm ν a k r₀ q.2 s y :=
          ((measurable_propagatorTerm ha (n - k)).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk
                (measurable_const.prodMk measurable_snd)))).fun_mul
            ((measurable_propagatorTerm ha k).comp
              (measurable_const.prodMk (measurable_snd.prodMk
                (measurable_const.prodMk measurable_const))))
        have hm_rw : Measurable fun p : ℝ × E ↦
            TauCeti.heatKernel (ν * (t - p.1)) (x - p.2) * a p.1 p.2 *
              ∫ z : E, propagatorTerm ν a (n - k) p.1 p.2 r₀ z *
                propagatorTerm ν a k r₀ z s y :=
          ((measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
            measurable_snd).fun_mul ha).fun_mul
            (hm_wz.stronglyMeasurable.integral_prod_right').measurable
        set Ck : ℝ := M * ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
          ((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
          TauCeti.heatKernel (ν * (t - s)) (x - y)
        refine (integrableOn_const_Ioo Ck r₀ t).mono'
          (hm_rw.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        set ck' : ℝ := M * ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
          ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))
        have hmaj_w := (integrable_heatKernel_mul_heatKernel hν (hsr₀.trans hr.1) hr.2 x y
          ).const_mul ck'
        refine (norm_integral_le_of_norm_le hmaj_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
        · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.2)) (x - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| ≤
              TauCeti.heatKernel (ν * (t - r)) (x - w) * M :=
            mul_le_mul_of_nonneg_left (haM r ⟨hsr₀.trans hr.1, hr.2⟩ w) hKpos.le
          have h2 : |∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                propagatorTerm ν a k r₀ z s y| ≤
              (((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))) *
                TauCeti.heatKernel (ν * (r - s)) (w - y) := by
            rw [← Real.norm_eq_abs]
            set c_inner : ℝ := ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
              ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))
            have hmaj_z := (integrable_heatKernel_mul_heatKernel hν hsr₀ hr.1 w y
              ).const_mul c_inner
            refine (norm_integral_le_of_norm_le hmaj_z (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
            · rw [Real.norm_eq_abs, abs_mul]
              have hb1 : |propagatorTerm ν a (n - k) r w r₀ z| ≤
                  ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                    TauCeti.heatKernel (ν * (r - r₀)) (w - z) := by
                refine (abs_propagatorTerm_le hν hr.1
                  (fun σ hσ u ↦ haM σ ⟨hsr₀.trans hσ.1, hσ.2.trans hr.2⟩ u) (n - k) w z).trans ?_
                have hr_nn : 0 ≤ M * (r - r₀) := mul_nonneg hM (sub_pos.mpr hr.1).le
                have hr_le : M * (r - r₀) ≤ M * (t - r₀) :=
                  mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2.le r₀) hM
                gcongr
                exact (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (w - z)).le
              have hb2 := abs_propagatorTerm_le hν hsr₀
                (fun σ hσ u ↦ haM σ ⟨hσ.1, hσ.2.trans hr₀t⟩ u) k z y
              calc |propagatorTerm ν a (n - k) r w r₀ z| * |propagatorTerm ν a k r₀ z s y|
                  ≤ (((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                      TauCeti.heatKernel (ν * (r - r₀)) (w - z)) *
                    (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
                      TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) :=
                    mul_le_mul hb1 hb2 (abs_nonneg _)
                      (mul_nonneg (by positivity)
                        (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (w - z)).le)
                _ = c_inner * (TauCeti.heatKernel (ν * (r - r₀)) (w - z) *
                      TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by simp only [c_inner]; ring
            · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hsr₀ hr.1 w y]
          calc TauCeti.heatKernel (ν * (t - r)) (x - w) * |a r w| *
                  |∫ z : E, propagatorTerm ν a (n - k) r w r₀ z *
                    propagatorTerm ν a k r₀ z s y|
              ≤ (TauCeti.heatKernel (ν * (t - r)) (x - w) * M) *
                  ((((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                    ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))) *
                    TauCeti.heatKernel (ν * (r - s)) (w - y)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
            _ = ck' * (TauCeti.heatKernel (ν * (t - r)) (x - w) *
                  TauCeti.heatKernel (ν * (r - s)) (w - y)) := by simp only [ck']; ring
        · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν (hsr₀.trans hr.1) hr.2 x y]
      rw [setIntegral_congr_fun measurableSet_Ioo h_slice_sum,
        integral_finsetSum _ hr_int_each, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [propagatorTerm_chapman_part2_term hν ha hsr₀ hr₀t haM (n - k) k x y,
        Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hpart1, hpart2, add_comm]
    simpa only [Nat.sub_self] using
      (Finset.sum_range_succ (fun k ↦ ∫ z : E,
        propagatorTerm ν a (n + 1 - k) t x r₀ z * propagatorTerm ν a k r₀ z s y) (n + 1)).symm

/-- **Chapman–Kolmogorov semigroup identity** for the whole-space linear parabolic potential
propagator: for `0 < ν`, jointly measurable `a` bounded on `(s, t) × ℝᵈ`, and `s < r₀ < t`,
`∫ z, Γ(t, x; r₀, z) * Γ(r₀, z; s, y) = Γ(t, x; s, y)`. -/
theorem dampedHeatPropagator_chapman_kolmogorov {d : ℕ} {ν M t r₀ s : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hsr₀ : s < r₀) (hr₀t : r₀ < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ z, dampedHeatPropagator ν a t x r₀ z * dampedHeatPropagator ν a r₀ z s y) =
      dampedHeatPropagator ν a t x s y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hst : s < t := hsr₀.trans hr₀t
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  have haM₁ : ∀ r ∈ Set.Ioo r₀ t, ∀ z : E, |a r z| ≤ M :=
    fun r hr z ↦ haM r ⟨hsr₀.trans hr.1, hr.2⟩ z
  have haM₂ : ∀ r ∈ Set.Ioo s r₀, ∀ z : E, |a r z| ≤ M :=
    fun r hr z ↦ haM r ⟨hr.1, hr.2.trans hr₀t⟩ z
  have hcauchy_pt : ∀ z : E,
      dampedHeatPropagator ν a t x r₀ z * dampedHeatPropagator ν a r₀ z s y =
        ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
          propagatorTerm ν a (n - k) t x r₀ z * propagatorTerm ν a k r₀ z s y := by
    intro z
    rw [dampedHeatPropagator_def, dampedHeatPropagator_def, mul_comm,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
        (by simpa using summable_abs_propagatorTerm hν haM₂ z y)
        (by simpa using summable_abs_propagatorTerm hν haM₁ x z)]
    refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  let F_n : ℕ → E → ℝ := fun n z ↦
    ∑ k ∈ Finset.range (n + 1),
      propagatorTerm ν a (n - k) t x r₀ z * propagatorTerm ν a k r₀ z s y
  have hterm_int : ∀ n k, Integrable fun z : E ↦
      propagatorTerm ν a (n - k) t x r₀ z * propagatorTerm ν a k r₀ z s y := by
    intro n k
    have hm : Measurable fun z : E ↦
        propagatorTerm ν a (n - k) t x r₀ z * propagatorTerm ν a k r₀ z s y :=
      ((measurable_propagatorTerm ha (n - k)).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk measurable_id)))).fun_mul
        ((measurable_propagatorTerm ha k).comp
          (measurable_const.prodMk (measurable_id.prodMk
            (measurable_const.prodMk measurable_const))))
    set c : ℝ := ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
      ((M * (r₀ - s)) ^ k / (k.factorial : ℝ))
    refine ((integrable_heatKernel_mul_heatKernel hν hsr₀ hr₀t x y).const_mul c).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 := abs_propagatorTerm_le hν hr₀t haM₁ (n - k) x z
    have hb2 := abs_propagatorTerm_le hν hsr₀ haM₂ k z y
    calc |propagatorTerm ν a (n - k) t x r₀ z| * |propagatorTerm ν a k r₀ z s y|
        ≤ (((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
            TauCeti.heatKernel (ν * (t - r₀)) (x - z)) *
          (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
            TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) :=
          mul_le_mul hb1 hb2 (abs_nonneg _)
            (mul_nonneg (by positivity)
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr₀t)) (x - z)).le)
      _ = c * (TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
            TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by simp only [c]; ring
  have hFn_int : ∀ n, Integrable (F_n n) := fun n ↦
    integrable_finsetSum _ fun k _ ↦ hterm_int n k
  have hbinom_coeff : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        ((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
          ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ))) =
        (M * (t - s)) ^ n / (n.factorial : ℝ) := by
    intro n
    have hadd := add_pow (M * (r₀ - s)) (M * (t - r₀)) n
    have hsum : M * (r₀ - s) + M * (t - r₀) = M * (t - s) := by ring
    rw [hsum] at hadd
    have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [eq_div_iff hn_fac, Finset.sum_mul]
    refine Eq.trans ?_ hadd.symm
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose := Nat.add_choose_mul_factorial_mul_factorial k (n - k)
    rw [Nat.add_sub_of_le hk_le] at hchoose
    have hchoose_cast : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
        (n.factorial : ℝ) := by
      rw [← Nat.choose_symm hk_le]
      exact_mod_cast hchoose
    have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_fac : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    field_simp [hk_fac, hnk_fac]
    linear_combination ((M * (r₀ - s)) ^ k * (M * (t - r₀)) ^ (n - k)) * hchoose_cast.symm
  have hFn_norm_le : ∀ n : ℕ,
      (∫ z : E, ‖F_n n z‖) ≤
        ((M * (t - s)) ^ n / (n.factorial : ℝ)) *
          TauCeti.heatKernel (ν * (t - s)) (x - y) := by
    intro n
    set cn : ℝ := ∑ k ∈ Finset.range (n + 1),
      ((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
        ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ))
    have hcn_eq : cn = (M * (t - s)) ^ n / (n.factorial : ℝ) := hbinom_coeff n
    have hmaj_z := (integrable_heatKernel_mul_heatKernel hν hsr₀ hr₀t x y).const_mul cn
    refine (integral_mono (hFn_int n).norm hmaj_z fun z ↦ ?_).trans_eq ?_
    · calc ‖F_n n z‖
          ≤ ∑ k ∈ Finset.range (n + 1),
              ‖propagatorTerm ν a (n - k) t x r₀ z * propagatorTerm ν a k r₀ z s y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1),
              (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
                ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ))) *
                (TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
                  TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            have hb1 := abs_propagatorTerm_le hν hr₀t haM₁ (n - k) x z
            have hb2 := abs_propagatorTerm_le hν hsr₀ haM₂ k z y
            calc |propagatorTerm ν a (n - k) t x r₀ z| * |propagatorTerm ν a k r₀ z s y|
                ≤ (((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ)) *
                    TauCeti.heatKernel (ν * (t - r₀)) (x - z)) *
                  (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
                    TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) :=
                  mul_le_mul hb1 hb2 (abs_nonneg _)
                    (mul_nonneg (by positivity)
                      (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr₀t)) (x - z)).le)
              _ = (((M * (r₀ - s)) ^ k / (k.factorial : ℝ)) *
                    ((M * (t - r₀)) ^ (n - k) / ((n - k).factorial : ℝ))) *
                    (TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
                      TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by ring
        _ = cn * (TauCeti.heatKernel (ν * (t - r₀)) (x - z) *
              TauCeti.heatKernel (ν * (r₀ - s)) (z - y)) := by
            rw [← Finset.sum_mul]
    · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hsr₀ hr₀t x y, hcn_eq]
  have hFn_sum : Summable fun n : ℕ ↦ ∫ z : E, ‖F_n n z‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hFn_norm_le
      ((Real.summable_pow_div_factorial (M * (t - s))).mul_right _)
  calc (∫ z : E, dampedHeatPropagator ν a t x r₀ z * dampedHeatPropagator ν a r₀ z s y)
      = ∫ z : E, ∑' n : ℕ, F_n n z := integral_congr_ae (ae_of_all _ hcauchy_pt)
    _ = ∑' n : ℕ, ∫ z : E, F_n n z :=
        (integral_tsum_of_summable_integral_norm hFn_int hFn_sum).symm
    _ = ∑' n : ℕ, propagatorTerm ν a n t x s y := by
        refine tsum_congr fun n ↦ ?_
        change (∫ z : E, ∑ k ∈ Finset.range (n + 1),
          propagatorTerm ν a (n - k) t x r₀ z * propagatorTerm ν a k r₀ z s y) = _
        rw [integral_finsetSum _ fun k _ ↦ hterm_int n k,
          ← propagatorTerm_chapman_kolmogorov hν ha hsr₀ hr₀t haM n x y]
    _ = dampedHeatPropagator ν a t x s y := (dampedHeatPropagator_def ν a t x s y).symm

end ChapmanKolmogorov

/-! ### Representation of bounded mild solutions -/

section MildRepresentation

private lemma eq_zero_of_volterra_sup_bound {d : ℕ} {ν M C t s : ℝ}
    {a Δu : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hν : 0 < ν) (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (hΔ_bdd : ∀ r ∈ Set.Ioc s t, ∀ z, |Δu r z| ≤ C)
    (hΔ_eq : ∀ r ∈ Set.Ioc s t, ∀ z,
      Δu r z = -∫ σ in Set.Ioo s r, ∫ w,
        TauCeti.heatKernel (ν * (r - σ)) (z - w) * (a σ w * Δu σ w))
    (x : EuclideanSpace ℝ (Fin d)) :
    Δu t x = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  have hiter : ∀ k : ℕ, ∀ r ∈ Set.Ioc s t, ∀ z : E,
      |Δu r z| ≤ C * ((M * (r - s)) ^ k / (k.factorial : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro r hr z
      simpa using hΔ_bdd r hr z
    | succ k ih =>
      intro r hr z
      rw [hΔ_eq r hr z, abs_neg, ← Real.norm_eq_abs]
      have hg_cont : Continuous fun σ : ℝ ↦
          C * (M * ((M * (σ - s)) ^ k / (k.factorial : ℝ))) := by fun_prop
      refine (norm_integral_le_of_norm_le (continuous_integrableOn_Ioo hg_cont s r) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        set c : ℝ := C * (M * ((M * (σ - s)) ^ k / (k.factorial : ℝ)))
        have hK_int : Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) :=
          (TauCeti.integrable_heatKernel (E := E) (mul_pos hν (sub_pos.mpr hσ.2))).comp_sub_left z
        refine (norm_integral_le_of_norm_le (hK_int.const_mul c)
          (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
        · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 := haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w
          have h2 := ih σ ⟨hσ.1, hσ.2.le.trans hr.2⟩ w
          calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * (|a σ w| * |Δu σ w|)
              ≤ TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                  (M * (C * ((M * (σ - s)) ^ k / (k.factorial : ℝ)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (abs_nonneg _) hM) hKpos.le
            _ = c * TauCeti.heatKernel (ν * (r - σ)) (z - w) := by simp only [c]; ring
        · have hint_K : (∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w)) = 1 := by
            simp_rw [show ∀ w : E, z - w = -(w - z) from fun w ↦ by abel,
              TauCeti.heatKernel_neg]
            rw [integral_sub_right_eq_self,
              TauCeti.integral_heatKernel (mul_pos hν (sub_pos.mpr hσ.2))]
          rw [integral_const_mul, hint_K, mul_one]
      · rw [integral_const_mul, integral_Ioo_pow_div_factorial M hr.1.le k]
  have htend : Tendsto (fun k : ℕ ↦
      C * ((M * (t - s)) ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (M * (t - s))).tendsto_atTop_zero.const_mul C
  have hle : |Δu t x| ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k t ⟨hst, le_rfl⟩ x)
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- **Representation of bounded mild solutions** via the damped heat propagator: if `u` is
jointly measurable, bounded by `B` on `[s, t] × ℝᵈ`, and satisfies the mild Duhamel equation on
`(s, t]` for `∂ₜ u - ν Δ u + a u = 0`, then
`u t x = ∫ y, dampedHeatPropagator ν a t x s y * u s y`. -/
theorem mild_eq_integral_dampedHeatPropagator {d : ℕ} {ν M B t s : ℝ}
    {a u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hν : 0 < ν)
    (ha : Measurable (Function.uncurry a)) (hu : Measurable (Function.uncurry u))
    (hst : s < t)
    (haM : ∀ r ∈ Set.Ioo s t, ∀ z, |a r z| ≤ M)
    (huB : ∀ r ∈ Set.Icc s t, ∀ z, |u r z| ≤ B)
    (hmild : ∀ r ∈ Set.Ioc s t, ∀ x,
      u r x = (TauCeti.heatKernel (ν * (r - s)) ⋆ u s) x -
        ∫ σ in Set.Ioo s r,
          (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun z ↦ a σ z * u σ z)) x)
    (x : EuclideanSpace ℝ (Fin d)) :
    u t x = ∫ y, dampedHeatPropagator ν a t x s y * u s y := by
  let E := EuclideanSpace ℝ (Fin d)
  have hM : 0 ≤ M := nonneg_of_abs_le_on_Ioo hst haM
  have hB : 0 ≤ B := (abs_nonneg _).trans (huB s (left_mem_Icc.mpr hst.le) 0)
  have hus_meas : Measurable (u s) := hu.comp (measurable_const.prodMk measurable_id)
  let v : ℝ → E → ℝ := fun r z ↦ ∫ y : E, dampedHeatPropagator ν a r z s y * u s y
  have hv_meas : Measurable (Function.uncurry v) := by
    let Q := (ℝ × E) × E
    have hm_q : Measurable fun q : Q ↦
        dampedHeatPropagator ν a q.1.1 q.1.2 s q.2 * u s q.2 :=
      ((measurable_dampedHeatPropagator ha).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd)))).fun_mul
        (hus_meas.comp measurable_snd)
    exact (hm_q.stronglyMeasurable.integral_prod_right').measurable
  have hint_K_one : ∀ τ : ℝ, 0 < τ → ∀ z : E,
      (∫ y : E, TauCeti.heatKernel τ (z - y)) = 1 := by
    intro τ hτ z
    simp_rw [show ∀ y : E, z - y = -(y - z) from fun y ↦ by abel, TauCeti.heatKernel_neg]
    rw [integral_sub_right_eq_self, TauCeti.integral_heatKernel hτ]
  have hv_bdd : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      |v r z| ≤ B * Real.exp (M * (t - s)) := by
    intro r hr z
    rw [← Real.norm_eq_abs]
    set c : ℝ := B * Real.exp (M * (t - s))
    have hK_int : Integrable fun y : E ↦ TauCeti.heatKernel (ν * (r - s)) (z - y) :=
      (TauCeti.integrable_heatKernel (E := E) (mul_pos hν (sub_pos.mpr hr.1))).comp_sub_left z
    refine (norm_integral_le_of_norm_le (hK_int.const_mul c) (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |dampedHeatPropagator ν a r z s y| ≤
          Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
        refine (abs_dampedHeatPropagator_le hν hr.1
          (fun σ hσ w ↦ haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) z y).trans ?_
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) hM))
          (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le
      have hb2 := huB s (left_mem_Icc.mpr hst.le) y
      calc |dampedHeatPropagator ν a r z s y| * |u s y|
          ≤ (Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y)) * B :=
            mul_le_mul hb1 hb2 (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le)
        _ = c * TauCeti.heatKernel (ν * (r - s)) (z - y) := by simp only [c]; ring
    · rw [integral_const_mul, hint_K_one _ (mul_pos hν (sub_pos.mpr hr.1)) z, mul_one]
  have hv_mild : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      v r z = (TauCeti.heatKernel (ν * (r - s)) ⋆ u s) z -
        ∫ σ in Set.Ioo s r,
          (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * v σ w)) z := by
    intro r hr z
    have hK_us_int : Integrable fun y : E ↦
        TauCeti.heatKernel (ν * (r - s)) (z - y) * u s y := by
      have hm_y : Measurable fun y : E ↦
          TauCeti.heatKernel (ν * (r - s)) (z - y) * u s y :=
        (measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
          measurable_id).fun_mul hus_meas
      have hK_int : Integrable fun y : E ↦ TauCeti.heatKernel (ν * (r - s)) (z - y) :=
        (TauCeti.integrable_heatKernel (E := E) (mul_pos hν (sub_pos.mpr hr.1))).comp_sub_left z
      refine (hK_int.const_mul B).mono' hm_y.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hKpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (huB s (left_mem_Icc.mpr hst.le) y) hKpos.le
    have hΓ_us_int : Integrable fun y : E ↦
        dampedHeatPropagator ν a r z s y * u s y := by
      have hm_y : Measurable fun y : E ↦
          dampedHeatPropagator ν a r z s y * u s y :=
        ((measurable_dampedHeatPropagator ha).comp
          (measurable_const.prodMk (measurable_const.prodMk
            (measurable_const.prodMk measurable_id)))).fun_mul hus_meas
      have hK_int : Integrable fun y : E ↦ TauCeti.heatKernel (ν * (r - s)) (z - y) :=
        (TauCeti.integrable_heatKernel (E := E) (mul_pos hν (sub_pos.mpr hr.1))).comp_sub_left z
      refine (hK_int.const_mul (B * Real.exp (M * (t - s)))).mono' hm_y.aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |dampedHeatPropagator ν a r z s y| ≤
          Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
        refine (abs_dampedHeatPropagator_le hν hr.1
          (fun σ hσ w ↦ haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) z y).trans ?_
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) hM))
          (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le
      have hb2 := huB s (left_mem_Icc.mpr hst.le) y
      calc |dampedHeatPropagator ν a r z s y| * |u s y|
          ≤ (Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y)) * B :=
            mul_le_mul hb1 hb2 (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le)
        _ = B * Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by ring
    have hlhs_diff : (TauCeti.heatKernel (ν * (r - s)) ⋆ u s) z - v r z =
        ∫ y : E,
          (∫ σ in Set.Ioo s r, ∫ w : E,
            TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w *
              dampedHeatPropagator ν a σ w s y) * u s y := by
      rw [heatKernel_convolution_eq_integral, ← integral_sub hK_us_int hΓ_us_int]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change (TauCeti.heatKernel (ν * (r - s)) (z - y) * u s y -
        dampedHeatPropagator ν a r z s y * u s y) = _
      rw [← sub_mul, dampedHeatPropagator_duhamel_sub hν ha hr.1
        (fun σ hσ w ↦ haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) z y]
    set C₀ : ℝ := M * B * Real.exp (M * (t - s))
    let μσ : Measure ℝ := volume.restrict (Set.Ioo s r)
    let J_inner : ℝ → E → ℝ := fun σ y ↦
      (∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w *
        dampedHeatPropagator ν a σ w s y) * u s y
    have hJ_meas : Measurable (Function.uncurry J_inner) := by
      let Q := (ℝ × E) × E
      have h_in : Measurable fun q : Q ↦
          TauCeti.heatKernel (ν * (r - q.1.1)) (z - q.2) * a q.1.1 q.2 *
            dampedHeatPropagator ν a q.1.1 q.2 s q.1.2 :=
        ((measurable_heatKernel_sub ν measurable_const (measurable_fst.comp measurable_fst)
          measurable_const measurable_snd).fun_mul
          (ha.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).fun_mul
          ((measurable_dampedHeatPropagator ha).comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.prodMk (measurable_const.prodMk
                (measurable_snd.comp measurable_fst)))))
      exact (h_in.stronglyMeasurable.integral_prod_right').measurable.fun_mul
        (hus_meas.comp measurable_snd)
    have hJ_pt : ∀ σ ∈ Set.Ioo s r, ∀ y : E,
        ‖J_inner σ y‖ ≤ C₀ * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
      intro σ hσ y
      rw [Real.norm_eq_abs, abs_mul]
      have hw_le : |∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w *
            dampedHeatPropagator ν a σ w s y| ≤
          (M * Real.exp (M * (t - s))) * TauCeti.heatKernel (ν * (r - s)) (z - y) := by
        rw [← Real.norm_eq_abs]
        have hmaj_w := (integrable_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y).const_mul
          (M * Real.exp (M * (t - s)))
        refine (norm_integral_le_of_norm_le hmaj_w (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
        · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
          have h1 : TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| ≤
              TauCeti.heatKernel (ν * (r - σ)) (z - w) * M :=
            mul_le_mul_of_nonneg_left (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) hKpos.le
          have h2 : |dampedHeatPropagator ν a σ w s y| ≤
              Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (σ - s)) (w - y) := by
            refine (abs_dampedHeatPropagator_le hν hσ.1
              (fun τ hτ u ↦ haM τ ⟨hτ.1, hτ.2.trans (hσ.2.trans_le hr.2)⟩ u) w y).trans ?_
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (sub_le_sub_right (hσ.2.le.trans hr.2) s) hM))
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le
          calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| *
                  |dampedHeatPropagator ν a σ w s y|
              ≤ (TauCeti.heatKernel (ν * (r - σ)) (z - w) * M) *
                  (Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (σ - s)) (w - y)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hKpos.le hM)
            _ = M * Real.exp (M * (t - s)) * (TauCeti.heatKernel (ν * (r - σ)) (z - w) *
                  TauCeti.heatKernel (ν * (σ - s)) (w - y)) := by ring
        · rw [integral_const_mul, integral_heatKernel_mul_heatKernel hν hσ.1 hσ.2 z y]
      have hu_le := huB s (left_mem_Icc.mpr hst.le) y
      calc |∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w *
              dampedHeatPropagator ν a σ w s y| * |u s y|
          ≤ ((M * Real.exp (M * (t - s))) * TauCeti.heatKernel (ν * (r - s)) (z - y)) * B :=
            mul_le_mul hw_le hu_le (abs_nonneg _)
              (mul_nonneg (mul_nonneg hM (Real.exp_pos _).le)
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hr.1)) (z - y)).le)
        _ = C₀ * TauCeti.heatKernel (ν * (r - s)) (z - y) := by simp only [C₀]; ring
    have hJ_int : Integrable (fun p : E × ℝ ↦ J_inner p.2 p.1) (volume.prod μσ) := by
      have hm_swap : Measurable fun p : E × ℝ ↦ J_inner p.2 p.1 :=
        hJ_meas.comp (measurable_snd.prodMk measurable_fst)
      rw [integrable_prod_iff' hm_swap.aestronglyMeasurable]
      have hmaj_y : Integrable fun y : E ↦ C₀ * TauCeti.heatKernel (ν * (r - s)) (z - y) :=
        ((TauCeti.integrable_heatKernel (E := E) (mul_pos hν (sub_pos.mpr hr.1))).comp_sub_left
          z).const_mul C₀
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        exact hmaj_y.mono' (hm_swap.comp measurable_prodMk_right).aestronglyMeasurable
          (ae_of_all _ (hJ_pt σ hσ))
      · refine (integrableOn_const_Ioo C₀ s r).mono'
          (hm_swap.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        refine (integral_mono
          (hmaj_y.mono' (hm_swap.comp measurable_prodMk_right).aestronglyMeasurable
            (ae_of_all _ (hJ_pt σ hσ))).norm hmaj_y (hJ_pt σ hσ)).trans_eq ?_
        rw [integral_const_mul, hint_K_one _ (mul_pos hν (sub_pos.mpr hr.1)) z, mul_one]
    have h_yw_swap : ∀ σ ∈ Set.Ioo s r,
        (∫ y : E, J_inner σ y) =
          (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * v σ w)) z := by
      intro σ hσ
      let G : E × E → ℝ := fun yw ↦
        TauCeti.heatKernel (ν * (r - σ)) (z - yw.2) * a σ yw.2 *
          (dampedHeatPropagator ν a σ yw.2 s yw.1 * u s yw.1)
      have hG_meas : Measurable G :=
        ((measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
          measurable_snd).fun_mul (ha.comp (measurable_const.prodMk measurable_snd))).fun_mul
          (((measurable_dampedHeatPropagator ha).comp
            (measurable_const.prodMk (measurable_snd.prodMk
              (measurable_const.prodMk measurable_fst)))).fun_mul
            (hus_meas.comp measurable_fst))
      have hG_int : Integrable G (volume.prod volume) := by
        rw [integrable_prod_iff' hG_meas.aestronglyMeasurable]
        refine ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
        · have hK_y : Integrable fun y : E ↦ TauCeti.heatKernel (ν * (σ - s)) (w - y) :=
            (TauCeti.integrable_heatKernel (E := E)
              (mul_pos hν (sub_pos.mpr hσ.1))).comp_sub_left w
          set cw : ℝ := TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| *
            (B * Real.exp (M * (t - s)))
          refine (hK_y.const_mul cw).mono'
            (hG_meas.comp measurable_prodMk_right).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
          have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
          rw [Real.norm_eq_abs]
          dsimp only [G]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hKpos]
          have hb1 : |dampedHeatPropagator ν a σ w s y| ≤
              Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (σ - s)) (w - y) := by
            refine (abs_dampedHeatPropagator_le hν hσ.1
              (fun τ hτ u ↦ haM τ ⟨hτ.1, hτ.2.trans (hσ.2.trans_le hr.2)⟩ u) w y).trans ?_
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (sub_le_sub_right (hσ.2.le.trans hr.2) s) hM))
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le
          have hb2 := huB s (left_mem_Icc.mpr hst.le) y
          have hprod := mul_le_mul hb1 hb2 (abs_nonneg _)
            (mul_nonneg (Real.exp_pos _).le
              (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le)
          have hmul := mul_le_mul_of_nonneg_left hprod
            (mul_nonneg hKpos.le (abs_nonneg (a σ w)))
          refine hmul.trans_eq ?_
          simp only [cw]; ring
        · have hK_w : Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) :=
            (TauCeti.integrable_heatKernel (E := E)
              (mul_pos hν (sub_pos.mpr hσ.2))).comp_sub_left z
          refine (hK_w.const_mul C₀).mono'
            (hG_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
            (ae_of_all _ fun w ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hK_y : Integrable fun y : E ↦ TauCeti.heatKernel (ν * (σ - s)) (w - y) :=
            (TauCeti.integrable_heatKernel (E := E)
              (mul_pos hν (sub_pos.mpr hσ.1))).comp_sub_left w
          have hGw_int : Integrable (fun y : E ↦ G (y, w)) := by
            set cw : ℝ := TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| *
              (B * Real.exp (M * (t - s)))
            refine (hK_y.const_mul cw).mono'
              (hG_meas.comp measurable_prodMk_right).aestronglyMeasurable
              (ae_of_all _ fun y ↦ ?_)
            have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
            rw [Real.norm_eq_abs]
            dsimp only [G]
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hKpos]
            have hb1 : |dampedHeatPropagator ν a σ w s y| ≤
                Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (σ - s)) (w - y) := by
              refine (abs_dampedHeatPropagator_le hν hσ.1
                (fun τ hτ u ↦ haM τ ⟨hτ.1, hτ.2.trans (hσ.2.trans_le hr.2)⟩ u) w y).trans ?_
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (sub_le_sub_right (hσ.2.le.trans hr.2) s) hM))
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le
            have hb2 := huB s (left_mem_Icc.mpr hst.le) y
            have hprod := mul_le_mul hb1 hb2 (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le)
            exact (mul_le_mul_of_nonneg_left hprod
              (mul_nonneg hKpos.le (abs_nonneg (a σ w)))).trans_eq (by simp only [cw]; ring)
          refine (integral_mono hGw_int.norm
            (hK_y.const_mul (C₀ * TauCeti.heatKernel (ν * (r - σ)) (z - w)))
            (fun y ↦ ?_)).trans_eq ?_
          · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
            rw [Real.norm_eq_abs]
            dsimp only [G]
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hKpos]
            have ha_le : TauCeti.heatKernel (ν * (r - σ)) (z - w) * |a σ w| ≤
                TauCeti.heatKernel (ν * (r - σ)) (z - w) * M :=
              mul_le_mul_of_nonneg_left (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) hKpos.le
            have hb1 : |dampedHeatPropagator ν a σ w s y| ≤
                Real.exp (M * (t - s)) * TauCeti.heatKernel (ν * (σ - s)) (w - y) := by
              refine (abs_dampedHeatPropagator_le hν hσ.1
                (fun τ hτ u ↦ haM τ ⟨hτ.1, hτ.2.trans (hσ.2.trans_le hr.2)⟩ u) w y).trans ?_
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (sub_le_sub_right (hσ.2.le.trans hr.2) s) hM))
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le
            have hb2 := huB s (left_mem_Icc.mpr hst.le) y
            have h12 := mul_le_mul hb1 hb2 (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le
                (TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.1)) (w - y)).le)
            have h123 := mul_le_mul ha_le h12 (by positivity) (mul_nonneg hKpos.le hM)
            refine h123.trans_eq ?_
            simp only [C₀]; ring
          · rw [integral_const_mul, hint_K_one _ (mul_pos hν (sub_pos.mpr hσ.1)) w, mul_one]
      calc (∫ y : E, J_inner σ y)
          = ∫ y : E, ∫ w : E, G (y, w) := by
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            simp only [J_inner, ← integral_mul_const]
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            simp only [G]; ring
        _ = ∫ w : E, ∫ y : E, G (y, w) := integral_integral_swap hG_int
        _ = (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * v σ w)) z := by
            rw [heatKernel_convolution_eq_integral]
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            simp only [G, v, integral_const_mul, mul_assoc]
    have h_swap_total :
        (∫ y : E, (∫ σ in Set.Ioo s r, ∫ w : E,
            TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w *
              dampedHeatPropagator ν a σ w s y) * u s y) =
          ∫ σ in Set.Ioo s r,
            (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * v σ w)) z := by
      have heq_y : (fun y : E ↦ (∫ σ in Set.Ioo s r, ∫ w : E,
            TauCeti.heatKernel (ν * (r - σ)) (z - w) * a σ w *
              dampedHeatPropagator ν a σ w s y) * u s y) =
          fun y : E ↦ ∫ σ : ℝ, J_inner σ y ∂μσ := by
        ext y
        simp only [J_inner, integral_mul_const, μσ]
      rw [heq_y, integral_integral_swap hJ_int]
      exact setIntegral_congr_fun measurableSet_Ioo h_yw_swap
    linarith [hlhs_diff, h_swap_total]
  let Δu : ℝ → E → ℝ := fun r z ↦ u r z - v r z
  have hΔ_bdd : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      |Δu r z| ≤ B + B * Real.exp (M * (t - s)) := by
    intro r hr z
    calc |u r z - v r z|
        ≤ |u r z| + |v r z| := abs_sub _ _
      _ ≤ B + B * Real.exp (M * (t - s)) :=
          add_le_add (huB r (Ioc_subset_Icc_self hr) z) (hv_bdd r hr z)
  have hΔ_eq : ∀ r ∈ Set.Ioc s t, ∀ z : E,
      Δu r z = -∫ σ in Set.Ioo s r, ∫ w : E,
        TauCeti.heatKernel (ν * (r - σ)) (z - w) * (a σ w * Δu σ w) := by
    intro r hr z
    have hu_eq := hmild r hr z
    have hv_eq := hv_mild r hr z
    have hconv_int : ∀ (U : ℝ → E → ℝ) (CU : ℝ), 0 ≤ CU →
        Measurable (Function.uncurry U) →
        (∀ σ ∈ Set.Ioo s r, ∀ w : E, |U σ w| ≤ CU) →
        IntegrableOn
          (fun σ ↦ (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * U σ w)) z)
          (Set.Ioo s r) ∧
        ∀ σ ∈ Set.Ioo s r,
          Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) * (a σ w * U σ w) := by
      intro U CU hCU hU_m hU_b
      have hw_int : ∀ σ ∈ Set.Ioo s r,
          Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) * (a σ w * U σ w) := by
        intro σ hσ
        have hm_w : Measurable fun w : E ↦
            TauCeti.heatKernel (ν * (r - σ)) (z - w) * (a σ w * U σ w) :=
          (measurable_heatKernel_sub ν measurable_const measurable_const measurable_const
            measurable_id).fun_mul
            ((ha.comp (measurable_const.prodMk measurable_id)).fun_mul
              (hU_m.comp (measurable_const.prodMk measurable_id)))
        have hK_w : Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) :=
          (TauCeti.integrable_heatKernel (E := E) (mul_pos hν (sub_pos.mpr hσ.2))).comp_sub_left z
        refine (hK_w.const_mul (M * CU)).mono' hm_w.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
        have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
        calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * (|a σ w| * |U σ w|)
            ≤ TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M * CU) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) (hU_b σ hσ w)
                  (abs_nonneg _) hM) hKpos.le
          _ = M * CU * TauCeti.heatKernel (ν * (r - σ)) (z - w) := by ring
      refine ⟨?_, hw_int⟩
      have hm_p : Measurable fun p : ℝ × E ↦
          TauCeti.heatKernel (ν * (r - p.1)) (z - p.2) * (a p.1 p.2 * U p.1 p.2) :=
        (measurable_heatKernel_sub ν measurable_const measurable_fst measurable_const
          measurable_snd).fun_mul (ha.fun_mul hU_m)
      have hconv_eq : (fun σ ↦ (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * U σ w)) z) =
          fun σ ↦ ∫ w : E, TauCeti.heatKernel (ν * (r - σ)) (z - w) * (a σ w * U σ w) :=
        funext fun σ ↦ heatKernel_convolution_eq_integral _ _ _
      rw [hconv_eq]
      refine (integrableOn_const_Ioo (M * CU) s r).mono'
        (hm_p.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      have hK_w : Integrable fun w : E ↦ TauCeti.heatKernel (ν * (r - σ)) (z - w) :=
        (TauCeti.integrable_heatKernel (E := E) (mul_pos hν (sub_pos.mpr hσ.2))).comp_sub_left z
      refine (norm_integral_le_of_norm_le (hK_w.const_mul (M * CU))
        (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
      · have hKpos := TauCeti.heatKernel_pos (mul_pos hν (sub_pos.mpr hσ.2)) (z - w)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hKpos]
        calc TauCeti.heatKernel (ν * (r - σ)) (z - w) * (|a σ w| * |U σ w|)
            ≤ TauCeti.heatKernel (ν * (r - σ)) (z - w) * (M * CU) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (haM σ ⟨hσ.1, hσ.2.trans_le hr.2⟩ w) (hU_b σ hσ w)
                  (abs_nonneg _) hM) hKpos.le
          _ = M * CU * TauCeti.heatKernel (ν * (r - σ)) (z - w) := by ring
      · rw [integral_const_mul, hint_K_one _ (mul_pos hν (sub_pos.mpr hσ.2)) z, mul_one]
    have hU₁ := hconv_int u B hB hu
      (fun σ hσ w ↦ huB σ ⟨hσ.1.le, hσ.2.le.trans hr.2⟩ w)
    have hU₂ := hconv_int v (B * Real.exp (M * (t - s))) (by positivity) hv_meas
      (fun σ hσ w ↦ hv_bdd σ ⟨hσ.1, hσ.2.le.trans hr.2⟩ w)
    have hsub_int :
        (∫ σ in Set.Ioo s r,
          (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * u σ w)) z) -
        (∫ σ in Set.Ioo s r,
          (TauCeti.heatKernel (ν * (r - σ)) ⋆ (fun w ↦ a σ w * v σ w)) z) =
        ∫ σ in Set.Ioo s r, ∫ w : E,
          TauCeti.heatKernel (ν * (r - σ)) (z - w) * (a σ w * Δu σ w) := by
      rw [← integral_sub hU₁.1 hU₂.1]
      refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      rw [heatKernel_convolution_eq_integral, heatKernel_convolution_eq_integral,
        ← integral_sub (hU₁.2 σ hσ) (hU₂.2 σ hσ)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      simp only [Δu]; ring
    simp only [Δu] at hsub_int ⊢
    linarith [hu_eq, hv_eq, hsub_int]
  have hzero := eq_zero_of_volterra_sup_bound hν hst haM hΔ_bdd hΔ_eq x
  exact sub_eq_zero.mp hzero

end MildRepresentation

end PaperLib.ParabolicBMO
