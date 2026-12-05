module

public import PaperLib.Probability.StochasticProcess.FractionalVolterraAbel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Deterministic Pathwise Inversion of Fractional Volterra Operators

This module establishes the deterministic pathwise inversion theorem for the Norros–Valkeila–Virtamo
fractional Volterra operators of `PaperLib.Probability.StochasticProcess.FractionalVolterra` and
`PaperLib.Probability.StochasticProcess.FractionalVolterraAbel` across all Hurst parameters
`0 < H < 1`:

1. **Abel integral injectivity** (`ProbabilityTheory.abel_rpow_integral_injective`): on a positive
   interval `[0, T]`, a continuous path `y` is uniquely determined by its Abel convolution
   `t ↦ ∫ s in Ioo 0 t, (t - s) ^ (1 / 2 - H) * y s`.
2. **Martingale-to-Brownian inversion** (`ProbabilityTheory.fbmPathY_fbmPathBFromM`):
   `(fbmConstCH H / (2 * H)) * fbmPathY H (fbmPathBFromM H m) t = m t` for continuous power-law
   paths vanishing at `0`.
3. **Abel–martingale identity** (`ProbabilityTheory.abel_fbmPathY_eq_integral_fbmPathM`):
   `fbmConstC1 H * ∫ s in Ioo 0 t, (t - s) ^ (1 / 2 - H) * fbmPathY H f s` equals
   `∫ u in Ioo 0 t, fbmPathM H f u`.
4. **Abel–Brownian identity** (`ProbabilityTheory.abel_bmPathToY_eq_integral_fbmPathY`):
   `fbmConstC1 H * ∫ u in Ioo 0 t, (t - u) ^ (1 / 2 - H) * bmPathToY H b u` equals
   `(fbmConstCH H / (2 * H)) * ∫ u in Ioo 0 t, fbmPathY H b u`.
5. **Pathwise inversion theorem** (`ProbabilityTheory.bmPathToFBM_fbmPathB`):
   `bmPathToFBM H (fbmPathB H f) t = f t` on `[0, T]` for Hölder paths `f` with `f 0 = 0` whose
   transformed path `fbmPathB H f` is Hölder of order `> |H - 1 / 2|`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Private Integral, Fubini, FTC, and Asymptotic Helpers -/

section PrivateHelpers

private lemma Ioo_half_nhds : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)

private lemma ae_Ioo {a b : ℝ} {P : ℝ → Prop} (h : ∀ x ∈ Ioo a b, P x) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), P x := (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ h)

private lemma rpow_abs_pos {x p : ℝ} (hx : 0 < x) : |x ^ p| = x ^ p :=
  abs_of_pos (Real.rpow_pos_of_pos hx p)

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma self_mul_rpow_eq {x a c : ℝ} (hx : 0 < x) (h : 1 + a = c) :
    x * x ^ a = x ^ c := by rw [← h, Real.rpow_add hx, Real.rpow_one]

private lemma hasDerivAt_rpow_id {x p : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x := by
  simpa only [one_mul] using (hasDerivAt_id' x).rpow_const (Or.inl hx.ne') (p := p)

private lemma hasDerivAt_sub_rpow {c x p : ℝ} (h : 0 < c - x) :
    HasDerivAt (fun y : ℝ ↦ (c - y) ^ p) (-p * (c - x) ^ (p - 1)) x := by
  convert ((hasDerivAt_id' x).const_sub c).rpow_const (Or.inl h.ne') (p := p) using 1; ring

private lemma hasDerivAt_rpow_sub {c x p : ℝ} (h : 0 < x - c) :
    HasDerivAt (fun y : ℝ ↦ (y - c) ^ p) (p * (x - c) ^ (p - 1)) x := by
  simpa only [one_mul] using ((hasDerivAt_id' x).sub_const c).rpow_const (Or.inl h.ne') (p := p)

private lemma integrableOn_Ioo_rpow_inv {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hα)

private lemma integrableOn_Ioo_sub_rpow_inv {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ α) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp (by simpa only [sub_zero, sub_self] using
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hα).comp_sub_left t |>.symm)

private lemma integral_Ioo_rpow_zero {α t : ℝ} (hα : -1 < α) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, s ^ α) = t ^ (α + 1) / (α + 1) := by
  rcases eq_or_lt_of_le ht with rfl | _; · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma integral_Ioo_sub_rpow_inv {α a t : ℝ} (hα : -1 < α) (hat : a ≤ t) :
    (∫ u in Ioo a t, (t - u) ^ α) = (t - a) ^ (α + 1) / (α + 1) := by
  rcases eq_or_lt_of_le hat with rfl | _; · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ α) t, sub_self,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma split_integral_Ioo_inv {a c b : ℝ} {f : ℝ → ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : IntegrableOn f (Ioo a b)) :
    (∫ s in Ioo a b, f s) = (∫ s in Ioo a c, f s) + ∫ s in Ioo c b, f s := by
  have hfic := hf.congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hac hcb,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hfic.mono_set (Ioc_subset_Ioc_right hcb)) (hfic.mono_set (Ioc_subset_Ioc_left hac)),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_Ioo_union_inv {a c b : ℝ} {f : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : IntegrableOn f (Ioo a c)) (h2 : IntegrableOn f (Ioo c b)) : IntegrableOn f (Ioo a b) :=
  (((h1.congr_set_ae Ioo_ae_eq_Ioc.symm).union (h2.congr_set_ae Ioo_ae_eq_Ioc.symm)).congr_set_ae
    (by rw [Ioc_union_Ioc_eq_Ioc hac hcb])).congr_set_ae Ioo_ae_eq_Ioc

private lemma abs_setIntegral_le_of_le_on {s : Set ℝ} {f g : ℝ → ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hfg : ∀ x ∈ s, |f x| ≤ g x) :
    |∫ x in s, f x| ≤ ∫ x in s, g x :=
  (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (integral_mono_ae hf.norm hg
    ((ae_restrict_iff' hs).mpr (ae_of_all _ fun x hx ↦ by
      dsimp only; rw [Real.norm_eq_abs]; exact hfg x hx)))

private lemma setIntegral_mono_of_nonneg {s t : Set ℝ} {g : ℝ → ℝ} (ht : MeasurableSet t)
    (hst : s ⊆ t) (hg : IntegrableOn g t) (hnn : ∀ x ∈ t, 0 ≤ g x) :
    (∫ x in s, g x) ≤ ∫ x in t, g x :=
  setIntegral_mono_set hg ((ae_restrict_iff' ht).mpr (ae_of_all _ hnn))
    (EventuallySubset.of_subset hst)

private lemma rpow_le_scale_max {c x u p : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hlo : c * u ≤ x) (hhi : x ≤ u) : x ^ p ≤ max (c ^ p) 1 * u ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow ((mul_pos hc hu).le.trans hlo) hhi hp).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hu.le p) (le_max_right _ _))
  · exact (Real.rpow_le_rpow_of_nonpos (mul_pos hc hu) hlo hp.le).trans (by
      rw [Real.mul_rpow hc.le hu.le]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le p))

private lemma rpow_one_sub_le_max {ε p : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    (1 - ε) ^ p ≤ max ((1 / 2 : ℝ) ^ p) 1 := by
  simpa only [mul_one, Real.one_rpow] using rpow_le_scale_max (c := 1 / 2) (u := 1) (p := p)
    (by norm_num) zero_lt_one (by linarith [hε.2]) (by linarith [hε.1])

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma beta_pos_inv {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    0 < beta (H + 1 / 2) (3 / 2 - H) := by
  have := two_mul_fbmConstC1_mul_beta hH0 hH1
  have : 0 < 2 * H * fbmConstC1 H := mul_pos (by linarith) (fbmConstC1_pos hH0 hH1); nlinarith

private lemma integrableOn_Ioo_beta_inv {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ a * (t - s) ^ b) (Ioo 0 t) := by
  have h01 : IntegrableOn (fun x : ℝ ↦ x ^ ((a + 1) - 1) * (1 - x) ^ ((b + 1) - 1)) (Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
  rw [show Ioo 0 t = (fun x : ℝ ↦ t * x) '' Ioo 0 1 by
      ext s; exact ⟨fun hs ↦ ⟨s / t, ⟨div_pos hs.1 ht, (div_lt_one ht).mpr hs.2⟩,
        mul_div_cancel₀ s ht.ne'⟩, fun ⟨_, hx, h⟩ ↦ ⟨h ▸ mul_pos ht hx.1, h ▸ by nlinarith [hx.2]⟩⟩,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h)]
  refine IntegrableOn.congr_fun (h01.const_mul (t * t ^ a * t ^ b)) (fun x hx ↦ ?_)
    measurableSet_Ioo
  simp only [smul_eq_mul, abs_of_pos ht, add_sub_cancel_right]
  rw [show t - t * x = t * (1 - x) by ring, Real.mul_rpow ht.le hx.1.le,
    Real.mul_rpow ht.le (sub_pos.mpr hx.2).le]; ring

private lemma integrableOn_Ioo_one_sub_rpow_mul_rpow {H v₀ p : ℝ} (hH1 : H < 1) (hv0 : 0 < v₀) :
    IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (1 / 2 - H) * v ^ p) (Ioo v₀ 1) :=
  (((integrableOn_Ioo_sub_rpow_inv (α := 1 / 2 - H) (by linarith) zero_lt_one).mono_set
    (Ioo_subset_Ioo_left hv0.le)).const_mul (max (v₀ ^ p) 1)).mono'
    (by fun_prop : Measurable fun v : ℝ ↦ (1 - v) ^ (1 / 2 - H) * v ^ p).aestronglyMeasurable
    (ae_Ioo fun v hv ↦ by
      rw [Real.norm_eq_abs, abs_mul, rpow_abs_pos (sub_pos.mpr hv.2), rpow_abs_pos (hv0.trans hv.1)]
      exact (mul_le_mul_of_nonneg_left (show v ^ p ≤ max (v₀ ^ p) 1 by
        simpa only [mul_one, Real.one_rpow] using rpow_le_scale_max (c := v₀) (u := 1) (p := p)
          hv0 zero_lt_one (by linarith [hv.1]) hv.2.le)
        (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)).trans_eq (mul_comm _ _))

private lemma holderOn_bound_zero_inv {C : ℝ≥0} {γ T : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hγ : 0 ≤ γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f t| ≤ (C : ℝ) * t ^ γ := by
  have h := hC.dist_le (x := t) (y := 0) ht ⟨le_rfl, ht.1.trans ht.2⟩
  rwa [Real.dist_eq, hf0, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
    Real.coe_toNNReal _ hγ] at h

private lemma holderOn_dist_le_inv {C : ℝ≥0} {γ T : ℝ} {f : ℝ → ℝ}
    (hγ : 0 ≤ γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : |f s - f t| ≤ (C : ℝ) * |s - t| ^ γ := by
  have h := hC.dist_le hs ht; rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hγ] at h

private lemma holder_aesm_Ioo {C : ℝ≥0} {γ T t : ℝ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T)) (htT : t ≤ T) :
    AEStronglyMeasurable f (volume.restrict (Ioo 0 t)) :=
  ((hC.continuousOn (Real.toNNReal_pos.mpr hγ0)).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right htT))).aestronglyMeasurable measurableSet_Ioo

private lemma integrableOn_rpow_beta_mul_holder {C : ℝ≥0} {γ T t a b : ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hγ0 : 0 < γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T))
    (ht0 : 0 < t) (htT : t ≤ T) (ha : -1 < a + γ) (hb : -1 < b) :
    IntegrableOn (fun s : ℝ ↦ s ^ a * (t - s) ^ b * f s) (Ioo 0 t) :=
  ((integrableOn_Ioo_beta_inv ha hb ht0).const_mul (C : ℝ)).mono'
    (((by fun_prop : Measurable fun s : ℝ ↦ s ^ a * (t - s) ^ b).aestronglyMeasurable).mul
      (holder_aesm_Ioo hγ0 hC htT)) (ae_Ioo fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, rpow_abs_pos hs.1, rpow_abs_pos (sub_pos.mpr hs.2)]
      exact (mul_le_mul_of_nonneg_left
        (holderOn_bound_zero_inv hf0 hγ0.le hC ⟨hs.1.le, hs.2.le.trans htT⟩)
        (mul_nonneg (Real.rpow_nonneg hs.1.le a) (Real.rpow_nonneg (sub_pos.mpr hs.2).le b))
        ).trans_eq (by rw [← rpow_mul_rpow_eq hs.1 rfl]; ring))

private lemma integrableOn_rpow_mul_holder {C : ℝ≥0} {γ T t a : ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hγ0 : 0 < γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T))
    (ht0 : 0 < t) (htT : t ≤ T) (ha : -1 < a + γ) :
    IntegrableOn (fun s : ℝ ↦ s ^ a * f s) (Ioo 0 t) :=
  (integrableOn_rpow_beta_mul_holder (b := 0) hf0 hγ0 hC ht0 htT ha (by norm_num)).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioo

private lemma integrableOn_sub_rpow_mul_holder {C : ℝ≥0} {γ T t b : ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hγ0 : 0 < γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T))
    (ht0 : 0 < t) (htT : t ≤ T) (hb : -1 < b) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ b * f s) (Ioo 0 t) :=
  (integrableOn_rpow_beta_mul_holder (a := 0) hf0 hγ0 hC ht0 htT (by linarith) hb).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioo

private lemma wedge_fubini_Ioo {t θ : ℝ} {K : ℝ → ℝ → ℝ} (hθ : 0 < θ)
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 (θ * t)))))
    (B : ℝ → ℝ → ℝ) (hB_le : ∀ u ∈ Ioo 0 t, ∀ s ∈ Ioo 0 (θ * u), |K u s| ≤ B u s)
    (hB_int : ∀ u ∈ Ioo 0 t, IntegrableOn (B u) (Ioo 0 (θ * u)))
    (hB_outer : IntegrableOn (fun u ↦ ∫ s in Ioo 0 (θ * u), B u s) (Ioo 0 t)) :
    IntegrableOn (fun u ↦ ∫ s in Ioo 0 (θ * u), K u s) (Ioo 0 t) ∧
    IntegrableOn (fun s ↦ ∫ u in Ioo (s / θ) t, K u s) (Ioo 0 (θ * t)) ∧
      (∫ u in Ioo 0 t, ∫ s in Ioo 0 (θ * u), K u s) =
        ∫ s in Ioo 0 (θ * t), ∫ u in Ioo (s / θ) t, K u s := by
  set μ₁ := volume.restrict (Ioo 0 t); set μ₂ := volume.restrict (Ioo 0 (θ * t))
  let G : ℝ → ℝ → ℝ := fun u s ↦ if s < θ * u then K u s else 0
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ₁.prod μ₂) :=
    (show Function.uncurry G = {p : ℝ × ℝ | p.2 < θ * p.1}.indicator (Function.uncurry K) from
      funext fun ⟨_, _⟩ ↦ by simp [G, Set.indicator]) ▸ hK_meas.indicator
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)).measurableSet
  have h_res_u : ∀ u ∈ Ioo 0 t, μ₂.restrict (Iio (θ * u)) = volume.restrict (Ioo 0 (θ * u)) :=
    fun u hu ↦ by
      rw [Measure.restrict_restrict measurableSet_Iio]; congr 1; ext s
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (by nlinarith [hu.2])⟩⟩
  have h_slice_u : ∀ u ∈ Ioo 0 t, (∫ s, G u s ∂μ₂) = ∫ s in Ioo 0 (θ * u), K u s := fun u hu ↦ by
    rw [show G u = (Iio (θ * u)).indicator (K u) from funext fun _ ↦ by simp [G, Set.indicator],
      integral_indicator measurableSet_Iio, h_res_u u hu]
  have h_slice_s : ∀ s ∈ Ioo 0 (θ * t), (∫ u, G u s ∂μ₁) = ∫ u in Ioo (s / θ) t, K u s :=
    fun s hs ↦ by
      rw [show (fun u ↦ G u s) = (Ioi (s / θ)).indicator (fun u ↦ K u s) from funext fun _ ↦ by
          simp only [G, Set.indicator, mem_Ioi, div_lt_iff₀' hθ],
        integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      congr 2; ext u
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (div_pos hs.1 hθ).trans h1, h2⟩⟩
  have hG_int : Integrable (Function.uncurry G) (μ₁.prod μ₂) := by
    rw [integrable_prod_iff hG_meas]
    have h_ae : ∀ᵐ u ∂μ₁, Integrable (fun s ↦ G u s) μ₂ ∧
        (∫ s, ‖G u s‖ ∂μ₂) ≤ ∫ s in Ioo 0 (θ * u), B u s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hG_meas.prodMk_left] with u hu hu_meas
      have hB_ind : Integrable ((Iio (θ * u)).indicator (B u)) μ₂ :=
        (integrable_indicator_iff measurableSet_Iio).mpr (by
          change Integrable (B u) (μ₂.restrict (Iio (θ * u))); rw [h_res_u u hu]; exact hB_int u hu)
      have hG_le : ∀ᵐ s ∂μ₂, ‖G u s‖ ≤ (Iio (θ * u)).indicator (B u) s := ae_Ioo fun s hs ↦ by
        dsimp only [G]; split_ifs with hsu
        · rw [indicator_of_mem hsu, Real.norm_eq_abs]; exact hB_le u hu s ⟨hs.1, hsu⟩
        · simp [indicator_of_notMem (show s ∉ Iio (θ * u) from hsu)]
      have hu_int := hB_ind.mono' hu_meas hG_le
      exact ⟨hu_int, (integral_mono_ae hu_int.norm hB_ind hG_le).trans_eq
        (by rw [integral_indicator measurableSet_Iio, h_res_u u hu])⟩
    exact ⟨h_ae.mono fun _ h ↦ h.1, hB_outer.mono' hG_meas.norm.integral_prod_right'
      (h_ae.mono fun _ hu ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hu.2)⟩
  exact ⟨IntegrableOn.congr_fun
      (hG_int.integral_norm_prod_left.mono' hG_int.aestronglyMeasurable.integral_prod_right'
        (Filter.Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _))
      h_slice_u measurableSet_Ioo,
    IntegrableOn.congr_fun
      (hG_int.integral_norm_prod_right.mono' hG_int.swap.aestronglyMeasurable.integral_prod_right'
        (Filter.Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _))
      h_slice_s measurableSet_Ioo,
    by rw [← setIntegral_congr_fun measurableSet_Ioo h_slice_u,
      ← setIntegral_congr_fun measurableSet_Ioo h_slice_s, integral_integral_swap hG_int]⟩

private lemma tri_fubini_Ioo {t : ℝ} {K : ℝ → ℝ → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))))
    (B : ℝ → ℝ → ℝ) (hB_le : ∀ u ∈ Ioo 0 t, ∀ s ∈ Ioo 0 u, |K u s| ≤ B u s)
    (hB_int : ∀ u ∈ Ioo 0 t, IntegrableOn (B u) (Ioo 0 u))
    (hB_outer : IntegrableOn (fun u ↦ ∫ s in Ioo 0 u, B u s) (Ioo 0 t)) :
    IntegrableOn (fun u ↦ ∫ s in Ioo 0 u, K u s) (Ioo 0 t) ∧
    IntegrableOn (fun s ↦ ∫ u in Ioo s t, K u s) (Ioo 0 t) ∧
      (∫ u in Ioo 0 t, ∫ s in Ioo 0 u, K u s) = ∫ s in Ioo 0 t, ∫ u in Ioo s t, K u s := by
  simpa only [one_mul, div_one] using wedge_fubini_Ioo (t := t) (θ := 1) (K := K) zero_lt_one
    (by simpa only [one_mul] using hK_meas) B (fun u hu s hs ↦ hB_le u hu s (one_mul u ▸ hs))
    (fun u hu ↦ by rw [one_mul]; exact hB_int u hu) (by simpa only [one_mul] using hB_outer)

private lemma integral_Ioo_affine_inv {s t a b : ℝ} (hst : s < t) (g : ℝ → ℝ) :
    (∫ u in Ioo (s + (t - s) * a) (s + (t - s) * b), g u) =
      (t - s) * ∫ v in Ioo a b, g (s + (t - s) * v) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  rw [show Ioo (s + (t - s) * a) (s + (t - s) * b) = (fun v : ℝ ↦ s + (t - s) * v) '' Ioo a b by
      ext u; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(u - s) / (t - s), ⟨(lt_div_iff₀ hts).mpr (by linarith),
        (div_lt_iff₀ hts).mpr (by linarith)⟩, by rw [mul_div_cancel₀ _ hts.ne']; ring⟩,
        fun ⟨_, hv, h⟩ ↦ ⟨h ▸ by nlinarith [hv.1], h ▸ by nlinarith [hv.2]⟩⟩,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v _ ↦ by
        simpa using (((hasDerivAt_id v).const_mul (t - s)).const_add s).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hts.ne' (add_left_cancel h))]
  simp_rw [smul_eq_mul, abs_of_pos hts, integral_const_mul]

private lemma integral_beta_sub_Ioo_inv {a b s r : ℝ} (ha : 0 < a) (hb : 0 < b) (hsr : s < r) :
    (∫ t in Ioo s r, (r - t) ^ (a - 1) * (t - s) ^ (b - 1)) =
      (r - s) ^ (a + b - 1) * beta b a := by
  have hrs : 0 < r - s := sub_pos.mpr hsr
  rw [show Ioo s r = Ioo (s + (r - s) * 0) (s + (r - s) * 1) by ring_nf,
    integral_Ioo_affine_inv hsr, setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ (by
      rw [show r - (s + (r - s) * v) = (r - s) * (1 - v) by ring,
        show s + (r - s) * v - s = (r - s) * v by ring,
        Real.mul_rpow hrs.le (sub_pos.mpr hv.2).le, Real.mul_rpow hrs.le hv.1.le,
        ← rpow_mul_rpow_eq hrs (by ring : a - 1 + (b - 1) = a + b - 2)]; ring :
        (r - (s + (r - s) * v)) ^ (a - 1) * (s + (r - s) * v - s) ^ (b - 1) =
          (r - s) ^ (a + b - 2) * (v ^ (b - 1) * (1 - v) ^ (a - 1))),
    integral_const_mul, ← mul_assoc, self_mul_rpow_eq hrs (by ring : 1 + (a + b - 2) = a + b - 1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hb ha]

private lemma tendsto_integral_Ioo_left_cutoff {a b : ℝ} {g : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hg : IntegrableOn g (Ioo a b)) :
    Tendsto (fun ε : ℝ ↦ ∫ s in Ioo a ((1 - ε) * b), g s) (𝓝[>] 0) (𝓝 (∫ s in Ioo a b, g s)) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  refine (tendsto_congr' (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ s in Ioo a ((1 - ε) * b), g s) =
      ∫ s in Ioo a b, (Ioo a ((1 - ε) * b)).indicator g s by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right (by nlinarith [hε.1, hb]))])).mpr
    (tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
      (Filter.Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioo)
      (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ norm_indicator_le_norm_self _ _)
      hg.norm (ae_Ioo fun s hs ↦ tendsto_const_nhds.congr' ?_))
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hs.2) hb)] with ε hε
  exact (indicator_of_mem (show s ∈ Ioo a ((1 - ε) * b) from
    ⟨hs.1, by have := (lt_div_iff₀ hb).mp hε.2; linarith⟩) g).symm

private lemma integral_sub_rpow_mul_fbmPathY {H T γ t β : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hγ0 : 0 < γ) (hγH : H - 1 / 2 < γ) (hβ : -1 < β)
    (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T)) (ht_pos : 0 < t) (htT : t ≤ T) :
    (∫ u in Ioo 0 t, (t - u) ^ β * fbmPathY H f u) =
      ∫ s in Ioo 0 t, (s ^ (1 / 2 - H) * (t - s) ^ β -
        ((1 / 2 - H) / (β + 1)) * s ^ (-1 / 2 - H) * (t - s) ^ (β + 1)) * f s := by
  have h1_int : IntegrableOn (fun u ↦ (t - u) ^ β * u ^ (1 / 2 - H) * f u) (Ioo 0 t) :=
    IntegrableOn.congr_fun (integrableOn_rpow_beta_mul_holder (a := 1 / 2 - H) (b := β) hf0 hγ0
      hhold ht_pos htT (by linarith) hβ) (fun _ _ ↦ by ring) measurableSet_Ioo
  let K : ℝ → ℝ → ℝ := fun u s ↦ (t - u) ^ β * (s ^ (-1 / 2 - H) * f s)
  have hfub := tri_fubini_Ioo (t := t) (K := K)
    ((((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ β * p.2 ^ (-1 / 2 - H)
      ).aestronglyMeasurable).mul (holder_aesm_Ioo hγ0 hhold htT).comp_snd).congr
      (ae_of_all _ fun ⟨_, _⟩ ↦ by dsimp [K]; ring))
    (fun u s ↦ (C : ℝ) * (t - u) ^ β * s ^ (-1 / 2 - H + γ))
    (fun u hu s hs ↦ by
      dsimp only [K]; rw [abs_mul, abs_mul, rpow_abs_pos (sub_pos.mpr hu.2), rpow_abs_pos hs.1]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (holderOn_bound_zero_inv hf0 hγ0.le hhold ⟨hs.1.le, (hs.2.trans hu.2).le.trans htT⟩)
        (Real.rpow_nonneg hs.1.le _)) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)).trans_eq
        (by rw [← rpow_mul_rpow_eq hs.1 (rfl : -1 / 2 - H + γ = _)]; ring))
    (fun u hu ↦ (integrableOn_Ioo_rpow_inv (α := -1 / 2 - H + γ) (by linarith) hu.1).const_mul _)
    (IntegrableOn.congr_fun ((integrableOn_Ioo_beta_inv (a := 1 / 2 - H + γ) (b := β) (by linarith)
        hβ ht_pos).const_mul ((C : ℝ) / (1 / 2 - H + γ))) (fun u hu ↦ by
        symm; rw [integral_const_mul, integral_Ioo_rpow_zero (α := -1 / 2 - H + γ)
          (by linarith) hu.1.le, show -1 / 2 - H + γ + 1 = 1 / 2 - H + γ by ring]; ring)
      measurableSet_Ioo)
  have h2_inner : EqOn (fun s ↦ ∫ u in Ioo s t, K u s)
      (fun s ↦ (1 / (β + 1)) * s ^ (-1 / 2 - H) * (t - s) ^ (β + 1) * f s) (Ioo 0 t) :=
    fun _ hs ↦ by
      dsimp only [K]; rw [integral_mul_const, mul_comm, integral_Ioo_sub_rpow_inv hβ hs.2.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      (by rw [fbmPathY_apply_of_pos hu.1]; ring : (t - u) ^ β * fbmPathY H f u =
        (t - u) ^ β * u ^ (1 / 2 - H) * f u -
          (1 / 2 - H) * ((t - u) ^ β * ∫ s in Ioo 0 u, s ^ (-1 / 2 - H) * f s)),
    integral_sub h1_int ((IntegrableOn.congr_fun hfub.1 (fun _ _ ↦ by
      dsimp [K]; rw [integral_const_mul]) measurableSet_Ioo).const_mul _),
    integral_const_mul, show (∫ u in Ioo 0 t, (t - u) ^ β * ∫ s in Ioo 0 u, s ^ (-1 / 2 - H) * f s)
      = ∫ s in Ioo 0 t, (1 / (β + 1)) * s ^ (-1 / 2 - H) * (t - s) ^ (β + 1) * f s by
        rw [setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (integral_const_mul _ _).symm,
          hfub.2.2, setIntegral_congr_fun measurableSet_Ioo h2_inner],
    ← integral_const_mul, ← integral_sub h1_int ((IntegrableOn.congr_fun hfub.2.1 h2_inner
      measurableSet_Ioo).const_mul _)]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

private lemma integral_Ioo_mul_rpow_sub {p s a t : ℝ} (hsa : s < a) (hat : a ≤ t) :
    p * ∫ u in Ioo a t, (u - s) ^ (p - 1) = (t - s) ^ p - (a - s) ^ p := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ (x - s) ^ p)
    (f' := fun x ↦ p * (x - s) ^ (p - 1)) (a := a) (b := t) (fun x hx ↦ by
      rw [uIcc_of_le hat] at hx; exact hasDerivAt_rpow_sub (sub_pos.mpr (lt_of_lt_of_le hsa hx.1)))
    ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const fun _
      (hu : _ ∈ Icc a t) ↦ Or.inl (sub_pos.mpr (lt_of_lt_of_le hsa hu.1)).ne')
      ).intervalIntegrable_of_Icc hat)
  rwa [intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo,
    integral_const_mul] at hftc

private lemma tail_rpow_holder_bound {T γ t u ε p q : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T))
    (hu : u ∈ Ioo 0 t) (htT : t ≤ T) (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hq : -1 < q + γ) :
    IntegrableOn (fun s ↦ s ^ p * (u - s) ^ q * (f s - f u)) (Ioo ((1 - ε) * u) u) ∧
    |∫ s in Ioo ((1 - ε) * u) u, s ^ p * (u - s) ^ q * (f s - f u)| ≤
      max ((1 / 2 : ℝ) ^ p) 1 / (q + γ + 1) * (C : ℝ) * u ^ (p + q + γ + 1) := by
  set A : ℝ := max ((1 / 2 : ℝ) ^ p) 1
  have hsub : Ioo ((1 - ε) * u) u ⊆ Ioo 0 u := Ioo_subset_Ioo_left (by nlinarith [hε.2, hu.1])
  have hdom : IntegrableOn (fun s ↦ A * u ^ p * (C : ℝ) * (u - s) ^ (q + γ)) (Ioo 0 u) :=
    (integrableOn_Ioo_sub_rpow_inv hq hu.1).const_mul _
  have hpt : ∀ s ∈ Ioo ((1 - ε) * u) u,
      |s ^ p * (u - s) ^ q * (f s - f u)| ≤ A * u ^ p * (C : ℝ) * (u - s) ^ (q + γ) :=
    fun s hs ↦ by
      have hs_half : (1 / 2 : ℝ) * u ≤ s := by nlinarith [hε.2, hu.1, hs.1]
      have hs0 : 0 < s := lt_of_lt_of_le (by linarith [hu.1]) hs_half
      have hfd := holderOn_dist_le_inv hγ0.le hhold
        ⟨hs0.le, (hs.2.trans hu.2).le.trans htT⟩ ⟨hu.1.le, hu.2.le.trans htT⟩
      rw [abs_sub_comm s u, abs_of_pos (sub_pos.mpr hs.2)] at hfd
      rw [abs_mul, abs_mul, rpow_abs_pos hs0, rpow_abs_pos (sub_pos.mpr hs.2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right
        (rpow_le_scale_max (by norm_num) hu.1 hs_half hs.2.le)
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) hfd (abs_nonneg _)
        (mul_nonneg (mul_nonneg (le_max_of_le_right zero_le_one) (Real.rpow_nonneg hu.1.le _))
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))).trans_eq
        (by rw [← rpow_mul_rpow_eq (sub_pos.mpr hs.2) rfl]; ring)
  have hint := (hdom.mono_set hsub).mono'
    (((by fun_prop : Measurable fun s : ℝ ↦ s ^ p * (u - s) ^ q).aestronglyMeasurable).mul
      (((holder_aesm_Ioo hγ0 hhold htT).mono_set (hsub.trans (Ioo_subset_Ioo_right hu.2.le))).sub
        aestronglyMeasurable_const)) (ae_Ioo fun s hs ↦ Real.norm_eq_abs _ ▸ hpt s hs)
  refine ⟨hint, (abs_setIntegral_le_of_le_on measurableSet_Ioo hint (hdom.mono_set hsub) hpt).trans
    ((setIntegral_mono_of_nonneg measurableSet_Ioo hsub hdom fun s hs ↦ by
      have : 0 ≤ A := le_max_of_le_right zero_le_one
      have := hu.1.le; have := (sub_pos.mpr hs.2).le; positivity).trans_eq ?_)⟩
  rw [integral_const_mul, integral_Ioo_sub_rpow_inv hq hu.1.le, sub_zero]
  linear_combination A / (q + γ + 1) * (C : ℝ) *
    rpow_mul_rpow_eq hu.1 (by ring : p + (q + γ + 1) = p + q + γ + 1)

private lemma wedge_fubini_rpow_holder {T γ t θ a d b c : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hγ0 : 0 < γ) (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T))
    (ht_pos : 0 < t) (htT : t ≤ T) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (ha : -1 < a) (hc : -1 < c + γ) (hsum : -1 < d + b + c + γ + 1) :
    let K : ℝ → ℝ → ℝ := fun u s ↦ (t - u) ^ a * u ^ d * (u - s) ^ b * s ^ c * f s
    IntegrableOn (fun u ↦ ∫ s in Ioo 0 (θ * u), K u s) (Ioo 0 t) ∧
    IntegrableOn (fun s ↦ ∫ u in Ioo (s / θ) t, K u s) (Ioo 0 (θ * t)) ∧
      ((∫ u in Ioo 0 t, ∫ s in Ioo 0 (θ * u), K u s) =
        ∫ s in Ioo 0 (θ * t), ∫ u in Ioo (s / θ) t, K u s) ∧
    (∀ u ∈ Ioo 0 t, IntegrableOn (K u) (Ioo 0 (θ * u))) := by
  intro K; set A : ℝ := max ((1 - θ) ^ b) 1; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hB_le : ∀ u ∈ Ioo 0 t, ∀ s ∈ Ioo 0 (θ * u),
      |K u s| ≤ (C : ℝ) * A * (t - u) ^ a * u ^ (d + b) * s ^ (c + γ) := fun u hu s hs ↦ by
    have hsu : s < u := hs.2.trans (by nlinarith [hu.1, hθ.2])
    dsimp only [K]; rw [abs_mul, abs_mul, abs_mul, abs_mul, rpow_abs_pos (sub_pos.mpr hu.2),
      rpow_abs_pos hu.1, rpow_abs_pos (sub_pos.mpr hsu), rpow_abs_pos hs.1]
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul
      (rpow_le_scale_max (x := u - s) (p := b) h1θ hu.1 (by linarith [hs.2]) (by linarith [hs.1]))
      (holderOn_bound_zero_inv hf0 hγ0.le hhold ⟨hs.1.le, (hsu.trans hu.2).le.trans htT⟩)
      (abs_nonneg _) (mul_nonneg (le_max_of_le_right zero_le_one) (Real.rpow_nonneg hu.1.le _)))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le a)
        (Real.rpow_nonneg hu.1.le d)) (Real.rpow_nonneg hs.1.le c))
    refine (by ring : (t - u) ^ a * u ^ d * (u - s) ^ b * s ^ c * |f s| =
      (t - u) ^ a * u ^ d * s ^ c * ((u - s) ^ b * |f s|)) ▸ h2.trans_eq (by
        rw [← rpow_mul_rpow_eq hu.1 rfl, ← rpow_mul_rpow_eq hs.1 rfl]; ring)
  have hB_int : ∀ u ∈ Ioo 0 t, IntegrableOn
      (fun s ↦ (C : ℝ) * A * (t - u) ^ a * u ^ (d + b) * s ^ (c + γ)) (Ioo 0 (θ * u)) :=
    fun u hu ↦ (integrableOn_Ioo_rpow_inv hc (mul_pos hθ.1 hu.1)).const_mul _
  have hfub := wedge_fubini_Ioo (t := t) (K := K) hθ.1
    (((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ a * p.1 ^ d * (p.1 - p.2) ^ b *
      p.2 ^ c).aestronglyMeasurable).mul (((holder_aesm_Ioo hγ0 hhold htT).mono_set
        (Ioo_subset_Ioo_right (by nlinarith [ht_pos, hθ.2]))).comp_snd))
    _ hB_le hB_int (IntegrableOn.congr_fun ((integrableOn_Ioo_beta_inv hsum ha ht_pos).const_mul
      ((C : ℝ) * A * θ ^ (c + γ + 1) / (c + γ + 1))) (fun u hu ↦ by
        symm; rw [integral_const_mul, integral_Ioo_rpow_zero hc (mul_pos hθ.1 hu.1).le,
          Real.mul_rpow hθ.1.le hu.1.le]
        linear_combination (C : ℝ) * A * (t - u) ^ a * (θ ^ (c + γ + 1) / (c + γ + 1)) *
          rpow_mul_rpow_eq hu.1 (by ring : (d + b) + (c + γ + 1) = d + b + c + γ + 1))
      measurableSet_Ioo)
  exact ⟨hfub.1, hfub.2.1, hfub.2.2, fun u hu ↦ (hB_int u hu).mono'
    (((by fun_prop : Measurable fun s : ℝ ↦ (t - u) ^ a * u ^ d * (u - s) ^ b *
      s ^ c).aestronglyMeasurable).mul ((holder_aesm_Ioo hγ0 hhold htT).mono_set
        (Ioo_subset_Ioo_right (by nlinarith [hu.1, hu.2, hθ.2]))))
    (ae_Ioo fun s hs ↦ Real.norm_eq_abs _ ▸ hB_le u hu s hs)⟩
end PrivateHelpers

/-! ### Section 2: Abel Integral Injectivity and Martingale Inversion -/
section AbelInjectivity

/-- **Injectivity of the Abel power-law integral operator**: for `0 < H < 1` and `0 < T`, two
continuous functions on `[0, T]` whose Abel convolutions with `(t - s) ^ (1 / 2 - H)` agree for all
`t ∈ [0, T]` coincide everywhere on `[0, T]`. -/
theorem abel_rpow_integral_injective {H T : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    (hy₁ : ContinuousOn y₁ (Icc 0 T)) (hy₂ : ContinuousOn y₂ (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T,
      (∫ s in Ioo 0 t, (t - s) ^ (1 / 2 - H) * y₁ s) =
        ∫ s in Ioo 0 t, (t - s) ^ (1 / 2 - H) * y₂ s) :
    ∀ t ∈ Icc 0 T, y₁ t = y₂ t := by
  let d : ℝ → ℝ := fun s ↦ y₁ s - y₂ s; have hd_cont : ContinuousOn d (Icc 0 T) := hy₁.sub hy₂
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₂
  set M : ℝ := max (max M₁ M₂) 0
  have hle : ∀ s ∈ Icc 0 T, |y₁ s| ≤ M ∧ |y₂ s| ≤ M ∧ |d s| ≤ 2 * M := fun s hs ↦ by
    have h1 : |y₁ s| ≤ M := le_max_of_le_left (le_max_of_le_left (Real.norm_eq_abs _ ▸ hM₁ s hs))
    have h2 : |y₂ s| ≤ M := le_max_of_le_left (le_max_of_le_right (Real.norm_eq_abs _ ▸ hM₂ s hs))
    exact ⟨h1, h2, (abs_sub _ _).trans (by linarith)⟩
  have hd_abel : ∀ t ∈ Icc 0 T, (∫ s in Ioo 0 t, (t - s) ^ (1 / 2 - H) * d s) = 0 := by
    intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · simp
    have mk_int : ∀ {y : ℝ → ℝ}, ContinuousOn y (Icc 0 T) → (∀ s ∈ Icc 0 T, |y s| ≤ M) →
        IntegrableOn (fun s ↦ (t - s) ^ (1 / 2 - H) * y s) (Ioo 0 t) := fun hy hby ↦
      ((integrableOn_Ioo_sub_rpow_inv (α := 1 / 2 - H) (by linarith) ht_pos).const_mul M).mono'
        (((by fun_prop : Measurable fun s : ℝ ↦ (t - s) ^ (1 / 2 - H)).aestronglyMeasurable).mul
          ((hy.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
            ).aestronglyMeasurable measurableSet_Ioo)) (ae_Ioo fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, rpow_abs_pos (sub_pos.mpr hs.2), mul_comm]
          exact mul_le_mul_of_nonneg_right (hby s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
            (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    rw [show (fun s ↦ (t - s) ^ (1 / 2 - H) * d s) = fun s ↦ (t - s) ^ (1 / 2 - H) * y₁ s -
          (t - s) ^ (1 / 2 - H) * y₂ s from funext fun _ ↦ by dsimp [d]; ring,
      integral_sub (mk_int hy₁ fun s hs ↦ (hle s hs).1) (mk_int hy₂ fun s hs ↦ (hle s hs).2.1),
      heq t ht, sub_self]
  have hd_lin : ∀ r ∈ Icc 0 T, (∫ s in Ioo 0 r, (r - s) * d s) = 0 := by
    intro r hr; rcases eq_or_lt_of_le hr.1 with rfl | hr_pos; · simp
    let K : ℝ → ℝ → ℝ := fun t s ↦ (r - t) ^ (H - 1 / 2) * ((t - s) ^ (1 / 2 - H) * d s)
    have hswap := (tri_fubini_Ioo (t := r) (K := K)
      ((((by fun_prop : Measurable fun p : ℝ × ℝ ↦ (r - p.1) ^ (H - 1 / 2) *
        (p.1 - p.2) ^ (1 / 2 - H)).aestronglyMeasurable).mul ((hd_cont.mono (Ioo_subset_Icc_self
        |>.trans (Icc_subset_Icc_right hr.2))).aestronglyMeasurable measurableSet_Ioo).comp_snd
        ).congr (ae_of_all _ fun ⟨_, _⟩ ↦ by dsimp [K]; ring))
      (fun t s ↦ (2 * M) * (r - t) ^ (H - 1 / 2) * (t - s) ^ (1 / 2 - H))
      (fun t ht s hs ↦ by
        dsimp only [K]; rw [abs_mul, abs_mul, rpow_abs_pos (sub_pos.mpr ht.2),
          rpow_abs_pos (sub_pos.mpr hs.2), ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hle s ⟨hs.1.le, (hs.2.trans ht.2).le.trans hr.2⟩).2.2
          (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
            (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))).trans_eq (by ring))
      (fun t ht ↦ (integrableOn_Ioo_sub_rpow_inv (α := 1 / 2 - H) (by linarith) ht.1).const_mul _)
      (IntegrableOn.congr_fun ((integrableOn_Ioo_beta_inv (a := 3 / 2 - H) (b := H - 1 / 2)
        (by linarith) (by linarith) hr_pos).const_mul (2 * M / (3 / 2 - H))) (fun t ht ↦ by
          symm; rw [integral_const_mul, integral_Ioo_sub_rpow_inv (by linarith) ht.1.le,
            sub_zero, show (1 / 2 - H : ℝ) + 1 = 3 / 2 - H by ring]; ring) measurableSet_Ioo)).2.2
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ show (∫ s in Ioo 0 t, K t s) = 0 from by
        dsimp [K]; rw [integral_const_mul, hd_abel t ⟨ht.1.le, ht.2.le.trans hr.2⟩, mul_zero],
      integral_zero, setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ by
        dsimp only [K]
        have hb := integral_beta_sub_Ioo_inv (a := H + 1 / 2) (b := 3 / 2 - H)
          (by linarith) (by linarith) hs.2
        rw [show H + 1 / 2 - 1 = H - 1 / 2 by ring, show 3 / 2 - H - 1 = 1 / 2 - H by ring,
          show H + 1 / 2 + (3 / 2 - H) - 1 = 1 by ring, Real.rpow_one] at hb
        rw [show (∫ t in Ioo s r, (r - t) ^ (H - 1 / 2) * ((t - s) ^ (1 / 2 - H) * d s)) =
            d s * ∫ t in Ioo s r, (r - t) ^ (H - 1 / 2) * (t - s) ^ (1 / 2 - H) by
            rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
              ring, hb]; ring : EqOn (fun s ↦ ∫ t in Ioo s r, K t s)
            (fun s ↦ beta (3 / 2 - H) (H + 1 / 2) * ((r - s) * d s)) (Ioo 0 r)),
      integral_const_mul] at hswap
    exact (mul_eq_zero.mp hswap.symm).resolve_left (beta_comm _ _ ▸ beta_pos_inv hH0 hH1).ne'
  let F₁ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, d s
  let F₂ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, s * d s
  have hF_rel : ∀ r ∈ Icc 0 T, r * F₁ r - F₂ r = 0 := fun r hr ↦ by
    have hsd : IntegrableOn (fun s ↦ s * d s) (Ioo 0 r) := ((continuousOn_id.mul hd_cont).mono
      (Icc_subset_Icc_right hr.2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    dsimp only [F₁, F₂]
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
      ← integral_sub (((hd_cont.mono (Icc_subset_Icc_right hr.2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul r) hsd,
      show (fun s ↦ r * d s - s * d s) = fun s ↦ (r - s) * d s from funext fun _ ↦ by ring,
      hd_lin r hr]
  have mk_deriv : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) →
      ∀ r ∈ Ioo 0 T, HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g r) r := fun hg r hr ↦
    intervalIntegral.integral_hasDerivAt_right ((hg.intervalIntegrable_of_Icc hT.le).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hr)))
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hg.continuousAt (Icc_mem_nhds hr.1 hr.2))
  have hF₁_zero : ∀ r ∈ Ioo 0 T, F₁ r = 0 := fun r hr ↦ by
    have h2 : HasDerivAt F₂ (r * d r) r := mk_deriv (continuousOn_id.mul hd_cont) r hr
    exact (show HasDerivAt (fun x ↦ x * F₁ x - F₂ x) (F₁ r) r by
      convert ((hasDerivAt_id' r).mul (mk_deriv hd_cont r hr)).sub h2 using 1; ring).unique
      ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds hr.1 hr.2) fun x hx ↦ hF_rel x (Ioo_subset_Icc_self hx)))
  have hd_zero_Ioo : EqOn d (fun _ ↦ 0) (Ioo 0 T) := fun r hr ↦
    (mk_deriv hd_cont r hr).unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hr.2) hF₁_zero))
  exact fun t ht ↦ sub_eq_zero.mp (hd_zero_Ioo.of_subset_closure hd_cont continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht)

/-- **Martingale-to-Brownian Abel inversion**: for `0 < H < 1` and a continuous path `m` on
`[0, T]` with `m 0 = 0` and `|m t| ≤ C * t ^ β` (`β > max 0 (1 / 2 - H)`), applying `fbmPathY H`
to `fbmPathBFromM H m` recovers `m` up to the factor `fbmConstCH H / (2 * H)`. -/
theorem fbmPathY_fbmPathBFromM {H T C β : ℝ} {m : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hm0 : m 0 = 0)
    (hC : 0 ≤ C) (hβ : 0 < β) (hHβ : 1 / 2 - H < β)
    (hm_cont : ContinuousOn m (Icc 0 T)) (hm_le : ∀ t ∈ Icc 0 T, |m t| ≤ C * t ^ β) :
    ∀ t ∈ Icc 0 T, (fbmConstCH H / (2 * H)) * fbmPathY H (fbmPathBFromM H m) t = m t := by
  have hB_eq : fbmPathBFromM H m = fun s ↦ (2 * H / fbmConstCH H) * yPathToFBM H m s := by
    ext s; rcases le_or_gt s 0 with hs | hs
    · rw [fbmPathBFromM_of_le hs, yPathToFBM_of_le hs, mul_zero]
    · rw [fbmPathBFromM_apply_of_pos hs, yPathToFBM_apply_of_pos hs]
  have : fbmConstCH H ≠ 0 := (fbmConstCH_pos hH0 hH1).ne'; have : 2 * H ≠ 0 := by positivity
  intro t ht
  rw [hB_eq, fbmPathY_smul, fbmPathY_yPathToFBM hT hm0 hC hβ hHβ hm_cont hm_le t ht]; field_simp
end AbelInjectivity

/-! ### Section 3: Abel–Martingale Identity via Proportional Cutoff -/
section AbelMartingale
private lemma continuousOn_fbmPartialWeightDeriv_s {H u a b : ℝ} (ha : 0 < a) (hb : b < u) :
    ContinuousOn (fbmPartialWeightDeriv H u) (Icc a b) := by
  rw [show fbmPartialWeightDeriv H u = fun s ↦ fbmConstC1 H * (1 / 2 - H) *
      (s ^ (-1 / 2 - H) * (u - s) ^ (1 / 2 - H) - s ^ (1 / 2 - H) * (u - s) ^ (-1 / 2 - H))
    from funext fun s ↦ fbmPartialWeightDeriv_apply H u s]
  have hp : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ x ^ p) (Icc a b) := fun _ ↦
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (lt_of_lt_of_le ha hx.1).ne'
  have hq : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ (u - x) ^ p) (Icc a b) := fun _ ↦
    (continuousOn_const.sub continuousOn_id).rpow_const fun _ hx ↦
      Or.inl (sub_pos.mpr (lt_of_le_of_lt hx.2 hb)).ne'
  exact continuousOn_const.mul (((hp _).mul (hq _)).sub ((hp _).mul (hq _)))

private lemma integral_fbmPartialWeightDeriv_s_Ioo {H u a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < u) :
    (∫ s in Ioo a b, fbmPartialWeightDeriv H u s) =
      fbmWeightKernel H u b - fbmWeightKernel H u a := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fbmWeightKernel H u) (f' := fbmPartialWeightDeriv H u) (a := a) (b := b) (fun s hs ↦ by
      rw [uIcc_of_le hab] at hs
      have hs0 : 0 < s := lt_of_lt_of_le ha hs.1; have hsu : s < u := lt_of_le_of_lt hs.2 hb
      refine (((hasDerivAt_rpow_id (p := 1 / 2 - H) hs0).const_mul (fbmConstC1 H)).mul
        (hasDerivAt_sub_rpow (c := u) (p := 1 / 2 - H) (sub_pos.mpr hsu)) |>.congr_deriv (by
          rw [show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring, fbmPartialWeightDeriv_apply]; ring)
        ).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs0 hsu)
          fun _ hx ↦ fbmWeightKernel_apply_of_mem_Ioo hx))
    ((continuousOn_fbmPartialWeightDeriv_s ha hb).intervalIntegrable_of_Icc hab)
  rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc

/-- **Abel–martingale integral identity**: for `0 < H < 1`, `0 ≤ T`, and a `γ`-Hölder path `f`
on `[0, T]` with `f 0 = 0` and `max 0 (2 * H - 1) < γ`, the Abel convolution of `fbmPathY H f`
against `fbmConstC1 H * (t - s) ^ (1 / 2 - H)` equals the indefinite integral of `fbmPathM H f`. -/
theorem abel_fbmPathY_eq_integral_fbmPathM {H T γ : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hf0 : f 0 = 0)
    (hγ0 : 0 < γ) (hγ2H : 2 * H - 1 < γ) (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      fbmConstC1 H * ∫ s in Ioo 0 t, (t - s) ^ (1 / 2 - H) * fbmPathY H f s =
        ∫ u in Ioo 0 t, fbmPathM H f u := by
  have hc1_pos := fbmConstC1_pos hH0 hH1; have hγH : H - 1 / 2 < γ := by linarith
  have hf_cont : ContinuousOn f (Icc 0 T) := hhold.continuousOn (Real.toNNReal_pos.mpr hγ0)
  obtain ⟨K_M, _, hM_bd, _⟩ := fbmPathM_abs_le_and_continuousOn hH0 hH1 hT hf0 hγ0 hγ2H hhold
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · simp
  have h_pow_f_int := integrableOn_rpow_mul_holder (a := 1 - 2 * H) hf0 hγ0 hhold ht_pos ht.2
    (by linarith)
  let M_eps : ℝ → ℝ → ℝ := fun ε u ↦ fbmWeightKernel H u (u / 2) * f u -
    (∫ s in Ioo 0 (u / 2), fbmPartialWeightDeriv H u s * f s) -
    ∫ s in Ioo (u / 2) ((1 - ε) * u), fbmPartialWeightDeriv H u s * (f s - f u)
  let gM : ℝ → ℝ := fun s ↦ (s ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) -
    (1 / 2 - H) / (3 / 2 - H) * s ^ (-1 / 2 - H) * (t - s) ^ (3 / 2 - H)) * f s
  have hM_eps_rw : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Ioo 0 t,
      M_eps ε u = fbmWeightKernel H u ((1 - ε) * u) * f u -
        ∫ s in Ioo 0 ((1 - ε) * u), fbmPartialWeightDeriv H u s * f s := fun ε hε u hu ↦ by
    have ⟨hhalf_pos, hhalf_lt, hθu_lt⟩ : 0 < u / 2 ∧ u / 2 < (1 - ε) * u ∧ (1 - ε) * u < u :=
      ⟨half_pos hu.1, by nlinarith [hε.2, hu.1], by nlinarith [hε.1, hu.1]⟩
    have hpd_cont := continuousOn_fbmPartialWeightDeriv_s (H := H) hhalf_pos hθu_lt
    have hi_mid_f : IntegrableOn (fun s ↦ fbmPartialWeightDeriv H u s * f s)
        (Ioo (u / 2) ((1 - ε) * u)) := (hpd_cont.mul (hf_cont.mono fun _ hs ↦
      ⟨hhalf_pos.le.trans hs.1, (hs.2.trans hθu_lt.le).trans (hu.2.le.trans ht.2)⟩)
      ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    dsimp only [M_eps]
    rw [show (fun s ↦ fbmPartialWeightDeriv H u s * (f s - f u)) = fun s ↦
          fbmPartialWeightDeriv H u s * f s - fbmPartialWeightDeriv H u s * f u
          from funext fun _ ↦ by ring,
      integral_sub hi_mid_f ((hpd_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _),
      integral_mul_const, integral_fbmPartialWeightDeriv_s_Ioo hhalf_pos hhalf_lt.le hθu_lt,
      split_integral_Ioo_inv hhalf_pos.le hhalf_lt.le (integrableOn_Ioo_union_inv hhalf_pos.le
        hhalf_lt.le (hM_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).1 hi_mid_f)]; ring
  have hmain_int : IntegrableOn gM (Ioo 0 t) := IntegrableOn.congr_fun
    ((integrableOn_rpow_beta_mul_holder (a := 1 / 2 - H) (b := 1 / 2 - H) hf0 hγ0 hhold ht_pos
        ht.2 (by linarith) (by linarith)).sub
      ((integrableOn_rpow_beta_mul_holder (a := -1 / 2 - H) (b := 3 / 2 - H) hf0 hγ0 hhold ht_pos
        ht.2 (by linarith) (by linarith)).const_mul ((1 / 2 - H) / (3 / 2 - H))))
    (fun _ _ ↦ by dsimp only [gM, Pi.sub_apply]; ring) measurableSet_Ioo
  have hM_eps_eq : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), IntegrableOn (M_eps ε) (Ioo 0 t) ∧
      (∫ u in Ioo 0 t, M_eps ε u) = fbmConstC1 H * (∫ s in Ioo 0 ((1 - ε) * t), gM s) +
        fbmConstC1 H * (1 - ε) ^ (1 / 2 - H) * ε ^ (1 / 2 - H) *
          (∫ u in Ioo ((1 - ε) * t) t, u ^ (1 - 2 * H) * f u) +
        fbmConstC1 H * ε ^ (1 / 2 - H) * ((1 - ε) ^ (1 / 2 - H) - (1 - ε) ^ (H - 1 / 2)) *
          (∫ s in Ioo 0 ((1 - ε) * t), s ^ (1 - 2 * H) * f s) +
        fbmConstC1 H * ((1 / 2 - H) / (3 / 2 - H)) * (ε / (1 - ε)) ^ (3 / 2 - H) *
          (∫ s in Ioo 0 ((1 - ε) * t), s ^ (1 - 2 * H) * f s) := by
    intro ε hε; set θ : ℝ := 1 - ε
    have ⟨hθ_pos, hθ_lt, hθt_lt⟩ : 0 < θ ∧ θ < 1 ∧ θ * t < t :=
      ⟨by linarith [hε.2], by linarith [hε.1], by nlinarith [ht_pos, hε.1]⟩
    have hw_eq : EqOn (fun u ↦ fbmWeightKernel H u (θ * u) * f u)
        (fun u ↦ fbmConstC1 H * θ ^ (1 / 2 - H) * ε ^ (1 / 2 - H) * (u ^ (1 - 2 * H) * f u))
        (Ioo 0 t) := fun u hu ↦ by
      dsimp only
      rw [fbmWeightKernel_apply_of_mem_Ioo ⟨mul_pos hθ_pos hu.1, by nlinarith [hu.1, hθ_lt]⟩,
        show u - θ * u = ε * u by dsimp [θ]; ring, Real.mul_rpow hθ_pos.le hu.1.le,
        Real.mul_rpow hε.1.le hu.1.le,
        ← rpow_mul_rpow_eq hu.1 (by ring : (1 / 2 - H) + (1 / 2 - H) = 1 - 2 * H)]; ring
    have hw_int := IntegrableOn.congr_fun (h_pow_f_int.const_mul _)
      (fun _ hu ↦ (hw_eq hu).symm) measurableSet_Ioo
    have hf1 := wedge_fubini_rpow_holder (a := 0) (d := 0) (b := 1 / 2 - H) (c := -1 / 2 - H)
      hf0 hγ0 hhold ht_pos ht.2 ⟨hθ_pos, hθ_lt⟩ (by norm_num) (by linarith) (by linarith)
    have hf2 := wedge_fubini_rpow_holder (a := 0) (d := 0) (b := -1 / 2 - H) (c := 1 / 2 - H)
      hf0 hγ0 hhold ht_pos ht.2 ⟨hθ_pos, hθ_lt⟩ (by norm_num) (by linarith) (by linarith)
    let K₁ : ℝ → ℝ → ℝ := fun u s ↦
      (t - u) ^ (0 : ℝ) * u ^ (0 : ℝ) * (u - s) ^ (1 / 2 - H) * s ^ (-1 / 2 - H) * f s
    let K₂ : ℝ → ℝ → ℝ := fun u s ↦
      (t - u) ^ (0 : ℝ) * u ^ (0 : ℝ) * (u - s) ^ (-1 / 2 - H) * s ^ (1 / 2 - H) * f s
    have hpd_u : EqOn (fun u ↦ ∫ s in Ioo 0 (θ * u), fbmPartialWeightDeriv H u s * f s)
        (fun u ↦ fbmConstC1 H * (1 / 2 - H) *
          ((∫ s in Ioo 0 (θ * u), K₁ u s) - ∫ s in Ioo 0 (θ * u), K₂ u s)) (Ioo 0 t) :=
      fun u hu ↦ by
        dsimp only; rw [← integral_sub (hf1.2.2.2 u hu) (hf2.2.2.2 u hu), ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          dsimp only [K₁, K₂]; rw [fbmPartialWeightDeriv_apply, Real.rpow_zero, Real.rpow_zero]
          ring
    have hpd_int := IntegrableOn.congr_fun ((hf1.1.sub hf2.1).const_mul _)
      (fun _ hu ↦ (hpd_u hu).symm) measurableSet_Ioo
    refine ⟨IntegrableOn.congr_fun (hw_int.sub hpd_int)
      (fun u hu ↦ (hM_eps_rw ε hε u hu).symm) measurableSet_Ioo, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ hM_eps_rw ε hε u hu),
      integral_sub hw_int hpd_int, setIntegral_congr_fun measurableSet_Ioo hpd_u,
      integral_const_mul, integral_sub hf1.1 hf2.1, hf1.2.2.1, hf2.2.2.1,
      ← integral_sub hf1.2.1 hf2.2.1, ← integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioo hw_eq, integral_const_mul,
      split_integral_Ioo_inv (mul_pos hθ_pos ht_pos).le hθt_lt.le h_pow_f_int]
    have hinner_eq : EqOn (fun s ↦ fbmConstC1 H * (1 / 2 - H) *
          ((∫ u in Ioo (s / θ) t, K₁ u s) - ∫ u in Ioo (s / θ) t, K₂ u s))
        (fun s ↦ -(fbmConstC1 H * gM s) + (fbmConstC1 H * θ ^ (H - 1 / 2) * ε ^ (1 / 2 - H) -
          fbmConstC1 H * ((1 / 2 - H) / (3 / 2 - H)) * (ε / θ) ^ (3 / 2 - H)) *
          (s ^ (1 - 2 * H) * f s)) (Ioo 0 (θ * t)) := fun s hs ↦ by
      have hsa : s < s / θ := (lt_div_iff₀ hθ_pos).mpr (by nlinarith [hs.1, hθ_lt])
      have hat : s / θ < t := (div_lt_iff₀ hθ_pos).mpr (by linarith [hs.2])
      have hK₁ : (∫ u in Ioo (s / θ) t, K₁ u s) = s ^ (-1 / 2 - H) * f s *
          (((t - s) ^ (3 / 2 - H) - (s / θ - s) ^ (3 / 2 - H)) / (3 / 2 - H)) := by
        have h1 := integral_Ioo_mul_rpow_sub (p := 3 / 2 - H) hsa hat.le
        rw [show (3 / 2 - H : ℝ) - 1 = 1 / 2 - H by ring] at h1
        rw [show (∫ u in Ioo (s / θ) t, K₁ u s) = (s ^ (-1 / 2 - H) * f s) *
            ∫ u in Ioo (s / θ) t, (u - s) ^ (1 / 2 - H) by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            dsimp [K₁]; rw [Real.rpow_zero, Real.rpow_zero]; ring]
        congr 1; rw [eq_div_iff (by linarith : (3 / 2 - H : ℝ) ≠ 0), mul_comm, h1]
      have hK₂ : (1 / 2 - H) * ∫ u in Ioo (s / θ) t, K₂ u s = s ^ (1 / 2 - H) * f s *
          ((t - s) ^ (1 / 2 - H) - (s / θ - s) ^ (1 / 2 - H)) := by
        have h2 := integral_Ioo_mul_rpow_sub (p := 1 / 2 - H) hsa hat.le
        rw [show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring] at h2
        rw [show (∫ u in Ioo (s / θ) t, K₂ u s) = (s ^ (1 / 2 - H) * f s) *
            ∫ u in Ioo (s / θ) t, (u - s) ^ (-1 / 2 - H) by
          rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
            dsimp [K₂]; rw [Real.rpow_zero, Real.rpow_zero]; ring,
          ← mul_assoc, mul_comm (1 / 2 - H), mul_assoc, h2]
      dsimp only [gM]
      rw [mul_sub, mul_assoc (fbmConstC1 H) (1 / 2 - H), hK₁, mul_assoc (fbmConstC1 H), hK₂,
        show s / θ - s = (ε / θ) * s by
          have := hθ_pos.ne'; have : 1 - θ = ε := by dsimp [θ]; ring
          field_simp; linarith,
        Real.mul_rpow (div_pos hε.1 hθ_pos).le hs.1.le,
        Real.mul_rpow (div_pos hε.1 hθ_pos).le hs.1.le,
        show (ε / θ) ^ (1 / 2 - H) = ε ^ (1 / 2 - H) * θ ^ (H - 1 / 2) by
          rw [Real.div_rpow hε.1.le hθ_pos.le, div_eq_mul_inv (ε ^ _), ← Real.rpow_neg hθ_pos.le]
          congr 2; ring]
      linear_combination -fbmConstC1 H * ((1 / 2 - H) / (3 / 2 - H)) * (ε / θ) ^ (3 / 2 - H) * f s *
          rpow_mul_rpow_eq hs.1 (by ring : (-1 / 2 - H) + (3 / 2 - H) = 1 - 2 * H) +
        fbmConstC1 H * ε ^ (1 / 2 - H) * θ ^ (H - 1 / 2) * f s *
          rpow_mul_rpow_eq hs.1 (by ring : (1 / 2 - H) + (1 / 2 - H) = 1 - 2 * H)
    rw [setIntegral_congr_fun measurableSet_Ioo hinner_eq, integral_add
        (f := fun s ↦ -(fbmConstC1 H * gM s))
        ((hmain_int.mono_set (Ioo_subset_Ioo_right hθt_lt.le)).const_mul _).neg
        ((h_pow_f_int.mono_set (Ioo_subset_Ioo_right hθt_lt.le)).const_mul _),
      integral_neg, integral_const_mul, integral_const_mul]; ring
  have htend_rhs : Tendsto (fun ε ↦ ∫ u in Ioo 0 t, M_eps ε u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioo 0 t, fbmPathM H f u)) := by
    set K₂ : ℝ := fbmConstC1 H * |1 / 2 - H| *
      (max ((1 / 2 : ℝ) ^ (-1 / 2 - H)) 1 / (3 / 2 - H + γ) +
        max ((1 / 2 : ℝ) ^ (1 / 2 - H)) 1 / (1 / 2 - H + γ))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (K_M + K₂) * (C : ℝ) * u ^ (1 - 2 * H + γ))
      (by filter_upwards [Ioo_half_nhds] with ε hε; exact (hM_eps_eq ε hε).1.aestronglyMeasurable)
      ?_ ((integrableOn_Ioo_rpow_inv (α := 1 - 2 * H + γ) (by linarith) ht_pos).const_mul _)
      (ae_Ioo fun u hu ↦ by
        rw [fbmPathM_apply_of_pos hu.1]
        exact tendsto_const_nhds.sub (tendsto_integral_Ioo_left_cutoff (half_pos hu.1).le
          (half_lt_self hu.1) (hM_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2.1))
    filter_upwards [Ioo_half_nhds] with ε hε; refine ae_Ioo fun u hu ↦ ?_
    have h1 := tail_rpow_holder_bound (p := -1 / 2 - H) (q := 1 / 2 - H) hγ0 hhold hu ht.2 hε
      (by linarith)
    have h2 := tail_rpow_holder_bound (p := 1 / 2 - H) (q := -1 / 2 - H) hγ0 hhold hu ht.2 hε
      (by linarith)
    have htail_le : |M_eps ε u - fbmPathM H f u| ≤ K₂ * (C : ℝ) * u ^ (1 - 2 * H + γ) := by
      rw [show M_eps ε u - fbmPathM H f u = fbmConstC1 H * (1 / 2 - H) *
          ((∫ s in Ioo ((1 - ε) * u) u, s ^ (-1 / 2 - H) * (u - s) ^ (1 / 2 - H) * (f s - f u)) -
            ∫ s in Ioo ((1 - ε) * u) u, s ^ (1 / 2 - H) * (u - s) ^ (-1 / 2 - H) * (f s - f u)) by
          rw [← integral_sub h1.1 h2.1, ← integral_const_mul, setIntegral_congr_fun
            measurableSet_Ioo fun _ _ ↦ (by rw [fbmPartialWeightDeriv_apply]; ring :
              fbmConstC1 H * (1 / 2 - H) * ( _ - _ ) = fbmPartialWeightDeriv H u _ * (f _ - f u))]
          dsimp only [M_eps]; rw [fbmPathM_apply_of_pos hu.1,
            split_integral_Ioo_inv (c := (1 - ε) * u) (by nlinarith [hε.2, hu.1])
              (by nlinarith [hε.1, hu.1]) (hM_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2.1]; ring,
        abs_mul, abs_mul, abs_of_pos hc1_pos]
      refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1.2 h2.2))
        (mul_nonneg hc1_pos.le (abs_nonneg _))).trans_eq ?_
      rw [show (1 / 2 - H : ℝ) + γ + 1 = 3 / 2 - H + γ by ring,
        show (-1 / 2 - H : ℝ) + γ + 1 = 1 / 2 - H + γ by ring,
        show (-1 / 2 - H) + (1 / 2 - H) + γ + 1 = 1 - 2 * H + γ by ring,
        show (1 / 2 - H) + (-1 / 2 - H) + γ + 1 = 1 - 2 * H + γ by ring]; dsimp [K₂]; ring
    rw [Real.norm_eq_abs, show M_eps ε u = fbmPathM H f u + (M_eps ε u - fbmPathM H f u) by ring]
    exact (abs_add_le _ _).trans
      ((add_le_add (hM_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2.2 htail_le).trans_eq (by ring))
  have htend_lhs : Tendsto (fun ε ↦ ∫ u in Ioo 0 t, M_eps ε u) (𝓝[>] 0)
      (𝓝 (fbmConstC1 H * ∫ s in Ioo 0 t, gM s)) := by
    refine (tendsto_congr' (by
      filter_upwards [Ioo_half_nhds] with ε hε; exact (hM_eps_eq ε hε).2)).mpr ?_
    have h_rpow_32 := tendsto_rpow_nhdsGT_zero (p := 3 / 2 - H) (by linarith)
    have hcut_pow := tendsto_integral_Ioo_left_cutoff le_rfl ht_pos h_pow_f_int
    have hT1 : Tendsto (fun ε ↦ fbmConstC1 H * (1 - ε) ^ (1 / 2 - H) * ε ^ (1 / 2 - H) *
        ∫ u in Ioo ((1 - ε) * t) t, u ^ (1 - 2 * H) * f u) (𝓝[>] 0) (𝓝 0) := by
      obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := t / 2) (b := t)).exists_bound_of_continuousOn
        ((continuousOn_id.rpow_const fun _ (hu : _ ∈ Icc (t / 2) t) ↦
          Or.inl (lt_of_lt_of_le (half_pos ht_pos) hu.1).ne').mul
          (hf_cont.mono (Icc_subset_Icc (half_pos ht_pos).le ht.2)))
      set M_tail : ℝ := max M₀ 0; set A_θ : ℝ := max ((1 / 2 : ℝ) ^ (1 / 2 - H)) 1
      refine squeeze_zero_norm' (a := fun ε ↦ fbmConstC1 H * A_θ * t * M_tail * ε ^ (3 / 2 - H))
        ?_ (by simpa using h_rpow_32.const_mul _)
      filter_upwards [Ioo_half_nhds] with ε hε; have hθ_pos : 0 < 1 - ε := by linarith [hε.2]
      have h_int_tail : |∫ u in Ioo ((1 - ε) * t) t, u ^ (1 - 2 * H) * f u| ≤ M_tail * (ε * t) :=
        (abs_setIntegral_le_of_le_on measurableSet_Ioo
          (h_pow_f_int.mono_set (Ioo_subset_Ioo_left (mul_pos hθ_pos ht_pos).le))
          (integrableOn_const (C := M_tail) (hs := measure_Ioo_lt_top.ne)) fun u hu ↦
            (Real.norm_eq_abs _ ▸ hM₀ u ⟨by nlinarith [hε.2, ht_pos, hu.1], hu.2.le⟩).trans
              (le_max_left _ _)).trans_eq (by rw [setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Ioo, show t - (1 - ε) * t = ε * t by ring,
          ENNReal.toReal_ofReal (mul_pos hε.1 ht_pos).le, mul_comm])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hc1_pos, rpow_abs_pos hθ_pos,
        rpow_abs_pos hε.1]
      have : 0 ≤ A_θ := le_max_of_le_right zero_le_one; have := hε.1.le
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_one_sub_le_max hε) hc1_pos.le) (Real.rpow_nonneg hε.1.le _)) h_int_tail
        (abs_nonneg _) (by positivity)).trans_eq (by
          dsimp only [A_θ]; linear_combination fbmConstC1 H * max ((1 / 2 : ℝ) ^ (1 / 2 - H)) 1 *
            t * M_tail * self_mul_rpow_eq hε.1 (by ring : 1 + (1 / 2 - H) = 3 / 2 - H))
    have hT2 : Tendsto (fun ε ↦ fbmConstC1 H * ε ^ (1 / 2 - H) *
        ((1 - ε) ^ (1 / 2 - H) - (1 - ε) ^ (H - 1 / 2)) *
        ∫ s in Ioo 0 ((1 - ε) * t), s ^ (1 - 2 * H) * f s) (𝓝[>] 0) (𝓝 0) := by
      have hcoef : Tendsto (fun ε ↦ fbmConstC1 H * ε ^ (1 / 2 - H) *
          ((1 - ε) ^ (1 / 2 - H) - (1 - ε) ^ (H - 1 / 2))) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun ε ↦ 4 * fbmConstC1 H * ε ^ (3 / 2 - H))
          ?_ (by simpa using h_rpow_32.const_mul _)
        filter_upwards [Ioo_half_nhds] with ε hε; have hθ : 0 < 1 - ε := by linarith [hε.2]
        have hbd : ∀ p : ℝ, -1 ≤ p → p ≤ 1 → 1 - ε ≤ (1 - ε) ^ p ∧ (1 - ε) ^ p ≤ (1 - ε)⁻¹ :=
          fun p hp1 hp2 ↦ ⟨by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hθ (by linarith [hε.1]) hp2, by
            simpa only [Real.rpow_neg_one] using
              Real.rpow_le_rpow_of_exponent_ge hθ (by linarith [hε.1]) hp1⟩
        have hb1 := hbd (1 / 2 - H) (by linarith) (by linarith)
        have hb2 := hbd (H - 1 / 2) (by linarith) (by linarith)
        have hgap : (1 - ε)⁻¹ - (1 - ε) ≤ 4 * ε := by
          rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hθ]; nlinarith [hε.1, hε.2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc1_pos, rpow_abs_pos hε.1]
        have := hε.1.le
        exact (mul_le_mul_of_nonneg_left
          (show |(1 - ε) ^ (1 / 2 - H) - (1 - ε) ^ (H - 1 / 2)| ≤ 4 * ε from
            abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)).trans_eq (by
          linear_combination 4 * fbmConstC1 H *
            self_mul_rpow_eq hε.1 (by ring : 1 + (1 / 2 - H) = 3 / 2 - H))
      simpa only [zero_mul] using hcoef.mul hcut_pow
    have hT3 : Tendsto (fun ε ↦ fbmConstC1 H * ((1 / 2 - H) / (3 / 2 - H)) *
        (ε / (1 - ε)) ^ (3 / 2 - H) *
        ∫ s in Ioo 0 ((1 - ε) * t), s ^ (1 - 2 * H) * f s) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun ε : ℝ ↦ ε / (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ ↦ ε / (1 - ε)) (𝓝[>] 0) (𝓝 (0 / (1 - 0))) :=
          (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).div
            ((continuous_const.sub continuous_id).tendsto 0 |>.mono_left nhdsWithin_le_nhds)
            (by norm_num)
        simpa using h1
      have hpow : Tendsto (fun ε : ℝ ↦ (ε / (1 - ε)) ^ (3 / 2 - H)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow (by linarith : (3 / 2 - H : ℝ) ≠ 0)] using
          (Real.continuousAt_rpow_const 0 (3 / 2 - H) (Or.inr (by linarith))).tendsto.comp hdiv
      simpa only [mul_zero, zero_mul] using (hpow.const_mul _).mul hcut_pow
    simpa only [add_zero] using
      ((((tendsto_integral_Ioo_left_cutoff le_rfl ht_pos hmain_int).const_mul _).add hT1).add
        hT2).add hT3
  rw [integral_sub_rpow_mul_fbmPathY (β := 1 / 2 - H) hf0 hγ0 hγH (by linarith) hhold ht_pos ht.2,
    show (1 / 2 - H : ℝ) + 1 = 3 / 2 - H by ring]
  exact tendsto_nhds_unique htend_lhs htend_rhs
end AbelMartingale

/-! ### Section 4: Abel–Brownian Identity via Proportional Cutoff -/
section AbelBrownian
private noncomputable def betaTailH (H x : ℝ) : ℝ :=
  ∫ v in x..1, (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2)

private noncomputable def bmCutoffY (H : ℝ) (b : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  fbmConstCH H * (b u - (1 / 2 - H) * u *
    ((∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) +
      ∫ s in Ioo (u / 2) ((1 - ε) * u), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u)))

private noncomputable def bmAbelG (H t : ℝ) (b : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s ^ (1 / 2 - H) - (1 / 2 - H) * (t - s) * s ^ (-1 / 2 - H)) * b s

private noncomputable def bmCutoffV (t ε s : ℝ) : ℝ := ε * s / ((1 - ε) * (t - s))

private lemma bmCutoffV_mem_Ioo {t ε s : ℝ} (ht : 0 < t) (hε : ε ∈ Ioo (0 : ℝ) (1 / 2))
    (hs : s ∈ Ioo 0 ((1 - ε) * t)) : bmCutoffV t ε s ∈ Ioo (0 : ℝ) 1 := by
  have hts : 0 < t - s := sub_pos.mpr (hs.2.trans (by nlinarith [hε.1, ht]))
  exact ⟨div_pos (mul_pos hε.1 hs.1) (mul_pos (by linarith [hε.2]) hts),
    (div_lt_one (mul_pos (by linarith [hε.2]) hts)).mpr (by nlinarith [hs.2])⟩

private lemma integrableOn_bmAbelG {H T γ t : ℝ} {C : ℝ≥0} {b : ℝ → ℝ}
    (hb0 : b 0 = 0) (hγ0 : 0 < γ) (hγ_lo : H - 1 / 2 < γ)
    (hhold : HolderOnWith C γ.toNNReal b (Icc 0 T)) (ht_pos : 0 < t) (htT : t ≤ T) :
    IntegrableOn (bmAbelG H t b) (Ioo 0 t) :=
  IntegrableOn.congr_fun
    ((integrableOn_rpow_mul_holder (a := 1 / 2 - H) hb0 hγ0 hhold ht_pos htT (by linarith)).sub
      ((integrableOn_rpow_beta_mul_holder (a := -1 / 2 - H) (b := 1) hb0 hγ0 hhold ht_pos htT
        (by linarith) (by norm_num)).const_mul (1 / 2 - H)))
    (fun _ _ ↦ by dsimp only [bmAbelG, Pi.sub_apply]; rw [Real.rpow_one]; ring) measurableSet_Ioo

private lemma betaTailH_props {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ContinuousOn (betaTailH H) (Icc 0 1) ∧ betaTailH H 0 = beta (H + 1 / 2) (3 / 2 - H) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      betaTailH H x = ∫ v in Ioo x 1, (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2)) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ betaTailH H x ∧ betaTailH H x ≤ beta (H + 1 / 2) (3 / 2 - H)) := by
  have heq_f : (fun v : ℝ ↦ (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2)) =
      fun v : ℝ ↦ v ^ ((H + 1 / 2) - 1) * (1 - v) ^ ((3 / 2 - H) - 1) := funext fun _ ↦ by
    rw [show H + 1 / 2 - 1 = H - 1 / 2 by ring, show 3 / 2 - H - 1 = 1 / 2 - H by ring, mul_comm]
  have hbi : IntervalIntegrable (fun v : ℝ ↦ (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2)) volume 0 1 :=
    heq_f ▸ TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := H + 1 / 2) (b := 3 / 2 - H)
      (by linarith) (by linarith) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h0 : betaTailH H 0 = beta (H + 1 / 2) (3 / 2 - H) := by
    dsimp only [betaTailH]
    rw [heq_f, TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]
  have hIoo : ∀ x ∈ Ioo (0 : ℝ) 1,
      betaTailH H x = ∫ v in Ioo x 1, (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2) := fun _ hx ↦ by
    dsimp only [betaTailH]
    rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
  refine ⟨?_, h0, hIoo, fun x hx ↦ ?_⟩
  · have hprim := intervalIntegral.continuousOn_primitive_interval' hbi left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hprim
    refine ((continuousOn_const (c := betaTailH H 0)).sub hprim).congr fun x hx ↦ ?_
    dsimp only [betaTailH, Pi.sub_apply]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hbi.mono_set (uIcc_subset_uIcc_left (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx)))
      (hbi.mono_set (uIcc_subset_uIcc_right (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx)))]; ring
  · have hnn : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2) := fun v hv ↦
      mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hv.2).le _) (Real.rpow_nonneg hv.1.le _)
    rw [hIoo x hx, ← h0, show betaTailH H 0 = ∫ v in Ioo (0 : ℝ) 1,
        (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2) by
      dsimp only [betaTailH]; rw [intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]]
    exact ⟨setIntegral_nonneg measurableSet_Ioo fun v hv ↦ hnn v ⟨hx.1.trans hv.1, hv.2⟩,
      setIntegral_mono_of_nonneg measurableSet_Ioo (Ioo_subset_Ioo_left hx.1.le)
        (heq_f ▸ (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := H + 1 / 2)
          (b := 3 / 2 - H)).mpr ⟨by linarith, by linarith⟩) hnn⟩

private lemma aesm_betaTailH_bmCutoffV {H t ε : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t)
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) : AEStronglyMeasurable (fun s ↦ betaTailH H (bmCutoffV t ε s))
      (volume.restrict (Ioo 0 ((1 - ε) * t))) :=
  ((betaTailH_props hH0 hH1).1.comp ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun _ (hs : _ ∈ Ioo 0 ((1 - ε) * t)) ↦ (mul_pos (by linarith [hε.2]) (sub_pos.mpr
        (hs.2.trans (by nlinarith [ht, hε.1])))).ne')
    fun _ hs ↦ Ioo_subset_Icc_self (bmCutoffV_mem_Ioo ht hε hs)).aestronglyMeasurable
    measurableSet_Ioo

private lemma integral_invWeightKernel_s_Ioo {H u a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < u) :
    (1 / 2 - H) * u * ∫ s in Ioo a b, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) =
      b ^ (1 / 2 - H) * (u - b) ^ (H - 1 / 2) - a ^ (1 / 2 - H) * (u - a) ^ (H - 1 / 2) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ x ^ (1 / 2 - H) * (u - x) ^ (H - 1 / 2))
    (f' := fun s : ℝ ↦ (1 / 2 - H) * u * ((u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H)))
    (fun s hs ↦ by
      rw [uIcc_of_le hab] at hs; have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
      have hsu : 0 < u - s := sub_pos.mpr (lt_of_le_of_lt hs.2 hb)
      convert (hasDerivAt_rpow_id (p := 1 / 2 - H) hs0).mul
        (hasDerivAt_sub_rpow (c := u) (p := H - 1 / 2) hsu) using 1
      rw [show (1 / 2 - H : ℝ) - 1 = -1 / 2 - H by ring,
        show (H - 1 / 2 : ℝ) - 1 = H - 3 / 2 by ring,
        ← self_mul_rpow_eq hsu (by ring : 1 + (H - 3 / 2) = H - 1 / 2),
        ← self_mul_rpow_eq hs0 (by ring : 1 + (-1 / 2 - H) = 1 / 2 - H)]; ring)
    ((continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).rpow_const fun _
      (hx : _ ∈ Icc a b) ↦ Or.inl (sub_pos.mpr (lt_of_le_of_lt hx.2 hb)).ne').mul
      (continuousOn_id.rpow_const fun _ (hx : _ ∈ Icc a b) ↦
        Or.inl (lt_of_lt_of_le ha hx.1).ne'))).intervalIntegrable_of_Icc hab)
  rwa [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_const_mul] at hftc

private lemma integral_inv_abel_v_Ioo {H v₀ : ℝ} (hH1 : H < 1) (hv0 : 0 < v₀) (hv1 : v₀ < 1) :
    (1 / 2 - H) * ∫ v in Ioo v₀ 1, (1 - v) ^ (1 / 2 - H) * v ^ (H - 3 / 2) =
      (1 - v₀) ^ (3 / 2 - H) * v₀ ^ (H - 1 / 2) -
        ∫ v in Ioo v₀ 1, (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2) := by
  have hi1 := integrableOn_Ioo_one_sub_rpow_mul_rpow (p := H - 3 / 2) hH1 hv0
  have hi2 := integrableOn_Ioo_one_sub_rpow_mul_rpow (p := H - 1 / 2) hH1 hv0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun v ↦ -((1 - v) ^ (3 / 2 - H) * v ^ (H - 1 / 2)))
    (f' := fun v ↦ (1 / 2 - H) * ((1 - v) ^ (1 / 2 - H) * v ^ (H - 3 / 2)) +
      (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2)) hv1.le
    ((((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      (continuousOn_id.rpow_const fun _ (hv : _ ∈ Icc v₀ 1) ↦
        Or.inl (lt_of_lt_of_le hv0 hv.1).ne')).neg) (fun v hv ↦ by
      have hv_pos : 0 < v := hv0.trans hv.1; have h1v_pos : 0 < 1 - v := sub_pos.mpr hv.2
      convert ((hasDerivAt_sub_rpow (c := 1) (p := 3 / 2 - H) h1v_pos).mul
        (hasDerivAt_rpow_id (p := H - 1 / 2) hv_pos)).neg using 1
      rw [show (3 / 2 - H : ℝ) - 1 = 1 / 2 - H by ring,
        show (H - 1 / 2 : ℝ) - 1 = H - 3 / 2 by ring,
        ← self_mul_rpow_eq h1v_pos (by ring : 1 + (1 / 2 - H) = 3 / 2 - H),
        ← self_mul_rpow_eq hv_pos (by ring : 1 + (H - 3 / 2) = H - 1 / 2)]; ring)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv1.le).mpr ((hi1.const_mul _).add hi2))
  rw [intervalIntegral.integral_of_le hv1.le, integral_Ioc_eq_integral_Ioo,
    integral_add (hi1.const_mul _) hi2, integral_const_mul, sub_self,
    Real.zero_rpow (by linarith), zero_mul, neg_zero] at hftc; linarith

private lemma integral_inv_abel_u_Ioo {H s a t : ℝ} (hH1 : H < 1) (hsa : s < a) (hat : a < t) :
    let v₀ : ℝ := (a - s) / (t - s)
    (1 / 2 - H) * ∫ u in Ioo a t, (t - u) ^ (1 / 2 - H) * u * (u - s) ^ (H - 3 / 2) =
      s * (1 - v₀) ^ (3 / 2 - H) * v₀ ^ (H - 1 / 2) + ((1 / 2 - H) * (t - s) - s) *
        ∫ v in Ioo v₀ 1, (1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2) := by
  intro v₀; have hts : 0 < t - s := sub_pos.mpr (hsa.trans hat)
  have ⟨hv0_pos, hv0_lt⟩ : 0 < v₀ ∧ v₀ < 1 :=
    ⟨div_pos (sub_pos.mpr hsa) hts, (div_lt_one hts).mpr (by linarith)⟩
  rw [show Ioo a t = Ioo (s + (t - s) * v₀) (s + (t - s) * 1) by
      dsimp [v₀]; rw [mul_div_cancel₀ _ hts.ne', mul_one]; congr 1 <;> ring,
    integral_Ioo_affine_inv (hsa.trans hat), setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ by
      have hv_pos : 0 < v := hv0_pos.trans hv.1; dsimp only
      rw [show t - (s + (t - s) * v) = (t - s) * (1 - v) by ring,
        show s + (t - s) * v - s = (t - s) * v by ring,
        Real.mul_rpow hts.le (sub_pos.mpr hv.2).le, Real.mul_rpow hts.le hv_pos.le,
        ← self_mul_rpow_eq hv_pos (by ring : 1 + (H - 3 / 2) = H - 1 / 2),
        ← (rpow_mul_rpow_eq hts (by ring : (1 / 2 - H) + (H - 3 / 2) = -1)).trans
          (Real.rpow_neg_one _)]; ring :
      EqOn (fun v ↦ (t - (s + (t - s) * v)) ^ (1 / 2 - H) * (s + (t - s) * v) *
          (s + (t - s) * v - s) ^ (H - 3 / 2))
        (fun v ↦ (t - s)⁻¹ * (s * ((1 - v) ^ (1 / 2 - H) * v ^ (H - 3 / 2)) +
          (t - s) * ((1 - v) ^ (1 / 2 - H) * v ^ (H - 1 / 2)))) (Ioo v₀ 1)),
    integral_const_mul, ← mul_assoc (t - s), mul_inv_cancel₀ hts.ne', one_mul, integral_add
      ((integrableOn_Ioo_one_sub_rpow_mul_rpow (p := H - 3 / 2) hH1 hv0_pos).const_mul s)
      ((integrableOn_Ioo_one_sub_rpow_mul_rpow (p := H - 1 / 2) hH1 hv0_pos).const_mul (t - s)),
    integral_const_mul, integral_const_mul]
  linear_combination s * integral_inv_abel_v_Ioo hH1 hv0_pos hv0_lt

private lemma abel_bmPathToY_cutoff_eq {H T γ t ε : ℝ} {C : ℝ≥0} {b : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hb0 : b 0 = 0) (hγ0 : 0 < γ) (hγ_lo : H - 1 / 2 < γ)
    (hhold : HolderOnWith C γ.toNNReal b (Icc 0 T)) (ht_pos : 0 < t) (htT : t ≤ T)
    (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) (hb_int_half : ∀ u ∈ Ioo 0 t,
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) (Ioo 0 (u / 2))) :
    IntegrableOn (fun u ↦ (t - u) ^ (1 / 2 - H) * bmCutoffY H b ε u) (Ioo 0 t) ∧
    fbmConstC1 H * (∫ u in Ioo 0 t, (t - u) ^ (1 / 2 - H) * bmCutoffY H b ε u) =
      fbmConstC1 H * fbmConstCH H *
        ((∫ s in Ioo 0 ((1 - ε) * t), bmAbelG H t b s * betaTailH H (bmCutoffV t ε s)) +
          (1 - ε) ^ (1 / 2 - H) * ε ^ (H - 1 / 2) *
            (∫ u in Ioo ((1 - ε) * t) t, (t - u) ^ (1 / 2 - H) * b u) +
          (1 - ε) ^ (1 / 2 - H) * ε ^ (H - 1 / 2) * (∫ s in Ioo 0 ((1 - ε) * t),
            (t - s) ^ (1 / 2 - H) * (1 - (1 - bmCutoffV t ε s) ^ (3 / 2 - H)) * b s)) := by
  set θ : ℝ := 1 - ε
  have ⟨hθ_pos, hθ_lt, hθt_lt⟩ : 0 < θ ∧ θ < 1 ∧ θ * t < t :=
    ⟨by linarith [hε.2], by linarith [hε.1], by nlinarith [ht_pos, hε.1]⟩
  have hb_cont : ContinuousOn b (Icc 0 T) := hhold.continuousOn (Real.toNNReal_pos.mpr hγ0)
  obtain ⟨_, _, hJ_Ioo, hJ_bound⟩ := betaTailH_props hH0 hH1
  have hsub_b_int := integrableOn_sub_rpow_mul_holder (b := 1 / 2 - H) hb0 hγ0 hhold ht_pos htT
    (by linarith)
  have hgY_int := integrableOn_bmAbelG (H := H) hb0 hγ0 hγ_lo hhold ht_pos htT
  have hY_rw : ∀ u ∈ Ioo 0 t, bmCutoffY H b ε u = fbmConstCH H *
      (θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2) * b u - (1 / 2 - H) * u *
        ∫ s in Ioo 0 (θ * u), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) := fun u hu ↦ by
    have ⟨hhalf_pos, hhalf_lt, hθu_lt⟩ : 0 < u / 2 ∧ u / 2 < θ * u ∧ θ * u < u :=
      ⟨half_pos hu.1, by dsimp [θ]; nlinarith [hε.2, hu.1], by dsimp [θ]; nlinarith [hε.1, hu.1]⟩
    have hk_cont : ContinuousOn (fun s : ℝ ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H))
        (Icc (u / 2) (θ * u)) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hs : _ ∈ Icc (u / 2) (θ * u)) ↦
        Or.inl (sub_pos.mpr (lt_of_le_of_lt hs.2 hθu_lt)).ne').mul
      (continuousOn_id.rpow_const fun _ (hs : _ ∈ Icc (u / 2) (θ * u)) ↦
        Or.inl (lt_of_lt_of_le hhalf_pos hs.1).ne')
    have hi_mid_b : IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s)
        (Ioo (u / 2) (θ * u)) := (hk_cont.mul (hb_cont.mono fun _ hs ↦
      ⟨hhalf_pos.le.trans hs.1, (hs.2.trans hθu_lt.le).trans (hu.2.le.trans htT)⟩)
      ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hbd_eval : (θ * u) ^ (1 / 2 - H) * (u - θ * u) ^ (H - 1 / 2) -
        (u / 2) ^ (1 / 2 - H) * (u - u / 2) ^ (H - 1 / 2) =
        θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2) - 1 := by
      rw [show u - θ * u = ε * u by dsimp [θ]; ring, show u - u / 2 = u / 2 by ring,
        Real.mul_rpow hθ_pos.le hu.1.le, Real.mul_rpow hε.1.le hu.1.le,
        rpow_mul_rpow_eq hhalf_pos (by ring : (1 / 2 - H) + (H - 1 / 2) = 0), Real.rpow_zero]
      linear_combination θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2) *
        ((rpow_mul_rpow_eq hu.1 (by ring : (1 / 2 - H) + (H - 1 / 2) = 0)).trans (Real.rpow_zero u))
    dsimp only [bmCutoffY]
    rw [show (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u)) = fun s ↦
          (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s -
            (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b u from funext fun _ ↦ by ring,
      integral_sub hi_mid_b ((hk_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const _),
      integral_mul_const, split_integral_Ioo_inv hhalf_pos.le hhalf_lt.le
        (integrableOn_Ioo_union_inv hhalf_pos.le hhalf_lt.le (hb_int_half u hu) hi_mid_b)]
    linear_combination fbmConstCH H * b u *
      ((integral_invWeightKernel_s_Ioo (H := H) hhalf_pos hhalf_lt.le hθu_lt).trans hbd_eval)
  let K : ℝ → ℝ → ℝ := fun u s ↦
    (t - u) ^ (1 / 2 - H) * u ^ (1 : ℝ) * (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s
  have hfub := wedge_fubini_rpow_holder (a := 1 / 2 - H) (d := 1) (b := H - 3 / 2)
    (c := -1 / 2 - H) hb0 hγ0 hhold ht_pos htT ⟨hθ_pos, hθ_lt⟩ (by linarith) (by linarith)
    (by linarith)
  have hY_eq_u : EqOn (fun u ↦ (t - u) ^ (1 / 2 - H) * bmCutoffY H b ε u)
      (fun u ↦ fbmConstCH H * (θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2) * ((t - u) ^ (1 / 2 - H) * b u) -
        (1 / 2 - H) * ∫ s in Ioo 0 (θ * u), K u s)) (Ioo 0 t) := fun u hu ↦ by
    dsimp only; rw [hY_rw u hu, show (∫ s in Ioo 0 (θ * u), K u s) = (t - u) ^ (1 / 2 - H) * u *
        ∫ s in Ioo 0 (θ * u), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        dsimp [K]; rw [Real.rpow_one]; ring]; ring
  refine ⟨IntegrableOn.congr_fun (((hsub_b_int.const_mul (θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2))).sub
      (hfub.1.const_mul (1 / 2 - H))).const_mul (fbmConstCH H))
    (fun _ hu ↦ (hY_eq_u hu).symm) measurableSet_Ioo, ?_⟩
  have hinner_eq : EqOn (fun s ↦ (1 / 2 - H) * ∫ u in Ioo (s / θ) t, K u s)
      (fun s ↦ θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2) *
          ((t - s) ^ (1 / 2 - H) * (1 - bmCutoffV t ε s) ^ (3 / 2 - H) * b s) -
        bmAbelG H t b s * betaTailH H (bmCutoffV t ε s)) (Ioo 0 (θ * t)) := fun s hs ↦ by
    have hsa : s < s / θ := (lt_div_iff₀ hθ_pos).mpr (by nlinarith [hs.1, hθ_lt])
    have hat : s / θ < t := (div_lt_iff₀ hθ_pos).mpr (by linarith [hs.2])
    have hts : 0 < t - s := sub_pos.mpr (hsa.trans hat)
    have hu_eval := integral_inv_abel_u_Ioo hH1 hsa hat; dsimp only at hu_eval
    rw [show (s / θ - s) / (t - s) = bmCutoffV t ε s by
        dsimp only [bmCutoffV, θ]; have : 1 - ε ≠ 0 := hθ_pos.ne'; have := hts.ne'
        field_simp; ring,
      ← hJ_Ioo _ (bmCutoffV_mem_Ioo ht_pos hε hs)] at hu_eval
    have hv_pow : s ^ (1 / 2 - H) * (bmCutoffV t ε s) ^ (H - 1 / 2) =
        θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2) * (t - s) ^ (1 / 2 - H) := by
      dsimp only [bmCutoffV]; rw [show 1 - ε = θ from rfl,
        Real.div_rpow (mul_pos hε.1 hs.1).le (mul_pos hθ_pos hts).le,
        Real.mul_rpow hε.1.le hs.1.le, Real.mul_rpow hθ_pos.le hts.le,
        div_eq_mul_inv (ε ^ (H - 1 / 2) * s ^ (H - 1 / 2)), mul_inv, ← Real.rpow_neg hθ_pos.le,
        ← Real.rpow_neg hts.le, show -(H - 1 / 2 : ℝ) = 1 / 2 - H by ring]
      linear_combination ε ^ (H - 1 / 2) * θ ^ (1 / 2 - H) * (t - s) ^ (1 / 2 - H) *
        ((rpow_mul_rpow_eq hs.1 (by ring : (1 / 2 - H) + (H - 1 / 2) = 0)).trans (Real.rpow_zero s))
    dsimp only; rw [show (∫ u in Ioo (s / θ) t, K u s) = (s ^ (-1 / 2 - H) * b s) *
        ∫ u in Ioo (s / θ) t, (t - u) ^ (1 / 2 - H) * u * (u - s) ^ (H - 3 / 2) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        dsimp [K]; rw [Real.rpow_one]; ring,
      ← mul_assoc, mul_comm (1 / 2 - H), mul_assoc, hu_eval]; dsimp only [bmAbelG]
    linear_combination (b s * (1 - bmCutoffV t ε s) ^ (3 / 2 - H) *
        (bmCutoffV t ε s) ^ (H - 1 / 2) - b s * betaTailH H (bmCutoffV t ε s)) *
        self_mul_rpow_eq hs.1 (by ring : 1 + (-1 / 2 - H) = 1 / 2 - H) +
      b s * (1 - bmCutoffV t ε s) ^ (3 / 2 - H) * hv_pow
  have hgJ_int : IntegrableOn (fun s ↦ bmAbelG H t b s * betaTailH H (bmCutoffV t ε s))
      (Ioo 0 (θ * t)) := ((hgY_int.mono_set (Ioo_subset_Ioo_right hθt_lt.le)).norm.const_mul
      (beta (H + 1 / 2) (3 / 2 - H))).mono'
      ((hgY_int.mono_set (Ioo_subset_Ioo_right hθt_lt.le)).aestronglyMeasurable.mul
        (aesm_betaTailH_bmCutoffV hH0 hH1 ht_pos hε)) (ae_Ioo fun s hs ↦ by
        have hJb := hJ_bound _ (bmCutoffV_mem_Ioo ht_pos hε hs)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJb.1, mul_comm]
        exact mul_le_mul_of_nonneg_right hJb.2 (abs_nonneg _))
  have hrem_int : IntegrableOn
      (fun s ↦ (t - s) ^ (1 / 2 - H) * (1 - bmCutoffV t ε s) ^ (3 / 2 - H) * b s)
      (Ioo 0 (θ * t)) := IntegrableOn.congr_fun
    (((IntegrableOn.congr_fun (hfub.2.1.const_mul (1 / 2 - H)) hinner_eq measurableSet_Ioo).add
      hgJ_int).const_mul (θ ^ (1 / 2 - H) * ε ^ (H - 1 / 2))⁻¹) (fun _ _ ↦ by
      dsimp only [Pi.add_apply]; rw [sub_add_cancel, inv_mul_cancel_left₀
        (mul_ne_zero (Real.rpow_pos_of_pos hθ_pos _).ne' (Real.rpow_pos_of_pos hε.1 _).ne')])
    measurableSet_Ioo
  rw [setIntegral_congr_fun measurableSet_Ioo hY_eq_u, integral_const_mul,
    integral_sub (hsub_b_int.const_mul _) (hfub.1.const_mul _), integral_const_mul,
    integral_const_mul, hfub.2.2.1, split_integral_Ioo_inv (mul_pos hθ_pos ht_pos).le hθt_lt.le
      hsub_b_int, ← integral_const_mul (1 / 2 - H), setIntegral_congr_fun measurableSet_Ioo
      hinner_eq, integral_sub (hrem_int.const_mul _) hgJ_int, integral_const_mul,
    show (∫ s in Ioo 0 (θ * t), (t - s) ^ (1 / 2 - H) * (1 - (1 - bmCutoffV t ε s) ^ (3 / 2 - H)) *
        b s) = (∫ s in Ioo 0 (θ * t), (t - s) ^ (1 / 2 - H) * b s) -
      ∫ s in Ioo 0 (θ * t), (t - s) ^ (1 / 2 - H) * (1 - bmCutoffV t ε s) ^ (3 / 2 - H) * b s by
      rw [← integral_sub (hsub_b_int.mono_set (Ioo_subset_Ioo_right hθt_lt.le)) hrem_int]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring]; ring

/-- **Abel–Brownian integral identity**: for `0 < H < 1`, `0 ≤ T`, and a `γ`-Hölder path `b`
on `[0, T]` with `b 0 = 0` and `|H - 1 / 2| < γ`, the Abel convolution of `bmPathToY H b`
against `fbmConstC1 H * (t - u) ^ (1 / 2 - H)` equals `(fbmConstCH H / (2 * H))` times the
indefinite integral of `fbmPathY H b`. -/
theorem abel_bmPathToY_eq_integral_fbmPathY {H T γ : ℝ} {C : ℝ≥0} {b : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hb0 : b 0 = 0)
    (hγ0 : 0 < γ) (hγ_abs : |H - 1 / 2| < γ) (hhold : HolderOnWith C γ.toNNReal b (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      fbmConstC1 H * ∫ u in Ioo 0 t, (t - u) ^ (1 / 2 - H) * bmPathToY H b u =
        (fbmConstCH H / (2 * H)) * ∫ u in Ioo 0 t, fbmPathY H b u := by
  have hγ_lo : H - 1 / 2 < γ := (le_abs_self _).trans_lt hγ_abs
  have hγ_hi : 1 / 2 - H < γ := by linarith [neg_le_abs (H - 1 / 2)]
  have hcH_pos := fbmConstCH_pos hH0 hH1
  obtain ⟨K_Y, _, hY_bd, _⟩ := bmPathToY_abs_le_and_continuousOn hH0 hH1 hT hb0 hγ0 hγ_abs hhold
  obtain ⟨hJ_cont, hJ_zero, _, hJ_bound⟩ := betaTailH_props hH0 hH1
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · simp
  have hb_meas := holder_aesm_Ioo hγ0 hhold ht.2
  have hgY_int := integrableOn_bmAbelG (H := H) hb0 hγ0 hγ_lo hhold ht_pos ht.2
  have hsub_b_int := integrableOn_sub_rpow_mul_holder (b := 1 / 2 - H) hb0 hγ0 hhold ht_pos ht.2
    (by linarith)
  have hcut := fun ε (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) ↦
    abel_bmPathToY_cutoff_eq (ε := ε) hH0 hH1 hb0 hγ0 hγ_lo hhold ht_pos ht.2 hε
      (fun u hu ↦ (hY_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).1)
  have htend_lhs : Tendsto (fun ε ↦ fbmConstC1 H * ∫ u in Ioo 0 t,
        (t - u) ^ (1 / 2 - H) * bmCutoffY H b ε u) (𝓝[>] 0)
      (𝓝 (fbmConstC1 H * ∫ u in Ioo 0 t, (t - u) ^ (1 / 2 - H) * bmPathToY H b u)) := by
    refine Tendsto.const_mul _ ?_
    set K₂ : ℝ := fbmConstCH H * |1 / 2 - H| * max ((1 / 2 : ℝ) ^ (-1 / 2 - H)) 1 / (H - 1 / 2 + γ)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (K_Y + K₂) * (C : ℝ) * (u ^ γ * (t - u) ^ (1 / 2 - H)))
      (by filter_upwards [Ioo_half_nhds] with ε hε; exact (hcut ε hε).1.aestronglyMeasurable) ?_
      ((integrableOn_Ioo_beta_inv (a := γ) (b := 1 / 2 - H) (by linarith) (by linarith)
        ht_pos).const_mul _) (ae_Ioo fun u hu ↦ by
        rw [bmPathToY_apply_of_pos hu.1]
        exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_integral_Ioo_left_cutoff (half_pos hu.1).le (half_lt_self hu.1)
            (hY_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2.1)))).const_mul _).const_mul _)
    filter_upwards [Ioo_half_nhds] with ε hε; refine ae_Ioo fun u hu ↦ ?_
    have htail : |bmCutoffY H b ε u - bmPathToY H b u| ≤ K₂ * (C : ℝ) * u ^ γ := by
      have h1 := (tail_rpow_holder_bound (p := -1 / 2 - H) (q := H - 3 / 2) hγ0 hhold hu ht.2 hε
        (by linarith)).2
      rw [show bmCutoffY H b ε u - bmPathToY H b u = fbmConstCH H * ((1 / 2 - H) * u *
          ∫ s in Ioo ((1 - ε) * u) u, s ^ (-1 / 2 - H) * (u - s) ^ (H - 3 / 2) * (b s - b u)) by
          rw [setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (by ring :
            _ ^ (-1 / 2 - H) * (u - _) ^ (H - 3 / 2) * (b _ - b u) =
              (u - _) ^ (H - 3 / 2) * _ ^ (-1 / 2 - H) * (b _ - b u))]
          dsimp only [bmCutoffY]; rw [bmPathToY_apply_of_pos hu.1,
            split_integral_Ioo_inv (c := (1 - ε) * u) (by nlinarith [hε.2, hu.1])
              (by nlinarith [hε.1, hu.1]) (hY_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2.1]; ring,
        abs_mul, abs_mul, abs_mul, abs_of_pos hcH_pos, abs_of_pos hu.1]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
        (mul_nonneg (abs_nonneg _) hu.1.le)) hcH_pos.le).trans_eq ?_
      rw [show (H - 3 / 2 : ℝ) + γ + 1 = H - 1 / 2 + γ by ring,
        show (-1 / 2 - H) + (H - 3 / 2) + γ + 1 = γ - 1 by ring]
      dsimp only [K₂]; linear_combination (fbmConstCH H * |1 / 2 - H| *
        max ((1 / 2 : ℝ) ^ (-1 / 2 - H)) 1 / (H - 1 / 2 + γ) * (C : ℝ)) *
        self_mul_rpow_eq hu.1 (by ring : 1 + (γ - 1) = γ)
    rw [Real.norm_eq_abs, abs_mul, rpow_abs_pos (sub_pos.mpr hu.2),
      show bmCutoffY H b ε u = bmPathToY H b u + (bmCutoffY H b ε u - bmPathToY H b u) by ring]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (hY_bd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).2.2 htail))
      (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)).trans_eq (by ring)
  have htend_rhs : Tendsto (fun ε ↦ fbmConstC1 H * ∫ u in Ioo 0 t,
        (t - u) ^ (1 / 2 - H) * bmCutoffY H b ε u) (𝓝[>] 0)
      (𝓝 (fbmConstC1 H * fbmConstCH H * (beta (H + 1 / 2) (3 / 2 - H) *
        ∫ s in Ioo 0 t, bmAbelG H t b s))) := by
    refine (tendsto_congr' (by
      filter_upwards [Ioo_half_nhds] with ε hε; exact (hcut ε hε).2)).mpr (Tendsto.const_mul _ ?_)
    have hT1 : Tendsto (fun ε ↦ ∫ s in Ioo 0 ((1 - ε) * t),
          bmAbelG H t b s * betaTailH H (bmCutoffV t ε s)) (𝓝[>] 0)
        (𝓝 (beta (H + 1 / 2) (3 / 2 - H) * ∫ s in Ioo 0 t, bmAbelG H t b s)) := by
      rw [← integral_const_mul]
      refine (tendsto_congr' (show ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (∫ s in Ioo 0 ((1 - ε) * t), bmAbelG H t b s * betaTailH H (bmCutoffV t ε s)) =
            ∫ s in Ioo 0 t, (Ioo 0 ((1 - ε) * t)).indicator
              (fun s ↦ bmAbelG H t b s * betaTailH H (bmCutoffV t ε s)) s by
        filter_upwards [Ioo_half_nhds] with ε hε
        rw [setIntegral_indicator measurableSet_Ioo,
          inter_eq_right.mpr (Ioo_subset_Ioo_right (by nlinarith [hε.1, ht_pos]))])).mpr
        (tendsto_integral_filter_of_dominated_convergence
          (fun s ↦ beta (H + 1 / 2) (3 / 2 - H) * ‖bmAbelG H t b s‖)
          (by filter_upwards [Ioo_half_nhds] with ε hε
              have hsub : Ioo 0 ((1 - ε) * t) ⊆ Ioo 0 t :=
                Ioo_subset_Ioo_right (by nlinarith [hε.1, ht_pos])
              rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
              exact (hgY_int.mono_set hsub).aestronglyMeasurable.mul
                (aesm_betaTailH_bmCutoffV hH0 hH1 ht_pos hε))
          (by filter_upwards [Ioo_half_nhds] with ε hε; refine ae_Ioo fun s _ ↦ ?_
              by_cases hmem : s ∈ Ioo 0 ((1 - ε) * t)
              · have hJb := hJ_bound _ (bmCutoffV_mem_Ioo ht_pos hε hmem)
                rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm,
                  abs_of_nonneg hJb.1]; exact mul_le_mul_of_nonneg_right hJb.2 (abs_nonneg _)
              · rw [indicator_of_notMem hmem, norm_zero]
                exact mul_nonneg (beta_pos_inv hH0 hH1).le (norm_nonneg _))
          (hgY_int.norm.const_mul _) (ae_Ioo fun s hs ↦ ?_))
      have hts : 0 < t - s := sub_pos.mpr hs.2
      refine (tendsto_congr' (by
        filter_upwards [Ioo_mem_nhdsGT (div_pos hts ht_pos)] with ε hε
        exact (indicator_of_mem (show s ∈ Ioo 0 ((1 - ε) * t) from
          ⟨hs.1, by have := (lt_div_iff₀ ht_pos).mp hε.2; linarith⟩) _).symm)).mp ?_
      have hv_tend : Tendsto (fun ε ↦ bmCutoffV t ε s) (𝓝[>] 0) (𝓝[Icc 0 1] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
          have h1 : Tendsto (fun ε : ℝ ↦ ε * s / ((1 - ε) * (t - s))) (𝓝[>] 0)
              (𝓝 (0 * s / ((1 - 0) * (t - s)))) :=
            ((continuous_id.mul continuous_const).tendsto 0 |>.mono_left nhdsWithin_le_nhds).div
              (((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
                |>.mono_left nhdsWithin_le_nhds) (by simp [hts.ne'])
          simpa [bmCutoffV] using h1) (by
          filter_upwards [Ioo_mem_nhdsGT (lt_min (show (0 : ℝ) < 1 / 2 by norm_num)
            (div_pos hts ht_pos))] with ε hε
          exact Ioo_subset_Icc_self (bmCutoffV_mem_Ioo ht_pos
            ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ ⟨hs.1, by
              have := (lt_div_iff₀ ht_pos).mp (lt_of_lt_of_le hε.2 (min_le_right _ _)); linarith⟩))
      rw [mul_comm (beta (H + 1 / 2) (3 / 2 - H))]
      exact (hJ_zero ▸ (hJ_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hv_tend).const_mul _
    have hT2 : Tendsto (fun ε ↦ (1 - ε) ^ (1 / 2 - H) * ε ^ (H - 1 / 2) *
        ∫ u in Ioo ((1 - ε) * t) t, (t - u) ^ (1 / 2 - H) * b u) (𝓝[>] 0) (𝓝 0) := by
      set A_θ : ℝ := max ((1 / 2 : ℝ) ^ (1 / 2 - H)) 1
      set c2 : ℝ := A_θ * ((C : ℝ) * t ^ γ * t ^ (3 / 2 - H) / (3 / 2 - H))
      refine squeeze_zero_norm' (a := fun ε ↦ c2 * ε) ?_ (by simpa using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul c2)
      filter_upwards [Ioo_half_nhds] with ε hε; have hθ_pos : 0 < 1 - ε := by linarith [hε.2]
      have htail := (abs_setIntegral_le_of_le_on measurableSet_Ioo
        (hsub_b_int.mono_set (Ioo_subset_Ioo_left (mul_pos hθ_pos ht_pos).le))
        (((integrableOn_Ioo_sub_rpow_inv (α := 1 / 2 - H) (by linarith) ht_pos).mono_set
          (Ioo_subset_Ioo_left (mul_pos hθ_pos ht_pos).le)).const_mul ((C : ℝ) * t ^ γ))
        fun u hu ↦ by
          have hu0 : 0 < u := (mul_pos hθ_pos ht_pos).trans hu.1
          rw [abs_mul, rpow_abs_pos (sub_pos.mpr hu.2), mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((holderOn_bound_zero_inv hb0 hγ0.le hhold ⟨hu0.le, hu.2.le.trans ht.2⟩).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hu.2.le hγ0.le) C.coe_nonneg))
            (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)).trans_eq (by
        rw [integral_const_mul, integral_Ioo_sub_rpow_inv (α := 1 / 2 - H) (by linarith)
          (by nlinarith [hε.1, ht_pos]), show t - (1 - ε) * t = ε * t by ring,
          show (1 / 2 - H : ℝ) + 1 = 3 / 2 - H by ring, Real.mul_rpow hε.1.le ht_pos.le])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, rpow_abs_pos hθ_pos, rpow_abs_pos hε.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (rpow_one_sub_le_max hε)
        (Real.rpow_nonneg hε.1.le _)) htail (abs_nonneg _)
        (mul_nonneg (le_max_of_le_right zero_le_one) (Real.rpow_nonneg hε.1.le _))).trans_eq (by
          dsimp only [c2]; linear_combination A_θ * ((C : ℝ) * t ^ γ * t ^ (3 / 2 - H) /
            (3 / 2 - H)) * ((rpow_mul_rpow_eq hε.1 (by ring : (H - 1 / 2) + (3 / 2 - H) = 1)
              ).trans (Real.rpow_one ε)))
    have hT3 : Tendsto (fun ε ↦ (1 - ε) ^ (1 / 2 - H) * ε ^ (H - 1 / 2) *
        ∫ s in Ioo 0 ((1 - ε) * t), (t - s) ^ (1 / 2 - H) *
          (1 - (1 - bmCutoffV t ε s) ^ (3 / 2 - H)) * b s) (𝓝[>] 0) (𝓝 0) := by
      set q : ℝ := 1 - H / 2
      set c3 : ℝ := max ((1 / 2 : ℝ) ^ (1 / 2 - H - q)) 1 * 2 * (C : ℝ) * t ^ (q + γ) *
        (t ^ (3 / 2 - H - q) / (3 / 2 - H - q))
      refine squeeze_zero_norm' (a := fun ε ↦ c3 * ε ^ (H - 1 / 2 + q)) ?_
        (by simpa using (tendsto_rpow_nhdsGT_zero (by dsimp [q]; linarith :
          0 < H - 1 / 2 + q)).const_mul c3)
      filter_upwards [Ioo_half_nhds] with ε hε; have hθ_pos : 0 < 1 - ε := by linarith [hε.2]
      have hsub : Ioo 0 ((1 - ε) * t) ⊆ Ioo 0 t :=
        Ioo_subset_Ioo_right (by nlinarith [hε.1, ht_pos])
      have hdom_s := (integrableOn_Ioo_sub_rpow_inv (α := 1 / 2 - H - q) (by dsimp [q]; linarith)
        ht_pos).const_mul (2 * (C : ℝ) * (ε / (1 - ε)) ^ q * t ^ (q + γ))
      have hpt : ∀ s ∈ Ioo 0 ((1 - ε) * t),
          |(t - s) ^ (1 / 2 - H) * (1 - (1 - bmCutoffV t ε s) ^ (3 / 2 - H)) * b s| ≤
            2 * (C : ℝ) * (ε / (1 - ε)) ^ q * t ^ (q + γ) * (t - s) ^ (1 / 2 - H - q) :=
        fun s hs ↦ by
          have hts : 0 < t - s := sub_pos.mpr (hsub hs).2; have hv := bmCutoffV_mem_Ioo ht_pos hε hs
          have h1v_sq : (1 - bmCutoffV t ε s) ^ (2 : ℕ) ≤ (1 - bmCutoffV t ε s) ^ (3 / 2 - H) := by
            simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using Real.rpow_le_rpow_of_exponent_ge
              (sub_pos.mpr hv.2) (by linarith [hv.1]) (by linarith)
          have h2v : 1 - (1 - bmCutoffV t ε s) ^ (3 / 2 - H) ≤ 2 * (bmCutoffV t ε s) ^ q :=
            (by nlinarith [sq_nonneg (bmCutoffV t ε s)] : _ ≤ 2 * bmCutoffV t ε s).trans
              (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2.le (show q ≤ 1 by dsimp [q]; linarith))
                (by norm_num))
          have h1v_le := Real.rpow_le_one (sub_pos.mpr hv.2).le (by linarith [hv.1])
            (by linarith : 0 ≤ 3 / 2 - H)
          rw [abs_mul, abs_mul, rpow_abs_pos hts, abs_of_nonneg (by linarith)]
          refine (mul_le_mul (mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hts.le _))
            (holderOn_bound_zero_inv hb0 hγ0.le hhold ⟨hs.1.le, (hsub hs).2.le.trans ht.2⟩)
            (abs_nonneg _) (by have := hv.1.le; positivity)).trans ?_
          rw [show (bmCutoffV t ε s) ^ q = (ε / (1 - ε)) ^ q * s ^ q * (t - s) ^ (-q) by
              dsimp only [bmCutoffV]; rw [← div_mul_div_comm, Real.mul_rpow
                (div_pos hε.1 hθ_pos).le (div_pos hs.1 hts).le, Real.div_rpow hs.1.le hts.le,
                div_eq_mul_inv (s ^ q), ← Real.rpow_neg hts.le, mul_assoc],
            show (t - s) ^ (1 / 2 - H) * (2 * ((ε / (1 - ε)) ^ q * s ^ q * (t - s) ^ (-q))) *
              ((C : ℝ) * s ^ γ) = 2 * (C : ℝ) * (ε / (1 - ε)) ^ q * (s ^ q * s ^ γ) *
                ((t - s) ^ (1 / 2 - H) * (t - s) ^ (-q)) by ring,
            rpow_mul_rpow_eq hts (by ring : (1 / 2 - H) + (-q) = 1 / 2 - H - q),
            rpow_mul_rpow_eq hs.1 rfl]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hs.1.le (hsub hs).2.le (by dsimp [q]; linarith))
            (by have := (div_pos hε.1 hθ_pos).le; positivity)) (Real.rpow_nonneg hts.le _)
      have hint_bd := (abs_setIntegral_le_of_le_on measurableSet_Ioo
        ((IntegrableOn.mono_set hdom_s hsub).mono'
          (((by fun_prop : Measurable fun s : ℝ ↦ (t - s) ^ (1 / 2 - H) *
            (1 - (1 - ε * s / ((1 - ε) * (t - s))) ^ (3 / 2 - H))).aestronglyMeasurable).mul
            (hb_meas.mono_set hsub)) (ae_Ioo fun s hs ↦ Real.norm_eq_abs _ ▸ hpt s hs))
        (IntegrableOn.mono_set hdom_s hsub) hpt).trans
        ((setIntegral_mono_of_nonneg measurableSet_Ioo hsub hdom_s fun s hs ↦ by
          have := (div_pos hε.1 hθ_pos).le; have := ht_pos.le
          have := (sub_pos.mpr hs.2).le; positivity).trans_eq (by
            rw [integral_const_mul, integral_Ioo_sub_rpow_inv (α := 1 / 2 - H - q)
              (by dsimp [q]; linarith) ht_pos.le, sub_zero,
              show 1 / 2 - H - q + 1 = 3 / 2 - H - q by ring, Real.div_rpow hε.1.le hθ_pos.le,
              div_eq_mul_inv (ε ^ q), ← Real.rpow_neg hθ_pos.le]))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, rpow_abs_pos hθ_pos, rpow_abs_pos hε.1]
      refine (mul_le_mul_of_nonneg_left hint_bd (mul_nonneg (Real.rpow_nonneg hθ_pos.le _)
        (Real.rpow_nonneg hε.1.le _))).trans ?_
      rw [show (1 - ε) ^ (1 / 2 - H) * ε ^ (H - 1 / 2) * (2 * (C : ℝ) * (ε ^ q * (1 - ε) ^ (-q)) *
            t ^ (q + γ) * (t ^ (3 / 2 - H - q) / (3 / 2 - H - q))) =
          (1 - ε) ^ (1 / 2 - H - q) * (2 * (C : ℝ) * t ^ (q + γ) *
            (t ^ (3 / 2 - H - q) / (3 / 2 - H - q)) * ε ^ (H - 1 / 2 + q)) by
        rw [← rpow_mul_rpow_eq hθ_pos (by ring : (1 / 2 - H) + (-q) = 1 / 2 - H - q),
          ← rpow_mul_rpow_eq hε.1 rfl]; ring]
      exact (mul_le_mul_of_nonneg_right (rpow_one_sub_le_max hε)
        (by have := ht_pos.le; have := hε.1.le; have : 0 < 3 / 2 - H - q := (by dsimp [q]; linarith)
            positivity)).trans_eq (by dsimp [c3]; ring)
    simpa only [add_zero] using (hT1.add hT2).add hT3
  have hconst : fbmConstC1 H * fbmConstCH H * beta (H + 1 / 2) (3 / 2 - H) =
      fbmConstCH H / (2 * H) := by
    rw [eq_div_iff (by positivity : (2 * H : ℝ) ≠ 0)]
    linear_combination fbmConstCH H * two_mul_fbmConstC1_mul_beta hH0 hH1
  have hY_g : (∫ u in Ioo 0 t, fbmPathY H b u) = ∫ s in Ioo 0 t, bmAbelG H t b s := by
    have h := integral_sub_rpow_mul_fbmPathY (H := H) (β := 0) hb0 hγ0 hγ_lo (by norm_num) hhold
      ht_pos ht.2
    simp only [Real.rpow_zero, one_mul, mul_one, zero_add, div_one, Real.rpow_one] at h
    exact h.trans (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [bmAbelG]; ring)
  rw [tendsto_nhds_unique htend_lhs htend_rhs, hY_g, ← mul_assoc, hconst]
end AbelBrownian

/-! ### Section 5: Main Deterministic Pathwise Inversion Theorem -/
section MainInversion

/-- **Deterministic pathwise inversion of the fractional Volterra transformation**: for `0 < H < 1`
and `0 < T`, if `f` is `γ₁`-Hölder on `[0, T]` with `f 0 = 0` and `max 0 (2 * H - 1) < γ₁`, and its
transformed path `fbmPathB H f` is `γ₂`-Hölder on `[0, T]` with `|H - 1 / 2| < γ₂`, then
`bmPathToFBM H (fbmPathB H f) t = f t` for every `t ∈ [0, T]`. -/
theorem bmPathToFBM_fbmPathB {H T γ₁ γ₂ : ℝ} {C₁ C₂ : ℝ≥0} {f : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T) (hf0 : f 0 = 0)
    (hγ₁0 : 0 < γ₁) (hγ₁ : 2 * H - 1 < γ₁) (hf_hol : HolderOnWith C₁ γ₁.toNNReal f (Icc 0 T))
    (hγ₂0 : 0 < γ₂) (hγ₂ : |H - 1 / 2| < γ₂)
    (hB_hol : HolderOnWith C₂ γ₂.toNNReal (fbmPathB H f) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, bmPathToFBM H (fbmPathB H f) t = f t := by
  have hB0 : fbmPathB H f 0 = 0 := by rw [fbmPathB_apply, fbmPathBFromM_of_le le_rfl]
  have hγ₁H : H - 1 / 2 < γ₁ := by linarith
  obtain ⟨K_M, hKM_nn, hM_bd, hM_cont⟩ :=
    fbmPathM_abs_le_and_continuousOn hH0 hH1 hT.le hf0 hγ₁0 hγ₁ hf_hol
  have hY_B_eq_M : ∀ u ∈ Icc 0 T,
      (fbmConstCH H / (2 * H)) * fbmPathY H (fbmPathB H f) u = fbmPathM H f u := by
    rw [show fbmPathB H f = fbmPathBFromM H (fbmPathM H f) from funext fun _ ↦ fbmPathB_apply ..]
    exact fbmPathY_fbmPathBFromM hH0 hH1 hT.le (fbmPathM_of_le le_rfl)
      (mul_nonneg hKM_nn C₁.coe_nonneg) (by linarith) (by linarith) hM_cont
      (fun u hu ↦ (hM_bd u hu).2.2)
  obtain ⟨_, _, _, hbmY_cont⟩ :=
    bmPathToY_abs_le_and_continuousOn hH0 hH1 hT.le hB0 hγ₂0 hγ₂ hB_hol
  have hbmY_eq_Y : ∀ u ∈ Icc 0 T, bmPathToY H (fbmPathB H f) u = fbmPathY H f u :=
    abel_rpow_integral_injective hH0 hH1 hT hbmY_cont
      (fbmPathY_abs_le_and_continuousOn hT.le hf0 hγ₁0 hγ₁H hf_hol).2.2 fun t ht ↦
        mul_left_cancel₀ (fbmConstC1_pos hH0 hH1).ne'
          ((abel_bmPathToY_eq_integral_fbmPathY hH0 hH1 hT.le hB0 hγ₂0 hγ₂ hB_hol t ht).trans
            ((show (fbmConstCH H / (2 * H)) * ∫ u in Ioo 0 t, fbmPathY H (fbmPathB H f) u =
                ∫ u in Ioo 0 t, fbmPathM H f u by
              rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
                hY_B_eq_M u ⟨hu.1.le, hu.2.le.trans ht.2⟩).trans
            (abel_fbmPathY_eq_integral_fbmPathM hH0 hH1 hT.le hf0 hγ₁0 hγ₁ hf_hol t ht).symm))
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [bmPathToFBM_apply, yPathToFBM_of_le le_rfl, hf0]
  rw [show bmPathToFBM H (fbmPathB H f) t = yPathToFBM H (fbmPathY H f) t by
    rw [bmPathToFBM_apply, yPathToFBM_apply_of_pos ht_pos, yPathToFBM_apply_of_pos ht_pos,
      hbmY_eq_Y t ht, setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hbmY_eq_Y u ⟨hu.1.le, hu.2.le.trans ht.2⟩]]]
  exact yPathToFBM_fbmPathY hT.le hf0 C₁.coe_nonneg hγ₁0 hγ₁H
    (hf_hol.continuousOn (Real.toNNReal_pos.mpr hγ₁0))
    (fun s hs ↦ holderOn_bound_zero_inv hf0 hγ₁0.le hf_hol hs) t ht
end MainInversion
end ProbabilityTheory
