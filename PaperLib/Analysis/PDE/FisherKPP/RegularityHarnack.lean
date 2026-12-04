/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Whole-Space Parabolic Regularity and Compactness

standard Lean axioms Duhamel representation, whole-space parabolic regularity (`C¹`, `C²`, and
parabolic Hölder
bounds), and `C²_loc` / `C^{2;1}_loc` compactness for semilinear parabolic equations on
`E = EuclideanSpace ℝ (Fin N)`.

## Main declarations

* `TauCeti.PDE.duhamel_eq_of_classical_pde`: Duhamel formula for bounded classical solutions.
* `TauCeti.PDE.exists_norm_fderiv_le_of_semilinear_pde`: uniform `C¹` bound for semilinear PDE.
* `TauCeti.PDE.exists_c2_holder_bounds_of_semilinear_pde`: uniform `C²` and parabolic Hölder bounds.
* `TauCeti.PDE.exists_subseq_tendsto_entire_C21_of_semilinear_pde`: entire `C^{2;1}` limit shifts.
* `TauCeti.PDE.exists_subseq_tendsto_C2loc_of_semilinear_pde`: `C²_loc` compactness as `t_n → ∞`.
* `TauCeti.PDE.c2loc_of_tendstoLocallyUniformly_of_semilinear_pde`: `C⁰_loc` to `C²_loc` upgrade.

## Source correspondence

* Reusable parabolic PDE infrastructure for Fisher–KPP asymptotic symmetry and spreading on `ℝᴺ`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open scoped ContDiff Convolution Distributions Gradient NNReal RealInnerProductSpace

section DuhamelRepresentation

/-- Joint continuity of the heat kernel on `(0, ∞) × E`. -/
private lemma continuousOn_heatKernel {N : ℕ} :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ heatKernel p.1 p.2) (Ioi 0 ×ˢ univ) := by
  rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ heatKernel p.1 p.2) = fun p ↦
      (4 * π * p.1) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2) *
        exp (-‖p.2‖ ^ 2 / (4 * p.1)) from funext fun p ↦ heatKernel_apply p.1 p.2]
  have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (4 * π * p.1) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2)) (Ioi 0 ×ˢ univ) :=
    (continuous_const.mul continuous_fst).continuousOn.rpow_const fun p hp ↦
      Or.inl (mul_pos (mul_pos (by norm_num) pi_pos) hp.1).ne'
  have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ exp (-‖p.2‖ ^ 2 / (4 * p.1)))
      (Ioi 0 ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn <| (continuous_snd.norm.pow 2).neg.continuousOn.div
      (continuous_const.mul continuous_fst).continuousOn fun p hp ↦ (mul_pos (by norm_num) hp.1).ne'
  exact h1.mul h2

/-- Spatial reflection-translation invariance of the Laplacian of the heat kernel. -/
private lemma laplacian_heatKernel_sub {N : ℕ} (τ : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ heatKernel τ (x - z)) y =
      Δ (heatKernel τ : EuclideanSpace ℝ (Fin N) → ℝ) (x - y) := by
  let e : EuclideanSpace ℝ (Fin N) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)
  have he : ∀ z, e z = x - z := fun z ↦ by simp [e, vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [show (fun z ↦ heatKernel τ (x - z)) = (heatKernel τ : EuclideanSpace ℝ (Fin N) → ℝ) ∘ e from
      funext fun z ↦ by simp [he],
    TauCeti.laplacian_comp_affineIsometryEquiv_right e]
  simp [he]

/-- Spatial gradient of `z ↦ K_τ(x - z)` evaluated against `v`. -/
private lemma inner_gradient_heatKernel_sub {N : ℕ} (τ : ℝ)
    (x y v : EuclideanSpace ℝ (Fin N)) :
    ⟪∇ (fun z : EuclideanSpace ℝ (Fin N) ↦ heatKernel τ (x - z)) y, v⟫_ℝ =
      -fderiv ℝ (heatKernel τ : EuclideanSpace ℝ (Fin N) → ℝ) (x - y) v := by
  rw [inner_gradient_left]
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ x - z)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) y := by
    simpa using (hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)
  have hc := (((contDiff_heatKernel (k := 2) τ).differentiable (by norm_num) (x - y)
    ).hasFDerivAt).comp y hsub
  change fderiv ℝ ((heatKernel τ : EuclideanSpace ℝ (Fin N) → ℝ) ∘ HSub.hSub x) y v = _
  rw [hc.fderiv]; simp

/-- Explicit formula for the spatial Fréchet derivative of the heat kernel. -/
private lemma fderiv_heatKernel_apply {N : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (z w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (heatKernel τ : EuclideanSpace ℝ (Fin N) → ℝ) z w =
      -(⟪z, w⟫_ℝ / (2 * τ)) * heatKernel τ z := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ -‖u‖ ^ 2 / (4 * τ))
      ((-(2 * τ)⁻¹) • innerSL ℝ z) z := by
    rw [show (fun u : EuclideanSpace ℝ (Fin N) ↦ -‖u‖ ^ 2 / (4 * τ)) =
        fun u ↦ (4 * τ)⁻¹ * -(‖u‖ ^ 2) from funext fun _ ↦ by ring]
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).neg.const_mul (4 * τ)⁻¹).congr_fderiv ?_
    ext u; simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hτ.ne']; ring
  have hK : HasFDerivAt (heatKernel τ : EuclideanSpace ℝ (Fin N) → ℝ)
      ((heatKernel τ z) • ((-(2 * τ)⁻¹) • innerSL ℝ z)) z := by
    rw [show (heatKernel τ : EuclideanSpace ℝ (Fin N) → ℝ) = fun u ↦
        (4 * π * τ) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) / 2) *
          exp (-‖u‖ ^ 2 / (4 * τ)) from funext (heatKernel_apply τ)]
    refine ((h1.exp).const_mul _).congr_fderiv ?_
    ext u; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rw [hK.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- Parametric integral of a jointly continuous integrand vanishing outside compact `K`. -/
private lemma continuousOn_integral_of_compact_support {N : ℕ} {a b : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf_zero : ∀ s ∈ Icc a b, ∀ y ∉ K, f s y = 0) :
    ContinuousOn (fun s ↦ ∫ y, f s y) (Icc a b) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hf.mono (prod_mono le_rfl (subset_univ K)))
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := K.indicator fun _ ↦ max B 0)
    (fun s ↦ (hf.comp_continuous (continuous_const.prodMk continuous_id)
      fun y ↦ ⟨s.2, mem_univ y⟩).aestronglyMeasurable) (fun s ↦ ae_of_all _ fun y ↦ ?_)
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet)
    (ae_of_all _ fun y ↦ continuousOn_iff_continuous_domRestrict.mp
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ y⟩))
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]; exact (hB (s.1, y) ⟨s.2, hy⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem hy, hf_zero s.1 s.2 y hy, norm_zero]

/-- Cutoff Green identity for a classical solution `v` of `∂_t v - Δ v = G` on `[0, T] × E`. -/
private lemma cutoff_duhamel_delta_eq {N : ℕ} {T : ℝ}
    {v G : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hv_c2 : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (v t))
    (hv_dt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hv_dt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      deriv (fun s ↦ v s p.2) p.1) (Ioo 0 T ×ˢ univ))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ v s x) t - Δ (v t) x = G t x)
    {t δ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin N))
    {χ : EuclideanSpace ℝ (Fin N) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    (∫ y, heatKernel δ (x - y) * χ y * v t y) -
      (∫ y, heatKernel (t + δ) (x - y) * χ y * v 0 y) =
      (∫ s in (0 : ℝ)..t, ∫ y, heatKernel (t + δ - s) (x - y) * χ y * G s y) +
      (∫ s in (0 : ℝ)..t, ∫ y,
        (heatKernel (t + δ - s) (x - y) * Δ χ y -
          2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y)) * v s y) := by
  let E := EuclideanSpace ℝ (Fin N); let K : Set E := tsupport χ
  let F : ℝ → ℝ := fun s ↦ ∫ y, heatKernel (t + δ - s) (x - y) * χ y * v s y
  let I₁ : ℝ → ℝ := fun s ↦ ∫ y, heatKernel (t + δ - s) (x - y) * χ y * G s y
  let I₂ : ℝ → ℝ := fun s ↦ ∫ y,
    (heatKernel (t + δ - s) (x - y) * Δ χ y -
      2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y)) * v s y
  have hK_sub_cont : ContinuousOn (fun p : ℝ × E ↦ heatKernel (t + δ - p.1) (x - p.2))
      (Icc 0 t ×ˢ univ) :=
    continuousOn_heatKernel.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd)).continuousOn fun p hp ↦
      ⟨by change (0 : ℝ) < t + δ - p.1; linarith [hp.1.2], mem_univ _⟩
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    continuousOn_integral_of_compact_support hχc
      ((hK_sub_cont.mul (hχ.continuous.comp continuous_snd).continuousOn).mul
        (hv_cont.mono (prod_mono (Icc_subset_Icc_right htT) le_rfl)))
      (fun _ _ y hy ↦ by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul])
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (I₁ s + I₂ s) s := by
    intro s hs
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le htT⟩
    let r : ℝ := min (s / 2) ((t - s) / 2)
    have hr : 0 < r := lt_min (half_pos hs.1) (half_pos (sub_pos.mpr hs.2))
    have hIcc_sub : Icc (s - r) (s + r) ⊆ Ioo 0 t := fun σ hσ ↦
      ⟨by linarith [hσ.1, min_le_left (s / 2) ((t - s) / 2)],
       by linarith [hσ.2, min_le_right (s / 2) ((t - s) / 2)]⟩
    have hIcc_subT : Icc (s - r) (s + r) ⊆ Ioo 0 T := hIcc_sub.trans (Ioo_subset_Ioo_right htT)
    let g' : ℝ → E → ℝ := fun σ y ↦
      (-Δ (heatKernel (t + δ - σ) : E → ℝ) (x - y) * v σ y +
        heatKernel (t + δ - σ) (x - y) * deriv (fun τ ↦ v τ y) σ) * χ y
    have hlap_cont : ContinuousOn (fun p : ℝ × E ↦ Δ (heatKernel (t + δ - p.1) : E → ℝ) (x - p.2))
        (Icc (s - r) (s + r) ×ˢ K) := by
      refine ContinuousOn.congr ?_ (fun p _ ↦ laplacian_heatKernel (t + δ - p.1) (x - p.2))
      have hpos : ∀ p ∈ Icc (s - r) (s + r) ×ˢ K, t + δ - p.1 ≠ 0 := fun p hp ↦ by
        have := (hIcc_sub hp.1).2; linarith
      exact (((((continuous_const.sub continuous_snd).norm.pow 2).continuousOn.div
          (continuous_const.mul ((continuous_const.sub continuous_fst).pow 2)).continuousOn
          fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hpos p hp))).sub
        (continuousOn_const.div (continuous_const.mul (continuous_const.sub continuous_fst)
          ).continuousOn fun p hp ↦ mul_ne_zero (by norm_num) (hpos p hp))).mul
        (hK_sub_cont.mono (prod_mono (hIcc_sub.trans Ioo_subset_Icc_self) (subset_univ K))))
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod hχc).exists_bound_of_continuousOn
      (((hlap_cont.neg.mul
          (hv_cont.mono (prod_mono (hIcc_subT.trans Ioo_subset_Icc_self) (subset_univ K)))).add
        ((hK_sub_cont.mono (prod_mono (hIcc_sub.trans Ioo_subset_Icc_self) (subset_univ K))).mul
          (hv_dt_cont.mono (prod_mono hIcc_subT (subset_univ K))))).mul
        (hχ.continuous.comp continuous_snd).continuousOn)
    have hmem_nhds : Icc (s - r) (s + r) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
    let kfun : E → ℝ := fun y ↦ heatKernel (t + δ - s) (x - y)
    have hk_cd : ContDiff ℝ ∞ kfun :=
      (contDiff_heatKernel (k := ∞) (t + δ - s)).comp (contDiff_const.sub contDiff_id)
    have hderiv_F : HasDerivAt F (∫ y, g' s y) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun σ y ↦ heatKernel (t + δ - σ) (x - y) * χ y * v σ y)
        (F' := g') (bound := K.indicator fun _ : E ↦ max B 0) hmem_nhds ?_ ?_ ?_ ?_
        ((integrableOn_const hχc.measure_lt_top.ne).integrable_indicator
          hχc.isClosed.measurableSet) ?_).2
      · exact eventually_of_mem hmem_nhds fun σ hσ ↦
          ((((contDiff_heatKernel (k := 0) (t + δ - σ)).continuous.comp
            (continuous_const.sub continuous_id)).mul hχ.continuous).mul
            (hv_c2 σ (hIcc_subT hσ)).continuous).aestronglyMeasurable
      · exact ((hk_cd.continuous.mul hχ.continuous).mul (hv_c2 s hsT).continuous
          ).integrable_of_hasCompactSupport ((hχc.mul_left).mul_right)
      · exact (((((contDiff_heatKernel (k := 2) (t + δ - s)).continuous_laplacian.comp
          (continuous_const.sub continuous_id)).neg.mul (hv_c2 s hsT).continuous).add
          (hk_cd.continuous.mul (hv_dt_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun y ↦ ⟨hsT, mem_univ y⟩))).mul hχ.continuous).aestronglyMeasurable
      · refine ae_of_all _ fun y σ hσ ↦ ?_
        by_cases hy : y ∈ K
        · rw [indicator_of_mem hy]; exact (hB (σ, y) ⟨hσ, hy⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hy]; simp [g', image_eq_zero_of_notMem_tsupport hy]
      · refine ae_of_all _ fun y σ hσ ↦ ?_
        have hlin : HasDerivAt (fun τ : ℝ ↦ t + δ - τ) (-1) σ := by
          simpa using (hasDerivAt_const σ (t + δ)).fun_sub (hasDerivAt_id σ)
        have hK_d := (hasDerivAt_heatKernel (E := E) (by linarith [(hIcc_sub hσ).2]) (x - y)).comp σ
          hlin
        exact ((hK_d.mul_const (χ y)).fun_mul (hv_dt σ (hIcc_subT hσ) y).hasDerivAt).congr_deriv
          (by dsimp only [g', Function.comp_apply]; ring)
    have heq_int : ∫ y, g' s y = I₁ s + I₂ s := by
      let φ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ) :=
        ⟨fun y ↦ kfun y * χ y, (hk_cd.mul hχ).of_le (by simp), hχc.mul_left, subset_univ _⟩
      have hgreen : ∫ y, Δ (fun z ↦ kfun z * χ z) y * v s y =
          ∫ y, (kfun y * χ y) * Δ (v s) y := by
        simpa [φ, smul_eq_mul] using
          (hv_c2 s hsT).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
            (μ := volume) φ
      have hleib : ∀ y, Δ (fun z ↦ kfun z * χ z) y =
          Δ (heatKernel (t + δ - s) : E → ℝ) (x - y) * χ y +
          (kfun y * Δ χ y - 2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y)) := fun y ↦ by
        rw [((hk_cd.of_le (by simp)).contDiffAt (x := y)).laplacian_fun_mul
          ((hχ.of_le (by simp)).contDiffAt (x := y)),
          laplacian_heatKernel_sub (t + δ - s) x y, inner_gradient_heatKernel_sub]; ring
      have hint_KΔ : Integrable fun y ↦ (kfun y * χ y) * Δ (v s) y :=
        ((hk_cd.continuous.mul hχ.continuous).mul (hv_c2 s hsT).continuous_laplacian
          ).integrable_of_hasCompactSupport ((hχc.mul_left).mul_right)
      have hint_KG : Integrable fun y ↦ kfun y * χ y * G s y :=
        ((hk_cd.continuous.mul hχ.continuous).mul
          (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun y ↦ ⟨⟨hs.1.le, hs.2.le.trans htT⟩, mem_univ y⟩)
          ).integrable_of_hasCompactSupport ((hχc.mul_left).mul_right)
      have hint_neg : Integrable fun y ↦
          -Δ (heatKernel (t + δ - s) : E → ℝ) (x - y) * χ y * v s y :=
        ((((contDiff_heatKernel (k := 2) (t + δ - s)).continuous_laplacian.comp
          (continuous_const.sub continuous_id)).neg.mul hχ.continuous).mul
          (hv_c2 s hsT).continuous).integrable_of_hasCompactSupport ((hχc.mul_left).mul_right)
      have hint_I₂ : Integrable fun y ↦
          (kfun y * Δ χ y - 2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y)) * v s y := by
        have hfd_c : Continuous fun y : E ↦ fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y) :=
          (((contDiff_heatKernel (k := 2) (t + δ - s)).continuous_fderiv (by norm_num)).comp
            (continuous_const.sub continuous_id)).clm_apply
            ((InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ.continuous_fderiv (by simp)))
        have hcs2 : HasCompactSupport fun y ↦
            2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y) :=
          hχc.mono' fun y hy ↦ by
            by_contra hnot
            exact hy (by simp [gradient, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
        exact (((hk_cd.continuous.mul (hχ.of_le (by simp)).continuous_laplacian).sub
          (continuous_const.mul hfd_c)).mul (hv_c2 s hsT).continuous
          ).integrable_of_hasCompactSupport ((hχc.laplacian.mul_left.sub hcs2).mul_right)
      have hgreen_split : ∫ y, (kfun y * χ y) * Δ (v s) y =
          (∫ y, Δ (heatKernel (t + δ - s) : E → ℝ) (x - y) * χ y * v s y) + I₂ s := by
        rw [← hgreen, show (fun y ↦ Δ (fun z ↦ kfun z * χ z) y * v s y) = fun y ↦
            Δ (heatKernel (t + δ - s) : E → ℝ) (x - y) * χ y * v s y +
              (kfun y * Δ χ y - 2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y)) * v s y
          from funext fun y ↦ by rw [hleib y]; ring]
        exact integral_add (by simpa [neg_mul] using hint_neg.neg) hint_I₂
      have h1 := integral_add hint_neg (hint_KΔ.add hint_KG)
      have hg'_eq : (fun a ↦ -Δ (heatKernel (t + δ - s) : E → ℝ) (x - a) * χ a * v s a +
          ((kfun a * χ a) * Δ (v s) a + kfun a * χ a * G s a)) = g' s :=
        funext fun y ↦ by
          have hp : deriv (fun τ ↦ v τ y) s = Δ (v s) y + G s y := by linarith [hpde s hsT y]
          dsimp only [g', kfun]; rw [hp]; ring
      dsimp only [Pi.add_apply] at h1
      rw [hg'_eq, integral_add hint_KΔ hint_KG, hgreen_split,
        show ∫ y, -Δ (heatKernel (t + δ - s) : E → ℝ) (x - y) * χ y * v s y =
          -(∫ y, Δ (heatKernel (t + δ - s) : E → ℝ) (x - y) * χ y * v s y) from by
            rw [← integral_neg]; congr 1; funext y; ring] at h1
      dsimp only [I₁]; linarith
    rwa [heq_int] at hderiv_F
  have hI₁_int : IntervalIntegrable I₁ volume 0 t :=
    (continuousOn_integral_of_compact_support hχc
      (f := fun s y ↦ heatKernel (t + δ - s) (x - y) * χ y * G s y)
      ((hK_sub_cont.mul (hχ.continuous.comp continuous_snd).continuousOn).mul
        (hG_cont.mono (prod_mono (Icc_subset_Icc_right htT) le_rfl)))
      (fun _ _ y hy ↦ by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul])
      ).intervalIntegrable_of_Icc ht0.le
  have hI₂_int : IntervalIntegrable I₂ volume 0 t := by
    have hgrad_c : Continuous fun y : E ↦ ∇ χ y :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ.continuous_fderiv (by simp))
    have hfd_cont : ContinuousOn (fun p : ℝ × E ↦
        fderiv ℝ (heatKernel (t + δ - p.1)) (x - p.2) (∇ χ p.2)) (Icc 0 t ×ˢ univ) :=
      (ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.div
        ((continuous_const.sub continuous_snd).inner (hgrad_c.comp continuous_snd)).continuousOn
        (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
        (fun p hp ↦ by dsimp; linarith [hp.1.2]))) hK_sub_cont).congr fun p hp ↦
        fderiv_heatKernel_apply (by linarith [hp.1.2]) (x - p.2) (∇ χ p.2)
    exact (continuousOn_integral_of_compact_support hχc
      (f := fun s y ↦ (heatKernel (t + δ - s) (x - y) * Δ χ y -
        2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ χ y)) * v s y)
      (((hK_sub_cont.mul ((hχ.of_le (by simp)).continuous_laplacian.comp
          continuous_snd).continuousOn).sub
        ((continuousOn_const (c := (2 : ℝ))).mul hfd_cont)).mul
        (hv_cont.mono (prod_mono (Icc_subset_Icc_right htT) le_rfl)))
      (fun _ _ y hy ↦ by
        have h0 : χ =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hy
        have hΔ0 : Δ χ y = 0 := by rw [(laplacian_congr_nhds h0).eq_of_nhds, laplacian_const]; rfl
        have hgrad0 : ∇ χ y = 0 := by rw [gradient, h0.fderiv_eq, fderiv_const_apply]; simp
        simp [hΔ0, hgrad0])).intervalIntegrable_of_Icc ht0.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0.le hF_cont hF_deriv
    (hI₁_int.add hI₂_int)
  rw [intervalIntegral.integral_add hI₁_int hI₂_int] at hftc
  simpa [F] using hftc.symm

/-- **Duhamel integral representation for bounded classical solutions** of `∂_t v - Δ v = G` on
`[0, T] × E` with continuous bounded forcing `G`:
`v t x = heatCauchyPotential (v 0) t x + heatDuhamelPotential G t x`. -/
theorem duhamel_eq_of_classical_pde {N : ℕ} {T M_v M_G : ℝ}
    {v G : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hv_bdd : ∀ t ∈ Icc 0 T, ∀ x, |v t x| ≤ M_v)
    (hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hG_bdd : ∀ t ∈ Icc 0 T, ∀ x, |G t x| ≤ M_G)
    (hv_c2 : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (v t))
    (hv_dt : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hv_dt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      deriv (fun s ↦ v s p.2) p.1) (Ioo 0 T ×ˢ univ))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ v s x) t - Δ (v t) x = G t x)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin N)) :
    v t x = heatCauchyPotential (v 0) t x + heatDuhamelPotential G t x := by
  let E := EuclideanSpace ℝ (Fin N)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [heatCauchyPotential_zero, heatDuhamelPotential_zero]
  have hMv : 0 ≤ M_v := (abs_nonneg _).trans (hv_bdd 0 ⟨le_rfl, ht0.le.trans ht.2⟩ 0)
  have hvt_cont : Continuous (v t) :=
    hv_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun y ↦ ⟨ht, mem_univ y⟩)
  have hv0_cont : Continuous (v 0) :=
    hv_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y ↦ ⟨⟨le_rfl, ht0.le.trans ht.2⟩, mem_univ y⟩)
  have hdelta : ∀ δ > 0,
      (heatKernel δ ⋆ v t) x - (heatKernel (t + δ) ⋆ v 0) x =
        ∫ s in (0 : ℝ)..t, (heatKernel (t + δ - s) ⋆ G s) x := by
    intro δ hδ
    obtain ⟨C_cut, hcut⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
    have hCcut0 : 0 ≤ C_cut := by
      obtain ⟨χ, -, -, -, -, -, hΔ, -⟩ := hcut 1 zero_lt_one
      simpa using (norm_nonneg (Δ χ 0)).trans (hΔ 0)
    choose χ hχ_cd hχ_cs hχ_one hχ_zero hχ_d1 hχ_d2 hχ_Icc using
      fun n : ℕ ↦ hcut ((n : ℝ) + 1) (by positivity)
    have hχ_tendsto : ∀ y : E, Tendsto (fun n : ℕ ↦ χ n y) atTop (𝓝 1) := fun y ↦
      tendsto_const_nhds.congr' <| (eventually_gt_atTop (⌈‖y‖⌉₊)).mono fun n hn ↦
        ((hχ_one n y (by
          have : (⌈‖y‖⌉₊ : ℝ) < n := by exact_mod_cast hn
          linarith [Nat.le_ceil ‖y‖])).self_of_nhds).symm
    have hlim_y : ∀ {τ : ℝ} {f : E → ℝ} {M : ℝ}, 0 < τ → Continuous f → (∀ y, |f y| ≤ M) →
        Tendsto (fun n : ℕ ↦ ∫ y, heatKernel τ (x - y) * χ n y * f y) atTop
          (𝓝 ((heatKernel τ ⋆ f) x)) := fun {τ f M} hτ hf hMf ↦ by
      rw [convolution_def, show (∫ z, ContinuousLinearMap.lsmul ℝ ℝ (heatKernel τ z) (f (x - z))) =
          ∫ y, heatKernel τ (x - y) * f y from by
            simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using
              integral_sub_left_eq_self (fun y ↦ heatKernel τ (x - y) * f y) volume x]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ heatKernel τ (x - y) * M)
        (fun n ↦ (((contDiff_heatKernel (k := 0) τ).continuous.comp
          (continuous_const.sub continuous_id)).mul (hχ_cd n).continuous |>.mul hf
          ).aestronglyMeasurable)
        (by simpa using ((integrable_heatKernel (E := E) hτ).mul_const M).comp_sub_left x)
        (fun n ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos hτ _),
            abs_of_nonneg (hχ_Icc n y).1]
          exact mul_le_mul (mul_le_of_le_one_right (heatKernel_pos hτ _).le (hχ_Icc n y).2)
            (hMf y) (abs_nonneg _) (heatKernel_pos hτ _).le)
        (ae_of_all _ fun y ↦ by
          simpa using ((tendsto_const_nhds (x := heatKernel τ (x - y))).mul
            (hχ_tendsto y)).mul_const (f y))
    have hlim_I₁ : Tendsto (fun n : ℕ ↦
        ∫ s in (0 : ℝ)..t, ∫ y, heatKernel (t + δ - s) (x - y) * χ n y * G s y) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, (heatKernel (t + δ - s) ⋆ G s) x)) := by
      simp_rw [intervalIntegral.integral_of_le ht0.le]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_G) (fun n ↦ ?_)
        (integrableOn_const measure_Ioc_lt_top.ne) (fun n ↦ ?_) ?_
      · exact ((continuousOn_integral_of_compact_support (hχ_cs n)
          (f := fun s y ↦ heatKernel (t + δ - s) (x - y) * χ n y * G s y)
          (((continuousOn_heatKernel.comp ((continuous_const.sub continuous_fst).prodMk
              (continuous_const.sub continuous_snd)).continuousOn fun p hp ↦
              ⟨by change (0 : ℝ) < t + δ - p.1; linarith [hp.1.2], mem_univ _⟩).mul
            ((hχ_cd n).continuous.comp continuous_snd).continuousOn).mul
            (hG_cont.mono (prod_mono (Icc_subset_Icc_right ht.2) le_rfl)))
          (fun _ _ y hy ↦ by rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_mul])
          ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hts : 0 < t + δ - s := by linarith [hs.2]
        refine (norm_integral_le_of_norm_le
          (by simpa using ((integrable_heatKernel (E := E) hts).mul_const M_G).comp_sub_left x)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos hts (x - y)),
              abs_of_nonneg (hχ_Icc n y).1]
            exact mul_le_mul (mul_le_of_le_one_right (heatKernel_pos hts (x - y)).le (hχ_Icc n y).2)
              (hG_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩ y) (abs_nonneg _)
              (heatKernel_pos hts (x - y)).le)).trans_eq ?_
        rw [integral_sub_left_eq_self (fun y ↦ heatKernel (t + δ - s) y * M_G) volume x,
          integral_mul_const, integral_heatKernel hts, one_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hlim_y (by linarith [hs.2])
          (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun y ↦ ⟨⟨hs.1.le, hs.2.trans ht.2⟩, mem_univ y⟩)
          (hG_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩)
    obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
    have hC₁0 : 0 ≤ C₁ := by
      simpa using (integral_nonneg fun _ : E ↦
        norm_nonneg (iteratedFDeriv ℝ 1 (heatKernel 1) _)).trans (hC₁ 1 one_pos)
    have hlim_err : Tendsto (fun n : ℕ ↦
        ∫ s in (0 : ℝ)..t, ∫ y,
          (heatKernel (t + δ - s) (x - y) * Δ (χ n) y -
            2 * fderiv ℝ (heatKernel (t + δ - s)) (x - y) (∇ (χ n) y)) * v s y)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun n : ℕ ↦ t * ((C_cut / ((n : ℝ) + 1) ^ 2 +
          2 * C₁ * δ ^ (-1 / 2 : ℝ) * (C_cut / ((n : ℝ) + 1))) * M_v)) (fun n ↦ ?_) ?_
      · refine (intervalIntegral.norm_integral_le_of_norm_le
          (g := fun _ ↦ (C_cut / ((n : ℝ) + 1) ^ 2 +
            2 * C₁ * δ ^ (-1 / 2 : ℝ) * (C_cut / ((n : ℝ) + 1))) * M_v) ht0.le ?_
          intervalIntegrable_const).trans_eq (by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
        filter_upwards [] with s hs
        have hts : 0 < t + δ - s := by linarith [hs.2]
        have h1 : Integrable fun y : E ↦ heatKernel (t + δ - s) (x - y) := by
          simpa using (integrable_heatKernel (E := E) hts).comp_sub_left x
        have h2 : Integrable fun y : E ↦ ‖fderiv ℝ (heatKernel (t + δ - s)) (x - y)‖ := by
          have h2' : Integrable fun z : E ↦ ‖fderiv ℝ (heatKernel (t + δ - s)) z‖ := by
            simpa [norm_iteratedFDeriv_one] using
              (integrable_iteratedFDeriv_heatKernel (E := E) hts 1).norm
          simpa using h2'.comp_sub_left x
        refine (norm_integral_le_of_norm_le
          (((h1.mul_const (C_cut / ((n : ℝ) + 1) ^ 2)).add
            ((h2.const_mul 2).mul_const (C_cut / ((n : ℝ) + 1)))).mul_const M_v)
          (ae_of_all _ fun y ↦ by
            have hKp : 0 < heatKernel (t + δ - s) (x - y) := heatKernel_pos hts (x - y)
            rw [norm_mul]
            refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
              (by simpa [Real.norm_eq_abs] using hv_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩ y)
              (norm_nonneg _) (by dsimp only [Pi.add_apply]; positivity)
            · rw [norm_mul, Real.norm_of_nonneg hKp.le]
              exact mul_le_mul_of_nonneg_left (hχ_d2 n y) hKp.le
            · dsimp only
              rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
              refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
                (by norm_num)
              simpa [gradient] using
                mul_le_mul_of_nonneg_left (hχ_d1 n y) (norm_nonneg _))).trans ?_
        have hint1 : ∫ y : E, heatKernel (t + δ - s) (x - y) = 1 := by
          rw [integral_sub_left_eq_self (heatKernel (t + δ - s)) volume x, integral_heatKernel hts]
        have hint2 : ∫ y : E, ‖fderiv ℝ (heatKernel (t + δ - s)) (x - y)‖ ≤
            C₁ * δ ^ (-1 / 2 : ℝ) := by
          rw [integral_sub_left_eq_self (fun z ↦ ‖fderiv ℝ (heatKernel (t + δ - s)) z‖) volume x]
          have h2' := hC₁ (t + δ - s) hts; simp only [norm_iteratedFDeriv_one, Nat.cast_one] at h2'
          exact h2'.trans (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos hδ (by linarith [hs.2]) (by norm_num)) hC₁0)
        dsimp only [Pi.add_apply]
        rw [integral_mul_const, integral_add (h1.mul_const _) ((h2.const_mul 2).mul_const _),
          integral_mul_const, integral_mul_const, integral_const_mul, hint1, one_mul,
          mul_assoc 2 C₁]
        gcongr
      · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv, inv_pow, mul_assoc] using
          ((((hinv.pow 2).const_mul C_cut).add
            (hinv.const_mul (2 * C₁ * δ ^ (-1 / 2 : ℝ) * C_cut))).mul_const M_v).const_mul t
    have hlim_rhs := hlim_I₁.add hlim_err; rw [add_zero] at hlim_rhs
    exact tendsto_nhds_unique
      ((hlim_y hδ hvt_cont (hv_bdd t ht)).sub
        (hlim_y (by linarith) hv0_cont (hv_bdd 0 ⟨le_rfl, ht0.le.trans ht.2⟩)))
      (hlim_rhs.congr fun n ↦
        (cutoff_duhamel_delta_eq hv_cont hG_cont hv_c2 hv_dt hv_dt_cont hpde ht0 ht.2 hδ x
          (hχ_cd n) (hχ_cs n)).symm)
  have hlim_vt : Tendsto (fun δ : ℝ ↦ (heatKernel δ ⋆ v t) x) (𝓝[>] 0) (𝓝 (v t x)) :=
    (tendsto_heatKernel_convolution (g := v t) (M := M_v) (x₀ := x) hvt_cont.aestronglyMeasurable
      (ae_of_all _ (hv_bdd t ht)) hvt_cont.continuousAt).comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  have hlim_v0 : Tendsto (fun δ : ℝ ↦ (heatKernel (t + δ) ⋆ v 0) x) (𝓝[>] 0)
      (𝓝 (heatCauchyPotential (v 0) t x)) := by
    have hcont : Continuous fun δ : ℝ ↦ heatCauchyPotential (v 0) (t + δ) x :=
      (continuous_heatCauchyPotential hv0_cont (hv_bdd 0 ⟨le_rfl, ht0.le.trans ht.2⟩)).comp
        ((continuous_const.add continuous_id).prodMk continuous_const)
    exact (by simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)) :
      Tendsto (fun δ : ℝ ↦ heatCauchyPotential (v 0) (t + δ) x) (𝓝[>] 0)
        (𝓝 (heatCauchyPotential (v 0) t x))).congr'
      (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
        heatCauchyPotential_eq_convolution (v 0) (by linarith) x)
  let G_ext : ℝ → E → ℝ := fun s y ↦ G (max 0 (min T s)) y
  have hGext_cont : Continuous (Function.uncurry G_ext) :=
    hG_cont.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      fun p ↦ ⟨⟨le_max_left _ _, max_le (ht0.le.trans ht.2) (min_le_left _ _)⟩, mem_univ _⟩
  have hlim_duhamel : Tendsto (fun δ : ℝ ↦ ∫ s in (0 : ℝ)..t, (heatKernel (t + δ - s) ⋆ G s) x)
      (𝓝[>] 0) (𝓝 (heatDuhamelPotential G t x)) := by
    rw [heatDuhamelPotential_def]; simp_rw [intervalIntegral.integral_of_le ht0.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_G) ?_ ?_
      (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · refine eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
        (intervalIntegrable_heatDuhamelPotential_integrand (T := t) hGext_cont.stronglyMeasurable
          (fun r _ y ↦ hG_bdd _ ⟨le_max_left _ _, max_le (ht0.le.trans ht.2) (min_le_left _ _)⟩ y)
          ⟨ht0.le, le_rfl⟩ (t + δ) x).1.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [show G_ext s = G s from funext fun y ↦ by
            simp only [G_ext, min_eq_right (hs.2.trans ht.2), max_eq_right hs.1.le],
        heatCauchyPotential_eq_convolution (G s) (by linarith [hs.2])]
    · exact eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
        (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ norm_heatKernel_convolution_le
          (by linarith [hs.2]) (ae_of_all _ (hG_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩)) x
    · rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hc : Continuous fun δ : ℝ ↦ heatCauchyPotential (G s) (t + δ - s) x :=
        (continuous_heatCauchyPotential
          (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun y ↦ ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, mem_univ y⟩)
          (hG_bdd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).comp
          (((continuous_const.add continuous_id).sub continuous_const).prodMk continuous_const)
      exact (by simpa [heatCauchyPotential_eq_convolution (G s) (sub_pos.mpr hs.2)] using
          (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)) :
        Tendsto (fun δ : ℝ ↦ heatCauchyPotential (G s) (t + δ - s) x) (𝓝[>] 0)
          (𝓝 ((heatKernel (t - s) ⋆ G s) x))).congr'
        (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦
          heatCauchyPotential_eq_convolution (G s) (by linarith [hs.2]) x)
  have heq_lim := tendsto_nhds_unique (hlim_vt.sub hlim_v0)
    (hlim_duhamel.congr' (eventually_mem_nhdsWithin.mono fun δ hδ ↦ (hdelta δ hδ).symm))
  linarith

end DuhamelRepresentation

section SemilinearRegularityAndCompactness

/-- A bounded Lipschitz map into a normed space is `(1/2)`-Hölder with constant `K + 2 M`. -/
private lemma holderWith_half_of_lipschitz_bdd {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hB : ∀ x, ‖f x‖ ≤ M) (hL : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖) :
    HolderWith (⟨K + 2 * M, by positivity⟩ : ℝ≥0) (1 / 2 : ℝ≥0) f := by
  intro x y; rw [edist_dist, edist_dist]
  have hle : dist (f x) (f y) ≤ (K + 2 * M) * dist x y ^ (1 / 2 : ℝ) := by
    rw [dist_eq_norm, dist_eq_norm]
    by_cases h1 : ‖x - y‖ ≤ 1
    · have hrp : ‖x - y‖ ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x - y)) h1
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      nlinarith [hL x y, mul_le_mul_of_nonneg_left hrp hK,
        mul_nonneg (show 0 ≤ 2 * M by linarith) (rpow_nonneg (norm_nonneg (x - y)) (1 / 2 : ℝ))]
    · push Not at h1
      have hrp : 1 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      have htr : ‖f x - f y‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hB x, hB y])
      nlinarith [mul_nonneg hK (rpow_nonneg (norm_nonneg (x - y)) (1 / 2 : ℝ))]
  let C : ℝ≥0 := ⟨K + 2 * M, by positivity⟩
  have hC : ENNReal.ofReal (K + 2 * M) = (C : ENNReal) := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
      hC, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num])

/-- Shifted Duhamel identity on `[t₀, t₀ + τ]` for a bounded classical solution of
`∂_t u = Δ u + g(u)` on `(0, ∞) × E`. -/
private lemma duhamel_shift_of_semilinear_pde {N : ℕ} {M₀ M_g : ℝ}
    {g : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g)
    (hu_cont : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hu_bdd : ∀ t > 0, ∀ x, |u t x| ≤ M₀) (hu_c2 : ∀ t > 0, ContDiff ℝ 2 (u t))
    (hu_dt : ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_dt_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      deriv (fun s ↦ u s p.2) p.1) (Ioi 0 ×ˢ univ))
    (hpde : ∀ t > 0, ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x + g (u t x))
    {t₀ τ : ℝ} (ht₀ : 0 < t₀) (hτ : 0 < τ) :
    let G_ext : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun s y ↦ g (u (max t₀ (t₀ + s)) y)
    Continuous (Function.uncurry G_ext) ∧ (∀ s y, |G_ext s y| ≤ M_g) ∧
      u (t₀ + τ) = (heatKernel τ ⋆ u t₀) + heatDuhamelPotential G_ext τ := by
  intro G_ext
  have hG_cont : Continuous (Function.uncurry G_ext) :=
    hg_cont.comp (hu_cont.comp_continuous
      ((continuous_const.max (continuous_const.add continuous_fst)).prodMk continuous_snd)
      fun _ ↦ ⟨lt_of_lt_of_le ht₀ (le_max_left _ _), mem_univ _⟩)
  have hG_bdd : ∀ s y, |G_ext s y| ≤ M_g := fun s y ↦
    hg_bdd _ (abs_le.mp (hu_bdd _ (lt_of_lt_of_le ht₀ (le_max_left _ _)) y))
  refine ⟨hG_cont, hG_bdd, funext fun x ↦ ?_⟩
  have hshift : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (t₀ + p.1, p.2) :=
    (continuous_const.add continuous_fst).prodMk continuous_snd
  have hderiv_shift : ∀ s ∈ Ioo 0 τ, ∀ y,
      HasDerivAt (fun r ↦ u (t₀ + r) y) (deriv (fun r ↦ u r y) (t₀ + s)) s := fun s hs y ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
      simpa using (hasDerivAt_const s t₀).fun_add (hasDerivAt_id s)
    exact ((hu_dt (t₀ + s) (by linarith [hs.1]) y).hasDerivAt.comp s hlin).congr_deriv (mul_one _)
  simpa [heatCauchyPotential_eq_convolution (u t₀) hτ x] using
    duhamel_eq_of_classical_pde (T := τ) (M_v := M₀) (M_G := M_g)
      (v := fun s y ↦ u (t₀ + s) y) (G := G_ext)
      (hu_cont.comp hshift.continuousOn fun p hp ↦
        ⟨by change (0 : ℝ) < t₀ + p.1; linarith [hp.1.1], mem_univ _⟩)
      (fun s hs y ↦ hu_bdd (t₀ + s) (by linarith [hs.1]) y)
      hG_cont.continuousOn (fun s _ y ↦ hG_bdd s y)
      (fun s hs ↦ hu_c2 (t₀ + s) (by linarith [hs.1]))
      (fun s hs y ↦ (hderiv_shift s hs y).differentiableAt)
      ((hu_dt_cont.comp hshift.continuousOn fun p hp ↦
        ⟨by change (0 : ℝ) < t₀ + p.1; linarith [hp.1.1], mem_univ _⟩).congr
        fun p hp ↦ (hderiv_shift p.1 hp.1 p.2).deriv)
      (fun s hs y ↦ by
        rw [(hderiv_shift s hs y).deriv, hpde (t₀ + s) (by linarith [hs.1]) y]
        simp [G_ext, max_eq_right (show t₀ ≤ t₀ + s by linarith [hs.1])])
      ⟨hτ.le, le_rfl⟩ x

/-- Uniform spatial gradient bound on `[δ, ∞) × E` for any `δ > 0`. -/
private lemma exists_norm_fderiv_le_of_semilinear_pde_ge (N : ℕ) {M₀ M_g δ : ℝ}
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g) (hδ : 0 < δ) :
    ∃ K > 0, ∀ (g : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      Continuous g → (∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g) →
      ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, |u t x| ≤ M₀) → (∀ t > 0, ContDiff ℝ 2 (u t)) →
      (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        deriv (fun s ↦ u s p.2) p.1) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x + g (u t x)) →
      ∀ t ≥ δ, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ K := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  obtain ⟨Cd, hCd⟩ := exists_norm_fderiv_heatDuhamelPotential_le (E := E) (F := ℝ)
  let τ : ℝ := δ / 2
  have hτ : 0 < τ := half_pos hδ
  refine ⟨max C₁ 0 * τ ^ (-1 / 2 : ℝ) * M₀ + max Cd 0 * M_g * √τ + 1, by positivity,
    fun g u hg_c hg_b hu_c hu_b hu_c2 hu_dt hu_dtc hpde t ht x ↦ ?_⟩
  let t₀ : ℝ := t - τ
  have ht₀ : 0 < t₀ := by dsimp [t₀, τ]; linarith
  obtain ⟨hG_c, hG_b, hu_eq⟩ :=
    duhamel_shift_of_semilinear_pde hg_c hg_b hu_c hu_b hu_c2 hu_dt hu_dtc hpde ht₀ hτ
  rw [show t₀ + τ = t by dsimp [t₀]; ring] at hu_eq
  have hut₀_b : ∀ᵐ y, ‖u t₀ y‖ ≤ M₀ := ae_of_all _ (hu_b t₀ ht₀)
  rw [hu_eq, fderiv_add
    ((contDiff_heatKernel_convolution hτ hut₀_b).differentiable (by simp) x)
    ((contDiff_heatDuhamelPotential hG_c.stronglyMeasurable
      (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hG_b s y) hτ).differentiable one_ne_zero x)]
  have hb1 : ‖fderiv ℝ (heatKernel τ ⋆ u t₀) x‖ ≤ max C₁ 0 * τ ^ (-1 / 2 : ℝ) * M₀ := by
    rw [← norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_heatKernel_convolution_le hτ hut₀_b 1 x).trans
      (mul_le_mul_of_nonneg_right ((by simpa using hC₁ τ hτ : _ ≤ C₁ * τ ^ (-1 / 2 : ℝ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hM₀)
  have hb2 : ‖fderiv ℝ (heatDuhamelPotential (fun s y ↦ g (u (max t₀ (t₀ + s)) y)) τ) x‖ ≤
      max Cd 0 * M_g * √τ :=
    (hCd hG_c.stronglyMeasurable (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hG_b s y) hτ x).trans
      (by gcongr; exact le_max_left _ _)
  linarith [norm_add_le (fderiv ℝ (heatKernel τ ⋆ u t₀) x)
    (fderiv ℝ (heatDuhamelPotential (fun s y ↦ g (u (max t₀ (t₀ + s)) y)) τ) x)]

/-- **Uniform global `C¹` a priori bound for bounded classical solutions** of `∂_t u = Δ u + g(u)`
with `g` Lipschitz: there exists `K > 0` depending only on `N, L, M₀, M_g` such that
`‖fderiv ℝ (u t) x‖ ≤ K` for all `t ≥ 1` and all `x : E`. -/
theorem exists_norm_fderiv_le_of_semilinear_pde (N : ℕ) (L : ℝ≥0) {M₀ M_g : ℝ}
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g) :
    ∃ K > 0, ∀ (g : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      LipschitzWith L g → (∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g) →
      ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, |u t x| ≤ M₀) → (∀ t > 0, ContDiff ℝ 2 (u t)) →
      (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        deriv (fun s ↦ u s p.2) p.1) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x + g (u t x)) →
      ∀ t ≥ 1, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_le_of_semilinear_pde_ge N hM₀ hMg zero_lt_one
  exact ⟨K, hK0, fun g u hg_lip ↦ hK g u hg_lip.continuous⟩

/-- Interpolation bound for time increments of `fderiv` from uniform Hessian and `∂_t` bounds. -/
private lemma norm_fderiv_time_sub_le {N : ℕ} {M₂ M_dt : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} (hM₂ : 0 ≤ M₂) (hMdt : 0 ≤ M_dt)
    (hu_c2 : ∀ t ≥ 1, ContDiff ℝ 2 (u t))
    (hu_d2 : ∀ t ≥ 1, ∀ x, ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ M₂)
    (hu_dt : ∀ t ≥ 1, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_dtb : ∀ t ≥ 1, ∀ x, |deriv (fun s ↦ u s x) t| ≤ M_dt)
    {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (x : EuclideanSpace ℝ (Fin N)) :
    ‖fderiv ℝ (u t₁) x - fderiv ℝ (u t₂) x‖ ≤ (2 * M_dt + 2 * M₂) * √|t₁ - t₂| := by
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · simp
  set h : ℝ := √|t₁ - t₂|
  have hh : 0 < h := sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hne))
  have htime : ∀ y, |u t₁ y - u t₂ y| ≤ M_dt * h ^ 2 := fun y ↦ by
    rw [sq_sqrt (abs_nonneg _)]
    simpa [Real.norm_eq_abs] using (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun s ↦ u s y) (fun s hs ↦ hu_dt s hs y) (fun s hs ↦ hu_dtb s hs y) ht₂ ht₁
  have htaylor : ∀ t ≥ 1, ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 →
      |u t (x + h • v) - u t x - h * fderiv ℝ (u t) x v| ≤ M₂ * h ^ 2 := fun t ht v hv ↦ by
    let φ : ℝ → ℝ := fun r ↦ u t (x + r • v) - r * fderiv ℝ (u t) x v
    have hφd : ∀ r, HasDerivAt φ (fderiv ℝ (u t) (x + r • v) v - fderiv ℝ (u t) x v) r := fun r ↦ by
      have hu' := ((hu_c2 t ht).differentiable (by norm_num) (x + r • v)).hasFDerivAt
      simpa [φ] using (hu'.comp_hasDerivAt r
        (by simpa using (hasDerivAt_const r x).fun_add ((hasDerivAt_id r).smul_const v))).fun_sub
        ((hasDerivAt_id r).mul_const _)
    have hmvt := (convex_Icc 0 h).norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ (hφd r).differentiableAt) (fun r hr ↦ by
        rw [(hφd r).deriv, Real.norm_eq_abs]
        have hlip : ‖fderiv ℝ (u t) (x + r • v) - fderiv ℝ (u t) x‖ ≤ M₂ * ‖(x + r • v) - x‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ ((hu_c2 t ht).fderiv_right
              (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero z)
            (fun z _ ↦ by
              have := hu_d2 t ht z; rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv])
            (mem_univ _) (mem_univ _)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1, hv, mul_one] at hlip
        exact (by simpa [sub_apply, hv] using
            (fderiv ℝ (u t) (x + r • v) - fderiv ℝ (u t) x).le_opNorm v :
          |fderiv ℝ (u t) (x + r • v) v - fderiv ℝ (u t) x v| ≤ _).trans
          (hlip.trans (mul_le_mul_of_nonneg_left hr.2 hM₂))) ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩
    rw [sub_right_comm]; simpa [φ, Real.norm_eq_abs, abs_of_nonneg hh.le, sq, mul_assoc] using hmvt
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : EuclideanSpace ℝ (Fin N) := ‖v‖⁻¹ • v
  have hnw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hdiff : h * |(fderiv ℝ (u t₁) x - fderiv ℝ (u t₂) x) w| ≤ (2 * M_dt + 2 * M₂) * h ^ 2 := by
    set a₁ := u t₁ (x + h • w) - u t₁ x - h * fderiv ℝ (u t₁) x w
    set a₂ := u t₂ (x + h • w) - u t₂ x - h * fderiv ℝ (u t₂) x w
    set b₁ := u t₁ (x + h • w) - u t₂ (x + h • w); set b₂ := u t₁ x - u t₂ x
    have htr : h * |(fderiv ℝ (u t₁) x - fderiv ℝ (u t₂) x) w| ≤ |a₂| + |a₁| + |b₁| + |b₂| := by
      rw [sub_apply, ← abs_of_pos hh, ← abs_mul,
        show h * (fderiv ℝ (u t₁) x w - fderiv ℝ (u t₂) x w) = (a₂ - a₁) + (b₁ - b₂) by
          dsimp [a₁, a₂, b₁, b₂]; ring]
      linarith [abs_add_le (a₂ - a₁) (b₁ - b₂), abs_sub a₂ a₁, abs_sub b₁ b₂]
    linarith [htaylor t₁ ht₁ w hnw, htaylor t₂ ht₂ w hnw, htime (x + h • w), htime x]
  have hscale : (fderiv ℝ (u t₁) x - fderiv ℝ (u t₂) x) v =
      ‖v‖ * (fderiv ℝ (u t₁) x - fderiv ℝ (u t₂) x) w := by
    conv_lhs =>
      rw [show v = ‖v‖ • w by simp [w, smul_smul, mul_inv_cancel₀ hnv.ne'], map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_pos hnv]
  nlinarith [show |(fderiv ℝ (u t₁) x - fderiv ℝ (u t₂) x) w| ≤ (2 * M_dt + 2 * M₂) * h by
    nlinarith [hdiff]]

/-- **Uniform `C²` and parabolic Hölder a priori bounds** for bounded classical solutions of
`∂_t u = Δ u + g(u)` on `(0, ∞) × E` with `LipschitzWith L g`. -/
theorem exists_c2_holder_bounds_of_semilinear_pde (N : ℕ) (L : ℝ≥0) {M₀ M_g : ℝ}
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g) :
    ∃ K > 0, ∀ (g : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      LipschitzWith L g → (∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g) →
      ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, |u t x| ≤ M₀) → (∀ t > 0, ContDiff ℝ 2 (u t)) →
      (∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t) →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        deriv (fun s ↦ u s p.2) p.1) (Ioi 0 ×ˢ univ) →
      (∀ t > 0, ∀ x, deriv (fun s ↦ u s x) t = Δ (u t) x + g (u t x)) →
      (∀ t ≥ 1, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ K ∧
        |deriv (fun s ↦ u s x) t| ≤ K) ∧
      (∀ t₁ ≥ 1, ∀ t₂ ≥ 1, ∀ x y,
        |u t₁ x - u t₂ y| ≤ K * (‖x - y‖ + |t₁ - t₂|) ∧
        ‖fderiv ℝ (u t₁) x - fderiv ℝ (u t₂) y‖ ≤ K * (‖x - y‖ + √|t₁ - t₂|) ∧
        ‖iteratedFDeriv ℝ 2 (u t₁) x - iteratedFDeriv ℝ 2 (u t₂) y‖ ≤
          K * (‖x - y‖ ^ (1 / 2 : ℝ) + |t₁ - t₂| ^ (1 / 4 : ℝ))) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨K₁, hK₁0, hK₁⟩ :=
    exists_norm_fderiv_le_of_semilinear_pde_ge N hM₀ hMg (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C₂, hC₂⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  obtain ⟨C₃, hC₃⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 3
  obtain ⟨Ckt, hCkt0, hCkt⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le (E := E) 2
      (α := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨Cd2, hCd2⟩ := exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le (E := E) (F := ℝ)
    (α := (1 / 2 : ℝ≥0)) (by norm_num)
  obtain ⟨Chs, hChs⟩ := exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential (E := E) (F := ℝ)
    (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  obtain ⟨Cht, hCht⟩ := exists_holderOnWith_iteratedFDeriv_two_heatDuhamelPotential (E := E)
    (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  let Hu : ℝ≥0 := ⟨K₁ + 2 * M₀, by positivity⟩
  let Hg : ℝ≥0 := ⟨(L : ℝ) * K₁ + 2 * M_g, by positivity⟩
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hquarter : (((1 / 2 : ℝ≥0) / 2 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  set M₂ : ℝ := max C₂ 0 * (1 / 2 : ℝ) ^ (-(2 : ℝ) / 2) * M₀ +
    max Cd2 0 * (Hg : ℝ) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) / 2)
  set Mdt : ℝ := (finrank ℝ E : ℝ) * M₂ + M_g
  set Hs : ℝ := (max C₃ 0 * (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) * M₀ +
    2 * (max C₂ 0 * (1 / 2 : ℝ) ^ (-(2 : ℝ) / 2) * M₀)) + (Chs : ℝ) * (Hg : ℝ)
  set Ht : ℝ := (Hu : ℝ) * Ckt * (1 / 2 : ℝ) ^ (((1 / 2 : ℝ) - 2 - 2) / 2) +
    (Cht : ℝ) * (Hg : ℝ) + 2 * M₂ * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hM₂0 : 0 ≤ M₂ := by positivity
  have hMdt0 : 0 ≤ Mdt := by positivity
  have hHs0 : 0 ≤ Hs := by positivity
  have hHt0 : 0 ≤ Ht := by positivity
  set K : ℝ := K₁ + M₂ + Mdt + (2 * Mdt + 2 * M₂) + Hs + Ht + 1
  refine ⟨K, by positivity, fun g u hg_lip hg_b hu_c hu_b hu_c2 hu_dt hu_dtc hpde ↦ ?_⟩
  have hK₁_u := hK₁ g u hg_lip.continuous hg_b hu_c hu_b hu_c2 hu_dt hu_dtc hpde
  have hu_lip : ∀ t ≥ (1 / 2 : ℝ), ∀ x y, |u t x - u t y| ≤ K₁ * ‖x - y‖ := fun t ht x y ↦ by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hu_c2 t (by linarith)).differentiable (by norm_num) z)
      (fun z _ ↦ hK₁_u t ht z) (mem_univ y) (mem_univ x)
  have hu_hol : ∀ t ≥ (1 / 2 : ℝ), HolderWith Hu (1 / 2 : ℝ≥0) (u t) := fun t ht ↦
    holderWith_half_of_lipschitz_bdd hK₁0.le hM₀
      (fun x ↦ by simpa [Real.norm_eq_abs] using hu_b t (by linarith) x)
      (fun x y ↦ by simpa [Real.norm_eq_abs] using hu_lip t ht x y)
  have hg_hol : ∀ t ≥ (1 / 2 : ℝ), HolderWith Hg (1 / 2 : ℝ≥0) (fun x ↦ g (u t x)) := fun t ht ↦
    holderWith_half_of_lipschitz_bdd (by positivity) hMg
      (fun x ↦ by simpa [Real.norm_eq_abs] using hg_b _ (abs_le.mp (hu_b t (by linarith) x)))
      (fun x y ↦ by
        have h1 := hg_lip.dist_le_mul (u t x) (u t y); rw [Real.dist_eq, Real.dist_eq] at h1
        simpa [Real.norm_eq_abs, mul_assoc] using
          h1.trans (mul_le_mul_of_nonneg_left (hu_lip t ht x y) L.coe_nonneg))
  have hd2_split : ∀ {t₀ τ : ℝ}, (1 / 2 : ℝ) ≤ t₀ → 0 < τ →
      let G_ext : ℝ → E → ℝ := fun s y ↦ g (u (max t₀ (t₀ + s)) y)
      Continuous (Function.uncurry G_ext) ∧ (∀ s y, |G_ext s y| ≤ M_g) ∧
        ∀ x, iteratedFDeriv ℝ 2 (u (t₀ + τ)) x =
          iteratedFDeriv ℝ 2 (heatKernel τ ⋆ u t₀) x +
          iteratedFDeriv ℝ 2 (heatDuhamelPotential G_ext τ) x := by
    intro t₀ τ ht₀ hτ G_ext
    obtain ⟨hG_c, hG_b, hu_eq⟩ := duhamel_shift_of_semilinear_pde hg_lip.continuous hg_b hu_c
      hu_b hu_c2 hu_dt hu_dtc hpde (by linarith : 0 < t₀) hτ
    refine ⟨hG_c, hG_b, fun x ↦ ?_⟩
    rw [hu_eq]
    exact congrFun (iteratedFDeriv_add
      ((contDiff_heatKernel_convolution hτ
        (ae_of_all _ (hu_b t₀ (by linarith)))).of_le (by simp))
      (contDiff_heatDuhamelPotential_of_holderWith hG_c.stronglyMeasurable
        (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hG_b s y)
        (ae_of_all _ fun s ↦ hg_hol _ (ht₀.trans (le_max_left _ _))) (by norm_num) hτ)) x
  have hconv_d2 : ∀ {t₀ : ℝ}, (1 / 2 : ℝ) ≤ t₀ → ∀ z,
      ‖iteratedFDeriv ℝ 2 (heatKernel (1 / 2) ⋆ u t₀) z‖ ≤
        max C₂ 0 * (1 / 2 : ℝ) ^ (-(2 : ℝ) / 2) * M₀ := fun {t₀} ht₀ z ↦
    (norm_iteratedFDeriv_heatKernel_convolution_le (by norm_num)
      (ae_of_all _ (hu_b t₀ (by linarith))) 2 z).trans
      (mul_le_mul_of_nonneg_right ((by simpa using hC₂ (1 / 2) (by norm_num) :
        _ ≤ C₂ * (1 / 2 : ℝ) ^ (-(2 : ℝ) / 2)).trans (by gcongr; exact le_max_left _ _)) hM₀)
  have hd2_bdd : ∀ t ≥ 1, ∀ x, ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ M₂ := fun t ht x ↦ by
    let t₀ : ℝ := t - 1 / 2
    have ht₀ : (1 / 2 : ℝ) ≤ t₀ := by dsimp [t₀]; linarith
    obtain ⟨hG_c, hG_b, heq⟩ := hd2_split ht₀ (by norm_num : (0 : ℝ) < 1 / 2)
    have hx := heq x; rw [show t₀ + 1 / 2 = t by dsimp [t₀]; ring] at hx; rw [hx]
    have hb2 := hCd2 hG_c.stronglyMeasurable (ae_of_all _ fun s ↦ ae_of_all _ fun y ↦ hG_b s y)
      (ae_of_all _ fun s ↦ hg_hol _ (ht₀.trans (le_max_left _ _))) (by norm_num : (0 : ℝ) < 1 / 2) x
    rw [hhalf] at hb2
    exact (norm_add_le _ _).trans (add_le_add (hconv_d2 ht₀ x) (hb2.trans (by
      gcongr; exact le_max_left _ _)))
  have hdt_bdd : ∀ t ≥ 1, ∀ x, |deriv (fun s ↦ u s x) t| ≤ Mdt := fun t ht x ↦ by
    rw [hpde t (by linarith) x]
    have hlap : |Δ (u t) x| ≤ (finrank ℝ E : ℝ) * M₂ := by
      rw [← Real.norm_eq_abs]; refine (norm_laplacian_le (u t) x).trans ?_
      rw [show ‖fderiv ℝ (fderiv ℝ (u t)) x‖ = ‖iteratedFDeriv ℝ 2 (u t) x‖ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]]
      exact mul_le_mul_of_nonneg_left (hd2_bdd t ht x) (Nat.cast_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hlap (hg_b _ (abs_le.mp (hu_b t (by linarith) x))))
  have hd2_space : ∀ t ≥ 1, ∀ x y,
      ‖iteratedFDeriv ℝ 2 (u t) x - iteratedFDeriv ℝ 2 (u t) y‖ ≤
        Hs * ‖x - y‖ ^ (1 / 2 : ℝ) := fun t ht x y ↦ by
    let t₀ : ℝ := t - 1 / 2
    have ht₀ : (1 / 2 : ℝ) ≤ t₀ := by dsimp [t₀]; linarith
    obtain ⟨hG_c, hG_b, heq⟩ := hd2_split ht₀ (by norm_num : (0 : ℝ) < 1 / 2)
    have hx := heq x; have hy := heq y
    rw [show t₀ + 1 / 2 = t by dsimp [t₀]; ring] at hx hy; rw [hx, hy, add_sub_add_comm]
    have hK_hol : HolderWith (⟨max C₃ 0 * (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) * M₀ +
        2 * (max C₂ 0 * (1 / 2 : ℝ) ^ (-(2 : ℝ) / 2) * M₀), by positivity⟩ : ℝ≥0) (1 / 2 : ℝ≥0)
        (iteratedFDeriv ℝ 2 (heatKernel (1 / 2) ⋆ u t₀)) :=
      holderWith_half_of_lipschitz_bdd (by positivity) (by positivity) (hconv_d2 ht₀) fun a b ↦
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ ((contDiff_heatKernel_convolution (by norm_num)
              (ae_of_all _ (hu_b t₀ (by linarith)))).of_le
            (by simp : (3 : WithTop ℕ∞) ≤ ∞)).differentiable_iteratedFDeriv
            (by norm_num : ((2 : ℕ) : WithTop ℕ∞) < 3) z)
          (fun z _ ↦ by
            rw [norm_fderiv_iteratedFDeriv]
            exact (norm_iteratedFDeriv_heatKernel_convolution_le (by norm_num)
              (ae_of_all _ (hu_b t₀ (by linarith))) 3 z).trans
              (mul_le_mul_of_nonneg_right ((by simpa using hC₃ (1 / 2) (by norm_num) :
                _ ≤ C₃ * (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2)).trans (by gcongr; exact le_max_left _ _))
                hM₀)) (mem_univ b) (mem_univ a)
    have h1 := hK_hol.dist_le x y
    have h2 := (hChs hG_c.stronglyMeasurable (ae_of_all _ fun s ↦ ae_of_all _ fun z ↦ hG_b s z)
      (ae_of_all _ fun s ↦ hg_hol _ (ht₀.trans (le_max_left _ _)))
      (by norm_num : (0 : ℝ) < 1 / 2)).dist_le x y
    rw [dist_eq_norm, dist_eq_norm, hhalf] at h1 h2; simp only [NNReal.coe_mul] at h2
    have h1' : ‖iteratedFDeriv ℝ 2 (heatKernel (1 / 2) ⋆ u t₀) x -
        iteratedFDeriv ℝ 2 (heatKernel (1 / 2) ⋆ u t₀) y‖ ≤
        (max C₃ 0 * (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) * M₀ +
          2 * (max C₂ 0 * (1 / 2 : ℝ) ^ (-(2 : ℝ) / 2) * M₀)) * ‖x - y‖ ^ (1 / 2 : ℝ) := h1
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1' h2)
      _ = Hs * ‖x - y‖ ^ (1 / 2 : ℝ) := by dsimp only [Hs]; ring
  have hd2_time : ∀ t₁ ≥ 1, ∀ t₂ ≥ 1, ∀ x,
      ‖iteratedFDeriv ℝ 2 (u t₁) x - iteratedFDeriv ℝ 2 (u t₂) x‖ ≤
        Ht * |t₁ - t₂| ^ (1 / 4 : ℝ) := by
    have hord : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → ∀ x,
        ‖iteratedFDeriv ℝ 2 (u b) x - iteratedFDeriv ℝ 2 (u a) x‖ ≤
          Ht * (b - a) ^ (1 / 4 : ℝ) := fun {a b} ha hab x ↦ by
      by_cases hsmall : b - a ≤ 1 / 2
      · let t₀ : ℝ := a - 1 / 2
        have ht₀ : (1 / 2 : ℝ) ≤ t₀ := by dsimp [t₀]; linarith
        obtain ⟨hG_c, hG_b, ha_eq⟩ := hd2_split ht₀ (by norm_num : (0 : ℝ) < 1 / 2)
        obtain ⟨-, -, hb_eq⟩ := hd2_split ht₀ (by dsimp [t₀]; linarith : 0 < b - t₀)
        have hax := ha_eq x; have hbx := hb_eq x
        rw [show t₀ + 1 / 2 = a by dsimp [t₀]; ring] at hax
        rw [show t₀ + (b - t₀) = b by ring] at hbx; rw [hbx, hax, add_sub_add_comm]
        have hK_diff : ‖iteratedFDeriv ℝ 2 (heatKernel (b - t₀) ⋆ u t₀) x -
            iteratedFDeriv ℝ 2 (heatKernel (1 / 2) ⋆ u t₀) x‖ ≤
            (Hu : ℝ) * Ckt * (1 / 2 : ℝ) ^ (((1 / 2 : ℝ) - 2 - 2) / 2) * (b - a) ^ (1 / 4 : ℝ) := by
          have h1 := norm_iteratedFDeriv_heatKernel_convolution_sub_le_of_holderWith
            (by norm_num : (0 : ℝ) < 1 / 2) (by dsimp [t₀]; linarith : 0 < b - t₀)
            (ae_of_all _ (hu_b t₀ (by linarith))) (hu_hol t₀ ht₀) two_ne_zero x
          rw [hhalf] at h1
          have h2 := hCkt (1 / 2) (b - t₀) (by norm_num) (by dsimp [t₀]; linarith)
            (by dsimp [t₀]; linarith)
          rw [show b - t₀ - 1 / 2 = b - a by dsimp [t₀]; ring] at h2
          simp only [Nat.cast_ofNat] at h2
          have hrp : b - a ≤ (b - a) ^ (1 / 4 : ℝ) := by
            simpa using Real.rpow_le_rpow_of_exponent_ge' (sub_nonneg.mpr hab) (by linarith)
              (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          exact (h1.trans (mul_le_mul_of_nonneg_left h2 Hu.coe_nonneg)).trans
            (by rw [show (Hu : ℝ) * (Ckt * (b - a) * (1 / 2 : ℝ) ^ (((1 / 2 : ℝ) - 2 - 2) / 2)) =
              (Hu : ℝ) * Ckt * (1 / 2 : ℝ) ^ (((1 / 2 : ℝ) - 2 - 2) / 2) * (b - a) by ring]
                exact mul_le_mul_of_nonneg_left hrp (by positivity))
        have hD_diff : ‖iteratedFDeriv ℝ 2
            (heatDuhamelPotential (fun s y ↦ g (u (max t₀ (t₀ + s)) y)) (b - t₀)) x -
            iteratedFDeriv ℝ 2
            (heatDuhamelPotential (fun s y ↦ g (u (max t₀ (t₀ + s)) y)) (1 / 2)) x‖ ≤
            (Cht : ℝ) * (Hg : ℝ) * (b - a) ^ (1 / 4 : ℝ) := by
          have h1 := (hCht (T := 1) hG_c.stronglyMeasurable
            (ae_of_all _ fun s ↦ ae_of_all _ fun z ↦ hG_b s z)
            (ae_of_all _ fun s ↦ hg_hol _ (ht₀.trans (le_max_left _ _))) x).dist_le
            (show b - t₀ ∈ Icc 0 1 by dsimp [t₀]; exact ⟨by linarith, by linarith⟩)
            (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
          rw [dist_eq_norm, Real.dist_eq, show b - t₀ - 1 / 2 = b - a by dsimp [t₀]; ring,
            abs_of_nonneg (sub_nonneg.mpr hab), hquarter, NNReal.coe_mul] at h1
          exact h1
        have : 0 ≤ 2 * M₂ * (2 : ℝ) ^ (1 / 4 : ℝ) * (b - a) ^ (1 / 4 : ℝ) := by positivity
        dsimp only [Ht]; linarith [(norm_add_le _ _).trans (add_le_add hK_diff hD_diff)]
      · push Not at hsmall
        have h1 : 1 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (b - a) ^ (1 / 4 : ℝ) := by
          rw [← mul_rpow (by norm_num) (sub_nonneg.mpr hab)]
          exact Real.one_le_rpow (by linarith) (by norm_num)
        have htr : ‖iteratedFDeriv ℝ 2 (u b) x - iteratedFDeriv ℝ 2 (u a) x‖ ≤ 2 * M₂ :=
          (norm_sub_le _ _).trans (by linarith [hd2_bdd b (ha.trans hab) x, hd2_bdd a ha x])
        have : 0 ≤ ((Hu : ℝ) * Ckt * (1 / 2 : ℝ) ^ (((1 / 2 : ℝ) - 2 - 2) / 2) +
            (Cht : ℝ) * (Hg : ℝ)) * (b - a) ^ (1 / 4 : ℝ) := by positivity
        dsimp only [Ht]; nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * M₂ by linarith)]
    intro t₁ ht₁ t₂ ht₂ x
    rcases le_total t₁ t₂ with hle | hle
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord ht₁ hle x
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord ht₂ hle x
  refine ⟨fun t ht x ↦ ⟨(hK₁_u t (by linarith) x).trans (by dsimp [K]; linarith),
      (hd2_bdd t ht x).trans (by dsimp [K]; linarith),
      (hdt_bdd t ht x).trans (by dsimp [K]; linarith)⟩,
    fun t₁ ht₁ t₂ ht₂ x y ↦ ?_⟩
  have hcomb : ∀ {a b c d C : ℝ}, a ≤ C → b ≤ C → 0 ≤ c → 0 ≤ d → a * c + b * d ≤ C * (c + d) :=
    fun ha hb hc hd ↦ by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right ha hc)
        (mul_le_mul_of_nonneg_right hb hd)
  refine ⟨?_, ?_, ?_⟩
  · have ht' : |u t₁ y - u t₂ y| ≤ Mdt * |t₁ - t₂| := by
      simpa [Real.norm_eq_abs] using (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f := fun s ↦ u s y) (fun s hs ↦ hu_dt s (by linarith [mem_Ici.mp hs]) y)
        (fun s hs ↦ hdt_bdd s hs y) ht₂ ht₁
    exact (((by simpa [sub_add_sub_cancel] using abs_add_le (u t₁ x - u t₁ y) (u t₁ y - u t₂ y) :
      |u t₁ x - u t₂ y| ≤ _)).trans (add_le_add (hu_lip t₁ (by linarith) x y) ht')).trans
      (hcomb (by dsimp [K]; linarith) (by dsimp [K]; linarith) (norm_nonneg _) (abs_nonneg _))
  · have hs : ‖fderiv ℝ (u t₁) x - fderiv ℝ (u t₁) y‖ ≤ M₂ * ‖x - y‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ ((hu_c2 t₁ (by linarith)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero z)
        (fun z _ ↦ by
          have := hd2_bdd t₁ ht₁ z; rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv])
        (mem_univ y) (mem_univ x)
    exact ((norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (u t₁) x) (fderiv ℝ (u t₁) y)
      (fderiv ℝ (u t₂) y)).trans (add_le_add hs (norm_fderiv_time_sub_le hM₂0 hMdt0
      (fun s hs ↦ hu_c2 s (by linarith)) hd2_bdd (fun s hs z ↦ hu_dt s (by linarith) z)
      hdt_bdd ht₁ ht₂ y))).trans
      (hcomb (by dsimp [K]; linarith) (by dsimp [K]; linarith) (norm_nonneg _) (sqrt_nonneg _))
  · exact ((norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ 2 (u t₁) x)
      (iteratedFDeriv ℝ 2 (u t₁) y) (iteratedFDeriv ℝ 2 (u t₂) y)).trans
      (add_le_add (hd2_space t₁ ht₁ x y) (hd2_time t₁ ht₁ t₂ ht₂ y))).trans
      (hcomb (by dsimp [K]; linarith) (by dsimp [K]; linarith) (by positivity) (by positivity))

/-- Compact superset of the closed ball of radius `K` in `E [×2]→L[ℝ] ℝ`. -/
private lemma exists_isCompact_of_norm_le_cmm2 {N : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    ∃ Q : Set (ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin N)) ℝ),
      IsCompact Q ∧ ∀ B, ‖B‖ ≤ K → B ∈ Q := by
  let E := EuclideanSpace ℝ (Fin N)
  let e1 := continuousMultilinearCurryFin1 ℝ E ℝ
  let eL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ
  let c1 := e1.symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨(fun A : E →L[ℝ] E →L[ℝ] ℝ ↦ eL.symm (c1.comp A)) '' closedBall 0 K,
    (isCompact_closedBall _ _).image
      (eL.symm.continuous.comp (ContinuousLinearMap.compL ℝ E _ _ c1).continuous),
    fun B hB ↦ ⟨e1.toLinearIsometry.toContinuousLinearMap.comp (eL B), ?_, ?_⟩⟩
  · rw [mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
    change ‖e1 (eL B v)‖ ≤ _; rw [e1.norm_map]
    exact ((eL B).le_opNorm v).trans (by
      rw [eL.norm_map]; exact mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  · have hcomp : c1.comp (e1.toLinearIsometry.toContinuousLinearMap.comp (eL B)) = eL B := by
      ext v m; simp [c1, e1]
    exact (congrArg eL.symm hcomp).trans (eL.symm_apply_apply B)

/-- Continuous linear map extracting the Laplacian from `iteratedFDeriv ℝ 2`. -/
private def laplacianOfD2 (N : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin N)) ℝ →L[ℝ] ℝ :=
  ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin N)) ℝ
    ![stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N)) i,
      stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N)) i]

private lemma laplacianOfD2_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    laplacianOfD2 N (iteratedFDeriv ℝ 2 u z) = Δ u z := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N)))) z]
  simp [laplacianOfD2]

/-- Upgrade locally uniform convergence of `f_k, D f_k, D² f_k` to `ContDiff ℝ 2` of the limit. -/
private lemma contDiff_two_of_tendstoLocallyUniformly {N : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {D1 : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)}
    {D2 : EuclideanSpace ℝ (Fin N) →
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin N)) ℝ}
    (hf_c2 : ∀ k, ContDiff ℝ 2 (f k)) (hD2_c : Continuous D2)
    (hlim0 : TendstoLocallyUniformly f ψ atTop)
    (hlim1 : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (f k)) D1 atTop)
    (hlim2 : TendstoLocallyUniformly (fun k ↦ iteratedFDeriv ℝ 2 (f k)) D2 atTop) :
    ContDiff ℝ 2 ψ ∧ fderiv ℝ ψ = D1 ∧ iteratedFDeriv ℝ 2 ψ = D2 := by
  let E := EuclideanSpace ℝ (Fin N)
  have hfd1 : ∀ z, HasFDerivAt ψ (D1 z) z := fun z ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ (tendstoLocallyUniformlyOn_univ.mpr hlim1)
      (fun k y _ ↦ ((hf_c2 k).differentiable (by norm_num) y).hasFDerivAt)
      (fun y _ ↦ hlim0.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)) (mem_univ z)
  have hψ_fd : fderiv ℝ ψ = D1 := funext fun z ↦ (hfd1 z).fderiv
  let e1 := continuousMultilinearCurryFin1 ℝ E ℝ
  let eL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ
  have h1_eq : ∀ (h : E → ℝ) (z : E), e1.symm (fderiv ℝ h z) = iteratedFDeriv ℝ 1 h z := by
    intro h z; ext m; simp [e1, iteratedFDeriv_one_apply]
  have hlim_it1 : TendstoLocallyUniformly (fun k z ↦ iteratedFDeriv ℝ 1 (f k) z)
      (fun z ↦ e1.symm (D1 z)) atTop :=
    (e1.symm.isometry.uniformContinuous.comp_tendstoLocallyUniformly hlim1).congr
      (fun k z ↦ h1_eq (f k) z)
  have hlim_fit1 : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (iteratedFDeriv ℝ 1 (f k)) z)
      (fun z ↦ eL (D2 z)) atTop :=
    (eL.isometry.uniformContinuous.comp_tendstoLocallyUniformly hlim2).congr fun k z ↦ by
      change eL (iteratedFDeriv ℝ 2 (f k) z) = fderiv ℝ (iteratedFDeriv ℝ 1 (f k)) z
      rw [iteratedFDeriv_succ_eq_comp_left]; simp [eL]
  have hfd2 : ∀ z, HasFDerivAt (fun y ↦ e1.symm (D1 y)) (eL (D2 z)) z := fun z ↦
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
      (tendstoLocallyUniformlyOn_univ.mpr hlim_fit1)
      (fun k y _ ↦ ((hf_c2 k).differentiable_iteratedFDeriv (by norm_num) y).hasFDerivAt)
      (fun y _ ↦ hlim_it1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)) (mem_univ z)
  have hψ_d2 : iteratedFDeriv ℝ 2 ψ = D2 := funext fun z ↦ by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      show iteratedFDeriv ℝ 1 ψ = fun y ↦ e1.symm (D1 y) from
        funext fun y ↦ by rw [← hψ_fd, ← h1_eq ψ y],
      (hfd2 z).fderiv, eL.symm_apply_apply]
  refine ⟨?_, hψ_fd, hψ_d2⟩
  change ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) ψ
  rw [contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hfd1 z).differentiableAt, by simp, ?_⟩
  rw [hψ_fd]; change ContDiff ℝ 1 D1; rw [contDiff_one_iff_fderiv]
  let e1CLM := e1.toLinearIsometry.toContinuousLinearMap
  have hD1_fd : ∀ z, HasFDerivAt D1 (e1CLM.comp (eL (D2 z))) z := fun z ↦ by
    simpa [e1CLM, Function.comp_def] using e1CLM.hasFDerivAt.comp z (hfd2 z)
  refine ⟨fun z ↦ (hD1_fd z).differentiableAt, ?_⟩
  rw [show fderiv ℝ D1 = fun z ↦ e1CLM.comp (eL (D2 z)) from funext fun z ↦ (hD1_fd z).fderiv]
  exact (ContinuousLinearMap.compL ℝ E _ _ e1CLM).continuous.comp (eL.continuous.comp hD2_c)

/-- **Extraction of entire bounded classical `C^{2;1}` limit solutions** along space-time shifts
`(t, x) ↦ u_n(t_n + t, x_n + M_n x)` with `t_n → ∞` and orthogonal frames `M_n ∈ E ≃ₗᵢ[ℝ] E`. -/
theorem exists_subseq_tendsto_entire_C21_of_semilinear_pde {N : ℕ} {L : ℝ≥0} {M₀ M_g : ℝ}
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g)
    {g : ℝ → ℝ} (hg_lip : LipschitzWith L g) (hg_bdd : ∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ∀ n, ContinuousOn (Function.uncurry (u n)) (Ioi 0 ×ˢ univ))
    (hu_bdd : ∀ n, ∀ t > 0, ∀ x, |u n t x| ≤ M₀)
    (hu_c2 : ∀ n, ∀ t > 0, ContDiff ℝ 2 (u n t))
    (hu_dt : ∀ n, ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u n s x) t)
    (hu_dt_cont : ∀ n, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      deriv (fun s ↦ u n s p.2) p.1) (Ioi 0 ×ˢ univ))
    (hpde : ∀ n, ∀ t > 0, ∀ x, deriv (fun s ↦ u n s x) t = Δ (u n t) x + g (u n t x))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (x : ℕ → EuclideanSpace ℝ (Fin N))
    (M : ℕ → EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    ∃ (φ : ℕ → ℕ) (u_inf : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      StrictMono φ ∧ Continuous (Function.uncurry u_inf) ∧ (∀ s z, |u_inf s z| ≤ M₀) ∧
      (∀ s, ContDiff ℝ 2 (u_inf s)) ∧ (∀ s z, DifferentiableAt ℝ (fun r ↦ u_inf r z) s) ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ deriv (fun r ↦ u_inf r p.2) p.1) ∧
      (∀ s z, deriv (fun r ↦ u_inf r z) s = Δ (u_inf s) z + g (u_inf s z)) ∧
      (∀ K : Set (ℝ × EuclideanSpace ℝ (Fin N)), IsCompact K →
        TendstoUniformlyOn (fun k p ↦ u (φ k) (t (φ k) + p.1) (x (φ k) + M (φ k) p.2))
          (Function.uncurry u_inf) atTop K ∧
        TendstoUniformlyOn (fun k p ↦
          fderiv ℝ (fun z ↦ u (φ k) (t (φ k) + p.1) (x (φ k) + M (φ k) z)) p.2)
          (fun p ↦ fderiv ℝ (u_inf p.1) p.2) atTop K ∧
        TendstoUniformlyOn (fun k p ↦
          iteratedFDeriv ℝ 2 (fun z ↦ u (φ k) (t (φ k) + p.1) (x (φ k) + M (φ k) z)) p.2)
          (fun p ↦ iteratedFDeriv ℝ 2 (u_inf p.1) p.2) atTop K ∧
        TendstoUniformlyOn (fun k p ↦
          deriv (fun r ↦ u (φ k) (t (φ k) + r) (x (φ k) + M (φ k) p.2)) p.1)
          (fun p ↦ deriv (fun r ↦ u_inf r p.2) p.1) atTop K) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Y := ℝ × (E →L[ℝ] ℝ) × ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ
  obtain ⟨K, hK0, hK⟩ := exists_c2_holder_bounds_of_semilinear_pde N L hM₀ hMg
  let w : ℕ → ℝ → E → ℝ := fun n s z ↦ u n s (x n + M n z)
  have hw_pde : ∀ n, ∀ s > 0, ∀ z, deriv (fun r ↦ w n r z) s = Δ (w n s) z + g (w n s z) := by
    intro n s hs z
    let e : E ≃ᵃⁱ[ℝ] E := (M n).toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (x n))
    have he : ∀ y, e y = x n + M n y := fun y ↦ by simp [e, vadd_eq_add, add_comm]
    rw [show w n s = u n s ∘ e from funext fun y ↦ by simp [w, he],
      TauCeti.laplacian_comp_affineIsometryEquiv_right e (u n s),
      Function.comp_apply, Function.comp_apply, he]
    exact hpde n s hs _
  have hw_props : ∀ n,
      (∀ s ≥ 1, ∀ z, ‖fderiv ℝ (w n s) z‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 (w n s) z‖ ≤ K ∧
        |deriv (fun r ↦ w n r z) s| ≤ K) ∧
      (∀ s₁ ≥ 1, ∀ s₂ ≥ 1, ∀ z₁ z₂,
        |w n s₁ z₁ - w n s₂ z₂| ≤ K * (‖z₁ - z₂‖ + |s₁ - s₂|) ∧
        ‖fderiv ℝ (w n s₁) z₁ - fderiv ℝ (w n s₂) z₂‖ ≤ K * (‖z₁ - z₂‖ + √|s₁ - s₂|) ∧
        ‖iteratedFDeriv ℝ 2 (w n s₁) z₁ - iteratedFDeriv ℝ 2 (w n s₂) z₂‖ ≤
          K * (‖z₁ - z₂‖ ^ (1 / 2 : ℝ) + |s₁ - s₂| ^ (1 / 4 : ℝ))) := by
    intro n
    have hmap : Continuous fun p : ℝ × E ↦ (p.1, x n + M n p.2) :=
      continuous_fst.prodMk (continuous_const.add ((M n).continuous.comp continuous_snd))
    exact hK g (w n) hg_lip hg_bdd
      ((hu_cont n).comp hmap.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩)
      (fun s hs z ↦ hu_bdd n s hs _)
      (fun s hs ↦ (hu_c2 n s hs).comp (contDiff_const.add (M n).toContinuousLinearEquiv.contDiff))
      (fun s hs z ↦ hu_dt n s hs _)
      ((hu_dt_cont n).comp hmap.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩) (hw_pde n)
  let τc : ℕ → ℝ → ℝ := fun n s ↦ max (t n + s) 1
  let Gfun : ℕ → ℝ × E → Y := fun n p ↦
    (w n (τc n p.1) p.2, fderiv ℝ (w n (τc n p.1)) p.2, iteratedFDeriv ℝ 2 (w n (τc n p.1)) p.2)
  have hG_equi : Equicontinuous Gfun := fun p₀ ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ by
    let δ : ℝ := min 1 ((ε / (3 * K)) ^ 4)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨δ, hδ, fun p hp n ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hp
    have hdt : |τc n p.1 - τc n p₀.1| < δ :=
      (show |τc n p.1 - τc n p₀.1| ≤ |p.1 - p₀.1| by
        simpa [τc, add_sub_add_left_eq_sub] using
          abs_max_sub_max_le_abs (t n + p.1) (t n + p₀.1) 1).trans_lt hp.1
    have hδ_rpow : ∀ {r a : ℝ}, 0 ≤ r → r < δ → (1 / 4 : ℝ) ≤ a → r ^ a ≤ ε / (3 * K) := by
      intro r a hr hrd ha4
      have h3 : δ ^ (1 / 4 : ℝ) ≤ ε / (3 * K) := by
        have hle : δ ^ (1 / 4 : ℝ) ≤ ((ε / (3 * K)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hδ.le (min_le_right 1 _) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hle; norm_num at hle
        exact hle
      exact (Real.rpow_le_rpow_of_exponent_ge' hr (hrd.le.trans (min_le_left _ _))
        (by norm_num) ha4).trans ((Real.rpow_le_rpow hr hrd.le (by norm_num)).trans h3)
    have hmod := (hw_props n).2 (τc n p.1) (le_max_right _ _) (τc n p₀.1) (le_max_right _ _)
      p.2 p₀.2
    have hx1 : ‖p.2 - p₀.2‖ ≤ ε / (3 * K) := by
      simpa using hδ_rpow (norm_nonneg _) hp.2 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have ht1 : |τc n p.1 - τc n p₀.1| ≤ ε / (3 * K) := by
      simpa using hδ_rpow (abs_nonneg _) hdt (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hsq : √|τc n p.1 - τc n p₀.1| ≤ ε / (3 * K) := by
      rw [sqrt_eq_rpow]; exact hδ_rpow (abs_nonneg _) hdt (by norm_num)
    have hhx := hδ_rpow (norm_nonneg _) hp.2 (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    have hqt := hδ_rpow (abs_nonneg _) hdt le_rfl
    have hKmul : K * (ε / (3 * K)) = ε / 3 := by field_simp [hK0.ne']
    rw [dist_comm]; dsimp only [Y, Gfun]
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [Real.dist_eq]; exact hmod.1.trans_lt (by nlinarith),
      by rw [dist_eq_norm]; exact hmod.2.1.trans_lt (by nlinarith),
      by rw [dist_eq_norm]; exact hmod.2.2.trans_lt (by nlinarith)⟩
  obtain ⟨Q2, hQ2_comp, hQ2_mem⟩ := exists_isCompact_of_norm_le_cmm2 (N := N) hK0.le
  obtain ⟨G_inf, -, φ, hφ, hlim⟩ := (ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (f := fun n ↦ (⟨Gfun n, hG_equi.continuous n⟩ : C(ℝ × E, Y))) hG_equi fun p ↦
    ⟨closedBall 0 M₀ ×ˢ closedBall 0 K ×ˢ Q2,
      (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod hQ2_comp),
      fun n ↦ by
        have hb := (hw_props n).1 (τc n p.1) (le_max_right _ _) p.2
        exact ⟨by simpa [Gfun, w, mem_closedBall, dist_zero_right] using
            hu_bdd n (τc n p.1) (by linarith [le_max_right (t n + p.1) 1]) _,
          by simpa [Gfun, mem_closedBall, dist_zero_right] using hb.1,
          hQ2_mem _ hb.2.1⟩⟩).tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  have hloc := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  let u_inf : ℝ → E → ℝ := fun s z ↦ (G_inf (s, z)).1
  have hloc0 : TendstoLocallyUniformly (fun k p ↦ w (φ k) (τc (φ k) p.1) p.2)
      (Function.uncurry u_inf) atTop := uniformContinuous_fst.comp_tendstoLocallyUniformly hloc
  have hloc1 : TendstoLocallyUniformly (fun k p ↦ fderiv ℝ (w (φ k) (τc (φ k) p.1)) p.2)
      (fun p ↦ (G_inf p).2.1) atTop :=
    (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hloc
  have hloc2 : TendstoLocallyUniformly (fun k p ↦ iteratedFDeriv ℝ 2 (w (φ k) (τc (φ k) p.1)) p.2)
      (fun p ↦ (G_inf p).2.2) atTop :=
    (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hloc
  have hslice : ∀ s, ContDiff ℝ 2 (u_inf s) ∧ fderiv ℝ (u_inf s) = (fun z ↦ (G_inf (s, z)).2.1) ∧
      iteratedFDeriv ℝ 2 (u_inf s) = (fun z ↦ (G_inf (s, z)).2.2) := fun s ↦
    contDiff_two_of_tendstoLocallyUniformly (f := fun k z ↦ w (φ k) (τc (φ k) s) z)
      (fun k ↦ (hu_c2 (φ k) (τc (φ k) s) (by linarith [le_max_right (t (φ k) + s) 1])).comp
        (contDiff_const.add (M (φ k)).toContinuousLinearEquiv.contDiff))
      (continuous_snd.comp (continuous_snd.comp
        (G_inf.continuous.comp (continuous_const.prodMk continuous_id))))
      (hloc0.comp (fun z ↦ (s, z)) (continuous_const.prodMk continuous_id))
      (hloc1.comp (fun z ↦ (s, z)) (continuous_const.prodMk continuous_id))
      (hloc2.comp (fun z ↦ (s, z)) (continuous_const.prodMk continuous_id))
  have hloc3 : TendstoLocallyUniformly
      (fun k (p : ℝ × E) ↦ deriv (fun r ↦ w (φ k) r p.2) (τc (φ k) p.1))
      (fun p : ℝ × E ↦ Δ (u_inf p.1) p.2 + g (u_inf p.1 p.2)) atTop := by
    have hL := (laplacianOfD2 N).uniformContinuous.comp_tendstoLocallyUniformly hloc2
    have hG := hg_lip.uniformContinuous.comp_tendstoLocallyUniformly hloc0
    exact ((hL.add hG).congr fun k p ↦ by
      change laplacianOfD2 N (iteratedFDeriv ℝ 2 (w (φ k) (τc (φ k) p.1)) p.2) +
        g (w (φ k) (τc (φ k) p.1) p.2) = _
      rw [laplacianOfD2_apply, ← hw_pde (φ k) (τc (φ k) p.1)
        (by linarith [le_max_right (t (φ k) + p.1) 1]) p.2]).congr_right fun p ↦ by
      change laplacianOfD2 N (G_inf p).2.2 + g (u_inf p.1 p.2) = _
      rw [show (G_inf p).2.2 = iteratedFDeriv ℝ 2 (u_inf p.1) p.2 from
        (congrFun (hslice p.1).2.2 p.2).symm, laplacianOfD2_apply]
  have htime_deriv : ∀ s z, HasDerivAt (fun r ↦ u_inf r z) (Δ (u_inf s) z + g (u_inf s z)) s :=
    fun s z ↦ by
      refine hasDerivAt_of_tendstoLocallyUniformlyOn (s := Ioo (s - 1) (s + 1)) isOpen_Ioo
        (f := fun k r ↦ w (φ k) (τc (φ k) r) z)
        (f' := fun k r ↦ deriv (fun q ↦ w (φ k) q z) (τc (φ k) r))
        ((hloc3.comp (fun r ↦ (r, z)) (continuous_id.prodMk continuous_const)
          ).tendstoLocallyUniformlyOn.mono (subset_univ _)) ?_
        (fun r _ ↦ hloc0.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (r, z)))
        ⟨by linarith, by linarith⟩
      filter_upwards [(ht.comp hφ.tendsto_atTop).eventually_ge_atTop (2 - s)] with k hk r hr
      have hgt : 1 < t (φ k) + r := by simp only [Function.comp_apply] at hk; linarith [hr.1]
      have hev : (fun q ↦ w (φ k) (τc (φ k) q) z) =ᶠ[𝓝 r] fun q ↦ w (φ k) (t (φ k) + q) z :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).eventually_mem hgt
          |>.mono fun q hq ↦ by
            have hq' : 1 ≤ t (φ k) + q := le_of_lt hq
            dsimp only [τc]; rw [max_eq_left hq']
      have hlin : HasDerivAt (fun q : ℝ ↦ t (φ k) + q) 1 r := by
        simpa using (hasDerivAt_const r (t (φ k))).fun_add (hasDerivAt_id r)
      simpa [τc, max_eq_left hgt.le, w, Function.comp_def] using
        ((hu_dt (φ k) (t (φ k) + r) (by linarith) _).hasDerivAt.comp r hlin).congr_of_eventuallyEq
          hev
  have hdt_eq : ∀ s z, deriv (fun r ↦ u_inf r z) s = Δ (u_inf s) z + g (u_inf s z) := fun s z ↦
    (htime_deriv s z).deriv
  refine ⟨φ, u_inf, hφ, continuous_fst.comp G_inf.continuous,
    fun s z ↦ le_of_tendsto (hloc0.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (s, z))).abs
      (Eventually.of_forall fun k ↦ hu_bdd (φ k) (τc (φ k) s)
        (by linarith [le_max_right (t (φ k) + s) 1]) _),
    fun s ↦ (hslice s).1, fun s z ↦ (htime_deriv s z).differentiableAt, ?_, hdt_eq,
    fun K hK ↦ ?_⟩
  · rw [show (fun p : ℝ × E ↦ deriv (fun r ↦ u_inf r p.2) p.1) =
        fun p ↦ laplacianOfD2 N (G_inf p).2.2 + g (G_inf p).1 from funext fun p ↦ by
          rw [hdt_eq, show (G_inf p).2.2 = iteratedFDeriv ℝ 2 (u_inf p.1) p.2 from
            (congrFun (hslice p.1).2.2 p.2).symm, laplacianOfD2_apply]]
    exact ((laplacianOfD2 N).continuous.comp (continuous_snd.comp
      (continuous_snd.comp G_inf.continuous))).add
      (hg_lip.continuous.comp (continuous_fst.comp G_inf.continuous))
  · obtain ⟨m, hm⟩ := (hK.image continuous_fst).bddBelow
    have hev_ge : ∀ᶠ k in atTop, ∀ p ∈ K, 1 < t (φ k) + p.1 := by
      filter_upwards [(ht.comp hφ.tendsto_atTop).eventually_ge_atTop (2 - m)] with k hk p hp
      have hmp : m ≤ p.1 := hm (mem_image_of_mem _ hp)
      simp only [Function.comp_apply] at hk; linarith
    refine ⟨(tendstoLocallyUniformly_iff_forall_isCompact.mp hloc0 K hK).congr
        (hev_ge.mono fun k hk p hp ↦ by dsimp only [w, τc]; rw [max_eq_left (hk p hp).le]),
      ((tendstoLocallyUniformly_iff_forall_isCompact.mp hloc1 K hK).congr_right
        fun p _ ↦ by simp [(hslice p.1).2.1]).congr
        (hev_ge.mono fun k hk p hp ↦ by dsimp only [w, τc]; rw [max_eq_left (hk p hp).le]),
      ((tendstoLocallyUniformly_iff_forall_isCompact.mp hloc2 K hK).congr_right
        fun p _ ↦ by simp [(hslice p.1).2.2]).congr
        (hev_ge.mono fun k hk p hp ↦ by dsimp only [w, τc]; rw [max_eq_left (hk p hp).le]),
      ((tendstoLocallyUniformly_iff_forall_isCompact.mp hloc3 K hK).congr_right
        fun p _ ↦ by simp [hdt_eq p.1 p.2]).congr (hev_ge.mono fun k hk p hp ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ t (φ k) + r) 1 p.1 := by
          simpa using (hasDerivAt_const p.1 (t (φ k))).fun_add (hasDerivAt_id p.1)
        have hd_shift : deriv (fun r ↦ u (φ k) (t (φ k) + r) (x (φ k) + M (φ k) p.2)) p.1 =
            deriv (fun r ↦ w (φ k) r p.2) (t (φ k) + p.1) := by
          simpa [w, Function.comp_def] using
            ((hu_dt (φ k) (t (φ k) + p.1) (by linarith [hk p hp]) _).hasDerivAt.comp p.1 hlin).deriv
        dsimp only [τc]; rw [max_eq_left (hk p hp).le, hd_shift])⟩

/-- **`C²_loc` compactness for space-time shifts** of bounded classical solutions of
`∂_t u = Δ u + g(u)` as `t_n → ∞`. -/
theorem exists_subseq_tendsto_C2loc_of_semilinear_pde {N : ℕ} {L : ℝ≥0} {M₀ M_g : ℝ}
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g)
    {g : ℝ → ℝ} (hg_lip : LipschitzWith L g) (hg_bdd : ∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ∀ n, ContinuousOn (Function.uncurry (u n)) (Ioi 0 ×ˢ univ))
    (hu_bdd : ∀ n, ∀ t > 0, ∀ x, |u n t x| ≤ M₀)
    (hu_c2 : ∀ n, ∀ t > 0, ContDiff ℝ 2 (u n t))
    (hu_dt : ∀ n, ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u n s x) t)
    (hu_dt_cont : ∀ n, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      deriv (fun s ↦ u n s p.2) p.1) (Ioi 0 ×ˢ univ))
    (hpde : ∀ n, ∀ t > 0, ∀ x, deriv (fun s ↦ u n s x) t = Δ (u n t) x + g (u n t x))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (x : ℕ → EuclideanSpace ℝ (Fin N)) :
    ∃ (φ : ℕ → ℕ) (ψ : EuclideanSpace ℝ (Fin N) → ℝ),
      StrictMono φ ∧ ContDiff ℝ 2 ψ ∧ (∀ z, |ψ z| ≤ M₀) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
        TendstoUniformlyOn (fun k z ↦ u (φ k) (t (φ k)) (x (φ k) + z)) ψ atTop K ∧
        TendstoUniformlyOn (fun k z ↦ fderiv ℝ (u (φ k) (t (φ k))) (x (φ k) + z))
          (fderiv ℝ ψ) atTop K ∧
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ 2 (u (φ k) (t (φ k))) (x (φ k) + z))
          (iteratedFDeriv ℝ 2 ψ) atTop K := by
  obtain ⟨φ, u_inf, hφ, -, hu_b, hu_c2', -, -, -, hconv⟩ :=
    exists_subseq_tendsto_entire_C21_of_semilinear_pde hM₀ hMg hg_lip hg_bdd hu_cont hu_bdd
      hu_c2 hu_dt hu_dt_cont hpde ht x (fun _ ↦ LinearIsometryEquiv.refl ℝ _)
  refine ⟨φ, u_inf 0, hφ, hu_c2' 0, hu_b 0, fun K hK ↦ ?_⟩
  obtain ⟨h0, h1, h2, -⟩ := hconv ({(0 : ℝ)} ×ˢ K) (isCompact_singleton.prod hK)
  have hsub : K ⊆ (fun z : EuclideanSpace ℝ (Fin N) ↦ ((0 : ℝ), z)) ⁻¹' ({(0 : ℝ)} ×ˢ K) :=
    fun z hz ↦ ⟨rfl, hz⟩
  refine ⟨by simpa [Function.comp_def] using (h0.comp (fun z ↦ ((0 : ℝ), z))).mono hsub,
    ((h1.comp (fun z ↦ ((0 : ℝ), z))).mono hsub).congr (Eventually.of_forall fun k z _ ↦ by
      simp only [Function.comp_apply, add_zero, LinearIsometryEquiv.coe_refl, id_eq]
      exact fderiv_comp_add_left (x (φ k))),
    ((h2.comp (fun z ↦ ((0 : ℝ), z))).mono hsub).congr (Eventually.of_forall fun k z _ ↦ by
      simp only [Function.comp_apply, add_zero, LinearIsometryEquiv.coe_refl, id_eq]
      exact iteratedFDeriv_comp_add_left 2 (x (φ k)) z)⟩

/-- **Upgrade of locally uniform convergence to `C²_loc` convergence** for space-time shifts of
bounded classical solutions of `∂_t u = Δ u + g(u)` as `t_n → ∞`. -/
theorem c2loc_of_tendstoLocallyUniformly_of_semilinear_pde {N : ℕ} {L : ℝ≥0} {M₀ M_g : ℝ}
    (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ M_g)
    {g : ℝ → ℝ} (hg_lip : LipschitzWith L g) (hg_bdd : ∀ s ∈ Icc (-M₀) M₀, |g s| ≤ M_g)
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ∀ n, ContinuousOn (Function.uncurry (u n)) (Ioi 0 ×ˢ univ))
    (hu_bdd : ∀ n, ∀ t > 0, ∀ x, |u n t x| ≤ M₀)
    (hu_c2 : ∀ n, ∀ t > 0, ContDiff ℝ 2 (u n t))
    (hu_dt : ∀ n, ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u n s x) t)
    (hu_dt_cont : ∀ n, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      deriv (fun s ↦ u n s p.2) p.1) (Ioi 0 ×ˢ univ))
    (hpde : ∀ n, ∀ t > 0, ∀ x, deriv (fun s ↦ u n s x) t = Δ (u n t) x + g (u n t x))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hlim : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ u n (t n) (x n + z)) ψ atTop K) :
    ContDiff ℝ 2 ψ ∧ ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ fderiv ℝ (u n (t n)) (x n + z)) (fderiv ℝ ψ) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ iteratedFDeriv ℝ 2 (u n (t n)) (x n + z))
        (iteratedFDeriv ℝ 2 ψ) atTop K := by
  have hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ ContDiff ℝ 2 ψ ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
        TendstoUniformlyOn (fun k z ↦ fderiv ℝ (u (φ (σ k)) (t (φ (σ k)))) (x (φ (σ k)) + z))
          (fderiv ℝ ψ) atTop K ∧
        TendstoUniformlyOn (fun k z ↦ iteratedFDeriv ℝ 2 (u (φ (σ k)) (t (φ (σ k))))
          (x (φ (σ k)) + z)) (iteratedFDeriv ℝ 2 ψ) atTop K := fun φ hφ ↦ by
    obtain ⟨σ, ψ', hσ, hψ'c2, -, hconv⟩ := exists_subseq_tendsto_C2loc_of_semilinear_pde hM₀ hMg
      hg_lip hg_bdd (fun k ↦ hu_cont (φ k)) (fun k ↦ hu_bdd (φ k)) (fun k ↦ hu_c2 (φ k))
      (fun k ↦ hu_dt (φ k)) (fun k ↦ hu_dt_cont (φ k)) (fun k ↦ hpde (φ k))
      (ht.comp hφ.tendsto_atTop) (x ∘ φ)
    have hψ_eq : ψ' = ψ := funext fun z ↦ tendsto_nhds_unique
      ((hconv {z} isCompact_singleton).1.tendsto_at (mem_singleton z))
      (((hlim {z} isCompact_singleton).tendsto_at (mem_singleton z)).comp
        (hφ.comp hσ).tendsto_atTop)
    subst hψ_eq; exact ⟨σ, hσ, hψ'c2, fun K hK ↦ ⟨(hconv K hK).2.1, (hconv K hK).2.2⟩⟩
  obtain ⟨-, -, hψ_c2, -⟩ := hsubseq id strictMono_id
  refine ⟨hψ_c2, fun K hK ↦ ?_⟩
  have hurysohn : ∀ {F : Type} [NormedAddCommGroup F]
      (f : ℕ → EuclideanSpace ℝ (Fin N) → F) (g : EuclideanSpace ℝ (Fin N) → F),
      (∀ φ : ℕ → ℕ, StrictMono φ → ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoUniformlyOn (fun k ↦ f (φ (σ k))) g atTop K) →
      TendstoUniformlyOn f g atTop K := fun {F} _ f g hsub ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; by_contra hnot
    rw [Filter.not_eventually, Filter.frequently_atTop] at hnot
    have hfreq : ∀ n, ∃ m ≥ n, ∃ z ∈ K, ε ≤ dist (g z) (f m z) := fun n ↦ by
      obtain ⟨m, hm, hbad⟩ := hnot n; push Not at hbad; exact ⟨m, hm, hbad⟩
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun _ p ↦ Classical.choose (hfreq (p + 1))
    obtain ⟨σ, -, hconv⟩ := hsub φ (strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hfreq (φ n + 1))).1)
    obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.mp hconv) ε hε).exists
    have hbad : ∃ z ∈ K, ε ≤ dist (g z) (f (φ (σ k)) z) := by
      cases h : σ k with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ m => exact (Classical.choose_spec (hfreq (φ m + 1))).2
    obtain ⟨z, hz, hge⟩ := hbad; linarith [hk z hz]
  exact ⟨hurysohn _ _ fun φ hφ ↦ by
      obtain ⟨σ, hσ, -, h1⟩ := hsubseq φ hφ; exact ⟨σ, hσ, (h1 K hK).1⟩,
    hurysohn _ _ fun φ hφ ↦ by
      obtain ⟨σ, hσ, -, h1⟩ := hsubseq φ hφ; exact ⟨σ, hσ, (h1 K hK).2⟩⟩

end SemilinearRegularityAndCompactness

end TauCeti.PDE

end
