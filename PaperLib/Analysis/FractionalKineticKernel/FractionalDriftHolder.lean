module

public import PaperLib.Analysis.FractionalKineticKernel.RieszPotentialDrift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Drift Schauder Estimates

Building on `PaperLib.Analysis.FractionalKineticKernel.RieszPotentialDrift` and
`PaperLib.Analysis.FractionalKineticKernel.HomogeneousHolder`, this module establishes
anisotropic homogeneous Hölder Schauder estimates for the singular-integral fractional drift
operator $\nabla \Lambda^{-\beta}$ ($\beta \in (0, 1)$, order $1 - \beta \in (0, 1)$) under
standard Lean axioms:

1. **Spatial $x$-Hölder bound on $X \times V$**:
   `eHomHolderFst_singularFracDriftSnd_le`, bounding
   $[\nabla_v \Lambda_v^{-\beta} f]_{\dot{C}_x^{(\gamma + \beta - 1)/(1 + \alpha)}}$ by
   $[f]_{\dot{C}_v^{\gamma}} + [f]_{\dot{C}_x^{\gamma / (1 + \alpha)}}$ via annulus splitting
   at scale $R = \|b\|^{1/(1+\alpha)}$.
2. **Velocity $v$-Hölder Schauder estimate**:
   `fracDriftHolderConst`, `fracDriftHolderConst_nonneg`,
   `eHomHolderSeminorm_singularFracDrift_le`, and slicewise
   `eHomHolderSnd_singularFracDriftSnd_le`, proving
   $[\nabla \Lambda^{-\beta} u]_{\dot{C}^{\theta}} \le C_{\mathrm{vH}}(d, \beta, \theta)
   [u]_{\dot{C}^{1 - \beta + \theta}}$ for $1 - \beta + \theta < 1$ via annulus
   decomposition, odd-kernel cancellation, and kernel mean-value estimates.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace FractionalKineticKernel

section KernelAlgebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def dirDriftKernel (β : ℝ) (e a : V) : ℝ :=
  ⟪a, e⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)

private theorem dirDriftKernel_neg (β : ℝ) (e a : V) :
    dirDriftKernel β e (-a) = -dirDriftKernel β e a := by simp [dirDriftKernel, neg_div]

private theorem abs_dirDriftKernel_le (β : ℝ) (e : V) {a : V} (ha : a ≠ 0) :
    |dirDriftKernel β e a| ≤ ‖e‖ * ‖a‖ ^ (-((finrank ℝ V : ℝ) + 1 - β)) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set p : ℝ := (finrank ℝ V : ℝ) + 2 - β
  rw [dirDriftKernel, abs_div, abs_of_pos (Real.rpow_pos_of_pos ha_pos p)]
  calc |⟪a, e⟫| / ‖a‖ ^ p ≤ (‖a‖ * ‖e‖) / ‖a‖ ^ p :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm a e) (by positivity)
    _ = ‖e‖ * (‖a‖ ^ (1 : ℝ) / ‖a‖ ^ p) := by rw [Real.rpow_one]; ring
    _ = ‖e‖ * ‖a‖ ^ (-((finrank ℝ V : ℝ) + 1 - β)) := by
        rw [← Real.rpow_sub ha_pos]; congr 2; dsimp [p]; ring

private theorem abs_dirDriftKernel_sub_le {β : ℝ} (hβ₁ : β < 1) (e : V) {b h : V}
    (hb : b ≠ 0) (hh : 2 * ‖h‖ ≤ ‖b‖) :
    |dirDriftKernel β e (b - h) - dirDriftKernel β e b| ≤
      ((2 : ℝ) ^ ((finrank ℝ V : ℝ) + 2 - β) +
        ((finrank ℝ V : ℝ) + 2 - β) * (2 : ℝ) ^ ((finrank ℝ V : ℝ) + 3 - β)) *
        ‖e‖ * ‖h‖ * ‖b‖ ^ (-((finrank ℝ V : ℝ) + 2 - β)) := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hbh_ge : ‖b‖ / 2 ≤ ‖b - h‖ := by linarith [norm_sub_norm_le b h]
  have hbh_pos : 0 < ‖b - h‖ := by linarith
  set p : ℝ := (finrank ℝ V : ℝ) + 2 - β
  have hp_pos : 0 < p := by
    have : (0 : ℝ) ≤ finrank ℝ V := Nat.cast_nonneg _; dsimp [p]; linarith
  have hsplit : dirDriftKernel β e (b - h) - dirDriftKernel β e b =
      -⟪h, e⟫ * ‖b - h‖ ^ (-p) + ⟪b, e⟫ * (‖b - h‖ ^ (-p) - ‖b‖ ^ (-p)) := by
    simp only [dirDriftKernel, p, Real.rpow_neg hbh_pos.le, Real.rpow_neg hb_pos.le,
      div_eq_mul_inv, inner_sub_left]; ring
  have h1 : |-⟪h, e⟫ * ‖b - h‖ ^ (-p)| ≤ (2 : ℝ) ^ p * ‖e‖ * ‖h‖ * ‖b‖ ^ (-p) := by
    rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hbh_pos (-p))]
    have hrpow : ‖b - h‖ ^ (-p) ≤ (‖b‖ / 2) ^ (-p) := by
      rw [Real.rpow_neg hbh_pos.le, Real.rpow_neg (half_pos hb_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hb_pos) p)
        (Real.rpow_le_rpow (half_pos hb_pos).le hbh_ge hp_pos.le)
    calc |⟪h, e⟫| * ‖b - h‖ ^ (-p) ≤ (‖h‖ * ‖e‖) * (‖b‖ / 2) ^ (-p) :=
          mul_le_mul (abs_real_inner_le_norm h e) hrpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ p * ‖e‖ * ‖h‖ * ‖b‖ ^ (-p) := by
          rw [Real.rpow_neg (half_pos hb_pos).le, Real.div_rpow hb_pos.le two_pos.le, inv_div,
            div_eq_mul_inv, ← Real.rpow_neg hb_pos.le]; ring
  have h2 : |⟪b, e⟫ * (‖b - h‖ ^ (-p) - ‖b‖ ^ (-p))| ≤
      p * (2 : ℝ) ^ (p + 1) * ‖e‖ * ‖h‖ * ‖b‖ ^ (-p) := by
    set s : Set ℝ := Ici (‖b‖ / 2)
    have hderiv : ∀ t ∈ s, HasDerivWithinAt (fun x : ℝ ↦ x ^ (-p)) (-p * t ^ (-p - 1)) s t :=
      fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (lt_of_lt_of_le (half_pos hb_pos) ht).ne')).hasDerivWithinAt
    have hbound : ∀ t ∈ s, ‖-p * t ^ (-p - 1)‖ ≤ p * (2 : ℝ) ^ (p + 1) * ‖b‖ ^ (-(p + 1)) := by
      intro t ht; have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hb_pos) ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp_pos,
        abs_of_pos (Real.rpow_pos_of_pos ht_pos _), show -p - 1 = -(p + 1) by ring,
        Real.rpow_neg ht_pos.le]
      calc p * (t ^ (p + 1))⁻¹ ≤ p * ((‖b‖ / 2) ^ (p + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos (half_pos hb_pos) _)
              (Real.rpow_le_rpow (half_pos hb_pos).le ht (by positivity))) hp_pos.le
        _ = p * (2 : ℝ) ^ (p + 1) * ‖b‖ ^ (-(p + 1)) := by
            rw [Real.div_rpow hb_pos.le two_pos.le, inv_div, Real.rpow_neg hb_pos.le,
              div_eq_mul_inv, mul_assoc]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ ↦ x ^ (-p))
      hderiv hbound (convex_Ici (‖b‖ / 2)) (show ‖b‖ ∈ s from mem_Ici.mpr (by linarith)) hbh_ge
    have hnorm_diff : ‖‖b - h‖ - ‖b‖‖ ≤ ‖h‖ := by
      rw [Real.norm_eq_abs]; exact (abs_norm_sub_norm_le (b - h) b).trans_eq (by simp)
    rw [abs_mul, ← Real.norm_eq_abs (_ - _)]
    calc |⟪b, e⟫| * ‖‖b - h‖ ^ (-p) - ‖b‖ ^ (-p)‖
        ≤ (‖b‖ * ‖e‖) * ((p * (2 : ℝ) ^ (p + 1) * ‖b‖ ^ (-(p + 1))) * ‖h‖) :=
          mul_le_mul (abs_real_inner_le_norm b e)
            (hmvt.trans (mul_le_mul_of_nonneg_left hnorm_diff (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = p * (2 : ℝ) ^ (p + 1) * ‖e‖ * ‖h‖ * (‖b‖ ^ (1 : ℝ) * ‖b‖ ^ (-(p + 1))) := by
          rw [Real.rpow_one]; ring
      _ = p * (2 : ℝ) ^ (p + 1) * ‖e‖ * ‖h‖ * ‖b‖ ^ (-p) := by
          rw [← Real.rpow_add hb_pos]; congr 2; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [show p + 1 = (finrank ℝ V : ℝ) + 3 - β by dsimp [p]; ring]; dsimp [p]; ring

private theorem norm_diff_le_of_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V → E} (hu : Differentiable ℝ u) {L : ℝ}
    (hL : ∀ z : V, ‖fderiv ℝ u z‖ ≤ L) (w a : V) : ‖u w - u (w - a)‖ ≤ L * ‖a‖ := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ u (w - t • a)) (f' := fun t : ℝ ↦ fderiv ℝ u (w - t • a) (-a))
    (fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ w - s • a) (-a) t :=
        ((hasDerivAt_const t w).sub ((hasDerivAt_id t).smul_const a)).congr_deriv (by simp)
      exact ((hu (w - t • a)).hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt)
    (fun t _ ↦ ((fderiv ℝ u (w - t • a)).le_opNorm (-a)).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg a)))
    convex_univ (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  simpa [norm_sub_rev] using hmvt

end KernelAlgebra

/-! ### 1. Spatial $x$-Hölder and Velocity $v$-Hölder Schauder Estimates -/

section DriftSchauderEstimates
variable {X V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Spatial $x$-Hölder estimate for `singularFracDriftSnd` on $X \times V$.** -/
theorem eHomHolderFst_singularFracDriftSnd_le [NormedAddCommGroup X] [Nontrivial V]
    {α β γ : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ : 1 - β < γ)
    {f : X × V → ℝ} (hf_sup : eSupNorm f < ⊤)
    (hf_x : eHomHolderFst (γ / (1 + α)) f < ⊤) (hf_v : eHomHolderSnd γ f < ⊤) :
    eHomHolderFst ((γ + β - 1) / (1 + α)) (singularFracDriftSnd β f) ≤
      ENNReal.ofReal (fracDriftConst (finrank ℝ V) β *
        ((finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1)) *
        (2 / (γ - (1 - β)) + 2 / (1 - β)) *
        (homHolderSnd γ f + homHolderFst (γ / (1 + α)) f)) := by
  have h1α : 0 < 1 + α := by linarith
  have hγ_pos : 0 < γ := by linarith
  set K : ℝ := fracDriftConst (finrank ℝ V) β *
    ((finrank ℝ V : ℝ) * (volume : Measure V).real (ball (0 : V) 1))
  have hK_nonneg : 0 ≤ K := mul_nonneg (fracDriftConst_pos Module.finrank_pos hβ₀ hβ₁).le
    (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  have hSnd0 : 0 ≤ homHolderSnd γ f := by rw [homHolderSnd_def]; exact ENNReal.toReal_nonneg
  have hFst0 : 0 ≤ homHolderFst (γ / (1 + α)) f := by
    rw [homHolderFst_def]; exact ENNReal.toReal_nonneg
  have hC_nonneg : 0 ≤ K * (2 / (γ - (1 - β)) + 2 / (1 - β)) *
      (homHolderSnd γ f + homHolderFst (γ / (1 + α)) f) :=
    mul_nonneg (mul_nonneg hK_nonneg (by positivity)) (add_nonneg hSnd0 hFst0)
  rw [eHomHolderFst_le_ofReal_iff hC_nonneg]
  rintro ⟨x, v⟩ b hb
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsup_slice : ∀ y : X, eSupNorm (fun w ↦ f (y, w)) < ⊤ := fun y ↦
    lt_of_le_of_lt (by rw [eSupNorm_le_iff]; exact fun w ↦ enorm_le_eSupNorm f (y, w)) hf_sup
  have hv_slice : ∀ y : X, eHomHolderSeminorm γ (fun w ↦ f (y, w)) < ⊤ := fun y ↦ by
    have hle : eHomHolderSeminorm γ (fun w ↦ f (y, w)) ≤ eHomHolderSnd γ f := by
      rw [eHomHolderSnd_def]
      exact le_iSup (fun y' ↦ eHomHolderSeminorm γ (fun w ↦ f (y', w))) y
    exact lt_of_le_of_lt hle hf_v
  have hint_x := (norm_singularFracDrift_le_supNorm_holder hβ₀ hβ₁ hγ (hsup_slice x)
    (hv_slice x) v).1
  have hint_xb := (norm_singularFracDrift_le_supNorm_holder hβ₀ hβ₁ hγ (hsup_slice (x - b))
    (hv_slice (x - b)) v).1
  set g : V → ℝ := fun w ↦ f (x, w) - f (x - b, w)
  have hg_cont : Continuous g :=
    (continuous_of_eHomHolderSeminorm_lt_top hγ_pos (hv_slice x)).sub
      (continuous_of_eHomHolderSeminorm_lt_top hγ_pos (hv_slice (x - b)))
  have hlin : singularFracDriftSnd β f (x, v) - singularFracDriftSnd β f (x - b, v) =
      singularFracDrift β g v := by
    rw [singularFracDriftSnd_apply, singularFracDriftSnd_apply,
      singularFracDrift_apply, singularFracDrift_apply, singularFracDrift_apply, ← smul_sub]
    have hx_int : Integrable (fun a : V ↦
        ((f (x, v) - f (x, v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) volume :=
      hint_x.congr (Filter.Eventually.of_forall fun a ↦ by rw [fracDriftIntegrand_def])
    have hxb_int : Integrable (fun a : V ↦
        ((f (x - b, v) - f (x - b, v - a)) / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) • a) volume :=
      hint_xb.congr (Filter.Eventually.of_forall fun a ↦ by rw [fracDriftIntegrand_def])
    congr 1; rw [← integral_sub hx_int hxb_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    simp only [g, ← sub_smul]; congr 1; ring
  set R : ℝ := ‖b‖ ^ (1 / (1 + α))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hb_pos _
  have hv_le : ∀ y : X, homHolderSeminorm γ (fun w ↦ f (y, w)) ≤ homHolderSnd γ f := fun y ↦ by
    rw [homHolderSeminorm_def, homHolderSnd_def, eHomHolderSnd_def]
    exact ENNReal.toReal_mono (by rw [← eHomHolderSnd_def]; exact hf_v.ne)
      (le_iSup (fun y' ↦ eHomHolderSeminorm γ (fun w ↦ f (y', w))) y)
  have hx_le : ∀ w : V, ‖g w‖ ≤ homHolderFst (γ / (1 + α)) f * ‖b‖ ^ (γ / (1 + α)) := fun w ↦ by
    have hslice : eHomHolderSeminorm (γ / (1 + α)) (fun y ↦ f (y, w)) < ⊤ := by
      rw [eHomHolderFst_def] at hf_x
      exact lt_of_le_of_lt (le_iSup (fun w' ↦ eHomHolderSeminorm (γ / (1 + α))
        (fun y ↦ f (y, w'))) w) hf_x
    refine (norm_transDiff_le_homHolderSeminorm_mul hslice x hb).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [homHolderSeminorm_def, homHolderFst_def, eHomHolderFst_def]
    exact ENNReal.toReal_mono (by rw [← eHomHolderFst_def]; exact hf_x.ne)
      (le_iSup (fun w' ↦ eHomHolderSeminorm (γ / (1 + α)) (fun y ↦ f (y, w'))) w)
  obtain ⟨_, hbnd⟩ := integrable_and_norm_fracDriftIntegrand_le hβ₀ hβ₁
    (μ₁ := 0) (μ₂ := γ)
    (M₁ := 2 * homHolderFst (γ / (1 + α)) f * ‖b‖ ^ (γ / (1 + α)))
    (M₂ := 2 * homHolderSnd γ f) (R := R)
    (by linarith) hγ hR_pos hg_cont v
    (fun a _ ha ↦ by
      have hsub : g v - g (v - a) =
          (f (x, v) - f (x, v - a)) - (f (x - b, v) - f (x - b, v - a)) := by dsimp [g]; ring
      rw [hsub, ← Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans ?_
      have h1 := (norm_transDiff_le_homHolderSeminorm_mul (hv_slice x) v ha).trans
        (mul_le_mul_of_nonneg_right (hv_le x) (by positivity))
      have h2 := (norm_transDiff_le_homHolderSeminorm_mul (hv_slice (x - b)) v ha).trans
        (mul_le_mul_of_nonneg_right (hv_le (x - b)) (by positivity))
      linarith)
    (fun a _ ↦ by
      rw [Real.rpow_zero, mul_one, ← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (by linarith [hx_le v, hx_le (v - a)]))
  rw [transDiffFst_apply, hlin]
  refine hbnd.trans ?_
  have hR1 : R ^ (γ - (1 - β)) = ‖b‖ ^ ((γ + β - 1) / (1 + α)) := by
    dsimp [R]; rw [← Real.rpow_mul hb_pos.le]; congr 1; field_simp [h1α.ne']; ring
  have hR2 : ‖b‖ ^ (γ / (1 + α)) * R ^ (0 - (1 - β)) = ‖b‖ ^ ((γ + β - 1) / (1 + α)) := by
    dsimp [R]; rw [← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos]; congr 1
    field_simp [h1α.ne']; ring
  have hrew : K * (2 * homHolderSnd γ f * R ^ (γ - (1 - β)) / (γ - (1 - β)) +
        2 * homHolderFst (γ / (1 + α)) f * ‖b‖ ^ (γ / (1 + α)) *
          R ^ (0 - (1 - β)) / (1 - β - 0)) =
      K * (2 * homHolderSnd γ f / (γ - (1 - β)) +
        2 * homHolderFst (γ / (1 + α)) f / (1 - β)) *
        ‖b‖ ^ ((γ + β - 1) / (1 + α)) := by
    rw [mul_assoc (2 * homHolderFst (γ / (1 + α)) f), hR1, hR2, sub_zero]; ring
  refine (le_of_eq hrew).trans ?_
  calc K * (2 * homHolderSnd γ f / (γ - (1 - β)) + 2 * homHolderFst (γ / (1 + α)) f / (1 - β)) *
        ‖b‖ ^ ((γ + β - 1) / (1 + α))
      ≤ K * ((2 / (γ - (1 - β)) + 2 / (1 - β)) *
          (homHolderSnd γ f + homHolderFst (γ / (1 + α)) f)) *
        ‖b‖ ^ ((γ + β - 1) / (1 + α)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK_nonneg) (by positivity)
        calc 2 * homHolderSnd γ f / (γ - (1 - β)) + 2 * homHolderFst (γ / (1 + α)) f / (1 - β)
            ≤ 2 * (homHolderSnd γ f + homHolderFst (γ / (1 + α)) f) / (γ - (1 - β)) +
                2 * (homHolderSnd γ f + homHolderFst (γ / (1 + α)) f) / (1 - β) :=
              add_le_add (div_le_div_of_nonneg_right (by linarith) (by linarith))
                (div_le_div_of_nonneg_right (by linarith) (by linarith))
          _ = (2 / (γ - (1 - β)) + 2 / (1 - β)) *
                (homHolderSnd γ f + homHolderFst (γ / (1 + α)) f) := by ring
    _ = K * (2 / (γ - (1 - β)) + 2 / (1 - β)) *
          (homHolderSnd γ f + homHolderFst (γ / (1 + α)) f) *
        ‖b‖ ^ ((γ + β - 1) / (1 + α)) := by ring

/-- Explicit geometric Schauder constant $C_{\mathrm{vH}}(d, \beta, \theta)$ for the
velocity $v$-Hölder bound. -/
def fracDriftHolderConst (d : ℕ) (β θ : ℝ) (volBall1 : ℝ) : ℝ :=
  fracDriftConst d β * volBall1 *
    (2 * (d : ℝ) * (3 : ℝ) ^ θ / θ + (4 : ℝ) ^ ((d : ℝ) + 1 - β + θ) +
      (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) + 2 - β) +
        ((d : ℝ) + 2 - β) * (2 : ℝ) ^ ((d : ℝ) + 3 - β)) *
        (3 : ℝ) ^ (θ - 1) / (1 - θ))

/-- Nonnegativity of `fracDriftHolderConst`. -/
theorem fracDriftHolderConst_nonneg {d : ℕ} {β θ volBall1 : ℝ}
    (hd : 1 ≤ d) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hvol : 0 ≤ volBall1) : 0 ≤ fracDriftHolderConst d β θ volBall1 := by
  have hc : 0 < fracDriftConst d β := fracDriftConst_pos hd hβ₀ hβ₁
  have h1 : 0 < (1 : ℝ) - θ := by linarith
  have h2 : 0 < (d : ℝ) + 2 - β := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
  rw [fracDriftHolderConst]
  refine mul_nonneg (mul_nonneg hc.le hvol) (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _))
      (Real.rpow_nonneg (by norm_num) _)) hθ₀.le
  · exact Real.rpow_nonneg (by norm_num) _
  · exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Real.rpow_nonneg (by norm_num) _)
        (mul_nonneg h2.le (Real.rpow_nonneg (by norm_num) _))))
      (Real.rpow_nonneg (by norm_num) _)) h1.le

private theorem setIntegral_dirDriftKernel_annulus_eq_zero (β : ℝ) (e : V) (r₁ r₂ : ℝ) :
    ∫ a in ball (0 : V) r₂ \ ball (0 : V) r₁, dirDriftKernel β e a = 0 := by
  set A : Set V := ball (0 : V) r₂ \ ball (0 : V) r₁
  have hpre : Neg.neg ⁻¹' A = A := by ext a; simp [A]
  have hmp := (Measure.measurePreserving_neg (volume : Measure V)).setIntegral_preimage_emb
    (MeasurableEquiv.neg V).measurableEmbedding (dirDriftKernel β e) A
  change ∫ a in Neg.neg ⁻¹' A, dirDriftKernel β e (-a) = ∫ a in A, dirDriftKernel β e a at hmp
  simp only [dirDriftKernel_neg, integral_neg] at hmp
  rw [hpre] at hmp
  linarith

private theorem measureReal_ball_eq {r : ℝ} (hr : 0 < r) :
    (volume : Measure V).real (ball (0 : V) r) =
      r ^ finrank ℝ V * (volume : Measure V).real (ball (0 : V) 1) := by
  rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← Measure.real_def]

private theorem fracDrift_near_annulus_le [Nontrivial V] {β θ : ℝ}
    (hθ₀ : 0 < θ) {u : V → ℝ} (hu_hold : eHomHolderSeminorm (1 - β + θ) u < ⊤)
    (v h e : V) (hh_pos : 0 < ‖h‖) (he_norm : ‖e‖ = 1) :
    |∫ a in ball (0 : V) (3 * ‖h‖),
        (dirDriftKernel β e a * (u v - u (v - a)) -
          dirDriftKernel β e a * (u (v - h) - u (v - h - a)))| ≤
      (volume : Measure V).real (ball (0 : V) 1) *
        (2 * (finrank ℝ V : ℝ) * (3 : ℝ) ^ θ / θ) *
        homHolderSeminorm (1 - β + θ) u * ‖h‖ ^ θ := by
  set d : ℝ := (finrank ℝ V : ℝ)
  set μ : ℝ := 1 - β + θ
  set H : ℝ := homHolderSeminorm μ u
  have hH : 0 ≤ H := homHolderSeminorm_nonneg μ u
  have hdom_on : IntegrableOn (fun a : V ↦ 2 * H * ‖a‖ ^ (θ - d)) (ball (0 : V) (3 * ‖h‖))
      volume := (TauCeti.integrableOn_norm_rpow_ball (E := V) (mu := volume) (R := 3 * ‖h‖)
        (by dsimp [d]; linarith)).const_mul (2 * H)
  have hae : ∀ᵐ a : V ∂volume.restrict (ball (0 : V) (3 * ‖h‖)),
      ‖dirDriftKernel β e a * (u v - u (v - a)) -
        dirDriftKernel β e a * (u (v - h) - u (v - h - a))‖ ≤ 2 * H * ‖a‖ ^ (θ - d) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : V)))]
      with a ha
    simp only [mem_singleton_iff] at ha
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hk := abs_dirDriftKernel_le β e ha; rw [he_norm, one_mul] at hk
    have hu1 := norm_transDiff_le_homHolderSeminorm_mul hu_hold v ha
    have hu2 := norm_transDiff_le_homHolderSeminorm_mul hu_hold (v - h) ha
    rw [Real.norm_eq_abs, show dirDriftKernel β e a * (u v - u (v - a)) -
      dirDriftKernel β e a * (u (v - h) - u (v - h - a)) = dirDriftKernel β e a *
        ((u v - u (v - a)) - (u (v - h) - u (v - h - a))) by ring, abs_mul]
    calc |dirDriftKernel β e a| * |(u v - u (v - a)) - (u (v - h) - u (v - h - a))|
        ≤ ‖a‖ ^ (-(d + 1 - β)) * (2 * H * ‖a‖ ^ μ) :=
          mul_le_mul hk ((abs_sub _ _).trans (by
            rw [Real.norm_eq_abs] at hu1 hu2; dsimp [H]; linarith))
            (abs_nonneg _) (by positivity)
      _ = 2 * H * (‖a‖ ^ (-(d + 1 - β)) * ‖a‖ ^ μ) := by ring
      _ = 2 * H * ‖a‖ ^ (θ - d) := by
          rw [← Real.rpow_add ha_pos]; congr 2; dsimp [μ]; ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdom_on hae).trans_eq ?_
  rw [integral_const_mul, TauCeti.integral_norm_rpow_ball (by dsimp [d]; linarith)
    (by positivity : 0 ≤ 3 * ‖h‖),
    show (finrank ℝ V : ℝ) + (θ - d) = θ by dsimp [d]; ring,
    Real.mul_rpow (by norm_num) hh_pos.le]
  dsimp [d, μ]; ring

private theorem integrableOn_cont_bdd {An : Set V} {φ : V → ℝ} (hAn_meas : MeasurableSet An)
    (hAn_fin : volume An < ⊤) (h0not : (0 : V) ∉ An) (hφ : ContinuousOn φ {0}ᶜ)
    {C : ℝ} (hC : ∀ a ∈ An, |φ a| ≤ C) : IntegrableOn φ An volume := by
  have hmeas : AEStronglyMeasurable φ (volume.restrict An) :=
    (hφ.mono fun a ha ↦
      mem_compl_singleton_iff.mpr fun h0 ↦ h0not (h0 ▸ ha)).aestronglyMeasurable hAn_meas
  have : IsFiniteMeasure (volume.restrict An) := ⟨by simpa using hAn_fin⟩
  refine ⟨hmeas, (hasFiniteIntegral_const C).mono' ?_⟩
  filter_upwards [ae_restrict_mem hAn_meas] with a ha
  simpa [Real.norm_eq_abs] using hC a ha

private theorem fracDrift_far_annulus_le [Nontrivial V] {β θ : ℝ}
    (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hμ₁ : 1 - β + θ < 1)
    {u : V → ℝ} (hu_sup : eSupNorm u < ⊤) (hu_hold : eHomHolderSeminorm (1 - β + θ) u < ⊤)
    (v h e : V) (hh_pos : 0 < ‖h‖) (he_norm : ‖e‖ = 1)
    (hg_diff_int : Integrable (fun a ↦ dirDriftKernel β e a * (u v - u (v - a)) -
      dirDriftKernel β e a * (u (v - h) - u (v - h - a))) volume) :
    |∫ a in (ball (0 : V) (3 * ‖h‖))ᶜ,
        (dirDriftKernel β e a * (u v - u (v - a)) -
          dirDriftKernel β e a * (u (v - h) - u (v - h - a)))| ≤
      (volume : Measure V).real (ball (0 : V) 1) * (4 : ℝ) ^ ((finrank ℝ V : ℝ) + 1 - β + θ) *
          homHolderSeminorm (1 - β + θ) u * ‖h‖ ^ θ +
        (volume : Measure V).real (ball (0 : V) 1) * ((finrank ℝ V : ℝ) *
          ((2 : ℝ) ^ ((finrank ℝ V : ℝ) + 2 - β) +
            ((finrank ℝ V : ℝ) + 2 - β) * (2 : ℝ) ^ ((finrank ℝ V : ℝ) + 3 - β)) *
          (3 : ℝ) ^ (θ - 1) / (1 - θ)) * homHolderSeminorm (1 - β + θ) u * ‖h‖ ^ θ := by
  set dN : ℕ := finrank ℝ V; set d : ℝ := (dN : ℝ)
  have hd_pos : 1 ≤ dN := Module.finrank_pos
  have hd1 : 1 ≤ d := Nat.one_le_cast.mpr hd_pos
  have hθ₁ : θ < 1 := by linarith
  set μ : ℝ := 1 - β + θ; have hμ_pos : 0 < μ := by linarith
  set B1 : ℝ := (volume : Measure V).real (ball (0 : V) 1); have hB1 : 0 ≤ B1 := measureReal_nonneg
  set H : ℝ := homHolderSeminorm μ u; have hH : 0 ≤ H := homHolderSeminorm_nonneg μ u
  set K_lip : ℝ := (2 : ℝ) ^ (d + 2 - β) + (d + 2 - β) * (2 : ℝ) ^ (d + 3 - β)
  have hK_lip : 0 < K_lip := add_pos (Real.rpow_pos_of_pos two_pos _)
    (mul_pos (by linarith) (Real.rpow_pos_of_pos two_pos _))
  have hu_cont : Continuous u := continuous_of_eHomHolderSeminorm_lt_top hμ_pos hu_hold
  have h3h_pos : 0 < 3 * ‖h‖ := by positivity
  set g1 : V → ℝ := fun a ↦ dirDriftKernel β e a * (u v - u (v - a))
  set g2 : V → ℝ := fun a ↦ dirDriftKernel β e a * (u (v - h) - u (v - h - a))
  set A : ℕ → Set V := fun n ↦ ball (0 : V) (n : ℝ) \ ball (0 : V) (3 * ‖h‖)
  have hA_mono : Monotone A := fun m n hmn ↦
    sdiff_subset_sdiff_left (ball_subset_ball (by exact_mod_cast hmn))
  have hA_union : (⋃ n : ℕ, A n) = (ball (0 : V) (3 * ‖h‖))ᶜ := by
    ext a
    simp only [mem_iUnion, A, Set.mem_sdiff, mem_ball, dist_zero_right, mem_compl_iff, not_lt]
    exact ⟨fun ⟨_, _, hge⟩ ↦ hge, fun hge ↦ let ⟨n, hn⟩ := exists_nat_gt ‖a‖; ⟨n, ⟨hn, hge⟩⟩⟩
  have hA_tendsto : Tendsto (fun n : ℕ ↦ |∫ a in A n, (g1 a - g2 a)|) atTop
      (𝓝 |∫ a in (ball (0 : V) (3 * ‖h‖))ᶜ, (g1 a - g2 a)|) := by
    refine continuous_abs.continuousAt.tendsto.comp ?_; rw [← hA_union]
    exact tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_ball.diff measurableSet_ball)
      hA_mono hg_diff_int.integrableOn
  set C_in : ℝ := B1 * (4 : ℝ) ^ (d + μ) * H * ‖h‖ ^ θ
  set C_far : ℝ := B1 * (d * K_lip * (3 : ℝ) ^ (θ - 1) / (1 - θ)) * H * ‖h‖ ^ θ
  set M_u : ℝ := supNorm u
  set err : ℕ → ℝ := fun n ↦
    B1 * ((2 : ℝ) ^ (2 * d + 2 - β) * d * M_u * ‖h‖) * (n : ℝ) ^ (-(2 - β))
  have herr_tendsto : Tendsto (fun n ↦ C_in + C_far + err n) atTop (𝓝 (C_in + C_far)) := by
    suffices h0 : Tendsto err atTop (𝓝 0) by simpa using h0.const_add (C_in + C_far)
    dsimp [err]
    simpa [Function.comp_def] using
      (((tendsto_rpow_neg_atTop (show 0 < 2 - β by linarith)).comp
        tendsto_natCast_atTop_atTop).const_mul _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (5 * ‖h‖)
  refine (le_of_tendsto_of_tendsto hA_tendsto herr_tendsto ?_).trans_eq (by
    dsimp [C_in, C_far, B1, d, dN, K_lip, H, μ]
    rw [show (finrank ℝ V : ℝ) + (1 - β + θ) = (finrank ℝ V : ℝ) + 1 - β + θ by ring])
  filter_upwards [eventually_ge_atTop N₀] with n hn
  set R : ℝ := (n : ℝ)
  have hR_gt : 5 * ‖h‖ < R := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn)
  have hR_pos : 0 < R := by linarith
  set An : Set V := A n
  have hAn_meas : MeasurableSet An := measurableSet_ball.diff measurableSet_ball
  set f_odd : V → ℝ := fun a ↦ (u v - u (v - h)) * dirDriftKernel β e a
  set f_shift : V → ℝ := fun a ↦ dirDriftKernel β e a * (u (v - h - a) - u v)
  set f_main : V → ℝ := fun a ↦ dirDriftKernel β e a * (u (v - a) - u v)
  have hker_rpow_le : ∀ {r : ℝ} {x : V}, 0 < r → r ≤ ‖x‖ →
      |dirDriftKernel β e x| ≤ r ^ (-(d + 1 - β)) := fun {r x} hr hrx ↦ by
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hrx)
    have hk := abs_dirDriftKernel_le β e hx_ne; rw [he_norm, one_mul] at hk
    refine hk.trans ?_
    rw [Real.rpow_neg (norm_pos_iff.mpr hx_ne).le, Real.rpow_neg hr.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_le_rpow hr.le hrx (by linarith))
  have hker_An_bdd : ∀ a ∈ An, |dirDriftKernel β e a| ≤ (3 * ‖h‖) ^ (-(d + 1 - β)) := fun a ha ↦
    hker_rpow_le h3h_pos (by simpa [An, A, Set.mem_sdiff, mem_ball, dist_zero_right] using ha.2)
  have hAn_fin : volume An < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have h0not : (0 : V) ∉ An := by simp [An, A, h3h_pos]
  have hker_cont : ContinuousOn (dirDriftKernel β e) {0}ᶜ :=
    (continuous_id.inner continuous_const).continuousOn.div
      (continuous_norm.continuousOn.rpow_const fun a ha ↦
        Or.inl (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp ha)))
      fun a ha ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _).ne'
  have hodd_int : IntegrableOn f_odd An volume :=
    integrableOn_cont_bdd hAn_meas hAn_fin h0not (continuousOn_const.mul hker_cont) fun a ha ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hker_An_bdd a ha) (abs_nonneg _)
  have hu_sub_bdd : ∀ w a, |u (w - a) - u v| ≤ 2 * M_u := fun w a ↦ (abs_sub _ _).trans (by
    have h1 := norm_le_supNorm hu_sup (w - a); have h2 := norm_le_supNorm hu_sup v
    rw [Real.norm_eq_abs] at h1 h2; dsimp [M_u]; linarith)
  have hshift_int : IntegrableOn f_shift An volume :=
    integrableOn_cont_bdd hAn_meas hAn_fin h0not
      (hker_cont.mul ((hu_cont.comp (continuous_const.sub continuous_id)).sub
        continuous_const).continuousOn) fun a ha ↦ by
      rw [abs_mul]; exact mul_le_mul (hker_An_bdd a ha) (hu_sub_bdd (v - h) a)
        (abs_nonneg _) (by positivity)
  have hmain_int : IntegrableOn f_main An volume :=
    integrableOn_cont_bdd hAn_meas hAn_fin h0not
      (hker_cont.mul ((hu_cont.comp (continuous_const.sub continuous_id)).sub
        continuous_const).continuousOn) fun a ha ↦ by
      rw [abs_mul]; exact mul_le_mul (hker_An_bdd a ha) (hu_sub_bdd v a)
        (abs_nonneg _) (by positivity)
  have hodd_zero : ∫ a in An, f_odd a = 0 := by
    dsimp [f_odd]; rw [integral_const_mul, setIntegral_dirDriftKernel_annulus_eq_zero, mul_zero]
  set f_tr : V → ℝ := fun b ↦ dirDriftKernel β e (b - h) * (u (v - b) - u v)
  set A' : Set V := (MeasurableEquiv.addRight (-h)) ⁻¹' An
  have hA'_meas : MeasurableSet A' := hAn_meas.preimage (MeasurableEquiv.addRight (-h)).measurable
  have hshift_eq : ∫ a in An, f_shift a = ∫ b in A', f_tr b := by
    have hmp := (measurePreserving_add_right volume (-h)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (-h)).measurableEmbedding f_shift An
    rw [← hmp]; refine setIntegral_congr_fun hA'_meas fun b _ ↦ ?_
    simp [f_shift, f_tr, sub_eq_add_neg, add_assoc]
  have hf_tr_int_S : ∀ S : Set V, MeasurableSet S → volume S < ⊤ →
      (∀ b ∈ S, ‖h‖ ≤ ‖b - h‖) → IntegrableOn f_tr S volume := fun S hSm hSf hSb ↦ by
    have hnot : h ∉ S := fun hhS ↦ by
      have h1 := hSb h hhS; rw [sub_self, norm_zero] at h1; linarith
    have htr_cont : ContinuousOn f_tr {h}ᶜ :=
      ((hker_cont.comp (continuous_id.sub continuous_const).continuousOn
        fun b hb ↦ sub_ne_zero.mpr hb).mul
          ((hu_cont.comp (continuous_const.sub continuous_id)).sub
            continuous_const).continuousOn)
    have hmeas : AEStronglyMeasurable f_tr (volume.restrict S) :=
      (htr_cont.mono fun b hb ↦
        mem_compl_singleton_iff.mpr fun heq ↦ hnot (heq ▸ hb)).aestronglyMeasurable hSm
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hSf⟩
    refine ⟨hmeas, (hasFiniteIntegral_const (‖h‖ ^ (-(d + 1 - β)) * (2 * M_u))).mono' ?_⟩
    filter_upwards [ae_restrict_mem hSm] with b hb
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hker_rpow_le hh_pos (hSb b hb)) (hu_sub_bdd v b)
      (abs_nonneg _) (by positivity)
  have hA'_fin : volume A' < ⊤ := by
    have : A' ⊆ ball (0 : V) (R + ‖h‖) := fun b hb ↦ by
      have hbR : ‖b - h‖ < R := by
        simpa [A', An, A, Set.mem_sdiff, mem_ball, dist_zero_right, sub_eq_add_neg] using hb.1
      rw [mem_ball, dist_zero_right]; linarith [norm_sub_norm_le b h]
    exact (measure_mono this).trans_lt measure_ball_lt_top
  have hf_tr_A' : IntegrableOn f_tr A' volume := hf_tr_int_S A' hA'_meas hA'_fin fun b hb ↦ by
    have hge : 3 * ‖h‖ ≤ ‖b - h‖ := by
      simpa [A', An, A, Set.mem_sdiff, mem_ball, dist_zero_right, sub_eq_add_neg] using hb.2
    linarith
  have hf_tr_An : IntegrableOn f_tr An volume := hf_tr_int_S An hAn_meas hAn_fin fun b hb ↦ by
    have hge : 3 * ‖h‖ ≤ ‖b‖ := by
      simpa [An, A, Set.mem_sdiff, mem_ball, dist_zero_right] using hb.2
    linarith [norm_sub_norm_le b h]
  have hsymm_id : (∫ b in A', f_tr b) - (∫ b in An, f_tr b) =
      (∫ b in A' \ An, f_tr b) - (∫ b in An \ A', f_tr b) := by
    have h1 : ∫ b in A', f_tr b = (∫ b in A' \ An, f_tr b) + (∫ b in A' ∩ An, f_tr b) := by
      rw [← setIntegral_union disjoint_sdiff_inter (hA'_meas.inter hAn_meas)
        (hf_tr_A'.mono_set sdiff_subset) (hf_tr_A'.mono_set inter_subset_left), sdiff_union_inter]
    have h2 : ∫ b in An, f_tr b = (∫ b in An \ A', f_tr b) + (∫ b in An ∩ A', f_tr b) := by
      rw [← setIntegral_union disjoint_sdiff_inter (hAn_meas.inter hA'_meas)
        (hf_tr_An.mono_set sdiff_subset) (hf_tr_An.mono_set inter_subset_left), sdiff_union_inter]
    rw [h1, h2, inter_comm An A']; ring
  have hAn_id : ∫ a in An, (g1 a - g2 a) =
      (∫ b in An, (f_tr b - f_main b)) +
        ((∫ b in A' \ An, f_tr b) - (∫ b in An \ A', f_tr b)) := by
    have hsub_add : ∫ x in An, ((f_odd x + f_shift x) - f_main x) =
        ((∫ x in An, f_odd x) + (∫ x in An, f_shift x)) - ∫ x in An, f_main x := by
      have h1 : ∫ x in An, ((f_odd x + f_shift x) - f_main x) =
          (∫ x in An, (f_odd x + f_shift x)) - ∫ x in An, f_main x :=
        integral_sub (hodd_int.add hshift_int) hmain_int
      have h2 : ∫ x in An, (f_odd x + f_shift x) =
          (∫ x in An, f_odd x) + ∫ x in An, f_shift x := integral_add hodd_int hshift_int
      rw [h1, h2]
    have hcongr : ∫ a in An, (g1 a - g2 a) = ∫ x in An, ((f_odd x + f_shift x) - f_main x) :=
      setIntegral_congr_fun hAn_meas fun a _ ↦ by dsimp [g1, g2, f_odd, f_shift, f_main]; ring
    rw [hcongr, hsub_add, hodd_zero, zero_add, hshift_eq, integral_sub hf_tr_An hmain_int,
      ← hsymm_id]; ring
  have hfar_main : |∫ b in An, (f_tr b - f_main b)| ≤ C_far := by
    have hdom_far : IntegrableOn
        (fun b : V ↦ K_lip * ‖h‖ * H * ‖b‖ ^ (θ - 1 - d)) (ball (0 : V) (3 * ‖h‖))ᶜ volume :=
      (integrableOn_norm_rpow_compl_ball h3h_pos (by dsimp [d]; linarith)).const_mul _
    have hsub_compl : An ⊆ (ball (0 : V) (3 * ‖h‖))ᶜ := fun b hb ↦ hb.2
    have hae_far : ∀ᵐ b : V ∂volume.restrict An,
        ‖f_tr b - f_main b‖ ≤ K_lip * ‖h‖ * H * ‖b‖ ^ (θ - 1 - d) := by
      filter_upwards [ae_restrict_mem hAn_meas] with b hb
      have hb_ge : 3 * ‖h‖ ≤ ‖b‖ := by
        simpa [An, A, Set.mem_sdiff, mem_ball, dist_zero_right] using hb.2
      have hb_pos : 0 < ‖b‖ := by linarith
      have hb_ne : b ≠ 0 := norm_pos_iff.mp hb_pos
      have hk := abs_dirDriftKernel_sub_le hβ₁ e hb_ne (show 2 * ‖h‖ ≤ ‖b‖ by linarith)
      rw [he_norm, mul_one] at hk
      have hu_b := norm_transDiff_le_homHolderSeminorm_mul hu_hold v hb_ne
      rw [Real.norm_eq_abs, show u v - u (v - b) = -(u (v - b) - u v) by ring, abs_neg] at hu_b
      rw [Real.norm_eq_abs, show f_tr b - f_main b =
        (dirDriftKernel β e (b - h) - dirDriftKernel β e b) * (u (v - b) - u v) by
          dsimp [f_tr, f_main]; ring, abs_mul]
      calc |dirDriftKernel β e (b - h) - dirDriftKernel β e b| * |u (v - b) - u v|
          ≤ (K_lip * ‖h‖ * ‖b‖ ^ (-(d + 2 - β))) * (H * ‖b‖ ^ μ) :=
            mul_le_mul hk hu_b (abs_nonneg _) (by positivity)
        _ = K_lip * ‖h‖ * H * (‖b‖ ^ (-(d + 2 - β)) * ‖b‖ ^ μ) := by ring
        _ = K_lip * ‖h‖ * H * ‖b‖ ^ (θ - 1 - d) := by
            rw [← Real.rpow_add hb_pos]; congr 2; dsimp [μ]; ring
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hdom_far.mono_set hsub_compl) hae_far).trans ?_
    refine (setIntegral_mono_set hdom_far (Filter.Eventually.of_forall fun b ↦ by positivity)
      hsub_compl.eventuallySubset).trans_eq ?_
    rw [integral_const_mul, integral_norm_rpow_compl_ball h3h_pos (by dsimp [d]; linarith),
      show (finrank ℝ V : ℝ) + (θ - 1 - d) = θ - 1 by dsimp [d, dN]; ring,
      show -(θ - 1 - d) - (finrank ℝ V : ℝ) = 1 - θ by dsimp [d, dN]; ring,
      Real.mul_rpow (by norm_num) hh_pos.le]
    calc K_lip * ‖h‖ * H * (d * B1 * ((3 : ℝ) ^ (θ - 1) * ‖h‖ ^ (θ - 1) / (1 - θ)))
        = B1 * (d * K_lip * (3 : ℝ) ^ (θ - 1) / (1 - θ)) * H *
            (‖h‖ ^ (1 : ℝ) * ‖h‖ ^ (θ - 1)) := by rw [Real.rpow_one]; ring
      _ = C_far := by rw [← Real.rpow_add hh_pos, add_sub_cancel]
  set S_in : Set V := ball (0 : V) (4 * ‖h‖) \ ball (0 : V) (2 * ‖h‖)
  set S_out : Set V := ball (0 : V) (R + ‖h‖) \ ball (0 : V) (R - ‖h‖)
  have hsymm_sub : (A' \ An) ∪ (An \ A') ⊆ S_in ∪ S_out := by
    intro b hb
    have hbh1 := norm_sub_norm_le b h
    have hbh3 : ‖b - h‖ ≤ ‖b‖ + ‖h‖ := norm_sub_le b h
    rcases hb with ⟨hbA', hbAn⟩ | ⟨hbAn, hbA'⟩
    · have h1 : ‖b - h‖ < R ∧ 3 * ‖h‖ ≤ ‖b - h‖ := by
        simpa [A', An, A, Set.mem_sdiff, mem_ball, dist_zero_right, dist_eq_norm,
          sub_eq_add_neg] using hbA'
      by_cases hbR : ‖b‖ < R
      · have hb3 : ‖b‖ < 3 * ‖h‖ := by
          by_contra hc; exact hbAn ⟨by simpa using hbR, by simpa using hc⟩
        exact Or.inl ⟨by simp [dist_zero_right]; linarith, by simp [dist_zero_right]; linarith⟩
      · exact Or.inr ⟨by simp [dist_zero_right]; linarith,
          by simp [dist_zero_right]; linarith [not_lt.mp hbR]⟩
    · have h1 : ‖b‖ < R ∧ 3 * ‖h‖ ≤ ‖b‖ := by
        simpa [An, A, Set.mem_sdiff, mem_ball, dist_zero_right] using hbAn
      by_cases hbR : ‖b - h‖ < R
      · have hb3 : ‖b - h‖ < 3 * ‖h‖ := by
          by_contra hc
          exact hbA' ⟨by simpa [dist_eq_norm, sub_eq_add_neg] using hbR,
            by simpa [dist_eq_norm, sub_eq_add_neg] using hc⟩
        exact Or.inl ⟨by simp [dist_zero_right]; linarith, by simp [dist_zero_right]; linarith⟩
      · exact Or.inr ⟨by simp [dist_zero_right]; linarith,
          by simp [dist_zero_right]; linarith [not_lt.mp hbR]⟩
  have hSin_meas : MeasurableSet S_in := measurableSet_ball.diff measurableSet_ball
  have hSout_meas : MeasurableSet S_out := measurableSet_ball.diff measurableSet_ball
  have hSin_fin : volume S_in < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have hSout_fin : volume S_out < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have hf_tr_Sin : IntegrableOn f_tr S_in volume :=
    hf_tr_int_S S_in hSin_meas hSin_fin fun b hb ↦ by
      have : 2 * ‖h‖ ≤ ‖b‖ := by
        simpa [S_in, Set.mem_sdiff, mem_ball, dist_zero_right] using hb.2
      linarith [norm_sub_norm_le b h]
  have hf_tr_Sout : IntegrableOn f_tr S_out volume :=
    hf_tr_int_S S_out hSout_meas hSout_fin fun b hb ↦ by
      have : R - ‖h‖ ≤ ‖b‖ := by
        simpa [S_out, Set.mem_sdiff, mem_ball, dist_zero_right] using hb.2
      linarith [norm_sub_norm_le b h]
  have hSin_bound : ∫ b in S_in, |f_tr b| ≤ C_in := by
    have hpt_in : ∀ b ∈ S_in, |f_tr b| ≤ (4 : ℝ) ^ μ * H * ‖h‖ ^ (θ - d) := fun b hb ↦ by
      have hb_lt : ‖b‖ < 4 * ‖h‖ := by
        simpa [S_in, Set.mem_sdiff, mem_ball, dist_zero_right] using hb.1
      have hb_ge : 2 * ‖h‖ ≤ ‖b‖ := by
        simpa [S_in, Set.mem_sdiff, mem_ball, dist_zero_right] using hb.2
      have hu_b : |u (v - b) - u v| ≤ H * (4 * ‖h‖) ^ μ := by
        have h1 := norm_transDiff_le_homHolderSeminorm_mul hu_hold v
          (norm_pos_iff.mp (by linarith : 0 < ‖b‖))
        rw [Real.norm_eq_abs, show u v - u (v - b) = -(u (v - b) - u v) by ring, abs_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg b) hb_lt.le hμ_pos.le) hH)
      rw [abs_mul]
      calc |dirDriftKernel β e (b - h)| * |u (v - b) - u v|
          ≤ ‖h‖ ^ (-(d + 1 - β)) * (H * (4 * ‖h‖) ^ μ) :=
            mul_le_mul (hker_rpow_le hh_pos (by linarith [norm_sub_norm_le b h])) hu_b
              (abs_nonneg _) (by positivity)
        _ = (4 : ℝ) ^ μ * H * (‖h‖ ^ (-(d + 1 - β)) * ‖h‖ ^ μ) := by
            rw [Real.mul_rpow (by norm_num) hh_pos.le]; ring
        _ = (4 : ℝ) ^ μ * H * ‖h‖ ^ (θ - d) := by
            rw [← Real.rpow_add hh_pos]; congr 2; dsimp [μ]; ring
    have h1 := norm_setIntegral_le_of_norm_le_const hSin_fin (f := fun b ↦ |f_tr b|)
      fun b hb ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_in b hb
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
    have hvol_in : (volume : Measure V).real S_in ≤ (4 * ‖h‖) ^ dN * B1 :=
      (measureReal_mono sdiff_subset measure_ball_lt_top.ne).trans_eq
        (measureReal_ball_eq (by positivity))
    refine h1.trans ((mul_le_mul_of_nonneg_left hvol_in (by positivity)).trans_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (4 : ℝ) dN, ← Real.rpow_natCast ‖h‖ dN]
    calc (4 : ℝ) ^ μ * H * ‖h‖ ^ (θ - d) * (((4 : ℝ) ^ (dN : ℝ) * ‖h‖ ^ (dN : ℝ)) * B1)
        = B1 * ((4 : ℝ) ^ (dN : ℝ) * (4 : ℝ) ^ μ) * H * (‖h‖ ^ (θ - d) * ‖h‖ ^ (dN : ℝ)) := by
          ring
      _ = C_in := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add hh_pos]; dsimp [C_in, d]; congr 3; ring
  have hSout_bound : ∫ b in S_out, |f_tr b| ≤ err n := by
    have hpt_out : ∀ b ∈ S_out, |f_tr b| ≤
        (2 : ℝ) ^ (d + 2 - β) * M_u * R ^ (-(d + 1 - β)) := fun b hb ↦ by
      have hb_ge : R - ‖h‖ ≤ ‖b‖ := by
        simpa [S_out, Set.mem_sdiff, mem_ball, dist_zero_right] using hb.2
      rw [abs_mul]
      calc |dirDriftKernel β e (b - h)| * |u (v - b) - u v|
          ≤ (R / 2) ^ (-(d + 1 - β)) * (2 * M_u) :=
            mul_le_mul (hker_rpow_le (half_pos hR_pos) (by linarith [norm_sub_norm_le b h]))
              (hu_sub_bdd v b) (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (d + 2 - β) * M_u * R ^ (-(d + 1 - β)) := by
            rw [Real.rpow_neg (half_pos hR_pos).le, Real.div_rpow hR_pos.le two_pos.le, inv_div,
              div_eq_mul_inv, ← Real.rpow_neg hR_pos.le,
              show (2 : ℝ) ^ (d + 1 - β) * R ^ (-(d + 1 - β)) * (2 * M_u) =
                ((2 : ℝ) ^ (d + 1 - β) * (2 : ℝ) ^ (1 : ℝ)) * M_u * R ^ (-(d + 1 - β)) by
                  rw [Real.rpow_one]; ring,
              ← Real.rpow_add two_pos]; congr 3; ring
    have h1 := norm_setIntegral_le_of_norm_le_const hSout_fin (f := fun b ↦ |f_tr b|)
      fun b hb ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_out b hb
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
    have hvol_out : (volume : Measure V).real S_out ≤
        (d * (2 * R) ^ (dN - 1) * (2 * ‖h‖)) * B1 := by
      have hvol_diff : (volume : Measure V).real S_out =
          ((R + ‖h‖) ^ dN - (R - ‖h‖) ^ dN) * B1 := by
        rw [measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball
            measure_ball_lt_top.ne, measureReal_ball_eq (by linarith : 0 < R + ‖h‖),
          measureReal_ball_eq (by linarith : 0 < R - ‖h‖)]
        dsimp [B1]; ring
      rw [hvol_diff]; refine mul_le_mul_of_nonneg_right ?_ hB1
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ ↦ t ^ dN) (f' := fun t : ℝ ↦ (dN : ℝ) * t ^ (dN - 1))
        (fun t _ ↦ (hasDerivAt_pow dN t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg dN),
            abs_of_nonneg (pow_nonneg ht.1 _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (Nat.cast_nonneg dN))
        (convex_Icc 0 (2 * R))
        (show R - ‖h‖ ∈ Icc 0 (2 * R) from ⟨by linarith, by linarith⟩)
        (show R + ‖h‖ ∈ Icc 0 (2 * R) from ⟨by linarith, by linarith⟩)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have h2 : |R + ‖h‖ - (R - ‖h‖)| = 2 * ‖h‖ := by
        rw [show (R + ‖h‖) - (R - ‖h‖) = 2 * ‖h‖ by ring, abs_of_nonneg (by positivity)]
      rw [h2] at hmvt; exact (le_abs_self _).trans hmvt
    have hM_u : 0 ≤ M_u := supNorm_nonneg u
    refine h1.trans ((mul_le_mul_of_nonneg_left hvol_out (by positivity)).trans_eq ?_)
    have hpow_R : R ^ (-(d + 1 - β)) * (2 * R) ^ (dN - 1) =
        (2 : ℝ) ^ (d - 1) * R ^ (-(2 - β)) := by
      rw [mul_pow, ← Real.rpow_natCast (2 : ℝ) (dN - 1), ← Real.rpow_natCast R (dN - 1),
        Nat.cast_sub hd_pos, Nat.cast_one]
      calc R ^ (-(d + 1 - β)) * ((2 : ℝ) ^ (d - 1) * R ^ (d - 1))
          = (2 : ℝ) ^ (d - 1) * (R ^ (-(d + 1 - β)) * R ^ (d - 1)) := by ring
        _ = (2 : ℝ) ^ (d - 1) * R ^ (-(2 - β)) := by
            rw [← Real.rpow_add hR_pos]; congr 2; dsimp [d]; ring
    have h2p : (2 : ℝ) ^ (d + 2 - β) * (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (d - 1) =
        (2 : ℝ) ^ (2 * d + 2 - β) := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    calc (2 : ℝ) ^ (d + 2 - β) * M_u * R ^ (-(d + 1 - β)) *
          (d * (2 * R) ^ (dN - 1) * (2 * ‖h‖) * B1)
        = B1 * (((2 : ℝ) ^ (d + 2 - β) * (2 : ℝ) ^ (1 : ℝ) *
            (R ^ (-(d + 1 - β)) * (2 * R) ^ (dN - 1))) * d * M_u * ‖h‖) := by
          rw [Real.rpow_one]; ring
      _ = err n := by rw [hpow_R]; dsimp [err, R]; rw [← h2p]; ring
  have hsymm_bound : |(∫ b in A' \ An, f_tr b) - (∫ b in An \ A', f_tr b)| ≤ C_in + err n := by
    have hdisj : Disjoint (A' \ An) (An \ A') :=
      disjoint_iff_inf_le.mpr fun b ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ h1 h2
    have hSin_abs : IntegrableOn (fun b ↦ |f_tr b|) S_in volume :=
      hf_tr_Sin.integrable.norm.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hSout_abs : IntegrableOn (fun b ↦ |f_tr b|) S_out volume :=
      hf_tr_Sout.integrable.norm.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have habs_int : IntegrableOn (fun b ↦ |f_tr b|) (S_in ∪ S_out) volume :=
      hSin_abs.union hSout_abs
    calc |(∫ b in A' \ An, f_tr b) - (∫ b in An \ A', f_tr b)|
        ≤ |∫ b in A' \ An, f_tr b| + |∫ b in An \ A', f_tr b| := abs_sub _ _
      _ ≤ (∫ b in A' \ An, |f_tr b|) + (∫ b in An \ A', |f_tr b|) := by
          gcongr <;> exact (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
      _ = ∫ b in (A' \ An) ∪ (An \ A'), |f_tr b| :=
          (setIntegral_union hdisj (hAn_meas.diff hA'_meas)
            (habs_int.mono_set (subset_union_left.trans hsymm_sub))
            (habs_int.mono_set (subset_union_right.trans hsymm_sub))).symm
      _ ≤ ∫ b in S_in ∪ S_out, |f_tr b| :=
          setIntegral_mono_set habs_int (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hsymm_sub.eventuallySubset
      _ ≤ (∫ b in S_in, |f_tr b|) + (∫ b in S_out, |f_tr b|) := by
          have hdecomp : ∫ b in S_in ∪ S_out, |f_tr b| =
              (∫ b in S_in, |f_tr b|) + ∫ b in S_out \ S_in, |f_tr b| := by
            rw [← Set.union_sdiff_self (s := S_in) (t := S_out)]
            exact setIntegral_union disjoint_sdiff_self_right (hSout_meas.diff hSin_meas)
              (habs_int.mono_set subset_union_left)
              (habs_int.mono_set (sdiff_subset.trans subset_union_right))
          rw [hdecomp]
          exact add_le_add le_rfl (setIntegral_mono_set (habs_int.mono_set subset_union_right)
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) sdiff_subset.eventuallySubset)
      _ ≤ C_in + err n := add_le_add hSin_bound hSout_bound
  rw [hAn_id]; exact (abs_add_le _ _).trans (by linarith [hfar_main, hsymm_bound])

/-- **Velocity $v$-Hölder Schauder estimate for `singularFracDrift`.** -/
theorem eHomHolderSeminorm_singularFracDrift_le [Nontrivial V] {β θ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hμ₁ : 1 - β + θ < 1)
    {u : V → ℝ} (hu_sup : eSupNorm u < ⊤) (hu_hold : eHomHolderSeminorm (1 - β + θ) u < ⊤) :
    eHomHolderSeminorm θ (singularFracDrift β u) ≤
      ENNReal.ofReal (fracDriftHolderConst (finrank ℝ V) β θ
        ((volume : Measure V).real (ball (0 : V) 1)) * homHolderSeminorm (1 - β + θ) u) := by
  set dN : ℕ := finrank ℝ V; set d : ℝ := (dN : ℝ)
  have hd_pos : 1 ≤ dN := Module.finrank_pos
  have hθ₁ : θ < 1 := by linarith
  set μ : ℝ := 1 - β + θ; have hμ_gt : 1 - β < μ := by dsimp [μ]; linarith
  set B1 : ℝ := (volume : Measure V).real (ball (0 : V) 1)
  set H : ℝ := homHolderSeminorm μ u; have hH : 0 ≤ H := homHolderSeminorm_nonneg μ u
  have hc_pos : 0 < fracDriftConst dN β := fracDriftConst_pos hd_pos hβ₀ hβ₁
  have hC_nonneg : 0 ≤ fracDriftHolderConst dN β θ B1 * H :=
    mul_nonneg (fracDriftHolderConst_nonneg hd_pos hβ₀ hβ₁ hθ₀ hθ₁ measureReal_nonneg) hH
  rw [eHomHolderSeminorm_le_ofReal_iff hC_nonneg]; intro v h hh
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  set w : V := singularFracDrift β u v - singularFracDrift β u (v - h)
  by_cases hw : w = 0
  · change ‖w‖ ≤ _; rw [hw, norm_zero]; exact mul_nonneg hC_nonneg (by positivity)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set e : V := ‖w‖⁻¹ • w
  have he_norm : ‖e‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have hw_eq : ‖w‖ = ⟪w, e⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ hw_pos.ne', one_mul]
  have hint_v := (norm_singularFracDrift_le_supNorm_holder hβ₀ hβ₁ hμ_gt hu_sup hu_hold v).1
  have hint_vh :=
    (norm_singularFracDrift_le_supNorm_holder hβ₀ hβ₁ hμ_gt hu_sup hu_hold (v - h)).1
  set g1 : V → ℝ := fun a ↦ dirDriftKernel β e a * (u v - u (v - a))
  set g2 : V → ℝ := fun a ↦ dirDriftKernel β e a * (u (v - h) - u (v - h - a))
  have hg1_int : Integrable g1 volume :=
    ((innerSL ℝ e).integrable_comp hint_v).congr (Filter.Eventually.of_forall fun a ↦ by
      simp only [innerSL_apply_apply, fracDriftIntegrand_def, real_inner_smul_right,
        real_inner_comm e a, g1, dirDriftKernel]; ring)
  have hg2_int : Integrable g2 volume :=
    ((innerSL ℝ e).integrable_comp hint_vh).congr (Filter.Eventually.of_forall fun a ↦ by
      simp only [innerSL_apply_apply, fracDriftIntegrand_def, real_inner_smul_right,
        real_inner_comm e a, g2, dirDriftKernel]; ring)
  have hg_diff_int : Integrable (fun a ↦ g1 a - g2 a) volume := hg1_int.sub hg2_int
  have hw_int : ‖w‖ = fracDriftConst dN β * ∫ a : V, (g1 a - g2 a) := by
    rw [hw_eq, show w = singularFracDrift β u v - singularFracDrift β u (v - h) from rfl,
      inner_sub_left, inner_singularFracDrift_eq_directionalFracDrift e hint_v,
      inner_singularFracDrift_eq_directionalFracDrift e hint_vh,
      directionalFracDrift_apply, directionalFracDrift_apply, smul_eq_mul, smul_eq_mul,
      ← mul_sub, show (∫ a : V, (⟪a, e⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) •
        (u v - u (v - a))) = ∫ a : V, g1 a from rfl,
      show (∫ a : V, (⟪a, e⟫ / ‖a‖ ^ ((finrank ℝ V : ℝ) + 2 - β)) •
        (u (v - h) - u (v - h - a))) = ∫ a : V, g2 a from rfl,
      (integral_sub hg1_int hg2_int).symm]
  have hnear_bound := fracDrift_near_annulus_le hθ₀ hu_hold v h e hh_pos he_norm
  have hfar_bound := fracDrift_far_annulus_le hβ₁ hθ₀ hμ₁ hu_sup hu_hold v h e hh_pos
    he_norm hg_diff_int
  have htot_split : ∫ a : V, (g1 a - g2 a) =
      (∫ a in ball (0 : V) (3 * ‖h‖), (g1 a - g2 a)) +
        (∫ a in (ball (0 : V) (3 * ‖h‖))ᶜ, (g1 a - g2 a)) :=
    (integral_add_compl measurableSet_ball hg_diff_int).symm
  change ‖w‖ ≤ _; rw [hw_int, htot_split]
  calc fracDriftConst dN β * ((∫ a in ball (0 : V) (3 * ‖h‖), (g1 a - g2 a)) +
        (∫ a in (ball (0 : V) (3 * ‖h‖))ᶜ, (g1 a - g2 a)))
      ≤ fracDriftConst dN β *
          (|∫ a in ball (0 : V) (3 * ‖h‖), (g1 a - g2 a)| +
            |∫ a in (ball (0 : V) (3 * ‖h‖))ᶜ, (g1 a - g2 a)|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_add_le _ _)) hc_pos.le
    _ ≤ fracDriftConst dN β * (B1 * (2 * d * (3 : ℝ) ^ θ / θ) * H * ‖h‖ ^ θ +
          (B1 * (4 : ℝ) ^ (d + 1 - β + θ) * H * ‖h‖ ^ θ +
            B1 * (d * ((2 : ℝ) ^ (d + 2 - β) + (d + 2 - β) * (2 : ℝ) ^ (d + 3 - β)) *
              (3 : ℝ) ^ (θ - 1) / (1 - θ)) * H * ‖h‖ ^ θ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hnear_bound hfar_bound) hc_pos.le
    _ = fracDriftHolderConst dN β θ B1 * H * ‖h‖ ^ θ := by
        dsimp [fracDriftHolderConst, B1, H, μ, d, dN]; ring

/-- **Velocity-slice $v$-Hölder Schauder estimate for `singularFracDriftSnd` on $X \times V$.** -/
theorem eHomHolderSnd_singularFracDriftSnd_le [Nontrivial V] {β θ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hμ₁ : 1 - β + θ < 1)
    {f : X × V → ℝ} (hf_sup : eSupNorm f < ⊤) (hf_v : eHomHolderSnd (1 - β + θ) f < ⊤) :
    eHomHolderSnd θ (singularFracDriftSnd β f) ≤
      ENNReal.ofReal (fracDriftHolderConst (finrank ℝ V) β θ
        ((volume : Measure V).real (ball (0 : V) 1)) * homHolderSnd (1 - β + θ) f) := by
  rw [eHomHolderSnd_def]
  refine iSup_le fun x ↦ ?_
  have hsup_x : eSupNorm (fun w ↦ f (x, w)) < ⊤ :=
    lt_of_le_of_lt (by rw [eSupNorm_le_iff]; exact fun w ↦ enorm_le_eSupNorm f (x, w)) hf_sup
  have hv_x : eHomHolderSeminorm (1 - β + θ) (fun w ↦ f (x, w)) < ⊤ := by
    rw [eHomHolderSnd_def] at hf_v
    exact lt_of_le_of_lt
      (le_iSup (fun x' ↦ eHomHolderSeminorm (1 - β + θ) (fun w ↦ f (x', w))) x) hf_v
  have hslice_eq : (fun v ↦ singularFracDriftSnd β f (x, v)) =
      singularFracDrift β (fun w ↦ f (x, w)) := by ext v; rw [singularFracDriftSnd_apply]
  rw [hslice_eq]
  refine (eHomHolderSeminorm_singularFracDrift_le hβ₀ hβ₁ hθ₀ hμ₁ hsup_x hv_x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ?_))
  · rw [homHolderSeminorm_def, homHolderSnd_def, eHomHolderSnd_def]
    exact ENNReal.toReal_mono (by rw [← eHomHolderSnd_def]; exact hf_v.ne)
      (le_iSup (fun x' ↦ eHomHolderSeminorm (1 - β + θ) (fun w ↦ f (x', w))) x)
  · exact fracDriftHolderConst_nonneg Module.finrank_pos hβ₀ hβ₁ hθ₀ (by linarith)
      measureReal_nonneg

end DriftSchauderEstimates

end FractionalKineticKernel
