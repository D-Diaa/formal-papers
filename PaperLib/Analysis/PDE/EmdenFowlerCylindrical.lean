/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.OneDimSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Emden–Fowler Logarithmic-Spherical Coordinates and Sharp Radial CKN Lower Bound

This module develops polar disintegration on `ℝ^n`, spherical coordinate moments of linear
harmonics `θ ↦ θ_i` on `S^{n - 1}`, the logarithmic radial change of variables `r = exp t`,
Euclidean gradients in logarithmic-spherical coordinates, and the sharp radial lower bound for
Caffarelli–Kohn–Nirenberg (CKN) weighted Sobolev inequalities under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.integral_eq_integral_toSphere_Ioi`,
  `PaperLib.Analysis.PDE.toSphere_real_univ_pos`,
  `PaperLib.Analysis.PDE.integral_toSphere_coord_zero`,
  `PaperLib.Analysis.PDE.integral_toSphere_coord_sq`:
  polar disintegration and spherical moments of first-order coordinates on `S^{n - 1}`.
* `PaperLib.Analysis.PDE.setIntegral_Ioi_eq_integral_exp`,
  `PaperLib.Analysis.PDE.integral_deriv_sub_mul_sq`:
  logarithmic substitution `r = exp t` and radial cross-term cancellation.
* `PaperLib.Analysis.PDE.hasGradientAt_radial_log`,
  `PaperLib.Analysis.PDE.hasGradientAt_coord_div_norm`:
  exact Euclidean gradients for logarithmic-radial and first-spherical-harmonic functions.
* `PaperLib.Analysis.PDE.ckn_radial_sharp_lower_bound`:
  sharp radial lower bound for the CKN Rayleigh quotient on `C^1_c(ℝ^n \ {0})`.

## References

* F. Catrina and Z.-Q. Wang, *On the Caffarelli–Kohn–Nirenberg inequalities: sharp constants,
  existence (and nonexistence), and symmetry of extremal functions*, Comm. Pure Appl. Math.
  **54** (2001), no. 2, 229–258.
* L. Caffarelli, R. Kohn, and L. Nirenberg, *First order interpolation inequalities with weights*,
  Compos. Math. **53** (1984), no. 3, 259–275.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.Sobolev
open scoped ENNReal Gradient InnerProductSpace Interval NNReal Topology

namespace PaperLib.Analysis.PDE

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, fun h ↦
    (by norm_num : (1 : ℝ) ≠ 0) (by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h)⟩⟩

/-- Polar disintegration of an integrable function `F : ℝ^n → ℝ` (`0 < n`) into an iterated
integral over the unit sphere `sphere 0 1` and radius `r ∈ (0, ∞)` with weight `r ^ (n - 1)`. -/
theorem integral_eq_integral_toSphere_Ioi {n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F volume) :
    ∫ x, F x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p ↦ F (p.2.1 • p.1.1)
  have hcomp : g ∘ homeomorphUnitSphereProd E = fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1 := by
    funext x
    simp only [g, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]
  have hF_comap : Integrable (fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1) (μ.comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) (μ.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  have hg_int : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
    exact hF_comap
  calc ∫ x, F x ∂μ
      = ∫ x : ({(0 : E)}ᶜ : Set E), F x.1 ∂(μ.comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
          have h := hmp.integral_comp (Homeomorph.measurableEmbedding _) g
          simpa only [Function.comp_def, ← congrFun hcomp] using h
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r : Ioi (0 : ℝ), g (θ, r) ∂(Measure.volumeIoiPow (n - 1))) ∂μ.toSphere :=
          integral_prod g hg_int
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : E))) ∂μ.toSphere := by
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          simp only [g, Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul
              ((measurable_subtype_coe.pow_const _).real_toNNReal),
            integral_subtype_comap measurableSet_Ioi
              fun r ↦ Real.toNNReal (r ^ (n - 1)) • F (r • (θ : E))]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]

/-- Strict positivity of the total surface measure of the unit sphere `S^{n - 1} ⊂ ℝ^n`
(`0 < n`). -/
theorem toSphere_real_univ_pos {n : ℕ} (hn : 0 < n) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  rw [Measure.real, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
  refine ENNReal.toReal_pos ?_ ?_
  · exact mul_ne_zero (by exact_mod_cast hn.ne')
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) measure_ball_lt_top.ne

private lemma integral_pow_Ioo_zero_one (k : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ k = 1 / ((k : ℝ) + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

/-- Vanishing of the first spherical moment `∫_{S^{n - 1}} θ_i dσ = 0` (`0 < n`). -/
theorem integral_toSphere_coord_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (θ : EuclideanSpace ℝ (Fin n)) i
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → ℝ := (ball (0 : E) 1).indicator (fun x ↦ x i)
  have hF_int : Integrable F volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
    exact ((EuclideanSpace.proj i).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hF_zero : ∫ x : E, F x = 0 := by
    have hneg : ∫ x : E, F (-x) = ∫ x : E, F x :=
      (Measure.measurePreserving_neg (volume : Measure E)).integral_comp
        (Homeomorph.neg E).measurableEmbedding F
    have hodd : ∀ x : E, F (-x) = -F x := fun x ↦ by
      dsimp only [F]
      by_cases hx : x ∈ ball (0 : E) 1
      · have hx' : -x ∈ ball (0 : E) 1 := by simpa using hx
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
        rfl
      · have hx' : -x ∉ ball (0 : E) 1 := by simpa using hx
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, neg_zero]
    simp_rw [hodd, integral_neg] at hneg
    linarith
  have hpol := integral_eq_integral_toSphere_Ioi hn hF_int
  have hrad : ∀ θ : sphere (0 : E) 1,
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : E)) =
        (1 / ((n : ℝ) + 1)) * (θ : E) i := by
    intro θ
    have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have heq : EqOn (fun r : ℝ ↦ r ^ (n - 1) * F (r • (θ : E)))
        ((Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦ r ^ n * (θ : E) i)) (Ioi (0 : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hnorm : ‖r • (θ : E)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hθ, mul_one]
      by_cases hr1 : r < 1
      · have hmem : r • (θ : E) ∈ ball (0 : E) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hr1
        have hmem' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos, hr1⟩
        simp only [F, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
        change r ^ (n - 1) * (r * (θ : E) i) = r ^ n * (θ : E) i
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      · have hnot : r • (θ : E) ∉ ball (0 : E) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hr1
        have hnot' : r ∉ Ioo (0 : ℝ) 1 := fun h ↦ hr1 h.2
        simp [F, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot']
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_mul_const, integral_pow_Ioo_zero_one n]
  simp_rw [hrad, integral_const_mul] at hpol
  rw [hF_zero] at hpol
  have hden : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hpol.symm).resolve_left hden

private def coordSwapIso {n : ℕ} (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun k ↦ x (Equiv.swap i j k))
  invFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun k ↦ x (Equiv.swap i j k))
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.swap i j) _ _ fun k ↦ rfl

/-- Second spherical coordinate moment `∫_{S^{n - 1}} θ_i^2 dσ = σ(S^{n - 1}) / n` (`0 < n`). -/
theorem integral_toSphere_coord_sq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ((θ : EuclideanSpace ℝ (Fin n)) i) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ / (n : ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hval : ∀ j : Fin n,
      ∫ θ : sphere (0 : E) 1, ((θ : E) j) ^ 2 ∂σ =
        ∫ θ : sphere (0 : E) 1, ((θ : E) i) ^ 2 ∂σ := by
    intro j
    let G : Fin n → E → ℝ := fun k ↦ (ball (0 : E) 1).indicator (fun x ↦ (x k) ^ 2)
    have hG_int : ∀ k, Integrable (G k) volume := fun k ↦ by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
      exact (((EuclideanSpace.proj k).continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hG_eq : ∫ x : E, G j x = ∫ x : E, G i x := by
      let T := coordSwapIso i j
      have hmp : MeasurePreserving T volume volume := T.measurePreserving
      have hcomp : ∫ x : E, G i (T x) = ∫ x : E, G i x :=
        hmp.integral_comp T.toHomeomorph.measurableEmbedding (G i)
      rw [← hcomp]
      congr 1; funext x
      simp only [G, Set.indicator, mem_ball_zero_iff, T.norm_map]
      split_ifs <;> simp [T, coordSwapIso]
    have hpol : ∀ k : Fin n,
        ∫ x : E, G k x =
          (1 / ((n : ℝ) + 2)) * ∫ θ : sphere (0 : E) 1, ((θ : E) k) ^ 2 ∂σ := by
      intro k
      rw [integral_eq_integral_toSphere_Ioi hn (hG_int k)]
      have hrad : ∀ θ : sphere (0 : E) 1,
          ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * G k (r • (θ : E)) =
            (1 / ((n : ℝ) + 2)) * ((θ : E) k) ^ 2 := by
        intro θ
        have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
        have heq : EqOn (fun r : ℝ ↦ r ^ (n - 1) * G k (r • (θ : E)))
            ((Ioo (0 : ℝ) 1).indicator (fun r : ℝ ↦ r ^ (n + 1) * ((θ : E) k) ^ 2))
            (Ioi (0 : ℝ)) := by
          intro r hr
          have hr_pos : 0 < r := mem_Ioi.mp hr
          have hnorm : ‖r • (θ : E)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hθ, mul_one]
          by_cases hr1 : r < 1
          · have hmem : r • (θ : E) ∈ ball (0 : E) 1 := by
              rw [mem_ball_zero_iff, hnorm]; exact hr1
            have hmem' : r ∈ Ioo (0 : ℝ) 1 := ⟨hr_pos, hr1⟩
            simp only [G, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
            change r ^ (n - 1) * (r * (θ : E) k) ^ 2 = r ^ (n + 1) * ((θ : E) k) ^ 2
            rw [mul_pow, ← mul_assoc, ← pow_add, show n - 1 + 2 = n + 1 by omega]
          · have hnot : r • (θ : E) ∉ ball (0 : E) 1 := by
              rw [mem_ball_zero_iff, hnorm]; exact hr1
            have hnot' : r ∉ Ioo (0 : ℝ) 1 := fun h ↦ hr1 h.2
            simp [G, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot']
        rw [setIntegral_congr_fun measurableSet_Ioi heq,
          setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
          integral_mul_const, integral_pow_Ioo_zero_one (n + 1)]
        push_cast; ring
      simp_rw [hrad, integral_const_mul]
      rfl
    rw [hpol j, hpol i] at hG_eq
    have hden : (1 : ℝ) / ((n : ℝ) + 2) ≠ 0 := by positivity
    exact mul_left_cancel₀ hden hG_eq
  have : Nontrivial E := nontrivial_euclideanSpace_of_pos hn
  have hint_j : ∀ j : Fin n, Integrable (fun θ : sphere (0 : E) 1 ↦ ((θ : E) j) ^ 2) σ := fun j ↦
    (((EuclideanSpace.proj j).continuous.comp
      continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsi : ∀ s : Finset (Fin n),
      Integrable (fun θ : sphere (0 : E) 1 ↦ ∑ j ∈ s, ((θ : E) j) ^ 2) σ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons b t hb iht =>
      have heq : (fun θ : sphere (0 : E) 1 ↦ ∑ j ∈ Finset.cons b t hb, ((θ : E) j) ^ 2) =
          fun θ : sphere (0 : E) 1 ↦ ((θ : E) b) ^ 2 + ∑ j ∈ t, ((θ : E) j) ^ 2 :=
        funext fun θ ↦ Finset.sum_cons hb
      rw [heq]
      exact (hint_j b).add iht
  have hsum_eq : ∀ s : Finset (Fin n),
      ∑ j ∈ s, ∫ θ : sphere (0 : E) 1, ((θ : E) j) ^ 2 ∂σ =
        ∫ θ : sphere (0 : E) 1, ∑ j ∈ s, ((θ : E) j) ^ 2 ∂σ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, ih, ← integral_add (hint_j a) (hsi s)]
      congr 1; funext θ; rw [Finset.sum_cons]
  have hsum : ∑ j : Fin n, ∫ θ : sphere (0 : E) 1, ((θ : E) j) ^ 2 ∂σ = σ.real univ := by
    rw [hsum_eq Finset.univ]
    have hpt : ∀ θ : sphere (0 : E) 1, ∑ j : Fin n, ((θ : E) j) ^ 2 = (1 : ℝ) := fun θ ↦ by
      have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hθ
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp_rw [hpt, integral_const, smul_eq_mul, mul_one]
  simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [eq_div_iff hn_pos.ne', mul_comm]
  exact hsum

/-- Logarithmic change of variables `r = exp t`: `∫_{r > 0} g(r) dr = ∫_ℝ exp(t) g(exp(t)) dt`. -/
theorem setIntegral_Ioi_eq_integral_exp (g : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), g r = ∫ t : ℝ, Real.exp t * g (Real.exp t) := by
  have h := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn g
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  rw [h]
  congr 1; funext t
  rw [abs_of_pos (Real.exp_pos t), smul_eq_mul]

/-- Cancellation of the radial cross term for `f ∈ C^1_c(ℝ)`:
`∫ (f' - α f)^2 = ∫ (f'^2 + α^2 f^2)`. -/
theorem integral_deriv_sub_mul_sq {α : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) :
    ∫ t : ℝ, (deriv f t - α * f t) ^ 2 = ∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2) := by
  have h1 : Integrable (fun t : ℝ ↦ deriv f t ^ 2 + α ^ 2 * f t ^ 2) :=
    (((hf.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.deriv fun t ht ↦
        subset_closure (fun h0 ↦ ht (by simp [h0])))).add
    ((continuous_const.mul (hf.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp fun t ht ↦
        subset_closure (fun h0 ↦ ht (by simp [h0]))))
  have h2 : Integrable (fun t : ℝ ↦ 2 * f t * deriv f t) :=
    ((continuous_const.mul hf.continuous).mul
      (hf.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp fun t ht ↦
        subset_closure (fun h0 ↦ ht (by simp [h0])))
  have hcross : ∫ t : ℝ, (2 * f t * deriv f t) = 0 := by
    have hd : ∀ t, HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * deriv f t) t := fun t ↦ by
      have h := (hf.differentiable one_ne_zero t).hasDerivAt.pow 2
      convert h using 1; ring
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
    have htop : Tendsto (fun t : ℝ ↦ f t ^ 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with t ht
      have hnot : t ∉ tsupport f := fun hm ↦ by
        have := hR hm
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at this
        linarith [le_max_left R 0]
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have hbot : Tendsto (fun t : ℝ ↦ f t ^ 2) atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (min (-R) 0)] with t ht
      have hnot : t ∉ tsupport f := fun hm ↦ by
        have := hR hm
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at this
        linarith [min_le_left (-R) 0]
      simp [image_eq_zero_of_notMem_tsupport hnot]
    simpa using integral_of_hasDerivAt_of_tendsto hd h2 hbot htop
  have hexp : (fun t : ℝ ↦ (deriv f t - α * f t) ^ 2) =
      fun t : ℝ ↦ (deriv f t ^ 2 + α ^ 2 * f t ^ 2) - α * (2 * f t * deriv f t) := by
    funext t; ring
  rw [hexp, integral_sub h1 (h2.const_mul α), integral_const_mul, hcross, mul_zero, sub_zero]

private lemma hasGradientAt_norm_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
        fun y ↦ ⟪y, y⟫_ℝ := funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    have hfd : fderivInnerCLM ℝ (x, x) ∘SL
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
        (2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
    exact hfd ▸ h
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) •
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)) x :=
    (Real.hasDerivAt_sqrt (sq_pos_of_pos hnx).ne').comp_hasFDerivAt x hsq
  have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y‖ ^ 2)) =
      fun y ↦ ‖y‖ := funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hnorm_eq] at hsqrt
  have hfd2 : (1 / (2 * Real.sqrt (‖x‖ ^ 2))) •
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (‖x‖⁻¹ • x) := by
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, conj_trivial, smul_eq_mul, Real.sqrt_sq hnx.le]
    field_simp [hnx.ne']
  exact hfd2 ▸ hsqrt

/-- Euclidean gradient of a logarithmic-radial function `y ↦ ‖y‖^(-α) * f(log ‖y‖)` at `x ≠ 0`. -/
theorem hasGradientAt_radial_log {n : ℕ} {α : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-α) * f (Real.log ‖y‖))
      ((‖x‖ ^ (-α - 1) * (deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖))) •
        (‖x‖⁻¹ • x)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ (-α) * f (Real.log r))
      (‖x‖ ^ (-α - 1) * (deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖))) ‖x‖ := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ (-α)) ((-α) * ‖x‖ ^ (-α - 1)) ‖x‖ := by
      simpa [mul_comm] using (hasDerivAt_id ‖x‖).rpow_const (p := -α) (Or.inl hnx.ne')
    have hd2 : HasDerivAt (fun r : ℝ ↦ f (Real.log r)) (deriv f (Real.log ‖x‖) * ‖x‖⁻¹) ‖x‖ :=
      (hf.differentiable one_ne_zero (Real.log ‖x‖)).hasDerivAt.comp ‖x‖
        (Real.hasDerivAt_log hnx.ne')
    convert hd1.mul hd2 using 1
    rw [Real.rpow_sub hnx, Real.rpow_one]
    field_simp [hnx.ne']
    ring
  exact h1.comp_hasGradientAt (hasGradientAt_norm_ne_zero hx)

/-- Euclidean gradient of the first spherical harmonic `y ↦ y i / ‖y‖` at `x ≠ 0`. -/
theorem hasGradientAt_coord_div_norm {n : ℕ} (i : Fin n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i / ‖y‖)
      (‖x‖⁻¹ • (EuclideanSpace.single i (1 : ℝ) - (x i / ‖x‖) • (‖x‖⁻¹ • x))) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
      ((-(‖x‖ ^ 2)⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (‖x‖⁻¹ • x)) x :=
    (hasDerivAt_inv hnx.ne').comp_hasFDerivAt x
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_norm_ne_zero hx))
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i * ‖y‖⁻¹)
      (x i • ((-(‖x‖ ^ 2)⁻¹) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (‖x‖⁻¹ • x)) +
        ‖x‖⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
    hcoord.mul hinv
  have hdiv_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ y i / ‖y‖) =
      fun y ↦ y i * ‖y‖⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [hdiv_eq]
  have hfd : x i • ((-(‖x‖ ^ 2)⁻¹) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (‖x‖⁻¹ • x)) +
      ‖x‖⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (‖x‖⁻¹ • (EuclideanSpace.single i (1 : ℝ) - (x i / ‖x‖) • (‖x‖⁻¹ • x))) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
      inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left, conj_trivial,
      smul_eq_mul, one_mul]
    change x i * (-(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫_ℝ)) + ‖x‖⁻¹ * v i =
      ‖x‖⁻¹ * (v i - x i / ‖x‖ * (‖x‖⁻¹ * ⟪x, v⟫_ℝ))
    field_simp [hnx.ne']
    ring
  exact hfd ▸ hmul

/-- **Sharp radial Caffarelli–Kohn–Nirenberg lower bound (standard Lean axioms)**: for every
`n ≥ 3`, `a < (n - 2) / 2`, `a ≤ b < a + 1`, and radial `v ∈ C^1_c(ℝ^n \ {0})` with positive
weighted `L^p` integral, its CKN Rayleigh quotient is bounded below by the exact cylindrical
soliton quotient `ω_{n-1}^(1 - 2/p) * E_α(W_α) / N(W_α)^(2/p)`. -/
theorem ckn_radial_sharp_lower_bound {n : ℕ} (hn : 3 ≤ n) {a b : ℝ}
    (ha : a < ((n : ℝ) - 2) / 2) (hab : a ≤ b) (hb1 : b < a + 1)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hrad : ∃ g : ℝ → ℝ, ∀ x, v x = g ‖x‖)
    (hv : ContDiff ℝ 1 v) (hsupp : HasCompactSupport v)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport v)
    (hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin n),
      (‖x‖ ^ (-b) * |v x|) ^ (2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a)))) :
    let p := 2 * (n : ℝ) / ((n : ℝ) - 2 + 2 * (b - a))
    let α := ((n : ℝ) - 2 - 2 * a) / 2
    let ω := ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).real univ
    ω ^ (1 - 2 / p) *
        ((∫ t : ℝ, (deriv (fun s ↦ solitonProfile1D p (α * s)) t ^ 2 +
            α ^ 2 * solitonProfile1D p (α * t) ^ 2)) /
          (∫ t : ℝ, solitonProfile1D p (α * t) ^ p) ^ (2 / p)) ≤
      (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient v x‖ ^ 2) /
        (∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |v x|) ^ p) ^ (2 / p) := by
  intro p α ω
  have hn_pos : 0 < n := by omega
  have hden_pos : 0 < (n : ℝ) - 2 + 2 * (b - a) := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp_gt2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ hden_pos]; linarith
  have hp_pos : 0 < p := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hω_pos : 0 < ω := toSphere_real_univ_pos hn_pos
  have hbal : (n : ℝ) - b * p = α * p := by
    dsimp only [p, α]; field_simp [hden_pos.ne']; ring
  obtain ⟨g, hvg⟩ := hrad
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let f : ℝ → ℝ := fun t ↦ Real.exp (α * t) * v ((Real.exp t) • e₀)
  have hf_cd : ContDiff ℝ 1 f :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (hv.comp (Real.contDiff_exp.smul contDiff_const))
  obtain ⟨δ, hδ_pos, hδ_zero⟩ :
      ∃ δ > 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, v x = 0 := by
    have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
    obtain ⟨δ, hδ_pos, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    exact ⟨δ, hδ_pos, fun x hx ↦ image_eq_zero_of_notMem_tsupport (hsub hx)⟩
  obtain ⟨R, hR_pos, hR_zero⟩ :
      ∃ R > 0, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → v x = 0 := by
    obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨max R₀ 1 + 1, by positivity, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ?_⟩
    have := hR₀ hm
    rw [mem_closedBall_zero_iff] at this
    linarith [le_max_left R₀ 1]
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := Real.log δ) (b := Real.log R)) fun t ht ↦ ?_
    constructor
    · by_contra! hlt
      have hlt' : Real.exp t < δ := (Real.lt_log_iff_exp_lt hδ_pos).mp hlt
      have hmem : (Real.exp t) • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀, mul_one]
        exact hlt'
      exact ht (by simp [f, hδ_zero _ hmem])
    · by_contra! hgt
      have hgt' : R < Real.exp t := (Real.log_lt_iff_lt_exp hR_pos).mp hgt
      have hge : R ≤ ‖(Real.exp t) • e₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₀, mul_one]; exact hgt'.le
      exact ht (by simp [f, hR_zero _ hge])
  have hv_eq : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
      v x = ‖x‖ ^ (-α) * f (Real.log ‖x‖) := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnorm_eq : ‖(Real.exp (Real.log ‖x‖)) • e₀‖ = ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_log hnx, he₀, mul_one]
    have hveq : v x = v ((Real.exp (Real.log ‖x‖)) • e₀) := by rw [hvg, hvg, hnorm_eq]
    dsimp only [f]
    rw [← hveq, ← mul_assoc, Real.rpow_def_of_pos hnx, ← Real.exp_add]
    simp [mul_comm]
  have hgrad_norm : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
      ‖gradient v x‖ = ‖x‖ ^ (-α - 1) * |deriv f (Real.log ‖x‖) - α * f (Real.log ‖x‖)| := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hev : v =ᶠ[𝓝 x] (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-α) * f (Real.log ‖y‖)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact hv_eq hy
    have hg := (hasGradientAt_radial_log hf_cd hx).congr_of_eventuallyEq hev
    rw [hg.gradient, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne', mul_one,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnx _)]
  have hLp_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ (-b) * |v x|) ^ p) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ (-b) * |v x|) ^ p) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
      · have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ (-b) * |v y|) ^ p) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ :=
            ball_subset_ball (by linarith) hy
          simp [hδ_zero y hy', Real.zero_rpow hp_pos.ne']
        exact continuousAt_const.congr hev.symm
      · have hnx : 0 < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hx; linarith
        exact (((continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
          hv.continuous.continuousAt.abs).rpow_const (Or.inr hp_pos.le))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff]; by_contra! hgt
    exact hx (by simp [hR_zero x hgt.le, Real.zero_rpow hp_pos.ne'])
  have hLp_eq : ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ ^ (-b) * |v x|) ^ p =
      ω * ∫ t : ℝ, |f t| ^ p := by
    rw [integral_eq_integral_toSphere_Ioi hn_pos hLp_int]
    have hrad_int : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-b) *
          |v (r • (θ : EuclideanSpace ℝ (Fin n)))|) ^ p =
        ∫ t : ℝ, |f t| ^ p := by
      intro θ
      have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      rw [setIntegral_Ioi_eq_integral_exp]
      congr 1; funext t
      have hrt : ‖(Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))‖ = Real.exp t := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, hθ, mul_one]
      have hne : (Real.exp t) • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
        rw [← norm_pos_iff, hrt]; exact Real.exp_pos t
      rw [hv_eq hne, hrt, Real.log_exp, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos t) _)]
      have hmul_in : Real.exp t ^ (-b) * (Real.exp t ^ (-α) * |f t|) =
          Real.exp t ^ (-b + -α) * |f t| := by
        rw [← mul_assoc, ← Real.rpow_add (Real.exp_pos t)]
      rw [hmul_in, Real.mul_rpow (Real.rpow_nonneg (Real.exp_pos t).le _) (abs_nonneg _),
        ← Real.rpow_mul (Real.exp_pos t).le]
      have hpow : Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ ((-b + -α) * p) = 1 := by
        calc Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ ((-b + -α) * p)
            = Real.exp t ^ (1 : ℝ) * Real.exp t ^ ((n - 1 : ℕ) : ℝ) *
                Real.exp t ^ ((-b + -α) * p) := by rw [Real.rpow_one, Real.rpow_natCast]
          _ = Real.exp t ^ ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) + (-b + -α) * p) := by
                rw [← Real.rpow_add (Real.exp_pos t), ← Real.rpow_add (Real.exp_pos t)]
          _ = Real.exp t ^ (0 : ℝ) := by
                congr 1; push_cast [show 1 ≤ n by omega]; linarith
          _ = 1 := Real.rpow_zero _
      calc Real.exp t * (Real.exp t ^ (n - 1) * (Real.exp t ^ ((-b + -α) * p) * |f t| ^ p))
          = (Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ ((-b + -α) * p)) * |f t| ^ p := by
              ring
        _ = 1 * |f t| ^ p := by rw [hpow]
        _ = |f t| ^ p := one_mul _
    simp_rw [hrad_int, integral_const, smul_eq_mul]
    rfl
  have hE_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (-(2 * a)) * ‖gradient v x‖ ^ 2) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ (-(2 * a)) * ‖gradient v x‖ ^ 2) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)
      · have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦
            ‖y‖ ^ (-(2 * a)) * ‖gradient v y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          have hvy : v =ᶠ[𝓝 y] 0 := by
            filter_upwards [isOpen_ball.mem_nhds
              (ball_subset_ball (by linarith : δ / 2 ≤ δ) hy)] with z hz
            exact hδ_zero z hz
          have hgy : gradient v y = 0 := by rw [hvy.gradient_eq]; simp
          simp [hgy]
        exact continuousAt_const.congr hev.symm
      · have hnx : 0 < ‖x‖ := by
          rw [mem_ball_zero_iff, not_lt] at hx; linarith
        have hgc : Continuous (gradient v) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
            (hv.continuous_fderiv one_ne_zero)
        exact (continuous_norm.continuousAt.rpow_const (Or.inl hnx.ne')).mul
          (hgc.continuousAt.norm.pow 2)
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff]; by_contra! hgt
    have hv0 : v =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (by linarith : R < ‖x‖)] with y hy
      exact hR_zero y (le_of_lt hy)
    have hgx : gradient v x = 0 := by rw [hv0.gradient_eq]; simp
    exact hx (by simp [hgx])
  have hE_eq : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ (-(2 * a)) * ‖gradient v x‖ ^ 2 =
      ω * ∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2) := by
    rw [integral_eq_integral_toSphere_Ioi hn_pos hE_int]
    have hrad_int : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ (-(2 * a)) *
          ‖gradient v (r • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ 2) =
        ∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2) := by
      intro θ
      have hθ : ‖(θ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      rw [setIntegral_Ioi_eq_integral_exp, ← integral_deriv_sub_mul_sq hf_cd hf_supp]
      congr 1; funext t
      have hrt : ‖(Real.exp t) • (θ : EuclideanSpace ℝ (Fin n))‖ = Real.exp t := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, hθ, mul_one]
      have hne : (Real.exp t) • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
        rw [← norm_pos_iff, hrt]; exact Real.exp_pos t
      rw [hgrad_norm hne, hrt, Real.log_exp, mul_pow, sq_abs]
      have hpow : Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ (-(2 * a)) *
          (Real.exp t ^ (-α - 1)) ^ 2 = 1 := by
        calc Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ (-(2 * a)) *
              (Real.exp t ^ (-α - 1)) ^ 2
            = Real.exp t ^ (1 : ℝ) * Real.exp t ^ ((n - 1 : ℕ) : ℝ) *
                Real.exp t ^ (-(2 * a)) * Real.exp t ^ ((-α - 1) * ((2 : ℕ) : ℝ)) := by
                  rw [Real.rpow_one, Real.rpow_natCast,
                    ← Real.rpow_natCast (Real.exp t ^ (-α - 1)) 2,
                    ← Real.rpow_mul (Real.exp_pos t).le]
          _ = Real.exp t ^ ((1 : ℝ) + ((n - 1 : ℕ) : ℝ) + -(2 * a) +
                (-α - 1) * ((2 : ℕ) : ℝ)) := by
                  rw [← Real.rpow_add (Real.exp_pos t), ← Real.rpow_add (Real.exp_pos t),
                    ← Real.rpow_add (Real.exp_pos t)]
          _ = Real.exp t ^ (0 : ℝ) := by
                congr 1; dsimp only [α]; push_cast [show 1 ≤ n by omega]; ring
          _ = 1 := Real.rpow_zero _
      calc Real.exp t * (Real.exp t ^ (n - 1) * (Real.exp t ^ (-(2 * a)) *
              ((Real.exp t ^ (-α - 1)) ^ 2 * (deriv f t - α * f t) ^ 2)))
          = (Real.exp t * Real.exp t ^ (n - 1) * Real.exp t ^ (-(2 * a)) *
              (Real.exp t ^ (-α - 1)) ^ 2) * (deriv f t - α * f t) ^ 2 := by ring
        _ = 1 * (deriv f t - α * f t) ^ 2 := by rw [hpow]
        _ = (deriv f t - α * f t) ^ 2 := one_mul _
    simp_rw [hrad_int, integral_const, smul_eq_mul]
    rfl
  have hf_pos : 0 < ∫ t : ℝ, |f t| ^ p := by
    rw [hLp_eq] at hpos
    exact pos_of_mul_pos_right hpos hω_pos.le
  have h1d := sharp_oneDim_sobolev_inequality hp_gt2 hα_pos hf_cd hf_supp hf_pos
  rw [hE_eq, hLp_eq, Real.mul_rpow hω_pos.le hf_pos.le]
  have hω_split : (ω * ∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2)) /
      (ω ^ (2 / p) * (∫ t : ℝ, |f t| ^ p) ^ (2 / p)) =
      ω ^ (1 - 2 / p) * ((∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2)) /
        (∫ t : ℝ, |f t| ^ p) ^ (2 / p)) := by
    rw [Real.rpow_sub hω_pos, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hω_pos _).ne']
  rw [hω_split]
  exact mul_le_mul_of_nonneg_left h1d (Real.rpow_nonneg hω_pos.le _)

end PaperLib.Analysis.PDE

end
