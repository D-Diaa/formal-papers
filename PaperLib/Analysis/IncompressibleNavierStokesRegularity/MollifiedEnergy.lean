module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedPde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exact local energy identity for space-time mollified Navier–Stokes solutions

This file derives the exact local energy identity for the space-time mollification
`(u_ρ, G_ρ, F_ρ, π_ρ)` of a distributional Navier–Stokes solution on `ℝ³ × (0, T)` tested
against `2 u_ρ φ`, exposing the quadratic commutator remainder `F_ρ^{ij} - u_ρ^i u_ρ^j`.

## Main results

* `IncompressibleNavierStokes.mollified_local_energy_identity`: exact local energy identity for
  `(u_ρ, G_ρ, F_ρ, π_ρ)` on `ℝ³ × (0, t)` against any admissible local energy cutoff `φ`.
-/

noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap EuclideanSpace InnerProductSpace
open scoped Convolution Gradient Laplacian RealInnerProductSpace

namespace IncompressibleNavierStokes

private def coordProj (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma fderiv_two_mul_mul {a b : Vec3 → ℝ} {x : Vec3}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : Vec3) :
    fderiv ℝ (fun y ↦ 2 * a y * b y) x v =
      2 * fderiv ℝ a x v * b x + 2 * a x * fderiv ℝ b x v := by
  have h1 : DifferentiableAt ℝ (fun y ↦ 2 * a y) x := ha.const_mul 2
  rw [fderiv_fun_mul h1 hb, fderiv_const_mul ha]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma double_sum_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : Fin 3 → Fin 3 → α → ℝ} (hf : ∀ i j, Integrable (f i j) μ) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∫ x, f i j x ∂μ) =
      ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, f i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hf i j).symm

private lemma int_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

private lemma int_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ :=
  hf.sub hg

private lemma contDiff_norm_sq_vec3 {g : Spacetime3 → Vec3} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ‖g z‖ ^ 2) := by
  have heq : (fun z ↦ ‖g z‖ ^ 2) = fun z ↦ ∑ i : Fin 3, (g z i) ^ 2 :=
    funext fun z ↦ norm_sq_vec3 (g z)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ((coordProj i).contDiff.comp hg).pow 2

private lemma mollified_time_deriv_energy {t δ : ℝ} {u_ρ : Spacetime3 → Vec3}
    {φ : Spacetime3 → ℝ} (hu_sm : ContDiff ℝ (⊤ : ℕ∞) u_ρ)
    (hφ : IsLocalEnergyCutoffOn univ 0 φ) (hδ_pos : 0 < δ)
    (hδ : ∀ z ∈ tsupport φ, δ ≤ z.2) (ht0 : 0 < t) :
    (∫ z in univ ×ˢ Ioo 0 t,
        ∑ i : Fin 3, 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) =
      (∫ x : Vec3, ‖u_ρ (x, t)‖ ^ 2 * φ (x, t)) -
        ∫ z in univ ×ˢ Ioo 0 t, ‖u_ρ z‖ ^ 2 * deriv (fun s ↦ φ (z.1, s)) z.2 := by
  have hui_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ u_ρ z i) :=
    fun i ↦ (coordProj i).contDiff.comp hu_sm
  have hnorm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ‖u_ρ z‖ ^ 2) :=
    contDiff_norm_sq_vec3 hu_sm
  have hdt_φ_eq : (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) =
      fun z ↦ fderiv ℝ φ z (0, 1) :=
    funext fun z ↦ deriv_slice_snd (hφ.1.differentiable (by simp) z)
  have hdt_φ_sm :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) := by
    rw [hdt_φ_eq]; exact contDiff_fderiv_apply hφ.1 (0, 1)
  have hdt_φ_cs :
      HasCompactSupport (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) := by
    rw [hdt_φ_eq]; exact hasCompactSupport_fderiv_apply hφ.2.1 (0, 1)
  have hdt_u_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Spacetime3 ↦ deriv (fun s ↦ u_ρ (z.1, s) i) z.2) := fun i ↦ by
    have heq : (fun z : Spacetime3 ↦ deriv (fun s ↦ u_ρ (z.1, s) i) z.2) =
        fun z ↦ fderiv ℝ (fun w ↦ u_ρ w i) z (0, 1) :=
      funext fun z ↦ deriv_slice_snd ((hui_sm i).differentiable (by simp) z)
    rw [heq]; exact contDiff_fderiv_apply (hui_sm i) (0, 1)
  have hdt_prod : ∀ z : Spacetime3,
      deriv (fun s ↦ ‖u_ρ (z.1, s)‖ ^ 2 * φ (z.1, s)) z.2 =
        (∑ i : Fin 3, 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) +
          ‖u_ρ z‖ ^ 2 * deriv (fun s ↦ φ (z.1, s)) z.2 := fun z ↦ by
    have hdn : HasDerivAt (fun s ↦ ‖u_ρ (z.1, s)‖ ^ 2)
        (∑ i : Fin 3, 2 * u_ρ z i * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) z.2 := by
      have heq : (fun s ↦ ‖u_ρ (z.1, s)‖ ^ 2) =
          fun s ↦ ∑ i : Fin 3, (u_ρ (z.1, s) i) ^ 2 :=
        funext fun s ↦ norm_sq_vec3 (u_ρ (z.1, s))
      rw [heq]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        ((contDiff_slice_snd (hui_sm i) z.1).differentiable (by simp) z.2).hasDerivAt.pow 2
      refine hsum.congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hdφ := ((contDiff_slice_snd hφ.1 z.1).differentiable (by simp) z.2).hasDerivAt
    rw [(hdn.fun_mul hdφ).deriv, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let μt : Measure Spacetime3 :=
    (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 t))
  have hInt : ∀ {f : Spacetime3 → ℝ},
      Continuous f → HasCompactSupport f → Integrable f μt := fun hc hcs ↦ by
    rw [show μt = volume.restrict (univ ×ˢ Ioo 0 t) from (prod_restrict_slab t).symm]
    exact (hc.integrable_of_hasCompactSupport hcs).integrableOn
  have hiA : Integrable (fun z : Spacetime3 ↦
      ∑ i : Fin 3, 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) μt :=
    hInt (continuous_finsetSum _ fun i _ ↦
      ((continuous_const.mul (hui_sm i).continuous).mul hφ.1.continuous).mul
        (hdt_u_sm i).continuous)
      (hasCompactSupport_finset_sum fun i _ ↦ hφ.2.1.mul_left.mul_right)
  have hiB : Integrable
      (fun z : Spacetime3 ↦ ‖u_ρ z‖ ^ 2 * deriv (fun s ↦ φ (z.1, s)) z.2) μt :=
    hInt (hnorm_sm.continuous.mul hdt_φ_sm.continuous) hdt_φ_cs.mul_left
  have hftc :
      ∫ z in univ ×ˢ Ioo 0 t, deriv (fun s ↦ ‖u_ρ (z.1, s)‖ ^ 2 * φ (z.1, s)) z.2 =
        ∫ x : Vec3, ‖u_ρ (x, t)‖ ^ 2 * φ (x, t) := by
    have hiAB : Integrable (fun z : Spacetime3 ↦
        deriv (fun s ↦ ‖u_ρ (z.1, s)‖ ^ 2 * φ (z.1, s)) z.2) μt := by
      simp_rw [hdt_prod]; exact hiA.add hiB
    rw [prod_restrict_slab t, integral_prod _ hiAB]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht0.le]
    have hdiff : ∀ s ∈ Set.uIcc 0 t,
        DifferentiableAt ℝ (fun r ↦ ‖u_ρ (x, r)‖ ^ 2 * φ (x, r)) s := fun s _ ↦
      ((contDiff_slice_snd hnorm_sm x).mul (contDiff_slice_snd hφ.1 x)).differentiable
        (by simp) s
    have hcont :
        ContinuousOn (deriv (fun r ↦ ‖u_ρ (x, r)‖ ^ 2 * φ (x, r))) (Set.uIcc 0 t) :=
      (((contDiff_slice_snd hnorm_sm x).mul (contDiff_slice_snd hφ.1 x)).continuous_deriv
        (by simp)).continuousOn
    rw [intervalIntegral.integral_deriv_eq_sub hdiff hcont.intervalIntegrable]
    have hφ0 : φ (x, 0) = 0 := by
      by_contra hne
      have hle := hδ (x, 0) (subset_tsupport φ hne)
      linarith
    simp [hφ0]
  have hadd :
      ∫ z in univ ×ˢ Ioo 0 t, deriv (fun s ↦ ‖u_ρ (z.1, s)‖ ^ 2 * φ (z.1, s)) z.2 =
        (∫ z in univ ×ˢ Ioo 0 t,
          ∑ i : Fin 3, 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) +
          ∫ z in univ ×ˢ Ioo 0 t, ‖u_ρ z‖ ^ 2 * deriv (fun s ↦ φ (z.1, s)) z.2 := by
    simp_rw [hdt_prod]
    rw [prod_restrict_slab t]
    exact integral_add hiA hiB
  linarith

private lemma mollified_spatial_ibp_slice {u : Vec3 → Vec3}
    {G F : Fin 3 → Fin 3 → Vec3 → ℝ} {π φ : Vec3 → ℝ}
    (hu_sm : ContDiff ℝ (⊤ : ℕ∞) u)
    (hG_sm : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (G i j))
    (hF_sm : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (F i j))
    (hπ_sm : ContDiff ℝ (⊤ : ℕ∞) π)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hgrad : ∀ (x : Vec3) (i j : Fin 3), fderiv ℝ (fun y ↦ u y i) x (single j 1) = G i j x)
    (hdiv : ∀ x : Vec3, ∑ i : Fin 3, G i i x = 0) :
    (∫ x : Vec3,
        ∑ i : Fin 3, 2 * u x i * φ x *
          (-(∑ j : Fin 3, fderiv ℝ (G i j) x (single j 1)) +
            (∑ j : Fin 3, fderiv ℝ (F i j) x (single j 1)) +
            fderiv ℝ π x (single i 1))) =
      2 * (∫ x : Vec3, (∑ i : Fin 3, ∑ j : Fin 3, (G i j x) ^ 2) * φ x) -
        (∫ x : Vec3, ‖u x‖ ^ 2 * Δ φ x) -
        2 * (∫ x : Vec3, (∑ i : Fin 3, ∑ j : Fin 3, F i j x * G i j x) * φ x) -
        2 * (∫ x : Vec3, ∑ i : Fin 3, ∑ j : Fin 3,
          F i j x * u x i * fderiv ℝ φ x (single j 1)) -
        2 * (∫ x : Vec3, π x * ⟪u x, ∇ φ x⟫) := by
  have hui_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ u x i) :=
    fun i ↦ (coordProj i).contDiff.comp hu_sm
  have hV_ij : ∀ i j : Fin 3,
      (∫ x : Vec3, -(2 * u x i * φ x * fderiv ℝ (G i j) x (single j 1))) =
        2 * (∫ x : Vec3, (G i j x) ^ 2 * φ x) -
          ∫ x : Vec3, (u x i) ^ 2 *
            fderiv ℝ (fun y ↦ fderiv ℝ φ y (single j 1)) x (single j 1) := by
    intro i j
    rw [integral_neg,
      integral_mul_fderiv_eq_neg_of_cs_left
        ((contDiff_const.mul (hui_sm i)).mul hφ_sm) (hG_sm i j) hφ_cs.mul_left (single j 1),
      neg_neg]
    have hfd1 : ∀ x : Vec3,
        fderiv ℝ (fun y ↦ 2 * u y i * φ y) x (single j 1) * G i j x =
          2 * ((G i j x) ^ 2 * φ x) +
            fderiv ℝ (fun y ↦ (u y i) ^ 2) x (single j 1) * fderiv ℝ φ x (single j 1) := by
      intro x
      have h1 := fderiv_two_mul_mul ((hui_sm i).differentiable (by simp) x)
        (hφ_sm.differentiable (by simp) x) (single j 1)
      have hd2 := ((hui_sm i).differentiable (by simp) x).hasFDerivAt.pow 2
      rw [h1, hd2.fderiv, smul_apply, smul_eq_mul, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
        hgrad x i j]
      ring
    have hi_a : Integrable (fun x : Vec3 ↦ 2 * ((G i j x) ^ 2 * φ x)) volume :=
      (continuous_const.mul (((hG_sm i j).continuous.pow 2).mul
        hφ_sm.continuous)).integrable_of_hasCompactSupport hφ_cs.mul_left.mul_left
    have hi_b : Integrable (fun x : Vec3 ↦
        fderiv ℝ (fun y ↦ (u y i) ^ 2) x (single j 1) * fderiv ℝ φ x (single j 1)) volume :=
      ((contDiff_fderiv_apply ((hui_sm i).pow 2) (single j 1)).continuous.mul
        (contDiff_fderiv_apply hφ_sm (single j 1)).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hφ_cs (single j 1)).mul_left
    simp_rw [hfd1]
    rw [integral_add hi_a hi_b, integral_const_mul]
    have hibp2 := integral_mul_fderiv_eq_neg_of_cs_right ((hui_sm i).pow 2)
      (contDiff_fderiv_apply hφ_sm (single j 1))
      (hasCompactSupport_fderiv_apply hφ_cs (single j 1)) (single j 1)
    linarith
  have hIBP_gen : ∀ (i j : Fin 3) {h : Vec3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h →
      (∫ x : Vec3, 2 * u x i * φ x * fderiv ℝ h x (single j 1)) =
        -2 * (∫ x : Vec3, h x * G i j x * φ x) -
          2 * (∫ x : Vec3, h x * (u x i * fderiv ℝ φ x (single j 1))) := by
    intro i j h hh_sm
    rw [integral_mul_fderiv_eq_neg_of_cs_left
      ((contDiff_const.mul (hui_sm i)).mul hφ_sm) hh_sm hφ_cs.mul_left (single j 1)]
    have hfd1 : ∀ x : Vec3,
        fderiv ℝ (fun y ↦ 2 * u y i * φ y) x (single j 1) * h x =
          2 * (h x * G i j x * φ x) +
            2 * (h x * (u x i * fderiv ℝ φ x (single j 1))) := fun x ↦ by
      rw [fderiv_two_mul_mul ((hui_sm i).differentiable (by simp) x)
        (hφ_sm.differentiable (by simp) x) (single j 1), hgrad x i j]
      ring
    have hi_a : Integrable (fun x : Vec3 ↦ 2 * (h x * G i j x * φ x)) volume :=
      (continuous_const.mul ((hh_sm.continuous.mul (hG_sm i j).continuous).mul
        hφ_sm.continuous)).integrable_of_hasCompactSupport hφ_cs.mul_left.mul_left
    have hi_b : Integrable
        (fun x : Vec3 ↦ 2 * (h x * (u x i * fderiv ℝ φ x (single j 1)))) volume :=
      (continuous_const.mul (hh_sm.continuous.mul ((hui_sm i).continuous.mul
        (contDiff_fderiv_apply hφ_sm (single j 1)).continuous))).integrable_of_hasCompactSupport
        ((hasCompactSupport_fderiv_apply hφ_cs (single j 1)).mul_left.mul_left.mul_left)
    simp_rw [hfd1]
    rw [integral_add hi_a hi_b, integral_const_mul, integral_const_mul]
    ring
  have hiV : ∀ i j : Fin 3, Integrable (fun x : Vec3 ↦
      -(2 * u x i * φ x * fderiv ℝ (G i j) x (single j 1))) volume := fun i j ↦
    ((((continuous_const.mul (hui_sm i).continuous).mul hφ_sm.continuous).mul
      (contDiff_fderiv_apply (hG_sm i j)
        (single j 1)).continuous).neg).integrable_of_hasCompactSupport
      hφ_cs.mul_left.mul_right.neg
  have hiC : ∀ i j : Fin 3, Integrable
      (fun x : Vec3 ↦ 2 * u x i * φ x * fderiv ℝ (F i j) x (single j 1)) volume := fun i j ↦
    (((continuous_const.mul (hui_sm i).continuous).mul hφ_sm.continuous).mul
      (contDiff_fderiv_apply (hF_sm i j) (single j 1)).continuous).integrable_of_hasCompactSupport
      hφ_cs.mul_left.mul_right
  have hiP : ∀ i : Fin 3, Integrable
      (fun x : Vec3 ↦ 2 * u x i * φ x * fderiv ℝ π x (single i 1)) volume := fun i ↦
    (((continuous_const.mul (hui_sm i).continuous).mul hφ_sm.continuous).mul
      (contDiff_fderiv_apply hπ_sm (single i 1)).continuous).integrable_of_hasCompactSupport
      hφ_cs.mul_left.mul_right
  have hsplit :
      (fun x : Vec3 ↦ ∑ i : Fin 3, 2 * u x i * φ x *
          (-(∑ j : Fin 3, fderiv ℝ (G i j) x (single j 1)) +
            (∑ j : Fin 3, fderiv ℝ (F i j) x (single j 1)) +
            fderiv ℝ π x (single i 1))) =
        fun x ↦
          (∑ i : Fin 3, ∑ j : Fin 3, -(2 * u x i * φ x * fderiv ℝ (G i j) x (single j 1))) +
          (∑ i : Fin 3, ∑ j : Fin 3, 2 * u x i * φ x * fderiv ℝ (F i j) x (single j 1)) +
          (∑ i : Fin 3, 2 * u x i * φ x * fderiv ℝ π x (single i 1)) := by
    ext x
    simp only [mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hIV := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hiV i j
  have hIC := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hiC i j
  have hIP := integrable_finsetSum Finset.univ fun i _ ↦ hiP i
  rw [hsplit, integral_add (int_add hIV hIC) hIP, integral_add hIV hIC,
    ← double_sum_integral_eq hiV, ← double_sum_integral_eq hiC,
    integral_finsetSum _ fun i _ ↦ hiP i]
  have hV_sum :
      (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x : Vec3, -(2 * u x i * φ x * fderiv ℝ (G i j) x (single j 1))) =
        2 * (∫ x : Vec3, (∑ i : Fin 3, ∑ j : Fin 3, (G i j x) ^ 2) * φ x) -
          ∫ x : Vec3, ‖u x‖ ^ 2 * Δ φ x := by
    simp_rw [hV_ij, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      have hiG : ∀ i j : Fin 3, Integrable (fun x : Vec3 ↦ (G i j x) ^ 2 * φ x) volume :=
        fun i j ↦ (((hG_sm i j).continuous.pow 2).mul
          hφ_sm.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
      rw [double_sum_integral_eq hiG]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; simp only [Finset.sum_mul]
    · have hiL : ∀ i j : Fin 3, Integrable (fun x : Vec3 ↦ (u x i) ^ 2 *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (single j 1)) x (single j 1)) volume := fun i j ↦
        (((hui_sm i).continuous.pow 2).mul
          (contDiff_fderiv_apply (contDiff_fderiv_apply hφ_sm (single j 1))
            (single j 1)).continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_fderiv_apply
            (hasCompactSupport_fderiv_apply hφ_cs (single j 1)) (single j 1)).mul_left
      rw [double_sum_integral_eq hiL]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hlap : Δ φ x =
          ∑ j : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ φ y (single j 1)) x (single j 1) := by
        let b := basisFun (Fin 3) ℝ
        have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
          (hφ_sm.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) x
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd2]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [b]
      rw [norm_sq_vec3, hlap, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hC_sum :
      (∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x : Vec3, 2 * u x i * φ x * fderiv ℝ (F i j) x (single j 1)) =
        -2 * (∫ x : Vec3, (∑ i : Fin 3, ∑ j : Fin 3, F i j x * G i j x) * φ x) -
          2 * (∫ x : Vec3, ∑ i : Fin 3, ∑ j : Fin 3,
            F i j x * u x i * fderiv ℝ φ x (single j 1)) := by
    have hC_ij : ∀ i j, ∫ x : Vec3, 2 * u x i * φ x * fderiv ℝ (F i j) x (single j 1) =
        -2 * (∫ x : Vec3, F i j x * G i j x * φ x) -
          2 * (∫ x : Vec3, F i j x * u x i * fderiv ℝ φ x (single j 1)) := fun i j ↦ by
      rw [hIBP_gen i j (hF_sm i j)]
      simp only [mul_assoc]
    simp_rw [hC_ij, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hi1 : ∀ i j : Fin 3, Integrable (fun x : Vec3 ↦ F i j x * G i j x * φ x) volume :=
      fun i j ↦ (((hF_sm i j).continuous.mul (hG_sm i j).continuous).mul
        hφ_sm.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
    have hi2 : ∀ i j : Fin 3, Integrable
        (fun x : Vec3 ↦ F i j x * u x i * fderiv ℝ φ x (single j 1)) volume := fun i j ↦
      (((hF_sm i j).continuous.mul (hui_sm i).continuous).mul
        (contDiff_fderiv_apply hφ_sm (single j 1)).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hφ_cs (single j 1)).mul_left
    rw [double_sum_integral_eq hi1, double_sum_integral_eq hi2]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; simp only [Finset.sum_mul]
  have hP_sum :
      (∑ i : Fin 3, ∫ x : Vec3, 2 * u x i * φ x * fderiv ℝ π x (single i 1)) =
        -2 * (∫ x : Vec3, π x * ⟪u x, ∇ φ x⟫) := by
    simp_rw [hIBP_gen _ _ hπ_sm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hi1 : ∀ i : Fin 3,
        Integrable (fun x : Vec3 ↦ π x * G i i x * φ x) volume := fun i ↦
      ((hπ_sm.continuous.mul (hG_sm i i).continuous).mul
        hφ_sm.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
    have hi2 : ∀ i : Fin 3, Integrable
        (fun x : Vec3 ↦ π x * (u x i * fderiv ℝ φ x (single i 1))) volume := fun i ↦
      (hπ_sm.continuous.mul ((hui_sm i).continuous.mul
        (contDiff_fderiv_apply hφ_sm (single i 1)).continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_fderiv_apply hφ_cs (single i 1)).mul_left.mul_left
    have hzero : (∑ i : Fin 3, ∫ x : Vec3, π x * G i i x * φ x) = 0 := by
      rw [← integral_finsetSum _ fun i _ ↦ hi1 i]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hfac :
          (∑ i : Fin 3, π x * G i i x * φ x) = π x * (∑ i : Fin 3, G i i x) * φ x := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, hdiv x, mul_zero, zero_mul, Pi.zero_apply]
    have hgrad_sum :
        (∑ i : Fin 3, ∫ x : Vec3, π x * (u x i * fderiv ℝ φ x (single i 1))) =
          ∫ x : Vec3, π x * ⟪u x, ∇ φ x⟫ := by
      rw [← integral_finsetSum _ fun i _ ↦ hi2 i]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_grad_eq_sum_fderiv, Finset.mul_sum]
    rw [hzero, hgrad_sum]; ring
  rw [hV_sum, hC_sum, hP_sum]
  ring

/-- Exact mollified local energy identity for `(u_ρ, G_ρ, F_ρ, π_ρ)` against an admissible
cutoff `φ` on `ℝ³ × (0, t)`, provided `ρ.rOut < δ` (where `tsupport φ ⊆ {z | δ ≤ z.2}`)
and `ρ.rOut < T - t`. -/
public theorem mollified_local_energy_identity {T t δ : ℝ} {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hπ2 : MemLp π 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hdiv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      IsDistributionalDivFreeOn univ (fun x ↦ u (x, s)))
    (hslice : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, s)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, s)) (fun x ↦ G (x, s)))
    (hG_slice : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∀ i j, MemLp (fun x ↦ G (x, s) i j) 2 volume)
    (hmom : IsDistributionalMomentumOn univ 0 T u G π)
    (ρ : ContDiffBump (0 : Spacetime3)) {φ : Spacetime3 → ℝ}
    (hφ : IsLocalEnergyCutoffOn univ 0 φ)
    (hδ_pos : 0 < δ) (hδ : ∀ z ∈ tsupport φ, δ ≤ z.2)
    (ht : t ∈ Ioo 0 T) (hρ1 : ρ.rOut < δ) (hρ2 : ρ.rOut < T - t) :
    let k := ρ.normed (volume : Measure Spacetime3)
    let Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
    let u_ρ := k ⋆[lsmul ℝ ℝ, volume] (Q.indicator u)
    let G_ρ : Fin 3 → Fin 3 → Spacetime3 → ℝ :=
      fun a b ↦ k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ G w a b))
    let F_ρ : Fin 3 → Fin 3 → Spacetime3 → ℝ :=
      fun a b ↦ k ⋆[lsmul ℝ ℝ, volume] (Q.indicator (fun w ↦ u w a * u w b))
    let π_ρ := k ⋆[lsmul ℝ ℝ, volume] (Q.indicator π)
    (∫ x : Vec3, ‖u_ρ (x, t)‖ ^ 2 * φ (x, t)) +
        2 * ∫ z in univ ×ˢ Ioo 0 t, (∑ i : Fin 3, ∑ j : Fin 3, (G_ρ i j z) ^ 2) * φ z =
      ∫ z in univ ×ˢ Ioo 0 t,
        (‖u_ρ z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
          ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_ρ z‖ ^ 2 + 2 * π_ρ z) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_ρ i j z - u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_ρ i j z - u_ρ z i * u_ρ z j) * u_ρ z i *
              fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1))) := by
  intro k Q u_ρ G_ρ F_ρ π_ρ
  have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u_ρ := contDiff_mollify_slab ρ hu2
  have hui_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ u_ρ z i) :=
    fun i ↦ (coordProj i).contDiff.comp hu_sm
  have hG_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (G_ρ i j) :=
    fun i j ↦ contDiff_mollify_slab ρ (hG2 i j)
  have hF_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (F_ρ i j) :=
    fun i j ↦ contDiff_mollify_slab ρ (hquad i j)
  have hπ_sm : ContDiff ℝ (⊤ : ℕ∞) π_ρ := contDiff_mollify_slab ρ hπ2
  have hnorm_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ‖u_ρ z‖ ^ 2) :=
    contDiff_norm_sq_vec3 hu_sm
  have hdt_φ_eq : (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) =
      fun z ↦ fderiv ℝ φ z (0, 1) :=
    funext fun z ↦ deriv_slice_snd (hφ.1.differentiable (by simp) z)
  have hdt_φ_sm :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) := by
    rw [hdt_φ_eq]; exact contDiff_fderiv_apply hφ.1 (0, 1)
  have hdt_φ_cs :
      HasCompactSupport (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) := by
    rw [hdt_φ_eq]; exact hasCompactSupport_fderiv_apply hφ.2.1 (0, 1)
  have hlap_φ_eq : (fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1) =
      fun z ↦ ∑ j : Fin 3,
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (single j 1, 0)) z (single j 1, 0) :=
    funext fun z ↦ spatialLaplacian_eq_sum_fderiv hφ.1 z
  have hlap_φ_sm :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1) := by
    rw [hlap_φ_eq]
    exact ContDiff.sum fun j _ ↦
      contDiff_fderiv_apply (contDiff_fderiv_apply hφ.1 (single j 1, 0)) (single j 1, 0)
  have hlap_φ_cs : HasCompactSupport (fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1) := by
    rw [hlap_φ_eq]
    exact hasCompactSupport_finset_sum fun j _ ↦
      hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hφ.2.1 (single j 1, 0))
        (single j 1, 0)
  have hdx_φ_eq : ∀ j : Fin 3,
      (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1)) =
        fun z ↦ fderiv ℝ φ z (single j 1, 0) := fun j ↦
    funext fun z ↦ fderiv_slice_fst (hφ.1.differentiable (by simp) z) (single j 1)
  have hdx_φ_sm : ∀ j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1)) := fun j ↦ by
    rw [hdx_φ_eq j]; exact contDiff_fderiv_apply hφ.1 (single j 1, 0)
  have hdx_φ_cs : ∀ j : Fin 3, HasCompactSupport
      (fun z : Spacetime3 ↦ fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1)) := fun j ↦ by
    rw [hdx_φ_eq j]; exact hasCompactSupport_fderiv_apply hφ.2.1 (single j 1, 0)
  have hinner_eq : (fun z : Spacetime3 ↦ ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) =
      fun z ↦ ∑ j : Fin 3, u_ρ z j * fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1) :=
    funext fun z ↦ inner_grad_eq_sum_fderiv _ _ (u_ρ z)
  have hinner_sm : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Spacetime3 ↦ ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := by
    rw [hinner_eq]; exact ContDiff.sum fun j _ ↦ (hui_sm j).mul (hdx_φ_sm j)
  have hinner_cs : HasCompactSupport
      (fun z : Spacetime3 ↦ ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := by
    rw [hinner_eq]; exact hasCompactSupport_finset_sum fun j _ ↦ (hdx_φ_cs j).mul_left
  let μt : Measure Spacetime3 :=
    (volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 t))
  have hInt : ∀ {f : Spacetime3 → ℝ},
      Continuous f → HasCompactSupport f → Integrable f μt := fun hc hcs ↦ by
    rw [show μt = volume.restrict (univ ×ˢ Ioo 0 t) from (prod_restrict_slab t).symm]
    exact (hc.integrable_of_hasCompactSupport hcs).integrableOn
  have hTime := mollified_time_deriv_energy hu_sm hφ hδ_pos hδ ht.1
  have hSpatial : ∀ s : ℝ,
      (∫ x : Vec3,
          ∑ i : Fin 3, 2 * u_ρ (x, s) i * φ (x, s) *
            (-(∑ j : Fin 3, fderiv ℝ (fun y ↦ G_ρ i j (y, s)) x (single j 1)) +
              (∑ j : Fin 3, fderiv ℝ (fun y ↦ F_ρ i j (y, s)) x (single j 1)) +
              fderiv ℝ (fun y ↦ π_ρ (y, s)) x (single i 1))) =
        2 * (∫ x : Vec3, (∑ i : Fin 3, ∑ j : Fin 3, (G_ρ i j (x, s)) ^ 2) * φ (x, s)) -
          (∫ x : Vec3, ‖u_ρ (x, s)‖ ^ 2 * Δ (fun y ↦ φ (y, s)) x) -
          2 * (∫ x : Vec3,
            (∑ i : Fin 3, ∑ j : Fin 3, F_ρ i j (x, s) * G_ρ i j (x, s)) * φ (x, s)) -
          2 * (∫ x : Vec3, ∑ i : Fin 3, ∑ j : Fin 3,
            F_ρ i j (x, s) * u_ρ (x, s) i * fderiv ℝ (fun y ↦ φ (y, s)) x (single j 1)) -
          2 * (∫ x : Vec3,
            π_ρ (x, s) * ⟪u_ρ (x, s), ∇ (fun y ↦ φ (y, s)) x⟫) := fun s ↦
    mollified_spatial_ibp_slice
      (contDiff_slice_fst hu_sm s)
      (fun i j ↦ contDiff_slice_fst (hG_sm i j) s)
      (fun i j ↦ contDiff_slice_fst (hF_sm i j) s)
      (contDiff_slice_fst hπ_sm s)
      (contDiff_slice_fst hφ.1 s) (hasCompactSupport_slice_fst hφ.2.1 s)
      (fun x i j ↦
        fderiv_mollified_vel_eq_mollified_velGrad hu2 hG2 hslice hG_slice ρ (x, s) i j)
      (fun x ↦ by
        have h := spatialDiv_mollified_vel_eq_zero hu2 hdiv ρ (x, s)
        rw [spatialDiv_apply] at h
        simpa only [fderiv_mollified_vel_eq_mollified_velGrad hu2 hG2 hslice hG_slice ρ (x, s)]
          using h)
  have hPDE_zero : ∀ z ∈ univ ×ˢ Ioo 0 t,
      (∑ i : Fin 3, 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) +
        (∑ i : Fin 3, 2 * u_ρ z i * φ z *
          (-(∑ j : Fin 3, fderiv ℝ (fun y ↦ G_ρ i j (y, z.2)) z.1 (single j 1)) +
            (∑ j : Fin 3, fderiv ℝ (fun y ↦ F_ρ i j (y, z.2)) z.1 (single j 1)) +
            fderiv ℝ (fun y ↦ π_ρ (y, z.2)) z.1 (single i 1))) = 0 := by
    intro z hz
    by_cases hφz : φ z = 0
    · simp [hφz]
    · have hz1 : ρ.rOut < z.2 := lt_of_lt_of_le hρ1 (hδ z (subset_tsupport φ hφz))
      have hz2 : z.2 < T - ρ.rOut := lt_of_lt_of_le hz.2.2 (by linarith)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hpde := mollified_momentum_pde hu2 hquad hG2 hπ2 hmom ρ hz1 hz2 i
      have hfac : 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2 +
          2 * u_ρ z i * φ z *
            (-(∑ j : Fin 3, fderiv ℝ (fun y ↦ G_ρ i j (y, z.2)) z.1 (single j 1)) +
              (∑ j : Fin 3, fderiv ℝ (fun y ↦ F_ρ i j (y, z.2)) z.1 (single j 1)) +
              fderiv ℝ (fun y ↦ π_ρ (y, z.2)) z.1 (single i 1)) =
          2 * u_ρ z i * φ z *
            (deriv (fun s ↦ u_ρ (z.1, s) i) z.2 -
              (∑ j : Fin 3, fderiv ℝ (fun y ↦ G_ρ i j (y, z.2)) z.1 (single j 1)) +
              (∑ j : Fin 3, fderiv ℝ (fun y ↦ F_ρ i j (y, z.2)) z.1 (single j 1)) +
              fderiv ℝ (fun y ↦ π_ρ (y, z.2)) z.1 (single i 1)) := by ring
      rw [hfac, hpde, mul_zero]
  have hcd_dt : ∀ f : Spacetime3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) := fun f hf ↦ by
    have heq : (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) =
        fun z ↦ fderiv ℝ f z (0, 1) :=
      funext fun z ↦ deriv_slice_snd (hf.differentiable (by simp) z)
    rw [heq]; exact contDiff_fderiv_apply hf (0, 1)
  have hcd_dx : ∀ (f : Spacetime3 → ℝ) (j : Fin 3), ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦ f (y, z.2)) z.1 (single j 1)) :=
    fun f j hf ↦ by
      have heq : (fun z : Spacetime3 ↦ fderiv ℝ (fun y ↦ f (y, z.2)) z.1 (single j 1)) =
          fun z ↦ fderiv ℝ f z (single j 1, 0) :=
        funext fun z ↦ fderiv_slice_fst (hf.differentiable (by simp) z) (single j 1)
      rw [heq]; exact contDiff_fderiv_apply hf (single j 1, 0)
  have hi_T1 : Integrable (fun z : Spacetime3 ↦
      ∑ i : Fin 3, 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) μt :=
    hInt (continuous_finsetSum _ fun i _ ↦
      ((continuous_const.mul (hui_sm i).continuous).mul hφ.1.continuous).mul
        (hcd_dt _ (hui_sm i)).continuous)
      (hasCompactSupport_finset_sum fun i _ ↦ hφ.2.1.mul_left.mul_right)
  have hi_T2 : Integrable (fun z : Spacetime3 ↦
      ∑ i : Fin 3, 2 * u_ρ z i * φ z *
        (-(∑ j : Fin 3, fderiv ℝ (fun y ↦ G_ρ i j (y, z.2)) z.1 (single j 1)) +
          (∑ j : Fin 3, fderiv ℝ (fun y ↦ F_ρ i j (y, z.2)) z.1 (single j 1)) +
          fderiv ℝ (fun y ↦ π_ρ (y, z.2)) z.1 (single i 1))) μt :=
    hInt (continuous_finsetSum _ fun i _ ↦
      ((continuous_const.mul (hui_sm i).continuous).mul hφ.1.continuous).mul
        (((continuous_finsetSum _ fun j _ ↦ (hcd_dx _ j (hG_sm i j)).continuous).neg.add
          (continuous_finsetSum _ fun j _ ↦ (hcd_dx _ j (hF_sm i j)).continuous)).add
          (hcd_dx _ i hπ_sm).continuous))
      (hasCompactSupport_finset_sum fun i _ ↦ hφ.2.1.mul_left.mul_right)
  have hi_G : Integrable (fun z : Spacetime3 ↦
      (∑ i : Fin 3, ∑ j : Fin 3, (G_ρ i j z) ^ 2) * φ z) μt :=
    hInt ((continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hG_sm i j).continuous.pow 2).mul hφ.1.continuous) hφ.2.1.mul_left
  have hi_Lap : Integrable
      (fun z : Spacetime3 ↦ ‖u_ρ z‖ ^ 2 * Δ (fun y ↦ φ (y, z.2)) z.1) μt :=
    hInt (hnorm_sm.continuous.mul hlap_φ_sm.continuous) hlap_φ_cs.mul_left
  have hi_FG : Integrable (fun z : Spacetime3 ↦
      (∑ i : Fin 3, ∑ j : Fin 3, F_ρ i j z * G_ρ i j z) * φ z) μt :=
    hInt ((continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hF_sm i j).continuous.mul (hG_sm i j).continuous).mul hφ.1.continuous) hφ.2.1.mul_left
  have hi_Fu : Integrable (fun z : Spacetime3 ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      F_ρ i j z * u_ρ z i * fderiv ℝ (fun y ↦ φ (y, z.2)) z.1 (single j 1)) μt :=
    hInt (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((hF_sm i j).continuous.mul (hui_sm i).continuous).mul (hdx_φ_sm j).continuous)
      (hasCompactSupport_finset_sum fun i _ ↦ hasCompactSupport_finset_sum fun j _ ↦
        (hdx_φ_cs j).mul_left)
  have hi_π : Integrable (fun z : Spacetime3 ↦
      π_ρ z * ⟪u_ρ z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫) μt :=
    hInt (hπ_sm.continuous.mul hinner_sm.continuous) hinner_cs.mul_left
  have hT2_int : (∫ z in univ ×ˢ Ioo 0 t,
        ∑ i : Fin 3, 2 * u_ρ z i * φ z *
          (-(∑ j : Fin 3, fderiv ℝ (fun y ↦ G_ρ i j (y, z.2)) z.1 (single j 1)) +
            (∑ j : Fin 3, fderiv ℝ (fun y ↦ F_ρ i j (y, z.2)) z.1 (single j 1)) +
            fderiv ℝ (fun y ↦ π_ρ (y, z.2)) z.1 (single i 1))) =
      2 * (∫ z in univ ×ˢ Ioo 0 t, (∑ i : Fin 3, ∑ j : Fin 3, (G_ρ i j z) ^ 2) * φ z) -
        (∫ z in univ ×ˢ Ioo 0 t, ‖u_ρ z‖ ^ 2 * Δ (fun y ↦ φ (y, z.2)) z.1) -
        2 * (∫ z in univ ×ˢ Ioo 0 t,
          (∑ i : Fin 3, ∑ j : Fin 3, F_ρ i j z * G_ρ i j z) * φ z) -
        2 * (∫ z in univ ×ˢ Ioo 0 t, ∑ i : Fin 3, ∑ j : Fin 3,
          F_ρ i j z * u_ρ z i * fderiv ℝ (fun y ↦ φ (y, z.2)) z.1 (single j 1)) -
        2 * (∫ z in univ ×ˢ Ioo 0 t,
          π_ρ z * ⟪u_ρ z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫) := by
    rw [prod_restrict_slab t, integral_prod_symm _ hi_T2]
    simp_rw [hSpatial]
    have h1 := hi_G.integral_prod_right.const_mul 2
    have h2 := hi_Lap.integral_prod_right
    have h3 := hi_FG.integral_prod_right.const_mul 2
    have h4 := hi_Fu.integral_prod_right.const_mul 2
    have h5 := hi_π.integral_prod_right.const_mul 2
    dsimp only at h1 h2 h3 h4 h5
    rw [integral_sub (int_sub (int_sub (int_sub h1 h2) h3) h4) h5,
      integral_sub (int_sub (int_sub h1 h2) h3) h4,
      integral_sub (int_sub h1 h2) h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      ← integral_prod_symm _ hi_G, ← integral_prod_symm _ hi_Lap,
      ← integral_prod_symm _ hi_FG, ← integral_prod_symm _ hi_Fu,
      ← integral_prod_symm _ hi_π]
  have hSum_zero :
      (∫ z in univ ×ˢ Ioo 0 t,
          ∑ i : Fin 3, 2 * u_ρ z i * φ z * deriv (fun s ↦ u_ρ (z.1, s) i) z.2) +
        (∫ z in univ ×ˢ Ioo 0 t,
          ∑ i : Fin 3, 2 * u_ρ z i * φ z *
            (-(∑ j : Fin 3, fderiv ℝ (fun y ↦ G_ρ i j (y, z.2)) z.1 (single j 1)) +
              (∑ j : Fin 3, fderiv ℝ (fun y ↦ F_ρ i j (y, z.2)) z.1 (single j 1)) +
              fderiv ℝ (fun y ↦ π_ρ (y, z.2)) z.1 (single i 1))) = 0 := by
    have hμt : volume.restrict (univ ×ˢ Ioo 0 t) = μt := prod_restrict_slab t
    rw [hμt, ← integral_add hi_T1 hi_T2, ← hμt]
    exact setIntegral_eq_zero_of_forall_eq_zero hPDE_zero
  have hCubic := mollified_divFree_cubic_identity hu2 hG2 hdiv hslice hG_slice ρ hφ (t := t)
  have hi_dt : Integrable
      (fun z : Spacetime3 ↦ ‖u_ρ z‖ ^ 2 * deriv (fun s ↦ φ (z.1, s)) z.2) μt :=
    hInt (hnorm_sm.continuous.mul hdt_φ_sm.continuous) hdt_φ_cs.mul_left
  have hi_cub : Integrable (fun z : Spacetime3 ↦
      ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun y ↦ φ (y, z.2)) z.1⟫) μt :=
    hInt (hnorm_sm.continuous.mul hinner_sm.continuous) hinner_cs.mul_left
  have hi_uuG : Integrable (fun z : Spacetime3 ↦
      (∑ i : Fin 3, ∑ j : Fin 3, (u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z) μt :=
    hInt ((continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((hui_sm i).continuous.mul (hui_sm j).continuous).mul (hG_sm i j).continuous).mul
      hφ.1.continuous) hφ.2.1.mul_left
  have hRHS_expand :
      ∫ z in univ ×ˢ Ioo 0 t,
          (‖u_ρ z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_ρ z‖ ^ 2 + 2 * π_ρ z) +
            2 * (∑ i : Fin 3, ∑ j : Fin 3,
              (F_ρ i j z - u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z +
            2 * (∑ i : Fin 3, ∑ j : Fin 3,
              (F_ρ i j z - u_ρ z i * u_ρ z j) * u_ρ z i *
                fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1))) =
        (∫ z in univ ×ˢ Ioo 0 t, ‖u_ρ z‖ ^ 2 * deriv (fun s ↦ φ (z.1, s)) z.2) +
          (∫ z in univ ×ˢ Ioo 0 t, ‖u_ρ z‖ ^ 2 * Δ (fun x ↦ φ (x, z.2)) z.1) +
          (∫ z in univ ×ˢ Ioo 0 t,
            ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) +
          2 * (∫ z in univ ×ˢ Ioo 0 t,
            π_ρ z * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) +
          2 * (∫ z in univ ×ˢ Ioo 0 t,
            (∑ i : Fin 3, ∑ j : Fin 3, F_ρ i j z * G_ρ i j z) * φ z) -
          2 * (∫ z in univ ×ˢ Ioo 0 t,
            (∑ i : Fin 3, ∑ j : Fin 3, (u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z) +
          2 * (∫ z in univ ×ˢ Ioo 0 t, ∑ i : Fin 3, ∑ j : Fin 3,
            F_ρ i j z * u_ρ z i * fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1)) -
          2 * (∫ z in univ ×ˢ Ioo 0 t,
            ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := by
    have hpw : ∀ z : Spacetime3,
        ‖u_ρ z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
          ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_ρ z‖ ^ 2 + 2 * π_ρ z) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_ρ i j z - u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_ρ i j z - u_ρ z i * u_ρ z j) * u_ρ z i *
              fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1)) =
        ((((((‖u_ρ z‖ ^ 2 * deriv (fun s ↦ φ (z.1, s)) z.2 +
            ‖u_ρ z‖ ^ 2 * Δ (fun x ↦ φ (x, z.2)) z.1) +
            ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) +
            2 * (π_ρ z * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫)) +
            2 * ((∑ i : Fin 3, ∑ j : Fin 3, F_ρ i j z * G_ρ i j z) * φ z)) -
            2 * ((∑ i : Fin 3, ∑ j : Fin 3, (u_ρ z i * u_ρ z j) * G_ρ i j z) * φ z)) +
            2 * (∑ i : Fin 3, ∑ j : Fin 3,
              F_ρ i j z * u_ρ z i * fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1))) -
            2 * (‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := fun z ↦ by
      have hcubic_pw : (∑ i : Fin 3, ∑ j : Fin 3,
            (u_ρ z i * u_ρ z j) * u_ρ z i *
              fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1)) =
          ‖u_ρ z‖ ^ 2 * ⟪u_ρ z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ := by
        rw [norm_sq_vec3, inner_grad_eq_sum_fderiv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [sub_mul, Finset.sum_sub_distrib, hcubic_pw]
      ring
    simp_rw [hpw]
    have hμt : volume.restrict (univ ×ˢ Ioo 0 t) = μt := prod_restrict_slab t
    have h12 := int_add hi_dt hi_Lap
    have h123 := int_add h12 hi_cub
    have h1234 := int_add h123 (hi_π.const_mul 2)
    have h12345 := int_add h1234 (hi_FG.const_mul 2)
    have h123456 := int_sub h12345 (hi_uuG.const_mul 2)
    have h1234567 := int_add h123456 (hi_Fu.const_mul 2)
    rw [hμt, integral_sub h1234567 (hi_cub.const_mul 2),
      integral_add h123456 (hi_Fu.const_mul 2), integral_sub h12345 (hi_uuG.const_mul 2),
      integral_add h1234 (hi_FG.const_mul 2), integral_add h123 (hi_π.const_mul 2),
      integral_add h12 hi_cub, integral_add hi_dt hi_Lap,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  linarith

end IncompressibleNavierStokes

end
