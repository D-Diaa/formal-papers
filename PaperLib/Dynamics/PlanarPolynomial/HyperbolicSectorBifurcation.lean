/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PlanarPolynomial.PoincareSphere
public import PaperLib.Topology.FiberBundle.IntervalTrivial

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.CAD.Basic
import TauCeti.Geometry.RealAlgebraic.Stack.Basic

/-!
# Bifurcation Values from Non-Degenerate Hyperbolic Sectors at Infinity

Proves that if `H : MvPolynomial (Fin 2) ℝ` is a planar polynomial and `h` is a non-degenerate
hyperbolic sector of an infinite equilibrium `q ∈ poincareEquator` of `hamiltonianSphereVF H`, then
the two boundary separatrices project into a single fiber `H ⁻¹' {c}` and
`c ∈ Topology.fibrationBifurcationSet (fun p ↦ MvPolynomial.eval ![p.1, p.2] H)`.

Also proves homeomorphism invariance of `Topology.IsFiberLocallyTrivialAt`, generalizes the
northern-hemisphere trajectory reparametrization to arbitrary open convex intervals `J ⊆ ℝ`, and
provides sharp joint non-vacuity and necessity witnesses:

1. **Non-degenerate witness (`H(x, y) = x y² - y`)**: explicit hyperbolic sector at
   `q = !₂[1, 0, 0]` proving joint non-vacuity of all hypotheses and `0 ∈ B(H)`.
2. **Degenerate necessity witness (`H(x, y) = x - y²`)**: explicit degenerate hyperbolic sector
   at `q = !₂[-1, 0, 0]` (`h.IsDegenerate`) while `B(H) = ∅` globally.

## Main declarations

* `Topology.isFiberLocallyTrivialAt_comp_homeomorph`
* `Dynamics.exists_isSphereIntegralCurve_poincareNorthLift_of_ode_on`
* `Dynamics.hamiltonian_nondegenerate_hyperbolic_sector_mem_bifurcationSet`
* `Dynamics.PoincareHyperbolicSector.mem_fibrationBifurcationSet`
* `Dynamics.hamiltonian_nondegenerate_hyperbolic_sector_witness`
* `Dynamics.hamiltonian_degenerate_hyperbolic_sector_no_bifurcation_witness`
-/

public section

open Filter Set Topology

namespace Topology

private lemma isFiberLocallyTrivialAt_comp_homeomorph_mpr {X Y B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    (e : X ≃ₜ Y) (H : Y → B) (c : B) (h : IsFiberLocallyTrivialAt H c) :
    IsFiberLocallyTrivialAt (H ∘ e) c := by
  obtain ⟨U, hUo, hcU, Φ, hcomm⟩ := h
  let lift (S : Set B) : ((H ∘ e) ⁻¹' S : Set X) ≃ₜ (H ⁻¹' S : Set Y) :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1,
        by change H (e (e.symm y.1)) ∈ S; rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦ x.2)
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y ↦ by
        change H (e (e.symm y.1)) ∈ S; rw [e.apply_symm_apply]; exact y.2 }
  exact ⟨U, hUo, hcU, ((lift U).trans Φ).trans ((Homeomorph.refl U).prodCongr (lift {c}).symm),
    fun x ↦ hcomm (lift U x)⟩

/-- Homeomorphism invariance of local fiber triviality at a point `c`. -/
theorem isFiberLocallyTrivialAt_comp_homeomorph {X Y B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    (e : X ≃ₜ Y) (H : Y → B) (c : B) :
    IsFiberLocallyTrivialAt (H ∘ e) c ↔ IsFiberLocallyTrivialAt H c :=
  ⟨fun h ↦ (show H = (H ∘ e) ∘ e.symm by ext y; simp) ▸
      isFiberLocallyTrivialAt_comp_homeomorph_mpr e.symm (H ∘ e) c h,
   isFiberLocallyTrivialAt_comp_homeomorph_mpr e H c⟩

end Topology

namespace Dynamics

section SphereReparamOnInterval

private def euclid3Equiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) where
  __ := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  continuous_toFun := (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).continuous
  continuous_invFun := (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous

private lemma hasDerivAt_euclid3_mk' {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun s ↦ γ s i) (v i) t) : HasDerivAt γ v t :=
  (euclid3Equiv.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Reparametrize a non-singular trajectory `(x r, y r)` of `(c₀ * P, c₀ * Q)` (`c₀ > 0`) on any
open convex interval `J ⊆ ℝ` into a non-singular sphere integral curve of `poincareSphereVF P Q d`
on an open convex interval `I ⊆ ℝ`. -/
theorem exists_isSphereIntegralCurve_poincareNorthLift_of_ode_on
    {P Q : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hdP : P.totalDegree ≤ d) (hdQ : Q.totalDegree ≤ d)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : Convex ℝ J) {r₀ : ℝ} (hr₀ : r₀ ∈ J)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {x y : ℝ → ℝ}
    (hx : ∀ r ∈ J, HasDerivAt x (c₀ * MvPolynomial.eval ![x r, y r] P) r)
    (hy : ∀ r ∈ J, HasDerivAt y (c₀ * MvPolynomial.eval ![x r, y r] Q) r)
    (hns : ∀ r ∈ J, MvPolynomial.eval ![x r, y r] P ≠ 0 ∨ MvPolynomial.eval ![x r, y r] Q ≠ 0) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
      IsSphereIntegralCurve P Q d γ I ∧
      (∀ t ∈ I, poincareSphereVF P Q d (γ t) ≠ 0) ∧
      ∀ r ∈ J, poincareNorthLift (x r, y r) ∈ γ '' I := by
  classical
  let Δ : ℝ → ℝ := fun r ↦ Real.sqrt (x r ^ 2 + y r ^ 2 + 1)
  have hΔ_pos : ∀ r, 0 < Δ r := fun r ↦ Real.sqrt_pos.mpr (by positivity)
  have hΔ_ge : ∀ r, 1 ≤ Δ r := fun r ↦ Real.one_le_sqrt.mpr (by nlinarith)
  let f : ℝ → ℝ := fun r ↦ c₀ * Δ r ^ (d - 1)
  have hf_pos : ∀ r, 0 < f r := fun r ↦
    lt_of_lt_of_le hc₀ (le_mul_of_one_le_right hc₀.le (one_le_pow₀ (hΔ_ge r)))
  have hx_cont : ContinuousOn x J := fun r hr ↦ (hx r hr).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y J := fun r hr ↦ (hy r hr).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f J := continuousOn_const.mul
    ((((hx_cont.pow 2).add (hy_cont.pow 2) |>.add continuousOn_const).sqrt).pow (d - 1))
  let T : ℝ → ℝ := fun r ↦ ∫ w in r₀..r, f w
  have hT_deriv : ∀ r ∈ J, HasDerivAt T (f r) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hf_cont.mono (hJc.ordConnected.uIcc_subset hr₀ hr)).intervalIntegrable)
      (hf_cont.stronglyMeasurableAtFilter hJo r hr) (hf_cont.continuousAt (hJo.mem_nhds hr))
  have hT_cont : ContinuousOn T J := fun r hr ↦ (hT_deriv r hr).continuousAt.continuousWithinAt
  have hT_strict : StrictMonoOn T J := strictMonoOn_of_deriv_pos hJc hT_cont
    fun r hr ↦ by rw [(hT_deriv r (interior_subset hr)).deriv]; exact hf_pos r
  let I : Set ℝ := T '' J
  have hI_conv : Convex ℝ I := Set.OrdConnected.convex ⟨by
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ t ⟨ht₁, ht₂⟩
    by_cases hle : r₁ ≤ r₂
    · have hsub := hJc.ordConnected.out hr₁ hr₂
      obtain ⟨r, hr, hTr⟩ := intermediate_value_Icc hle (hT_cont.mono hsub) ⟨ht₁, ht₂⟩
      exact ⟨r, hsub hr, hTr⟩
    · exact absurd (ht₁.trans ht₂) (not_le_of_gt (hT_strict hr₂ hr₁ (lt_of_not_ge hle)))⟩
  have hI_open : IsOpen I := isOpen_iff_forall_mem_open.mpr <| by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJo r hr
    have hsub : Set.Icc (r - δ / 2) (r + δ / 2) ⊆ J := fun w hw ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2])
    refine ⟨Set.Ioo (T (r - δ / 2)) (T (r + δ / 2)), fun t ht ↦ ?_, isOpen_Ioo,
      ⟨hT_strict (hsub ⟨by linarith, by linarith⟩) hr (by linarith),
       hT_strict hr (hsub ⟨by linarith, by linarith⟩) (by linarith)⟩⟩
    obtain ⟨w, hw, hTw⟩ := intermediate_value_Icc (by linarith : r - δ / 2 ≤ r + δ / 2)
      (hT_cont.mono hsub) (Set.Ioo_subset_Icc_self ht)
    exact ⟨w, hsub hw, hTw⟩
  let rfn : ℝ → ℝ := Function.invFunOn T J
  have hrfn_mem : ∀ t ∈ I, rfn t ∈ J := fun _ h ↦ Function.invFunOn_mem h
  have hT_rfn : ∀ t ∈ I, T (rfn t) = t := fun _ h ↦ Function.invFunOn_eq h
  have hrfn_T : ∀ r ∈ J, rfn (T r) = r := fun r hr ↦
    hT_strict.injOn (hrfn_mem _ ⟨r, hr, rfl⟩) hr (hT_rfn _ ⟨r, hr, rfl⟩)
  have hrfn_cont : ∀ t ∈ I, ContinuousAt rfn t := fun t ht ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    let r := rfn t; have hr : r ∈ J := hrfn_mem t ht
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hJo r hr
    let δ := min (δ₀ / 2) (ε / 2); have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hε)
    have hsub : Set.Icc (r - δ) (r + δ) ⊆ J := fun w hw ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left (δ₀ / 2) (ε / 2); constructor <;> linarith [hw.1, hw.2]
    have hrm : r - δ ∈ J := hsub ⟨by linarith, by linarith⟩
    have hrp : r + δ ∈ J := hsub ⟨by linarith, by linarith⟩
    have hU : Set.Ioo (T (r - δ)) (T (r + δ)) ∈ 𝓝 t := isOpen_Ioo.mem_nhds
      ⟨by rw [← hT_rfn t ht]; exact hT_strict hrm hr (by linarith),
       by rw [← hT_rfn t ht]; exact hT_strict hr hrp (by linarith)⟩
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨η, hη, fun s hs ↦ ?_⟩
    have hs_oo := hη_sub hs
    obtain ⟨w, hw, hTw⟩ := intermediate_value_Icc (by linarith : r - δ ≤ r + δ)
      (hT_cont.mono hsub) (Set.Ioo_subset_Icc_self hs_oo)
    have hsI : s ∈ I := ⟨w, hsub hw, hTw⟩
    have h1 : r - δ < rfn s := by
      by_contra hle; push Not at hle
      exact (eq_or_lt_of_le hle).elim (fun he ↦ hs_oo.1.ne (by rw [← hT_rfn s hsI, he]))
        (fun hl ↦ not_lt_of_gt (hT_strict (hrfn_mem s hsI) hrm hl) ((hT_rfn s hsI).symm ▸ hs_oo.1))
    have h2 : rfn s < r + δ := by
      by_contra hle; push Not at hle
      exact (eq_or_lt_of_le hle).elim (fun he ↦ hs_oo.2.ne' (by rw [← hT_rfn s hsI, he]))
        (fun hl ↦ not_lt_of_gt (hT_strict hrp (hrfn_mem s hsI) hl) ((hT_rfn s hsI).symm ▸ hs_oo.2))
    rw [Real.dist_eq, abs_lt]; have := min_le_right (δ₀ / 2) (ε / 2); constructor <;> linarith
  have hrfn_deriv : ∀ t ∈ I, HasDerivAt rfn (f (rfn t))⁻¹ t := fun t ht ↦
    (hT_deriv (rfn t) (hrfn_mem t ht)).of_local_left_inverse (hrfn_cont t ht)
      (hf_pos _).ne' (Filter.eventually_of_mem (hI_open.mem_nhds ht) hT_rfn)
  let η : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ poincareNorthLift (x r, y r)
  have hη_deriv : ∀ r ∈ J, HasDerivAt η (f r • poincareSphereVF P Q d (η r)) r := fun r hr ↦ by
    have hproj : poincareProjInv (η r) = (x r, y r) := poincareProjInv_poincareNorthLift _
    have hx0 : η r 0 / η r 2 = x r := congrArg Prod.fst hproj
    have hy0 : η r 1 / η r 2 = y r := congrArg Prod.snd hproj
    have hR : ∀ {R : MvPolynomial (Fin 2) ℝ}, R.totalDegree ≤ d →
        MvPolynomial.eval ![x r, y r] R = Δ r ^ d * homogS2 d R (η r) := fun hRd ↦ by
      have hhom := eval_homogS2_of_totalDegree_le hRd (poincareNorthLift_mem (x r, y r)).2.ne'
      rw [hx0, hy0, poincareNorthLift_two] at hhom; dsimp only at hhom
      rw [hhom, one_div, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (hΔ_pos r).ne')]
    have hP_eval := hR hdP; have hQ_eval := hR hdQ
    have hrad : HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2 + 1)
        (2 * c₀ * (x r * MvPolynomial.eval ![x r, y r] P +
          y r * MvPolynomial.eval ![x r, y r] Q)) r := by
      convert (((hx r hr).pow 2).add ((hy r hr).pow 2)).add (hasDerivAt_const r 1) using 1; ring
    have hΔ_d : HasDerivAt Δ (c₀ * (x r * MvPolynomial.eval ![x r, y r] P +
        y r * MvPolynomial.eval ![x r, y r] Q) / Δ r) r := by
      refine (hrad.sqrt (by positivity : x r ^ 2 + y r ^ 2 + 1 ≠ 0)).congr_deriv ?_
      rw [div_eq_mul_inv]; ring
    have hd_pow : Δ r ^ d = Δ r ^ (d - 1) * Δ r := by rw [← pow_succ, Nat.sub_add_cancel hd]
    have hΔ0 : Δ r ≠ 0 := (hΔ_pos r).ne'
    refine hasDerivAt_euclid3_mk' fun i ↦ ?_; fin_cases i
    · refine ((hx r hr).div hΔ_d hΔ0).congr_deriv ?_
      change _ = f r * poincareSphereVF P Q d (η r) 0
      rw [poincareSphereVF_zero, hP_eval, hQ_eval, hd_pow]
      change _ = c₀ * Δ r ^ (d - 1) * ((1 - (x r / Δ r) ^ 2) * homogS2 d P (η r) -
        (x r / Δ r) * (y r / Δ r) * homogS2 d Q (η r))
      field_simp [hΔ0]; ring
    · refine ((hy r hr).div hΔ_d hΔ0).congr_deriv ?_
      change _ = f r * poincareSphereVF P Q d (η r) 1
      rw [poincareSphereVF_one, hP_eval, hQ_eval, hd_pow]
      change _ = c₀ * Δ r ^ (d - 1) * (-(x r / Δ r * (y r / Δ r) * homogS2 d P (η r)) +
        (1 - (y r / Δ r) ^ 2) * homogS2 d Q (η r))
      field_simp [hΔ0]; ring
    · refine ((hasDerivAt_const r (1 : ℝ)).div hΔ_d hΔ0).congr_deriv ?_
      change _ = f r * poincareSphereVF P Q d (η r) 2
      rw [poincareSphereVF_two, hP_eval, hQ_eval, hd_pow]
      change _ = c₀ * Δ r ^ (d - 1) * (-(1 / Δ r) * (x r / Δ r * homogS2 d P (η r) +
        y r / Δ r * homogS2 d Q (η r)))
      field_simp [hΔ0]; ring
  refine ⟨η ∘ rfn, I, ⟨hI_open, hI_conv, fun t ht ↦ ⟨(poincareNorthLift_mem _).1, ?_⟩⟩,
    fun t ht hz ↦ ?_, fun r hr ↦ ⟨T r, ⟨r, hr, rfl⟩, ?_⟩⟩
  · simpa [smul_smul, inv_mul_cancel₀ (hf_pos (rfn t)).ne'] using
      (hη_deriv (rfn t) (hrfn_mem t ht)).scomp t (hrfn_deriv t ht)
  · set w := η (rfn t)
    have hw_sph : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := (poincareNorthLift_mem _).1
    have hw2 : w 2 ≠ 0 := (poincareNorthLift_mem _).2.ne'
    have hz0 : (1 - w 0 ^ 2) * homogS2 d P w - w 0 * w 1 * homogS2 d Q w = 0 := by
      simpa [poincareSphereVF_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    have hz1 : -(w 0 * w 1 * homogS2 d P w) + (1 - w 1 ^ 2) * homogS2 d Q w = 0 := by
      simpa [poincareSphereVF_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
    have hp0 := (mul_eq_zero.mp (show w 2 ^ 2 * homogS2 d P w = 0 by
      linear_combination (1 - w 1 ^ 2) * hz0 + (w 0 * w 1) * hz1 +
        homogS2 d P w * hw_sph)).resolve_left (pow_ne_zero 2 hw2)
    have hq0 := (mul_eq_zero.mp (show w 2 ^ 2 * homogS2 d Q w = 0 by
      linear_combination (w 0 * w 1) * hz0 + (1 - w 0 ^ 2) * hz1 +
        homogS2 d Q w * hw_sph)).resolve_left (pow_ne_zero 2 hw2)
    rw [eval_homogS2_of_totalDegree_le hdP hw2, mul_eq_zero] at hp0
    rw [eval_homogS2_of_totalDegree_le hdQ hw2, mul_eq_zero] at hq0
    have hproj : poincareProjInv w = (x (rfn t), y (rfn t)) := poincareProjInv_poincareNorthLift _
    have hx0 : w 0 / w 2 = x (rfn t) := congrArg Prod.fst hproj
    have hy0 : w 1 / w 2 = y (rfn t) := congrArg Prod.snd hproj
    rw [hx0, hy0] at hp0 hq0
    exact (hns (rfn t) (hrfn_mem t ht)).elim
      (fun h ↦ h (hp0.resolve_left (pow_ne_zero d hw2)))
      (fun h ↦ h (hq0.resolve_left (pow_ne_zero d hw2)))
  · change η (rfn (T r)) = poincareNorthLift (x r, y r); rw [hrfn_T r hr]

end SphereReparamOnInterval

section HyperbolicSectorBifurcationProof

private lemma homogS2_zero_of_eq_zero {d : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P = 0) (y : EuclideanSpace ℝ (Fin 3)) : homogS2 d P y = 0 := by
  subst hP; by_cases hy2 : y 2 = 0
  · rw [eval_homogS2_at_equator d 0 hy2]; simp
  · rw [eval_homogS2_of_totalDegree_le (by simp) hy2]; simp

private lemma sector_one_le_totalDegree {H : MvPolynomial (Fin 2) ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q) : 1 ≤ H.totalDegree := by
  by_contra h0; push Not at h0
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : H.totalDegree = 0)
  have hp0 : MvPolynomial.pderiv 0 H = 0 := by rw [hc]; simp
  have hp1 : MvPolynomial.pderiv 1 H = 0 := by rw [hc]; simp
  obtain ⟨γ, I, _, hns, hcov⟩ := h.left_separatrix
  obtain ⟨t, ht, _⟩ := hcov 1 (Set.right_mem_Ioc.mpr zero_lt_one)
  have hp0' := homogS2_zero_of_eq_zero (d := hamiltonianSphereDeg H) hp0 (γ t)
  have hp1' := homogS2_zero_of_eq_zero (d := hamiltonianSphereDeg H) (neg_eq_zero.mpr hp1) (γ t)
  apply hns t ht; ext i; fin_cases i
  · change poincareSphereVF _ _ _ (γ t) 0 = 0; rw [poincareSphereVF_zero, hp0', hp1']; ring
  · change poincareSphereVF _ _ _ (γ t) 1 = 0; rw [poincareSphereVF_one, hp0', hp1']; ring
  · change poincareSphereVF _ _ _ (γ t) 2 = 0; rw [poincareSphereVF_two, hp0', hp1']; ring

private lemma eval_finSuccEquiv_fin1 (Q : MvPolynomial (Fin 1) ℝ) (y : ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ 0 Q).map (MvPolynomial.eval Fin.elim0)).eval y =
      MvPolynomial.eval ![y] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [show (MvPolynomial.finSuccEquiv ℝ 0) (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a)
      from AlgHom.commutes (MvPolynomial.finSuccEquiv ℝ 0).toAlgHom a]
    simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : i = 0 := Fin.eq_zero i; subst hi
    rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_X, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X]; rfl

private lemma eval_finSuccEquiv_fin2 (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ 1 P).map (MvPolynomial.eval ![y])).eval x =
      MvPolynomial.eval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show (MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a)
      from AlgHom.commutes (MvPolynomial.finSuccEquiv ℝ 1).toAlgHom a]
    simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · change Polynomial.eval x (Polynomial.map (MvPolynomial.eval ![y])
          ((MvPolynomial.finSuccEquiv ℝ 1) (p * MvPolynomial.X 0))) = _
      rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_X, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X]; rfl
    · change Polynomial.eval x (Polynomial.map (MvPolynomial.eval ![y])
          ((MvPolynomial.finSuccEquiv ℝ 1) (p * MvPolynomial.X (Fin.succ 0)))) = _
      rw [map_mul, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_C, hp, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_X]; rfl

private lemma mvPolynomial_eq_zero_of_open_vanishing {P : MvPolynomial (Fin 2) ℝ}
    {W : Set (Fin 2 → ℝ)} (hWo : IsOpen W) (hWne : W.Nonempty)
    (hzero : ∀ w ∈ W, MvPolynomial.eval w P = 0) : P = 0 := by
  obtain ⟨w₀, hw₀⟩ := hWne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo w₀ hw₀
  have hxy : ∀ x ∈ Set.Ioo (w₀ 0 - ε / 2) (w₀ 0 + ε / 2),
      ∀ y ∈ Set.Ioo (w₀ 1 - ε / 2) (w₀ 1 + ε / 2), MvPolynomial.eval ![x, y] P = 0 :=
        fun x hx y hy ↦
    hzero ![x, y] (hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i
      · change dist x (w₀ 0) < ε; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      · change dist y (w₀ 1) < ε; rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]))
  have hslice : ∀ y ∈ Set.Ioo (w₀ 1 - ε / 2) (w₀ 1 + ε / 2),
      (MvPolynomial.finSuccEquiv ℝ 1 P).map (MvPolynomial.eval ![y]) = 0 := fun y hy ↦
    Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (by linarith : w₀ 0 - ε / 2 < w₀ 0 + ε / 2)).mono fun x hx ↦ by
        change ((MvPolynomial.finSuccEquiv ℝ 1 P).map (MvPolynomial.eval ![y])).eval x = 0
        rw [eval_finSuccEquiv_fin2]; exact hxy x hx y hy)
  have hmap_inj : Function.Injective
      (Polynomial.mapRingHom (MvPolynomial.eval (R := ℝ) Fin.elim0)) :=
    Polynomial.map_injective _ fun a b hab ↦ by
      have heval : ∀ q : MvPolynomial (Fin 0) ℝ, MvPolynomial.C (MvPolynomial.eval Fin.elim0 q) =
          q := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C _ => simp
        | add _ _ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
        | mul_X _ i => exact Fin.elim0 i
      rw [← heval a, ← heval b, hab]
  have hcoeffs : ∀ k : ℕ, (MvPolynomial.finSuccEquiv ℝ 1 P).coeff k = 0 := fun k ↦
    (MvPolynomial.finSuccEquiv ℝ 0).injective (hmap_inj ((Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.Ioo_infinite (by linarith : w₀ 1 - ε / 2 < w₀ 1 + ε / 2)).mono fun y hy ↦ by
        change ((MvPolynomial.finSuccEquiv ℝ 0
          ((MvPolynomial.finSuccEquiv ℝ 1 P).coeff k)).map (MvPolynomial.eval Fin.elim0)).eval y = 0
        rw [eval_finSuccEquiv_fin1]
        simpa [Polynomial.coeff_map] using
          congrArg (fun q : Polynomial ℝ ↦ q.coeff k) (hslice y hy))).trans (map_zero _).symm))
  exact (MvPolynomial.finSuccEquiv ℝ 1).injective
    ((show MvPolynomial.finSuccEquiv ℝ 1 P = 0 by ext k; simp [hcoeffs k]).trans (map_zero _).symm)

private lemma cad_fin1_unbounded_cell_aux {m : ℕ}
    {θu : Fin m → ↥(Set.univ : Set (Fin 0 → ℝ)) → ℝ}
    (hθu : TauCeti.IsSemialgebraicStack Set.univ θu) :
    ∃ B_inf ∈ TauCeti.stackCells (Set.univ : Set (Fin 0 → ℝ)) θu,
      ∃ M₀ : ℝ, IsOpen B_inf ∧ ∀ z : Fin 1 → ℝ, M₀ < z 0 → z ∈ B_inf := by
  cases m with
  | zero =>
    let B_inf := TauCeti.cylinder (Set.univ : Set (Fin 0 → ℝ)) '' TauCeti.sectorSet θu (0 : Fin 1)
    have hB_univ : B_inf = Set.univ := by
      dsimp [B_inf]; rw [TauCeti.sectorSet_fin_zero, Set.image_univ, TauCeti.range_cylinder]
      ext z; simp
    exact ⟨B_inf, TauCeti.image_cylinder_sectorSet_mem_stackCells 0, 0,
      hB_univ ▸ isOpen_univ, fun _ _ ↦ hB_univ ▸ trivial⟩
  | succ n =>
    let B_inf := TauCeti.cylinder (Set.univ : Set (Fin 0 → ℝ)) ''
      TauCeti.sectorSet θu (Fin.last (n + 1))
    let u₀ : ↥(Set.univ : Set (Fin 0 → ℝ)) := ⟨Fin.elim0, trivial⟩
    let M₀ : ℝ := θu (Fin.last n) u₀
    have hB_eq : B_inf = {z : Fin 1 → ℝ | M₀ < z 0} := by
      ext z
      rw [TauCeti.mem_image_cylinder,
        TauCeti.sectorSet_last (θ := θu) fun x ↦ (hθu.strictMono x).monotone]
      have ht : (⟨Fin.tail z, trivial⟩ : ↥(Set.univ : Set (Fin 0 → ℝ))) = u₀ :=
        Subtype.ext (Subsingleton.elim _ _)
      exact ⟨fun ⟨_, hz⟩ ↦ by dsimp only [Set.mem_ofPred_eq] at hz; rwa [ht] at hz,
        fun hz ↦ ⟨trivial, by dsimp only [Set.mem_ofPred_eq]; rwa [ht]⟩⟩
    exact ⟨B_inf, TauCeti.image_cylinder_sectorSet_mem_stackCells (Fin.last (n + 1)), M₀,
      hB_eq ▸ isOpen_lt continuous_const (continuous_apply 0), fun _ hz ↦ hB_eq ▸ hz⟩

private lemma cad_fin1_unbounded_cell {𝒟 : Set (Set (Fin 1 → ℝ))} (h𝒟 : TauCeti.IsCAD 1 𝒟) :
    ∃ B_inf ∈ 𝒟, ∃ M₀ : ℝ, IsOpen B_inf ∧ ∀ z : Fin 1 → ℝ, M₀ < z 0 → z ∈ B_inf := by
  cases h𝒟 with
  | @succ _ 𝒟₀ k₀ θ₀ h𝒟₀ hθ₀ =>
    have h𝒟₀_eq : 𝒟₀ = {Set.univ} := by cases h𝒟₀; rfl
    subst h𝒟₀_eq
    obtain ⟨B_inf, hB_mem, M₀, hB_open, hB_gt⟩ :=
      cad_fin1_unbounded_cell_aux (hθ₀ Set.univ (Set.mem_singleton _))
    exact ⟨B_inf, Set.mem_iUnion₂.mpr ⟨Set.univ, Set.mem_singleton _, hB_mem⟩, M₀, hB_open, hB_gt⟩

private lemma finite_closed_disjoint_cover_connected {α ι : Type*}
    [TopologicalSpace α] [ConnectedSpace α] {s : Finset ι} {F : ι → Set α}
    (hclosed : ∀ i ∈ s, IsClosed (F i)) (hdisj : (s : Set ι).PairwiseDisjoint F)
    (hcov : ∀ x : α, ∃ i ∈ s, x ∈ F i) {x₀ : α} {i₀ : ι} (hi₀ : i₀ ∈ s) (hx₀ : x₀ ∈ F i₀) :
    ∀ x : α, x ∈ F i₀ := by
  classical
  have hcomp : (F i₀)ᶜ = ⋃ j ∈ s.erase i₀, F j := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase]
    exact ⟨fun hnx ↦ let ⟨j, hj, hxj⟩ := hcov x; ⟨j, ⟨fun hji ↦ hnx (hji ▸ hxj), hj⟩, hxj⟩,
      fun ⟨j, ⟨hji, hj⟩, hxj⟩ hx0 ↦ (Set.disjoint_left.mp (hdisj hj hi₀ hji) hxj) hx0⟩
  have hopen₀ : IsOpen (F i₀) := by
    rw [← isClosed_compl_iff, hcomp]
    exact isClosed_biUnion_finset fun j hj ↦ hclosed j (Finset.erase_subset _ _ hj)
  intro x; rw [IsClopen.eq_univ ⟨hclosed i₀ hi₀, hopen₀⟩ ⟨x₀, hx₀⟩]; trivial

private lemma continuous_mvPolynomial_eval_prod (H : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] H) :=
  H.continuous_eval.comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private lemma eval_bind₁_real {σ τ : Type*} (f : σ → MvPolynomial τ ℝ)
    (g : τ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval g (f i)) p :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) g f p

private lemma poincareProjInv_inj_of_same_sign {s₀ : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin 3)}
    (hy₁ : y₁ ∈ poincareSphere) (hy₂ : y₂ ∈ poincareSphere)
    (hs₁ : 0 < s₀ * y₁ 2) (hs₂ : 0 < s₀ * y₂ 2)
    (hproj : poincareProjInv y₁ = poincareProjInv y₂) : y₁ = y₂ := by
  have hy₁_ne : y₁ 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs₁; exact lt_irrefl 0 hs₁
  have hy₂_ne : y₂ 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hs₂; exact lt_irrefl 0 hs₂
  have hx : y₁ 0 / y₁ 2 = y₂ 0 / y₂ 2 := congrArg Prod.fst hproj
  have hy : y₁ 1 / y₁ 2 = y₂ 1 / y₂ 2 := congrArg Prod.snd hproj
  have hsq₁ : y₁ 2 ^ 2 * ((y₁ 0 / y₁ 2) ^ 2 + (y₁ 1 / y₁ 2) ^ 2 + 1) = 1 := by
    have hs : y₁ 0 ^ 2 + y₁ 1 ^ 2 + y₁ 2 ^ 2 = 1 := hy₁; field_simp [hy₁_ne]; exact hs
  have hsq₂ : y₂ 2 ^ 2 * ((y₂ 0 / y₂ 2) ^ 2 + (y₂ 1 / y₂ 2) ^ 2 + 1) = 1 := by
    have hs : y₂ 0 ^ 2 + y₂ 1 ^ 2 + y₂ 2 ^ 2 = 1 := hy₂; field_simp [hy₂_ne]; exact hs
  have hsq_eq : y₁ 2 ^ 2 = y₂ 2 ^ 2 := by
    rw [← hx, ← hy] at hsq₂
    exact mul_right_cancel₀ (by positivity : (0 : ℝ) < (y₁ 0 / y₁ 2) ^ 2 + (y₁ 1 / y₁ 2) ^ 2 +
      1).ne' (hsq₁.trans hsq₂.symm)
  have h2_eq : y₁ 2 = y₂ 2 := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq).resolve_right fun h ↦ by
    rw [h, mul_neg] at hs₁; linarith
  ext i; fin_cases i
  · exact (div_left_inj₀ hy₂_ne).mp (h2_eq ▸ hx)
  · exact (div_left_inj₀ hy₂_ne).mp (h2_eq ▸ hy)
  · exact h2_eq

private lemma exists_upper_graphs_of_nonconst (H : MvPolynomial (Fin 2) ℝ)
    (hm : 1 ≤ H.totalDegree) (c : ℝ) :
    ∃ M : ℝ, ∃ k : ℕ, ∃ θ : Fin k → Set.Ioi M → ℝ,
      (∀ i, Continuous (θ i)) ∧ (∀ y, Function.Injective (fun i ↦ θ i y)) ∧
      (∀ p : ℝ × ℝ, MvPolynomial.eval ![p.1, p.2] H = c → ∀ hp : M < p.2,
        ∃ i : Fin k, p.1 = θ i ⟨p.2, hp⟩) := by
  classical
  let S : Set (Fin 2 → ℝ) := {w | MvPolynomial.eval w (H - MvPolynomial.C c) = 0}
  have hS_no_open : ∀ W : Set (Fin 2 → ℝ), IsOpen W → W ⊆ S → ¬ W.Nonempty :=
    fun W hWo hWS hWne ↦ by
      have hH := sub_eq_zero.mp (mvPolynomial_eq_zero_of_open_vanishing hWo hWne fun w hw ↦ hWS hw)
      have : H.totalDegree = 0 := by rw [hH]; simp
      omega
  obtain ⟨𝒞, h𝒞, hadap⟩ :=
    (TauCeti.isSemialgebraic_eval_eq_zero (H - MvPolynomial.C c)).exists_isCAD_subset_or_disjoint
  cases h𝒞 with
  | @succ _ 𝒟 k θ h𝒟 hθ =>
    obtain ⟨B_inf, hB_mem, M, hB_open, hB_gt⟩ := cad_fin1_unbounded_cell h𝒟
    have hθ₁ := hθ B_inf hB_mem
    have hno_sector : ∀ j : Fin (k B_inf + 1),
        ¬ (TauCeti.cylinder B_inf '' TauCeti.sectorSet (θ B_inf) j ⊆ S) := fun j hsub ↦ by
      let E := TauCeti.cylinder B_inf '' TauCeti.sectorSet (θ B_inf) j
      have hE_ne : E.Nonempty := ((TauCeti.IsCAD.succ k θ h𝒟 hθ).isConnected
        (Set.mem_iUnion₂.mpr ⟨B_inf, hB_mem,
          TauCeti.image_cylinder_sectorSet_mem_stackCells j⟩)).nonempty
      let cylPre : Set (Fin 2 → ℝ) := Fin.tail ⁻¹' B_inf
      have hcyl_open : IsOpen cylPre :=
        hB_open.preimage (continuous_pi fun i ↦ continuous_apply i.succ)
      let ψ : cylPre → ↥B_inf × ℝ := fun w ↦ (⟨Fin.tail w.1, w.2⟩, w.1 0)
      have hψ_cont : Continuous ψ := ((continuous_pi fun i ↦
        (continuous_apply i.succ).comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_apply 0).comp continuous_subtype_val)
      have hpre_eq : (Subtype.val : cylPre → Fin 2 → ℝ) ⁻¹' E =
          ψ ⁻¹' TauCeti.sectorSet (θ B_inf) j := Set.ext fun w ↦ by
        simp only [Set.mem_preimage, E, TauCeti.mem_image_cylinder, ψ]
        exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨w.2, hw⟩⟩
      have hE_eq : Subtype.val '' ((Subtype.val : cylPre → Fin 2 → ℝ) ⁻¹' E) = E := by
        rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_self_of_subset_left
          fun w hw ↦ (TauCeti.mem_image_cylinder.mp hw).1]
      exact hS_no_open E (hE_eq ▸ hcyl_open.isOpenEmbedding_subtypeVal.isOpenMap _
        (hpre_eq ▸ (TauCeti.isOpen_sectorSet hθ₁.continuous j).preimage hψ_cont)) hsub hE_ne
    let emb : Set.Ioi M → ↥B_inf := fun y ↦ ⟨![y.1], hB_gt ![y.1] y.2⟩
    have hemb_cont : Continuous emb := Continuous.subtype_mk (continuous_pi fun i ↦ by
      have hi : i = 0 := Fin.eq_zero i; subst hi; exact continuous_subtype_val.congr fun _ ↦ rfl) _
    refine ⟨M, k B_inf, fun i y ↦ θ B_inf i (emb y), fun i ↦ (hθ₁.continuous i).comp hemb_cont,
      fun y ↦ (hθ₁.strictMono (emb y)).injective, fun p hpH hpM ↦ ?_⟩
    let w : Fin 2 → ℝ := ![p.1, p.2]
    have hwS : w ∈ S := by
      change MvPolynomial.eval ![p.1, p.2] (H - MvPolynomial.C c) = 0; simp [hpH]
    have hwB : Fin.tail w ∈ B_inf := hB_gt _ (by simpa [w] using hpM)
    obtain ⟨E, hE𝒞, hwE⟩ := Set.mem_sUnion.mp
      ((TauCeti.IsCAD.succ k θ h𝒟 hθ).isPartition.sUnion_eq_univ ▸ Set.mem_univ w)
    have hES : E ⊆ S := (hadap E hE𝒞).resolve_right fun hd ↦ Set.disjoint_left.mp hd hwE hwS
    obtain ⟨C, hC𝒟, hEC⟩ := Set.mem_iUnion₂.mp hE𝒞
    have htailC : Fin.tail w ∈ C :=
      (TauCeti.image_tail_of_mem_stackCells (hθ C hC𝒟).strictMono hEC) ▸ ⟨w, hwE, rfl⟩
    have hCB : C = B_inf := by_contra fun hne ↦
      Set.disjoint_left.mp (h𝒟.isPartition.pairwiseDisjoint hC𝒟 hB_mem hne) htailC hwB
    rcases TauCeti.mem_stackCells.mp (hCB ▸ hEC) with ⟨i, hi_eq⟩ | ⟨j, hj_eq⟩
    · have hsec := TauCeti.mem_sectionSet.mp (TauCeti.mem_image_cylinder.mp (hi_eq ▸ hwE)).2
      rw [show (⟨Fin.tail w, hwB⟩ : ↥B_inf) = emb ⟨p.2, hpM⟩ from
        Subtype.ext (by ext j; rw [Fin.eq_zero j]; rfl)] at hsec
      exact ⟨i, hsec.symm⟩
    · exact absurd (hj_eq ▸ hES) (hno_sector j)

private lemma not_injective_of_peak_in_graphs {S : Set (ℝ × ℝ)} {M R : ℝ} (hMR : M < R)
    {k : ℕ} {θ : Fin k → Set.Ioi M → ℝ}
    (hθ_cont : ∀ i, Continuous (θ i)) (hθ_inj : ∀ y, Function.Injective (fun i ↦ θ i y))
    (hθ_cov : ∀ p ∈ S, ∀ hp : M < p.2, ∃ i : Fin k, p.1 = θ i ⟨p.2, hp⟩)
    {a m b : ℝ} (ham : a < m) (hmb : m < b)
    {α : ℝ → ℝ × ℝ} (hα_cont : ContinuousOn α (Set.Icc a b)) (hα_inj : Set.InjOn α (Set.Icc a b))
    (hα_mem : ∀ u ∈ Set.Icc a b, α u ∈ S)
    (hα_a : (α a).2 < R) (hα_m : R < (α m).2) (hα_b : (α b).2 < R) : False := by
  classical
  let yfn : ℝ → ℝ := fun u ↦ (α u).2
  have hy_cont : ContinuousOn yfn (Set.Icc a b) := continuous_snd.comp_continuousOn hα_cont
  let A : Set ℝ := Set.Icc a m ∩ yfn ⁻¹' Set.Iic R
  have hA_bdd : BddAbove A := ⟨m, fun _ hu ↦ hu.1.2⟩; let u_L : ℝ := sSup A
  have huL_mem : u_L ∈ A :=
    ((hy_cont.mono (Set.Icc_subset_Icc_right hmb.le)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic).csSup_mem ⟨a, ⟨le_rfl, ham.le⟩, hα_a.le⟩ hA_bdd
  have huL_lt_m : u_L < m := lt_of_le_of_ne huL_mem.1.2 fun h ↦ by
    linarith [show yfn m ≤ R from h ▸ huL_mem.2]
  have hgt_L : ∀ u ∈ Set.Ioo u_L m, R < yfn u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt hu.1 (le_csSup hA_bdd ⟨⟨huL_mem.1.1.trans hu.1.le, hu.2.le⟩, hle⟩)
  have huL_eq_R : yfn u_L = R := le_antisymm huL_mem.2 (by
    have hne : (𝓝[Set.Ioo u_L m] u_L).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT huL_lt_m]; infer_instance
    exact ge_of_tendsto ((hy_cont u_L ⟨huL_mem.1.1, huL_mem.1.2.trans hmb.le⟩).mono_left
      (nhdsWithin_mono u_L fun u (hu : u ∈ Set.Ioo u_L m) ↦
        ⟨huL_mem.1.1.trans hu.1.le, hu.2.le.trans hmb.le⟩))
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hgt_L u hu).le))
  let B : Set ℝ := Set.Icc m b ∩ yfn ⁻¹' Set.Iic R
  have hB_bdd : BddBelow B := ⟨m, fun _ hu ↦ hu.1.1⟩; let u_R : ℝ := sInf B
  have huR_mem : u_R ∈ B :=
    ((hy_cont.mono (Set.Icc_subset_Icc_left ham.le)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic).csInf_mem ⟨b, ⟨hmb.le, le_rfl⟩, hα_b.le⟩ hB_bdd
  have hm_lt_uR : m < u_R := lt_of_le_of_ne huR_mem.1.1 fun h ↦ by
    linarith [show yfn m ≤ R from h.symm ▸ huR_mem.2]
  have hgt_R : ∀ u ∈ Set.Ioo m u_R, R < yfn u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt hu.2 (csInf_le hB_bdd ⟨⟨hu.1.le, hu.2.le.trans huR_mem.1.2⟩, hle⟩)
  have huR_eq_R : yfn u_R = R := le_antisymm huR_mem.2 (by
    have hne : (𝓝[Set.Ioo m u_R] u_R).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hm_lt_uR]; infer_instance
    exact ge_of_tendsto ((hy_cont u_R ⟨ham.le.trans huR_mem.1.1, huR_mem.1.2⟩).mono_left
      (nhdsWithin_mono u_R fun u (hu : u ∈ Set.Ioo m u_R) ↦
        ⟨ham.le.trans hu.1.le, hu.2.le.trans huR_mem.1.2⟩))
      (eventually_nhdsWithin_of_forall fun u hu ↦ (hgt_R u hu).le))
  have hgt_Ioo : ∀ u ∈ Set.Ioo u_L u_R, R < yfn u := fun u hu ↦
    (lt_trichotomy u m).elim (fun hlt ↦ hgt_L u ⟨hu.1, hlt⟩)
      fun h ↦ h.elim (fun heq ↦ heq ▸ hα_m) fun hgt ↦ hgt_R u ⟨hgt, hu.2⟩
  have hIoo_sub : Set.Ioo u_L u_R ⊆ Set.Icc a b := fun u hu ↦
    ⟨huL_mem.1.1.trans hu.1.le, hu.2.le.trans huR_mem.1.2⟩
  have hα_sub_cont : Continuous (fun u : Set.Ioo u_L u_R ↦ α u.1) :=
    (hα_cont.mono hIoo_sub).comp_continuous continuous_subtype_val fun u ↦ u.2
  have hM_Ioo : ∀ u : Set.Ioo u_L u_R, M < (α u.1).2 := fun u ↦ hMR.trans (hgt_Ioo u.1 u.2)
  let F : Fin k → Set (Set.Ioo u_L u_R) := fun i ↦ {u | (α u.1).1 = θ i ⟨(α u.1).2, hM_Ioo u⟩}
  have hF_cov : ∀ u : Set.Ioo u_L u_R, ∃ i ∈ (Finset.univ : Finset (Fin k)), u ∈ F i := fun u ↦
    let ⟨i, hi⟩ := hθ_cov (α u.1) (hα_mem u.1 (hIoo_sub u.2)) (hM_Ioo u); ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨i₀, hi₀, hm_F⟩ := hF_cov ⟨m, ⟨huL_lt_m, hm_lt_uR⟩⟩
  have : ConnectedSpace (Set.Ioo u_L u_R) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (huL_lt_m.trans hm_lt_uR))
  have hall_F : ∀ u : Set.Ioo u_L u_R, u ∈ F i₀ := finite_closed_disjoint_cover_connected
    (fun i _ ↦ isClosed_eq (continuous_fst.comp hα_sub_cont)
      ((hθ_cont i).comp ((continuous_snd.comp hα_sub_cont).subtype_mk _)))
    (fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun u hui huj ↦
      hij (hθ_inj ⟨(α u.1).2, hM_Ioo u⟩ (hui.symm.trans huj))) hF_cov hi₀ hm_F
  let ystar : ℝ := (R + yfn m) / 2
  have hR_lt_ys : R < ystar := by dsimp [ystar]; linarith
  have hys_lt_m : ystar < yfn m := by dsimp [ystar]; linarith
  obtain ⟨v₁, hv₁_Icc, hv₁_eq⟩ := intermediate_value_Icc huL_lt_m.le
    (hy_cont.mono fun u hu ↦ ⟨huL_mem.1.1.trans hu.1, hu.2.trans hmb.le⟩)
    ⟨huL_eq_R.symm ▸ hR_lt_ys.le, hys_lt_m.le⟩
  have hv₁_Ioo : v₁ ∈ Set.Ioo u_L m :=
    ⟨lt_of_le_of_ne hv₁_Icc.1 fun h ↦ by linarith [h ▸ huL_eq_R, hv₁_eq],
      lt_of_le_of_ne hv₁_Icc.2 fun h ↦ by linarith [h ▸ hv₁_eq]⟩
  obtain ⟨v₂, hv₂_Icc, hv₂_eq⟩ := intermediate_value_Icc' hm_lt_uR.le
    (hy_cont.mono fun u hu ↦ ⟨ham.le.trans hu.1, hu.2.trans huR_mem.1.2⟩)
    ⟨huR_eq_R.symm ▸ hR_lt_ys.le, hys_lt_m.le⟩
  have hv₂_Ioo : v₂ ∈ Set.Ioo m u_R :=
    ⟨lt_of_le_of_ne hv₂_Icc.1 fun h ↦ by linarith [h ▸ hv₂_eq],
      lt_of_le_of_ne hv₂_Icc.2 fun h ↦ by linarith [h ▸ huR_eq_R, hv₂_eq]⟩
  have hv₁_mem : v₁ ∈ Set.Ioo u_L u_R := ⟨hv₁_Ioo.1, hv₁_Ioo.2.trans hm_lt_uR⟩
  have hv₂_mem : v₂ ∈ Set.Ioo u_L u_R := ⟨huL_lt_m.trans hv₂_Ioo.1, hv₂_Ioo.2⟩
  have hα_eq : α v₁ = α v₂ := by
    have h2 : (α v₁).2 = (α v₂).2 := hv₁_eq.trans hv₂_eq.symm
    have h1₁ := hall_F ⟨v₁, hv₁_mem⟩; have h1₂ := hall_F ⟨v₂, hv₂_mem⟩
    exact Prod.ext (by rw [h1₁, h1₂, show (⟨(α v₁).2, hM_Ioo ⟨v₁, hv₁_mem⟩⟩ : Set.Ioi M) =
      ⟨(α v₂).2, hM_Ioo ⟨v₂, hv₂_mem⟩⟩ from Subtype.ext h2]) h2
  linarith [hα_inj (hIoo_sub hv₁_mem) (hIoo_sub hv₂_mem) hα_eq, hv₁_Ioo.2, hv₂_Ioo.1]

private lemma totalDegree_ge_one_of_equiv {H H' : MvPolynomial (Fin 2) ℝ}
    (hm : 1 ≤ H.totalDegree) (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (heq : ∀ p : ℝ × ℝ, MvPolynomial.eval ![p.1, p.2] H' =
      MvPolynomial.eval ![(e.symm p).1, (e.symm p).2] H) :
    1 ≤ H'.totalDegree := by
  by_contra h0; push Not at h0
  have ha := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : H'.totalDegree = 0)
  have hHc : H = MvPolynomial.C (H'.coeff 0) := sub_eq_zero.mp
    (mvPolynomial_eq_zero_of_open_vanishing isOpen_univ Set.univ_nonempty fun w _ ↦ by
      have h1 := heq (e (w 0, w 1)); rw [e.symm_apply_apply, ha, MvPolynomial.eval_C] at h1
      rw [show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl] at h1
      simp [RingHom.map_sub, MvPolynomial.eval_C, h1.symm])
  have : H.totalDegree = 0 := by rw [hHc]; simp
  omega

private lemma exists_bound_and_no_peak (H : MvPolynomial (Fin 2) ℝ) (hm : 1 ≤ H.totalDegree)
    (c : ℝ) :
    ∃ M : ℝ, ∀ R : ℝ, M < R → ∀ {a m b : ℝ}, a < m → m < b →
      ∀ {α : ℝ → ℝ × ℝ}, ContinuousOn α (Set.Icc a b) → Set.InjOn α (Set.Icc a b) →
      (∀ u ∈ Set.Icc a b, MvPolynomial.eval ![(α u).1, (α u).2] H = c) →
      ‖α a‖ < R → R < ‖α m‖ → ‖α b‖ < R → False := by
  have of_equiv : ∀ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (H' : MvPolynomial (Fin 2) ℝ),
      (∀ p : ℝ × ℝ, MvPolynomial.eval ![p.1, p.2] H' =
        MvPolynomial.eval ![(e.symm p).1, (e.symm p).2] H) →
      ∃ M : ℝ, ∀ R : ℝ, M < R → ∀ {a m b : ℝ}, a < m → m < b →
        ∀ {α : ℝ → ℝ × ℝ}, ContinuousOn α (Set.Icc a b) → Set.InjOn α (Set.Icc a b) →
        (∀ u ∈ Set.Icc a b, MvPolynomial.eval ![(α u).1, (α u).2] H = c) →
        (e (α a)).2 < R → R < (e (α m)).2 → (e (α b)).2 < R → False := by
    intro e H' heq
    obtain ⟨M, k, θ, hθc, hθi, hθcov⟩ :=
      exists_upper_graphs_of_nonconst H' (totalDegree_ge_one_of_equiv hm e heq) c
    exact ⟨M, fun R hMR {_ _ _} ham hmb {α} hαc hαi hαm ha hm' hb ↦
      not_injective_of_peak_in_graphs (S := {p | MvPolynomial.eval ![p.1, p.2] H' = c})
        hMR hθc hθi hθcov ham hmb (e.continuous.comp_continuousOn hαc)
        (e.injective.injOn.comp hαi (Set.mapsTo_univ _ _))
        (fun u hu ↦ by
          change MvPolynomial.eval ![(e (α u)).1, (e (α u)).2] H' = c
          rw [heq, e.symm_apply_apply]; exact hαm u hu) ha hm' hb⟩
  let e₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, -p.2), invFun := fun p ↦ (p.1, -p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
  let e₄ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.2, -p.1), invFun := fun p ↦ (-p.2, p.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := continuous_snd.prodMk continuous_fst.neg
      continuous_invFun := continuous_snd.neg.prodMk continuous_fst }
  obtain ⟨M₁, h₁⟩ := of_equiv (Homeomorph.refl _) H fun _ ↦ rfl
  obtain ⟨M₂, h₂⟩ := of_equiv e₂ (MvPolynomial.bind₁ ![MvPolynomial.X 0, -MvPolynomial.X 1] H)
    fun p ↦ by
      dsimp [e₂]; rw [eval_bind₁_real]
      exact congrArg (fun v ↦ MvPolynomial.eval v H) (funext fun i ↦ by fin_cases i <;> simp)
  obtain ⟨M₃, h₃⟩ := of_equiv (Homeomorph.prodComm ℝ ℝ)
    (MvPolynomial.bind₁ ![MvPolynomial.X 1, MvPolynomial.X 0] H) fun p ↦ by
      dsimp; rw [eval_bind₁_real]
      exact congrArg (fun v ↦ MvPolynomial.eval v H) (funext fun i ↦ by fin_cases i <;> simp)
  obtain ⟨M₄, h₄⟩ := of_equiv e₄ (MvPolynomial.bind₁ ![-MvPolynomial.X 1, MvPolynomial.X 0] H)
    fun p ↦ by
      dsimp [e₄]; rw [eval_bind₁_real]
      exact congrArg (fun v ↦ MvPolynomial.eval v H) (funext fun i ↦ by fin_cases i <;> simp)
  refine ⟨max (max M₁ M₂) (max M₃ M₄),
    fun R hMR {a m b} ham hmb {α} hαc hαi hαm ha hm' hb ↦ ?_⟩
  have ha₁ : |(α a).1| < R := (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using ha)
  have ha₂ : |(α a).2| < R := (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using ha)
  have hb₁ : |(α b).1| < R := (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hb)
  have hb₂ : |(α b).2| < R := (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hb)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hm'
  rcases hm' with h1 | h2
  · rcases lt_abs.mp h1 with h1p | h1n
    · exact h₃ R (by linarith [le_max_right (max M₁ M₂) (max M₃ M₄), le_max_left M₃ M₄])
        ham hmb hαc hαi hαm ((le_abs_self _).trans_lt ha₁) h1p ((le_abs_self _).trans_lt hb₁)
    · exact h₄ R (by linarith [le_max_right (max M₁ M₂) (max M₃ M₄), le_max_right M₃ M₄])
        ham hmb hαc hαi hαm ((neg_le_abs _).trans_lt ha₁) h1n ((neg_le_abs _).trans_lt hb₁)
  · rcases lt_abs.mp h2 with h2p | h2n
    · exact h₁ R (by linarith [le_max_left (max M₁ M₂) (max M₃ M₄), le_max_left M₁ M₂])
        ham hmb hαc hαi hαm ((le_abs_self _).trans_lt ha₂) h2p ((le_abs_self _).trans_lt hb₂)
    · exact h₂ R (by linarith [le_max_left (max M₁ M₂) (max M₃ M₄), le_max_right M₁ M₂])
        ham hmb hαc hαi hαm ((neg_le_abs _).trans_lt ha₂) h2n ((neg_le_abs _).trans_lt hb₂)

/-- If `H : MvPolynomial (Fin 2) ℝ` is a planar polynomial and `h` is a non-degenerate hyperbolic
sector of an infinite equilibrium `q ∈ poincareEquator` of `hamiltonianSphereVF H`, then both
boundary separatrices avoid `poincareEquator` and project into a common fiber `H ⁻¹' {c}`, and `c`
belongs to `Topology.fibrationBifurcationSet (fun p ↦ MvPolynomial.eval ![p.1, p.2] H)`. -/
theorem hamiltonian_nondegenerate_hyperbolic_sector_mem_bifurcationSet
    {H : MvPolynomial (Fin 2) ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q)
    (hnd : ¬ h.IsDegenerate) :
    ∃ c : ℝ,
      (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).1,
          (poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).2] H = c) ∧
      (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).1,
          (poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).2] H = c) ∧
      c ∈ Topology.fibrationBifurcationSet (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] H) := by
  classical
  obtain ⟨c, hc₁, hc₂⟩ := hamiltonian_nondegenerate_hyperbolic_sector_same_fiber h hnd
  refine ⟨c, hc₁, hc₂, ?_⟩
  rw [Topology.mem_fibrationBifurcationSet_iff]
  intro ⟨U, hUo, hcU, Φ, hcomm⟩
  let Hfn : ℝ × ℝ → ℝ := fun p ↦ MvPolynomial.eval ![p.1, p.2] H
  have hH_cont : Continuous Hfn := continuous_mvPolynomial_eval_prod H
  obtain ⟨_, _, hsign⟩ := hamiltonian_sector_constant_hemisphere_sign h hnd
  obtain ⟨M, hno_peak⟩ := exists_bound_and_no_peak H (sector_one_le_totalDegree h) c
  obtain ⟨ρ, hρ, hU_ball⟩ := Metric.isOpen_iff.mp hUo c hcU
  let η : ℝ := ρ / 2; have hη_pos : 0 < η := half_pos hρ
  have hIcc_U : Set.Icc (c - η) (c + η) ⊆ U := fun t ht ↦ hU_ball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hη_lt : η < ρ := half_lt_self hρ; constructor <;> linarith [ht.1, ht.2]
  let z_top : canonicalHyperbolicDomain :=
    ⟨(0, 1), left_edge_mem_canonicalHyperbolicDomain (Set.right_mem_Ioc.mpr zero_lt_one)⟩
  let z_bot : canonicalHyperbolicDomain :=
    ⟨(1, 0), bottom_edge_mem_canonicalHyperbolicDomain (Set.right_mem_Ioc.mpr zero_lt_one)⟩
  let p₁ : ℝ × ℝ := poincareProjInv (h z_top); let p₂ : ℝ × ℝ := poincareProjInv (h z_bot)
  have hp₁_val : Hfn p₁ = c := (hc₁ 1 (Set.right_mem_Ioc.mpr zero_lt_one)).2
  have hp₂_val : Hfn p₂ = c := (hc₂ 1 (Set.right_mem_Ioc.mpr zero_lt_one)).2
  have hp₁_U : Hfn p₁ ∈ U := hp₁_val.symm ▸ hcU; have hp₂_U : Hfn p₂ ∈ U := hp₂_val.symm ▸ hcU
  let n₁ : ℝ := ‖((Φ ⟨p₁, hp₁_U⟩).2 : Hfn ⁻¹' {c}).1‖
  let n₂ : ℝ := ‖((Φ ⟨p₂, hp₂_U⟩).2 : Hfn ⁻¹' {c}).1‖
  let R : ℝ := max M (max n₁ n₂) + 2
  have hMR : M < R := by dsimp [R]; linarith [le_max_left M (max n₁ n₂)]
  have hn₁_R : n₁ < R := by dsimp [R]; linarith [le_max_right M (max n₁ n₂), le_max_left n₁ n₂]
  have hn₂_R : n₂ < R := by dsimp [R]; linarith [le_max_right M (max n₁ n₂), le_max_right n₁ n₂]
  let K_Icc : Set U := {u : U | u.1 ∈ Set.Icc (c - η) (c + η)}
  have hK_Icc_comp : IsCompact K_Icc := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff,
      show Subtype.val '' K_Icc = Set.Icc (c - η) (c + η) from Set.ext fun t ↦
        ⟨fun ⟨_, hu, hut⟩ ↦ hut ▸ hu, fun ht ↦ ⟨⟨t, hIcc_U ht⟩, ht, rfl⟩⟩]
    exact isCompact_Icc
  let K_R : Set (Hfn ⁻¹' {c} : Set (ℝ × ℝ)) := {y | ‖y.1‖ ≤ R + 1}
  have hK_R_comp : IsCompact K_R := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff,
      show Subtype.val '' K_R = (Hfn ⁻¹' {c}) ∩ Metric.closedBall (0 : ℝ × ℝ) (R + 1) from
        Set.ext fun p ↦ by
          simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Metric.mem_closedBall, dist_zero_right, K_R, Set.mem_ofPred_eq]
          exact ⟨fun ⟨y, hy, hyp⟩ ↦ hyp ▸ ⟨y.2, hy⟩, fun ⟨hp, hle⟩ ↦ ⟨⟨p, hp⟩, hle, rfl⟩⟩]
    exact (isCompact_closedBall (0 : ℝ × ℝ) (R + 1)).inter_left
      (isClosed_singleton.preimage hH_cont)
  obtain ⟨B, hB⟩ := (((hK_Icc_comp.prod hK_R_comp).image Φ.symm.continuous).image
    continuous_subtype_val).isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hcoord : ∀ i : Fin 3, Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y i := fun i ↦
    (continuous_apply i).comp euclid3Equiv.continuous
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min t 1)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ t, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let topPath : ℝ → ℝ × ℝ := fun t ↦
    poincareProjInv (h ⟨(clamp t, 1), ⟨hclamp_mem t, Set.right_mem_Icc.mpr zero_le_one⟩⟩)
  let botPath : ℝ → ℝ × ℝ := fun t ↦
    poincareProjInv (h ⟨(1, clamp t), ⟨Set.right_mem_Icc.mpr zero_le_one, hclamp_mem t⟩⟩)
  have htopPath_0 : topPath 0 = p₁ := by
    dsimp [topPath, p₁, z_top, clamp]; congr 2; apply Subtype.ext; ext <;> simp
  have hbotPath_0 : botPath 0 = p₂ := by
    dsimp [botPath, p₂, z_bot, clamp]; congr 2; apply Subtype.ext; ext <;> simp
  have htopPath_cont : ContinuousAt topPath 0 := by
    have h0eq : (⟨(clamp 0, 1), ⟨hclamp_mem 0, Set.right_mem_Icc.mpr zero_le_one⟩⟩ :
        canonicalHyperbolicDomain) = z_top := Subtype.ext (by ext <;> simp [clamp, z_top])
    have hy2 : (h z_top) 2 ≠ 0 := fun hz ↦
      (hc₁ 1 (Set.right_mem_Ioc.mpr zero_lt_one)).1 ⟨h.mapsTo_sphere _, hz⟩
    exact (continuousOn_poincareProjInv.continuousAt
      ((isOpen_ne.preimage (hcoord 2)).mem_nhds (by rwa [h0eq]))).comp
      (h.continuous_toFun.comp ((hclamp_cont.prodMk continuous_const).subtype_mk _)).continuousAt
  have hbotPath_cont : ContinuousAt botPath 0 := by
    have h0eq : (⟨(1, clamp 0), ⟨Set.right_mem_Icc.mpr zero_le_one, hclamp_mem 0⟩⟩ :
        canonicalHyperbolicDomain) = z_bot := Subtype.ext (by ext <;> simp [clamp, z_bot])
    have hy2 : (h z_bot) 2 ≠ 0 := fun hz ↦
      (hc₂ 1 (Set.right_mem_Ioc.mpr zero_lt_one)).1 ⟨h.mapsTo_sphere _, hz⟩
    exact (continuousOn_poincareProjInv.continuousAt
      ((isOpen_ne.preimage (hcoord 2)).mem_nhds (by rwa [h0eq]))).comp
      (h.continuous_toFun.comp ((continuous_const.prodMk hclamp_cont).subtype_mk _)).continuousAt
  have htop_H : ∀ᶠ t in 𝓝 (0 : ℝ), |Hfn (topPath t) - c| < η := by
    have ht : Tendsto (fun t ↦ Hfn (topPath t)) (𝓝 0) (𝓝 c) := by
      rw [← hp₁_val, ← htopPath_0]; exact hH_cont.continuousAt.comp htopPath_cont
    exact (Metric.tendsto_nhds.mp ht η hη_pos).mono fun t ht' ↦ by rwa [Real.dist_eq] at ht'
  have hnorm_open : IsOpen {p : ℝ × ℝ | ∃ hpU : Hfn p ∈ U,
      ‖((Φ ⟨p, hpU⟩).2 : Hfn ⁻¹' {c}).1‖ < R} := by
    let W : Set (Hfn ⁻¹' U : Set (ℝ × ℝ)) := {x | ‖((Φ x).2 : Hfn ⁻¹' {c}).1‖ < R}
    have hW_open : IsOpen W := isOpen_lt
      (((continuous_subtype_val.comp continuous_snd).comp Φ.continuous).norm) continuous_const
    rw [show {p : ℝ × ℝ | ∃ hpU : Hfn p ∈ U, ‖((Φ ⟨p, hpU⟩).2 : Hfn ⁻¹' {c}).1‖ < R} =
      Subtype.val '' W from Set.ext fun p ↦ by simp [W]]
    exact (hUo.preimage hH_cont).isOpenEmbedding_subtypeVal.isOpenMap W hW_open
  have htop_norm : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ htU : Hfn (topPath t) ∈ U, ‖((Φ ⟨topPath t, htU⟩).2 : Hfn ⁻¹' {c}).1‖ < R :=
    htopPath_cont.preimage_mem_nhds (hnorm_open.mem_nhds (htopPath_0.symm ▸ ⟨hp₁_U, hn₁_R⟩))
  have hbot_norm : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ htU : Hfn (botPath t) ∈ U, ‖((Φ ⟨botPath t, htU⟩).2 : Hfn ⁻¹' {c}).1‖ < R :=
    hbotPath_cont.preimage_mem_nhds (hnorm_open.mem_nhds (hbotPath_0.symm ▸ ⟨hp₂_U, hn₂_R⟩))
  let diagPath : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    h ⟨(min (Real.sqrt t) 1, min (Real.sqrt t) 1),
      ⟨⟨le_min (Real.sqrt_nonneg t) zero_le_one, min_le_right _ _⟩,
        ⟨le_min (Real.sqrt_nonneg t) zero_le_one, min_le_right _ _⟩⟩⟩
  have hdiag_0 : diagPath 0 = q := by
    have hz : (⟨(min (Real.sqrt 0) 1, min (Real.sqrt 0) 1),
        ⟨⟨le_min (Real.sqrt_nonneg 0) zero_le_one, min_le_right _ _⟩,
          ⟨le_min (Real.sqrt_nonneg 0) zero_le_one, min_le_right _ _⟩⟩⟩ :
        canonicalHyperbolicDomain) = ⟨(0, 0), origin_mem_canonicalHyperbolicDomain⟩ :=
      Subtype.ext (by ext <;> simp)
    dsimp [diagPath]; rw [hz]; exact h.toFun_origin
  have hdiag_cont : Continuous diagPath := h.continuous_toFun.comp
    (((Real.continuous_sqrt.min continuous_const).prodMk
      (Real.continuous_sqrt.min continuous_const)).subtype_mk _)
  have hq_max_pos : 0 < max |q 0| |q 1| := by
    have hq_sq : q 0 ^ 2 + q 1 ^ 2 = 1 := by
      have hsp : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := h.q_mem_equator.1
      rw [h.q_mem_equator.2] at hsp; linarith
    by_contra hle; push Not at hle
    rw [abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _)),
      abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))] at hq_sq
    norm_num at hq_sq
  let B' : ℝ := max B 0 + 1; have hB'_pos : 0 < B' := by dsimp [B']; linarith [le_max_right B 0]
  have hdiag_big : ∀ᶠ t in 𝓝 (0 : ℝ),
      max |q 0| |q 1| / 2 < max |(diagPath t) 0| |(diagPath t) 1| ∧
      |(diagPath t) 2| < max |q 0| |q 1| / (2 * B') :=
    Filter.Eventually.and
      (((((hcoord 0).comp hdiag_cont).abs.max (((hcoord 1).comp hdiag_cont).abs)).continuousAt)
        |>.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
          change max |q 0| |q 1| / 2 < max |(diagPath 0) 0| |(diagPath 0) 1|
          rw [hdiag_0]; linarith)))
      (((hcoord 2).comp hdiag_cont).abs.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by
        change |(diagPath 0) 2| < max |q 0| |q 1| / (2 * B')
        rw [hdiag_0, h.q_mem_equator.2, abs_zero]; positivity)))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    (htop_H.and (htop_norm.and (hbot_norm.and hdiag_big)))
  let s : ℝ := min (1 / 4) (δ / 2); have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hδ_pos)
  have hs_lt_one : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs_pos, hs_lt_one.le⟩
  obtain ⟨hs_H, ⟨hs_topU, hs_topR⟩, ⟨hs_botU, hs_botR⟩, hs_diag_num, hs_diag_den⟩ := hδ_prop <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  obtain ⟨γ_hyp, I_hyp, hγ_curve, _, hγ_cov⟩ := h.interior_hyperbolas s hs_mem
  have hγ_off : ∀ t ∈ I_hyp, γ_hyp t ∉ poincareEquator := by
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := hγ_cov 1 (Set.right_mem_Icc.mpr hs_mem.2)
    have hne₀ : γ_hyp t₀ ∉ poincareEquator := by
      rw [ht₀_eq, show (⟨(1, s / 1), hyperbola_mem_canonicalHyperbolicDomain hs_mem
          (Set.right_mem_Icc.mpr hs_mem.2)⟩ : canonicalHyperbolicDomain) =
          ⟨(1, s), interior_mem_canonicalHyperbolicDomain
            (Set.right_mem_Ioc.mpr zero_lt_one) hs_mem⟩ from Subtype.ext (by ext <;> simp)]
      exact h.interior_not_mem_equator 1 (Set.right_mem_Ioc.mpr zero_lt_one) s hs_mem
    rcases isSphereIntegralCurve_poincareEquator_or_disjoint hγ_curve with hE | hN | hS
    · exact absurd (hE t₀ ht₀) hne₀
    · exact fun t ht heq ↦ (hN t ht).2.ne' heq.2
    · exact fun t ht heq ↦ (hS t ht).2.ne heq.2
  let c_s : ℝ := Hfn (topPath s)
  have hcs_Icc : c_s ∈ Set.Icc (c - η) (c + η) :=
    ⟨by linarith [(abs_lt.mp hs_H).1], by linarith [(abs_lt.mp hs_H).2]⟩
  let z_hyp : ℝ → canonicalHyperbolicDomain := fun u ↦
    ⟨(max s (min u 1), s / max s (min u 1)), hyperbola_mem_canonicalHyperbolicDomain hs_mem
      ⟨le_max_left _ _, max_le hs_mem.2 (min_le_right _ _)⟩⟩
  have hz_hyp_eq : ∀ u (hu : u ∈ Set.Icc s 1),
      z_hyp u = ⟨(u, s / u), hyperbola_mem_canonicalHyperbolicDomain hs_mem hu⟩ := fun u hu ↦
    Subtype.ext (by ext <;> simp [z_hyp, min_eq_left hu.2, max_eq_right hu.1])
  let γ_s : ℝ → ℝ × ℝ := fun u ↦ poincareProjInv (h (z_hyp u))
  have hγs_s : γ_s s = topPath s := by
    dsimp [γ_s, topPath, clamp]; congr 2; rw [hz_hyp_eq s (Set.left_mem_Icc.mpr hs_mem.2)]
    apply Subtype.ext; ext <;> simp [min_eq_left hs_mem.2, max_eq_right hs_pos.le,
      div_self hs_pos.ne']
  have hγs_1 : γ_s 1 = botPath s := by
    dsimp [γ_s, botPath, clamp]; congr 2; rw [hz_hyp_eq 1 (Set.right_mem_Icc.mpr hs_mem.2)]
    apply Subtype.ext; ext <;> simp [min_eq_left hs_mem.2, max_eq_right hs_pos.le]
  have hγs_H : ∀ u ∈ Set.Icc s 1, Hfn (γ_s u) = c_s := fun u hu ↦ by
    obtain ⟨tu, htu, htu_eq⟩ := hγ_cov u hu
    obtain ⟨ts, hts, hts_eq⟩ := hγ_cov s (Set.left_mem_Icc.mpr hs_mem.2)
    have hc := eval_const_along_hamiltonianSphere_integralCurve hγ_curve hγ_off htu hts
    change Hfn (poincareProjInv (γ_hyp tu)) = Hfn (poincareProjInv (γ_hyp ts)) at hc
    rw [htu_eq, hts_eq, ← hz_hyp_eq u hu, ← hz_hyp_eq s (Set.left_mem_Icc.mpr hs_mem.2)] at hc
    exact hc.trans (congrArg Hfn hγs_s)
  have hγs_U : ∀ u ∈ Set.Icc s 1, Hfn (γ_s u) ∈ U := fun u hu ↦ (hγs_H u hu).symm ▸ hIcc_U hcs_Icc
  have hγs_cont : ContinuousOn γ_s (Set.Icc s 1) := by
    have hu'_cont : Continuous fun u : ℝ ↦ max s (min u 1) :=
      continuous_const.max (continuous_id.min continuous_const)
    have hcomp : Continuous (h ∘ z_hyp) := h.continuous_toFun.comp
      ((hu'_cont.prodMk (continuous_const.div hu'_cont fun u ↦
        (hs_pos.trans_le (le_max_left _ _)).ne')).subtype_mk _)
    refine fun u hu ↦ (continuousOn_poincareProjInv.continuousAt
      ((isOpen_ne.preimage (hcoord 2)).mem_nhds fun h0 ↦ ?_)).comp
      hcomp.continuousAt |>.continuousWithinAt
    have hpos := hsign (z_hyp u) fun heq ↦ by
      rw [hz_hyp_eq u hu] at heq; linarith [congrArg Prod.fst heq, hu.1]
    dsimp only [Function.comp] at h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  let α : ℝ → ℝ × ℝ := fun u ↦
    if hu : Hfn (γ_s u) ∈ U then ((Φ ⟨γ_s u, hu⟩).2 : Hfn ⁻¹' {c}).1 else (0, 0)
  have hα_eq : ∀ u (hu : u ∈ Set.Icc s 1), α u = ((Φ ⟨γ_s u, hγs_U u hu⟩).2 : Hfn ⁻¹' {c}).1 :=
    fun u hu ↦ by dsimp [α]; exact dite_eq_left_of_eq_true (eq_true (hγs_U u hu))
  have hα_cont : ContinuousOn α (Set.Icc s 1) := continuousOn_iff_continuous_domRestrict.mpr <|
    ((continuous_subtype_val.comp continuous_snd).comp (Φ.continuous.comp
      ((hγs_cont.comp_continuous continuous_subtype_val fun u ↦ u.2).subtype_mk _))).congr
      fun u ↦ (hα_eq u.1 u.2).symm
  have hα_inj : Set.InjOn α (Set.Icc s 1) := fun u₁ hu₁ u₂ hu₂ hα12 ↦ by
    rw [hα_eq u₁ hu₁, hα_eq u₂ hu₂] at hα12
    have hΦ1 : (Φ ⟨γ_s u₁, hγs_U u₁ hu₁⟩).1 = (Φ ⟨γ_s u₂, hγs_U u₂ hu₂⟩).1 := by
      rw [hcomm, hcomm]; exact Subtype.ext ((hγs_H u₁ hu₁).trans (hγs_H u₂ hu₂).symm)
    have hγ_eq := congrArg Subtype.val (Φ.injective (Prod.ext hΦ1 (Subtype.ext hα12)))
    have hne : ∀ u (hu : u ∈ Set.Icc s 1), (z_hyp u).1 ≠ (0, 0) := fun u hu heq ↦ by
      rw [hz_hyp_eq u hu] at heq; linarith [congrArg Prod.fst heq, hu.1]
    have hz_eq := h.injective_toFun (poincareProjInv_inj_of_same_sign (h.mapsTo_sphere _)
      (h.mapsTo_sphere _) (hsign _ (hne u₁ hu₁)) (hsign _ (hne u₂ hu₂)) hγ_eq)
    rw [hz_hyp_eq u₁ hu₁, hz_hyp_eq u₂ hu₂] at hz_eq
    exact congrArg (fun z : canonicalHyperbolicDomain ↦ z.1.1) hz_eq
  have hα_s_norm : ‖α s‖ < R := by
    rw [hα_eq s (Set.left_mem_Icc.mpr hs_mem.2)]
    rwa [show (⟨γ_s s, hγs_U s (Set.left_mem_Icc.mpr hs_mem.2)⟩ : Hfn ⁻¹' U) =
      ⟨topPath s, hs_topU⟩ from Subtype.ext hγs_s]
  have hα_1_norm : ‖α 1‖ < R := by
    rw [hα_eq 1 (Set.right_mem_Icc.mpr hs_mem.2)]
    rwa [show (⟨γ_s 1, hγs_U 1 (Set.right_mem_Icc.mpr hs_mem.2)⟩ : Hfn ⁻¹' U) =
      ⟨botPath s, hs_botU⟩ from Subtype.ext hγs_1]
  let m : ℝ := Real.sqrt s
  have hs_lt_m : s < m := by dsimp [m]; rw [Real.lt_sqrt hs_pos.le]; nlinarith
  have hm_lt_1 : m < 1 := by dsimp [m]; rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hm_Icc : m ∈ Set.Icc s 1 := ⟨hs_lt_m.le, hm_lt_1.le⟩
  have hγs_m_norm : B < ‖γ_s m‖ := by
    rw [show γ_s m = poincareProjInv (diagPath s) by
      dsimp [γ_s, diagPath]; congr 2; rw [hz_hyp_eq m hm_Icc]
      have hsm : s / m = m := by
        dsimp [m]; rw [div_eq_iff (Real.sqrt_pos.mpr hs_pos).ne', Real.mul_self_sqrt hs_pos.le]
      apply Subtype.ext; ext <;> simp [m, hsm, min_eq_left hm_lt_1.le]]
    have hw2_pos : 0 < |(diagPath s) 2| := abs_pos.mpr fun h0 ↦ by
      have hpos := hsign ⟨(min (Real.sqrt s) 1, min (Real.sqrt s) 1),
        ⟨⟨le_min (Real.sqrt_nonneg s) zero_le_one, min_le_right _ _⟩,
          ⟨le_min (Real.sqrt_nonneg s) zero_le_one, min_le_right _ _⟩⟩⟩ fun heq ↦ by
        have h0' : min (Real.sqrt s) 1 = 0 := congrArg Prod.fst heq
        rw [min_eq_left hm_lt_1.le] at h0'; linarith [Real.sqrt_pos.mpr hs_pos]
      rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    rw [show ‖poincareProjInv (diagPath s)‖ =
        max |(diagPath s) 0| |(diagPath s) 1| / |(diagPath s) 2| by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      change max |(diagPath s) 0 / (diagPath s) 2| |(diagPath s) 1 / (diagPath s) 2| = _
      rw [abs_div, abs_div, div_eq_mul_inv, div_eq_mul_inv,
        ← max_mul_of_nonneg _ _ (inv_nonneg.mpr hw2_pos.le), ← div_eq_mul_inv]]
    have h1 : B' * |(diagPath s) 2| < max |q 0| |q 1| / 2 :=
      (mul_lt_mul_of_pos_left hs_diag_den hB'_pos).trans_eq (by field_simp [hB'_pos.ne'])
    exact (show B < B' by dsimp [B']; linarith [le_max_left B 0]).trans
      ((lt_div_iff₀ hw2_pos).mpr (by linarith))
  have hα_m_norm : R < ‖α m‖ := by
    by_contra hle; push Not at hle
    have hmem_KR : (Φ ⟨γ_s m, hγs_U m hm_Icc⟩).2 ∈ K_R := by
      change ‖((Φ ⟨γ_s m, hγs_U m hm_Icc⟩).2 : Hfn ⁻¹' {c}).1‖ ≤ R + 1
      rw [← hα_eq m hm_Icc]; linarith
    have hmem_KIcc : (Φ ⟨γ_s m, hγs_U m hm_Icc⟩).1 ∈ K_Icc := by
      change ((Φ ⟨γ_s m, hγs_U m hm_Icc⟩).1 : ℝ) ∈ Set.Icc (c - η) (c + η)
      rw [hcomm]; change Hfn (γ_s m) ∈ Set.Icc (c - η) (c + η)
      rw [hγs_H m hm_Icc]; exact hcs_Icc
    have hdist := hB ⟨⟨γ_s m, hγs_U m hm_Icc⟩, ⟨Φ ⟨γ_s m, hγs_U m hm_Icc⟩,
      ⟨hmem_KIcc, hmem_KR⟩, Φ.symm_apply_apply _⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hdist; linarith
  exact hno_peak R hMR hs_lt_m hm_lt_1 hα_cont hα_inj
    (fun u hu ↦ by rw [hα_eq u hu]; exact (Φ ⟨γ_s u, hγs_U u hu⟩).2.2)
    hα_s_norm hα_m_norm hα_1_norm

/-- Dot-notation alias of `hamiltonian_nondegenerate_hyperbolic_sector_mem_bifurcationSet`. -/
theorem PoincareHyperbolicSector.mem_fibrationBifurcationSet
    {H : MvPolynomial (Fin 2) ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q)
    (hnd : ¬ h.IsDegenerate) :
    ∃ c : ℝ,
      (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).1,
          (poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).2] H = c) ∧
      (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).1,
          (poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).2] H = c) ∧
      c ∈ Topology.fibrationBifurcationSet (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] H) :=
  hamiltonian_nondegenerate_hyperbolic_sector_mem_bifurcationSet h hnd

private noncomputable def witH : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1

private lemma witH_pderiv0 : MvPolynomial.pderiv 0 witH = MvPolynomial.X 1 ^ 2 := by
  simp [witH, MvPolynomial.pderiv_X]

private lemma witH_pderiv1 :
    MvPolynomial.pderiv 1 witH = 2 * MvPolynomial.X 0 * MvPolynomial.X 1 - 1 := by
  simp [witH, MvPolynomial.pderiv_X]; ring

private lemma witH_totalDegree : witH.totalDegree = 3 := by
  have hm : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
    rw [← pow_one (MvPolynomial.X (0 : Fin 2)), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  have ht1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ).totalDegree = 3 := by
    rw [hm, MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp
  rw [show witH = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + (-MvPolynomial.X 1) from
    sub_eq_add_neg _ _, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
    (by rw [ht1, MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]; norm_num)]
  exact ht1

private lemma witH_hdP : (-MvPolynomial.pderiv 1 witH).totalDegree ≤ 2 := by
  rw [MvPolynomial.totalDegree_neg, witH_pderiv1]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_mul _ _).trans
    ?_) (by simp))
  rw [show (2 * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
    MvPolynomial.C (2 : ℝ) * MvPolynomial.X 0 by simp [map_ofNat]]
  have hcm := MvPolynomial.totalDegree_mul (MvPolynomial.C (2 : ℝ)) (MvPolynomial.X (0 : Fin 2))
  simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add] at hcm
  simp only [MvPolynomial.totalDegree_X]; omega

private lemma witH_eq_sing : hamiltonianSphereVF witH !₂[1, 0, 0] = 0 := by
  rw [hamiltonianSphereVF_eq_zero_at_equator_iff (by rw [witH_totalDegree]; omega)
    ⟨by change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1; norm_num, by norm_num⟩,
    witH_totalDegree, show witH = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + (-MvPolynomial.X 1)
      from sub_eq_add_neg _ _, LinearMap.map_add,
    MvPolynomial.homogeneousComponent_eq_zero 3 (-MvPolynomial.X 1)
      (by rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]; norm_num),
    add_zero, MvPolynomial.homogeneousComponent_eq_self
      ((MvPolynomial.isHomogeneous_X ℝ 0).mul ((MvPolynomial.isHomogeneous_X ℝ 1).pow 2))]
  simp

private noncomputable def witSectorMap (z : canonicalHyperbolicDomain) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := (z.1.1 + z.1.2) ^ 2; let y := z.1.2 * (z.1.1 + z.1.2)
  let r := Real.sqrt (1 + s ^ 2 * (y ^ 2 + 1))
  !₂[1 / r, s * y / r, s / r]

private lemma witSectorMap_eq_northLift {z : canonicalHyperbolicDomain} (hs : 0 < z.1.1 + z.1.2) :
    witSectorMap z = poincareNorthLift (1 / (z.1.1 + z.1.2) ^ 2, z.1.2 * (z.1.1 + z.1.2)) := by
  let s := (z.1.1 + z.1.2) ^ 2; let y := z.1.2 * (z.1.1 + z.1.2)
  have hs_pos : 0 < s := sq_pos_of_pos hs
  let r := Real.sqrt (1 + s ^ 2 * (y ^ 2 + 1))
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hnorm : Real.sqrt ((1 / s) ^ 2 + y ^ 2 + 1) = r / s := by
    rw [show (1 / s) ^ 2 + y ^ 2 + 1 = (1 + s ^ 2 * (y ^ 2 + 1)) / s ^ 2 by
      field_simp [hs_pos.ne']; ring, Real.sqrt_div (by positivity), Real.sqrt_sq hs_pos.le]
  ext i; fin_cases i
  · change 1 / r = poincareNorthLift (1 / s, y) 0
    rw [poincareNorthLift_zero, hnorm]; field_simp [hs_pos.ne', hr0]
  · change s * y / r = poincareNorthLift (1 / s, y) 1
    rw [poincareNorthLift_one, hnorm]; field_simp [hs_pos.ne', hr0]
  · change s / r = poincareNorthLift (1 / s, y) 2
    rw [poincareNorthLift_two, hnorm]; field_simp [hs_pos.ne', hr0]

private lemma witSectorMap_continuous : Continuous witSectorMap := by
  have hu : Continuous fun z : canonicalHyperbolicDomain ↦ z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hv : Continuous fun z : canonicalHyperbolicDomain ↦ z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hs := (hu.add hv).pow 2; have hy := hv.mul (hu.add hv)
  have hr := ((continuous_const (y := (1 : ℝ))).add
    ((hs.pow 2).mul ((hy.pow 2).add (continuous_const (y := (1 : ℝ)))))).sqrt
  have hr_ne : ∀ z : canonicalHyperbolicDomain,
      Real.sqrt (1 + ((z.1.1 + z.1.2) ^ 2) ^ 2 * ((z.1.2 * (z.1.1 + z.1.2)) ^ 2 + 1)) ≠ 0 :=
    fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine euclid3Equiv.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.div hr hr_ne
  · exact (hs.mul hy).div hr hr_ne
  · exact hs.div hr hr_ne

private lemma witSectorMap_injective : Function.Injective witSectorMap := by
  intro w₁ w₂ heq
  let s₁ := (w₁.1.1 + w₁.1.2) ^ 2; let y₁ := w₁.1.2 * (w₁.1.1 + w₁.1.2)
  let s₂ := (w₂.1.1 + w₂.1.2) ^ 2; let y₂ := w₂.1.2 * (w₂.1.1 + w₂.1.2)
  let r₁ := Real.sqrt (1 + s₁ ^ 2 * (y₁ ^ 2 + 1)); let r₂ := Real.sqrt (1 + s₂ ^ 2 * (y₂ ^ 2 + 1))
  have hr₂ : r₂ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h0 : 1 / r₁ = 1 / r₂ := congrArg (fun v ↦ v 0) heq
  have h1 : s₁ * y₁ / r₁ = s₂ * y₂ / r₂ := congrArg (fun v ↦ v 1) heq
  have h2 : s₁ / r₁ = s₂ / r₂ := congrArg (fun v ↦ v 2) heq
  have hr : r₁ = r₂ := by simpa using congrArg (·⁻¹) h0
  rw [hr] at h1 h2
  have hs : s₁ = s₂ := by simpa [div_mul_cancel₀ _ hr₂] using congrArg (· * r₂) h2
  have hsy : s₁ * y₁ = s₂ * y₂ := by simpa [div_mul_cancel₀ _ hr₂] using congrArg (· * r₂) h1
  have hsum : w₁.1.1 + w₁.1.2 = w₂.1.1 + w₂.1.2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hs).elim id fun h ↦ by
      linarith [w₁.2.1.1, w₁.2.2.1, w₂.2.1.1, w₂.2.2.1]
  by_cases h0s : w₁.1.1 + w₁.1.2 = 0
  · exact Subtype.ext (Prod.ext (by linarith [w₁.2.1.1, w₁.2.2.1, w₂.2.1.1, w₂.2.2.1])
      (by linarith [w₁.2.1.1, w₁.2.2.1, w₂.2.1.1, w₂.2.2.1]))
  · have hy : y₁ = y₂ := mul_left_cancel₀ (pow_ne_zero 2 h0s) (by rwa [← hs] at hsy)
    dsimp [y₁, y₂] at hy; rw [← hsum] at hy
    have hv : w₁.1.2 = w₂.1.2 := mul_right_cancel₀ h0s hy
    exact Subtype.ext (Prod.ext (by linarith) hv)

/-- Explicit non-degenerate witness (`H(x, y) = x y² - y` at `q = !₂[1, 0, 0]`):
`H` admits a non-degenerate hyperbolic sector `h` at `q`, and `0 ∈ fibrationBifurcationSet H`. -/
theorem hamiltonian_nondegenerate_hyperbolic_sector_witness :
    let H : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1
    let q : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    ∃ h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q,
      ¬ h.IsDegenerate ∧
      (0 : ℝ) ∈ Topology.fibrationBifurcationSet
        (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] H) := by
  classical
  change ∃ h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 witH) (MvPolynomial.pderiv 0 witH)
      (hamiltonianSphereDeg witH) !₂[1, 0, 0], ¬ h.IsDegenerate ∧
    (0 : ℝ) ∈ Topology.fibrationBifurcationSet
      (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] witH)
  have hdeg : hamiltonianSphereDeg witH = 2 := by
    change witH.totalDegree - 1 = 2; rw [witH_totalDegree]
  have hdQ : (MvPolynomial.pderiv 0 witH).totalDegree ≤ 2 := by
    rw [witH_pderiv0, MvPolynomial.totalDegree_X_pow]
  have hcurve : ∀ s : ℝ, ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
      IsSphereIntegralCurve (-MvPolynomial.pderiv 1 witH) (MvPolynomial.pderiv 0 witH)
        (hamiltonianSphereDeg witH) γ I ∧
      (∀ t ∈ I, poincareSphereVF (-MvPolynomial.pderiv 1 witH) (MvPolynomial.pderiv 0 witH)
        (hamiltonianSphereDeg witH) (γ t) ≠ 0) ∧
      ∀ r ∈ Set.Iio (0 : ℝ), poincareNorthLift (-r - s * r ^ 2, -1 / r) ∈ γ '' I := fun s ↦ by
    rw [hdeg]
    exact exists_isSphereIntegralCurve_poincareNorthLift_of_ode_on (by norm_num) witH_hdP hdQ
      isOpen_Iio (convex_Iio 0) (show (-1 : ℝ) ∈ Set.Iio 0 by norm_num) zero_lt_one
      (fun r hr ↦ by
        rw [one_mul, map_neg, witH_pderiv1,
          show MvPolynomial.eval ![-r - s * r ^ 2, -1 / r]
            (2 * MvPolynomial.X 0 * MvPolynomial.X 1 - 1) = 1 + 2 * s * r by
            simp; field_simp [hr.ne]; ring]
        exact ((hasDerivAt_id r).neg.sub ((hasDerivAt_pow 2 r).const_mul s)).congr_deriv (by ring))
      (fun r hr ↦ by
        rw [one_mul, witH_pderiv0,
          show MvPolynomial.eval ![-r - s * r ^ 2, -1 / r] (MvPolynomial.X 1 ^ 2) = 1 / r ^ 2 by
            simp; ring]
        have hd : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (-(-(r ^ 2)⁻¹)) r := (hasDerivAt_inv hr.ne).neg
        convert hd using 1 <;> [ext t; ring]; ring)
      (fun r hr ↦ Or.inr <| by
        rw [witH_pderiv0,
          show MvPolynomial.eval ![-r - s * r ^ 2, -1 / r] (MvPolynomial.X 1 ^ 2) = 1 / r ^ 2 by
            simp; ring]
        exact one_div_ne_zero (pow_ne_zero 2 hr.ne))
  let h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 witH) (MvPolynomial.pderiv 0 witH)
      (hamiltonianSphereDeg witH) !₂[1, 0, 0] :=
    { toFun := witSectorMap, continuous_toFun := witSectorMap_continuous
      injective_toFun := witSectorMap_injective
      mapsTo_sphere := fun z ↦ by
        let s := (z.1.1 + z.1.2) ^ 2; let y := z.1.2 * (z.1.1 + z.1.2)
        let r := Real.sqrt (1 + s ^ 2 * (y ^ 2 + 1))
        change (1 / r) ^ 2 + (s * y / r) ^ 2 + (s / r) ^ 2 = 1
        have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hr2 : r ^ 2 = 1 + s ^ 2 * (y ^ 2 + 1) := Real.sq_sqrt (by positivity)
        field_simp [hr0]; linarith
      toFun_origin := by ext i; fin_cases i <;> simp [witSectorMap]
      q_mem_equator := ⟨by change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1; norm_num, by norm_num⟩
      q_singular := by simpa [hamiltonianSphereVF_def] using witH_eq_sing
      interior_not_mem_equator := fun u hu v hv hmem ↦ by
        rw [witSectorMap_eq_northLift (by dsimp only; linarith [hu.1, hv.1])] at hmem
        exact (poincareNorthLift_mem _).2.ne' hmem.2
      left_separatrix := by
        obtain ⟨γ, I, hγ, hns, hcov⟩ := hcurve 0
        refine ⟨γ, I, hγ, hns, fun v hv ↦ ?_⟩
        rw [witSectorMap_eq_northLift (by dsimp only; linarith [hv.1])]
        convert hcov (-1 / v ^ 2) (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hv.1)) using 2
        ext <;> [ring; (field_simp [hv.1.ne']; ring)]
      bottom_separatrix := by
        rw [hdeg]
        obtain ⟨γ, I, hγ, hns, hcov⟩ := exists_isSphereIntegralCurve_poincareNorthLift_of_ode_on
          (P := -MvPolynomial.pderiv 1 witH) (Q := MvPolynomial.pderiv 0 witH) (d := 2)
          (by norm_num) witH_hdP hdQ isOpen_Ioi (convex_Ioi 0)
            (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
          zero_lt_one (x := fun r ↦ r) (y := fun _ ↦ 0)
          (fun r _ ↦ by
            rw [one_mul, map_neg, witH_pderiv1,
              show MvPolynomial.eval ![r, (0 : ℝ)] (2 * MvPolynomial.X 0 * MvPolynomial.X 1 - 1) =
                -1 by simp, neg_neg]
            exact hasDerivAt_id r)
          (fun r _ ↦ by
            rw [one_mul, witH_pderiv0,
              show MvPolynomial.eval ![r, (0 : ℝ)] (MvPolynomial.X 1 ^ 2) = 0 by simp]
            exact hasDerivAt_const r 0)
          (fun r _ ↦ Or.inl <| by
            rw [map_neg, witH_pderiv1,
              show MvPolynomial.eval ![r, (0 : ℝ)] (2 * MvPolynomial.X 0 * MvPolynomial.X 1 - 1) =
                -1 by simp]
            norm_num)
        refine ⟨γ, I, hγ, hns, fun u hu ↦ ?_⟩
        rw [witSectorMap_eq_northLift (by dsimp only; linarith [hu.1])]
        simpa using hcov (1 / u ^ 2) (one_div_pos.mpr (sq_pos_of_pos hu.1))
      interior_hyperbolas := fun s hs ↦ by
        obtain ⟨γ, I, hγ, hns, hcov⟩ := hcurve s
        refine ⟨γ, I, hγ, hns, fun u hu ↦ ?_⟩
        have hu_pos : 0 < u := hs.1.trans_le hu.1
        have hsum_pos : 0 < u + s / u := add_pos hu_pos (div_pos hs.1 hu_pos)
        rw [witSectorMap_eq_northLift hsum_pos]
        convert hcov (-1 / (s / u * (u + s / u)))
          (div_neg_of_neg_of_pos (by norm_num) (mul_pos (div_pos hs.1 hu_pos) hsum_pos)) using 2
        ext <;> [ (field_simp [hs.1.ne', hu_pos.ne', hsum_pos.ne']; ring);
          field_simp [hs.1.ne', hu_pos.ne', hsum_pos.ne'] ] }
  have hnd : ¬ h.IsDegenerate := fun hd ↦ by
    have hmem := hd.2 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    change witSectorMap ⟨(1, 0), _⟩ ∈ poincareEquator at hmem
    rw [witSectorMap_eq_northLift (by norm_num)] at hmem
    exact (poincareNorthLift_mem _).2.ne' hmem.2
  refine ⟨h, hnd, ?_⟩
  obtain ⟨c, _, hc₂, hcb⟩ := hamiltonian_nondegenerate_hyperbolic_sector_mem_bifurcationSet h hnd
  have hc0 : c = 0 := by
    have h1 := (hc₂ 1 (Set.right_mem_Ioc.mpr zero_lt_one)).2
    have hval : h ⟨(1, 0), bottom_edge_mem_canonicalHyperbolicDomain
        (Set.right_mem_Ioc.mpr zero_lt_one)⟩ = poincareNorthLift (1, 0) := by
      change witSectorMap ⟨(1, 0), _⟩ = _
      rw [witSectorMap_eq_northLift (by norm_num)]; norm_num
    rw [hval, poincareProjInv_poincareNorthLift] at h1
    simpa [witH] using h1.symm
  exact hc0 ▸ hcb

private noncomputable def degWitMap (z : canonicalHyperbolicDomain) : EuclideanSpace ℝ (Fin 3) :=
  let u := z.1.1; let v := z.1.2; let s := u * v; let b := v - u
  let c := s * (Real.sqrt (s ^ 2 + 4 * b ^ 2) + s) / 2
  let r := Real.sqrt (1 + b ^ 2 + c ^ 2)
  !₂[-1 / r, b / r, c / r]

private lemma degWitMap_continuous : Continuous degWitMap := by
  have hu : Continuous fun z : canonicalHyperbolicDomain ↦ z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hv : Continuous fun z : canonicalHyperbolicDomain ↦ z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hs := hu.mul hv; have hb := hv.sub hu
  have hc := (hs.mul (((hs.pow 2).add
    ((continuous_const (y := (4 : ℝ))).mul (hb.pow 2))).sqrt.add hs)).div_const 2
  have hr := (((continuous_const (y := (1 : ℝ))).add (hb.pow 2)).add (hc.pow 2)).sqrt
  have hr_ne : ∀ z : canonicalHyperbolicDomain,
      Real.sqrt (1 + (z.1.2 - z.1.1) ^ 2 + (z.1.1 * z.1.2 *
        (Real.sqrt ((z.1.1 * z.1.2) ^ 2 + 4 * (z.1.2 - z.1.1) ^ 2) + z.1.1 * z.1.2) / 2) ^ 2) ≠
        0 := fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine euclid3Equiv.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.div hr hr_ne
  · exact hb.div hr hr_ne
  · exact hc.div hr hr_ne

private lemma degWitMap_injective : Function.Injective degWitMap := by
  intro w₁ w₂ heq
  let u₁ := w₁.1.1; let v₁ := w₁.1.2; let s₁ := u₁ * v₁; let b₁ := v₁ - u₁
  let u₂ := w₂.1.1; let v₂ := w₂.1.2; let s₂ := u₂ * v₂; let b₂ := v₂ - u₂
  let c₁ := s₁ * (Real.sqrt (s₁ ^ 2 + 4 * b₁ ^ 2) + s₁) / 2
  let c₂ := s₂ * (Real.sqrt (s₂ ^ 2 + 4 * b₂ ^ 2) + s₂) / 2
  let r₁ := Real.sqrt (1 + b₁ ^ 2 + c₁ ^ 2); let r₂ := Real.sqrt (1 + b₂ ^ 2 + c₂ ^ 2)
  have hr₂ : r₂ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h0 : (-1 : ℝ) / r₁ = (-1 : ℝ) / r₂ := congrArg (fun v ↦ v 0) heq
  have h1 : b₁ / r₁ = b₂ / r₂ := congrArg (fun v ↦ v 1) heq
  have h2 : c₁ / r₁ = c₂ / r₂ := congrArg (fun v ↦ v 2) heq
  have hr_eq : r₁ = r₂ := by simpa using congrArg (fun t ↦ -(t⁻¹)) h0
  rw [hr_eq] at h1 h2
  have hb_eq : b₁ = b₂ := by simpa [div_mul_cancel₀ _ hr₂] using congrArg (· * r₂) h1
  have hc_eq : c₁ = c₂ := by simpa [div_mul_cancel₀ _ hr₂] using congrArg (· * r₂) h2
  have hs_eq : s₁ = s₂ := by
    let f : ℝ → ℝ := fun s ↦ s * (Real.sqrt (s ^ 2 + 4 * b₁ ^ 2) + s) / 2
    have hmono : StrictMonoOn f (Set.Ici 0) := fun x hx y hy hxy ↦ by
      have hsq : Real.sqrt (x ^ 2 + 4 * b₁ ^ 2) ≤ Real.sqrt (y ^ 2 + 4 * b₁ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hx.out, hy.out])
      have hp1 : 0 ≤ Real.sqrt (x ^ 2 + 4 * b₁ ^ 2) + x := by positivity [hx.out]
      have hp2 : 0 < Real.sqrt (y ^ 2 + 4 * b₁ ^ 2) + y := by
        linarith [Real.sqrt_nonneg (y ^ 2 + 4 * b₁ ^ 2), lt_of_le_of_lt hx.out hxy]
      dsimp [f]; nlinarith [hx.out, hy.out]
    exact hmono.injOn (mul_nonneg w₁.2.1.1 w₁.2.2.1) (mul_nonneg w₂.2.1.1 w₂.2.2.1)
      (by simpa [f, c₁, c₂, hb_eq] using hc_eq)
  have hadd_sq : (u₁ + v₁) ^ 2 = (u₂ + v₂) ^ 2 := by
    calc (u₁ + v₁) ^ 2 = b₁ ^ 2 + 4 * s₁ := by dsimp [b₁, s₁]; ring
      _ = b₂ ^ 2 + 4 * s₂ := by rw [hb_eq, hs_eq]
      _ = (u₂ + v₂) ^ 2 := by dsimp [b₂, s₂]; ring
  have hadd : u₁ + v₁ = u₂ + v₂ :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hadd_sq).elim id fun h ↦ by
      linarith [w₁.2.1.1, w₁.2.2.1, w₂.2.1.1, w₂.2.2.1]
  have hb_eq' : v₁ - u₁ = v₂ - u₂ := hb_eq
  exact Subtype.ext (Prod.ext (by linarith) (by linarith))

/-- Explicit degenerate necessity witness (`H(x, y) = x - y²` at `q = !₂[-1, 0, 0]`):
`H` admits a degenerate hyperbolic sector `h` at `q` (`h.IsDegenerate`), while
`Topology.fibrationBifurcationSet (fun p ↦ MvPolynomial.eval ![p.1, p.2] H) = ∅`. -/
theorem hamiltonian_degenerate_hyperbolic_sector_no_bifurcation_witness :
    let H : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2
    let q : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]
    (∃ h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q, h.IsDegenerate) ∧
    Topology.fibrationBifurcationSet (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] H) = ∅ := by
  classical
  let H : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2
  let q : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]
  have hX0 : MvPolynomial.pderiv 0 H = 1 := by simp [H, MvPolynomial.pderiv_X]
  have hX1 : MvPolynomial.pderiv 1 H = -(2 * MvPolynomial.X 1) := by simp [H, MvPolynomial.pderiv_X]
  have hHdeg : H.totalDegree = 2 := by
    have ht1 : (-MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
      rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X_pow]
    rw [show H = (-MvPolynomial.X 1 ^ 2) + MvPolynomial.X 0 by simp [H]; ring,
      MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact ht1
    · rw [ht1, MvPolynomial.totalDegree_X]; norm_num
  have hdeg : hamiltonianSphereDeg H = 1 := by change H.totalDegree - 1 = 1; rw [hHdeg]
  have hd2X1 : (2 * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [show (2 * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      (2 : ℝ) • MvPolynomial.X 1 by rw [MvPolynomial.smul_eq_C_mul]; simp [map_ofNat]]
    exact (MvPolynomial.totalDegree_smul_le (2 : ℝ) (MvPolynomial.X 1)).trans (by simp)
  have hdP : (-MvPolynomial.pderiv 1 H).totalDegree ≤ 1 := by
    rwa [MvPolynomial.totalDegree_neg, hX1, MvPolynomial.totalDegree_neg]
  have hdQ : (MvPolynomial.pderiv 0 H).totalDegree ≤ 1 := by rw [hX0]; simp
  have hq_eq : q ∈ poincareEquator :=
    ⟨by change q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1; norm_num [q], by norm_num [q]⟩
  have hP_homog : ∀ y : EuclideanSpace ℝ (Fin 3),
      homogS2 1 (-MvPolynomial.pderiv 1 H) y = 2 * y 1 := fun y ↦ by
    rw [hX1, neg_neg]
    by_cases hy2 : y 2 = 0
    · rw [eval_homogS2_at_equator 1 (2 * MvPolynomial.X 1) hy2,
        MvPolynomial.homogeneousComponent_eq_self (by
          rw [show (2 * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
            MvPolynomial.C (2 : ℝ) * MvPolynomial.X 1 by simp [map_ofNat]]
          exact (MvPolynomial.isHomogeneous_X ℝ 1).C_mul 2)]
      simp
    · rw [eval_homogS2_of_totalDegree_le hd2X1 hy2]; simp; field_simp [hy2]
  have hQ_homog : ∀ y : EuclideanSpace ℝ (Fin 3),
      homogS2 1 (MvPolynomial.pderiv 0 H) y = y 2 := fun y ↦ by
    rw [hX0]
    by_cases hy2 : y 2 = 0
    · rw [eval_homogS2_at_equator 1 1 hy2, MvPolynomial.homogeneousComponent_eq_zero 1 1 (by simp),
        map_zero, hy2]
    · rw [eval_homogS2_of_totalDegree_le (by simp) hy2]; simp
  have hvf_eq : ∀ y : EuclideanSpace ℝ (Fin 3), y ∈ poincareEquator →
      poincareSphereVF (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H) 1 y =
        !₂[2 * y 1 ^ 3, -2 * y 0 * y 1 ^ 2, 0] := fun y hy ↦ by
    have hy01 : y 0 ^ 2 + y 1 ^ 2 = 1 := by
      have hs : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := hy.1; rw [hy.2] at hs; simpa using hs
    ext i; fin_cases i
    · change poincareSphereVF _ _ 1 y 0 = 2 * y 1 ^ 3
      rw [poincareSphereVF_zero, hP_homog, hQ_homog, hy.2]; linear_combination -2 * y 1 * hy01
    · change poincareSphereVF _ _ 1 y 1 = -2 * y 0 * y 1 ^ 2
      rw [poincareSphereVF_one, hP_homog, hQ_homog, hy.2]; ring
    · change poincareSphereVF _ _ 1 y 2 = 0
      rw [poincareSphereVF_two, hP_homog, hQ_homog, hy.2]; ring
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + 4 * t ^ 2)
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
  have hr_sq : ∀ t : ℝ, r t ^ 2 = 1 + 4 * t ^ 2 := fun t ↦ Real.sq_sqrt (by positivity)
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (4 * t / r t) t := fun t ↦ by
    have hd : HasDerivAt (fun s ↦ 1 + 4 * s ^ 2) (8 * t) t :=
      (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by ring)
    refine (hd.sqrt (by positivity : 1 + 4 * t ^ 2 ≠ 0)).congr_deriv ?_; rw [div_eq_mul_inv]; ring
  have heq_curve : ∀ (σ : ℝ) (_ : σ ^ 2 = 1) (I : Set ℝ) (_ : IsOpen I) (_ : Convex ℝ I),
      let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[σ * (2 * t) / r t, σ / r t, 0]
      IsSphereIntegralCurve (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H) 1 γ I ∧
      ∀ t ∈ I, poincareSphereVF (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H) 1 (γ t) ≠ 0 :=
    fun σ hσ I hIo hIc ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ !₂[σ * (2 * t) / r t, σ / r t, 0]
    have hγ_eq : ∀ t : ℝ, γ t ∈ poincareEquator := fun t ↦ ⟨by
      change (σ * (2 * t) / r t) ^ 2 + (σ / r t) ^ 2 + 0 ^ 2 = 1
      field_simp [(hr_pos t).ne']; rw [hr_sq t]; linear_combination (1 + 4 * t ^ 2) * hσ, rfl⟩
    refine ⟨isSphereIntegralCurve_of_coords hIo hIc (fun t _ ↦ (hγ_eq t).1) fun t _ i ↦ ?_,
      fun t _ hz ↦ ?_⟩
    · rw [hvf_eq _ (hγ_eq t)]; have hr0 := (hr_pos t).ne'; have hsq := hr_sq t
      fin_cases i
      · refine ((((hasDerivAt_id t).const_mul 2).const_mul σ).div (hr_deriv t) hr0).congr_deriv ?_
        change (σ * (2 * 1) * r t - σ * (2 * t) * (4 * t / r t)) / r t ^ 2 = 2 * (σ / r t) ^ 3
        field_simp [hr0]; rw [hsq, show σ ^ 3 = σ * σ ^ 2 by ring, hσ]; ring
      · refine ((hasDerivAt_const t σ).div (hr_deriv t) hr0).congr_deriv ?_
        change (0 * r t - σ * (4 * t / r t)) / r t ^ 2 = -2 * (σ * (2 * t) / r t) * (σ / r t) ^ 2
        field_simp [hr0]; rw [show σ ^ 3 = σ * σ ^ 2 by ring, hσ]; ring
      · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
    · rw [hvf_eq _ (hγ_eq t)] at hz
      have h0 : 2 * (σ / r t) ^ 3 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
      have hσ0 : σ ≠ 0 := fun h ↦ by rw [h] at hσ; norm_num at hσ
      exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (div_ne_zero hσ0 (hr_pos t).ne')) h0
  have hrt_eval : ∀ w : ℝ, 0 < w → ∀ σ : ℝ, σ ^ 2 = 1 →
      r (σ / (2 * w)) = Real.sqrt (1 + w ^ 2) / w := fun w hw σ hσ ↦ by
    dsimp [r]
    rw [show 1 + 4 * (σ / (2 * w)) ^ 2 = (1 + w ^ 2) / w ^ 2 by field_simp [hw.ne']; rw [hσ]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hw.le]
  let h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q :=
    { toFun := degWitMap, continuous_toFun := degWitMap_continuous
      injective_toFun := degWitMap_injective
      mapsTo_sphere := fun z ↦ by
        let b := z.1.2 - z.1.1; let s := z.1.1 * z.1.2
        let c := s * (Real.sqrt (s ^ 2 + 4 * b ^ 2) + s) / 2
        let r' := Real.sqrt (1 + b ^ 2 + c ^ 2)
        change (-1 / r') ^ 2 + (b / r') ^ 2 + (c / r') ^ 2 = 1
        have hr0 : r' ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hr2 : r' ^ 2 = 1 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hr0]; linarith
      toFun_origin := by ext i; fin_cases i <;> simp [degWitMap, q]
      q_mem_equator := hq_eq
      q_singular := by rw [hdeg, hvf_eq q hq_eq]; ext i; fin_cases i <;> simp [q]
      interior_not_mem_equator := fun u hu v hv ⟨_, h2⟩ ↦ by
        let s := u * v; let b := v - u; let c := s * (Real.sqrt (s ^ 2 + 4 * b ^ 2) + s) / 2
        change c / Real.sqrt (1 + b ^ 2 + c ^ 2) = 0 at h2
        have hc0 := (div_eq_zero_iff.mp h2).resolve_right (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs_pos : 0 < s := mul_pos hu.1 hv.1
        have : 0 < Real.sqrt (s ^ 2 + 4 * b ^ 2) + s := by positivity [hs_pos]
        have : 0 < c := by positivity [hs_pos]
        linarith
      left_separatrix := by
        rw [hdeg]
        obtain ⟨hγ, hns⟩ := heq_curve 1 (by norm_num) (Set.Iio 0) isOpen_Iio (convex_Iio 0)
        refine ⟨_, Set.Iio 0, hγ, hns, fun v hv ↦
          ⟨-1 / (2 * v), div_neg_of_neg_of_pos (by norm_num) (by linarith [hv.1]), ?_⟩⟩
        have hrt := hrt_eval v hv.1 (-1) (by norm_num)
        ext i; fin_cases i
        · change 1 * (2 * (-1 / (2 * v))) / r (-1 / (2 * v)) = (degWitMap ⟨(0, v), _⟩) 0
          rw [hrt]; dsimp [degWitMap]
          simp only [mul_zero, zero_mul, sub_zero, sq, add_zero, zero_div]; field_simp [hv.1.ne']
        · change 1 / r (-1 / (2 * v)) = (degWitMap ⟨(0, v), _⟩) 1
          rw [hrt]; dsimp [degWitMap]
          simp only [mul_zero, zero_mul, sub_zero, sq, add_zero, zero_div]; field_simp [hv.1.ne']
        · simp [degWitMap]
      bottom_separatrix := by
        rw [hdeg]
        obtain ⟨hγ, hns⟩ := heq_curve (-1) (by norm_num) (Set.Ioi 0) isOpen_Ioi (convex_Ioi 0)
        refine ⟨_, Set.Ioi 0, hγ, hns, fun u hu ↦
          ⟨1 / (2 * u), one_div_pos.mpr (by linarith [hu.1]), ?_⟩⟩
        have hrt := hrt_eval u hu.1 1 (by norm_num)
        ext i; fin_cases i
        · change -1 * (2 * (1 / (2 * u))) / r (1 / (2 * u)) = (degWitMap ⟨(u, 0), _⟩) 0
          rw [hrt]; dsimp [degWitMap]
          simp only [mul_zero, zero_mul, zero_sub, sq, add_zero, zero_div]; field_simp [hu.1.ne']
        · change -1 / r (1 / (2 * u)) = (degWitMap ⟨(u, 0), _⟩) 1
          rw [hrt]; dsimp [degWitMap]
          simp only [mul_zero, zero_mul, zero_sub, sq, add_zero, zero_div]; field_simp [hu.1.ne']
        · simp [degWitMap]
      interior_hyperbolas := fun s hs ↦ by
        rw [hdeg]
        obtain ⟨γ, I, hγ, hns, hcov⟩ := exists_isSphereIntegralCurve_poincareNorthLift_of_ode_on
          (P := -MvPolynomial.pderiv 1 H) (Q := MvPolynomial.pderiv 0 H) (d := 1)
          le_rfl hdP hdQ isOpen_univ convex_univ (Set.mem_univ (0 : ℝ)) zero_lt_one
          (x := fun r ↦ r ^ 2 - 1 / s ^ 2) (y := fun r ↦ r)
          (fun r _ ↦ by
            rw [one_mul, map_neg, hX1,
              show MvPolynomial.eval ![r ^ 2 - 1 / s ^ 2, r] (-(2 * MvPolynomial.X 1)) = -(2 * r)
                by simp, neg_neg]
            exact ((hasDerivAt_pow 2 r).sub (hasDerivAt_const r (1 / s ^ 2))).congr_deriv (by ring))
          (fun r _ ↦ by rw [one_mul, hX0]; simp only [map_one]; exact hasDerivAt_id r)
          (fun r _ ↦ Or.inr (by rw [hX0]; simp))
        refine ⟨γ, I, hγ, hns, fun u hu ↦ ?_⟩
        have hu_pos : 0 < u := hs.1.trans_le hu.1
        let b := s / u - u; let c := s * (Real.sqrt (s ^ 2 + 4 * b ^ 2) + s) / 2
        have hc_pos : 0 < c := by
          have : 0 < Real.sqrt (s ^ 2 + 4 * b ^ 2) + s := by positivity [hs.1]
          positivity [hs.1]
        have hpar : -1 / c = (b / c) ^ 2 - 1 / s ^ 2 := by
          have hs0 := hs.1.ne'; have hc0 := hc_pos.ne'
          have hsq : (2 * c / s - s) ^ 2 = s ^ 2 + 4 * b ^ 2 := by
            rw [show 2 * c / s - s = Real.sqrt (s ^ 2 + 4 * b ^ 2) by
              dsimp [c]; field_simp [hs0]; ring, Real.sq_sqrt (by positivity)]
          have hc_sq : c ^ 2 / s ^ 2 - c - b ^ 2 = 0 := by
            have : 4 * (c ^ 2 / s ^ 2 - c - b ^ 2) = (2 * c / s - s) ^ 2 - (s ^ 2 + 4 * b ^ 2) :=
              by field_simp [hs0]; ring
            linarith
          rw [← sub_eq_zero, show -1 / c - ((b / c) ^ 2 - 1 / s ^ 2) =
            (c ^ 2 / s ^ 2 - c - b ^ 2) / c ^ 2 by field_simp [hs0, hc0]; ring, hc_sq, zero_div]
        rw [show degWitMap ⟨(u, s / u), hyperbola_mem_canonicalHyperbolicDomain hs hu⟩ =
            poincareNorthLift (-1 / c, b / c) by
          let r' := Real.sqrt (1 + b ^ 2 + c ^ 2)
          have hr0 : r' ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hnorm : Real.sqrt ((-1 / c) ^ 2 + (b / c) ^ 2 + 1) = r' / c := by
            rw [show (-1 / c) ^ 2 + (b / c) ^ 2 + 1 = (1 + b ^ 2 + c ^ 2) / c ^ 2 by
              field_simp [hc_pos.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hc_pos.le]
          have hc_map : (u * (s / u) * (Real.sqrt ((u * (s / u)) ^ 2 + 4 * (s / u - u) ^ 2) +
              u * (s / u)) / 2) = c := by simp [mul_div_cancel₀ _ hu_pos.ne', c, b]
          ext i; fin_cases i
          · change degWitMap _ 0 = poincareNorthLift (-1 / c, b / c) 0
            rw [poincareNorthLift_zero, hnorm]; dsimp [degWitMap]; rw [hc_map]
            change -1 / r' = (-1 / c) / (r' / c); field_simp [hc_pos.ne', hr0]
          · change degWitMap _ 1 = poincareNorthLift (-1 / c, b / c) 1
            rw [poincareNorthLift_one, hnorm]; dsimp [degWitMap]; rw [hc_map]
            change b / r' = (b / c) / (r' / c); field_simp [hc_pos.ne', hr0]
          · change degWitMap _ 2 = poincareNorthLift (-1 / c, b / c) 2
            rw [poincareNorthLift_two, hnorm]; dsimp [degWitMap]; rw [hc_map]
            change c / r' = 1 / (r' / c); field_simp [hc_pos.ne', hr0]]
        convert hcov (b / c) (Set.mem_univ _) using 2; exact Prod.ext hpar rfl }
  refine ⟨⟨h,
    fun v _ ↦ ⟨h.mapsTo_sphere _, (by change degWitMap ⟨(0, v), _⟩ 2 = 0; simp [degWitMap])⟩,
    fun u _ ↦ ⟨h.mapsTo_sphere _, (by change degWitMap ⟨(u, 0), _⟩ 2 = 0; simp [degWitMap])⟩⟩, ?_⟩
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1 - p.2 ^ 2, p.2), invFun := fun p ↦ (p.1 + p.2 ^ 2, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := (continuous_fst.sub (continuous_snd.pow 2)).prodMk continuous_snd
      continuous_invFun := (continuous_fst.add (continuous_snd.pow 2)).prodMk continuous_snd }
  ext c; simp only [Topology.mem_fibrationBifurcationSet_iff, Set.mem_empty_iff_false, iff_false,
    not_not]
  rw [show (fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] H) = (Prod.fst : ℝ × ℝ → ℝ) ∘ e by
    ext ⟨_, _⟩; simp [H, e], Topology.isFiberLocallyTrivialAt_comp_homeomorph]
  have hnot : c ∉ Topology.fibrationBifurcationSet (Prod.fst : ℝ × ℝ → ℝ) := by
    rw [Topology.fibrationBifurcationSet_fst]; exact Set.notMem_empty c
  rwa [Topology.mem_fibrationBifurcationSet_iff, not_not] at hnot

end HyperbolicSectorBifurcationProof

end Dynamics
