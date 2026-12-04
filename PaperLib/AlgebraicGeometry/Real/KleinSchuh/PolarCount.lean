/-
Copyright (c) 2026 PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.OneFormTools
public import PaperLib.AlgebraicGeometry.Real.KleinSchuh.PolarDisc
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Polar 1-Form and Its Total Index Count

This module constructs the polar continuous 1-form `s₁` on `C.Normalization` associated to a
`GenericPolarFrame C` and evaluates its local indices at every point:

* In transformed homogeneous coordinates `w = P.MC⁻¹ · γ`, the local representative is
  `polarVal w w' = (conj (w 2)) ^ 2 * (w 2 * w' 0 - w 0 * w' 2) / (‖w 0‖^2 + ‖w 2‖^2)^2`.
* At each of the `C.d` simple points on `L_∞` (`w 2 = 0`): `localIndex = -2` (total `-2 d`).
* At every node branch `center i`: `localIndex = 0`.
* At every smooth affine point `(x₀, y₀, 1)`: `localIndex = polarBranchOrder C P x₀ y₀`.

Combining with `discPoly_rootMultiplicity_eq` (`PolarDisc`) and `discPoly_natDegree`
(`PolarFrame`) proves `NodalPlaneCurve.exists_polarOneForm`:
$$\sum_{y \in Z(s_1)} \mathrm{ind}_y(s_1) = d(d - 1) - 2 N(F) - 2 d.$$
-/

public section

noncomputable section

open Complex Filter Metric MvPolynomial Set Topology
open scoped ContDiff Manifold ComplexConjugate LinearAlgebra.Projectivization Polynomial

namespace PaperLib.AlgebraicGeometry.Real.KleinSchuh

/-! ### The polar 1-form `polarVal` and its scale invariance -/

/-- Projective local representative of the polar 1-form `dx / (|x|^2 + 1)^2` in homogeneous
coordinates `w = (w₀, w₁, w₂)` with derivative `w'`. -/
def polarVal (w w' : Fin 3 → ℂ) : ℂ :=
  (conj (w 2)) ^ 2 * (w 2 * w' 0 - w 0 * w' 2) /
    (((‖w 0‖ ^ 2 + ‖w 2‖ ^ 2) ^ 2 : ℝ) : ℂ)

private def polarLift {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    (γ : ℂ → Fin 3 → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  P.MC⁻¹.1.mulVec (γ z)

private theorem polarVal_smul_right (a : ℂ) (w w' : Fin 3 → ℂ) :
    polarVal w (a • w') = a * polarVal w w' := by
  simp only [polarVal, Pi.smul_apply, smul_eq_mul]
  ring

private theorem polarVal_scale_invariant {c : ℂ} (hc : c ≠ 0) (c' : ℂ)
    (w w' : Fin 3 → ℂ) :
    polarVal (c • w) (c' • w + c • w') = polarVal w w' := by
  simp only [polarVal, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, norm_mul]
  have hnorm_pos : (‖c‖ : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hc)
  have hnormC : (((‖c‖ : ℝ) ^ 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos
  have hcc : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  have hnum : (conj c * conj (w 2)) ^ 2 *
      (c * w 2 * (c' * w 0 + c * w' 0) - c * w 0 * (c' * w 2 + c * w' 2)) =
      (((‖c‖ : ℝ) ^ 4 : ℝ) : ℂ) * ((conj (w 2)) ^ 2 * (w 2 * w' 0 - w 0 * w' 2)) := by
    have h4 : (conj c) ^ 2 * c ^ 2 = (((‖c‖ : ℝ) ^ 4 : ℝ) : ℂ) := by
      calc (conj c) ^ 2 * c ^ 2 = (conj c * c) ^ 2 := by ring
        _ = (((‖c‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [hcc]
        _ = (((‖c‖ : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
    calc (conj c * conj (w 2)) ^ 2 *
          (c * w 2 * (c' * w 0 + c * w' 0) - c * w 0 * (c' * w 2 + c * w' 2))
        = ((conj c) ^ 2 * c ^ 2) * ((conj (w 2)) ^ 2 * (w 2 * w' 0 - w 0 * w' 2)) := by ring
      _ = (((‖c‖ : ℝ) ^ 4 : ℝ) : ℂ) *
            ((conj (w 2)) ^ 2 * (w 2 * w' 0 - w 0 * w' 2)) := by rw [h4]
  have hden : ((((‖c‖ * ‖w 0‖) ^ 2 + (‖c‖ * ‖w 2‖) ^ 2) ^ 2 : ℝ) : ℂ) =
      (((‖c‖ : ℝ) ^ 4 : ℝ) : ℂ) *
        (((‖w 0‖ ^ 2 + ‖w 2‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hnum, hden, mul_div_mul_left _ _ hnormC]

private theorem polarVal_affine (x y x' y' : ℂ) :
    polarVal ![x, y, 1] ![x', y', 0] = x' / (((‖x‖ ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
  simp [polarVal]

private theorem polarVal_inf (v u v' u' : ℂ) :
    polarVal ![1, v, u] ![0, v', u'] =
      -(conj u) ^ 2 * u' / (((1 + ‖u‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  simp only [polarVal, Matrix.cons_val_zero, Matrix.cons_val, norm_one, one_pow]
  ring

private theorem polar_denom_pos {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {w : Fin 3 → ℂ} (hw_ne : w ≠ 0) (hw0 : eval w P.F₁C = 0) :
    0 < ‖w 0‖ ^ 2 + ‖w 2‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have h0 : ‖w 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 2‖]
  have h2 : ‖w 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 2‖]
  have hw0_z : w 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hw2_z : w 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  have hw1_ne : w 1 ≠ 0 := fun h1 ↦ hw_ne (funext fun k ↦ by
    fin_cases k <;> assumption)
  have hvec : w = w 1 • ![0, 1, 0] := by
    ext k; fin_cases k <;> simp [hw0_z, hw2_z]
  rw [hvec, isHomogeneous_eval_smul P.F₁C_isHomogeneous] at hw0
  exact P.eval_010_ne_zero ((mul_eq_zero.mp hw0).resolve_left (pow_ne_zero _ hw1_ne))

private theorem polar_lift_props {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {y : C.Normalization} (L : C.LocalImmersion y) :
    let w := polarLift P L.γ
    (∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0) ∧
    w 0 ≠ 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), eval (w z) P.F₁C = 0) ∧
    0 < ‖w 0 0‖ ^ 2 + ‖w 0 2‖ ^ 2 ∧
    LinearIndependent ℂ ![w 0, deriv w 0] := by
  intro w
  have hw_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ w z k) 0 := fun k ↦ by
    have hrow : (fun z ↦ w z k) = fun z ↦ ∑ j : Fin 3, P.MC⁻¹.1 k j * L.γ z j := by
      ext z; simp [w, polarLift, Matrix.mulVec, dotProduct]
    rw [hrow]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (L.hγ_anal j)
  have hw0_ne : w 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg P.MC.1.mulVec h0
    simp only [w, polarLift, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
    rw [show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv, Matrix.one_mulVec] at h1
    exact L.hγ0_ne h1
  have hF₁_ev : ∀ᶠ z in 𝓝 (0 : ℂ), eval (w z) P.F₁C = 0 := by
    filter_upwards [L.hγ_ev] with z ⟨_, hne, hres⟩
    have hγ0 : eval (L.γ z) C.FC = 0 :=
      (C.mem_complexCurveSet_mk (L.γ z) hne).mp (hres ▸ C.resolve_mem_complexCurveSet _)
    rw [P.F₁C_eq, eval_transformPoly]
    have hmul : P.MC.1.mulVec (w z) = L.γ z := by
      change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ z)) = L.γ z
      rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv, Matrix.one_mulVec]
    rwa [hmul]
  have hden : 0 < ‖w 0 0‖ ^ 2 + ‖w 0 2‖ ^ 2 :=
    polar_denom_pos P hw0_ne hF₁_ev.self_of_nhds
  have hdw0 : deriv w 0 = P.MC⁻¹.1.mulVec (deriv L.γ 0) := by
    ext k
    rw [deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt)]
    have hrow : (fun z ↦ w z k) = fun z ↦ ∑ j : Fin 3, P.MC⁻¹.1 k j * L.γ z j := by
      ext z; simp [w, polarLift, Matrix.mulVec, dotProduct]
    rw [hrow]
    have hd := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((L.hγ_anal j).differentiableAt.hasDerivAt).const_mul (P.MC⁻¹.1 k j)
    rw [hd.deriv]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_pi_apply (fun i ↦ (L.hγ_anal i).differentiableAt)]
  have hli : LinearIndependent ℂ ![w 0, deriv w 0] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul := congrArg P.MC.1.mulVec hg
    have h1 : P.MC.1.mulVec (w 0) = L.γ 0 := by
      change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ 0)) = L.γ 0
      rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv, Matrix.one_mulVec]
    have h2 : P.MC.1.mulVec (deriv w 0) = deriv L.γ 0 := by
      rw [hdw0, Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv,
        Matrix.one_mulVec]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec_add,
      Matrix.mulVec_smul, h1, h2, Matrix.mulVec_zero] at hmul
    exact Fintype.linearIndependent_iff.mp L.hγ_li g (by simpa [Fin.sum_univ_two] using hmul)
  exact ⟨hw_an, hw0_ne, hF₁_ev, hden, hli⟩

private theorem deriv_shift_eq {w : ℂ → Fin 3 → ℂ} {z : ℂ}
    (hz : ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z) :
    deriv (fun t ↦ w (z + t)) 0 = deriv w z := by
  have han_s : ∀ j, AnalyticAt ℂ (fun t ↦ w (z + t) j) 0 := fun j ↦ by
    have hj := hz j
    rw [show z = (fun t : ℂ ↦ z + t) 0 by simp] at hj
    exact hj.comp (analyticAt_const.add analyticAt_id)
  ext k
  rw [deriv_pi_apply (fun j ↦ (han_s j).differentiableAt),
    deriv_pi_apply (fun j ↦ (hz j).differentiableAt)]
  have hadd : HasDerivAt (fun t : ℂ ↦ z + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) z).fun_add (hasDerivAt_id' (0 : ℂ))
  have h1 : HasDerivAt (fun u ↦ w u k) (deriv (fun u ↦ w u k) z) (z + 0) := by
    simpa using (hz k).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun t : ℂ ↦ w (z + t) k) (deriv (fun u ↦ w u k) z * 1) 0 :=
    HasDerivAt.comp (0 : ℂ) h1 hadd
  simpa using hc.deriv

private theorem exists_polarOneForm_raw (C : NodalPlaneCurve) (P : GenericPolarFrame C) :
    ∃ s₁ : ContinuousOneForm C.Normalization,
      (∀ (y : C.Normalization) (L : C.LocalImmersion y),
        s₁.repr L.φ y = polarVal (polarLift P L.γ 0) (deriv (polarLift P L.γ) 0)) ∧
      (∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
        ∀ᶠ z in 𝓝 (0 : ℂ),
          s₁.repr L.φ (L.φ.1.symm z) =
            polarVal (polarLift P L.γ z) (deriv (polarLift P L.γ) z)) := by
  let val : ∀ y : C.Normalization, C.LocalImmersion y → ℂ := fun _ L ↦
    polarVal (polarLift P L.γ 0) (deriv (polarLift P L.γ) 0)
  have hdw_eq : ∀ {y : C.Normalization} (L : C.LocalImmersion y),
      deriv (polarLift P L.γ) 0 = P.MC⁻¹.1.mulVec (deriv L.γ 0) := by
    intro y L
    obtain ⟨hw_an, -, -, -, -⟩ := polar_lift_props P L
    ext k
    rw [deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt)]
    have hrow : (fun z ↦ polarLift P L.γ z k) =
        fun z ↦ ∑ j : Fin 3, P.MC⁻¹.1 k j * L.γ z j := by
      ext z; simp [polarLift, Matrix.mulVec, dotProduct]
    rw [hrow]
    have hd := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((L.hγ_anal j).differentiableAt.hasDerivAt).const_mul (P.MC⁻¹.1 k j)
    rw [hd.deriv]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_pi_apply (fun i ↦ (L.hγ_anal i).differentiableAt)]
  have hchange : ∀ (y : C.Normalization) (L₁ L₂ : C.LocalImmersion y),
      val y L₂ = (deriv (L₁.φ.1.symm ≫ₕ L₂.φ.1) 0)⁻¹ * val y L₁ := by
    intro y L₁ L₂
    obtain ⟨_, hh0, _, c, _, hc0, hrel, hd2⟩ := immersion_lift_change L₁ L₂
    have hγ2_0 : L₂.γ 0 = c 0 • L₁.γ 0 := by
      have h := hrel.self_of_nhds; rwa [hh0] at h
    simp only [val, polarLift, hdw_eq L₁, hdw_eq L₂, hγ2_0, hd2,
      Matrix.mulVec_smul, Matrix.mulVec_add]
    rw [polarVal_smul_right, polarVal_scale_invariant hc0]
  have hcont : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∃ f : ℂ → ℂ, ContinuousAt f 0 ∧ f 0 = val y₀ L ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (L' : C.LocalImmersion (L.φ.1.symm z)),
          L'.φ = holChartTranslate L.φ z → L'.γ = (fun t ↦ L.γ (z + t)) →
            val (L.φ.1.symm z) L' = f z := by
    intro y₀ L
    let w := polarLift P L.γ
    obtain ⟨hw_an, _, _, hden, _⟩ := polar_lift_props P L
    let f : ℂ → ℂ := fun z ↦ polarVal (w z) (deriv w z)
    have hw_all_an : ∀ᶠ z in 𝓝 (0 : ℂ),
        ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z := by
      filter_upwards [(hw_an 0).eventually_analyticAt, (hw_an 1).eventually_analyticAt,
        (hw_an 2).eventually_analyticAt] with z h0 h1 h2 k
      fin_cases k <;> assumption
    have hf_cont : ContinuousAt f 0 := by
      have hcongr : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦
          polarVal (w z) (fun k ↦ deriv (fun u ↦ w u k) z) := by
        filter_upwards [hw_all_an] with z hz
        have heq : deriv w z = fun k ↦ deriv (fun u ↦ w u k) z := by
          ext k; exact deriv_pi_apply (fun j ↦ (hz j).differentiableAt) k
        simp only [f, heq]
      refine ContinuousAt.congr ?_ hcongr.symm
      have hnum : ContinuousAt (fun z ↦ (conj (w z 2)) ^ 2 *
          (w z 2 * deriv (fun u ↦ w u 0) z - w z 0 * deriv (fun u ↦ w u 2) z)) 0 :=
        ((Complex.continuous_conj.continuousAt.comp (hw_an 2).continuousAt).pow 2).mul
          (((hw_an 2).continuousAt.mul (hw_an 0).deriv.continuousAt).sub
            ((hw_an 0).continuousAt.mul (hw_an 2).deriv.continuousAt))
      have hden_c : ContinuousAt
          (fun z ↦ (((‖w z 0‖ ^ 2 + ‖w z 2‖ ^ 2) ^ 2 : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          ((((hw_an 0).continuousAt.norm.pow 2).add ((hw_an 2).continuousAt.norm.pow 2)).pow 2)
      have hden_ne : (((‖w 0 0‖ ^ 2 + ‖w 0 2‖ ^ 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hden.ne')
      exact hnum.div hden_c hden_ne
    refine ⟨f, hf_cont, rfl, ?_⟩
    filter_upwards [hw_all_an] with z hz L' _ hγ'
    have hshift : polarLift P L'.γ = fun t ↦ w (z + t) := by
      ext t k; simp [hγ', w, polarLift]
    have h0_shift : polarLift P L'.γ 0 = w z := by simp [hshift]
    have hd_shift : deriv (polarLift P L'.γ) 0 = deriv w z := by
      rw [hshift]; exact deriv_shift_eq hz
    simp only [val, f, h0_shift, hd_shift]
  obtain ⟨s₁, hs₁_val, hs₁_shift⟩ := oneFormOfLocalVal val hchange hcont
  refine ⟨s₁, hs₁_val, fun y₀ L ↦ ?_⟩
  let w := polarLift P L.γ
  obtain ⟨hw_an, _, _, _, _⟩ := polar_lift_props P L
  have hw_all_an : ∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ k : Fin 3, AnalyticAt ℂ (fun u ↦ w u k) z := by
    filter_upwards [(hw_an 0).eventually_analyticAt, (hw_an 1).eventually_analyticAt,
      (hw_an 2).eventually_analyticAt] with z h0 h1 h2 k
    fin_cases k <;> assumption
  filter_upwards [L.eventually_shift, hs₁_shift y₀ L, hw_all_an] with z
    ⟨L', hφ', hγ', _⟩ hsh hz
  rw [hsh L' hφ' hγ']
  have hshift : polarLift P L'.γ = fun t ↦ w (z + t) := by
    ext t k; simp [hγ', w, polarLift]
  have h0_shift : polarLift P L'.γ 0 = w z := by simp [hshift]
  have hd_shift : deriv (polarLift P L'.γ) 0 = deriv w z := by
    rw [hshift]; exact deriv_shift_eq hz
  simp only [val, h0_shift, hd_shift]
  rfl

/-! ### Local index computations for the polar 1-form -/

/-- When `polarLift P L.γ 0 2 = 0`, `y` is a smooth point on `L_∞`, `s₁.toSection y = 0`, and
`s₁.localIndex y = -2`. -/
private theorem polarOneForm_localIndex_at_inf {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {s₁ : ContinuousOneForm C.Normalization}
    (hs₁_shift : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∀ᶠ z in 𝓝 (0 : ℂ),
        s₁.repr L.φ (L.φ.1.symm z) =
          polarVal (polarLift P L.γ z) (deriv (polarLift P L.γ) z))
    {y : C.Normalization} (L : C.LocalImmersion y)
    (hw2 : polarLift P L.γ 0 2 = 0) :
    s₁.toSection y = 0 ∧ s₁.localIndex y = -2 := by
  let w := polarLift P L.γ
  change w 0 2 = 0 at hw2
  obtain ⟨hw_an, hw0_ne, hF₁_ev, hden, hli⟩ := polar_lift_props P L
  have hw0_0 : w 0 0 ≠ 0 := by
    intro h0
    have hden' : 0 < ‖w 0 0‖ ^ 2 + ‖w 0 2‖ ^ 2 := hden
    rw [h0, hw2] at hden'
    simp at hden'
  let v : ℂ → ℂ := fun z ↦ w z 1 / w z 0
  let u : ℂ → ℂ := fun z ↦ w z 2 / w z 0
  have hv_an : AnalyticAt ℂ v 0 := (hw_an 1).div (hw_an 0) hw0_0
  have hu_an : AnalyticAt ℂ u 0 := (hw_an 2).div (hw_an 0) hw0_0
  have hu0 : u 0 = 0 := by
    change w 0 2 / w 0 0 = 0
    rw [hw2, zero_div]
  have hF₁_vu : ∀ᶠ z in 𝓝 (0 : ℂ), eval ![1, v z, u z] P.F₁C = 0 := by
    have hw0_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 0 ≠ 0 :=
      (hw_an 0).continuousAt.eventually_ne hw0_0
    filter_upwards [hF₁_ev, hw0_ev] with z hz hw0z
    have hsc : (![1, v z, u z] : Fin 3 → ℂ) = (w z 0)⁻¹ • w z := by
      ext k; fin_cases k <;> simp [v, u, div_eq_inv_mul, hw0z]
    rw [hsc, isHomogeneous_eval_smul P.F₁C_isHomogeneous, hz, mul_zero]
  have hp1_ne : eval ![1, v 0, 0] (pderiv 1 P.F₁C) ≠ 0 := by
    have h0 := hF₁_vu.self_of_nhds
    rw [hu0] at h0
    exact P.hinf_simple_F₁C (v 0) h0
  have hu'_ne : deriv u 0 ≠ 0 := by
    intro hu'0
    have hγ' : ∀ k : Fin 3, HasDerivAt (fun z ↦ (![1, v z, u z] : Fin 3 → ℂ) k)
        (![0, deriv v 0, deriv u 0] k) 0 := fun k ↦ by
      fin_cases k
      · exact hasDerivAt_const (0 : ℂ) (1 : ℂ)
      · exact hv_an.differentiableAt.hasDerivAt
      · exact hu_an.differentiableAt.hasDerivAt
    have hcomp := hasDerivAt_eval_comp (P := P.F₁C) hγ'
    have hch := ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hF₁_vu).unique hcomp
    rw [eval_firstPolar, hu0, hu'0] at hch
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add, add_zero] at hch
    have hv'0 : deriv v 0 = 0 := (mul_eq_zero.mp hch.symm).resolve_right hp1_ne
    have hdw_prop : deriv w 0 = (deriv (fun z ↦ w z 0) 0 / w 0 0) • w 0 := by
      have hdw_eq : ∀ k : Fin 3, deriv w 0 k = deriv (fun z ↦ w z k) 0 :=
        fun k ↦ deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt) k
      have hmul_v : HasDerivAt (fun z ↦ w z 0 * v z)
          (deriv (fun z ↦ w z 0) 0 * v 0 + w 0 0 * deriv v 0) 0 :=
        (hw_an 0).differentiableAt.hasDerivAt.fun_mul hv_an.differentiableAt.hasDerivAt
      have hmul_u : HasDerivAt (fun z ↦ w z 0 * u z)
          (deriv (fun z ↦ w z 0) 0 * u 0 + w 0 0 * deriv u 0) 0 :=
        (hw_an 0).differentiableAt.hasDerivAt.fun_mul hu_an.differentiableAt.hasDerivAt
      have hw0_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 0 ≠ 0 :=
        (hw_an 0).continuousAt.eventually_ne hw0_0
      have hv_id : (fun z ↦ w z 0 * v z) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ w z 1) :=
        hw0_ev.mono fun z hz ↦ mul_div_cancel₀ _ hz
      have hu_id : (fun z ↦ w z 0 * u z) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ w z 2) :=
        hw0_ev.mono fun z hz ↦ mul_div_cancel₀ _ hz
      have hd1 := (hmul_v.congr_of_eventuallyEq hv_id.symm).deriv
      have hd2 := (hmul_u.congr_of_eventuallyEq hu_id.symm).deriv
      ext k; rw [hdw_eq k]
      fin_cases k
      · change deriv (fun z ↦ w z 0) 0 = (deriv (fun z ↦ w z 0) 0 / w 0 0) * w 0 0
        rw [div_mul_cancel₀ _ hw0_0]
      · change deriv (fun z ↦ w z 1) 0 = (deriv (fun z ↦ w z 0) 0 / w 0 0) * w 0 1
        rw [hd1, hv'0, mul_zero, add_zero]
        dsimp only [v]; ring
      · change deriv (fun z ↦ w z 2) 0 = (deriv (fun z ↦ w z 0) 0 / w 0 0) * w 0 2
        rw [hd2, hu'0, mul_zero, add_zero]
        dsimp only [u]; ring
    have hcomb :
        (-(deriv (fun z ↦ w z 0) 0 / w 0 0)) • w 0 + (1 : ℂ) • deriv w 0 = 0 := by
      rw [hdw_prop]; ext k; simp
    have h := Fintype.linearIndependent_iff.mp hli
      ![-(deriv (fun z ↦ w z 0) 0 / w 0 0), 1] (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp at h
  have hrepr_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      s₁.repr L.φ (L.φ.1.symm z) =
        -(conj (u z)) ^ 2 * deriv u z / (((1 + ‖u z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hw0_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 0 ≠ 0 :=
      (hw_an 0).continuousAt.eventually_ne hw0_0
    have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ),
        ∀ k : Fin 3, AnalyticAt ℂ (fun t ↦ w t k) z := by
      filter_upwards [(hw_an 0).eventually_analyticAt, (hw_an 1).eventually_analyticAt,
        (hw_an 2).eventually_analyticAt] with z h0 h1 h2 k
      fin_cases k <;> assumption
    filter_upwards [hs₁_shift y L, hw0_ev, hw_all, hv_an.eventually_analyticAt,
      hu_an.eventually_analyticAt] with z hz hw0z hzan hvz huz
    rw [hz]
    change polarVal (w z) (deriv w z) = _
    have hsc : w z = w z 0 • ![1, v z, u z] := by
      ext k; fin_cases k <;> simp [v, u, mul_div_cancel₀ _ hw0z]
    have hdw_sc : deriv w z =
        deriv (fun t ↦ w t 0) z • ![1, v z, u z] +
          w z 0 • ![0, deriv v z, deriv u z] := by
      have hw0_loc : ∀ᶠ t in 𝓝 z, w t 0 ≠ 0 := (hzan 0).continuousAt.eventually_ne hw0z
      ext k; rw [deriv_pi_apply (fun j ↦ (hzan j).differentiableAt)]
      fin_cases k
      · simp
      · have h1 := (hzan 0).differentiableAt.hasDerivAt.fun_mul hvz.differentiableAt.hasDerivAt
        have heq : (fun t ↦ w t 0 * v t) =ᶠ[𝓝 z] (fun t ↦ w t 1) :=
          hw0_loc.mono fun t ht ↦ mul_div_cancel₀ _ ht
        simpa using (h1.congr_of_eventuallyEq heq.symm).deriv
      · have h1 := (hzan 0).differentiableAt.hasDerivAt.fun_mul huz.differentiableAt.hasDerivAt
        have heq : (fun t ↦ w t 0 * u t) =ᶠ[𝓝 z] (fun t ↦ w t 2) :=
          hw0_loc.mono fun t ht ↦ mul_div_cancel₀ _ ht
        simpa using (h1.congr_of_eventuallyEq heq.symm).deriv
    rw [hsc, hdw_sc, polarVal_scale_invariant hw0z, polarVal_inf]
  have hzero_repr : s₁.repr L.φ y = 0 := by
    have h0 := hrepr_ev.self_of_nhds
    have hsymm0 : L.φ.1.symm 0 = y := by rw [← L.hφy, L.φ.1.left_inv L.hy]
    rw [hsymm0, hu0] at h0
    simpa using h0
  have hto0 : s₁.toSection y = 0 := (s₁.toSection_eq_zero_iff L.φ L.hy).mpr hzero_repr
  let r : ℂ → ℂ := fun z ↦ if z = 0 then deriv u 0 else u z / z
  have hr_cont : ContinuousAt r 0 := by
    have htend : Tendsto (fun z ↦ u z / z) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv u 0)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hu_an.differentiableAt.hasDerivAt
      exact h.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ by
        simp [slope_def_field, hu0])
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hball := htend.eventually (Metric.ball_mem_nhds (deriv u 0) hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    obtain ⟨δ, hδ, hb⟩ := hball
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · simp [r, hz0, hε]
    · simpa [r, hz0] using hb hz hz0
  let g : ℂ → ℂ := fun z ↦
    -(conj (r z)) ^ 2 * deriv u z / (((1 + ‖u z‖ ^ 2) ^ 2 : ℝ) : ℂ)
  have hg_cont : ContinuousAt g 0 := by
    have hnum : ContinuousAt (fun z ↦ -(conj (r z)) ^ 2 * deriv u z) 0 :=
      (((Complex.continuous_conj.continuousAt.comp hr_cont).pow 2).neg).mul
        hu_an.deriv.continuousAt
    have hden_c : ContinuousAt (fun z ↦ (((1 + ‖u z‖ ^ 2) ^ 2 : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.add (hu_an.continuousAt.norm.pow 2)).pow 2)
    exact hnum.div hden_c (by simp [hu0])
  set c : ℂ := g 0
  have hc_eq : c = -(conj (deriv u 0)) ^ 2 * deriv u 0 := by
    simp [c, g, r, hu0]
  have hc_ne : c ≠ 0 := by
    rw [hc_eq]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by simp [hu'_ne]))) hu'_ne
  have hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ‖s₁.repr L.φ (L.φ.1.symm z) - c * (conj z) ^ 2‖ < ‖c‖ * ‖z‖ ^ 2 := by
    have hclose : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z - c‖ < ‖c‖ := by
      obtain ⟨δ, hδ, hb⟩ :=
        Metric.continuousAt_iff.mp hg_cont ‖c‖ (norm_pos_iff.mpr hc_ne)
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
      simpa [dist_eq_norm] using hb hz
    filter_upwards [nhdsWithin_le_nhds hrepr_ev, nhdsWithin_le_nhds hclose,
      self_mem_nhdsWithin] with z hrep hcl hz_ne
    have hz_ne' : z ≠ 0 := hz_ne
    have huz : u z = z * r z := by simp [r, hz_ne', mul_div_cancel₀ _ hz_ne']
    have hrep' : s₁.repr L.φ (L.φ.1.symm z) = g z * (conj z) ^ 2 := by
      rw [hrep]
      have hconj : (conj (u z)) ^ 2 = (conj z) ^ 2 * (conj (r z)) ^ 2 := by
        rw [huz, map_mul, mul_pow]
      rw [hconj]; simp only [g]; ring
    rw [hrep', ← sub_mul, norm_mul, norm_pow, Complex.norm_conj]
    exact mul_lt_mul_of_pos_right hcl (pow_pos (norm_pos_iff.mpr hz_ne') 2)
  exact ⟨hto0, localIndex_eq_neg_pow_of_eventually_lt s₁ L.φ L.hy L.hφy hc_ne
    (k := 2) (by omega) hlt⟩

/-- At every node branch `y = center i`, `polarLift P L.γ 0 2 ≠ 0` and
`s₁.toSection y ≠ 0`, so `s₁.localIndex y = 0`. -/
private theorem polarOneForm_ne_zero_at_node {C : NodalPlaneCurve} (P : GenericPolarFrame C)
    {s₁ : ContinuousOneForm C.Normalization}
    (hs₁_val : ∀ (y : C.Normalization) (L : C.LocalImmersion y),
      s₁.repr L.φ y = polarVal (polarLift P L.γ 0) (deriv (polarLift P L.γ) 0))
    (i : C.BranchIdx) :
    s₁.toSection (TauCeti.PunctureFilling.center C.branchMap i) ≠ 0 ∧
      s₁.localIndex (TauCeti.PunctureFilling.center C.branchMap i) = 0 := by
  obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.center C.branchMap i)
  let w := polarLift P L.γ
  obtain ⟨hw_an, hw0_ne, hF₁_ev, hden, hli⟩ := polar_lift_props P L
  have hsing_w : IsSingularPoint P.F₁C (w 0) := by
    have hsing_γ : IsSingularPoint C.FC (L.γ 0) := by
      rw [NodalPlaneCurve.FC_eq]
      exact (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF (L.γ 0) L.hγ0_ne).mp
        (L.hγ0_eq.trans (C.resolve_center i) ▸ i.1.2)
    rw [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC]
    have hmul : P.MC.1.mulVec (w 0) = L.γ 0 := by
      change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ 0)) = L.γ 0
      rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv, Matrix.one_mulVec]
    rwa [hmul]
  have hw2 : w 0 2 ≠ 0 := by
    intro hw2_z
    have hw0_0 : w 0 0 ≠ 0 := by
      intro h0
      have hden' : 0 < ‖w 0 0‖ ^ 2 + ‖w 0 2‖ ^ 2 := hden
      rw [h0, hw2_z] at hden'; simp at hden'
    have hsc : (![1, w 0 1 / w 0 0, 0] : Fin 3 → ℂ) = (w 0 0)⁻¹ • w 0 := by
      ext k; fin_cases k <;> simp [div_eq_inv_mul, hw0_0, hw2_z]
    have hsing_inf : IsSingularPoint P.F₁C ![1, w 0 1 / w 0 0, 0] := by
      rw [hsc]
      exact (isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous
        (inv_ne_zero hw0_0)).mpr hsing_w
    exact P.hinf_simple_F₁C (w 0 1 / w 0 0) hsing_inf.1 (hsing_inf.2 1)
  let x : ℂ → ℂ := fun z ↦ w z 0 / w z 2
  let y_aff : ℂ → ℂ := fun z ↦ w z 1 / w z 2
  have hx_an : AnalyticAt ℂ x 0 := (hw_an 0).div (hw_an 2) hw2
  have hy_an : AnalyticAt ℂ y_aff 0 := (hw_an 1).div (hw_an 2) hw2
  have hrepr : s₁.repr L.φ (TauCeti.PunctureFilling.center C.branchMap i) =
      deriv x 0 / (((‖x 0‖ ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
    rw [hs₁_val _ L]
    change polarVal (w 0) (deriv w 0) = _
    have hsc : w 0 = w 0 2 • ![x 0, y_aff 0, 1] := by
      ext k; fin_cases k <;> simp [x, y_aff, mul_div_cancel₀ _ hw2]
    have hdw_sc : deriv w 0 =
        deriv (fun z ↦ w z 2) 0 • ![x 0, y_aff 0, 1] +
          w 0 2 • ![deriv x 0, deriv y_aff 0, 0] := by
      have hw2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 2 ≠ 0 :=
        (hw_an 2).continuousAt.eventually_ne hw2
      ext k; rw [deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt)]
      fin_cases k
      · have h1 := (hw_an 2).differentiableAt.hasDerivAt.fun_mul hx_an.differentiableAt.hasDerivAt
        have heq : (fun z ↦ w z 2 * x z) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ w z 0) :=
          hw2_ev.mono fun z hz ↦ mul_div_cancel₀ _ hz
        simpa using (h1.congr_of_eventuallyEq heq.symm).deriv
      · have h1 := (hw_an 2).differentiableAt.hasDerivAt.fun_mul hy_an.differentiableAt.hasDerivAt
        have heq : (fun z ↦ w z 2 * y_aff z) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ w z 1) :=
          hw2_ev.mono fun z hz ↦ mul_div_cancel₀ _ hz
        simpa using (h1.congr_of_eventuallyEq heq.symm).deriv
      · simp; rfl
    rw [hsc, hdw_sc, polarVal_scale_invariant hw2, polarVal_affine]
  have hx'_ne : deriv x 0 ≠ 0 := by
    intro hx'0
    let γ_aff : ℂ → Fin 3 → ℂ := fun z ↦ ![x z, y_aff z, 1]
    have hγ_aff_an : ∀ k : Fin 3, AnalyticAt ℂ (fun z ↦ γ_aff z k) 0 := fun k ↦ by
      fin_cases k <;> [exact hx_an; exact hy_an; exact analyticAt_const]
    have hγ_aff_zero : ∀ᶠ z in 𝓝 (0 : ℂ), eval (γ_aff z) P.F₁C = 0 := by
      have hw2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 2 ≠ 0 :=
        (hw_an 2).continuousAt.eventually_ne hw2
      filter_upwards [hF₁_ev, hw2_ev] with z hz hw2z
      have hsc : γ_aff z = (w z 2)⁻¹ • w z := by
        ext k; fin_cases k <;> simp [γ_aff, x, y_aff, div_eq_inv_mul, hw2z]
      rw [hsc, isHomogeneous_eval_smul P.F₁C_isHomogeneous, hz, mul_zero]
    have ⟨_, h2, _⟩ := curve_deriv_identities hγ_aff_an hγ_aff_zero
    have hsing_aff : IsSingularPoint P.F₁C (γ_aff 0) := by
      have hsc : γ_aff 0 = (w 0 2)⁻¹ • w 0 := by
        ext k; fin_cases k <;> simp [γ_aff, x, y_aff, div_eq_inv_mul, hw2]
      rw [hsc]
      exact (isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous
        (inv_ne_zero hw2)).mpr hsing_w
    rw [hsing_aff.eval_firstPolar_eq_zero, zero_add] at h2
    have hd_aff : deriv γ_aff 0 = ![0, deriv y_aff 0, 0] := by
      ext k; rw [deriv_pi_apply (fun j ↦ (hγ_aff_an j).differentiableAt)]
      fin_cases k
      · simpa [γ_aff] using hx'0
      · simp [γ_aff]
      · simp [γ_aff]
    rw [hd_aff] at h2
    have hval : hessianQuad P.F₁C (γ_aff 0) ![0, deriv y_aff 0, 0] =
        (deriv y_aff 0) ^ 2 * eval (γ_aff 0) (pderiv 1 (pderiv 1 P.F₁C)) := by
      simp only [hessianQuad_def, hessianBilin_eq_sum, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hval] at h2
    have hγ_aff0_ne : γ_aff 0 ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [γ_aff] using congr_fun h0 2)
    have hp11 := P.hnode_nonvert_F₁C (γ_aff 0) hsing_aff hγ_aff0_ne
    have hy'0 : deriv y_aff 0 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_right hp11)
    have hdw_prop : deriv w 0 = (deriv (fun z ↦ w z 2) 0 / w 0 2) • w 0 := by
      have hw2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 2 ≠ 0 :=
        (hw_an 2).continuousAt.eventually_ne hw2
      ext k; rw [deriv_pi_apply (fun j ↦ (hw_an j).differentiableAt)]
      fin_cases k
      · change deriv (fun z ↦ w z 0) 0 = (deriv (fun z ↦ w z 2) 0 / w 0 2) * w 0 0
        have h1 := (hw_an 2).differentiableAt.hasDerivAt.fun_mul hx_an.differentiableAt.hasDerivAt
        have heq : (fun z ↦ w z 2 * x z) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ w z 0) :=
          hw2_ev.mono fun z hz ↦ mul_div_cancel₀ _ hz
        have hd := (h1.congr_of_eventuallyEq heq.symm).deriv
        rw [hd, hx'0, mul_zero, add_zero]; dsimp only [x]; ring
      · change deriv (fun z ↦ w z 1) 0 = (deriv (fun z ↦ w z 2) 0 / w 0 2) * w 0 1
        have h1 := (hw_an 2).differentiableAt.hasDerivAt.fun_mul hy_an.differentiableAt.hasDerivAt
        have heq : (fun z ↦ w z 2 * y_aff z) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ w z 1) :=
          hw2_ev.mono fun z hz ↦ mul_div_cancel₀ _ hz
        have hd := (h1.congr_of_eventuallyEq heq.symm).deriv
        rw [hd, hy'0, mul_zero, add_zero]; dsimp only [y_aff]; ring
      · change deriv (fun z ↦ w z 2) 0 = (deriv (fun z ↦ w z 2) 0 / w 0 2) * w 0 2
        rw [div_mul_cancel₀ _ hw2]
    have hcomb :
        (-(deriv (fun z ↦ w z 2) 0 / w 0 2)) • w 0 + (1 : ℂ) • deriv w 0 = 0 := by
      rw [hdw_prop]; ext k; simp
    have h := Fintype.linearIndependent_iff.mp hli
      ![-(deriv (fun z ↦ w z 2) 0 / w 0 2), 1] (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp at h
  have hrepr_ne : s₁.repr L.φ (TauCeti.PunctureFilling.center C.branchMap i) ≠ 0 := by
    rw [hrepr]
    refine div_ne_zero hx'_ne (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ?_))
    positivity
  refine ⟨fun h0 ↦ hrepr_ne ((s₁.toSection_eq_zero_iff L.φ L.hy).mp h0),
    s₁.localIndex_of_ne_zero L.φ L.hy hrepr_ne⟩

/-- At a smooth affine point `y = incl q` with `polarLift P L.γ 0 2 ≠ 0`, `s₁.toSection y = 0`
iff `polarBranchOrder C P x₀ y₀ ≥ 1`, and in all cases
`s₁.localIndex y = (polarBranchOrder C P x₀ y₀ : ℤ)`. -/
private theorem polarOneForm_localIndex_smooth_affine {C : NodalPlaneCurve}
    (P : GenericPolarFrame C)
    {s₁ : ContinuousOneForm C.Normalization}
    (hs₁_shift : ∀ (y₀ : C.Normalization) (L : C.LocalImmersion y₀),
      ∀ᶠ z in 𝓝 (0 : ℂ),
        s₁.repr L.φ (L.φ.1.symm z) =
          polarVal (polarLift P L.γ z) (deriv (polarLift P L.γ) z))
    {q : C.SmoothLocus} (L : C.LocalImmersion (TauCeti.PunctureFilling.incl C.branchMap q))
    (hw2 : polarLift P L.γ 0 2 ≠ 0) :
    let w := polarLift P L.γ
    let x₀ : ℂ := w 0 0 / w 0 2
    let y₀ : ℂ := w 0 1 / w 0 2
    (s₁.toSection (TauCeti.PunctureFilling.incl C.branchMap q) = 0 ↔
      1 ≤ polarBranchOrder C P x₀ y₀) ∧
    s₁.localIndex (TauCeti.PunctureFilling.incl C.branchMap q) =
      (polarBranchOrder C P x₀ y₀ : ℤ) := by
  intro w x₀ y₀
  obtain ⟨hw_an, _, _, _, _⟩ := polar_lift_props P L
  let x : ℂ → ℂ := fun z ↦ w z 0 / w z 2
  let y_aff : ℂ → ℂ := fun z ↦ w z 1 / w z 2
  have hx_an : AnalyticAt ℂ x 0 := (hw_an 0).div (hw_an 2) hw2
  have hy_an : AnalyticAt ℂ y_aff 0 := (hw_an 1).div (hw_an 2) hw2
  have hsmooth_aff : ¬ IsSingularPoint P.F₁C ![x₀, y₀, 1] := by
    intro hsing
    have hsc : (![x₀, y₀, 1] : Fin 3 → ℂ) = (w 0 2)⁻¹ • w 0 := by
      ext k; fin_cases k
      · simp [x₀, div_eq_inv_mul]
      · simp [y₀, div_eq_inv_mul]
      · change 1 = (w 0 2)⁻¹ * w 0 2
        exact (inv_mul_cancel₀ hw2).symm
    rw [hsc, isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous (inv_ne_zero hw2),
      P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC] at hsing
    have hmul : P.MC.1.mulVec (w 0) = L.γ 0 := by
      change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ 0)) = L.γ 0
      rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv, Matrix.one_mulVec]
    rw [hmul, NodalPlaneCurve.FC_eq] at hsing
    have hmem : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne ∈
        _root_.AlgebraicGeometry.projComplexSingularSet C.F :=
      (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF (L.γ 0) L.hγ0_ne).mpr hsing
    rw [L.hγ0_eq, C.resolve_incl q] at hmem
    exact q.2.2 hmem
  have hord : polarBranchOrder C P x₀ y₀ =
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).rootMultiplicity y₀ - 1 :=
    polarBranchOrder_of_not_isSingular P hsmooth_aff
  set m := ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).rootMultiplicity y₀
  have hfac := smooth_affine_x_factorization P L hw2
  obtain ⟨hm1, ⟨u_loc, hu_an, hu0, hu_ev⟩, _⟩ := hfac
  have hm1' : 1 ≤ m := hm1
  have hu_ev' : (fun t ↦ x t - x₀) =ᶠ[𝓝 (0 : ℂ)] (fun t ↦ t ^ m * u_loc t) := hu_ev
  have hrepr_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      s₁.repr L.φ (L.φ.1.symm z) = deriv x z / (((‖x z‖ ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
    have hw2_ev : ∀ᶠ z in 𝓝 (0 : ℂ), w z 2 ≠ 0 :=
      (hw_an 2).continuousAt.eventually_ne hw2
    have hw_all : ∀ᶠ z in 𝓝 (0 : ℂ),
        ∀ k : Fin 3, AnalyticAt ℂ (fun t ↦ w t k) z := by
      filter_upwards [(hw_an 0).eventually_analyticAt, (hw_an 1).eventually_analyticAt,
        (hw_an 2).eventually_analyticAt] with z h0 h1 h2 k
      fin_cases k <;> assumption
    filter_upwards [hs₁_shift _ L, hw2_ev, hw_all, hx_an.eventually_analyticAt,
      hy_an.eventually_analyticAt] with z hz hw2z hzan hxz hyz
    rw [hz]
    change polarVal (w z) (deriv w z) = _
    have hsc : w z = w z 2 • ![x z, y_aff z, 1] := by
      ext k; fin_cases k <;> simp [x, y_aff, mul_div_cancel₀ _ hw2z]
    have hdw_sc : deriv w z =
        deriv (fun t ↦ w t 2) z • ![x z, y_aff z, 1] +
          w z 2 • ![deriv x z, deriv y_aff z, 0] := by
      have hw2_loc : ∀ᶠ t in 𝓝 z, w t 2 ≠ 0 := (hzan 2).continuousAt.eventually_ne hw2z
      ext k; rw [deriv_pi_apply (fun j ↦ (hzan j).differentiableAt)]
      fin_cases k
      · have h1 := (hzan 2).differentiableAt.hasDerivAt.fun_mul hxz.differentiableAt.hasDerivAt
        have heq : (fun t ↦ w t 2 * x t) =ᶠ[𝓝 z] (fun t ↦ w t 0) :=
          hw2_loc.mono fun t ht ↦ mul_div_cancel₀ _ ht
        simpa using (h1.congr_of_eventuallyEq heq.symm).deriv
      · have h1 := (hzan 2).differentiableAt.hasDerivAt.fun_mul hyz.differentiableAt.hasDerivAt
        have heq : (fun t ↦ w t 2 * y_aff t) =ᶠ[𝓝 z] (fun t ↦ w t 1) :=
          hw2_loc.mono fun t ht ↦ mul_div_cancel₀ _ ht
        simpa using (h1.congr_of_eventuallyEq heq.symm).deriv
      · simp
    rw [hsc, hdw_sc, polarVal_scale_invariant hw2z, polarVal_affine]
  have hdx_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv x z = z ^ (m - 1) * ((m : ℂ) * u_loc z + z * deriv u_loc z) := by
    filter_upwards [hu_ev'.eventually_nhds, hx_an.eventually_analyticAt,
      hu_an.eventually_analyticAt] with z hloc hxz huz
    have hloc' : (fun t ↦ x t - x₀) =ᶠ[𝓝 z] (fun t ↦ t ^ m * u_loc t) := hloc
    have hd1 : HasDerivAt (fun t ↦ x t - x₀) (deriv x z) z :=
      hxz.differentiableAt.hasDerivAt.sub_const x₀
    have hd2 : HasDerivAt (fun t ↦ t ^ m * u_loc t)
        ((m : ℂ) * z ^ (m - 1) * u_loc z + z ^ m * deriv u_loc z) z :=
      (hasDerivAt_pow m z).fun_mul huz.differentiableAt.hasDerivAt
    have heq := hd1.unique (hd2.congr_of_eventuallyEq hloc')
    rw [heq]
    have hpow : z ^ m = z ^ (m - 1) * z := by
      conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
    rw [hpow]; ring
  rw [hord]
  change (s₁.toSection (TauCeti.PunctureFilling.incl C.branchMap q) = 0 ↔ 1 ≤ m - 1) ∧
    s₁.localIndex (TauCeti.PunctureFilling.incl C.branchMap q) = ((m - 1 : ℕ) : ℤ)
  have hsymm0 : L.φ.1.symm 0 = TauCeti.PunctureFilling.incl C.branchMap q := by
    rw [← L.hφy, L.φ.1.left_inv L.hy]
  by_cases hm_eq1 : m = 1
  · have hdx0 : deriv x 0 = u_loc 0 := by
      have h := hdx_ev.self_of_nhds
      simpa [hm_eq1] using h
    have hrepr0 : s₁.repr L.φ (TauCeti.PunctureFilling.incl C.branchMap q) ≠ 0 := by
      have h := hrepr_ev.self_of_nhds
      rw [hsymm0, hdx0] at h
      rw [h]
      refine div_ne_zero hu0 (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ?_))
      positivity
    have hsec_ne : s₁.toSection (TauCeti.PunctureFilling.incl C.branchMap q) ≠ 0 :=
      fun h0 ↦ hrepr0 ((s₁.toSection_eq_zero_iff L.φ L.hy).mp h0)
    refine ⟨⟨fun h0 ↦ absurd h0 hsec_ne, fun h1 ↦ by omega⟩, ?_⟩
    rw [s₁.localIndex_of_ne_zero L.φ L.hy hrepr0, hm_eq1]; simp
  · have hm2 : 2 ≤ m := by omega
    have hdx0 : deriv x 0 = 0 := by
      have h := hdx_ev.self_of_nhds
      simpa [zero_pow (by omega : m - 1 ≠ 0)] using h
    have hrepr0 : s₁.repr L.φ (TauCeti.PunctureFilling.incl C.branchMap q) = 0 := by
      have h := hrepr_ev.self_of_nhds
      rw [hsymm0, hdx0, zero_div] at h
      exact h
    have hsec0 : s₁.toSection (TauCeti.PunctureFilling.incl C.branchMap q) = 0 :=
      (s₁.toSection_eq_zero_iff L.φ L.hy).mpr hrepr0
    let g : ℂ → ℂ := fun z ↦
      ((m : ℂ) * u_loc z + z * deriv u_loc z) / (((‖x z‖ ^ 2 + 1) ^ 2 : ℝ) : ℂ)
    have hden_ne : (((‖x 0‖ ^ 2 + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (by positivity))
    have hg_cont : ContinuousAt g 0 := by
      have hnum : ContinuousAt (fun z ↦ (m : ℂ) * u_loc z + z * deriv u_loc z) 0 :=
        (continuousAt_const.mul hu_an.continuousAt).add
          (continuousAt_id.mul hu_an.deriv.continuousAt)
      have hden_c : ContinuousAt (fun z ↦ (((‖x z‖ ^ 2 + 1) ^ 2 : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (((hx_an.continuousAt.norm.pow 2).add continuousAt_const).pow 2)
      exact hnum.div hden_c hden_ne
    set c : ℂ := g 0
    have hc_ne : c ≠ 0 := by
      simp only [c, g, zero_mul, add_zero]
      exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hu0) hden_ne
    have hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        ‖s₁.repr L.φ (L.φ.1.symm z) - c * z ^ (m - 1)‖ < ‖c‖ * ‖z‖ ^ (m - 1) := by
      have hclose : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z - c‖ < ‖c‖ := by
        obtain ⟨δ, hδ, hb⟩ :=
          Metric.continuousAt_iff.mp hg_cont ‖c‖ (norm_pos_iff.mpr hc_ne)
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
        simpa [dist_eq_norm] using hb hz
      filter_upwards [nhdsWithin_le_nhds hrepr_ev, nhdsWithin_le_nhds hdx_ev,
        nhdsWithin_le_nhds hclose, self_mem_nhdsWithin] with z hrep hdx hcl hz_ne
      have hrep' : s₁.repr L.φ (L.φ.1.symm z) = g z * z ^ (m - 1) := by
        rw [hrep, hdx]; simp only [g]; ring
      rw [hrep', ← sub_mul, norm_mul, norm_pow]
      exact mul_lt_mul_of_pos_right hcl (pow_pos (norm_pos_iff.mpr hz_ne) (m - 1))
    refine ⟨⟨fun _ ↦ by omega, fun _ ↦ hsec0⟩, ?_⟩
    exact localIndex_eq_pow_of_eventually_lt s₁ L.φ L.hy L.hφy hc_ne (by omega) hlt

/-! ### Global index sum of the polar 1-form -/

/-- The polar 1-form on `C.Normalization` has finite zero set and total index sum
`d * (d - 1) - 2 * N(F) - 2 * d`. -/
theorem NodalPlaneCurve.exists_polarOneForm (C : NodalPlaneCurve) :
    ∃ (s₁ : ContinuousOneForm C.Normalization)
      (hZ₁ : {y : C.Normalization | s₁.toSection y = 0}.Finite),
      ∑ y ∈ hZ₁.toFinset, s₁.localIndex y =
        (C.d : ℤ) * ((C.d : ℤ) - 1) -
          2 * (_root_.AlgebraicGeometry.totalNodeCount C.F : ℤ) - 2 * (C.d : ℤ) := by
  classical
  obtain ⟨P⟩ := C.exists_genericPolarFrame
  obtain ⟨s₁, hs₁_val, hs₁_shift⟩ := exists_polarOneForm_raw C P
  have hmk_MC : ∀ (v : Fin 3 → ℂ), v ≠ 0 → P.MC.1.mulVec v ≠ 0 := fun v hv h0 ↦ by
    have h1 := congrArg P.MC⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hv h1
  -- 1. Build the finite set `Z_inf` of `C.d` points on `L_∞`.
  let f_inf : Polynomial ℂ := (infMonicBivar P.F₁C).map (Polynomial.evalRingHom 0)
  have hf_inf_mon : f_inf.Monic ∧ f_inf.natDegree = C.d := by
    have hmon := infMonicBivar_monic_and_natDegree P.F₁C_isHomogeneous P.eval_010_ne_zero
    exact ⟨hmon.1.map (Polynomial.evalRingHom 0),
      (hmon.1.natDegree_map (Polynomial.evalRingHom 0)).trans hmon.2⟩
  have hf_inf_card : f_inf.roots.toFinset.card = C.d := by
    have hnodup : f_inf.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro r
      by_cases hr : r ∈ f_inf.roots
      · have h0 : f_inf.eval r = 0 := (Polynomial.mem_roots hf_inf_mon.1.ne_zero).mp hr
        have hF0 : eval ![1, r, 0] P.F₁C = 0 := by
          have hev := eval_map_infMonicBivar P.F₁C 0 r
          change f_inf.eval r = _ at hev
          rw [h0] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left (inv_ne_zero P.eval_010_ne_zero)
        have hder_ne : f_inf.derivative.eval r ≠ 0 := by
          change ((infMonicBivar P.F₁C).map (Polynomial.evalRingHom 0)).derivative.eval r ≠ 0
          rw [Polynomial.derivative_map, eval_map_infMonicBivar_derivative]
          exact mul_ne_zero (inv_ne_zero P.eval_010_ne_zero) (P.hinf_simple_F₁C r hF0)
        have hmult : f_inf.rootMultiplicity r = 1 := by
          obtain ⟨q₀, hq₀_eq, _⟩ :=
            poly_factor_rootMultiplicity hf_inf_mon.1.ne_zero r
          set k := f_inf.rootMultiplicity r
          have hk1 : 1 ≤ k := (Polynomial.rootMultiplicity_pos hf_inf_mon.1.ne_zero).mpr h0
          by_contra hk_ne
          have hk2 : 2 ≤ k := by omega
          have hd := congrArg (fun p : Polynomial ℂ ↦ p.derivative.eval r) hq₀_eq
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at hd
          simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
            sub_zero, mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
            zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0),
            mul_zero, zero_mul, add_zero] at hd
          exact hder_ne hd
        rw [Polynomial.count_roots, hmult]
      · rw [Multiset.count_eq_zero.mpr hr]; omega
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (IsAlgClosed.splits f_inf).natDegree_eq_card_roots, hf_inf_mon.2]
  have hinf_pt : ∀ r ∈ f_inf.roots.toFinset,
      ∃ q : C.SmoothLocus,
        q.1 = Projectivization.mk ℂ (P.MC.1.mulVec ![1, r, 0])
          (hmk_MC ![1, r, 0]
            (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0))) := by
    intro r hr
    have hr' : f_inf.eval r = 0 :=
      (Polynomial.mem_roots hf_inf_mon.1.ne_zero).mp (Multiset.mem_toFinset.mp hr)
    have hF0 : eval ![1, r, 0] P.F₁C = 0 := by
      have hev := eval_map_infMonicBivar P.F₁C 0 r
      change f_inf.eval r = _ at hev
      rw [hr'] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (inv_ne_zero P.eval_010_ne_zero)
    have hv_ne : (![1, r, 0] : Fin 3 → ℂ) ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0)
    have hmem : Projectivization.mk ℂ (P.MC.1.mulVec ![1, r, 0]) (hmk_MC _ hv_ne) ∈
        C.complexCurveSet := by
      rw [C.mem_complexCurveSet_mk]
      simpa [P.F₁C_eq, eval_transformPoly] using hF0
    have hnsing : Projectivization.mk ℂ (P.MC.1.mulVec ![1, r, 0]) (hmk_MC _ hv_ne) ∉
        _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      intro hsing
      have h1 := (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ _).mp hsing
      have h2 : IsSingularPoint P.F₁C ![1, r, 0] := by
        rw [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC, NodalPlaneCurve.FC_eq]
        exact h1
      exact P.hinf_simple_F₁C r hF0 (h2.2 1)
    exact ⟨⟨Projectivization.mk ℂ (P.MC.1.mulVec ![1, r, 0]) (hmk_MC _ hv_ne),
      hmem, hnsing⟩, rfl⟩
  let infMap : {r // r ∈ f_inf.roots.toFinset} → C.Normalization := fun r ↦
    TauCeti.PunctureFilling.incl C.branchMap (Classical.choose (hinf_pt r.1 r.2))
  have hinfMap_inj : Function.Injective infMap := by
    intro r₁ r₂ h
    have hq := congrArg C.resolve h
    rw [C.resolve_incl, C.resolve_incl,
      Classical.choose_spec (hinf_pt r₁.1 r₁.2),
      Classical.choose_spec (hinf_pt r₂.1 r₂.2)] at hq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hq
    have h1 := congrArg P.MC⁻¹.1.mulVec hc
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
    rw [show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul, Matrix.one_mulVec] at h1
    have hc1 : c = 1 := by simpa using congr_fun h1 0
    have hr12 : r₁.1 = r₂.1 := by simpa [hc1] using (congr_fun h1 1).symm
    exact Subtype.ext hr12
  let Z_inf : Finset C.Normalization := f_inf.roots.toFinset.attach.image infMap
  have hZ_inf_card : Z_inf.card = C.d := by
    rw [Finset.card_image_of_injective _ hinfMap_inj, Finset.card_attach, hf_inf_card]
  have hZ_inf_props : ∀ y ∈ Z_inf, s₁.toSection y = 0 ∧ s₁.localIndex y = -2 := by
    intro y hy
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨L⟩ := C.exists_localImmersion (infMap r)
    have hmk : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne =
        Projectivization.mk ℂ (P.MC.1.mulVec ![1, r.1, 0])
          (hmk_MC _ fun h ↦
            (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 0)) := by
      rw [L.hγ0_eq, C.resolve_incl, Classical.choose_spec (hinf_pt r.1 r.2)]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
    have hw2 : polarLift P L.γ 0 2 = 0 := by
      change P.MC⁻¹.1.mulVec (L.γ 0) 2 = 0
      rw [← hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul, Matrix.one_mulVec]
      simp
    exact polarOneForm_localIndex_at_inf P hs₁_shift L hw2
  -- 2. Build the finite set `S_aff` of affine points above roots of `discPoly P.F₁C C.d`.
  have hdisc_ne : discPoly P.F₁C C.d ≠ 0 := by
    have hfin_F₁C : {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
        p = Projectivization.mk ℂ v hv → IsSingularPoint P.F₁C v}.Finite := by
      let ψ : ℙ ℂ (Fin 3 → ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
        Projectivization.map (Matrix.mulVecLin P.MC.1) (by
          intro v₁ v₂ h
          have h1 := congrArg P.MC⁻¹.1.mulVec h
          simpa [Matrix.mulVec_mulVec, P.MC.inv_mul] using h1)
      have hψ_inj : Function.Injective ψ := by
        intro p₁ p₂ h
        induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
        induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
        refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, ?_⟩
        have h1 := congrArg P.MC⁻¹.1.mulVec hc
        simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, P.MC.inv_mul] using h1
      have hsub : ψ '' {p : ℙ ℂ (Fin 3 → ℂ) | ∀ (v : Fin 3 → ℂ) (hv : v ≠ 0),
          p = Projectivization.mk ℂ v hv → IsSingularPoint P.F₁C v} ⊆
          _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
        rintro _ ⟨p, hp, rfl⟩
        induction p using Projectivization.ind with | h v hv =>
        change Projectivization.mk ℂ (Matrix.mulVecLin P.MC.1 v) _ ∈
          _root_.AlgebraicGeometry.projComplexSingularSet C.F
        rw [_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF]
        have hs := hp v hv rfl
        rw [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC, NodalPlaneCurve.FC_eq] at hs
        simpa [Matrix.mulVecLin_apply] using hs
      exact (C.hfin_sing.subset hsub).of_finite_image hψ_inj.injOn
    exact discPoly_ne_zero P.F₁C_isHomogeneous P.eval_010_ne_zero hfin_F₁C
  let disc : Polynomial ℂ := discPoly P.F₁C C.d
  let S_aff : Finset (Σ _ : ℂ, ℂ) :=
    disc.roots.toFinset.sigma fun x₀ ↦
      ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).roots.toFinset
  have hS_aff_sum : ∑ p ∈ S_aff, polarBranchOrder C P p.1 p.2 = C.d * (C.d - 1) := by
    rw [Finset.sum_sigma]
    have h1 : ∑ x₀ ∈ disc.roots.toFinset,
        ∑ y₀ ∈ ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).roots.toFinset,
          polarBranchOrder C P x₀ y₀ =
        ∑ x₀ ∈ disc.roots.toFinset, disc.rootMultiplicity x₀ :=
      Finset.sum_congr rfl fun x₀ _ ↦ (discPoly_rootMultiplicity_eq C P x₀).symm
    rw [h1]
    have h2 : ∑ x₀ ∈ disc.roots.toFinset, disc.rootMultiplicity x₀ = disc.roots.card := by
      have hcnt := Finset.sum_congr rfl fun x₀ (_ : x₀ ∈ disc.roots.toFinset) ↦
        (Polynomial.count_roots (a := x₀) disc).symm
      rw [hcnt, Multiset.toFinset_sum_count_eq]
    rw [h2, ← (IsAlgClosed.splits disc).natDegree_eq_card_roots]
    exact discPoly_natDegree C.hd P.F₁C_isHomogeneous P.eval_010_ne_zero P.hinf_simple_F₁C
  let S_sing : Finset (Σ _ : ℂ, ℂ) :=
    S_aff.filter fun p ↦ IsSingularPoint P.F₁C ![p.1, p.2, 1]
  let S_ram : Finset (Σ _ : ℂ, ℂ) := S_aff.filter fun p ↦
    ¬ IsSingularPoint P.F₁C ![p.1, p.2, 1] ∧ 1 ≤ polarBranchOrder C P p.1 p.2
  have hS_split : ∑ p ∈ S_aff, polarBranchOrder C P p.1 p.2 =
      (∑ p ∈ S_sing, polarBranchOrder C P p.1 p.2) +
        (∑ p ∈ S_ram, polarBranchOrder C P p.1 p.2) := by
    have hdisj : Disjoint S_sing S_ram := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2.1 (Finset.mem_filter.mp hp1).2
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) ?_).symm
    intro p hp hnot
    by_cases hsing : IsSingularPoint P.F₁C ![p.1, p.2, 1]
    · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hsing⟩)) hnot
    · by_cases hpos : 1 ≤ polarBranchOrder C P p.1 p.2
      · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hsing, hpos⟩)) hnot
      · omega
  have hS_sing_sum : ∑ p ∈ S_sing, polarBranchOrder C P p.1 p.2 =
      2 * _root_.AlgebraicGeometry.totalNodeCount C.F := by
    have hval2 : ∑ p ∈ S_sing, polarBranchOrder C P p.1 p.2 = 2 * S_sing.card := by
      calc ∑ p ∈ S_sing, polarBranchOrder C P p.1 p.2
          = ∑ _p ∈ S_sing, 2 := Finset.sum_congr rfl fun p hp ↦
              polarBranchOrder_of_isSingular P (Finset.mem_filter.mp hp).2
        _ = 2 * S_sing.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hval2]
    congr 1
    rw [_root_.AlgebraicGeometry.totalNodeCount, Set.ncard_eq_toFinset_card _ C.hfin_sing]
    refine Finset.card_bij
      (fun p _ ↦ Projectivization.mk ℂ (P.MC.1.mulVec ![p.1, p.2, 1])
        (hmk_MC _ (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 2))))
      ?_ ?_ ?_
    · intro p hp
      rw [Set.Finite.mem_toFinset, _root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF]
      have hs := (Finset.mem_filter.mp hp).2
      rwa [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC, NodalPlaneCurve.FC_eq] at hs
    · intro p₁ _ p₂ _ h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
      have h1 := congrArg P.MC⁻¹.1.mulVec hc
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
      rw [show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul, Matrix.one_mulVec] at h1
      have hc1 : c = 1 := by simpa using congr_fun h1 2
      have hx : p₁.1 = p₂.1 := by simpa [hc1] using (congr_fun h1 0).symm
      have hy : p₁.2 = p₂.2 := by simpa [hc1] using (congr_fun h1 1).symm
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hx hy ⊢
      exact ⟨hx, hy⟩
    · intro q hq
      rw [Set.Finite.mem_toFinset] at hq
      induction q using Projectivization.ind with | h v hv =>
      let w := P.MC⁻¹.1.mulVec v
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        have h1 := congrArg P.MC.1.mulVec h0
        simp only [w, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
        rw [show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv, Matrix.one_mulVec] at h1
        exact hv h1
      have hsing_w : IsSingularPoint P.F₁C w := by
        rw [P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC]
        have hmul : P.MC.1.mulVec w = v := by
          change P.MC.1.mulVec (P.MC⁻¹.1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv,
            Matrix.one_mulVec]
        rw [hmul, NodalPlaneCurve.FC_eq]
        exact (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF v hv).mp hq
      have hw2 : w 2 ≠ 0 := by
        intro hw2_z
        have hden := polar_denom_pos P hw_ne hsing_w.1
        have hw0_ne : w 0 ≠ 0 := by
          intro h0; rw [h0, hw2_z] at hden; simp at hden
        have hsc : (![1, w 1 / w 0, 0] : Fin 3 → ℂ) = (w 0)⁻¹ • w := by
          ext k; fin_cases k <;> simp [div_eq_inv_mul, hw0_ne, hw2_z]
        have hs_inf : IsSingularPoint P.F₁C ![1, w 1 / w 0, 0] := by
          rw [hsc]
          exact (isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous
            (inv_ne_zero hw0_ne)).mpr hsing_w
        exact P.hinf_simple_F₁C (w 1 / w 0) hs_inf.1 (hs_inf.2 1)
      let x₀ : ℂ := w 0 / w 2
      let y₀ : ℂ := w 1 / w 2
      have hsc : (![x₀, y₀, 1] : Fin 3 → ℂ) = (w 2)⁻¹ • w := by
        ext k; fin_cases k
        · simp [x₀, div_eq_inv_mul]
        · simp [y₀, div_eq_inv_mul]
        · change 1 = (w 2)⁻¹ * w 2
          exact (inv_mul_cancel₀ hw2).symm
      have hsing_aff : IsSingularPoint P.F₁C ![x₀, y₀, 1] := by
        rw [hsc]
        exact (isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous
          (inv_ne_zero hw2)).mpr hsing_w
      have hy₀_mem :
          y₀ ∈ ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).roots.toFinset := by
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (P.fiber_monic_and_natDegree x₀).1.ne_zero,
          Polynomial.IsRoot.def, eval_map_monicBivar, hsing_aff.1, mul_zero]
      have hx₀_mem : x₀ ∈ disc.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hdisc_ne,
          ← Polynomial.rootMultiplicity_pos hdisc_ne]
        change 0 < (discPoly P.F₁C C.d).rootMultiplicity x₀
        rw [discPoly_rootMultiplicity_eq C P x₀]
        have hle := Finset.single_le_sum (f := fun y ↦ polarBranchOrder C P x₀ y)
          (fun _ _ ↦ Nat.zero_le _) hy₀_mem
        rw [polarBranchOrder_of_isSingular P hsing_aff] at hle
        omega
      refine ⟨⟨x₀, y₀⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_sigma.mpr ⟨hx₀_mem, hy₀_mem⟩, hsing_aff⟩, ?_⟩
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(w 2)⁻¹, ?_⟩
      rw [hsc, Matrix.mulVec_smul]
      congr 1
      symm
      change P.MC.1.mulVec (P.MC⁻¹.1.mulVec v) = v
      rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv, Matrix.one_mulVec]
  -- 3. Map `S_ram` bijectively to the smooth affine zeros `Z_ram` of `s₁`.
  have hram_pt : ∀ p ∈ S_ram,
      ∃ q : C.SmoothLocus,
        q.1 = Projectivization.mk ℂ (P.MC.1.mulVec ![p.1, p.2, 1])
          (hmk_MC _ fun h ↦
            (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 2)) := by
    intro p hp
    obtain ⟨hp_aff, hnsing, _⟩ := Finset.mem_filter.mp hp
    have hy_mem := (Finset.mem_sigma.mp hp_aff).2
    have hF0 : eval ![p.1, p.2, 1] P.F₁C = 0 := by
      have hr := (Polynomial.mem_roots (P.fiber_monic_and_natDegree p.1).1.ne_zero).mp
        (Multiset.mem_toFinset.mp hy_mem)
      rw [Polynomial.IsRoot.def, eval_map_monicBivar] at hr
      exact (mul_eq_zero.mp hr).resolve_left (inv_ne_zero P.eval_010_ne_zero)
    have hv_ne : (![p.1, p.2, 1] : Fin 3 → ℂ) ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 2)
    have hmem : Projectivization.mk ℂ (P.MC.1.mulVec ![p.1, p.2, 1]) (hmk_MC _ hv_ne) ∈
        C.complexCurveSet := by
      rw [C.mem_complexCurveSet_mk]
      simpa [P.F₁C_eq, eval_transformPoly] using hF0
    have hns : Projectivization.mk ℂ (P.MC.1.mulVec ![p.1, p.2, 1]) (hmk_MC _ hv_ne) ∉
        _root_.AlgebraicGeometry.projComplexSingularSet C.F := by
      intro hs
      have h1 := (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _ _).mp hs
      rw [← NodalPlaneCurve.FC_eq, ← isSingularPoint_transformPoly_iff P.MC C.FC,
        ← P.F₁C_eq] at h1
      exact hnsing h1
    exact ⟨⟨Projectivization.mk ℂ (P.MC.1.mulVec ![p.1, p.2, 1]) (hmk_MC _ hv_ne),
      hmem, hns⟩, rfl⟩
  let ramMap : {p // p ∈ S_ram} → C.Normalization := fun p ↦
    TauCeti.PunctureFilling.incl C.branchMap (Classical.choose (hram_pt p.1 p.2))
  have hramMap_inj : Function.Injective ramMap := by
    intro p₁ p₂ h
    have hq := congrArg C.resolve h
    rw [C.resolve_incl, C.resolve_incl,
      Classical.choose_spec (hram_pt p₁.1 p₁.2),
      Classical.choose_spec (hram_pt p₂.1 p₂.2)] at hq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hq
    have h1 := congrArg P.MC⁻¹.1.mulVec hc
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
    rw [show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul, Matrix.one_mulVec] at h1
    have hc1 : c = 1 := by simpa using congr_fun h1 2
    have hx : p₁.1.1 = p₂.1.1 := by simpa [hc1] using (congr_fun h1 0).symm
    have hy : p₁.1.2 = p₂.1.2 := by simpa [hc1] using (congr_fun h1 1).symm
    exact Subtype.ext (Sigma.ext hx (heq_of_eq hy))
  let Z_ram : Finset C.Normalization := S_ram.attach.image ramMap
  have hZ_ram_props : ∀ p : {p // p ∈ S_ram},
      s₁.toSection (ramMap p) = 0 ∧
        s₁.localIndex (ramMap p) = (polarBranchOrder C P p.1.1 p.1.2 : ℤ) := by
    intro p
    obtain ⟨L⟩ := C.exists_localImmersion (ramMap p)
    have hmk : Projectivization.mk ℂ (L.γ 0) L.hγ0_ne =
        Projectivization.mk ℂ (P.MC.1.mulVec ![p.1.1, p.1.2, 1])
          (hmk_MC _ fun h ↦
            (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h 2)) := by
      rw [L.hγ0_eq, C.resolve_incl, Classical.choose_spec (hram_pt p.1 p.2)]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
    have hc_ne : c ≠ 0 := fun h ↦ L.hγ0_ne (by simpa [h] using hc.symm)
    have hw_eq : polarLift P L.γ 0 = c • ![p.1.1, p.1.2, 1] := by
      change P.MC⁻¹.1.mulVec (L.γ 0) = _
      rw [← hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul, Matrix.one_mulVec]
    have hw2 : polarLift P L.γ 0 2 ≠ 0 := by simp [hw_eq, hc_ne]
    have hx0 : polarLift P L.γ 0 0 / polarLift P L.γ 0 2 = p.1.1 := by
      simp [hw_eq, hc_ne]
    have hy0 : polarLift P L.γ 0 1 / polarLift P L.γ 0 2 = p.1.2 := by
      simp [hw_eq, hc_ne]
    have hloc := polarOneForm_localIndex_smooth_affine P hs₁_shift L hw2
    dsimp only at hloc
    rw [hx0, hy0] at hloc
    exact ⟨hloc.1.mpr (Finset.mem_filter.mp p.2).2.2, hloc.2⟩
  -- 4. `Z_inf` and `Z_ram` are disjoint, and `Z_inf ∪ Z_ram = {y | s₁.toSection y = 0}`.
  have hdisj_Z : Disjoint Z_inf Z_ram := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨p, -, hp_eq⟩ := Finset.mem_image.mp hy2
    have hq := congrArg C.resolve hp_eq
    rw [C.resolve_incl, C.resolve_incl,
      Classical.choose_spec (hram_pt p.1 p.2), Classical.choose_spec (hinf_pt r.1 r.2)] at hq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hq
    have h1 := congrArg P.MC⁻¹.1.mulVec hc
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
    rw [show P.MC⁻¹.1 * P.MC.1 = 1 from P.MC.inv_mul, Matrix.one_mulVec] at h1
    have h2 := congr_fun h1 2
    simp at h2
  have hZ_eq :
      {y : C.Normalization | s₁.toSection y = 0} = (Z_inf ∪ Z_ram : Set C.Normalization) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe]
    constructor
    · intro hy0
      induction y using TauCeti.PunctureFilling.induction with
      | center i =>
        exact absurd hy0 (polarOneForm_ne_zero_at_node P hs₁_val i).1
      | incl q =>
        obtain ⟨L⟩ := C.exists_localImmersion (TauCeti.PunctureFilling.incl C.branchMap q)
        let w := polarLift P L.γ 0
        obtain ⟨_, hw0_ne, hF₁_ev, hden, _⟩ := polar_lift_props P L
        by_cases hw2 : w 2 = 0
        · left
          have hw0_ne0 : w 0 ≠ 0 := by
            intro h0
            have hden' : 0 < ‖w 0‖ ^ 2 + ‖w 2‖ ^ 2 := hden
            rw [h0, hw2] at hden'; simp at hden'
          let r : ℂ := w 1 / w 0
          have hsc : (![1, r, 0] : Fin 3 → ℂ) = (w 0)⁻¹ • w := by
            ext k; fin_cases k
            · change 1 = (w 0)⁻¹ * w 0
              exact (inv_mul_cancel₀ hw0_ne0).symm
            · simp [r, div_eq_inv_mul]
            · simp [hw2]
          have hF0 : eval ![1, r, 0] P.F₁C = 0 := by
            rw [hsc, isHomogeneous_eval_smul P.F₁C_isHomogeneous,
              hF₁_ev.self_of_nhds, mul_zero]
          have hr_mem : r ∈ f_inf.roots.toFinset := by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_inf_mon.1.ne_zero]
            change ((infMonicBivar P.F₁C).map (Polynomial.evalRingHom 0)).eval r = 0
            rw [eval_map_infMonicBivar, hF0, mul_zero]
          refine Finset.mem_image.mpr ⟨⟨r, hr_mem⟩, Finset.mem_attach _ _, ?_⟩
          refine congrArg (TauCeti.PunctureFilling.incl C.branchMap) (Subtype.ext ?_)
          rw [Classical.choose_spec (hinf_pt r hr_mem), ← C.resolve_incl q, ← L.hγ0_eq]
          refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(w 0)⁻¹, ?_⟩
          rw [hsc, Matrix.mulVec_smul]
          congr 1
          symm
          change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ 0)) = L.γ 0
          rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv,
            Matrix.one_mulVec]
        · right
          let x₀ : ℂ := w 0 / w 2
          let y₀ : ℂ := w 1 / w 2
          have hloc := polarOneForm_localIndex_smooth_affine P hs₁_shift L hw2
          have hord_pos : 1 ≤ polarBranchOrder C P x₀ y₀ := hloc.1.mp hy0
          have hsc : (![x₀, y₀, 1] : Fin 3 → ℂ) = (w 2)⁻¹ • w := by
            ext k; fin_cases k
            · simp [x₀, div_eq_inv_mul]
            · simp [y₀, div_eq_inv_mul]
            · change 1 = (w 2)⁻¹ * w 2
              exact (inv_mul_cancel₀ hw2).symm
          have hF0 : eval ![x₀, y₀, 1] P.F₁C = 0 := by
            rw [hsc, isHomogeneous_eval_smul P.F₁C_isHomogeneous,
              hF₁_ev.self_of_nhds, mul_zero]
          have hnsing : ¬ IsSingularPoint P.F₁C ![x₀, y₀, 1] := by
            intro hs
            rw [hsc, isSingularPoint_smul_of_isHomogeneous P.F₁C_isHomogeneous (inv_ne_zero hw2),
              P.F₁C_eq, isSingularPoint_transformPoly_iff P.MC C.FC] at hs
            have hmul : P.MC.1.mulVec w = L.γ 0 := by
              change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ 0)) = L.γ 0
              rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv,
                Matrix.one_mulVec]
            rw [hmul, NodalPlaneCurve.FC_eq] at hs
            have hmem := (_root_.AlgebraicGeometry.mem_projComplexSingularSet_mk C.hF _
              L.hγ0_ne).mpr hs
            rw [L.hγ0_eq, C.resolve_incl q] at hmem
            exact q.2.2 hmem
          have hy₀_mem :
              y₀ ∈ ((monicBivar P.F₁C).map (Polynomial.evalRingHom x₀)).roots.toFinset := by
            rw [Multiset.mem_toFinset,
              Polynomial.mem_roots (P.fiber_monic_and_natDegree x₀).1.ne_zero,
              Polynomial.IsRoot.def, eval_map_monicBivar, hF0, mul_zero]
          have hx₀_mem : x₀ ∈ disc.roots.toFinset := by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hdisc_ne,
              ← Polynomial.rootMultiplicity_pos hdisc_ne]
            change 0 < (discPoly P.F₁C C.d).rootMultiplicity x₀
            rw [discPoly_rootMultiplicity_eq C P x₀]
            have hle := Finset.single_le_sum (f := fun y ↦ polarBranchOrder C P x₀ y)
              (fun _ _ ↦ Nat.zero_le _) hy₀_mem
            omega
          have hp_mem : (⟨x₀, y₀⟩ : Σ _ : ℂ, ℂ) ∈ S_ram :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_sigma.mpr ⟨hx₀_mem, hy₀_mem⟩, hnsing, hord_pos⟩
          refine Finset.mem_image.mpr
            ⟨⟨⟨x₀, y₀⟩, hp_mem⟩, Finset.mem_attach _ _, ?_⟩
          refine congrArg (TauCeti.PunctureFilling.incl C.branchMap) (Subtype.ext ?_)
          rw [Classical.choose_spec (hram_pt ⟨x₀, y₀⟩ hp_mem),
            ← C.resolve_incl q, ← L.hγ0_eq]
          refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(w 2)⁻¹, ?_⟩
          rw [hsc, Matrix.mulVec_smul]
          congr 1
          symm
          change P.MC.1.mulVec (P.MC⁻¹.1.mulVec (L.γ 0)) = L.γ 0
          rw [Matrix.mulVec_mulVec, show P.MC.1 * P.MC⁻¹.1 = 1 from P.MC.mul_inv,
            Matrix.one_mulVec]
    · rintro (hy | hy)
      · exact (hZ_inf_props y hy).1
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
        exact (hZ_ram_props p).1
  have hZ₁ : {y : C.Normalization | s₁.toSection y = 0}.Finite := by
    rw [hZ_eq, ← Finset.coe_union]; exact (Z_inf ∪ Z_ram).finite_toSet
  refine ⟨s₁, hZ₁, ?_⟩
  have htoFinset : hZ₁.toFinset = Z_inf ∪ Z_ram := by
    ext y; simp [hZ_eq]
  rw [htoFinset, Finset.sum_union hdisj_Z]
  have hsum_inf : ∑ y ∈ Z_inf, s₁.localIndex y = -2 * (C.d : ℤ) := by
    calc ∑ y ∈ Z_inf, s₁.localIndex y
        = ∑ _y ∈ Z_inf, (-2 : ℤ) := Finset.sum_congr rfl fun y hy ↦ (hZ_inf_props y hy).2
      _ = (Z_inf.card : ℤ) * (-2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = -2 * (C.d : ℤ) := by rw [hZ_inf_card]; ring
  have hsum_ram : ∑ y ∈ Z_ram, s₁.localIndex y =
      ((∑ p ∈ S_ram, polarBranchOrder C P p.1 p.2 : ℕ) : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hramMap_inj h)]
    calc ∑ p ∈ S_ram.attach, s₁.localIndex (ramMap p)
        = ∑ p ∈ S_ram.attach, (polarBranchOrder C P p.1.1 p.1.2 : ℤ) :=
          Finset.sum_congr rfl fun p _ ↦ (hZ_ram_props p).2
      _ = ∑ p ∈ S_ram, (polarBranchOrder C P p.1 p.2 : ℤ) :=
          Finset.sum_attach S_ram (fun p ↦ (polarBranchOrder C P p.1 p.2 : ℤ))
      _ = ((∑ p ∈ S_ram, polarBranchOrder C P p.1 p.2 : ℕ) : ℤ) := by push_cast; rfl
  rw [hsum_inf, hsum_ram]
  have hnat : C.d * (C.d - 1) =
      2 * _root_.AlgebraicGeometry.totalNodeCount C.F +
        ∑ p ∈ S_ram, polarBranchOrder C P p.1 p.2 := by
    rw [← hS_aff_sum, hS_split, hS_sing_sum]
  have hd1 : 1 ≤ C.d := by have := C.hd; omega
  have hint : (C.d : ℤ) * ((C.d : ℤ) - 1) =
      2 * (_root_.AlgebraicGeometry.totalNodeCount C.F : ℤ) +
        ((∑ p ∈ S_ram, polarBranchOrder C P p.1 p.2 : ℕ) : ℤ) := by
    have hcast : ((C.d * (C.d - 1) : ℕ) : ℤ) =
        ((2 * _root_.AlgebraicGeometry.totalNodeCount C.F +
          ∑ p ∈ S_ram, polarBranchOrder C P p.1 p.2 : ℕ) : ℤ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hd1] using hcast
  linarith

end PaperLib.AlgebraicGeometry.Real.KleinSchuh
