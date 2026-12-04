/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesChartCommutator

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Second-Order Chart Derivative Comparison on Small-Slope Boundary Patches

This internal helper module establishes the second-order small-slope chart comparison lemma used
by `PaperLib.Analysis.EllipticBoundarySystems.StokesPressureCommutator`: on a small-slope $C^k$
($k \ge 2$) boundary chart patch `pt`, the flattened second directional derivatives
`D_α D_β (θ_fl · v_fl)` on the half-space approximate the pushed-forward domain second derivatives
`θ · ∂_α^Ω ∂_β^Ω v` in `L²` up to `η_s (2 + η_s)` times the `θ`-weighted `W^{2,2}` Hessian norm
plus a lower-order `W^{1,2}` error.

## Main declarations

* `TauCeti.PDE.chartFrameBasis`
* `TauCeti.PDE.chartFrameBasis_apply`
* `TauCeti.PDE.secondDeriv_patch_error_bound`
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace TauCeti.PDE

section PatchSecondDeriv

private lemma shearGrad_neg_shearGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (g : WithLp 2 (ℝ × E)) : shearGrad (-v) (shearGrad v g) = g := by
  apply WithLp.ofLp_injective 2
  ext
  · simp [fst_shearGrad]
  · simp [fst_shearGrad, snd_shearGrad]

/-- The orthonormal basis of `ℝ^d` induced by the chart affine isometry `g`. -/
def chartFrameBasis {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    OrthonormalBasis (Option (Fin (d - 1))) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)).map g.linearIsometryEquiv.symm

/-- `chartFrameBasis g α` agrees with `chartFrame g α`. -/
theorem chartFrameBasis_apply {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (α : Option (Fin (d - 1))) :
    chartFrameBasis g α = chartFrame g α := by
  rw [chartFrameBasis, OrthonormalBasis.map_apply, chartFrame_apply]

private lemma norm_gradient_firstOrder_wkpLineDeriv_ae_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} (v : F) (u : Wkp (volume : Measure F) Ω 2 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set F),
      ‖W1p.gradient (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 v u)) x‖ ≤
        ‖v‖ * ‖Wkp.iteratedGradient 1 u x‖ := by
  let b := stdOrthonormalBasis ℝ F
  let g : W1p volume Ω 2 := Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 v u)
  have hg_eq : (g : Wkp volume Ω 2 1) = wkpLineDerivL (Ω := Ω) 1 v u := Wkp.firstOrder_zero _
  have hall : ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set F),
      ⟪W1p.gradient g x, b i⟫_ℝ = ⟪Wkp.iteratedGradient 1 u x (b i), v⟫_ℝ := fun i ↦ by
    have h1 := wkpLineDerivL_zero_ae (Ω := Ω) (b i) (wkpLineDerivL (Ω := Ω) 1 v u)
    have h2 := value_wkpLineDerivL_zero_one_ae (Ω := Ω) (b i) v u
    filter_upwards [h1, h2] with x hx1 hx2
    rw [Wkp.value_zero] at hx2
    rw [hg_eq]
    exact hx1.symm.trans hx2
  filter_upwards [ae_all_iff.2 hall] with x hx
  have hinner : ∀ w : F, ⟪W1p.gradient g x, w⟫_ℝ = ⟪Wkp.iteratedGradient 1 u x w, v⟫_ℝ := fun w ↦ by
    conv_lhs => rw [← b.sum_repr' w]
    conv_rhs => rw [← b.sum_repr' w]
    simp_rw [map_sum, map_smul, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (hx i)
  have hsq : ‖W1p.gradient g x‖ ^ 2 ≤
      (‖v‖ * ‖Wkp.iteratedGradient 1 u x‖) * ‖W1p.gradient g x‖ := by
    rw [← real_inner_self_eq_norm_sq, hinner (W1p.gradient g x)]
    calc ⟪Wkp.iteratedGradient 1 u x (W1p.gradient g x), v⟫_ℝ
        ≤ ‖Wkp.iteratedGradient 1 u x (W1p.gradient g x)‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (‖Wkp.iteratedGradient 1 u x‖ * ‖W1p.gradient g x‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((Wkp.iteratedGradient 1 u x).le_opNorm _) (norm_nonneg _)
      _ = (‖v‖ * ‖Wkp.iteratedGradient 1 u x‖) * ‖W1p.gradient g x‖ := by ring
  by_cases h0 : ‖W1p.gradient g x‖ = 0
  · rw [h0]; positivity
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma norm_value_wkpLineDeriv_le_firstOrder {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {w : F} (hw : ‖w‖ = 1) (u : Wkp (volume : Measure F) Ω 2 2) :
    ‖Wkp.value 0 (Wkp.lowerOrder 0 (wkpLineDerivL (Ω := Ω) 1 w u))‖ ≤
      ‖Wkp.firstOrder 1 u‖ := by
  have hle : ‖Wkp.value 0 (Wkp.lowerOrder 0 (wkpLineDerivL (Ω := Ω) 1 w u))‖ ≤
      ‖W1p.gradient (Wkp.firstOrder 1 u)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [value_wkpLineDerivL_eq_inner_gradient (Ω := Ω) 1 w u] with x hx
    rw [← Wkp.value_succ 0 (wkpLineDerivL (Ω := Ω) 1 w u), hx, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hw, mul_one])
  exact hle.trans (W1p.norm_gradient_le _)

private lemma norm_value_firstOrder_wkpLineDeriv_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {w : F} (hw : ‖w‖ = 1) (u : Wkp (volume : Measure F) Ω 2 2) :
    ‖W1p.value (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 w u))‖ ≤ ‖Wkp.firstOrder 1 u‖ := by
  rw [Wkp.value_firstOrder, Wkp.value_succ 0]
  exact norm_value_wkpLineDeriv_le_firstOrder hw u

private lemma norm_value_wkpLineDeriv_lowerOrder_le_firstOrder {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {w : F} (hw : ‖w‖ = 1) (u : Wkp (volume : Measure F) Ω 2 2) :
    ‖Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 w (Wkp.lowerOrder 1 u))‖ ≤
      ‖Wkp.firstOrder 1 u‖ := by
  have hlo : (Wkp.lowerOrder 1 u : W1p volume Ω 2) = Wkp.firstOrder 1 u :=
    W1p.ext_value (by rw [Wkp.value_lowerOrder_one, Wkp.value_firstOrder])
  have hle : ‖Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 w (Wkp.lowerOrder 1 u))‖ ≤
      ‖W1p.gradient (Wkp.firstOrder 1 u)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [wkpLineDerivL_zero_ae (Ω := Ω) w (Wkp.lowerOrder 1 u)] with x hx
    rw [Wkp.value_zero, hx, hlo, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hw, mul_one])
  exact hle.trans (W1p.norm_gradient_le _)

private lemma norm_value_wkpBoundedSMulL_zero_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {ψ : F → ℝ} (hψ : IsBoundedContDiff 0 ψ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, |ψ z| ≤ M) (w : Wkp (volume : Measure F) Ω 2 0) :
    ‖Wkp.value 0 (wkpBoundedSMulL (Ω := Ω) 0 hψ w)‖ ≤ M * ‖Wkp.value 0 w‖ := by
  have hsm : ‖M • Wkp.value 0 w‖ = M * ‖Wkp.value 0 w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hM]
  rw [← hsm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [value_wkpBoundedSMulL_ae (Ω := Ω) 0 hψ w, Lp.coeFn_smul M (Wkp.value 0 w)]
    with z h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)

/-- Step 1 of the second-order patch comparison: product rule splitting
`D_α D_β (θ_fl v_fl) = θ_fl D_α D_β v_fl + rem_θ` with `‖rem_θ‖ ≤ C_θ ‖Wkp.firstOrder 1 v_fl‖`. -/
private lemma secondDeriv_wkpBoundedSMulL_decomp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Fintype ι] (e_H : OrthonormalBasis ι ℝ F) {H : Opens F}
    {θ_fl : F → ℝ} (hθ_fl_2 : IsBoundedContDiff 2 θ_fl) :
    ∃ C_θ : ℝ, 0 ≤ C_θ ∧
      ∀ (v_fl : Wkp (volume : Measure F) H 2 2) (α β : ι),
        ‖Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H α)
            (wkpLineDerivL (Ω := H) 1 (e_H β)
              (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 v_fl))) -
          Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0
            (hθ_fl_2.of_le (Nat.zero_le 2))
            (wkpLineDerivL (Ω := H) 0 (e_H α)
              (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl)))‖ ≤
          C_θ * ‖Wkp.firstOrder 1 v_fl‖ := by
  choose M₁ hM₁ using fun α : ι ↦ (hθ_fl_2.deriv (e_H α)).bounded
  choose M₂ hM₂ using fun α β : ι ↦ ((hθ_fl_2.deriv (e_H β)).deriv (e_H α)).bounded
  let B₁ : ℝ := ∑ α : ι, max (M₁ α) 0
  let B₂ : ℝ := ∑ α : ι, ∑ β : ι, max (M₂ α β) 0
  have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hB₂_nn : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hB₁ : ∀ α z, |fderiv ℝ θ_fl z (e_H α)| ≤ B₁ := fun α z ↦
    ((hM₁ α z).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ α))
  have hB₂ : ∀ α β z, |fderiv ℝ (fun w ↦ fderiv ℝ θ_fl w (e_H β)) z (e_H α)| ≤ B₂ := fun α β z ↦
    ((hM₂ α β z).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ β)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ α)))
  refine ⟨2 * B₁ + B₂, by positivity, fun v_fl α β ↦ ?_⟩
  let hθ_fl_1 := hθ_fl_2.of_le (Nat.le_succ 1)
  have hdiff : Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H α)
        (wkpLineDerivL (Ω := H) 1 (e_H β) (wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 v_fl))) -
      Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0 (hθ_fl_2.of_le (Nat.zero_le 2))
        (wkpLineDerivL (Ω := H) 0 (e_H α) (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl))) =
      Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0 (hθ_fl_1.deriv (e_H α))
        (Wkp.lowerOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl))) +
      Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0 ((hθ_fl_2.deriv (e_H β)).of_le (Nat.zero_le 1))
        (wkpLineDerivL (Ω := H) 0 (e_H α) (Wkp.lowerOrder 1 v_fl))) +
      Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0 ((hθ_fl_2.deriv (e_H β)).deriv (e_H α))
        (Wkp.lowerOrder 0 (Wkp.lowerOrder 1 v_fl))) := by
    rw [wkpLineDerivL_wkpBoundedSMulL 1 hθ_fl_2 (e_H β) v_fl, map_add,
      wkpLineDerivL_wkpBoundedSMulL 0 hθ_fl_1 (e_H α),
      wkpLineDerivL_wkpBoundedSMulL 0 (hθ_fl_2.deriv (e_H β)) (e_H α)]
    simp only [← Wkp.valueL_apply, map_add]
    abel
  rw [hdiff]
  have h1 := (norm_value_wkpBoundedSMulL_zero_le (hθ_fl_1.deriv (e_H α)) hB₁_nn (hB₁ α) _).trans
    (mul_le_mul_of_nonneg_left (norm_value_wkpLineDeriv_le_firstOrder (e_H.orthonormal.1 β) v_fl)
      hB₁_nn)
  have h2 := (norm_value_wkpBoundedSMulL_zero_le ((hθ_fl_2.deriv (e_H β)).of_le (Nat.zero_le 1))
    hB₁_nn (hB₁ β) _).trans
    (mul_le_mul_of_nonneg_left
      (norm_value_wkpLineDeriv_lowerOrder_le_firstOrder (e_H.orthonormal.1 α) v_fl) hB₁_nn)
  have h3 : ‖Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0 ((hθ_fl_2.deriv (e_H β)).deriv (e_H α))
      (Wkp.lowerOrder 0 (Wkp.lowerOrder 1 v_fl)))‖ ≤ B₂ * ‖Wkp.firstOrder 1 v_fl‖ := by
    refine (norm_value_wkpBoundedSMulL_zero_le ((hθ_fl_2.deriv (e_H β)).deriv (e_H α))
      hB₂_nn (hB₂ α β) _).trans (mul_le_mul_of_nonneg_left ?_ hB₂_nn)
    rw [← Wkp.value_succ 0, Wkp.value_one, Wkp.value_lowerOrder_one, ← Wkp.value_firstOrder]
    exact W1p.norm_value_le _
  calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + _ := norm_add_le _ _
    _ ≤ _ + _ + _ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ B₁ * ‖Wkp.firstOrder 1 v_fl‖ + B₁ * ‖Wkp.firstOrder 1 v_fl‖ +
          B₂ * ‖Wkp.firstOrder 1 v_fl‖ := by gcongr
    _ = (2 * B₁ + B₂) * ‖Wkp.firstOrder 1 v_fl‖ := by ring

private lemma w1pBoundedSMulL_eq_sub_on_tsupport {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {θ ψ : F → ℝ} (hθ : IsBoundedContDiff 1 θ) (hψ : IsBoundedContDiff 1 ψ)
    {W₁ : Set F} (htsupp : tsupport θ ⊆ W₁) {w₁ w₂ w₃ : W1p (volume : Measure F) Ω 2}
    (hcongr : ∀ᵐ z ∂volume.restrict (Ω : Set F), z ∈ W₁ →
      W1p.value w₁ z = W1p.value w₂ z - ψ z * W1p.value w₃ z) :
    w1pBoundedSMulL (Ω := Ω) hθ w₁ =
      w1pBoundedSMulL (Ω := Ω) hθ w₂ -
        w1pBoundedSMulL (Ω := Ω) hθ (w1pBoundedSMulL (Ω := Ω) hψ w₃) := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pBoundedSMulL_ae (Ω := Ω) hθ w₁, W1p.value_sub_ae
      (w1pBoundedSMulL (Ω := Ω) hθ w₂)
      (w1pBoundedSMulL (Ω := Ω) hθ (w1pBoundedSMulL (Ω := Ω) hψ w₃)),
    value_w1pBoundedSMulL_ae (Ω := Ω) hθ w₂,
    value_w1pBoundedSMulL_ae (Ω := Ω) hθ (w1pBoundedSMulL (Ω := Ω) hψ w₃),
    value_w1pBoundedSMulL_ae (Ω := Ω) hψ w₃, hcongr] with z h1 hsub h2 h3 hψv hc
  rw [h1, hsub, Pi.sub_apply, h2, h3, hψv]
  by_cases hz : z ∈ tsupport θ
  · rw [hc (htsupp hz)]; ring
  · have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [hθ0, zero_mul, zero_mul, zero_mul, sub_zero]

private lemma gradient_w1pBoundedSMulL_eq_sub_on_tsupport {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens F} {θ ψ : F → ℝ} (hθ : IsBoundedContDiff 1 θ) (hψ : IsBoundedContDiff 1 ψ)
    {W₁ : Set F} (htsupp : tsupport θ ⊆ W₁) {w₁ w₂ w₃ : W1p (volume : Measure F) Ω 2}
    (hcongr : ∀ᵐ z ∂volume.restrict (Ω : Set F), z ∈ W₁ →
      W1p.value w₁ z = W1p.value w₂ z - ψ z * W1p.value w₃ z) :
    ∀ᵐ z ∂volume.restrict (Ω : Set F), z ∈ W₁ →
      θ z • W1p.gradient w₂ z =
        θ z • W1p.gradient w₁ z + ψ z • (θ z • W1p.gradient w₃ z) +
          (θ z * W1p.value w₃ z) • _root_.gradient ψ z := by
  have hB : w1pBoundedSMulL (Ω := Ω) hθ w₁ =
      w1pBoundedSMulL (Ω := Ω) hθ w₂ -
        w1pBoundedSMulL (Ω := Ω) hθ (w1pBoundedSMulL (Ω := Ω) hψ w₃) :=
    w1pBoundedSMulL_eq_sub_on_tsupport hθ hψ htsupp hcongr
  have hg_eq : W1p.gradient (w1pBoundedSMulL (Ω := Ω) hθ w₁) =
      W1p.gradient (w1pBoundedSMulL (Ω := Ω) hθ w₂) -
        W1p.gradient (w1pBoundedSMulL (Ω := Ω) hθ (w1pBoundedSMulL (Ω := Ω) hψ w₃)) := by
    have h := congrArg (W1p.gradientL (Omega := Ω) (p := 2)) hB
    rw [map_sub] at h
    simpa only [W1p.gradientL_apply] using h
  have hsub_ae := Lp.coeFn_sub (W1p.gradient (w1pBoundedSMulL (Ω := Ω) hθ w₂))
    (W1p.gradient (w1pBoundedSMulL (Ω := Ω) hθ (w1pBoundedSMulL (Ω := Ω) hψ w₃)))
  rw [← hg_eq] at hsub_ae
  filter_upwards [gradient_w1pBoundedSMulL_ae (Ω := Ω) hθ w₁, hsub_ae,
    gradient_w1pBoundedSMulL_ae (Ω := Ω) hθ w₂,
    gradient_w1pBoundedSMulL_ae (Ω := Ω) hθ (w1pBoundedSMulL (Ω := Ω) hψ w₃),
    value_w1pBoundedSMulL_ae (Ω := Ω) hψ w₃,
    gradient_w1pBoundedSMulL_ae (Ω := Ω) hψ w₃, hcongr]
    with z hg1 hsub hD1 hD2 hvψ hgψ hA hzW₁
  have h12 : θ z • W1p.gradient w₁ z + W1p.value w₁ z • _root_.gradient θ z =
    (θ z • W1p.gradient w₂ z + W1p.value w₂ z • _root_.gradient θ z) -
    (θ z • (ψ z • W1p.gradient w₃ z + W1p.value w₃ z • _root_.gradient ψ z) +
      (ψ z * W1p.value w₃ z) • _root_.gradient θ z) := by
    rw [← hg1, hsub, Pi.sub_apply, hD1, hD2, hvψ, hgψ]
  rw [hA hzW₁, sub_smul, smul_add, smul_comm (θ z), smul_smul, smul_smul] at h12
  rw [← sub_eq_zero] at h12 ⊢
  rw [← neg_eq_zero, smul_smul, ← h12]
  abel

private lemma chart_pushforward_measurePreserving {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω) :
    MeasurePreserving (fun z ↦ pt.e.symm
        ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))
      (volume.restrict (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _)) := by
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace pt.hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving pt.e.symm
      (volume.restrict (normalEpigraph ⟨pt.psiLoc, pt.hchart.lipschitzWith.continuous⟩ : Set _))
      (volume.restrict (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _)) :=
    (coe_normalEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous) ▸
      pt.e.symm.measurePreserving.restrict_preimage
        (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous).isOpen.measurableSet
  exact hmp_g.comp hmp_fl

private lemma chart_secondOrder_value_claimA {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (v : Wkp volume Ω 2 2)
    (v_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hv_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 v_fl z = (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x)
        (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) :
    ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z) ∈ pt.W₁ →
      W1p.value (chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
          pt.hη₂_supp (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e none) v))) z =
        W1p.value (Wkp.firstOrder 0 (wkpLineDerivL
          (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 1
          (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) none) v_fl)) z ∧
      ∀ j : Fin (d - 1),
        W1p.value (chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad
            pt.hη₂_supp (Wkp.firstOrder 0
              (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e (some j)) v))) z =
          W1p.value (Wkp.firstOrder 0 (wkpLineDerivL
            (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 1
            (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (some j)) v_fl)) z -
          ⟪_root_.gradient pt.psiLoc z.snd,
            EuclideanSpace.basisFun (Fin (d - 1)) ℝ j⟫_ℝ *
            W1p.value (Wkp.firstOrder 0 (wkpLineDerivL
              (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 1
              (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) none) v_fl)) z := by
  let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  let e_H := halfSpaceBasis b
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict (H : Set _)
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have hψ_cd2 : ContDiff ℝ ((k - 2) + 2 : ℕ) pt.psiLoc :=
    pt.hψ_cd.of_le (by exact_mod_cast (show (k - 2) + 2 ≤ k by omega))
  let g_Ω : Option (Fin (d - 1)) → W1p volume Ω 2 := fun o ↦
    Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e o) v)
  let D_H : Option (Fin (d - 1)) → W1p volume H 2 := fun o ↦
    Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H o) v_fl)
  let g_fl : Option (Fin (d - 1)) → W1p volume H 2 := fun o ↦
    chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp (g_Ω o)
  have hfo_eq := firstOrder_one_eq_chartForwardLocalizeL_patch pt v v_fl hv_fl_ae
  have hgrad_v_on := hfo_eq ▸ gradient_chartForwardLocalizeL_on_ae hψ_cd2 pt.hchart pt.η₂ pt.hη₂_cd
    pt.hM₂ pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp pt.hW₁_open pt.hη₂_one (Wkp.firstOrder 1 v)
  have hpull_ae : ∀ {P : EuclideanSpace ℝ (Fin d) → Prop}, (∀ᵐ x ∂μΩ, P x) →
      ∀ᵐ z ∂μH, pt.e.symm (fl.symm z) ∈ (Ω : Set _) → P (pt.e.symm (fl.symm z)) := fun hP ↦
    (chart_pushforward_measurePreserving pt).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hP))
  have hD_ae : ∀ o, (W1p.value (D_H o) : _ → ℝ) =ᵐ[μH]
      fun z ↦ ⟪W1p.gradient (Wkp.firstOrder 1 v_fl) z, e_H o⟫_ℝ := fun o ↦ by
    filter_upwards [value_wkpLineDerivL_eq_inner_gradient (Ω := H) 1 (e_H o) v_fl] with z hz
    rwa [Wkp.value_firstOrder]
  have hgΩ_ae : ∀ o, (W1p.value (g_Ω o) : _ → ℝ) =ᵐ[μΩ]
      fun x ↦ ⟪W1p.gradient (Wkp.firstOrder 1 v) x, chartFrame pt.e o⟫_ℝ := fun o ↦ by
    filter_upwards [value_wkpLineDerivL_eq_inner_gradient (Ω := Ω) 1 (chartFrame pt.e o) v]
      with x hx
    rwa [Wkp.value_firstOrder]
  filter_upwards [hgrad_v_on, ae_all_iff.2 hD_ae,
    ae_all_iff.2 fun o ↦ value_chartForwardLocalizeL_ae pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂
      pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp (g_Ω o),
    ae_all_iff.2 fun o ↦ hpull_ae (hgΩ_ae o), ae_restrict_mem H.isOpen.measurableSet]
    with z hgv hD hgfl hgΩ hzH hxW₁
  have hxU : pt.e.symm (fl.symm z) ∈
      (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) := by
    rw [coe_chartEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous, Set.mem_preimage,
      pt.e.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
    simp only [ContinuousMap.coe_mk]
    have hz0 : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
    change pt.psiLoc z.snd < z.fst + pt.psiLoc z.snd; linarith
  have hη1 : pt.η₂ (pt.e.symm (fl.symm z)) = 1 := pt.hη₂_one _ hxW₁
  have hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _) :=
    mem_omega_of_mem_chartEpigraph_tsupport pt.hchart pt.hη₂_supp hxU
      (subset_tsupport _ (by simp [Function.mem_support, hη1]))
  have hcomp : ∀ o, W1p.value (g_fl o) z =
      ⟪shearGrad (_root_.gradient pt.psiLoc z.snd) (W1p.gradient (Wkp.firstOrder 1 v_fl) z),
        e_H o⟫_ℝ := fun o ↦ by
    rw [hgfl o, indicator_of_mem hxΩ, hη1, one_mul, hgΩ o hxΩ, (hgv hxW₁).2,
      ← linearIsometryEquiv_chartFrame pt.e o, pt.e.linearIsometryEquiv.inner_map_map]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [hcomp none, hD none]
    simp [e_H, halfSpaceBasis_none, WithLp.prod_inner_apply, fst_shearGrad]
  · rw [hcomp (some j), hD (some j), hD none]
    simp only [e_H, halfSpaceBasis_some, halfSpaceBasis_none, WithLp.prod_inner_apply,
      zero_add, inner_zero_right, add_zero]
    change ⟪(shearGrad (_root_.gradient pt.psiLoc z.snd)
        (W1p.gradient (Wkp.firstOrder 1 v_fl) z)).snd, b j⟫_ℝ =
      ⟪(W1p.gradient (Wkp.firstOrder 1 v_fl) z).snd, b j⟫_ℝ -
        ⟪_root_.gradient pt.psiLoc z.snd, b j⟫_ℝ *
          ⟪(W1p.gradient (Wkp.firstOrder 1 v_fl) z).fst, (1 : ℝ)⟫_ℝ
    rw [snd_shearGrad, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.inner_apply, conj_trivial, one_mul, mul_comm]

private lemma chart_secondOrder_grad_none_ae {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_1 : IsBoundedContDiff 1 θ_fl)
    (v : Wkp volume Ω 2 2)
    (v_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hv_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 v_fl z = (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x)
        (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) :
    ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z) ∈
        tsupport pt.θ →
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) •
        W1p.gradient (Wkp.firstOrder 0 (wkpLineDerivL
          (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 1
          (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) none) v_fl)) z =
        pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) •
          shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient
              (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e none) v))
              (pt.e.symm
                ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))) := by
  let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  have hψ_cd2 : ContDiff ℝ ((k - 2) + 2 : ℕ) pt.psiLoc :=
    pt.hψ_cd.of_le (by exact_mod_cast (show (k - 2) + 2 ≤ k by omega))
  let g_Ω := Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e none) v)
  let D_H := Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H none) v_fl)
  let g_fl :=
    chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp g_Ω
  have hclaimA := chart_secondOrder_value_claimA hk pt v v_fl hv_fl_ae
  have hts_W₁ : tsupport θ_fl ⊆ {z | pt.e.symm (fl.symm z) ∈ pt.W₁} := fun z hz ↦ by
    rw [hθ_fl_eq] at hz
    exact pt.hθ_supp_W₁ (tsupport_comp_subset_preimage pt.θ
      (pt.e.symm.continuous.comp fl.symm.continuous) hz)
  have hB_none : w1pBoundedSMulL (Ω := H) hθ_fl_1 g_fl =
      w1pBoundedSMulL (Ω := H) hθ_fl_1 D_H :=
    w1pBoundedSMulL_congr_on_tsupport hθ_fl_1 hts_W₁ (hclaimA.mono fun _ h hx ↦ (h hx).1)
  have h2_ae := gradient_w1pBoundedSMulL_ae (Ω := H) hθ_fl_1 D_H
  rw [← hB_none] at h2_ae
  filter_upwards [gradient_w1pBoundedSMulL_ae (Ω := H) hθ_fl_1 g_fl, h2_ae,
    hclaimA, gradient_chartForwardLocalizeL_on_ae hψ_cd2 pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂
      pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp pt.hW₁_open pt.hη₂_one g_Ω]
    with z h1 h2 hA hgf hxt
  have hxW₁ : pt.e.symm (fl.symm z) ∈ pt.W₁ := pt.hθ_supp_W₁ hxt
  have h12 := h1.symm.trans h2
  rw [(hA hxW₁).1, congrFun hθ_fl_eq z] at h12
  rw [(add_right_cancel h12).symm, ← (hgf hxW₁).2, shearGrad_neg_shearGrad]

private lemma chart_secondOrder_grad_some_ae {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_1 : IsBoundedContDiff 1 θ_fl)
    (v : Wkp volume Ω 2 2)
    (v_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hv_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 v_fl z = (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x)
        (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (j : Fin (d - 1)) :
    ∀ᵐ z ∂volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z) ∈
        tsupport pt.θ →
        pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) •
          W1p.gradient (Wkp.firstOrder 0 (wkpLineDerivL
            (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 1
            (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) (some j)) v_fl)) z =
          pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) •
            shearGrad (-_root_.gradient pt.psiLoc z.snd)
              (pt.e.linearIsometryEquiv (W1p.gradient
                (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e (some j)) v))
                (pt.e.symm
                  ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))) +
          (pt.θ (pt.e.symm
              ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) *
            ⟪_root_.gradient pt.psiLoc z.snd, EuclideanSpace.basisFun (Fin (d - 1)) ℝ j⟫_ℝ) •
            shearGrad (-_root_.gradient pt.psiLoc z.snd)
              (pt.e.linearIsometryEquiv (W1p.gradient
                (Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e none) v))
                (pt.e.symm
                  ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))) +
          (pt.θ (pt.e.symm
              ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)) *
            W1p.value (Wkp.firstOrder 0 (wkpLineDerivL
              (Ω := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 1
              (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) none) v_fl)) z) •
            _root_.gradient (fun z ↦ ⟪_root_.gradient pt.psiLoc z.snd,
              EuclideanSpace.basisFun (Fin (d - 1)) ℝ j⟫_ℝ) z := by
  let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  let e_H := halfSpaceBasis b
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  have hψ_cd2 : ContDiff ℝ ((k - 2) + 2 : ℕ) pt.psiLoc :=
    pt.hψ_cd.of_le (by exact_mod_cast (show (k - 2) + 2 ≤ k by omega))
  let ψ_coord : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
    fun z ↦ ⟪_root_.gradient pt.psiLoc z.snd, b j⟫_ℝ
  have hψ_c1 : IsBoundedContDiff 1 ψ_coord := (pt.hψ_grad.coord_comp_snd j).of_le (by omega)
  let g_Ωj := Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e (some j)) v)
  let D_H0 := Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H none) v_fl)
  let D_Hj := Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H (some j)) v_fl)
  let g_flj :=
    chartForwardLocalizeL pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂ pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp g_Ωj
  have hclaimA := chart_secondOrder_value_claimA hk pt v v_fl hv_fl_ae
  have hgrad_none := chart_secondOrder_grad_none_ae hk pt hθ_fl_eq hθ_fl_1 v v_fl hv_fl_ae
  have hts_W₁ : tsupport θ_fl ⊆ {z | pt.e.symm (fl.symm z) ∈ pt.W₁} := fun z hz ↦ by
    rw [hθ_fl_eq] at hz
    exact pt.hθ_supp_W₁ (tsupport_comp_subset_preimage pt.θ
      (pt.e.symm.continuous.comp fl.symm.continuous) hz)
  have hsol_ae := gradient_w1pBoundedSMulL_eq_sub_on_tsupport (Ω := H) hθ_fl_1 hψ_c1 hts_W₁
    (w₁ := g_flj) (w₂ := D_Hj) (w₃ := D_H0) (hclaimA.mono fun _ h hx ↦ (h hx).2 j)
  filter_upwards [hsol_ae, hgrad_none,
    gradient_chartForwardLocalizeL_on_ae hψ_cd2 pt.hchart pt.η₂ pt.hη₂_cd pt.hM₂
      pt.hη₂_bd pt.hη₂_grad pt.hη₂_supp pt.hW₁_open pt.hη₂_one g_Ωj]
    with z hsol hgn hgf hxt
  have hxW₁ : pt.e.symm (fl.symm z) ∈ pt.W₁ := pt.hθ_supp_W₁ hxt
  have hsol' := hsol hxW₁
  rw [congrFun hθ_fl_eq z] at hsol'
  change pt.θ (pt.e.symm (fl.symm z)) • W1p.gradient D_Hj z = _
  rw [hsol', hgn hxt, ← (hgf hxW₁).2, shearGrad_neg_shearGrad, smul_smul, mul_comm (ψ_coord z)]

private lemma secondDeriv_main_ae_bound {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl)
    {B_ψ : ℝ} (hBψ_nn : 0 ≤ B_ψ)
    (hBψ_bd : ∀ (j : Fin (d - 1)) (α : Option (Fin (d - 1)))
      (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))),
      |⟪_root_.gradient (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
          ⟪_root_.gradient pt.psiLoc w.snd, EuclideanSpace.basisFun (Fin (d - 1)) ℝ j⟫_ℝ) z,
        halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α⟫_ℝ| ≤ B_ψ)
    (v : Wkp volume Ω 2 2)
    (v_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hv_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 v_fl z = (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x)
        (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (α β : Option (Fin (d - 1))) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    let main_H := Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0 (hθ_fl_2.of_le (Nat.zero_le 2))
      (wkpLineDerivL (Ω := H) 0 (e_H α) (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl)))
    let d_Ω := Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e α)
      (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) v))
    let D_H0 := Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H none) v_fl)
    ∀ᵐ z ∂volume.restrict (H : Set _),
      |main_H z - (Ω : Set _).indicator (fun x ↦ pt.θ x * d_Ω x) (pt.e.symm (fl.symm z))| ≤
        η_s * (2 + η_s) * (Ω : Set _).indicator
            (fun x ↦ |pt.θ x| * ‖Wkp.iteratedGradient 1 v x‖) (pt.e.symm (fl.symm z)) +
          (pt.mTheta * B_ψ) * |W1p.value D_H0 z| := by
  intro H e_H fl main_H d_Ω D_H0
  let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  let μH := (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict (H : Set _)
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have he_norm : ∀ o, ‖e_H o‖ = 1 := fun o ↦ e_H.orthonormal.1 o
  have hcf_norm : ∀ o, ‖chartFrame pt.e o‖ = 1 := fun o ↦ by
    rw [← chartFrameBasis_apply]; exact (chartFrameBasis pt.e).orthonormal.1 o
  let g_Ω : Option (Fin (d - 1)) → W1p volume Ω 2 := fun o ↦
    Wkp.firstOrder 0 (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e o) v)
  let D_H : Option (Fin (d - 1)) → W1p volume H 2 := fun o ↦
    Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H o) v_fl)
  have hpull_ae : ∀ {P : EuclideanSpace ℝ (Fin d) → Prop}, (∀ᵐ x ∂μΩ, P x) →
      ∀ᵐ z ∂μH, pt.e.symm (fl.symm z) ∈ (Ω : Set _) → P (pt.e.symm (fl.symm z)) := fun hP ↦
    (chart_pushforward_measurePreserving pt).quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hP))
  have hD_αβ : (Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H α)
        (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl)) : _ → ℝ) =ᵐ[μH]
      fun z ↦ ⟪W1p.gradient (D_H β) z, e_H α⟫_ℝ := by
    filter_upwards [wkpLineDerivL_zero_ae (Ω := H) (e_H α)
      (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl)] with z hz
    rw [Wkp.value_zero, hz]
    change ⟪W1p.gradient (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl : Wkp volume H 2 1) z, e_H α⟫_ℝ = _
    rw [← Wkp.firstOrder_zero (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl)]
  have hdΩ_ae : (d_Ω : _ → ℝ) =ᵐ[μΩ]
      fun x ↦ ⟪W1p.gradient (g_Ω β) x, chartFrame pt.e α⟫_ℝ := by
    filter_upwards [wkpLineDerivL_zero_ae (Ω := Ω) (chartFrame pt.e α)
      (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) v)] with x hx
    dsimp only [d_Ω]
    rw [Wkp.value_zero, hx]
    change ⟪W1p.gradient (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) v : Wkp volume Ω 2 1) x,
      chartFrame pt.e α⟫_ℝ = _
    rw [← Wkp.firstOrder_zero (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) v)]
  filter_upwards [value_wkpBoundedSMulL_ae (Ω := H) 0 (hθ_fl_2.of_le (Nat.zero_le 2))
      (wkpLineDerivL (Ω := H) 0 (e_H α) (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl)),
    hD_αβ, hpull_ae hdΩ_ae,
    hpull_ae (norm_gradient_firstOrder_wkpLineDeriv_ae_le (Ω := Ω) (chartFrame pt.e β) v),
    hpull_ae (norm_gradient_firstOrder_wkpLineDeriv_ae_le (Ω := Ω) (chartFrame pt.e none) v),
    chart_secondOrder_grad_none_ae hk pt hθ_fl_eq (hθ_fl_2.of_le (Nat.le_succ 1)) v v_fl hv_fl_ae,
    ae_all_iff.2 fun j ↦
      chart_secondOrder_grad_some_ae hk pt hθ_fl_eq (hθ_fl_2.of_le (Nat.le_succ 1)) v v_fl
        hv_fl_ae j,
    ae_restrict_mem H.isOpen.measurableSet]
    with z hmz hDz hdΩz hgbz hgnz hgn_eq hgs_eq hzH
  let x := pt.e.symm (fl.symm z)
  rw [hmz, congrFun hθ_fl_eq z, hDz]
  by_cases hxt : x ∈ tsupport pt.θ
  · have hxU : x ∈ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) := by
      dsimp only [x, fl]
      rw [coe_chartEpigraph_eq_preimage' pt.hchart.lipschitzWith.continuous, Set.mem_preimage,
        pt.e.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
      simp only [ContinuousMap.coe_mk]
      have hz0 : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
      change pt.psiLoc z.snd < z.fst + pt.psiLoc z.snd; linarith
    have hxΩ : x ∈ (Ω : Set _) :=
      mem_omega_of_mem_chartEpigraph_tsupport pt.hchart pt.hθ_supp_cyl hxU hxt
    rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
    have hdΩ_x : d_Ω x = ⟪pt.e.linearIsometryEquiv (W1p.gradient (g_Ω β) x), e_H α⟫_ℝ := by
      rw [hdΩz hxΩ, ← linearIsometryEquiv_chartFrame pt.e α,
        pt.e.linearIsometryEquiv.inner_map_map]
    have hgbx : ‖W1p.gradient (g_Ω β) x‖ ≤ ‖Wkp.iteratedGradient 1 v x‖ := by
      simpa [g_Ω, hcf_norm β] using hgbz hxΩ
    have hgnx : ‖W1p.gradient (g_Ω none) x‖ ≤ ‖Wkp.iteratedGradient 1 v x‖ := by
      simpa [g_Ω, hcf_norm none] using hgnz hxΩ
    have hθ_grad_inner : pt.θ x * ⟪W1p.gradient (D_H β) z, e_H α⟫_ℝ - pt.θ x * d_Ω x =
        ⟪pt.θ x • W1p.gradient (D_H β) z -
          pt.θ x • pt.e.linearIsometryEquiv (W1p.gradient (g_Ω β) x), e_H α⟫_ℝ := by
      rw [hdΩ_x, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    rw [hθ_grad_inner]
    cases β with
    | none =>
      rw [hgn_eq hxt, ← smul_sub]
      have h1 : |⟪pt.θ x • (shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)) -
            pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)), e_H α⟫_ℝ| ≤
          η_s * (|pt.θ x| * ‖Wkp.iteratedGradient 1 v x‖) := by
        calc _ ≤ |pt.θ x| * ‖shearGrad (-_root_.gradient pt.psiLoc z.snd)
                (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)) -
                pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)‖ := by
              simpa [he_norm α, norm_smul, Real.norm_eq_abs] using
                abs_real_inner_le_norm (pt.θ x • (shearGrad (-_root_.gradient pt.psiLoc z.snd)
                  (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)) -
                  pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x))) (e_H α)
          _ ≤ |pt.θ x| * (η_s * ‖Wkp.iteratedGradient 1 v x‖) := by
              refine mul_le_mul_of_nonneg_left ((norm_shearGrad_sub_le _ _).trans ?_)
                (abs_nonneg _)
              rw [norm_neg, pt.e.linearIsometryEquiv.norm_map]
              exact mul_le_mul (pt.hslope z.snd) hgnx (norm_nonneg _) hη_s.le
          _ = _ := by ring
      have h2 : η_s * (|pt.θ x| * ‖Wkp.iteratedGradient 1 v x‖) ≤
          η_s * (2 + η_s) * (|pt.θ x| * ‖Wkp.iteratedGradient 1 v x‖) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      have hnn : 0 ≤ pt.mTheta * B_ψ * |W1p.value D_H0 z| :=
        mul_nonneg (mul_nonneg pt.hM_θ hBψ_nn) (abs_nonneg _)
      linarith
    | some j =>
      let ψj := ⟪_root_.gradient pt.psiLoc z.snd, b j⟫_ℝ
      rw [hgs_eq j hxt]
      have hsplit : pt.θ x • shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)) +
          (pt.θ x * ψj) • shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)) +
          (pt.θ x * W1p.value D_H0 z) • _root_.gradient
            (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
              ⟪_root_.gradient pt.psiLoc w.snd, b j⟫_ℝ) z -
          pt.θ x • pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x) =
        pt.θ x • (shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)) -
            pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)) +
          (pt.θ x * ψj) • shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)) +
          (pt.θ x * W1p.value D_H0 z) • _root_.gradient
            (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
              ⟪_root_.gradient pt.psiLoc w.snd, b j⟫_ℝ) z := by
        rw [smul_sub]; abel
      rw [hsplit, inner_add_left, inner_add_left]
      have hψj_bd : |ψj| ≤ η_s :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [b.orthonormal.1 j, mul_one]; exact pt.hslope z.snd)
      have ht1 : |⟪pt.θ x • (shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)) -
            pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)), e_H α⟫_ℝ| ≤
          η_s * (|pt.θ x| * ‖Wkp.iteratedGradient 1 v x‖) := by
        calc _ ≤ |pt.θ x| * ‖shearGrad (-_root_.gradient pt.psiLoc z.snd)
                (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)) -
                pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)‖ := by
              simpa [he_norm α, norm_smul, Real.norm_eq_abs] using
                abs_real_inner_le_norm (pt.θ x • (shearGrad (-_root_.gradient pt.psiLoc z.snd)
                  (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x)) -
                  pt.e.linearIsometryEquiv (W1p.gradient (g_Ω (some j)) x))) (e_H α)
          _ ≤ |pt.θ x| * (η_s * ‖Wkp.iteratedGradient 1 v x‖) := by
              refine mul_le_mul_of_nonneg_left ((norm_shearGrad_sub_le _ _).trans ?_)
                (abs_nonneg _)
              rw [norm_neg, pt.e.linearIsometryEquiv.norm_map]
              exact mul_le_mul (pt.hslope z.snd) hgbx (norm_nonneg _) hη_s.le
          _ = _ := by ring
      have ht2 : |⟪(pt.θ x * ψj) • shearGrad (-_root_.gradient pt.psiLoc z.snd)
            (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x)), e_H α⟫_ℝ| ≤
          η_s * (1 + η_s) * (|pt.θ x| * ‖Wkp.iteratedGradient 1 v x‖) := by
        calc _ ≤ (|pt.θ x| * |ψj|) * ‖shearGrad (-_root_.gradient pt.psiLoc z.snd)
                (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x))‖ := by
              simpa [he_norm α, norm_smul, Real.norm_eq_abs, abs_mul] using
                abs_real_inner_le_norm ((pt.θ x * ψj) •
                  shearGrad (-_root_.gradient pt.psiLoc z.snd)
                    (pt.e.linearIsometryEquiv (W1p.gradient (g_Ω none) x))) (e_H α)
          _ ≤ (|pt.θ x| * η_s) * ((1 + η_s) * ‖Wkp.iteratedGradient 1 v x‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hψj_bd (abs_nonneg _))
                ((norm_shearGrad_le _ _).trans ?_) (norm_nonneg _) (by positivity)
              rw [norm_neg, pt.e.linearIsometryEquiv.norm_map]
              exact mul_le_mul (by linarith [pt.hslope z.snd]) hgnx (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have ht3 : |⟪(pt.θ x * W1p.value D_H0 z) • _root_.gradient
            (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
              ⟪_root_.gradient pt.psiLoc w.snd, b j⟫_ℝ) z, e_H α⟫_ℝ| ≤
          pt.mTheta * B_ψ * |W1p.value D_H0 z| := by
        rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_mul]
        calc |pt.θ x| * |W1p.value D_H0 z| * |⟪_, e_H α⟫_ℝ|
            ≤ pt.mTheta * |W1p.value D_H0 z| * B_ψ :=
              mul_le_mul (mul_le_mul_of_nonneg_right (pt.hθ_bd x) (abs_nonneg _))
                (hBψ_bd j α z) (abs_nonneg _) (mul_nonneg pt.hM_θ (abs_nonneg _))
          _ = _ := by ring
      calc |⟪_, e_H α⟫_ℝ + ⟪_, e_H α⟫_ℝ + ⟪_, e_H α⟫_ℝ|
          ≤ |⟪_, e_H α⟫_ℝ| + |⟪_, e_H α⟫_ℝ| + |⟪_, e_H α⟫_ℝ| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by linarith [ht1, ht2, ht3]
  · have hθ0 : pt.θ x = 0 := image_eq_zero_of_notMem_tsupport hxt
    have hind0 : (Ω : Set _).indicator (fun y ↦ pt.θ y * d_Ω y) x = 0 := by
      by_cases hxΩ : x ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ, hθ0, zero_mul]
      · rw [indicator_of_notMem hxΩ]
    rw [hθ0, zero_mul, hind0, sub_zero, abs_zero]
    have hnn1 : 0 ≤ η_s * (2 + η_s) *
        (Ω : Set _).indicator (fun y ↦ |pt.θ y| * ‖Wkp.iteratedGradient 1 v y‖) x := by
      by_cases hxΩ : x ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ]; positivity
      · rw [indicator_of_notMem hxΩ, mul_zero]
    exact add_nonneg hnn1 (mul_nonneg (mul_nonneg pt.hM_θ hBψ_nn) (abs_nonneg _))

private lemma memLp_chart_pushforward {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun z ↦ (Ω : Set _).indicator g
      (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) 2
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _)) := by
  exact (((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
    hg).restrict _).comp_measurePreserving (chart_pushforward_measurePreserving pt)

private lemma memLp_theta_mul_lp {d k : ℕ} {η_s : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ pt.θ x * f x) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((Lp.memLp f).norm.const_mul pt.mTheta).mono'
    (pt.hθ_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) <| by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pt.hθ_bd x) (abs_nonneg _)

private lemma memLp_abs_theta_mul_norm {d k : ℕ} {η_s : ℝ} {G : Type*} [NormedAddCommGroup G]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    (f : Lp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ |pt.θ x| * ‖f x‖) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((Lp.memLp f).norm.const_mul pt.mTheta).mono'
    (pt.hθ_cd.continuous.abs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).norm) <| by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pt.hθ_bd x) (norm_nonneg _)

private lemma norm_toLp_chart_pushforward_abs_theta {d k : ℕ} {η_s : ℝ} {G : Type*}
    [NormedAddCommGroup G] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (pt : SmallSlopeChartPatch d k η_s Ω)
    (f : Lp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hmem : MemLp (fun z ↦ (Ω : Set _).indicator (fun x ↦ |pt.θ x| * ‖f x‖)
      (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) 2
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))) :
    ‖hmem.toLp _‖ = Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖f x‖ ^ 2) := by
  let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  rw [← Real.sqrt_sq (norm_nonneg (hmem.toLp _)), ← Lp.integral_norm_sq_eq_norm_sq (hmem.toLp _)]
  congr 1
  have h1 : (∫ z in (H : Set _), ‖hmem.toLp _ z‖ ^ 2) =
      ∫ z in (H : Set _), (Ω : Set _).indicator (fun x ↦ pt.θ x ^ 2 * ‖f x‖ ^ 2)
        (pt.e.symm (fl.symm z)) := by
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with z hz
    rw [hz, Real.norm_eq_abs]
    by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, abs_mul, abs_abs,
        abs_of_nonneg (norm_nonneg _), mul_pow, sq_abs]
    · rw [indicator_of_notMem hxΩ, indicator_of_notMem hxΩ, abs_zero, zero_pow two_ne_zero]
  have hF0 : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      x ∉ (chartEpigraph pt.e pt.hchart.lipschitzWith.continuous : Set _) →
      pt.θ x ^ 2 * ‖f x‖ ^ 2 = 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ hxU
    have hnt : x ∉ tsupport pt.θ := fun hm ↦
      hxU (inter_tsupport_subset_chartEpigraph pt.hchart pt.hθ_supp_cyl ⟨hxΩ, hm⟩)
    rw [image_eq_zero_of_notMem_tsupport hnt, zero_pow two_ne_zero, zero_mul]
  rw [h1, ← setIntegral_omega_eq_halfSpace_of_chart pt.hchart hF0]

private lemma norm_main_H_sub_push_le {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl)
    {B_ψ : ℝ} (hBψ_nn : 0 ≤ B_ψ)
    (hBψ_bd : ∀ (j : Fin (d - 1)) (α : Option (Fin (d - 1)))
      (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))),
      |⟪_root_.gradient (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
          ⟪_root_.gradient pt.psiLoc w.snd, EuclideanSpace.basisFun (Fin (d - 1)) ℝ j⟫_ℝ) z,
        halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α⟫_ℝ| ≤ B_ψ)
    (v : Wkp volume Ω 2 2)
    (v_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 2)
    (hv_fl_ae : ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      Wkp.value 2 v_fl z = (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x)
        (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (α β : Option (Fin (d - 1)))
    (hpush_memLp : MemLp (fun z ↦ (Ω : Set _).indicator
      (fun x ↦ pt.θ x * Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e α)
        (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) v)) x)
      (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z))) 2
      (volume.restrict (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _))) :
    let H := normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let main_H := Wkp.value 0 (wkpBoundedSMulL (Ω := H) 0 (hθ_fl_2.of_le (Nat.zero_le 2))
      (wkpLineDerivL (Ω := H) 0 (e_H α) (wkpLineDerivL (Ω := H) 1 (e_H β) v_fl)))
    ‖main_H - hpush_memLp.toLp _‖ ≤
      η_s * (2 + η_s) *
        Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 v x‖ ^ 2) +
      (pt.mTheta * B_ψ) * ‖Wkp.firstOrder 1 v_fl‖ := by
  intro H e_H main_H
  let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
  let D_H0 : W1p volume H 2 := Wkp.firstOrder 0 (wkpLineDerivL (Ω := H) 1 (e_H none) v_fl)
  have hmain_ae :=
    secondDeriv_main_ae_bound hk hη_s pt hθ_fl_eq hθ_fl_2 hBψ_nn hBψ_bd v v_fl hv_fl_ae α β
  have hH_memLp :=
    memLp_chart_pushforward pt (memLp_abs_theta_mul_norm pt (Wkp.iteratedGradient 1 v))
  have hH_norm := norm_toLp_chart_pushforward_abs_theta pt (Wkp.iteratedGradient 1 v) hH_memLp
  have hDnone_norm : ‖W1p.value D_H0‖ ≤ ‖Wkp.firstOrder 1 v_fl‖ :=
    norm_value_firstOrder_wkpLineDeriv_le (e_H.orthonormal.1 none) v_fl
  have hle := Lp.norm_le_add_of_ae_norm_le
    (f := main_H - hpush_memLp.toLp _) (g := hH_memLp.toLp _) (h := W1p.value D_H0)
    (a := η_s * (2 + η_s)) (b := pt.mTheta * B_ψ) (by positivity) (mul_nonneg pt.hM_θ hBψ_nn) <| by
    filter_upwards [Lp.coeFn_sub main_H (hpush_memLp.toLp _), hpush_memLp.coeFn_toLp,
      hH_memLp.coeFn_toLp, hmain_ae] with z hs hp hH hm
    rw [hs, Pi.sub_apply, hp, hH, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hH_nn : 0 ≤ (Ω : Set _).indicator (fun x ↦ |pt.θ x| * ‖Wkp.iteratedGradient 1 v x‖)
        (pt.e.symm (fl.symm z)) := by
      by_cases hxΩ : pt.e.symm (fl.symm z) ∈ (Ω : Set _)
      · rw [indicator_of_mem hxΩ]; positivity
      · rw [indicator_of_notMem hxΩ]
    rwa [abs_of_nonneg hH_nn]
  rw [hH_norm] at hle
  exact hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDnone_norm
    (mul_nonneg pt.hM_θ hBψ_nn)))

private lemma abs_inner_sub_integral_le_of_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d_H main_H ψ : Lp ℝ 2 μ} {g : α → ℝ} (hg : MemLp g 2 μ) {a b : ℝ}
    (h1 : ‖d_H - main_H‖ ≤ a) (h2 : ‖main_H - hg.toLp g‖ ≤ b) :
    |⟪d_H, ψ⟫_ℝ - ∫ z, g z * ψ z ∂μ| ≤ (a + b) * ‖ψ‖ := by
  have hint_eq : ∫ z, g z * ψ z ∂μ = ⟪hg.toLp g, ψ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint_eq, ← inner_sub_left]
  calc |⟪d_H - hg.toLp g, ψ⟫_ℝ|
      ≤ ‖d_H - hg.toLp g‖ * ‖ψ‖ := abs_real_inner_le_norm _ _
    _ = ‖(d_H - main_H) + (main_H - hg.toLp g)‖ * ‖ψ‖ := by rw [sub_add_sub_cancel]
    _ ≤ (‖d_H - main_H‖ + ‖main_H - hg.toLp g‖) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _ ≤ (a + b) * ‖ψ‖ := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg _)

/-- On a small-slope patch `pt`, the flattened second directional derivative `D_α D_β (θ_fl v_fl)`
approximates the pushed-forward `θ · ∂_α^Ω ∂_β^Ω v` in `L²(H)` up to `η_s(2 + η_s)` times the
`θ`-weighted `W^{2,2}` Hessian norm plus a lower-order `W^{1,2}(H)` error. -/
theorem secondDeriv_patch_error_bound {d k : ℕ} {η_s : ℝ} (hk : 2 ≤ k) (hη_s : 0 < η_s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (pt : SmallSlopeChartPatch d k η_s Ω)
    {θ_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ}
    (hθ_fl_eq : θ_fl = fun z ↦
      pt.θ (pt.e.symm ((graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous).symm z)))
    (hθ_fl_2 : IsBoundedContDiff 2 θ_fl) :
    let H : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
      normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0
    let e_H := halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
    let fl := graphFlattening pt.psiLoc pt.hchart.lipschitzWith.continuous
    ∃ C_lo : ℝ, 0 ≤ C_lo ∧
      ∀ (v : Wkp volume Ω 2 2) (v_fl : Wkp volume H 2 2),
        (∀ᵐ z ∂volume.restrict (H : Set _), Wkp.value 2 v_fl z =
          (Ω : Set _).indicator (fun x ↦ pt.η₂ x * Wkp.value 2 v x) (pt.e.symm (fl.symm z))) →
        ∀ (α β : Option (Fin (d - 1))) (ψ : Lp ℝ 2 (volume.restrict (H : Set _))),
          let v_tilde := wkpBoundedSMulL (Ω := H) 2 hθ_fl_2 v_fl
          let d_H := Wkp.value 0 (wkpLineDerivL (Ω := H) 0 (e_H α)
            (wkpLineDerivL (Ω := H) 1 (e_H β) v_tilde))
          let d_Ω := Wkp.value 0 (wkpLineDerivL (Ω := Ω) 0 (chartFrame pt.e α)
            (wkpLineDerivL (Ω := Ω) 1 (chartFrame pt.e β) v))
          |⟪d_H, ψ⟫_ℝ -
            ∫ z in (H : Set _),
              (Ω : Set _).indicator (fun x ↦ pt.θ x * d_Ω x) (pt.e.symm (fl.symm z)) * ψ z| ≤
            (η_s * (2 + η_s) *
              Real.sqrt (∫ x in (Ω : Set _), pt.θ x ^ 2 * ‖Wkp.iteratedGradient 1 v x‖ ^ 2) +
              C_lo * ‖Wkp.firstOrder 1 v_fl‖) * ‖ψ‖ := by
  intro H e_H fl
  let b := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  have hdec := secondDeriv_wkpBoundedSMulL_decomp e_H (H := H) hθ_fl_2
  let C_θ := hdec.choose
  have hC_θ : 0 ≤ C_θ := hdec.choose_spec.1
  have hdecomp := hdec.choose_spec.2
  have hψ_c1 : ∀ j : Fin (d - 1), IsBoundedContDiff 1
      (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
        ⟪_root_.gradient pt.psiLoc z.snd, b j⟫_ℝ) := fun j ↦
    (pt.hψ_grad.coord_comp_snd j).of_le (by omega)
  choose M_gψ hM_gψ using fun (j : Fin (d - 1)) (α : Option (Fin (d - 1))) ↦
    ((hψ_c1 j).deriv (e_H α)).bounded
  let B_ψ : ℝ := ∑ j : Fin (d - 1), ∑ α : Option (Fin (d - 1)), max (M_gψ j α) 0
  have hBψ_nn : 0 ≤ B_ψ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hBψ_bd : ∀ (j : Fin (d - 1)) (α : Option (Fin (d - 1)))
      (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))),
      |⟪_root_.gradient (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦
          ⟪_root_.gradient pt.psiLoc w.snd, b j⟫_ℝ) z, e_H α⟫_ℝ| ≤ B_ψ := fun j α z ↦ by
    rw [inner_gradient_left]
    exact ((hM_gψ j α z).trans (le_max_left _ _)).trans
      ((Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ α)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ j)))
  refine ⟨C_θ + pt.mTheta * B_ψ, by have := pt.hM_θ; positivity, fun v v_fl hv_fl_ae α β ψ ↦ ?_⟩
  intro v_tilde d_H d_Ω
  have hpush_memLp := memLp_chart_pushforward pt (memLp_theta_mul_lp pt d_Ω)
  have hdiff := norm_main_H_sub_push_le hk hη_s pt hθ_fl_eq hθ_fl_2 hBψ_nn hBψ_bd
    v v_fl hv_fl_ae α β hpush_memLp
  have htri := abs_inner_sub_integral_le_of_lp (ψ := ψ) hpush_memLp (hdecomp v_fl α β) hdiff
  refine htri.trans_eq ?_
  ring

end PatchSecondDeriv

end TauCeti.PDE
