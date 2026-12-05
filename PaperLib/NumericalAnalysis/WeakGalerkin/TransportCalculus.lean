module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative

import TauCeti.Analysis.Sobolev.W1p.Convex
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Transport Calculus: $W^{1,\infty} \times H^1$ Multiplication and Polyhedral Gauss--Green

Foundational Sobolev transport calculus on open domains $\Omega \subseteq \mathbb{R}^d$:

1. **$W^{1,\infty}(\Omega) \times H^1(\Omega)$ multiplication and transport operators**:
   `w1pInfMul` ($W^{1,\infty}(\Omega) \times W^{1,2}(\Omega) \to_L W^{1,2}(\Omega)$) with weak
   Leibniz gradient; `vecWeakDiv`, `vecW1InfSeminorm`, `vecLInfNorm`, `convectionDeriv`,
   `fluxWeakDiv`, exact product rule in $L^2(\Omega)$ and a.e., restriction compatibility under
   `TauCeti.W1p.restrictL`, and $C^1$ bridges (`w1pTopOfContDiffOn`, `w1pTopOfContDiff`,
   `w1pTwoOfContDiffOn`).
2. **Continuous convex-closure trace and polyhedral Sobolev Gauss--Green**: canonical Lipschitz
   extension `w1pInfClosureTrace` and vector trace `vecClosureTrace` onto $\overline{S}$ for open
   convex $S \subseteq \Omega$, sharp $L^\infty$/Lipschitz bounds, continuous consistency,
   interior overlap agreement, and `setIntegral_openPolyhedron_fluxWeakDiv_mul`.

## Main declarations

* `WeakGalerkin.w1pInfMul`, `WeakGalerkin.value_w1pInfMul_ae`,
  `WeakGalerkin.gradient_w1pInfMul_ae`, `WeakGalerkin.restrictL_w1pInfMul`,
  `WeakGalerkin.vecWeakDiv`, `WeakGalerkin.vecW1InfSeminorm`, `WeakGalerkin.vecLInfNorm`,
  `WeakGalerkin.convectionDerivL`, `WeakGalerkin.convectionDeriv`, `WeakGalerkin.fluxWeakDivL`,
  `WeakGalerkin.fluxWeakDiv`, `WeakGalerkin.fluxWeakDiv_eq_vecWeakDiv_smul_add_convectionDeriv`,
  `WeakGalerkin.fluxWeakDiv_ae_eq`, `WeakGalerkin.w1pTopOfContDiffOn`,
  `WeakGalerkin.w1pTopOfContDiff`, `WeakGalerkin.w1pTwoOfContDiffOn`.
* `WeakGalerkin.w1pInfClosureTrace`, `WeakGalerkin.vecClosureTrace`,
  `WeakGalerkin.continuousOn_vecClosureTrace`, `WeakGalerkin.norm_vecClosureTrace_sub_le`,
  `WeakGalerkin.abs_inner_vecClosureTrace_sub_le`, `WeakGalerkin.norm_vecClosureTrace_le`,
  `WeakGalerkin.vecClosureTrace_eq_of_continuousOn`,
  `WeakGalerkin.vecClosureTrace_eq_of_mem_inter_closure`,
  `WeakGalerkin.setIntegral_openPolyhedron_fluxWeakDiv_mul`,
  `WeakGalerkin.unitCube_transport_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TestFunction
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace WeakGalerkin

/-! ### 1. $W^{1,\infty}(\Omega) \times W^{1,2}(\Omega)$ Multiplication -/

section W1pInfMul

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma memLp_mul_value_top_two (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    MemLp (fun x ↦ W1p.value ψ x * W1p.value u x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul ‖W1p.value ψ‖)
    ((Lp.aestronglyMeasurable (W1p.value ψ)).mul (Lp.aestronglyMeasurable (W1p.value u))) ?_
  filter_upwards [Lp.ae_norm_le_norm_top (W1p.value ψ)] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hx) (abs_nonneg _)

private lemma memLp_mul_gradient_top_two (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    MemLp (fun x ↦ W1p.value ψ x • W1p.gradient u x + W1p.value u x • W1p.gradient ψ x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul ‖W1p.value ψ‖)
      ((Lp.aestronglyMeasurable (W1p.value ψ)).smul (Lp.aestronglyMeasurable (W1p.gradient u))) ?_
    filter_upwards [Lp.ae_norm_le_norm_top (W1p.value ψ)] with x hx
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hx) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul ‖W1p.gradient ψ‖)
      ((Lp.aestronglyMeasurable (W1p.value u)).smul (Lp.aestronglyMeasurable (W1p.gradient ψ))) ?_
    filter_upwards [Lp.ae_norm_le_norm_top (W1p.gradient ψ)] with x hx
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      mul_comm ‖W1p.gradient ψ‖]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

private lemma hasWeakFDerivOn_mul_top_two (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    HasWeakFDerivOn volume Ω (fun x ↦ W1p.value ψ x * W1p.value u x)
      (fun x ↦ innerSL ℝ (W1p.value ψ x • W1p.gradient u x +
        W1p.value u x • W1p.gradient ψ x)) := by
  let ψ_pr := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ)
  have hψ_ae : (W1p.value ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] ψ_pr :=
    W1p.ae_eq_preciseRepresentative ψ
  refine hasWeakFDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := hrΩ
  have hψ_lip : LipschitzOnWith ‖W1p.gradient ψ‖₊ ψ_pr B :=
    W1p.lipschitzOnWith_preciseRepresentative_of_convex ψ (convex_ball x r) hBΩ
  have hψ_aeB : (W1p.value ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B] ψ_pr :=
    ae_restrict_of_ae_restrict_of_subset hBΩ hψ_ae
  refine ⟨B, mem_ball_self hr, hasWeakFDerivOn_iff.2 fun v ↦ ?_⟩
  have h_pr_line : HasWeakLineDerivOn volume B ψ_pr (fun y ↦ lineDeriv ℝ ψ_pr y v) v :=
    (((hasWeakLineDerivOn_const (μ := volume) (Ω := B) (v := v) (1 : ℝ)).lipschitzOnWith_smul
      hψ_lip).congr_ae (Eventually.of_forall fun _ ↦ by simp)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  have h_ψ_line : HasWeakLineDerivOn volume B ψ_pr (fun y ↦ ⟪v, W1p.gradient ψ y⟫_ℝ) v :=
    (((W1p.hasWeakFDerivOn ψ).mono hBΩ).hasWeakLineDerivOn v |>.congr_ae hψ_aeB).congr_ae_deriv
      (Eventually.of_forall fun y ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])
  have hu_line : HasWeakLineDerivOn volume B (W1p.value u) (fun y ↦ ⟪v, W1p.gradient u y⟫_ℝ) v :=
    (((W1p.hasWeakFDerivOn u).mono hBΩ).hasWeakLineDerivOn v).congr_ae_deriv
      (Eventually.of_forall fun y ↦ by dsimp only; rw [innerSL_apply_apply, real_inner_comm])
  refine ((hu_line.lipschitzOnWith_smul hψ_lip).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hψ_aeB] with y hy; simp [smul_eq_mul, hy]
  · filter_upwards [hψ_aeB, h_pr_line.ae_eq h_ψ_line] with y hy1 hy2
    simp only [smul_eq_mul, ← hy1, hy2, innerSL_apply_apply, real_inner_comm v]
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring

private def w1pInfMulFun (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) : W1p volume Ω 2 :=
  W1p.mk ((memLp_mul_value_top_two ψ u).toLp _) ((memLp_mul_gradient_top_two ψ u).toLp _)
    (((hasWeakFDerivOn_mul_top_two ψ u).congr_ae
      (memLp_mul_value_top_two ψ u).coeFn_toLp.symm).congr_ae_deriv
      ((memLp_mul_gradient_top_two ψ u).coeFn_toLp.mono fun x hx ↦ by simp only [hx]))

private lemma value_w1pInfMulFun_ae (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    W1p.value (w1pInfMulFun ψ u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.value ψ x * W1p.value u x := by
  rw [w1pInfMulFun, W1p.value_mk]; exact (memLp_mul_value_top_two ψ u).coeFn_toLp

private lemma norm_w1pInfMulFun_le (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    ‖w1pInfMulFun ψ u‖ ≤ 2 * ‖ψ‖ * ‖u‖ := by
  have hg_ae : W1p.gradient (w1pInfMulFun ψ u) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.value ψ x • W1p.gradient u x + W1p.value u x • W1p.gradient ψ x := by
    rw [w1pInfMulFun, W1p.gradient_mk]; exact (memLp_mul_gradient_top_two ψ u).coeFn_toLp
  have hle : ‖(w1pInfMulFun ψ u : Sobolev1JetLp volume Ω 2)‖ ≤
      ‖(2 * ‖ψ‖) • (u : Sobolev1JetLp volume Ω 2)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [W1p.norm_apply_sq_ae (w1pInfMulFun ψ u), W1p.norm_apply_sq_ae u,
      value_w1pInfMulFun_ae ψ u, hg_ae, Lp.coeFn_smul (2 * ‖ψ‖) (u : Sobolev1JetLp volume Ω 2),
      Lp.ae_norm_le_norm_top (W1p.value ψ), Lp.ae_norm_le_norm_top (W1p.gradient ψ)]
      with x hsq hsq' hv hg hsmul hbv hbg
    have ha := norm_nonneg (W1p.value u x); have hb := norm_nonneg (W1p.gradient u x)
    have hvx : |W1p.value ψ x| ≤ ‖ψ‖ := by
      simpa [Real.norm_eq_abs] using hbv.trans (W1p.norm_value_le ψ)
    have h1 : ‖W1p.value ψ x * W1p.value u x‖ ≤ ‖ψ‖ * ‖W1p.value u x‖ := by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hvx ha
    have h2 : ‖W1p.value ψ x • W1p.gradient u x + W1p.value u x • W1p.gradient ψ x‖ ≤
        ‖ψ‖ * ‖W1p.gradient u x‖ + ‖W1p.value u x‖ * ‖ψ‖ := (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hvx hb)
      (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hbg.trans (W1p.norm_gradient_le ψ)) ha))
    have hsqle : ‖(w1pInfMulFun ψ u : Sobolev1JetLp volume Ω 2) x‖ ^ 2 ≤
        (2 * ‖ψ‖ * ‖(u : Sobolev1JetLp volume Ω 2) x‖) ^ 2 := by
      rw [hsq, hv, hg, mul_pow, hsq']
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
        sq_nonneg (‖W1p.value u x‖ - ‖W1p.gradient u x‖), sq_nonneg ‖ψ‖, mul_nonneg ha hb,
        mul_nonneg (norm_nonneg ψ) (mul_nonneg ha hb)]
    have hfinal := Real.sqrt_le_sqrt hsqle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hfinal
    rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hfinal
  exact hle.trans_eq (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖ψ‖)]; rfl)

/-- Multiplication of a $W^{1,2}(\Omega)$ function by a $W^{1,\infty}(\Omega)$ multiplier,
bundled as a bounded linear operator $W^{1,2}(\Omega) \to_L W^{1,2}(\Omega)$. -/
def w1pInfMul (ψ : W1p volume Ω ⊤) : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
  LinearMap.mkContinuous
    { toFun := w1pInfMulFun ψ
      map_add' := fun u v ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [value_w1pInfMulFun_ae ψ (u + v), value_w1pInfMulFun_ae ψ u,
          value_w1pInfMulFun_ae ψ v, W1p.value_add_ae u v,
          W1p.value_add_ae (w1pInfMulFun ψ u) (w1pInfMulFun ψ v)] with x h h1 h2 ha hb
        rw [h, hb, Pi.add_apply, h1, h2, ha, Pi.add_apply, mul_add])
      map_smul' := fun c u ↦ W1p.ext_value (Lp.ext <| by
        filter_upwards [value_w1pInfMulFun_ae ψ (c • u), value_w1pInfMulFun_ae ψ u,
          W1p.value_smul_ae c u, W1p.value_smul_ae c (w1pInfMulFun ψ u)] with x h h1 hs1 hs2
        dsimp only [RingHom.id_apply]
        rw [h, hs2, Pi.smul_apply, smul_eq_mul, h1, hs1, Pi.smul_apply, smul_eq_mul]; ring) }
    (2 * ‖ψ‖) (norm_w1pInfMulFun_le ψ)

/-- The value of `w1pInfMul ψ u` agrees a.e. on `Ω` with `W1p.value ψ * W1p.value u`. -/
theorem value_w1pInfMul_ae (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    W1p.value (w1pInfMul ψ u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value ψ x * W1p.value u x := value_w1pInfMulFun_ae ψ u

/-- The weak gradient of `w1pInfMul ψ u` satisfies `ψ ∇u + u ∇ψ` a.e. on `Ω`. -/
theorem gradient_w1pInfMul_ae (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    W1p.gradient (w1pInfMul ψ u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value ψ x • W1p.gradient u x + W1p.value u x • W1p.gradient ψ x := by
  change W1p.gradient (w1pInfMulFun ψ u) =ᵐ[_] _
  rw [w1pInfMulFun, W1p.gradient_mk]; exact (memLp_mul_gradient_top_two ψ u).coeFn_toLp

@[simp] theorem restrictL_w1pInfMul {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    W1p.restrictL hU (w1pInfMul ψ u) = w1pInfMul (W1p.restrictL hU ψ) (W1p.restrictL hU u) := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_restrictL_ae hU (w1pInfMul ψ u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) (value_w1pInfMul_ae ψ u),
    value_w1pInfMul_ae (W1p.restrictL hU ψ) (W1p.restrictL hU u), W1p.value_restrictL_ae hU ψ,
    W1p.value_restrictL_ae hU u] with x h1 h2 h3 hψ hu; rw [h1, h2, h3, hψ, hu]

/-- Operator-product norm bound `‖w1pInfMul ψ u‖ ≤ 2 * ‖ψ‖ * ‖u‖`. -/
theorem norm_w1pInfMul_le (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    ‖w1pInfMul ψ u‖ ≤ 2 * ‖ψ‖ * ‖u‖ := norm_w1pInfMulFun_le ψ u

@[simp] theorem w1pInfMul_zero_left (u : W1p volume Ω 2) :
    w1pInfMul (0 : W1p volume Ω ⊤) u = 0 := by
  refine W1p.ext_value (Lp.ext ?_)
  have h0 : W1p.value (0 : W1p volume Ω ⊤) = 0 := by rw [← W1p.valueL_apply, map_zero]
  have h0' : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  filter_upwards [value_w1pInfMul_ae (0 : W1p volume Ω ⊤) u,
    Lp.coeFn_zero ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz1 hz2
  rw [hx, h0, hz1, h0', hz2, Pi.zero_apply, zero_mul]

/-- Left additivity of `w1pInfMul` in the $W^{1,\infty}(\Omega)$ multiplier. -/
theorem w1pInfMul_add_left (ψ₁ ψ₂ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    w1pInfMul (ψ₁ + ψ₂) u = w1pInfMul ψ₁ u + w1pInfMul ψ₂ u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pInfMul_ae (ψ₁ + ψ₂) u,
    W1p.value_add_ae (w1pInfMul ψ₁ u) (w1pInfMul ψ₂ u), value_w1pInfMul_ae ψ₁ u,
    value_w1pInfMul_ae ψ₂ u, W1p.value_add_ae ψ₁ ψ₂] with x hx hsum h1 h2 hψ
  rw [hx, hsum, Pi.add_apply, h1, h2, hψ, Pi.add_apply, add_mul]

/-- Left homogeneity of `w1pInfMul` with respect to real scalars. -/
theorem w1pInfMul_smul_left (c : ℝ) (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    w1pInfMul (c • ψ) u = c • w1pInfMul ψ u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_w1pInfMul_ae (c • ψ) u, W1p.value_smul_ae c (w1pInfMul ψ u),
    value_w1pInfMul_ae ψ u, W1p.value_smul_ae c ψ] with x hx hsm h1 hψ
  rw [hx, hsm, Pi.smul_apply, smul_eq_mul, h1, hψ, Pi.smul_apply, smul_eq_mul, mul_assoc]

end W1pInfMul

/-! ### 2. Transport Velocity Operators and the Weak Leibniz Identity -/

section TransportOperators

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma sum_inner_compLpL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Fin d → Lp (EuclideanSpace ℝ (Fin d)) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (∑ i : Fin d, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL p
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (g i))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), g i x⟫_ℝ := by
  let term : Fin d → Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL p _ (g i)
  have hcomp : ∀ i : Fin d, term i =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), g i x⟫_ℝ := fun i ↦ by
    filter_upwards [(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (g i)] with x hx
    simpa [term, innerSL_apply_apply] using hx
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, ae_all_iff.2 hcomp] with x hx1 hx2
  rw [hx1]; exact Finset.sum_congr rfl fun i _ ↦ hx2 i

/-- Weak divergence $\nabla \cdot \beta = \sum_{i=1}^d \langle e_i, \nabla \beta_i \rangle$ of
$\beta \in [W^{1,\infty}(\Omega)]^d$ in $L^\infty(\Omega)$. -/
@[expose] def vecWeakDiv (β : Fin d → W1p volume Ω ⊤) :
    Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL ⊤
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (W1p.gradient (β i))

theorem vecWeakDiv_def (β : Fin d → W1p volume Ω ⊤) :
    vecWeakDiv β = ∑ i : Fin d, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (W1p.gradient (β i)) := rfl

/-- Almost-everywhere evaluation of `vecWeakDiv β` on $\Omega$. -/
theorem vecWeakDiv_ae (β : Fin d → W1p volume Ω ⊤) :
    vecWeakDiv β =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (β i) x⟫_ℝ :=
  sum_inner_compLpL_ae (fun i ↦ W1p.gradient (β i))

@[simp] theorem vecWeakDiv_zero : vecWeakDiv (0 : Fin d → W1p volume Ω ⊤) = 0 := by
  refine Lp.ext ?_
  have hg0 : ∀ i : Fin d, W1p.gradient ((0 : Fin d → W1p volume Ω ⊤) i) = 0 :=
    fun i ↦ by rw [Pi.zero_apply, ← W1p.gradientL_apply, map_zero]
  filter_upwards [vecWeakDiv_ae (0 : Fin d → W1p volume Ω ⊤),
    Lp.coeFn_zero ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    ae_all_iff.2 fun _ : Fin d ↦ Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz hzi
  rw [hx, hz]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [hg0 i, hzi i, Pi.zero_apply, inner_zero_right]

/-- Additivity of `vecWeakDiv`. -/
theorem vecWeakDiv_add (β₁ β₂ : Fin d → W1p volume Ω ⊤) :
    vecWeakDiv (β₁ + β₂) = vecWeakDiv β₁ + vecWeakDiv β₂ := by
  simp only [vecWeakDiv_def, Pi.add_apply, W1p.gradient_add, map_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `vecWeakDiv`. -/
theorem vecWeakDiv_smul (c : ℝ) (β : Fin d → W1p volume Ω ⊤) :
    vecWeakDiv (c • β) = c • vecWeakDiv β := by
  simp only [vecWeakDiv_def, Pi.smul_apply, ← W1p.gradientL_apply, map_smul, Finset.smul_sum]

/-- Restriction compatibility for `vecWeakDiv` a.e. on `U ≤ Ω`. -/
theorem vecWeakDiv_restrictL_ae {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (β : Fin d → W1p volume Ω ⊤) :
    vecWeakDiv (fun i ↦ W1p.restrictL hU (β i)) =ᵐ[volume.restrict (U : Set _)] vecWeakDiv β := by
  filter_upwards [vecWeakDiv_ae (fun i ↦ W1p.restrictL hU (β i)),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) (vecWeakDiv_ae β),
    ae_all_iff.2 fun i ↦ W1p.gradient_restrictL_ae hU (β i)] with x hx1 hx2 hgi
  rw [hx1, hx2]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hgi i]

/-- $W^{1,\infty}$ seminorm $|\beta|_{1,\infty} = (\sum_{i=1}^d \|\nabla \beta_i\|_\infty^2)^{1/2}$.
-/
@[expose] def vecW1InfSeminorm (β : Fin d → W1p volume Ω ⊤) : ℝ :=
  (∑ i : Fin d, ‖W1p.gradient (β i)‖ ^ 2).sqrt

/-- Nonnegativity of `vecW1InfSeminorm`. -/
theorem vecW1InfSeminorm_nonneg (β : Fin d → W1p volume Ω ⊤) : 0 ≤ vecW1InfSeminorm β :=
  Real.sqrt_nonneg _

/-- Square identity for `vecW1InfSeminorm`. -/
theorem vecW1InfSeminorm_sq (β : Fin d → W1p volume Ω ⊤) :
    vecW1InfSeminorm β ^ 2 = ∑ i : Fin d, ‖W1p.gradient (β i)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem vecW1InfSeminorm_zero : vecW1InfSeminorm (0 : Fin d → W1p volume Ω ⊤) = 0 := by
  simp [vecW1InfSeminorm, ← W1p.gradientL_apply]

/-- Monotonicity of `vecW1InfSeminorm` under restriction `W1p.restrictL hU`. -/
theorem vecW1InfSeminorm_restrictL_le {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (β : Fin d → W1p volume Ω ⊤) :
    vecW1InfSeminorm (fun i ↦ W1p.restrictL hU (β i)) ≤ vecW1InfSeminorm β := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [Lp.norm_eq_lpNorm_of_ae_eq (W1p.gradient_restrictL_ae hU (β i))]
  exact lpNorm_le_norm_of_ae_eq_of_le
    (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.2 hU)) (ae_eq_refl _)

/-- Euclidean $L^\infty$ norm $\|\beta\|_\infty = (\sum_{i=1}^d \|\beta_i\|_\infty^2)^{1/2}$. -/
@[expose] def vecLInfNorm (β : Fin d → W1p volume Ω ⊤) : ℝ :=
  (∑ i : Fin d, ‖W1p.value (β i)‖ ^ 2).sqrt

/-- Nonnegativity of `vecLInfNorm`. -/
theorem vecLInfNorm_nonneg (β : Fin d → W1p volume Ω ⊤) : 0 ≤ vecLInfNorm β := Real.sqrt_nonneg _

/-- Square identity for `vecLInfNorm`. -/
theorem vecLInfNorm_sq (β : Fin d → W1p volume Ω ⊤) :
    vecLInfNorm β ^ 2 = ∑ i : Fin d, ‖W1p.value (β i)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem vecLInfNorm_zero : vecLInfNorm (0 : Fin d → W1p volume Ω ⊤) = 0 := by
  simp [vecLInfNorm, ← W1p.valueL_apply]

/-- Almost everywhere on $\Omega$, the Euclidean norm of $\beta(x)$ is bounded by
`vecLInfNorm β`. -/
theorem ae_sqrt_sum_value_sq_le_vecLInfNorm (β : Fin d → W1p volume Ω ⊤) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (∑ i : Fin d, (W1p.value (β i) x) ^ 2).sqrt ≤ vecLInfNorm β := by
  have hcomp : ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      |W1p.value (β i) x| ≤ ‖W1p.value (β i)‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using Lp.ae_norm_le_norm_top (W1p.value (β i))
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← sq_abs (W1p.value (β i) x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

/-- Convection directional derivative $\partial_\beta u = \beta \cdot \nabla u$ as a bounded
linear operator $W^{1,2}(\Omega) \to_L L^2(\Omega)$. -/
def convectionDerivL (β : Fin d → W1p volume Ω ⊤) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d, ((ContinuousLinearMap.mul ℝ ℝ).holderL
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ⊤ 2 2 (W1p.value (β i))).comp
    (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp W1p.gradientL)

/-- Convection directional derivative $\partial_\beta u = \beta \cdot \nabla u$ in $L^2(\Omega)$. -/
@[expose] def convectionDeriv (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := convectionDerivL β u

@[simp] theorem convectionDerivL_apply (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    convectionDerivL β u = convectionDeriv β u := rfl

/-- Almost-everywhere evaluation of `convectionDeriv β u` on $\Omega$. -/
theorem convectionDeriv_ae (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    convectionDeriv β u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ∑ i : Fin d, W1p.value (β i) x *
        ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient u x⟫_ℝ := by
  let term : Fin d → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i ↦
    (((ContinuousLinearMap.mul ℝ ℝ).holderL _ ⊤ 2 2 (W1p.value (β i))).comp
      (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 _).comp W1p.gradientL)) u
  have hterm : ∀ i : Fin d, term i =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value (β i) x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient u x⟫_ℝ :=
    fun i ↦ by
      dsimp only [term]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (p := ⊤) (q := 2) (r := 2)
          (W1p.value (β i)) _,
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (W1p.gradientL u)]
        with x hx1 hx2
      rw [hx1, ContinuousLinearMap.mul_apply', hx2, innerSL_apply_apply, W1p.gradientL_apply]
  have hsum : convectionDeriv β u = ∑ i : Fin d, term i := by
    rw [convectionDeriv, convectionDerivL, sum_apply]
  rw [hsum]; filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ term, ae_all_iff.2 hterm]
    with x hx1 hx2; rw [hx1]; exact Finset.sum_congr rfl fun i _ ↦ hx2 i

@[simp] theorem convectionDeriv_add (β : Fin d → W1p volume Ω ⊤) (u v : W1p volume Ω 2) :
    convectionDeriv β (u + v) = convectionDeriv β u + convectionDeriv β v :=
  map_add (convectionDerivL β) u v

@[simp] theorem convectionDeriv_smul (β : Fin d → W1p volume Ω ⊤) (c : ℝ) (u : W1p volume Ω 2) :
    convectionDeriv β (c • u) = c • convectionDeriv β u := map_smul (convectionDerivL β) c u

@[simp] theorem convectionDeriv_zero (β : Fin d → W1p volume Ω ⊤) : convectionDeriv β 0 = 0 :=
  map_zero (convectionDerivL β)

/-- $L^2(\Omega)$ bound `‖convectionDeriv β u‖ ≤ vecLInfNorm β * ‖W1p.gradient u‖`. -/
theorem norm_convectionDeriv_le (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    ‖convectionDeriv β u‖ ≤ vecLInfNorm β * ‖W1p.gradient u‖ := by
  have hle : ‖convectionDeriv β u‖ ≤ ‖vecLInfNorm β • W1p.gradient u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [convectionDeriv_ae β u, ae_sqrt_sum_value_sq_le_vecLInfNorm β,
      Lp.coeFn_smul (vecLInfNorm β) (W1p.gradient u)] with x hc hβ hsm
    have hcs : |∑ i : Fin d,
        W1p.value (β i) x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient u x⟫_ℝ| ≤
        (∑ i : Fin d, (W1p.value (β i) x) ^ 2).sqrt * ‖W1p.gradient u x‖ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
        (fun i ↦ |W1p.value (β i) x|)
        (fun i ↦ |⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient u x⟫_ℝ|)
      have hsq1 : (∑ i : Fin d, |W1p.value (β i) x| ^ 2).sqrt =
          (∑ i : Fin d, (W1p.value (β i) x) ^ 2).sqrt := by simp_rw [sq_abs]
      have hsq2 : (∑ i : Fin d, |⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient u x⟫_ℝ| ^ 2).sqrt =
          ‖W1p.gradient u x‖ := by
        simp_rw [sq_abs, EuclideanSpace.inner_single_left, map_one, one_mul]
        rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simpa only [abs_mul, hsq1, hsq2] using h
    rw [hc, Real.norm_eq_abs, hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (vecLInfNorm_nonneg β)]
    exact hcs.trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  exact hle.trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (vecLInfNorm_nonneg β)])

/-- Restriction compatibility for `convectionDeriv` a.e. on `U ≤ Ω`. -/
theorem convectionDeriv_restrictL_ae {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    convectionDeriv (fun i ↦ W1p.restrictL hU (β i)) (W1p.restrictL hU u)
      =ᵐ[volume.restrict (U : Set _)] convectionDeriv β u := by
  filter_upwards [convectionDeriv_ae (fun i ↦ W1p.restrictL hU (β i)) (W1p.restrictL hU u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) (convectionDeriv_ae β u),
    W1p.gradient_restrictL_ae hU u,
    ae_all_iff.2 fun i ↦ W1p.value_restrictL_ae hU (β i)] with x hx1 hx2 hgu hvi
  rw [hx1, hx2]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hvi i, hgu]

/-- Conservative weak flux divergence $\nabla \cdot (\beta u)$ as a bounded linear operator
$W^{1,2}(\Omega) \to_L L^2(\Omega)$. -/
def fluxWeakDivL (β : Fin d → W1p volume Ω ⊤) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d, (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).comp
    W1p.gradientL).comp (w1pInfMul (β i))

/-- Conservative weak flux divergence $\nabla \cdot (\beta u)$ in $L^2(\Omega)$. -/
@[expose] def fluxWeakDiv (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fluxWeakDivL β u

@[simp] theorem fluxWeakDivL_apply (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    fluxWeakDivL β u = fluxWeakDiv β u := rfl

/-- Almost-everywhere evaluation of `fluxWeakDiv β u` on $\Omega$. -/
theorem fluxWeakDiv_ae (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    fluxWeakDiv β u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦
      ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (w1pInfMul (β i) u) x⟫_ℝ := by
  simpa only [fluxWeakDiv, fluxWeakDivL, sum_apply, ContinuousLinearMap.comp_apply,
    W1p.gradientL_apply] using sum_inner_compLpL_ae (fun i ↦ W1p.gradient (w1pInfMul (β i) u))

/-- Almost-everywhere Leibniz identity:
`fluxWeakDiv β u x = vecWeakDiv β x * W1p.value u x + convectionDeriv β u x`. -/
theorem fluxWeakDiv_ae_eq (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    fluxWeakDiv β u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ vecWeakDiv β x * W1p.value u x + convectionDeriv β u x := by
  have hgi : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), ∀ i : Fin d,
      W1p.gradient (w1pInfMul (β i) u) x =
        W1p.value (β i) x • W1p.gradient u x + W1p.value u x • W1p.gradient (β i) x :=
    ae_all_iff.2 fun i ↦ gradient_w1pInfMul_ae (β i) u
  filter_upwards [fluxWeakDiv_ae β u, vecWeakDiv_ae β, convectionDeriv_ae β u, hgi]
    with x hf hd hc hg
  have hterm : ∀ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ),
      W1p.gradient (w1pInfMul (β i) u) x⟫_ℝ =
      W1p.value (β i) x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient u x⟫_ℝ +
      ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (β i) x⟫_ℝ * W1p.value u x := fun i ↦ by
    rw [hg i, inner_add_right, inner_smul_right, inner_smul_right]; ring
  rw [hf, hd, hc, show ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ),
      W1p.gradient (w1pInfMul (β i) u) x⟫_ℝ =
      (∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (β i) x⟫_ℝ) * W1p.value u x +
      ∑ i : Fin d, W1p.value (β i) x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient u x⟫_ℝ by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]; exact add_comm _ _]

/-- Exact Leibniz identity in $L^2(\Omega)$:
$\nabla \cdot (\beta u) = (\nabla \cdot \beta) u + \beta \cdot \nabla u$. -/
theorem fluxWeakDiv_eq_vecWeakDiv_smul_add_convectionDeriv
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    fluxWeakDiv β u = (vecWeakDiv β • W1p.value u :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) + convectionDeriv β u := by
  refine Lp.ext ?_
  filter_upwards [fluxWeakDiv_ae_eq β u,
    Lp.coeFn_add (vecWeakDiv β • W1p.value u :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (convectionDeriv β u),
    Lp.coeFn_lpSMul (r := 2) (vecWeakDiv β) (W1p.value u)] with x h1 h2 h3
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply', smul_eq_mul]

@[simp] theorem fluxWeakDiv_add (β : Fin d → W1p volume Ω ⊤) (u v : W1p volume Ω 2) :
    fluxWeakDiv β (u + v) = fluxWeakDiv β u + fluxWeakDiv β v := map_add (fluxWeakDivL β) u v

@[simp] theorem fluxWeakDiv_smul (β : Fin d → W1p volume Ω ⊤) (c : ℝ) (u : W1p volume Ω 2) :
    fluxWeakDiv β (c • u) = c • fluxWeakDiv β u := map_smul (fluxWeakDivL β) c u

@[simp] theorem fluxWeakDiv_zero (β : Fin d → W1p volume Ω ⊤) : fluxWeakDiv β 0 = 0 :=
  map_zero (fluxWeakDivL β)

/-- Restriction compatibility for `fluxWeakDiv` a.e. on `U ≤ Ω`. -/
theorem fluxWeakDiv_restrictL_ae {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    fluxWeakDiv (fun i ↦ W1p.restrictL hU (β i)) (W1p.restrictL hU u)
      =ᵐ[volume.restrict (U : Set _)] fluxWeakDiv β u := by
  filter_upwards [fluxWeakDiv_ae_eq (fun i ↦ W1p.restrictL hU (β i)) (W1p.restrictL hU u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) (fluxWeakDiv_ae_eq β u),
    vecWeakDiv_restrictL_ae hU β, W1p.value_restrictL_ae hU u,
    convectionDeriv_restrictL_ae hU β u] with x h1 h2 hd hv hc; rw [h1, h2, hd, hv, hc]

/-- Restriction compatibility for `fluxWeakDiv` in `Lp ℝ 2 (volume.restrict U)`. -/
theorem fluxWeakDiv_restrictL {U : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ Ω)
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    fluxWeakDiv (fun i ↦ W1p.restrictL hU (β i)) (W1p.restrictL hU u) =
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
        (by simpa only [one_smul] using
          Measure.restrict_mono_set volume (SetLike.coe_subset_coe.2 hU))
        (fluxWeakDiv β u) :=
  Lp.ext ((fluxWeakDiv_restrictL_ae hU β u).trans
    (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) _ _).symm)

end TransportOperators

/-! ### 3. Classical $C^1$ Bridge Constructors and Explicit Smooth Formulas -/

section SmoothBridge

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma memLp_top_of_contDiffOn_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) {M₀ : ℝ}
    (hM₀ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M₀) :
    MemLp f ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  memLp_top_of_bound (hf.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) (max M₀ 0)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
      by simpa [Real.norm_eq_abs] using (hM₀ x hx).trans (le_max_left M₀ 0))

private lemma memLp_top_gradient_of_contDiffOn_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) {M₁ : ℝ}
    (hM₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ f x‖ ≤ M₁) :
    MemLp (∇ f) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hgc : ContinuousOn (∇ f) Ω :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  refine memLp_top_of_bound (hgc.aestronglyMeasurable Ω.isOpen.measurableSet) (max M₁ 0) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))),
    toDual_gradient]
  exact (hM₁ x hx).trans (le_max_left M₁ 0)

/-- Construct $W^{1,\infty}(\Omega)$ from a $C^1$ function on `Ω` with bounded value and
derivative. -/
def w1pTopOfContDiffOn {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    {M₀ M₁ : ℝ} (hM₀ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M₀)
    (hM₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ f x‖ ≤ M₁) : W1p volume Ω ⊤ :=
  W1p.mk ((memLp_top_of_contDiffOn_bounds hf hM₀).toLp f)
    ((memLp_top_gradient_of_contDiffOn_bounds hf hM₁).toLp (∇ f))
    (((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hf).congr_ae
      (memLp_top_of_contDiffOn_bounds hf hM₀).coeFn_toLp.symm).congr_ae_deriv
      ((memLp_top_gradient_of_contDiffOn_bounds hf hM₁).coeFn_toLp.mono fun x hx ↦ by
        simp only [hx]))

/-- A.e. value representative of `w1pTopOfContDiffOn`. -/
theorem value_w1pTopOfContDiffOn_ae {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    {M₀ M₁ : ℝ} (hM₀ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M₀)
    (hM₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ f x‖ ≤ M₁) :
    W1p.value (w1pTopOfContDiffOn hf hM₀ hM₁) =ᵐ[volume.restrict (Ω : Set _)] f := by
  rw [w1pTopOfContDiffOn, W1p.value_mk]; exact (memLp_top_of_contDiffOn_bounds hf hM₀).coeFn_toLp

/-- A.e. gradient representative of `w1pTopOfContDiffOn`. -/
theorem gradient_w1pTopOfContDiffOn_ae {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    {M₀ M₁ : ℝ} (hM₀ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M₀)
    (hM₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ f x‖ ≤ M₁) :
    W1p.gradient (w1pTopOfContDiffOn hf hM₀ hM₁) =ᵐ[volume.restrict (Ω : Set _)] ∇ f := by
  rw [w1pTopOfContDiffOn, W1p.gradient_mk]
  exact (memLp_top_gradient_of_contDiffOn_bounds hf hM₁).coeFn_toLp

private lemma exists_w1pOfContDiffOn_of_isBounded {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure (Ω : Set _) ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ∃ u : W1p volume Ω p, W1p.value u =ᵐ[volume.restrict (Ω : Set _)] f ∧
      W1p.gradient u =ᵐ[volume.restrict (Ω : Set _)] ∇ f :=
  W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact hU hf hbdd.isCompact_closure
    subset_closure hΩU

/-- Construct $W^{1,\infty}(\Omega)$ on bounded $\Omega$ from a globally $C^1$ function. -/
def w1pTopOfContDiff (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) : W1p volume Ω ⊤ :=
  (exists_w1pOfContDiffOn_of_isBounded (p := ⊤) hbdd isOpen_univ (subset_univ _)
    hf.contDiffOn).choose

/-- A.e. value representative of `w1pTopOfContDiff`. -/
theorem value_w1pTopOfContDiff_ae (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    W1p.value (w1pTopOfContDiff hbdd hf) =ᵐ[volume.restrict (Ω : Set _)] f :=
  (exists_w1pOfContDiffOn_of_isBounded (p := ⊤) hbdd isOpen_univ (subset_univ _)
    hf.contDiffOn).choose_spec.1

/-- A.e. gradient representative of `w1pTopOfContDiff`. -/
theorem gradient_w1pTopOfContDiff_ae (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    W1p.gradient (w1pTopOfContDiff hbdd hf) =ᵐ[volume.restrict (Ω : Set _)] ∇ f :=
  (exists_w1pOfContDiffOn_of_isBounded (p := ⊤) hbdd isOpen_univ (subset_univ _)
    hf.contDiffOn).choose_spec.2

/-- Construct $W^{1,2}(\Omega)$ on bounded $\Omega$ from a $C^1$ function on
$U \supseteq \overline{\Omega}$. -/
def w1pTwoOfContDiffOn (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure (Ω : Set _) ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) : W1p volume Ω 2 :=
  (exists_w1pOfContDiffOn_of_isBounded (p := 2) hbdd hU hΩU hf).choose

/-- A.e. value representative of `w1pTwoOfContDiffOn`. -/
theorem value_w1pTwoOfContDiffOn_ae (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure (Ω : Set _) ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    W1p.value (w1pTwoOfContDiffOn hbdd hU hΩU hf) =ᵐ[volume.restrict (Ω : Set _)] f :=
  (exists_w1pOfContDiffOn_of_isBounded (p := 2) hbdd hU hΩU hf).choose_spec.1

/-- A.e. gradient representative of `w1pTwoOfContDiffOn`. -/
theorem gradient_w1pTwoOfContDiffOn_ae (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure (Ω : Set _) ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    W1p.gradient (w1pTwoOfContDiffOn hbdd hU hΩU hf) =ᵐ[volume.restrict (Ω : Set _)] ∇ f :=
  (exists_w1pOfContDiffOn_of_isBounded (p := 2) hbdd hU hΩU hf).choose_spec.2

/-- Explicit formula for `vecWeakDiv β` when weak gradients match classical gradients a.e. -/
theorem vecWeakDiv_ae_of_gradient_ae_eq {β : Fin d → W1p volume Ω ⊤}
    {b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, W1p.gradient (β i) =ᵐ[volume.restrict (Ω : Set _)] ∇ (b i)) :
    vecWeakDiv β =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ i : Fin d, fderiv ℝ (b i) x (EuclideanSpace.single i (1 : ℝ)) := by
  filter_upwards [vecWeakDiv_ae β, ae_all_iff.2 hg] with x hx hgi
  rw [hx]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hgi i, real_inner_comm, ← toDual_gradient (𝕜 := ℝ), toDual_apply_apply]

/-- Explicit formula for `convectionDeriv β u` on smooth a.e. representatives. -/
theorem convectionDeriv_ae_of_ae_eq {β : Fin d → W1p volume Ω ⊤} {u : W1p volume Ω 2}
    {b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbv : ∀ i, W1p.value (β i) =ᵐ[volume.restrict (Ω : Set _)] b i)
    (hug : W1p.gradient u =ᵐ[volume.restrict (Ω : Set _)] ∇ u₀) :
    convectionDeriv β u =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ i : Fin d, b i x * fderiv ℝ u₀ x (EuclideanSpace.single i (1 : ℝ)) := by
  filter_upwards [convectionDeriv_ae β u, ae_all_iff.2 hbv, hug] with x hx hbi hgu
  rw [hx]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hbi i, hgu, real_inner_comm, ← toDual_gradient (𝕜 := ℝ), toDual_apply_apply]

/-- Explicit formula for `fluxWeakDiv β u` on $C^1$ a.e. representatives. -/
theorem fluxWeakDiv_ae_of_ae_eq {β : Fin d → W1p volume Ω ⊤} {u : W1p volume Ω 2}
    {b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : ∀ i, ContDiffOn ℝ 1 (b i) Ω) (hu₀ : ContDiffOn ℝ 1 u₀ Ω)
    (hbv : ∀ i, W1p.value (β i) =ᵐ[volume.restrict (Ω : Set _)] b i)
    (hbg : ∀ i, W1p.gradient (β i) =ᵐ[volume.restrict (Ω : Set _)] ∇ (b i))
    (huv : W1p.value u =ᵐ[volume.restrict (Ω : Set _)] u₀)
    (hug : W1p.gradient u =ᵐ[volume.restrict (Ω : Set _)] ∇ u₀) :
    fluxWeakDiv β u =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∑ i : Fin d, fderiv ℝ (fun y ↦ b i y * u₀ y) x (EuclideanSpace.single i (1 : ℝ)) := by
  filter_upwards [fluxWeakDiv_ae_eq β u, vecWeakDiv_ae_of_gradient_ae_eq hbg,
    convectionDeriv_ae_of_ae_eq hbv hug, huv, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hf hd hc hv hxΩ
  rw [hf, hd, hc, hv]
  have hprod : ∀ i : Fin d, fderiv ℝ (fun y ↦ b i y * u₀ y) x (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (b i) x (EuclideanSpace.single i (1 : ℝ)) * u₀ x +
        b i x * fderiv ℝ u₀ x (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    have hdb := ((hb i).differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hxΩ)
    have hdu := (hu₀.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hxΩ)
    rw [(hdb.hasFDerivAt.fun_mul hdu.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]; ring
  simp_rw [hprod, Finset.sum_add_distrib, ← Finset.sum_mul]

end SmoothBridge

/-! ### 4. Continuous Convex-Closure Traces of $W^{1,\infty}(\Omega)$ -/

section ConvexClosureTrace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma lipschitzOnWith_exists_tendsto_closure
    {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {S : Set E} {K : ℝ≥0}
    (hf : LipschitzOnWith K f S) {x : E} (hx : x ∈ closure S) :
    ∃ y : ℝ, Tendsto f (𝓝[S] x) (𝓝 y) := by
  have hnb : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hnb.map f, fun ε hε ↦ ?_⟩)
  set r : ℝ := ε / (2 * ((K : ℝ) + 1)); have hr : 0 < r := div_pos hε (by positivity)
  refine ⟨f '' (S ∩ ball x r), image_mem_map (inter_mem_nhdsWithin S (ball_mem_nhds x hr)), ?_⟩
  rintro _ ⟨y, ⟨hyS, hyB⟩, rfl⟩ _ ⟨z, ⟨hzS, hzB⟩, rfl⟩
  have hdist : dist y z < 2 * r := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ < r + r := add_lt_add (mem_ball.1 hyB) (mem_ball.1 hzB)
      _ = 2 * r := by ring
  calc dist (f y) (f z) ≤ (K : ℝ) * dist y z := hf.dist_le_mul y hyS z hzS
    _ ≤ (K : ℝ) * (2 * r) := mul_le_mul_of_nonneg_left hdist.le K.2
    _ < ((K : ℝ) + 1) * (2 * r) := by nlinarith [hr]
    _ = ε := by dsimp only [r]; field_simp

private lemma abs_preciseRepresentative_le_of_isOpen {ψ : W1p volume Ω ⊤}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S)
    (hS_sub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcont : ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ)) S) :
    ∀ x ∈ S, |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ) x| ≤
      ‖W1p.value ψ‖ := by
  let pr := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ)
  have hae_S : ∀ᵐ y ∂(volume.restrict S), |pr y| ≤ ‖W1p.value ψ‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_sub (W1p.ae_eq_preciseRepresentative ψ),
      ae_restrict_of_ae_restrict_of_subset hS_sub (Lp.ae_norm_le_norm_top (W1p.value ψ))]
      with y hy1 hy2; simpa [pr, Real.norm_eq_abs, hy1] using hy2
  intro x hx; by_contra hgt; push Not at hgt
  let U₀ : Set S := {y : S | ‖W1p.value ψ‖ < |pr y|}
  have hU₀ : IsOpen U₀ :=
    isOpen_lt continuous_const (continuousOn_iff_continuous_domRestrict.1 hcont).abs
  have hpos := (hS_open.isOpenMap_subtype_val U₀ hU₀).measure_pos volume ⟨x, ⟨x, hx⟩, hgt, rfl⟩
  have haeU : ∀ᵐ y ∂(volume.restrict S), y ∉ Subtype.val '' U₀ := by
    filter_upwards [hae_S] with y hy ⟨z, hz, hzy⟩; exact not_lt_of_ge hy (hzy ▸ hz)
  have hnull : volume (Subtype.val '' U₀) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_restrict_iff' hS_open.measurableSet).1 haeU |>.mono
      fun y hy hyU ↦ ?_)
    obtain ⟨z, hz, rfl⟩ := hyU; exact hy z.2 ⟨z, hz, rfl⟩
  exact hpos.ne' hnull

private lemma exists_w1pInfClosureTrace (ψ : W1p volume Ω ⊤) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _)) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn g (closure S) ∧
      EqOn g (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ)) S ∧
      LipschitzOnWith ‖W1p.gradient ψ‖₊ g (closure S) ∧ (∀ x ∈ closure S, |g x| ≤ ‖W1p.value ψ‖) ∧
      EqOn g (extendFrom S (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ)))
        (closure S) := by
  let pr := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ)
  have hlipS := W1p.lipschitzOnWith_preciseRepresentative_of_convex ψ hS_conv hS_sub
  let g := extendFrom S pr
  have hcont : ContinuousOn g (closure S) :=
    continuousOn_extendFrom subset_rfl fun x hx ↦ lipschitzOnWith_exists_tendsto_closure hlipS hx
  have heqS : EqOn g pr S := extendFrom_extends hlipS.continuousOn
  have hlip_gS : LipschitzOnWith ‖W1p.gradient ψ‖₊ g S := fun x hx y hy ↦ by
    simpa only [heqS hx, heqS hy] using hlipS hx hy
  have hbd_cl : ∀ x ∈ closure S, |g x| ≤ ‖W1p.value ψ‖ := fun x hx ↦ by
    have _ : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    exact le_of_tendsto (tendsto_extendFrom (lipschitzOnWith_exists_tendsto_closure hlipS hx)).abs
      (eventually_of_mem self_mem_nhdsWithin
        (abs_preciseRepresentative_le_of_isOpen hS_open hS_sub hlipS.continuousOn))
  exact ⟨g, hcont, heqS, hlip_gS.closure hcont, hbd_cl, fun _ _ ↦ rfl⟩

/-- Unique continuous extension to `closure S` of the precise representative of a
$W^{1,\infty}(\Omega)$ function on an open convex subset $S \subseteq \Omega$. -/
def w1pInfClosureTrace (ψ : W1p volume Ω ⊤) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (exists_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).choose

/-- Continuity of `w1pInfClosureTrace` on `closure S`. -/
theorem continuousOn_w1pInfClosureTrace (ψ : W1p volume Ω ⊤) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _)) :
    ContinuousOn (w1pInfClosureTrace ψ S hS_open hS_conv hS_sub) (closure S) :=
  (exists_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).choose_spec.1

/-- On `S`, `w1pInfClosureTrace` agrees with `preciseRepresentative` of `ψ`. -/
theorem w1pInfClosureTrace_eq_preciseRepresentative_of_mem (ψ : W1p volume Ω ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    w1pInfClosureTrace ψ S hS_open hS_conv hS_sub x =
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ) x :=
  (exists_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).choose_spec.2.1 hx

/-- Lipschitz bound `‖W1p.gradient ψ‖₊` for `w1pInfClosureTrace` on `closure S`. -/
theorem lipschitzOnWith_w1pInfClosureTrace (ψ : W1p volume Ω ⊤) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _)) :
    LipschitzOnWith ‖W1p.gradient ψ‖₊ (w1pInfClosureTrace ψ S hS_open hS_conv hS_sub) (closure S) :=
  (exists_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).choose_spec.2.2.1

/-- Pointwise Lipschitz difference bound for `w1pInfClosureTrace` on `closure S`. -/
theorem abs_w1pInfClosureTrace_sub_le (ψ : W1p volume Ω ⊤) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _))
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    |w1pInfClosureTrace ψ S hS_open hS_conv hS_sub x -
        w1pInfClosureTrace ψ S hS_open hS_conv hS_sub y| ≤ ‖W1p.gradient ψ‖ * dist x y := by
  simpa only [Real.dist_eq, coe_nnNorm] using
    (lipschitzOnWith_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).dist_le_mul x hx y hy

/-- Uniform $L^\infty$ bound `|w1pInfClosureTrace ... x| ≤ ‖W1p.value ψ‖` on `closure S`. -/
theorem abs_w1pInfClosureTrace_le (ψ : W1p volume Ω ⊤) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure S) :
    |w1pInfClosureTrace ψ S hS_open hS_conv hS_sub x| ≤ ‖W1p.value ψ‖ :=
  (exists_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).choose_spec.2.2.2.1 x hx

/-- On `closure S ∩ Ω`, `w1pInfClosureTrace` agrees with the interior `preciseRepresentative`. -/
theorem w1pInfClosureTrace_eq_preciseRepresentative_of_mem_dom (ψ : W1p volume Ω ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) {x : EuclideanSpace ℝ (Fin d)} (hxS : x ∈ closure S)
    (hxΩ : x ∈ (Ω : Set _)) :
    w1pInfClosureTrace ψ S hS_open hS_conv hS_sub x =
      TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value ψ) x := by
  have hcl := (exists_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).choose_spec.2.2.2.2 hxS
  have hca := (W1p.continuousOn_preciseRepresentative (ENNReal.natCast_lt_top _) ψ).continuousAt
    (Ω.isOpen.mem_nhds hxΩ)
  exact hcl.trans (extendFrom_eq hxS hca.continuousWithinAt.tendsto)

/-- Consistency of `w1pInfClosureTrace` with a continuous representative on `closure S`. -/
theorem w1pInfClosureTrace_eq_of_continuousOn (ψ : W1p volume Ω ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (closure S)) (hψg : W1p.value ψ =ᵐ[volume.restrict S] g)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure S) :
    w1pInfClosureTrace ψ S hS_open hS_conv hS_sub x = g x := by
  have heq_pr := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn hS_open
    ((W1p.hasWeakFDerivOn ψ).locallyIntegrableOn.mono_set hS_sub) hψg (hg.mono subset_closure)
  have hcl := (exists_w1pInfClosureTrace ψ S hS_open hS_conv hS_sub).choose_spec.2.2.2.2 hx
  exact hcl.trans (extendFrom_eq hx (((hg x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
    (eventually_of_mem self_mem_nhdsWithin heq_pr.symm)))

/-- Agreement of `w1pInfClosureTrace` on overlapping closures `closure S₁ ∩ closure S₂ ∩ Ω`. -/
theorem w1pInfClosureTrace_eq_of_mem_inter_closure (ψ : W1p volume Ω ⊤)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁_open : IsOpen S₁) (hS₁_conv : Convex ℝ S₁) (hS₁_sub : S₁ ⊆ (Ω : Set _))
    (hS₂_open : IsOpen S₂) (hS₂_conv : Convex ℝ S₂) (hS₂_sub : S₂ ⊆ (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin d)} (hx₁ : x ∈ closure S₁) (hx₂ : x ∈ closure S₂)
    (hxΩ : x ∈ (Ω : Set _)) :
    w1pInfClosureTrace ψ S₁ hS₁_open hS₁_conv hS₁_sub x =
      w1pInfClosureTrace ψ S₂ hS₂_open hS₂_conv hS₂_sub x :=
  (w1pInfClosureTrace_eq_preciseRepresentative_of_mem_dom ψ
    hS₁_open hS₁_conv hS₁_sub hx₁ hxΩ).trans
    (w1pInfClosureTrace_eq_preciseRepresentative_of_mem_dom ψ
      hS₂_open hS₂_conv hS₂_sub hx₂ hxΩ).symm

/-- Continuous extension to `closure S` of a vector transport velocity field
`β ∈ [W^{1,\infty}(\Omega)]^d` on an open convex subset `S ⊆ Ω`. -/
@[expose] def vecClosureTrace (β : Fin d → W1p volume Ω ⊤) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x ↦ WithLp.toLp 2 (fun i ↦ w1pInfClosureTrace (β i) S hS_open hS_conv hS_sub x)

@[simp, grind =] theorem vecClosureTrace_apply (β : Fin d → W1p volume Ω ⊤)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecClosureTrace β S hS_open hS_conv hS_sub x i =
      w1pInfClosureTrace (β i) S hS_open hS_conv hS_sub x := rfl

/-- Continuity of `vecClosureTrace` on `closure S`. -/
theorem continuousOn_vecClosureTrace (β : Fin d → W1p volume Ω ⊤)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) :
    ContinuousOn (vecClosureTrace β S hS_open hS_conv hS_sub) (closure S) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun i ↦ continuousOn_w1pInfClosureTrace (β i) S hS_open hS_conv hS_sub)

/-- Euclidean Lipschitz bound `vecW1InfSeminorm β * dist x y` for `vecClosureTrace` on `closure S`.
-/
theorem norm_vecClosureTrace_sub_le (β : Fin d → W1p volume Ω ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure S) (hy : y ∈ closure S) :
    ‖vecClosureTrace β S hS_open hS_conv hS_sub x -
        vecClosureTrace β S hS_open hS_conv hS_sub y‖ ≤ vecW1InfSeminorm β * dist x y := by
  have hsq : ‖vecClosureTrace β S hS_open hS_conv hS_sub x -
      vecClosureTrace β S hS_open hS_conv hS_sub y‖ ^ 2 ≤ (vecW1InfSeminorm β * dist x y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, vecW1InfSeminorm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [PiLp.sub_apply, vecClosureTrace_apply, sq_abs, mul_pow] using pow_le_pow_left₀
      (abs_nonneg _) (abs_w1pInfClosureTrace_sub_le (β i) hS_open hS_conv hS_sub hx hy) 2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (vecW1InfSeminorm_nonneg β) dist_nonneg)] at hrt

/-- Unit-normal Lipschitz bound for `vecClosureTrace` on `closure S`. -/
theorem abs_inner_vecClosureTrace_sub_le (β : Fin d → W1p volume Ω ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    |⟪vecClosureTrace β S hS_open hS_conv hS_sub x, n⟫_ℝ -
        ⟪vecClosureTrace β S hS_open hS_conv hS_sub y, n⟫_ℝ| ≤ vecW1InfSeminorm β * dist x y := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [hn, mul_one]; exact norm_vecClosureTrace_sub_le β hS_open hS_conv hS_sub hx hy)

/-- Uniform Euclidean norm bound `‖vecClosureTrace β S ... x‖ ≤ vecLInfNorm β` on `closure S`. -/
theorem norm_vecClosureTrace_le (β : Fin d → W1p volume Ω ⊤) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) (hS_sub : S ⊆ (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure S) :
    ‖vecClosureTrace β S hS_open hS_conv hS_sub x‖ ≤ vecLInfNorm β := by
  have hsq : ‖vecClosureTrace β S hS_open hS_conv hS_sub x‖ ^ 2 ≤ vecLInfNorm β ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, vecLInfNorm_sq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [vecClosureTrace_apply, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_w1pInfClosureTrace_le (β i) hS_open hS_conv hS_sub hx) 2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (vecLInfNorm_nonneg β)] at hrt

/-- Consistency of `vecClosureTrace` with a continuous vector representative on `closure S`. -/
theorem vecClosureTrace_eq_of_continuousOn (β : Fin d → W1p volume Ω ⊤)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ (Ω : Set _)) {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, ContinuousOn (f i) (closure S))
    (hβf : ∀ i, W1p.value (β i) =ᵐ[volume.restrict S] f i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure S) :
    vecClosureTrace β S hS_open hS_conv hS_sub x = WithLp.toLp 2 (fun i ↦ f i x) := by
  ext i; exact w1pInfClosureTrace_eq_of_continuousOn (β i) hS_open hS_conv hS_sub (hf i) (hβf i) hx

/-- Agreement of `vecClosureTrace` on overlapping closures `closure S₁ ∩ closure S₂ ∩ Ω`. -/
theorem vecClosureTrace_eq_of_mem_inter_closure (β : Fin d → W1p volume Ω ⊤)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁_open : IsOpen S₁) (hS₁_conv : Convex ℝ S₁) (hS₁_sub : S₁ ⊆ (Ω : Set _))
    (hS₂_open : IsOpen S₂) (hS₂_conv : Convex ℝ S₂) (hS₂_sub : S₂ ⊆ (Ω : Set _))
    {x : EuclideanSpace ℝ (Fin d)} (hx₁ : x ∈ closure S₁) (hx₂ : x ∈ closure S₂)
    (hxΩ : x ∈ (Ω : Set _)) :
    vecClosureTrace β S₁ hS₁_open hS₁_conv hS₁_sub x =
      vecClosureTrace β S₂ hS₂_open hS₂_conv hS₂_sub x := by
  ext i; exact w1pInfClosureTrace_eq_of_mem_inter_closure (β i) hS₁_open hS₁_conv hS₁_sub
    hS₂_open hS₂_conv hS₂_sub hx₁ hx₂ hxΩ

end ConvexClosureTrace

/-! ### 5. Polyhedral Sobolev Gauss--Green Identity for `fluxWeakDiv` -/

section PolyhedralGaussGreen

private lemma setIntegral_hausdorff_cast {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {S : Set E} {f : E → ℝ} : ∫ y in S, f y ∂μHE[n₁] = ∫ y in S, f y ∂μHE[n₂] := by
  cases h; rfl

private lemma integrableOn_continuous_mul_memLp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {S K : Set E}
    (hS : MeasurableSet S) (hK : IsCompact K) (hSK : S ⊆ K)
    (hfin : IsFiniteMeasure (μ.restrict S)) {g f : E → ℝ} (hg : Continuous g)
    (hf : MemLp f 2 (μ.restrict S)) : IntegrableOn (fun x ↦ g x * f x) S μ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact (MemLp.of_bound (p := 2) hg.aestronglyMeasurable M
    ((ae_restrict_mem hS).mono fun x hx ↦ hM x (hSK hx))).integrable_mul hf

private lemma polyhedronFacetTrace_w1pInfMul_ae {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : Type*} [Finite κ]
    {ν : κ → EuclideanSpace ℝ (Fin d)} {c : κ → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (hsub : openPolyhedron ν c ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (j : κ) (ψ : W1p volume Ω ⊤) (u : W1p volume Ω 2) :
    W1p.polyhedronFacetTrace (by simp) hbdd j
        (w1pInfMul (W1p.restrictL (U := openPolyhedronOpens ν c) hsub ψ)
          (W1p.restrictL (U := openPolyhedronOpens ν c) hsub u))
      =ᵐ[(μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (polyhedronFacet ν c j)]
      fun y ↦ w1pInfClosureTrace ψ (openPolyhedron ν c) (isOpen_openPolyhedron ν c)
        (convex_openPolyhedron ν c) hsub y *
        W1p.polyhedronFacetTrace (by simp) hbdd j
          (W1p.restrictL (U := openPolyhedronOpens ν c) hsub u) y := by
  let μj : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (polyhedronFacet ν c j)
  let ψ_tr := w1pInfClosureTrace ψ (openPolyhedron ν c) (isOpen_openPolyhedron ν c)
    (convex_openPolyhedron ν c) hsub
  have hψ_cont := continuousOn_w1pInfClosureTrace ψ (openPolyhedron ν c)
    (isOpen_openPolyhedron ν c) (convex_openPolyhedron ν c) hsub
  have hfacet_cl : polyhedronFacet ν c j ⊆ closure (openPolyhedron ν c) :=
    inter_subset_left.trans frontier_subset_closure
  have hψ_top : MemLp ψ_tr ⊤ μj := by
    refine memLp_top_of_bound ((hψ_cont.mono hfacet_cl).aestronglyMeasurable
      (measurableSet_polyhedronFacet ν c j)) ‖W1p.value ψ‖ ?_
    filter_upwards [ae_restrict_mem (measurableSet_polyhedronFacet ν c j)] with y hy
    simpa [Real.norm_eq_abs] using abs_w1pInfClosureTrace_le ψ (isOpen_openPolyhedron ν c)
      (convex_openPolyhedron ν c) hsub (hfacet_cl hy)
  let L₁ := (W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (ν := ν) (c := c)
    (by simp) hbdd j).comp (w1pInfMul (W1p.restrictL (U := openPolyhedronOpens ν c) hsub ψ))
  let L₂ := ((ContinuousLinearMap.mul ℝ ℝ).holderL μj ⊤ 2 2 (hψ_top.toLp ψ_tr)).comp
    (W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (ν := ν) (c := c)
      (by simp) hbdd j)
  have hL : L₁ = L₂ := by
    have hd := W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
      (F := EuclideanSpace ℝ (Fin d)) (p := 2) (by simp) hbdd (ν := ν) (c := c)
    refine ContinuousLinearMap.ext fun w ↦ DenseRange.induction_on hd w
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ Lp.ext ?_
    set wφ := W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hval_φ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : openPolyhedronOpens ν c ≤ ⊤) φ
    have hval_mul : W1p.value
        (w1pInfMul (W1p.restrictL (U := openPolyhedronOpens ν c) hsub ψ) wφ)
        =ᵐ[volume.restrict (openPolyhedron ν c)] fun y ↦ ψ_tr y * φ y := by
      filter_upwards [value_w1pInfMul_ae (W1p.restrictL (U :=
        openPolyhedronOpens ν c) hsub ψ) wφ,
        W1p.value_restrictL_ae (U := openPolyhedronOpens ν c) hsub ψ, hval_φ,
        ae_restrict_of_ae_restrict_of_subset hsub (W1p.ae_eq_preciseRepresentative ψ),
        ae_restrict_mem (isOpen_openPolyhedron ν c).measurableSet] with y hm hψr hφy hpr hyS
      rw [hm, hψr, hφy, hpr, ← w1pInfClosureTrace_eq_preciseRepresentative_of_mem ψ
        (isOpen_openPolyhedron ν c) (convex_openPolyhedron ν c) hsub hyS]
    have htr₁ := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (by simp) hbdd j
      (hψ_cont.mul φ.continuous.continuousOn) hval_mul
    have htr_φ := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (by simp) hbdd j
      φ.continuous.continuousOn hval_φ
    have htr₂ : L₂ wφ =ᵐ[μj] fun y ↦ ψ_tr y * φ y := by
      simp only [L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
      filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (p := ⊤) (q := 2) (r := 2)
        (hψ_top.toLp ψ_tr) _, hψ_top.coeFn_toLp, htr_φ] with y hy1 hy2 hy3
      rw [hy1, ContinuousLinearMap.mul_apply', hy2, hy3]
    exact htr₁.trans htr₂.symm
  change L₁ (W1p.restrictL (U := openPolyhedronOpens ν c) hsub u) =ᵐ[μj] _
  rw [hL]; simp only [L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (p := ⊤) (q := 2) (r := 2)
    (hψ_top.toLp ψ_tr) _, hψ_top.coeFn_toLp] with y hy1 hy2
  rw [hy1, ContinuousLinearMap.mul_apply', hy2]

/-- **Polyhedral Sobolev Gauss--Green integration by parts for `fluxWeakDiv β u`.** -/
theorem setIntegral_openPolyhedron_fluxWeakDiv_mul {d : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin d))] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ : Type*} [Fintype κ] {ν : κ → EuclideanSpace ℝ (Fin d)} (hν : ∀ j : κ, ‖ν j‖ = 1)
    (hdist : Pairwise fun j₁ j₂ ↦ ν j₁ ≠ ν j₂) {c : κ → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (hsub : openPolyhedron ν c ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume Ω 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ∫ x in openPolyhedron ν c, fluxWeakDiv β u x * χ x =
      -(∫ x in openPolyhedron ν c, W1p.value u x *
          (∑ i : Fin d, W1p.value (β i) x * fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)))) +
        ∑ j : κ, ∫ y in polyhedronFacet ν c j,
          ⟪vecClosureTrace β (openPolyhedron ν c) (isOpen_openPolyhedron ν c)
              (convex_openPolyhedron ν c) hsub y, ν j⟫_ℝ *
            W1p.polyhedronFacetTrace (by simp) hbdd j
              (W1p.restrictL (U :=
                openPolyhedronOpens ν c) hsub u) y * χ y ∂μHE[d - 1] := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1 = d - 1 := by simp
  have hfin_P : IsFiniteMeasure (volume.restrict (openPolyhedron ν c)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) hbdd.isCompact_closure.measure_lt_top⟩
  let w : Fin d → W1p volume (openPolyhedronOpens ν c) 2 := fun i ↦
    w1pInfMul (W1p.restrictL (U := openPolyhedronOpens ν c) hsub (β i))
      (W1p.restrictL (U := openPolyhedronOpens ν c) hsub u)
  have hint_v : ∀ i : Fin d, IntegrableOn (fun x ↦
      fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)) * W1p.value (w i) x)
      (openPolyhedron ν c) volume := fun i ↦
    integrableOn_continuous_mul_memLp (isOpen_openPolyhedron ν c).measurableSet
      hbdd.isCompact_closure subset_closure hfin_P
      ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (Lp.memLp (W1p.value (w i)))
  have hint_g : ∀ i : Fin d, IntegrableOn (fun x ↦
      χ x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (w i) x⟫_ℝ)
      (openPolyhedron ν c) volume := fun i ↦
    integrableOn_continuous_mul_memLp (isOpen_openPolyhedron ν c).measurableSet
      hbdd.isCompact_closure subset_closure hfin_P hχ.continuous
      ((Lp.memLp (W1p.gradient (w i))).const_inner (EuclideanSpace.single i (1 : ℝ)))
  have hsum_eq :
      (∑ i : Fin d, ∫ x in openPolyhedron ν c,
          fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)) * W1p.value (w i) x) +
        (∑ i : Fin d, ∫ x in openPolyhedron ν c,
          χ x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (w i) x⟫_ℝ) =
      ∑ j : κ, ∫ y in polyhedronFacet ν c j,
        ⟪vecClosureTrace β (openPolyhedron ν c) (isOpen_openPolyhedron ν c)
            (convex_openPolyhedron ν c) hsub y, ν j⟫_ℝ *
          W1p.polyhedronFacetTrace (by simp) hbdd j
            (W1p.restrictL (U := openPolyhedronOpens ν c) hsub u) y * χ y ∂μHE[d - 1] := by
    have hlhs :
        (∑ i : Fin d, ∫ x in openPolyhedron ν c,
            fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)) * W1p.value (w i) x) +
          (∑ i : Fin d, ∫ x in openPolyhedron ν c,
            χ x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (w i) x⟫_ℝ) =
        ∑ i : Fin d, ∑ j : κ, ⟪EuclideanSpace.single i (1 : ℝ), ν j⟫_ℝ *
          ∫ y in polyhedronFacet ν c j,
            χ y * W1p.polyhedronFacetTrace (by simp) hbdd j (w i) y
              ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_add (hint_v i) (hint_g i)]
      exact W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
        (by simp) hν hdist hbdd (w i) hχ (EuclideanSpace.single i (1 : ℝ))
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfin_j : IsFiniteMeasure
        ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (polyhedronFacet ν c j)) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd j⟩
    have hint_j : ∀ i : Fin d, IntegrableOn (fun y ↦
        ⟪EuclideanSpace.single i (1 : ℝ), ν j⟫_ℝ *
          (χ y * W1p.polyhedronFacetTrace (by simp) hbdd j (w i) y))
        (polyhedronFacet ν c j) μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun i ↦
      (integrableOn_continuous_mul_memLp (measurableSet_polyhedronFacet ν c j)
        hbdd.isCompact_closure (inter_subset_left.trans frontier_subset_closure) hfin_j
        hχ.continuous (Lp.memLp (W1p.polyhedronFacetTrace (by simp) hbdd j (w i)))).const_mul _
    rw [← setIntegral_hausdorff_cast hdim]; simp only [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_j i]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i ↦ polyhedronFacetTrace_w1pInfMul_ae hbdd hsub j (β i) u]
      with y hy
    have hdot : ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), ν j⟫_ℝ *
          w1pInfClosureTrace (β i) (openPolyhedron ν c) (isOpen_openPolyhedron ν c)
            (convex_openPolyhedron ν c) hsub y =
        ⟪vecClosureTrace β (openPolyhedron ν c) (isOpen_openPolyhedron ν c)
            (convex_openPolyhedron ν c) hsub y, ν j⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [EuclideanSpace.inner_single_left, vecClosureTrace_apply]
    rw [← hdot, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hy i]; ring
  have hlhs_int :
      ∑ i : Fin d, ∫ x in openPolyhedron ν c,
          χ x * ⟪EuclideanSpace.single i (1 : ℝ), W1p.gradient (w i) x⟫_ℝ =
        ∫ x in openPolyhedron ν c, fluxWeakDiv β u x * χ x := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_g i]; refine integral_congr_ae ?_
    have hgi : ∀ i : Fin d, W1p.gradient (w i) =ᵐ[volume.restrict (openPolyhedron ν c)]
        W1p.gradient (w1pInfMul (β i) u) := fun i ↦ by
      have hw_eq : w i = W1p.restrictL (U :=
        openPolyhedronOpens ν c) hsub (w1pInfMul (β i) u) :=
        (restrictL_w1pInfMul (U := openPolyhedronOpens ν c) hsub (β i) u).symm
      rw [hw_eq]
      exact W1p.gradient_restrictL_ae (U :=
        openPolyhedronOpens ν c) hsub (w1pInfMul (β i) u)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (fluxWeakDiv_ae β u),
      ae_all_iff.2 hgi] with x hf hg
    rw [hf, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hg i, mul_comm]
  have hrhs_int :
      ∑ i : Fin d, ∫ x in openPolyhedron ν c,
          fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)) * W1p.value (w i) x =
        ∫ x in openPolyhedron ν c, W1p.value u x *
          (∑ i : Fin d, W1p.value (β i) x * fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ))) := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_v i]; refine integral_congr_ae ?_
    have hvi : ∀ i : Fin d, W1p.value (w i) =ᵐ[volume.restrict (openPolyhedron ν c)]
        fun x ↦ W1p.value (β i) x * W1p.value u x := fun i ↦ by
      filter_upwards [value_w1pInfMul_ae (W1p.restrictL (U :=
        openPolyhedronOpens ν c) hsub (β i))
          (W1p.restrictL (U := openPolyhedronOpens ν c) hsub u),
        W1p.value_restrictL_ae (U := openPolyhedronOpens ν c) hsub (β i),
        W1p.value_restrictL_ae (U := openPolyhedronOpens ν c) hsub u] with x hm h1 h2
      rw [hm, h1, h2]
    filter_upwards [ae_all_iff.2 hvi] with x hx
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]; ring
  rw [hlhs_int, hrhs_int] at hsum_eq
  exact eq_neg_add_of_add_eq hsum_eq

end PolyhedralGaussGreen

/-! ### 6. Concrete Non-Vacuity Witness on the Unit Cube `(0, 1)^{n+1}` -/

section UnitCubeWitness

private lemma coordinate_transport_witness {d : ℕ} (Q : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : IsBounded (Q : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (β : Fin d → W1p volume Q ⊤) (u : W1p volume Q 2),
      vecWeakDiv β =ᵐ[volume.restrict (Q : Set _)] (fun _ ↦ (d : ℝ)) ∧
      fluxWeakDiv β u =ᵐ[volume.restrict (Q : Set _)] (fun _ ↦ (d : ℝ)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) hbdd.isCompact_closure.measure_lt_top⟩
  have hcont : ∀ i : Fin d, ContDiff ℝ 1 (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun i ↦ (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).contDiff
  let β : Fin d → W1p volume Q ⊤ := fun i ↦ w1pTopOfContDiff hbdd (hcont i)
  let u : W1p volume Q 2 := W1p.const 1
  have hbv : ∀ i, W1p.value (β i) =ᵐ[volume.restrict (Q : Set _)] (EuclideanSpace.proj i) :=
    fun i ↦ value_w1pTopOfContDiff_ae hbdd (hcont i)
  have hbg : ∀ i, W1p.gradient (β i) =ᵐ[volume.restrict (Q : Set _)] ∇ (EuclideanSpace.proj i) :=
    fun i ↦ gradient_w1pTopOfContDiff_ae hbdd (hcont i)
  have hcoord : ∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) → ℝ) x
        (EuclideanSpace.single i (1 : ℝ)) = 1 := fun i x ↦ by
    rw [(EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.fderiv]; simp
  refine ⟨β, u, ?_, ?_⟩
  · filter_upwards [vecWeakDiv_ae_of_gradient_ae_eq hbg] with x hx
    rw [hx]; simp_rw [hcoord]; simp
  · have huv : W1p.value u =ᵐ[volume.restrict (Q : Set _)] fun _ ↦ (1 : ℝ) := by
      rw [W1p.value_const]
      exact Lp.coeFn_const 2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
    have hug : W1p.gradient u =ᵐ[volume.restrict (Q : Set _)]
        gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) := by
      have hg0 : W1p.gradient u = 0 := W1p.gradient_const (1 : ℝ)
      have hgrad0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 := by
        ext x; simp [gradient]
      rw [hg0, hgrad0]; exact Lp.coeFn_zero _ 2 _
    filter_upwards [fluxWeakDiv_ae_of_ae_eq (fun i ↦ (hcont i).contDiffOn)
      contDiffOn_const hbv hbg huv hug] with x hx
    rw [hx]; simp_rw [mul_one, hcoord]; simp

/-- Non-vacuity witness on the open unit cube $Q = (0, 1)^{n+1}$ (`n : ℕ`): $\beta(x) = x$ belongs
to $[W^{1,\infty}(Q)]^{n+1}$ with $\nabla \cdot \beta = n + 1$ and $\nabla \cdot (\beta \cdot 1) =
n + 1$ a.e. on $Q$. -/
theorem unitCube_transport_witness (n : ℕ) :
    ∃ (β : Fin (n + 1) → W1p volume
        (openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))) ⊤)
      (u : W1p volume
        (openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1))) 2),
      vecWeakDiv β =ᵐ[volume.restrict
        (openPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)))]
        (fun _ ↦ ((n + 1 : ℕ) : ℝ)) ∧
      fluxWeakDiv β u =ᵐ[volume.restrict
        (openPolyhedron (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)))]
        (fun _ ↦ ((n + 1 : ℕ) : ℝ)) :=
  coordinate_transport_witness
    (openPolyhedronOpens (unitCubeNormal (n + 1)) (unitCubeThreshold (n + 1)))
    (nonempty_and_isBounded_openPolyhedron_unitCube (n + 1)).2

end UnitCubeWitness

end WeakGalerkin

end
