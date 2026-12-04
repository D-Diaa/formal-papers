module

public import PaperLib.Optimization.InteriorPoint.SelfConcordant
public import Mathlib.Analysis.InnerProductSpace.Defs

import PaperLib.Optimization.SelfConcordant.Trilinear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dikin Ellipsoid, Loewner Hessian Sandwich, and Self-Concordant Damped Newton Methods

General real normed-space and inner-product-space theory of Nesterov–Nemirovskii self-concordant
functions on open convex domains `Q ⊆ E`, Dikin ellipsoids, the two-sided Hessian Loewner
sandwich, the variational Newton decrement, damped Newton global decrease, and pure Newton local
quadratic contraction.

## Main declarations

In `PaperLib.Optimization.SelfConcordantISSQuantum`, built directly on
`Optimization.InteriorPoint.IsSelfConcordantOn`,
`Optimization.InteriorPoint.IsClosedSelfConcordantOn`, and
`Optimization.InteriorPoint.dikinBall`:

- **Polytope logarithmic barrier**:
  `isClosedSelfConcordantOn_polytopeLogBarrier`.
- **Two-sided Hessian Loewner sandwich**:
  `hessian_loewnerSandwich_dikin`.
- **Newton decrement, local-norm transport, damped Newton decrease, and local quadratic
  convergence**:
  `newtonDecrement`,
  `newtonDecrement_nonneg`,
  `localNorm_le_of_dikin`,
  `localNorm_base_le_of_dikin`,
  `abs_fderiv_le_newtonDecrement_mul_localNorm`,
  `abs_fderiv_le_newtonDecrement_mul_localNorm_of_newtonDir`,
  `newtonDecrement_eq_localNorm_of_newtonDir`,
  `fderiv_newtonDir_eq_sq_newtonDecrement`,
  `dampedNewton_step_decrease`,
  `newton_localQuadratic_decrement`.
-/

public section

open Filter Set Optimization.InteriorPoint
open scoped ContDiff Matrix InnerProductSpace Topology

namespace PaperLib.Optimization.SelfConcordantISSQuantum

/-! ### 1. Polytope Logarithmic Barrier Closed Self-Concordance -/

section PolytopeBarrier

/-- Explicit verification that the polytope logarithmic barrier
`x ↦ -∑ i : ι, Real.log (b i - ⟪a i, x⟫_ℝ)` is closed self-concordant on the open polytope
`{x : H | ∀ i, ⟪a i, x⟫_ℝ < b i}` in any real inner product space `H`. -/
theorem isClosedSelfConcordantOn_polytopeLogBarrier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] (a : ι → H) (b : ι → ℝ) :
    Optimization.InteriorPoint.IsClosedSelfConcordantOn
      (fun x : H ↦ -∑ i : ι, Real.log (b i - ⟪a i, x⟫_ℝ))
      {x : H | ∀ i : ι, ⟪a i, x⟫_ℝ < b i} := by
  let L : ι → H →L[ℝ] ℝ := fun i ↦ -(innerSL ℝ (a i))
  let fᵢ : ι → H → ℝ := fun i x ↦ -Real.log (L i x + b i)
  let Qᵢ : ι → Set H := fun i ↦ (fun x : H ↦ L i x + b i) ⁻¹' Ioi (0 : ℝ)
  have hᵢ : ∀ i : ι, Optimization.InteriorPoint.IsClosedSelfConcordantOn (fᵢ i) (Qᵢ i) :=
    fun i ↦ Optimization.InteriorPoint.isClosedSelfConcordantOn_neg_log.comp_affine (L i) (b i)
  have hsum := IsClosedSelfConcordantOn.sum hᵢ
  have hfun : (fun x : H ↦ ∑ i : ι, fᵢ i x) =
      fun x : H ↦ -∑ i : ι, Real.log (b i - ⟪a i, x⟫_ℝ) := by
    ext x
    simp [fᵢ, L, sub_eq_neg_add, Finset.sum_neg_distrib]
  have hdom : (⋂ i : ι, Qᵢ i) = {x : H | ∀ i : ι, ⟪a i, x⟫_ℝ < b i} := by
    ext x
    simp [Qᵢ, L]
  simpa only [hfun, hdom] using hsum

end PolytopeBarrier

/-! ### 2. Dikin Ellipsoid Geometry and Two-Sided Hessian Loewner Sandwich -/

section DikinAndSandwich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ray_mem_of_endpoints' {Q : Set E} (hQ : Convex ℝ Q) {x h : E} {b : ℝ} (hb0 : 0 ≤ b)
    (hx : x ∈ Q) (hb : x + b • h ∈ Q) : ∀ t ∈ Icc 0 b, x + t • h ∈ Q := fun t ht ↦ by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simpa [le_antisymm ht.2 ht.1] using hx
  · have heq : x + t • h = (1 - t / b) • x + (t / b) • (x + b • h) := by
      calc x + t • h = ((1 - t / b) + t / b) • x + t • h := by ring_nf; rw [one_smul]
        _ = (1 - t / b) • x + (t / b) • (x + b • h) := by
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hb_pos.ne']; module
    rw [heq]
    exact hQ hx hb (sub_nonneg.mpr ((div_le_one hb_pos).mpr ht.2))
      (div_nonneg ht.1 hb_pos.le) (by ring)

private lemma contDiffOn_hessianForm_eval' {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) (h₁ h₂ : E) :
    ContDiffOn ℝ 1 (fun y ↦ hessianForm f y h₁ h₂) Q :=
  (((hc3.fderiv_of_isOpen hQ (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).clm_apply
    contDiffOn_const).fderiv_of_isOpen hQ (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
    contDiffOn_const

private lemma hasDerivAt_comp_ray' {g : E → ℝ} {x h : E} {t : ℝ}
    (hg : DifferentiableAt ℝ g (x + t • h)) :
    HasDerivAt (fun s : ℝ ↦ g (x + s • h)) (fderiv ℝ g (x + t • h) h) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ x + s • h) ((0 : E) + (1 : ℝ) • h) t :=
    (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const h)
  exact hg.hasFDerivAt.comp_hasDerivAt t (by simpa only [zero_add, one_smul] using h0)

private lemma hasDerivAt_ray_hessianForm {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) {x d u v : E} {t : ℝ} (ht : x + t • d ∈ Q) :
    HasDerivAt (fun s : ℝ ↦ hessianForm f (x + s • d) u v)
      (thirdDerivForm f (x + t • d) u v d) t := by
  have hdiff := ((contDiffOn_hessianForm_eval' hQ hc3 u v).contDiffAt
    (hQ.mem_nhds ht)).differentiableAt one_ne_zero
  simpa only [thirdDerivForm_def] using hasDerivAt_comp_ray' hdiff

private lemma hessianForm_eq_iteratedFDeriv_two {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc2 : ContDiffOn ℝ 2 f Q) {y : E} (hy : y ∈ Q) (u v : E) :
    hessianForm f y u v = iteratedFDeriv ℝ 2 f y ![v, u] := by
  have hcd := hc2.contDiffAt (hQ.mem_nhds hy)
  have hf' := (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun z ↦ fderiv ℝ f z u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y hf'.hasFDerivAt
  rw [hessianForm_def, hd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
  rfl

private lemma thirdDerivForm_eq_iteratedFDeriv_three {f : E → ℝ} {Q : Set E} (hQ : IsOpen Q)
    (hc3 : ContDiffOn ℝ 3 f Q) {y : E} (hy : y ∈ Q) (u v d : E) :
    thirdDerivForm f y u v d = iteratedFDeriv ℝ 3 f y ![d, u, v] := by
  have hcd := hc3.contDiffAt (hQ.mem_nhds hy)
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) y :=
    hcd.differentiableAt_iteratedFDeriv (by norm_num : (2 : WithTop ℕ∞) < 3)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, u]
  have hcomp : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ 2 f z ![v, u])
      (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) y)) y :=
    ev.hasFDerivAt.comp y hd2.hasFDerivAt
  have hev : (fun z ↦ hessianForm f z u v) =ᶠ[𝓝 y]
      fun z ↦ iteratedFDeriv ℝ 2 f z ![v, u] := by
    filter_upwards [hQ.mem_nhds hy] with z hz
    exact hessianForm_eq_iteratedFDeriv_two hQ (hc3.of_le (by norm_num)) hz u v
  have htail : Fin.tail ![d, v, u] = ![v, u] := by
    ext i; fin_cases i <;> rfl
  have hsymm := Optimization.isSymmTrilinear_iteratedFDeriv_three hcd
  rw [thirdDerivForm_def, hev.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, hsymm.apply_swap_12 d u v]
  change fderiv ℝ (iteratedFDeriv ℝ 2 f) y d ![v, u] = iteratedFDeriv ℝ 3 f y ![d, v, u]
  rw [iteratedFDeriv_succ_apply_left (m := ![d, v, u]), htail]; rfl

private lemma abs_thirdDerivForm_polarized_le {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {z : E} (hz : z ∈ Q) (d v : E) :
    |thirdDerivForm f z d v v| ≤ 2 * localNorm f z d * hessianForm f z v v := by
  have hcd := hf.contDiffAt hz
  have hsymm := Optimization.isSymmTrilinear_iteratedFDeriv_three hcd
  have hcomm_3 : thirdDerivForm f z d v v = thirdDerivForm f z v v d := by
    rw [thirdDerivForm_eq_iteratedFDeriv_three hf.isOpen hf.contDiffOn hz d v v,
      thirdDerivForm_eq_iteratedFDeriv_three hf.isOpen hf.contDiffOn hz v v d]
    exact (hsymm.apply_swap_12 v d v).trans (hsymm.apply_swap_02 d v v).symm
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight d +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight v
  have hA0 : A (WithLp.toLp 2 ![1, 0]) = d := by simp [A]
  have hA1 : A (WithLp.toLp 2 ![0, 1]) = v := by simp [A]
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    (iteratedFDeriv ℝ 3 f z).compContinuousLinearMap (fun _ : Fin 3 ↦ A)
  have hT_symm : Optimization.IsSymmTrilinear T := hsymm.compContinuousLinearMap A
  have hT_apply : ∀ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 2),
      T ![u₁, u₂, u₃] = iteratedFDeriv ℝ 3 f z ![A u₁, A u₂, A u₃] := fun u₁ u₂ u₃ ↦ by
    change iteratedFDeriv ℝ 3 f z (fun k ↦ A (![u₁, u₂, u₃] k)) =
      iteratedFDeriv ℝ 3 f z ![A u₁, A u₂, A u₃]
    congr 1; ext k; fin_cases k <;> rfl
  have hT_diag : ∀ u : EuclideanSpace ℝ (Fin 2),
      |T ![u, u, u]| ≤ 2 * (hessianForm f z (A u) (A u)) ^ ((3 : ℝ) / 2) := fun u ↦ by
    rw [hT_apply,
      ← thirdDerivForm_eq_iteratedFDeriv_three hf.isOpen hf.contDiffOn hz (A u) (A u) (A u)]
    exact hf.abs_thirdDerivForm_le hz (A u)
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  have hA_repr : ∀ u : EuclideanSpace ℝ (Fin 2), A u = u 0 • d + u 1 • v := fun u ↦ by
    simp [A]
  have hquad_pos : ∀ δ > 0,
      let H_δ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ hessianForm f z (A (e i)) (A (e j)) + if i = j then δ else 0
      H_δ.PosDef := fun δ hδ ↦ by
    intro H_δ
    have hsym : H_δ.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, H_δ, Matrix.of_apply]
      rw [hessianForm_comm (hcd.of_le (by norm_num))]
      congr 1; simp [eq_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun w hw ↦ ?_
    rw [star_trivial]
    have hdecomp : w ⬝ᵥ (H_δ *ᵥ w) =
        hessianForm f z (w 0 • A (e 0) + w 1 • A (e 1)) (w 0 • A (e 0) + w 1 • A (e 1)) +
          δ * (w 0 ^ 2 + w 1 ^ 2) := by
      have hcd2 := hcd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
      simp only [dotProduct, Matrix.mulVec, H_δ, Matrix.of_apply, Fin.sum_univ_two]
      rw [hessianForm_add_left hcd2, hessianForm_add_right, hessianForm_add_right,
        hessianForm_smul_left, hessianForm_smul_right, hessianForm_smul_left,
        hessianForm_smul_right, hessianForm_smul_left, hessianForm_smul_right,
        hessianForm_smul_left, hessianForm_smul_right]
      simp [e]; ring
    rw [hdecomp]
    have hnn := hf.hessianForm_self_nonneg hz (w 0 • A (e 0) + w 1 • A (e 1))
    have hw_sq : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      exact hw (funext fun i ↦ by fin_cases i <;> assumption)
    linarith [mul_pos hδ hw_sq]
  have hquad_eq : ∀ δ : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2),
      let H_δ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ hessianForm f z (A (e i)) (A (e j)) + if i = j then δ else 0
      u.ofLp ⬝ᵥ (H_δ *ᵥ u.ofLp) = hessianForm f z (A u) (A u) + δ * ‖u‖ ^ 2 := fun δ u ↦ by
    intro H_δ
    have hcd2 := hcd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
    have hAe0 : A (e 0) = d := by simp [A, e]
    have hAe1 : A (e 1) = v := by simp [A, e]
    have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, Matrix.mulVec, H_δ, Matrix.of_apply, Fin.sum_univ_two, hnorm]
    rw [hA_repr u, hessianForm_add_left hcd2, hessianForm_add_right, hessianForm_add_right,
      hessianForm_smul_left, hessianForm_smul_right, hessianForm_smul_left,
      hessianForm_smul_right, hessianForm_smul_left, hessianForm_smul_right,
      hessianForm_smul_left, hessianForm_smul_right, hAe0, hAe1]
    simp; ring
  have hδ_bound : ∀ δ > 0,
      |thirdDerivForm f z d v v| ≤
        2 * Real.sqrt (hessianForm f z d d + δ) * (hessianForm f z v v + δ) := fun δ hδ ↦ by
    let H_δ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ hessianForm f z (A (e i)) (A (e j)) + if i = j then δ else 0
    have hpol := Optimization.abs_apply_trilinear_le_of_posDef_diag (hquad_pos δ hδ) hT_symm
      zero_le_two (fun u ↦ (hT_diag u).trans <| by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (hf.hessianForm_self_nonneg hz (A u)) ?_ (by norm_num)) (by norm_num)
        rw [hquad_eq δ u]
        linarith [mul_nonneg hδ.le (sq_nonneg ‖u‖)])
      (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) (WithLp.toLp 2 ![0, 1])
    have hT_val : T ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 1]] =
        thirdDerivForm f z d v v := by
      rw [hT_apply, hA0, hA1,
        ← thirdDerivForm_eq_iteratedFDeriv_three hf.isOpen hf.contDiffOn hz v v d]
      exact hcomm_3.symm
    have hq0 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        (H_δ *ᵥ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp) =
        hessianForm f z d d + δ := by
      rw [hquad_eq δ, hA0]
      have hn : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      rw [hn, mul_one]
    have hq1 : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        (H_δ *ᵥ (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)).ofLp) =
        hessianForm f z v v + δ := by
      rw [hquad_eq δ, hA1]
      have hn : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      rw [hn, mul_one]
    rw [hT_val, hq0, hq1] at hpol
    have hvv_nn : 0 ≤ hessianForm f z v v + δ :=
      add_nonneg (hf.hessianForm_self_nonneg hz v) hδ.le
    calc |thirdDerivForm f z d v v|
        ≤ 2 * Real.sqrt (hessianForm f z d d + δ) *
            Real.sqrt (hessianForm f z v v + δ) * Real.sqrt (hessianForm f z v v + δ) := hpol
      _ = 2 * Real.sqrt (hessianForm f z d d + δ) *
            (Real.sqrt (hessianForm f z v v + δ) * Real.sqrt (hessianForm f z v v + δ)) := by ring
      _ = 2 * Real.sqrt (hessianForm f z d d + δ) * (hessianForm f z v v + δ) := by
            rw [Real.mul_self_sqrt hvv_nn]
  have htend : Tendsto (fun δ : ℝ ↦ 2 * Real.sqrt (hessianForm f z d d + δ) *
      (hessianForm f z v v + δ)) (𝓝[>] 0)
      (𝓝 (2 * localNorm f z d * hessianForm f z v v)) := by
    have hc : Continuous (fun δ : ℝ ↦ 2 * Real.sqrt (hessianForm f z d d + δ) *
        (hessianForm f z v v + δ)) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).mul
        (continuous_const.add continuous_id)
    simpa [localNorm_def] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hδ_bound δ hδ)

private lemma hasDerivAt_dikin_dir_localNorm_bound {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hr : localNorm f x (y - x) < 1) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      localNorm f (x + t • (y - x)) (y - x) ≤
        localNorm f x (y - x) / (1 - t * localNorm f x (y - x)) := by
  let d : E := y - x
  let r : ℝ := localNorm f x d
  have hr0 : 0 ≤ r := localNorm_nonneg f x d
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ Q :=
    ray_mem_of_endpoints' hf.convex zero_le_one hx (by simpa [d] using hy)
  intro t ht
  have hxt : x + t • d ∈ Q := hseg t ht
  have hback : (x + t • d) + t • (-d) ∈ Q := by
    simpa only [smul_neg, add_neg_cancel_right] using hx
  have hge := hf.hessianForm_add_smul_ge hxt ht.1 hback
  have hx_eq : hessianForm f ((x + t • d) + t • (-d)) (-d) (-d) = r ^ 2 := by
    rw [show (x + t • d) + t • (-d) = x by simp, hessianForm_neg_left, hessianForm_neg_right,
      neg_neg, ← localNorm_sq (hf.hessianForm_self_nonneg hx d)]
  have hm_eq : localNorm f (x + t • d) (-d) = localNorm f (x + t • d) d := localNorm_neg f _ d
  rw [hx_eq, hm_eq] at hge
  let m : ℝ := localNorm f (x + t • d) d
  have hm0 : 0 ≤ m := localNorm_nonneg f (x + t • d) d
  have h1tr : 0 < 1 - t * r := sub_pos.mpr (by nlinarith [ht.1, ht.2, hr0])
  have h1tm : 0 < 1 + t * m := by linarith [mul_nonneg ht.1 hm0]
  have hdiv : m / (1 + t * m) ≤ r := by
    have hsq : (m / (1 + t * m)) ^ 2 ≤ r ^ 2 := by
      rw [div_pow]; exact hge
    exact (abs_le_of_sq_le_sq' hsq hr0).2
  have hmr : m ≤ r * (1 + t * m) := (div_le_iff₀ h1tm).mp hdiv
  exact (le_div_iff₀ h1tr).mpr (by nlinarith)

/-- **Nesterov's two-sided Hessian Loewner sandwich on open convex domains** (Theorem 4.1.6):
for any self-concordant function `f` on `Q` and `x, y ∈ Q` with `r = localNorm f x (y - x) < 1`,
every direction `v : E` satisfies
`(1 - r) ^ 2 * hessianForm f x v v ≤ hessianForm f y v v ≤ (1 - r)⁻¹ ^ 2 * hessianForm f x v v`. -/
theorem hessian_loewnerSandwich_dikin {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hr : localNorm f x (y - x) < 1) (v : E) :
    (1 - localNorm f x (y - x)) ^ 2 * hessianForm f x v v ≤ hessianForm f y v v ∧
      hessianForm f y v v ≤ (1 - localNorm f x (y - x))⁻¹ ^ 2 * hessianForm f x v v := by
  let d : E := y - x
  let r : ℝ := localNorm f x d
  have hr0 : 0 ≤ r := localNorm_nonneg f x d
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ Q :=
    ray_mem_of_endpoints' hf.convex zero_le_one hx (by simpa [d] using hy)
  have h1tr : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * r := fun t ht ↦ by
    nlinarith [ht.1, ht.2, hr0]
  have hd_norm := hasDerivAt_dikin_dir_localNorm_bound hf hx hy hr
  let φ : ℝ → ℝ := fun t ↦ hessianForm f (x + t • d) v v
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (thirdDerivForm f (x + t • d) v v d) t := fun t ht ↦
    hasDerivAt_ray_hessianForm hf.isOpen hf.contDiffOn (hseg t ht)
  have hφ_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |thirdDerivForm f (x + t • d) v v d| ≤ (2 * r / (1 - t * r)) * φ t := fun t ht ↦ by
    have hpol := abs_thirdDerivForm_polarized_le hf (hseg t ht) d v
    have hcomm_3 : thirdDerivForm f (x + t • d) v v d = thirdDerivForm f (x + t • d) d v v := by
      rw [thirdDerivForm_eq_iteratedFDeriv_three hf.isOpen hf.contDiffOn (hseg t ht) v v d,
        thirdDerivForm_eq_iteratedFDeriv_three hf.isOpen hf.contDiffOn (hseg t ht) d v v]
      have hsymm := Optimization.isSymmTrilinear_iteratedFDeriv_three (hf.contDiffAt (hseg t ht))
      exact (hsymm.apply_swap_02 d v v).trans (hsymm.apply_swap_12 v d v).symm
    rw [hcomm_3]
    have hφ_nn := hf.hessianForm_self_nonneg (hseg t ht) v
    have hdn := hd_norm t ht
    calc |thirdDerivForm f (x + t • d) d v v|
        ≤ 2 * localNorm f (x + t • d) d * φ t := hpol
      _ ≤ 2 * (r / (1 - t * r)) * φ t := by gcongr
      _ = (2 * r / (1 - t * r)) * φ t := by ring
  let g : ℝ → ℝ := fun t ↦ φ t / (1 - t * r) ^ 2
  let h : ℝ → ℝ := fun t ↦ (1 - t * r) ^ 2 * φ t
  let g' : ℝ → ℝ := fun t ↦
    (thirdDerivForm f (x + t • d) v v d * (1 - t * r) + 2 * r * φ t) / (1 - t * r) ^ 3
  let h' : ℝ → ℝ := fun t ↦
    (1 - t * r) * (thirdDerivForm f (x + t • d) v v d * (1 - t * r) - 2 * r * φ t)
  have hden_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (1 - s * r) ^ 2) (-2 * r * (1 - t * r)) t := fun t ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).mul_const r)
    exact (hl.fun_pow 2).congr_deriv (by ring)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hpos_t := h1tr t ht
    refine ((hφ_deriv t ht).fun_div (hden_deriv t) (pow_ne_zero 2 hpos_t.ne')).congr_deriv ?_
    dsimp [g']; field_simp [hpos_t.ne']; ring
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    refine ((hden_deriv t).fun_mul (hφ_deriv t ht)).congr_deriv ?_
    dsimp [h']; ring
  have hg_mono : MonotoneOn g (Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hpos_t := h1tr t htIcc
        refine div_nonneg ?_ (pow_nonneg hpos_t.le 3)
        have hbd := (abs_le.mp (hφ_bound t htIcc)).1
        have hmul := mul_le_mul_of_nonneg_right hbd hpos_t.le
        have hsimpl : (2 * r / (1 - t * r)) * φ t * (1 - t * r) = 2 * r * φ t := by
          rw [mul_assoc, mul_comm (φ t), ← mul_assoc, div_mul_cancel₀ _ hpos_t.ne']
        linarith)
  have hh_anti : AntitoneOn h (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hh_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hpos_t := h1tr t htIcc
        refine mul_nonpos_of_nonneg_of_nonpos hpos_t.le ?_
        have hbd := (abs_le.mp (hφ_bound t htIcc)).2
        have hmul := mul_le_mul_of_nonneg_right hbd hpos_t.le
        have hsimpl : (2 * r / (1 - t * r)) * φ t * (1 - t * r) = 2 * r * φ t := by
          rw [mul_assoc, mul_comm (φ t), ← mul_assoc, div_mul_cancel₀ _ hpos_t.ne']
        linarith)
  have hg01 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hh01 := hh_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = hessianForm f x v v := by simp [φ]
  have hφ1 : φ 1 = hessianForm f y v v := by simp [φ, d]
  simp only [g, h, zero_mul, sub_zero, one_pow, div_one, one_mul, hφ0, hφ1] at hg01 hh01
  change (1 - r) ^ 2 * hessianForm f x v v ≤ hessianForm f y v v ∧
    hessianForm f y v v ≤ (1 - r)⁻¹ ^ 2 * hessianForm f x v v
  refine ⟨by rw [mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos h1r)).mp hg01, ?_⟩
  rw [inv_pow]
  have hinv := mul_le_mul_of_nonneg_left hh01 (inv_nonneg.mpr (sq_nonneg (1 - r)))
  rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h1r.ne'), one_mul] at hinv

end DikinAndSandwich

/-! ### 3. Variational Newton Decrement, Local-Norm Transport, and Newton Directions -/

section NewtonDecrement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variational Newton decrement of `f` at `x`:
`λ_f(x) := sup { Df(x)[v] | localNorm f x v ≤ 1 }`. In Lean's conditionally complete `ℝ`,
`sSup` automatically yields `0` if the set is unbounded above. -/
noncomputable def newtonDecrement (f : E → ℝ) (x : E) : ℝ :=
  sSup { r : ℝ | ∃ v : E, localNorm f x v ≤ 1 ∧ fderiv ℝ f x v = r }

lemma newtonDecrement_def (f : E → ℝ) (x : E) :
    newtonDecrement f x = sSup { r : ℝ | ∃ v : E, localNorm f x v ≤ 1 ∧ fderiv ℝ f x v = r } := by
  rw [newtonDecrement]

/-- Nonnegativity of `newtonDecrement` (`0` is always in the variational set via `v = 0`). -/
theorem newtonDecrement_nonneg (f : E → ℝ) (x : E) : 0 ≤ newtonDecrement f x := by
  rw [newtonDecrement_def]
  by_cases hbdd : BddAbove { r : ℝ | ∃ v : E, localNorm f x v ≤ 1 ∧ fderiv ℝ f x v = r }
  · exact le_csSup hbdd ⟨0, by simp [localNorm_zero]⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- **Dikin local-norm transport**: for `x, y ∈ Q` with `r := localNorm f x (y - x) < 1`,
every direction `v : E` satisfies `(1 - r) * localNorm f x v ≤ localNorm f y v` and
`localNorm f y v ≤ (1 - r)⁻¹ * localNorm f x v`. -/
theorem localNorm_le_of_dikin {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hr : localNorm f x (y - x) < 1) (v : E) :
    (1 - localNorm f x (y - x)) * localNorm f x v ≤ localNorm f y v ∧
      localNorm f y v ≤ (1 - localNorm f x (y - x))⁻¹ * localNorm f x v := by
  obtain ⟨hlo, hhi⟩ := hessian_loewnerSandwich_dikin hf hx hy hr v
  have h1r : 0 ≤ 1 - localNorm f x (y - x) := (sub_pos.mpr hr).le
  have hnn_x : 0 ≤ localNorm f x v := localNorm_nonneg f x v
  have hnn_y : 0 ≤ localNorm f y v := localNorm_nonneg f y v
  have hsq_x := localNorm_sq (hf.hessianForm_self_nonneg hx v)
  have hsq_y := localNorm_sq (hf.hessianForm_self_nonneg hy v)
  refine ⟨?_, ?_⟩
  · have hsq : ((1 - localNorm f x (y - x)) * localNorm f x v) ^ 2 ≤ localNorm f y v ^ 2 := by
      rw [mul_pow, hsq_x, hsq_y]; exact hlo
    exact (abs_le_of_sq_le_sq' hsq hnn_y).2
  · have hsq : localNorm f y v ^ 2 ≤ ((1 - localNorm f x (y - x))⁻¹ * localNorm f x v) ^ 2 := by
      rw [mul_pow, hsq_x, hsq_y]; exact hhi
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (inv_nonneg.mpr h1r) hnn_x)).2

/-- Reverse Dikin local-norm transport: `localNorm f x v ≤ (1 - r)⁻¹ * localNorm f y v`. -/
theorem localNorm_base_le_of_dikin {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (hr : localNorm f x (y - x) < 1) (v : E) :
    localNorm f x v ≤ (1 - localNorm f x (y - x))⁻¹ * localNorm f y v := by
  have h1r : 0 < 1 - localNorm f x (y - x) := sub_pos.mpr hr
  have hlo := (localNorm_le_of_dikin hf hx hy hr v).1
  have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr h1r.le)
  rwa [← mul_assoc, inv_mul_cancel₀ h1r.ne', one_mul] at hmul

/-- Dual-norm bound when the variational set for `newtonDecrement f x` is bounded above. -/
theorem abs_fderiv_le_newtonDecrement_mul_localNorm {f : E → ℝ} {x : E}
    (hbdd : BddAbove { r : ℝ | ∃ v : E, localNorm f x v ≤ 1 ∧ fderiv ℝ f x v = r }) (v : E) :
    |fderiv ℝ f x v| ≤ newtonDecrement f x * localNorm f x v := by
  have hpos_unit : ∀ u : E, localNorm f x u ≤ 1 → |fderiv ℝ f x u| ≤ newtonDecrement f x :=
    fun u hu ↦ by
      rw [newtonDecrement_def, abs_le]
      refine ⟨?_, ?_⟩
      · have hneg := le_csSup hbdd ⟨-u, by rwa [localNorm_neg], by rw [map_neg]⟩
        linarith
      · exact le_csSup hbdd ⟨u, hu, rfl⟩
  let m : ℝ := localNorm f x v
  have hm0 : 0 ≤ m := localNorm_nonneg f x v
  rcases eq_or_lt_of_le hm0 with hm_eq | hm_pos
  · have hker : fderiv ℝ f x v = 0 := by
      by_contra hne
      let c : ℝ := 1 / fderiv ℝ f x v
      have huc : localNorm f x ((newtonDecrement f x + 1) • (c • v)) ≤ 1 := by
        rw [localNorm_smul, localNorm_smul, show localNorm f x v = m from rfl, ← hm_eq, mul_zero,
          mul_zero]
        exact zero_le_one
      have hval : fderiv ℝ f x ((newtonDecrement f x + 1) • (c • v)) = newtonDecrement f x + 1 := by
        simp [c, hne]
      have hle := le_csSup hbdd ⟨(newtonDecrement f x + 1) • (c • v), huc, hval⟩
      rw [← newtonDecrement_def] at hle
      linarith
    have hnn : 0 ≤ newtonDecrement f x * localNorm f x v :=
      mul_nonneg (newtonDecrement_nonneg f x) hm0
    simpa [hker] using hnn
  · have hunit : localNorm f x (m⁻¹ • v) ≤ 1 := by
      rw [localNorm_smul, abs_of_pos (inv_pos.mpr hm_pos)]
      exact (inv_mul_cancel₀ hm_pos.ne').le
    have hbd := hpos_unit (m⁻¹ • v) hunit
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd hm0
    have hleft : m⁻¹ * |fderiv ℝ f x v| * m = |fderiv ℝ f x v| := by
      rw [mul_comm (m⁻¹), mul_assoc, inv_mul_cancel₀ hm_pos.ne', mul_one]
    rwa [hleft] at hmul

/-- Whenever `n : E` is a Newton direction at `x ∈ Q` (`∀ v, hessianForm f x n v = fderiv ℝ f x v`),
the variational Newton decrement equals `localNorm f x n`. -/
theorem newtonDecrement_eq_localNorm_of_newtonDir {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x n : E} (hx : x ∈ Q)
    (hn : ∀ v : E, hessianForm f x n v = fderiv ℝ f x v) :
    newtonDecrement f x = localNorm f x n := by
  have hbdd : BddAbove { r : ℝ | ∃ v : E, localNorm f x v ≤ 1 ∧ fderiv ℝ f x v = r } := by
    refine ⟨localNorm f x n, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    calc fderiv ℝ f x v = hessianForm f x n v := (hn v).symm
      _ ≤ |hessianForm f x n v| := le_abs_self _
      _ ≤ localNorm f x n * localNorm f x v :=
        abs_hessianForm_le_mul_localNorm hf.isOpen hf.convexOn hf.contDiffOn_two hx n v
      _ ≤ localNorm f x n * 1 :=
        mul_le_mul_of_nonneg_left hv (localNorm_nonneg f x n)
      _ = localNorm f x n := mul_one _
  rw [newtonDecrement_def]
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨0, by simp [localNorm_zero]⟩⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    calc fderiv ℝ f x v = hessianForm f x n v := (hn v).symm
      _ ≤ |hessianForm f x n v| := le_abs_self _
      _ ≤ localNorm f x n * localNorm f x v :=
        abs_hessianForm_le_mul_localNorm hf.isOpen hf.convexOn hf.contDiffOn_two hx n v
      _ ≤ localNorm f x n * 1 := mul_le_mul_of_nonneg_left hv (localNorm_nonneg f x n)
      _ = localNorm f x n := mul_one _
  · rcases eq_or_lt_of_le (localNorm_nonneg f x n) with hn0 | hn_pos
    · rw [← hn0]
      exact le_csSup hbdd ⟨0, by simp [localNorm_zero]⟩
    · let u : E := (localNorm f x n)⁻¹ • n
      have hu : localNorm f x u ≤ 1 := by
        rw [localNorm_smul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
      have hval : fderiv ℝ f x u = localNorm f x n := by
        rw [← hn u, hessianForm_smul_right, hn n]
        have hhn := hn n
        have hsq : localNorm f x n ^ 2 = hessianForm f x n n :=
          localNorm_sq (hf.hessianForm_self_nonneg hx n)
        rw [← hhn, ← hsq, sq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      exact le_csSup hbdd ⟨u, hu, hval⟩

/-- Along a Newton direction `n` at `x ∈ Q`, `Df(x)[n] = λ_f(x)^2`. -/
theorem fderiv_newtonDir_eq_sq_newtonDecrement {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x n : E} (hx : x ∈ Q)
    (hn : ∀ v : E, hessianForm f x n v = fderiv ℝ f x v) :
    fderiv ℝ f x n = newtonDecrement f x ^ 2 := by
  rw [← hn n, newtonDecrement_eq_localNorm_of_newtonDir hf hx hn,
    localNorm_sq (hf.hessianForm_self_nonneg hx n)]

/-- Along a Newton direction `n` at `x ∈ Q`, the dual-norm inequality
`|Df(x)[v]| ≤ λ_f(x) * localNorm f x v` holds unconditionally for all `v : E`. -/
theorem abs_fderiv_le_newtonDecrement_mul_localNorm_of_newtonDir {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x n : E} (hx : x ∈ Q)
    (hn : ∀ v : E, hessianForm f x n v = fderiv ℝ f x v) (v : E) :
    |fderiv ℝ f x v| ≤ newtonDecrement f x * localNorm f x v := by
  rw [← hn v, newtonDecrement_eq_localNorm_of_newtonDir hf hx hn]
  exact abs_hessianForm_le_mul_localNorm hf.isOpen hf.convexOn hf.contDiffOn_two hx n v

end NewtonDecrement

/-! ### 4. Damped Newton Global Decrease and Pure Newton Local Quadratic Contraction -/

section DampedAndPureNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Damped Newton step feasibility and objective decrease** (Nesterov Theorem 4.1.12):
for `IsClosedSelfConcordantOn f Q`, `x ∈ Q`, and any Newton direction `n : E` at `x`
(`∀ v, hessianForm f x n v = fderiv ℝ f x v`), setting `lam := newtonDecrement f x` and
`x⁺ := x - (1 + lam)⁻¹ • n`, we have BOTH `x⁺ ∈ Q` and
`f x⁺ ≤ f x - (lam - Real.log (1 + lam))`. -/
theorem dampedNewton_step_decrease {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {x n : E} (hx : x ∈ Q)
    (hn : ∀ v : E, hessianForm f x n v = fderiv ℝ f x v) :
    let lam : ℝ := newtonDecrement f x
    let xPlus : E := x - (1 + lam)⁻¹ • n
    xPlus ∈ Q ∧ f xPlus ≤ f x - (lam - Real.log (1 + lam)) := by
  intro lam xPlus
  have hlam0 : 0 ≤ lam := newtonDecrement_nonneg f x
  have h1lam : 0 < 1 + lam := by linarith
  have hnorm_n : localNorm f x n = lam :=
    (newtonDecrement_eq_localNorm_of_newtonDir hf.isSelfConcordantOn hx hn).symm
  let h : E := -((1 + lam)⁻¹ • n)
  have hxPlus : xPlus = x + h := by simp [xPlus, h, sub_eq_add_neg]
  have hh_norm : localNorm f x h = lam / (1 + lam) := by
    rw [show h = (-(1 + lam)⁻¹) • n by simp [h], localNorm_smul, abs_neg,
      abs_of_pos (inv_pos.mpr h1lam), hnorm_n, inv_mul_eq_div]
  have hh_lt : localNorm f x h < 1 := by
    rw [hh_norm, div_lt_one h1lam]; linarith
  refine ⟨hxPlus ▸ hf.add_mem_of_localNorm_lt_one hx hh_lt, ?_⟩
  have hle := hf.le_add_nesterovOmegaStar hx hh_lt
  rw [← hxPlus, Optimization.InteriorPoint.nesterovOmegaStar_def, hh_norm] at hle
  have hfd : fderiv ℝ f x h = -(lam ^ 2 / (1 + lam)) := by
    simp only [h, map_neg, map_smul, smul_eq_mul]
    rw [fderiv_newtonDir_eq_sq_newtonDecrement hf.isSelfConcordantOn hx hn]
    change -((1 + lam)⁻¹ * lam ^ 2) = -(lam ^ 2 / (1 + lam))
    rw [inv_mul_eq_div]
  have hlog : Real.log (1 - lam / (1 + lam)) = -Real.log (1 + lam) := by
    rw [show (1 : ℝ) - lam / (1 + lam) = (1 + lam)⁻¹ by field_simp [h1lam.ne']; ring,
      Real.log_inv]
  have halg : -(lam ^ 2 / (1 + lam)) + (-(lam / (1 + lam)) - -Real.log (1 + lam)) =
      -(lam - Real.log (1 + lam)) := by
    field_simp [h1lam.ne']; ring
  linarith [hle, hfd, hlog, halg]

private lemma integral_one_sub_inv_sq_sub_one {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∫ t in (0 : ℝ)..1, ((1 - t * lam)⁻¹ ^ 2 - 1) = lam / (1 - lam) := by
  let F : ℝ → ℝ := fun t ↦ t / (1 - t * lam) - t
  have h1t : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * lam := fun t ht ↦ by
    nlinarith [ht.1, ht.2, hlam0]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t * lam)⁻¹ ^ 2 - 1) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hne : 1 - t * lam ≠ 0 := (h1t t ht).ne'
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s * lam) (-lam) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).mul_const lam)
    have hq := ((hasDerivAt_id' t).fun_div hden hne).fun_sub (hasDerivAt_id' t)
    refine hq.congr_deriv ?_
    change (1 * (1 - t * lam) - t * (-lam)) / (1 - t * lam) ^ 2 - 1 = (1 - t * lam)⁻¹ ^ 2 - 1
    rw [inv_pow]; field_simp [hne]; ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t * lam)⁻¹ ^ 2 - 1) (uIcc 0 1) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hc : ContinuousAt (fun s : ℝ ↦ 1 - s * lam) t :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
    exact ((ContinuousAt.inv₀ hc (h1t t ht).ne').pow 2 |>.sub continuousAt_const).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, zero_mul, sub_zero, zero_div, one_mul]
  field_simp [(sub_pos.mpr hlam1).ne']; ring

private lemma abs_symmBilinear_diff_le {f : E → ℝ} {Q : Set E}
    (hf : IsSelfConcordantOn f Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ w : E, |hessianForm f y w w - hessianForm f x w w| ≤ M * hessianForm f x w w)
    (u v : E) :
    |hessianForm f y u v - hessianForm f x u v| ≤ M * localNorm f x u * localNorm f x v := by
  let B : E → E → ℝ := fun a b ↦ hessianForm f y a b - hessianForm f x a b
  have hcx := (hf.contDiffAt hx).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hcy := (hf.contDiffAt hy).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hadd_l : ∀ a₁ a₂ b, B (a₁ + a₂) b = B a₁ b + B a₂ b := fun a₁ a₂ b ↦ by
    simp only [B, hessianForm_add_left hcy, hessianForm_add_left hcx]; ring
  have hadd_r : ∀ a b₁ b₂, B a (b₁ + b₂) = B a b₁ + B a b₂ := fun a b₁ b₂ ↦ by
    simp only [B, hessianForm_add_right]; ring
  have hsmul_l : ∀ c a b, B (c • a) b = c * B a b := fun c a b ↦ by
    simp only [B, hessianForm_smul_left]; ring
  have hsmul_r : ∀ c a b, B a (c • b) = c * B a b := fun c a b ↦ by
    simp only [B, hessianForm_smul_right]; ring
  have hcomm : ∀ a b, B a b = B b a := fun a b ↦ by
    simp only [B, hessianForm_comm hcy, hessianForm_comm hcx]
  have hpol_id : ∀ a b : E, 4 * B a b = B (a + b) (a + b) - B (a - b) (a - b) := fun a b ↦ by
    have hsub_l : ∀ p q r, B (p - q) r = B p r - B q r := fun p q r ↦ by
      rw [sub_eq_add_neg, hadd_l, show -q = (-1 : ℝ) • q by simp, hsmul_l]; ring
    have hsub_r : ∀ p q r, B p (q - r) = B p q - B p r := fun p q r ↦ by
      rw [sub_eq_add_neg, hadd_r, show -r = (-1 : ℝ) • r by simp, hsmul_r]; ring
    rw [hadd_l, hadd_r, hadd_r, hsub_l, hsub_r, hsub_r, hcomm b a]; ring
  have hparallelogram : ∀ a b : E,
      hessianForm f x (a + b) (a + b) + hessianForm f x (a - b) (a - b) =
        2 * hessianForm f x a a + 2 * hessianForm f x b b := fun a b ↦ by
    rw [hessianForm_add_left hcx, hessianForm_add_right, hessianForm_add_right,
      hessianForm_sub_left hcx, hessianForm_sub_right, hessianForm_sub_right,
      hessianForm_comm hcx b a]
    ring
  have hB_half : ∀ a b : E, |B a b| ≤ (M / 2) * (hessianForm f x a a + hessianForm f x b b) :=
    fun a b ↦ by
      have h4 : |4 * B a b| ≤ 2 * M * (hessianForm f x a a + hessianForm f x b b) := by
        rw [hpol_id]
        calc |B (a + b) (a + b) - B (a - b) (a - b)|
            ≤ |B (a + b) (a + b)| + |B (a - b) (a - b)| := abs_sub _ _
          _ ≤ M * hessianForm f x (a + b) (a + b) + M * hessianForm f x (a - b) (a - b) :=
              add_le_add (hdiag (a + b)) (hdiag (a - b))
          _ = M * (hessianForm f x (a + b) (a + b) + hessianForm f x (a - b) (a - b)) := by ring
          _ = 2 * M * (hessianForm f x a a + hessianForm f x b b) := by
              rw [hparallelogram]; ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
      linarith
  let nu : ℝ := localNorm f x u
  let nv : ℝ := localNorm f x v
  have hnu0 : 0 ≤ nu := localNorm_nonneg f x u
  have hnv0 : 0 ≤ nv := localNorm_nonneg f x v
  have hnu_sq : nu ^ 2 = hessianForm f x u u := localNorm_sq (hf.hessianForm_self_nonneg hx u)
  have hnv_sq : nv ^ 2 = hessianForm f x v v := localNorm_sq (hf.hessianForm_self_nonneg hx v)
  rcases eq_or_lt_of_le hnu0 with hnu_eq | hnu_pos
  · have hu0 : hessianForm f x u u = 0 := by rw [← hnu_sq, ← hnu_eq]; norm_num
    have hB0 : B u v = 0 := by
      by_contra hne
      have hvv_nn : 0 ≤ hessianForm f x v v := hf.hessianForm_self_nonneg hx v
      let d : ℝ := M * (hessianForm f x v v + 1) + 1
      let t : ℝ := |B u v| / d
      have hd_pos : 0 < d := by dsimp [d]; positivity
      have ht_pos : 0 < t := div_pos (abs_pos.mpr hne) hd_pos
      have hbd := hB_half u (t • v)
      rw [hsmul_r, hessianForm_smul_left, hessianForm_smul_right, hu0, zero_add, abs_mul,
        abs_of_pos ht_pos] at hbd
      have hdiv := (mul_le_mul_iff_of_pos_left ht_pos).mp <| by
        calc t * |B u v| ≤ (M / 2) * (t * (t * hessianForm f x v v)) := by
              simpa [mul_assoc] using hbd
          _ = t * (t * (M / 2 * hessianForm f x v v)) := by ring
      have hlt : t * (M / 2 * hessianForm f x v v) < |B u v| := by
        dsimp [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hd_pos]
        have : M / 2 * hessianForm f x v v < d := by dsimp [d]; nlinarith
        nlinarith [abs_pos.mpr hne]
      linarith
    change |B u v| ≤ M * nu * nv
    rw [hB0, abs_zero, ← hnu_eq, mul_zero, zero_mul]
  · rcases eq_or_lt_of_le hnv0 with hnv_eq | hnv_pos
    · have hv0 : hessianForm f x v v = 0 := by rw [← hnv_sq, ← hnv_eq]; norm_num
      have hB0 : B u v = 0 := by
        by_contra hne
        have huu_nn : 0 ≤ hessianForm f x u u := hf.hessianForm_self_nonneg hx u
        let d : ℝ := M * (hessianForm f x u u + 1) + 1
        let t : ℝ := |B u v| / d
        have hd_pos : 0 < d := by dsimp [d]; positivity
        have ht_pos : 0 < t := div_pos (abs_pos.mpr hne) hd_pos
        have hbd := hB_half (t • u) v
        rw [hsmul_l, hessianForm_smul_left, hessianForm_smul_right, hv0, add_zero, abs_mul,
          abs_of_pos ht_pos] at hbd
        have hdiv := (mul_le_mul_iff_of_pos_left ht_pos).mp <| by
          calc t * |B u v| ≤ (M / 2) * (t * (t * hessianForm f x u u)) := by
                simpa [mul_assoc] using hbd
            _ = t * (t * (M / 2 * hessianForm f x u u)) := by ring
        have hlt : t * (M / 2 * hessianForm f x u u) < |B u v| := by
          dsimp [t]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hd_pos]
          have : M / 2 * hessianForm f x u u < d := by dsimp [d]; nlinarith
          nlinarith [abs_pos.mpr hne]
        linarith
      change |B u v| ≤ M * nu * nv
      rw [hB0, abs_zero, ← hnv_eq, mul_zero]
    · have hbd := hB_half (nu⁻¹ • u) (nv⁻¹ • v)
      rw [hsmul_l, hsmul_r, hessianForm_smul_left, hessianForm_smul_right,
        hessianForm_smul_left, hessianForm_smul_right, ← hnu_sq, ← hnv_sq,
        show nu⁻¹ * (nu⁻¹ * nu ^ 2) = 1 by field_simp [hnu_pos.ne'],
        show nv⁻¹ * (nv⁻¹ * nv ^ 2) = 1 by field_simp [hnv_pos.ne']] at hbd
      have hunit : |B u v| * (nu⁻¹ * nv⁻¹) ≤ M := by
        have h2 : (M / 2) * (1 + 1) = M := by ring
        rw [h2, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu_pos),
          abs_of_pos (inv_pos.mpr hnv_pos)] at hbd
        linarith
      have hmul := mul_le_mul_of_nonneg_right hunit (mul_nonneg hnu0 hnv0)
      have hleft : |B u v| * (nu⁻¹ * nv⁻¹) * (nu * nv) = |B u v| := by
        field_simp [hnu_pos.ne', hnv_pos.ne']
      rw [hleft] at hmul
      change |B u v| ≤ M * nu * nv
      linarith

/-- **Pure Newton local quadratic convergence** (Nesterov Theorem 4.1.14):
for `IsClosedSelfConcordantOn f Q`, `x ∈ Q`, and any Newton direction `n : E` at `x`
(`∀ v, hessianForm f x n v = fderiv ℝ f x v`) with `lam := newtonDecrement f x < 1`,
setting `x⁺ := x - n`, we have BOTH `x⁺ ∈ Q` and `newtonDecrement f x⁺ ≤ (lam / (1 - lam)) ^ 2`. -/
theorem newton_localQuadratic_decrement {f : E → ℝ} {Q : Set E}
    (hf : IsClosedSelfConcordantOn f Q) {x n : E} (hx : x ∈ Q)
    (hn : ∀ v : E, hessianForm f x n v = fderiv ℝ f x v)
    (hlam : newtonDecrement f x < 1) :
    let lam : ℝ := newtonDecrement f x
    let xPlus : E := x - n
    xPlus ∈ Q ∧ newtonDecrement f xPlus ≤ (lam / (1 - lam)) ^ 2 := by
  intro lam xPlus
  have hsc := hf.isSelfConcordantOn
  have hlam0 : 0 ≤ lam := newtonDecrement_nonneg f x
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  have hnorm_n : localNorm f x n = lam :=
    (newtonDecrement_eq_localNorm_of_newtonDir hsc hx hn).symm
  have hnx : localNorm f x (-n) < 1 := by rw [localNorm_neg, hnorm_n]; exact hlam
  have hxPlus : xPlus ∈ Q := by
    change x - n ∈ Q
    rw [sub_eq_add_neg]
    exact hf.add_mem_of_localNorm_lt_one hx hnx
  refine ⟨hxPlus, ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x - t • n ∈ Q := fun t ht ↦ by
    have hxPlus' : x + (1 : ℝ) • (-n) ∈ Q := by simpa [xPlus, sub_eq_add_neg] using hxPlus
    have hmem := ray_mem_of_endpoints' hsc.convex zero_le_one hx hxPlus' t ht
    simpa [smul_neg, sub_eq_add_neg] using hmem
  have hgrad_step : ∀ v : E,
      fderiv ℝ f xPlus v =
        ∫ t in (0 : ℝ)..1, (hessianForm f x n v - hessianForm f (x - t • n) n v) := fun v ↦ by
    let g : ℝ → ℝ := fun t ↦ fderiv ℝ f (x - t • n) v
    have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt g (-hessianForm f (x - t • n) v n) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hcd2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) (x - t • n) := by
        have hc := ((hsc.contDiffOn_two.fderiv_of_isOpen hsc.isOpen
          (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply (contDiffOn_const (c := v))).contDiffAt
          (hsc.isOpen.mem_nhds (hseg t ht))
        exact hc.differentiableAt one_ne_zero
      have hline : HasDerivAt (fun s : ℝ ↦ x - s • n) (-n) t := by
        simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).smul_const n)
      refine (hcd2.hasFDerivAt.comp_hasDerivAt t hline).congr_deriv ?_
      rw [map_neg, hessianForm_def]
    have hg_cont : ContinuousOn (fun t : ℝ ↦ -hessianForm f (x - t • n) v n) (uIcc 0 1) := by
      have hd := (hsc.contDiffOn_two.fderiv_of_isOpen hsc.isOpen
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply (contDiffOn_const (c := v))
      have hd2 := (hd.fderiv_of_isOpen hsc.isOpen
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).clm_apply (contDiffOn_const (c := n))
      have hline : Continuous (fun s : ℝ ↦ x - s • n) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hc_hess : ContinuousOn (fun t : ℝ ↦ hessianForm f (x - t • n) v n) (uIcc 0 1) := by
        refine hd2.continuousOn.comp hline.continuousOn fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht; exact hseg t ht
      exact hc_hess.neg
    have h0 : g 0 = hessianForm f x n v := by simp [g, hn v]
    have h1 : g 1 = fderiv ℝ f xPlus v := by simp [g, xPlus]
    have hcongr : EqOn (fun t : ℝ ↦ hessianForm f x n v + (-hessianForm f (x - t • n) v n))
        (fun t : ℝ ↦ hessianForm f x n v - hessianForm f (x - t • n) n v) (uIcc 0 1) :=
      fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        have hc2 := (hsc.contDiffAt (hseg t ht)).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
        dsimp only; rw [hessianForm_comm hc2 n v]; ring
    have hlin := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg_cont.intervalIntegrable
    calc fderiv ℝ f xPlus v = g 1 := h1.symm
      _ = g 0 + (g 1 - g 0) := by ring
      _ = hessianForm f x n v + ∫ t in (0 : ℝ)..1, (-hessianForm f (x - t • n) v n) := by
          rw [hlin, h0]
      _ = (∫ t in (0 : ℝ)..1, hessianForm f x n v) +
          ∫ t in (0 : ℝ)..1, (-hessianForm f (x - t • n) v n) := by simp
      _ = ∫ t in (0 : ℝ)..1, (hessianForm f x n v + (-hessianForm f (x - t • n) v n)) :=
          (intervalIntegral.integral_add intervalIntegrable_const hg_cont.intervalIntegrable).symm
      _ = ∫ t in (0 : ℝ)..1, (hessianForm f x n v - hessianForm f (x - t • n) n v) :=
          intervalIntegral.integral_congr hcongr
  have hdiag_t : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : E,
      |hessianForm f (x - t • n) w w - hessianForm f x w w| ≤
        ((1 - t * lam)⁻¹ ^ 2 - 1) * hessianForm f x w w := fun t ht w ↦ by
    have hr_t : localNorm f x ((x - t • n) - x) = t * lam := by
      rw [show (x - t • n) - x = (-t) • n by simp [neg_smul], localNorm_smul, abs_neg,
        abs_of_nonneg ht.1, hnorm_n]
    have hr_lt : localNorm f x ((x - t • n) - x) < 1 := by
      rw [hr_t]; nlinarith [ht.1, ht.2, hlam0]
    obtain ⟨hlo, hhi⟩ := hessian_loewnerSandwich_dikin hsc hx (hseg t ht) hr_lt w
    rw [hr_t] at hlo hhi
    have h1t : 0 < 1 - t * lam := sub_pos.mpr (by nlinarith [ht.1, ht.2, hlam0])
    have hww : 0 ≤ hessianForm f x w w := hsc.hessianForm_self_nonneg hx w
    have hsub_le : ((1 - t * lam)⁻¹ ^ 2 - 1) ≥ 1 - (1 - t * lam) ^ 2 := by
      have h_id : ((1 - t * lam)⁻¹ ^ 2 - 1) - (1 - (1 - t * lam) ^ 2) =
          (1 - (1 - t * lam) ^ 2) ^ 2 / (1 - t * lam) ^ 2 := by field_simp [h1t.ne']
      have hnn : 0 ≤ (1 - (1 - t * lam) ^ 2) ^ 2 / (1 - t * lam) ^ 2 := by positivity
      linarith
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -(1 - (1 - t * lam) ^ 2) * hessianForm f x w w ≤
          hessianForm f (x - t • n) w w - hessianForm f x w w := by linarith
      have h2 : -((1 - t * lam)⁻¹ ^ 2 - 1) * hessianForm f x w w ≤
          -(1 - (1 - t * lam) ^ 2) * hessianForm f x w w := by nlinarith
      linarith
    · linarith
  have hpointwise : ∀ v : E, |fderiv ℝ f xPlus v| ≤ (lam ^ 2 / (1 - lam)) * localNorm f x v :=
    fun v ↦ by
      rw [hgrad_step v]
      have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
          |hessianForm f x n v - hessianForm f (x - t • n) n v| ≤
            ((1 - t * lam)⁻¹ ^ 2 - 1) * lam * localNorm f x v := fun t ht ↦ by
        rw [abs_sub_comm]
        have h1t : 0 < 1 - t * lam := sub_pos.mpr (by nlinarith [ht.1, ht.2, hlam0])
        have hinv : 1 ≤ (1 - t * lam)⁻¹ := (one_le_inv₀ h1t).mpr (by nlinarith [ht.1, ht.2, hlam0])
        simpa only [hnorm_n] using abs_symmBilinear_diff_le hsc hx (hseg t ht)
          (by nlinarith) (hdiag_t t ht) n v
      have hint_L : IntervalIntegrable
          (fun t : ℝ ↦ |hessianForm f x n v - hessianForm f (x - t • n) n v|)
          MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        have hd := (hsc.contDiffOn_two.fderiv_of_isOpen hsc.isOpen
          (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply (contDiffOn_const (c := n))
        have hd2 := (hd.fderiv_of_isOpen hsc.isOpen
          (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).clm_apply (contDiffOn_const (c := v))
        have hline : Continuous (fun s : ℝ ↦ x - s • n) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        have hc_hess : ContinuousOn (fun t : ℝ ↦ hessianForm f (x - t • n) n v) (uIcc 0 1) := by
          refine hd2.continuousOn.comp hline.continuousOn fun t ht ↦ ?_
          rw [uIcc_of_le zero_le_one] at ht; exact hseg t ht
        exact (continuousOn_const.sub hc_hess).abs
      have hint_R : IntervalIntegrable
          (fun t : ℝ ↦ (((1 - t * lam)⁻¹ ^ 2 - 1) * lam * localNorm f x v))
          MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        have h1t : 0 < 1 - t * lam := sub_pos.mpr (by nlinarith [ht.1, ht.2, hlam0])
        exact (((ContinuousAt.inv₀ (continuous_const.sub (continuous_id.mul
          continuous_const)).continuousAt h1t.ne').pow 2 |>.sub continuousAt_const).mul
          continuousAt_const |>.mul continuousAt_const).continuousWithinAt
      calc |∫ t in (0 : ℝ)..1, (hessianForm f x n v - hessianForm f (x - t • n) n v)|
          ≤ ∫ t in (0 : ℝ)..1, |hessianForm f x n v - hessianForm f (x - t • n) n v| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, (((1 - t * lam)⁻¹ ^ 2 - 1) * lam * localNorm f x v) :=
            intervalIntegral.integral_mono_on zero_le_one hint_L hint_R hpt
        _ = (∫ t in (0 : ℝ)..1, ((1 - t * lam)⁻¹ ^ 2 - 1)) * (lam * localNorm f x v) := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun t _ ↦ by ring
        _ = (lam / (1 - lam)) * (lam * localNorm f x v) := by
            rw [integral_one_sub_inv_sq_sub_one hlam0 hlam]
        _ = (lam ^ 2 / (1 - lam)) * localNorm f x v := by ring
  have hr_eq : localNorm f x (xPlus - x) = lam := by
    rw [show xPlus - x = -n by simp [xPlus], localNorm_neg, hnorm_n]
  have hfinal_v : ∀ v : E, localNorm f xPlus v ≤ 1 →
      fderiv ℝ f xPlus v ≤ (lam / (1 - lam)) ^ 2 := fun v hv ↦ by
    have hv_base : localNorm f x v ≤ (1 - lam)⁻¹ * localNorm f xPlus v := by
      have h := localNorm_base_le_of_dikin hsc hx hxPlus (by rwa [hr_eq]) v
      rwa [hr_eq] at h
    have hv_le : localNorm f x v ≤ (1 - lam)⁻¹ := by
      calc localNorm f x v ≤ (1 - lam)⁻¹ * localNorm f xPlus v := hv_base
        _ ≤ (1 - lam)⁻¹ * 1 := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr h1lam.le)
        _ = (1 - lam)⁻¹ := mul_one _
    calc fderiv ℝ f xPlus v ≤ |fderiv ℝ f xPlus v| := le_abs_self _
      _ ≤ (lam ^ 2 / (1 - lam)) * localNorm f x v := hpointwise v
      _ ≤ (lam ^ 2 / (1 - lam)) * (1 - lam)⁻¹ :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = (lam / (1 - lam)) ^ 2 := by field_simp [h1lam.ne']
  rw [newtonDecrement_def]
  exact csSup_le ⟨0, ⟨0, by simp [localNorm_zero]⟩⟩ (by rintro r ⟨v, hv, rfl⟩; exact hfinal_v v hv)

end DampedAndPureNewton

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Concrete 1D non-degenerate witness verifying both:
1. `-Real.log` damped Newton step decrease at `x = 1` (`λ = 1`, `x⁺ = 3/2`), with strict
   decrease `f(3/2) < f(1)` and exact Nesterov gap `-log(3/2) ≤ 0 - (1 - log 2)`;
2. Pure Newton local quadratic contraction on `t ↦ -Real.log t + t` on `(0, ∞)` at `x = 3/4`:
   Newton direction `n = -3/16`, `λ = 1/4 < 1`, `x⁺ = 15/16 ∈ (0, ∞)`, and
   `λ(x⁺) ≤ (λ / (1 - λ)) ^ 2 = 1/9 < λ`. -/
private theorem negLog_dampedNewton_pureNewton_witness :
    let Q : Set ℝ := Ioi (0 : ℝ)
    let f : ℝ → ℝ := fun t ↦ -Real.log t
    let g : ℝ → ℝ := fun t ↦ -Real.log t + t
    IsClosedSelfConcordantOn f Q ∧ (1 : ℝ) ∈ Q ∧
      (∀ v : ℝ, hessianForm f 1 (-1) v = fderiv ℝ f 1 v) ∧
      newtonDecrement f 1 = 1 ∧
      (1 : ℝ) - (1 + newtonDecrement f 1)⁻¹ • (-1 : ℝ) = 3 / 2 ∧
      (3 / 2 : ℝ) ∈ Q ∧ f (3 / 2) < f 1 ∧
      f (3 / 2) ≤ f 1 - (1 - Real.log 2) ∧
      IsClosedSelfConcordantOn g Q ∧ (3 / 4 : ℝ) ∈ Q ∧
      (∀ v : ℝ, hessianForm g (3 / 4) (-(3 / 16)) v = fderiv ℝ g (3 / 4) v) ∧
      newtonDecrement g (3 / 4) = 1 / 4 ∧
      (3 / 4 : ℝ) - (-(3 / 16 : ℝ)) = 15 / 16 ∧
      (15 / 16 : ℝ) ∈ Q ∧
      newtonDecrement g (15 / 16) ≤ 1 / 9 ∧
      newtonDecrement g (15 / 16) < 1 / 4 := by
  intro Q f g
  have hf : IsClosedSelfConcordantOn f Q := isClosedSelfConcordantOn_neg_log
  have hx : (1 : ℝ) ∈ Q := by norm_num [Q]
  have hn : ∀ v : ℝ, hessianForm f 1 (-1) v = fderiv ℝ f 1 v := fun v ↦ by
    rw [Optimization.InteriorPoint.hessianForm_neg_log (by norm_num : (0 : ℝ) < 1),
      Optimization.InteriorPoint.fderiv_neg_log (by norm_num : (0 : ℝ) < 1)]
    ring
  have hlam : newtonDecrement f 1 = 1 := by
    rw [newtonDecrement_eq_localNorm_of_newtonDir hf.isSelfConcordantOn hx hn, localNorm_def,
      Optimization.InteriorPoint.hessianForm_neg_log (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hxd_eq : (1 : ℝ) - (1 + newtonDecrement f 1)⁻¹ • (-1 : ℝ) = 3 / 2 := by
    rw [hlam, smul_eq_mul]; norm_num
  have hdamp := dampedNewton_step_decrease hf hx hn
  have hxd_mem : (3 / 2 : ℝ) ∈ Q := by simpa only [hxd_eq] using hdamp.1
  have hxd_le : f (3 / 2) ≤ f 1 - (1 - Real.log 2) := by
    have h := hdamp.2; rw [hxd_eq, hlam] at h; norm_num at h ⊢; exact h
  have hxd_lt : f (3 / 2) < f 1 := by
    simp only [f]; norm_num; exact Real.log_pos (by norm_num)
  have hg_conv : ConvexOn ℝ Q g :=
    hf.isSelfConcordantOn.convexOn.add (convexOn_id (convex_Ioi 0))
  have hg_cd3 : ContDiffOn ℝ 3 g Q :=
    hf.isSelfConcordantOn.contDiffOn.add contDiffOn_id
  have hg_fderiv : ∀ {t : ℝ}, 0 < t → ∀ v : ℝ, fderiv ℝ g t v = (-t⁻¹ + 1) * v := by
    intro t ht v
    have hd : HasDerivAt g (-t⁻¹ + 1) t :=
      ((Real.hasDerivAt_log ht.ne').neg).add (hasDerivAt_id' t)
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have hg_hess : ∀ {t : ℝ}, 0 < t → ∀ u v : ℝ, hessianForm g t u v = u * v / t ^ 2 := by
    intro t ht u v
    have hev : (fun s ↦ fderiv ℝ g s u) =ᶠ[𝓝 t] fun s ↦ (-s⁻¹ + 1) * u := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hg_fderiv hs u
    have hd_s : HasDerivAt (fun s : ℝ ↦ (-s⁻¹ + 1) * u) (u / t ^ 2) t := by
      have hd_inv : HasDerivAt (fun s : ℝ ↦ -s⁻¹ + 1) (t ^ 2)⁻¹ t :=
        (((hasDerivAt_id' t).inv ht.ne').neg.add_const (1 : ℝ)).congr_deriv (by
          rw [neg_div, neg_neg, one_div])
      exact (hd_inv.mul_const u).congr_deriv (inv_mul_eq_div _ _)
    rw [hessianForm_def, hev.fderiv_eq, hd_s.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hg_third : ∀ {t : ℝ}, 0 < t → thirdDerivForm g t 1 1 1 = -2 / t ^ 3 := by
    intro t ht
    have hev : (fun s ↦ hessianForm g s 1 1) =ᶠ[𝓝 t] fun s ↦ (s ^ 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hg_hess hs 1 1, one_mul, one_div]
    have hd_s : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-2 / t ^ 3) t := by
      have hd2 := ((hasDerivAt_id' t).pow 2).inv (pow_ne_zero 2 ht.ne')
      refine hd2.congr_deriv ?_
      change -(↑2 * t ^ (2 - 1) * 1) / (t ^ 2) ^ 2 = -2 / t ^ 3
      norm_num; field_simp [ht.ne']
    rw [thirdDerivForm_def, hev.fderiv_eq, hd_s.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  have hg_sc : IsSelfConcordantOn g Q := by
    rw [isSelfConcordantOn_iff]
    refine ⟨isOpen_Ioi, convex_Ioi 0, hg_conv, hg_cd3, fun t ht h ↦ ?_⟩
    have htp : 0 < t := ht
    have hg3 : thirdDerivForm g t h h h = h ^ 3 * thirdDerivForm g t 1 1 1 := by
      simpa [smul_eq_mul, mul_one] using
        Optimization.InteriorPoint.thirdDerivForm_smul_self g t h 1
    rw [hg3, hg_third htp, hg_hess htp h h]
    have h1 : h * h / t ^ 2 = (|h| / t) ^ 2 := by rw [div_pow, sq_abs, sq h]
    have hpow : (h * h / t ^ 2) ^ ((3 : ℝ) / 2) = |h| ^ 3 / t ^ 3 := by
      rw [h1, ← Real.rpow_natCast (|h| / t) 2, ← Real.rpow_mul (div_nonneg (abs_nonneg h) htp.le),
        show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    rw [hpow, show h ^ 3 * (-2 / t ^ 3) = (-2) * (h ^ 3 / t ^ 3) by ring, abs_mul,
      abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_div, abs_pow, abs_of_pos (pow_pos htp 3)]
    norm_num
  have hg_closed : IsClosedSelfConcordantOn g Q := by
    rw [isClosedSelfConcordantOn_iff]
    refine ⟨hg_sc, fun x₀ hx₀ ↦ ?_⟩
    have hx0_eq : x₀ = 0 := by
      have hfr : frontier (Ioi (0 : ℝ)) = {0} := frontier_Ioi
      rw [hfr, mem_singleton_iff] at hx₀; exact hx₀
    rw [hx0_eq]
    have hlog := hf.tendsto_frontier (x₀ := 0) (by rw [frontier_Ioi]; simp)
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[Q] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    exact hlog.atTop_add hid
  have hy : (3 / 4 : ℝ) ∈ Q := by norm_num [Q]
  have hny : ∀ v : ℝ, hessianForm g (3 / 4) (-(3 / 16)) v = fderiv ℝ g (3 / 4) v := fun v ↦ by
    rw [hg_hess (by norm_num) (-(3 / 16)) v, hg_fderiv (by norm_num) v]; ring
  have hlamY : newtonDecrement g (3 / 4) = 1 / 4 := by
    rw [newtonDecrement_eq_localNorm_of_newtonDir hg_sc hy hny, localNorm_def,
      hg_hess (by norm_num)]
    norm_num; rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hyPlus_eq : (3 / 4 : ℝ) - (-(3 / 16 : ℝ)) = 15 / 16 := by norm_num
  have hpure := newton_localQuadratic_decrement hg_closed hy hny (by linarith [hlamY])
  have hyPlus : (15 / 16 : ℝ) ∈ Q := by simpa only [hyPlus_eq] using hpure.1
  have hquad9 : newtonDecrement g (15 / 16) ≤ 1 / 9 := by
    have h := hpure.2; rw [hyPlus_eq, hlamY] at h; norm_num at h; exact h
  exact ⟨hf, hx, hn, hlam, hxd_eq, hxd_mem, hxd_lt, hxd_le, hg_closed, hy, hny, hlamY, hyPlus_eq,
    hyPlus, hquad9, lt_of_le_of_lt hquad9 (by norm_num)⟩

/-- Concrete 2D non-degenerate polytope log-barrier witness in `EuclideanSpace ℝ (Fin 2)`:
for the open triangle `Q = {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 3}`, the logarithmic barrier
`f(x) = -log x₀ - log x₁ - log(3 - x₀ - x₁)` is closed self-concordant on `Q`,
`x₀ = (1, 1) ∈ Q` is the exact analytic center (`λ_f(x₀) = 0`), and every `x ∈ Q` with a Newton
direction satisfies `dampedNewton_step_decrease`. -/
private theorem polytopeLogBarrier_2D_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![-e0, -e1, e0 + e1]
    let b : Fin 3 → ℝ := ![0, 0, 3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 3, ⟪a i, x⟫_ℝ < b i}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -∑ i : Fin 3, Real.log (b i - ⟪a i, x⟫_ℝ)
    Q = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 3} ∧
      IsClosedSelfConcordantOn f Q ∧ x₀ ∈ Q ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), hessianForm f x₀ 0 v = fderiv ℝ f x₀ v) ∧
      newtonDecrement f x₀ = 0 ∧ x₁ ∈ Q ∧ fderiv ℝ f x₁ e0 = -(3 / 2 : ℝ) ∧
      (∀ x ∈ Q, ∀ n : EuclideanSpace ℝ (Fin 2),
        (∀ v : EuclideanSpace ℝ (Fin 2), hessianForm f x n v = fderiv ℝ f x v) →
        let lam := newtonDecrement f x
        x - (1 + lam)⁻¹ • n ∈ Q ∧
          f (x - (1 + lam)⁻¹ • n) ≤ f x - (lam - Real.log (1 + lam))) := by
  intro e0 e1 a b x₀ x₁ Q f
  have hf : IsClosedSelfConcordantOn f Q := isClosedSelfConcordantOn_polytopeLogBarrier a b
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪a 0, x⟫_ℝ = -x 0 ∧ ⟪a 1, x⟫_ℝ = -x 1 ∧ ⟪a 2, x⟫_ℝ = x 0 + x 1 := fun x ↦ by
    have he0 : ⟪e0, x⟫_ℝ = x 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0, RCLike.inner_apply]
    have he1 : ⟪e1, x⟫_ℝ = x 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1, RCLike.inner_apply]
    exact ⟨by change ⟪-e0, x⟫_ℝ = -x 0; rw [inner_neg_left, he0],
      by change ⟪-e1, x⟫_ℝ = -x 1; rw [inner_neg_left, he1],
      by change ⟪e0 + e1, x⟫_ℝ = x 0 + x 1; rw [inner_add_left, he0, he1]⟩
  have hQ_eq : Q = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 3} := by
    ext x; have hix := hinner x
    refine ⟨fun hx ↦ ?_, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
    · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rw [hix.1] at h0; rw [hix.2.1] at h1; rw [hix.2.2] at h2
      norm_num [b] at h0 h1 h2; exact ⟨by linarith, by linarith, h2⟩
    · fin_cases i
      · change ⟪a 0, x⟫_ℝ < b 0; rw [hix.1]; norm_num [b]; linarith
      · change ⟪a 1, x⟫_ℝ < b 1; rw [hix.2.1]; norm_num [b]; linarith
      · change ⟪a 2, x⟫_ℝ < b 2; rw [hix.2.2]; norm_num [b]; exact h2
  have hx₀ : x₀ ∈ Q := by rw [hQ_eq]; norm_num [x₀]
  have hx₁ : x₁ ∈ Q := by rw [hQ_eq]; norm_num [x₁]
  let L : Fin 3 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦ -(innerSL ℝ (a i))
  have hL : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)), L i x = -⟪a i, x⟫_ℝ := fun i x ↦ by
    simp [L, innerSL_apply_apply]
  have hfd_at : ∀ x ∈ Q, HasFDerivAt f (∑ i : Fin 3, (-(L i x + b i)⁻¹ • L i)) x := fun x hx ↦ by
    let gᵢ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦ -Real.log (L i y + b i)
    have hfd_i : ∀ i : Fin 3, HasFDerivAt (gᵢ i) (-(L i x + b i)⁻¹ • L i) x := fun i ↦ by
      have hpos : 0 < L i x + b i := by have hlt := hx i; rw [hL i x]; linarith
      have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-(L i x + b i)⁻¹) (L i x + b i) :=
        (Real.hasDerivAt_log hpos.ne').neg
      have hd_aff : HasFDerivAt (fun y ↦ L i y + b i) (L i) x :=
        (L i).hasFDerivAt.add_const (b i)
      have hsm : ContinuousLinearMap.toSpanSingleton ℝ (-(L i x + b i)⁻¹) ∘SL L i =
          -(L i x + b i)⁻¹ • L i := by ext w; simp [smul_eq_mul, mul_comm]
      simpa only [gᵢ, Function.comp_def, hsm] using hd_log.hasFDerivAt.comp x hd_aff
    have heq : f = fun y ↦ ∑ i : Fin 3, gᵢ i y := by
      ext y; simp [f, gᵢ, hL, sub_eq_neg_add, Finset.sum_neg_distrib]
    rw [heq]; exact HasFDerivAt.fun_sum fun i _ ↦ hfd_i i
  have hzero_grad : fderiv ℝ f x₀ = 0 := by
    rw [(hfd_at x₀ hx₀).fderiv]; ext v
    have hix := hinner x₀; have hiv := hinner v
    simp only [zero_apply, Fin.sum_univ_three]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hL 0 x₀, hL 1 x₀, hL 2 x₀, hL 0 v, hL 1 v, hL 2 v,
      hix.1, hix.2.1, hix.2.2, hiv.1, hiv.2.1, hiv.2.2]
    norm_num [x₀, b]; ring
  have hgrad_x₁ : fderiv ℝ f x₁ e0 = -(3 / 2 : ℝ) := by
    rw [(hfd_at x₁ hx₁).fderiv]
    have hix := hinner x₁; have hie := hinner e0
    simp only [Fin.sum_univ_three]
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hL 0 x₁, hL 1 x₁, hL 2 x₁, hL 0 e0, hL 1 e0, hL 2 e0,
      hix.1, hix.2.1, hix.2.2, hie.1, hie.2.1, hie.2.2]
    norm_num [x₁, e0, b]
  have hn₀ : ∀ v : EuclideanSpace ℝ (Fin 2), hessianForm f x₀ 0 v = fderiv ℝ f x₀ v := fun v ↦ by
    rw [hessianForm_zero_left, hzero_grad, zero_apply]
  have hlam₀ : newtonDecrement f x₀ = 0 := by
    rw [newtonDecrement_eq_localNorm_of_newtonDir hf.isSelfConcordantOn hx₀ hn₀, localNorm_zero]
  exact ⟨hQ_eq, hf, hx₀, hn₀, hlam₀, hx₁, hgrad_x₁,
    fun x hx n hn ↦ dampedNewton_step_decrease hf hx hn⟩

end Witnesses

end PaperLib.Optimization.SelfConcordantISSQuantum
