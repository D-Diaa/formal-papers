module

public import PaperLib.Optimization.SumOfSquares.Parameterization
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.RegularValue.Polynomial
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Zariski-Open Generic Uniqueness and Second-Order Nondegeneracy on Compact Smooth Varieties

Building on the algebraic parameterizations and Zariski-open genericity bridge in
`PaperLib.Optimization.SumOfSquares.Parameterization`, this module establishes Lebesgue
almost-everywhere and Zariski-open genericity of unique global minimizers and the strict
second-order sufficient condition (SSOSC) for polynomial and symmetric-matrix quadratic objectives
over nonempty compact sets and nonempty compact smooth real algebraic varieties, under standard
Lean axioms:

1. **Generic unique minimizer on compact sets via Rademacher**: for any nonempty compact
   `V ⊆ σ → ℝ` and function `f₀` continuous on `V`, almost every linear tilt `b : σ → ℝ` makes
   `x ↦ f₀ x + dotProduct b x` attain a unique global minimizer on `V`
   (`ae_uniqueMin_addLinearTilt_of_isCompact`).
2. **Generic SSOSC on smooth real algebraic varieties via equal-dimensional Sard**: when the
   Jacobian of `p : Fin m → MvPolynomial σ ℝ` is surjective at every common zero, almost every
   linear tilt `b : σ → ℝ` ensures that every global minimizer of `addLinearTilt f₀ b` on the zero
   locus satisfies both KKT stationarity and strict positivity of the Lagrangian Hessian on the
   tangent space (`ae_nondegenerate_ssosc_addLinearTilt`).
3. **Zariski-open generic uniqueness and SSOSC on compact smooth varieties**: combining Rademacher,
   equal-dimensional Sard, Fubini's theorem, and Tarski–Seidenberg quantifier elimination yields
   Zariski-open generic unique minimizers with SSOSC for both general bounded-degree polynomial
   objectives (`exists_zariskiOpen_uniqueMin_and_ssosc_of_compact_smooth`) and affine-lifted
   symmetric-matrix quadratic objectives
   (`exists_zariskiOpen_uniqueMin_and_ssosc_symmQuad_of_compact_smooth`).
4. **Nontrivial `Fin 2` witness**: compact smooth witness on the unit circle
   `X 0 ^ 2 + X 1 ^ 2 - 1 = 0` (`exists_zariskiOpen_uniqueMin_and_ssosc_unitCircle_fin_two`).

## Main declarations

- `Optimization.SumOfSquares.ae_uniqueMin_addLinearTilt_of_isCompact`: Rademacher generic unique
  minimizer on compact sets.
- `Optimization.SumOfSquares.ae_nondegenerate_ssosc_addLinearTilt`: equal-dimensional Sard generic
  SSOSC on smooth affine complete intersections.
- `Optimization.SumOfSquares.exists_zariskiOpen_uniqueMin_and_ssosc_of_compact_smooth`,
  `Optimization.SumOfSquares.exists_zariskiOpen_uniqueMin_and_ssosc_symmQuad_of_compact_smooth`:
  Zariski-open generic uniqueness and SSOSC on compact smooth real algebraic varieties.
- `Optimization.SumOfSquares.exists_zariskiOpen_uniqueMin_and_ssosc_unitCircle_fin_two`:
  nontrivial compact smooth `Fin 2` witness on the unit circle.
-/

@[expose] public section

open Filter MeasureTheory MvPolynomial Set Topology
open scoped ContDiff Manifold Matrix NNReal

namespace Optimization.SumOfSquares

/-! ### Generic unique minimizer on compact sets via Rademacher's theorem -/

section RademacherUniqueMin

/-- **Generic unique minimizer on compact sets**: for any nonempty compact subset `V ⊆ σ → ℝ`
(`[Fintype σ]`) and any function `f₀ : (σ → ℝ) → ℝ` continuous on `V`, almost every linear tilt
`b : σ → ℝ` ensures that `x ↦ f₀ x + dotProduct b x` attains a unique global minimum on `V`. -/
theorem ae_uniqueMin_addLinearTilt_of_isCompact {σ : Type*} [Fintype σ]
    {V : Set (σ → ℝ)} (hVne : V.Nonempty) (hVc : IsCompact V)
    {f₀ : (σ → ℝ) → ℝ} (hf₀ : ContinuousOn f₀ V) :
    ∀ᵐ b : σ → ℝ ∂volume,
      ∃! u : σ → ℝ, u ∈ V ∧ ∀ x ∈ V, f₀ u + dotProduct b u ≤ f₀ x + dotProduct b x := by
  classical
  let minVal : (σ → ℝ) → ℝ := fun b ↦ sInf ((fun x ↦ f₀ x + dotProduct b x) '' V)
  have hcont : ∀ b : σ → ℝ, ContinuousOn (fun x ↦ f₀ x + dotProduct b x) V := fun b ↦
    hf₀.add (Continuous.continuousOn (by fun_prop))
  have hexists : ∀ b : σ → ℝ, ∃ u ∈ V, ∀ x ∈ V, f₀ u + dotProduct b u ≤ f₀ x + dotProduct b x :=
    fun b ↦ hVc.exists_isMinOn hVne (hcont b)
  have hminVal_eq : ∀ b u, u ∈ V → (∀ x ∈ V, f₀ u + dotProduct b u ≤ f₀ x + dotProduct b x) →
      minVal b = f₀ u + dotProduct b u := by
    intro b u hu hmin
    refine le_antisymm (csInf_le ⟨f₀ u + dotProduct b u, by rintro _ ⟨x, hx, rfl⟩; exact hmin x hx⟩
      ⟨u, hu, rfl⟩) (le_csInf (hVne.image _) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hmin x hx
  have hminVal_le : ∀ b x, x ∈ V → minVal b ≤ f₀ x + dotProduct b x := by
    intro b x hx
    obtain ⟨u, hu, hmin⟩ := hexists b
    rw [hminVal_eq b u hu hmin]
    exact hmin x hx
  obtain ⟨R, hVR⟩ := hVc.isBounded.subset_closedBall 0
  let M : ℝ≥0 := Real.toNNReal (max R 0)
  have hM : ∀ x ∈ V, ‖x‖ ≤ (M : ℝ) := fun x hx ↦ by
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hVR hx
    exact hxR.trans (by simp [M])
  let K : ℝ≥0 := (Fintype.card σ : ℝ≥0) * M
  have hlip : LipschitzWith K minVal := by
    refine LipschitzWith.of_dist_le_mul fun b₁ b₂ ↦ ?_
    have hbound : ∀ b a : σ → ℝ, minVal b - minVal a ≤ (K : ℝ) * ‖b - a‖ := by
      intro b a
      obtain ⟨u, hu, hmin⟩ := hexists a
      have h1 : minVal b ≤ f₀ u + dotProduct b u := hminVal_le b u hu
      have h2 : minVal a = f₀ u + dotProduct a u := hminVal_eq a u hu hmin
      have hdot : dotProduct b u - dotProduct a u ≤ (K : ℝ) * ‖b - a‖ := by
        calc dotProduct b u - dotProduct a u
            = ∑ i : σ, (b i - a i) * u i := by
              simp only [dotProduct, ← Finset.sum_sub_distrib, sub_mul]
          _ ≤ ∑ i : σ, |(b i - a i) * u i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
          _ ≤ ∑ _ : σ, ‖b - a‖ * (M : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (norm_le_pi_norm (b - a) i)
                ((norm_le_pi_norm u i).trans (hM u hu)) (abs_nonneg _) (norm_nonneg _)
          _ = (K : ℝ) * ‖b - a‖ := by simp [K]; ring
      linarith
    rw [Real.dist_eq, dist_eq_norm]
    refine abs_sub_le_iff.mpr ⟨hbound b₁ b₂, ?_⟩
    simpa [norm_sub_rev] using hbound b₂ b₁
  filter_upwards [hlip.ae_differentiableAt (μ := (volume : Measure (σ → ℝ)))] with b hb
  obtain ⟨u₀, hu₀, hmin₀⟩ := hexists b
  refine ⟨u₀, ⟨hu₀, hmin₀⟩, fun u ⟨hu, hmin⟩ ↦ ?_⟩
  have hL_eq : ∀ z, z ∈ V → (∀ x ∈ V, f₀ z + dotProduct b z ≤ f₀ x + dotProduct b x) →
      ∀ w : σ → ℝ, fderiv ℝ minVal b w = dotProduct w z := by
    intro z hz hminz w
    have hle : ∀ v : σ → ℝ, fderiv ℝ minVal b v ≤ dotProduct v z := by
      intro v
      have hcomp : HasDerivAt (fun t : ℝ ↦ minVal (b + t • v)) (fderiv ℝ minVal b v) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ b + t • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add b
        have hb' : HasFDerivAt minVal (fderiv ℝ minVal b) (b + (0 : ℝ) • v) := by
          simpa using hb.hasFDerivAt
        simpa [Function.comp_def] using hb'.comp_hasDerivAt 0 hline
      have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (minVal (b + t • v) - minVal b))
          (𝓝[>] 0) (𝓝 (fderiv ℝ minVal b v)) := by
        simpa [slope_def_field, div_eq_inv_mul] using hcomp.tendsto_slope_zero_right
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 : minVal (b + t • v) ≤ f₀ z + dotProduct (b + t • v) z := hminVal_le _ z hz
      have h2 : minVal b = f₀ z + dotProduct b z := hminVal_eq b z hz hminz
      have h3 : dotProduct (b + t • v) z = dotProduct b z + t * dotProduct v z := by
        simp [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hdiff : minVal (b + t • v) - minVal b ≤ t * dotProduct v z := by linarith
      calc t⁻¹ * (minVal (b + t • v) - minVal b)
          ≤ t⁻¹ * (t * dotProduct v z) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.le)
        _ = dotProduct v z := by field_simp [ht.ne']
    have hge : dotProduct w z ≤ fderiv ℝ minVal b w := by
      have hneg := hle (-w)
      simp only [map_neg, neg_dotProduct] at hneg
      linarith
    exact le_antisymm (hle w) hge
  funext i
  have h1 := hL_eq u hu hmin (Pi.single i 1)
  have h2 := hL_eq u₀ hu₀ hmin₀ (Pi.single i 1)
  have hdot : ∀ z : σ → ℝ, dotProduct (Pi.single i (1 : ℝ)) z = z i := fun z ↦ by
    simp [single_dotProduct]
  rw [hdot u] at h1
  rw [hdot u₀] at h2
  linarith

end RademacherUniqueMin

/-! ### Generic SSOSC on smooth real algebraic varieties via equal-dimensional Sard -/

section SmoothVarietySard

private lemma exists_vecMul_eq_of_dotProduct_eq_zero_on_ker {σ : Type*} [Fintype σ] {m : ℕ}
    (A : Matrix (Fin m) σ ℝ) (w : σ → ℝ)
    (hw : ∀ v : σ → ℝ, A.mulVec v = 0 → dotProduct w v = 0) :
    ∃ lam : Fin m → ℝ, Aᵀ.mulVec lam = w := by
  let S : Submodule ℝ (EuclideanSpace ℝ σ) :=
    Submodule.span ℝ (Set.range fun j : Fin m ↦ WithLp.toLp 2 (A j))
  have hmem : WithLp.toLp 2 w ∈ Sᗮᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    have hker : A.mulVec v.ofLp = 0 := by
      funext j
      have hj := hv (WithLp.toLp 2 (A j)) (Submodule.subset_span ⟨j, rfl⟩)
      simpa [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm] using hj
    have hdot := hw v.ofLp hker
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hdot
  rw [Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨lam, ?_⟩
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ σ ↦ x i) hlam
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hi

private lemma second_deriv_nonneg_of_isMin {h : ℝ → ℝ} {d₂ : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h t)
    (hmin : ∀ t : ℝ, h 0 ≤ h t)
    (hd1 : deriv h 0 = 0)
    (hd2 : HasDerivAt (deriv h) d₂ 0) :
    0 ≤ d₂ := by
  by_contra hlt
  push Not at hlt
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv h t < 0 := by
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv h t - deriv h 0)) (𝓝[>] 0) (𝓝 d₂) := by
      simpa [slope_def_field, div_eq_inv_mul] using hd2.tendsto_slope_zero_right
    filter_upwards [htend.eventually (Iio_mem_nhds hlt), self_mem_nhdsWithin] with t ht hpos
    rw [hd1, sub_zero] at ht
    nlinarith [inv_pos.mpr hpos]
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhds_iff.mp hdiff
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hneg
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hcont : ContinuousOn h (Set.Icc 0 δ) := fun t ht ↦
    (h1 (mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2
        (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])))).continuousAt.continuousWithinAt
  have hdiffIoo : DifferentiableOn ℝ h (Set.Ioo 0 δ) := fun t ht ↦
    (h1 (mem_ball_zero_iff.mpr (by
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1.le]
      exact lt_trans ht.2 (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])))).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h hδ hcont hdiffIoo
  rw [sub_zero] at hslope
  have hcneg : deriv h c < 0 := hUsub ⟨h2 (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact lt_trans hc.2 (by dsimp [δ]; linarith [min_le_right δ₁ δ₂]))), hc.1⟩
  have hge : 0 ≤ (h δ - h 0) / δ := div_nonneg (sub_nonneg.mpr (hmin δ)) hδ.le
  linarith

private lemma kkt_and_sonc_of_globalMin_affineZeroLocus {σ : Type*} [Fintype σ] {m : ℕ}
    {p : Fin m → MvPolynomial σ ℝ}
    (hp : ∀ x ∈ TauCeti.affineZeroLocus p, Function.Surjective (TauCeti.jacobiMatrixAt p x).mulVec)
    {g : MvPolynomial σ ℝ} {u : σ → ℝ} (hu : u ∈ TauCeti.affineZeroLocus p)
    (hmin : ∀ x ∈ TauCeti.affineZeroLocus p, eval u g ≤ eval x g) :
    ∃ lam : Fin m → ℝ,
      (∀ i : σ, eval u (pderiv i (g - ∑ j, C (lam j) * p j)) = 0) ∧
      ∀ v : σ → ℝ, (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
        0 ≤ dotProduct v (((hessianMatrix (g - ∑ j, C (lam j) * p j)).map (eval u)).mulVec v) := by
  classical
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  have _ := TauCeti.isManifold_affineZeroLocus hp 2
  let u' : TauCeti.affineZeroLocus p := ⟨u, hu⟩
  let E_M := Fin (Fintype.card σ - Fintype.card (Fin m)) → ℝ
  let e := chartAt E_M u'
  have hval_c2 : ContMDiffAt 𝓘(ℝ, E_M) 𝓘(ℝ, σ → ℝ) 2
      (Subtype.val : TauCeti.affineZeroLocus p → σ → ℝ) u' :=
    TauCeti.contMDiff_coe_affineZeroLocus hp 2 u'
  have hval_diff : MDifferentiableAt 𝓘(ℝ, E_M) 𝓘(ℝ, σ → ℝ)
      (Subtype.val : TauCeti.affineZeroLocus p → σ → ℝ) u' :=
    hval_c2.mdifferentiableAt two_ne_zero
  have hcurve_of_ker : ∀ v : σ → ℝ,
      (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
      ∃ γ : ℝ → σ → ℝ, γ 0 = u ∧ (∀ t, γ t ∈ TauCeti.affineZeroLocus p) ∧
        ContDiffAt ℝ 2 γ 0 ∧ HasDerivAt γ v 0 := by
    intro v hv
    have hvker : v ∈ LinearMap.ker (TauCeti.jacobiMatrixAt p u).mulVecLin := by
      rw [LinearMap.mem_ker]
      funext j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hv j
    rw [← TauCeti.range_mfderiv_coe_affineZeroLocus hp u'] at hvker
    obtain ⟨ξ, hξ⟩ := hvker
    let ξ₀ : E_M := ξ
    let γ : ℝ → σ → ℝ := fun t ↦ (e.symm (e u' + t • ξ₀) : σ → ℝ)
    have hγ0 : γ 0 = u := by
      change (e.symm (e u' + (0 : ℝ) • ξ₀) : σ → ℝ) = u
      rw [zero_smul, add_zero, e.left_inv (mem_chart_source _ u')]
    have hchart_c2 : ContDiffAt ℝ 2 (Subtype.val ∘ e.symm) (e u') := by
      have h := (contMDiffAt_iff.mp hval_c2).2
      simp only [mfld_simps] at h
      simpa [e, Function.comp_def] using h.contDiffAt Filter.univ_mem
    have hline_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ e u' + t • ξ₀) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hγ_c2 : ContDiffAt ℝ 2 γ 0 := by
      have hchart_c2' : ContDiffAt ℝ 2 (Subtype.val ∘ e.symm) (e u' + (0 : ℝ) • ξ₀) := by
        simpa using hchart_c2
      simpa [γ, Function.comp_def] using hchart_c2'.comp 0 hline_c2
    have hchart_fd : HasFDerivAt (Subtype.val ∘ e.symm)
        ((tangentSpaceCastModel 𝓘(ℝ, σ → ℝ) (Subtype.val u') :
            TangentSpace 𝓘(ℝ, σ → ℝ) (Subtype.val u') →L[ℝ] (σ → ℝ)).comp
          ((mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, σ → ℝ)
              (Subtype.val : TauCeti.affineZeroLocus p → σ → ℝ) u').comp
            ((tangentSpaceCastModel 𝓘(ℝ, E_M) u').symm :
              E_M →L[ℝ] TangentSpace 𝓘(ℝ, E_M) u')))
        (e u') := by
      have h := hval_diff.hasMFDerivAt.2
      rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
      simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, e, Function.comp_def] using h
    have hline_d : HasDerivAt (fun t : ℝ ↦ e u' + t • ξ₀) ξ₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ₀ |>.const_add (e u')
    have hγ_d : HasDerivAt γ v 0 := by
      have hchart_fd' := hchart_fd
      rw [show e u' = e u' + (0 : ℝ) • ξ₀ by simp] at hchart_fd'
      have hcomp := hchart_fd'.comp_hasDerivAt (0 : ℝ) hline_d
      refine hcomp.congr_deriv ?_
      change mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, σ → ℝ)
        (Subtype.val : TauCeti.affineZeroLocus p → σ → ℝ) u' ξ = v
      exact hξ
    exact ⟨γ, hγ0, fun t ↦ (e.symm (e u' + t • ξ₀)).2, hγ_c2, hγ_d⟩
  have hfirst : ∀ v : σ → ℝ, (TauCeti.jacobiMatrixAt p u).mulVec v = 0 →
      dotProduct (fun i ↦ eval u (pderiv i g)) v = 0 := by
    intro v hv
    obtain ⟨γ, hγ0, hγV, _, hγd⟩ := hcurve_of_ker v (fun j ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun hv j)
    have hgd : HasFDerivAt (fun y ↦ eval y g)
        (∑ i : σ, eval u (pderiv i g) • (ContinuousLinearMap.proj (R := ℝ) i : (σ → ℝ) →L[ℝ] ℝ))
        (γ 0) := by
      rw [hγ0]
      exact MvPolynomial.hasFDerivAt_eval g u
    have hcomp : HasDerivAt (fun t ↦ eval (γ t) g) (∑ i : σ, eval u (pderiv i g) * v i) 0 := by
      simpa [Function.comp_def] using hgd.comp_hasDerivAt (0 : ℝ) hγd
    have hlocmin : IsLocalMin (fun t ↦ eval (γ t) g) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        dsimp only
        rw [hγ0]
        exact hmin (γ t) (hγV t)
    simpa [dotProduct] using hlocmin.hasDerivAt_eq_zero hcomp
  obtain ⟨lam, hlam⟩ := exists_vecMul_eq_of_dotProduct_eq_zero_on_ker
    (TauCeti.jacobiMatrixAt p u) (fun i ↦ eval u (pderiv i g)) hfirst
  let L : MvPolynomial σ ℝ := g - ∑ j : Fin m, C (lam j) * p j
  have hKKT : ∀ i : σ, eval u (pderiv i L) = 0 := by
    intro i
    have hi := congrFun hlam i
    simp only [L, map_sub, map_sum, pderiv_C_mul, map_mul, eval_C]
    have hsum : ∑ j : Fin m, lam j * eval u (pderiv i (p j)) = eval u (pderiv i g) := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hi
    linarith
  refine ⟨lam, hKKT, fun v hv ↦ ?_⟩
  obtain ⟨γ, hγ0, hγV, hγ_c2, hγ_d⟩ := hcurve_of_ker v hv
  let h : ℝ → ℝ := fun t ↦ eval (γ t) L
  have hh_min : ∀ t : ℝ, h 0 ≤ h t := fun t ↦ by
    have hLeq : ∀ x ∈ TauCeti.affineZeroLocus p, eval x L = eval x g := fun x hx ↦ by
      simp [L, TauCeti.mem_affineZeroLocus.mp hx]
    rw [show h 0 = eval u g by simp [h, hγ0, hLeq u hu],
      show h t = eval (γ t) g by simp [h, hLeq (γ t) (hγV t)]]
    exact hmin (γ t) (hγV t)
  have hγ_ev_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t := by
    filter_upwards [hγ_c2.eventually (by simp)] with t ht
    exact ht.differentiableAt (by simp)
  have hderiv_h : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt h (∑ i : σ, eval (γ t) (pderiv i L) * deriv γ t i) t := by
    filter_upwards [hγ_ev_diff] with t ht
    have hc := (MvPolynomial.hasFDerivAt_eval L (γ t)).comp_hasDerivAt t ht.hasDerivAt
    simpa [h, Function.comp_def] using hc
  have hh_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h t :=
    hderiv_h.mono fun _ ht ↦ ht.differentiableAt
  have hd1 : deriv h 0 = 0 := by
    have h0 := hderiv_h.self_of_nhds.deriv
    simp [h0, hγ0, hKKT]
  have hdγ_diff : DifferentiableAt ℝ (deriv γ) 0 := by
    have h1 : ContDiffAt ℝ 1 (fun t ↦ fderiv ℝ γ t 1) 0 :=
      (hγ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have heq : (fun t ↦ fderiv ℝ γ t 1) = deriv γ := funext fun t ↦ rfl
    rw [heq] at h1
    exact h1.differentiableAt (by simp)
  have hsum_d : HasDerivAt (fun t ↦ ∑ i : σ, eval (γ t) (pderiv i L) * deriv γ t i)
      (∑ i : σ, ((∑ k : σ, eval u (pderiv k (pderiv i L)) * v k) * v i +
        eval u (pderiv i L) * deriv (fun t ↦ deriv γ t i) 0)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1_fd : HasFDerivAt (fun y ↦ eval y (pderiv i L))
        (∑ k : σ, eval u (pderiv k (pderiv i L)) •
          (ContinuousLinearMap.proj (R := ℝ) k : (σ → ℝ) →L[ℝ] ℝ)) (γ 0) := by
      rw [hγ0]
      exact MvPolynomial.hasFDerivAt_eval (pderiv i L) u
    have h1 : HasDerivAt (fun t ↦ eval (γ t) (pderiv i L))
        (∑ k : σ, eval u (pderiv k (pderiv i L)) * v k) 0 := by
      simpa [Function.comp_def] using h1_fd.comp_hasDerivAt (0 : ℝ) hγ_d
    have h2_raw : HasDerivAt (fun t ↦ deriv γ t i) (deriv (deriv γ) 0 i) 0 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          hdγ_diff.hasDerivAt
    have h2 : HasDerivAt (fun t ↦ deriv γ t i) (deriv (fun t ↦ deriv γ t i) 0) 0 :=
      h2_raw.deriv ▸ h2_raw
    have hprod := h1.fun_mul h2
    have hγd0 : deriv γ 0 i = v i := congrFun hγ_d.deriv i
    simpa [hγ0, hγd0] using hprod
  have hderiv_eq : deriv h =ᶠ[𝓝 0] fun t ↦ ∑ i : σ, eval (γ t) (pderiv i L) * deriv γ t i :=
    hderiv_h.mono fun _ ht ↦ ht.deriv
  have hd2 : HasDerivAt (deriv h)
      (dotProduct v (((hessianMatrix L).map (eval u)).mulVec v)) 0 := by
    refine (hsum_d.congr_of_eventuallyEq hderiv_eq).congr_deriv ?_
    simp only [hKKT, zero_mul, add_zero, dotProduct, Matrix.mulVec, Matrix.map_apply,
      hessianMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pderiv_comm]
    ring
  exact second_deriv_nonneg_of_isMin hh_diff hh_min hd1 hd2

private lemma mulVec_dotProduct_eq_zero_of_psd_on_ker {σ : Type*} [Fintype σ] {m : ℕ}
    {A : Matrix (Fin m) σ ℝ} {H : Matrix σ σ ℝ} (hHsymm : H.IsSymm)
    (hpsd : ∀ w : σ → ℝ, A.mulVec w = 0 → 0 ≤ dotProduct w (H.mulVec w))
    {v : σ → ℝ} (hv : A.mulVec v = 0) (hv0 : dotProduct v (H.mulVec v) = 0) :
    ∀ w : σ → ℝ, A.mulVec w = 0 → dotProduct (H.mulVec v) w = 0 := by
  intro w hw
  have hsym : dotProduct w (H.mulVec v) = dotProduct v (H.mulVec w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHsymm.eq, dotProduct_comm]
  have hsym2 : dotProduct (H.mulVec v) w = dotProduct w (H.mulVec v) := dotProduct_comm _ _
  rw [hsym2]
  set c : ℝ := dotProduct w (H.mulVec v)
  set a : ℝ := dotProduct w (H.mulVec w)
  have ha : 0 ≤ a := hpsd w hw
  by_contra hc
  let t : ℝ := -c / (a + 1)
  have hker : A.mulVec (v + t • w) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw, smul_zero, add_zero]
  have hnn : 0 ≤ dotProduct (v + t • w) (H.mulVec (v + t • w)) := hpsd (v + t • w) hker
  have hexpand : dotProduct (v + t • w) (H.mulVec (v + t • w)) =
      2 * t * c + t ^ 2 * a := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hv0, ← hsym]
    simp only [smul_eq_mul, c, a]
    ring
  rw [hexpand] at hnn
  have hval : 2 * t * c + t ^ 2 * a = -(c ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    dsimp [t]
    field_simp [show a + 1 ≠ 0 by linarith]
    ring
  rw [hval, neg_div] at hnn
  have hpos : 0 < c ^ 2 * (a + 2) / (a + 1) ^ 2 := by positivity
  linarith

/-- **Generic SSOSC on smooth real algebraic varieties**: if `p : Fin m → MvPolynomial σ ℝ` has
surjective Jacobian at every point of its zero locus `V`, then for any base polynomial `f₀` and
almost every linear tilt `b : σ → ℝ`, every global minimizer `u ∈ V` of `addLinearTilt f₀ b`
admits Lagrange multipliers `lam : Fin m → ℝ` satisfying both KKT stationarity and strict
positivity of the Lagrangian Hessian on the tangent space `ker J(u)`. -/
theorem ae_nondegenerate_ssosc_addLinearTilt {σ : Type*} [Fintype σ] {m : ℕ}
    (p : Fin m → MvPolynomial σ ℝ)
    (hp : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
      Function.Surjective (TauCeti.jacobiMatrixAt p x).mulVec)
    (f₀ : MvPolynomial σ ℝ) :
    ∀ᵐ b : σ → ℝ ∂volume,
      ∀ u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
        (∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
          eval u (addLinearTilt f₀ b) ≤ eval x (addLinearTilt f₀ b)) →
        ∃ lam : Fin m → ℝ,
          (∀ i : σ, eval u (pderiv i (addLinearTilt f₀ b - ∑ j, C (lam j) * p j)) = 0) ∧
          ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
            0 < dotProduct v
              (((hessianMatrix (addLinearTilt f₀ b - ∑ j, C (lam j) * p j)).map
                (eval u)).mulVec v) := by
  classical
  rw [← TauCeti.affineZeroLocus_eq_zeroLocus] at hp ⊢
  rcases Set.eq_empty_or_nonempty (TauCeti.affineZeroLocus p) with hempty | ⟨x₀, hx₀⟩
  · exact Filter.Eventually.of_forall fun _ u hu ↦ (hempty ▸ hu).elim
  have hmle : Fintype.card (Fin m) ≤ Fintype.card σ := by
    have hsurj := hp x₀ hx₀
    have hle := LinearMap.finrank_le_finrank_of_surjective
      (f := (TauCeti.jacobiMatrixAt p x₀).mulVecLin) hsurj
    simpa only [Module.finrank_fintype_fun_eq_card] using hle
  let _ := TauCeti.affineZeroLocusChartedSpace hp
  have _ := TauCeti.isManifold_affineZeroLocus hp 1
  let E_M := Fin (Fintype.card σ - Fintype.card (Fin m)) → ℝ
  let E_L := Fin m → ℝ
  let E_S := σ → ℝ
  let I_prod := 𝓘(ℝ, E_M).prod 𝓘(ℝ, E_L)
  let Φ_amb : E_S × E_L → E_S := fun z i ↦
    eval z.1 (pderiv i f₀) - ∑ j : Fin m, z.2 j * eval z.1 (pderiv i (p j))
  let Φ : TauCeti.affineZeroLocus p × E_L → E_S := fun z ↦ Φ_amb (z.1.1, z.2)
  have hΦ_amb_c1 : ContDiff ℝ 1 Φ_amb := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have h1 : ContDiff ℝ 1 (fun z : E_S × E_L ↦ eval z.1 (pderiv i f₀)) :=
      ((AnalyticOnNhd.eval_mvPolynomial (pderiv i f₀)).contDiff.of_le le_top).comp contDiff_fst
    have h2 : ContDiff ℝ 1
        (fun z : E_S × E_L ↦ ∑ j : Fin m, z.2 j * eval z.1 (pderiv i (p j))) :=
      ContDiff.sum fun j _ ↦ by
        have hproj : ContDiff ℝ 1 (fun z : E_S × E_L ↦ z.2 j) := by
          simpa [Function.comp_def] using
            (ContinuousLinearMap.proj (R := ℝ) j : E_L →L[ℝ] ℝ).contDiff.comp contDiff_snd
        have hev : ContDiff ℝ 1 (fun z : E_S × E_L ↦ eval z.1 (pderiv i (p j))) :=
          ((AnalyticOnNhd.eval_mvPolynomial (pderiv i (p j))).contDiff.of_le le_top).comp
            contDiff_fst
        exact hproj.mul hev
    exact h1.sub h2
  have hΦ_cm : ContMDiff I_prod 𝓘(ℝ, E_S) 1 Φ := by
    have hmap : ContMDiff I_prod 𝓘(ℝ, E_S × E_L) 1
        (fun z : TauCeti.affineZeroLocus p × E_L ↦ (z.1.1, z.2)) :=
      ((TauCeti.contMDiff_coe_affineZeroLocus hp 1).comp contMDiff_fst).prodMk_space contMDiff_snd
    exact hΦ_amb_c1.contMDiff.comp hmap
  have hdim : Module.finrank ℝ (E_M × E_L) = Module.finrank ℝ E_S := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  have hnull : TauCeti.IsNullSet 𝓘(ℝ, E_S)
      (Φ '' {z | ¬ TauCeti.IsRegularPoint I_prod 𝓘(ℝ, E_S) Φ z}) :=
    hΦ_cm.isNullSet_image_criticalPoints (by rw [hdim]; simp)
  have hvol_crit : volume (Φ '' {z | ¬ TauCeti.IsRegularPoint I_prod 𝓘(ℝ, E_S) Φ z}) = 0 := by
    simpa using hnull.chartwise (0 : E_S) (volume : Measure E_S)
  have hneg_ae : ∀ᵐ b : E_S ∂volume,
      -b ∉ Φ '' {z | ¬ TauCeti.IsRegularPoint I_prod 𝓘(ℝ, E_S) Φ z} := by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure E_S) (r := (-1 : ℝ))
      (by norm_num)
    have hpre : volume ((fun b : E_S ↦ (-1 : ℝ) • b) ⁻¹'
        (Φ '' {z | ¬ TauCeti.IsRegularPoint I_prod 𝓘(ℝ, E_S) Φ z})) = 0 :=
      hqmp.preimage_null hvol_crit
    rw [ae_iff]
    convert hpre using 2
    ext b
    simp
  have hΦ_amb_fd : ∀ (u : E_S) (lam : E_L),
      HasFDerivAt Φ_amb
        (ContinuousLinearMap.pi fun i : σ ↦
          (∑ k : σ, eval u (pderiv k (pderiv i (f₀ - ∑ j, C (lam j) * p j))) •
              ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ E_S E_L))) -
          (∑ j : Fin m, eval u (pderiv i (p j)) •
              ((ContinuousLinearMap.proj (R := ℝ) j).comp (ContinuousLinearMap.snd ℝ E_S E_L))))
        (u, lam) := by
    intro u lam
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have h1 : HasFDerivAt (fun z : E_S × E_L ↦ eval z.1 (pderiv i f₀))
        ((∑ k : σ, eval u (pderiv k (pderiv i f₀)) •
          (ContinuousLinearMap.proj (R := ℝ) k : E_S →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.fst ℝ E_S E_L)) (u, lam) := by
      simpa [Function.comp_def] using
        (MvPolynomial.hasFDerivAt_eval (pderiv i f₀) u).comp (u, lam)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, lam)))
    have h2 : HasFDerivAt
        (fun z : E_S × E_L ↦ ∑ j : Fin m, z.2 j * eval z.1 (pderiv i (p j)))
        (∑ j : Fin m,
          (lam j • ((∑ k : σ, eval u (pderiv k (pderiv i (p j))) •
              (ContinuousLinearMap.proj (R := ℝ) k : E_S →L[ℝ] ℝ)).comp
              (ContinuousLinearMap.fst ℝ E_S E_L)) +
          eval u (pderiv i (p j)) •
            ((ContinuousLinearMap.proj (R := ℝ) j : E_L →L[ℝ] ℝ).comp
              (ContinuousLinearMap.snd ℝ E_S E_L)))) (u, lam) := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have ha : HasFDerivAt (fun z : E_S × E_L ↦ z.2 j)
          ((ContinuousLinearMap.proj (R := ℝ) j : E_L →L[ℝ] ℝ).comp
            (ContinuousLinearMap.snd ℝ E_S E_L)) (u, lam) := by
        simpa [Function.comp_def] using
          ((ContinuousLinearMap.proj (R := ℝ) j : E_L →L[ℝ] ℝ).hasFDerivAt (x := lam)).comp
            (u, lam) (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, lam)))
      have hb : HasFDerivAt (fun z : E_S × E_L ↦ eval z.1 (pderiv i (p j)))
          ((∑ k : σ, eval u (pderiv k (pderiv i (p j))) •
            (ContinuousLinearMap.proj (R := ℝ) k : E_S →L[ℝ] ℝ)).comp
            (ContinuousLinearMap.fst ℝ E_S E_L)) (u, lam) := by
        simpa [Function.comp_def] using
          (MvPolynomial.hasFDerivAt_eval (pderiv i (p j)) u).comp (u, lam)
            (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, lam)))
      simpa [add_comm] using ha.fun_mul hb
    refine (h1.sub h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨v, μ⟩ ↦ ?_
    simp only [sub_apply, sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_eq_mul,
      map_sub, map_sum, pderiv_C_mul, map_mul, eval_C]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ lam j * eval u (pderiv k (pderiv i (p j))) * v k)]
    have hcomm : ∑ j : Fin m, ∑ k : σ, lam j * (eval u (pderiv k (pderiv i (p j))) * v k) =
        ∑ j : Fin m, ∑ k : σ, lam j * eval u (pderiv k (pderiv i (p j))) * v k :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomm]
    ring
  filter_upwards [hneg_ae] with b hb u hu hmin
  obtain ⟨lam, hKKT, hSONC⟩ := kkt_and_sonc_of_globalMin_affineZeroLocus hp hu hmin
  refine ⟨lam, hKKT, fun v hv0 hvker ↦ ?_⟩
  have hge : 0 ≤ dotProduct v
      (((hessianMatrix (addLinearTilt f₀ b - ∑ j, C (lam j) * p j)).map (eval u)).mulVec v) :=
    hSONC v hvker
  refine lt_of_le_of_ne hge ?_
  intro heq0
  have hzero : dotProduct v
      (((hessianMatrix (f₀ - ∑ j, C (lam j) * p j)).map (eval u)).mulVec v) = 0 := by
    have hH : hessianMatrix (addLinearTilt f₀ b - ∑ j, C (lam j) * p j) =
        hessianMatrix (f₀ - ∑ j, C (lam j) * p j) := by
      simp [hessianMatrix_sub, hessianMatrix_addLinearTilt]
    rw [hH] at heq0
    exact heq0.symm
  let L₀ : MvPolynomial σ ℝ := f₀ - ∑ j : Fin m, C (lam j) * p j
  let H_L : Matrix σ σ ℝ := (hessianMatrix L₀).map (eval u)
  have hH_symm : H_L.IsSymm := by
    ext i j
    simp [H_L, hessianMatrix_apply, pderiv_comm]
  have hpsd_ker : ∀ w : σ → ℝ, (TauCeti.jacobiMatrixAt p u).mulVec w = 0 →
      0 ≤ dotProduct w (H_L.mulVec w) := by
    intro w hw
    have hw' : ∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * w i = 0 := fun j ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun hw j
    have hH : hessianMatrix (addLinearTilt f₀ b - ∑ j, C (lam j) * p j) = hessianMatrix L₀ := by
      simp [L₀, hessianMatrix_sub, hessianMatrix_addLinearTilt]
    simpa [H_L, hH] using hSONC w hw'
  have hv_mulVec : (TauCeti.jacobiMatrixAt p u).mulVec v = 0 := by
    funext j
    simpa [Matrix.mulVec, dotProduct] using hvker j
  have horth : ∀ w : σ → ℝ, (TauCeti.jacobiMatrixAt p u).mulVec w = 0 →
      dotProduct (H_L.mulVec v) w = 0 :=
    mulVec_dotProduct_eq_zero_of_psd_on_ker hH_symm hpsd_ker hv_mulVec hzero
  obtain ⟨μ, hμ⟩ := exists_vecMul_eq_of_dotProduct_eq_zero_on_ker
    (TauCeti.jacobiMatrixAt p u) (H_L.mulVec v) horth
  let u' : TauCeti.affineZeroLocus p := ⟨u, hu⟩
  have hv_range : v ∈ (mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
      (Subtype.val : TauCeti.affineZeroLocus p → E_S) u').range := by
    have hrange := TauCeti.range_mfderiv_coe_affineZeroLocus hp u'
    have hker_mem : v ∈ LinearMap.ker (TauCeti.jacobiMatrixAt p u').mulVecLin := hv_mulVec
    exact hrange.symm ▸ hker_mem
  obtain ⟨ξ, hξ⟩ := hv_range
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hξ
    exact hv0 hξ.symm
  have hΦ_eq : Φ (u', lam) = -b := by
    funext i
    have hki := hKKT i
    simp only [map_sub, pderiv_addLinearTilt, map_add, eval_C, map_sum, pderiv_C_mul,
      map_mul] at hki
    simp only [Φ, Φ_amb, Pi.neg_apply]
    linarith
  have hpair_md : HasMFDerivAt I_prod 𝓘(ℝ, E_S × E_L)
      (fun z : TauCeti.affineZeroLocus p × E_L ↦ (z.1.1, z.2)) (u', lam)
      (((mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
          (Subtype.val : TauCeti.affineZeroLocus p → E_S) u').comp
          (ContinuousLinearMap.fst ℝ E_M E_L)).prod
        (ContinuousLinearMap.snd ℝ E_M E_L)) := by
    have h1 : HasMFDerivAt I_prod 𝓘(ℝ, E_S)
        (fun z : TauCeti.affineZeroLocus p × E_L ↦ z.1.1) (u', lam)
        ((mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
            (Subtype.val : TauCeti.affineZeroLocus p → E_S) u').comp
          (ContinuousLinearMap.fst ℝ E_M E_L)) :=
      ((TauCeti.contMDiff_coe_affineZeroLocus hp 1 u').mdifferentiableAt
        one_ne_zero).hasMFDerivAt.comp (u', lam) (hasMFDerivAt_fst (u', lam))
    have h2 : HasMFDerivAt I_prod 𝓘(ℝ, E_L)
        (fun z : TauCeti.affineZeroLocus p × E_L ↦ z.2) (u', lam)
        (ContinuousLinearMap.snd ℝ E_M E_L) :=
      hasMFDerivAt_snd (u', lam)
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have hΦ_md : HasMFDerivAt I_prod 𝓘(ℝ, E_S) Φ (u', lam)
      ((ContinuousLinearMap.pi fun i : σ ↦
          (∑ k : σ, eval u (pderiv k (pderiv i L₀)) •
              ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ E_S E_L))) -
          (∑ j : Fin m, eval u (pderiv i (p j)) •
              ((ContinuousLinearMap.proj (R := ℝ) j).comp
                (ContinuousLinearMap.snd ℝ E_S E_L)))).comp
        (((mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
            (Subtype.val : TauCeti.affineZeroLocus p → E_S) u').comp
            (ContinuousLinearMap.fst ℝ E_M E_L)).prod
          (ContinuousLinearMap.snd ℝ E_M E_L))) :=
    (hΦ_amb_fd u lam).hasMFDerivAt.comp (u', lam) hpair_md
  let w : TangentSpace I_prod (u', lam) := (ξ, μ)
  have hker_mf : mfderiv I_prod 𝓘(ℝ, E_S) Φ (u', lam) w = 0 := by
    rw [hΦ_md.mfderiv]
    funext i
    have heval_w :
        (ContinuousLinearMap.pi fun i : σ ↦
            (∑ k : σ, eval u (pderiv k (pderiv i L₀)) •
                ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ E_S E_L))) -
            (∑ j : Fin m, eval u (pderiv i (p j)) •
                ((ContinuousLinearMap.proj (R := ℝ) j).comp
                  (ContinuousLinearMap.snd ℝ E_S E_L))))
          (v, μ) i =
          (∑ k : σ, eval u (pderiv k (pderiv i L₀)) * v k) -
            (∑ j : Fin m, eval u (pderiv i (p j)) * μ j) := by
      rw [ContinuousLinearMap.pi_apply, sub_apply, sum_apply, sum_apply]
      simp [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
    have hstep :
        ((ContinuousLinearMap.pi fun i : σ ↦
            (∑ k : σ, eval u (pderiv k (pderiv i L₀)) •
                ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ E_S E_L))) -
            (∑ j : Fin m, eval u (pderiv i (p j)) •
                ((ContinuousLinearMap.proj (R := ℝ) j).comp
                  (ContinuousLinearMap.snd ℝ E_S E_L))))
          (mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
            (Subtype.val : TauCeti.affineZeroLocus p → E_S) u' ξ, μ)) i =
          (∑ k : σ, eval u (pderiv k (pderiv i L₀)) * v k) -
            (∑ j : Fin m, eval u (pderiv i (p j)) * μ j) := by
      have hfst : (mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
          (Subtype.val : TauCeti.affineZeroLocus p → E_S) u' ξ : E_S) = v := hξ
      change (ContinuousLinearMap.pi fun i : σ ↦
            (∑ k : σ, eval u (pderiv k (pderiv i L₀)) •
                ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ E_S E_L))) -
            (∑ j : Fin m, eval u (pderiv i (p j)) •
                ((ContinuousLinearMap.proj (R := ℝ) j).comp
                  (ContinuousLinearMap.snd ℝ E_S E_L))))
          ((mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
            (Subtype.val : TauCeti.affineZeroLocus p → E_S) u' ξ : E_S), μ) i = _
      rw [hfst]
      exact heval_w
    change ((ContinuousLinearMap.pi fun i : σ ↦
            (∑ k : σ, eval u (pderiv k (pderiv i L₀)) •
                ((ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.fst ℝ E_S E_L))) -
            (∑ j : Fin m, eval u (pderiv i (p j)) •
                ((ContinuousLinearMap.proj (R := ℝ) j).comp
                  (ContinuousLinearMap.snd ℝ E_S E_L))))
          (mfderiv 𝓘(ℝ, E_M) 𝓘(ℝ, E_S)
            (Subtype.val : TauCeti.affineZeroLocus p → E_S) u' ξ, μ)) i = 0
    rw [hstep]
    have hμi : ∑ j : Fin m, eval u (pderiv i (p j)) * μ j = (H_L.mulVec v) i := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hμ i
    have hHv : ∑ k : σ, eval u (pderiv k (pderiv i L₀)) * v k = (H_L.mulVec v) i := by
      simp only [H_L, Matrix.mulVec, dotProduct, Matrix.map_apply, hessianMatrix_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pderiv_comm]
    linarith
  have hnot_reg : ¬ TauCeti.IsRegularPoint I_prod 𝓘(ℝ, E_S) Φ (u', lam) := by
    rw [TauCeti.isRegularPoint_iff_injective_mfderiv hdim]
    intro hinj
    have hzero_pair : w = 0 := hinj (by rw [hker_mf, map_zero])
    exact hξ_ne (congrArg Prod.fst hzero_pair)
  exact hb ⟨(u', lam), hnot_reg, hΦ_eq⟩

end SmoothVarietySard

/-! ### Zariski-open generic uniqueness and SSOSC on compact smooth varieties -/

section CompactSmoothGeneric

/-- Specializing the parameter variables `Sum.inl` of `F : MvPolynomial (ι ⊕ σ) ℝ` to
`c : ι → ℝ`. -/
private noncomputable def evalParam {ι σ : Type*} (F : MvPolynomial (ι ⊕ σ) ℝ) (c : ι → ℝ) :
    MvPolynomial σ ℝ :=
  bind₁ (Sum.elim (fun a ↦ C (c a)) X) F

private lemma eval_evalParam {ι σ : Type*} (F : MvPolynomial (ι ⊕ σ) ℝ) (c : ι → ℝ) (x : σ → ℝ) :
    eval x (evalParam F c) = eval (Sum.elim c x) F := by
  have h1 : eval x (evalParam F c) = aeval x (bind₁ (Sum.elim (fun a ↦ C (c a)) X) F) := rfl
  have h2 : aeval x (bind₁ (Sum.elim (fun a ↦ C (c a)) X) F) =
      aeval (fun s ↦ aeval x (Sum.elim (fun a ↦ C (c a)) X s)) F :=
    aeval_bind₁ x _ F
  have h3 : (fun s : ι ⊕ σ ↦ aeval x (Sum.elim (fun a ↦ C (c a)) X s)) = Sum.elim c x := by
    funext s
    cases s <;> simp
  rw [h1, h2, h3]
  rfl

private lemma pderiv_evalParam {ι σ : Type*} (F : MvPolynomial (ι ⊕ σ) ℝ) (c : ι → ℝ) (i : σ) :
    pderiv i (evalParam F c) = evalParam (pderiv (Sum.inr i) F) c := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simp [evalParam]
  | add f g hf hg =>
    have h1 : evalParam (f + g) c = evalParam f c + evalParam g c := map_add _ f g
    have h2 : evalParam (pderiv (Sum.inr i) (f + g)) c =
        evalParam (pderiv (Sum.inr i) f) c + evalParam (pderiv (Sum.inr i) g) c := by
      rw [map_add]
      exact map_add _ _ _
    rw [h1, map_add, h2, hf, hg]
  | mul_X f s hf =>
    cases s with
    | inl a =>
      have h1 : evalParam (f * X (Sum.inl a)) c = evalParam f c * C (c a) := by
        simp [evalParam]
      have hne : (Sum.inl a : ι ⊕ σ) ≠ Sum.inr i := by simp
      have h2 : pderiv (Sum.inr i) (f * X (Sum.inl a)) =
          pderiv (Sum.inr i) f * X (Sum.inl a) := by
        rw [pderiv_mul, pderiv_X_of_ne hne, mul_zero, add_zero]
      have h3 : evalParam (pderiv (Sum.inr i) f * X (Sum.inl a)) c =
          evalParam (pderiv (Sum.inr i) f) c * C (c a) := by
        simp [evalParam]
      rw [h1, pderiv_mul, pderiv_C, mul_zero, add_zero, h2, h3, hf]
    | inr k =>
      have h1 : evalParam (f * X (Sum.inr k)) c = evalParam f c * X k := by
        simp [evalParam]
      have h2 : evalParam (pderiv (Sum.inr i) (f * X (Sum.inr k))) c =
          evalParam (pderiv (Sum.inr i) f) c * X k +
            evalParam f c * (if k = i then 1 else 0) := by
        rw [pderiv_mul, pderiv_X]
        by_cases hki : k = i
        · subst hki
          simp [evalParam]
        · simp [hki, evalParam]
      rw [h1, pderiv_mul, pderiv_X, h2, hf]
      by_cases hki : k = i
      · subst hki
        simp
      · simp [hki]

private lemma isSemialgebraic_good_uniqueMin_and_ssosc {ι σ : Type*} [Fintype σ]
    {m : ℕ} (p : Fin m → MvPolynomial σ ℝ) (F : MvPolynomial (ι ⊕ σ) ℝ) :
    TauCeti.IsSemialgebraic
      {c : ι → ℝ |
        (∃! u : σ → ℝ, u ∈ TauCeti.affineZeroLocus p ∧
          ∀ x ∈ TauCeti.affineZeroLocus p, eval u (evalParam F c) ≤ eval x (evalParam F c)) ∧
        ∀ u ∈ TauCeti.affineZeroLocus p,
          (∀ x ∈ TauCeti.affineZeroLocus p, eval u (evalParam F c) ≤ eval x (evalParam F c)) →
          ∃ lam : Fin m → ℝ,
            (∀ i : σ, eval u (pderiv i (evalParam F c - ∑ j, C (lam j) * p j)) = 0) ∧
            ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
              0 < dotProduct v
                (((hessianMatrix (evalParam F c - ∑ j, C (lam j) * p j)).map
                  (eval u)).mulVec v)} := by
  classical
  have hV_sa : TauCeti.IsSemialgebraic (TauCeti.affineZeroLocus p) := by
    have heq : TauCeti.affineZeroLocus p = ⋂ j : Fin m, {x : σ → ℝ | eval x (p j) = 0} := by
      ext x
      simp [TauCeti.mem_affineZeroLocus]
    rw [heq]
    exact TauCeti.IsSemialgebraic.iInter fun j ↦ TauCeti.isSemialgebraic_eval_eq_zero (p j)
  let isMinSet : Set (ι ⊕ σ → ℝ) :=
    {z | z ∘ Sum.inr ∈ TauCeti.affineZeroLocus p ∧
      ∀ x ∈ TauCeti.affineZeroLocus p, eval z F ≤ eval (Sum.elim (z ∘ Sum.inl) x) F}
  have hisMin_sa : TauCeti.IsSemialgebraic isMinSet := by
    have hbody : TauCeti.IsSemialgebraic
        {w : (ι ⊕ σ) ⊕ σ → ℝ |
          w ∘ Sum.inr ∈ TauCeti.affineZeroLocus p →
            eval (w ∘ Sum.inl) F ≤ eval (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) F} := by
      have h1 : TauCeti.IsSemialgebraic
          {w : (ι ⊕ σ) ⊕ σ → ℝ | w ∘ Sum.inr ∈ TauCeti.affineZeroLocus p} :=
        hV_sa.preimage_comp Sum.inr
      have h2 : TauCeti.IsSemialgebraic
          {w : (ι ⊕ σ) ⊕ σ → ℝ |
            eval (w ∘ Sum.inl) F ≤ eval (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) F} := by
        have hrew : {w : (ι ⊕ σ) ⊕ σ → ℝ |
            eval (w ∘ Sum.inl) F ≤ eval (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) F} =
            {w : (ι ⊕ σ) ⊕ σ → ℝ |
              eval w (rename Sum.inl F) ≤
                eval w (rename (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) F)} := by
          ext w
          simp only [mem_ofPred_eq, eval_rename]
          have harg : Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) =
              w ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr := by
            funext s
            cases s <;> rfl
          rw [harg]
        rw [hrew]
        exact TauCeti.isSemialgebraic_eval_le _ _
      simpa only [Set.compl_ofPred, Set.ofPred_or, imp_iff_not_or] using h1.compl.union h2
    have hforall := hbody.setOf_forall_sumElim
    have heq : isMinSet =
        ((fun z : ι ⊕ σ → ℝ ↦ z ∘ Sum.inr) ⁻¹' TauCeti.affineZeroLocus p) ∩
        {z : ι ⊕ σ → ℝ | ∀ y : σ → ℝ, Sum.elim z y ∈
          {w : (ι ⊕ σ) ⊕ σ → ℝ |
            w ∘ Sum.inr ∈ TauCeti.affineZeroLocus p →
              eval (w ∘ Sum.inl) F ≤ eval (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) F}} := by
      ext z
      have hcomp : ∀ y : σ → ℝ, (Sum.elim z y) ∘ Sum.inl ∘ Sum.inl = z ∘ Sum.inl := fun y ↦ by
        funext a
        rfl
      simp [isMinSet, hcomp]
    rw [heq]
    exact (hV_sa.preimage_comp Sum.inr).inter hforall
  have hUnique_sa : TauCeti.IsSemialgebraic
      {c : ι → ℝ | ∃! u : σ → ℝ, Sum.elim c u ∈ isMinSet} := by
    have himp : TauCeti.IsSemialgebraic
        {w : (ι ⊕ σ) ⊕ σ → ℝ |
          Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) ∈ isMinSet →
            w ∘ Sum.inr = w ∘ Sum.inl ∘ Sum.inr} := by
      have h1 : TauCeti.IsSemialgebraic
          {w : (ι ⊕ σ) ⊕ σ → ℝ |
            Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) ∈ isMinSet} := by
        have hrew : {w : (ι ⊕ σ) ⊕ σ → ℝ |
            Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) ∈ isMinSet} =
            (fun w : (ι ⊕ σ) ⊕ σ → ℝ ↦ w ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹' isMinSet := by
          ext w
          have harg : Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) =
              w ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr := by
            funext s
            cases s <;> rfl
          simp [harg]
        rw [hrew]
        exact hisMin_sa.preimage_comp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
      have h2 : TauCeti.IsSemialgebraic
          {w : (ι ⊕ σ) ⊕ σ → ℝ | w ∘ Sum.inr = w ∘ Sum.inl ∘ Sum.inr} := by
        have heq : {w : (ι ⊕ σ) ⊕ σ → ℝ | w ∘ Sum.inr = w ∘ Sum.inl ∘ Sum.inr} =
            ⋂ i : σ, {w : (ι ⊕ σ) ⊕ σ → ℝ |
              eval w (X (Sum.inr i) - X (Sum.inl (Sum.inr i))) = 0} := by
          ext w
          simp [funext_iff, sub_eq_zero]
        rw [heq]
        exact TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero _
      simpa only [Set.compl_ofPred, Set.ofPred_or, imp_iff_not_or] using h1.compl.union h2
    have hinner := hisMin_sa.inter himp.setOf_forall_sumElim
    convert hinner.setOf_exists_sumElim using 1
    ext c
    have hcomp1 : ∀ (u y : σ → ℝ),
        (Sum.elim (Sum.elim c u) y) ∘ Sum.inl ∘ Sum.inl = c := fun u y ↦ by
      funext a
      rfl
    have hcomp2 : ∀ (u y : σ → ℝ),
        (Sum.elim (Sum.elim c u) y) ∘ Sum.inl ∘ Sum.inr = u := fun u y ↦ by
      funext i
      rfl
    simp [ExistsUnique, hcomp1, hcomp2]
  have hSSOSC_sa : TauCeti.IsSemialgebraic
      {c : ι → ℝ |
        ∀ u : σ → ℝ, Sum.elim c u ∈ isMinSet →
          ∃ lam : Fin m → ℝ,
            (∀ i : σ, eval (Sum.elim c u) (pderiv (Sum.inr i) F) -
              ∑ j : Fin m, lam j * eval u (pderiv i (p j)) = 0) ∧
            ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
              0 < ∑ i : σ, ∑ k : σ, v i * v k *
                (eval (Sum.elim c u) (pderiv (Sum.inr i) (pderiv (Sum.inr k) F)) -
                  ∑ j : Fin m, lam j * eval u (pderiv i (pderiv k (p j))))} := by
    let KKTSet : Set ((ι ⊕ σ) ⊕ Fin m → ℝ) :=
      ⋂ i : σ, {w | eval w (rename Sum.inl (pderiv (Sum.inr i) F) -
        ∑ j : Fin m, X (Sum.inr j) * rename (Sum.inl ∘ Sum.inr) (pderiv i (p j))) = 0}
    have hKKT_sa : TauCeti.IsSemialgebraic KKTSet :=
      TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero _
    let Q_hess : MvPolynomial (((ι ⊕ σ) ⊕ Fin m) ⊕ σ) ℝ :=
      ∑ i : σ, ∑ k : σ, X (Sum.inr i) * X (Sum.inr k) *
        (rename (Sum.inl ∘ Sum.inl) (pderiv (Sum.inr i) (pderiv (Sum.inr k) F)) -
          ∑ j : Fin m, X (Sum.inl (Sum.inr j)) *
            rename (Sum.inl ∘ Sum.inl ∘ Sum.inr) (pderiv i (pderiv k (p j))))
    let vZeroSet : Set (((ι ⊕ σ) ⊕ Fin m) ⊕ σ → ℝ) :=
      ⋂ i : σ, {w | eval w (X (Sum.inr i)) = 0}
    let kerSet : Set (((ι ⊕ σ) ⊕ Fin m) ⊕ σ → ℝ) :=
      ⋂ j : Fin m, {w | eval w
        (∑ i : σ, rename (Sum.inl ∘ Sum.inl ∘ Sum.inr) (pderiv i (p j)) * X (Sum.inr i)) = 0}
    let vCondSet : Set (((ι ⊕ σ) ⊕ Fin m) ⊕ σ → ℝ) :=
      (vZeroSetᶜ ∩ kerSet)ᶜ ∪ {w | 0 < eval w Q_hess}
    have hvCond_sa : TauCeti.IsSemialgebraic vCondSet :=
      (((TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_eq_zero _).compl.inter
        (TauCeti.IsSemialgebraic.iInter fun j ↦
          TauCeti.isSemialgebraic_eval_eq_zero _)).compl).union
        (TauCeti.isSemialgebraic_eval_pos Q_hess)
    have hlamBody_sa : TauCeti.IsSemialgebraic
        (KKTSet ∩ {w | ∀ v : σ → ℝ, Sum.elim w v ∈ vCondSet}) :=
      hKKT_sa.inter hvCond_sa.setOf_forall_sumElim
    have huBody_sa : TauCeti.IsSemialgebraic
        (isMinSetᶜ ∪ {z : ι ⊕ σ → ℝ | ∃ lam : Fin m → ℝ,
          Sum.elim z lam ∈ KKTSet ∩ {w | ∀ v : σ → ℝ, Sum.elim w v ∈ vCondSet}}) :=
      hisMin_sa.compl.union hlamBody_sa.setOf_exists_sumElim
    convert huBody_sa.setOf_forall_sumElim using 1
    ext c
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, KKTSet, vCondSet,
      vZeroSet, kerSet, mem_iInter, Q_hess, map_sub, map_sum, map_mul, eval_rename, eval_X,
      not_and, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    refine forall_congr' fun u ↦ ?_
    rw [imp_iff_not_or]
    refine or_congr_right (exists_congr fun lam ↦ and_congr ?_ ?_)
    · exact forall_congr' fun i ↦ by rfl
    · refine forall_congr' fun v ↦ ?_
      have hv_iff : (∀ i : σ, v i = 0) ↔ v = 0 := ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩
      simp only [hv_iff]
      tauto
  convert hUnique_sa.inter hSSOSC_sa using 1
  ext c
  have hmin_iff : ∀ u : σ → ℝ, Sum.elim c u ∈ isMinSet ↔
      u ∈ TauCeti.affineZeroLocus p ∧
        ∀ x ∈ TauCeti.affineZeroLocus p, eval u (evalParam F c) ≤ eval x (evalParam F c) := by
    intro u
    simp only [isMinSet, mem_ofPred_eq, eval_evalParam]
    rfl
  have hkkt_iff : ∀ (u : σ → ℝ) (lam : Fin m → ℝ) (i : σ),
      eval u (pderiv i (evalParam F c - ∑ j : Fin m, C (lam j) * p j)) =
        eval (Sum.elim c u) (pderiv (Sum.inr i) F) -
          ∑ j : Fin m, lam j * eval u (pderiv i (p j)) := by
    intro u lam i
    simp [map_sub, map_sum, pderiv_evalParam, eval_evalParam]
  have hhess_eq : ∀ (u : σ → ℝ) (lam : Fin m → ℝ) (v : σ → ℝ),
      dotProduct v (((hessianMatrix (evalParam F c - ∑ j : Fin m, C (lam j) * p j)).map
          (eval u)).mulVec v) =
        ∑ i : σ, ∑ k : σ, v i * v k *
          (eval (Sum.elim c u) (pderiv (Sum.inr i) (pderiv (Sum.inr k) F)) -
            ∑ j : Fin m, lam j * eval u (pderiv i (pderiv k (p j)))) := by
    intro u lam v
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, hessianMatrix_apply, map_sub, map_sum,
      pderiv_C_mul, pderiv_evalParam, eval_evalParam, map_mul, eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine and_congr (existsUnique_congr fun u ↦ (hmin_iff u).symm) ?_
  refine forall_congr' fun u ↦ ?_
  rw [hmin_iff u, and_imp]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ exists_congr fun lam ↦ ?_
  simp only [hkkt_iff, hhess_eq]

private lemma ae_of_forall_ae_split {ι κ σ : Type*} [Fintype ι] [Fintype σ]
    (e : κ ⊕ σ ≃ ι) {S : Set (ι → ℝ)} (hS : MeasurableSet S)
    (h : ∀ c₀ : κ → ℝ, ∀ᵐ b : σ → ℝ ∂volume, (fun a : ι ↦ Sum.elim c₀ b (e.symm a)) ∈ S) :
    ∀ᵐ c : ι → ℝ ∂volume, c ∈ S := by
  have _ : Finite κ := Finite.of_injective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  let _ := Fintype.ofFinite κ
  let Ψ : (κ → ℝ) × (σ → ℝ) ≃ᵐ (ι → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ σ ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e)
  have hΨ_apply : ∀ p : (κ → ℝ) × (σ → ℝ), Ψ p = fun a : ι ↦ Sum.elim p.1 p.2 (e.symm a) := by
    intro ⟨c₀, b⟩
    funext a
    obtain ⟨z, rfl⟩ := e.surjective a
    rw [e.symm_apply_apply]
    simp only [Ψ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    cases z <;> rfl
  have hmp : MeasurePreserving Ψ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : κ ⊕ σ ↦ ℝ))
  have hprod : ∀ᵐ p : (κ → ℝ) × (σ → ℝ) ∂volume, Ψ p ∈ S := by
    refine (Measure.ae_prod_iff_ae_ae (hS.preimage Ψ.measurable)).mpr ?_
    exact Filter.Eventually.of_forall fun c₀ ↦ by simpa only [hΨ_apply] using h c₀
  rw [ae_iff] at hprod ⊢
  change volume Sᶜ = 0
  rw [← hmp.measure_preimage_equiv Sᶜ]
  exact hprod

/-- **Zariski-open generic uniqueness and SSOSC on compact smooth real algebraic varieties
(degree-`≤ d` polynomials)**: let `p : Fin m → MvPolynomial σ ℝ` cut out a nonempty compact smooth
real algebraic variety `V` (surjective Jacobian at every point of `V`), and let `1 ≤ d`. Then there
exists a nonzero polynomial `R : MvPolynomial (BoundedDegreeIndex σ d) ℝ` such that every
coefficient vector `c` with `eval c R ≠ 0` produces a polynomial `polyOfCoeffs d c` having a unique
global minimizer on `V` at which KKT stationarity and SSOSC hold. -/
theorem exists_zariskiOpen_uniqueMin_and_ssosc_of_compact_smooth {σ : Type*} [Fintype σ]
    {m : ℕ} (p : Fin m → MvPolynomial σ ℝ)
    (hVne : (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))).Nonempty)
    (hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))))
    (hreg : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
      Function.Surjective (TauCeti.jacobiMatrixAt p x).mulVec)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ R : MvPolynomial (BoundedDegreeIndex σ d) ℝ, R ≠ 0 ∧
      ∀ c : BoundedDegreeIndex σ d → ℝ, eval c R ≠ 0 →
        (∃! u : σ → ℝ, u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) ∧
          ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
            eval u (polyOfCoeffs d c) ≤ eval x (polyOfCoeffs d c)) ∧
        ∀ u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
          (∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
            eval u (polyOfCoeffs d c) ≤ eval x (polyOfCoeffs d c)) →
          ∃ lam : Fin m → ℝ,
            (∀ i : σ, eval u (pderiv i (polyOfCoeffs d c - ∑ j, C (lam j) * p j)) = 0) ∧
            ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
              0 < dotProduct v
                (((hessianMatrix (polyOfCoeffs d c - ∑ j, C (lam j) * p j)).map
                  (eval u)).mulVec v) := by
  classical
  let F : MvPolynomial (BoundedDegreeIndex σ d ⊕ σ) ℝ :=
    ∑ α : BoundedDegreeIndex σ d, X (Sum.inl α) * rename Sum.inr (monomial α.1 1)
  have hF_eval : ∀ c : BoundedDegreeIndex σ d → ℝ, evalParam F c = polyOfCoeffs d c := by
    intro c
    simp only [F, evalParam, polyOfCoeffs_def, map_sum, map_mul, bind₁_X_right, Sum.elim_inl,
      bind₁_rename]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    simp [Function.comp_def]
  let Good : Set (BoundedDegreeIndex σ d → ℝ) :=
    {c |
      (∃! u : σ → ℝ, u ∈ TauCeti.affineZeroLocus p ∧
        ∀ x ∈ TauCeti.affineZeroLocus p,
          eval u (polyOfCoeffs d c) ≤ eval x (polyOfCoeffs d c)) ∧
      ∀ u ∈ TauCeti.affineZeroLocus p,
        (∀ x ∈ TauCeti.affineZeroLocus p,
          eval u (polyOfCoeffs d c) ≤ eval x (polyOfCoeffs d c)) →
        ∃ lam : Fin m → ℝ,
          (∀ i : σ, eval u (pderiv i (polyOfCoeffs d c - ∑ j, C (lam j) * p j)) = 0) ∧
          ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval u (pderiv i (p j)) * v i = 0) →
            0 < dotProduct v
              (((hessianMatrix (polyOfCoeffs d c - ∑ j, C (lam j) * p j)).map (eval u)).mulVec v)}
  have hGood_sa : TauCeti.IsSemialgebraic Good := by
    simpa only [Good, hF_eval] using isSemialgebraic_good_uniqueMin_and_ssosc p F
  let linIdx : σ ↪ BoundedDegreeIndex σ d :=
    ⟨fun i ↦ ⟨Finsupp.single i 1, by simpa using hd⟩, fun i j hij ↦ by
      have h : (1 : ℕ) = Finsupp.single j 1 i := by
        simpa using congrArg (fun α : BoundedDegreeIndex σ d ↦ α.1 i) hij
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at h
      exact one_ne_zero h⟩
  let κ := {α : BoundedDegreeIndex σ d // α ∉ Set.range linIdx}
  let eSplit : κ ⊕ σ ≃ BoundedDegreeIndex σ d :=
    { toFun := Sum.elim Subtype.val linIdx
      invFun := fun α ↦
        if h : ∃ i, linIdx i = α then Sum.inr h.choose else Sum.inl ⟨α, h⟩
      left_inv := fun z ↦ by
        cases z with
        | inl α =>
          have hnot : ¬ ∃ i, linIdx i = α.1 := α.2
          dsimp only [Sum.elim_inl]
          rw [dite_eq_right hnot]
        | inr i =>
          have h : ∃ j, linIdx j = linIdx i := ⟨i, rfl⟩
          dsimp only [Sum.elim_inr]
          rw [dite_eq_left h]
          exact congrArg Sum.inr (linIdx.injective h.choose_spec)
      right_inv := fun α ↦ by
        dsimp only
        by_cases h : ∃ i, linIdx i = α
        · rw [dite_eq_left h]
          exact h.choose_spec
        · rw [dite_eq_right h]
          rfl }
  have hsplit_poly : ∀ (c₀ : κ → ℝ) (b : σ → ℝ),
      polyOfCoeffs d (fun α ↦ Sum.elim c₀ b (eSplit.symm α)) =
        addLinearTilt (∑ α : κ, C (c₀ α) * monomial α.1.1 1) b := by
    intro c₀ b
    rw [polyOfCoeffs_def, addLinearTilt_def, ← Fintype.sum_equiv eSplit _ _ fun _ ↦ rfl,
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [eSplit.symm_apply_apply]
      rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eSplit.symm_apply_apply]
      change C (b i) * monomial (Finsupp.single i 1) 1 = C (b i) * X i
      rfl
  have hae_good : ∀ᵐ c : BoundedDegreeIndex σ d → ℝ ∂volume, c ∈ Good := by
    refine ae_of_forall_ae_split eSplit (isSemialgebraic_measurableSet hGood_sa) fun c₀ ↦ ?_
    let f₀ : MvPolynomial σ ℝ := ∑ α : κ, C (c₀ α) * monomial α.1.1 1
    have huniq := ae_uniqueMin_addLinearTilt_of_isCompact hVne hVc
      (continuous_eval f₀).continuousOn
    have hssosc := ae_nondegenerate_ssosc_addLinearTilt p hreg f₀
    filter_upwards [huniq, hssosc] with b hb1 hb2
    rw [← TauCeti.affineZeroLocus_eq_zeroLocus] at hb1 hb2
    change (_ ∧ _)
    simp only [hsplit_poly c₀ b]
    refine ⟨?_, hb2⟩
    simpa only [eval_addLinearTilt] using hb1
  obtain ⟨R, hR0, hR⟩ := exists_nonzero_poly_disjoint_of_isSemialgebraic_ae_notMem
    hGood_sa.compl (hae_good.mono fun _ hc hnot ↦ hnot hc)
  refine ⟨R, hR0, fun c hc ↦ ?_⟩
  have hcG : c ∈ Good := by
    by_contra hnot
    exact hR c hc hnot
  simpa only [Good, mem_ofPred_eq, TauCeti.affineZeroLocus_eq_zeroLocus] using hcG

/-- **Zariski-open generic uniqueness and SSOSC on compact smooth real algebraic varieties
(symmetric-matrix quadratics)**: given an embedding `e : σ ↪ Fin N`, an anchor index
`k₀ ∉ Set.range e` with `c_fix k₀ = 1`, and a polynomial system `p : Fin m → MvPolynomial σ ℝ`
cutting out a nonempty compact smooth real algebraic variety `V`, there exists a nonzero polynomial
`R : MvPolynomial (UpperTriIdx N) ℝ` such that every symmetric matrix `symmMatrixOfUpper u` with
`eval u R ≠ 0` produces a quadratic objective `symmQuadPoly e c_fix (symmMatrixOfUpper u)` having a
unique global minimizer on `V` at which KKT stationarity and SSOSC hold. -/
theorem exists_zariskiOpen_uniqueMin_and_ssosc_symmQuad_of_compact_smooth {N : ℕ} {σ : Type*}
    [Fintype σ] (e : σ ↪ Fin N) {k₀ : Fin N} (hk₀ : k₀ ∉ Set.range e) {c_fix : Fin N → ℝ}
    (hc_fix : c_fix k₀ = 1) {m : ℕ} (p : Fin m → MvPolynomial σ ℝ)
    (hVne : (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))).Nonempty)
    (hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))))
    (hreg : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
      Function.Surjective (TauCeti.jacobiMatrixAt p x).mulVec) :
    ∃ R : MvPolynomial (UpperTriIdx N) ℝ, R ≠ 0 ∧
      ∀ u : UpperTriIdx N → ℝ, eval u R ≠ 0 →
        (∃! x : σ → ℝ, x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) ∧
          ∀ y ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
            eval x (symmQuadPoly e c_fix (symmMatrixOfUpper u)) ≤
              eval y (symmQuadPoly e c_fix (symmMatrixOfUpper u))) ∧
        ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
          (∀ y ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
            eval x (symmQuadPoly e c_fix (symmMatrixOfUpper u)) ≤
              eval y (symmQuadPoly e c_fix (symmMatrixOfUpper u))) →
          ∃ lam : Fin m → ℝ,
            (∀ i : σ, eval x (pderiv i
              (symmQuadPoly e c_fix (symmMatrixOfUpper u) - ∑ j, C (lam j) * p j)) = 0) ∧
            ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval x (pderiv i (p j)) * v i = 0) →
              0 < dotProduct v
                (((hessianMatrix (symmQuadPoly e c_fix (symmMatrixOfUpper u) -
                  ∑ j, C (lam j) * p j)).map (eval x)).mulVec v) := by
  classical
  let F : MvPolynomial (UpperTriIdx N ⊕ σ) ℝ :=
    ∑ r : Fin N, ∑ s : Fin N,
      (if h : r ≤ s then X (Sum.inl ⟨(r, s), h⟩) else X (Sum.inl ⟨(s, r), le_of_not_ge h⟩)) *
        rename Sum.inr (affineLiftPoly e c_fix r) * rename Sum.inr (affineLiftPoly e c_fix s)
  have hF_eval : ∀ u : UpperTriIdx N → ℝ,
      evalParam F u = symmQuadPoly e c_fix (symmMatrixOfUpper u) := by
    intro u
    have hsymm := symmMatrixOfUpper_isSymm u
    simp only [F, evalParam, symmQuadPoly_def, map_sum, map_mul, bind₁_rename]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hid : ∀ t : Fin N,
        bind₁ (Sum.elim (fun a ↦ C (u a)) X ∘ Sum.inr) (affineLiftPoly e c_fix t) =
          affineLiftPoly e c_fix t := fun t ↦ by
      simp [Function.comp_def]
    rw [hid r, hid s]
    have hs : symmMatrixOfUpper u s r = symmMatrixOfUpper u r s := congrFun (congrFun hsymm r) s
    rw [hs, add_self_div_two]
    by_cases h : r ≤ s
    · rw [dite_eq_left h, bind₁_X_right, Sum.elim_inl, symmMatrixOfUpper_apply_of_le u h]
    · rw [dite_eq_right h, bind₁_X_right, Sum.elim_inl,
        symmMatrixOfUpper_apply_of_lt u (lt_of_not_ge h)]
  let Good : Set (UpperTriIdx N → ℝ) :=
    {u |
      (∃! x : σ → ℝ, x ∈ TauCeti.affineZeroLocus p ∧
        ∀ y ∈ TauCeti.affineZeroLocus p,
          eval x (symmQuadPoly e c_fix (symmMatrixOfUpper u)) ≤
            eval y (symmQuadPoly e c_fix (symmMatrixOfUpper u))) ∧
      ∀ x ∈ TauCeti.affineZeroLocus p,
        (∀ y ∈ TauCeti.affineZeroLocus p,
          eval x (symmQuadPoly e c_fix (symmMatrixOfUpper u)) ≤
            eval y (symmQuadPoly e c_fix (symmMatrixOfUpper u))) →
        ∃ lam : Fin m → ℝ,
          (∀ i : σ, eval x (pderiv i
            (symmQuadPoly e c_fix (symmMatrixOfUpper u) - ∑ j, C (lam j) * p j)) = 0) ∧
          ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval x (pderiv i (p j)) * v i = 0) →
            0 < dotProduct v
              (((hessianMatrix (symmQuadPoly e c_fix (symmMatrixOfUpper u) -
                ∑ j, C (lam j) * p j)).map (eval x)).mulVec v)}
  have hGood_sa : TauCeti.IsSemialgebraic Good := by
    simpa only [Good, hF_eval] using isSemialgebraic_good_uniqueMin_and_ssosc p F
  let ancIdx : σ ↪ UpperTriIdx N := ⟨anchorPairIdx e k₀, anchorPairIdx_injective e hk₀⟩
  let κ := {q : UpperTriIdx N // q ∉ Set.range ancIdx}
  let eSplit : κ ⊕ σ ≃ UpperTriIdx N :=
    { toFun := Sum.elim Subtype.val ancIdx
      invFun := fun q ↦
        if h : ∃ i, ancIdx i = q then Sum.inr h.choose else Sum.inl ⟨q, h⟩
      left_inv := fun z ↦ by
        cases z with
        | inl q =>
          have hnot : ¬ ∃ i, ancIdx i = q.1 := q.2
          dsimp only [Sum.elim_inl]
          rw [dite_eq_right hnot]
        | inr i =>
          have h : ∃ j, ancIdx j = ancIdx i := ⟨i, rfl⟩
          dsimp only [Sum.elim_inr]
          rw [dite_eq_left h]
          exact congrArg Sum.inr (ancIdx.injective h.choose_spec)
      right_inv := fun q ↦ by
        dsimp only
        by_cases h : ∃ i, ancIdx i = q
        · rw [dite_eq_left h]
          exact h.choose_spec
        · rw [dite_eq_right h]
          rfl }
  have hsplit_quad : ∀ (u₀ : κ → ℝ) (w : σ → ℝ),
      symmQuadPoly e c_fix (symmMatrixOfUpper (fun q ↦ Sum.elim u₀ w (eSplit.symm q))) =
        addLinearTilt
          (symmQuadPoly e c_fix (symmMatrixOfUpper (fun q ↦ Sum.elim u₀ 0 (eSplit.symm q))))
          ((2 : ℝ) • w) := by
    intro u₀ w
    have hdecomp : (fun q : UpperTriIdx N ↦ Sum.elim u₀ w (eSplit.symm q)) =
        (fun q : UpperTriIdx N ↦ Sum.elim u₀ 0 (eSplit.symm q)) +
          ∑ i : σ, Function.update (0 : UpperTriIdx N → ℝ) (anchorPairIdx e k₀ i) (w i) := by
      funext q
      simp only [Pi.add_apply, Finset.sum_apply]
      obtain ⟨z, rfl⟩ := eSplit.surjective q
      rw [eSplit.symm_apply_apply]
      cases z with
      | inl q₀ =>
        change u₀ q₀ = u₀ q₀ + ∑ i : σ, Function.update (0 : UpperTriIdx N → ℝ)
            (anchorPairIdx e k₀ i) (w i) q₀.1
        have hsum0 : ∑ i : σ, Function.update (0 : UpperTriIdx N → ℝ)
            (anchorPairIdx e k₀ i) (w i) q₀.1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hne : q₀.1 ≠ anchorPairIdx e k₀ i := fun h ↦ q₀.2 ⟨i, h.symm⟩
            simp [Function.update_of_ne hne]
        rw [hsum0, add_zero]
      | inr i =>
        simp only [Sum.elim_inr, Pi.zero_apply, zero_add, eSplit]
        rw [Finset.sum_eq_single i
          (fun j _ hji ↦ by
            have hne : anchorPairIdx e k₀ i ≠ anchorPairIdx e k₀ j :=
              fun h ↦ hji (anchorPairIdx_injective e hk₀ h).symm
            simp [ancIdx, Function.update_of_ne hne])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [ancIdx]
    have hsum_symm : ∀ (s : Finset σ) (g : σ → UpperTriIdx N → ℝ),
        symmQuadPoly e c_fix (symmMatrixOfUpper (∑ i ∈ s, g i)) =
          ∑ i ∈ s, symmQuadPoly e c_fix (symmMatrixOfUpper (g i)) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, symmMatrixOfUpper_add, symmQuadPoly_add, ih, Finset.sum_insert ha]
    rw [hdecomp, symmMatrixOfUpper_add, symmQuadPoly_add, hsum_symm, addLinearTilt_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [Pi.smul_apply, smul_eq_mul] using symmQuadPoly_single_anchorPairIdx e hk₀ hc_fix i (w i)
  have hae_good : ∀ᵐ u : UpperTriIdx N → ℝ ∂volume, u ∈ Good := by
    refine ae_of_forall_ae_split eSplit (isSemialgebraic_measurableSet hGood_sa) fun u₀ ↦ ?_
    let f₀ : MvPolynomial σ ℝ :=
      symmQuadPoly e c_fix (symmMatrixOfUpper (fun q ↦ Sum.elim u₀ 0 (eSplit.symm q)))
    have huniq := ae_uniqueMin_addLinearTilt_of_isCompact hVne hVc
      (continuous_eval f₀).continuousOn
    have hssosc := ae_nondegenerate_ssosc_addLinearTilt p hreg f₀
    have hboth : ∀ᵐ b : σ → ℝ ∂volume,
        (∃! x : σ → ℝ, x ∈ TauCeti.affineZeroLocus p ∧
          ∀ y ∈ TauCeti.affineZeroLocus p,
            eval x (addLinearTilt f₀ b) ≤ eval y (addLinearTilt f₀ b)) ∧
        ∀ x ∈ TauCeti.affineZeroLocus p,
          (∀ y ∈ TauCeti.affineZeroLocus p,
            eval x (addLinearTilt f₀ b) ≤ eval y (addLinearTilt f₀ b)) →
          ∃ lam : Fin m → ℝ,
            (∀ i : σ, eval x (pderiv i (addLinearTilt f₀ b - ∑ j, C (lam j) * p j)) = 0) ∧
            ∀ v : σ → ℝ, v ≠ 0 → (∀ j : Fin m, ∑ i : σ, eval x (pderiv i (p j)) * v i = 0) →
              0 < dotProduct v
                (((hessianMatrix (addLinearTilt f₀ b - ∑ j, C (lam j) * p j)).map
                  (eval x)).mulVec v) := by
      filter_upwards [huniq, hssosc] with b hb1 hb2
      rw [← TauCeti.affineZeroLocus_eq_zeroLocus] at hb1 hb2
      exact ⟨by simpa only [eval_addLinearTilt] using hb1, hb2⟩
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (σ → ℝ)) (r := (2 : ℝ))
      (by norm_num)
    filter_upwards [hqmp.ae hboth] with w hw
    change (_ ∧ _)
    simpa only [hsplit_quad u₀ w] using hw
  obtain ⟨R, hR0, hR⟩ := exists_nonzero_poly_disjoint_of_isSemialgebraic_ae_notMem
    hGood_sa.compl (hae_good.mono fun _ hu hnot ↦ hnot hu)
  refine ⟨R, hR0, fun u hu ↦ ?_⟩
  have huG : u ∈ Good := by
    by_contra hnot
    exact hR u hu hnot
  simpa only [Good, mem_ofPred_eq, TauCeti.affineZeroLocus_eq_zeroLocus] using huG

end CompactSmoothGeneric

/-! ### Nontrivial `Fin 2` witness -/

section Witnesses

/-- **Compact smooth `Fin 2` witness**: on the unit circle `p 0 = X 0 ^ 2 + X 1 ^ 2 - 1` in
`Fin 2 → ℝ`, for every `d ≥ 1` there exists a nonzero polynomial `R` cutting out a Zariski-open
set of degree-`≤ d` objectives with a unique global minimizer satisfying KKT and SSOSC. -/
theorem exists_zariskiOpen_uniqueMin_and_ssosc_unitCircle_fin_two {d : ℕ} (hd : 1 ≤ d) :
    let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 1
    ∃ R : MvPolynomial (BoundedDegreeIndex (Fin 2) d) ℝ, R ≠ 0 ∧
      ∀ c : BoundedDegreeIndex (Fin 2) d → ℝ, eval c R ≠ 0 →
        (∃! u : Fin 2 → ℝ, u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) ∧
          ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
            eval u (polyOfCoeffs d c) ≤ eval x (polyOfCoeffs d c)) ∧
        ∀ u ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
          (∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
            eval u (polyOfCoeffs d c) ≤ eval x (polyOfCoeffs d c)) →
          ∃ lam : Fin 1 → ℝ,
            (∀ i : Fin 2, eval u (pderiv i (polyOfCoeffs d c - ∑ j, C (lam j) * p j)) = 0) ∧
            ∀ v : Fin 2 → ℝ, v ≠ 0 →
              (∀ j : Fin 1, ∑ i : Fin 2, eval u (pderiv i (p j)) * v i = 0) →
              0 < dotProduct v
                (((hessianMatrix (polyOfCoeffs d c - ∑ j, C (lam j) * p j)).map
                  (eval u)).mulVec v) := by
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 1
  have hmem_iff : ∀ x : Fin 2 → ℝ,
      x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)) ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
    intro x
    rw [← TauCeti.affineZeroLocus_eq_zeroLocus, TauCeti.mem_affineZeroLocus]
    simp [p, sub_eq_zero]
  have hVne : (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))).Nonempty :=
    ⟨![1, 0], (hmem_iff _).mpr (by norm_num)⟩
  have hVc : IsCompact (MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p))) := by
    refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset
      (MvPolynomial.isClosed_zeroLocus _) fun x hx ↦ ?_
    have hcirc := (hmem_iff x).mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · change ‖x 0‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x 1)]
    · change ‖x 1‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x 0)]
  have hreg : ∀ x ∈ MvPolynomial.zeroLocus ℝ (Ideal.span (Set.range p)),
      Function.Surjective (TauCeti.jacobiMatrixAt p x).mulVec := by
    intro x hx y
    have hcirc := (hmem_iff x).mp hx
    refine ⟨fun i ↦ (y 0 / 2) * x i, ?_⟩
    funext j
    rw [Subsingleton.elim j 0]
    have hp0 : pderiv (0 : Fin 2) (p 0) = 2 * X 0 := by
      simp [p, pderiv_X]
    have hp1 : pderiv (1 : Fin 2) (p 0) = 2 * X 1 := by
      simp [p, pderiv_X]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply,
      hp0, hp1, map_mul, map_ofNat, eval_X]
    calc 2 * x 0 * (y 0 / 2 * x 0) + 2 * x 1 * (y 0 / 2 * x 1)
        = y 0 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = y 0 := by rw [hcirc, mul_one]
  exact exists_zariskiOpen_uniqueMin_and_ssosc_of_compact_smooth p hVne hVc hreg hd

end Witnesses

end Optimization.SumOfSquares
