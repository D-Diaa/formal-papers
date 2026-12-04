module

public import PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.DupontScott

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Polynomial Approximation and Weak Galerkin Projection Bounds on Star-Ball-Convex Polygons

This module combines the Dupont–Scott averaged Taylor remainder bounds with Meyers–Serrin density
and star-ball polynomial trace inequalities to establish optimal-order $L^2(T^\circ)$,
$H^1(T^\circ)$, and boundary $L^2(\partial T)$ approximation bounds on star-ball-convex planar
polygonal elements `T : PolygonalElement N`:

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_poly_approx_of_starBallConvex`:
  polynomial approximation in `Module.polyFunSubmodule Vec2 m` for Sobolev functions
  `u ∈ TauCeti.Wkp volume T.openInterior 2 (m + 1)`.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_poly_approx_of_contDiff`:
  classical `C^{m+1}(\mathbb{R}^2)` version.
* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.frontierVecNormSq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_ortho_poly_approx_bound`:
  interior and boundary error bounds for $L^2(T^\circ)$-orthogonal scalar and vector polynomial
  projections `q₀ ∈ P_n(ℝ²)` and `q_r ∈ [P_r(ℝ²)]^2`.

## Main declarations

* `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_poly_approx_of_starBallConvex`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_poly_approx_of_contDiff`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.frontierVecNormSq`,
  `PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin.exists_ortho_poly_approx_bound`.
-/

public section

noncomputable section

open _root_.FiniteElement

namespace PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 3. Shared Measure-Theoretic Helpers on Polygonal Interiors -/

section MeasureHelpers

private lemma finiteMeasure_interiorSet {N : ℕ} (T : PolygonalElement N) :
    IsFiniteMeasure (volume.restrict T.interiorSet) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact T.isBounded_interiorSet.measure_lt_top⟩

private lemma memLp_two_of_continuous {N : ℕ} (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict T.interiorSet) := by
  have _ := finiteMeasure_interiorSet T
  obtain ⟨M, hM⟩ := T.isBounded_interiorSet.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem T.isOpen_interiorSet.measurableSet fun x hx ↦
      hM x (subset_closure hx))

private lemma memLp_two_vec_of_continuous {N : ℕ} (T : PolygonalElement N) {f : Vec2 → Vec2}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict T.interiorSet) := by
  have _ := finiteMeasure_interiorSet T
  obtain ⟨M, hM⟩ := T.isBounded_interiorSet.isCompact_closure.exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (ae_restrict_of_forall_mem T.isOpen_interiorSet.measurableSet fun x hx ↦
      hM x (subset_closure hx))

private lemma integrableOn_sq_of_continuous {N : ℕ} (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : Continuous f) :
    IntegrableOn (fun x ↦ f x ^ 2) T.interiorSet volume :=
  ((hf.pow 2).continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
    |>.mono_set subset_closure)

private lemma integrableOn_vec_sq_of_continuous {N : ℕ} (T : PolygonalElement N)
    {f : Vec2 → Vec2} (hf : Continuous f) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2) T.interiorSet volume :=
  (((hf.norm).pow 2).continuousOn.integrableOn_compact T.isBounded_interiorSet.isCompact_closure
    |>.mono_set subset_closure)

private lemma integrableOn_fderiv_norm_sq {N : ℕ} (T : PolygonalElement N) {f : Vec2 → ℝ}
    (hf : ContDiff ℝ 1 f) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) T.interiorSet volume :=
  (((hf.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact
    T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure)

private lemma integrableOn_iteratedFDeriv_norm_sq {N : ℕ} (T : PolygonalElement N) {k : ℕ}
    {f : Vec2 → ℝ} (hf : ContDiff ℝ k f) :
    IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ k f x‖ ^ 2) T.interiorSet volume :=
  (((hf.continuous_iteratedFDeriv le_rfl).norm.pow 2).continuousOn.integrableOn_compact
    T.isBounded_interiorSet.isCompact_closure |>.mono_set subset_closure)

private lemma contDiff_memLp_iteratedFDeriv {N : ℕ} (T : PolygonalElement N) {m : ℕ}
    {u : Vec2 → ℝ} (hu : ContDiff ℝ (m + 1) u) :
    ∀ j ≤ m + 1, MemLp (iteratedFDeriv ℝ j u) 2 (volume.restrict T.interiorSet) := by
  intro j hj
  have _ := finiteMeasure_interiorSet T
  have hc : Continuous (iteratedFDeriv ℝ j u) :=
    hu.continuous_iteratedFDeriv (by exact_mod_cast hj)
  obtain ⟨M, hM⟩ := T.isBounded_interiorSet.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M
    (ae_restrict_of_forall_mem T.isOpen_interiorSet.measurableSet fun x hx ↦
      hM x (subset_closure hx))

private def basisVec (i : Fin 2) : Vec2 := EuclideanSpace.single i 1

private lemma norm_basisVec_le_one (i : Fin 2) : ‖basisVec i‖ ≤ 1 := by
  simp [basisVec, PiLp.norm_single]

private lemma norm_iteratedFDeriv_dirDeriv_le {k : ℕ} {f : Vec2 → ℝ}
    (hf : ContDiff ℝ (k + 1) f) {v : Vec2} (hv : ‖v‖ ≤ 1)
    {j : ℕ} (hj : j ≤ k) (x : Vec2) :
    ‖iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ f w v) x‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  have hfi_eq : (fun w ↦ fderiv ℝ f w v) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ f) := rfl
  have happ_le : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
      simp only [ContinuousLinearMap.apply_apply, one_mul]
      exact (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg L) hv)
  rw [hfi_eq, (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
    (hf.contDiffAt.fderiv_right
      (le_rfl : ((k : ℕ) : WithTop ℕ∞) + 1 ≤ k + 1))
    (by exact_mod_cast hj)]
  calc ‖(ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (fderiv ℝ f) x)‖
    _ ≤ ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ :=
        mul_le_mul_of_nonneg_right happ_le (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
        rw [one_mul, norm_iteratedFDeriv_fderiv]

private lemma setIntegral_sq_add_le {N : ℕ} (T : PolygonalElement N) {f g : Vec2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in T.interiorSet, (f x + g x) ^ 2) ≤
      2 * (∫ x in T.interiorSet, f x ^ 2) + 2 * (∫ x in T.interiorSet, g x ^ 2) := by
  have h1 : IntegrableOn (fun x ↦ 2 * f x ^ 2) T.interiorSet volume :=
    (integrableOn_sq_of_continuous T hf).const_mul 2
  have h2 : IntegrableOn (fun x ↦ 2 * g x ^ 2) T.interiorSet volume :=
    (integrableOn_sq_of_continuous T hg).const_mul 2
  calc ∫ x in T.interiorSet, (f x + g x) ^ 2
    _ ≤ ∫ x in T.interiorSet, (2 * f x ^ 2 + 2 * g x ^ 2) :=
        setIntegral_mono_on (integrableOn_sq_of_continuous T (hf.add hg)) (h1.add h2)
          T.isOpen_interiorSet.measurableSet fun x _ ↦ by nlinarith [sq_nonneg (f x - g x)]
    _ = 2 * (∫ x in T.interiorSet, f x ^ 2) + 2 * (∫ x in T.interiorSet, g x ^ 2) := by
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

private lemma setIntegral_vec_sq_add_le {N : ℕ} (T : PolygonalElement N) {f g : Vec2 → Vec2}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in T.interiorSet, ‖f x + g x‖ ^ 2) ≤
      2 * (∫ x in T.interiorSet, ‖f x‖ ^ 2) + 2 * (∫ x in T.interiorSet, ‖g x‖ ^ 2) := by
  have h1 : IntegrableOn (fun x ↦ 2 * ‖f x‖ ^ 2) T.interiorSet volume :=
    (integrableOn_vec_sq_of_continuous T hf).const_mul 2
  have h2 : IntegrableOn (fun x ↦ 2 * ‖g x‖ ^ 2) T.interiorSet volume :=
    (integrableOn_vec_sq_of_continuous T hg).const_mul 2
  calc ∫ x in T.interiorSet, ‖f x + g x‖ ^ 2
    _ ≤ ∫ x in T.interiorSet, (2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2) :=
        setIntegral_mono_on (integrableOn_vec_sq_of_continuous T (hf.add hg)) (h1.add h2)
          T.isOpen_interiorSet.measurableSet fun x _ ↦ by
            have hsq : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
            nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
    _ = 2 * (∫ x in T.interiorSet, ‖f x‖ ^ 2) + 2 * (∫ x in T.interiorSet, ‖g x‖ ^ 2) := by
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

end MeasureHelpers

/-! ### 4. Ball-Averaged Taylor Polynomial and Dupont–Scott Error Estimates -/

private def coordBasisVec (a : Fin 2) : Vec2 := EuclideanSpace.single a 1

private lemma norm_coordBasisVec_le_one (a : Fin 2) : ‖coordBasisVec a‖ ≤ 1 := by
  simp [coordBasisVec, PiLp.norm_single]

private lemma vec2_eq_sum_coordBasisVec (w : Vec2) :
    w = ∑ a : Fin 2, w a • coordBasisVec a := by
  ext i
  fin_cases i <;> simp [coordBasisVec]

private lemma continuous_vec2_of_coords {ψ : Vec2 → Vec2}
    (h0 : Continuous fun x ↦ ψ x 0) (h1 : Continuous fun x ↦ ψ x 1) :
    Continuous ψ := by
  have heq : ψ = fun x ↦ (ψ x 0) • coordBasisVec 0 + (ψ x 1) • coordBasisVec 1 := by
    ext x i; fin_cases i <;> simp [coordBasisVec]
  rw [heq]
  exact (h0.smul continuous_const).add (h1.smul continuous_const)

private lemma continuous_gradVec_of_contDiff {f : Vec2 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradVec f) := by
  have h := hf.continuous_fderiv one_ne_zero
  exact continuous_vec2_of_coords
    ((ContinuousLinearMap.apply ℝ ℝ (coordBasisVec 0)).continuous.comp h)
    ((ContinuousLinearMap.apply ℝ ℝ (coordBasisVec 1)).continuous.comp h)

private lemma avgTaylorPoly_mem_of_memLp {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2}
    {hT ρ : ℝ} (hconv : IsStarBallConvex T x₀ hT ρ) (m : ℕ) {f : Vec2 → ℝ}
    (hmem : ∀ j ≤ m + 1, MemLp (iteratedFDeriv ℝ j f) 2 (volume.restrict T.interiorSet)) :
    avgTaylorPoly x₀ hT ρ m f ∈ Module.polyFunSubmodule Vec2 m := by
  have _ := finiteMeasure_interiorSet T
  refine avgTaylorPoly_mem_polyFunSubmodule m fun j hj ↦ ?_
  have h0 : IntegrableOn (iteratedFDeriv ℝ j f) T.interiorSet volume :=
    (hmem j (hj.trans (Nat.le_succ m))).integrable (by simp)
  exact h0.mono_set hconv.ball_subset

section MainApproximation

private lemma gradient_vec2_eq_gradVec (f : Vec2 → ℝ) (x : Vec2) :
    gradient f x = gradVec f x := by
  ext i
  have hi : (gradient f x) i = ⟪gradient f x, coordBasisVec i⟫_ℝ := by
    dsimp [coordBasisVec]
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hi, gradient, InnerProductSpace.toDual_symm_apply]
  fin_cases i <;> rfl

/-- **Dupont–Scott / Bramble–Hilbert polynomial approximation in `H^{m+1}(T°)`**:
for every `m : ℕ` and shape parameter `ρ > 0`, there exists `C ≥ 0` (depending only on `m` and
`ρ`) such that on every star-ball-convex polygonal element `T` (`IsStarBallConvex T x₀ hT ρ`) and
every Sobolev function `u : TauCeti.Wkp volume T.openInterior 2 (m + 1)`, there exists a polynomial
`p ∈ Module.polyFunSubmodule Vec2 m` satisfying:
1. `∫_{T°} (u(x) - p(x))^2 dx ≤ C * h_T^{2m+2} * ‖D^{m+1} u‖_{L^2(T°)}^2`
2. When `1 ≤ m`, `∫_{T°} ‖∇u(x) - ∇p(x)‖^2 dx ≤ C * h_T^{2m} * ‖D^{m+1} u‖_{L^2(T°)}^2`. -/
theorem exists_poly_approx_of_starBallConvex (m : ℕ) {ρ : ℝ} (hρ_pos : 0 < ρ) :
    ∃ C ≥ 0, ∀ {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2} {hT : ℝ},
      IsStarBallConvex T x₀ hT ρ →
      ∀ u : TauCeti.Wkp volume T.openInterior 2 (m + 1),
        ∃ p ∈ Module.polyFunSubmodule Vec2 m,
          (∫ x in T.interiorSet, (TauCeti.Wkp.value (m + 1) u x - p x) ^ 2) ≤
            C * hT ^ (2 * m + 2) * ‖TauCeti.Wkp.iteratedGradient m u‖ ^ 2 ∧
          (1 ≤ m →
            (∫ x in T.interiorSet,
              ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m u) x - gradVec p x‖ ^ 2) ≤
              C * hT ^ (2 * m) * ‖TauCeti.Wkp.iteratedGradient m u‖ ^ 2) := by
  have _ := hρ_pos
  let C : ℝ := max (dupontScottConst m ρ) (2 * dupontScottConst (m - 1) ρ)
  have hC_nonneg : 0 ≤ C := le_max_of_le_left (dupontScottConst_nonneg m ρ)
  refine ⟨C, hC_nonneg, fun {N} {T} {x₀} {hT} hconv u ↦ ?_⟩
  have _ := finiteMeasure_interiorSet T
  obtain ⟨v, f, hf_cd, hae_v, hv_tendsto⟩ :=
    TauCeti.Wkp.exists_contDiffOn_approximation (mu := volume) (Omega := T.openInterior)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (m + 1) u
  let p : ℕ → Vec2 → ℝ := fun j ↦ avgTaylorPoly x₀ hT ρ m (f j)
  have hf_cd_m1 : ∀ j, ContDiffOn ℝ (m + 1) (f j) T.interiorSet := fun j ↦
    (hf_cd j).of_le (by simp)
  have hf_mem : ∀ j, ∀ i ≤ m + 1,
      MemLp (iteratedFDeriv ℝ i (f j)) 2 (volume.restrict T.interiorSet) := fun j i hi ↦
    TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn (m + 1) (v j) (hf_cd_m1 j) (hae_v j) i hi
  have hp_mem : ∀ j, p j ∈ Module.polyFunSubmodule Vec2 m := fun j ↦
    avgTaylorPoly_mem_of_memLp hconv m (hf_mem j)
  let P := Module.polyFunSubmodule Vec2 m
  let q_seq : ℕ → P := fun j ↦ ⟨p j, hp_mem j⟩
  have hP_memLp : ∀ q : P, MemLp q.1 2 (volume.restrict (T.openInterior : Set Vec2)) := fun q ↦
    memLp_two_of_continuous T
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q.2).1.continuous
  have hcongr_sc : ∀ (U : Lp ℝ 2 (volume.restrict (T.openInterior : Set Vec2))) (q : P),
      ‖U - (hP_memLp q).toLp q.1‖ ^ 2 = ∫ x in T.interiorSet, (U x - q.1 x) ^ 2 := by
    intro U q
    let d := U - (hP_memLp q).toLp q.1
    rw [Lp.norm_def, (Lp.memLp d).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub U ((hP_memLp q).toLp q.1), (hP_memLp q).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hv_bound0 : ∀ j,
      (∫ x in T.interiorSet, (TauCeti.Wkp.value (m + 1) (v j) x - p j x) ^ 2) ≤
        C * hT ^ (2 * m + 2) * ‖TauCeti.Wkp.iteratedGradient m (v j)‖ ^ 2 := by
    intro j
    have hint_eq : (∫ x in T.interiorSet, (TauCeti.Wkp.value (m + 1) (v j) x - p j x) ^ 2) =
        ∫ x in T.interiorSet, (f j x - p j x) ^ 2 := by
      refine setIntegral_congr_ae T.isOpen_interiorSet.measurableSet ?_
      filter_upwards [(ae_restrict_iff' T.isOpen_interiorSet.measurableSet).mp (hae_v j)]
        with x hx hfx
      rw [hx hfx]
    have hsem_eq : sobolevSeminormSqOfContDiff T m (f j) =
        ‖TauCeti.Wkp.iteratedGradient m (v j)‖ ^ 2 := by
      rw [← sobolevTopSeminormSq_eq_sobolevSeminormSqOfContDiff T m (v j) (hf_cd_m1 j) (hae_v j),
        sobolevTopSeminormSq_eq_norm_sq]
    rw [hint_eq, ← hsem_eq]
    calc ∫ x in T.interiorSet, (f j x - p j x) ^ 2
      _ ≤ dupontScottConst m ρ * hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m (f j) :=
          integral_sub_avgTaylorPoly_sq_le hconv m (hf_cd_m1 j) (hf_mem j)
      _ ≤ C * hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m (f j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hconv.hT_pos.le _))
            (sobolevSeminormSqOfContDiff_nonneg _ _ _)
  have hv_bound1 : 1 ≤ m → ∀ j,
      (∫ x in T.interiorSet,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v j)) x - gradVec (p j) x‖ ^ 2) ≤
        C * hT ^ (2 * m) * ‖TauCeti.Wkp.iteratedGradient m (v j)‖ ^ 2 := by
    intro hm j
    have hae_grad :
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v j)) : Vec2 → Vec2) =ᵐ[
          volume.restrict T.interiorSet] gradVec (f j) := by
      let w : TauCeti.Wkp volume T.openInterior 2 1 := TauCeti.Wkp.firstOrder m (v j)
      have h1_ae : (TauCeti.Wkp.value 1 w : Vec2 → ℝ) =ᵐ[
          volume.restrict T.interiorSet] f j := by
        have hv1 : TauCeti.Wkp.value 1 w =
            TauCeti.W1p.value (TauCeti.Wkp.firstOrder m (v j)) :=
          TauCeti.Wkp.value_one w
        rw [hv1, TauCeti.Wkp.value_firstOrder]; exact hae_v j
      have hg := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn (mu := volume)
        (Omega := T.openInterior) 0 w
        ((hf_cd_m1 j).of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))) h1_ae
      have hg0 : TauCeti.Wkp.iteratedGradient 0 w =
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v j)) :=
        TauCeti.Wkp.iteratedGradient_zero w
      rw [hg0] at hg
      filter_upwards [hg] with x hx
      rw [hx, TauCeti.iteratedGradientChain_zero, gradient_vec2_eq_gradVec]
    have hint_eq : (∫ x in T.interiorSet,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v j)) x - gradVec (p j) x‖ ^ 2) =
        ∫ x in T.interiorSet, ‖gradVec (f j) x - gradVec (p j) x‖ ^ 2 := by
      refine setIntegral_congr_ae T.isOpen_interiorSet.measurableSet ?_
      filter_upwards [(ae_restrict_iff' T.isOpen_interiorSet.measurableSet).mp hae_grad]
        with x hx hgx
      rw [hx hgx]
    have hsem_eq : sobolevSeminormSqOfContDiff T m (f j) =
        ‖TauCeti.Wkp.iteratedGradient m (v j)‖ ^ 2 := by
      rw [← sobolevTopSeminormSq_eq_sobolevSeminormSqOfContDiff T m (v j) (hf_cd_m1 j) (hae_v j),
        sobolevTopSeminormSq_eq_norm_sq]
    rw [hint_eq, ← hsem_eq]
    calc ∫ x in T.interiorSet, ‖gradVec (f j) x - gradVec (p j) x‖ ^ 2
      _ ≤ 2 * dupontScottConst (m - 1) ρ * hT ^ (2 * m) * sobolevSeminormSqOfContDiff T m (f j) :=
          integral_gradVec_sub_avgTaylorPoly_sq_le hconv hm (hf_cd_m1 j) (hf_mem j)
      _ ≤ C * hT ^ (2 * m) * sobolevSeminormSqOfContDiff T m (f j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hconv.hT_pos.le _))
            (sobolevSeminormSqOfContDiff_nonneg _ _ _)
  let ι : P →ₗ[ℝ] Lp ℝ 2 (volume.restrict (T.openInterior : Set Vec2)) :=
    { toFun := fun q ↦ (hP_memLp q).toLp q.1
      map_add' := fun q₁ q₂ ↦ Lp.ext (by
        filter_upwards [(hP_memLp (q₁ + q₂)).coeFn_toLp, Lp.coeFn_add ((hP_memLp q₁).toLp q₁.1)
          ((hP_memLp q₂).toLp q₂.1), (hP_memLp q₁).coeFn_toLp, (hP_memLp q₂).coeFn_toLp]
          with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; rfl)
      map_smul' := fun c q ↦ Lp.ext (by
        filter_upwards [(hP_memLp (c • q)).coeFn_toLp, Lp.coeFn_smul c ((hP_memLp q).toLp q.1),
          (hP_memLp q).coeFn_toLp] with x h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3]; rfl) }
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hq
    apply Subtype.ext
    have hae : ∀ᵐ x ∂volume.restrict T.interiorSet, q₁.1 x = q₂.1 x := by
      have hq' := Lp.ext_iff.mp hq
      filter_upwards [(hP_memLp q₁).coeFn_toLp, (hP_memLp q₂).coeFn_toLp, hq'] with x h1 h2 h3
      exact h1.symm.trans (h3.trans h2)
    have hcont_eq : EqOn q₁.1 q₂.1 T.interiorSet := by
      intro x hx
      by_contra hne
      have hc1 : Continuous q₁.1 :=
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q₁.2).1.continuous
      have hc2 : Continuous q₂.1 :=
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q₂.2).1.continuous
      have hopen : IsOpen ({z : Vec2 | q₁.1 z ≠ q₂.1 z} ∩ T.interiorSet) :=
        (isOpen_ne_fun hc1 hc2).inter T.isOpen_interiorSet
      have hpos : 0 < volume ({z : Vec2 | q₁.1 z ≠ q₂.1 z} ∩ T.interiorSet) :=
        hopen.measure_pos volume ⟨x, hne, hx⟩
      have hzero : volume ({z : Vec2 | q₁.1 z ≠ q₂.1 z} ∩ T.interiorSet) = 0 := by
        rw [ae_iff, Measure.restrict_apply' T.isOpen_interiorSet.measurableSet] at hae
        exact hae
      exact hpos.ne' hzero
    have hball_nonempty : (interior (Metric.ball x₀ (ρ * hT))).Nonempty :=
      ⟨x₀, by
        rw [Metric.isOpen_ball.interior_eq]
        exact Metric.mem_ball_self (mul_pos hconv.ρ_pos hconv.hT_pos)⟩
    exact sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_eqOn_zero hball_nonempty (q₁ - q₂).2
      fun x hx ↦ sub_eq_zero.mpr (hcont_eq (hconv.ball_subset hx)))
  let V := LinearMap.range ι
  have _ : FiniteDimensional ℝ V := Module.Finite.range ι
  have _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have hval_tendsto : Tendsto (fun j ↦ TauCeti.Wkp.value (m + 1) (v j)) atTop
      (𝓝 (TauCeti.Wkp.value (m + 1) u)) := by
    have ht := ((TauCeti.Wkp.valueL (mu := volume) (Omega := T.openInterior) (p := 2)
      (m + 1)).continuous.tendsto u).comp hv_tendsto
    have hfun : (TauCeti.Wkp.valueL (mu := volume) (Omega := T.openInterior) (p := 2)
        (m + 1)).toFun ∘ v = fun j ↦ TauCeti.Wkp.value (m + 1) (v j) :=
      funext fun j ↦ TauCeti.Wkp.valueL_apply (m + 1) (v j)
    have hval : (TauCeti.Wkp.valueL (mu := volume) (Omega := T.openInterior) (p := 2)
        (m + 1)) u = TauCeti.Wkp.value (m + 1) u :=
      TauCeti.Wkp.valueL_apply (m + 1) u
    rw [← hfun, ← hval]
    exact ht
  have hgradm_tendsto : Tendsto (fun j ↦ TauCeti.Wkp.iteratedGradient m (v j)) atTop
      (𝓝 (TauCeti.Wkp.iteratedGradient m u)) := by
    have ht := ((TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := T.openInterior) (p := 2)
      m).continuous.tendsto u).comp hv_tendsto
    have hfun : (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := T.openInterior) (p := 2)
        m).toFun ∘ v = fun j ↦ TauCeti.Wkp.iteratedGradient m (v j) :=
      funext fun j ↦ TauCeti.Wkp.iteratedGradientL_apply m (v j)
    have hval : (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := T.openInterior) (p := 2)
        m) u = TauCeti.Wkp.iteratedGradient m u :=
      TauCeti.Wkp.iteratedGradientL_apply m u
    rw [← hfun, ← hval]
    exact ht
  obtain ⟨R₁, hR₁⟩ := hval_tendsto.norm.isBoundedUnder_le
  obtain ⟨R₂, hR₂⟩ := hgradm_tendsto.norm.isBoundedUnder_le
  let R_bound : ℝ := |R₁| + Real.sqrt (C * hT ^ (2 * m + 2) * (|R₂| ^ 2 + 1)) + 1
  have hbdd_V : ∀ᶠ j in atTop,
      (⟨ι (q_seq j), LinearMap.mem_range_self ι (q_seq j)⟩ : V) ∈
        Metric.closedBall (0 : V) R_bound := by
    filter_upwards [hR₁, hR₂] with j hj1 hj2
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖ι (q_seq j)‖ ≤ R_bound
    have hdiff_norm_sq : ‖TauCeti.Wkp.value (m + 1) (v j) - ι (q_seq j)‖ ^ 2 ≤
        C * hT ^ (2 * m + 2) * (|R₂| ^ 2 + 1) := by
      change ‖TauCeti.Wkp.value (m + 1) (v j) - (hP_memLp (q_seq j)).toLp (q_seq j).1‖ ^ 2 ≤ _
      rw [hcongr_sc]
      refine (hv_bound0 j).trans ?_
      have hgm : ‖TauCeti.Wkp.iteratedGradient m (v j)‖ ^ 2 ≤ |R₂| ^ 2 + 1 := by
        have hle : ‖TauCeti.Wkp.iteratedGradient m (v j)‖ ≤ |R₂| := hj2.trans (le_abs_self R₂)
        nlinarith [norm_nonneg (TauCeti.Wkp.iteratedGradient m (v j)), abs_nonneg R₂]
      exact mul_le_mul_of_nonneg_left hgm (mul_nonneg hC_nonneg (pow_nonneg hconv.hT_pos.le _))
    have hdiff_norm := Real.le_sqrt_of_sq_le hdiff_norm_sq
    calc ‖ι (q_seq j)‖
      _ = ‖TauCeti.Wkp.value (m + 1) (v j) - (TauCeti.Wkp.value (m + 1) (v j) - ι (q_seq j))‖ := by
          congr 1; abel
      _ ≤ ‖TauCeti.Wkp.value (m + 1) (v j)‖ +
            ‖TauCeti.Wkp.value (m + 1) (v j) - ι (q_seq j)‖ := norm_sub_le _ _
      _ ≤ |R₁| + Real.sqrt (C * hT ^ (2 * m + 2) * (|R₂| ^ 2 + 1)) :=
          add_le_add (hj1.trans (le_abs_self R₁)) hdiff_norm
      _ ≤ R_bound := by dsimp [R_bound]; linarith
  obtain ⟨y₀, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (0 : V) R_bound).tendsto_subseq' hbdd_V.frequently
  obtain ⟨q₀, hq₀⟩ := y₀.2
  have hι_q_tendsto : Tendsto (fun n ↦ ι (q_seq (φ n))) atTop (𝓝 (ι q₀)) := by
    have hcoe : Tendsto (fun n ↦ (⟨ι (q_seq (φ n)), LinearMap.mem_range_self ι _⟩ : V).1)
        atTop (𝓝 y₀.1) := (continuous_subtype_val.tendsto y₀).comp hφ_tendsto
    simpa only [hq₀] using hcoe
  let ePV : P ≃ₗ[ℝ] V := LinearEquiv.ofInjective ι hι_inj
  have hq_tendsto : Tendsto (fun n ↦ q_seq (φ n)) atTop (𝓝 q₀) := by
    have heq : (fun n ↦ q_seq (φ n)) =
        fun n ↦ ePV.symm ⟨ι (q_seq (φ n)), LinearMap.mem_range_self ι _⟩ := by
      ext n x
      exact congrFun (congrArg Subtype.val (ePV.symm_apply_apply (q_seq (φ n))).symm) x
    rw [heq]
    have hq₀' : q₀ = ePV.symm y₀ := (ePV.eq_symm_apply).mpr (Subtype.ext hq₀)
    rw [hq₀']
    exact (ePV.symm.toLinearMap.continuous_of_finiteDimensional.tendsto y₀).comp hφ_tendsto
  refine ⟨q₀.1, q₀.2, ?_, ?_⟩
  · have hlim_lhs : Tendsto
        (fun n ↦ ‖TauCeti.Wkp.value (m + 1) (v (φ n)) - ι (q_seq (φ n))‖ ^ 2)
        atTop (𝓝 (‖TauCeti.Wkp.value (m + 1) u - ι q₀‖ ^ 2)) :=
      (((hval_tendsto.comp hφ_mono.tendsto_atTop).sub hι_q_tendsto).norm).pow 2
    have hlim_rhs : Tendsto (fun n ↦
        C * hT ^ (2 * m + 2) * ‖TauCeti.Wkp.iteratedGradient m (v (φ n))‖ ^ 2)
        atTop (𝓝 (C * hT ^ (2 * m + 2) * ‖TauCeti.Wkp.iteratedGradient m u‖ ^ 2)) :=
      (((hgradm_tendsto.comp hφ_mono.tendsto_atTop).norm).pow 2).const_mul _
    rw [← hcongr_sc]
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
    change ‖TauCeti.Wkp.value (m + 1) (v (φ n)) -
      (hP_memLp (q_seq (φ n))).toLp (q_seq (φ n)).1‖ ^ 2 ≤ _
    rw [hcongr_sc]; exact hv_bound0 (φ n)
  · intro hm
    have hP_grad_memLp : ∀ q : P,
        MemLp (gradVec q.1) 2 (volume.restrict (T.openInterior : Set Vec2)) := fun q ↦
      memLp_two_vec_of_continuous T (continuous_gradVec_of_contDiff
        ((analyticOnNhd_of_mem_polyFunSubmodule q.2).contDiff.of_le le_top))
    have hcongr_vec : ∀ (U : Lp Vec2 2 (volume.restrict (T.openInterior : Set Vec2))) (q : P),
        ‖U - (hP_grad_memLp q).toLp (gradVec q.1)‖ ^ 2 =
          ∫ x in T.interiorSet, ‖U x - gradVec q.1 x‖ ^ 2 := by
      intro U q
      let d := U - (hP_grad_memLp q).toLp (gradVec q.1)
      rw [Lp.norm_def, (Lp.memLp d).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      norm_num
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub U ((hP_grad_memLp q).toLp (gradVec q.1)),
        (hP_grad_memLp q).coeFn_toLp] with x h1 h2
      change ‖(d : Vec2 → Vec2) x‖ ^ 2 = ‖U x - gradVec q.1 x‖ ^ 2
      rw [h1, Pi.sub_apply, h2]
    let ιG : P →ₗ[ℝ] Lp Vec2 2 (volume.restrict (T.openInterior : Set Vec2)) :=
      { toFun := fun q ↦ (hP_grad_memLp q).toLp (gradVec q.1)
        map_add' := fun q₁ q₂ ↦ Lp.ext (by
          filter_upwards [(hP_grad_memLp (q₁ + q₂)).coeFn_toLp,
            Lp.coeFn_add ((hP_grad_memLp q₁).toLp (gradVec q₁.1))
              ((hP_grad_memLp q₂).toLp (gradVec q₂.1)),
            (hP_grad_memLp q₁).coeFn_toLp, (hP_grad_memLp q₂).coeFn_toLp] with x h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, h3, h4]
          ext i
          have hq1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q₁.2).1 x
          have hq2 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q₂.2).1 x
          fin_cases i <;> simp [gradVec_def, fderiv_add hq1 hq2])
        map_smul' := fun c q ↦ Lp.ext (by
          filter_upwards [(hP_grad_memLp (c • q)).coeFn_toLp,
            Lp.coeFn_smul c ((hP_grad_memLp q).toLp (gradVec q.1)),
            (hP_grad_memLp q).coeFn_toLp] with x h1 h2 h3
          simp only [RingHom.id_apply]
          rw [h1, h2, Pi.smul_apply, h3]
          ext i
          have hq1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule q.2).1 x
          fin_cases i <;> simp [gradVec_def, fderiv_const_smul hq1]) }
    have hιG_tendsto : Tendsto (fun n ↦ ιG (q_seq (φ n))) atTop (𝓝 (ιG q₀)) :=
      (ιG.continuous_of_finiteDimensional.tendsto q₀).comp hq_tendsto
    have hgrad0_tendsto : Tendsto
        (fun j ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v j))) atTop
        (𝓝 (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m u))) := by
      have hc1 :=
        (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := T.openInterior) (p := 2) m).continuous
      have hc0 :=
        (TauCeti.W1p.gradientL (mu := volume) (Omega := T.openInterior) (p := 2)).continuous
      have ht := ((hc0.comp hc1).tendsto u).comp hv_tendsto
      have hfun : (fun x ↦ (TauCeti.W1p.gradientL (mu := volume) (Omega := T.openInterior)
          (p := 2)) ((TauCeti.Wkp.firstOrderL (mu := volume) (Omega := T.openInterior)
          (p := 2) m) x)) ∘ v =
          fun j ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v j)) :=
        funext fun j ↦
          (TauCeti.W1p.gradientL_apply ((TauCeti.Wkp.firstOrderL (mu := volume)
            (Omega := T.openInterior) (p := 2) m) (v j))).trans
            (congrArg TauCeti.W1p.gradient (TauCeti.Wkp.firstOrderL_apply m (v j)))
      have hval : (TauCeti.W1p.gradientL (mu := volume) (Omega := T.openInterior)
          (p := 2)) ((TauCeti.Wkp.firstOrderL (mu := volume) (Omega := T.openInterior)
          (p := 2) m) u) =
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m u) :=
        (TauCeti.W1p.gradientL_apply ((TauCeti.Wkp.firstOrderL (mu := volume)
          (Omega := T.openInterior) (p := 2) m) u)).trans
          (congrArg TauCeti.W1p.gradient (TauCeti.Wkp.firstOrderL_apply m u))
      rw [← hfun, ← hval]
      exact ht
    have hlim_lhs : Tendsto (fun n ↦
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v (φ n))) - ιG (q_seq (φ n))‖ ^ 2)
        atTop (𝓝 (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m u) - ιG q₀‖ ^ 2)) :=
      (((hgrad0_tendsto.comp hφ_mono.tendsto_atTop).sub hιG_tendsto).norm).pow 2
    have hlim_rhs : Tendsto (fun n ↦
        C * hT ^ (2 * m) * ‖TauCeti.Wkp.iteratedGradient m (v (φ n))‖ ^ 2)
        atTop (𝓝 (C * hT ^ (2 * m) * ‖TauCeti.Wkp.iteratedGradient m u‖ ^ 2)) :=
      (((hgradm_tendsto.comp hφ_mono.tendsto_atTop).norm).pow 2).const_mul _
    rw [← hcongr_vec]
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ ?_)
    change ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m (v (φ n))) -
      (hP_grad_memLp (q_seq (φ n))).toLp (gradVec (q_seq (φ n)).1)‖ ^ 2 ≤ _
    rw [hcongr_vec]; exact hv_bound1 hm (φ n)

/-- **Dupont–Scott / Bramble–Hilbert polynomial approximation for smooth functions**:
for every `m : ℕ` and `ρ > 0`, there exists `C ≥ 0` (depending only on `m` and `ρ`) such that on
every star-ball-convex polygonal element `T` (`IsStarBallConvex T x₀ hT ρ`) and every
`u : Vec2 → ℝ` with `ContDiff ℝ (m + 1) u`, there exists `p ∈ Module.polyFunSubmodule Vec2 m`
satisfying:
1. `∫_{T°} (u(x) - p(x))^2 dx ≤ C * h_T^{2m+2} * ∫_{T°} ‖D^{m+1} u(x)‖^2 dx`
2. When `1 ≤ m`, `∫_{T°} ‖∇u(x) - ∇p(x)‖^2 dx ≤ C * h_T^{2m} * ∫_{T°} ‖D^{m+1} u(x)‖^2 dx`. -/
theorem exists_poly_approx_of_contDiff (m : ℕ) {ρ : ℝ} (hρ_pos : 0 < ρ) :
    ∃ C ≥ 0, ∀ {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2} {hT : ℝ},
      IsStarBallConvex T x₀ hT ρ →
      ∀ {u : Vec2 → ℝ}, ContDiff ℝ (m + 1) u →
        ∃ p ∈ Module.polyFunSubmodule Vec2 m,
          (∫ x in T.interiorSet, (u x - p x) ^ 2) ≤
            C * hT ^ (2 * m + 2) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2) ∧
          (1 ≤ m →
            (∫ x in T.interiorSet, ‖gradVec u x - gradVec p x‖ ^ 2) ≤
              C * hT ^ (2 * m) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2)) := by
  have _ := hρ_pos
  let C : ℝ := max (dupontScottConst m ρ) (2 * dupontScottConst (m - 1) ρ)
  have hC_nonneg : 0 ≤ C := le_max_of_le_left (dupontScottConst_nonneg m ρ)
  refine ⟨C, hC_nonneg, fun {N} {T} {x₀} {hT} hconv {u} hu ↦ ?_⟩
  have hu_mem := contDiff_memLp_iteratedFDeriv T hu
  refine ⟨avgTaylorPoly x₀ hT ρ m u, avgTaylorPoly_mem_of_memLp hconv m hu_mem, ?_, fun hm ↦ ?_⟩
  · calc ∫ x in T.interiorSet, (u x - avgTaylorPoly x₀ hT ρ m u x) ^ 2
      _ ≤ dupontScottConst m ρ * hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m u :=
          integral_sub_avgTaylorPoly_sq_le hconv m hu.contDiffOn hu_mem
      _ ≤ C * hT ^ (2 * m + 2) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2) := by
          rw [sobolevSeminormSqOfContDiff_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hconv.hT_pos.le _))
            (sobolevSeminormSqOfContDiff_nonneg _ _ _)
  · calc ∫ x in T.interiorSet, ‖gradVec u x - gradVec (avgTaylorPoly x₀ hT ρ m u) x‖ ^ 2
      _ ≤ 2 * dupontScottConst (m - 1) ρ * hT ^ (2 * m) * sobolevSeminormSqOfContDiff T m u :=
          integral_gradVec_sub_avgTaylorPoly_sq_le hconv hm hu.contDiffOn hu_mem
      _ ≤ C * hT ^ (2 * m) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2) := by
          rw [sobolevSeminormSqOfContDiff_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hconv.hT_pos.le _))
            (sobolevSeminormSqOfContDiff_nonneg _ _ _)

end MainApproximation

/-! ### 6. Error Estimates for $L^2$-Orthogonal Polynomial Projections -/

section OrthoProjectionBounds

/-- Squared boundary $L^2(\partial T)$ norm
`‖φ‖_{\partial T}^2 = ‖φ_0‖_{\partial T}^2 + ‖φ_1‖_{\partial T}^2`
of a planar vector field `φ : Vec2 → Vec2`. -/
@[expose] def frontierVecNormSq {N : ℕ} (poly : Polygon Vec2 N) (φ : Vec2 → Vec2) : ℝ :=
  frontierNormSq poly (fun x ↦ φ x 0) + frontierNormSq poly (fun x ↦ φ x 1)

theorem frontierVecNormSq_def {N : ℕ} (poly : Polygon Vec2 N) (φ : Vec2 → Vec2) :
    frontierVecNormSq poly φ =
      frontierNormSq poly (fun x ↦ φ x 0) + frontierNormSq poly (fun x ↦ φ x 1) := rfl

private lemma differentiable_mvPolynomial_eval (P : MvPolynomial (Fin 2) ℝ) :
    Differentiable ℝ (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
      have heval : (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] (MvPolynomial.monomial s a)) =
          fun z : Vec2 ↦ a * (z 0 ^ s 0 * z 1 ^ s 1) := by
        ext z; rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          Fin.prod_univ_two]; rfl
      rw [heval]
      have h0 : Differentiable ℝ (fun z : Vec2 ↦ z 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
      have h1 : Differentiable ℝ (fun z : Vec2 ↦ z 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
      exact ((h0.pow (s 0)).mul (h1.pow (s 1))).const_mul a
  | add p q ihp ihq =>
      have hsum : (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] (p + q)) =
          (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] p) +
          (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] q) := by ext z; simp
      rw [hsum]; exact ihp.add ihq

private lemma fderiv_mvPolynomial_eval_coord (P : MvPolynomial (Fin 2) ℝ) (x : Vec2) (i : Fin 2) :
    fderiv ℝ (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] P) x (coordBasisVec i) =
      MvPolynomial.eval ![x 0, x 1] (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
      have heval : ∀ z : Vec2,
          MvPolynomial.eval ![z 0, z 1] (MvPolynomial.monomial s a) =
            a * (z 0 ^ s 0 * z 1 ^ s 1) := fun z ↦ by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          Fin.prod_univ_two]; rfl
      simp_rw [heval]
      have h0 : HasFDerivAt (fun z : Vec2 ↦ z 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have h1 : HasFDerivAt (fun z : Vec2 ↦ z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have hfull := ((h0.pow (s 0)).mul (h1.pow (s 1))).const_mul a
      have hfderiv : fderiv ℝ (fun z : Vec2 ↦ a * (z 0 ^ s 0 * z 1 ^ s 1)) x =
          a • (x 0 ^ s 0 • (s 1 • x 1 ^ (s 1 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
            x 1 ^ s 1 • (s 0 • x 0 ^ (s 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
        hfull.fderiv
      rw [hfderiv]
      simp only [smul_apply, add_apply, smul_eq_mul]
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
      fin_cases i <;>
        · simp only [Fin.isValue, nsmul_eq_mul, EuclideanSpace.proj, coordBasisVec,
            Fin.zero_eta, Fin.mk_one, PiLp.proj_apply, ne_eq, one_ne_zero, zero_ne_one,
            not_false_eq_true, PiLp.single_eq_of_ne, PiLp.single_eq_same,
            Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.coe_tsub, Pi.sub_apply,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne, tsub_zero]
          ring
  | add p q ihp ihq =>
      have hp := differentiable_mvPolynomial_eval p x
      have hq := differentiable_mvPolynomial_eval q x
      have hsum : (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] (p + q)) =
          (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] p) +
          (fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] q) := by ext z; simp
      rw [hsum, fderiv_add hp hq, add_apply, ihp, ihq, map_add, map_add]

private lemma gradVec_mem_vecPolySubmodule {m : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 m) :
    gradVec p ∈ vecPolySubmodule m := by
  obtain ⟨P, hP, hpP⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  rw [mem_vecPolySubmodule_iff]
  have hcomp : ∀ i : Fin 2, (fun x : Vec2 ↦ gradVec p x i) ∈ Module.polyFunSubmodule Vec2 m := by
    intro i
    refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.pderiv i P, ?_, fun x ↦ ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_pderiv_le i P).trans ((Nat.sub_le _ _).trans hP)
    · have hp_eq : p = fun z : Vec2 ↦ MvPolynomial.eval ![z 0, z 1] P := by
        ext z; rw [hpP z]
        exact congrArg (MvPolynomial.eval · P) (funext fun j ↦ by fin_cases j <;> rfl)
      have hpair : ![x 0, x 1] = x.ofLp := by ext j; fin_cases j <;> rfl
      rw [gradVec_def, hp_eq, ← hpair]
      have hcoord := fderiv_mvPolynomial_eval_coord P x i
      fin_cases i <;> simpa [coordBasisVec] using hcoord
  exact ⟨hcomp 0, hcomp 1⟩

private lemma ortho_scalar_l2_sq_le {N : ℕ} {T : PolygonalElement N} {n : ℕ}
    {u q₀ p : Vec2 → ℝ}
    (hu_cont : Continuous u)
    (hq₀_mem : q₀ ∈ Module.polyFunSubmodule Vec2 n)
    (hp_mem : p ∈ Module.polyFunSubmodule Vec2 n)
    (hortho : ∀ φ ∈ Module.polyFunSubmodule Vec2 n,
      (∫ x in T.interiorSet, (u x - q₀ x) * φ x) = 0) :
    (∫ x in T.interiorSet, (u x - q₀ x) ^ 2) ≤
      ∫ x in T.interiorSet, (u x - p x) ^ 2 := by
  have hp_cont : ∀ r ∈ Module.polyFunSubmodule Vec2 n, Continuous r := fun r hr ↦
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hr).1.continuous
  have huq_int : IntegrableOn (fun x ↦ (u x - q₀ x) ^ 2) T.interiorSet volume :=
    integrableOn_sq_of_continuous T (hu_cont.sub (hp_cont q₀ hq₀_mem))
  have hup_int : IntegrableOn (fun x ↦ (u x - p x) ^ 2) T.interiorSet volume :=
    integrableOn_sq_of_continuous T (hu_cont.sub (hp_cont p hp_mem))
  have hqp_int : IntegrableOn (fun x ↦ (q₀ x - p x) ^ 2) T.interiorSet volume :=
    integrableOn_sq_of_continuous T ((hp_cont q₀ hq₀_mem).sub (hp_cont p hp_mem))
  have hcross_eq : (fun x ↦ 2 * ((u x - q₀ x) * (q₀ x - p x))) =
      fun x ↦ (u x - p x) ^ 2 - (u x - q₀ x) ^ 2 - (q₀ x - p x) ^ 2 := by ext x; ring
  have hcross_int : IntegrableOn (fun x ↦ 2 * ((u x - q₀ x) * (q₀ x - p x)))
      T.interiorSet volume := by
    rw [hcross_eq]; exact (hup_int.sub huq_int).sub hqp_int
  have hsplit : (∫ x in T.interiorSet, (u x - p x) ^ 2) =
      (∫ x in T.interiorSet, (u x - q₀ x) ^ 2) +
        (∫ x in T.interiorSet, (q₀ x - p x) ^ 2) +
        (∫ x in T.interiorSet, 2 * ((u x - q₀ x) * (q₀ x - p x))) := by
    have hfun : ∀ x, (u x - p x) ^ 2 =
        ((u x - q₀ x) ^ 2 + (q₀ x - p x) ^ 2) + 2 * ((u x - q₀ x) * (q₀ x - p x)) :=
      fun x ↦ by ring
    have huq_qp_int : IntegrableOn (fun x ↦ (u x - q₀ x) ^ 2 + (q₀ x - p x) ^ 2)
        T.interiorSet volume := huq_int.add hqp_int
    rw [setIntegral_congr_fun T.isOpen_interiorSet.measurableSet fun x _ ↦ hfun x,
      integral_add huq_qp_int hcross_int, integral_add huq_int hqp_int]
  have hortho0 : (∫ x in T.interiorSet, 2 * ((u x - q₀ x) * (q₀ x - p x))) = 0 := by
    rw [integral_const_mul]
    have h := hortho (q₀ - p) ((Module.polyFunSubmodule Vec2 n).sub_mem hq₀_mem hp_mem)
    simp only [Pi.sub_apply] at h; rw [h, mul_zero]
  have hnonneg : 0 ≤ ∫ x in T.interiorSet, (q₀ x - p x) ^ 2 :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

private lemma ortho_vec_l2_sq_le {N : ℕ} {T : PolygonalElement N} {r : ℕ}
    {g q_r g_p : Vec2 → Vec2}
    (hg_cont : Continuous g)
    (hq_mem : q_r ∈ vecPolySubmodule r)
    (hgp_mem : g_p ∈ vecPolySubmodule r)
    (hortho : ∀ ψ ∈ vecPolySubmodule r,
      cellVecInner T (fun x ↦ g x - q_r x) ψ = 0) :
    (∫ x in T.interiorSet, ‖g x - q_r x‖ ^ 2) ≤
      ∫ x in T.interiorSet, ‖g x - g_p x‖ ^ 2 := by
  have hpoly_cont : ∀ ψ ∈ vecPolySubmodule r, Continuous ψ := fun ψ hψ ↦ by
    rw [mem_vecPolySubmodule_iff] at hψ
    exact continuous_vec2_of_coords
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hψ.1).1.continuous
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hψ.2).1.continuous
  have hgq_int : IntegrableOn (fun x ↦ ‖g x - q_r x‖ ^ 2) T.interiorSet volume :=
    integrableOn_vec_sq_of_continuous T (hg_cont.sub (hpoly_cont q_r hq_mem))
  have hgp_int : IntegrableOn (fun x ↦ ‖g x - g_p x‖ ^ 2) T.interiorSet volume :=
    integrableOn_vec_sq_of_continuous T (hg_cont.sub (hpoly_cont g_p hgp_mem))
  have hqp_int : IntegrableOn (fun x ↦ ‖q_r x - g_p x‖ ^ 2) T.interiorSet volume :=
    integrableOn_vec_sq_of_continuous T ((hpoly_cont q_r hq_mem).sub (hpoly_cont g_p hgp_mem))
  have hcross_eq : (fun x ↦ 2 * ⟪g x - q_r x, q_r x - g_p x⟫_ℝ) =
      fun x ↦ ‖g x - g_p x‖ ^ 2 - ‖g x - q_r x‖ ^ 2 - ‖q_r x - g_p x‖ ^ 2 := by
    ext x; have hadd : g x - g_p x = (g x - q_r x) + (q_r x - g_p x) := by abel
    rw [hadd, norm_add_sq_real]; ring
  have hcross_int : IntegrableOn (fun x ↦ 2 * ⟪g x - q_r x, q_r x - g_p x⟫_ℝ)
      T.interiorSet volume := by
    rw [hcross_eq]; exact (hgp_int.sub hgq_int).sub hqp_int
  have hsplit : (∫ x in T.interiorSet, ‖g x - g_p x‖ ^ 2) =
      (∫ x in T.interiorSet, ‖g x - q_r x‖ ^ 2) +
        (∫ x in T.interiorSet, ‖q_r x - g_p x‖ ^ 2) +
        (∫ x in T.interiorSet, 2 * ⟪g x - q_r x, q_r x - g_p x⟫_ℝ) := by
    have hfun : ∀ x, ‖g x - g_p x‖ ^ 2 =
        (‖g x - q_r x‖ ^ 2 + ‖q_r x - g_p x‖ ^ 2) + 2 * ⟪g x - q_r x, q_r x - g_p x⟫_ℝ :=
      fun x ↦ by have h := congrFun hcross_eq x; linarith
    have hgq_qp_int : IntegrableOn (fun x ↦ ‖g x - q_r x‖ ^ 2 + ‖q_r x - g_p x‖ ^ 2)
        T.interiorSet volume := hgq_int.add hqp_int
    rw [setIntegral_congr_fun T.isOpen_interiorSet.measurableSet fun x _ ↦ hfun x,
      integral_add hgq_qp_int hcross_int, integral_add hgq_int hqp_int]
  have hortho0 : (∫ x in T.interiorSet, 2 * ⟪g x - q_r x, q_r x - g_p x⟫_ℝ) = 0 := by
    rw [integral_const_mul]
    have h := hortho (q_r - g_p) ((vecPolySubmodule r).sub_mem hq_mem hgp_mem)
    rw [cellVecInner_def] at h; simp only [Pi.sub_apply] at h; rw [h, mul_zero]
  have hnonneg : 0 ≤ ∫ x in T.interiorSet, ‖q_r x - g_p x‖ ^ 2 :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

private lemma integral_fderiv_sub_le_integral_gradVec_sub {N : ℕ} (T : PolygonalElement N)
    {u p : Vec2 → ℝ} (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p) :
    (∫ x in T.interiorSet, ‖fderiv ℝ (fun z ↦ u z - p z) x‖ ^ 2) ≤
      ∫ x in T.interiorSet, ‖gradVec u x - gradVec p x‖ ^ 2 := by
  have hgu : Continuous (gradVec u) := continuous_gradVec_of_contDiff hu
  have hgp : Continuous (gradVec p) := continuous_gradVec_of_contDiff hp
  refine setIntegral_mono_on (integrableOn_fderiv_norm_sq T (hu.sub hp))
    (integrableOn_vec_sq_of_continuous T (hgu.sub hgp))
    T.isOpen_interiorSet.measurableSet fun x _ ↦ ?_
  have hle : ‖fderiv ℝ (fun z ↦ u z - p z) x‖ ≤ ‖gradVec u x - gradVec p x‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
    intro v
    have hsub : fderiv ℝ (fun z ↦ u z - p z) x = fderiv ℝ u x - fderiv ℝ p x :=
      fderiv_sub (hu.differentiable one_ne_zero x) (hp.differentiable one_ne_zero x)
    rw [hsub, sub_apply]
    have hinner : fderiv ℝ u x v - fderiv ℝ p x v = ⟪gradVec u x - gradVec p x, v⟫_ℝ := by
      have hv_decomp : v = v 0 • coordBasisVec 0 + v 1 • coordBasisVec 1 := by
        conv_lhs => rw [vec2_eq_sum_coordBasisVec v, Fin.sum_univ_two]
      have hfu : fderiv ℝ u x v = v 0 * gradVec u x 0 + v 1 * gradVec u x 1 := by
        calc fderiv ℝ u x v
          _ = fderiv ℝ u x (v 0 • coordBasisVec 0 + v 1 • coordBasisVec 1) :=
              congrArg _ hv_decomp
          _ = v 0 * gradVec u x 0 + v 1 * gradVec u x 1 := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      have hfp : fderiv ℝ p x v = v 0 * gradVec p x 0 + v 1 * gradVec p x 1 := by
        calc fderiv ℝ p x v
          _ = fderiv ℝ p x (v 0 • coordBasisVec 0 + v 1 • coordBasisVec 1) :=
              congrArg _ hv_decomp
          _ = v 0 * gradVec p x 0 + v 1 * gradVec p x 1 := by
              rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
      rw [hfu, hfp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, star_trivial]
      ring
    rw [hinner, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma setIntegral_gradVec_norm_sq_le_two_mul_fderiv {N : ℕ} (T : PolygonalElement N)
    {f : Vec2 → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in T.interiorSet, ‖gradVec f x‖ ^ 2) ≤
      2 * ∫ x in T.interiorSet, ‖fderiv ℝ f x‖ ^ 2 := by
  have hg : Continuous (gradVec f) := continuous_gradVec_of_contDiff hf
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_vec_sq_of_continuous T hg)
    ((integrableOn_fderiv_norm_sq T hf).const_mul 2) T.isOpen_interiorSet.measurableSet fun x _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : |fderiv ℝ f x (coordBasisVec 0)| ≤ ‖fderiv ℝ f x‖ := by
    simpa [coordBasisVec] using (fderiv ℝ f x).le_opNorm (coordBasisVec 0)
  have h1 : |fderiv ℝ f x (coordBasisVec 1)| ≤ ‖fderiv ℝ f x‖ := by
    simpa [coordBasisVec] using (fderiv ℝ f x).le_opNorm (coordBasisVec 1)
  simp only [gradVec_def, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [coordBasisVec] at h0 h1
  nlinarith [sq_abs (fderiv ℝ f x (EuclideanSpace.single 0 1)),
    sq_abs (fderiv ℝ f x (EuclideanSpace.single 1 1)),
    abs_nonneg (fderiv ℝ f x (EuclideanSpace.single 0 1)),
    abs_nonneg (fderiv ℝ f x (EuclideanSpace.single 1 1))]

private lemma frontierNormSq_add_le {N : ℕ} (poly : Polygon Vec2 N) {f g : Vec2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    frontierNormSq poly (fun x ↦ f x + g x) ≤
      2 * frontierNormSq poly f + 2 * frontierNormSq poly g := by
  simp only [frontierNormSq_def, frontierInner_def, frontierIntegral_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hseg : ∀ h : Vec2 → ℝ, Continuous h →
      IntervalIntegrable (fun t ↦ h ((1 - t) • poly i + t • poly (finRotate N i)) ^ 2)
        volume 0 1 := fun h hh ↦
    ((hh.pow 2).comp (by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) • poly i + t • poly (finRotate N i))).intervalIntegrable 0 1
  have hfg2 := hseg (fun x ↦ f x + g x) (hf.add hg)
  have hf2 := hseg f hf; have hg2 := hseg g hg
  calc edgeIntegral poly i (fun x ↦ (f x + g x) * (f x + g x))
    _ ≤ edgeIntegral poly i (fun x ↦ 2 * (f x * f x) + 2 * (g x * g x)) :=
        edgeIntegral_mono poly i (by simpa [sq] using hfg2)
          (by simpa [sq] using (hf2.const_mul 2).add (hg2.const_mul 2)) fun x _ ↦ by
            nlinarith [sq_nonneg (f x - g x)]
    _ = 2 * edgeIntegral poly i (fun x ↦ f x * f x) +
          2 * edgeIntegral poly i (fun x ↦ g x * g x) := by
        rw [edgeIntegral_add poly i (by simpa [sq] using hf2.const_mul 2)
          (by simpa [sq] using hg2.const_mul 2), edgeIntegral_const_mul, edgeIntegral_const_mul]

/-- **Wang–Ye (2014) Lemma 6.1 polynomial projection error bounds on star-ball-convex polygons**:
for integers `1 ≤ m`, `m ≤ n`, `m ≤ r`, and shape parameter `ρ > 0`, there exist constants
`C₁ ≥ 0` and `C₂ ≥ 0` (depending only on `m, n, r, ρ`) such that on every star-ball-convex
polygonal element `T` (`IsStarBallConvex T x₀ hT ρ`), for every `u : Vec2 → ℝ` with
`ContDiff ℝ (m + 1) u`, every $L^2(T^\circ)$-orthogonal projection
`q₀ ∈ Module.polyFunSubmodule Vec2 n` of `u`, and every $L^2(T^\circ)$-orthogonal projection
`q_r ∈ vecPolySubmodule r` of `gradVec u`:
1. `(∫_{T°} (u - q₀)^2) + h_T^2 (∫_{T°} ‖∇(u - q₀)‖^2) ≤ C₁ * h_T^{2m+2} * ∫_{T°} ‖D^{m+1} u‖^2`
   and `‖u - q₀‖_{∂T}^2 ≤ C₁ * h_T^{2m+1} * ∫_{T°} ‖D^{m+1} u‖^2`
2. `(∫_{T°} ‖∇u - q_r‖^2) ≤ C₂ * h_T^{2m} * ∫_{T°} ‖D^{m+1} u‖^2`
   and `‖∇u - q_r‖_{∂T}^2 ≤ C₂ * h_T^{2m-1} * ∫_{T°} ‖D^{m+1} u‖^2`. -/
theorem exists_ortho_poly_approx_bound {m n r : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hmr : m ≤ r)
    {ρ : ℝ} (hρ_pos : 0 < ρ) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ {N : ℕ} {T : PolygonalElement N} {x₀ : Vec2} {hT : ℝ},
      IsStarBallConvex T x₀ hT ρ →
      ∀ {u : Vec2 → ℝ}, ContDiff ℝ (m + 1) u →
      ∀ {q₀ : Vec2 → ℝ}, q₀ ∈ Module.polyFunSubmodule Vec2 n →
        (∀ φ ∈ Module.polyFunSubmodule Vec2 n,
          (∫ x in T.interiorSet, (u x - q₀ x) * φ x) = 0) →
      ∀ {q_r : Vec2 → Vec2}, q_r ∈ vecPolySubmodule r →
        (∀ ψ ∈ vecPolySubmodule r,
          cellVecInner T (fun x ↦ gradVec u x - q_r x) ψ = 0) →
        ((∫ x in T.interiorSet, (u x - q₀ x) ^ 2) +
            hT ^ 2 * (∫ x in T.interiorSet, ‖gradVec u x - gradVec q₀ x‖ ^ 2) ≤
          C₁ * hT ^ (2 * m + 2) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2) ∧
        frontierNormSq T.poly (fun x ↦ u x - q₀ x) ≤
          C₁ * hT ^ (2 * m + 1) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2)) ∧
        ((∫ x in T.interiorSet, ‖gradVec u x - q_r x‖ ^ 2) ≤
          C₂ * hT ^ (2 * m) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2) ∧
        frontierVecNormSq T.poly (fun x ↦ gradVec u x - q_r x) ≤
          C₂ * hT ^ (2 * m - 1) * (∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2)) := by
  let C_ds : ℝ := max (dupontScottConst m ρ) (2 * dupontScottConst (m - 1) ρ)
  have hC_ds : 0 ≤ C_ds := le_max_of_le_left (dupontScottConst_nonneg m ρ)
  obtain ⟨C_inv_n, hC_inv_n, C_tr_n, hC_tr_n, hpoly_n⟩ :=
    exists_poly_grad_and_frontier_bound n hρ_pos
  obtain ⟨C_inv_r, hC_inv_r, C_tr_r, hC_tr_r, hpoly_r⟩ :=
    exists_poly_grad_and_frontier_bound r hρ_pos
  let C_d2 : ℝ := max 1 (2 * dupontScottConst (m - 2) ρ)
  let C₁ : ℝ := max (3 * C_ds + 16 * C_inv_n * C_ds) ((8 / ρ) * C_ds + 8 * C_tr_n * C_ds)
  let C₂ : ℝ := max C_ds (2 * (2 * ((3 / ρ) * C_ds + (1 / ρ) * C_d2) + 8 * C_tr_r * C_ds))
  refine ⟨C₁, by positivity, C₂, by positivity,
    fun {N} {T} {x₀} {hT} hconv {u} hu {q₀} hq₀ hortho0 {q_r} hqr horthor ↦ ?_⟩
  have hhT : 0 < hT := hconv.hT_pos
  have hreg := hconv.toIsStarBallRegular
  let S : ℝ := ∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (m + 1) u x‖ ^ 2
  have hS_nonneg : 0 ≤ S :=
    setIntegral_nonneg T.isOpen_interiorSet.measurableSet fun _ _ ↦ sq_nonneg _
  have hu_mem := contDiff_memLp_iteratedFDeriv T hu
  have hp_cont_of : ∀ {k : ℕ} {f : Vec2 → ℝ}, f ∈ Module.polyFunSubmodule Vec2 k →
      Continuous f := fun hf ↦
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf).1.continuous
  have hgrad_cont_of : ∀ {f : Vec2 → ℝ}, ContDiff ℝ 2 f → Continuous (gradVec f) := fun hf ↦
    continuous_gradVec_of_contDiff (hf.of_le one_le_two)
  have hvec_poly_cont_of : ∀ {k : ℕ} {ψ : Vec2 → Vec2}, ψ ∈ vecPolySubmodule k →
      Continuous ψ := fun hψ ↦ by
    rw [mem_vecPolySubmodule_iff] at hψ
    exact continuous_vec2_of_coords (hp_cont_of hψ.1) (hp_cont_of hψ.2)
  let p : Vec2 → ℝ := avgTaylorPoly x₀ hT ρ m u
  have hp_mem_m : p ∈ Module.polyFunSubmodule Vec2 m := avgTaylorPoly_mem_of_memLp hconv m hu_mem
  have hp_mem_n : p ∈ Module.polyFunSubmodule Vec2 n := Module.polyFunSubmodule_mono hmn hp_mem_m
  have hp_cd : ContDiff ℝ ⊤ p := (analyticOnNhd_of_mem_polyFunSubmodule hp_mem_m).contDiff
  have hp_cd2 : ContDiff ℝ 2 p := hp_cd.of_le le_top
  have hu_cd2 : ContDiff ℝ 2 u := hu.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hp_val : (∫ x in T.interiorSet, (u x - p x) ^ 2) ≤ C_ds * hT ^ (2 * m + 2) * S := by
    calc ∫ x in T.interiorSet, (u x - p x) ^ 2
      _ ≤ dupontScottConst m ρ * hT ^ (2 * m + 2) * sobolevSeminormSqOfContDiff T m u :=
          integral_sub_avgTaylorPoly_sq_le hconv m hu.contDiffOn hu_mem
      _ ≤ C_ds * hT ^ (2 * m + 2) * S := by
          rw [sobolevSeminormSqOfContDiff_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hhT.le _)) hS_nonneg
  have hp_grad : (∫ x in T.interiorSet, ‖gradVec u x - gradVec p x‖ ^ 2) ≤
      C_ds * hT ^ (2 * m) * S := by
    calc ∫ x in T.interiorSet, ‖gradVec u x - gradVec p x‖ ^ 2
      _ ≤ 2 * dupontScottConst (m - 1) ρ * hT ^ (2 * m) * sobolevSeminormSqOfContDiff T m u :=
          integral_gradVec_sub_avgTaylorPoly_sq_le hconv hm hu.contDiffOn hu_mem
      _ ≤ C_ds * hT ^ (2 * m) * S := by
          rw [sobolevSeminormSqOfContDiff_def]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hhT.le _)) hS_nonneg
  -- Part 1: scalar projection `q₀` bounds
  have hq0_val : (∫ x in T.interiorSet, (u x - q₀ x) ^ 2) ≤ C_ds * hT ^ (2 * m + 2) * S :=
    (ortho_scalar_l2_sq_le hu.continuous hq₀ hp_mem_n hortho0).trans hp_val
  have hpq0_mem : p - q₀ ∈ Module.polyFunSubmodule Vec2 n :=
    (Module.polyFunSubmodule Vec2 n).sub_mem hp_mem_n hq₀
  have hpq0_cd : ContDiff ℝ ⊤ (p - q₀) :=
    (analyticOnNhd_of_mem_polyFunSubmodule hpq0_mem).contDiff
  have hpq0_l2 : (∫ x in T.interiorSet, (p x - q₀ x) ^ 2) ≤ 4 * C_ds * hT ^ (2 * m + 2) * S := by
    have hsplit : (fun x ↦ (p x - q₀ x) ^ 2) = fun x ↦ ((p x - u x) + (u x - q₀ x)) ^ 2 := by
      ext x; ring
    have hrev : (∫ x in T.interiorSet, (p x - u x) ^ 2) = ∫ x in T.interiorSet, (u x - p x) ^ 2 :=
      setIntegral_congr_fun T.isOpen_interiorSet.measurableSet fun x _ ↦ by ring
    rw [hsplit]
    calc ∫ x in T.interiorSet, ((p x - u x) + (u x - q₀ x)) ^ 2
      _ ≤ 2 * (∫ x in T.interiorSet, (p x - u x) ^ 2) +
            2 * (∫ x in T.interiorSet, (u x - q₀ x) ^ 2) :=
          setIntegral_sq_add_le T ((hp_cont_of hp_mem_m).sub hu.continuous)
            (hu.continuous.sub (hp_cont_of hq₀))
      _ ≤ 2 * (C_ds * hT ^ (2 * m + 2) * S) + 2 * (C_ds * hT ^ (2 * m + 2) * S) := by
          rw [hrev]; gcongr
      _ = 4 * C_ds * hT ^ (2 * m + 2) * S := by ring
  have hpq0_grad : (∫ x in T.interiorSet, ‖gradVec (p - q₀) x‖ ^ 2) ≤
      8 * C_inv_n * C_ds * hT ^ (2 * m) * S := by
    have hpow_id : hT⁻¹ ^ 2 * hT ^ (2 * m + 2) = hT ^ (2 * m) := by
      rw [pow_add]; field_simp [hhT.ne']
    calc ∫ x in T.interiorSet, ‖gradVec (p - q₀) x‖ ^ 2
      _ ≤ 2 * ∫ x in T.interiorSet, ‖fderiv ℝ (p - q₀) x‖ ^ 2 :=
          setIntegral_gradVec_norm_sq_le_two_mul_fderiv T (hpq0_cd.of_le le_top)
      _ ≤ 2 * (C_inv_n * hT⁻¹ ^ 2 * ∫ x in T.interiorSet, (p x - q₀ x) ^ 2) := by
          gcongr; exact (hpoly_n hreg (p - q₀) hpq0_mem).1
      _ ≤ 2 * (C_inv_n * hT⁻¹ ^ 2 * (4 * C_ds * hT ^ (2 * m + 2) * S)) := by gcongr
      _ = 8 * C_inv_n * C_ds * (hT⁻¹ ^ 2 * hT ^ (2 * m + 2)) * S := by ring
      _ = 8 * C_inv_n * C_ds * hT ^ (2 * m) * S := by rw [hpow_id]
  have hq0_grad : (∫ x in T.interiorSet, ‖gradVec u x - gradVec q₀ x‖ ^ 2) ≤
      (2 * C_ds + 16 * C_inv_n * C_ds) * hT ^ (2 * m) * S := by
    have hsplit : (fun x ↦ ‖gradVec u x - gradVec q₀ x‖ ^ 2) =
        fun x ↦ ‖(gradVec u x - gradVec p x) + gradVec (p - q₀) x‖ ^ 2 := by
      refine funext fun x ↦ congrArg (· ^ 2) (congrArg norm ?_)
      ext i
      have hp1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp_mem_m).1 x
      have hq1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₀).1 x
      fin_cases i <;> simp [gradVec_def, fderiv_sub hp1 hq1]
    rw [hsplit]
    calc ∫ x in T.interiorSet, ‖(gradVec u x - gradVec p x) + gradVec (p - q₀) x‖ ^ 2
      _ ≤ 2 * (∫ x in T.interiorSet, ‖gradVec u x - gradVec p x‖ ^ 2) +
            2 * (∫ x in T.interiorSet, ‖gradVec (p - q₀) x‖ ^ 2) :=
          setIntegral_vec_sq_add_le T ((hgrad_cont_of hu_cd2).sub (hgrad_cont_of hp_cd2))
            (hgrad_cont_of (hpq0_cd.of_le le_top))
      _ ≤ 2 * (C_ds * hT ^ (2 * m) * S) + 2 * (8 * C_inv_n * C_ds * hT ^ (2 * m) * S) := by gcongr
      _ = (2 * C_ds + 16 * C_inv_n * C_ds) * hT ^ (2 * m) * S := by ring
  have hpart1a : (∫ x in T.interiorSet, (u x - q₀ x) ^ 2) +
      hT ^ 2 * (∫ x in T.interiorSet, ‖gradVec u x - gradVec q₀ x‖ ^ 2) ≤
      C₁ * hT ^ (2 * m + 2) * S := by
    calc (∫ x in T.interiorSet, (u x - q₀ x) ^ 2) +
          hT ^ 2 * (∫ x in T.interiorSet, ‖gradVec u x - gradVec q₀ x‖ ^ 2)
      _ ≤ C_ds * hT ^ (2 * m + 2) * S +
            hT ^ 2 * ((2 * C_ds + 16 * C_inv_n * C_ds) * hT ^ (2 * m) * S) := by gcongr
      _ = (3 * C_ds + 16 * C_inv_n * C_ds) * (hT ^ (2 * m) * hT ^ 2) * S := by ring
      _ = (3 * C_ds + 16 * C_inv_n * C_ds) * hT ^ (2 * m + 2) * S := by rw [← pow_add]
      _ ≤ C₁ * hT ^ (2 * m + 2) * S :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hhT.le _)) hS_nonneg
  have hpart1b : frontierNormSq T.poly (fun x ↦ u x - q₀ x) ≤ C₁ * hT ^ (2 * m + 1) * S := by
    have hsplit_eq : (fun x ↦ u x - q₀ x) = fun x ↦ (u x - p x) + (p - q₀) x := by ext x; simp
    rw [hsplit_eq]
    have hp1 : hT⁻¹ * hT ^ (2 * m + 2) = hT ^ (2 * m + 1) := by
      rw [pow_succ]; field_simp [hhT.ne']
    have hp2 : hT * hT ^ (2 * m) = hT ^ (2 * m + 1) := by rw [pow_succ', mul_comm]
    have htr_up : frontierNormSq T.poly (fun x ↦ u x - p x) ≤
        (4 / ρ) * C_ds * hT ^ (2 * m + 1) * S := by
      calc frontierNormSq T.poly (fun x ↦ u x - p x)
        _ ≤ (3 / ρ) * hT⁻¹ * (∫ x in T.interiorSet, (u x - p x) ^ 2) +
              (1 / ρ) * hT * (∫ x in T.interiorSet, ‖fderiv ℝ (fun x ↦ u x - p x) x‖ ^ 2) :=
            frontierNormSq_le_of_starBallRegular hreg
              ((hu_cd2.of_le (by norm_num)).sub (hp_cd.of_le le_top))
        _ ≤ (3 / ρ) * hT⁻¹ * (C_ds * hT ^ (2 * m + 2) * S) +
              (1 / ρ) * hT * (C_ds * hT ^ (2 * m) * S) := by
            have hf := (integral_fderiv_sub_le_integral_gradVec_sub T
              (hu_cd2.of_le (by norm_num)) (hp_cd.of_le le_top)).trans hp_grad
            gcongr
        _ = (3 / ρ) * C_ds * (hT⁻¹ * hT ^ (2 * m + 2)) * S +
              (1 / ρ) * C_ds * (hT * hT ^ (2 * m)) * S := by ring
        _ = (4 / ρ) * C_ds * hT ^ (2 * m + 1) * S := by rw [hp1, hp2]; ring
    have htr_pq : frontierNormSq T.poly (p - q₀) ≤ 4 * C_tr_n * C_ds * hT ^ (2 * m + 1) * S := by
      calc frontierNormSq T.poly (p - q₀)
        _ ≤ C_tr_n * hT⁻¹ * ∫ x in T.interiorSet, (p x - q₀ x) ^ 2 :=
            (hpoly_n hreg (p - q₀) hpq0_mem).2
        _ ≤ C_tr_n * hT⁻¹ * (4 * C_ds * hT ^ (2 * m + 2) * S) := by gcongr
        _ = 4 * C_tr_n * C_ds * (hT⁻¹ * hT ^ (2 * m + 2)) * S := by ring
        _ = 4 * C_tr_n * C_ds * hT ^ (2 * m + 1) * S := by rw [hp1]
    calc frontierNormSq T.poly (fun x ↦ (u x - p x) + (p - q₀) x)
      _ ≤ 2 * frontierNormSq T.poly (fun x ↦ u x - p x) + 2 * frontierNormSq T.poly (p - q₀) :=
          frontierNormSq_add_le T.poly (hu.continuous.sub (hp_cont_of hp_mem_m))
            ((hp_cont_of hp_mem_m).sub (hp_cont_of hq₀))
      _ ≤ 2 * ((4 / ρ) * C_ds * hT ^ (2 * m + 1) * S) +
            2 * (4 * C_tr_n * C_ds * hT ^ (2 * m + 1) * S) := by gcongr
      _ = ((8 / ρ) * C_ds + 8 * C_tr_n * C_ds) * hT ^ (2 * m + 1) * S := by ring
      _ ≤ C₁ * hT ^ (2 * m + 1) * S :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hhT.le _)) hS_nonneg
  -- Part 2: vector projection `q_r` bounds
  have hgp_mem_r : gradVec p ∈ vecPolySubmodule r :=
    gradVec_mem_vecPolySubmodule (Module.polyFunSubmodule_mono hmr hp_mem_m)
  have hqr_val : (∫ x in T.interiorSet, ‖gradVec u x - q_r x‖ ^ 2) ≤ C_ds * hT ^ (2 * m) * S :=
    (ortho_vec_l2_sq_le (hgrad_cont_of hu_cd2) hqr hgp_mem_r horthor).trans hp_grad
  have hpart2a : (∫ x in T.interiorSet, ‖gradVec u x - q_r x‖ ^ 2) ≤ C₂ * hT ^ (2 * m) * S :=
    hqr_val.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hhT.le _)) hS_nonneg)
  have hgp_qr_l2 : (∫ x in T.interiorSet, ‖gradVec p x - q_r x‖ ^ 2) ≤
      4 * C_ds * hT ^ (2 * m) * S := by
    have hsplit : (fun x ↦ ‖gradVec p x - q_r x‖ ^ 2) =
        fun x ↦ ‖(gradVec p x - gradVec u x) + (gradVec u x - q_r x)‖ ^ 2 := by
      refine funext fun x ↦ congrArg (· ^ 2) (congrArg norm ?_); abel
    have hrev : (∫ x in T.interiorSet, ‖gradVec p x - gradVec u x‖ ^ 2) =
        ∫ x in T.interiorSet, ‖gradVec u x - gradVec p x‖ ^ 2 :=
      setIntegral_congr_fun T.isOpen_interiorSet.measurableSet fun x _ ↦ by rw [norm_sub_rev]
    rw [hsplit]
    calc ∫ x in T.interiorSet, ‖(gradVec p x - gradVec u x) + (gradVec u x - q_r x)‖ ^ 2
      _ ≤ 2 * (∫ x in T.interiorSet, ‖gradVec p x - gradVec u x‖ ^ 2) +
            2 * (∫ x in T.interiorSet, ‖gradVec u x - q_r x‖ ^ 2) :=
          setIntegral_vec_sq_add_le T ((hgrad_cont_of hp_cd2).sub (hgrad_cont_of hu_cd2))
            ((hgrad_cont_of hu_cd2).sub (hvec_poly_cont_of hqr))
      _ ≤ 2 * (C_ds * hT ^ (2 * m) * S) + 2 * (C_ds * hT ^ (2 * m) * S) := by rw [hrev]; gcongr
      _ = 4 * C_ds * hT ^ (2 * m) * S := by ring
  have hpart2b : frontierVecNormSq T.poly (fun x ↦ gradVec u x - q_r x) ≤
      C₂ * hT ^ (2 * m - 1) * S := by
    rcases m with _ | k
    · omega
    have hcoord : ∀ i : Fin 2,
        frontierNormSq T.poly (fun x ↦ (gradVec u x - q_r x) i) ≤
          (2 * ((3 / ρ) * C_ds + (1 / ρ) * C_d2) + 8 * C_tr_r * C_ds) *
            hT ^ (2 * (k + 1) - 1) * S := by
      intro i
      let ui : Vec2 → ℝ := fun x ↦ fderiv ℝ u x (basisVec i)
      let pi : Vec2 → ℝ := fun x ↦ fderiv ℝ p x (basisVec i)
      let qri : Vec2 → ℝ := fun x ↦ q_r x i
      have hgrad_u : ∀ x : Vec2, gradVec u x i = ui x := fun x ↦ by
        fin_cases i <;> rfl
      have hgrad_p : ∀ x : Vec2, gradVec p x i = pi x := fun x ↦ by
        fin_cases i <;> rfl
      have hsplit_i : (fun x ↦ (gradVec u x - q_r x) i) =
          fun x ↦ (ui x - pi x) + (pi x - qri x) := by
        ext x; rw [PiLp.sub_apply, hgrad_u]; dsimp [qri]; ring
      rw [hsplit_i]
      have hui_cd : ContDiff ℝ (k + 1) ui :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).contDiff.comp
          (hu.fderiv_right (by exact_mod_cast le_rfl))
      have hpi_cd : ContDiff ℝ ⊤ pi :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVec i)).contDiff.comp
          (hp_cd.fderiv_right (by exact_mod_cast le_rfl))
      have hqri_mem : qri ∈ Module.polyFunSubmodule Vec2 r := by
        rw [mem_vecPolySubmodule_iff] at hqr; fin_cases i <;> [exact hqr.1; exact hqr.2]
      have hpi_mem : pi ∈ Module.polyFunSubmodule Vec2 r := by
        have hgp_r := hgp_mem_r; rw [mem_vecPolySubmodule_iff] at hgp_r
        have heq_pi : pi = fun x ↦ gradVec p x i := funext fun x ↦ (hgrad_p x).symm
        rw [heq_pi]
        fin_cases i <;> [exact hgp_r.1; exact hgp_r.2]
      have hpow_m1 : hT⁻¹ * hT ^ (2 * (k + 1)) = hT ^ (2 * (k + 1) - 1) := by
        have h2k : 2 * (k + 1) = (2 * (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [h2k, pow_succ]
        field_simp [hhT.ne']
      have hpow_m2 : hT * hT ^ (2 * k) = hT ^ (2 * (k + 1) - 1) := by
        have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h2k, pow_succ', mul_comm]
      have htr_up_i : frontierNormSq T.poly (fun x ↦ ui x - pi x) ≤
          ((3 / ρ) * C_ds + (1 / ρ) * C_d2) * hT ^ (2 * (k + 1) - 1) * S := by
        have hcd1 : ContDiff ℝ 1 (fun x ↦ ui x - pi x) :=
          (hui_cd.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))).sub (hpi_cd.of_le le_top)
        have hl2_i : (∫ x in T.interiorSet, (ui x - pi x) ^ 2) ≤
            C_ds * hT ^ (2 * (k + 1)) * S := by
          calc ∫ x in T.interiorSet, (ui x - pi x) ^ 2
            _ ≤ ∫ x in T.interiorSet, ‖gradVec u x - gradVec p x‖ ^ 2 := by
                refine setIntegral_mono_on
                  (integrableOn_sq_of_continuous T (hui_cd.continuous.sub hpi_cd.continuous))
                  (integrableOn_vec_sq_of_continuous T
                    ((hgrad_cont_of hu_cd2).sub (hgrad_cont_of hp_cd2)))
                  T.isOpen_interiorSet.measurableSet fun x _ ↦ ?_
                have hle : |ui x - pi x| ≤ ‖gradVec u x - gradVec p x‖ := by
                  have hcomp := PiLp.norm_apply_le (gradVec u x - gradVec p x) i
                  rw [PiLp.sub_apply, hgrad_u, hgrad_p, Real.norm_eq_abs] at hcomp
                  exact hcomp
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ ≤ C_ds * hT ^ (2 * (k + 1)) * S := hp_grad
        have hfderiv_i : (∫ x in T.interiorSet, ‖fderiv ℝ (fun x ↦ ui x - pi x) x‖ ^ 2) ≤
            C_d2 * hT ^ (2 * k) * S := by
          have _ := finiteMeasure_interiorSet T
          have hf_int_B : ∀ j ≤ k + 1, IntegrableOn (iteratedFDeriv ℝ j u)
              (Metric.ball x₀ (ρ * hT)) volume := by
            intro j hj
            have h0 : IntegrableOn (iteratedFDeriv ℝ j u) T.interiorSet volume :=
              (hu_mem j (hj.trans (Nat.le_succ (k + 1)))).integrable (by simp)
            exact h0.mono_set hconv.ball_subset
          have hu_cd_B : ∀ y ∈ Metric.ball x₀ (ρ * hT), ContDiffAt ℝ (k + 1) u y := fun _ _ ↦
            (hu.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))).contDiffAt
          have hpi_eq : pi = avgTaylorPoly x₀ hT ρ k ui := by
            ext x
            exact fderiv_avgTaylorPoly_eq k hf_int_B hu_cd_B x (basisVec i)
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
          · have hfderiv_pi0 : ∀ x : Vec2, fderiv ℝ pi x = 0 := fun x ↦ by
              have heq : pi = fun _ : Vec2 ↦ (volume.real (Metric.ball x₀ (ρ * hT)))⁻¹ *
                  ∫ y in Metric.ball x₀ (ρ * hT), ui y := by
                ext z; rw [hpi_eq, avgTaylorPoly_def]; simp
              rw [heq]; exact fderiv_const_apply _
            calc ∫ x in T.interiorSet, ‖fderiv ℝ (fun x ↦ ui x - pi x) x‖ ^ 2
              _ ≤ ∫ x in T.interiorSet, ‖iteratedFDeriv ℝ (0 + 1 + 1) u x‖ ^ 2 := by
                  refine setIntegral_mono_on (integrableOn_fderiv_norm_sq T hcd1)
                    (integrableOn_iteratedFDeriv_norm_sq T hu)
                    T.isOpen_interiorSet.measurableSet fun x _ ↦ ?_
                  have hsub_eq : (fun z ↦ ui z - pi z) = ui - pi := rfl
                  rw [hsub_eq, fderiv_sub (hui_cd.differentiable one_ne_zero x)
                    (hpi_cd.differentiable (by simp) x), hfderiv_pi0 x, sub_zero]
                  have hle : ‖fderiv ℝ ui x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
                    simpa only [norm_iteratedFDeriv_one] using
                      norm_iteratedFDeriv_dirDeriv_le hu
                        (norm_basisVec_le_one i) (by norm_num : 1 ≤ 0 + 1) x
                  exact pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = 1 * hT ^ (2 * 0) * S := by dsimp [S]; ring
              _ ≤ C_d2 * hT ^ (2 * 0) * S :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hhT.le _)) hS_nonneg
          · have hk1 : 1 ≤ k := hk_pos
            have hui_mem := contDiff_memLp_iteratedFDeriv T hui_cd
            have hsem_ui : sobolevSeminormSqOfContDiff T k ui ≤ S := by
              rw [sobolevSeminormSqOfContDiff_def]
              refine setIntegral_mono_on (integrableOn_iteratedFDeriv_norm_sq T hui_cd)
                (integrableOn_iteratedFDeriv_norm_sq T hu)
                T.isOpen_interiorSet.measurableSet fun x _ ↦
                  pow_le_pow_left₀ (norm_nonneg _)
                    (norm_iteratedFDeriv_dirDeriv_le hu
                      (norm_basisVec_le_one i) le_rfl x) 2
            calc ∫ x in T.interiorSet, ‖fderiv ℝ (fun x ↦ ui x - pi x) x‖ ^ 2
              _ ≤ ∫ x in T.interiorSet, ‖gradVec ui x - gradVec pi x‖ ^ 2 :=
                  integral_fderiv_sub_le_integral_gradVec_sub T
                    (hui_cd.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))) (hpi_cd.of_le le_top)
              _ = ∫ x in T.interiorSet,
                    ‖gradVec ui x - gradVec (avgTaylorPoly x₀ hT ρ k ui) x‖ ^ 2 := by rw [hpi_eq]
              _ ≤ 2 * dupontScottConst (k - 1) ρ * hT ^ (2 * k) *
                    sobolevSeminormSqOfContDiff T k ui :=
                  integral_gradVec_sub_avgTaylorPoly_sq_le hconv hk1 hui_cd.contDiffOn hui_mem
              _ ≤ C_d2 * hT ^ (2 * k) * S := by
                  have hc : 2 * dupontScottConst (k - 1) ρ ≤ C_d2 := le_max_right _ _
                  exact mul_le_mul (mul_le_mul_of_nonneg_right hc (pow_nonneg hhT.le _)) hsem_ui
                    (sobolevSeminormSqOfContDiff_nonneg _ _ _) (by positivity)
        calc frontierNormSq T.poly (fun x ↦ ui x - pi x)
          _ ≤ (3 / ρ) * hT⁻¹ * (∫ x in T.interiorSet, (ui x - pi x) ^ 2) +
                (1 / ρ) * hT * (∫ x in T.interiorSet, ‖fderiv ℝ (fun x ↦ ui x - pi x) x‖ ^ 2) :=
              frontierNormSq_le_of_starBallRegular hreg hcd1
          _ ≤ (3 / ρ) * hT⁻¹ * (C_ds * hT ^ (2 * (k + 1)) * S) +
                (1 / ρ) * hT * (C_d2 * hT ^ (2 * k) * S) := by gcongr
          _ = (3 / ρ) * C_ds * (hT⁻¹ * hT ^ (2 * (k + 1))) * S +
                (1 / ρ) * C_d2 * (hT * hT ^ (2 * k)) * S := by ring
          _ = ((3 / ρ) * C_ds + (1 / ρ) * C_d2) * hT ^ (2 * (k + 1) - 1) * S := by
              rw [hpow_m1, hpow_m2]; ring
      have htr_pq_i : frontierNormSq T.poly (fun x ↦ pi x - qri x) ≤
          4 * C_tr_r * C_ds * hT ^ (2 * (k + 1) - 1) * S := by
        have hl2_pq_i : (∫ x in T.interiorSet, (pi x - qri x) ^ 2) ≤
            4 * C_ds * hT ^ (2 * (k + 1)) * S := by
          calc ∫ x in T.interiorSet, (pi x - qri x) ^ 2
            _ ≤ ∫ x in T.interiorSet, ‖gradVec p x - q_r x‖ ^ 2 := by
                refine setIntegral_mono_on
                  (integrableOn_sq_of_continuous T (hpi_cd.continuous.sub (hp_cont_of hqri_mem)))
                  (integrableOn_vec_sq_of_continuous T
                    ((hgrad_cont_of hp_cd2).sub (hvec_poly_cont_of hqr)))
                  T.isOpen_interiorSet.measurableSet fun x _ ↦ ?_
                have hle : |pi x - qri x| ≤ ‖gradVec p x - q_r x‖ := by
                  have hcomp := PiLp.norm_apply_le (gradVec p x - q_r x) i
                  rw [PiLp.sub_apply, hgrad_p, Real.norm_eq_abs] at hcomp
                  exact hcomp
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
            _ ≤ 4 * C_ds * hT ^ (2 * (k + 1)) * S := hgp_qr_l2
        calc frontierNormSq T.poly (fun x ↦ pi x - qri x)
          _ ≤ C_tr_r * hT⁻¹ * ∫ x in T.interiorSet, (pi x - qri x) ^ 2 :=
              (hpoly_r hreg (fun x ↦ pi x - qri x)
                ((Module.polyFunSubmodule Vec2 r).sub_mem hpi_mem hqri_mem)).2
          _ ≤ C_tr_r * hT⁻¹ * (4 * C_ds * hT ^ (2 * (k + 1)) * S) := by gcongr
          _ = 4 * C_tr_r * C_ds * (hT⁻¹ * hT ^ (2 * (k + 1))) * S := by ring
          _ = 4 * C_tr_r * C_ds * hT ^ (2 * (k + 1) - 1) * S := by rw [hpow_m1]
      calc frontierNormSq T.poly (fun x ↦ (ui x - pi x) + (pi x - qri x))
        _ ≤ 2 * frontierNormSq T.poly (fun x ↦ ui x - pi x) +
              2 * frontierNormSq T.poly (fun x ↦ pi x - qri x) :=
            frontierNormSq_add_le T.poly (hui_cd.continuous.sub hpi_cd.continuous)
              (hpi_cd.continuous.sub (hp_cont_of hqri_mem))
        _ ≤ 2 * (((3 / ρ) * C_ds + (1 / ρ) * C_d2) * hT ^ (2 * (k + 1) - 1) * S) +
              2 * (4 * C_tr_r * C_ds * hT ^ (2 * (k + 1) - 1) * S) := by gcongr
        _ = (2 * ((3 / ρ) * C_ds + (1 / ρ) * C_d2) + 8 * C_tr_r * C_ds) *
              hT ^ (2 * (k + 1) - 1) * S := by ring
    rw [frontierVecNormSq_def]
    calc frontierNormSq T.poly (fun x ↦ (gradVec u x - q_r x) 0) +
          frontierNormSq T.poly (fun x ↦ (gradVec u x - q_r x) 1)
      _ ≤ (2 * ((3 / ρ) * C_ds + (1 / ρ) * C_d2) + 8 * C_tr_r * C_ds) *
            hT ^ (2 * (k + 1) - 1) * S +
          (2 * ((3 / ρ) * C_ds + (1 / ρ) * C_d2) + 8 * C_tr_r * C_ds) *
            hT ^ (2 * (k + 1) - 1) * S := add_le_add (hcoord 0) (hcoord 1)
      _ = (2 * (2 * ((3 / ρ) * C_ds + (1 / ρ) * C_d2) + 8 * C_tr_r * C_ds)) *
            hT ^ (2 * (k + 1) - 1) * S := by ring
      _ ≤ C₂ * hT ^ (2 * (k + 1) - 1) * S :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hhT.le _)) hS_nonneg
  exact ⟨⟨hpart1a, hpart1b⟩, ⟨hpart2a, hpart2b⟩⟩

end OrthoProjectionBounds

end PaperLib.NumericalAnalysis.FiniteElement.WeakGalerkin
