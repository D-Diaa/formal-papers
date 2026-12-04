module

public import PaperLib.Analysis.FractionalSobolev.PointwiseC11

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Hyperplane Reflection and Antisymmetric Fractional Laplacian Bounds

On `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) with fractional order `0 < s < 1`, this module
develops the hyperplane reflection geometry across `{x ∈ ℝ^n | x 0 = λ}`, pointwise fractional
Laplacian upper bounds and strong minimum principles for antisymmetric functions, localized and
global weighted `w / h` ratio minimum principles, and exact scaling of the half-space reflection
kernel integral:

1. **Hyperplane reflection geometry (`MeasureTheory.leftHalfSpace`,
   `MeasureTheory.hyperplaneReflect`, `MeasureTheory.hyperplaneReflectEquiv`)**:
   measure preservation, the quadratic distance identity
   `‖x - y^λ‖² - ‖x - y‖² = 4 (λ - x 0) (λ - y 0)`, and strict distance monotonicity on
   `leftHalfSpace n lam`.
2. **Antisymmetric fractional Laplacian calculus**: minimum-principle upper bounds, zero-minimum
   a.e. rigidity, positive-region deficit bounds, and localized/global `w / h` ratio bounds
   (`MeasureTheory.fracLaplacianPointwise_le_mul_add_setIntegral_of_antisymm_div_min`,
   `MeasureTheory.fracLaplacianPointwise_le_mul_of_antisymm_div_min`,
   `MeasureTheory.fracLaplacianPointwise_le_mul_add_of_antisymm_div_min`).
3. **Half-space reflection integral scaling**: positivity and exact homogeneity
   `∫_{y 0 < λ} ‖x - y^λ‖^{-(n + 2s)} dy = C (λ - x 0)^{-2s}` with `C > 0`.

## Main declarations

* `MeasureTheory.leftHalfSpace`, `MeasureTheory.mem_leftHalfSpace_iff`,
  `MeasureTheory.isOpen_leftHalfSpace`, `MeasureTheory.measurableSet_leftHalfSpace`,
  `MeasureTheory.hyperplaneReflect`, `MeasureTheory.hyperplaneReflect_def`,
  `MeasureTheory.hyperplaneReflect_apply`, `MeasureTheory.hyperplaneReflect_involutive`,
  `MeasureTheory.hyperplaneReflectEquiv`, `MeasureTheory.measurePreserving_hyperplaneReflect`,
  `MeasureTheory.norm_sub_hyperplaneReflect_sq`,
  `MeasureTheory.norm_sub_lt_norm_sub_hyperplaneReflect`.
* `MeasureTheory.integrableOn_inv_norm_sub_hyperplaneReflect`,
  `MeasureTheory.fracLaplacianPointwise_le_of_antisymm_min`,
  `MeasureTheory.ae_eq_zero_of_fracLaplacianPointwise_eq_zero_of_antisymm_nonneg`,
  `MeasureTheory.fracLaplacianPointwise_le_of_antisymm_min_with_pos`,
  `MeasureTheory.fracLaplacianPointwise_le_mul_add_setIntegral_of_antisymm_div_min`,
  `MeasureTheory.fracLaplacianPointwise_le_mul_of_antisymm_div_min`,
  `MeasureTheory.fracLaplacianPointwise_le_mul_add_of_antisymm_div_min`.
* `MeasureTheory.integral_inv_norm_sub_hyperplaneReflect_pos`,
  `MeasureTheory.exists_const_integral_inv_norm_sub_hyperplaneReflect`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal InnerProductSpace NNReal Pointwise Real Topology

section HyperplaneReflection

/-- The open left half-space `{x ∈ ℝ^n | x 0 < λ}`. -/
def leftHalfSpace (n : ℕ) [NeZero n] (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | x 0 < lam}

variable {n : ℕ} [NeZero n]

@[simp, grind =]
theorem mem_leftHalfSpace_iff (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ leftHalfSpace n lam ↔ x 0 < lam := Iff.rfl

/-- `leftHalfSpace n lam` is open. -/
theorem isOpen_leftHalfSpace (lam : ℝ) : IsOpen (leftHalfSpace n lam) :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0) continuous_const

/-- `leftHalfSpace n lam` is measurable. -/
theorem measurableSet_leftHalfSpace (lam : ℝ) : MeasurableSet (leftHalfSpace n lam) :=
  (isOpen_leftHalfSpace lam).measurableSet

/-- Reflection across the hyperplane `{x ∈ ℝ^n | x 0 = λ}`. -/
def hyperplaneReflect (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if i = 0 then 2 * lam - x 0 else x i)

/-- Definitional formula for `hyperplaneReflect`. -/
theorem hyperplaneReflect_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneReflect lam x =
      WithLp.toLp 2 (fun i : Fin n ↦ if i = 0 then 2 * lam - x 0 else x i) := by rfl

@[simp, grind =]
theorem hyperplaneReflect_apply (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hyperplaneReflect lam x i = if i = 0 then 2 * lam - x 0 else x i := by rfl

/-- `hyperplaneReflect lam` is an involution. -/
theorem hyperplaneReflect_involutive (lam : ℝ) :
    Function.Involutive (hyperplaneReflect (n := n) lam) := fun x ↦ by
  ext i; by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]

/-- Reflection across `{x 0 = λ}` bundled as an `IsometryEquiv`. -/
def hyperplaneReflectEquiv (lam : ℝ) : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun := hyperplaneReflect lam
  invFun := hyperplaneReflect lam
  left_inv := hyperplaneReflect_involutive lam
  right_inv := hyperplaneReflect_involutive lam
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖hyperplaneReflect lam x - hyperplaneReflect lam y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi
        simp only [PiLp.sub_apply, hyperplaneReflect_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        ring
      · simp only [PiLp.sub_apply, hyperplaneReflect_apply, hi, ↓reduceIte, Real.norm_eq_abs]
    nlinarith [norm_nonneg (hyperplaneReflect lam x - hyperplaneReflect lam y), norm_nonneg (x - y)]

@[simp]
theorem hyperplaneReflectEquiv_apply (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneReflectEquiv lam x = hyperplaneReflect lam x := by rfl

@[simp]
theorem hyperplaneReflectEquiv_symm (lam : ℝ) :
    (hyperplaneReflectEquiv (n := n) lam).symm = hyperplaneReflectEquiv lam := by rfl

/-- `hyperplaneReflect lam` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_hyperplaneReflect (lam : ℝ) :
    MeasurePreserving (hyperplaneReflect (n := n) lam) volume volume := by
  let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (hyperplaneReflectEquiv lam).toRealLinearIsometryEquiv
  have hfun : hyperplaneReflect (n := n) lam = (fun z ↦ z + hyperplaneReflect lam 0) ∘ A := by
    ext x i; simp [A]
  rw [hfun]
  exact (measurePreserving_add_right volume (hyperplaneReflect lam 0)).comp A.measurePreserving

/-- Exact reflection-distance identity: `‖x - y^λ‖² - ‖x - y‖² = 4 (λ - x 0) (λ - y 0)`. -/
theorem norm_sub_hyperplaneReflect_sq (lam : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖x - hyperplaneReflect lam y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (lam - x 0) * (lam - y 0) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (0 : Fin n)]
  · simp only [PiLp.sub_apply, hyperplaneReflect_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs]; ring
  · intro i _ hi; simp only [PiLp.sub_apply, hyperplaneReflect_apply, hi, ↓reduceIte, sub_self]
  · intro h0; exact (h0 (Finset.mem_univ (0 : Fin n))).elim

/-- Strict reflection-distance monotonicity: points in `leftHalfSpace n lam` are strictly closer
to each other than to their reflections across `{x 0 = λ}`. -/
theorem norm_sub_lt_norm_sub_hyperplaneReflect {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ leftHalfSpace n lam) (hy : y ∈ leftHalfSpace n lam) :
    ‖x - y‖ < ‖x - hyperplaneReflect lam y‖ := by
  have hsq := norm_sub_hyperplaneReflect_sq lam x y
  have hpos : 0 < 4 * (lam - x 0) * (lam - y 0) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (sub_pos.mpr hy)
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - hyperplaneReflect lam y)]

private theorem nontrivial_euclideanSpace_fin : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single (0 : Fin n) (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) h; simp at h0⟩⟩

private theorem volume_hyperplane_eq_zero (lam : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin n) | y 0 = lam} = 0 := by
  let H₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (PiLp.projₗ 2 (fun _ : Fin n ↦ ℝ) (0 : Fin n))
  have hne : H₀ ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ H₀ := htop ▸ Submodule.mem_top
    simp [H₀] at hmem
  have hH₀_meas : MeasurableSet (H₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0) continuous_const).measurableSet
  have hpre : {y : EuclideanSpace ℝ (Fin n) | y 0 = lam} =
      (fun y ↦ y - EuclideanSpace.single (0 : Fin n) lam) ⁻¹'
        (H₀ : Set (EuclideanSpace ℝ (Fin n))) := by ext y; simp [H₀, sub_eq_zero]
  rw [hpre, (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (EuclideanSpace.single (0 : Fin n) lam)).measure_preimage hH₀_meas.nullMeasurableSet,
    Measure.addHaar_submodule volume H₀ hne]

private theorem sub_lt_norm_sub_hyperplaneReflect {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ leftHalfSpace n lam) (hy : y ∈ leftHalfSpace n lam) :
    lam - x 0 < ‖x - hyperplaneReflect lam y‖ := by
  have h0 : |(x - hyperplaneReflect lam y) 0| ≤ ‖x - hyperplaneReflect lam y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - hyperplaneReflect lam y) 0
  have hval : (x - hyperplaneReflect lam y) 0 = -((lam - x 0) + (lam - y 0)) := by
    simp only [PiLp.sub_apply, hyperplaneReflect_apply, ↓reduceIte]; ring
  rw [hval, abs_neg, abs_of_pos (add_pos (sub_pos.mpr hx) (sub_pos.mpr hy))] at h0
  linarith [mem_leftHalfSpace_iff lam y |>.mp hy]

private theorem measurableEmbedding_hyperplaneReflect (lam : ℝ) :
    MeasurableEmbedding (hyperplaneReflect (n := n) lam) :=
  (hyperplaneReflectEquiv (n := n) lam).toHomeomorph.toMeasurableEquiv.measurableEmbedding

private theorem preimage_hyperplaneReflect_rightHalfSpace (lam : ℝ) :
    hyperplaneReflect (n := n) lam ⁻¹' {z : EuclideanSpace ℝ (Fin n) | lam < z 0} =
      leftHalfSpace n lam := by
  ext y; simp only [mem_preimage, mem_ofPred_eq, hyperplaneReflect_apply, ↓reduceIte,
    mem_leftHalfSpace_iff]
  constructor <;> intro h <;> linarith

private theorem inv_rpow_hyperplaneReflect_le {s : ℝ} (hs₀ : 0 < s) {lam : ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace n lam)
    (hy : y ∈ leftHalfSpace n lam) (hne : y ≠ x) :
    1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) <
      1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hpos _)
    (Real.rpow_lt_rpow hpos.le (norm_sub_lt_norm_sub_hyperplaneReflect hx hy) (by positivity))

/-- Integrability of the reflected fractional kernel `1 / ‖x - y^λ‖^{n + 2s}` on
`leftHalfSpace n lam` for `s > 0` and `x ∈ leftHalfSpace n lam`. -/
theorem integrableOn_inv_norm_sub_hyperplaneReflect {s : ℝ} (hs₀ : 0 < s) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ leftHalfSpace n lam) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) (leftHalfSpace n lam) volume := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hext : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      1 / ‖x - z‖ ^ ((n : ℝ) + 2 * s)) (ball x (lam - x 0))ᶜ volume := by
    simpa only [hfin] using integrableOn_exterior_fracKernel hs₀ isOpen_ball
      (memWeightedLs_const (E := EuclideanSpace ℝ (Fin n)) hs₀ 1) (mem_ball_self (sub_pos.mpr hx))
  have hsub : {z : EuclideanSpace ℝ (Fin n) | lam < z 0} ⊆ (ball x (lam - x 0))ᶜ :=
    fun z hz hmem ↦ by
      have h1 : |z 0 - x 0| ≤ ‖z - x‖ := by
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 0
      have h2 : ‖z - x‖ < lam - x 0 := by simpa [mem_ball, dist_eq_norm] using hmem
      have hz' : lam < z 0 := hz; linarith [le_abs_self (z 0 - x 0)]
  have hcomp := ((measurePreserving_hyperplaneReflect (n := n) lam).integrableOn_comp_preimage
    (measurableEmbedding_hyperplaneReflect lam)).mpr (hext.mono_set hsub)
  rwa [preimage_hyperplaneReflect_rightHalfSpace lam] at hcomp

private theorem tendsto_setIntegral_closedBall_zero {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hg : IntegrableOn g S volume) (hS : S ∈ 𝓝 x) :
    Tendsto (fun ε : ℝ ↦ ∫ y in closedBall x ε, g y) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hS
  have hg_ball : IntegrableOn g (ball x r₀) volume := hg.mono_set hball₀
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ y in ball x r₀, (closedBall x ε).indicator g y)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ _ in ball x r₀, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
      (.of_forall fun _ ↦ hg_ball.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet)
      (.of_forall fun _ ↦ .of_forall fun y ↦ by
        rw [norm_indicator_eq_indicator_norm]; exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) y)
      hg_ball.norm ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hy)] with ε hε
    exact (indicator_of_notMem (by simp only [mem_closedBall, not_le]; exact hε.2) g).symm
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with ε hε
  rw [setIntegral_indicator isClosed_closedBall.measurableSet,
    inter_eq_right.mpr (closedBall_subset_ball hε.2)]

private theorem tendsto_setIntegral_diff_closedBall {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (x : EuclideanSpace ℝ (Fin n))
    (hg : IntegrableOn g S volume) :
    Tendsto (fun ε : ℝ ↦ ∫ y in S \ closedBall x ε, g y)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ y in S, g y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ y in S, (closedBall x ε)ᶜ.indicator g y)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ y in S, g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
      (.of_forall fun _ ↦
        hg.aestronglyMeasurable.indicator isClosed_closedBall.isOpen_compl.measurableSet)
      (.of_forall fun _ ↦ .of_forall fun y ↦ by
        rw [norm_indicator_eq_indicator_norm]; exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) y)
      hg.norm ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hy)] with ε hε
    exact (indicator_of_mem
      (by simp only [mem_compl_iff, mem_closedBall, not_le]; exact hε.2) g).symm
  exact hlim.congr fun _ ↦ by
    rw [setIntegral_indicator isClosed_closedBall.isOpen_compl.measurableSet, sdiff_eq]

private theorem truncated_diff_integral_eq_halfSpace_add {s : ℝ} (hs₀ : 0 < s) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWeightedLs s f)
    {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε₀ : 0 < ε) (hε_lt : ε < lam - x 0) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        (f x - f (hyperplaneReflect lam y)) /
          ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s))
      (leftHalfSpace n lam) volume ∧
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        (f x - f y) / ‖x - y‖ ^ ((n : ℝ) + 2 * s))
      (leftHalfSpace n lam \ closedBall x ε) volume ∧
    ∫ z in (closedBall x ε)ᶜ, (f x - f z) / ‖x - z‖ ^ ((n : ℝ) + 2 * s) =
      (∫ y in leftHalfSpace n lam \ closedBall x ε,
        ((f x - f y) / ‖x - y‖ ^ ((n : ℝ) + 2 * s) +
          (f x - f (hyperplaneReflect lam y)) /
            ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s))) +
      ∫ y in closedBall x ε,
        (f x - f (hyperplaneReflect lam y)) /
          ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set α : ℝ := (n : ℝ) + 2 * s
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (f x - f z) / ‖x - z‖ ^ α
  set R : Set (EuclideanSpace ℝ (Fin n)) := {z | lam < z 0}
  have hR_open : IsOpen R :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0)
  have hcb_sub : closedBall x ε ⊆ leftHalfSpace n lam := fun y hy ↦ by
    have h1 : |y 0 - x 0| ≤ ‖y - x‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
    have h2 : ‖y - x‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hy
    change y 0 < lam; linarith [le_abs_self (y 0 - x 0)]
  have hR_sub : R ⊆ (closedBall x ε)ᶜ := fun z hz hmem ↦ by
    have hzL : z 0 < lam := hcb_sub hmem; have hzR : lam < z 0 := hz; linarith
  have hint_c : IntegrableOn g (closedBall x ε)ᶜ volume := by
    simpa only [g, α, hfin] using integrableOn_diff_compl_closedBall hs₀ hf x hε₀
  have hint_L : IntegrableOn g (leftHalfSpace n lam \ closedBall x ε) volume :=
    hint_c.mono_set (sdiff_subset_compl (leftHalfSpace n lam) (closedBall x ε))
  have hint_R : IntegrableOn g R volume := hint_c.mono_set hR_sub
  have hint_refl : IntegrableOn (fun y ↦ g (hyperplaneReflect lam y))
      (leftHalfSpace n lam) volume := by
    have h1 := ((measurePreserving_hyperplaneReflect (n := n) lam).integrableOn_comp_preimage
      (measurableEmbedding_hyperplaneReflect lam)).mpr hint_R
    rwa [preimage_hyperplaneReflect_rightHalfSpace lam] at h1
  refine ⟨hint_refl, hint_L, ?_⟩
  have hae_set : (closedBall x ε)ᶜ =ᵐ[volume] ((leftHalfSpace n lam \ closedBall x ε) ∪ R) := by
    rw [ae_eq_set]; constructor
    · refine measure_mono_null (fun z hz ↦ ?_) (volume_hyperplane_eq_zero (n := n) lam)
      change z 0 = lam
      rcases lt_trichotomy (z 0) lam with hlt | heq | hgt
      · exact (hz.2 (Or.inl ⟨hlt, hz.1⟩)).elim
      · exact heq
      · exact (hz.2 (Or.inr hgt)).elim
    · refine measure_mono_null (fun z hz ↦ ?_) (measure_empty (μ := volume))
      rcases hz.1 with hL | hR
      · exact (hz.2 hL.2).elim
      · exact (hz.2 (hR_sub hR)).elim
  have hdisj_LR : Disjoint (leftHalfSpace n lam \ closedBall x ε) R :=
    disjoint_left.mpr fun z hL hR ↦ by
      have h1 : z 0 < lam := hL.1; have h2 : lam < z 0 := hR; linarith
  have hsplit_c : ∫ z in (closedBall x ε)ᶜ, g z =
      (∫ y in leftHalfSpace n lam \ closedBall x ε, g y) + ∫ z in R, g z := by
    rw [setIntegral_congr_set hae_set, setIntegral_union hdisj_LR hR_open.measurableSet
      hint_L hint_R]
  have hrefl_eq : ∫ z in R, g z = ∫ y in leftHalfSpace n lam, g (hyperplaneReflect lam y) := by
    have h1 := (measurePreserving_hyperplaneReflect (n := n) lam).setIntegral_preimage_emb
      (measurableEmbedding_hyperplaneReflect lam) g R
    rw [preimage_hyperplaneReflect_rightHalfSpace lam] at h1; exact h1.symm
  have hsplit_L : ∫ y in leftHalfSpace n lam, g (hyperplaneReflect lam y) =
      (∫ y in leftHalfSpace n lam \ closedBall x ε, g (hyperplaneReflect lam y)) +
        ∫ y in closedBall x ε, g (hyperplaneReflect lam y) := by
    conv_lhs => rw [← sdiff_union_of_subset hcb_sub]
    exact setIntegral_union disjoint_sdiff_self_left isClosed_closedBall.measurableSet
      (hint_refl.mono_set sdiff_subset) (hint_refl.mono_set hcb_sub)
  have hadd : (∫ y in leftHalfSpace n lam \ closedBall x ε, g y) +
      (∫ y in leftHalfSpace n lam \ closedBall x ε, g (hyperplaneReflect lam y)) =
      ∫ y in leftHalfSpace n lam \ closedBall x ε, (g y + g (hyperplaneReflect lam y)) :=
    (integral_add hint_L (hint_refl.mono_set sdiff_subset)).symm
  change ∫ z in (closedBall x ε)ᶜ, g z =
    (∫ y in leftHalfSpace n lam \ closedBall x ε, (g y + g (hyperplaneReflect lam y))) +
      ∫ y in closedBall x ε, g (hyperplaneReflect lam y)
  rw [hsplit_c, hrefl_eq, hsplit_L, ← add_assoc, hadd]

private theorem fracLaplacianPointwise_le_of_halfSpace_eventually {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (lam : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c11 : IsLocC11On u Ω) (hu_ls : MemWeightedLs s u)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    {F : ℝ → ℝ} {B : ℝ} (hF : Tendsto F (nhdsWithin 0 (Ioi 0)) (nhds B))
    (hev : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
      MeasureTheory.fractionalKernelConst n (2 * s) *
        ∫ y in leftHalfSpace n lam \ closedBall x ε,
          ((u x - u y) / ‖x - y‖ ^ ((n : ℝ) + 2 * s) +
            (u x - u (hyperplaneReflect lam y)) /
              ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) ≤ F ε) :
    fracLaplacianPointwise s u x ≤ B := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set α : ℝ := (n : ℝ) + 2 * s; set c : ℝ := MeasureTheory.fractionalKernelConst n (2 * s)
  have hd : 0 < lam - x 0 := sub_pos.mpr hx
  have hlim_L : Tendsto (fun ε : ℝ ↦ c * ∫ z in (closedBall x ε)ᶜ, (u x - u z) / ‖x - z‖ ^ α)
      (nhdsWithin 0 (Ioi 0)) (nhds (fracLaplacianPointwise s u x)) := by
    simpa only [c, α, hfin] using tendsto_cauchyPV_fracLaplacianPointwise hs₀ hs₁ hu_c11 hu_ls hxΩ
  have hrefl_int :=
    (truncated_diff_integral_eq_halfSpace_add hs₀ lam hu_ls (half_pos hd) (half_lt_self hd)).1
  have hlim_rem : Tendsto (fun ε : ℝ ↦
      c * ∫ y in closedBall x ε,
        (u x - u (hyperplaneReflect lam y)) / ‖x - hyperplaneReflect lam y‖ ^ α)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using (tendsto_setIntegral_closedBall_zero hrefl_int
      ((isOpen_leftHalfSpace lam).mem_nhds hx)).const_mul c
  refine le_of_tendsto_of_tendsto hlim_L (by simpa only [add_zero] using hF.add hlim_rem) ?_
  filter_upwards [Ioo_mem_nhdsGT hd, hev] with ε hε hle
  obtain ⟨_, _, hsplit⟩ := truncated_diff_integral_eq_halfSpace_add hs₀ lam hu_ls hε.1 hε.2
  change c * ∫ z in (closedBall x ε)ᶜ, (u x - u z) / ‖x - z‖ ^ α ≤ _
  rw [hsplit, mul_add]; exact add_le_add_left hle _

/-- Unified pointwise bound for the reflected difference-quotient sum with a set-localized
reflection tail over `S ⊆ leftHalfSpace n lam`. -/
private theorem fracLaplacianPointwise_le_const_mul_setIntegral_reflection_of_pt {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (lam K : ℝ) {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ leftHalfSpace n lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c11 : IsLocC11On u Ω) (hu_ls : MemWeightedLs s u)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    (hpt : ∀ y ∈ leftHalfSpace n lam, y ≠ x →
      (u x - u y) / ‖x - y‖ ^ ((n : ℝ) + 2 * s) +
        (u x - u (hyperplaneReflect lam y)) / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) ≤
      S.indicator (fun y ↦ K * (1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s))) y) :
    fracLaplacianPointwise s u x ≤
      K * MeasureTheory.fractionalKernelConst n (2 * s) *
        ∫ y in S, 1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) := by
  set α : ℝ := (n : ℝ) + 2 * s; set c : ℝ := MeasureTheory.fractionalKernelConst n (2 * s)
  have hc_pos : 0 < c := MeasureTheory.fractionalKernelConst_pos n (by linarith) (by linarith)
  set gK : EuclideanSpace ℝ (Fin n) → ℝ :=
    S.indicator (fun y ↦ K * (1 / ‖x - hyperplaneReflect lam y‖ ^ α))
  have hint_K : IntegrableOn gK (leftHalfSpace n lam) volume :=
    ((integrableOn_inv_norm_sub_hyperplaneReflect hs₀ lam hx).const_mul K).indicator hS_meas
  have hInt_eq : c * ∫ y in leftHalfSpace n lam, gK y =
      K * c * ∫ y in S, 1 / ‖x - hyperplaneReflect lam y‖ ^ α := by
    rw [setIntegral_indicator hS_meas, inter_eq_right.mpr hS_sub, integral_const_mul]; ring
  rw [← hInt_eq]
  refine fracLaplacianPointwise_le_of_halfSpace_eventually hs₀ hs₁ lam hu_c11 hu_ls hxΩ hx
    ((tendsto_setIntegral_diff_closedBall x hint_K).const_mul c) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with ε hε
  obtain ⟨hrefl_int, hint_L, _⟩ := truncated_diff_integral_eq_halfSpace_add hs₀ lam hu_ls hε.1 hε.2
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (hint_L.add (hrefl_int.mono_set sdiff_subset))
      (hint_K.mono_set sdiff_subset)
      ((measurableSet_leftHalfSpace lam).diff isClosed_closedBall.measurableSet) fun y hy ↦
        hpt y hy.1 fun heq ↦ hy.2 (heq ▸ mem_closedBall_self hε.1.le))
    hc_pos.le

/-- **Antisymmetric minimum principle upper bound**: if `w` is antisymmetric across `{x 0 = λ}`,
locally `C^{1,1}` near `x ∈ leftHalfSpace n lam`, in `L_s`, and attains its minimum over
`leftHalfSpace n lam` at `x`, then
`(-Δ)^s w(x) ≤ 2 c_{n, 2s} w(x) ∫_{leftHalfSpace n lam} 1 / ‖x - y^λ‖^{n + 2s} dy`. -/
theorem fracLaplacianPointwise_le_of_antisymm_min {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (lam : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_anti : ∀ y, w (hyperplaneReflect lam y) = -w y)
    (hw_c11 : IsLocC11On w Ω) (hw_ls : MemWeightedLs s w)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    (hmin : ∀ y ∈ leftHalfSpace n lam, w x ≤ w y) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s))
      (leftHalfSpace n lam) volume ∧
      fracLaplacianPointwise s w x ≤
        2 * MeasureTheory.fractionalKernelConst n (2 * s) * w x *
          ∫ y in leftHalfSpace n lam,
            1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) := by
  refine ⟨integrableOn_inv_norm_sub_hyperplaneReflect hs₀ lam hx, ?_⟩
  have hle := fracLaplacianPointwise_le_const_mul_setIntegral_reflection_of_pt hs₀ hs₁ lam
    (2 * w x) (measurableSet_leftHalfSpace lam) Subset.rfl hw_c11 hw_ls hxΩ hx fun y hy hne ↦ by
      rw [indicator_of_mem hy, hw_anti y, sub_neg_eq_add]
      have hK := (inv_rpow_hyperplaneReflect_le hs₀ hx hy hne).le
      have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmin y hy)) (sub_nonneg.mpr hK)
      have hid : (w x - w y) / ‖x - y‖ ^ ((n : ℝ) + 2 * s) +
          (w x + w y) / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) =
          (w x - w y) * (1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) -
            1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) +
            (2 * w x) * (1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) := by ring
      linarith
  linarith

/-- **Antisymmetric strong minimum principle (rigidity)**: if `w` is antisymmetric across
`{x 0 = λ}`, locally `C^{1,1}` near `x ∈ leftHalfSpace n lam`, in `L_s`, nonnegative on
`leftHalfSpace n lam`, and satisfies `w x = 0` and `(-Δ)^s w(x) = 0`, then `w = 0` a.e. -/
theorem ae_eq_zero_of_fracLaplacianPointwise_eq_zero_of_antisymm_nonneg {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (lam : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_anti : ∀ y, w (hyperplaneReflect lam y) = -w y)
    (hw_c11 : IsLocC11On w Ω) (hw_ls : MemWeightedLs s w)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    (hwx : w x = 0) (hnonneg : ∀ y ∈ leftHalfSpace n lam, 0 ≤ w y)
    (hzero : fracLaplacianPointwise s w x = 0) :
    ∀ᵐ y ∂volume, w y = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin
  set α : ℝ := (n : ℝ) + 2 * s; set c : ℝ := MeasureTheory.fractionalKernelConst n (2 * s)
  have hc_pos : 0 < c := MeasureTheory.fractionalKernelConst_pos n (by linarith) (by linarith)
  have hd : 0 < lam - x 0 := sub_pos.mpr hx
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ w y * (1 / ‖x - y‖ ^ α - 1 / ‖x - hyperplaneReflect lam y‖ ^ α)
  have hG_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      (w x - w y) / ‖x - y‖ ^ α +
        (w x - w (hyperplaneReflect lam y)) / ‖x - hyperplaneReflect lam y‖ ^ α = -G y := fun y ↦ by
    simp only [G, hwx, hw_anti y, zero_sub, sub_neg_eq_add]; ring
  have hG_nn : ∀ y ∈ leftHalfSpace n lam, y ≠ x → 0 ≤ G y := fun y hy hne ↦
    mul_nonneg (hnonneg y hy) (sub_nonneg.mpr (inv_rpow_hyperplaneReflect_le hs₀ hx hy hne).le)
  have hG_int : ∀ δ : ℝ, 0 < δ → δ < lam - x 0 →
      IntegrableOn G (leftHalfSpace n lam \ closedBall x δ) volume := fun δ hδ₀ hδ₁ ↦ by
    obtain ⟨hrefl_int, hint_L, _⟩ := truncated_diff_integral_eq_halfSpace_add hs₀ lam hw_ls hδ₀ hδ₁
    exact ((hint_L.add (hrefl_int.mono_set sdiff_subset)).neg).congr_fun
      (fun y _ ↦ by
        change -((w x - w y) / ‖x - y‖ ^ α +
          (w x - w (hyperplaneReflect lam y)) / ‖x - hyperplaneReflect lam y‖ ^ α) = G y
        rw [hG_eq y, neg_neg])
      ((measurableSet_leftHalfSpace lam).diff isClosed_closedBall.measurableSet)
  have hae_delta : ∀ δ : ℝ, 0 < δ → δ < lam - x 0 →
      ∀ᵐ y ∂(volume.restrict (leftHalfSpace n lam \ closedBall x δ)), w y = 0 := fun δ hδ₀ hδ₁ ↦ by
    have hle_0 : 0 ≤ -c * ∫ y in leftHalfSpace n lam \ closedBall x δ, G y := by
      rw [← hzero]
      refine fracLaplacianPointwise_le_of_halfSpace_eventually hs₀ hs₁ lam hw_c11 hw_ls hxΩ hx
        tendsto_const_nhds ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
      have hmono := setIntegral_mono_set (hG_int ε hε.1 (hε.2.trans hδ₁))
        ((ae_restrict_iff' ((measurableSet_leftHalfSpace lam).diff
          isClosed_closedBall.measurableSet)).mpr (.of_forall fun y hy ↦
            hG_nn y hy.1 fun heq ↦ hy.2 (heq ▸ mem_closedBall_self hε.1.le)))
        (sdiff_subset_sdiff_right (closedBall_subset_closedBall hε.2.le)).eventuallySubset
      have hneg_eq : ∫ y in leftHalfSpace n lam \ closedBall x ε,
          ((w x - w y) / ‖x - y‖ ^ α +
            (w x - w (hyperplaneReflect lam y)) / ‖x - hyperplaneReflect lam y‖ ^ α) =
          -(∫ y in leftHalfSpace n lam \ closedBall x ε, G y) := by
        rw [← integral_neg]
        exact setIntegral_congr_fun ((measurableSet_leftHalfSpace lam).diff
          isClosed_closedBall.measurableSet) fun y _ ↦ hG_eq y
      change c * ∫ y in leftHalfSpace n lam \ closedBall x ε, _ ≤ _; rw [hneg_eq]; nlinarith
    have hG_nn_δ : ∀ y ∈ leftHalfSpace n lam \ closedBall x δ, 0 ≤ G y := fun y hy ↦
      hG_nn y hy.1 fun heq ↦ hy.2 (heq ▸ mem_closedBall_self hδ₀.le)
    have hint_eq0 : ∫ y in leftHalfSpace n lam \ closedBall x δ, G y = 0 := by
      have hge0 := setIntegral_nonneg (μ := volume)
        ((measurableSet_leftHalfSpace lam).diff isClosed_closedBall.measurableSet) hG_nn_δ
      nlinarith
    have hG_ae0 := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' ((measurableSet_leftHalfSpace lam).diff
        isClosed_closedBall.measurableSet)).mpr (.of_forall hG_nn_δ))
      (hG_int δ hδ₀ hδ₁)).mp hint_eq0
    filter_upwards [hG_ae0, ae_restrict_mem ((measurableSet_leftHalfSpace lam).diff
      isClosed_closedBall.measurableSet)] with y hy0 hy_mem
    have hne : y ≠ x := fun heq ↦ hy_mem.2 (heq ▸ mem_closedBall_self hδ₀.le)
    exact (mul_eq_zero.mp hy0).resolve_right
      (sub_pos.mpr (inv_rpow_hyperplaneReflect_le hs₀ hx hy_mem.1 hne)).ne'
  have hae_left : ∀ᵐ y ∂volume, y ∈ leftHalfSpace n lam → w y = 0 := by
    have hcount : ∀ᵐ y ∂volume, ∀ k : ℕ,
        y ∈ leftHalfSpace n lam \ closedBall x ((lam - x 0) / ((k : ℝ) + 2)) → w y = 0 := by
      rw [ae_all_iff]; intro k
      exact (ae_restrict_iff' ((measurableSet_leftHalfSpace lam).diff
        isClosed_closedBall.measurableSet)).mp
        (hae_delta _ (by positivity) (div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    filter_upwards [hcount, compl_mem_ae_iff.mpr (measure_singleton x)] with y hy hne hyL
    obtain ⟨k, hk⟩ := exists_nat_gt ((lam - x 0) / dist y x)
    have hnot : y ∉ closedBall x ((lam - x 0) / ((k : ℝ) + 2)) := by
      rw [mem_closedBall, not_le, div_lt_iff₀ (by positivity)]
      have h1 : (lam - x 0) / dist y x < (k : ℝ) + 2 := lt_trans hk (by linarith)
      rwa [div_lt_iff₀ (dist_pos.mpr hne), mul_comm] at h1
    exact hy k ⟨hyL, hnot⟩
  have hae_right : ∀ᵐ y ∂volume, lam < y 0 → w y = 0 := by
    filter_upwards [(measurePreserving_hyperplaneReflect (n := n) lam).quasiMeasurePreserving.ae
      hae_left] with y hy hgt
    have h0 := hy (show 2 * lam - y 0 < lam by linarith)
    rw [hw_anti y, neg_eq_zero] at h0; exact h0
  have hae_hyp : ∀ᵐ (y : EuclideanSpace ℝ (Fin n)) ∂volume, y 0 ≠ lam :=
    compl_mem_ae_iff.mpr (volume_hyperplane_eq_zero (n := n) lam)
  filter_upwards [hae_left, hae_right, hae_hyp] with y hL hR hne
  rcases lt_trichotomy (y 0) lam with hlt | heq | hgt
  · exact hL hlt
  · exact (hne heq).elim
  · exact hR hgt

/-- **Antisymmetric minimum principle with positive region deficit**: if `w` is antisymmetric across
`{x 0 = λ}`, locally `C^{1,1}` near `x ∈ leftHalfSpace n lam`, in `L_s`, satisfies `w x ≤ 0`,
attains its minimum over `leftHalfSpace n lam` at `x`, and satisfies `c₀ ≤ w y` on a measurable
subset `D ⊆ leftHalfSpace n lam` separated from `x`, then
`(-Δ)^s w(x) ≤ -c_{n, 2s} c₀ ∫_D (1 / ‖x - y‖^{n + 2s} - 1 / ‖x - y^λ‖^{n + 2s}) dy`. -/
theorem fracLaplacianPointwise_le_of_antisymm_min_with_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (lam : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_anti : ∀ y, w (hyperplaneReflect lam y) = -w y)
    (hw_c11 : IsLocC11On w Ω) (hw_ls : MemWeightedLs s w)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    (hmin : ∀ y ∈ leftHalfSpace n lam, w x ≤ w y) (hwx : w x ≤ 0)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_meas : MeasurableSet D)
    (hD_sub : D ⊆ leftHalfSpace n lam) (hD_disj : ∃ r > 0, Disjoint (ball x r) D)
    {c₀ : ℝ} (hD_ge : ∀ y ∈ D, c₀ ≤ w y) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) -
          1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) D volume ∧
      fracLaplacianPointwise s w x ≤
        -MeasureTheory.fractionalKernelConst n (2 * s) * c₀ *
          ∫ y in D, (1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) -
            1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set α : ℝ := (n : ℝ) + 2 * s; set c : ℝ := MeasureTheory.fractionalKernelConst n (2 * s)
  have hc_pos : 0 < c := MeasureTheory.fractionalKernelConst_pos n (by linarith) (by linarith)
  obtain ⟨r, hr, hdisj⟩ := hD_disj
  have hext_K1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x - y‖ ^ α)
      (ball x r)ᶜ volume := by
    simpa only [α, hfin] using integrableOn_exterior_fracKernel hs₀ isOpen_ball
      (memWeightedLs_const (E := EuclideanSpace ℝ (Fin n)) hs₀ 1) (mem_ball_self hr)
  have hint_diff : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      1 / ‖x - y‖ ^ α - 1 / ‖x - hyperplaneReflect lam y‖ ^ α) D volume :=
    (hext_K1.mono_set hdisj.subset_compl_left).sub
      ((integrableOn_inv_norm_sub_hyperplaneReflect hs₀ lam hx).mono_set hD_sub)
  refine ⟨hint_diff, ?_⟩
  refine fracLaplacianPointwise_le_of_halfSpace_eventually hs₀ hs₁ lam hw_c11 hw_ls hxΩ hx
    tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hx) (half_pos hr))] with ε hε
  have hε_lt_d : ε < lam - x 0 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hε_lt_r : ε < r := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (half_lt_self hr).le)
  obtain ⟨hrefl_int, hint_L, _⟩ :=
    truncated_diff_integral_eq_halfSpace_add hs₀ lam hw_ls hε.1 hε_lt_d
  have hD_sub_ε : D ⊆ leftHalfSpace n lam \ closedBall x ε := fun y hy ↦
    ⟨hD_sub hy, fun hcb ↦ hdisj.le_bot ⟨closedBall_subset_ball hε_lt_r hcb, hy⟩⟩
  set S_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (w x - w y) / ‖x - y‖ ^ α +
      (w x - w (hyperplaneReflect lam y)) / ‖x - hyperplaneReflect lam y‖ ^ α
  have hint_S : IntegrableOn S_fn (leftHalfSpace n lam \ closedBall x ε) volume :=
    hint_L.add (hrefl_int.mono_set sdiff_subset)
  have hS_bound : ∀ y ∈ leftHalfSpace n lam, y ≠ x → ∀ b : ℝ, b ≤ w y →
      S_fn y ≤ (w x - b) * (1 / ‖x - y‖ ^ α - 1 / ‖x - hyperplaneReflect lam y‖ ^ α) :=
    fun y hy hne b hb ↦ by
      dsimp only [S_fn]; rw [hw_anti y, sub_neg_eq_add]
      have hK_le := (inv_rpow_hyperplaneReflect_le hs₀ hx hy hne).le
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith : w x - w y ≤ w x - b) (sub_nonneg.mpr hK_le)
      have h2 : (2 * w x) * (1 / ‖x - hyperplaneReflect lam y‖ ^ α) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hid : (w x - w y) / ‖x - y‖ ^ α + (w x + w y) / ‖x - hyperplaneReflect lam y‖ ^ α =
          (w x - w y) * (1 / ‖x - y‖ ^ α - 1 / ‖x - hyperplaneReflect lam y‖ ^ α) +
            (2 * w x) * (1 / ‖x - hyperplaneReflect lam y‖ ^ α) := by ring
      linarith
  have hdrop : ∫ y in leftHalfSpace n lam \ closedBall x ε, S_fn y ≤ ∫ y in D, S_fn y := by
    have hneg_mono : ∫ y in D, -S_fn y ≤ ∫ y in leftHalfSpace n lam \ closedBall x ε, -S_fn y :=
      setIntegral_mono_set hint_S.neg
        ((ae_restrict_iff' ((measurableSet_leftHalfSpace lam).diff
          isClosed_closedBall.measurableSet)).mpr (.of_forall fun y hy ↦ by
            have hle := hS_bound y hy.1 (fun heq ↦ hy.2 (heq ▸ mem_closedBall_self hε.1.le))
              (w x) (hmin y hy.1)
            rw [sub_self, zero_mul] at hle; exact neg_nonneg.mpr hle))
        hD_sub_ε.eventuallySubset
    rw [integral_neg, integral_neg] at hneg_mono; linarith
  have hD_int : ∫ y in D, S_fn y ≤
      (-c₀) * ∫ y in D, (1 / ‖x - y‖ ^ α - 1 / ‖x - hyperplaneReflect lam y‖ ^ α) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_S.mono_set hD_sub_ε) (hint_diff.const_mul (-c₀)) hD_meas
      fun y hy ↦ ?_
    have hne : y ≠ x := fun heq ↦ hdisj.le_bot ⟨heq ▸ mem_ball_self hr, hy⟩
    have hK_le := (inv_rpow_hyperplaneReflect_le hs₀ hx (hD_sub hy) hne).le
    have h1 := hS_bound y (hD_sub hy) hne c₀ (hD_ge y hy)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : w x - c₀ ≤ -c₀) (sub_nonneg.mpr hK_le)
    linarith
  calc c * ∫ y in leftHalfSpace n lam \ closedBall x ε, S_fn y
      ≤ c * ∫ y in D, S_fn y := mul_le_mul_of_nonneg_left hdrop hc_pos.le
    _ ≤ c * ((-c₀) * ∫ y in D, (1 / ‖x - y‖ ^ α - 1 / ‖x - hyperplaneReflect lam y‖ ^ α)) :=
        mul_le_mul_of_nonneg_left hD_int hc_pos.le
    _ = -c * c₀ * ∫ y in D, (1 / ‖x - y‖ ^ α - 1 / ‖x - hyperplaneReflect lam y‖ ^ α) := by ring

/-- **Localized weighted antisymmetric ratio minimum principle**: if `w` is antisymmetric across
`{x 0 = λ}`, `h > 0` everywhere, `a ≤ h y + h (y^λ)` on a measurable subset
`S ⊆ leftHalfSpace n lam`, both `w` and `h` belong to `C^{1,1}_{\mathrm{loc}}(Ω) ∩ L_s`, and
`w / h` attains a nonpositive minimum over `leftHalfSpace n lam` at `x ∈ Ω ∩ leftHalfSpace n lam`,
then `(-Δ)^s w(x) ≤ (w x / h x) (-Δ)^s h(x) + a c_{n, 2s} (w x / h x) ∫_S ‖x - y^λ‖^{-(n + 2s)}`. -/
theorem fracLaplacianPointwise_le_mul_add_setIntegral_of_antisymm_div_min {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (lam a : ℝ) {Ω S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ leftHalfSpace n lam)
    {w h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_anti : ∀ y, w (hyperplaneReflect lam y) = -w y)
    (hh_pos : ∀ y, 0 < h y)
    (hh_lb : ∀ y ∈ S, a ≤ h y + h (hyperplaneReflect lam y))
    (hw_c11 : IsLocC11On w Ω) (hw_ls : MemWeightedLs s w)
    (hh_c11 : IsLocC11On h Ω) (hh_ls : MemWeightedLs s h)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    (hm_nonpos : w x / h x ≤ 0) (hmin : ∀ y ∈ leftHalfSpace n lam, w x / h x ≤ w y / h y) :
    fracLaplacianPointwise s w x ≤
      (w x / h x) * fracLaplacianPointwise s h x +
        a * MeasureTheory.fractionalKernelConst n (2 * s) * (w x / h x) *
          ∫ y in S,
            1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) := by
  set m : ℝ := w x / h x; set u : EuclideanSpace ℝ (Fin n) → ℝ := w - fun y ↦ m * h y
  have hu_x : u x = 0 := by simp [u, m, div_mul_cancel₀ _ (hh_pos x).ne']
  have hint_w := integrable_second_diff_of_isLocC11On hs₀ hs₁ hw_c11 hw_ls hxΩ
  have hint_h := integrable_second_diff_of_isLocC11On hs₀ hs₁ hh_c11 hh_ls hxΩ
  have hint_mh : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (m * h (x + z) + m * h (x - z) - 2 * (m * h x)) /
        ‖z‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 2 * s)) volume :=
    (hint_h.const_mul m).congr (.of_forall fun _ ↦ by ring)
  have hu_lap : fracLaplacianPointwise s u x =
      fracLaplacianPointwise s w x - m * fracLaplacianPointwise s h x := by
    rw [show u = w - (fun y ↦ m * h y) from rfl,
      fracLaplacianPointwise_sub hint_w hint_mh, fracLaplacianPointwise_const_mul]
  have hle := fracLaplacianPointwise_le_const_mul_setIntegral_reflection_of_pt hs₀ hs₁ lam (a * m)
    hS_meas hS_sub (hw_c11.sub (hh_c11.const_mul m)) (hw_ls.sub (hh_ls.smul m)) hxΩ hx
    fun y hy hne ↦ by
      have huy_nn : 0 ≤ w y - m * h y := by
        have hmul := (le_div_iff₀ (hh_pos y)).mp (hmin y hy); linarith
      have hK_le := (inv_rpow_hyperplaneReflect_le hs₀ hx hy hne).le
      have h1 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr huy_nn) (sub_nonneg.mpr hK_le)
      have h2 : m * (h y + h (hyperplaneReflect lam y)) *
          (1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) ≤
          S.indicator (fun y ↦ (a * m) *
            (1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s))) y := by
        by_cases hyS : y ∈ S
        · rw [indicator_of_mem hyS]
          exact mul_le_mul_of_nonneg_right (by nlinarith [hh_lb y hyS]) (by positivity)
        · rw [indicator_of_notMem hyS]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hm_nonpos
              (add_pos (hh_pos y) (hh_pos (hyperplaneReflect lam y))).le)
            (by positivity)
      have hid : (u x - u y) / ‖x - y‖ ^ ((n : ℝ) + 2 * s) +
          (u x - u (hyperplaneReflect lam y)) /
            ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) =
          -(w y - m * h y) * (1 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) -
            1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) +
            m * (h y + h (hyperplaneReflect lam y)) *
              (1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)) := by
        simp only [u, hu_x, Pi.sub_apply, hw_anti y, zero_sub]; ring
      linarith
  linarith

/-- **Weighted antisymmetric ratio minimum principle**: if `w` is antisymmetric across `{x 0 = λ}`,
`h > 0` everywhere, both `w` and `h` belong to `C^{1,1}_{\mathrm{loc}}(Ω) ∩ L_s`, and `w / h`
attains a nonpositive minimum over `leftHalfSpace n lam` at `x ∈ Ω ∩ leftHalfSpace n lam`, then
`(-Δ)^s w(x) ≤ (w x / h x) * (-Δ)^s h(x)`. -/
theorem fracLaplacianPointwise_le_mul_of_antisymm_div_min {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (lam : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))} {w h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_anti : ∀ y, w (hyperplaneReflect lam y) = -w y) (hh_pos : ∀ y, 0 < h y)
    (hw_c11 : IsLocC11On w Ω) (hw_ls : MemWeightedLs s w)
    (hh_c11 : IsLocC11On h Ω) (hh_ls : MemWeightedLs s h)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    (hm_nonpos : w x / h x ≤ 0) (hmin : ∀ y ∈ leftHalfSpace n lam, w x / h x ≤ w y / h y) :
    fracLaplacianPointwise s w x ≤ (w x / h x) * fracLaplacianPointwise s h x := by
  have haux := fracLaplacianPointwise_le_mul_add_setIntegral_of_antisymm_div_min hs₀ hs₁ lam 0
    MeasurableSet.empty (empty_subset _) hw_anti hh_pos (fun _ hy ↦ False.elim hy)
    hw_c11 hw_ls hh_c11 hh_ls hxΩ hx hm_nonpos hmin
  simpa only [zero_mul, setIntegral_empty, mul_zero, add_zero] using haux

/-- **Sharpened weighted antisymmetric ratio minimum principle**: when `1 ≤ h y` everywhere in
addition to the hypotheses of `fracLaplacianPointwise_le_mul_of_antisymm_div_min`, the reflected
half-space tail term `2 c_{n, 2s} (w x / h x) ∫_{leftHalfSpace n lam} 1 / ‖x - y^λ‖^{n + 2s} dy`
is retained on the right-hand side. -/
theorem fracLaplacianPointwise_le_mul_add_of_antisymm_div_min {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (lam : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))} {w h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_anti : ∀ y, w (hyperplaneReflect lam y) = -w y) (hh_one : ∀ y, 1 ≤ h y)
    (hw_c11 : IsLocC11On w Ω) (hw_ls : MemWeightedLs s w)
    (hh_c11 : IsLocC11On h Ω) (hh_ls : MemWeightedLs s h)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : x ∈ leftHalfSpace n lam)
    (hm_nonpos : w x / h x ≤ 0) (hmin : ∀ y ∈ leftHalfSpace n lam, w x / h x ≤ w y / h y) :
    fracLaplacianPointwise s w x ≤
      (w x / h x) * fracLaplacianPointwise s h x +
        2 * MeasureTheory.fractionalKernelConst n (2 * s) * (w x / h x) *
          ∫ y in leftHalfSpace n lam,
            1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) :=
  fracLaplacianPointwise_le_mul_add_setIntegral_of_antisymm_div_min hs₀ hs₁ lam 2
    (measurableSet_leftHalfSpace lam) Subset.rfl hw_anti
    (fun y ↦ lt_of_lt_of_le zero_lt_one (hh_one y))
    (fun y _ ↦ by linarith [hh_one y, hh_one (hyperplaneReflect lam y)])
    hw_c11 hw_ls hh_c11 hh_ls hxΩ hx hm_nonpos hmin

end HyperplaneReflection

section HalfSpaceReflectionScaling

variable {n : ℕ} [NeZero n]

/-- Strict positivity of the half-space reflection integral
`∫ y in leftHalfSpace n lam, 1 / ‖x - hyperplaneReflect lam y‖ ^ (n + 2s)` for `s > 0` and
`x 0 < lam`. -/
theorem integral_inv_norm_sub_hyperplaneReflect_pos {s : ℝ} (hs₀ : 0 < s) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x 0 < lam) :
    0 < ∫ y in leftHalfSpace n lam,
      1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ 1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s)
  have hint := integrableOn_inv_norm_sub_hyperplaneReflect hs₀ lam hx
  have hf_pos : ∀ y ∈ leftHalfSpace n lam, 0 < f y := fun y hy ↦
    div_pos zero_lt_one (Real.rpow_pos_of_pos
      (lt_trans (sub_pos.mpr hx) (sub_lt_norm_sub_hyperplaneReflect hx hy)) _)
  have hf_nn : 0 ≤ᵐ[volume.restrict (leftHalfSpace n lam)] f :=
    (ae_restrict_iff' (measurableSet_leftHalfSpace lam)).mpr
      (.of_forall fun y hy ↦ (hf_pos y hy).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nn hint]
  have hsupp : Function.support f ∩ leftHalfSpace n lam = leftHalfSpace n lam := by
    ext y; exact ⟨fun h ↦ h.2, fun hy ↦ ⟨(hf_pos y hy).ne', hy⟩⟩
  rw [hsupp]
  exact (isOpen_leftHalfSpace lam).measure_pos volume ⟨x, hx⟩

/-- **Exact scaling of the half-space reflection integral**: for `[NeZero n]` and `s > 0`, there
exists `C > 0` (depending only on `n` and `s`) such that for all `lam : ℝ` and all `x` with
`x 0 < lam`, the half-space reflection integral equals `C * (lam - x 0) ^ (-2 * s)`. -/
theorem exists_const_integral_inv_norm_sub_hyperplaneReflect {s : ℝ} (hs₀ : 0 < s) :
    ∃ C > 0, ∀ (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)), x 0 < lam →
      ∫ y in leftHalfSpace n lam,
          1 / ‖x - hyperplaneReflect lam y‖ ^ ((n : ℝ) + 2 * s) =
        C * (lam - x 0) ^ (-2 * s) := by
  set α : ℝ := (n : ℝ) + 2 * s
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he0_neg : (-e₀) 0 < 0 := by simp [e₀]
  set C : ℝ := ∫ z in leftHalfSpace n 0, 1 / ‖(-e₀) - hyperplaneReflect 0 z‖ ^ α
  refine ⟨C, integral_inv_norm_sub_hyperplaneReflect_pos hs₀ 0 he0_neg, fun lam x hx ↦ ?_⟩
  set d : ℝ := lam - x 0; have hd : 0 < d := sub_pos.mpr hx
  set p : EuclideanSpace ℝ (Fin n) := x + d • e₀
  have hp0 : p 0 = lam := by
    simp only [p, e₀, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]; ring
  have hx_eq : x = p + d • (-e₀) := by simp only [p, smul_neg, add_neg_cancel_right]
  have hrefl_aff : ∀ z : EuclideanSpace ℝ (Fin n),
      hyperplaneReflect lam (p + d • z) = p + d • hyperplaneReflect 0 z := fun z ↦ by
    ext i; by_cases hi : i = 0
    · subst hi; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hyperplaneReflect_apply,
        ↓reduceIte, hp0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hyperplaneReflect_apply, hi,
        ↓reduceIte]
  have hpre_add : (fun w : EuclideanSpace ℝ (Fin n) ↦ p + w) ⁻¹' leftHalfSpace n lam =
      leftHalfSpace n 0 := by
    ext w; simp only [mem_preimage, mem_leftHalfSpace_iff, PiLp.add_apply, hp0]
    constructor <;> intro h <;> linarith
  have hsmul_set : d • leftHalfSpace n 0 = leftHalfSpace n 0 := by
    ext w; rw [mem_smul_set_iff_inv_smul_mem₀ hd.ne', mem_leftHalfSpace_iff, mem_leftHalfSpace_iff,
      PiLp.smul_apply, smul_eq_mul]
    exact ⟨fun h ↦ by nlinarith [inv_pos.mpr hd], fun h ↦ mul_neg_of_pos_of_neg (inv_pos.mpr hd) h⟩
  have hstep1 : ∫ y in leftHalfSpace n lam, 1 / ‖x - hyperplaneReflect lam y‖ ^ α =
      ∫ w in leftHalfSpace n 0, 1 / ‖x - hyperplaneReflect lam (p + w)‖ ^ α := by
    have h1 := (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) p)
      |>.setIntegral_preimage_emb (MeasurableEquiv.addLeft p).measurableEmbedding
        (fun y ↦ 1 / ‖x - hyperplaneReflect lam y‖ ^ α) (leftHalfSpace n lam)
    rw [hpre_add] at h1; exact h1.symm
  have hstep2 : ∫ w in leftHalfSpace n 0, 1 / ‖x - hyperplaneReflect lam (p + w)‖ ^ α =
      d ^ n * ∫ z in leftHalfSpace n 0, 1 / ‖x - hyperplaneReflect lam (p + d • z)‖ ^ α := by
    have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun w ↦ 1 / ‖x - hyperplaneReflect lam (p + w)‖ ^ α) (leftHalfSpace n 0) hd
    rw [hsmul_set, finrank_euclideanSpace_fin, smul_eq_mul] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hd.ne'), one_mul]
  have hstep3 : ∫ z in leftHalfSpace n 0, 1 / ‖x - hyperplaneReflect lam (p + d • z)‖ ^ α =
      d ^ (-α) * C := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_leftHalfSpace 0) fun z _ ↦ ?_
    rw [hrefl_aff z, hx_eq,
      show (p + d • (-e₀)) - (p + d • hyperplaneReflect 0 z) =
        d • ((-e₀) - hyperplaneReflect 0 z) by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hd.le, Real.mul_rpow hd.le (norm_nonneg _),
      Real.rpow_neg hd.le]; ring
  rw [hstep1, hstep2, hstep3]
  have hpow : d ^ n * d ^ (-α) = d ^ (-2 * s) := by
    rw [← Real.rpow_natCast d n, ← Real.rpow_add hd]; congr 1; dsimp only [α]; ring
  calc d ^ n * (d ^ (-α) * C) = C * (d ^ n * d ^ (-α)) := by ring
    _ = C * d ^ (-2 * s) := by rw [hpow]

end HalfSpaceReflectionScaling

end MeasureTheory
