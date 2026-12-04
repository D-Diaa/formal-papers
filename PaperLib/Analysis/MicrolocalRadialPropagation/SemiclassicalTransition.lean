module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalBracket
public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalPullback

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local $C_b^\infty$ Chart-Transition Extensions on Manifolds with Boundary

This module constructs global $C_b^\infty$-diffeomorphisms on $\mathbb{R}^{n+1}$ extending
logarithmic chart transitions around every overlap point (interior or boundary) of an
`AdaptedAtlas`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.AdaptedAtlas.exists_local_transition_globalCbDiff`: around every
  overlap point $x_0 \in U_i \cap U_j$ (interior or boundary), there is an open neighborhood
  $U \subseteq U_i \cap U_j$ and a global $C_b^\infty$-diffeomorphism
  $\Phi : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$ agreeing with the logarithmic chart transition on
  $U$.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology SchwartzMap RealInnerProductSpace
open MeasureTheory Real FourierTransform Set Filter Finset

universe u

namespace Microlocal

namespace SemiclassicalAnalysis

section SmoothCutoffs

private abbrev e0Vec (n : ℕ) : TauCeti.CoordinateSpace (n + 1) :=
  EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

private lemma norm_e0Vec (n : ℕ) : ‖e0Vec n‖ = 1 := by simp [e0Vec]

private lemma e0Vec_apply_zero (n : ℕ) : e0Vec n 0 = 1 := by simp [e0Vec, EuclideanSpace.single]

private lemma e0Vec_apply_succ (n : ℕ) (k : Fin n) : e0Vec n k.succ = 0 := by
  simp [e0Vec, EuclideanSpace.single, Fin.succ_ne_zero]

private lemma isOpen_range_pos (n : ℕ) :
    IsOpen {z : TauCeti.CoordinateSpace (n + 1) | 0 < z 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous

private lemma range_pos_subset_range (n : ℕ) :
    {z : TauCeti.CoordinateSpace (n + 1) | 0 < z 0} ⊆ Set.range (𝓡∂ (n + 1)) := fun z hz ↦ by
  rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show 0 < z 0 from hz)

private def negStep (s : ℝ) : ℝ := Real.smoothTransition (-s)

private lemma negStep_eq_one {s : ℝ} (hs : s ≤ -1) : negStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma negStep_eq_zero {s : ℝ} (hs : 0 ≤ s) : negStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma negStep_nonneg (s : ℝ) : 0 ≤ negStep s := Real.smoothTransition.nonneg (-s)

private lemma negStep_le_one (s : ℝ) : negStep s ≤ 1 := Real.smoothTransition.le_one (-s)

private lemma contDiff_negStep : ContDiff ℝ ∞ negStep :=
  Real.smoothTransition.contDiff.comp contDiff_neg

private lemma iteratedFDeriv_negStep_eq_zero {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs : s ∉ Set.Icc (-1 : ℝ) 0) : iteratedFDeriv ℝ k negStep s = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hcases : s < -1 ∨ 0 < s := by
    by_contra h; exact hs ⟨by linarith [(not_or.mp h).1], by linarith [(not_or.mp h).2]⟩
  rcases hcases with hlt | hgt
  · have hev : negStep =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht; exact negStep_eq_one ht.le
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne hk0]; rfl
  · have hev : negStep =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht; exact negStep_eq_zero ht.le
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne hk0]; rfl

private lemma exists_bound_iteratedFDeriv_negStep (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖iteratedFDeriv ℝ k negStep s‖ ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun s ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (negStep_nonneg s)]
    exact negStep_le_one s
  · have hcont : Continuous (fun s : ℝ ↦ ‖iteratedFDeriv ℝ k negStep s‖) :=
      (contDiff_negStep.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
    by_cases hs : s ∈ Set.Icc (-1 : ℝ) 0
    · have hb := hC s hs
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
    · rw [iteratedFDeriv_negStep_eq_zero hk hs, norm_zero]
      exact le_max_right _ _

private def radialBump {d : ℕ} (x : TauCeti.CoordinateSpace d) : ℝ :=
  Real.smoothTransition ((4 / 3 : ℝ) * (1 - ‖x‖ ^ 2))

private lemma radialBump_eq_one {d : ℕ} {x : TauCeti.CoordinateSpace d}
    (hx : ‖x‖ ≤ 1 / 2) : radialBump x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hsq : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
  linarith

private lemma radialBump_eq_zero {d : ℕ} {x : TauCeti.CoordinateSpace d}
    (hx : 1 ≤ ‖x‖) : radialBump x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hsq : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  linarith

private lemma radialBump_nonneg {d : ℕ} (x : TauCeti.CoordinateSpace d) : 0 ≤ radialBump x :=
  Real.smoothTransition.nonneg _

private lemma radialBump_le_one {d : ℕ} (x : TauCeti.CoordinateSpace d) : radialBump x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma contDiff_radialBump (d : ℕ) :
    ContDiff ℝ ∞ (radialBump (d := d)) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

private lemma iteratedFDeriv_radialBump_eq_zero {d : ℕ} (k : ℕ)
    {x : TauCeti.CoordinateSpace d} (hx : 1 < ‖x‖) :
    iteratedFDeriv ℝ k radialBump x = 0 := by
  have hev : radialBump =ᶠ[𝓝 x] fun _ : TauCeti.CoordinateSpace d ↦ (0 : ℝ) := by
    have hopen : IsOpen {y : TauCeti.CoordinateSpace d | 1 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact radialBump_eq_zero (le_of_lt hy)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext; simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']; rfl

private lemma exists_bound_iteratedFDeriv_radialBump (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : TauCeti.CoordinateSpace d, ‖iteratedFDeriv ℝ k radialBump x‖ ≤ C := by
  have hcont : Continuous (fun x : TauCeti.CoordinateSpace d ↦
      ‖iteratedFDeriv ℝ k radialBump x‖) :=
    ((contDiff_radialBump d).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : TauCeti.CoordinateSpace d) 1).exists_bound_of_continuousOn
      hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have hb := hC x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  · rw [iteratedFDeriv_radialBump_eq_zero k (lt_of_not_ge hx), norm_zero]
    exact le_max_right _ _

private lemma exists_bound_iteratedFDeriv_comp_affine {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} (hg : ContDiff ℝ ∞ g)
    (hbd : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : F, ‖iteratedFDeriv ℝ j g y‖ ≤ C)
    (L : E →L[ℝ] F) (b : F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ k (fun x ↦ g (L x + b)) x‖ ≤ C := by
  obtain ⟨Cg, hCg_nn, hCg⟩ := hbd k
  refine ⟨Cg * ‖L‖ ^ k, by positivity, fun x ↦ ?_⟩
  have h1 : iteratedFDeriv ℝ k (fun x ↦ g (L x + b)) x =
      (iteratedFDeriv ℝ k (fun y ↦ g (y + b)) (L x)).compContinuousLinearMap fun _ ↦ L :=
    L.iteratedFDeriv_comp_right (hg.comp (contDiff_id.add contDiff_const)) x
      (by exact_mod_cast le_top)
  rw [h1, iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hCg _) (pow_nonneg (norm_nonneg L) k)

private lemma exists_bound_iteratedFDeriv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hbf : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ C)
    (hbg : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ j g x‖ ≤ C) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖iteratedFDeriv ℝ k (fun x ↦ f x * g x) x‖ ≤ C := by
  choose Cf hCf_nn hCf using hbf
  choose Cg hCg_nn hCg using hbg
  refine ⟨∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * Cf m * Cg (k - m),
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf_nn m)) (hCg_nn (k - m)), fun x ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hch : (0 : ℝ) ≤ (k.choose m : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hCf m x) hch) (hCg (k - m) x) (norm_nonneg _)
    (mul_nonneg hch (hCf_nn m))

private def projZeroCLM (n : ℕ) :
    TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight (e0Vec n)

private def projTangCLM (n : ℕ) :
    TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
  ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace (n + 1)) - projZeroCLM n

private lemma projZeroCLM_apply_zero (n : ℕ) (z : TauCeti.CoordinateSpace (n + 1)) :
    projZeroCLM n z 0 = z 0 := by simp [projZeroCLM]

private lemma projZeroCLM_apply_succ (n : ℕ) (z : TauCeti.CoordinateSpace (n + 1))
    (j : Fin n) : projZeroCLM n z j.succ = 0 := by simp [projZeroCLM]

private lemma projTangCLM_apply_zero (n : ℕ) (z : TauCeti.CoordinateSpace (n + 1)) :
    projTangCLM n z 0 = 0 := by simp [projTangCLM, projZeroCLM_apply_zero]

private lemma projTangCLM_apply_succ (n : ℕ) (z : TauCeti.CoordinateSpace (n + 1))
    (j : Fin n) : projTangCLM n z j.succ = z j.succ := by simp [projTangCLM, projZeroCLM_apply_succ]

private lemma projZeroCLM_add_projTangCLM (n : ℕ) :
    projZeroCLM n + projTangCLM n = ContinuousLinearMap.id ℝ _ := by
  ext z a; simp [projTangCLM]

private lemma projZeroCLM_comp_projZeroCLM (n : ℕ) :
    (projZeroCLM n).comp (projZeroCLM n) = projZeroCLM n := by
  ext z a
  exact Fin.cases (by simp [projZeroCLM_apply_zero]) (fun j ↦ by simp [projZeroCLM_apply_succ]) a

private lemma projZeroCLM_comp_projTangCLM (n : ℕ) :
    (projZeroCLM n).comp (projTangCLM n) = 0 := by
  ext z a
  exact Fin.cases (by simp [projZeroCLM_apply_zero, projTangCLM_apply_zero])
    (fun j ↦ by simp [projZeroCLM_apply_succ]) a

private lemma projTangCLM_comp_projZeroCLM (n : ℕ) :
    (projTangCLM n).comp (projZeroCLM n) = 0 := by
  ext z a
  exact Fin.cases (by simp [projTangCLM_apply_zero])
    (fun j ↦ by simp [projTangCLM_apply_succ, projZeroCLM_apply_succ]) a

private lemma projTangCLM_comp_projTangCLM (n : ℕ) :
    (projTangCLM n).comp (projTangCLM n) = projTangCLM n := by
  ext z a
  exact Fin.cases (by simp [projTangCLM_apply_zero]) (fun j ↦ by simp [projTangCLM_apply_succ]) a

private lemma norm_projZeroCLM_le (n : ℕ) : ‖projZeroCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  have h1 : ‖projZeroCLM n z‖ = |z 0| := by
    simp only [projZeroCLM, ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs,
      norm_e0Vec, mul_one]
    rfl
  rw [h1]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (0 : Fin (n + 1))

private lemma norm_projTangCLM_le (n : ℕ) : ‖projTangCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul]
  have hle : ‖projTangCLM n z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp only [projTangCLM_apply_zero, Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
    · simp only [projTangCLM_apply_succ, le_refl]
  nlinarith [norm_nonneg (projTangCLM n z), norm_nonneg z]

end SmoothCutoffs

/-! ### Section 2: Local $C_b^\infty$ Chart-Transition Extensions -/

namespace AdaptedAtlas

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  [IsManifold (𝓡∂ (n + 1)) ∞ X] {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma contDiffAt_chartMapInv (A : AdaptedAtlas ρ) (j : Fin A.card)
    {w : TauCeti.CoordinateSpace (n + 1)} (hw : 0 < w 0) :
    ContDiffAt ℝ ∞ (A.chartMapInv j) w := by
  cases hj : A.isBdy j
  · have hEq : A.chartMapInv j = id := funext (A.chartMapInv_of_not_isBdy hj)
    rw [hEq]
    exact contDiffAt_id
  · let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
    have hEq : A.chartMapInv j = fun s ↦ s + (Real.log (p0 s) - p0 s) • e0Vec n := by
      funext s
      ext a
      refine Fin.cases ?_ (fun k ↦ ?_) a
      · simp [A.chartMapInv_apply_zero_of_isBdy hj, p0]
      · simp [A.chartMapInv_apply_succ]
    rw [hEq]
    have hlog : ContDiffAt ℝ ∞ (fun s ↦ Real.log (p0 s)) w :=
      (Real.contDiffAt_log.mpr hw.ne').comp w p0.contDiff.contDiffAt
    exact contDiffAt_id.add ((hlog.sub p0.contDiff.contDiffAt).smul contDiffAt_const)

private lemma extChart_symm_comp_contDiffOn (A : AdaptedAtlas ρ) (i j : Fin A.card) :
    ContDiffOn ℝ ∞ (fun z ↦ A.extChart j ((A.extChart i).symm z))
      {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} := by
  let S : Set (TauCeti.CoordinateSpace (n + 1)) :=
    {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
  have hmd : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1))
      𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞
      (fun z ↦ A.extChart j ((A.extChart i).symm z)) S := by
    have h1 : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞
        (A.extChart i).symm S := by
      rw [A.extChart_def i]
      exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) (A.center i)).mono
        (by intro z hz; rw [← A.extChart_def i]; exact A.box_subset_target i hz.1)
    have h2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞
        (A.extChart j) (A.extChart j).source := by
      rw [A.extChart_def j, extChartAt_source]
      exact contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := A.center j)
    exact h2.comp h1 fun z hz ↦ hz.2.1
  exact hmd.contDiffOn

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma box_eq_openCube_inter_range (A : AdaptedAtlas ρ) (i : Fin A.card) :
    A.box i = openCube (A.extChart i (A.center i)) (A.radius i) ∩ Set.range (𝓡∂ (n + 1)) := by
  ext z
  rw [A.box_def]
  cases hi : A.isBdy i
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff, iff_self_and]
    intro hz
    have hbox : z ∈ A.box i := by simpa [A.box_def, hi] using hz
    exact A.box_subset_range i hbox
  · simp only [↓reduceIte, Set.mem_inter_iff, mem_halfCube_iff, mem_openCube_iff,
      range_modelWithCornersEuclideanHalfSpace]
    have hc0 : (A.extChart i (A.center i)) 0 = 0 := A.center_zero_of_isBdy i hi
    have hr : 0 < A.radius i := A.radius_pos i
    constructor
    · rintro ⟨⟨h0, hlt⟩, hsucc⟩
      refine ⟨fun a ↦ Fin.cases ?_ (fun k ↦ hsucc k) a, h0⟩
      rw [hc0]; constructor <;> linarith
    · rintro ⟨hall, h0⟩
      refine ⟨⟨h0, ?_⟩, fun k ↦ hall k.succ⟩
      have h := (hall 0).2
      rw [hc0] at h; linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma isOpen_overlap_in_range (A : AdaptedAtlas ρ) (i j : Fin A.card) :
    ∃ V : Set (TauCeti.CoordinateSpace (n + 1)), IsOpen V ∧
      {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} = V ∩ Set.range (𝓡∂ (n + 1)) := by
  let coeR : Set.range (𝓡∂ (n + 1)) → TauCeti.CoordinateSpace (n + 1) := Subtype.val
  have hbox_open_in_range : IsOpen (coeR ⁻¹' A.box i) := by
    rw [A.box_eq_openCube_inter_range i]
    have hpre : coeR ⁻¹' (openCube (A.extChart i (A.center i)) (A.radius i) ∩
        Set.range (𝓡∂ (n + 1))) = coeR ⁻¹' openCube (A.extChart i (A.center i)) (A.radius i) := by
      ext y; simp [coeR]
    rw [hpre]
    exact (isOpen_openCube _ _).preimage continuous_subtype_val
  have hsymm_cont : ContinuousOn (A.extChart i).symm (A.box i) := by
    rw [A.extChart_def i]
    exact (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (A.center i)).mono
      (by intro z hz; rw [← A.extChart_def i]; exact A.box_subset_target i hz)
  have hcont : ContinuousOn ((A.extChart i).symm ∘ coeR) (coeR ⁻¹' A.box i) :=
    hsymm_cont.comp continuous_subtype_val.continuousOn fun y hy ↦ hy
  have hopen_sub : IsOpen (coeR ⁻¹' A.box i ∩
      ((A.extChart i).symm ∘ coeR) ⁻¹' A.chartOpen j) :=
    hcont.isOpen_inter_preimage hbox_open_in_range (A.isOpen_chartOpen j)
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hopen_sub
  refine ⟨V, hV_open, ?_⟩
  ext z
  constructor
  · rintro ⟨hzb, hzj⟩
    have hzr : z ∈ Set.range (𝓡∂ (n + 1)) := A.box_subset_range i hzb
    have hmem : (⟨z, hzr⟩ : Set.range (𝓡∂ (n + 1))) ∈ coeR ⁻¹' V := by
      rw [hV_eq]; exact ⟨hzb, hzj⟩
    exact ⟨hmem, hzr⟩
  · rintro ⟨hzV, hzr⟩
    have hmem : (⟨z, hzr⟩ : Set.range (𝓡∂ (n + 1))) ∈ coeR ⁻¹' V := hzV
    rw [hV_eq] at hmem
    exact hmem

private lemma contDiffOn_logTransition (A : AdaptedAtlas ρ) (i j : Fin A.card) :
    ContDiffOn ℝ ∞ (fun t ↦ A.chartMapInv j (A.extChart j (A.chartPt i t)))
      {t ∈ A.chartDom i | A.chartPt i t ∈ A.chartOpen j} := by
  obtain ⟨Vi, hVi_open, hVi_eq⟩ := A.isOpen_overlap_in_range i j
  intro t ht
  have hpos : 0 < (A.chartMap i t) 0 := A.chartMap_zero_pos ht.1
  have hmem_ov : A.chartMap i t ∈ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} :=
    ⟨(A.mem_chartDom_iff i).mp ht.1, by rw [← A.chartPt_eq i t]; exact ht.2⟩
  have hnhds : {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} ∈ 𝓝 (A.chartMap i t) := by
    rw [hVi_eq]
    have hV : A.chartMap i t ∈ Vi := (hVi_eq ▸ hmem_ov).1
    exact Filter.mem_of_superset ((hVi_open.inter (isOpen_range_pos n)).mem_nhds ⟨hV, hpos⟩)
      fun z hz ↦ ⟨hz.1, range_pos_subset_range n hz.2⟩
  have hF_at := (A.extChart_symm_comp_contDiffOn i j (A.chartMap i t) hmem_ov).contDiffAt hnhds
  have hw_pos : 0 < (A.extChart j ((A.extChart i).symm (A.chartMap i t))) 0 := by
    rw [← A.chartPt_eq i t]
    exact A.extChart_zero_pos_of_isInteriorPoint ht.2 (A.chartPt_isInteriorPoint ht.1)
  have hcomp := ((A.contDiffAt_chartMapInv j hw_pos).comp (A.chartMap i t) hF_at).comp t
    (A.contDiff_chartMap i).contDiffAt
  have heq : (fun s ↦ A.chartMapInv j (A.extChart j (A.chartPt i s))) =
      (A.chartMapInv j ∘ fun z ↦ A.extChart j ((A.extChart i).symm z)) ∘ A.chartMap i := by
    funext s; simp only [Function.comp_apply, A.chartPt_eq i s]
  rw [heq]
  exact hcomp.contDiffWithinAt

private lemma exists_local_transition_globalCbDiff_interior (A : AdaptedAtlas ρ)
    (i j : Fin A.card) {x₀ : X} (hx₀ : x₀ ∈ A.chartOpen i ∩ A.chartOpen j)
    (hint : (𝓡∂ (n + 1)).IsInteriorPoint x₀) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ A.chartOpen i ∩ A.chartOpen j ∧
      ∃ Φ : GlobalCbDiff (n + 1),
        ∀ t ∈ A.chartDom i, A.chartPt i t ∈ U →
          Φ.toFun t = A.chartMapInv j (A.extChart j (A.chartPt i t)) := by
  let t₀ := A.chartMapInv i (A.extChart i x₀)
  let s₀ := A.chartMapInv j (A.extChart j x₀)
  have ht₀_dom : t₀ ∈ A.chartDom i := A.chartMapInv_mem_chartDom hx₀.1 hint
  have hs₀_dom : s₀ ∈ A.chartDom j := A.chartMapInv_mem_chartDom hx₀.2 hint
  have hpt_t₀ : A.chartPt i t₀ = x₀ := A.chartPt_chartMapInv hx₀.1 hint
  have hpt_s₀ : A.chartPt j s₀ = x₀ := A.chartPt_chartMapInv hx₀.2 hint
  let Oi := {t ∈ A.chartDom i | A.chartPt i t ∈ A.chartOpen j}
  let Oj := {s ∈ A.chartDom j | A.chartPt j s ∈ A.chartOpen i}
  have hOi_open : IsOpen Oi :=
    (A.continuousOn_chartPt i).isOpen_inter_preimage (A.isOpen_chartDom i) (A.isOpen_chartOpen j)
  have hOj_open : IsOpen Oj :=
    (A.continuousOn_chartPt j).isOpen_inter_preimage (A.isOpen_chartDom j) (A.isOpen_chartOpen i)
  have ht₀_Oi : t₀ ∈ Oi := ⟨ht₀_dom, by rw [hpt_t₀]; exact hx₀.2⟩
  have hs₀_Oj : s₀ ∈ Oj := ⟨hs₀_dom, by rw [hpt_s₀]; exact hx₀.1⟩
  let T := fun t ↦ A.chartMapInv j (A.extChart j (A.chartPt i t))
  let S := fun s ↦ A.chartMapInv i (A.extChart i (A.chartPt j s))
  have hT_cd : ContDiffOn ℝ ∞ T Oi := A.contDiffOn_logTransition i j
  have hS_cd : ContDiffOn ℝ ∞ S Oj := A.contDiffOn_logTransition j i
  have hST : ∀ t ∈ Oi, S (T t) = t := fun t ht ↦ by
    change A.chartMapInv i (A.extChart i (A.chartPt j (T t))) = t
    rw [A.chartPt_chartMapInv ht.2 (A.chartPt_isInteriorPoint ht.1),
      A.extChart_chartPt ht.1, A.chartMapInv_chartMap]
  have hTS : ∀ s ∈ Oj, T (S s) = s := fun s hs ↦ by
    change A.chartMapInv j (A.extChart j (A.chartPt i (S s))) = s
    rw [A.chartPt_chartMapInv hs.2 (A.chartPt_isInteriorPoint hs.1),
      A.extChart_chartPt hs.1, A.chartMapInv_chartMap]
  have hTt₀ : T t₀ = s₀ := by
    change A.chartMapInv j (A.extChart j (A.chartPt i t₀)) = s₀; rw [hpt_t₀]
  have hSs₀ : S s₀ = t₀ := by
    change A.chartMapInv i (A.extChart i (A.chartPt j s₀)) = t₀; rw [hpt_s₀]
  let L := fderiv ℝ T t₀
  let Linv := fderiv ℝ S s₀
  have hT_diff : ∀ t ∈ Oi, DifferentiableAt ℝ T t := fun t ht ↦
    ((hT_cd t ht).contDiffAt (hOi_open.mem_nhds ht)).differentiableAt (by simp)
  have hS_diff : ∀ s ∈ Oj, DifferentiableAt ℝ S s := fun s hs ↦
    ((hS_cd s hs).contDiffAt (hOj_open.mem_nhds hs)).differentiableAt (by simp)
  have hLinvL : Linv.comp L = ContinuousLinearMap.id ℝ _ := by
    have hS0 : HasFDerivAt S Linv (T t₀) := by rw [hTt₀]; exact (hS_diff s₀ hs₀_Oj).hasFDerivAt
    have hcomp : HasFDerivAt (S ∘ T) (Linv.comp L) t₀ :=
      hS0.comp t₀ (hT_diff t₀ ht₀_Oi).hasFDerivAt
    have hev : id =ᶠ[𝓝 t₀] (S ∘ T) :=
      Filter.eventually_of_mem (hOi_open.mem_nhds ht₀_Oi) fun t ht ↦ (hST t ht).symm
    exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id t₀)
  have hLLinv : L.comp Linv = ContinuousLinearMap.id ℝ _ := by
    have hT0 : HasFDerivAt T L (S s₀) := by rw [hSs₀]; exact (hT_diff t₀ ht₀_Oi).hasFDerivAt
    have hcomp : HasFDerivAt (T ∘ S) (L.comp Linv) s₀ :=
      hT0.comp s₀ (hS_diff s₀ hs₀_Oj).hasFDerivAt
    have hev : id =ᶠ[𝓝 s₀] (T ∘ S) :=
      Filter.eventually_of_mem (hOj_open.mem_nhds hs₀_Oj) fun s hs ↦ (hTS s hs).symm
    exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id s₀)
  let e := ContinuousLinearEquiv.equivOfInverse L Linv
    (fun v ↦ by simpa using congrArg (fun M ↦ M v) hLinvL)
    (fun v ↦ by simpa using congrArg (fun M ↦ M v) hLLinv)
  obtain ⟨Cβ, hCβ_nn, hCβ⟩ := exists_bound_iteratedFDeriv_radialBump (n + 1) 1
  have hCβ_fderiv : ∀ x, ‖fderiv ℝ radialBump x‖ ≤ Cβ := fun x ↦ by
    simpa [norm_iteratedFDeriv_one] using hCβ x
  let ε : ℝ := 1 / (2 * (‖e.symm.toContinuousLinearMap‖ + 1) * (Cβ + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hOi_open t₀ ht₀_Oi
  have hfderiv_cont : ContinuousAt (fderiv ℝ T) t₀ :=
    ((hT_cd.fderiv_of_isOpen hOi_open (m := ∞) (by simp)).continuousOn t₀ ht₀_Oi).continuousAt
      (hOi_open.mem_nhds ht₀_Oi)
  obtain ⟨r₁, hr₁_pos, hr₁_le⟩ := Metric.continuousAt_iff.mp hfderiv_cont ε hε_pos
  let δ : ℝ := min (r₀ / 2) (r₁ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (half_pos hr₁_pos)
  have hcl_Oi : Metric.closedBall t₀ δ ⊆ Oi := fun t ht ↦
    hr₀_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))))
  have hcl_eps : ∀ t ∈ Metric.closedBall t₀ δ, ‖fderiv ℝ T t - L‖ ≤ ε := fun t ht ↦
    le_of_lt (by simpa [dist_eq_norm, L] using hr₁_le (lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos))))
  let Erem := fun t ↦ T t - T t₀ - L (t - t₀)
  let φ := fun t ↦ radialBump (δ⁻¹ • (t - t₀))
  let R := fun t ↦ φ t • Erem t
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (contDiff_radialBump (n + 1)).comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)
  have hErem_cd : ContDiffOn ℝ ∞ Erem Oi :=
    (hT_cd.sub contDiffOn_const).sub
      (L.contDiff.contDiffOn.comp (contDiffOn_id.sub contDiffOn_const) (mapsTo_univ _ _))
  have hR_zero_out : ∀ t, δ < ‖t - t₀‖ → R =ᶠ[𝓝 t] 0 := fun t ht ↦ by
    have hopen : IsOpen {y | δ < ‖y - t₀‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    filter_upwards [hopen.mem_nhds ht] with y hy
    have hgt : (1 : ℝ) ≤ ‖δ⁻¹ • (y - t₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      have h1 := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.mpr hδ_pos.le)
      rwa [inv_mul_cancel₀ hδ_pos.ne'] at h1
    change φ y • Erem y = 0
    rw [show φ y = 0 from radialBump_eq_zero hgt, zero_smul]
  have hR_cd : ContDiff ℝ ∞ R := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : ‖t - t₀‖ ≤ δ
    · have ht_Oi := hcl_Oi (by simpa [Metric.mem_closedBall, dist_eq_norm] using ht)
      exact (hφ_cd.contDiffOn.smul hErem_cd t ht_Oi).contDiffAt (hOi_open.mem_nhds ht_Oi)
    · exact contDiffAt_const.congr_of_eventuallyEq (hR_zero_out t (lt_of_not_ge ht))
  have hR_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedFDeriv ℝ k R t‖ ≤ C := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    obtain ⟨C, hC⟩ := (isCompact_closedBall t₀ δ).exists_bound_of_continuousOn
      (hR_cd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
    by_cases ht : ‖t - t₀‖ ≤ δ
    · have hb := hC t (by simpa [Metric.mem_closedBall, dist_eq_norm] using ht)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
    · rw [((hR_zero_out t (lt_of_not_ge ht)).iteratedFDeriv ℝ k).eq_of_nhds,
        show (0 : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1)) =
          fun _ ↦ 0 from rfl, iteratedFDeriv_const_of_ne hk0]
      simp
  have hR1 : ∀ t, ‖e.symm.toContinuousLinearMap‖ * ‖fderiv ℝ R t‖ ≤ 1 / 2 := by
    intro t
    by_cases ht : ‖t - t₀‖ ≤ δ
    · have ht_cl : t ∈ Metric.closedBall t₀ δ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using ht
      have hErem_deriv : ∀ s ∈ Metric.closedBall t₀ δ,
          HasFDerivAt Erem (fderiv ℝ T s - L) s := fun s hs ↦ by
        have h1 : HasFDerivAt (fun u ↦ T u - T t₀) (fderiv ℝ T s) s :=
          (hT_diff s (hcl_Oi hs)).hasFDerivAt.sub_const (T t₀)
        have h2 : HasFDerivAt (fun u ↦ L (u - t₀)) L s := by
          have hsub : (fun u ↦ L (u - t₀)) = fun u ↦ L u - L t₀ := funext fun u ↦ map_sub L u t₀
          rw [hsub]
          exact L.hasFDerivAt.sub_const (L t₀)
        exact h1.fun_sub h2
      have hErem_norm : ‖Erem t‖ ≤ ε * δ := by
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun s hs ↦ (hErem_deriv s hs).differentiableAt)
          (fun s hs ↦ by rw [(hErem_deriv s hs).fderiv]; exact hcl_eps s hs)
          (convex_closedBall t₀ δ) (Metric.mem_closedBall_self hδ_pos.le) ht_cl
        rw [show Erem t₀ = 0 by simp [Erem], sub_zero] at hmvt
        exact hmvt.trans (mul_le_mul_of_nonneg_left ht hε_pos.le)
      have hφ_deriv : ‖fderiv ℝ φ t‖ ≤ Cβ * δ⁻¹ := by
        let Laff := δ⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.CoordinateSpace (n + 1))
        have haff : HasFDerivAt (fun s ↦ δ⁻¹ • (s - t₀)) Laff t := by
          have heq : (fun s ↦ δ⁻¹ • (s - t₀)) = fun s ↦ Laff s - Laff t₀ :=
            funext fun s ↦ by simp [Laff, smul_sub]
          rw [heq]; exact Laff.hasFDerivAt.sub_const (Laff t₀)
        have hcomp : HasFDerivAt φ ((fderiv ℝ radialBump (δ⁻¹ • (t - t₀))).comp Laff) t :=
          ((contDiff_radialBump (n + 1)).differentiable (by simp) _).hasFDerivAt.comp t haff
        rw [hcomp.fderiv]
        calc ‖(fderiv ℝ radialBump (δ⁻¹ • (t - t₀))).comp Laff‖
            ≤ ‖fderiv ℝ radialBump (δ⁻¹ • (t - t₀))‖ * ‖Laff‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Cβ * (δ⁻¹ * 1) := by
              gcongr
              · exact hCβ_fderiv _
              · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
                exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
                  (inv_nonneg.mpr hδ_pos.le)
          _ = Cβ * δ⁻¹ := by ring
      have hR_deriv : HasFDerivAt R
          (φ t • (fderiv ℝ T t - L) + (fderiv ℝ φ t).smulRight (Erem t)) t :=
        ((hφ_cd.differentiable (by simp) t).hasFDerivAt).smul (hErem_deriv t ht_cl)
      have hfR_le : ‖fderiv ℝ R t‖ ≤ (Cβ + 1) * ε := by
        rw [hR_deriv.fderiv]
        have hφ_le1 : |φ t| ≤ 1 := by
          rw [abs_of_nonneg (radialBump_nonneg _)]; exact radialBump_le_one _
        calc ‖φ t • (fderiv ℝ T t - L) + (fderiv ℝ φ t).smulRight (Erem t)‖
            ≤ ‖φ t • (fderiv ℝ T t - L)‖ + ‖(fderiv ℝ φ t).smulRight (Erem t)‖ := norm_add_le _ _
          _ = |φ t| * ‖fderiv ℝ T t - L‖ + ‖fderiv ℝ φ t‖ * ‖Erem t‖ := by
              rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ε + (Cβ * δ⁻¹) * (ε * δ) := by gcongr; exact hcl_eps t ht_cl
          _ = (Cβ + 1) * ε := by field_simp [hδ_pos.ne']; ring
      have hne : (‖e.symm.toContinuousLinearMap‖ + 1) * (Cβ + 1) ≠ 0 := by positivity
      calc ‖e.symm.toContinuousLinearMap‖ * ‖fderiv ℝ R t‖
          ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * ((Cβ + 1) * ε) := by gcongr; linarith
        _ = 1 / 2 := by dsimp only [ε]; field_simp [hne]
    · rw [(hR_zero_out t (lt_of_not_ge ht)).fderiv_eq,
        show (0 : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1)) =
          fun _ ↦ 0 from rfl, fderiv_const_apply, norm_zero, mul_zero]
      norm_num
  let Φ : GlobalCbDiff (n + 1) :=
    GlobalCbDiff.ofAffinePerturbation (T t₀ - L t₀) e R hR_cd hR_bd hR1
  let U : Set X := {x ∈ A.chartOpen i ∩ A.chartOpen j |
    0 < (A.extChart i x) 0 ∧ ‖A.chartMapInv i (A.extChart i x) - t₀‖ < δ / 2}
  have hU_open : IsOpen U := by
    let W1 : Set X := {x ∈ A.chartOpen i ∩ A.chartOpen j | 0 < (A.extChart i x) 0}
    have hcont_ext : ContinuousOn (A.extChart i) (A.chartOpen i ∩ A.chartOpen j) := by
      rw [A.extChart_def i]
      exact (continuousOn_extChartAt (I := 𝓡∂ (n + 1)) (A.center i)).mono
        fun x hx ↦ by simpa [← A.extChart_source_eq i] using hx.1.1
    have hW1_open : IsOpen W1 :=
      hcont_ext.isOpen_inter_preimage ((A.isOpen_chartOpen i).inter (A.isOpen_chartOpen j))
        (isOpen_range_pos n)
    have hcont_inv : ContinuousOn (fun x ↦ A.chartMapInv i (A.extChart i x)) W1 := fun x hx ↦
      (A.contDiffAt_chartMapInv i hx.2).continuousAt.comp_continuousWithinAt
        ((hcont_ext x hx.1).mono fun y hy ↦ hy.1)
    have hU_eq : U = W1 ∩ (fun x ↦ A.chartMapInv i (A.extChart i x)) ⁻¹'
        Metric.ball t₀ (δ / 2) := by
      ext x
      simp only [U, W1, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
      change (x ∈ A.chartOpen i ∩ A.chartOpen j ∧ 0 < (A.extChart i x) 0 ∧
        ‖A.chartMapInv i (A.extChart i x) - t₀‖ < δ / 2) ↔
        ((x ∈ A.chartOpen i ∩ A.chartOpen j ∧ 0 < (A.extChart i x) 0) ∧
        ‖A.chartMapInv i (A.extChart i x) - t₀‖ < δ / 2)
      tauto
    rw [hU_eq]
    exact hcont_inv.isOpen_inter_preimage hW1_open Metric.isOpen_ball
  refine ⟨U, hU_open, ⟨hx₀, A.extChart_zero_pos_of_isInteriorPoint hx₀.1 hint, by
    simpa [t₀] using half_pos hδ_pos⟩, fun x hx ↦ hx.1, Φ, fun t ht hptU ↦ ?_⟩
  have hdist : ‖t - t₀‖ < δ / 2 := by
    have h1 := hptU.2.2; rwa [A.extChart_chartPt ht, A.chartMapInv_chartMap] at h1
  have hφ1 : φ t = 1 := by
    refine radialBump_eq_one ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    have hle := mul_le_mul_of_nonneg_left hdist.le (inv_nonneg.mpr hδ_pos.le)
    have heq : δ⁻¹ * (δ / 2) = 1 / 2 := by field_simp [hδ_pos.ne']
    linarith
  rw [GlobalCbDiff.ofAffinePerturbation_apply]
  change (T t₀ - L t₀) + L t + (φ t • (T t - T t₀ - L (t - t₀))) = T t
  rw [hφ1, one_smul, map_sub]; abel

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma isBdy_of_not_isInteriorPoint (A : AdaptedAtlas ρ) {i : Fin A.card} {x : X}
    (hx : x ∈ A.chartOpen i) (hnot : ¬ (𝓡∂ (n + 1)).IsInteriorPoint x) : A.isBdy i = true := by
  cases hi : A.isBdy i
  · exfalso
    apply hnot
    rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
      (e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i))
      (by simpa [A.extChart_source_eq i] using hx.1)]
    have hbox : A.extChart i x ∈ openCube (A.extChart i (A.center i)) (A.radius i) := by
      simpa [A.box_def, hi] using hx.2
    rw [mem_openCube_iff] at hbox
    have h0 := (hbox 0).1
    have h2r := A.two_radius_lt_of_not_isBdy i hi
    rw [← A.extChart_def i] at h2r
    change 0 < (A.extChart i x) 0
    linarith [h2r, A.radius_pos i]
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma extChart_zero_eq_zero_of_not_isInteriorPoint (A : AdaptedAtlas ρ)
    {i : Fin A.card} {x : X} (hx : x ∈ A.chartOpen i)
    (hnot : ¬ (𝓡∂ (n + 1)).IsInteriorPoint x) : (A.extChart i x) 0 = 0 := by
  have hge : 0 ≤ (A.extChart i x) 0 := by
    have hr := A.box_subset_range i hx.2
    rwa [range_modelWithCornersEuclideanHalfSpace] at hr
  have hle : (A.extChart i x) 0 ≤ 0 := by
    by_contra hgt
    apply hnot
    rw [TauCeti.ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff
      (e := chartAt (EuclideanHalfSpace (n + 1)) (A.center i))
      (by simpa [A.extChart_source_eq i] using hx.1)]
    exact lt_of_not_ge hgt
  linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma chartMap_eq_exp_add_projTang (A : AdaptedAtlas ρ) {i : Fin A.card}
    (hi : A.isBdy i = true) (t : TauCeti.CoordinateSpace (n + 1)) :
    A.chartMap i t = Real.exp (t 0) • e0Vec n + projTangCLM n t := by
  ext a
  exact Fin.cases (by simp [A.chartMap_apply_zero_of_isBdy hi, projTangCLM_apply_zero])
    (fun k ↦ by simp [A.chartMap_apply_succ, projTangCLM_apply_succ]) a

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma projTang_chartMap (A : AdaptedAtlas ρ) {i : Fin A.card}
    (t : TauCeti.CoordinateSpace (n + 1)) :
    projTangCLM n (A.chartMap i t) = projTangCLM n t := by
  ext a
  exact Fin.cases (by simp [projTangCLM_apply_zero])
    (fun k ↦ by simp [projTangCLM_apply_succ, A.chartMap_apply_succ]) a

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma fderiv_chartMap_eq_of_isBdy (A : AdaptedAtlas ρ) {i : Fin A.card}
    (hi : A.isBdy i = true) (t : TauCeti.CoordinateSpace (n + 1)) :
    fderiv ℝ (A.chartMap i) t = Real.exp (t 0) • projZeroCLM n + projTangCLM n := by
  let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
  have hEq : A.chartMap i = fun s ↦ Real.exp (p0 s) • e0Vec n + projTangCLM n s :=
    funext (A.chartMap_eq_exp_add_projTang hi)
  have hd : HasFDerivAt (A.chartMap i)
      ((Real.exp (p0 t) • p0).smulRight (e0Vec n) + projTangCLM n) t := by
    rw [hEq]
    exact (((Real.hasDerivAt_exp (p0 t)).comp_hasFDerivAt t p0.hasFDerivAt).smul_const
      (e0Vec n)).fun_add (projTangCLM n).hasFDerivAt
  rw [hd.fderiv]
  ext v a; simp [projZeroCLM, p0]

private lemma projZero_comp_fderivWithin_transition_comp_projTang (A : AdaptedAtlas ρ)
    (i j : Fin A.card) (hi : A.isBdy i = true) (hj : A.isBdy j = true)
    {x₀ : X} (hx₀ : x₀ ∈ A.chartOpen i ∩ A.chartOpen j)
    (hz₀_0 : (A.extChart i x₀) 0 = 0) :
    (projZeroCLM n).comp
      ((fderivWithin ℝ (fun z ↦ A.extChart j ((A.extChart i).symm z))
        {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
        (A.extChart i x₀)).comp (projTangCLM n)) = 0 := by
  let Si := {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
  let F := fun z ↦ A.extChart j ((A.extChart i).symm z)
  let z₀ := A.extChart i x₀
  obtain ⟨Vi, hVi_open, hVi_eq⟩ := A.isOpen_overlap_in_range i j
  have hz₀_Si : z₀ ∈ Si := ⟨hx₀.1.2, by simpa [z₀, (A.extChart i).left_inv hx₀.1.1] using hx₀.2⟩
  have hF_df0 : HasFDerivWithinAt F (fderivWithin ℝ F Si z₀) Si z₀ :=
    ((A.extChart_symm_comp_contDiffOn i j).differentiableOn (by simp) z₀ hz₀_Si).hasFDerivWithinAt
  ext v a
  let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
  let γ : ℝ → TauCeti.CoordinateSpace (n + 1) := fun s ↦ z₀ + s • projTangCLM n v
  have hγ_maps : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ Si := by
    have hz₀_Vi : z₀ ∈ Vi := by
      have h : z₀ ∈ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} := hz₀_Si
      rw [hVi_eq] at h; exact h.1
    have hcontγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hcontγ.continuousAt.preimage_mem_nhds
      (by simpa [γ] using hVi_open.mem_nhds hz₀_Vi)] with s hs
    change γ s ∈ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
    rw [hVi_eq]
    refine ⟨hs, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ z₀ 0 + s * (projTangCLM n v) 0
    rw [hz₀_0, projTangCLM_apply_zero]; linarith
  have hγ_d : HasDerivAt γ (projTangCLM n v) 0 := by
    simpa [γ] using (hasDerivAt_const (0 : ℝ) z₀).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const (projTangCLM n v))
  have hp0F_d : HasDerivAt (fun s ↦ p0 (F (γ s)))
      (p0 ((fderivWithin ℝ F Si z₀) (projTangCLM n v))) 0 := by
    have h1 : HasFDerivWithinAt (p0 ∘ F) (p0.comp (fderivWithin ℝ F Si z₀)) Si (γ 0) := by
      rw [show γ 0 = z₀ by simp [γ]]
      exact p0.hasFDerivWithinAt.comp z₀ hF_df0 (mapsTo_univ _ _)
    exact h1.comp_hasDerivAt 0 hγ_d hγ_maps
  have hp0F_zero : (fun s ↦ p0 (F (γ s))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hγ_maps] with s hs
    have hrat := A.extChart_zero_eq_bRatio_mul hj hi hs.2 (A.mem_chartOpen_symm hs.1)
    have hrt := (A.extChart i).right_inv (A.box_subset_target i hs.1)
    change (F (γ s)) 0 = 0
    dsimp only [F]; rw [hrat, hrt]
    change A.bRatio j i _ * (z₀ 0 + s * (projTangCLM n v) 0) = 0
    rw [hz₀_0, projTangCLM_apply_zero]; ring
  have hp0_val : p0 ((fderivWithin ℝ F Si z₀) (projTangCLM n v)) = 0 :=
    (hp0F_d.congr_of_eventuallyEq hp0F_zero.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  change (p0 ((fderivWithin ℝ F Si z₀) (projTangCLM n v)) • e0Vec n) a = 0
  rw [hp0_val, zero_smul, PiLp.zero_apply]

private lemma boundary_linear_equiv (A : AdaptedAtlas ρ) (i j : Fin A.card)
    (hi : A.isBdy i = true) (hj : A.isBdy j = true)
    {x₀ : X} (hx₀ : x₀ ∈ A.chartOpen i ∩ A.chartOpen j)
    (hz₀_0 : (A.extChart i x₀) 0 = 0) (hw₀_0 : (A.extChart j x₀) 0 = 0) :
    let Si := {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
    let H := fun z : TauCeti.CoordinateSpace (n + 1) ↦
      Real.log (A.bRatio j i ((A.extChart i).symm z)) • e0Vec n +
        projTangCLM n (A.extChart j ((A.extChart i).symm z))
    let DH0 := fderivWithin ℝ H Si (A.extChart i x₀)
    ∃ e : TauCeti.CoordinateSpace (n + 1) ≃L[ℝ] TauCeti.CoordinateSpace (n + 1),
      (e : TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace (n + 1)) =
        projZeroCLM n + DH0.comp (projTangCLM n) := by
  let P0 := projZeroCLM n
  let P' := projTangCLM n
  let z₀ := A.extChart i x₀
  let w₀ := A.extChart j x₀
  let Si := {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
  let Sj := {w ∈ A.box j | (A.extChart j).symm w ∈ A.chartOpen i}
  obtain ⟨Vi, hVi_open, hVi_eq⟩ := A.isOpen_overlap_in_range i j
  obtain ⟨Vj, hVj_open, hVj_eq⟩ := A.isOpen_overlap_in_range j i
  have hSi_ud : UniqueDiffOn ℝ Si := by
    change UniqueDiffOn ℝ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
    rw [hVi_eq, Set.inter_comm]; exact (𝓡∂ (n + 1)).uniqueDiffOn.inter hVi_open
  have hSj_ud : UniqueDiffOn ℝ Sj := by
    change UniqueDiffOn ℝ {w ∈ A.box j | (A.extChart j).symm w ∈ A.chartOpen i}
    rw [hVj_eq, Set.inter_comm]; exact (𝓡∂ (n + 1)).uniqueDiffOn.inter hVj_open
  have hz₀_Si : z₀ ∈ Si := ⟨hx₀.1.2, by simpa [z₀, (A.extChart i).left_inv hx₀.1.1] using hx₀.2⟩
  have hw₀_Sj : w₀ ∈ Sj := ⟨hx₀.2.2, by simpa [w₀, (A.extChart j).left_inv hx₀.2.1] using hx₀.1⟩
  let F := fun z ↦ A.extChart j ((A.extChart i).symm z)
  let G := fun w ↦ A.extChart i ((A.extChart j).symm w)
  let aFun := fun z ↦ A.bRatio j i ((A.extChart i).symm z)
  let H := fun z ↦ Real.log (aFun z) • e0Vec n + P' (F z)
  have hF_cd : ContDiffOn ℝ ∞ F Si := A.extChart_symm_comp_contDiffOn i j
  have hG_cd : ContDiffOn ℝ ∞ G Sj := A.extChart_symm_comp_contDiffOn j i
  have ha_cd : ContDiffOn ℝ ∞ aFun Si := by
    have h1 : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞
        (A.extChart i).symm Si := by
      rw [A.extChart_def i]
      exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) (A.center i)).mono
        (by intro z hz; rw [← A.extChart_def i]; exact A.box_subset_target i hz.1)
    exact ((A.bRatio j i).contMDiff.comp_contMDiffOn h1).contDiffOn
  have hH_cd : ContDiffOn ℝ ∞ H Si := by
    have hlog : ContDiffOn ℝ ∞ (fun z ↦ Real.log (aFun z)) Si := fun z hz ↦
      (ha_cd z hz).log (A.bRatio_pos j i _).ne'
    exact (hlog.smul contDiffOn_const).add (P'.contDiff.contDiffOn.comp hF_cd (mapsTo_univ _ _))
  have hF_maps : MapsTo F Si Sj := fun z hz ↦ ⟨hz.2.2, by
    change (A.extChart j).symm (A.extChart j ((A.extChart i).symm z)) ∈ A.chartOpen i
    rw [(A.extChart j).left_inv hz.2.1]; exact A.mem_chartOpen_symm hz.1⟩
  have hG_maps : MapsTo G Sj Si := fun w hw ↦ ⟨hw.2.2, by
    change (A.extChart i).symm (A.extChart i ((A.extChart j).symm w)) ∈ A.chartOpen j
    rw [(A.extChart i).left_inv hw.2.1]; exact A.mem_chartOpen_symm hw.1⟩
  have hFz₀ : F z₀ = w₀ := by simp [F, z₀, w₀, (A.extChart i).left_inv hx₀.1.1]
  have hGw₀ : G w₀ = z₀ := by simp [G, z₀, w₀, (A.extChart j).left_inv hx₀.2.1]
  have hGF : ∀ z ∈ Si, G (F z) = z := fun z hz ↦ by
    change A.extChart i ((A.extChart j).symm (A.extChart j ((A.extChart i).symm z))) = z
    rw [(A.extChart j).left_inv hz.2.1, (A.extChart i).right_inv (A.box_subset_target i hz.1)]
  have hFG : ∀ w ∈ Sj, F (G w) = w := fun w hw ↦ by
    change A.extChart j ((A.extChart i).symm (A.extChart i ((A.extChart j).symm w))) = w
    rw [(A.extChart i).left_inv hw.2.1, (A.extChart j).right_inv (A.box_subset_target j hw.1)]
  let DF0 := fderivWithin ℝ F Si z₀
  let DG0 := fderivWithin ℝ G Sj w₀
  let DH0 := fderivWithin ℝ H Si z₀
  have hF_df0 := (hF_cd.differentiableOn (by simp) z₀ hz₀_Si).hasFDerivWithinAt
  have hG_df0 := (hG_cd.differentiableOn (by simp) w₀ hw₀_Sj).hasFDerivWithinAt
  have hH_df0 := (hH_cd.differentiableOn (by simp) z₀ hz₀_Si).hasFDerivWithinAt
  have hDGDF : DG0.comp DF0 = ContinuousLinearMap.id ℝ _ := by
    have hG0 : HasFDerivWithinAt G DG0 Sj (F z₀) := by rw [hFz₀]; exact hG_df0
    exact (hSi_ud z₀ hz₀_Si).eq (hG0.comp z₀ hF_df0 hF_maps)
      ((hasFDerivWithinAt_id z₀ Si).congr hGF (hGF z₀ hz₀_Si))
  have hDFDG : DF0.comp DG0 = ContinuousLinearMap.id ℝ _ := by
    have hF0 : HasFDerivWithinAt F DF0 Si (G w₀) := by rw [hGw₀]; exact hF_df0
    exact (hSj_ud w₀ hw₀_Sj).eq (hF0.comp w₀ hG_df0 hG_maps)
      ((hasFDerivWithinAt_id w₀ Sj).congr hFG (hFG w₀ hw₀_Sj))
  have hP'H : P'.comp DH0 = P'.comp DF0 := by
    have h1 := P'.hasFDerivWithinAt.comp z₀ hH_df0 (mapsTo_univ _ _)
    have h2 := P'.hasFDerivWithinAt.comp z₀ hF_df0 (mapsTo_univ _ _)
    have heq : ∀ z, P' (H z) = P' (F z) := fun z ↦ by
      ext a
      refine Fin.cases ?_ (fun k ↦ ?_) a
      · simp [P', projTangCLM_apply_zero]
      · simp [P', H, projTangCLM_apply_succ]
    exact (hSi_ud z₀ hz₀_Si).eq (h1.congr (fun z _ ↦ (heq z).symm) (heq z₀).symm) h2
  have hP0_DF_P' : P0.comp (DF0.comp P') = 0 :=
    A.projZero_comp_fderivWithin_transition_comp_projTang i j hi hj hx₀ hz₀_0
  have hP0_DG_P' : P0.comp (DG0.comp P') = 0 :=
    A.projZero_comp_fderivWithin_transition_comp_projTang j i hj hi ⟨hx₀.2, hx₀.1⟩ hw₀_0
  have hP'DGP' : P'.comp (DG0.comp P') = DG0.comp P' := by
    have h1 : (P0 + P').comp (DG0.comp P') = DG0.comp P' := by
      rw [projZeroCLM_add_projTangCLM, ContinuousLinearMap.id_comp]
    rwa [ContinuousLinearMap.add_comp, hP0_DG_P', zero_add] at h1
  have hP'DFP' : P'.comp (DF0.comp P') = DF0.comp P' := by
    have h1 : (P0 + P').comp (DF0.comp P') = DF0.comp P' := by
      rw [projZeroCLM_add_projTangCLM, ContinuousLinearMap.id_comp]
    rwa [ContinuousLinearMap.add_comp, hP0_DF_P', zero_add] at h1
  let B := P'.comp (DG0.comp P')
  let L := P0 + DH0.comp P'
  let Linv := P0 + B - P0.comp (DH0.comp B)
  have hLLinv : L.comp Linv = ContinuousLinearMap.id ℝ _ := by
    have hP'B : P'.comp B = B := by
      dsimp only [P', B]; rw [← ContinuousLinearMap.comp_assoc, projTangCLM_comp_projTangCLM]
    have hP'Linv : P'.comp Linv = B := by
      dsimp only [P0, P', Linv]
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add,
        projTangCLM_comp_projZeroCLM, zero_add, hP'B, ← ContinuousLinearMap.comp_assoc,
        projTangCLM_comp_projZeroCLM, ContinuousLinearMap.zero_comp, sub_zero]
    have hP0Linv : P0.comp Linv = P0 - P0.comp (DH0.comp B) := by
      have hP0B : P0.comp B = 0 := by
        dsimp only [P0, P', B]
        rw [← ContinuousLinearMap.comp_assoc, projZeroCLM_comp_projTangCLM,
          ContinuousLinearMap.zero_comp]
      dsimp only [Linv]
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add, hP0B, add_zero]
      dsimp only [P0]
      rw [projZeroCLM_comp_projZeroCLM, ← ContinuousLinearMap.comp_assoc,
        projZeroCLM_comp_projZeroCLM]
    have hP'DH0B : P'.comp (DH0.comp B) = P' := by
      calc P'.comp (DH0.comp B)
          = (P'.comp DH0).comp B := (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = (P'.comp DF0).comp (DG0.comp P') := by
            rw [hP'H]; dsimp only [B]; rw [hP'DGP']
        _ = P'.comp ((DF0.comp DG0).comp P') := by simp only [ContinuousLinearMap.comp_assoc]
        _ = P' := by rw [hDFDG, ContinuousLinearMap.id_comp, projTangCLM_comp_projTangCLM]
    calc L.comp Linv
        = P0.comp Linv + DH0.comp (P'.comp Linv) := by
          simp only [L, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc]
      _ = P0 - P0.comp (DH0.comp B) + (P0 + P').comp (DH0.comp B) := by
          rw [hP0Linv, hP'Linv, projZeroCLM_add_projTangCLM, ContinuousLinearMap.id_comp]
      _ = P0 + P'.comp (DH0.comp B) := by rw [ContinuousLinearMap.add_comp]; abel
      _ = ContinuousLinearMap.id ℝ _ := by rw [hP'DH0B, projZeroCLM_add_projTangCLM]
  have hLinvL : Linv.comp L = ContinuousLinearMap.id ℝ _ := by
    have hP'L : P'.comp L = DF0.comp P' := by
      calc P'.comp L
          = P'.comp P0 + (P'.comp DH0).comp P' := by
            simp only [L, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_assoc]
        _ = P'.comp (DF0.comp P') := by
            rw [projTangCLM_comp_projZeroCLM, zero_add, hP'H, ContinuousLinearMap.comp_assoc]
        _ = DF0.comp P' := hP'DFP'
    have hBL : B.comp L = P' := by
      calc B.comp L
          = P'.comp (DG0.comp (P'.comp L)) := by simp only [B, ContinuousLinearMap.comp_assoc]
        _ = P'.comp ((DG0.comp DF0).comp P') := by rw [hP'L, ContinuousLinearMap.comp_assoc]
        _ = P' := by rw [hDGDF, ContinuousLinearMap.id_comp, projTangCLM_comp_projTangCLM]
    have hP0L : P0.comp L = P0 + P0.comp (DH0.comp P') := by
      dsimp only [L, P0]
      rw [ContinuousLinearMap.comp_add, projZeroCLM_comp_projZeroCLM]
    calc Linv.comp L
        = P0.comp L + B.comp L - P0.comp (DH0.comp (B.comp L)) := by
          simp only [Linv, ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp,
            ContinuousLinearMap.comp_assoc]
      _ = P0 + P' := by rw [hP0L, hBL]; abel
      _ = ContinuousLinearMap.id ℝ _ := projZeroCLM_add_projTangCLM n
  refine ⟨ContinuousLinearEquiv.equivOfInverse L Linv
    (fun v ↦ by simpa using congrArg (fun M ↦ M v) hLinvL)
    (fun v ↦ by simpa using congrArg (fun M ↦ M v) hLLinv), rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ X] in
private lemma boundary_rem_mvt (A : AdaptedAtlas ρ) {i : Fin A.card} (hi : A.isBdy i = true)
    {Si : Set (TauCeti.CoordinateSpace (n + 1))} {z₀ : TauCeti.CoordinateSpace (n + 1)}
    (hz₀_0 : z₀ 0 = 0)
    {r₂ η₀ δ ε M R : ℝ} (hη₀_r₂ : η₀ ≤ r₂ / 4)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (hδ_η₀ : δ ≤ η₀ / 2)
    (hε_pos : 0 < ε) (hM_pos : 0 < M)
    (hexpR_η₀ : Real.exp (-R) ≤ η₀ / 2) (hexpR_eps : Real.exp (-R) ≤ ε * δ / M)
    (hD_sub : Metric.closedBall z₀ r₂ ∩ Set.range (𝓡∂ (n + 1)) ⊆ Si)
    {Erem : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1)}
    (hErem_cd : ContDiffOn ℝ ∞ Erem Si) (hErem_z0 : Erem z₀ = 0)
    (hM_bd : ∀ z ∈ Metric.closedBall z₀ r₂ ∩ Set.range (𝓡∂ (n + 1)),
      ‖fderivWithin ℝ Erem Si z‖ ≤ M)
    (hη₀_eps : ∀ z ∈ Metric.closedBall z₀ η₀ ∩ Set.range (𝓡∂ (n + 1)),
      ‖(fderivWithin ℝ Erem Si z).comp (projTangCLM n)‖ ≤ ε)
    {t : TauCeti.CoordinateSpace (n + 1)} (ht0 : t 0 ≤ -R)
    (htP' : ‖projTangCLM n (t - z₀)‖ ≤ δ) :
    ‖Erem (A.chartMap i t)‖ ≤ 2 * ε * δ ∧
      ‖(fderivWithin ℝ Erem Si (A.chartMap i t)).comp
        ((A.chartMap i t) 0 • projZeroCLM n + projTangCLM n)‖ ≤ 2 * ε := by
  let P0 := projZeroCLM n
  let P' := projTangCLM n
  let Hset := Set.range (𝓡∂ (n + 1))
  let D := Metric.closedBall z₀ r₂ ∩ Hset
  let z := A.chartMap i t
  let zbdy := z₀ + P' (t - z₀)
  have hη₀_pos : 0 < η₀ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hz_0 : z 0 = Real.exp (t 0) := A.chartMap_apply_zero_of_isBdy hi t
  have hz_0_le : z 0 ≤ Real.exp (-R) := by rw [hz_0]; exact Real.exp_le_exp.mpr ht0
  have hz_0_pos : 0 < z 0 := by rw [hz_0]; exact Real.exp_pos _
  have hz_η₀ : z ∈ Metric.closedBall z₀ η₀ ∩ Hset := by
    refine ⟨?_, range_pos_subset_range n hz_0_pos⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : z - z₀ = z 0 • e0Vec n + P' (t - z₀) := by
      ext a
      refine Fin.cases ?_ (fun k ↦ ?_) a
      · simp [hz₀_0, P', projTangCLM_apply_zero]
      · simp [z, A.chartMap_apply_succ, P', projTangCLM_apply_succ]
    calc ‖z - z₀‖ = ‖z 0 • e0Vec n + P' (t - z₀)‖ := by rw [hdiff]
      _ ≤ ‖z 0 • e0Vec n‖ + ‖P' (t - z₀)‖ := norm_add_le _ _
      _ = z 0 + ‖P' (t - z₀)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hz_0_pos.le, norm_e0Vec, mul_one]
      _ ≤ η₀ / 2 + η₀ / 2 := by linarith [hz_0_le, hexpR_η₀, htP', hδ_η₀]
      _ = η₀ := by ring
  have hz_D : z ∈ D := ⟨Metric.mem_closedBall.mpr
    (le_trans (Metric.mem_closedBall.mp hz_η₀.1) (by linarith [hη₀_r₂, hr₂_pos])), hz_η₀.2⟩
  have hseg1 : ‖Erem zbdy‖ ≤ ε * δ := by
    let γ1 : ℝ → TauCeti.CoordinateSpace (n + 1) := fun s ↦ z₀ + s • P' (t - z₀)
    have hγ1_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ1 s ∈ Metric.closedBall z₀ η₀ ∩ Hset := by
      intro s hs
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, show γ1 s - z₀ = s • P' (t - z₀) by simp [γ1],
          norm_smul, Real.norm_of_nonneg hs.1]
        have h1 : s * ‖P' (t - z₀)‖ ≤ 1 * δ := mul_le_mul hs.2 htP' (norm_nonneg _) zero_le_one
        linarith [hδ_η₀, hη₀_pos]
      · change γ1 s ∈ Set.range (𝓡∂ (n + 1))
        rw [range_modelWithCornersEuclideanHalfSpace]
        change 0 ≤ z₀ 0 + s * (P' (t - z₀)) 0
        rw [hz₀_0, projTangCLM_apply_zero]; linarith
    have hγ1_Si : MapsTo γ1 (Set.Icc (0 : ℝ) 1) Si := fun s hs ↦ hD_sub
      ⟨Metric.mem_closedBall.mpr (le_trans (Metric.mem_closedBall.mp (hγ1_mem s hs).1)
        (by linarith [hη₀_r₂, hr₂_pos])), (hγ1_mem s hs).2⟩
    have hγ1_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (Erem ∘ γ1)
        (((fderivWithin ℝ Erem Si (γ1 s)).comp P') (t - z₀)) (Set.Icc (0 : ℝ) 1) s :=
      fun s hs ↦ ((hErem_cd.differentiableOn (by simp) (γ1 s) (hγ1_Si hs)).hasFDerivWithinAt
        ).comp_hasDerivWithinAt s (by simpa [γ1] using ((hasDerivAt_const s z₀).fun_add
          ((hasDerivAt_id' s).smul_const (P' (t - z₀)))).hasDerivWithinAt) hγ1_Si
    have hbd1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖((fderivWithin ℝ Erem Si (γ1 s)).comp P') (t - z₀)‖ ≤ ε * δ := fun s hs ↦ by
      have hpp : P' (P' (t - z₀)) = P' (t - z₀) :=
        congrArg (fun M ↦ M (t - z₀)) (projTangCLM_comp_projTangCLM n)
      have heq : ((fderivWithin ℝ Erem Si (γ1 s)).comp P') (t - z₀) =
          ((fderivWithin ℝ Erem Si (γ1 s)).comp P') (P' (t - z₀)) := by
        simp only [ContinuousLinearMap.comp_apply, hpp]
      rw [heq]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hη₀_eps (γ1 s) (hγ1_mem s hs)) htP' (norm_nonneg _) hε_pos.le)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hγ1_deriv hbd1
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    rw [show (Erem ∘ γ1) 1 = Erem zbdy by simp [γ1, zbdy],
      show (Erem ∘ γ1) 0 = 0 by simp [γ1, hErem_z0], sub_zero, sub_zero, norm_one, mul_one] at hmvt
    exact hmvt
  have hseg2 : ‖Erem z - Erem zbdy‖ ≤ ε * δ := by
    let γ2 : ℝ → TauCeti.CoordinateSpace (n + 1) := fun s ↦ zbdy + s • (z 0 • e0Vec n)
    have hz_eq : zbdy + z 0 • e0Vec n = z := by
      ext a
      refine Fin.cases ?_ (fun k ↦ ?_) a
      · simp [zbdy, hz₀_0, P', projTangCLM_apply_zero]
      · simp [zbdy, z, A.chartMap_apply_succ, P', projTangCLM_apply_succ]
    have hγ2_D : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ2 s ∈ D := by
      intro s hs
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm,
          show γ2 s - z₀ = P' (t - z₀) + (s * z 0) • e0Vec n by simp [γ2, zbdy, smul_smul]; abel]
        calc ‖P' (t - z₀) + (s * z 0) • e0Vec n‖
            ≤ ‖P' (t - z₀)‖ + ‖(s * z 0) • e0Vec n‖ := norm_add_le _ _
          _ = ‖P' (t - z₀)‖ + s * z 0 := by
              rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hz_0_pos.le),
                norm_e0Vec, mul_one]
          _ ≤ δ + 1 * Real.exp (-R) := by
              have hsz := mul_le_mul hs.2 hz_0_le hz_0_pos.le zero_le_one; linarith
          _ ≤ r₂ := by linarith [hδ_η₀, hexpR_η₀, hη₀_r₂, hr₂_pos]
      · change γ2 s ∈ Set.range (𝓡∂ (n + 1))
        rw [range_modelWithCornersEuclideanHalfSpace]
        change 0 ≤ z₀ 0 + (P' (t - z₀)) 0 + s * (z 0 * e0Vec n 0)
        rw [hz₀_0, projTangCLM_apply_zero, e0Vec_apply_zero]; nlinarith [hs.1, hz_0_pos]
    have hγ2_Si : MapsTo γ2 (Set.Icc (0 : ℝ) 1) Si := fun s hs ↦ hD_sub (hγ2_D s hs)
    have hγ2_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (Erem ∘ γ2)
        ((fderivWithin ℝ Erem Si (γ2 s)) (z 0 • e0Vec n)) (Set.Icc (0 : ℝ) 1) s :=
      fun s hs ↦ ((hErem_cd.differentiableOn (by simp) (γ2 s) (hγ2_Si hs)).hasFDerivWithinAt
        ).comp_hasDerivWithinAt s (by simpa [γ2] using ((hasDerivAt_const s zbdy).fun_add
          ((hasDerivAt_id' s).smul_const (z 0 • e0Vec n))).hasDerivWithinAt) hγ2_Si
    have hbd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(fderivWithin ℝ Erem Si (γ2 s)) (z 0 • e0Vec n)‖ ≤ ε * δ := fun s hs ↦ by
      calc ‖(fderivWithin ℝ Erem Si (γ2 s)) (z 0 • e0Vec n)‖
          ≤ ‖fderivWithin ℝ Erem Si (γ2 s)‖ * ‖z 0 • e0Vec n‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderivWithin ℝ Erem Si (γ2 s)‖ * z 0 := by
            rw [norm_smul, Real.norm_of_nonneg hz_0_pos.le, norm_e0Vec, mul_one]
        _ ≤ M * (ε * δ / M) :=
            mul_le_mul (hM_bd (γ2 s) (hγ2_D s hs)) (hz_0_le.trans hexpR_eps) hz_0_pos.le hM_pos.le
        _ = ε * δ := by field_simp [hM_pos.ne']
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hγ2_deriv hbd2
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    rw [show (Erem ∘ γ2) 1 = Erem z by simp [γ2, hz_eq],
      show (Erem ∘ γ2) 0 = Erem zbdy by simp [γ2], sub_zero, norm_one, mul_one] at hmvt
    exact hmvt
  refine ⟨?_, ?_⟩
  · have htri : ‖Erem z‖ ≤ ‖Erem z - Erem zbdy‖ + ‖Erem zbdy‖ := by
      simpa [sub_add_cancel] using norm_add_le (Erem z - Erem zbdy) (Erem zbdy)
    linarith [hseg1, hseg2]
  · rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    calc ‖z 0 • ((fderivWithin ℝ Erem Si z).comp P0) + (fderivWithin ℝ Erem Si z).comp P'‖
        ≤ ‖z 0 • ((fderivWithin ℝ Erem Si z).comp P0)‖ +
            ‖(fderivWithin ℝ Erem Si z).comp P'‖ := norm_add_le _ _
      _ ≤ z 0 * (‖fderivWithin ℝ Erem Si z‖ * ‖P0‖) + ε := by
          rw [norm_smul, Real.norm_of_nonneg hz_0_pos.le]
          gcongr
          · exact ContinuousLinearMap.opNorm_comp_le _ _
          · exact hη₀_eps z hz_η₀
      _ ≤ (ε * δ / M) * (M * 1) + ε := by
          have hprod : ‖fderivWithin ℝ Erem Si z‖ * ‖P0‖ ≤ M * 1 :=
            mul_le_mul (hM_bd z hz_D) (norm_projZeroCLM_le n) (norm_nonneg _) hM_pos.le
          have h1 := mul_le_mul (hz_0_le.trans hexpR_eps) hprod (by positivity) (by positivity)
          linarith
      _ = ε * δ + ε := by field_simp [hM_pos.ne']
      _ ≤ 2 * ε := by nlinarith [hδ_le1, hε_pos]

private lemma exists_local_transition_globalCbDiff_boundary (A : AdaptedAtlas ρ)
    (i j : Fin A.card) {x₀ : X} (hx₀ : x₀ ∈ A.chartOpen i ∩ A.chartOpen j)
    (hnot : ¬ (𝓡∂ (n + 1)).IsInteriorPoint x₀) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ A.chartOpen i ∩ A.chartOpen j ∧
      ∃ Φ : GlobalCbDiff (n + 1),
        ∀ t ∈ A.chartDom i, A.chartPt i t ∈ U →
          Φ.toFun t = A.chartMapInv j (A.extChart j (A.chartPt i t)) := by
  let P0 := projZeroCLM n
  let P' := projTangCLM n
  let Hset := Set.range (𝓡∂ (n + 1))
  have hi : A.isBdy i = true := A.isBdy_of_not_isInteriorPoint hx₀.1 hnot
  have hj : A.isBdy j = true := A.isBdy_of_not_isInteriorPoint hx₀.2 hnot
  let z₀ := A.extChart i x₀
  have hz₀_0 : z₀ 0 = 0 := A.extChart_zero_eq_zero_of_not_isInteriorPoint hx₀.1 hnot
  have hw₀_0 : (A.extChart j x₀) 0 = 0 :=
    A.extChart_zero_eq_zero_of_not_isInteriorPoint hx₀.2 hnot
  let Si := {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
  obtain ⟨Vi, hVi_open, hVi_eq⟩ := A.isOpen_overlap_in_range i j
  have hSi_ud : UniqueDiffOn ℝ Si := by
    change UniqueDiffOn ℝ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
    rw [hVi_eq, Set.inter_comm]; exact (𝓡∂ (n + 1)).uniqueDiffOn.inter hVi_open
  have hz₀_Si : z₀ ∈ Si := ⟨hx₀.1.2, by simpa [z₀, (A.extChart i).left_inv hx₀.1.1] using hx₀.2⟩
  let F := fun z ↦ A.extChart j ((A.extChart i).symm z)
  let aFun := fun z ↦ A.bRatio j i ((A.extChart i).symm z)
  let H := fun z ↦ Real.log (aFun z) • e0Vec n + P' (F z)
  let DH0 := fderivWithin ℝ H Si z₀
  have hH_cd : ContDiffOn ℝ ∞ H Si := by
    have h1 : ContMDiffOn 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) (𝓡∂ (n + 1)) ∞
        (A.extChart i).symm Si := by
      rw [A.extChart_def i]
      exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (n := ∞) (A.center i)).mono
        (by intro z hz; rw [← A.extChart_def i]; exact A.box_subset_target i hz.1)
    have ha_cd : ContDiffOn ℝ ∞ aFun Si := ((A.bRatio j i).contMDiff.comp_contMDiffOn h1).contDiffOn
    have hlog : ContDiffOn ℝ ∞ (fun z ↦ Real.log (aFun z)) Si := fun z hz ↦
      (ha_cd z hz).log (A.bRatio_pos j i _).ne'
    exact (hlog.smul contDiffOn_const).add
      (P'.contDiff.contDiffOn.comp (A.extChart_symm_comp_contDiffOn i j) (mapsTo_univ _ _))
  obtain ⟨e, he_eq⟩ := A.boundary_linear_equiv i j hi hj hx₀ hz₀_0 hw₀_0
  have hz₀_Vi : z₀ ∈ Vi := by
    have h : z₀ ∈ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} := hz₀_Si
    rw [hVi_eq] at h; exact h.1
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hVi_open z₀ hz₀_Vi
  let r₂ : ℝ := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  let D := Metric.closedBall z₀ r₂ ∩ Hset
  have hD_sub : D ⊆ Si := fun z hz ↦ by
    change z ∈ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j}
    rw [hVi_eq]
    exact ⟨hr₁_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz.1)
      (half_lt_self hr₁_pos))), hz.2⟩
  have hHset_closed : IsClosed Hset := by
    have hEq : Hset = {z : TauCeti.CoordinateSpace (n + 1) | 0 ≤ z 0} :=
      range_modelWithCornersEuclideanHalfSpace (n + 1)
    rw [hEq]
    exact isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
  have hD_comp : IsCompact D := (isCompact_closedBall z₀ r₂).inter_right hHset_closed
  let Erem := fun z ↦ H z - H z₀ - DH0 (P' (z - z₀))
  have hErem_cd : ContDiffOn ℝ ∞ Erem Si :=
    (hH_cd.sub contDiffOn_const).sub
      ((DH0.comp P').contDiff.contDiffOn.comp (contDiffOn_id.sub contDiffOn_const)
        (mapsTo_univ _ _))
  have hErem_fderiv : ∀ z ∈ Si, fderivWithin ℝ Erem Si z =
      fderivWithin ℝ H Si z - DH0.comp P' := fun z hz ↦ by
    have h1 : HasFDerivWithinAt (fun u ↦ H u - H z₀) (fderivWithin ℝ H Si z) Si z :=
      (hH_cd.differentiableOn (by simp) z hz).hasFDerivWithinAt.sub_const (H z₀)
    have h2 : HasFDerivWithinAt (fun u ↦ DH0 (P' (u - z₀))) (DH0.comp P') Si z := by
      have hsub : (fun u ↦ DH0 (P' (u - z₀))) = fun u ↦ (DH0.comp P') u - (DH0.comp P') z₀ :=
        funext fun u ↦ by simp [map_sub]
      rw [hsub]; exact (DH0.comp P').hasFDerivWithinAt.sub_const _
    exact (h1.fun_sub h2).fderivWithin (hSi_ud z hz)
  have hErem_fderiv_cont : ContinuousOn (fderivWithin ℝ Erem Si) Si :=
    (hErem_cd.fderivWithin hSi_ud (m := ∞) (by simp)).continuousOn
  obtain ⟨M0, hM0⟩ := hD_comp.exists_bound_of_continuousOn ((hErem_fderiv_cont.mono hD_sub).norm)
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ z ∈ D, ‖fderivWithin ℝ Erem Si z‖ ≤ M := fun z hz ↦ by
    have hb := hM0 z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  obtain ⟨Cθ, hCθ_nn, hCθ⟩ := exists_bound_iteratedFDeriv_negStep 1
  obtain ⟨Cβ, hCβ_nn, hCβ⟩ := exists_bound_iteratedFDeriv_radialBump (n + 1) 1
  have hCθ_d : ∀ s : ℝ, ‖fderiv ℝ negStep s‖ ≤ Cθ := fun s ↦ by
    simpa [norm_iteratedFDeriv_one] using hCθ s
  have hCβ_d : ∀ x, ‖fderiv ℝ radialBump x‖ ≤ Cβ := fun x ↦ by
    simpa [norm_iteratedFDeriv_one] using hCβ x
  let ε : ℝ := 1 / (4 * (‖e.symm.toContinuousLinearMap‖ + 1) * (Cθ + Cβ + 1))
  have hε_pos : 0 < ε := by positivity
  have hP'0 : (fderivWithin ℝ Erem Si z₀).comp P' = 0 := by
    rw [hErem_fderiv z₀ hz₀_Si, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
      projTangCLM_comp_projTangCLM, sub_self]
  have hcomp_cont : ContinuousWithinAt (fun z ↦ (fderivWithin ℝ Erem Si z).comp P') Si z₀ :=
    ((ContinuousLinearMap.compL ℝ (TauCeti.CoordinateSpace (n + 1))
      (TauCeti.CoordinateSpace (n + 1)) (TauCeti.CoordinateSpace (n + 1))).flip
        P').continuous.continuousAt.comp_continuousWithinAt (hErem_fderiv_cont z₀ hz₀_Si)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousWithinAt_iff.mp hcomp_cont ε hε_pos
  let η₀ : ℝ := min (r₂ / 4) (η₁ / 2)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (half_pos hη₁_pos)
  have hη₀_r₂ : η₀ ≤ r₂ / 4 := min_le_left _ _
  have hη₀_eps : ∀ z ∈ Metric.closedBall z₀ η₀ ∩ Hset,
      ‖(fderivWithin ℝ Erem Si z).comp P'‖ ≤ ε := fun z hz ↦ by
    have hDmem : z ∈ D := ⟨Metric.mem_closedBall.mpr
      (le_trans (Metric.mem_closedBall.mp hz.1) (by linarith [hη₀_r₂, hr₂_pos])), hz.2⟩
    have hlt : dist z z₀ < η₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hz.1)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁_pos))
    exact le_of_lt (by simpa [dist_eq_norm, hP'0] using hη₁ (hD_sub hDmem) hlt)
  let δ : ℝ := min 1 (η₀ / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hη₀_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_η₀ : δ ≤ η₀ / 2 := min_le_right _ _
  let mExp : ℝ := min (η₀ / 2) (ε * δ / M)
  have hmExp_pos : 0 < mExp := lt_min (half_pos hη₀_pos) (by positivity)
  let R : ℝ := -Real.log mExp
  have hexpR : Real.exp (-R) = mExp := by simp [R, Real.exp_log hmExp_pos]
  have hexpR_η₀ : Real.exp (-R) ≤ η₀ / 2 := by rw [hexpR]; exact min_le_left _ _
  have hexpR_eps : Real.exp (-R) ≤ ε * δ / M := by rw [hexpR]; exact min_le_right _ _
  let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
  let φ1 := fun t ↦ negStep (p0 t + R)
  let φ2 := fun t ↦ radialBump (δ⁻¹ • P' t + (-(δ⁻¹ • P' z₀)))
  let φ := fun t ↦ φ1 t * φ2 t
  let Rpert := fun t ↦ φ t • Erem (A.chartMap i t)
  have hφ2_eq : ∀ t, φ2 t = radialBump (δ⁻¹ • P' (t - z₀)) := fun t ↦ by
    dsimp only [φ2]; congr 1; rw [map_sub, smul_sub, sub_eq_add_neg]
  have hφ1_cd : ContDiff ℝ ∞ φ1 := contDiff_negStep.comp (p0.contDiff.add contDiff_const)
  have hφ2_cd : ContDiff ℝ ∞ φ2 :=
    (contDiff_radialBump (n + 1)).comp ((δ⁻¹ • P').contDiff.add contDiff_const)
  have hφ_cd : ContDiff ℝ ∞ φ := hφ1_cd.mul hφ2_cd
  let Wgood := {t : TauCeti.CoordinateSpace (n + 1) |
    t 0 < -R + Real.log 2 ∧ ‖P' (t - z₀)‖ < 2 * δ}
  let Wzero := {t : TauCeti.CoordinateSpace (n + 1) | -R < t 0 ∨ δ < ‖P' (t - z₀)‖}
  have hWgood_open : IsOpen Wgood :=
    (isOpen_lt p0.continuous continuous_const).inter
      (isOpen_lt (P'.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const)
  have hWzero_open : IsOpen Wzero :=
    (isOpen_lt continuous_const p0.continuous).union
      (isOpen_lt continuous_const (P'.continuous.comp (continuous_id.sub continuous_const)).norm)
  have hWgood_maps : ∀ t ∈ Wgood, A.chartMap i t ∈ D ∧ 0 < (A.chartMap i t) 0 := fun t ht ↦ by
    have hpos : 0 < (A.chartMap i t) 0 := by
      rw [A.chartMap_apply_zero_of_isBdy hi]; exact Real.exp_pos _
    refine ⟨⟨?_, range_pos_subset_range n hpos⟩, hpos⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : A.chartMap i t - z₀ = Real.exp (t 0) • e0Vec n + P' (t - z₀) := by
      ext a
      refine Fin.cases ?_ (fun k ↦ ?_) a
      · simp [A.chartMap_apply_zero_of_isBdy hi, hz₀_0, P', projTangCLM_apply_zero]
      · simp [A.chartMap_apply_succ, P', projTangCLM_apply_succ]
    have hexp_lt : Real.exp (t 0) < η₀ := by
      have hlt : Real.exp (t 0) < Real.exp (-R + Real.log 2) := Real.exp_lt_exp.mpr ht.1
      rw [Real.exp_add, Real.exp_log zero_lt_two] at hlt
      linarith [hexpR_η₀]
    calc ‖A.chartMap i t - z₀‖
        = ‖Real.exp (t 0) • e0Vec n + P' (t - z₀)‖ := by rw [hdiff]
      _ ≤ ‖Real.exp (t 0) • e0Vec n‖ + ‖P' (t - z₀)‖ := norm_add_le _ _
      _ = Real.exp (t 0) + ‖P' (t - z₀)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_e0Vec, mul_one]
      _ ≤ η₀ + 2 * δ := by linarith [ht.2]
      _ ≤ r₂ := by linarith [hη₀_r₂, hδ_η₀]
  have hErem_comp_cd : ContDiffOn ℝ ∞ (fun t ↦ Erem (A.chartMap i t)) Wgood := by
    intro t ht
    obtain ⟨hDmem, hpos⟩ := hWgood_maps t ht
    have hSi_mem : A.chartMap i t ∈ Si := hD_sub hDmem
    have hVi_mem : A.chartMap i t ∈ Vi := by
      have h : A.chartMap i t ∈ {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} := hSi_mem
      rw [hVi_eq] at h; exact h.1
    have hSi_nhds : Si ∈ 𝓝 (A.chartMap i t) := by
      change {z ∈ A.box i | (A.extChart i).symm z ∈ A.chartOpen j} ∈ 𝓝 (A.chartMap i t)
      rw [hVi_eq]
      exact Filter.mem_of_superset ((hVi_open.inter (isOpen_range_pos n)).mem_nhds ⟨hVi_mem, hpos⟩)
        fun z hz ↦ ⟨hz.1, range_pos_subset_range n hz.2⟩
    exact (((hErem_cd _ hSi_mem).contDiffAt hSi_nhds).comp t
      (A.contDiff_chartMap i).contDiffAt).contDiffWithinAt
  have hRpert_zero : ∀ t ∈ Wzero, Rpert =ᶠ[𝓝 t] 0 := fun t ht ↦ by
    filter_upwards [hWzero_open.mem_nhds ht] with y hy
    change (φ1 y * φ2 y) • Erem (A.chartMap i y) = 0
    rcases hy with hy1 | hy2
    · rw [show φ1 y = 0 from negStep_eq_zero (by change 0 ≤ y 0 + R; linarith),
        zero_mul, zero_smul]
    · have hge : (1 : ℝ) ≤ ‖δ⁻¹ • P' (y - z₀)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
        have h1 := mul_le_mul_of_nonneg_left hy2.le (inv_nonneg.mpr hδ_pos.le)
        rwa [inv_mul_cancel₀ hδ_pos.ne'] at h1
      rw [hφ2_eq y, show radialBump (δ⁻¹ • P' (y - z₀)) = 0 from radialBump_eq_zero hge,
        mul_zero, zero_smul]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hRpert_cd : ContDiff ℝ ∞ Rpert := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ Wzero
    · exact contDiffAt_const.congr_of_eventuallyEq (hRpert_zero t ht)
    · have ht_good : t ∈ Wgood :=
        ⟨by linarith [le_of_not_gt (fun h ↦ ht (Or.inl h))],
          by linarith [le_of_not_gt (fun h ↦ ht (Or.inr h))]⟩
      exact ((hφ_cd.contDiffOn.smul hErem_comp_cd) t ht_good).contDiffAt
        (hWgood_open.mem_nhds ht_good)
  have hφ_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedFDeriv ℝ k φ t‖ ≤ C :=
    exists_bound_iteratedFDeriv_mul hφ1_cd hφ2_cd
      (exists_bound_iteratedFDeriv_comp_affine contDiff_negStep exists_bound_iteratedFDeriv_negStep
        p0 R)
      (exists_bound_iteratedFDeriv_comp_affine (contDiff_radialBump (n + 1))
        (exists_bound_iteratedFDeriv_radialBump (n + 1)) (δ⁻¹ • P') (-(δ⁻¹ • P' z₀)))
  have hRpert_bd : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedFDeriv ℝ k Rpert t‖ ≤ C := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hErem_D_bd : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ D, ‖iteratedFDerivWithin ℝ m Erem Si z‖ ≤ C := fun m ↦ by
      obtain ⟨C, hC⟩ := hD_comp.exists_bound_of_continuousOn
        (((hErem_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hSi_ud).mono
          hD_sub).norm)
      refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
      have hb := hC z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
    choose CE hCE_nn hCE using hErem_D_bd
    choose Cφ hCφ_nn hCφ using hφ_bd
    let CEtot : ℝ := ∑ m ∈ Finset.range (k + 1), CE m
    have hCEtot_nn : 0 ≤ CEtot := Finset.sum_nonneg fun m _ ↦ hCE_nn m
    let Kchart : ℝ := 2 + Real.exp (-R)
    have hKchart_ge1 : 1 ≤ Kchart := by linarith [Real.exp_pos (-R)]
    let Btot : ℝ := ∑ m ∈ Finset.range (k + 1),
      (k.choose m : ℝ) * Cφ m * ((Nat.factorial (k - m) : ℝ) * CEtot * Kchart ^ (k - m))
    have hBtot_nn : 0 ≤ Btot := Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCφ_nn m)) (by positivity)
    refine ⟨Btot, hBtot_nn, fun t ↦ ?_⟩
    by_cases ht : t ∈ Wzero
    · rw [((hRpert_zero t ht).iteratedFDeriv ℝ k).eq_of_nhds,
        show (0 : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1)) =
          fun _ ↦ 0 from rfl, iteratedFDeriv_const_of_ne hk0]
      simp [hBtot_nn]
    · have ht0 : t 0 ≤ -R := le_of_not_gt (fun h ↦ ht (Or.inl h))
      have htP' : ‖P' (t - z₀)‖ ≤ δ := le_of_not_gt (fun h ↦ ht (Or.inr h))
      have ht_good : t ∈ Wgood := ⟨by linarith, by linarith⟩
      rw [← iteratedFDerivWithin_of_isOpen k hWgood_open ht_good]
      refine (norm_iteratedFDerivWithin_smul_le hφ_cd.contDiffOn hErem_comp_cd
        hWgood_open.uniqueDiffOn ht_good (by exact_mod_cast le_top)).trans ?_
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hφm : ‖iteratedFDerivWithin ℝ m φ Wgood t‖ ≤ Cφ m := by
        rw [iteratedFDerivWithin_of_isOpen m hWgood_open ht_good]; exact hCφ m t
      have hcomp_le : ‖iteratedFDerivWithin ℝ (k - m) (Erem ∘ A.chartMap i) Wgood t‖ ≤
          (Nat.factorial (k - m) : ℝ) * CEtot * Kchart ^ (k - m) := by
        refine norm_iteratedFDerivWithin_comp_le hErem_cd (A.contDiff_chartMap i).contDiffOn
          (by simp) hSi_ud hWgood_open.uniqueDiffOn
          (fun s hs ↦ hD_sub (hWgood_maps s hs).1) ht_good (C := CEtot) (D := Kchart)
          (fun r hr ↦ (hCE r _ (hWgood_maps t ht_good).1).trans
            (Finset.single_le_sum (fun l _ ↦ hCE_nn l) (Finset.mem_range.mpr (by omega))))
          (fun r hr1 _ ↦ ?_)
        rw [iteratedFDerivWithin_of_isOpen r hWgood_open ht_good]
        calc ‖iteratedFDeriv ℝ r (A.chartMap i) t‖
            ≤ 2 + Real.exp (t 0) := A.norm_iteratedFDeriv_chartMap_le i hr1 t
          _ ≤ Kchart := by linarith [Real.exp_le_exp.mpr ht0]
          _ = Kchart ^ 1 := (pow_one _).symm
          _ ≤ Kchart ^ r := pow_le_pow_right₀ hKchart_ge1 hr1
      have hch : (0 : ℝ) ≤ (k.choose m : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hφm hch) hcomp_le (norm_nonneg _)
        (mul_nonneg hch (hCφ_nn m))
  have hRpert1 : ∀ t, ‖e.symm.toContinuousLinearMap‖ * ‖fderiv ℝ Rpert t‖ ≤ 1 / 2 := by
    intro t
    by_cases ht : t ∈ Wzero
    · rw [(hRpert_zero t ht).fderiv_eq,
        show (0 : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1)) =
          fun _ ↦ 0 from rfl, fderiv_const_apply, norm_zero, mul_zero]
      norm_num
    · have ht0 : t 0 ≤ -R := le_of_not_gt (fun h ↦ ht (Or.inl h))
      have htP' : ‖P' (t - z₀)‖ ≤ δ := le_of_not_gt (fun h ↦ ht (Or.inr h))
      have ht_good : t ∈ Wgood := ⟨by linarith, by linarith⟩
      obtain ⟨hErem_z_norm, hcomp_norm⟩ := A.boundary_rem_mvt hi hz₀_0 hη₀_r₂
        hδ_pos hδ_le1 hδ_η₀ hε_pos hM_pos hexpR_η₀ hexpR_eps hD_sub hErem_cd (by simp [Erem])
        hM_bd hη₀_eps ht0 htP'
      let z := A.chartMap i t
      have hz_0 : z 0 = Real.exp (t 0) := A.chartMap_apply_zero_of_isBdy hi t
      have hz_0_pos : 0 < z 0 := by rw [hz_0]; exact Real.exp_pos _
      have hSi_mem : z ∈ Si := hD_sub (hWgood_maps t ht_good).1
      have hVi_mem : z ∈ Vi := by
        have h : z ∈ {w ∈ A.box i | (A.extChart i).symm w ∈ A.chartOpen j} := hSi_mem
        rw [hVi_eq] at h; exact h.1
      have hSi_nhds : Si ∈ 𝓝 z := by
        change {w ∈ A.box i | (A.extChart i).symm w ∈ A.chartOpen j} ∈ 𝓝 z
        rw [hVi_eq]
        exact Filter.mem_of_superset
          ((hVi_open.inter (isOpen_range_pos n)).mem_nhds ⟨hVi_mem, hz_0_pos⟩)
          fun y hy ↦ ⟨hy.1, range_pos_subset_range n hy.2⟩
      have hErem_at : HasFDerivAt Erem (fderivWithin ℝ Erem Si z) z :=
        ((hErem_cd z hSi_mem).differentiableWithinAt (by simp)).hasFDerivWithinAt.hasFDerivAt
          hSi_nhds
      have hcomp_deriv : HasFDerivAt (fun s ↦ Erem (A.chartMap i s))
          ((fderivWithin ℝ Erem Si z).comp (z 0 • P0 + P')) t := by
        have hcm : HasFDerivAt (A.chartMap i) (z 0 • P0 + P') t := by
          rw [hz_0, ← A.fderiv_chartMap_eq_of_isBdy hi t]
          exact ((A.contDiff_chartMap i).differentiable (by simp) t).hasFDerivAt
        exact hErem_at.comp t hcm
      have hφ1_deriv : ‖fderiv ℝ φ1 t‖ ≤ Cθ := by
        have h1 : HasFDerivAt φ1 ((fderiv ℝ negStep (p0 t + R)).comp p0) t :=
          (contDiff_negStep.differentiable (by simp) _).hasFDerivAt.comp t
            (p0.hasFDerivAt.add_const R)
        rw [h1.fderiv]
        have hp0_le : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [one_mul]; exact PiLp.norm_apply_le v (0 : Fin (n + 1))
        calc ‖(fderiv ℝ negStep (p0 t + R)).comp p0‖
            ≤ ‖fderiv ℝ negStep (p0 t + R)‖ * ‖p0‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Cθ * 1 := mul_le_mul (hCθ_d _) hp0_le (norm_nonneg _) hCθ_nn
          _ = Cθ := mul_one _
      have hφ2_deriv : ‖fderiv ℝ φ2 t‖ ≤ Cβ * δ⁻¹ := by
        let L2 := δ⁻¹ • P'
        have h2 : HasFDerivAt φ2
            ((fderiv ℝ radialBump (L2 t + (-(δ⁻¹ • P' z₀)))).comp L2) t :=
          ((contDiff_radialBump (n + 1)).differentiable (by simp) _).hasFDerivAt.comp t
            (L2.hasFDerivAt.add_const _)
        rw [h2.fderiv]
        have hL2_le : ‖L2‖ ≤ δ⁻¹ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
          exact (mul_le_mul_of_nonneg_left (norm_projTangCLM_le n)
            (inv_nonneg.mpr hδ_pos.le)).trans (by rw [mul_one])
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hCβ_d _) hL2_le (norm_nonneg _) hCβ_nn)
      have hφ_deriv : ‖fderiv ℝ φ t‖ ≤ (Cθ + Cβ) * δ⁻¹ := by
        have hd : HasFDerivAt φ (φ1 t • fderiv ℝ φ2 t + φ2 t • fderiv ℝ φ1 t) t :=
          ((hφ1_cd.differentiable (by simp) t).hasFDerivAt).fun_mul
            ((hφ2_cd.differentiable (by simp) t).hasFDerivAt)
        rw [hd.fderiv]
        have h1le : |φ1 t| ≤ 1 := by
          rw [abs_of_nonneg (negStep_nonneg _)]; exact negStep_le_one _
        have h2le : |φ2 t| ≤ 1 := by
          rw [abs_of_nonneg (radialBump_nonneg _)]; exact radialBump_le_one _
        have h1_le_inv : (1 : ℝ) ≤ δ⁻¹ := by
          rw [le_inv_comm₀ zero_lt_one hδ_pos, inv_one]; exact hδ_le1
        calc ‖φ1 t • fderiv ℝ φ2 t + φ2 t • fderiv ℝ φ1 t‖
            ≤ ‖φ1 t • fderiv ℝ φ2 t‖ + ‖φ2 t • fderiv ℝ φ1 t‖ := norm_add_le _ _
          _ = |φ1 t| * ‖fderiv ℝ φ2 t‖ + |φ2 t| * ‖fderiv ℝ φ1 t‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 1 * (Cβ * δ⁻¹) + 1 * (Cθ * δ⁻¹) := by
              gcongr; exact hφ1_deriv.trans (by nlinarith [hCθ_nn, h1_le_inv])
          _ = (Cθ + Cβ) * δ⁻¹ := by ring
      have hR_deriv : HasFDerivAt Rpert
          (φ t • ((fderivWithin ℝ Erem Si z).comp (z 0 • P0 + P')) +
            (fderiv ℝ φ t).smulRight (Erem z)) t :=
        ((hφ_cd.differentiable (by simp) t).hasFDerivAt).smul hcomp_deriv
      have hφ_abs_le1 : |φ t| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (negStep_nonneg _) (radialBump_nonneg _))]
        exact (mul_le_mul (negStep_le_one _) (radialBump_le_one _) (radialBump_nonneg _)
          zero_le_one).trans (by norm_num)
      have hfR_le : ‖fderiv ℝ Rpert t‖ ≤ 2 * (Cθ + Cβ + 1) * ε := by
        rw [hR_deriv.fderiv]
        calc ‖φ t • ((fderivWithin ℝ Erem Si z).comp (z 0 • P0 + P')) +
                (fderiv ℝ φ t).smulRight (Erem z)‖
            ≤ ‖φ t • ((fderivWithin ℝ Erem Si z).comp (z 0 • P0 + P'))‖ +
                ‖(fderiv ℝ φ t).smulRight (Erem z)‖ := norm_add_le _ _
          _ = |φ t| * ‖(fderivWithin ℝ Erem Si z).comp (z 0 • P0 + P')‖ +
                ‖fderiv ℝ φ t‖ * ‖Erem z‖ := by
              rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * (2 * ε) + ((Cθ + Cβ) * δ⁻¹) * (2 * ε * δ) := by gcongr
          _ = 2 * (Cθ + Cβ + 1) * ε := by field_simp [hδ_pos.ne']; ring
      have hne : (‖e.symm.toContinuousLinearMap‖ + 1) * (Cθ + Cβ + 1) ≠ 0 := by positivity
      calc ‖e.symm.toContinuousLinearMap‖ * ‖fderiv ℝ Rpert t‖
          ≤ (‖e.symm.toContinuousLinearMap‖ + 1) * (2 * (Cθ + Cβ + 1) * ε) := by gcongr; linarith
        _ = 1 / 2 := by dsimp only [ε]; field_simp [hne]; ring
  let c0 := H z₀ - DH0 (P' z₀)
  let Φ : GlobalCbDiff (n + 1) :=
    GlobalCbDiff.ofAffinePerturbation c0 e Rpert hRpert_cd hRpert_bd hRpert1
  let U : Set X := {x ∈ A.chartOpen i ∩ A.chartOpen j |
    (A.extChart i x) 0 < Real.exp (-(R + 1)) ∧ ‖P' (A.extChart i x - z₀)‖ < δ / 2}
  have hU_open : IsOpen U := by
    let Vopen : Set (TauCeti.CoordinateSpace (n + 1)) :=
      {z | z 0 < Real.exp (-(R + 1)) ∧ ‖P' (z - z₀)‖ < δ / 2}
    have hVopen : IsOpen Vopen :=
      (isOpen_lt p0.continuous continuous_const).inter
        (isOpen_lt (P'.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const)
    have hcont : ContinuousOn (A.extChart i) (A.chartOpen i ∩ A.chartOpen j) := by
      rw [A.extChart_def i]
      exact (continuousOn_extChartAt (I := 𝓡∂ (n + 1)) (A.center i)).mono
        fun x hx ↦ by simpa [← A.extChart_source_eq i] using hx.1.1
    exact hcont.isOpen_inter_preimage ((A.isOpen_chartOpen i).inter (A.isOpen_chartOpen j)) hVopen
  refine ⟨U, hU_open, ⟨hx₀, by rw [show (A.extChart i x₀) 0 = 0 from hz₀_0]; exact Real.exp_pos _,
    by simp [z₀, half_pos hδ_pos]⟩, fun x hx ↦ hx.1, Φ, fun t ht hptU ↦ ?_⟩
  have hexp_lt : Real.exp (t 0) < Real.exp (-(R + 1)) := by
    have h1 := hptU.2.1; rwa [A.extChart_chartPt ht, A.chartMap_apply_zero_of_isBdy hi] at h1
  have ht0_lt : t 0 < -(R + 1) := Real.exp_lt_exp.mp hexp_lt
  have hφ1_1 : φ1 t = 1 := negStep_eq_one (by change t 0 + R ≤ -1; linarith)
  have hP'_lt : ‖P' (t - z₀)‖ < δ / 2 := by
    have h1 := hptU.2.2
    rw [A.extChart_chartPt ht, map_sub, A.projTang_chartMap, ← map_sub] at h1; exact h1
  have hφ2_1 : φ2 t = 1 := by
    rw [hφ2_eq t]
    refine radialBump_eq_one ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    have hle := mul_le_mul_of_nonneg_left hP'_lt.le (inv_nonneg.mpr hδ_pos.le)
    have heq : δ⁻¹ * (δ / 2) = 1 / 2 := by field_simp [hδ_pos.ne']
    linarith
  have hφ_1 : φ t = 1 := by simp [φ, hφ1_1, hφ2_1]
  rw [GlobalCbDiff.ofAffinePerturbation_apply]
  have het : e t = P0 t + DH0 (P' t) := by
    simpa [P0, P', DH0, H, aFun, F, Si, z₀] using congrArg (fun M ↦ M t) he_eq
  rw [het]
  change (H z₀ - DH0 (P' z₀)) + (P0 t + DH0 (P' t)) +
      (φ t • (H (A.chartMap i t) - H z₀ - DH0 (P' (A.chartMap i t - z₀)))) =
    A.chartMapInv j (A.extChart j (A.chartPt i t))
  rw [hφ_1, one_smul, map_sub, A.projTang_chartMap, map_sub]
  have hcancel : (H z₀ - DH0 (P' z₀)) + (P0 t + DH0 (P' t)) +
      (H (A.chartMap i t) - H z₀ - (DH0 (P' t) - DH0 (P' z₀))) =
      P0 t + H (A.chartMap i t) := by abel
  rw [hcancel]
  have hrat : (A.extChart j (A.chartPt i t)) 0 =
      A.bRatio j i (A.chartPt i t) * (A.extChart i (A.chartPt i t)) 0 :=
    A.extChart_zero_eq_bRatio_mul hj hi hptU.1.2 (A.chartPt_mem_chartOpen ht)
  ext a
  refine Fin.cases ?_ (fun k ↦ ?_) a
  · rw [PiLp.add_apply, projZeroCLM_apply_zero, A.chartMapInv_apply_zero_of_isBdy hj, hrat,
      A.extChart_chartPt ht, A.chartMap_apply_zero_of_isBdy hi,
      Real.log_mul (A.bRatio_pos j i _).ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [H, aFun, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0Vec_apply_zero, mul_one, P',
      projTangCLM_apply_zero, add_zero, ← A.chartPt_eq i t]
    ring
  · rw [PiLp.add_apply, projZeroCLM_apply_succ, zero_add, A.chartMapInv_apply_succ]
    simp only [H, F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0Vec_apply_succ, mul_zero,
      zero_add, P', projTangCLM_apply_succ, ← A.chartPt_eq i t]

/-- Around every overlap point $x_0 \in U_i \cap U_j$, there is an open neighborhood
$U \subseteq U_i \cap U_j$ and a global $C_b^\infty$-diffeomorphism
$\Phi : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$ agreeing with the logarithmic chart transition
from chart `i` to chart `j` on `U`. -/
theorem exists_local_transition_globalCbDiff (A : AdaptedAtlas ρ)
    (i j : Fin A.card) {x₀ : X} (hx₀ : x₀ ∈ A.chartOpen i ∩ A.chartOpen j) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ A.chartOpen i ∩ A.chartOpen j ∧
      ∃ Φ : GlobalCbDiff (n + 1),
        ∀ t ∈ A.chartDom i, A.chartPt i t ∈ U →
          Φ.toFun t = A.chartMapInv j (A.extChart j (A.chartPt i t)) := by
  by_cases hint : (𝓡∂ (n + 1)).IsInteriorPoint x₀
  · exact A.exists_local_transition_globalCbDiff_interior i j hx₀ hint
  · exact A.exists_local_transition_globalCbDiff_boundary i j hx₀ hint

end AdaptedAtlas

end SemiclassicalAnalysis

end Microlocal
