module

public import PaperLib.Analysis.PDE.EpigraphFlux.Basic
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Extension
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Lipschitz Vector Field Epigraph/Hypograph Divergence and $W^{1,p}$ Integration by Parts

This module extends the epigraph divergence theorem from $C^1$ vector fields to compactly
supported Lipschitz vector fields via coordinatewise normalized bump mollification, proves the
corresponding hypograph divergence theorems via vertical reflection, and establishes the Sobolev
$W^{1,p}$ (`1 ≤ p < ∞`) epigraph integration-by-parts formula against `W1p.normalEpigraphTrace`.

## Main declarations

* `TauCeti.PDE.integral_pointwiseDiv_normalEpigraph_of_lipschitz`,
  `TauCeti.PDE.integral_pointwiseDiv_normalEpigraph_eq_surfaceIntegral`: divergence theorem
  for compactly supported Lipschitz vector fields on Lipschitz epigraphs.
* `TauCeti.PDE.normalHypograph`, `TauCeti.PDE.normalHypograph_def`,
  `TauCeti.PDE.mem_normalHypograph`,
  `TauCeti.PDE.integral_pointwiseDiv_normalHypograph_of_lipschitz`,
  `TauCeti.PDE.integral_pointwiseDiv_normalHypograph_of_contDiff`: open hypographs below
  continuous graphs and Lipschitz/C¹ hypograph divergence theorems.
* `TauCeti.PDE.setIntegral_normalEpigraph_fderiv_mul_value_add_mul_inner_gradient`: Sobolev
  $W^{1,p}$ (`1 ≤ p < ∞`) integration-by-parts formula on Lipschitz epigraphs.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal Pointwise
open scoped RealInnerProductSpace Topology

/-! ### 1. Lipschitz Vector Field Epigraph Divergence Theorem -/

section EpigraphDivergenceLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma toLp_basis_inl_eq' :
    ((OrthonormalBasis.singleton Unit ℝ).prod (stdOrthonormalBasis ℝ E)) (Sum.inl ()) =
      WithLp.toLp 2 (1, (0 : E)) := by
  apply (WithLp.ext_iff 2).2
  ext <;> simp [OrthonormalBasis.prod_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma toLp_basis_inr_eq' (i : Fin (finrank ℝ E)) :
    ((OrthonormalBasis.singleton Unit ℝ).prod (stdOrthonormalBasis ℝ E)) (Sum.inr i) =
      WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i) := by
  apply (WithLp.ext_iff 2).2
  ext <;> simp [OrthonormalBasis.prod_apply]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma normalGraphEmbedding_eq' {φ : E → ℝ} (y : E) :
    normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) :=
  (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_normalGraphEmbedding' {φ : E → ℝ} (hφ : Continuous φ) :
    Continuous (normalGraphEmbedding φ) := by
  have heq : normalGraphEmbedding φ =
      fun y ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y) := by
    funext y
    exact normalGraphEmbedding_eq' y
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp (hφ.prodMk continuous_id)

private lemma pointwiseDiv_mollify_eq {LF : ℝ≥0} {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : LipschitzWith LF F) (η : ContDiffBump (0 : WithLp 2 (ℝ × E)))
    (x : WithLp 2 (ℝ × E)) :
    let Fη : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦
      WithLp.toLp 2
        ((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w ↦ (F w).fst) z,
         ∑ i : Fin (finrank ℝ E),
           ((η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
             fun w ↦ ⟪(F w).snd, stdOrthonormalBasis ℝ E i⟫_ℝ) z) •
               stdOrthonormalBasis ℝ E i)
    pointwiseDiv Fη x =
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun w ↦ lineDeriv ℝ (fun u ↦ (F u).fst) w (WithLp.toLp 2 (1, (0 : E)))) x +
        ∑ i : Fin (finrank ℝ E),
          (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            fun w ↦ lineDeriv ℝ (fun u ↦ ⟪(F u).snd, stdOrthonormalBasis ℝ E i⟫_ℝ) w
              (WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i))) x := by
  intro Fη
  let b₀ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let b₁ := stdOrthonormalBasis ℝ E
  let be := b₀.prod b₁
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ be, Fintype.sum_sum_type,
    Fintype.sum_unique]
  have hF0_lip : LipschitzWith LF (fun w ↦ (F w).fst) :=
    ((WithLp.fstL 2 ℝ ℝ E).lipschitzWith.comp hF).weaken (by
      have h1 : ‖WithLp.fstL 2 ℝ ℝ E‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa using WithLp.norm_fst_le ℝ v
      exact_mod_cast (mul_le_mul_of_nonneg_right h1 LF.coe_nonneg).trans_eq (one_mul _))
  have hFi_lip (i : Fin (finrank ℝ E)) :
      LipschitzWith LF (fun w ↦ ⟪(F w).snd, b₁ i⟫_ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [Real.dist_eq, ← inner_sub_left]
    calc |⟪(F w₁).snd - (F w₂).snd, b₁ i⟫_ℝ|
        ≤ ‖(F w₁).snd - (F w₂).snd‖ * ‖b₁ i‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖F w₁ - F w₂‖ * 1 := by
          rw [b₁.orthonormal.1 i, mul_one]
          exact (WithLp.norm_snd_le ℝ (F w₁ - F w₂)).trans_eq (mul_one _).symm
      _ ≤ LF * dist w₁ w₂ := by simpa [dist_eq_norm] using hF.dist_le_mul w₁ w₂
  have hsm0 : ContDiff ℝ (∞ : ℕ∞ω)
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w ↦ (F w).fst) :=
    η.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      η.contDiff_normed hF0_lip.continuous.locallyIntegrable
  have hsmi (i : Fin (finrank ℝ E)) : ContDiff ℝ (∞ : ℕ∞ω)
      (η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w ↦ ⟪(F w).snd, b₁ i⟫_ℝ) :=
    η.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      η.contDiff_normed (hFi_lip i).continuous.locallyIntegrable
  have hFη_smooth : ContDiff ℝ (∞ : ℕ∞ω) Fη :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      (hsm0.prodMk (ContDiff.sum fun i _ ↦ (hsmi i).smul contDiff_const))
  congr 1
  · rw [toLp_basis_inl_eq', WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
      inner_zero_left, add_zero, ContinuousLinearMap.coe_coe]
    have hfst := (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp x
      ((hFη_smooth.differentiable (by simp) x).hasFDerivAt)
    have hfst_eq : (fun z ↦ (Fη z).fst) =
        η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun w ↦ (F w).fst := rfl
    have hev : fderiv ℝ (fun z ↦ (Fη z).fst) x =
        (WithLp.fstL 2 ℝ ℝ E).comp (fderiv ℝ Fη x) := hfst.fderiv
    change ((fderiv ℝ Fη x) (WithLp.toLp 2 (1, (0 : E)))).fst * 1 = _
    rw [mul_one, ← WithLp.fstL_apply (p := 2) ℝ ℝ E, ← ContinuousLinearMap.comp_apply, ← hev,
      hfst_eq]
    exact hF0_lip.fderiv_normed_convolution_apply η x (WithLp.toLp 2 (1, (0 : E)))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toLp_basis_inr_eq' i, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
      ContinuousLinearMap.coe_coe, mul_zero, zero_add]
    have hinner := (innerSL ℝ (b₁ i)).hasFDerivAt.comp x
      ((WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp x
        ((hFη_smooth.differentiable (by simp) x).hasFDerivAt))
    have hi_eq : (fun z ↦ ⟪b₁ i, (Fη z).snd⟫_ℝ) =
        η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun w ↦ ⟪(F w).snd, b₁ i⟫_ℝ := by
      funext z
      simp only [Fη, WithLp.toLp_snd, inner_sum, real_inner_smul_right]
      have hb_eq : stdOrthonormalBasis ℝ E = b₁ := rfl
      rw [hb_eq, Finset.sum_eq_single i (fun j _ hj ↦ by rw [b₁.orthonormal.2 hj.symm, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      have h1 : ⟪b₁ i, b₁ i⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b₁.orthonormal.1 i, one_pow]
      rw [h1, mul_one]
    have hev : fderiv ℝ (fun z ↦ ⟪b₁ i, (Fη z).snd⟫_ℝ) x =
        (innerSL ℝ (b₁ i)).comp ((WithLp.sndL 2 ℝ ℝ E).comp (fderiv ℝ Fη x)) := hinner.fderiv
    have hlhs : ⟪b₁ i, ((fderiv ℝ Fη x) (WithLp.toLp 2 (0, b₁ i))).snd⟫_ℝ =
        fderiv ℝ (fun z ↦ ⟪b₁ i, (Fη z).snd⟫_ℝ) x (WithLp.toLp 2 (0, b₁ i)) := by
      rw [hev]; rfl
    rw [hlhs, hi_eq]
    exact (hFi_lip i).fderiv_normed_convolution_apply η x (WithLp.toLp 2 (0, b₁ i))

/-- **Lipschitz epigraph divergence theorem (Lipschitz vector field)**: for any `K`-Lipschitz
`φ : E → ℝ` and any `LF`-Lipschitz vector field `F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)` with
compact support,
`∫_{φ x.snd < x.fst} pointwiseDiv F x = ∫_E (⟪F_snd(φ y, y), ∇ φ y⟫ - F_fst(φ y, y)) dy`. -/
theorem integral_pointwiseDiv_normalEpigraph_of_lipschitz {K LF : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : LipschitzWith LF F) (hFc : HasCompactSupport F) :
    ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv F x =
      ∫ y : E,
        ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ - (F (normalGraphEmbedding φ y)).fst := by
  let b₁ := stdOrthonormalBasis ℝ E
  let η : ℕ → ContDiffBump (0 : WithLp 2 (ℝ × E)) := ContDiffBump.shrinking (one_pos : (0 : ℝ) < 1)
  have hη_tend : Tendsto (fun m ↦ (η m).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hη_ratio : ∀ᶠ m in atTop, (η m).rOut ≤ 2 * (η m).rIn :=
    Eventually.of_forall fun m ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos m).le
  let F0 : WithLp 2 (ℝ × E) → ℝ := fun w ↦ (F w).fst
  let Fi (i : Fin (finrank ℝ E)) : WithLp 2 (ℝ × E) → ℝ := fun w ↦ ⟪(F w).snd, b₁ i⟫_ℝ
  have hF0_lip : LipschitzWith LF F0 :=
    ((WithLp.fstL 2 ℝ ℝ E).lipschitzWith.comp hF).weaken (by
      have h1 : ‖WithLp.fstL 2 ℝ ℝ E‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          simpa using WithLp.norm_fst_le ℝ v
      exact_mod_cast (mul_le_mul_of_nonneg_right h1 LF.coe_nonneg).trans_eq (one_mul _))
  have hFi_lip (i : Fin (finrank ℝ E)) : LipschitzWith LF (Fi i) := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [Real.dist_eq, ← inner_sub_left]
    calc |⟪(F w₁).snd - (F w₂).snd, b₁ i⟫_ℝ|
        ≤ ‖(F w₁).snd - (F w₂).snd‖ * ‖b₁ i‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖F w₁ - F w₂‖ * 1 := by
          rw [b₁.orthonormal.1 i, mul_one]
          exact (WithLp.norm_snd_le ℝ (F w₁ - F w₂)).trans_eq (mul_one _).symm
      _ ≤ LF * dist w₁ w₂ := by simpa [dist_eq_norm] using hF.dist_le_mul w₁ w₂
  let Fm : ℕ → WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun m z ↦
    WithLp.toLp 2
      (((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) z,
       ∑ i : Fin (finrank ℝ E),
         (((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) z) • b₁ i)
  have hFm_smooth (m : ℕ) : ContDiff ℝ 1 (Fm m) := by
    have hsm0 : ContDiff ℝ (∞ : ℕ∞ω)
        ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) :=
      (η m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (η m).contDiff_normed hF0_lip.continuous.locallyIntegrable
    have hsmi (i : Fin (finrank ℝ E)) : ContDiff ℝ (∞ : ℕ∞ω)
        ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) :=
      (η m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (η m).contDiff_normed (hFi_lip i).continuous.locallyIntegrable
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      (hsm0.prodMk (ContDiff.sum fun i _ ↦ (hsmi i).smul contDiff_const))).of_le
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨R, _, hR_bd⟩ := hFc.isBounded.exists_pos_norm_lt
  have hFm_supp (m : ℕ) : tsupport (Fm m) ⊆ closedBall (0 : WithLp 2 (ℝ × E)) (R + 1) := by
    have hsub_add {g : WithLp 2 (ℝ × E) → ℝ} (hg : Function.support g ⊆ Function.support F) :
        tsupport ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
          closedBall (0 : WithLp 2 (ℝ × E)) (R + 1) := by
      refine (ContDiffBump.tsupport_normed_convolution_subset (η m)).trans ?_
      rintro z ⟨u, hu, v, hv, rfl⟩
      have hu1 : ‖u‖ ≤ 1 := by
        rw [mem_closedBall, dist_zero_right] at hu
        have hle1 : (η m).rOut ≤ 1 := by
          simpa [η] using div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) m] :
            (1 : ℝ) ≤ (m : ℝ) + 1)
        exact hu.trans hle1
      have hvR : ‖v‖ < R := hR_bd v (closure_mono hg hv)
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le u v).trans (by linarith)
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    by_contra hnot
    have h0 : ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) z = 0 :=
      Function.notMem_support.mp fun hm ↦ hnot (hsub_add (fun w hw hFw ↦ hw (by simp [F0, hFw]))
        (subset_tsupport _ hm))
    have hi (i : Fin (finrank ℝ E)) :
        ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) z = 0 :=
      Function.notMem_support.mp fun hm ↦ hnot (hsub_add (fun w hw hFw ↦ hw (by simp [Fi, hFw]))
        (subset_tsupport _ hm))
    have hFmz : Fm m z = 0 := by
      apply (WithLp.ext_iff 2).2; ext <;> simp [Fm, h0, hi]
    exact hz hFmz
  have hFm_cpt (m : ℕ) : HasCompactSupport (Fm m) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
      ((subset_tsupport (Fm m)).trans (hFm_supp m))
  have hFm_unif : TendstoUniformly Fm F atTop := by
    have h0 := ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hη_tend
      hF0_lip.uniformContinuous
    have hi (i : Fin (finrank ℝ E)) :=
      ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hη_tend
        (hFi_lip i).uniformContinuous
    rw [tendstoUniformly_iff]
    intro ε hε
    let N : ℝ := (finrank ℝ E : ℝ) + 1
    have hN : 0 < N := by positivity
    obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1
      (tendstoUniformly_iff.1 h0 (ε / N) (div_pos hε hN))
    have hmi : ∀ i : Fin (finrank ℝ E), ∃ mi : ℕ, ∀ m ≥ mi, ∀ z,
        dist (Fi i z) (((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) z) <
          ε / N := fun i ↦
      Filter.eventually_atTop.1 (tendstoUniformly_iff.1 (hi i) (ε / N) (div_pos hε hN))
    choose mi hmi using hmi
    refine Filter.eventually_atTop.2 ⟨max m0 (Finset.univ.sup mi), fun m hm z ↦ ?_⟩
    have hm0' : m ≥ m0 := (le_max_left _ _).trans hm
    have hmi' (i : Fin (finrank ℝ E)) : m ≥ mi i :=
      (Finset.le_sup (Finset.mem_univ i) |>.trans (le_max_right _ _)).trans hm
    have hfst : dist (F z).fst (Fm m z).fst < ε / N := hm0 m hm0' z
    have hsnd : dist (F z).snd (Fm m z).snd ≤ (finrank ℝ E : ℝ) * (ε / N) := by
      rw [dist_eq_norm]
      have hrepr : (F z).snd = ∑ i : Fin (finrank ℝ E), Fi i z • b₁ i := by
        simpa [Fi, real_inner_comm] using (b₁.sum_repr' (F z).snd).symm
      rw [show (Fm m z).snd = ∑ i : Fin (finrank ℝ E),
          (((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) z) • b₁ i from rfl,
        hrepr, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin (finrank ℝ E),
              (Fi i z • b₁ i -
                (((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) z) • b₁ i)‖
          ≤ ∑ i : Fin (finrank ℝ E),
              ‖(Fi i z -
                ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) z) • b₁ i‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [sub_smul]
        _ = ∑ i : Fin (finrank ℝ E),
              dist (Fi i z)
                (((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) z) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, b₁.orthonormal.1 i, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
        _ ≤ ∑ _i : Fin (finrank ℝ E), (ε / N) :=
            Finset.sum_le_sum fun i _ ↦ (hmi i m (hmi' i) z).le
        _ = (finrank ℝ E : ℝ) * (ε / N) := by simp
    rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2]
    have hlt1 : ‖(F z - Fm m z).fst‖ < ε / N := by simpa [Real.dist_eq, dist_eq_norm] using hfst
    have hle2 : ‖(F z - Fm m z).snd‖ ≤ (finrank ℝ E : ℝ) * (ε / N) := by
      simpa [dist_eq_norm] using hsnd
    have htri : √(‖(F z - Fm m z).fst‖ ^ 2 + ‖(F z - Fm m z).snd‖ ^ 2) ≤
        ‖(F z - Fm m z).fst‖ + ‖(F z - Fm m z).snd‖ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg (F z - Fm m z).fst, norm_nonneg (F z - Fm m z).snd]
    calc √(‖(F z - Fm m z).fst‖ ^ 2 + ‖(F z - Fm m z).snd‖ ^ 2)
        < (1 + (finrank ℝ E : ℝ)) * (ε / N) := by linarith
      _ = ε := by
          have : 1 + (finrank ℝ E : ℝ) = N := by ring
          rw [this, mul_div_cancel₀ _ hN.ne']
  have hdiv_ae : ∀ᵐ x ∂volume, Tendsto (fun m ↦ pointwiseDiv (Fm m) x) atTop
      (𝓝 (pointwiseDiv F x)) := by
    let l0 := (hF0_lip.ae_tendsto_fderiv_normed_convolution_apply hη_tend hη_ratio
      (WithLp.toLp 2 (1, (0 : E))) (μ := volume))
    let li (i : Fin (finrank ℝ E)) :=
      ((hFi_lip i).ae_tendsto_fderiv_normed_convolution_apply hη_tend hη_ratio
        (WithLp.toLp 2 (0, b₁ i)) (μ := volume))
    filter_upwards [hF.ae_differentiableAt (μ := volume), l0, ae_all_iff.2 li] with x hx h0 hi
    have hdiv_x : pointwiseDiv F x =
        lineDeriv ℝ F0 x (WithLp.toLp 2 (1, (0 : E))) +
          ∑ i : Fin (finrank ℝ E), lineDeriv ℝ (Fi i) x (WithLp.toLp 2 (0, b₁ i)) := by
      let b₀ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
      let be := b₀.prod b₁
      rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ be, Fintype.sum_sum_type,
        Fintype.sum_unique]
      congr 1
      · rw [toLp_basis_inl_eq', WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
          inner_zero_left, add_zero, ContinuousLinearMap.coe_coe]
        have hd0 : DifferentiableAt ℝ F0 x := (WithLp.fstL 2 ℝ ℝ E).differentiableAt.comp x hx
        rw [(hd0.hasFDerivAt.hasLineDerivAt (WithLp.toLp 2 (1, (0 : E)))).lineDeriv]
        have hfst : HasFDerivAt F0 ((WithLp.fstL 2 ℝ ℝ E).comp (fderiv ℝ F x)) x :=
          (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp x hx.hasFDerivAt
        rw [hfst.fderiv]
        simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [toLp_basis_inr_eq' i, WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
          ContinuousLinearMap.coe_coe, mul_zero, zero_add]
        have hdi : DifferentiableAt ℝ (Fi i) x := by
          have hcomp := (innerSL ℝ (b₁ i)).differentiableAt.comp x
            ((WithLp.sndL 2 ℝ ℝ E).differentiableAt.comp x hx)
          exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            simp [Fi, real_inner_comm])
        rw [(hdi.hasFDerivAt.hasLineDerivAt (WithLp.toLp 2 (0, b₁ i))).lineDeriv]
        have hfi : HasFDerivAt (Fi i)
            ((innerSL ℝ (b₁ i)).comp ((WithLp.sndL 2 ℝ ℝ E).comp (fderiv ℝ F x))) x := by
          have hc := (innerSL ℝ (b₁ i)).hasFDerivAt.comp x
            ((WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp x hx.hasFDerivAt)
          exact hc.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            simp [Fi, real_inner_comm])
        rw [hfi.fderiv]
        rfl
    rw [hdiv_x]
    have hconv_eq (m : ℕ) : pointwiseDiv (Fm m) x =
        fderiv ℝ ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) x
          (WithLp.toLp 2 (1, (0 : E))) +
          ∑ i : Fin (finrank ℝ E),
            fderiv ℝ ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Fi i) x
              (WithLp.toLp 2 (0, b₁ i)) := by
      rw [pointwiseDiv_mollify_eq hF (η m) x,
        hF0_lip.fderiv_normed_convolution_apply (η m) x (WithLp.toLp 2 (1, (0 : E)))]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(hFi_lip i).fderiv_normed_convolution_apply (η m) x (WithLp.toLp 2 (0, b₁ i))]
    simp_rw [hconv_eq]
    exact h0.add (tendsto_finsetSum _ fun i _ ↦ hi i)
  have hdiv_bound (m : ℕ) (x : WithLp 2 (ℝ × E)) :
      ‖pointwiseDiv (Fm m) x‖ ≤
        (closedBall (0 : WithLp 2 (ℝ × E)) (R + 1)).indicator
          (fun _ ↦ ((1 : ℝ) + finrank ℝ E) * LF) x := by
    by_cases hx : x ∈ closedBall (0 : WithLp 2 (ℝ × E)) (R + 1)
    · rw [indicator_of_mem hx, pointwiseDiv_mollify_eq hF (η m) x,
        ← hF0_lip.fderiv_normed_convolution_apply (η m) x (WithLp.toLp 2 (1, (0 : E)))]
      have h0b : ‖fderiv ℝ ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) x
          (WithLp.toLp 2 (1, (0 : E)))‖ ≤ LF := by
        simpa using hF0_lip.norm_fderiv_normed_convolution_apply_le (η m) x
          (WithLp.toLp 2 (1, (0 : E)))
      have hib (i : Fin (finrank ℝ E)) :
          ‖((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            fun w ↦ lineDeriv ℝ (Fi i) w (WithLp.toLp 2 (0, b₁ i))) x‖ ≤ LF := by
        rw [← (hFi_lip i).fderiv_normed_convolution_apply (η m) x (WithLp.toLp 2 (0, b₁ i))]
        simpa [WithLp.norm_toLp_snd, b₁.orthonormal.1 i] using
          (hFi_lip i).norm_fderiv_normed_convolution_apply_le (η m) x (WithLp.toLp 2 (0, b₁ i))
      have hns := norm_sum_le (Finset.univ : Finset (Fin (finrank ℝ E))) fun i ↦
        ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun w ↦ lineDeriv ℝ (Fi i) w (WithLp.toLp 2 (0, b₁ i))) x
      calc ‖fderiv ℝ ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) x
              (WithLp.toLp 2 (1, (0 : E))) +
            ∑ i : Fin (finrank ℝ E),
              ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                fun w ↦ lineDeriv ℝ (Fi i) w (WithLp.toLp 2 (0, b₁ i))) x‖
          ≤ ‖fderiv ℝ ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) x
              (WithLp.toLp 2 (1, (0 : E)))‖ +
            ‖∑ i : Fin (finrank ℝ E),
              ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                fun w ↦ lineDeriv ℝ (Fi i) w (WithLp.toLp 2 (0, b₁ i))) x‖ :=
          norm_add_le _ _
        _ ≤ ‖fderiv ℝ ((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F0) x
              (WithLp.toLp 2 (1, (0 : E)))‖ +
            ∑ i : Fin (finrank ℝ E),
              ‖((η m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
                fun w ↦ lineDeriv ℝ (Fi i) w (WithLp.toLp 2 (0, b₁ i))) x‖ :=
          add_le_add le_rfl hns
        _ ≤ LF + ∑ _i : Fin (finrank ℝ E), (LF : ℝ) :=
            add_le_add h0b (Finset.sum_le_sum fun i _ ↦ hib i)
        _ = ((1 : ℝ) + finrank ℝ E) * LF := by simp; ring
    · rw [indicator_of_notMem hx]
      have hnot : x ∉ tsupport (Fm m) := fun hm ↦ hx (hFm_supp m hm)
      have h0 : fderiv ℝ (Fm m) x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      simp [pointwiseDiv_apply, h0]
  let epi : Set (WithLp 2 (ℝ × E)) := {x | φ x.snd < x.fst}
  have hlhs_tend : Tendsto (fun m ↦ ∫ x in epi, pointwiseDiv (Fm m) x)
      atTop (𝓝 (∫ x in epi, pointwiseDiv F x)) := by
    refine tendsto_integral_of_dominated_convergence
      ((closedBall (0 : WithLp 2 (ℝ × E)) (R + 1)).indicator
        (fun _ ↦ ((1 : ℝ) + finrank ℝ E) * LF))
      (fun m ↦ ?_) ?_ (fun m ↦ ae_restrict_of_ae (Eventually.of_forall (hdiv_bound m)))
      (ae_restrict_of_ae hdiv_ae)
    · let be := (OrthonormalBasis.singleton Unit ℝ).prod b₁
      have hcont : Continuous (pointwiseDiv (Fm m)) := by
        have htr : pointwiseDiv (Fm m) = fun x ↦ ∑ i, ⟪be i, fderiv ℝ (Fm m) x (be i)⟫_ℝ :=
          funext fun x ↦ by rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ be]; rfl
        rw [htr]
        exact continuous_finsetSum _ fun i _ ↦ continuous_const.inner
          (((hFm_smooth m).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      exact hcont.aestronglyMeasurable
    · exact ((integrableOn_const (C := ((1 : ℝ) + finrank ℝ E) * LF)
        measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall).restrict
  obtain ⟨M_F, hMF⟩ := hF.continuous.bounded_above_of_compact_support hFc
  have hFm_unif_bd : ∃ M : ℝ, ∀ m z, ‖Fm m z‖ ≤ M := by
    obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.1 (tendstoUniformly_iff.1 hFm_unif 1 one_pos)
    have hsm (m : ℕ) : ∃ Mm, ∀ z, ‖Fm m z‖ ≤ Mm :=
      (hFm_smooth m).continuous.bounded_above_of_compact_support (hFm_cpt m)
    choose Mm hMm using hsm
    let M : ℝ := max (M_F + 1) (Finset.sum (Finset.range (m0 + 1)) fun m ↦ max (Mm m) 0)
    refine ⟨M, fun m z ↦ ?_⟩
    by_cases hm : m < m0
    · calc ‖Fm m z‖ ≤ max (Mm m) 0 := (hMm m z).trans (le_max_left _ _)
        _ ≤ Finset.sum (Finset.range (m0 + 1)) fun j ↦ max (Mm j) 0 :=
            Finset.single_le_sum (fun j _ ↦ le_max_right _ _)
              (Finset.mem_range.2 (by omega))
        _ ≤ M := le_max_right _ _
    · have hm' : m ≥ m0 := not_lt.1 hm
      have hd : dist (F z) (Fm m z) < 1 := hm0 m hm' z
      rw [dist_eq_norm] at hd
      have : ‖Fm m z‖ ≤ M_F + 1 := by
        linarith [norm_le_norm_add_norm_sub' (Fm m z) (F z), norm_sub_rev (F z) (Fm m z), hMF z]
      exact this.trans (le_max_left _ _)
  obtain ⟨M_all, hM_all⟩ := hFm_unif_bd
  have hrhs_tend : Tendsto
      (fun m ↦ ∫ y : E, ⟪(Fm m (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ -
        (Fm m (normalGraphEmbedding φ y)).fst)
      atTop (𝓝 (∫ y : E, ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ -
        (F (normalGraphEmbedding φ y)).fst)) := by
    refine tendsto_integral_of_dominated_convergence
      ((closedBall (0 : E) (R + 1)).indicator (fun _ ↦ M_all * K + M_all))
      (fun m ↦ ?_)
      (integrableOn_const (C := M_all * K + M_all) measure_closedBall_lt_top.ne
        |>.integrable_indicator measurableSet_closedBall)
      (fun m ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · refine (((WithLp.sndL 2 ℝ ℝ E).continuous.comp
        ((hFm_smooth m).continuous.comp
          (continuous_normalGraphEmbedding' hφ.continuous))).aestronglyMeasurable
        |>.inner (aestronglyMeasurable_gradient_of_lipschitzWith hφ)).sub
        ((WithLp.fstL 2 ℝ ℝ E).continuous.comp
          ((hFm_smooth m).continuous.comp
            (continuous_normalGraphEmbedding' hφ.continuous))).aestronglyMeasurable
    · by_cases hy : y ∈ closedBall (0 : E) (R + 1)
      · rw [indicator_of_mem hy, Real.norm_eq_abs]
        calc |⟪(Fm m (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ -
                (Fm m (normalGraphEmbedding φ y)).fst|
            ≤ ‖(Fm m (normalGraphEmbedding φ y)).snd‖ * ‖∇ φ y‖ +
                ‖(Fm m (normalGraphEmbedding φ y)).fst‖ :=
              (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) le_rfl)
          _ ≤ M_all * K + M_all :=
              add_le_add
                (mul_le_mul ((WithLp.norm_snd_le ℝ _).trans (hM_all m _))
                  (norm_gradient_le_of_lipschitzWith hφ y) (norm_nonneg _)
                  ((norm_nonneg (Fm m 0)).trans (hM_all m 0)))
                ((WithLp.norm_fst_le ℝ _).trans (hM_all m _))
      · rw [indicator_of_notMem hy]
        have hnot : normalGraphEmbedding φ y ∉ tsupport (Fm m) := fun hm ↦ by
          apply hy
          have hmem := hFm_supp m hm
          rw [mem_closedBall, dist_zero_right] at hmem ⊢
          rw [← normalGraphEmbedding_snd φ y]
          exact (WithLp.norm_snd_le ℝ (normalGraphEmbedding φ y)).trans hmem
        simp [image_eq_zero_of_notMem_tsupport hnot]
    · have hlim := hFm_unif.tendsto_at (normalGraphEmbedding φ y)
      exact ((continuous_inner.comp ((WithLp.sndL 2 ℝ ℝ E).continuous.prodMk continuous_const)).sub
        (WithLp.fstL 2 ℝ ℝ E).continuous).continuousAt.tendsto.comp hlim
  have heq_m (m : ℕ) :
      (∫ x in epi, pointwiseDiv (Fm m) x) =
        ∫ y : E, ⟪(Fm m (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ -
          (Fm m (normalGraphEmbedding φ y)).fst :=
    integral_pointwiseDiv_normalEpigraph_of_contDiff hφ (hFm_smooth m) (hFm_cpt m)
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun m ↦ (heq_m m).symm)

/-- **Lipschitz epigraph divergence theorem in surface-integral form**. -/
theorem integral_pointwiseDiv_normalEpigraph_eq_surfaceIntegral {K LF : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : LipschitzWith LF F) (hFc : HasCompactSupport F) :
    ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv F x =
      ∫ z in range (normalGraphEmbedding φ),
        ⟪F z, graphDownwardUnitNormal φ z.snd⟫_ℝ ∂μHE[finrank ℝ E] := by
  rw [integral_pointwiseDiv_normalEpigraph_of_lipschitz hφ hF hFc, ← image_univ,
    integral_normalGraphEmbedding_image_eq_of_lipschitz hφ MeasurableSet.univ
      (g := fun z : WithLp 2 (ℝ × E) ↦ ⟪F z, graphDownwardUnitNormal φ z.snd⟫_ℝ),
    setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [normalGraphEmbedding_snd, smul_eq_mul, graphSurfaceFactor_mul_inner_graphDownwardUnitNormal]

end EpigraphDivergenceLipschitz

/-! ### 2. Hypographs and Lipschitz Hypograph Divergence Theorems -/

section Hypograph

variable {E : Type*} [TopologicalSpace E]

/-- The open hypograph `{x : WithLp 2 (ℝ × E) | x.fst < φ x.snd}` below a continuous graph. -/
def normalHypograph (φ : C(E, ℝ)) : Opens (WithLp 2 (ℝ × E)) :=
  ⟨{x | x.fst < φ x.snd}, isOpen_lt (by fun_prop) (by fun_prop)⟩

/-- Definitional unfolding of `TauCeti.PDE.normalHypograph`. -/
theorem normalHypograph_def (φ : C(E, ℝ)) :
    (normalHypograph φ : Set (WithLp 2 (ℝ × E))) = {x | x.fst < φ x.snd} := rfl

/-- Membership characterization for `TauCeti.PDE.normalHypograph`. -/
@[simp, grind =]
theorem mem_normalHypograph (φ : C(E, ℝ)) (x : WithLp 2 (ℝ × E)) :
    x ∈ normalHypograph φ ↔ x.fst < φ x.snd := Iff.rfl

end Hypograph

section HypographDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lipschitz hypograph divergence theorem (Lipschitz vector field)**: for any `K`-Lipschitz
`φ : E → ℝ` and any `LF`-Lipschitz vector field `F` with compact support on `WithLp 2 (ℝ × E)`,
`∫_{x.fst < φ x.snd} pointwiseDiv F x = ∫_E (F_fst(φ y, y) - ⟪F_snd(φ y, y), ∇ φ y⟫) dy`. -/
theorem integral_pointwiseDiv_normalHypograph_of_lipschitz {K LF : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : LipschitzWith LF F) (hFc : HasCompactSupport F) :
    ∫ x in {x : WithLp 2 (ℝ × E) | x.fst < φ x.snd}, pointwiseDiv F x =
      ∫ y : E,
        (F (normalGraphEmbedding φ y)).fst - ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ := by
  let R : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ) (LinearIsometryEquiv.refl ℝ E)
  have hRR (u : WithLp 2 (ℝ × E)) : R (R u) = u := by
    apply (WithLp.ext_iff 2).2; apply Prod.ext <;> simp [R]
  let G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦ R (F (R z))
  have hG_lip : LipschitzWith LF G :=
    (R.lipschitzWith.comp (hF.comp R.lipschitzWith)).weaken (by simp)
  have hG_cpt : HasCompactSupport G :=
    (hFc.comp_homeomorph R.toHomeomorph).comp_left (map_zero R)
  have hdivG (z : WithLp 2 (ℝ × E)) : pointwiseDiv G z = pointwiseDiv F (R z) := by
    by_cases hFd : DifferentiableAt ℝ F (R z)
    · have hGd : HasFDerivAt G (R.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ F (R z)).comp R.toContinuousLinearEquiv.toContinuousLinearMap)) z :=
        R.toContinuousLinearEquiv.hasFDerivAt.comp z
          (hFd.hasFDerivAt.comp z R.toContinuousLinearEquiv.hasFDerivAt)
      rw [pointwiseDiv_apply, pointwiseDiv_apply, hGd.fderiv]
      let L : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E) := (fderiv ℝ F (R z) : _ →ₗ[ℝ] _)
      have hsym : R.symm = R :=
        LinearIsometryEquiv.ext fun w ↦ (WithLp.ext_iff 2).2 (Prod.ext (by simp [R]) rfl)
      change LinearMap.trace ℝ _ (R.toLinearEquiv.toLinearMap ∘ₗ L ∘ₗ
          R.symm.toLinearEquiv.toLinearMap) = _
      rw [← hsym]
      exact LinearMap.trace_conj' L R.toLinearEquiv
    · have hGd : ¬ DifferentiableAt ℝ G z := fun h ↦ by
        have hcomp : F = fun w ↦ R (G (R w)) := by
          funext w; simp [G, hRR]
        have hG_at : DifferentiableAt ℝ G (R (R z)) := by rwa [hRR]
        have hF_at : DifferentiableAt ℝ F (R z) := by
          rw [hcomp]
          exact R.differentiableAt.comp _ (hG_at.comp (R z) R.differentiableAt)
        exact hFd hF_at
      rw [pointwiseDiv_apply, pointwiseDiv_apply, fderiv_zero_of_not_differentiableAt hGd,
        fderiv_zero_of_not_differentiableAt hFd]
  have hpre : R ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst < φ x.snd} =
      {z : WithLp 2 (ℝ × E) | (-φ) z.snd < z.fst} := by
    ext z; simp [R, neg_lt]
  have hcov : ∫ x in {x : WithLp 2 (ℝ × E) | x.fst < φ x.snd}, pointwiseDiv F x =
      ∫ z in {z : WithLp 2 (ℝ × E) | (-φ) z.snd < z.fst}, pointwiseDiv G z := by
    rw [← R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
      (pointwiseDiv F) {x | x.fst < φ x.snd}, hpre]
    refine setIntegral_congr_fun
      (isOpen_lt (hφ.neg.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
        (WithLp.prod_continuous_ofLp 2 ℝ E).fst).measurableSet fun z _ ↦ (hdivG z).symm
  rw [hcov, integral_pointwiseDiv_normalEpigraph_of_lipschitz hφ.neg hG_lip hG_cpt]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hgrad_neg : ∇ (-φ) y = -∇ φ y := by
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (-φ) y) = -∇ φ y
    rw [fderiv_neg, map_neg]
    rfl
  have hRG : R (normalGraphEmbedding (-φ) y) = normalGraphEmbedding φ y := by
    rw [normalGraphEmbedding_eq', normalGraphEmbedding_eq']
    apply (WithLp.ext_iff 2).2
    apply Prod.ext <;> simp [R]
  have hRfst (w : WithLp 2 (ℝ × E)) : (R w).fst = -w.fst := rfl
  have hRsnd (w : WithLp 2 (ℝ × E)) : (R w).snd = w.snd := rfl
  simp only [G, hRG, hgrad_neg, hRfst, hRsnd, inner_neg_right]
  ring

/-- **Lipschitz hypograph divergence theorem ($C^1$ vector field)**. -/
theorem integral_pointwiseDiv_normalHypograph_of_contDiff {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x in {x : WithLp 2 (ℝ × E) | x.fst < φ x.snd}, pointwiseDiv F x =
      ∫ y : E,
        (F (normalGraphEmbedding φ y)).fst - ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ := by
  obtain ⟨LF, hLF⟩ := hF.lipschitzWith_of_hasCompactSupport hFc one_ne_zero
  exact integral_pointwiseDiv_normalHypograph_of_lipschitz hφ hLF hFc

/-! ### 3. Sobolev $W^{1,p}$ Epigraph Integration by Parts -/

private lemma integral_pointwiseDiv_normalEpigraph_opens {K : ℝ≥0} {φ : C(E, ℝ)}
    (hφ : LipschitzWith K φ) {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))), pointwiseDiv F x =
      ∫ y : E,
        ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ - (F (normalGraphEmbedding φ y)).fst := by
  rw [coe_normalEpigraph]
  exact integral_pointwiseDiv_normalEpigraph_of_contDiff hφ hF hFc

private theorem continuous_normalEpigraphBulkPairing {φ : C(E, ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (v : WithLp 2 (ℝ × E)) :
    Continuous fun w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) p ↦
      ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        (fderiv ℝ χ x v * W1p.value w x + χ x * ⟪v, W1p.gradient w x⟫_ℝ) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hD : MemLp (fun x ↦ fderiv ℝ χ x v) p.conjExponent
      (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E)))) :=
    ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      (hχc.fderiv_apply (𝕜 := ℝ) v)).restrict _
  have hG : MemLp (fun x ↦ χ x • v) p.conjExponent
      (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E)))) :=
    ((hχ.continuous.smul continuous_const).memLp_of_hasCompactSupport hχc.smul_right).restrict _
  let D := (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p.conjExponent p (hD.toLp _)
  let G := (innerSL ℝ).lpPairing _ p.conjExponent p (hG.toLp _)
  have hL (u' : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) p) :
      ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
          (fderiv ℝ χ x v * W1p.value u' x + χ x * ⟪v, W1p.gradient u' x⟫_ℝ) =
        D (W1p.value u') + G (W1p.gradient u') := by
    simp only [D, G, ContinuousLinearMap.lpPairing_eq_integral]
    rw [← integral_add
      (memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
        (Lp.memLp (hD.toLp _)) (Lp.memLp (W1p.value u')))
      (memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1
        (Lp.memLp (hG.toLp _)) (Lp.memLp (W1p.gradient u')))]
    refine integral_congr_ae ?_
    filter_upwards [hD.coeFn_toLp, hG.coeFn_toLp] with x h1 h2
    simp only [ContinuousLinearMap.mul_apply', h1, h2]
    exact congrArg ((fderiv ℝ χ x v * W1p.value u' x) + ·)
      (real_inner_smul_left v (W1p.gradient u' x) (χ x)).symm
  simp_rw [hL]
  exact ((D.comp (W1p.valueL (p := p))) +
    (G.comp (W1p.gradientL (p := p)))).continuous.congr fun u' ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply, W1p.valueL_apply, W1p.gradientL_apply]

private theorem continuous_normalEpigraphBoundaryPairing {φ : C(E, ℝ)} {K : ℝ≥0} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) (hφ : LipschitzWith K φ)
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (v : WithLp 2 (ℝ × E)) :
    Continuous fun u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) p ↦
      ∫ y : E, W1p.normalEpigraphTrace hp hφ u y * χ (normalGraphEmbedding φ y) *
        (⟪v.snd, ∇ φ y⟫_ℝ - v.fst) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  obtain ⟨R, _, hR_bd⟩ := hχc.isBounded.exists_pos_norm_lt
  obtain ⟨M_χ, hMχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  let wt : E → ℝ := fun y ↦ χ (normalGraphEmbedding φ y) * (⟪v.snd, ∇ φ y⟫_ℝ - v.fst)
  have hwt_meas : AEStronglyMeasurable wt volume :=
    (hχ.continuous.comp (continuous_normalGraphEmbedding' hφ.continuous)).aestronglyMeasurable.mul
      ((continuous_inner.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk
          (aestronglyMeasurable_gradient_of_lipschitzWith hφ))).sub
        aestronglyMeasurable_const)
  have hwt_bd : ∀ᵐ y ∂volume, ‖wt y‖ ≤ (closedBall (0 : E) R).indicator
      (fun _ ↦ M_χ * (‖v.snd‖ * K + |v.fst|)) y := by
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ closedBall (0 : E) R
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hMχ _) ?_ (abs_nonneg _) ((norm_nonneg (χ 0)).trans (hMχ 0))
      calc |⟪v.snd, ∇ φ y⟫_ℝ - v.fst|
          ≤ ‖v.snd‖ * ‖∇ φ y‖ + |v.fst| :=
            (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) le_rfl)
        _ ≤ ‖v.snd‖ * K + |v.fst| :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_gradient_le_of_lipschitzWith hφ y)
              (norm_nonneg v.snd)) le_rfl
    · rw [indicator_of_notMem hy]
      have hnot : normalGraphEmbedding φ y ∉ tsupport χ := fun hm ↦ by
        have hlt := hR_bd _ hm
        have hle : ‖(normalGraphEmbedding φ y).snd‖ ≤ ‖normalGraphEmbedding φ y‖ :=
          WithLp.norm_snd_le ℝ (normalGraphEmbedding φ y)
        rw [normalGraphEmbedding_snd] at hle
        have hRlt : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
        linarith
      simp [wt, image_eq_zero_of_notMem_tsupport hnot]
  have hwt_mem : MemLp wt p.conjExponent (volume : Measure E) :=
    (memLp_indicator_const p.conjExponent measurableSet_closedBall.nullMeasurableSet
      (M_χ * (‖v.snd‖ * K + |v.fst|)) (Or.inr measure_closedBall_lt_top.ne)).mono'
      hwt_meas hwt_bd
  let T := (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume p.conjExponent p (hwt_mem.toLp _)
  have hR (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) p) :
      ∫ y : E, W1p.normalEpigraphTrace hp hφ u y * χ (normalGraphEmbedding φ y) *
          (⟪v.snd, ∇ φ y⟫_ℝ - v.fst) =
        T (W1p.normalEpigraphTrace hp hφ u) := by
    simp only [T, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    filter_upwards [hwt_mem.coeFn_toLp] with y hy
    rw [hy]
    simp only [wt]
    ring
  simp_rw [hR]
  exact T.continuous.comp (W1p.normalEpigraphTrace hp hφ).continuous

/-- **Sobolev $W^{1,p}$ integration by parts on a Lipschitz epigraph**: for `1 ≤ p < ∞`,
`φ : C(E, ℝ)` `K`-Lipschitz, `u ∈ W^{1,p}(normalEpigraph φ)`, compactly supported `C¹` `χ`, and
direction `v : WithLp 2 (ℝ × E)`,
`∫_{normalEpigraph φ} (Dχ(x)(v) * u(x) + χ(x) * ⟪v, ∇ u(x)⟫) =
  ∫_E (Tr_φ u)(y) * χ(φ y, y) * (⟪v.snd, ∇ φ y⟫ - v.fst) dy`. -/
theorem setIntegral_normalEpigraph_fderiv_mul_value_add_mul_inner_gradient
    {φ : C(E, ℝ)} {K : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hφ : LipschitzWith K φ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) p)
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (v : WithLp 2 (ℝ × E)) :
    ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        (fderiv ℝ χ x v * W1p.value u x + χ x * ⟪v, W1p.gradient u x⟫_ℝ) =
      ∫ y : E, W1p.normalEpigraphTrace hp hφ u y * χ (normalGraphEmbedding φ y) *
        (⟪v.snd, ∇ φ y⟫_ℝ - v.fst) := by
  have hc_bulk : Continuous fun w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p ↦
      ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
        (fderiv ℝ χ x v * W1p.value (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤) w) x +
          χ x * ⟪v, W1p.gradient (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤) w) x⟫_ℝ) :=
    (continuous_normalEpigraphBulkPairing hχ hχc v).comp
      (W1p.restrictL (U := normalEpigraph φ) (Omega := ⊤) (p := p) (mu := volume) le_top).continuous
  have hc_bdy : Continuous fun w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p ↦
      ∫ y : E, W1p.normalEpigraphTrace hp hφ
        (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤) w) y *
        χ (normalGraphEmbedding φ y) * (⟪v.snd, ∇ φ y⟫_ℝ - v.fst) :=
    (continuous_normalEpigraphBoundaryPairing hp hφ hχ hχc v).comp
      (W1p.restrictL (U := normalEpigraph φ) (Omega := ⊤) (p := p) (mu := volume) le_top).continuous
  have hwhole (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p) :
      ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
          (fderiv ℝ χ x v * W1p.value (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤) w) x +
            χ x * ⟪v, W1p.gradient (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤) w) x⟫_ℝ) =
        ∫ y : E, W1p.normalEpigraphTrace hp hφ
          (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤) w) y *
          χ (normalGraphEmbedding φ y) * (⟪v.snd, ∇ φ y⟫_ℝ - v.fst) := by
    refine (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := p) hp).induction_on w
      (isClosed_eq hc_bulk hc_bdy) fun ψ ↦ ?_
    have hψ : ContDiff ℝ 1 (ψ : WithLp 2 (ℝ × E) → ℝ) :=
      ψ.contDiff.of_le (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hval := W1p.value_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) ψ
    have hgrad := W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) ψ
    have hv_ae := testFunctionLp_apply_ae (mu := volume) p ψ
    have hg_ae := gradientTestFunctionLp_apply_ae (mu := volume) p ψ
    simp only [Opens.coe_top, Measure.restrict_univ] at hv_ae hg_ae
    have hF_cd : ContDiff ℝ 1 (fun x : WithLp 2 (ℝ × E) ↦ (χ x * ψ x) • v) :=
      (hχ.mul hψ).smul contDiff_const
    have hF_cpt : HasCompactSupport (fun x : WithLp 2 (ℝ × E) ↦ (χ x * ψ x) • v) :=
      hχc.mul_right.smul_right
    have hdiv_pt (x : WithLp 2 (ℝ × E)) :
        pointwiseDiv (fun y ↦ (χ y * ψ y) • v) x =
          fderiv ℝ (fun y ↦ χ y * ψ y) x v := by
      let b₀ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
      let b₁ := stdOrthonormalBasis ℝ E
      let be := b₀.prod b₁
      rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ be]
      have hfd : fderiv ℝ (fun y ↦ (χ y * ψ y) • v) x =
          (fderiv ℝ (fun y ↦ χ y * ψ y) x).smulRight v :=
        (((hχ.mul hψ).differentiable one_ne_zero x).hasFDerivAt.smul_const v).fderiv
      rw [hfd]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        inner_smul_right]
      have hsum : ∑ i, fderiv ℝ (fun y ↦ χ y * ψ y) x (be i) * ⟪be i, v⟫_ℝ =
          fderiv ℝ (fun y ↦ χ y * ψ y) x (∑ i, ⟪be i, v⟫_ℝ • be i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [hsum, be.sum_repr' v]
    have htrace_ae : ∀ᵐ y ∂(volume : Measure E),
        W1p.normalEpigraphTrace hp hφ
            (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤)
              (W1p.ofTestFunctionₗ volume ⊤ p ψ)) y =
          ψ (normalGraphEmbedding φ y) := by
      refine W1p.normalEpigraphTrace_apply_ae_of_continuousOn hp hφ hψ.continuous.continuousOn ?_
      filter_upwards [W1p.value_restrictL_ae (le_top : normalEpigraph φ ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ p ψ),
        ae_restrict_of_ae hv_ae] with x hx1 hx2
      rw [hx1, hval, hx2]
    have hlhs_eq :
        (∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
            (fderiv ℝ χ x v * W1p.value (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤)
                (W1p.ofTestFunctionₗ volume ⊤ p ψ)) x +
              χ x * ⟪v, W1p.gradient (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤)
                (W1p.ofTestFunctionₗ volume ⊤ p ψ)) x⟫_ℝ)) =
          ∫ x in (normalEpigraph φ : Set (WithLp 2 (ℝ × E))),
            pointwiseDiv (fun y ↦ (χ y * ψ y) • v) x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_restrictL_ae (le_top : normalEpigraph φ ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ p ψ),
        W1p.gradient_restrictL_ae (le_top : normalEpigraph φ ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ p ψ),
        ae_restrict_of_ae hv_ae, ae_restrict_of_ae hg_ae] with x hx1 hx2 hx3 hx4
      have hvx :
          W1p.value (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ p ψ)) x = (ψ : WithLp 2 (ℝ × E) → ℝ) x := by
        rw [hx1, hval, hx3]
      have hgx :
          W1p.gradient (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ p ψ)) x = ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x := by
        rw [hx2, hgrad, hx4]
      have hfm :
          fderiv ℝ (fun y ↦ χ y * ψ y) x v =
            χ x * fderiv ℝ (ψ : WithLp 2 (ℝ × E) → ℝ) x v + ψ x * fderiv ℝ χ x v := by
        rw [fderiv_fun_mul (hχ.differentiable one_ne_zero x) (hψ.differentiable one_ne_zero x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
      have hgr : ⟪v, ∇ (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ =
          fderiv ℝ (ψ : WithLp 2 (ℝ × E) → ℝ) x v := by
        rw [real_inner_comm, inner_gradient_left]
      rw [hvx, hgx, hdiv_pt, hfm, hgr]
      ring
    have hdiv_eq := integral_pointwiseDiv_normalEpigraph_opens hφ hF_cd hF_cpt
    have hrhs_eq :
        (∫ y : E,
            ⟪((χ (normalGraphEmbedding φ y) * ψ (normalGraphEmbedding φ y)) • v).snd, ∇ φ y⟫_ℝ -
              ((χ (normalGraphEmbedding φ y) * ψ (normalGraphEmbedding φ y)) • v).fst) =
          ∫ y : E, W1p.normalEpigraphTrace hp hφ
              (W1p.restrictL (le_top : normalEpigraph φ ≤ ⊤)
                (W1p.ofTestFunctionₗ volume ⊤ p ψ)) y *
            χ (normalGraphEmbedding φ y) * (⟪v.snd, ∇ φ y⟫_ℝ - v.fst) := by
      refine integral_congr_ae ?_
      filter_upwards [htrace_ae] with y hy
      rw [hy, WithLp.smul_snd, WithLp.smul_fst, smul_eq_mul, real_inner_smul_left]
      ring
    exact hlhs_eq.trans (hdiv_eq.trans hrhs_eq)
  have hu_eq := hwhole (W1p.normalEpigraphExtensionL hφ u)
  rwa [W1p.restrictL_normalEpigraphExtensionL] at hu_eq

end HypographDivergence

end TauCeti.PDE

end
