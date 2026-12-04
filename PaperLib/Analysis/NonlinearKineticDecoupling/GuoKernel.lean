module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoCarleman
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Carleman Kernel Representation and Gaussian-Polynomial Bounds

1. Gaussian hyperplane disintegration `lintegral_hyperplane_gauss`.
2. Explicit Carleman integral kernel `carlemanKernel` for truncated angular profiles $\psi$,
   together with its Gaussian-polynomial upper bound `carlemanKernel_le_gaussian`.
3. Pointwise Carleman representation `guoLinearK2GainProf_eq_integral_carlemanKernel` for
   $K_{2,1}^{(\psi)}$, plus the Hilbert–Schmidt kernel `k1Kernel` for $K_1$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section GaussianHyperplane

/-- Standard one-dimensional Gaussian probability density $(2\pi)^{-1/2} e^{-t^2/2}$. -/
noncomputable def gaussPdf (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2)

lemma gaussPdf_pos (t : ℝ) : 0 < gaussPdf t := by
  dsimp only [gaussPdf]
  positivity

lemma gaussPdf_neg (t : ℝ) : gaussPdf (-t) = gaussPdf t := by
  simp only [gaussPdf, neg_sq]

lemma measurable_gaussPdf : Measurable gaussPdf :=
  (measurable_const.mul
    ((continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).measurable))

lemma integrable_gaussPdf : Integrable gaussPdf volume := by
  have heq : gaussPdf =
      fun t : ℝ ↦ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; simp only [gaussPdf]; ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

lemma integral_gaussPdf : (∫ t : ℝ, gaussPdf t) = 1 := by
  have heq : gaussPdf =
      fun t : ℝ ↦ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; simp only [gaussPdf]; ring_nf
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have h2pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [h2pi, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
  norm_num

lemma lintegral_gaussPdf : (∫⁻ t : ℝ, ENNReal.ofReal (gaussPdf t)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_gaussPdf
    (.of_forall fun t ↦ (gaussPdf_pos t).le), integral_gaussPdf, ENNReal.ofReal_one]

/-- Orthogonal projection of $y$ onto $u_\omega^\perp$ for a unit vector $u_\omega$. -/
noncomputable def projPerp {d : ℕ} (uω y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  y - inner ℝ y uω • uω

lemma projPerp_neg {d : ℕ} (uω y : EuclideanSpace ℝ (Fin d)) :
    projPerp (-uω) y = projPerp uω y := by
  simp [projPerp, inner_neg_right, neg_smul, smul_neg]

lemma inner_projPerp_self {d : ℕ} {uω : EuclideanSpace ℝ (Fin d)} (huω : ‖uω‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ uω (projPerp uω y) = 0 := by
  simp only [projPerp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, huω,
    one_pow, mul_one, real_inner_comm y uω, sub_self]

lemma norm_sq_projPerp_add_smul {d : ℕ} {uω : EuclideanSpace ℝ (Fin d)} (huω : ‖uω‖ = 1)
    (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖r • uω + projPerp uω y‖ ^ 2 = r ^ 2 + ‖projPerp uω y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, huω, mul_one, sq_abs,
    inner_smul_left, conj_trivial, inner_projPerp_self huω y, mul_zero, mul_zero, add_zero]

lemma inner_add_projPerp {d : ℕ} {uω : EuclideanSpace ℝ (Fin d)} (huω : ‖uω‖ = 1)
    (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (r • uω + projPerp uω y) uω = r := by
  have h0 : inner ℝ (projPerp uω y) uω = 0 := by
    rw [real_inner_comm]; exact inner_projPerp_self huω y
  rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, huω, one_pow,
    mul_one, h0, add_zero]

lemma projPerp_add_projPerp {d : ℕ} {uω : EuclideanSpace ℝ (Fin d)} (huω : ‖uω‖ = 1)
    (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    projPerp uω (r • uω + projPerp uω y) = projPerp uω y := by
  have h0 : inner ℝ (projPerp uω y) uω = 0 := by
    rw [real_inner_comm]; exact inner_projPerp_self huω y
  conv_lhs =>
    dsimp only [projPerp]
    rw [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, huω, one_pow,
      mul_one]
  change r • uω + projPerp uω y - (r + inner ℝ (projPerp uω y) uω) • uω = projPerp uω y
  rw [h0, add_zero]
  abel

lemma lintegral_hyperplane_gauss_e0 {k : ℕ} {F : EuclideanSpace ℝ (Fin (k + 1)) → ℝ≥0∞}
    (hF : Measurable F) :
    let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
    (∫⁻ z : EuclideanSpace ℝ (Fin (k + 1)), F z) =
      ∫⁻ r : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin (k + 1)),
        ENNReal.ofReal (gaussPdf (inner ℝ y e₀)) * F (r • e₀ + projPerp e₀ y) := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he0_dot : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), inner ℝ x e₀ = x 0 := fun x ↦ by
    simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
  have hsplit_eq : ∀ (t : ℝ) (y_perp : EuclideanSpace ℝ (Fin k)),
      t • e₀ + (carlemanSplitEquiv k).symm (0, y_perp) =
        (carlemanSplitEquiv k).symm (t, y_perp) := by
    intro t y_perp
    ext i
    cases i using Fin.cases with
    | zero =>
      simp [e₀]
    | succ j =>
      simp [e₀]
  have hmp := measurePreserving_carlemanSplitEquiv k
  have hL : (∫⁻ z : EuclideanSpace ℝ (Fin (k + 1)), F z) =
      ∫⁻ r : ℝ, ∫⁻ y_perp : EuclideanSpace ℝ (Fin k),
        F ((carlemanSplitEquiv k).symm (r, y_perp)) := by
    rw [← hmp.symm.lintegral_comp_emb (carlemanSplitEquiv k).symm.measurableEmbedding]
    exact lintegral_prod (fun p ↦ F ((carlemanSplitEquiv k).symm p))
      (hF.comp (carlemanSplitEquiv k).symm.measurable).aemeasurable
  rw [hL]
  refine lintegral_congr fun r ↦ ?_
  have hmp_symm := hmp.symm
  have hcomp_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
        ENNReal.ofReal (gaussPdf (inner ℝ ((carlemanSplitEquiv k).symm p) e₀)) *
          F (r • e₀ + projPerp e₀ ((carlemanSplitEquiv k).symm p))) =
      fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
        ENNReal.ofReal (gaussPdf p.1) * F ((carlemanSplitEquiv k).symm (r, p.2)) := by
    ext ⟨t, y_perp⟩
    have ht : inner ℝ ((carlemanSplitEquiv k).symm (t, y_perp)) e₀ = t := by
      rw [he0_dot]; rfl
    have hproj : projPerp e₀ ((carlemanSplitEquiv k).symm (t, y_perp)) =
        (carlemanSplitEquiv k).symm (0, y_perp) := by
      dsimp only [projPerp]; rw [ht]
      ext i
      cases i using Fin.cases with
      | zero => simp [e₀]
      | succ j => simp [e₀]
    rw [ht, hproj, hsplit_eq r y_perp]
  have hm_prod : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (gaussPdf p.1) * F ((carlemanSplitEquiv k).symm (r, p.2))) :=
    ((measurable_gaussPdf.comp measurable_fst).ennreal_ofReal).mul
      (hF.comp ((carlemanSplitEquiv k).symm.measurable.comp
        (measurable_const.prodMk measurable_snd)))
  have hR_eq : (∫⁻ y : EuclideanSpace ℝ (Fin (k + 1)),
        ENNReal.ofReal (gaussPdf (inner ℝ y e₀)) * F (r • e₀ + projPerp e₀ y)) =
      ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin k),
        ENNReal.ofReal (gaussPdf p.1) * F ((carlemanSplitEquiv k).symm (r, p.2))
          ∂(volume.prod volume) := by
    rw [← hmp_symm.lintegral_comp_emb (carlemanSplitEquiv k).symm.measurableEmbedding]
    exact lintegral_congr (fun p ↦ congrFun hcomp_eq p)
  rw [hR_eq, lintegral_prod _ hm_prod.aemeasurable]
  have h_inner : ∀ t : ℝ, (∫⁻ y_perp : EuclideanSpace ℝ (Fin k),
        ENNReal.ofReal (gaussPdf t) * F ((carlemanSplitEquiv k).symm (r, y_perp))) =
      ENNReal.ofReal (gaussPdf t) * ∫⁻ y_perp : EuclideanSpace ℝ (Fin k),
        F ((carlemanSplitEquiv k).symm (r, y_perp)) := fun t ↦
    lintegral_const_mul _ (hF.comp ((carlemanSplitEquiv k).symm.measurable.comp
      (measurable_const.prodMk measurable_id)))
  simp_rw [h_inner]
  rw [lintegral_mul_const _ (measurable_gaussPdf.ennreal_ofReal), lintegral_gaussPdf, one_mul]

lemma lintegral_hyperplane_gauss {d : ℕ} (hd : 1 ≤ d) {uω : EuclideanSpace ℝ (Fin d)}
    (huω : ‖uω‖ = 1) {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : EuclideanSpace ℝ (Fin d), F z) =
      ∫⁻ r : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (gaussPdf (inner ℝ y uω)) * F (r • uω + projPerp uω y) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_e0 (Nat.succ_pos k) uω huω
  let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
  let Ue : EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
    U.toHomeomorph.toMeasurableEquiv
  have hmpU : MeasurePreserving Ue volume volume := measurePreserving_linearIsometryEquiv_vol U
  have hUe_symm : ∀ z, Ue.symm z = U.symm z := fun _ ↦ rfl
  have hUe_apply : ∀ z, Ue z = U z := fun _ ↦ rfl
  have hL : (∫⁻ z : EuclideanSpace ℝ (Fin (k + 1)), F z) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (k + 1)), (F ∘ Ue.symm) z :=
    (hmpU.symm.lintegral_comp_emb Ue.symm.measurableEmbedding F).symm
  have hmain := lintegral_hyperplane_gauss_e0 (hF.comp Ue.symm.measurable)
  dsimp only at hmain
  rw [hL, hmain]
  refine lintegral_congr fun r ↦ ?_
  rw [← hmpU.lintegral_comp_emb Ue.measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  have hin : inner ℝ (Ue y) e₀ = inner ℝ y uω := by
    change inner ℝ (U y) (EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1) = inner ℝ y uω
    rw [← hU, U.inner_map_map]
  have hmap : U (r • uω + projPerp uω y) = r • e₀ + projPerp e₀ (Ue y) := by
    dsimp only [projPerp, e₀]
    rw [map_add, map_sub, map_smul, map_smul, hU, hUe_apply]
    have hin' : inner ℝ y uω =
        inner ℝ (U y) (EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1) := hin.symm
    rw [hin']
  have hmap' : Ue.symm (r • e₀ + projPerp e₀ (Ue y)) = r • uω + projPerp uω y := by
    rw [hUe_symm, U.symm_apply_eq, hmap]
  change ENNReal.ofReal (gaussPdf (inner ℝ (Ue y) e₀)) *
      F (Ue.symm (r • e₀ + projPerp e₀ (Ue y))) =
    ENNReal.ofReal (gaussPdf (inner ℝ y uω)) * F (r • uω + projPerp uω y)
  rw [hin, hmap']

end GaussianHyperplane

section CarlemanKernelBounds

/-- Inner Gaussian-weighted hyperplane integral $J(v, r, u_\omega)$ appearing in the
Carleman representation of $K_{2,1}^{(\psi)}$. -/
noncomputable def carlemanJ (d : ℕ) (γ : ℝ) (ψ : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) (uω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin d),
    gaussPdf (inner ℝ y uω) *
      (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
      ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
      Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
      Real.sqrt (standardMaxwellian d (v + projPerp uω y))

/-- Explicit Carleman integral kernel $k_{2,1}^{(\psi)}(v, v')$ for $K_{2,1}^{(\psi)}$. -/
noncomputable def carlemanKernel (d : ℕ) (γ : ℝ) (ψ : ℝ → ℝ)
    (v v' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if v = v' then 0 else
    2 * ‖v' - v‖ ^ (-((d : ℝ) - 1)) *
      carlemanJ d γ ψ v ‖v' - v‖ (‖v' - v‖⁻¹ • (v' - v))

lemma carlemanJ_nonneg {d : ℕ} {γ : ℝ} {ψ : ℝ → ℝ} (hψ_nn : ∀ s, 0 ≤ ψ s)
    (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) (uω : EuclideanSpace ℝ (Fin d)) :
    0 ≤ carlemanJ d γ ψ v r uω := by
  refine integral_nonneg fun y ↦ ?_
  have hg : 0 ≤ gaussPdf (inner ℝ y uω) := (gaussPdf_pos _).le
  have hr : 0 ≤ (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) := Real.rpow_nonneg (by positivity) _
  have hM1 : 0 ≤ Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) :=
    Real.sqrt_nonneg _
  have hM2 : 0 ≤ Real.sqrt (standardMaxwellian d (v + projPerp uω y)) := Real.sqrt_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg hr) (hψ_nn _)) hM1) hM2

lemma carlemanKernel_nonneg {d : ℕ} {γ : ℝ} {ψ : ℝ → ℝ} (hψ_nn : ∀ s, 0 ≤ ψ s)
    (v v' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ carlemanKernel d γ ψ v v' := by
  dsimp only [carlemanKernel]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))
      (carlemanJ_nonneg hψ_nn _ _ _)

private lemma integral_gaussPdf_projPerp_ball_le {d : ℕ} (hd : 2 ≤ d)
    {uω : EuclideanSpace ℝ (Fin d)} (huω : ‖uω‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussPdf (inner ℝ y uω) *
        Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
          (fun _ ↦ (1 : ℝ)) (projPerp uω y)) volume ∧
    (∫ y : EuclideanSpace ℝ (Fin d),
      gaussPdf (inner ℝ y uω) * Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
        (fun _ ↦ (1 : ℝ)) (projPerp uω y)) ≤ (2 * R) ^ (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_e0 (Nat.succ_pos k) uω huω
  let e₀ : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
  let F : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun y ↦
    gaussPdf (inner ℝ y uω) *
      Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) R)
        (fun _ ↦ (1 : ℝ)) (projPerp uω y)
  let Ue : EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (k + 1)) :=
    U.toHomeomorph.toMeasurableEquiv
  have hmpU : MeasurePreserving Ue volume volume := measurePreserving_linearIsometryEquiv_vol U
  have hmpS := measurePreserving_carlemanSplitEquiv k
  have hcomp_eq : (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
        F (U.symm ((carlemanSplitEquiv k).symm p))) =
      fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
        gaussPdf p.1 * Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)
          (fun _ ↦ (1 : ℝ)) p.2 := by
    ext ⟨t, y_perp⟩
    have he0_dot : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), inner ℝ x e₀ = x 0 := fun x ↦ by
      simp [e₀, EuclideanSpace.inner_eq_star_dotProduct]
    have hin : inner ℝ (U.symm ((carlemanSplitEquiv k).symm (t, y_perp))) uω = t := by
      calc inner ℝ (U.symm ((carlemanSplitEquiv k).symm (t, y_perp))) uω
          = inner ℝ ((carlemanSplitEquiv k).symm (t, y_perp)) (U uω) := by
            rw [← U.inner_map_map, U.apply_symm_apply]
        _ = ((carlemanSplitEquiv k).symm (t, y_perp)) 0 := by rw [hU, he0_dot]
        _ = t := rfl
    have hproj_norm : ‖projPerp uω (U.symm ((carlemanSplitEquiv k).symm (t, y_perp)))‖ =
        ‖y_perp‖ := by
      have hU_eq : U (projPerp uω (U.symm ((carlemanSplitEquiv k).symm (t, y_perp)))) =
          (carlemanSplitEquiv k).symm (0, y_perp) := by
        dsimp only [projPerp]
        rw [map_sub, map_smul, hin, hU, U.apply_symm_apply]
        ext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp
      rw [← U.norm_map, hU_eq]
      have hsq : ‖(carlemanSplitEquiv k).symm (0, y_perp)‖ ^ 2 = ‖y_perp‖ ^ 2 := by
        rw [norm_sq_carlemanSplitEquiv_symm]; ring
      nlinarith [norm_nonneg ((carlemanSplitEquiv k).symm (0, y_perp)), norm_nonneg y_perp]
    have hmem : projPerp uω (U.symm ((carlemanSplitEquiv k).symm (t, y_perp))) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) R ↔
        y_perp ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
      simp only [Metric.mem_closedBall, dist_zero_right, hproj_norm]
    dsimp only [F]
    rw [hin]
    congr 1
    by_cases h : y_perp ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  have hind : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      gaussPdf p.1 * Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)
        (fun _ ↦ (1 : ℝ)) p.2) (volume.prod volume) :=
    integrable_gaussPdf.mul_prod
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall)
  have hF_int : Integrable F volume := by
    have hi_split : Integrable (fun y' ↦ F (U.symm y')) volume := by
      rw [← (hmpS.symm.integrable_comp_emb (carlemanSplitEquiv k).symm.measurableEmbedding)]
      change Integrable (fun p ↦ F (U.symm ((carlemanSplitEquiv k).symm p))) (volume.prod volume)
      rw [hcomp_eq]
      exact hind
    rw [← (hmpU.symm.integrable_comp_emb Ue.symm.measurableEmbedding)]
    exact hi_split
  refine ⟨hF_int, ?_⟩
  have hcomp_U : (∫ y : EuclideanSpace ℝ (Fin (k + 1)), F y) =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin k),
        gaussPdf p.1 * Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)
          (fun _ ↦ (1 : ℝ)) p.2 := by
    have h1 : (∫ y, F y) = ∫ y', F (U.symm y') :=
      (hmpU.symm.integral_comp Ue.symm.measurableEmbedding F).symm
    have h2 : (∫ y', F (U.symm y')) =
        ∫ p : ℝ × EuclideanSpace ℝ (Fin k), F (U.symm ((carlemanSplitEquiv k).symm p)) :=
      (hmpS.symm.integral_comp (carlemanSplitEquiv k).symm.measurableEmbedding
        (fun y' ↦ F (U.symm y'))).symm
    rw [h1, h2, hcomp_eq]
  have hprod : (∫ p : ℝ × EuclideanSpace ℝ (Fin k),
        gaussPdf p.1 * Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)
          (fun _ ↦ (1 : ℝ)) p.2) =
      (∫ t : ℝ, gaussPdf t) *
        ∫ y_perp : EuclideanSpace ℝ (Fin k),
          Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R)
            (fun _ ↦ (1 : ℝ)) y_perp := by
    exact integral_prod_mul gaussPdf
      (Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) (fun _ ↦ (1 : ℝ)))
  change (∫ y : EuclideanSpace ℝ (Fin (k + 1)), F y) ≤ (2 * R) ^ (k + 1 - 1)
  rw [hcomp_U, hprod, integral_gaussPdf, one_mul,
    integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
  let box : Set (EuclideanSpace ℝ (Fin k)) :=
    (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R ⊆ box := by
    intro y hy i _
    simp only [Metric.mem_closedBall, dist_zero_right] at hy
    have hi : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact ⟨by linarith [abs_le.mp (hi.trans hy)], by linarith [abs_le.mp (hi.trans hy)]⟩
  have hvol_box : volume box = ENNReal.ofReal ((2 * R) ^ k) := by
    have hm_box : MeasurableSet box :=
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
        (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)).measurable
    rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage hm_box.nullMeasurableSet]
    have hpre : (WithLp.toLp 2) ⁻¹' box = Set.univ.pi fun _ : Fin k ↦ Set.Icc (-R) R := rfl
    rw [hpre, volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hvol_le : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) ≤
      ENNReal.ofReal ((2 * R) ^ k) :=
    (measure_mono hsub).trans_eq hvol_box
  have hreal_le :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) ≤ (2 * R) ^ k := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (pow_nonneg (by positivity) k)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  simpa only [Nat.add_sub_cancel] using hreal_le

private lemma maxwellian_carleman_exponent_bound {d : ℕ} {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    {r : ℝ} (uω v_perp w_perp : EuclideanSpace ℝ (Fin d))
    (huω : ‖uω‖ = 1) (hv_perp : inner ℝ uω v_perp = 0) (hw_perp : inner ℝ uω w_perp = 0)
    (hw_bd : ‖w_perp‖ ≤ r / η) :
    ∀ (v₀ : EuclideanSpace ℝ (Fin d)),
      v₀ = inner ℝ v₀ uω • uω + v_perp →
      ‖v₀‖ ^ 2 + ‖v₀ + r • uω‖ ^ 2 ≤
        (1 + 8 / η ^ 2) * (‖v₀ + r • uω + w_perp‖ ^ 2 + ‖v₀ + w_perp‖ ^ 2) := by
  intro v₀ hv₀
  let vp : ℝ := inner ℝ v₀ uω
  have h_v : ‖v₀‖ ^ 2 = vp ^ 2 + ‖v_perp‖ ^ 2 := by
    conv_lhs => rw [hv₀]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, huω, mul_one, sq_abs,
      inner_smul_left, conj_trivial, hv_perp, mul_zero, mul_zero, add_zero]
  have h_vp : ‖v₀ + r • uω‖ ^ 2 = (vp + r) ^ 2 + ‖v_perp‖ ^ 2 := by
    have heq : v₀ + r • uω = (vp + r) • uω + v_perp := by rw [hv₀, add_smul]; abel
    rw [heq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, huω, mul_one, sq_abs,
      inner_smul_left, conj_trivial, hv_perp, mul_zero, mul_zero, add_zero]
  have h_vw : ‖v₀ + w_perp‖ ^ 2 = vp ^ 2 + ‖v_perp + w_perp‖ ^ 2 := by
    have heq : v₀ + w_perp = vp • uω + (v_perp + w_perp) := by rw [hv₀]; abel
    rw [heq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, huω, mul_one, sq_abs,
      inner_smul_left, conj_trivial, inner_add_right, hv_perp, hw_perp, add_zero,
      mul_zero, mul_zero, add_zero]
  have h_vpw : ‖v₀ + r • uω + w_perp‖ ^ 2 = (vp + r) ^ 2 + ‖v_perp + w_perp‖ ^ 2 := by
    have heq : v₀ + r • uω + w_perp = (vp + r) • uω + (v_perp + w_perp) := by
      rw [hv₀, add_smul]; abel
    rw [heq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, huω, mul_one, sq_abs,
      inner_smul_left, conj_trivial, inner_add_right, hv_perp, hw_perp, add_zero,
      mul_zero, mul_zero, add_zero]
  have hr_sq : r ^ 2 ≤ 2 * (vp ^ 2 + (vp + r) ^ 2) := by
    nlinarith [sq_nonneg (2 * vp + r)]
  have hvperp_sq : ‖v_perp‖ ^ 2 ≤ 2 * ‖v_perp + w_perp‖ ^ 2 + 2 * ‖w_perp‖ ^ 2 := by
    have htri : ‖v_perp‖ ≤ ‖v_perp + w_perp‖ + ‖w_perp‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (v_perp + w_perp) w_perp
    have hsq1 : ‖v_perp‖ ^ 2 ≤ (‖v_perp + w_perp‖ + ‖w_perp‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v_perp + w_perp‖ - ‖w_perp‖)]
  have hw_sq : ‖w_perp‖ ^ 2 ≤ (r / η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_bd 2
  have h_r_eta : 4 * (r / η) ^ 2 ≤ (8 / η ^ 2) * (vp ^ 2 + (vp + r) ^ 2) := by
    have h1 : 4 * (r / η) ^ 2 = (4 / η ^ 2) * r ^ 2 := by ring
    rw [h1]
    calc (4 / η ^ 2) * r ^ 2 ≤ (4 / η ^ 2) * (2 * (vp ^ 2 + (vp + r) ^ 2)) :=
          mul_le_mul_of_nonneg_left hr_sq (by positivity)
      _ = (8 / η ^ 2) * (vp ^ 2 + (vp + r) ^ 2) := by ring
  have hη_sq_le : (1 : ℝ) ≤ 8 / η ^ 2 := by
    have h1 : η ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos hη)]; linarith
  rw [h_v, h_vp, h_vw, h_vpw]
  have hvp_nn : 0 ≤ vp ^ 2 + (vp + r) ^ 2 := by positivity
  have hperp_nn : 0 ≤ ‖v_perp + w_perp‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hη_sq_le hperp_nn]

private lemma measurable_carlemanJIntegrand (d : ℕ) (γ : ℝ) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) (uω : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
        ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
        Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
        Real.sqrt (standardMaxwellian d (v + projPerp uω y))) := by
  have hin : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y uω) :=
    (continuous_id.inner continuous_const).measurable
  have hp : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ projPerp uω y) :=
    measurable_id.sub (hin.smul measurable_const)
  have hrad : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ r ^ 2 + ‖projPerp uω y‖ ^ 2) :=
    measurable_const.add ((continuous_norm.measurable.comp hp).pow_const 2)
  have hmψ : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2))) :=
    hψ_meas.comp (measurable_const.div (continuous_sqrt.measurable.comp hrad))
  have hmM1 : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y))) :=
    (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp (measurable_const.add hp)
  have hmM2 : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d (v + projPerp uω y))) :=
    (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp (measurable_const.add hp)
  exact ((((measurable_gaussPdf.comp hin).mul (hrad.pow_const _)).mul hmψ).mul hmM1).mul hmM2

lemma carlemanKernel_le_gaussian {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {η M : ℝ} (hη₀ : 0 < η)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0) :
    ∃ (C_ker cη : ℝ), 0 < C_ker ∧ 0 < cη ∧
      ∀ v v' : EuclideanSpace ℝ (Fin d),
        0 ≤ carlemanKernel d γ ψ v v' ∧
        carlemanKernel d γ ψ v v' ≤
          C_ker * ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
            ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2)) := by
  by_cases hη₁ : η ≤ 1
  case neg =>
    have hψ_zero : ∀ s, ψ s = 0 := fun s ↦ hψ_supp s (Or.inr (by linarith [abs_nonneg s]))
    refine ⟨1, 1, one_pos, one_pos, fun v v' ↦
      ⟨carlemanKernel_nonneg (fun s ↦ (hψ_bd s).1) v v', ?_⟩⟩
    have hk0 : carlemanKernel d γ ψ v v' = 0 := by
      dsimp only [carlemanKernel, carlemanJ]
      split_ifs
      · rfl
      · simp only [hψ_zero, mul_zero, zero_mul, integral_zero]
    rw [hk0]
    positivity
  let cη : ℝ := 1 / (4 * (1 + 8 / η ^ 2))
  have hcη : 0 < cη := by positivity
  have hM0 : 0 ≤ M := (hψ_bd 0).1.trans (hψ_bd 0).2
  let aM : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let C_ker : ℝ := 2 * M * (2 / η) ^ γ * aM * (2 / η) ^ (d - 1) + 1
  have hC_ker : 0 < C_ker := by positivity
  refine ⟨C_ker, cη, hC_ker, hcη, fun v v' ↦ ⟨carlemanKernel_nonneg (fun s ↦ (hψ_bd s).1) v v', ?_⟩⟩
  by_cases hvv' : v = v'
  · subst hvv'
    simp only [carlemanKernel, ↓reduceIte]
    positivity
  · have hne : v' - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvv')
    let r : ℝ := ‖v' - v‖
    have hr : 0 < r := norm_pos_iff.mpr hne
    let uω : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v' - v)
    have huω : ‖uω‖ = 1 := by simp [uω, r, norm_smul, inv_mul_cancel₀ hr.ne']
    have hv'_eq : v + r • uω = v' := by
      simp only [uω, r, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    let R : ℝ := r / η
    have hR : 0 ≤ R := by positivity
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
          ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
          Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
          Real.sqrt (standardMaxwellian d (v + projPerp uω y)) ≤
        (M * (2 / η) ^ γ * aM *
          ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
          ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) *
          (gaussPdf (inner ℝ y uω) *
            Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
              (fun _ ↦ (1 : ℝ)) (projPerp uω y)) := by
      intro y
      let w_perp := projPerp uω y
      have hg_nn : 0 ≤ gaussPdf (inner ℝ y uω) := (gaussPdf_pos _).le
      by_cases hψ0 : ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) = 0
      · change gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) *
            ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) *
            Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) *
            Real.sqrt (standardMaxwellian d (v + w_perp)) ≤ _
        rw [hψ0, mul_zero, zero_mul, zero_mul]
        refine mul_nonneg ?_ (mul_nonneg hg_nn
          (Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (projPerp uω y)))
        positivity
      · have hrad_pos : 0 < r ^ 2 + ‖w_perp‖ ^ 2 := by positivity
        have hsqrt_pos : 0 < √(r ^ 2 + ‖w_perp‖ ^ 2) := Real.sqrt_pos.mpr hrad_pos
        have hs_ge : η ≤ r / √(r ^ 2 + ‖w_perp‖ ^ 2) := by
          by_contra hlt
          push Not at hlt
          have habs : |-r / √(r ^ 2 + ‖w_perp‖ ^ 2)| < η := by
            rw [neg_div, abs_neg, abs_of_pos (div_pos hr hsqrt_pos)]
            exact hlt
          exact hψ0 (hψ_supp _ (Or.inl habs))
        have hrad_le : √(r ^ 2 + ‖w_perp‖ ^ 2) ≤ r / η := by
          rw [le_div_iff₀ hη₀]
          have h1 := (le_div_iff₀ hsqrt_pos).mp hs_ge
          linarith
        have hw_bd : ‖w_perp‖ ≤ R := by
          have h1 : ‖w_perp‖ ≤ √(r ^ 2 + ‖w_perp‖ ^ 2) := by
            conv_lhs => rw [← Real.sqrt_sq (norm_nonneg w_perp)]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
          exact h1.trans hrad_le
        have hmem_R : w_perp ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hw_bd
        have h_rpow : (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) ≤
            (2 / η) ^ γ * ((1 + ‖v‖) ^ γ * (1 + ‖v'‖) ^ γ) := by
          have h1 : (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) = (√(r ^ 2 + ‖w_perp‖ ^ 2)) ^ γ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrad_pos.le]
            congr 1; ring
          have hr_prod : r ≤ (1 + ‖v‖) * (1 + ‖v'‖) := by
            have htri : r ≤ ‖v'‖ + ‖v‖ := norm_sub_le v' v
            nlinarith [norm_nonneg v, norm_nonneg v']
          have hη_le : r / η ≤ (2 / η) * ((1 + ‖v‖) * (1 + ‖v'‖)) := by
            have h12 : r / η ≤ (1 / η) * ((1 + ‖v‖) * (1 + ‖v'‖)) := by
              rw [show r / η = (1 / η) * r by ring]
              exact mul_le_mul_of_nonneg_left hr_prod (by positivity)
            have h23 : (1 / η) * ((1 + ‖v‖) * (1 + ‖v'‖)) ≤
                (2 / η) * ((1 + ‖v‖) * (1 + ‖v'‖)) := by
              gcongr; norm_num
            exact h12.trans h23
          rw [h1]
          calc (√(r ^ 2 + ‖w_perp‖ ^ 2)) ^ γ ≤ (r / η) ^ γ :=
                Real.rpow_le_rpow hsqrt_pos.le hrad_le hγ₀
            _ ≤ ((2 / η) * ((1 + ‖v‖) * (1 + ‖v'‖))) ^ γ :=
                Real.rpow_le_rpow (div_nonneg hr.le hη₀.le) hη_le hγ₀
            _ = (2 / η) ^ γ * ((1 + ‖v‖) ^ γ * (1 + ‖v'‖) ^ γ) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)]
        have hv_split : v = inner ℝ v uω • uω + projPerp uω v := by
          simp [projPerp]
        have hexp_bound : ‖v‖ ^ 2 + ‖v'‖ ^ 2 ≤
            (1 + 8 / η ^ 2) * (‖v' + w_perp‖ ^ 2 + ‖v + w_perp‖ ^ 2) := by
          rw [← hv'_eq]
          exact maxwellian_carleman_exponent_bound hη₀ hη₁ uω (projPerp uω v) w_perp huω
            (inner_projPerp_self huω v) (inner_projPerp_self huω y) hw_bd v hv_split
        have hM_prod : Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) *
              Real.sqrt (standardMaxwellian d (v + w_perp)) ≤
            aM * Real.exp (-cη * ‖v‖ ^ 2) * Real.exp (-cη * ‖v'‖ ^ 2) := by
          have hsqM : ∀ x : EuclideanSpace ℝ (Fin d),
              Real.sqrt (standardMaxwellian d x) =
                (2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-‖x‖ ^ 2 / 4) := fun x ↦ by
            rw [standardMaxwellian_apply, globalMaxwellian_apply, Real.sqrt_mul (by positivity)]
            simp only [one_mul, mul_one, sub_zero]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.exp_half]
            congr 2 <;> ring
          rw [hv'_eq, hsqM (v' + w_perp), hsqM (v + w_perp)]
          have haM_eq : (2 * Real.pi) ^ (-(d : ℝ) / 4) * (2 * Real.pi) ^ (-(d : ℝ) / 4) = aM := by
            rw [← Real.rpow_add (by positivity)]
            congr 1; ring
          have hexp_lhs : Real.exp (-‖v' + w_perp‖ ^ 2 / 4) * Real.exp (-‖v + w_perp‖ ^ 2 / 4) =
              Real.exp (-(‖v' + w_perp‖ ^ 2 + ‖v + w_perp‖ ^ 2) / 4) := by
            rw [← Real.exp_add]; congr 1; ring
          have hexp_rhs : Real.exp (-cη * ‖v‖ ^ 2) * Real.exp (-cη * ‖v'‖ ^ 2) =
              Real.exp (-cη * (‖v‖ ^ 2 + ‖v'‖ ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h_ineq : -(‖v' + w_perp‖ ^ 2 + ‖v + w_perp‖ ^ 2) / 4 ≤
              -cη * (‖v‖ ^ 2 + ‖v'‖ ^ 2) := by
            have hcη_eq : cη * (1 + 8 / η ^ 2) = 1 / 4 := by
              dsimp only [cη]; field_simp [(by positivity : 0 < 1 + 8 / η ^ 2).ne']
            nlinarith [mul_le_mul_of_nonneg_left hexp_bound hcη.le]
          calc ((2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-‖v' + w_perp‖ ^ 2 / 4)) *
                ((2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-‖v + w_perp‖ ^ 2 / 4))
              = aM * Real.exp (-(‖v' + w_perp‖ ^ 2 + ‖v + w_perp‖ ^ 2) / 4) := by
                rw [← haM_eq, ← hexp_lhs]; ring
            _ ≤ aM * Real.exp (-cη * (‖v‖ ^ 2 + ‖v'‖ ^ 2)) := by gcongr
            _ = aM * Real.exp (-cη * ‖v‖ ^ 2) * Real.exp (-cη * ‖v'‖ ^ 2) := by
                rw [mul_assoc, hexp_rhs]
        rw [Set.indicator_of_mem hmem_R, mul_one]
        have hψ_le := (hψ_bd (-r / √(r ^ 2 + ‖w_perp‖ ^ 2))).2
        have hψ_nn := (hψ_bd (-r / √(r ^ 2 + ‖w_perp‖ ^ 2))).1
        calc gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) *
              ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) *
              Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) *
              Real.sqrt (standardMaxwellian d (v + w_perp))
            = gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) *
                ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) *
                (Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) *
                  Real.sqrt (standardMaxwellian d (v + w_perp))) := by ring
          _ ≤ gaussPdf (inner ℝ y uω) *
                ((2 / η) ^ γ * ((1 + ‖v‖) ^ γ * (1 + ‖v'‖) ^ γ)) * M *
                (aM * Real.exp (-cη * ‖v‖ ^ 2) * Real.exp (-cη * ‖v'‖ ^ 2)) := by
              gcongr
          _ = (M * (2 / η) ^ γ * aM *
                ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
                ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) *
                gaussPdf (inner ℝ y uω) := by ring
    have hball := integral_gaussPdf_projPerp_ball_le hd huω hR
    have hint_dom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (M * (2 / η) ^ γ * aM *
          ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
          ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) *
          (gaussPdf (inner ℝ y uω) *
            Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
              (fun _ ↦ (1 : ℝ)) (projPerp uω y))) volume :=
      hball.1.const_mul _
    have hint_J : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
          ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
          Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
          Real.sqrt (standardMaxwellian d (v + projPerp uω y))) volume := by
      have hm_J : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
            ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
            Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
            Real.sqrt (standardMaxwellian d (v + projPerp uω y))) :=
        measurable_carlemanJIntegrand d γ hψ_meas v r uω
      refine hint_dom.mono' hm_J.aestronglyMeasurable (.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
          ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
          Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
          Real.sqrt (standardMaxwellian d (v + projPerp uω y)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (gaussPdf_pos _).le
          (Real.rpow_nonneg (by positivity) _)) (hψ_bd _).1) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      exact hpt y
    have hJ_le : carlemanJ d γ ψ v r uω ≤
        (M * (2 / η) ^ γ * aM *
          ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
          ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) * (2 * R) ^ (d - 1) := by
      calc carlemanJ d γ ψ v r uω
          ≤ ∫ y : EuclideanSpace ℝ (Fin d),
              (M * (2 / η) ^ γ * aM *
                ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
                ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) *
                (gaussPdf (inner ℝ y uω) *
                  Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
                    (fun _ ↦ (1 : ℝ)) (projPerp uω y)) :=
            integral_mono hint_J hint_dom hpt
        _ = (M * (2 / η) ^ γ * aM *
                ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
                ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) *
              ∫ y : EuclideanSpace ℝ (Fin d),
                gaussPdf (inner ℝ y uω) *
                  Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
                    (fun _ ↦ (1 : ℝ)) (projPerp uω y) :=
            integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hball.2 (by positivity)
    have hr_pow : r ^ (-((d : ℝ) - 1)) * (2 * R) ^ (d - 1) = (2 / η) ^ (d - 1) := by
      have hR_eq : 2 * R = (2 / η) * r := by dsimp only [R]; ring
      rw [hR_eq, mul_pow, ← mul_assoc, mul_comm (r ^ (-((d : ℝ) - 1))) ((2 / η) ^ (d - 1)),
        mul_assoc, ← Real.rpow_natCast r (d - 1)]
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hcast, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]
    dsimp only [carlemanKernel]
    split_ifs
    calc 2 * r ^ (-((d : ℝ) - 1)) * carlemanJ d γ ψ v r uω
        ≤ 2 * r ^ (-((d : ℝ) - 1)) *
            ((M * (2 / η) ^ γ * aM *
              ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
              ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) * (2 * R) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hJ_le (by positivity)
      _ = (2 * M * (2 / η) ^ γ * aM *
              ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
              ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2))) *
            (r ^ (-((d : ℝ) - 1)) * (2 * R) ^ (d - 1)) := by ring
      _ = (2 * M * (2 / η) ^ γ * aM * (2 / η) ^ (d - 1)) *
            ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
            ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2)) := by
          rw [hr_pow]; ring
      _ ≤ C_ker * ((1 + ‖v‖) ^ γ * Real.exp (-cη * ‖v‖ ^ 2)) *
            ((1 + ‖v'‖) ^ γ * Real.exp (-cη * ‖v'‖ ^ 2)) := by
          have hcle : 2 * M * (2 / η) ^ γ * aM * (2 / η) ^ (d - 1) ≤ C_ker := by
            dsimp only [C_ker]; linarith
          gcongr

end CarlemanKernelBounds

section CarlemanRepresentation

@[simp] lemma carlemanKernel_self (d : ℕ) (γ : ℝ) (ψ : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    carlemanKernel d γ ψ v v = 0 := by
  simp [carlemanKernel]

lemma measurable_carlemanJ (d : ℕ) (γ : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      carlemanJ d γ ψ q.1.1 q.1.2 q.2) := by
  let F : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    gaussPdf (inner ℝ p.2 p.1.2) *
      (p.1.1.2 ^ 2 + ‖projPerp p.1.2 p.2‖ ^ 2) ^ (γ / 2) *
      ψ (-p.1.1.2 / √(p.1.1.2 ^ 2 + ‖projPerp p.1.2 p.2‖ ^ 2)) *
      Real.sqrt (standardMaxwellian d (p.1.1.1 + p.1.1.2 • p.1.2 + projPerp p.1.2 p.2)) *
      Real.sqrt (standardMaxwellian d (p.1.1.1 + projPerp p.1.2 p.2))
  have hmF : Measurable F := by
    have hin : Measurable (fun p : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ inner ℝ p.2 p.1.2) :=
      (continuous_snd.inner (continuous_snd.comp continuous_fst)).measurable
    have hp : Measurable (fun p : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ projPerp p.1.2 p.2) :=
      measurable_snd.sub (hin.smul measurable_fst.snd)
    have hrad : Measurable (fun p : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ p.1.1.2 ^ 2 + ‖projPerp p.1.2 p.2‖ ^ 2) :=
      (measurable_fst.fst.snd.pow_const 2).add ((continuous_norm.measurable.comp hp).pow_const 2)
    have hmψ : Measurable (fun p : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ψ (-p.1.1.2 / √(p.1.1.2 ^ 2 + ‖projPerp p.1.2 p.2‖ ^ 2))) :=
      hψ.comp (measurable_fst.fst.snd.neg.div (continuous_sqrt.measurable.comp hrad))
    have hM1 : Measurable (fun p : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (standardMaxwellian d (p.1.1.1 + p.1.1.2 • p.1.2 + projPerp p.1.2 p.2))) :=
      (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp
        ((measurable_fst.fst.fst.add (measurable_fst.fst.snd.smul measurable_fst.snd)).add hp)
    have hM2 : Measurable (fun p : ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (standardMaxwellian d (p.1.1.1 + projPerp p.1.2 p.2))) :=
      (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp
        (measurable_fst.fst.fst.add hp)
    exact ((((measurable_gaussPdf.comp hin).mul (hrad.pow_const _)).mul hmψ).mul hM1).mul hM2
  exact hmF.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_carlemanKernel (d : ℕ) (γ : ℝ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      carlemanKernel d γ ψ p.1 p.2) := by
  let s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {p | p.1 ≠ p.2}
  have hs : MeasurableSet s :=
    (isClosed_diagonal (X := EuclideanSpace ℝ (Fin d))).measurableSet.compl
  have hdiff : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 - p.1) := measurable_snd.sub measurable_fst
  have hnorm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2 - p.1‖) := continuous_norm.measurable.comp hdiff
  have hdir : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)) := hnorm.inv.smul hdiff
  have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((p.1, ‖p.2 - p.1‖), ‖p.2 - p.1‖⁻¹ • (p.2 - p.1))) :=
    (measurable_fst.prodMk hnorm).prodMk hdir
  have hJ : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      carlemanJ d γ ψ p.1 ‖p.2 - p.1‖ (‖p.2 - p.1‖⁻¹ • (p.2 - p.1))) := by
    change Measurable ((fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
      carlemanJ d γ ψ q.1.1 q.1.2 q.2) ∘
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((p.1, ‖p.2 - p.1‖), ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)))
    exact (measurable_carlemanJ d γ hψ).comp hmap
  have hpre : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * ‖p.2 - p.1‖ ^ (-((d : ℝ) - 1))) :=
    measurable_const.mul (hnorm.pow_const (-((d : ℝ) - 1)))
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        carlemanKernel d γ ψ p.1 p.2) =
      s.indicator (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ‖p.2 - p.1‖ ^ (-((d : ℝ) - 1)) *
          carlemanJ d γ ψ p.1 ‖p.2 - p.1‖ (‖p.2 - p.1‖⁻¹ • (p.2 - p.1))) := by
    funext p
    by_cases hp : p.1 = p.2
    · simp only [carlemanKernel, hp, ↓reduceIte]
      rw [Set.indicator_of_notMem (fun h' : p.1 ≠ p.2 ↦ h' hp)]
    · simp only [carlemanKernel, hp, ↓reduceIte]
      rw [Set.indicator_of_mem (hp : p ∈ s)]
  rw [heq]
  exact (hpre.mul hJ).indicator hs

private lemma integrable_carlemanJ {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {η M : ℝ} (hη₀ : 0 < η) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0)
    (v : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {uω : EuclideanSpace ℝ (Fin d)} (huω : ‖uω‖ = 1) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
        ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
        Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
        Real.sqrt (standardMaxwellian d (v + projPerp uω y))) volume := by
  let R : ℝ := r / η
  have hR : 0 ≤ R := by positivity
  have hM0 : 0 ≤ M := (hψ_bd 0).1.trans (hψ_bd 0).2
  have hball := integral_gaussPdf_projPerp_ball_le hd huω hR
  have hint_dom : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      (M * (r / η) ^ γ) *
        (gaussPdf (inner ℝ y uω) *
          Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
            (fun _ ↦ (1 : ℝ)) (projPerp uω y))) volume :=
    hball.1.const_mul _
  have hm_J : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
        ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
        Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
        Real.sqrt (standardMaxwellian d (v + projPerp uω y))) :=
    measurable_carlemanJIntegrand d γ hψ_meas v r uω
  refine hint_dom.mono' hm_J.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  let w_perp := projPerp uω y
  have hg_nn : 0 ≤ gaussPdf (inner ℝ y uω) := (gaussPdf_pos _).le
  have hnn : 0 ≤ gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) *
      ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) *
      Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) *
      Real.sqrt (standardMaxwellian d (v + w_perp)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hg_nn
      (Real.rpow_nonneg (by positivity) _)) (hψ_bd _).1) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  by_cases hψ0 : ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) = 0
  · change gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) *
        ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) *
        Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) *
        Real.sqrt (standardMaxwellian d (v + w_perp)) ≤ _
    rw [hψ0, mul_zero, zero_mul, zero_mul]
    refine mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg hR _))
      (mul_nonneg hg_nn
        (Set.indicator_nonneg (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (projPerp uω y)))
  · have hrad_pos : 0 < r ^ 2 + ‖w_perp‖ ^ 2 := by positivity
    have hsqrt_pos : 0 < √(r ^ 2 + ‖w_perp‖ ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hs_ge : η ≤ r / √(r ^ 2 + ‖w_perp‖ ^ 2) := by
      by_contra hlt
      push Not at hlt
      have habs : |-r / √(r ^ 2 + ‖w_perp‖ ^ 2)| < η := by
        rw [neg_div, abs_neg, abs_of_pos (div_pos hr hsqrt_pos)]
        exact hlt
      exact hψ0 (hψ_supp _ (Or.inl habs))
    have hrad_le : √(r ^ 2 + ‖w_perp‖ ^ 2) ≤ R := by
      dsimp only [R]; rw [le_div_iff₀ hη₀]
      have h1 := (le_div_iff₀ hsqrt_pos).mp hs_ge
      linarith
    have hw_bd : ‖w_perp‖ ≤ R := by
      have h1 : ‖w_perp‖ ≤ √(r ^ 2 + ‖w_perp‖ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg w_perp)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
      exact h1.trans hrad_le
    have hmem_R : w_perp ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_bd
    have h_rpow : (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) ≤ (r / η) ^ γ := by
      have h1 : (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) = (√(r ^ 2 + ‖w_perp‖ ^ 2)) ^ γ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hrad_pos.le]; congr 1; ring
      rw [h1]
      exact Real.rpow_le_rpow hsqrt_pos.le hrad_le hγ₀
    rw [Set.indicator_of_mem hmem_R, mul_one]
    have hM1 : Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) ≤ 1 :=
      sqrt_standardMaxwellian_le_one _
    have hM2 : Real.sqrt (standardMaxwellian d (v + w_perp)) ≤ 1 :=
      sqrt_standardMaxwellian_le_one _
    have hψ_le := (hψ_bd (-r / √(r ^ 2 + ‖w_perp‖ ^ 2))).2
    have hψ_nn := (hψ_bd (-r / √(r ^ 2 + ‖w_perp‖ ^ 2))).1
    calc gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖w_perp‖ ^ 2) ^ (γ / 2) *
          ψ (-r / √(r ^ 2 + ‖w_perp‖ ^ 2)) *
          Real.sqrt (standardMaxwellian d (v + r • uω + w_perp)) *
          Real.sqrt (standardMaxwellian d (v + w_perp))
        ≤ gaussPdf (inner ℝ y uω) * (r / η) ^ γ * M * 1 * 1 := by gcongr
      _ = (M * (r / η) ^ γ) * gaussPdf (inner ℝ y uω) := by ring

private noncomputable def carlemanJENN (d : ℕ) (γ : ℝ) (ψ : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) (uω : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ y : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
      ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
      Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
      Real.sqrt (standardMaxwellian d (v + projPerp uω y)))

lemma lintegral_carleman_eq_gain {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {η M : ℝ} (hη₀ : 0 < η) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M) (hψ_even : ∀ s, ψ (-s) = ψ s)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0)
    {H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hH : Measurable H)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ vStar : EuclideanSpace ℝ (Fin d),
      ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (‖v - vStar‖ ^ γ * ψ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          Real.sqrt (standardMaxwellian d vStar) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar v vStar uω))) *
        H (elasticPostVel v vStar uω) ∂sphereSurfaceMeasure d) =
      ∫⁻ v' : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (carlemanKernel d γ ψ v v') * H v' := by
  let Kvv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖v - p.1‖ ^ γ * ψ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2))) *
    H (elasticPostVel v p.1 p.2)
  have hKvv_meas : Measurable Kvv := by
    have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v - p.1) := measurable_const.sub measurable_fst
    have hnr : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖) := continuous_norm.measurable.comp hsub
    have hin : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (v - p.1) p.2) :=
      (continuous_fst.inner continuous_snd : Continuous
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          inner ℝ q.1 q.2)).measurable.comp (hsub.prodMk measurable_snd)
    have hcos : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (v - p.1) p.2 / ‖v - p.1‖) := hin.div hnr
    have hpv : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVel v p.1 p.2) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hpvs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v p.1 p.2) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * ψ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          Real.sqrt (standardMaxwellian d p.1) *
          Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2))) :=
      (((hnr.pow_const γ).mul (hψ_meas.comp hcos)).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp measurable_fst)).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hpvs)
    exact hm1.ennreal_ofReal.mul (hH.comp hpv)
  have hswap1 : (∫⁻ vStar : EuclideanSpace ℝ (Fin d),
        ∫⁻ uω : EuclideanSpace ℝ (Fin d), Kvv (vStar, uω) ∂sphereSurfaceMeasure d) =
      ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ vStar : EuclideanSpace ℝ (Fin d), Kvv (vStar, uω)) ∂sphereSurfaceMeasure d :=
    lintegral_lintegral_swap (μ := volume) (ν := sphereSurfaceMeasure d)
      (f := fun vStar uω ↦ Kvv (vStar, uω)) hKvv_meas.aemeasurable
  let Jfn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := carlemanJENN d γ ψ v
  have hinner_uω : ∀ uω : EuclideanSpace ℝ (Fin d), ‖uω‖ = 1 →
      (∫⁻ vStar : EuclideanSpace ℝ (Fin d), Kvv (vStar, uω)) =
        ∫⁻ r : ℝ, Jfn r uω * H (v + r • uω) := by
    intro uω huω
    have htr : (∫⁻ vStar : EuclideanSpace ℝ (Fin d), Kvv (vStar, uω)) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d), Kvv (v + z, uω) :=
      (lintegral_add_left_eq_self (fun vStar ↦ Kvv (vStar, uω)) v).symm
    have hFz_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ Kvv (v + z, uω)) :=
      hKvv_meas.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    rw [htr, lintegral_hyperplane_gauss (by omega : 1 ≤ d) huω hFz_meas]
    refine lintegral_congr fun r ↦ ?_
    have hm_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
          ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
          Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
          Real.sqrt (standardMaxwellian d (v + projPerp uω y)))) :=
      (measurable_carlemanJIntegrand d γ hψ_meas v r uω).ennreal_ofReal
    dsimp only [Jfn, carlemanJENN]
    rw [← lintegral_mul_const _ hm_y]
    refine lintegral_congr fun y ↦ ?_
    let z := r • uω + projPerp uω y
    have hz_sq : ‖z‖ ^ 2 = r ^ 2 + ‖projPerp uω y‖ ^ 2 :=
      norm_sq_projPerp_add_smul huω r y
    have hz_norm : ‖z‖ = √(r ^ 2 + ‖projPerp uω y‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg z), hz_sq]
    have hz_rpow : ‖z‖ ^ γ = (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) := by
      rw [hz_norm, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hin_z : inner ℝ (v - (v + z)) uω = -r := by
      rw [show v - (v + z) = -z by abel, inner_neg_left, inner_add_projPerp huω r y]
    have hpv_z : elasticPostVel v (v + z) uω = v + r • uω := by
      simp only [elasticPostVel_apply, hin_z, neg_smul, sub_neg_eq_add]
    have hpvs_z : elasticPostVelStar v (v + z) uω = v + projPerp uω y := by
      simp only [elasticPostVelStar_apply, hin_z, neg_smul]
      dsimp only [z]; abel
    have hnorm_neg : ‖v - (v + z)‖ = ‖z‖ := by
      rw [show v - (v + z) = -z by abel, norm_neg]
    dsimp only [Kvv]
    rw [hnorm_neg, hz_rpow, hin_z, hz_norm, hpv_z, hpvs_z]
    rw [show v + z = v + r • uω + projPerp uω y by dsimp only [z]; abel]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussPdf_pos _).le]
    congr 2; ring
  have h1 : (∫⁻ vStar : EuclideanSpace ℝ (Fin d),
        ∫⁻ uω : EuclideanSpace ℝ (Fin d), Kvv (vStar, uω) ∂sphereSurfaceMeasure d) =
      ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ r : ℝ, Jfn r uω * H (v + r • uω)) ∂sphereSurfaceMeasure d := by
    rw [hswap1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with uω huω
    exact hinner_uω uω huω
  have hJfn_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Jfn p.2 p.1 * H (v + p.2 • p.1)) := by
    have h_inner_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
        EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (gaussPdf (inner ℝ q.2 q.1.1) *
          (q.1.2 ^ 2 + ‖projPerp q.1.1 q.2‖ ^ 2) ^ (γ / 2) *
          ψ (-q.1.2 / √(q.1.2 ^ 2 + ‖projPerp q.1.1 q.2‖ ^ 2)) *
          Real.sqrt (standardMaxwellian d (v + q.1.2 • q.1.1 + projPerp q.1.1 q.2)) *
          Real.sqrt (standardMaxwellian d (v + projPerp q.1.1 q.2)))) := by
      have hin : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦ inner ℝ q.2 q.1.1) :=
        (continuous_snd.inner (continuous_fst.comp continuous_fst)).measurable
      have hp : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦ projPerp q.1.1 q.2) :=
        measurable_snd.sub (hin.smul measurable_fst.fst)
      have hrad : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦ q.1.2 ^ 2 + ‖projPerp q.1.1 q.2‖ ^ 2) :=
        (measurable_fst.snd.pow_const 2).add ((continuous_norm.measurable.comp hp).pow_const 2)
      have hmψ : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦ ψ (-q.1.2 / √(q.1.2 ^ 2 + ‖projPerp q.1.1 q.2‖ ^ 2))) :=
        hψ_meas.comp (measurable_fst.snd.neg.div (continuous_sqrt.measurable.comp hrad))
      have hmM1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦
          Real.sqrt (standardMaxwellian d (v + q.1.2 • q.1.1 + projPerp q.1.1 q.2))) :=
        (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp
          ((measurable_const.add (measurable_fst.snd.smul measurable_fst.fst)).add hp)
      have hmM2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          EuclideanSpace ℝ (Fin d) ↦
          Real.sqrt (standardMaxwellian d (v + projPerp q.1.1 q.2))) :=
        (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp
          (measurable_const.add hp)
      exact ((((measurable_gaussPdf.comp hin).mul (hrad.pow_const _)).mul hmψ).mul hmM1).mul
        hmM2 |>.ennreal_ofReal
    have hm_Jfn : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Jfn p.2 p.1) :=
      h_inner_meas.lintegral_prod_right'
    have hm_H : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ H (v + p.2 • p.1)) :=
      hH.comp (measurable_const.add (measurable_snd.smul measurable_fst))
    exact hm_Jfn.mul hm_H
  have hswap2 : (∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ r : ℝ, Jfn r uω * H (v + r • uω)) ∂sphereSurfaceMeasure d) =
      ∫⁻ r : ℝ, ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        Jfn r uω * H (v + r • uω) ∂sphereSurfaceMeasure d :=
    lintegral_lintegral_swap (μ := sphereSurfaceMeasure d) (ν := volume)
      (f := fun uω r ↦ Jfn r uω * H (v + r • uω)) hJfn_meas.aemeasurable
  have houter_meas : Measurable (fun r : ℝ ↦
      ∫⁻ uω : EuclideanSpace ℝ (Fin d), Jfn r uω * H (v + r • uω) ∂sphereSurfaceMeasure d) :=
    (hJfn_meas.comp measurable_swap).lintegral_prod_right'
  have hsplit := lintegral_split_sign houter_meas
  have hneg_eq : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        Jfn (-r) uω * H (v + (-r) • uω) ∂sphereSurfaceMeasure d) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        Jfn r uω * H (v + r • uω) ∂sphereSurfaceMeasure d := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hmp := measurePreserving_neg_sphereSurfaceMeasure d
    have hsymm := (hmp.lintegral_comp_emb (Homeomorph.neg _).measurableEmbedding
      (fun uω ↦ Jfn r uω * H (v + r • uω))).symm
    rw [hsymm]
    refine lintegral_congr fun uω ↦ ?_
    have hJ_neg : Jfn (-r) uω = Jfn r (-uω) := by
      dsimp only [Jfn, carlemanJENN]
      refine lintegral_congr fun y ↦ ?_
      have hs1 : inner ℝ y (-uω) = -inner ℝ y uω := inner_neg_right y uω
      have hs2 : projPerp (-uω) y = projPerp uω y := projPerp_neg uω y
      have hs3 : (-r) • uω = r • (-uω) := by rw [neg_smul, smul_neg]
      rw [hs1, gaussPdf_neg, hs2, neg_sq, hs3]
      rw [neg_neg,
        show -r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2) =
          -(r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) from by ring,
        hψ_even]
    have hH_neg : H (v + (-r) • uω) = H (v + r • (-uω)) := by
      rw [neg_smul, smul_neg]
    simp only [hJ_neg, hH_neg]
  have h2 : (∫⁻ r : ℝ, ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        Jfn r uω * H (v + r • uω) ∂sphereSurfaceMeasure d) =
      ENNReal.ofReal 2 * ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Set.Ioi (0 : ℝ), Jfn r uω * H (v + r • uω)) ∂sphereSurfaceMeasure d := by
    rw [hsplit, hneg_eq, ← two_mul]
    rw [show (2 : ℝ≥0∞) * (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ uω : EuclideanSpace ℝ (Fin d),
          Jfn t uω * H (v + t • uω) ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal 2 * (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ uω : EuclideanSpace ℝ (Fin d),
          Jfn t uω * H (v + t • uω) ∂sphereSurfaceMeasure d) from by norm_num]
    congr 1
    have hswap3 : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ uω : EuclideanSpace ℝ (Fin d),
          Jfn r uω * H (v + r • uω) ∂sphereSurfaceMeasure d) =
        ∫⁻ uω : EuclideanSpace ℝ (Fin d),
          (∫⁻ r in Set.Ioi (0 : ℝ), Jfn r uω * H (v + r • uω)) ∂sphereSurfaceMeasure d :=
      lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (ν := sphereSurfaceMeasure d) (f := fun r uω ↦ Jfn r uω * H (v + r • uω))
        (hJfn_meas.comp measurable_swap).aemeasurable
    exact hswap3
  have hm_r_Ioi : Measurable (fun uω : EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), Jfn r uω * H (v + r • uω)) :=
    hJfn_meas.lintegral_prod_right'
  have h3 : ENNReal.ofReal 2 * ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Set.Ioi (0 : ℝ), Jfn r uω * H (v + r • uω)) ∂sphereSurfaceMeasure d =
      ∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            (ENNReal.ofReal (carlemanKernel d γ ψ v (v + r • uω)) * H (v + r • uω)))
        ∂sphereSurfaceMeasure d := by
    rw [← lintegral_const_mul _ hm_r_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with uω huω
    have hm_pair : Measurable (fun r : ℝ ↦ (uω, r)) :=
      measurable_const.prodMk measurable_id
    have hm_r : Measurable (fun r : ℝ ↦ Jfn r uω * H (v + r • uω)) := by
      change Measurable ((fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Jfn p.2 p.1 * H (v + p.2 • p.1)) ∘ fun r : ℝ ↦ (uω, r))
      exact hJfn_meas.comp hm_pair
    rw [← lintegral_const_mul _ hm_r]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrpos : 0 < r := hr
    have hint_J := integrable_carlemanJ hd hγ₀ hη₀ hψ_meas hψ_bd hψ_supp v hrpos huω
    have hJnn : ∀ y, 0 ≤ gaussPdf (inner ℝ y uω) * (r ^ 2 + ‖projPerp uω y‖ ^ 2) ^ (γ / 2) *
        ψ (-r / √(r ^ 2 + ‖projPerp uω y‖ ^ 2)) *
        Real.sqrt (standardMaxwellian d (v + r • uω + projPerp uω y)) *
        Real.sqrt (standardMaxwellian d (v + projPerp uω y)) := fun y ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (gaussPdf_pos _).le
        (Real.rpow_nonneg (by positivity) _)) (hψ_bd _).1) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    have hJeq : Jfn r uω = ENNReal.ofReal (carlemanJ d γ ψ v r uω) := by
      dsimp only [Jfn, carlemanJENN, carlemanJ]
      exact (ofReal_integral_eq_lintegral_ofReal hint_J (.of_forall hJnn)).symm
    have hne : v ≠ v + r • uω := by
      intro heq
      have h0 : r • uω = 0 := by
        have hsub := congr_arg (fun x ↦ x - v) heq
        simp only [sub_self, add_sub_cancel_left] at hsub
        exact hsub.symm
      have hn : ‖r • uω‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, huω, mul_one] at hn
      linarith
    have hdiff : (v + r • uω) - v = r • uω := by abel
    have hnorm : ‖(v + r • uω) - v‖ = r := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hrpos.le, huω, mul_one]
    have hdir : ‖(v + r • uω) - v‖⁻¹ • ((v + r • uω) - v) = uω := by
      rw [hnorm, hdiff, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    have hker : carlemanKernel d γ ψ v (v + r • uω) =
        2 * r ^ (-((d : ℝ) - 1)) * carlemanJ d γ ψ v r uω := by
      simp only [carlemanKernel, hne, ↓reduceIte]
      rw [hdir, hnorm]
    have hr_inv : r ^ (d - 1) * (2 * r ^ (-((d : ℝ) - 1)) * carlemanJ d γ ψ v r uω) =
        2 * carlemanJ d γ ψ v r uω := by
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have h1 : r ^ (d - 1) * r ^ (-((d : ℝ) - 1)) = 1 := by
        rw [← Real.rpow_natCast r (d - 1), hcast, ← Real.rpow_add hrpos, add_neg_cancel,
          Real.rpow_zero]
      calc r ^ (d - 1) * (2 * r ^ (-((d : ℝ) - 1)) * carlemanJ d γ ψ v r uω)
          = 2 * (r ^ (d - 1) * r ^ (-((d : ℝ) - 1))) * carlemanJ d γ ψ v r uω := by ring
        _ = 2 * 1 * carlemanJ d γ ψ v r uω := by rw [h1]
        _ = 2 * carlemanJ d γ ψ v r uω := by ring
    rw [hJeq, hker, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hrpos.le _), hr_inv]
  have hF_rhs_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (carlemanKernel d γ ψ v (v + z)) * H (v + z)) :=
    (((measurable_carlemanKernel d γ hψ_meas).comp
      (measurable_const.prodMk (measurable_const.add measurable_id))).ennreal_ofReal).mul
      (hH.comp (measurable_const.add measurable_id))
  have h4 : (∫⁻ uω : EuclideanSpace ℝ (Fin d),
        (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d - 1)) *
            (ENNReal.ofReal (carlemanKernel d γ ψ v (v + r • uω)) * H (v + r • uω)))
        ∂sphereSurfaceMeasure d) =
      ∫⁻ v' : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (carlemanKernel d γ ψ v v') * H v' := by
    rw [← lintegral_polar_sphereSurfaceMeasure (by omega : 1 ≤ d) hF_rhs_meas]
    exact lintegral_add_left_eq_self
      (fun v' ↦ ENNReal.ofReal (carlemanKernel d γ ψ v v') * H v') v
  exact h1.trans (hswap2.trans (h2.trans (h3.trans h4)))

lemma guoLinearK2GainProf_eq_integral_carlemanKernel {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {η M : ℝ} (hη₀ : 0 < η) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M) (hψ_even : ∀ s, ψ (-s) = ψ s)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h)
    {v : EuclideanSpace ℝ (Fin d)}
    (hh_int : Integrable (fun v' : EuclideanSpace ℝ (Fin d) ↦
      carlemanKernel d γ ψ v v' * h v') volume) :
    guoLinearK2GainProf d γ ψ h v =
      ∫ v' : EuclideanSpace ℝ (Fin d), carlemanKernel d γ ψ v v' * h v' := by
  let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    ‖v - p.1‖ ^ γ * ψ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2))
  have hw_nn : ∀ p, 0 ≤ w p := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hψ_bd _).1) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hw_meas : Measurable w := by
    have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v - p.1) := measurable_const.sub measurable_fst
    have hnr : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖) := continuous_norm.measurable.comp hsub
    have hin : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (v - p.1) p.2) :=
      (continuous_fst.inner continuous_snd : Continuous
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          inner ℝ q.1 q.2)).measurable.comp (hsub.prodMk measurable_snd)
    have hpvs : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v p.1 p.2) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact (((hnr.pow_const γ).mul (hψ_meas.comp (hin.div hnr))).mul
      ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp measurable_fst)).mul
      ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hpvs)
  have hpv_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  let hpos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (h x) 0
  let hneg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-h x) 0
  have hpos_meas : Measurable hpos := hh_meas.max measurable_const
  have hneg_meas : Measurable hneg := hh_meas.neg.max measurable_const
  have hker_nn : ∀ v', 0 ≤ carlemanKernel d γ ψ v v' := fun v' ↦
    carlemanKernel_nonneg (fun s ↦ (hψ_bd s).1) v v'
  have hpart_int : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g →
      (∀ x, 0 ≤ g x ∧ g x ≤ |h x|) →
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        w p * g (elasticPostVel v p.1 p.2)) (volume.prod (sphereSurfaceMeasure d)) ∧
      Integrable (fun v' : EuclideanSpace ℝ (Fin d) ↦
        carlemanKernel d γ ψ v v' * g v') volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        w p * g (elasticPostVel v p.1 p.2) ∂(volume.prod (sphereSurfaceMeasure d))) =
      ∫ v' : EuclideanSpace ℝ (Fin d), carlemanKernel d γ ψ v v' * g v' := by
    intro g hg_meas hg_bd
    have hg_prod_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        w p * g (elasticPostVel v p.1 p.2)) :=
      hw_meas.mul (hg_meas.comp hpv_meas)
    have hg_rhs_meas : Measurable (fun v' : EuclideanSpace ℝ (Fin d) ↦
        carlemanKernel d γ ψ v v' * g v') :=
      ((measurable_carlemanKernel d γ hψ_meas).comp
        (measurable_const.prodMk measurable_id)).mul hg_meas
    have hl_eq : (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (w p * g (elasticPostVel v p.1 p.2))
            ∂(volume.prod (sphereSurfaceMeasure d))) =
        ∫⁻ v' : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (carlemanKernel d γ ψ v v' * g v') := by
      have heqL : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (w p * g (elasticPostVel v p.1 p.2))) =
          fun p ↦ ENNReal.ofReal (w p) * ENNReal.ofReal (g (elasticPostVel v p.1 p.2)) := by
        ext p; exact ENNReal.ofReal_mul (hw_nn p)
      have heqR : (fun v' : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (carlemanKernel d γ ψ v v' * g v')) =
          fun v' ↦ ENNReal.ofReal (carlemanKernel d γ ψ v v') * ENNReal.ofReal (g v') := by
        ext v'; exact ENNReal.ofReal_mul (hker_nn v')
      rw [heqL, lintegral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (w p) * ENNReal.ofReal (g (elasticPostVel v p.1 p.2)))
        (hw_meas.ennreal_ofReal.mul
          ((hg_meas.comp hpv_meas).ennreal_ofReal)).aemeasurable, heqR]
      exact lintegral_carleman_eq_gain hd hγ₀ hη₀ hψ_meas hψ_bd hψ_even hψ_supp
        hg_meas.ennreal_ofReal v
    have hfin_rhs : Integrable (fun v' : EuclideanSpace ℝ (Fin d) ↦
        carlemanKernel d γ ψ v v' * g v') volume := by
      refine hh_int.norm.mono' hg_rhs_meas.aestronglyMeasurable (.of_forall fun v' ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hker_nn v') (hg_bd v').1), Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (hker_nn v')]
      exact mul_le_mul_of_nonneg_left (hg_bd v').2 (hker_nn v')
    have hlt_top : (∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖w p * g (elasticPostVel v p.1 p.2)‖ₑ
            ∂(volume.prod (sphereSurfaceMeasure d))) < ⊤ := by
      have heq_enorm : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖w p * g (elasticPostVel v p.1 p.2)‖ₑ) =
          fun p ↦ ENNReal.ofReal (w p * g (elasticPostVel v p.1 p.2)) := by
        ext p
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hw_nn p) (hg_bd _).1)]
      have heq_enormR : (fun v' : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (carlemanKernel d γ ψ v v' * g v')) =
          fun v' ↦ ‖carlemanKernel d γ ψ v v' * g v'‖ₑ := by
        ext v'
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hker_nn v') (hg_bd v').1)]
      rw [heq_enorm, hl_eq, heq_enormR]
      exact hfin_rhs.2
    have hfin_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          w p * g (elasticPostVel v p.1 p.2)) (volume.prod (sphereSurfaceMeasure d)) :=
      ⟨hg_prod_meas.aestronglyMeasurable, hlt_top⟩
    refine ⟨hfin_lhs, hfin_rhs, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun p ↦ mul_nonneg (hw_nn p) (hg_bd _).1)
        hg_prod_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun v' ↦ mul_nonneg (hker_nn v') (hg_bd v').1)
        hg_rhs_meas.aestronglyMeasurable,
      hl_eq]
  have hP := hpart_int hpos hpos_meas fun x ↦ ⟨le_max_right _ _, by
    simp only [hpos]; rcases le_total (h x) 0 with hx | hx
    · rw [max_eq_right hx]; exact abs_nonneg _
    · rw [max_eq_left hx, abs_of_nonneg hx]⟩
  have hN := hpart_int hneg hneg_meas fun x ↦ ⟨le_max_right _ _, by
    simp only [hneg]; rcases le_total (-h x) 0 with hx | hx
    · rw [max_eq_right hx]; exact abs_nonneg _
    · rw [max_eq_left hx, ← abs_neg (h x), abs_of_nonneg hx]⟩
  have hdiff_lhs : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        w p * h (elasticPostVel v p.1 p.2)) =
      fun p ↦ w p * hpos (elasticPostVel v p.1 p.2) - w p * hneg (elasticPostVel v p.1 p.2) := by
    ext p
    have hsub_eq : h (elasticPostVel v p.1 p.2) =
        hpos (elasticPostVel v p.1 p.2) - hneg (elasticPostVel v p.1 p.2) := by
      dsimp only [hpos, hneg]
      rcases le_total (h (elasticPostVel v p.1 p.2)) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    rw [hsub_eq, mul_sub]
  have hdiff_rhs : (fun v' : EuclideanSpace ℝ (Fin d) ↦ carlemanKernel d γ ψ v v' * h v') =
      fun v' ↦ carlemanKernel d γ ψ v v' * hpos v' - carlemanKernel d γ ψ v v' * hneg v' := by
    ext v'
    have hsub_eq : h v' = hpos v' - hneg v' := by
      dsimp only [hpos, hneg]
      rcases le_total (h v') 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    rw [hsub_eq, mul_sub]
  have hf_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      w p * h (elasticPostVel v p.1 p.2)) (volume.prod (sphereSurfaceMeasure d)) := by
    rw [hdiff_lhs]
    exact hP.1.sub hN.1
  rw [guoLinearK2GainProf_def]
  change (∫ vStar : EuclideanSpace ℝ (Fin d),
      ∫ uω : EuclideanSpace ℝ (Fin d), w (vStar, uω) * h (elasticPostVel v vStar uω)
        ∂sphereSurfaceMeasure d) = _
  rw [← integral_prod _ hf_prod, hdiff_lhs, integral_sub hP.1 hN.1, hP.2.2, hN.2.2,
    ← integral_sub hP.2.1 hN.2.1, ← hdiff_rhs]

end CarlemanRepresentation

section K1Kernel

/-- Explicit Hilbert–Schmidt kernel $k_1(v, v') = c_b \sqrt{\mathcal{M}(v)}
\lVert v - v' \rVert^\gamma \sqrt{\mathcal{M}(v')}$ for $K_1$. -/
noncomputable def k1Kernel (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (v v' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradCutoffConst d b * Real.sqrt (standardMaxwellian d v) *
    ‖v - v'‖ ^ γ * Real.sqrt (standardMaxwellian d v')

lemma k1Kernel_symm (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (v v' : EuclideanSpace ℝ (Fin d)) :
    k1Kernel d γ b v v' = k1Kernel d γ b v' v := by
  dsimp only [k1Kernel]
  rw [norm_sub_rev]
  ring

lemma k1Kernel_nonneg {d : ℕ} (hd : 2 ≤ d) (γ : ℝ) {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) (v v' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ k1Kernel d γ b v v' := by
  have hcb : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  exact mul_nonneg (mul_nonneg (mul_nonneg hcb (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (norm_nonneg _) _)) (Real.sqrt_nonneg _)

lemma measurable_k1Kernel (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      k1Kernel d γ b p.1 p.2) := by
  have hmM1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d p.1)) :=
    (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp measurable_fst
  have hmM2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d p.2)) :=
    (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp measurable_snd
  have hm_norm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 - p.2‖ ^ γ) :=
    (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const γ
  exact ((measurable_const.mul hmM1).mul hm_norm).mul hmM2

lemma k1Kernel_le_gaussian {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ v v' : EuclideanSpace ℝ (Fin d),
        0 ≤ k1Kernel d γ b v v' ∧
        k1Kernel d γ b v v' ≤
          C₁ * ((1 + ‖v‖) ^ γ * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) *
            ((1 + ‖v'‖) ^ γ * Real.exp (-(1 / 4 : ℝ) * ‖v'‖ ^ 2)) := by
  let aM : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let C₁ : ℝ := gradCutoffConst d b * aM + 1
  have hcb : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have haM : 0 < aM := by positivity
  refine ⟨C₁, by positivity, fun v v' ↦ ⟨k1Kernel_nonneg hd γ hb v v', ?_⟩⟩
  have hsqM : ∀ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt (standardMaxwellian d x) =
        (2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) := fun x ↦ by
    rw [standardMaxwellian_apply, globalMaxwellian_apply, Real.sqrt_mul (by positivity)]
    simp only [one_mul, mul_one, sub_zero]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.exp_half]
    congr 2 <;> ring
  have hnr : ‖v - v'‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖v'‖) ^ γ :=
    norm_sub_rpow_le_one_add hγ₀ v v'
  have haM_eq : (2 * Real.pi) ^ (-(d : ℝ) / 4) * (2 * Real.pi) ^ (-(d : ℝ) / 4) = aM := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  dsimp only [k1Kernel]
  rw [hsqM v, hsqM v']
  calc gradCutoffConst d b *
        ((2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) *
        ‖v - v'‖ ^ γ *
        ((2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-(1 / 4 : ℝ) * ‖v'‖ ^ 2))
      ≤ gradCutoffConst d b *
          ((2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) *
          ((1 + ‖v‖) ^ γ * (1 + ‖v'‖) ^ γ) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-(1 / 4 : ℝ) * ‖v'‖ ^ 2)) := by
        gcongr
    _ = (gradCutoffConst d b * aM) *
          ((1 + ‖v‖) ^ γ * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) *
          ((1 + ‖v'‖) ^ γ * Real.exp (-(1 / 4 : ℝ) * ‖v'‖ ^ 2)) := by
        rw [← haM_eq]; ring
    _ ≤ C₁ * ((1 + ‖v‖) ^ γ * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) *
          ((1 + ‖v'‖) ^ γ * Real.exp (-(1 / 4 : ℝ) * ‖v'‖ ^ 2)) := by
        have hcle : gradCutoffConst d b * aM ≤ C₁ := by dsimp only [C₁]; linarith
        gcongr

lemma guoLinearK1_eq_integral_k1Kernel (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoLinearK1 d γ b h v =
      ∫ v' : EuclideanSpace ℝ (Fin d), k1Kernel d γ b v v' * h v' := by
  rw [guoLinearK1_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v' ↦ ?_)
  dsimp only [k1Kernel]; ring

end K1Kernel

end MeasureTheory
