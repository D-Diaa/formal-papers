/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalEvolution.FractionalCosine
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness Inheritance and Fractional Volterra Convolution Compactness

Establishes compactness inheritance from a strongly continuous $q$-order fractional cosine family
$\{C_q(\theta)\}_{\theta > 0}$ ($1 < q \le 2$) to the associated sine family
$\{S_q(\theta)\}_{\theta \ge 0}$ and Riemann–Liouville family $\{P_q(\theta)\}_{\theta \ge 0}$,
together with sharp Bochner-integrability, $(q - 1)$-Hölder equicontinuity, and Arzelà–Ascoli
relative compactness in $Z$ and $C([0, a], Z)$ for the fractional Volterra convolution
$(V_q h)(\theta) = \int_{(0, \theta)} P_q(\theta - \nu) h(\nu)\,\mathrm{d}\nu$.

## Main declarations

- `FractionalEvolution.FractionalCosineFamily.isCompactOperator_sinOp`,
  `FractionalEvolution.FractionalCosineFamily.isCompactOperator_rlOp`: inheritance of compactness
  from $C_q$ on $(0, a]$ to $S_q$ and $P_q$ on $[0, a]$.
- `FractionalEvolution.FractionalCosineFamily.volterraConv`,
  `FractionalEvolution.FractionalCosineFamily.volterraConv_def`,
  `FractionalEvolution.FractionalCosineFamily.volterraConv_of_nonpos`,
  `FractionalEvolution.FractionalCosineFamily.volterraConv_zero`: fractional Volterra convolution
  operator $(V_q h)(\theta) = \int_{(0, \theta)} P_q(\theta - \nu) h(\nu)\,\mathrm{d}\nu$.
- `FractionalEvolution.FractionalCosineFamily.integrableOn_rlOp_volterra`,
  `FractionalEvolution.FractionalCosineFamily.norm_volterraConv_le_div_gamma_add_one`,
  `FractionalEvolution.FractionalCosineFamily.norm_volterraConv_theta_le`,
  `FractionalEvolution.FractionalCosineFamily.norm_volterraConv_le`,
  `FractionalEvolution.FractionalCosineFamily.norm_volterraConv_sub_le`,
  `FractionalEvolution.FractionalCosineFamily.continuousOn_volterraConv`: Bochner integrability,
  norm estimates, $(q - 1)$-Hölder continuity, and $[0, a]$-continuity of $V_q h$.
- `FractionalEvolution.FractionalCosineFamily.volterraMap`,
  `FractionalEvolution.FractionalCosineFamily.volterraMap_apply_of_continuousOn`,
  `FractionalEvolution.FractionalCosineFamily.volterraMap_of_not_continuousOn`,
  `FractionalEvolution.FractionalCosineFamily.volterraMap_apply`,
  `FractionalEvolution.FractionalCosineFamily.isCompact_closure_volterraConv`,
  `FractionalEvolution.FractionalCosineFamily.isCompact_closure_volterraMap`: bundled continuous
  Volterra map into $C([0, a], Z)$ and relative compactness in $Z$ and $C([0, a], Z)$ on bounded
  measurable subsets via Mazur's convex-hull theorem and Arzelà–Ascoli.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace FractionalEvolution

/-! ### Measure-Theoretic and Total-Boundedness Helpers -/

section Helpers

private lemma setIntegral_Ioo_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → E} (hf : IntegrableOn f (Ioo a c)) :
    ∫ t in Ioo a c, f t = (∫ t in Ioo a b, f t) + ∫ t in Ioo b c, f t := by
  have hf' : IntegrableOn f (Ioc a c) := (integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm).mpr hf
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hf'.mono_set (Ioc_subset_Ioc_right hbc)) (hf'.mono_set (Ioc_subset_Ioc_left hab))

private lemma norm_setIntegral_Ioo_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} (hab : a ≤ b) {f : ℝ → E} (hf : ∀ t ∈ Ioo a b, ‖f t‖ ≤ C) :
    ‖∫ t in Ioo a b, f t‖ ≤ C * (b - a) := by
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top hf).trans_eq ?_
  rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integrableOn_sub_rpow_Ioo_of_le {α a b c : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    IntegrableOn (fun t : ℝ ↦ (c - t) ^ (α - 1)) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (c - b) (c - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (c - t) ^ (α - 1)) volume a b := by
    simpa using (h0.comp_sub_left c).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1

private lemma integral_sub_rpow_Ioo_of_le {α a b c : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    (∫ t in Ioo a b, (c - t) ^ (α - 1)) = ((c - a) ^ α - (c - b) ^ α) / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) c,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel]

private lemma norm_sub_le_of_ordered {E : Type*} [SeminormedAddCommGroup E] {s : Set ℝ}
    {g : ℝ → E} {ρ : ℝ → ℝ}
    (h : ∀ ⦃u v : ℝ⦄, u ∈ s → v ∈ s → u ≤ v → ‖g v - g u‖ ≤ ρ (v - u))
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ s) (hθ₂ : θ₂ ∈ s) :
    ‖g θ₂ - g θ₁‖ ≤ ρ |θ₂ - θ₁| := by
  rcases le_total θ₁ θ₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h hθ₁ hθ₂ hle
  · rw [← norm_neg, neg_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h hθ₂ hθ₁ hle

private lemma continuousOn_of_holder {E : Type*} [SeminormedAddCommGroup E] {s : Set ℝ}
    {g : ℝ → E} {K α : ℝ} (hα : 0 < α)
    (h : ∀ ⦃θ₁ θ₂ : ℝ⦄, θ₁ ∈ s → θ₂ ∈ s → ‖g θ₂ - g θ₁‖ ≤ K * |θ₂ - θ₁| ^ α) :
    ContinuousOn g s := by
  intro θ₀ hθ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hmod_cont : Continuous (fun d : ℝ ↦ K * |d| ^ α) :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le)
  have hmod_zero : K * |(0 : ℝ)| ^ α = 0 := by simp [Real.zero_rpow hα.ne']
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hmod_cont.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ_pos, fun θ hθ hdist ↦ ?_⟩
  have hlt := hδ (x := θ - θ₀) (by simpa [Real.dist_eq] using hdist)
  rw [hmod_zero, Real.dist_eq, sub_zero] at hlt
  rw [dist_eq_norm]
  exact (h hθ₀ hθ).trans_lt (lt_of_abs_lt hlt)

private lemma totallyBounded_of_forall_approx {E : Type*} [PseudoMetricSpace E] {A : Set E}
    (h : ∀ η > 0, ∃ B : Set E, TotallyBounded B ∧ ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ η) :
    TotallyBounded A := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨B, hB, happrox⟩ := h (ε / 3) (by positivity)
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hB (ε / 3) (by positivity)
  refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
  obtain ⟨y, hyB, hxy⟩ := happrox x hx
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (ht_cov hyB)
  refine mem_iUnion₂.mpr ⟨z, hzt, ?_⟩
  rw [Metric.mem_ball] at hyz ⊢
  linarith [dist_triangle x y z]

/-- Mazur convex-hull compactness helper: for a continuous family of compact operators `G` on
`[a, b]`, the Bochner integrals `∫ t in Ioo a b, G t (h t)` over uniformly `R`-bounded measurable
functions `h` all lie inside a single compact subset of `Z`. -/
private lemma exists_isCompact_setIntegral_Ioo_of_compactOperator
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {a b R : ℝ} (hab : a < b) (hR : 0 ≤ R) {G : ℝ → Z →L[ℝ] Z}
    (hG_cont : ContinuousOn G (Icc a b))
    (hG_comp : ∀ t ∈ Icc a b, IsCompactOperator (G t)) :
    ∃ Q : Set Z, IsCompact Q ∧
      ∀ h : ℝ → Z, AEStronglyMeasurable h (volume.restrict (Ioo a b)) →
        (∀ t ∈ Ioo a b, ‖h t‖ ≤ R) → (∫ t in Ioo a b, G t (h t)) ∈ Q := by
  let K : Set Z := ⋃ t ∈ Icc a b, (G t) '' closedBall (0 : Z) R
  have hK_tb : TotallyBounded K := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hG_img_comp : IsCompact (G '' Icc a b) :=
      isCompact_Icc.image_of_continuousOn hG_cont
    let δ : ℝ := ε / (2 * (R + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨F, hF_sub, hF_fin, hF_balls⟩ :=
      hG_img_comp.elim_finite_subcover_image (fun T _ ↦ isOpen_ball (x := T) (ε := δ))
        fun T hT ↦ mem_biUnion hT (mem_ball_self hδ)
    have hT_cov : ∀ T : F, ∃ s : Set Z, s.Finite ∧
        T.1 '' closedBall (0 : Z) R ⊆ ⋃ z ∈ s, ball z (ε / 2) := by
      intro ⟨T, hT⟩
      obtain ⟨t, ht, rfl⟩ := hF_sub hT
      exact Metric.totallyBounded_iff.mp
        ((hG_comp t ht).totallyBounded_image_closedBall R) (ε / 2) (half_pos hε)
    choose s hs_fin hs_cov using hT_cov
    let _ : Finite F := hF_fin
    refine ⟨⋃ T : F, s T, finite_iUnion hs_fin, fun y hy ↦ ?_⟩
    simp only [K, mem_iUnion, exists_prop] at hy
    obtain ⟨t, ht_mem, w, hw_mem, rfl⟩ := hy
    obtain ⟨T, hTF, htT⟩ := mem_iUnion₂.mp (hF_balls (mem_image_of_mem G ht_mem))
    obtain ⟨z, hz_mem, hwz⟩ := mem_iUnion₂.mp (hs_cov ⟨T, hTF⟩ (mem_image_of_mem T hw_mem))
    refine mem_iUnion₂.mpr ⟨z, mem_iUnion.mpr ⟨⟨T, hTF⟩, hz_mem⟩, ?_⟩
    rw [Metric.mem_ball] at htT hwz ⊢
    rw [dist_eq_norm] at htT
    have hw_norm : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw_mem
    have h1 : dist (G t w) (T w) < ε / 2 := by
      rw [dist_eq_norm, ← sub_apply]
      calc ‖(G t - T) w‖ ≤ ‖G t - T‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ δ * R := mul_le_mul htT.le hw_norm (norm_nonneg _) hδ.le
        _ < δ * (R + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
        _ = ε / 2 := by dsimp only [δ]; field_simp
    exact (dist_triangle (G t w) (T w) z).trans_lt (by linarith)
  let Q₀ : Set Z := closure (convexHull ℝ K)
  have hQ₀_comp : IsCompact Q₀ :=
    hK_tb.convexHull.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨M_G, hM_G⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  refine ⟨(b - a) • Q₀, hQ₀_comp.smul (b - a), fun h hh_meas hh_bdd ↦ ?_⟩
  have hlen_pos : 0 < b - a := sub_pos.mpr hab
  have hvol_ne_zero : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr hlen_pos).ne'
  have hvol_ne_top : volume (Ioo a b) ≠ ∞ := measure_Ioo_lt_top.ne
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioo a b)) :=
    (hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hint_meas : AEStronglyMeasurable (fun t ↦ G t (h t)) (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.id ℝ (Z →L[ℝ] Z)).aestronglyMeasurable_comp₂ hG_meas hh_meas
  have hint : IntegrableOn (fun t ↦ G t (h t)) (Ioo a b) := by
    refine Integrable.mono' (integrableOn_const hvol_ne_top (C := max M_G 0 * R)) hint_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    calc ‖G t (h t)‖ ≤ ‖G t‖ * ‖h t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max M_G 0 * R := mul_le_mul ((hM_G t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
          (hh_bdd t ht) (norm_nonneg _) (le_max_right _ _)
  have hmem_Q₀ : ∀ᵐ t ∂volume.restrict (Ioo a b), G t (h t) ∈ Q₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    refine subset_closure (subset_convexHull ℝ K ?_)
    exact mem_biUnion (Ioo_subset_Icc_self ht)
      (mem_image_of_mem (G t) (mem_closedBall_zero_iff.mpr (hh_bdd t ht)))
  have havg : (⨍ t in Ioo a b, G t (h t)) ∈ Q₀ :=
    (convex_convexHull ℝ K).closure.set_average_mem isClosed_closure
      hvol_ne_zero hvol_ne_top hmem_Q₀ hint
  have hreal : volume.real (Ioo a b) = b - a := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hlen_pos.le]
  have heq : ∫ t in Ioo a b, G t (h t) = (b - a) • ⨍ t in Ioo a b, G t (h t) := by
    rw [setAverage_eq, hreal, smul_inv_smul₀ hlen_pos.ne']
  rw [heq]
  exact smul_mem_smul_set havg

end Helpers

/-! ### Compactness Inheritance and Volterra Convolution Compactness -/

namespace FractionalCosineFamily

section Volterra

variable {q : ℝ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {A : Z →ₗ.[ℝ] Z}

omit [CompleteSpace Z] in
private lemma integrableOn_cosOp_orbit_Ioo_vol (C : FractionalCosineFamily q A) (θ : ℝ) (z : Z) :
    IntegrableOn (fun ν ↦ C.cosOp ν z) (Ioo 0 θ) := by
  rcases le_or_gt θ 0 with hle | hlt
  · rw [Ioo_eq_empty_of_le hle]; exact integrableOn_empty
  · exact (C.continuousOn_cosOp_orbit_Icc θ z).integrableOn_Icc.mono_set Ioo_subset_Icc_self

omit [CompleteSpace Z] in
private lemma norm_setIntegral_sub_rpow_cosOp_le_vol (C : FractionalCosineFamily q A)
    {α a M u v t : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (huv : u ≤ v) (hvt : v ≤ t) (hta : t ≤ a)
    (hbdd : C.IsUniformlyBoundedOn a M) (z : Z) :
    ‖∫ ν in Ioo u v, ((t - ν) ^ (α - 1) / Real.Gamma α) • C.cosOp ν z‖ ≤
      (M * ‖z‖ / Real.Gamma α) * (((t - u) ^ α - (t - v) ^ α) / α) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hdom : IntegrableOn (fun ν : ℝ ↦ (M * ‖z‖ / Real.Gamma α) * (t - ν) ^ (α - 1))
      (Ioo u v) :=
    (integrableOn_sub_rpow_Ioo_of_le hα huv).const_mul _
  calc ‖∫ ν in Ioo u v, ((t - ν) ^ (α - 1) / Real.Gamma α) • C.cosOp ν z‖
      ≤ ∫ ν in Ioo u v, (M * ‖z‖ / Real.Gamma α) * (t - ν) ^ (α - 1) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ν hν
        have htν : 0 < t - ν := sub_pos.mpr (hν.2.trans_le hvt)
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos htν _), abs_of_pos hGα]
        have hcz : ‖C.cosOp ν z‖ ≤ M * ‖z‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right
              (hbdd.norm_cosOp_le ⟨(hu.trans_lt hν.1).le, (hν.2.le.trans hvt).trans hta⟩)
              (norm_nonneg z))
        calc (t - ν) ^ (α - 1) / Real.Gamma α * ‖C.cosOp ν z‖
            ≤ (t - ν) ^ (α - 1) / Real.Gamma α * (M * ‖z‖) :=
              mul_le_mul_of_nonneg_left hcz (div_nonneg (Real.rpow_nonneg htν.le _) hGα.le)
          _ = (M * ‖z‖ / Real.Gamma α) * (t - ν) ^ (α - 1) := by ring
    _ = (M * ‖z‖ / Real.Gamma α) * (((t - u) ^ α - (t - v) ^ α) / α) := by
        rw [integral_const_mul, integral_sub_rpow_Ioo_of_le hα huv]

/-- If $C_q$ is operator-norm continuous and compact-valued on $(0, a]$, then $S_q(\theta)$ is a
compact operator for every $\theta \in [0, a]$. -/
theorem isCompactOperator_sinOp (C : FractionalCosineFamily q A) {a : ℝ}
    (hcont : ContinuousOn C.cosOp (Ioc 0 a))
    (hcomp : ∀ θ ∈ Ioc 0 a, IsCompactOperator (C.cosOp θ))
    ⦃θ : ℝ⦄ (hθ : θ ∈ Icc 0 a) :
    IsCompactOperator (C.sinOp θ) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · rw [sinOp_zero]; exact isCompactOperator_zero
  · change IsCompactOperator (C.sinOp θ : Z →ₗ[ℝ] Z)
    rw [isCompactOperator_iff_totallyBounded_image_closedBall _ one_pos]
    obtain ⟨M, hM₁, hbdd⟩ := C.exists_isUniformlyBoundedOn a
    have hM_pos : 0 < M := zero_lt_one.trans_le hM₁
    refine totallyBounded_of_forall_approx fun η hη ↦ ?_
    let δ : ℝ := min (θ / 2) (η / M)
    have hδ_pos : 0 < δ := lt_min (half_pos hθ_pos) (div_pos hη hM_pos)
    have hδ_lt : δ < θ := (min_le_left _ _).trans_lt (half_lt_self hθ_pos)
    have hsub : Icc δ θ ⊆ Ioc 0 a := fun ν hν ↦ ⟨hδ_pos.trans_le hν.1, hν.2.trans hθ.2⟩
    obtain ⟨Q, hQ_comp, hQ_mem⟩ := exists_isCompact_setIntegral_Ioo_of_compactOperator
      hδ_lt zero_le_one (hcont.mono hsub) (fun ν hν ↦ hcomp ν (hsub hν))
    refine ⟨Q, hQ_comp.totallyBounded, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    refine ⟨∫ ν in Ioo δ θ, C.cosOp ν z,
      hQ_mem (fun _ ↦ z) aestronglyMeasurable_const (fun _ _ ↦ hz_norm), ?_⟩
    rw [dist_eq_norm, ContinuousLinearMap.coe_coe, sinOp_apply,
      setIntegral_Ioo_split hδ_pos.le hδ_lt.le (C.integrableOn_cosOp_orbit_Ioo_vol θ z),
      add_sub_cancel_right]
    have htail : ‖∫ ν in Ioo 0 δ, C.cosOp ν z‖ ≤ M * (δ - 0) :=
      norm_setIntegral_Ioo_le hδ_pos.le fun ν hν ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_left hz_norm (norm_nonneg _)).trans
            (by simpa using hbdd.norm_cosOp_le ⟨hν.1.le, (hν.2.trans hδ_lt).le.trans hθ.2⟩))
    calc ‖∫ ν in Ioo 0 δ, C.cosOp ν z‖ ≤ M * δ := by simpa using htail
      _ ≤ M * (η / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = η := mul_div_cancel₀ η hM_pos.ne'

/-- If $C_q$ is operator-norm continuous and compact-valued on $(0, a]$, then $P_q(\theta)$ is a
compact operator for every $\theta \in [0, a]$. -/
theorem isCompactOperator_rlOp (C : FractionalCosineFamily q A) {a : ℝ}
    (hcont : ContinuousOn C.cosOp (Ioc 0 a))
    (hcomp : ∀ θ ∈ Ioc 0 a, IsCompactOperator (C.cosOp θ))
    ⦃θ : ℝ⦄ (hθ : θ ∈ Icc 0 a) :
    IsCompactOperator (C.rlOp θ) := by
  by_cases hq : 1 < q
  · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · rw [rlOp_zero]; exact isCompactOperator_zero
    · change IsCompactOperator (C.rlOp θ : Z →ₗ[ℝ] Z)
      rw [isCompactOperator_iff_totallyBounded_image_closedBall _ one_pos]
      obtain ⟨M, hM₁, hbdd⟩ := C.exists_isUniformlyBoundedOn a
      have hM_pos : 0 < M := zero_lt_one.trans_le hM₁
      let α : ℝ := q - 1
      have hα_pos : 0 < α := sub_pos.mpr hq
      have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
      refine totallyBounded_of_forall_approx fun η hη ↦ ?_
      have htend : Tendsto
          (fun δ : ℝ ↦ (M / Real.Gamma α) *
            (((θ ^ α - (θ - δ) ^ α) / α) + (δ ^ α / α))) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ ↦ (M / Real.Gamma α) *
            ((θ ^ α - |θ - δ| ^ α) / α + |δ| ^ α / α)) :=
          continuous_const.mul
            (((continuous_const.sub ((continuous_const.sub continuous_id).abs.rpow_const
              fun _ ↦ Or.inr hα_pos.le)).div_const _).add
              ((continuous_abs.rpow_const fun _ ↦ Or.inr hα_pos.le).div_const _))
        have h0 : (M / Real.Gamma α) *
            ((θ ^ α - |θ - (0 : ℝ)| ^ α) / α + |(0 : ℝ)| ^ α / α) = 0 := by
          simp [abs_of_pos hθ_pos, Real.zero_rpow hα_pos.ne']
        refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by rw [h0])
        filter_upwards [Ioo_mem_nhdsGT hθ_pos] with δ hδ
        rw [abs_of_pos (sub_pos.mpr hδ.2), abs_of_pos hδ.1]
      obtain ⟨δ, hδ_lt_η, hδ_pos, hδ_third⟩ :=
        ((htend.eventually (gt_mem_nhds hη)).and
          (Ioo_mem_nhdsGT (by positivity : 0 < θ / 3))).exists
      have hδ_lt_sub : δ < θ - δ := by linarith
      let G : ℝ → Z →L[ℝ] Z := fun ν ↦ ((θ - ν) ^ (α - 1) / Real.Gamma α) • C.cosOp ν
      have hsub : Icc δ (θ - δ) ⊆ Ioc 0 a :=
        fun ν hν ↦ ⟨hδ_pos.trans_le hν.1, (hν.2.trans (by linarith)).trans hθ.2⟩
      have hG_cont : ContinuousOn G (Icc δ (θ - δ)) := by
        refine ((((continuousOn_const (s := Icc δ (θ - δ))).sub continuousOn_id).rpow_const
          fun ν hν ↦ Or.inl (sub_pos.mpr (hν.2.trans_lt (by linarith))).ne').div_const _).smul
          (hcont.mono hsub)
      have hG_comp : ∀ ν ∈ Icc δ (θ - δ), IsCompactOperator (G ν) :=
        fun ν hν ↦ (hcomp ν (hsub hν)).smul _
      obtain ⟨Q, hQ_comp, hQ_mem⟩ := exists_isCompact_setIntegral_Ioo_of_compactOperator
        hδ_lt_sub zero_le_one hG_cont hG_comp
      refine ⟨Q, hQ_comp.totallyBounded, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      refine ⟨∫ ν in Ioo δ (θ - δ), G ν z,
        hQ_mem (fun _ ↦ z) aestronglyMeasurable_const (fun _ _ ↦ hz_norm), ?_⟩
      rw [dist_eq_norm, ContinuousLinearMap.coe_coe, C.rlOp_apply_of_gt_one hq,
        riemannLiouvilleIntegral_def]
      have hint_all : IntegrableOn (fun ν ↦ G ν z) (Ioo 0 θ) :=
        (C.continuousOn_cosOp_orbit_Icc θ z).riemannLiouvilleIntegrable hα_pos
      have hsplit₁ := setIntegral_Ioo_split hδ_pos.le (by linarith : δ ≤ θ) hint_all
      have hsplit₂ := setIntegral_Ioo_split hδ_lt_sub.le (by linarith : θ - δ ≤ θ)
        (hint_all.mono_set (Ioo_subset_Ioo_left hδ_pos.le))
      change ‖(∫ ν in Ioo 0 θ, G ν z) - ∫ ν in Ioo δ (θ - δ), G ν z‖ ≤ η
      rw [hsplit₁, hsplit₂, show (∫ ν in Ioo 0 δ, G ν z) +
          ((∫ ν in Ioo δ (θ - δ), G ν z) + ∫ ν in Ioo (θ - δ) θ, G ν z) -
          ∫ ν in Ioo δ (θ - δ), G ν z =
          (∫ ν in Ioo 0 δ, G ν z) + ∫ ν in Ioo (θ - δ) θ, G ν z by abel]
      have htail_bound : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ θ →
          ‖∫ ν in Ioo u v, G ν z‖ ≤
            (M / Real.Gamma α) * (((θ - u) ^ α - (θ - v) ^ α) / α) := by
        intro u v hu huv hvθ
        have h1 := C.norm_setIntegral_sub_rpow_cosOp_le_vol hα_pos hu huv hvθ hθ.2 hbdd z
        refine h1.trans ?_
        have hnn : 0 ≤ ((θ - u) ^ α - (θ - v) ^ α) / α :=
          div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hvθ)
            (sub_le_sub_left huv θ) hα_pos.le)) hα_pos.le
        refine mul_le_mul_of_nonneg_right ?_ hnn
        gcongr
        exact mul_le_of_le_one_right hM_pos.le hz_norm
      have ht₁ := htail_bound (u := 0) (v := δ) le_rfl hδ_pos.le (by linarith)
      have ht₂ := htail_bound (u := θ - δ) (v := θ) (by linarith) (by linarith) le_rfl
      rw [sub_zero] at ht₁
      rw [sub_sub_cancel, sub_self, Real.zero_rpow hα_pos.ne', sub_zero] at ht₂
      calc ‖(∫ ν in Ioo 0 δ, G ν z) + ∫ ν in Ioo (θ - δ) θ, G ν z‖
          ≤ (M / Real.Gamma α) * ((θ ^ α - (θ - δ) ^ α) / α) +
              (M / Real.Gamma α) * (δ ^ α / α) :=
            (norm_add_le _ _).trans (add_le_add ht₁ ht₂)
        _ = (M / Real.Gamma α) * (((θ ^ α - (θ - δ) ^ α) / α) + (δ ^ α / α)) := by ring
        _ ≤ η := hδ_lt_η.le
  · rw [C.rlOp_of_le_one (not_lt.mp hq)]; exact isCompactOperator_zero

/-- The Volterra convolution $(V_q h)(\theta) = \int_{(0, \theta)} P_q(\theta - \nu) h(\nu)\,
\mathrm{d}\nu$ associated with $P_q$. -/
def volterraConv (C : FractionalCosineFamily q A) (θ : ℝ) (h : ℝ → Z) : Z :=
  ∫ ν in Ioo 0 θ, C.rlOp (θ - ν) (h ν)

/-- Definitional unfolding of `volterraConv`. -/
lemma volterraConv_def (C : FractionalCosineFamily q A) (θ : ℝ) (h : ℝ → Z) :
    C.volterraConv θ h = ∫ ν in Ioo 0 θ, C.rlOp (θ - ν) (h ν) := rfl

/-- For $\theta \le 0$, $(V_q h)(\theta) = 0$. -/
theorem volterraConv_of_nonpos (C : FractionalCosineFamily q A) {θ : ℝ} (hθ : θ ≤ 0) (h : ℝ → Z) :
    C.volterraConv θ h = 0 := by
  rw [volterraConv_def, Ioo_eq_empty_of_le hθ, setIntegral_empty]

@[simp, grind =]
theorem volterraConv_zero (C : FractionalCosineFamily q A) (h : ℝ → Z) :
    C.volterraConv 0 h = 0 :=
  C.volterraConv_of_nonpos le_rfl h

/-- For $1 < q \le 2$ and an a.e. strongly measurable bounded function $h$ on $[0, a]$, the
convolution integrand $\nu \mapsto P_q(t - \nu) h(\nu)$ is Bochner integrable on $(0, s)$ whenever
$0 \le s \le t \le a$. -/
theorem integrableOn_rlOp_volterra (C : FractionalCosineFamily q A) (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    {a s t M_h : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hta : t ≤ a) {h : ℝ → Z}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 a)))
    (hh_bdd : ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h) :
    IntegrableOn (fun ν ↦ C.rlOp (t - ν) (h ν)) (Ioo 0 s) := by
  obtain ⟨M, hM₁, hbdd⟩ := C.exists_isUniformlyBoundedOn a
  have hsub : Ioo 0 s ⊆ Icc 0 a := fun ν hν ↦ ⟨hν.1.le, (hν.2.le.trans hst).trans hta⟩
  have hL_cont : ContinuousOn (fun ν ↦ C.rlOp (t - ν)) (Ioo 0 s) :=
    (C.continuousOn_rlOp hq₁ hq₂ a).comp (continuousOn_const.sub continuousOn_id)
      fun ν hν ↦ ⟨(sub_pos.mpr (hν.2.trans_le hst)).le, (sub_lt_self t hν.1).le.trans hta⟩
  have hmeas : AEStronglyMeasurable (fun ν ↦ C.rlOp (t - ν) (h ν))
      (volume.restrict (Ioo 0 s)) :=
    (ContinuousLinearMap.id ℝ (Z →L[ℝ] Z)).aestronglyMeasurable_comp₂
      (hL_cont.aestronglyMeasurable measurableSet_Ioo) (hh_meas.mono_set hsub)
  have ha_nn : 0 ≤ a := hs.trans (hst.trans hta)
  have hM_h_nn : 0 ≤ M_h := (norm_nonneg (h 0)).trans (hh_bdd 0 ⟨le_rfl, ha_nn⟩)
  refine Integrable.mono'
    (integrableOn_const measure_Ioo_lt_top.ne (C := M * a ^ (q - 1) / Real.Gamma q * M_h))
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ν hν
  have htν : t - ν ∈ Icc 0 a :=
    ⟨(sub_pos.mpr (hν.2.trans_le hst)).le, (sub_lt_self t hν.1).le.trans hta⟩
  calc ‖C.rlOp (t - ν) (h ν)‖
      ≤ M * a ^ (q - 1) / Real.Gamma q * ‖h ν‖ := C.norm_rlOp_apply_le hq₁ hbdd htν (h ν)
    _ ≤ M * a ^ (q - 1) / Real.Gamma q * M_h :=
        mul_le_mul_of_nonneg_left (hh_bdd ν (hsub hν))
          (div_nonneg (mul_nonneg (zero_le_one.trans hM₁) (Real.rpow_nonneg ha_nn _))
            (Real.Gamma_pos_of_pos (zero_lt_one.trans hq₁)).le)

/-- Sharp fractional Volterra norm bound
$\|(V_q h)(\theta)\| \le \frac{M M_h \theta^q}{\Gamma(q + 1)}$ for $q > 1$ and
$\theta \in [0, a]$. -/
theorem norm_volterraConv_le_div_gamma_add_one (C : FractionalCosineFamily q A) (hq : 1 < q)
    {a M M_h θ : ℝ} (hbdd : C.IsUniformlyBoundedOn a M) {h : ℝ → Z}
    (hh_bdd : ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h) (hθ : θ ∈ Icc 0 a) :
    ‖C.volterraConv θ h‖ ≤ M * M_h * θ ^ q / Real.Gamma (q + 1) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hM : 0 ≤ M := hbdd.nonneg (hθ.1.trans hθ.2)
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq_pos
  have hdom : IntegrableOn (fun ν : ℝ ↦ (M * M_h / Real.Gamma q) * (θ - ν) ^ (q - 1))
      (Ioo 0 θ) :=
    (integrableOn_sub_rpow_Ioo_of_le hq_pos hθ.1).const_mul _
  rw [volterraConv_def]
  calc ‖∫ ν in Ioo 0 θ, C.rlOp (θ - ν) (h ν)‖
      ≤ ∫ ν in Ioo 0 θ, (M * M_h / Real.Gamma q) * (θ - ν) ^ (q - 1) := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ν hν
        have hθν : θ - ν ∈ Icc 0 a := ⟨(sub_pos.mpr hν.2).le, (sub_lt_self θ hν.1).le.trans hθ.2⟩
        calc ‖C.rlOp (θ - ν) (h ν)‖
            ≤ M * (θ - ν) ^ (q - 1) / Real.Gamma q * ‖h ν‖ :=
              C.norm_rlOp_apply_theta_le hq hbdd hθν (h ν)
          _ ≤ M * (θ - ν) ^ (q - 1) / Real.Gamma q * M_h :=
              mul_le_mul_of_nonneg_left (hh_bdd ν ⟨hν.1.le, hν.2.le.trans hθ.2⟩)
                (div_nonneg (mul_nonneg hM (Real.rpow_nonneg hθν.1 _)) hGq.le)
          _ = (M * M_h / Real.Gamma q) * (θ - ν) ^ (q - 1) := by ring
    _ = M * M_h * θ ^ q / Real.Gamma (q + 1) := by
        rw [integral_const_mul, integral_sub_rpow_Ioo_of_le hq_pos hθ.1,
          sub_zero, sub_self, Real.zero_rpow hq_pos.ne', sub_zero, Real.Gamma_add_one hq_pos.ne']
        field_simp [hq_pos.ne', hGq.ne']

/-- Pointwise norm bound $\|(V_q h)(\theta)\| \le \frac{M a^{q - 1}}{\Gamma(q)} M_h \theta$
for $q > 1$ and $\theta \in [0, a]$. -/
theorem norm_volterraConv_theta_le (C : FractionalCosineFamily q A) (hq : 1 < q)
    {a M M_h θ : ℝ} (hbdd : C.IsUniformlyBoundedOn a M) {h : ℝ → Z}
    (hh_bdd : ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h) (hθ : θ ∈ Icc 0 a) :
    ‖C.volterraConv θ h‖ ≤ M * a ^ (q - 1) / Real.Gamma q * M_h * θ := by
  have ha_nn : 0 ≤ a := hθ.1.trans hθ.2
  have hM : 0 ≤ M := hbdd.nonneg ha_nn
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos (zero_lt_one.trans hq)
  rw [volterraConv_def]
  have hb := norm_setIntegral_Ioo_le hθ.1 (C := M * a ^ (q - 1) / Real.Gamma q * M_h)
    fun ν hν ↦ by
      have hθν : θ - ν ∈ Icc 0 a := ⟨(sub_pos.mpr hν.2).le, (sub_lt_self θ hν.1).le.trans hθ.2⟩
      exact (C.norm_rlOp_apply_le hq hbdd hθν (h ν)).trans
        (mul_le_mul_of_nonneg_left (hh_bdd ν ⟨hν.1.le, hν.2.le.trans hθ.2⟩)
          (div_nonneg (mul_nonneg hM (Real.rpow_nonneg ha_nn _)) hGq.le))
  simpa [sub_zero] using hb

/-- Uniform norm bound $\|(V_q h)(\theta)\| \le \frac{M M_h a^q}{\Gamma(q)}$ on $[0, a]$ for
$q > 1$. -/
theorem norm_volterraConv_le (C : FractionalCosineFamily q A) (hq : 1 < q)
    {a M M_h θ : ℝ} (hbdd : C.IsUniformlyBoundedOn a M) {h : ℝ → Z}
    (hh_bdd : ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h) (hθ : θ ∈ Icc 0 a) :
    ‖C.volterraConv θ h‖ ≤ M * M_h * a ^ q / Real.Gamma q := by
  have ha_nn : 0 ≤ a := hθ.1.trans hθ.2
  have hM : 0 ≤ M := hbdd.nonneg ha_nn
  have hM_h : 0 ≤ M_h := (norm_nonneg (h 0)).trans (hh_bdd 0 ⟨le_rfl, ha_nn⟩)
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos (zero_lt_one.trans hq)
  calc ‖C.volterraConv θ h‖
      ≤ M * a ^ (q - 1) / Real.Gamma q * M_h * θ :=
        C.norm_volterraConv_theta_le hq hbdd hh_bdd hθ
    _ ≤ M * a ^ (q - 1) / Real.Gamma q * M_h * a :=
        mul_le_mul_of_nonneg_left hθ.2
          (mul_nonneg (div_nonneg (mul_nonneg hM (Real.rpow_nonneg ha_nn _)) hGq.le) hM_h)
    _ = M * M_h * (a ^ (q - 1) * a) / Real.Gamma q := by ring
    _ = M * M_h * a ^ q / Real.Gamma q := by
        rcases eq_or_lt_of_le ha_nn with rfl | ha_pos
        · simp [Real.zero_rpow (zero_lt_one.trans hq).ne']
        · rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]

/-- Uniform $(q - 1)$-Hölder equicontinuity bound for the Volterra convolution on $[0, a]$:
for $1 < q \le 2$ and $\|h(\nu)\| \le M_h$ on $[0, a]$,
$\|(V_q h)(\theta_2) - (V_q h)(\theta_1)\| \le
\frac{2 M M_h a}{\Gamma(q)} |\theta_2 - \theta_1|^{q - 1}$. -/
theorem norm_volterraConv_sub_le (C : FractionalCosineFamily q A) (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    {a M M_h θ₁ θ₂ : ℝ} (hbdd : C.IsUniformlyBoundedOn a M) {h : ℝ → Z}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 a)))
    (hh_bdd : ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h)
    (hθ₁ : θ₁ ∈ Icc 0 a) (hθ₂ : θ₂ ∈ Icc 0 a) :
    ‖C.volterraConv θ₂ h - C.volterraConv θ₁ h‖ ≤
      2 * M * M_h * a / Real.Gamma q * |θ₂ - θ₁| ^ (q - 1) := by
  have ha_nn : 0 ≤ a := hθ₁.1.trans hθ₁.2
  have hM : 0 ≤ M := hbdd.nonneg ha_nn
  have hM_h : 0 ≤ M_h := (norm_nonneg (h 0)).trans (hh_bdd 0 ⟨le_rfl, ha_nn⟩)
  have hGq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos (zero_lt_one.trans hq₁)
  refine norm_sub_le_of_ordered (g := fun θ ↦ C.volterraConv θ h)
    (ρ := fun d ↦ 2 * M * M_h * a / Real.Gamma q * d ^ (q - 1))
    (fun s t hs ht hst ↦ ?_) hθ₁ hθ₂
  rw [volterraConv_def, volterraConv_def,
    setIntegral_Ioo_split hs.1 hst
      (C.integrableOn_rlOp_volterra hq₁ hq₂ ht.1 le_rfl ht.2 hh_meas hh_bdd),
    add_sub_right_comm,
    ← integral_sub (C.integrableOn_rlOp_volterra hq₁ hq₂ hs.1 hst ht.2 hh_meas hh_bdd)
      (C.integrableOn_rlOp_volterra hq₁ hq₂ hs.1 le_rfl hs.2 hh_meas hh_bdd)]
  let K : ℝ := M * M_h / Real.Gamma q * (t - s) ^ (q - 1)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (div_nonneg (mul_nonneg hM hM_h) hGq.le)
      (Real.rpow_nonneg (sub_nonneg.mpr hst) _)
  have hb₁ : ‖∫ ν in Ioo 0 s, (C.rlOp (t - ν) (h ν) - C.rlOp (s - ν) (h ν))‖ ≤
      (2 * K) * (s - 0) := by
    refine norm_setIntegral_Ioo_le hs.1 fun ν hν ↦ ?_
    have hsν : s - ν ∈ Icc 0 a := ⟨(sub_pos.mpr hν.2).le, (sub_lt_self s hν.1).le.trans hs.2⟩
    have htν : t - ν ∈ Icc 0 a :=
      ⟨(sub_pos.mpr (hν.2.trans_le hst)).le, (sub_lt_self t hν.1).le.trans ht.2⟩
    calc ‖C.rlOp (t - ν) (h ν) - C.rlOp (s - ν) (h ν)‖
        ≤ 2 * M / Real.Gamma q * |(t - ν) - (s - ν)| ^ (q - 1) * ‖h ν‖ :=
          C.norm_rlOp_sub_apply_le hq₁ hq₂ hbdd hsν htν (h ν)
      _ ≤ 2 * M / Real.Gamma q * (t - s) ^ (q - 1) * M_h := by
          rw [show (t - ν) - (s - ν) = t - s by ring, abs_of_nonneg (sub_nonneg.mpr hst)]
          exact mul_le_mul_of_nonneg_left (hh_bdd ν ⟨hν.1.le, hν.2.le.trans hs.2⟩)
            (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hM) hGq.le)
              (Real.rpow_nonneg (sub_nonneg.mpr hst) _))
      _ = 2 * K := by dsimp only [K]; ring
  have hb₂ : ‖∫ ν in Ioo s t, C.rlOp (t - ν) (h ν)‖ ≤ K * (t - s) := by
    refine norm_setIntegral_Ioo_le hst fun ν hν ↦ ?_
    have htν : t - ν ∈ Icc 0 a :=
      ⟨(sub_pos.mpr hν.2).le, (sub_lt_self t (hs.1.trans_lt hν.1)).le.trans ht.2⟩
    have hrpow : (t - ν) ^ (q - 1) ≤ (t - s) ^ (q - 1) :=
      Real.rpow_le_rpow (sub_pos.mpr hν.2).le (sub_le_sub_left hν.1.le t) (sub_pos.mpr hq₁).le
    calc ‖C.rlOp (t - ν) (h ν)‖
        ≤ M * (t - ν) ^ (q - 1) / Real.Gamma q * ‖h ν‖ :=
          C.norm_rlOp_apply_theta_le hq₁ hbdd htν (h ν)
      _ ≤ M * (t - s) ^ (q - 1) / Real.Gamma q * M_h := by
          refine mul_le_mul ?_ (hh_bdd ν ⟨(hs.1.trans_lt hν.1).le, hν.2.le.trans ht.2⟩)
            (norm_nonneg _)
            (div_nonneg (mul_nonneg hM (Real.rpow_nonneg (sub_nonneg.mpr hst) _)) hGq.le)
          gcongr
      _ = K := by dsimp only [K]; ring
  calc ‖(∫ ν in Ioo 0 s, (C.rlOp (t - ν) (h ν) - C.rlOp (s - ν) (h ν))) +
          ∫ ν in Ioo s t, C.rlOp (t - ν) (h ν)‖
      ≤ (2 * K) * (s - 0) + K * (t - s) := (norm_add_le _ _).trans (add_le_add hb₁ hb₂)
    _ = K * (s + t) := by ring
    _ ≤ K * (2 * a) := mul_le_mul_of_nonneg_left (by linarith [hs.2, ht.2]) hK_nn
    _ = 2 * M * M_h * a / Real.Gamma q * (t - s) ^ (q - 1) := by dsimp only [K]; ring

/-- For $1 < q \le 2$ and an a.e. strongly measurable bounded function $h$ on $[0, a]$, the
Volterra convolution $\theta \mapsto (V_q h)(\theta)$ is continuous on $[0, a]$. -/
theorem continuousOn_volterraConv (C : FractionalCosineFamily q A) (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    {a : ℝ} {h : ℝ → Z} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 a)))
    (hh_bdd : ∃ M_h, ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h) :
    ContinuousOn (fun θ ↦ C.volterraConv θ h) (Icc 0 a) := by
  obtain ⟨M_h, hM_h⟩ := hh_bdd
  obtain ⟨M, _, hbdd⟩ := C.exists_isUniformlyBoundedOn a
  exact continuousOn_of_holder (sub_pos.mpr hq₁) fun _ _ h₁ h₂ ↦
    C.norm_volterraConv_sub_le hq₁ hq₂ hbdd hh_meas hM_h h₁ h₂

/-- Bundled Volterra convolution map $V_q : (\mathbb{R} \to Z) \to C([0, a], Z)$, evaluating to
$\theta \mapsto (V_q h)(\theta)$ whenever `volterraConv · h` is continuous on `[0, a]` (in
particular for all measurable bounded $h$ when $1 < q \le 2$) and returning `0` otherwise. -/
def volterraMap (C : FractionalCosineFamily q A) (a : ℝ) (h : ℝ → Z) : C(Icc 0 a, Z) := by
  classical
  exact if hcont : ContinuousOn (fun θ ↦ C.volterraConv θ h) (Icc 0 a) then
    ⟨fun θ ↦ C.volterraConv θ.1 h, hcont.comp_continuous continuous_subtype_val Subtype.prop⟩
  else 0

/-- Evaluation of `volterraMap` when `volterraConv · h` is continuous on `[0, a]`. -/
theorem volterraMap_apply_of_continuousOn (C : FractionalCosineFamily q A) {a : ℝ} {h : ℝ → Z}
    (hcont : ContinuousOn (fun θ ↦ C.volterraConv θ h) (Icc 0 a)) (θ : Icc 0 a) :
    C.volterraMap a h θ = C.volterraConv θ.1 h := by
  simp [volterraMap, hcont]

/-- Fallback vanishing of `volterraMap` when `volterraConv · h` is not continuous on `[0, a]`. -/
theorem volterraMap_of_not_continuousOn (C : FractionalCosineFamily q A) {a : ℝ} {h : ℝ → Z}
    (hcont : ¬ ContinuousOn (fun θ ↦ C.volterraConv θ h) (Icc 0 a)) :
    C.volterraMap a h = 0 := by
  simp [volterraMap, hcont]

/-- Evaluation of `volterraMap` for $1 < q \le 2$ and measurable bounded $h$ on $[0, a]$. -/
theorem volterraMap_apply (C : FractionalCosineFamily q A) (hq₁ : 1 < q) (hq₂ : q ≤ 2)
    {a : ℝ} {h : ℝ → Z} (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc 0 a)))
    (hh_bdd : ∃ M_h, ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h) (θ : Icc 0 a) :
    C.volterraMap a h θ = C.volterraConv θ.1 h :=
  C.volterraMap_apply_of_continuousOn (C.continuousOn_volterraConv hq₁ hq₂ hh_meas hh_bdd) θ

/-- Pointwise relative compactness of the Volterra convolution in $Z$: for $1 < q \le 2$ and
compact-valued $P_q$ on $(0, a]$, the evaluation image $\{(V_q h)(\theta) \mid h \in S\}$ of all
$M_h$-bounded measurable functions on $[0, a]$ has compact closure in $Z$ for every
$\theta \in [0, a]$. -/
theorem isCompact_closure_volterraConv (C : FractionalCosineFamily q A)
    (hq₁ : 1 < q) (hq₂ : q ≤ 2) {a M_h : ℝ}
    (hcomp : ∀ θ ∈ Ioc 0 a, IsCompactOperator (C.rlOp θ))
    ⦃θ : ℝ⦄ (hθ : θ ∈ Icc 0 a) :
    IsCompact (closure ((fun h ↦ C.volterraConv θ h) ''
      {h : ℝ → Z | AEStronglyMeasurable h (volume.restrict (Icc 0 a)) ∧
        ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h})) := by
  let S : Set (ℝ → Z) := {h : ℝ → Z | AEStronglyMeasurable h (volume.restrict (Icc 0 a)) ∧
    ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h}
  rcases lt_or_ge M_h 0 with hneg | hM_h
  · have hS_empty : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun h hh ↦ ?_
      linarith [norm_nonneg (h 0), hh.2 0 ⟨le_rfl, hθ.1.trans hθ.2⟩]
    change IsCompact (closure ((fun h ↦ C.volterraConv θ h) '' S))
    rw [hS_empty, image_empty, closure_empty]
    exact isCompact_empty
  · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · refine isCompact_singleton (x := (0 : Z)).of_isClosed_subset isClosed_closure
        (closure_minimal ?_ isClosed_singleton)
      rintro _ ⟨h, -, rfl⟩
      simp
    · let G : ℝ → Z →L[ℝ] Z := fun ν ↦ C.rlOp (θ - ν)
      have hG_cont : ContinuousOn G (Icc 0 θ) :=
        (C.continuousOn_rlOp hq₁ hq₂ a).comp (continuousOn_const.sub continuousOn_id)
          fun ν hν ↦ ⟨sub_nonneg.mpr hν.2, (sub_le_self θ hν.1).trans hθ.2⟩
      have hG_comp : ∀ ν ∈ Icc 0 θ, IsCompactOperator (G ν) := by
        intro ν hν
        rcases eq_or_lt_of_le hν.2 with rfl | hlt
        · dsimp only [G]; rw [sub_self, rlOp_zero]; exact isCompactOperator_zero
        · exact hcomp (θ - ν) ⟨sub_pos.mpr hlt, (sub_le_self θ hν.1).trans hθ.2⟩
      obtain ⟨Q, hQ_comp, hQ_mem⟩ := exists_isCompact_setIntegral_Ioo_of_compactOperator
        hθ_pos hM_h hG_cont hG_comp
      refine hQ_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hQ_comp.isClosed)
      rintro _ ⟨h, hh, rfl⟩
      have hsub : Ioo 0 θ ⊆ Icc 0 a := fun ν hν ↦ ⟨hν.1.le, hν.2.le.trans hθ.2⟩
      exact hQ_mem h (hh.1.mono_set hsub) (fun ν hν ↦ hh.2 ν (hsub hν))

/-- Arzelà–Ascoli relative compactness of the Volterra convolution in $C([0, a], Z)$: for
$1 < q \le 2$ and compact-valued $P_q$ on $(0, a]$, the image of all $M_h$-bounded measurable
functions on $[0, a]$ under `volterraMap` has compact closure in $C([0, a], Z)$. -/
theorem isCompact_closure_volterraMap (C : FractionalCosineFamily q A)
    (hq₁ : 1 < q) (hq₂ : q ≤ 2) {a M_h : ℝ}
    (hcomp : ∀ θ ∈ Ioc 0 a, IsCompactOperator (C.rlOp θ)) :
    IsCompact (closure ((C.volterraMap a) ''
      {h : ℝ → Z | AEStronglyMeasurable h (volume.restrict (Icc 0 a)) ∧
        ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h})) := by
  let S : Set (ℝ → Z) := {h : ℝ → Z | AEStronglyMeasurable h (volume.restrict (Icc 0 a)) ∧
    ∀ ν ∈ Icc 0 a, ‖h ν‖ ≤ M_h}
  change IsCompact (closure ((C.volterraMap a) '' S))
  rw [image_eq_range]
  obtain ⟨M, _, hbdd⟩ := C.exists_isUniformlyBoundedOn a
  have hα : 0 < q - 1 := sub_pos.mpr hq₁
  let K_mod : ℝ := 2 * M * max M_h 0 * max a 0 / Real.Gamma q
  have hequi : Equicontinuous (fun h : S ↦ ⇑(C.volterraMap a h.1)) := by
    refine Metric.equicontinuous_of_continuity_modulus
      (fun d ↦ K_mod * |d| ^ (q - 1)) ?_ _ fun t₁ t₂ h ↦ ?_
    · have hc : Continuous (fun d : ℝ ↦ K_mod * |d| ^ (q - 1)) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le)
      simpa [Real.zero_rpow hα.ne'] using hc.tendsto 0
    · rw [C.volterraMap_apply hq₁ hq₂ h.2.1 ⟨M_h, h.2.2⟩ t₁,
        C.volterraMap_apply hq₁ hq₂ h.2.1 ⟨M_h, h.2.2⟩ t₂,
        dist_eq_norm, Subtype.dist_eq, Real.dist_eq, abs_abs, norm_sub_rev]
      have ha_nn : 0 ≤ a := t₁.2.1.trans t₁.2.2
      have hM_h_nn : 0 ≤ M_h := (norm_nonneg (h.1 0)).trans (h.2.2 0 ⟨le_rfl, ha_nn⟩)
      simpa [K_mod, max_eq_left ha_nn, max_eq_left hM_h_nn, abs_sub_comm (t₁ : ℝ) t₂] using
        C.norm_volterraConv_sub_le hq₁ hq₂ hbdd h.2.1 h.2.2 t₁.2 t₂.2
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun θ ↦ ?_
  refine ⟨closure ((fun h ↦ C.volterraConv θ.1 h) '' S),
    C.isCompact_closure_volterraConv hq₁ hq₂ hcomp θ.2, fun h ↦ ?_⟩
  rw [C.volterraMap_apply hq₁ hq₂ h.2.1 ⟨M_h, h.2.2⟩ θ]
  exact subset_closure (mem_image_of_mem _ h.2)

end Volterra

end FractionalCosineFamily

end FractionalEvolution
