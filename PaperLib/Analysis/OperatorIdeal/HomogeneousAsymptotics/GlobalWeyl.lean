/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.CubeWeyl
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Global Birman–Solomyak Weyl Asymptotics for Homogeneous Multipliers

Establishes Steps 3–4 and the complete global theorem of Birman–Solomyak weak-Schatten Weyl
asymptotics on
$L^2(\mathbb{R}^d)$ for arbitrary dimension $d \ge 1$, decay order $\tau > 0$, and critical
weak Schatten exponent $p = d / \tau$:

1. **General polar-coordinate sphere normalization (Step 4)**:
   `MeasureTheory.volume_real_homog_gt_one_eq_toSphere` evaluates
   $\mathrm{vol}\{\xi \in \mathbb{R}^d : f(\xi) > 1\} =
   d^{-1} \int_{\mathbb{S}^{d-1}} f(\omega)^{d/\tau}\,d\sigma(\omega)$
   for arbitrary $d \ge 1$ and continuous nonnegative $(-\tau)$-homogeneous $f$.
2. **Global Weyl asymptotics for smooth cut-off homogeneous multipliers**:
   `MeasureTheory.Lp.weylAsymptotics_cutoffHomog` handles arbitrary continuous compactly
   supported matrix-valued border coefficients $A \in C_c(\mathbb{R}^d; \mathcal{L}(H_1, M_1))$
   and $B \in C_c(\mathbb{R}^d; \mathcal{L}(M_2, H_2))$ via dyadic cube subdivision,
   uniform-continuity operator approximation in $\mathcal{S}_{p, \infty}$, and Riemann-sum
   convergence.
3. **Full Birman–Solomyak theorem (`\label{thm:oi-ha-prop-homo}`)**:
   `MeasureTheory.Lp.weylAsymptotics_operatorHomog` extends the asymptotics to any bounded
   symbol $X \in L^\infty(\mathbb{R}^d; \mathcal{L}(M_1, M_2))$ satisfying
   $\|\xi\|^\tau \|X(\xi) - X_\infty(\xi)\| \to 0$ as $\|\xi\| \to \infty$, proving both
   the superlevel-volume and spherical-integral formulas for
   $\Lambda_p(T)^p = \lambda_p(T)^p$.

## Main declarations

- `MeasureTheory.volume_real_homog_gt_one_eq_toSphere`
- `MeasureTheory.Lp.compactSupportToBCF`, `MeasureTheory.Lp.compactSupportToBCF_apply`
- `MeasureTheory.Lp.weylAsymptotics_cutoffHomog`
- `MeasureTheory.Lp.weylAsymptotics_operatorHomog`
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Module Set Topology
open scoped BigOperators BoundedContinuousFunction ComplexConjugate ComplexInnerProductSpace
  ContDiff ENNReal FourierTransform InnerProduct InnerProductSpace lp NNReal Pointwise
  RealInnerProductSpace

namespace MeasureTheory

section PolarSphereNormalization

/-- **Polar-coordinate evaluation (Step 4):** for arbitrary dimension $d \ge 1$ (`[NeZero d]`),
$\tau > 0$, and continuous nonnegative $(-\tau)$-homogeneous $f : \mathbb{R}^d \setminus \{0\}
\to [0, \infty)$,
$$\mathrm{vol}\{\xi \in \mathbb{R}^d : f(\xi) > 1\}
  = \frac{1}{d} \int_{\mathbb{S}^{d-1}} f(\omega)^{d / \tau} \, d\sigma(\omega).$$ -/
theorem volume_real_homog_gt_one_eq_toSphere {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hf_nn : ∀ ξ ≠ 0, 0 ≤ f ξ) (hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hf_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, f (t • ξ) = t ^ (-τ) * f ξ) :
    volume.real {ξ : EuclideanSpace ℝ (Fin d) | 1 < f ξ} =
      (d : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        f u.1 ^ ((d : ℝ) / τ) ∂volume.toSphere := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_sub : (d - 1 : ℕ) + 1 = d := Nat.sub_add_cancel NeZero.one_le
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := {ξ : E | 1 < f ξ}
  let U : Set (sphere (0 : E) 1 × Ioi (0 : ℝ)) := {p | p.2.1 < f p.1.1 ^ (1 / τ)}
  have hpre :
      homeomorphUnitSphereProd E ⁻¹' U = ((↑) : ({0}ᶜ : Set E) → E) ⁻¹' S := by
    ext ⟨ξ, hξ⟩
    have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hu0 : ‖ξ‖⁻¹ • ξ ≠ 0 := smul_ne_zero (inv_ne_zero hnorm.ne') hξ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, U, S, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [show f ξ = ‖ξ‖ ^ (-τ) * f (‖ξ‖⁻¹ • ξ) by
      conv_lhs => rw [← smul_inv_smul₀ hnorm.ne' ξ]; exact hf_hom ‖ξ‖ hnorm _ hu0]
    have hfu_nn : 0 ≤ f (‖ξ‖⁻¹ • ξ) := hf_nn _ hu0
    rcases eq_or_lt_of_le hfu_nn with hf0 | hf_pos
    · rw [← hf0, one_div, Real.zero_rpow (inv_pos.mpr hτ).ne', mul_zero]
      exact ⟨fun h ↦ absurd h hnorm.not_gt, fun h ↦ absurd h one_pos.not_gt⟩
    · constructor <;> intro h
      · have hrp := Real.rpow_lt_rpow hnorm.le h hτ
        rw [← Real.rpow_mul hfu_nn, one_div_mul_cancel hτ.ne', Real.rpow_one] at hrp
        rwa [Real.rpow_neg hnorm.le, ← div_eq_inv_mul, one_lt_div (Real.rpow_pos_of_pos hnorm τ)]
      · have hrp := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hnorm τ).le
          (by rwa [Real.rpow_neg hnorm.le, ← div_eq_inv_mul,
            one_lt_div (Real.rpow_pos_of_pos hnorm τ)] at h) (one_div_pos.mpr hτ)
        rwa [← Real.rpow_mul hnorm.le, mul_one_div_cancel hτ.ne', Real.rpow_one] at hrp
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)
  rw [finrank_euclideanSpace_fin] at hmp
  have hf_sph_cont : Continuous (fun u : sphere (0 : E) 1 ↦ f u.1) :=
    hf_cont.comp_continuous continuous_subtype_val fun u ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h0 ↦ by simpa [h0] using u.2
  have hU_meas : MeasurableSet U :=
    (isOpen_lt (continuous_subtype_val.comp continuous_snd)
      ((hf_sph_cont.comp continuous_fst).rpow_const fun _ ↦
        Or.inr (one_div_pos.mpr hτ).le)).measurableSet
  have hvol_eq : volume S = (volume.toSphere.prod (Measure.volumeIoiPow (d - 1))) U := by
    have hmap := hmp.measure_preimage hU_meas.nullMeasurableSet
    rw [hpre, MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl |>.comap_apply]
      at hmap
    have himg : ((↑) : ({0}ᶜ : Set E) → E) '' ((↑) ⁻¹' S) = S \ {0} := by
      ext ξ; simp only [Set.mem_image, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
        Subtype.exists, exists_and_right, exists_eq_right, Set.mem_sdiff, S]; tauto
    rwa [himg, measure_sdiff_null (measure_singleton 0)] at hmap
  have hprod_eval : (volume.toSphere.prod (Measure.volumeIoiPow (d - 1))) U =
      ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal (f u.1 ^ ((d : ℝ) / τ) / (d : ℝ)) ∂volume.toSphere := by
    rw [Measure.prod_apply hU_meas]; refine lintegral_congr fun u ↦ ?_
    have hu_nn : 0 ≤ f u.1 := hf_nn u.1 (fun h0 ↦ by simpa [h0] using u.2)
    have hp_pow : (f u.1 ^ (1 / τ)) ^ ((d - 1 : ℕ) + 1) = f u.1 ^ ((d : ℝ) / τ) := by
      rw [hd_sub, ← Real.rpow_natCast _ d, ← Real.rpow_mul hu_nn, one_div_mul_eq_div]
    have hd_coe : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by exact_mod_cast hd_sub
    by_cases ha : 0 < f u.1 ^ (1 / τ)
    · have hslice : Prod.mk u ⁻¹' U = Set.Iio ⟨f u.1 ^ (1 / τ), ha⟩ := rfl
      rw [hslice, Measure.volumeIoiPow_apply_Iio, hp_pow, hd_coe]
    · have ha_eq : f u.1 ^ (1 / τ) = 0 :=
        le_antisymm (le_of_not_gt ha) (Real.rpow_nonneg hu_nn _)
      have hslice : Prod.mk u ⁻¹' U = ∅ := by
        ext r; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          U, ha_eq]; exact r.2.out.not_gt
      have hf0 : f u.1 = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hu_nn (Ne.symm hne)) _).ne' ha_eq
      rw [hslice, measure_empty, hf0, Real.zero_rpow (div_pos hd_pos hτ).ne', zero_div,
        ENNReal.ofReal_zero]
  have hint_sph : Integrable (fun u : sphere (0 : E) 1 ↦ f u.1 ^ ((d : ℝ) / τ) / (d : ℝ))
      volume.toSphere :=
    ((hf_sph_cont.rpow_const fun _ ↦ Or.inr (div_pos hd_pos hτ).le).div_const (d : ℝ)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [measureReal_def, hvol_eq, hprod_eval, ← ofReal_integral_eq_lintegral_ofReal hint_sph
    (.of_forall fun u ↦ div_nonneg (Real.rpow_nonneg (hf_nn u.1 (fun h0 ↦ by
      simpa [h0] using u.2)) _) hd_pos.le), ENNReal.toReal_ofReal]
  · simp_rw [div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹, integral_const_mul]
  · exact integral_nonneg fun u ↦
      div_nonneg (Real.rpow_nonneg (hf_nn u.1 (fun h0 ↦ by simpa [h0] using u.2)) _) hd_pos.le

end PolarSphereNormalization

namespace Lp

section GlobalHelpers

/-- Package a continuous compactly supported map into a `BoundedContinuousFunction`. -/
def compactSupportToBCF {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → F} (hc : Continuous f) (hs : HasCompactSupport f) : E →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hc
    (Classical.choose (hc.bounded_above_of_compact_support hs))
    (Classical.choose_spec (hc.bounded_above_of_compact_support hs))

@[simp]
theorem compactSupportToBCF_apply {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → F} (hc : Continuous f) (hs : HasCompactSupport f) (x : E) :
    compactSupportToBCF hc hs x = f x := by
  rw [compactSupportToBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

private lemma indicatorMulCLM_comp_compLpL_local {α F₁ F₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (L : F₁ →L[ℂ] F₂) {S : Set α} (hS : MeasurableSet S) :
    indicatorMulCLM (μ := μ) (F := F₂) S hS ∘L L.compLpL 2 μ =
      L.compLpL 2 μ ∘L indicatorMulCLM (μ := μ) (F := F₁) S hS := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM hS (L.compLpL 2 μ u), L.coeFn_compLpL u,
    L.coeFn_compLpL (indicatorMulCLM S hS u), coeFn_indicatorMulCLM hS u] with x h1 h2 h3 h4
  simp only [comp_apply]
  rw [h1, h3, h4]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]

private lemma exists_cube_containing_tsupport {d : ℕ} {F₁ F₂ : Type*} [Zero F₁] [Zero F₂]
    {f : EuclideanSpace ℝ (Fin d) → F₁} {g : EuclideanSpace ℝ (Fin d) → F₂}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ tsupport f ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀ ∧
      tsupport g ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀ := by
  obtain ⟨R₁, hR₁⟩ := hf.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hg.isBounded.subset_closedBall 0
  let L₀ : ℝ := 2 * (max (max R₁ R₂) 0 + 1)
  have hL₀ : 0 < L₀ := by positivity
  refine ⟨L₀, hL₀, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hn : ‖x‖ ≤ max R₁ R₂ :=
      (mem_closedBall_zero_iff.mp (hR₁ hx)).trans (le_max_left _ _)
    refine mem_openEuclideanCube.mpr fun i ↦ ?_
    simp only [PiLp.zero_apply, sub_zero]
    exact (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x i)).trans_lt (by
      have := le_max_left (max R₁ R₂) 0; dsimp [L₀]; linarith)
  · have hn : ‖x‖ ≤ max R₁ R₂ :=
      (mem_closedBall_zero_iff.mp (hR₂ hx)).trans (le_max_right _ _)
    refine mem_openEuclideanCube.mpr fun i ↦ ?_
    simp only [PiLp.zero_apply, sub_zero]
    exact (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x i)).trans_lt (by
      have := le_max_left (max R₁ R₂) 0; dsimp [L₀]; linarith)

private lemma mulLp_eq_mulLp_comp_indicator {d : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (A : EuclideanSpace ℝ (Fin d) →ᵇ (H₁ →L[ℂ] H₂))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hsupp : tsupport A ⊆ S) :
    BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A =
      BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A ∘L
        indicatorMulCLM (F := H₁) S hS := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [BoundedContinuousFunction.coeFn_mulLp ENNReal.ofNat_ne_top A u,
    BoundedContinuousFunction.coeFn_mulLp ENNReal.ofNat_ne_top A (indicatorMulCLM S hS u),
    coeFn_indicatorMulCLM hS u] with x h1 h2 h3
  simp only [comp_apply] at h2 ⊢
  rw [h1, h2, h3]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, map_zero,
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem), zero_apply]

private lemma indicator_comp_mulLp_eq_mulLp {d : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (B : EuclideanSpace ℝ (Fin d) →ᵇ (H₁ →L[ℂ] H₂))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hsupp : tsupport B ⊆ S) :
    indicatorMulCLM (F := H₂) S hS ∘L
        BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B =
      BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM hS
      (BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B u),
    BoundedContinuousFunction.coeFn_mulLp ENNReal.ofNat_ne_top B u] with x h1 h2
  simp only [comp_apply] at h1 ⊢
  rw [h1, h2]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, h2]
  · rw [Set.indicator_of_notMem hx,
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem), zero_apply]

/-- Center of subcube `α : Fin d → Fin m` in the `m^d` subdivision of `(-L₀/2, L₀/2)^d`. -/
private def subcubeCenter {d : ℕ} (L₀ : ℝ) (m : ℕ) (α : Fin d → Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ -L₀ / 2 + ((α i : ℝ) + 1 / 2) * (L₀ / m)

private lemma subcubeCenter_apply {d : ℕ} (L₀ : ℝ) (m : ℕ) (α : Fin d → Fin m) (i : Fin d) :
    subcubeCenter L₀ m α i = -L₀ / 2 + ((α i : ℝ) + 1 / 2) * (L₀ / m) := rfl

private lemma mem_openEuclideanCube_subcubeCenter_iff {d : ℕ} {L₀ : ℝ}
    {m : ℕ} (α : Fin d → Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m) ↔
      ∀ i : Fin d, -L₀ / 2 + (α i : ℝ) * (L₀ / m) < x i ∧
        x i < -L₀ / 2 + ((α i : ℝ) + 1) * (L₀ / m) := by
  rw [mem_openEuclideanCube]
  refine forall_congr' fun i ↦ ?_
  rw [subcubeCenter_apply, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma openEuclideanCube_subcubeCenter_subset {d : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    {m : ℕ} (hm : 0 < m) (α : Fin d → Fin m) :
    openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m) ⊆
      openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀ := by
  intro x hx
  rw [mem_openEuclideanCube_subcubeCenter_iff] at hx
  rw [mem_openEuclideanCube]
  intro i
  simp only [PiLp.zero_apply, sub_zero, abs_lt]
  have h1 := (hx i).1
  have h2 := (hx i).2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLm : 0 < L₀ / m := div_pos hL₀ hm_pos
  have ha0 : (0 : ℝ) ≤ (α i : ℝ) := Nat.cast_nonneg _
  have ha1 : ((α i : ℝ) + 1) ≤ m := by exact_mod_cast (α i).isLt
  have hb1 : 0 ≤ (α i : ℝ) * (L₀ / m) := mul_nonneg ha0 hLm.le
  have hb2 : ((α i : ℝ) + 1) * (L₀ / m) ≤ L₀ := by
    calc ((α i : ℝ) + 1) * (L₀ / m) ≤ (m : ℝ) * (L₀ / m) := by gcongr
      _ = L₀ := by field_simp [hm_pos.ne']
  constructor <;> linarith

private lemma subcubeCenter_mem_euclideanCube {d : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    {m : ℕ} (hm : 0 < m) (α : Fin d → Fin m) :
    subcubeCenter L₀ m α ∈ euclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLm : 0 < L₀ / m := div_pos hL₀ hm_pos
  refine openEuclideanCube_subset_euclideanCube _ _ ?_
  refine openEuclideanCube_subcubeCenter_subset hL₀ hm α ?_
  rw [mem_openEuclideanCube]; intro i; rw [sub_self, abs_zero]; positivity

private lemma norm_sub_subcubeCenter_le {d : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    {m : ℕ} (hm : 0 < m) {α : Fin d → Fin m} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)) :
    ‖x - subcubeCenter L₀ m α‖ ≤ Real.sqrt d * (L₀ / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLm : 0 ≤ L₀ / m := (div_pos hL₀ hm_pos).le
  have hsq : ‖x - subcubeCenter L₀ m α‖ ^ 2 ≤ (Real.sqrt d * (L₀ / m)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i - subcubeCenter L₀ m α i‖ ^ 2
        ≤ ∑ _i : Fin d, (L₀ / m) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := (mem_openEuclideanCube.mp hx i).le
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi.trans (by linarith)) 2
      _ = (d : ℝ) * (L₀ / m) ^ 2 := by simp
  nlinarith [norm_nonneg (x - subcubeCenter L₀ m α), mul_nonneg (Real.sqrt_nonneg d) hLm]

private lemma pairwiseDisjoint_openEuclideanCube_subcubeCenter {d : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    {m : ℕ} (hm : 0 < m) :
    (Set.univ : Set (Fin d → Fin m)).PairwiseDisjoint
      fun α ↦ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m) := by
  intro α _ β _ hab
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxα hxβ
  rw [mem_openEuclideanCube_subcubeCenter_iff] at hxα hxβ
  have hne : ∃ i, α i ≠ β i := by by_contra h; push Not at h; exact hab (funext h)
  obtain ⟨i, hi⟩ := hne
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLm : 0 < L₀ / m := div_pos hL₀ hm_pos
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : ((α i : ℝ) + 1) ≤ (β i : ℝ) := by exact_mod_cast hlt
    have hmul : ((α i : ℝ) + 1) * (L₀ / m) ≤ (β i : ℝ) * (L₀ / m) := by gcongr
    linarith [(hxα i).2, (hxβ i).1]
  · have hle : ((β i : ℝ) + 1) ≤ (α i : ℝ) := by exact_mod_cast hgt
    have hmul : ((β i : ℝ) + 1) * (L₀ / m) ≤ (α i : ℝ) * (L₀ / m) := by gcongr
    linarith [(hxβ i).2, (hxα i).1]

private lemma volume_coord_eq_const_zero {d : ℕ} (i : Fin d) (a : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = a} = 0 := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | x i = a} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
        (Set.univ.pi fun j : Fin d ↦ if j = i then {a} else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hx j; by_cases hj : j = i
      · subst hj; simpa using hx
      · simp [hj]
    · intro h; simpa using h i
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    ((MeasurableSet.univ_pi fun j ↦ by split_ifs <;> simp).nullMeasurableSet),
    volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma ae_mem_openEuclideanCube_iff_biUnion {d : ℕ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    {m : ℕ} (hm : 0 < m) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      x ∈ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀ ↔
        x ∈ ⋃ α : Fin d → Fin m, openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m) := by
  let Q₀ := openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀
  let U := ⋃ α : Fin d → Fin m, openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)
  have hsub : U ⊆ Q₀ := iUnion_subset (openEuclideanCube_subcubeCenter_subset hL₀ hm)
  let grid : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ (i : Fin d) (k : Fin (m + 1)),
      {x : EuclideanSpace ℝ (Fin d) | x i = -L₀ / 2 + (k : ℝ) * (L₀ / m)}
  have hgrid_null : volume grid = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun k ↦ volume_coord_eq_const_zero i _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLm : 0 < L₀ / m := div_pos hL₀ hm_pos
  have hdiff_sub : Q₀ \ U ⊆ grid := by
    intro x ⟨hxQ, hxU⟩
    by_contra hxG
    have hex_i : ∀ i : Fin d, ∃ k : Fin m,
        -L₀ / 2 + (k : ℝ) * (L₀ / m) < x i ∧ x i < -L₀ / 2 + ((k : ℝ) + 1) * (L₀ / m) := by
      intro i
      have hxQ_i := mem_openEuclideanCube.mp hxQ i
      simp only [PiLp.zero_apply, sub_zero, abs_lt] at hxQ_i
      let t : ℝ := (x i + L₀ / 2) / (L₀ / m)
      have ht_pos : 0 < t := div_pos (by linarith [hxQ_i.1]) hLm
      have ht_lt : t < m := by
        rw [div_lt_iff₀ hLm]
        calc x i + L₀ / 2 < L₀ := by linarith [hxQ_i.2]
          _ = (m : ℝ) * (L₀ / m) := by field_simp [hm_pos.ne']
      let k_nat : ℕ := Nat.floor t
      have hk_lt : k_nat < m := by
        rw [← Nat.cast_lt (α := ℝ)]
        exact (Nat.floor_le ht_pos.le).trans_lt ht_lt
      let k : Fin m := ⟨k_nat, hk_lt⟩
      refine ⟨k, ?_, ?_⟩
      · have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht_pos.le
        have hne : x i ≠ -L₀ / 2 + ((k_nat : ℕ) : ℝ) * (L₀ / m) := fun heq ↦
          hxG (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⟨k_nat, Nat.lt_succ_of_lt hk_lt⟩, by
            simpa using heq⟩⟩)
        have hle' : -L₀ / 2 + (k : ℝ) * (L₀ / m) ≤ x i := by
          have := (le_div_iff₀ hLm).mp hk_le
          linarith
        exact lt_of_le_of_ne hle' hne.symm
      · have hlt' : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
        have := (div_lt_iff₀ hLm).mp hlt'
        linarith
    choose α hα using hex_i
    exact hxU (mem_iUnion.mpr ⟨α,
      (mem_openEuclideanCube_subcubeCenter_iff α x).mpr hα⟩)
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_mono_null hdiff_sub hgrid_null)
  by_cases hxQ : x ∈ Q₀
  · exact ⟨hxQ, fun hxU ↦ hx (by simp [Q₀, U, hxQ, hxU])⟩
  · exact absurd (fun hxU ↦ hxQ (hsub hxU)) fun hnot ↦ hx (by
      have hU0 : x ∉ U := hnot
      simp [Q₀, U, hxQ, hU0])

private lemma coeFn_finset_sum_ae {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {ι : Type*} (s : Finset ι) (f : ι → Lp F 2 μ) :
    ((∑ i ∈ s, f i : Lp F 2 μ) : α → F) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → F) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero F 2 μ).trans (.of_forall fun _ ↦ rfl)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma norm_mulLp_sub_piecewiseA_le {d : ℕ} {H₁ M₁ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    {L₀ : ℝ} (hL₀ : 0 < L₀) {m : ℕ} (hm : 0 < m)
    (A : EuclideanSpace ℝ (Fin d) →ᵇ (H₁ →L[ℂ] M₁))
    (hsupp : tsupport A ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ α : Fin d → Fin m, ∀ x ∈ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m),
      ‖A x - A (subcubeCenter L₀ m α)‖ ≤ ε) :
    ‖BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A -
        ∑ α : Fin d → Fin m, (A (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
          indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
            (measurableSet_openEuclideanCube _ _)‖ ≤ ε := by
  refine opNorm_le_bound _ hε fun u ↦ ?_
  let P := ∑ α : Fin d → Fin m, (A (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
    indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
      (measurableSet_openEuclideanCube _ _)
  have hP_ae : ∀ α : Fin d → Fin m, (((A (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
      indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
        (measurableSet_openEuclideanCube _ _)) u :
        EuclideanSpace ℝ (Fin d) → M₁) =ᵐ[volume]
      fun x ↦ (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
        (fun _ ↦ A (subcubeCenter L₀ m α) (u x)) x := fun α ↦ by
    filter_upwards [(A (subcubeCenter L₀ m α)).coeFn_compLpL
        (indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) u),
      coeFn_indicatorMulCLM (F := H₁) (measurableSet_openEuclideanCube _ _) u] with x h1 h2
    simp only [comp_apply] at h1 ⊢
    rw [h1, h2]
    by_cases hx : x ∈ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)
    · simp [hx]
    · simp [hx]
  have hsum_ae : (P u : EuclideanSpace ℝ (Fin d) → M₁) =ᵐ[volume] fun x ↦ ∑ α : Fin d → Fin m,
      (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
        (fun _ ↦ A (subcubeCenter L₀ m α) (u x)) x := by
    have hs := coeFn_finset_sum_ae Finset.univ (fun α : Fin d → Fin m ↦
      ((A (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
        indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _)) u)
    have hall : ∀ᵐ x, ∀ α : Fin d → Fin m,
        (((A (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
          indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
            (measurableSet_openEuclideanCube _ _)) u :
          EuclideanSpace ℝ (Fin d) → M₁) x =
        (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
          (fun _ ↦ A (subcubeCenter L₀ m α) (u x)) x :=
      ae_all_iff.mpr hP_ae
    filter_upwards [hs, hall] with x h1 h2
    simpa only [P, sum_apply, h2] using h1
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A u)
      (P u),
    BoundedContinuousFunction.coeFn_mulLp ENNReal.ofNat_ne_top A u,
    hsum_ae, ae_mem_openEuclideanCube_iff_biUnion hL₀ hm] with x hsub hA hP hcov
  rw [sub_apply, hsub, Pi.sub_apply, hA, hP]
  by_cases hxQ : x ∈ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀
  · obtain ⟨α₀, hxα₀⟩ := mem_iUnion.mp (hcov.mp hxQ)
    have hsum_eq : (∑ α : Fin d → Fin m,
        (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
          (fun _ ↦ A (subcubeCenter L₀ m α) (u x)) x) = A (subcubeCenter L₀ m α₀) (u x) := by
      rw [Finset.sum_eq_single α₀]
      · simp [hxα₀]
      · intro α _ hne
        have hdisj := pairwiseDisjoint_openEuclideanCube_subcubeCenter hL₀ hm
          (Set.mem_univ α₀) (Set.mem_univ α) hne.symm
        simp [Set.disjoint_left.mp hdisj hxα₀]
      · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
    rw [hsum_eq, show A x (u x) - A (subcubeCenter L₀ m α₀) (u x) =
      (A x - A (subcubeCenter L₀ m α₀)) (u x) from rfl]
    exact ((A x - A (subcubeCenter L₀ m α₀)).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (hosc α₀ x hxα₀) (norm_nonneg _))
  · have hA0 : A x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxQ (hsupp hmem)
    have hsum0 : (∑ α : Fin d → Fin m,
        (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
          (fun _ ↦ A (subcubeCenter L₀ m α) (u x)) x) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Set.indicator_of_notMem
        (fun hmem ↦ hxQ (openEuclideanCube_subcubeCenter_subset hL₀ hm α hmem)) _
    rw [hA0, zero_apply, hsum0, sub_zero, _root_.norm_zero]
    exact mul_nonneg hε (norm_nonneg _)

private lemma norm_mulLp_sub_piecewiseB_le {d : ℕ} {M₂ H₂ : Type*}
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {L₀ : ℝ} (hL₀ : 0 < L₀) {m : ℕ} (hm : 0 < m)
    (B : EuclideanSpace ℝ (Fin d) →ᵇ (M₂ →L[ℂ] H₂))
    (hsupp : tsupport B ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ α : Fin d → Fin m, ∀ x ∈ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m),
      ‖B x - B (subcubeCenter L₀ m α)‖ ≤ ε) :
    ‖BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B -
        ∑ α : Fin d → Fin m,
          indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
            (measurableSet_openEuclideanCube _ _) ∘L
            (B (subcubeCenter L₀ m α)).compLpL 2 volume‖ ≤ ε := by
  have heq : (∑ α : Fin d → Fin m,
        indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) ∘L
          (B (subcubeCenter L₀ m α)).compLpL 2 volume) =
      ∑ α : Fin d → Fin m, (B (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
        indicatorMulCLM (F := M₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) :=
    Finset.sum_congr rfl fun α _ ↦
      indicatorMulCLM_comp_compLpL_local (B (subcubeCenter L₀ m α))
        (measurableSet_openEuclideanCube _ _)
  rw [heq]
  exact norm_mulLp_sub_piecewiseA_le hL₀ hm B hsupp hε hosc

private lemma piecewiseB_comp_indicator_eq {d : ℕ} {M₂ H₂ : Type*}
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {L₀ : ℝ} (hL₀ : 0 < L₀) {m : ℕ} (hm : 0 < m)
    (B : EuclideanSpace ℝ (Fin d) → (M₂ →L[ℂ] H₂)) :
    (∑ α : Fin d → Fin m,
        indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) ∘L
          (B (subcubeCenter L₀ m α)).compLpL 2 volume) ∘L
      indicatorMulCLM (F := M₂) (openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀)
        (measurableSet_openEuclideanCube _ _) =
      ∑ α : Fin d → Fin m,
        indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) ∘L
          (B (subcubeCenter L₀ m α)).compLpL 2 volume := by
  ext1 u
  rw [comp_apply, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hterm :
      (indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) ∘L
        (B (subcubeCenter L₀ m α)).compLpL 2 volume) ∘L
      indicatorMulCLM (F := M₂) (openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀)
        (measurableSet_openEuclideanCube _ _) =
      indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) ∘L
        (B (subcubeCenter L₀ m α)).compLpL 2 volume := by
    rw [comp_assoc, ← indicatorMulCLM_comp_compLpL_local, ← comp_assoc,
      indicatorMulCLM_comp_of_subset_left _ _ (openEuclideanCube_subcubeCenter_subset hL₀ hm α),
      indicatorMulCLM_comp_compLpL_local]
  rw [← comp_apply _ (indicatorMulCLM (F := M₂) (openEuclideanCube 0 L₀) _) u, hterm]

private lemma singularValues_sphere_rpow_continuous {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁} (hA : Continuous A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂} (hB : Continuous B)
    {X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hX_cont : ContinuousOn X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin (Module.finrank ℂ H₁),
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_nn : 0 ≤ (d : ℝ) / τ := (div_pos hd_pos hτ).le
  let opMap : EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      (H₁ →L[ℂ] H₂) :=
    fun p ↦ B p.1 ∘L X_inf p.2.1 ∘L A p.1
  have hop_cont : Continuous opMap := by
    have hA' : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ A p.1) := hA.comp continuous_fst
    have hB' : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ B p.1) := hB.comp continuous_fst
    have hX' : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ X_inf p.2.1) :=
      hX_cont.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact fun h0 ↦ by simpa [h0] using p.2.2
    have hXA : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ X_inf p.2.1 ∘L A p.1) :=
      (ContinuousLinearMap.compL ℂ H₁ M₁ M₂).continuous₂.comp (hX'.prodMk hA')
    exact (ContinuousLinearMap.compL ℂ H₁ M₂ H₂).continuous₂.comp (hB'.prodMk hXA)
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hsing_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ((opMap p : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j ^ ((d : ℝ) / τ)) := by
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hp_nn)
    simp_rw [← ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
    rw [Metric.continuous_iff]
    intro p ε hε
    obtain ⟨δ, hδ, hδ_op⟩ := Metric.continuous_iff.mp hop_cont p ε hε
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    exact (ContinuousLinearMap.abs_singularValue_sub_singularValue_le (opMap q) (opMap p) j
      ).trans_lt (by simpa [_root_.dist_eq_norm] using hδ_op q hq)
  rw [continuous_iff_continuousAt]
  intro x₀
  have hcomp_k : IsCompact (closedBall x₀ 1 ×ˢ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
    (isCompact_closedBall x₀ 1).prod isCompact_univ
  obtain ⟨M_bd, hM_bd⟩ := hcomp_k.bddAbove_image hsing_cont.continuousOn
  have hcont_on : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ((opMap (x, u) : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j ^ ((d : ℝ) / τ)
          ∂volume.toSphere) (closedBall x₀ 1) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ max M_bd 0) ?_ ?_
      (integrable_const _) ?_
    · intro x _
      exact (hsing_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro x hx
      refine .of_forall fun u ↦ ?_
      have hnn : 0 ≤ ((opMap (x, u) : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j ^
          ((d : ℝ) / τ) :=
        Real.rpow_nonneg (LinearMap.singularValues_nonneg _ _) _
      rw [Real.norm_of_nonneg hnn]
      exact (hM_bd ⟨(x, u), ⟨hx, Set.mem_univ u⟩, rfl⟩).trans (le_max_left _ _)
    · refine .of_forall fun u x _ ↦ ?_
      exact (hsing_cont.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
  exact hcont_on.continuousAt (closedBall_mem_nhds x₀ one_pos)

private lemma tendsto_integral_subcubeCenter_indicator {d : ℕ} {L₀ : ℝ}
    (hL₀ : 0 < L₀) {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG_cont : Continuous G)
    (hG_supp : ∀ x ∉ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀, G x = 0)
    (hG_nn : ∀ x, 0 ≤ G x) :
    let G_m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦ ∑ α : Fin d → Fin m,
      (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
        (fun _ ↦ G (subcubeCenter L₀ m α)) x
    Tendsto (fun m : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin d), G_m m x) atTop
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), G x)) := by
  intro G_m
  let Q₀ := openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_openEuclideanCube _ _
  obtain ⟨M_G, hM_G⟩ := (isCompact_euclideanCube 0 L₀).bddAbove_image hG_cont.continuousOn
  have hGm_meas : ∀ m, AEStronglyMeasurable (G_m m) volume := fun m ↦ by
    have hGm_sum : G_m m = ∑ α : Fin d → Fin m, fun x ↦
        (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
          (fun _ ↦ G (subcubeCenter L₀ m α)) x := by
      ext x; simp [G_m]
    rw [hGm_sum]
    exact Finset.aestronglyMeasurable_sum _ fun α _ ↦
      aestronglyMeasurable_const.indicator (measurableSet_openEuclideanCube _ _)
  have hbd_int : Integrable (Q₀.indicator (fun _ ↦ max M_G 0)) volume :=
    (integrable_indicator_iff hQ₀_meas).mpr
      (integrableOn_const (C := max M_G 0) (hs := (volume_openEuclideanCube_lt_top _ _).ne))
  have hGm_bd : ∀ᶠ m in atTop, ∀ᵐ x, ‖G_m m x‖ ≤ Q₀.indicator (fun _ ↦ max M_G 0) x := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    filter_upwards with x
    have hm1 : 0 < m := hm
    by_cases hxQ : x ∈ Q₀
    · rw [Set.indicator_of_mem hxQ]
      have hGm_nn : 0 ≤ G_m m x := Finset.sum_nonneg fun α _ ↦ by
        by_cases h : x ∈ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)
        · simp [h, hG_nn]
        · simp [h]
      rw [Real.norm_of_nonneg hGm_nn]
      by_cases hex : ∃ α₀ : Fin d → Fin m,
          x ∈ openEuclideanCube (subcubeCenter L₀ m α₀) (L₀ / m)
      · obtain ⟨α₀, hα₀⟩ := hex
        have hsum_s : G_m m x = G (subcubeCenter L₀ m α₀) := by
          dsimp only [G_m]; rw [Finset.sum_eq_single α₀]
          · simp [hα₀]
          · intro α _ hne
            have hd := pairwiseDisjoint_openEuclideanCube_subcubeCenter hL₀ hm1
              (Set.mem_univ α₀) (Set.mem_univ α) hne.symm
            simp [Set.disjoint_left.mp hd hα₀]
          · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
        rw [hsum_s]
        exact (hM_G ⟨subcubeCenter L₀ m α₀,
          subcubeCenter_mem_euclideanCube hL₀ hm1 α₀, rfl⟩).trans (le_max_left _ _)
      · push Not at hex
        have hsum0 : G_m m x = 0 := Finset.sum_eq_zero fun α _ ↦ by simp [hex α]
        rw [hsum0]; exact le_max_right _ _
    · rw [Set.indicator_of_notMem hxQ]
      have hsum0 : G_m m x = 0 := Finset.sum_eq_zero fun α _ ↦
        Set.indicator_of_notMem
          (fun hmem ↦ hxQ (openEuclideanCube_subcubeCenter_subset hL₀ hm1 α hmem)) _
      rw [hsum0, _root_.norm_zero]
  have hGm_ae : ∀ᵐ x, Tendsto (fun m ↦ G_m m x) atTop (𝓝 (G x)) := by
    have hall : ∀ᵐ x, ∀ m : ℕ, 0 < m →
        (x ∈ Q₀ ↔ x ∈ ⋃ α : Fin d → Fin m,
          openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)) := by
      rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro hm
      exact ae_mem_openEuclideanCube_iff_biUnion hL₀ hm
    filter_upwards [hall] with x hx
    by_cases hxQ : x ∈ Q₀
    · have hα_ex : ∀ m ≥ 1, ∃ α : Fin d → Fin m,
          x ∈ openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m) :=
        fun m hm ↦ mem_iUnion.mp ((hx m hm).mp hxQ)
      choose α hα using fun m : {m // 1 ≤ m} ↦ hα_ex m.1 m.2
      have hc_tendsto : Tendsto (fun m : ℕ ↦
          if hm : 1 ≤ m then subcubeCenter L₀ m (α ⟨m, hm⟩) else x) atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (Real.sqrt d * L₀ / ε)
        refine ⟨max m₀ 1, fun m hm ↦ ?_⟩
        have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hm_gt : Real.sqrt d * L₀ / ε < m :=
          hm₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
        rw [div_lt_iff₀ hε] at hm_gt
        have hd_lt : Real.sqrt d * (L₀ / m) < ε := by
          calc Real.sqrt d * (L₀ / m) = (Real.sqrt d * L₀) / m := by ring
            _ < ε := (div_lt_iff₀ hm_pos).mpr (by linarith)
        simp only [hm1, ↓reduceDIte, dist_comm _ x, _root_.dist_eq_norm]
        exact (norm_sub_subcubeCenter_le hL₀ hm1 (hα ⟨m, hm1⟩)).trans_lt hd_lt
      refine (hG_cont.continuousAt.tendsto.comp hc_tendsto).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      simp only [Function.comp_def, hm, ↓reduceDIte]
      have hdisj := pairwiseDisjoint_openEuclideanCube_subcubeCenter (d := d) hL₀ hm
      dsimp only [G_m]
      symm; rw [Finset.sum_eq_single (α ⟨m, hm⟩)]
      · simp [hα ⟨m, hm⟩]
      · intro β _ hne
        simp [Set.disjoint_left.mp (hdisj (Set.mem_univ _) (Set.mem_univ _) hne.symm)
          (hα ⟨m, hm⟩)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [hG_supp x hxQ]; symm; dsimp only [G_m]
      exact Finset.sum_eq_zero fun α _ ↦
        Set.indicator_of_notMem
          (fun hmem ↦ hxQ (openEuclideanCube_subcubeCenter_subset hL₀ hm α hmem)) _
  exact tendsto_integral_filter_of_dominated_convergence
    (F := G_m) (f := G) (bound := Q₀.indicator (fun _ ↦ max M_G 0))
    (.of_forall hGm_meas) hGm_bd hbd_int hGm_ae

private lemma weakSchattenENorm_comp_comp_ofReal_le {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {p : ℝ} (hp : 0 < p) (A : G →L[ℂ] H) (T : F →L[ℂ] G) (B : E →L[ℂ] F)
    (hT : T.weakSchattenENorm p ≠ ⊤) :
    (A ∘L T ∘L B).weakSchattenENorm p ≤
      ENNReal.ofReal ((T.weakSchattenENorm p).toReal * (‖A‖ * ‖B‖)) := by
  refine (weakSchattenENorm_comp_comp_le hp A T B).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_toReal hT, ofReal_norm, ofReal_norm, mul_comm ‖A‖ₑ _, mul_assoc]

private lemma continuousOn_comp_homogSymbol {d : ℕ} {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    (Ax : H₁ →L[ℂ] M₁) (Bx : M₂ →L[ℂ] H₂)
    {X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hX_cd : ContinuousOn X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :
    ContinuousOn (fun ξ ↦ Bx ∘L X_inf ξ ∘L Ax) {(0 : EuclideanSpace ℝ (Fin d))}ᶜ :=
  (ContinuousLinearMap.compL ℂ H₁ M₂ H₂).continuous₂.comp_continuousOn
    (continuousOn_const.prodMk
      ((ContinuousLinearMap.compL ℂ H₁ M₁ M₂).continuous₂.comp_continuousOn
        (hX_cd.prodMk continuousOn_const)))

private lemma integrable_sphere_comp_homogSymbol_rpow {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    (Ax : H₁ →L[ℂ] M₁) (Bx : M₂ →L[ℂ] H₂)
    {X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hX_cd : ContinuousOn X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (j : Fin (Module.finrank ℂ H₁)) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (((Bx ∘L X_inf u.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
        ((d : ℝ) / τ)) volume.toSphere := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  have hop : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Bx ∘L X_inf u.1 ∘L Ax) :=
    (continuousOn_comp_homogSymbol Ax Bx hX_cd).comp_continuous continuous_subtype_val fun u ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun h0 ↦ by simpa [h0] using u.2
  have hc : Continuous (fun u : sphere (0 : _) 1 ↦
      (((Bx ∘L X_inf u.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
        ((d : ℝ) / τ)) := by
    refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hp_pos.le)
    rw [Metric.continuous_iff]; intro u ε hε
    obtain ⟨δ, hδ, hδ_op⟩ := Metric.continuous_iff.mp hop u ε hε
    refine ⟨δ, hδ, fun v hv ↦ ?_⟩
    change |((Bx ∘L X_inf v.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j -
      ((Bx ∘L X_inf u.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j| < ε
    rw [← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
      ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
    exact (ContinuousLinearMap.abs_singularValue_sub_singularValue_le _ _ j).trans_lt
      (by rw [← _root_.dist_eq_norm]; exact hδ_op v hv)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma sphere_integral_sum_singularValues_rpow_eq {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    (Ax : H₁ →L[ℂ] M₁) (Bx : M₂ →L[ℂ] H₂)
    {X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hX_cd : ContinuousOn X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :
    (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∑ j : Fin (Module.finrank ℂ H₁),
        (((Bx ∘L X_inf u.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
          ((d : ℝ) / τ) ∂volume.toSphere) =
    ∑ j : Fin (Module.finrank ℂ H₁),
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (((Bx ∘L X_inf u.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
          ((d : ℝ) / τ) ∂volume.toSphere :=
  integral_finsetSum _ fun j _ ↦ integrable_sphere_comp_homogSymbol_rpow hτ Ax Bx hX_cd j

private lemma volume_real_comp_homogSymbol_eq_toSphere {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    (Ax : H₁ →L[ℂ] M₁) (Bx : M₂ →L[ℂ] H₂)
    {X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hX_cd : ContinuousOn X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    ((2 * Real.pi) ^ (-d : ℤ) * ∑ j : Fin (Module.finrank ℂ H₁),
      volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        ((Bx ∘L X_inf ξ ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}) =
    ((d * (2 * Real.pi) ^ d)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∑ j : Fin (Module.finrank ℂ H₁),
        (((Bx ∘L X_inf u.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
          ((d : ℝ) / τ) ∂volume.toSphere) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_sph : ∀ j : Fin (Module.finrank ℂ H₁),
      volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        ((Bx ∘L X_inf ξ ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1} =
        (d : ℝ)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (((Bx ∘L X_inf u.1 ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere := fun j ↦ by
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
      ((Bx ∘L X_inf ξ ∘L Ax : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j
    have hf_nn : ∀ ξ ≠ 0, 0 ≤ f ξ := fun _ _ ↦ LinearMap.singularValues_nonneg _ _
    have hf_cont : ContinuousOn f {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
      rw [Metric.continuousOn_iff]
      intro ξ hξ ε hε
      obtain ⟨δ, hδ, hδ_op⟩ := Metric.continuousOn_iff.mp
        (continuousOn_comp_homogSymbol Ax Bx hX_cd) ξ hξ ε hε
      refine ⟨δ, hδ, fun η hη hdist ↦ ?_⟩
      change |f η - f ξ| < ε
      dsimp only [f]
      rw [← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
        ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
      exact (ContinuousLinearMap.abs_singularValue_sub_singularValue_le
        (Bx ∘L X_inf η ∘L Ax) (Bx ∘L X_inf ξ ∘L Ax) j).trans_lt
        (by rw [← _root_.dist_eq_norm]; exact hδ_op η hη hdist)
    have hf_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, f (t • ξ) = t ^ (-τ) * f ξ :=
      fun t ht ξ hξ ↦ by
        dsimp only [f]
        have hlin : (Bx ∘L X_inf (t • ξ) ∘L Ax : H₁ →L[ℂ] H₂) =
            ((t ^ (-τ) : ℝ) : ℂ) • (Bx ∘L X_inf ξ ∘L Ax) := by
          ext1 v
          rw [comp_apply, comp_apply, hX_hom t ht ξ hξ, smul_apply, map_smul_of_tower,
            smul_apply, comp_apply, comp_apply]
          exact (Complex.coe_smul (t ^ (-τ)) _).symm
        have hsv : ((Bx ∘L X_inf (t • ξ) ∘L Ax : H₁ →L[ℂ] H₂).singularValue j : ℝ) =
            t ^ (-τ) * ((Bx ∘L X_inf ξ ∘L Ax : H₁ →L[ℂ] H₂).singularValue j : ℝ) := by
          rw [hlin, singularValue_smul]
          simp [Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
        simpa [ContinuousLinearMap.singularValue_eq_linearMap_singularValues] using hsv
    exact volume_real_homog_gt_one_eq_toSphere hτ hf_nn hf_cont hf_hom
  simp_rw [hp_sph, ← Finset.mul_sum]
  rw [← sphere_integral_sum_singularValues_rpow_eq hτ Ax Bx hX_cd, zpow_neg, zpow_natCast]
  ring

private lemma sphere_integral_G_continuous {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁} (hA : Continuous A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂} (hB : Continuous B)
    {X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hX_cd : ContinuousOn X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (d * (2 * Real.pi) ^ d)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ H₁),
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere) := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (d * (2 * Real.pi) ^ d)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ H₁),
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere) =
      fun x ↦ (d * (2 * Real.pi) ^ d)⁻¹ * ∑ j : Fin (Module.finrank ℂ H₁),
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere :=
    funext fun x ↦ congrArg ((d * (2 * Real.pi) ^ d)⁻¹ * ·)
      (sphere_integral_sum_singularValues_rpow_eq hτ (A x) (B x) hX_cd)
  rw [hfn]
  exact continuous_const.mul (singularValues_sphere_rpow_continuous hτ hA hB hX_cd)

private lemma exists_subcube_mesh_of_lt {d : ℕ} {L₀ δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m, max m₀ 1 ≤ m → 1 ≤ m ∧ Real.sqrt d * (L₀ / m) < δ := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (Real.sqrt d * L₀ / δ)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_gt : Real.sqrt d * L₀ / δ < m :=
    hm₀.trans_le (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
  rw [div_lt_iff₀ hδ] at hm_gt
  refine ⟨hm1, ?_⟩
  calc Real.sqrt d * (L₀ / m) = (Real.sqrt d * L₀) / m := by ring
    _ < δ := (div_lt_iff₀ hm_pos).mpr (by linarith)

private lemma tendsto_norm_mulLp_sub_piecewiseA {d : ℕ} {H₁ M₁ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup M₁] [NormedSpace ℂ M₁]
    {L₀ : ℝ} (hL₀ : 0 < L₀) {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    (hA_sub : tsupport A ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀) :
    let A_bcf := compactSupportToBCF hA_cont hA_supp
    let M_A := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A_bcf
    let P_A : ℕ → Lp H₁ 2 volume →L[ℂ] Lp M₁ 2 volume := fun m ↦
      ∑ α : Fin d → Fin m, (A (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
        indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _)
    Tendsto (fun m : ℕ ↦ ‖M_A - P_A m‖) atTop (𝓝 0) := by
  intro A_bcf M_A P_A
  have hA_bcf_supp : tsupport A_bcf ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀ := by
    have heq : (A_bcf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁) = A :=
      funext (compactSupportToBCF_apply hA_cont hA_supp)
    simpa [heq] using hA_sub
  have hucA : UniformContinuousOn A (euclideanCube 0 L₀) :=
    (isCompact_euclideanCube 0 L₀).uniformContinuousOn_of_continuous hA_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hucA (ε / 2) (half_pos hε)
  obtain ⟨m₀, hm₀⟩ := exists_subcube_mesh_of_lt (d := d) (L₀ := L₀) hδ
  refine ⟨max m₀ 1, fun m hm ↦ ?_⟩
  obtain ⟨hm1, h_dist⟩ := hm₀ m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (norm_mulLp_sub_piecewiseA_le hL₀ hm1 A_bcf hA_bcf_supp (half_pos hε).le
    ?_).trans_lt (half_lt_self hε)
  intro α x hx
  have hx_euc : x ∈ euclideanCube 0 L₀ :=
    openEuclideanCube_subset_euclideanCube _ _
      (openEuclideanCube_subcubeCenter_subset hL₀ hm1 α hx)
  have hc_euc : subcubeCenter L₀ m α ∈ euclideanCube 0 L₀ :=
    subcubeCenter_mem_euclideanCube hL₀ hm1 α
  have hdx : dist x (subcubeCenter L₀ m α) < δ :=
    (_root_.dist_eq_norm x _ ▸ norm_sub_subcubeCenter_le hL₀ hm1 hx).trans_lt h_dist
  have huc := hδ_uc x hx_euc (subcubeCenter L₀ m α) hc_euc hdx
  rw [_root_.dist_eq_norm] at huc
  simpa [A_bcf] using huc.le

private lemma tendsto_norm_mulLp_sub_piecewiseB {d : ℕ} {M₂ H₂ : Type*}
    [NormedAddCommGroup M₂] [NormedSpace ℂ M₂] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {L₀ : ℝ} (hL₀ : 0 < L₀) {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    (hB_sub : tsupport B ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀) :
    let B_bcf := compactSupportToBCF hB_cont hB_supp
    let M_B := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B_bcf
    let P_B : ℕ → Lp M₂ 2 volume →L[ℂ] Lp H₂ 2 volume := fun m ↦
      ∑ α : Fin d → Fin m,
        indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
          (measurableSet_openEuclideanCube _ _) ∘L
          (B (subcubeCenter L₀ m α)).compLpL 2 volume
    Tendsto (fun m : ℕ ↦ ‖M_B - P_B m‖) atTop (𝓝 0) := by
  intro B_bcf M_B P_B
  have hB_bcf_supp : tsupport B_bcf ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀ := by
    have heq : (B_bcf : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂) = B :=
      funext (compactSupportToBCF_apply hB_cont hB_supp)
    simpa [heq] using hB_sub
  have hucB : UniformContinuousOn B (euclideanCube 0 L₀) :=
    (isCompact_euclideanCube 0 L₀).uniformContinuousOn_of_continuous hB_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hucB (ε / 2) (half_pos hε)
  obtain ⟨m₀, hm₀⟩ := exists_subcube_mesh_of_lt (d := d) (L₀ := L₀) hδ
  refine ⟨max m₀ 1, fun m hm ↦ ?_⟩
  obtain ⟨hm1, h_dist⟩ := hm₀ m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (norm_mulLp_sub_piecewiseB_le hL₀ hm1 B_bcf hB_bcf_supp (half_pos hε).le
    ?_).trans_lt (half_lt_self hε)
  intro α x hx
  have hx_euc : x ∈ euclideanCube 0 L₀ :=
    openEuclideanCube_subset_euclideanCube _ _
      (openEuclideanCube_subcubeCenter_subset hL₀ hm1 α hx)
  have hc_euc : subcubeCenter L₀ m α ∈ euclideanCube 0 L₀ :=
    subcubeCenter_mem_euclideanCube hL₀ hm1 α
  have hdx : dist x (subcubeCenter L₀ m α) < δ :=
    (_root_.dist_eq_norm x _ ▸ norm_sub_subcubeCenter_le hL₀ hm1 hx).trans_lt h_dist
  have huc := hδ_uc x hx_euc (subcubeCenter L₀ m α) hc_euc hdx
  rw [_root_.dist_eq_norm] at huc
  simpa [B_bcf] using huc.le

private lemma tendsto_riemannSum_comp_homogSymbol {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂]
    {L₀ : ℝ} (hL₀ : 0 < L₀)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁} (hA_cont : Continuous A)
    (hA_sub : tsupport A ⊆ openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂} (hB_cont : Continuous B)
    {X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂}
    (hX_cd : ContinuousOn X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    let L_sph := (d * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ H₁),
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere
    Tendsto (fun m : ℕ ↦ ∑ α : Fin d → Fin m,
      (L₀ / m) ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
        volume.real {ξ : EuclideanSpace ℝ (Fin d) |
          ((B (subcubeCenter L₀ m α) ∘L X_inf ξ ∘L A (subcubeCenter L₀ m α) :
            H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}) atTop (𝓝 L_sph) := by
  intro L_sph
  have hp_pos : 0 < (d : ℝ) / τ := div_pos (Nat.cast_pos.mpr (NeZero.pos d)) hτ
  let Q₀ := openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (d * (2 * Real.pi) ^ d)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∑ j : Fin (Module.finrank ℂ H₁),
        (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
          ((d : ℝ) / τ) ∂volume.toSphere
  let G_vol : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (2 * Real.pi) ^ (-d : ℤ) * ∑ j : Fin (Module.finrank ℂ H₁),
      volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        ((B x ∘L X_inf ξ ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}
  have hG_eq : ∀ x, G_vol x = G x := fun x ↦
    volume_real_comp_homogSymbol_eq_toSphere hτ (A x) (B x) hX_cd hX_hom
  have hG_cont : Continuous G := sphere_integral_G_continuous hτ hA_cont hB_cont hX_cd
  have hG_supp : ∀ x ∉ Q₀, G x = 0 := fun x hx ↦ by
    have hA0 : A x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hA_sub hmem)
    dsimp only [G]
    have h0 : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∑ j : Fin (Module.finrank ℂ H₁),
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ)) = 0 := fun u ↦ by
      have hcomp0 : (B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) = 0 := by ext1 v; simp [hA0]
      rw [hcomp0]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [ContinuousLinearMap.toLinearMap_zero, LinearMap.singularValues_zero,
        Real.zero_rpow hp_pos.ne']
    simp_rw [h0, integral_zero, mul_zero]
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ by
    rw [← hG_eq x]; dsimp only [G_vol]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  let G_m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦ ∑ α : Fin d → Fin m,
    (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
      (fun _ ↦ G (subcubeCenter L₀ m α)) x
  have hR_eq : ∀ m, 0 < m → (∑ α : Fin d → Fin m,
      (L₀ / m) ^ d / (2 * Real.pi) ^ d * ∑ j : Fin (Module.finrank ℂ H₁),
        volume.real {ξ : EuclideanSpace ℝ (Fin d) |
          ((B (subcubeCenter L₀ m α) ∘L X_inf ξ ∘L A (subcubeCenter L₀ m α) :
            H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}) =
      ∫ x : EuclideanSpace ℝ (Fin d), G_m m x := fun m hm ↦ by
    have hint_term : ∀ α : Fin d → Fin m, Integrable (fun x ↦
        (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m)).indicator
          (fun _ ↦ G (subcubeCenter L₀ m α)) x) volume := fun α ↦
      (integrable_indicator_iff (measurableSet_openEuclideanCube _ _)).mpr
        (integrableOn_const (C := G (subcubeCenter L₀ m α))
          (hs := (volume_openEuclideanCube_lt_top _ _).ne))
    dsimp only [G_m]
    rw [integral_finsetSum _ fun α _ ↦ hint_term α]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_indicator (measurableSet_openEuclideanCube _ _), setIntegral_const, smul_eq_mul,
      measureReal_def, volume_openEuclideanCube _ (div_pos hL₀ (Nat.cast_pos.mpr hm)).le,
      ENNReal.toReal_ofReal (pow_nonneg (div_pos hL₀ (Nat.cast_pos.mpr hm)).le d),
      ← hG_eq (subcubeCenter L₀ m α)]
    dsimp only [G_vol]
    rw [zpow_neg, zpow_natCast]; ring
  have hlim_eq : L_sph = ∫ x : EuclideanSpace ℝ (Fin d), G x := by
    dsimp only [L_sph, G]; rw [integral_const_mul]
  rw [hlim_eq]
  refine (tendsto_integral_subcubeCenter_indicator hL₀ hG_cont hG_supp hG_nn).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (hR_eq m hm).symm

/-- **Global Weyl asymptotics for smooth cut-off homogeneous multipliers (`b`):**
for $d \ge 1$, $\tau > 0$ ($p = d/\tau$), $A \in C_c(\mathbb{R}^d; \mathcal{L}(H_1, M_1))$,
$B \in C_c(\mathbb{R}^d; \mathcal{L}(M_2, H_2))$, and smooth $(-\tau)$-homogeneous
$X_\infty : \mathbb{R}^d \setminus \{0\} \to \mathcal{L}(M_1, M_2)$, the operator
$T = M_B \circ T_{b(2\pi\cdot)} \circ M_A$ lies in $\mathcal{S}_{p,\infty}$ with matching
upper and lower asymptotic limits equal to the phase-space Weyl integral. -/
theorem weylAsymptotics_cutoffHomog
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [FiniteDimensional ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [FiniteDimensional ℂ M₂]
    {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    (X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ) :
    let A_bcf := compactSupportToBCF hA_cont hA_supp
    let B_bcf := compactSupportToBCF hB_cont hB_supp
    let hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
    let M_b := hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
    let T := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B_bcf ∘L
      operatorFourierMultiplierCLM M_b ∘L
      BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A_bcf
    let L_vol := (2 * Real.pi) ^ (-d : ℤ) * ∫ x : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin (Module.finrank ℂ H₁), volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        ((B x ∘L X_inf ξ ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}
    let L_sph := (d * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ H₁),
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere
    T.MemWeakSchatten ((d : ℝ) / τ) ∧
      T.limsupWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) = L_vol ∧
      T.liminfWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) = L_vol ∧
      L_vol = L_sph := by
  intro A_bcf B_bcf hb_lp M_b T L_vol L_sph
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_one : 1 ≤ d := NeZero.one_le
  have hp_pos : 0 < (d : ℝ) / τ := div_pos hd_pos hτ
  let T_b := operatorFourierMultiplierCLM M_b
  let M_A := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A_bcf
  let M_B := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B_bcf
  obtain ⟨L₀, hL₀, hA_sub, hB_sub⟩ := exists_cube_containing_tsupport hA_supp hB_supp
  let Q₀ := openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_openEuclideanCube _ _
  have hQ₀_bdd : Bornology.IsBounded Q₀ := isBounded_openEuclideanCube _ _
  have hA_bcf_supp : tsupport A_bcf ⊆ Q₀ := by
    have heq : (A_bcf : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁) = A :=
      funext (compactSupportToBCF_apply hA_cont hA_supp)
    simpa [heq] using hA_sub
  have hB_bcf_supp : tsupport B_bcf ⊆ Q₀ := by
    have heq : (B_bcf : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂) = B :=
      funext (compactSupportToBCF_apply hB_cont hB_supp)
    simpa [heq] using hB_sub
  let T_loc := indicatorMulCLM (F := M₂) Q₀ hQ₀_meas ∘L T_b
  have hT_loc_ws : T_loc.MemWeakSchatten ((d : ℝ) / τ) := by
    obtain ⟨C, _, hC⟩ := exists_weakSchattenENorm_indicator_operatorFourierMultiplierCLM_le
      (H₁ := M₁) (H₂ := M₂) hd_one hτ hQ₀_meas hQ₀_bdd
    obtain ⟨M₀, hM₀, hM_hi⟩ := exists_high_freq_cutoffHomogFreq_two_pi_le hτ X_inf hX_cd hX_hom
    have hM_ae : ∀ᵐ η ∂volume, (1 : ℝ) ≤ ‖η‖ → ‖M_b η‖ ≤ M₀ * ‖η‖ ^ (-τ) := by
      filter_upwards [hb_lp.coeFn_toLp] with η hη hnorm
      rw [hη]; exact hM_hi η hnorm
    rw [memWeakSchatten_iff_weakSchattenENorm_lt_top]
    exact (hC zero_lt_one hM₀ M_b hM_ae).trans_lt ENNReal.ofReal_lt_top
  have hMB_ind : M_B ∘L indicatorMulCLM (F := M₂) Q₀ hQ₀_meas = M_B :=
    (mulLp_eq_mulLp_comp_indicator B_bcf hQ₀_meas hB_bcf_supp).symm
  have hT_fac : T = (M_B ∘L T_loc) ∘L M_A := by
    dsimp only [T, T_loc]
    rw [comp_assoc M_B (indicatorMulCLM (F := M₂) Q₀ hQ₀_meas ∘L T_b) M_A,
      comp_assoc (indicatorMulCLM (F := M₂) Q₀ hQ₀_meas) T_b M_A,
      ← comp_assoc M_B (indicatorMulCLM (F := M₂) Q₀ hQ₀_meas) (T_b ∘L M_A), hMB_ind]
  have hT_ws : T.MemWeakSchatten ((d : ℝ) / τ) := by
    rw [hT_fac]; exact hT_loc_ws.comp_comp M_B M_A
  let P_A : ℕ → Lp H₁ 2 volume →L[ℂ] Lp M₁ 2 volume := fun m ↦
    ∑ α : Fin d → Fin m, (A (subcubeCenter L₀ m α)).compLpL 2 volume ∘L
      indicatorMulCLM (F := H₁) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
        (measurableSet_openEuclideanCube _ _)
  let P_B : ℕ → Lp M₂ 2 volume →L[ℂ] Lp H₂ 2 volume := fun m ↦
    ∑ α : Fin d → Fin m,
      indicatorMulCLM (F := H₂) (openEuclideanCube (subcubeCenter L₀ m α) (L₀ / m))
        (measurableSet_openEuclideanCube _ _) ∘L
        (B (subcubeCenter L₀ m α)).compLpL 2 volume
  let D : ℕ → Lp H₁ 2 volume →L[ℂ] Lp H₂ 2 volume := fun m ↦ P_B m ∘L T_b ∘L P_A m
  have hD_step2 (m : ℕ) (hm : 0 < m) :=
    disjointCubesAsymptotics_cutoffHomog hτ Finset.univ (subcubeCenter L₀ m)
      (div_pos hL₀ (Nat.cast_pos.mpr hm))
      (by simpa using pairwiseDisjoint_openEuclideanCube_subcubeCenter hL₀ hm)
      (fun α ↦ A (subcubeCenter L₀ m α)) (fun α ↦ B (subcubeCenter L₀ m α)) X_inf hX_cd hX_hom
  have hPB_ind : ∀ m, 0 < m → P_B m ∘L indicatorMulCLM (F := M₂) Q₀ hQ₀_meas = P_B m :=
    fun m hm ↦ piecewiseB_comp_indicator_eq hL₀ hm B
  have hdiff_eq : ∀ m, 0 < m → T - D m =
      (M_B - P_B m) ∘L T_loc ∘L M_A + P_B m ∘L T_loc ∘L (M_A - P_A m) := fun m hm ↦ by
    have hD_fac : D m = (P_B m ∘L T_loc) ∘L P_A m := by
      dsimp only [D, T_loc]
      rw [comp_assoc (P_B m) (indicatorMulCLM (F := M₂) Q₀ hQ₀_meas ∘L T_b) (P_A m),
        comp_assoc (indicatorMulCLM (F := M₂) Q₀ hQ₀_meas) T_b (P_A m),
        ← comp_assoc (P_B m) (indicatorMulCLM (F := M₂) Q₀ hQ₀_meas) (T_b ∘L P_A m),
        hPB_ind m hm]
    rw [hT_fac, hD_fac]
    ext1 u; simp only [sub_apply, add_apply, comp_apply, map_sub, sub_comp]; abel
  have hPA_tendsto : Tendsto (fun m : ℕ ↦ ‖M_A - P_A m‖) atTop (𝓝 0) :=
    tendsto_norm_mulLp_sub_piecewiseA hL₀ hA_cont hA_supp hA_sub
  have hPB_tendsto : Tendsto (fun m : ℕ ↦ ‖M_B - P_B m‖) atTop (𝓝 0) :=
    tendsto_norm_mulLp_sub_piecewiseB hL₀ hB_cont hB_supp hB_sub
  have hPB_bdd : Tendsto (fun m : ℕ ↦ ‖P_B m‖) atTop (𝓝 ‖M_B‖) := by
    have h0 : Tendsto (fun m : ℕ ↦ P_B m) atTop (𝓝 M_B) := by
      simpa only [sub_sub_cancel, sub_zero] using
        (tendsto_const_nhds (x := M_B)).sub (tendsto_zero_iff_norm_tendsto_zero.mpr hPB_tendsto)
    exact h0.norm
  have happrox : Tendsto (fun m : ℕ ↦ (T - D m).limsupWeakSchatten ((d : ℝ) / τ)) atTop (𝓝 0) := by
    let C_loc : ℝ := (T_loc.weakSchattenENorm ((d : ℝ) / τ)).toReal
    let r : ℝ := ((d : ℝ) / τ) / (((d : ℝ) / τ) + 1)
    have hr_pos : 0 < r := div_pos hp_pos (by linarith)
    have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr_pos
    have hT_ne : T_loc.weakSchattenENorm ((d : ℝ) / τ) ≠ ⊤ := hT_loc_ws.weakSchattenENorm_ne_top
    have hC_nn : 0 ≤ C_loc := ENNReal.toReal_nonneg
    have hsc_tendsto : Tendsto (fun m : ℕ ↦ (C_loc * (‖M_B - P_B m‖ * ‖M_A‖)) ^ r +
        (C_loc * (‖P_B m‖ * ‖M_A - P_A m‖)) ^ r) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (C_loc * (‖M_B - P_B m‖ * ‖M_A‖)) ^ r) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hr_pos.ne', mul_zero] using
          ((hPB_tendsto.mul_const ‖M_A‖).const_mul C_loc).rpow_const (Or.inr hr_pos.le)
      have h2 : Tendsto (fun m : ℕ ↦ (C_loc * (‖P_B m‖ * ‖M_A - P_A m‖)) ^ r) atTop (𝓝 0) := by
        simpa [Real.zero_rpow hr_pos.ne', mul_zero] using
          ((hPB_bdd.mul hPA_tendsto).const_mul C_loc).rpow_const (Or.inr hr_pos.le)
      simpa [add_zero] using h1.add h2
    have hpow_tendsto : Tendsto (fun m : ℕ ↦ ((C_loc * (‖M_B - P_B m‖ * ‖M_A‖)) ^ r +
        (C_loc * (‖P_B m‖ * ‖M_A - P_A m‖)) ^ r) ^ r⁻¹) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hr_inv.ne'] using hsc_tendsto.rpow_const (Or.inr hr_inv.le)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ limsupWeakSchatten_nonneg _ _) ?_
      hpow_tendsto
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [hdiff_eq m hm]
    let E₁ := (M_B - P_B m) ∘L T_loc ∘L M_A
    let E₂ := P_B m ∘L T_loc ∘L (M_A - P_A m)
    have hE₁ : E₁.weakSchattenENorm ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C_loc * (‖M_B - P_B m‖ * ‖M_A‖)) :=
      weakSchattenENorm_comp_comp_ofReal_le hp_pos _ T_loc _ hT_ne
    have hE₂ : E₂.weakSchattenENorm ((d : ℝ) / τ) ≤
        ENNReal.ofReal (C_loc * (‖P_B m‖ * ‖M_A - P_A m‖)) :=
      weakSchattenENorm_comp_comp_ofReal_le hp_pos _ T_loc _ hT_ne
    have hsum_e : E₁.weakSchattenENorm ((d : ℝ) / τ) ^ r +
        E₂.weakSchattenENorm ((d : ℝ) / τ) ^ r ≤
        ENNReal.ofReal ((C_loc * (‖M_B - P_B m‖ * ‖M_A‖)) ^ r +
          (C_loc * (‖P_B m‖ * ‖M_A - P_A m‖)) ^ r) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le]
      exact add_le_add (ENNReal.rpow_le_rpow hE₁ hr_pos.le) (ENNReal.rpow_le_rpow hE₂ hr_pos.le)
    have htri := (weakSchattenENorm_add_rpow_le hp_pos E₁ E₂).trans hsum_e
    have hpow_en : ((E₁ + E₂).weakSchattenENorm ((d : ℝ) / τ)) ≤
        ENNReal.ofReal (((C_loc * (‖M_B - P_B m‖ * ‖M_A‖)) ^ r +
          (C_loc * (‖P_B m‖ * ‖M_A - P_A m‖)) ^ r) ^ r⁻¹) := by
      have hle := ENNReal.rpow_le_rpow htri hr_inv.le
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one] at hle
      exact hle.trans_eq (ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_inv.le)
    rw [limsupWeakSchatten_def]
    have hls_le := (limsupWeakSchattenENorm_le_weakSchattenENorm ((d : ℝ) / τ) _).trans hpow_en
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hls_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hD_ws_ev : ∀ᶠ m in atTop, (D m).MemWeakSchatten ((d : ℝ) / τ) :=
    (eventually_ge_atTop 1).mono fun m hm ↦ (hD_step2 m hm).1
  have hT_sup_t := tendsto_limsupWeakSchatten_of_approx hT_ws hD_ws_ev happrox
  have hT_inf_t := tendsto_liminfWeakSchatten_of_approx hT_ws hD_ws_ev happrox
  have hR_tendsto := tendsto_riemannSum_comp_homogSymbol hτ hL₀ hA_cont hA_sub hB_cont
    hX_cd.continuousOn hX_hom
  have hL_nn : 0 ≤ L_sph := by
    dsimp only [L_sph]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (LinearMap.singularValues_nonneg _ _) _)
  have hR_lim : Tendsto (fun m : ℕ ↦ (D m).limsupWeakSchatten ((d : ℝ) / τ))
      atTop (𝓝 (L_sph ^ (τ / d))) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((D m).limsupWeakSchatten ((d : ℝ) / τ) ^
        ((d : ℝ) / τ)) ^ (τ / d)) atTop (𝓝 (L_sph ^ (τ / d))) := by
      refine (Real.continuousAt_rpow_const _ _ (Or.inr (div_pos hτ hd_pos).le)).tendsto.comp ?_
      exact hR_tendsto.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ (hD_step2 m hm).2.1.symm)
    refine hpow.congr' ((eventually_ge_atTop 1).mono fun m _ ↦ ?_)
    rw [← Real.rpow_mul (limsupWeakSchatten_nonneg _ _),
      show ((d : ℝ) / τ) * (τ / d) = 1 by field_simp, Real.rpow_one]
  have hR_lim_inf : Tendsto (fun m : ℕ ↦ (D m).liminfWeakSchatten ((d : ℝ) / τ))
      atTop (𝓝 (L_sph ^ (τ / d))) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((D m).liminfWeakSchatten ((d : ℝ) / τ) ^
        ((d : ℝ) / τ)) ^ (τ / d)) atTop (𝓝 (L_sph ^ (τ / d))) := by
      refine (Real.continuousAt_rpow_const _ _ (Or.inr (div_pos hτ hd_pos).le)).tendsto.comp ?_
      exact hR_tendsto.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ (hD_step2 m hm).2.2.symm)
    refine hpow.congr' ((eventually_ge_atTop 1).mono fun m _ ↦ ?_)
    rw [← Real.rpow_mul (liminfWeakSchatten_nonneg _ _),
      show ((d : ℝ) / τ) * (τ / d) = 1 by field_simp, Real.rpow_one]
  have hsup_eq : T.limsupWeakSchatten ((d : ℝ) / τ) = L_sph ^ (τ / d) :=
    tendsto_nhds_unique hT_sup_t hR_lim
  have hinf_eq : T.liminfWeakSchatten ((d : ℝ) / τ) = L_sph ^ (τ / d) :=
    tendsto_nhds_unique hT_inf_t hR_lim_inf
  have hvol_eq_sph : L_vol = L_sph := by
    dsimp only [L_vol, L_sph]
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦
      volume_real_comp_homogSymbol_eq_toSphere hτ (A x) (B x) hX_cd.continuousOn hX_hom)
  have hL_sph_nn : 0 ≤ L_sph := by
    rw [← hvol_eq_sph]; dsimp only [L_vol]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hpow_sup : T.limsupWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) = L_sph := by
    rw [hsup_eq, ← Real.rpow_mul hL_sph_nn,
      show (τ / d) * ((d : ℝ) / τ) = 1 by field_simp, Real.rpow_one]
  have hpow_inf : T.liminfWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) = L_sph := by
    rw [hinf_eq, ← Real.rpow_mul hL_sph_nn,
      show (τ / d) * ((d : ℝ) / τ) = 1 by field_simp, Real.rpow_one]
  exact ⟨hT_ws, hpow_sup.trans hvol_eq_sph.symm, hpow_inf.trans hvol_eq_sph.symm, hvol_eq_sph⟩

/-- **Full Birman–Solomyak theorem (`\label{thm:oi-ha-prop-homo}`):** for $d \ge 1$,
$\tau > 0$ ($p = d/\tau$), finite-dimensional Hilbert spaces $H_1, H_2, M_1, M_2$,
continuous compactly supported $A \in C_c(\mathbb{R}^d; \mathcal{L}(H_1, M_1))$ and
$B \in C_c(\mathbb{R}^d; \mathcal{L}(M_2, H_2))$, and bounded symbol
$X \in L^\infty(\mathbb{R}^d; \mathcal{L}(M_1, M_2))$ satisfying
$\|\xi\|^\tau \|X(\xi) - X_\infty(\xi)\| \to 0$ as $\|\xi\| \to \infty$ for a smooth
$(-\tau)$-homogeneous principal symbol $X_\infty$, the bordered multiplier
$T = M_B \circ T_{X(2\pi \cdot)} \circ M_A$ lies in $\mathcal{S}_{p, \infty}$ and satisfies
both the superlevel-volume and spherical-integral Weyl asymptotic formulas. -/
theorem weylAsymptotics_operatorHomog
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [FiniteDimensional ℂ M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [FiniteDimensional ℂ M₂]
    {d : ℕ} [NeZero d] {τ : ℝ} (hτ : 0 < τ)
    {A : EuclideanSpace ℝ (Fin d) → H₁ →L[ℂ] M₁}
    (hA_cont : Continuous A) (hA_supp : HasCompactSupport A)
    {B : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    (X X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_lp : MemLp (fun η ↦ X ((2 * Real.pi) • η)) ∞ volume)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    (hX_asymp : Tendsto (fun ξ ↦ ‖X ξ - X_inf ξ‖ * ‖ξ‖ ^ τ)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0)) :
    let A_bcf := compactSupportToBCF hA_cont hA_supp
    let B_bcf := compactSupportToBCF hB_cont hB_supp
    let M_X := hX_lp.toLp (fun η ↦ X ((2 * Real.pi) • η))
    let T := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B_bcf ∘L
      operatorFourierMultiplierCLM M_X ∘L
      BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A_bcf
    let L_vol := (2 * Real.pi) ^ (-d : ℤ) * ∫ x : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin (Module.finrank ℂ H₁), volume.real {ξ : EuclideanSpace ℝ (Fin d) |
        ((B x ∘L X_inf ξ ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j > 1}
    let L_sph := (d * (2 * Real.pi) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d),
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∑ j : Fin (Module.finrank ℂ H₁),
          (((B x ∘L X_inf u.1 ∘L A x : H₁ →L[ℂ] H₂) : H₁ →ₗ[ℂ] H₂).singularValues j) ^
            ((d : ℝ) / τ) ∂volume.toSphere
    T.MemWeakSchatten ((d : ℝ) / τ) ∧
      T.limsupWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) = L_vol ∧
      T.liminfWeakSchatten ((d : ℝ) / τ) ^ ((d : ℝ) / τ) = L_vol ∧
      L_vol = L_sph := by
  intro A_bcf B_bcf M_X T L_vol L_sph
  let hb_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
  let M_b := hb_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
  let T_cut := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B_bcf ∘L
    operatorFourierMultiplierCLM M_b ∘L
    BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A_bcf
  obtain ⟨hcut_ws, hcut_sup, hcut_inf, hvol_sph⟩ :=
    weylAsymptotics_cutoffHomog hτ hA_cont hA_supp hB_cont hB_supp X_inf hX_cd hX_hom
  obtain ⟨L₀, hL₀, _, hB_sub⟩ := exists_cube_containing_tsupport hA_supp hB_supp
  let Q₀ := openEuclideanCube (0 : EuclideanSpace ℝ (Fin d)) L₀
  have hQ₀_meas : MeasurableSet Q₀ := measurableSet_openEuclideanCube _ _
  have hQ₀_bdd : Bornology.IsBounded Q₀ := isBounded_openEuclideanCube _ _
  have hB_bcf_supp : tsupport B_bcf ⊆ Q₀ := by
    have heq : (B_bcf : EuclideanSpace ℝ (Fin d) → M₂ →L[ℂ] H₂) = B :=
      funext (compactSupportToBCF_apply hB_cont hB_supp)
    simpa [heq] using hB_sub
  let M_A := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A_bcf
  let M_B := BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B_bcf
  have hMB_ind : M_B ∘L indicatorMulCLM (F := M₂) Q₀ hQ₀_meas = M_B :=
    (mulLp_eq_mulLp_comp_indicator B_bcf hQ₀_meas hB_bcf_supp).symm
  have hind_rem := memWeakSchattenZero_indicator_sub_cutoffHomogFreq (H₁ := M₁) (H₂ := M₂)
    NeZero.one_le hτ hQ₀_meas hQ₀_bdd hX_lp hX_cd hX_hom hX_asymp
  have hrem_eq : T - T_cut = M_B ∘L
      (indicatorMulCLM (F := M₂) Q₀ hQ₀_meas ∘L
        (operatorFourierMultiplierCLM M_X - operatorFourierMultiplierCLM M_b)) ∘L M_A := by
    have hdiff : T - T_cut =
        M_B ∘L (operatorFourierMultiplierCLM M_X - operatorFourierMultiplierCLM M_b) ∘L M_A := by
      ext1 u; simp [T, T_cut, M_B, M_A, M_X, M_b]
    rw [hdiff]
    conv_lhs => rw [← hMB_ind]
    rw [comp_assoc, comp_assoc]
  have hrem_zero : (T - T_cut).MemWeakSchattenZero ((d : ℝ) / τ) := by
    rw [hrem_eq]; exact hind_rem.comp_comp M_B M_A
  have hT_eq : T = T_cut + (T - T_cut) := by abel
  refine ⟨hT_eq ▸ hcut_ws.add hrem_zero.memWeakSchatten, ?_, ?_, hvol_sph⟩
  · rw [hT_eq, limsupWeakSchatten_add_of_memWeakSchattenZero T_cut hrem_zero, hcut_sup]
  · rw [hT_eq, liminfWeakSchatten_add_of_memWeakSchattenZero T_cut hrem_zero, hcut_inf]

end GlobalHelpers

end Lp

end MeasureTheory
