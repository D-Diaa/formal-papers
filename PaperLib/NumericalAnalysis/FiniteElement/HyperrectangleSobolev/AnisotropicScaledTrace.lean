module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.AnisotropicTrace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Scaled Anisotropic Rectangle Trace Error Estimates

Extends the reference-square trace estimates of `FiniteElement.AnisotropicTrace` to arbitrary
nondegenerate planar open rectangles `openBox a b` via diagonal affine scaling along
`boxAffineMap a b`.

## Main declarations
- `FiniteElement.setIntegral_Ioo_boxSideEmbed_eq_mul_zero_one`,
  `FiniteElement.iteratedCoordDeriv_partialDeriv_comp_boxAffineMap`,
  `FiniteElement.norm_value_zero_wkpPartialDerivList_head_replicate_pullback`
- `FiniteElement.exists_smooth_openBox_coordPolyProj_trace_sq_le`,
  `FiniteElement.exists_smooth_openBox_coordPolyProj_tangentialDeriv_sq_le`,
  `FiniteElement.exists_smooth_openBox_coordPolyProj_normalDeriv_sq_le`
- `FiniteElement.exists_openBox_coordPolyProj_trace_sq_le`,
  `FiniteElement.exists_openBox_coordPolyProj_trace_le`,
  `FiniteElement.exists_openBox_coordPolyProj_tangentialDeriv_sq_le`,
  `FiniteElement.exists_openBox_coordPolyProj_tangentialDeriv_le`,
  `FiniteElement.exists_openBox_coordPolyProj_normalDeriv_sq_le`,
  `FiniteElement.exists_openBox_coordPolyProj_normalDeriv_le`
- `FiniteElement.exists_contDiff_openBox_coordPolyProj_trace_sq_le`,
  `FiniteElement.exists_contDiff_openBox_coordPolyProj_tangentialDeriv_sq_le`,
  `FiniteElement.exists_contDiff_openBox_coordPolyProj_normalDeriv_sq_le`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

namespace FiniteElement

/-! ### Part 1: Affine Boundary Scaling & Mixed-Derivative Pullback Helpers -/

section ScalingHelpers

private theorem boxAffineMap_boxSideEmbed (a b : Fin 2 → ℝ) (dir : Fin 2) (upper : Bool)
    (s : ℝ) :
    boxAffineMap a b (boxSideEmbed 0 1 dir upper s) =
      boxSideEmbed a b dir upper (a dir + (b dir - a dir) * s) := by
  ext i
  fin_cases dir <;> fin_cases i <;> cases upper <;> simp [boxAffineMap_apply]

/-- Affine change of variables along the `(dir, upper)` boundary segment of `openBox a b`. -/
theorem setIntegral_Ioo_boxSideEmbed_eq_mul_zero_one {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) (G : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ t in Ioo (a dir) (b dir), G (boxSideEmbed a b dir upper t) =
      (b dir - a dir) *
        ∫ s in Ioo (0 : ℝ) 1, G (boxAffineMap a b (boxSideEmbed 0 1 dir upper s)) := by
  have h1 :
      ∫ t in Ioo (a dir) (b dir), G (boxSideEmbed a b dir upper t) =
        ∫ t in (a dir)..(b dir), G (boxSideEmbed a b dir upper t) := by
    rw [intervalIntegral.integral_of_le (hab dir).le, integral_Ioc_eq_integral_Ioo]
  have h2 :
      ∫ s in Ioo (0 : ℝ) 1, G (boxAffineMap a b (boxSideEmbed 0 1 dir upper s)) =
        ∫ s in (0 : ℝ)..1, G (boxSideEmbed a b dir upper (a dir + (b dir - a dir) * s)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [boxAffineMap_boxSideEmbed]
  rw [h1, h2, ← smul_eq_mul]
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
    (intervalIntegral.smul_integral_comp_add_mul
      (f := fun t ↦ G (boxSideEmbed a b dir upper t)) (b dir - a dir) (a dir)
      (a := (0 : ℝ)) (b := 1)).symm

private theorem contDiff_boxAffineMap {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    ContDiff ℝ (⊤ : ℕ∞) (boxAffineMap a b) :=
  (show (boxAffineMap a b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a from
    funext (boxAffineMap_eq_boxLinearEquiv_add hab)) ▸
    (boxLinearEquiv hab).contDiff.add contDiff_const

private theorem iteratedCoordDeriv_const_mul (dir : Fin 2) :
    ∀ (r : ℕ) (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : EuclideanSpace ℝ (Fin 2),
        iteratedCoordDeriv dir r (fun z ↦ c * f z) x = c * iteratedCoordDeriv dir r f x
  | 0, _, _, _, _ => by simp only [iteratedCoordDeriv_zero]
  | r + 1, c, f, hf, x => by
      have hfun : iteratedCoordDeriv dir r (fun z ↦ c * f z) =
          fun z ↦ c • iteratedCoordDeriv dir r f z :=
        funext fun z ↦ by
          simpa only [smul_eq_mul] using iteratedCoordDeriv_const_mul dir r c hf z
      have hdiff : DifferentiableAt ℝ (iteratedCoordDeriv dir r f) x :=
        ((contDiff_iteratedCoordDeriv dir r hf).differentiable (by simp)) x
      rw [iteratedCoordDeriv_succ, hfun, PaperLib.Analysis.PDE.partialDeriv_const_smul dir _ hdiff,
        smul_eq_mul, iteratedCoordDeriv_succ]

/-- Mixed coordinate-derivative chain rule under precomposition with `boxAffineMap a b`. -/
theorem iteratedCoordDeriv_partialDeriv_comp_boxAffineMap {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (d₁ d₂ : Fin 2) (r : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedCoordDeriv d₂ r
        (PaperLib.Analysis.PDE.partialDeriv d₁ (fun z ↦ g (boxAffineMap a b z))) x =
      (b d₁ - a d₁) * (b d₂ - a d₂) ^ r *
        iteratedCoordDeriv d₂ r (PaperLib.Analysis.PDE.partialDeriv d₁ g) (boxAffineMap a b x) := by
  have hfun : PaperLib.Analysis.PDE.partialDeriv d₁ (fun z ↦ g (boxAffineMap a b z)) =
      fun z ↦ (b d₁ - a d₁) * PaperLib.Analysis.PDE.partialDeriv d₁ g (boxAffineMap a b z) :=
    funext fun z ↦ partialDeriv_comp_boxAffineMap hab (hg.differentiable (by simp)) d₁ z
  have hg₁ : ContDiff ℝ (⊤ : ℕ∞) (PaperLib.Analysis.PDE.partialDeriv d₁ g) :=
    PaperLib.Analysis.PDE.ContDiff.partialDeriv hg (by simp) d₁
  have hg₁c : ContDiff ℝ (⊤ : ℕ∞)
      (fun z ↦ PaperLib.Analysis.PDE.partialDeriv d₁ g (boxAffineMap a b z)) :=
    hg₁.comp (contDiff_boxAffineMap hab)
  rw [hfun, iteratedCoordDeriv_const_mul d₂ r (b d₁ - a d₁) hg₁c x,
    iteratedCoordDeriv_comp_boxAffineMap hab d₂ r hg₁ x, mul_assoc]

private theorem norm_lp_sq_eq_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℝ (2 : ℝ≥0∞) μ) {g : α → ℝ} (hg : (w : α → ℝ) =ᵐ[μ] g) :
    ‖w‖ ^ 2 = ∫ y, (g y) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (hg.mono fun y hy ↦ by
    dsimp only; rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

private theorem ae_pullback_openBox {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : φ₁ =ᵐ[volume.restrict (openBox a b)] φ₂) :
    (fun x ↦ φ₁ (boxAffineMap a b x)) =ᵐ[volume.restrict
      (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _)]
      (fun x ↦ φ₂ (boxAffineMap a b x)) := by
  have hfun : ∀ x, boxLinearEquiv hab x + WithLp.toLp 2 a = boxAffineMap a b x := fun x ↦
    (boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hqmp := qmp_affine_restrict (boxLinearEquiv hab) (WithLp.toLp 2 a)
    (U := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (V := openBox a b)
    (by rw [show (fun x ↦ boxLinearEquiv hab x + WithLp.toLp 2 a) = boxAffineMap a b from
      funext hfun, preimage_boxAffineMap_openBox hab])
  filter_upwards [hqmp.ae hφ] with x hx
  change φ₁ (boxLinearEquiv hab x + WithLp.toLp 2 a) =
    φ₂ (boxLinearEquiv hab x + WithLp.toLp 2 a) at hx
  rwa [hfun x] at hx

private theorem pullback_sub_ae {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (m : ℕ)
    {u₁ u₂ : TauCeti.Wkp volume (openBox a b) 2 m}
    {w₁ w₂ : TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 m}
    (h₁ : (TauCeti.Wkp.value m w₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _)]
      fun x ↦ TauCeti.Wkp.value m u₁ (boxAffineMap a b x))
    (h₂ : (TauCeti.Wkp.value m w₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _)]
      fun x ↦ TauCeti.Wkp.value m u₂ (boxAffineMap a b x)) :
    (TauCeti.Wkp.value m (w₁ - w₂) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _)]
      fun x ↦ TauCeti.Wkp.value m (u₁ - u₂) (boxAffineMap a b x) := by
  have hsub {U : Opens (EuclideanSpace ℝ (Fin 2))} (x₁ x₂ : TauCeti.Wkp volume U 2 m) :
      (TauCeti.Wkp.value m (x₁ - x₂) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict U] fun x ↦ TauCeti.Wkp.value m x₁ x - TauCeti.Wkp.value m x₂ x :=
    (show TauCeti.Wkp.value m (x₁ - x₂) = TauCeti.Wkp.value m x₁ - TauCeti.Wkp.value m x₂ by
      simpa only [← TauCeti.Wkp.valueL_apply] using
        map_sub (TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := (2 : ℝ≥0∞)) m) x₁ x₂) ▸
      Lp.coeFn_sub (TauCeti.Wkp.value m x₁) (TauCeti.Wkp.value m x₂)
  filter_upwards [hsub w₁ w₂, h₁, h₂, ae_pullback_openBox hab (hsub u₁ u₂)] with x ha hb hc hd
  rw [ha, hb, hc, hd]

/-- Anisotropic scaling identity for
  `‖TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate r d₂) 0 ...)‖`
  under affine pullback along `boxAffineMap a b` in `ℝ²`. -/
theorem norm_value_zero_wkpPartialDerivList_head_replicate_pullback {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (d₁ d₂ : Fin 2) {r m : ℕ} (hr : r + 1 ≤ m)
    (u : TauCeti.Wkp volume (openBox a b) 2 m)
    (w : TauCeti.Wkp volume (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) 2 m)
    (hw : (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _)]
      fun x ↦ TauCeti.Wkp.value m u (boxAffineMap a b x)) :
    ‖TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate r d₂) 0
        (lowerOrderN (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (by simp; omega) w))‖ =
      (b d₁ - a d₁) * (b d₂ - a d₂) ^ r * ((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ)) *
        ‖TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate r d₂) 0
          (lowerOrderN (openBox a b) (by simp; omega) u))‖ := by
  let Q := openBox a b
  let Q₀ := openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
  have hlen : 0 + (d₁ :: List.replicate r d₂).length ≤ m := by simp; omega
  have hsmooth (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
      ‖TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate r d₂) 0
          (lowerOrderN Q₀ hlen (smoothToWkp Q₀ (isBounded_openBox 0 1) m
            (fun x ↦ g (boxAffineMap a b x)) (hg.comp (contDiff_boxAffineMap hab)))))‖ =
        (b d₁ - a d₁) * (b d₂ - a d₂) ^ r * ((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ)) *
          ‖TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate r d₂) 0
            (lowerOrderN Q hlen (smoothToWkp Q (isBounded_openBox a b) m g hg)))‖ := by
    have hJ : 0 < (b 0 - a 0) * (b 1 - a 1) :=
      mul_pos (sub_pos.mpr (hab 0)) (sub_pos.mpr (hab 1))
    refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
      (sub_pos.mpr (hab d₁)).le (pow_nonneg (sub_pos.mpr (hab d₂)).le r))
      (Real.rpow_nonneg hJ.le _)) (norm_nonneg _)) two_ne_zero).mp ?_
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g (boxAffineMap a b x)) :=
      hg.comp (contDiff_boxAffineMap hab)
    have hQ₀_ae := value_wkpPartialDerivList_head_replicate_ae_of_contDiffOn d₁ d₂ r
      (smoothToWkp Q₀ (isBounded_openBox 0 1) _ _ hf_cd) (hf_cd.of_le (by simp)).contDiffOn
      (value_smoothToWkp_ae Q₀ (isBounded_openBox 0 1) _ _ hf_cd)
    have hQ_ae := value_wkpPartialDerivList_head_replicate_ae_of_contDiffOn d₁ d₂ r
      (smoothToWkp Q (isBounded_openBox a b) _ g hg) (hg.of_le (by simp)).contDiffOn
      (value_smoothToWkp_ae Q (isBounded_openBox a b) _ g hg)
    dsimp only [Q₀] at hQ₀_ae
    dsimp only [Q] at hQ_ae
    rw [lowerOrderN_smoothToWkp (isBounded_openBox 0 1),
      lowerOrderN_smoothToWkp (isBounded_openBox a b), mul_pow, mul_pow,
      norm_lp_sq_eq_of_ae _ hQ₀_ae, norm_lp_sq_eq_of_ae _ hQ_ae,
      setIntegral_openBox_eq_mul_zero_one hab
        (fun y ↦ (iteratedCoordDeriv d₂ r (PaperLib.Analysis.PDE.partialDeriv d₁ g) y) ^ 2),
      Fin.prod_univ_two, ← Real.rpow_natCast (((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hJ.le, show (-(1 / 2 : ℝ) * (2 : ℕ)) = (-1 : ℝ) from by norm_num,
      Real.rpow_neg_one]
    simp_rw [iteratedCoordDeriv_partialDeriv_comp_boxAffineMap hab d₁ d₂ r hg, mul_pow]
    rw [integral_const_mul]
    field_simp [(sub_pos.mpr (hab 0)).ne', (sub_pos.mpr (hab 1)).ne']
  obtain ⟨useq, gseq, hgseq, huseq_ae, huseq_lim⟩ := exists_smooth_openBox_approximation hab m u
  obtain ⟨_, _, hnorm_w⟩ := exists_pullback_norm_le_openBox two_pos hab m
  let wseq := fun j ↦ smoothToWkp Q₀ (isBounded_openBox 0 1) m
    (fun x ↦ gseq j (boxAffineMap a b x)) ((hgseq j).comp (contDiff_boxAffineMap hab))
  have hwseq_lim : Filter.Tendsto wseq Filter.atTop (nhds w) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦
      hnorm_w (useq j - u) (wseq j - w) (pullback_sub_ae hab m (by
        filter_upwards [value_smoothToWkp_ae Q₀ (isBounded_openBox 0 1) m _ _,
          ae_pullback_openBox hab (huseq_ae j)] with x h1 h2; rw [h1, h2]) hw))
      (by simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp huseq_lim)))
  let c : ℝ := (b d₁ - a d₁) * (b d₂ - a d₂) ^ r * ((b 0 - a 0) * (b 1 - a 1)) ^ (-(1 / 2 : ℝ))
  let L (U : Opens _) :=
    (TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := (2 : ℝ≥0∞)) 0).comp
      ((wkpPartialDerivListL (d₁ :: List.replicate r d₂) 0).comp
        (lowerOrderNL U (k := 0 + (d₁ :: List.replicate r d₂).length) (m := m) hlen))
  have hL_eq {U : Opens _} (z : TauCeti.Wkp volume U 2 m) :
      L U z = TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate r d₂) 0
        (lowerOrderN U hlen z)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.Wkp.valueL_apply, wkpPartialDerivListL_apply, ← lowerOrderN_def]
  have hres := tendsto_nhds_unique (((L Q₀).continuous.norm.tendsto w).comp hwseq_lim)
    (((tendsto_const_nhds (x := c)).mul (((L Q).continuous.norm.tendsto u).comp huseq_lim)).congr
      fun j ↦ by
        dsimp only [Function.comp_apply]
        have hu_eq := TauCeti.Wkp.ext m (Lp.ext ((huseq_ae j).trans
          (value_smoothToWkp_ae Q (isBounded_openBox a b) m (gseq j) (hgseq j)).symm))
        rw [hL_eq (useq j), hL_eq (wseq j), hu_eq]
        exact (hsmooth (gseq j) (hgseq j)).symm)
  rw [hL_eq w, hL_eq u] at hres
  exact hres

end ScalingHelpers

/-! ### Part 2: Scaled Smooth `(I1)`–`(I3)` Trace Error Bounds on `openBox a b` -/

section ScaledSmoothTrace

private theorem prod_sub_eq_dir_mul_other (a b : Fin 2 → ℝ) (dir : Fin 2) :
    (b 0 - a 0) * (b 1 - a 1) = (b dir - a dir) * (b (finTwoOther dir) - a (finTwoOther dir)) := by
  fin_cases dir
  · simp [finTwoOther_zero]
  · simp [finTwoOther_one]; ring

private theorem coordPolyProj_smoothToWkp_comp_boxAffineMap {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (k : ℕ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ x, (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0
        (smoothToWkp (openBox a b) (isBounded_openBox a b) 0 g hg))).1 (boxAffineMap a b x) =
      (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
        (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
          (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (isBounded_openBox 0 1) 0
          (fun z ↦ g (boxAffineMap a b z)) (hg.comp (contDiff_boxAffineMap hab))))).1 x := by
  refine coordPolyProj_comp_boxAffineMap hab (fun _ ↦ k) _ _ ?_
  filter_upwards [value_smoothToWkp_ae (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ))
      (isBounded_openBox 0 1) 0 (fun z ↦ g (boxAffineMap a b z))
      (hg.comp (contDiff_boxAffineMap hab)),
    ae_pullback_openBox hab (value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) 0 g hg)]
    with x h1 h2
  rw [h1, h2]

private theorem setIntegral_openBox_zero_one_iteratedCoordDeriv_comp_sq {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (d : Fin 2) (m : ℕ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
        (iteratedCoordDeriv d m (fun z ↦ g (boxAffineMap a b z)) x) ^ 2 =
      (b d - a d) ^ (2 * m) * ((b 0 - a 0) * (b 1 - a 1))⁻¹ *
        ∫ y in (openBox a b : Set _), (iteratedCoordDeriv d m g y) ^ 2 := by
  have hs := setIntegral_openBox_eq_mul_zero_one hab (fun y ↦ (iteratedCoordDeriv d m g y) ^ 2)
  rw [Fin.prod_univ_two] at hs
  simp_rw [iteratedCoordDeriv_comp_boxAffineMap hab d m hg, mul_pow]
  rw [integral_const_mul, ← pow_mul, mul_comm m 2, hs]
  have h0 : b 0 - a 0 ≠ 0 := (sub_pos.mpr (hab 0)).ne'
  have h1 : b 1 - a 1 ≠ 0 := (sub_pos.mpr (hab 1)).ne'
  field_simp [h0, h1]

private theorem setIntegral_openBox_zero_one_iteratedCoordDeriv_partialDeriv_comp_sq
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (d₁ d₂ : Fin 2) (r : ℕ)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ x in (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set _),
        (iteratedCoordDeriv d₂ r
          (PaperLib.Analysis.PDE.partialDeriv d₁ (fun z ↦ g (boxAffineMap a b z))) x) ^ 2 =
      (b d₁ - a d₁) ^ 2 * (b d₂ - a d₂) ^ (2 * r) * ((b 0 - a 0) * (b 1 - a 1))⁻¹ *
        ∫ y in (openBox a b : Set _),
          (iteratedCoordDeriv d₂ r (PaperLib.Analysis.PDE.partialDeriv d₁ g) y) ^ 2 := by
  have hs := setIntegral_openBox_eq_mul_zero_one hab
    (fun y ↦ (iteratedCoordDeriv d₂ r (PaperLib.Analysis.PDE.partialDeriv d₁ g) y) ^ 2)
  rw [Fin.prod_univ_two] at hs
  simp_rw [iteratedCoordDeriv_partialDeriv_comp_boxAffineMap hab d₁ d₂ r hg, mul_pow]
  rw [integral_const_mul, ← pow_mul, mul_comm r 2, hs]
  have h0 : b 0 - a 0 ≠ 0 := (sub_pos.mpr (hab 0)).ne'
  have h1 : b 1 - a 1 ≠ 0 := (sub_pos.mpr (hab 1)).ne'
  field_simp [h0, h1]

private theorem setIntegral_Ioo_boxSideEmbed_smooth_sub_proj_sq {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (k : ℕ) (dir : Fin 2) (upper : Bool)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ t in Ioo (a dir) (b dir), (g (boxSideEmbed a b dir upper t) -
        (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
          (openBox a b) (isBounded_openBox a b) 0 g hg))).1
            (boxSideEmbed a b dir upper t)) ^ 2 =
      (b dir - a dir) * ∫ s in Ioo (0 : ℝ) 1,
        (g (boxAffineMap a b (boxSideEmbed 0 1 dir upper s)) -
          (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
            (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
              (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (isBounded_openBox 0 1) 0
              (fun z ↦ g (boxAffineMap a b z))
              (hg.comp (contDiff_boxAffineMap hab))))).1
            (boxSideEmbed 0 1 dir upper s)) ^ 2 := by
  let Pg := (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
    (openBox a b) (isBounded_openBox a b) 0 g hg))).1
  rw [setIntegral_Ioo_boxSideEmbed_eq_mul_zero_one hab dir upper (fun y ↦ (g y - Pg y) ^ 2)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    dsimp only [Pg]
    rw [coordPolyProj_smoothToWkp_comp_boxAffineMap hab k g hg]

private theorem setIntegral_Ioo_boxSideEmbed_smooth_partialDeriv_sub_proj_sq {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (k : ℕ) (dir d : Fin 2) (upper : Bool)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ t in Ioo (a dir) (b dir), (PaperLib.Analysis.PDE.partialDeriv d (fun y ↦ g y -
        (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
          (openBox a b) (isBounded_openBox a b) 0 g hg))).1 y)
        (boxSideEmbed a b dir upper t)) ^ 2 =
      (b dir - a dir) * ((b d - a d)⁻¹) ^ 2 * ∫ s in Ioo (0 : ℝ) 1,
        (PaperLib.Analysis.PDE.partialDeriv d (fun z ↦ g (boxAffineMap a b z) -
          (coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ)) (fun _ ↦ zero_lt_one)
            (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
              (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (isBounded_openBox 0 1) 0
              (fun z ↦ g (boxAffineMap a b z))
              (hg.comp (contDiff_boxAffineMap hab))))).1 z)
          (boxSideEmbed 0 1 dir upper s)) ^ 2 := by
  let qg := coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
    (openBox a b) (isBounded_openBox a b) 0 g hg))
  let qf := coordPolyProj (a := (0 : Fin 2 → ℝ)) (b := (1 : Fin 2 → ℝ))
    (fun _ ↦ zero_lt_one) (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
      (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)) (isBounded_openBox 0 1) 0
      (fun z ↦ g (boxAffineMap a b z)) (hg.comp (contDiff_boxAffineMap hab))))
  have hdiff_gp : Differentiable ℝ (fun y ↦ g y - qg.1 y) :=
    (hg.sub (contDiff_of_mem_coordPolySubmodule qg.2)).differentiable (by simp)
  rw [setIntegral_Ioo_boxSideEmbed_eq_mul_zero_one hab dir upper
    (fun y ↦ (PaperLib.Analysis.PDE.partialDeriv d (fun z ↦ g z - qg.1 z) y) ^ 2)]
  have hcongr :
      ∫ s in Ioo (0 : ℝ) 1, (PaperLib.Analysis.PDE.partialDeriv d (fun z ↦ g (boxAffineMap a b z) -
        qf.1 z)
          (boxSideEmbed 0 1 dir upper s)) ^ 2 =
        (b d - a d) ^ 2 * ∫ s in Ioo (0 : ℝ) 1, (PaperLib.Analysis.PDE.partialDeriv d (fun y ↦ g y -
          qg.1 y)
          (boxAffineMap a b (boxSideEmbed 0 1 dir upper s))) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    have hpd := partialDeriv_comp_boxAffineMap hab hdiff_gp d (boxSideEmbed 0 1 dir upper s)
    rw [show (fun z ↦ g (boxAffineMap a b z) - qg.1 (boxAffineMap a b z)) =
        fun z ↦ g (boxAffineMap a b z) - qf.1 z from funext fun z ↦ by
      dsimp only [qg, qf]
      rw [coordPolyProj_smoothToWkp_comp_boxAffineMap hab k g hg]] at hpd
    rw [hpd, mul_pow]
  have hd : b d - a d ≠ 0 := (sub_pos.mpr (hab d)).ne'
  rw [hcongr]
  change (b dir - a dir) * _ = _
  field_simp [hd]

private theorem scaled_three_term_le {scale L L₀ C a₁ a₁' A₁ a₂ a₂' A₂ a₃ a₃' A₃ : ℝ}
    (hs : 0 ≤ scale) (hL : L = scale * L₀)
    (hunit : L₀ ≤ C * (a₁ * A₁ + a₂ * A₂ + a₃ * A₃))
    (ha₁ : scale * a₁ = a₁') (ha₂ : scale * a₂ = a₂') (ha₃ : scale * a₃ = a₃') :
    L ≤ C * (a₁' * A₁ + a₂' * A₂ + a₃' * A₃) := by
  calc L = scale * L₀ := hL
    _ ≤ scale * (C * (a₁ * A₁ + a₂ * A₂ + a₃ * A₃)) := mul_le_mul_of_nonneg_left hunit hs
    _ = C * ((scale * a₁) * A₁ + (scale * a₂) * A₂ + (scale * a₃) * A₃) := by ring
    _ = C * (a₁' * A₁ + a₂' * A₂ + a₃' * A₃) := by rw [ha₁, ha₂, ha₃]

private theorem scaled_two_term_le {scale L L₀ C a₁ a₁' A₁ a₂ a₂' A₂ : ℝ}
    (hs : 0 ≤ scale) (hL : L = scale * L₀)
    (hunit : L₀ ≤ C * (a₁ * A₁ + a₂ * A₂))
    (ha₁ : scale * a₁ = a₁') (ha₂ : scale * a₂ = a₂') :
    L ≤ C * (a₁' * A₁ + a₂' * A₂) := by
  simpa only [zero_mul, add_zero] using
    scaled_three_term_le (a₃ := 0) (a₃' := 0) (A₃ := 0) hs hL
      (by simpa only [zero_mul, add_zero] using hunit) ha₁ ha₂ (mul_zero scale)

/-- Scaled smooth `(I1)` function trace error bound on `openBox a b` (`1 ≤ m ≤ k + 1`). -/
theorem exists_smooth_openBox_coordPolyProj_trace_sq_le (k m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ t in Ioo (a dir) (b dir),
          (g (boxSideEmbed a b dir upper t) -
            (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
              (openBox a b) (isBounded_openBox a b) 0 g hg))).1
                (boxSideEmbed a b dir upper t)) ^ 2 ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 1) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv (finTwoOther dir) m g y) ^ 2) +
          (b dir - a dir) ^ (2 * m) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            (∫ y in (openBox a b : Set _), (iteratedCoordDeriv dir m g y) ^ 2) +
          (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir)) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv dir (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) g) y) ^ 2)) := by
  obtain ⟨C, hC, hunit⟩ := exists_unitSquare_coordPolyProj_trace_sq_le k m hm1 hmk
  refine ⟨C, hC, fun {a b} hab dir upper g hg ↦ ?_⟩
  have hstep := hunit dir upper (fun z ↦ g (boxAffineMap a b z))
    (hg.comp (contDiff_boxAffineMap hab))
  rw [setIntegral_openBox_zero_one_iteratedCoordDeriv_comp_sq hab (finTwoOther dir) m hg,
    setIntegral_openBox_zero_one_iteratedCoordDeriv_comp_sq hab dir m hg,
    setIntegral_openBox_zero_one_iteratedCoordDeriv_partialDeriv_comp_sq
      hab (finTwoOther dir) dir (m - 1) hg,
    prod_sub_eq_dir_mul_other a b dir] at hstep
  refine scaled_three_term_le (sub_pos.mpr (hab dir)).le
    (setIntegral_Ioo_boxSideEmbed_smooth_sub_proj_sq hab k dir upper hg) hstep ?_ ?_ ?_
  · have hpow : (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m) =
        (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 1) *
          (b (finTwoOther dir) - a (finTwoOther dir)) := by
      rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
    rw [hpow]
    field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']
  · field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']
  · rw [show 2 * (m - 1) = 2 * m - 2 by omega]
    field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']

/-- Scaled smooth `(I2)` tangential derivative trace error bound on `openBox a b`
  (`2 ≤ m ≤ k + 1`). -/
theorem exists_smooth_openBox_coordPolyProj_tangentialDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ t in Ioo (a dir) (b dir),
          (PaperLib.Analysis.PDE.partialDeriv dir (fun y ↦ g y -
            (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
              (openBox a b) (isBounded_openBox a b) 0 g hg))).1 y)
            (boxSideEmbed a b dir upper t)) ^ 2 ≤
        C * ((b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            (∫ y in (openBox a b : Set _), (iteratedCoordDeriv dir m g y) ^ 2) +
          (b dir - a dir) ^ (2 * m - 4) * (b (finTwoOther dir) - a (finTwoOther dir)) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv dir (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) g) y) ^ 2) +
          (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv (finTwoOther dir) (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv dir g) y) ^ 2)) := by
  obtain ⟨C, hC, hunit⟩ := exists_unitSquare_coordPolyProj_tangentialDeriv_sq_le k m hm2 hmk
  refine ⟨C, hC, fun {a b} hab dir upper g hg ↦ ?_⟩
  have hstep := hunit dir upper (fun z ↦ g (boxAffineMap a b z))
    (hg.comp (contDiff_boxAffineMap hab))
  rw [setIntegral_openBox_zero_one_iteratedCoordDeriv_comp_sq hab dir m hg,
    setIntegral_openBox_zero_one_iteratedCoordDeriv_partialDeriv_comp_sq
      hab (finTwoOther dir) dir (m - 1) hg,
    setIntegral_openBox_zero_one_iteratedCoordDeriv_partialDeriv_comp_sq
      hab dir (finTwoOther dir) (m - 1) hg,
    prod_sub_eq_dir_mul_other a b dir] at hstep
  refine scaled_three_term_le (mul_nonneg (sub_pos.mpr (hab dir)).le (sq_nonneg _))
    (setIntegral_Ioo_boxSideEmbed_smooth_partialDeriv_sub_proj_sq hab k dir dir upper hg)
    hstep ?_ ?_ ?_
  · have hpow : (b dir - a dir) ^ (2 * m) =
        (b dir - a dir) ^ (2 * m - 2) * (b dir - a dir) ^ 2 := by
      rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega]
    rw [hpow]
    field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']
  · have hpow : (b dir - a dir) ^ (2 * (m - 1)) =
        (b dir - a dir) ^ (2 * m - 4) * (b dir - a dir) ^ 2 := by
      rw [← pow_add, show 2 * m - 4 + 2 = 2 * (m - 1) by omega]
    rw [hpow]
    field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']
  · have hpow : (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * (m - 1)) =
        (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
          (b (finTwoOther dir) - a (finTwoOther dir)) := by
      rw [← pow_succ, show 2 * m - 3 + 1 = 2 * (m - 1) by omega]
    rw [hpow]
    field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']

/-- Scaled smooth `(I3)` normal derivative trace error bound on `openBox a b`
  (`2 ≤ m ≤ k + 1`). -/
theorem exists_smooth_openBox_coordPolyProj_normalDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ∫ t in Ioo (a dir) (b dir),
          (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) (fun y ↦ g y -
            (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
              (openBox a b) (isBounded_openBox a b) 0 g hg))).1 y)
            (boxSideEmbed a b dir upper t)) ^ 2 ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv (finTwoOther dir) m g y) ^ 2) +
          (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv dir (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) g) y) ^ 2)) := by
  obtain ⟨C, hC, hunit⟩ := exists_unitSquare_coordPolyProj_normalDeriv_sq_le k m hm2 hmk
  refine ⟨C, hC, fun {a b} hab dir upper g hg ↦ ?_⟩
  have hstep := hunit dir upper (fun z ↦ g (boxAffineMap a b z))
    (hg.comp (contDiff_boxAffineMap hab))
  rw [setIntegral_openBox_zero_one_iteratedCoordDeriv_comp_sq hab (finTwoOther dir) m hg,
    setIntegral_openBox_zero_one_iteratedCoordDeriv_partialDeriv_comp_sq
      hab (finTwoOther dir) dir (m - 1) hg,
    prod_sub_eq_dir_mul_other a b dir] at hstep
  refine scaled_two_term_le (mul_nonneg (sub_pos.mpr (hab dir)).le (sq_nonneg _))
    (setIntegral_Ioo_boxSideEmbed_smooth_partialDeriv_sub_proj_sq
      hab k dir (finTwoOther dir) upper hg)
    hstep ?_ ?_
  · have hpow : (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m) =
        (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
          (b (finTwoOther dir) - a (finTwoOther dir)) ^ 3 := by
      rw [← pow_add, show 2 * m - 3 + 3 = 2 * m by omega]
    rw [hpow]
    field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']
  · rw [show 2 * (m - 1) = 2 * m - 2 by omega]
    field_simp [(sub_pos.mpr (hab dir)).ne', (sub_pos.mpr (hab (finTwoOther dir))).ne']

end ScaledSmoothTrace

/-! ### Part 3: Scaled `W^{m, 2}(openBox a b)` Lemma 4.3 `(I1)`–`(I3)` Trace Error Bounds -/

section ScaledSobolevTrace

private def polyProjWkpL {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (k m m₀ : ℕ) :
    TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] TauCeti.Wkp volume (openBox a b) 2 m₀ :=
  let projSub :
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
        coordPolyLpSubmodule a b (fun _ ↦ k) :=
    (coordPolyLpProj a b (fun _ ↦ k)).codRestrict (coordPolyLpSubmodule a b (fun _ ↦ k))
      (coordPolyLpProj_mem a b (fun _ ↦ k))
  let toWkp : coordPolyLpSubmodule a b (fun _ ↦ k) →L[ℝ]
      TauCeti.Wkp volume (openBox a b) 2 m₀ :=
    ((polyToWkpLM (openBox a b) (isBounded_openBox a b) m₀ (fun _ ↦ k)).comp
      (coordPolyLpEquiv hab (fun _ ↦ k)).symm.toLinearMap).toContinuousLinearMap
  toWkp.comp
    (projSub.comp (TauCeti.Wkp.valueL (mu := volume) (Omega := openBox a b) (p := (2 : ℝ≥0∞)) m))

private theorem polyProjWkpL_apply {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (k m m₀ : ℕ)
    (u : TauCeti.Wkp volume (openBox a b) 2 m) :
    polyProjWkpL hab k m m₀ u =
      polyToWkp (openBox a b) (isBounded_openBox a b) m₀
        (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m u)) := by
  change polyToWkpLM (openBox a b) (isBounded_openBox a b) m₀ (fun _ ↦ k)
      ((coordPolyLpEquiv hab (fun _ ↦ k)).symm
        ((coordPolyLpProj a b (fun _ ↦ k)).codRestrict (coordPolyLpSubmodule a b (fun _ ↦ k))
          (coordPolyLpProj_mem a b (fun _ ↦ k)) (TauCeti.Wkp.valueL (mu := volume)
            (Omega := openBox a b) (p := (2 : ℝ≥0∞)) m u))) = _
  rw [polyToWkpLM_apply, TauCeti.Wkp.valueL_apply]
  congr 1
  apply coordPolyLpMap_injective hab (fun _ ↦ k)
  rw [coordPolyLpMap_coordPolyLpEquiv_symm, ContinuousLinearMap.coe_codRestrict_apply,
    coordPolyLpMap_coordPolyProj]

private theorem wkp_value_lower_sub_poly_ae {a b : Fin 2 → ℝ} (k : ℕ) {m : ℕ} (hkm : k ≤ m)
    {u : TauCeti.Wkp volume (openBox a b) 2 m} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] f)
    {p : Fin 2 → ℕ} (q : coordPolySubmodule p) :
    (TauCeti.Wkp.value k (lowerOrderN (openBox a b) hkm u -
        polyToWkp (openBox a b) (isBounded_openBox a b) k q) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] fun y ↦ f y - q.1 y := by
  have hsub : TauCeti.Wkp.value k (lowerOrderN (openBox a b) hkm u -
      polyToWkp (openBox a b) (isBounded_openBox a b) k q) =
      TauCeti.Wkp.value k (lowerOrderN (openBox a b) hkm u) -
        TauCeti.Wkp.value k (polyToWkp (openBox a b) (isBounded_openBox a b) k q) := by
    simpa only [← TauCeti.Wkp.valueL_apply] using map_sub
      (TauCeti.Wkp.valueL (mu := volume) (Omega := openBox a b) (p := (2 : ℝ≥0∞)) k)
      (lowerOrderN (openBox a b) hkm u)
      (polyToWkp (openBox a b) (isBounded_openBox a b) k q)
  rw [hsub]
  filter_upwards [Lp.coeFn_sub
      (TauCeti.Wkp.value k (lowerOrderN (openBox a b) hkm u))
      (TauCeti.Wkp.value k (polyToWkp (openBox a b) (isBounded_openBox a b) k q)),
    (show (TauCeti.Wkp.value k (lowerOrderN (openBox a b) hkm u) : _ → ℝ)
        =ᵐ[volume.restrict (openBox a b)] f by rw [value_lowerOrderN]; exact hu),
    value_polyToWkp_ae (openBox a b) (isBounded_openBox a b) k q] with y hy h1 h2
  rw [hy, Pi.sub_apply, h1, h2]

private theorem wkp_value_one_lower_sub_poly_ae {a b : Fin 2 → ℝ}
    {m : ℕ} (hm1 : 1 ≤ m) {u : TauCeti.Wkp volume (openBox a b) 2 m}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] f)
    {p : Fin 2 → ℕ} (q : coordPolySubmodule p) :
    TauCeti.W1p.value (lowerOrderN (openBox a b) (by omega : 1 ≤ m) u -
        polyToWkp (openBox a b) (isBounded_openBox a b) 1 q)
      =ᵐ[volume.restrict (openBox a b)] fun y ↦ f y - q.1 y := by
  rw [← TauCeti.Wkp.value_one]
  exact wkp_value_lower_sub_poly_ae 1 hm1 hu q

private theorem wkp_value_one_partialDeriv_lower_sub_poly_ae {a b : Fin 2 → ℝ}
    {m : ℕ} (hm2 : 2 ≤ m) (d : Fin 2) {u : TauCeti.Wkp volume (openBox a b) 2 m}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ (m : ℕ) f)
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] f)
    {p : Fin 2 → ℕ} (q : coordPolySubmodule p) :
    TauCeti.W1p.value (wkpPartialDeriv d 1 (lowerOrderN (openBox a b) (by omega : 2 ≤ m) u -
        polyToWkp (openBox a b) (isBounded_openBox a b) 2 q))
      =ᵐ[volume.restrict (openBox a b)]
      PaperLib.Analysis.PDE.partialDeriv d (fun y ↦ f y - q.1 y) := by
  have hae2 : (TauCeti.Wkp.value (1 + 1) (lowerOrderN (openBox a b) (by omega : 2 ≤ m) u -
        polyToWkp (openBox a b) (isBounded_openBox a b) 2 q) : _ → ℝ)
      =ᵐ[volume.restrict (openBox a b)] fun y ↦ f y - q.1 y :=
    wkp_value_lower_sub_poly_ae (1 + 1) hm2 hu q
  have hcd2 : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ f y - q.1 y) (openBox a b) :=
    ((hf.of_le (by exact_mod_cast hm2)).sub
      ((contDiff_of_mem_coordPolySubmodule q.2).of_le (by simp))).contDiffOn
  rw [← TauCeti.Wkp.value_one]
  exact value_wkpPartialDeriv_ae_of_contDiffOn d 1 _ hcd2 hae2

private theorem norm_iterCoordDeriv_smoothToWkp_sq {a b : Fin 2 → ℝ} (d : Fin 2) {m : ℕ}
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv d m 0
        (lowerOrderN (openBox a b) (by omega : 0 + m ≤ m)
          (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)))‖ ^ 2 =
      ∫ y in (openBox a b : Set _), (iteratedCoordDeriv d m g y) ^ 2 := by
  let Q := openBox a b
  rw [lowerOrderN_smoothToWkp (isBounded_openBox a b)]
  refine norm_lp_sq_eq_of_ae _ (value_wkpIterCoordDeriv_ae_of_contDiffOn d m 0 _
    (hg.of_le (by simp)).contDiffOn (value_smoothToWkp_ae Q (isBounded_openBox a b) _ g hg))

private theorem norm_headReplicate_smoothToWkp_sq {a b : Fin 2 → ℝ} (d₁ d₂ : Fin 2)
    {m : ℕ} (hm1 : 1 ≤ m) (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate (m - 1) d₂) 0
        (lowerOrderN (openBox a b) (by simp; omega)
          (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)))‖ ^ 2 =
      ∫ y in (openBox a b : Set _),
        (iteratedCoordDeriv d₂ (m - 1) (PaperLib.Analysis.PDE.partialDeriv d₁ g) y) ^ 2 := by
  let Q := openBox a b
  rw [lowerOrderN_smoothToWkp (isBounded_openBox a b)]
  exact norm_lp_sq_eq_of_ae _ (value_wkpPartialDerivList_head_replicate_ae_of_contDiffOn d₁ d₂
    (m - 1) _ (hg.of_le (by simp)).contDiffOn
    (value_smoothToWkp_ae Q (isBounded_openBox a b) _ g hg))

private theorem value_zero_smoothToWkp_eq {a b : Fin 2 → ℝ} (m : ℕ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    TauCeti.Wkp.value m (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg) =
      TauCeti.Wkp.value 0 (smoothToWkp (openBox a b) (isBounded_openBox a b) 0 g hg) :=
  Lp.ext ((value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) m g hg).trans
    (value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) 0 g hg).symm)

private def iterCoordDerivEvalL (U : Opens (EuclideanSpace ℝ (Fin 2))) (d : Fin 2) (m : ℕ) :
    TauCeti.Wkp volume U 2 m →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := (2 : ℝ≥0∞)) 0).comp
    ((wkpIterCoordDerivL d m 0).comp (lowerOrderNL U (by omega : 0 + m ≤ m)))

private theorem iterCoordDerivEvalL_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (d : Fin 2)
    (m : ℕ) (z : TauCeti.Wkp volume U 2 m) :
    iterCoordDerivEvalL U d m z =
      TauCeti.Wkp.value 0 (wkpIterCoordDeriv d m 0 (lowerOrderN U (by omega) z)) := by
  dsimp only [iterCoordDerivEvalL]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.valueL_apply, wkpIterCoordDerivL_apply, ← lowerOrderN_def]

private def headReplicateEvalL (U : Opens (EuclideanSpace ℝ (Fin 2))) (d₁ d₂ : Fin 2)
    {m : ℕ} (hm1 : 1 ≤ m) :
    TauCeti.Wkp volume U 2 m →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := (2 : ℝ≥0∞)) 0).comp
    ((wkpPartialDerivListL (d₁ :: List.replicate (m - 1) d₂) 0).comp
      (lowerOrderNL U (k := 0 + (d₁ :: List.replicate (m - 1) d₂).length) (m := m)
        (by simp; omega)))

private theorem headReplicateEvalL_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (d₁ d₂ : Fin 2)
    {m : ℕ} (hm1 : 1 ≤ m) (z : TauCeti.Wkp volume U 2 m) :
    headReplicateEvalL U d₁ d₂ hm1 z =
      TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate (m - 1) d₂) 0
        (lowerOrderN U (by simp; omega) z)) := by
  dsimp only [headReplicateEvalL]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.Wkp.valueL_apply, wkpPartialDerivListL_apply, ← lowerOrderN_def]

private def traceErrorL {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (k m : ℕ) (hm1 : 1 ≤ m)
    (dir : Fin 2) (upper : Bool) :
    TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (a dir) (b dir))) :=
  (boxSideTrace hab dir upper).comp
    (lowerOrderNL (openBox a b) hm1 - polyProjWkpL hab k m 1)

private theorem traceErrorL_apply {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (k m : ℕ)
    (hm1 : 1 ≤ m) (dir : Fin 2) (upper : Bool) (z : TauCeti.Wkp volume (openBox a b) 2 m) :
    traceErrorL hab k m hm1 dir upper z =
      boxSideTrace hab dir upper (lowerOrderN (openBox a b) (by omega) z -
        polyToWkp (openBox a b) (isBounded_openBox a b) 1
          (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m z))) := by
  change boxSideTrace hab dir upper
    ((lowerOrderNL (openBox a b) hm1 - polyProjWkpL hab k m 1) z) = _
  rw [sub_apply, ← lowerOrderN_def, polyProjWkpL_apply]
  rfl

private def derivTraceErrorL {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (k m : ℕ) (hm2 : 2 ≤ m)
    (dir d : Fin 2) (upper : Bool) :
    TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (a dir) (b dir))) :=
  (boxSideTrace hab dir upper).comp ((wkpPartialDerivL d 1).comp
    (lowerOrderNL (openBox a b) hm2 - polyProjWkpL hab k m 2))

private theorem derivTraceErrorL_apply {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (k m : ℕ)
    (hm2 : 2 ≤ m) (dir d : Fin 2) (upper : Bool) (z : TauCeti.Wkp volume (openBox a b) 2 m) :
    derivTraceErrorL hab k m hm2 dir d upper z =
      boxSideTrace hab dir upper (wkpPartialDeriv d 1 (lowerOrderN (openBox a b) (by omega) z -
        polyToWkp (openBox a b) (isBounded_openBox a b) 2
          (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m z)))) := by
  change boxSideTrace hab dir upper (wkpPartialDerivL d 1
    ((lowerOrderNL (openBox a b) hm2 - polyProjWkpL hab k m 2) z)) = _
  rw [wkpPartialDerivL_apply, sub_apply, ← lowerOrderN_def, polyProjWkpL_apply]

private theorem norm_traceErrorL_smoothToWkp_sq {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (k m : ℕ) (hm1 : 1 ≤ m) (dir : Fin 2) (upper : Bool) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖traceErrorL hab k m hm1 dir upper
        (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 =
      ∫ t in Ioo (a dir) (b dir), (g (boxSideEmbed a b dir upper t) -
        (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
          (openBox a b) (isBounded_openBox a b) 0 g hg))).1
            (boxSideEmbed a b dir upper t)) ^ 2 := by
  rw [traceErrorL_apply, value_zero_smoothToWkp_eq]
  let q := coordPolyProj hab (fun _ ↦ k)
    (TauCeti.Wkp.value 0 (smoothToWkp (openBox a b) (isBounded_openBox a b) 0 g hg))
  have hcont : ContinuousOn (fun y ↦ g y - q.1 y) (closure (openBox a b : Set _)) :=
    (hg.continuous.sub (contDiff_of_mem_coordPolySubmodule q.2).continuous).continuousOn
  exact norm_lp_sq_eq_of_ae _ (boxSideTrace_ae_eq_of_continuousOn hab dir upper hcont
    (wkp_value_one_lower_sub_poly_ae hm1
      (value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) m g hg) q))

private theorem norm_derivTraceErrorL_smoothToWkp_sq {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (k m : ℕ) (hm2 : 2 ≤ m) (dir d : Fin 2) (upper : Bool)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖derivTraceErrorL hab k m hm2 dir d upper
        (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 =
      ∫ t in Ioo (a dir) (b dir), (PaperLib.Analysis.PDE.partialDeriv d (fun y ↦ g y -
        (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value 0 (smoothToWkp
          (openBox a b) (isBounded_openBox a b) 0 g hg))).1 y)
        (boxSideEmbed a b dir upper t)) ^ 2 := by
  rw [derivTraceErrorL_apply, value_zero_smoothToWkp_eq]
  let q := coordPolyProj hab (fun _ ↦ k)
    (TauCeti.Wkp.value 0 (smoothToWkp (openBox a b) (isBounded_openBox a b) 0 g hg))
  have hcont : ContinuousOn (PaperLib.Analysis.PDE.partialDeriv d (fun y ↦ g y - q.1 y))
      (closure (openBox a b : Set _)) :=
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv
      (hg.sub (contDiff_of_mem_coordPolySubmodule q.2)) (m :=
        (1 : WithTop ℕ∞)) (by norm_num) d).continuous.continuousOn
  exact norm_lp_sq_eq_of_ae _ (boxSideTrace_ae_eq_of_continuousOn hab dir upper hcont
    (wkp_value_one_partialDeriv_lower_sub_poly_ae hm2 d (hg.of_le (by simp))
      (value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) m g hg) q))

private theorem openBox_wkp_sq_le_of_smooth_three {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (m : ℕ) {E₀ E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (L_lhs : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] E₀)
    (L₁ : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] E₁)
    (L₂ : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] E₂)
    (L₃ : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] E₃)
    {C c₁ c₂ c₃ : ℝ}
    (hsmooth : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ‖L_lhs (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 ≤
        C * (c₁ * ‖L₁ (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 +
          c₂ * ‖L₂ (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 +
          c₃ * ‖L₃ (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2))
    (u : TauCeti.Wkp volume (openBox a b) 2 m) :
    ‖L_lhs u‖ ^ 2 ≤ C * (c₁ * ‖L₁ u‖ ^ 2 + c₂ * ‖L₂ u‖ ^ 2 + c₃ * ‖L₃ u‖ ^ 2) := by
  obtain ⟨useq, gseq, hgseq, huseq_ae, huseq_lim⟩ :=
    exists_smooth_openBox_approximation hab m u
  have hcont_lhs : Continuous fun z ↦ ‖L_lhs z‖ ^ 2 := (continuous_norm.comp L_lhs.continuous).pow 2
  have hcont_rhs : Continuous fun z ↦
      C * (c₁ * ‖L₁ z‖ ^ 2 + c₂ * ‖L₂ z‖ ^ 2 + c₃ * ‖L₃ z‖ ^ 2) :=
    continuous_const.mul
      (((continuous_const.mul ((continuous_norm.comp L₁.continuous).pow 2)).add
        (continuous_const.mul ((continuous_norm.comp L₂.continuous).pow 2))).add
        (continuous_const.mul ((continuous_norm.comp L₃.continuous).pow 2)))
  refine le_of_tendsto_of_tendsto' (hcont_lhs.tendsto u |>.comp huseq_lim)
    (hcont_rhs.tendsto u |>.comp huseq_lim) fun n ↦ ?_
  have hu_eq : useq n = smoothToWkp (openBox a b) (isBounded_openBox a b) m (gseq n) (hgseq n) :=
    TauCeti.Wkp.ext m (Lp.ext ((huseq_ae n).trans
      (value_smoothToWkp_ae (openBox a b) (isBounded_openBox a b) m (gseq n) (hgseq n)).symm))
  dsimp only [Function.comp_apply]
  rw [hu_eq]
  exact hsmooth (gseq n) (hgseq n)

private theorem openBox_wkp_sq_le_of_smooth_two {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (m : ℕ) {E₀ E₁ E₂ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L_lhs : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] E₀)
    (L₁ : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] E₁)
    (L₂ : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] E₂)
    {C c₁ c₂ : ℝ}
    (hsmooth : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g),
      ‖L_lhs (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 ≤
        C * (c₁ * ‖L₁ (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2 +
          c₂ * ‖L₂ (smoothToWkp (openBox a b) (isBounded_openBox a b) m g hg)‖ ^ 2))
    (u : TauCeti.Wkp volume (openBox a b) 2 m) :
    ‖L_lhs u‖ ^ 2 ≤ C * (c₁ * ‖L₁ u‖ ^ 2 + c₂ * ‖L₂ u‖ ^ 2) := by
  simpa only [zero_mul, add_zero] using openBox_wkp_sq_le_of_smooth_three hab m L_lhs L₁ L₂
    (0 : TauCeti.Wkp volume (openBox a b) 2 m →L[ℝ] ℝ) (c₃ := 0)
    (fun g hg ↦ by simpa only [zero_mul, add_zero] using hsmooth g hg) u

private theorem sqrt_mul_add_two_le {N C c₁ d₁ A₁ c₂ d₂ A₂ : ℝ} (hC : 0 < C)
    (hd₁ : 0 ≤ d₁) (hA₁ : 0 ≤ A₁) (hd₂ : 0 ≤ d₂) (hA₂ : 0 ≤ A₂)
    (hc₁ : d₁ ^ 2 = c₁) (hc₂ : d₂ ^ 2 = c₂)
    (hsq : N ^ 2 ≤ C * (c₁ * A₁ ^ 2 + c₂ * A₂ ^ 2)) :
    N ≤ √C * (d₁ * A₁ + d₂ * A₂) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg C) (add_nonneg (mul_nonneg hd₁ hA₁) (mul_nonneg hd₂ hA₂))) ?_
  rw [mul_pow, Real.sq_sqrt hC.le]
  have h1 : c₁ * A₁ ^ 2 + c₂ * A₂ ^ 2 = (d₁ * A₁) ^ 2 + (d₂ * A₂) ^ 2 := by
    rw [← hc₁, ← hc₂]; ring
  have h2 : (d₁ * A₁) ^ 2 + (d₂ * A₂) ^ 2 ≤ (d₁ * A₁ + d₂ * A₂) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hd₁ hA₁) (mul_nonneg hd₂ hA₂)]
  exact hsq.trans (mul_le_mul_of_nonneg_left (h1 ▸ h2) hC.le)

private theorem sqrt_mul_add_three_le {N C c₁ d₁ A₁ c₂ d₂ A₂ c₃ d₃ A₃ : ℝ} (hC : 0 < C)
    (hd₁ : 0 ≤ d₁) (hA₁ : 0 ≤ A₁) (hd₂ : 0 ≤ d₂) (hA₂ : 0 ≤ A₂)
    (hd₃ : 0 ≤ d₃) (hA₃ : 0 ≤ A₃) (hc₁ : d₁ ^ 2 = c₁) (hc₂ : d₂ ^ 2 = c₂) (hc₃ : d₃ ^ 2 = c₃)
    (hsq : N ^ 2 ≤ C * (c₁ * A₁ ^ 2 + c₂ * A₂ ^ 2 + c₃ * A₃ ^ 2)) :
    N ≤ √C * (d₁ * A₁ + d₂ * A₂ + d₃ * A₃) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg C)
    (add_nonneg (add_nonneg (mul_nonneg hd₁ hA₁) (mul_nonneg hd₂ hA₂))
      (mul_nonneg hd₃ hA₃))) ?_
  rw [mul_pow, Real.sq_sqrt hC.le]
  have h1 : c₁ * A₁ ^ 2 + c₂ * A₂ ^ 2 + c₃ * A₃ ^ 2 =
      (d₁ * A₁) ^ 2 + (d₂ * A₂) ^ 2 + (d₃ * A₃) ^ 2 := by
    rw [← hc₁, ← hc₂, ← hc₃]; ring
  have h2 : (d₁ * A₁) ^ 2 + (d₂ * A₂) ^ 2 + (d₃ * A₃) ^ 2 ≤ (d₁ * A₁ + d₂ * A₂ + d₃ * A₃) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hd₁ hA₁) (mul_nonneg hd₂ hA₂),
      mul_nonneg (mul_nonneg hd₁ hA₁) (mul_nonneg hd₃ hA₃),
      mul_nonneg (mul_nonneg hd₂ hA₂) (mul_nonneg hd₃ hA₃)]
  exact hsq.trans (mul_le_mul_of_nonneg_left (h1 ▸ h2) hC.le)

private theorem rpow_sub_div_two_sq {h : ℝ} (hh : 0 < h) {n p k : ℕ} (hnp : 2 * n = p + k) :
    (h ^ ((n : ℝ) - (k : ℝ) / 2)) ^ 2 = h ^ p := by
  rw [← Real.rpow_natCast (h ^ ((n : ℝ) - (k : ℝ) / 2)) 2, ← Real.rpow_mul hh.le,
    show ((n : ℝ) - (k : ℝ) / 2) * (2 : ℕ) = (p : ℝ) by
      have hp : (p : ℝ) = 2 * (n : ℝ) - (k : ℝ) := by
        have h' : ((p + k : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := congrArg Nat.cast hnp.symm
        push_cast at h'; linarith
      rw [hp]; norm_num; ring,
    Real.rpow_natCast]

private theorem rpow_neg_half_sq {h : ℝ} (hh : 0 < h) :
    (h ^ (-(1 / 2 : ℝ))) ^ 2 = h⁻¹ := by
  rw [← Real.rpow_natCast (h ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hh.le]
  norm_num; exact Real.rpow_neg_one h

private theorem rpow_half_sq {h : ℝ} (hh : 0 < h) :
    (h ^ (1 / 2 : ℝ)) ^ 2 = h := by
  rw [← Real.rpow_natCast (h ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hh.le]
  norm_num

/-- Scaled Sobolev Lemma 4.3 `(I1)` squared trace error bound on `openBox a b`
  (`1 ≤ m ≤ k + 1`). -/
theorem exists_openBox_coordPolyProj_trace_sq_le (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (u : TauCeti.Wkp volume (openBox a b) 2 m),
      ‖boxSideTrace hab dir upper (lowerOrderN (openBox a b) (by omega) u -
          polyToWkp (openBox a b) (isBounded_openBox a b) 1
            (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m u)))‖ ^ 2 ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 1) *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv (finTwoOther dir) m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ ^ 2 +
          (b dir - a dir) ^ (2 * m) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ ^ 2 +
          (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir)) *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (finTwoOther dir :: List.replicate (m - 1) dir) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖ ^ 2) := by
  obtain ⟨C, hC, hsm⟩ := exists_smooth_openBox_coordPolyProj_trace_sq_le k m hm1 hmk
  refine ⟨C, hC, fun {a b} hab dir upper u ↦ ?_⟩
  have hmain := openBox_wkp_sq_le_of_smooth_three hab m
    (traceErrorL hab k m hm1 dir upper)
    (iterCoordDerivEvalL (openBox a b) (finTwoOther dir) m)
    (iterCoordDerivEvalL (openBox a b) dir m)
    (headReplicateEvalL (openBox a b) (finTwoOther dir) dir hm1)
    (C := C) (c₁ := (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 1))
    (c₂ := (b dir - a dir) ^ (2 * m) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹)
    (c₃ := (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir)))
    (fun g hg ↦ by
      rw [norm_traceErrorL_smoothToWkp_sq, iterCoordDerivEvalL_apply, iterCoordDerivEvalL_apply,
        headReplicateEvalL_apply, norm_iterCoordDeriv_smoothToWkp_sq,
        norm_iterCoordDeriv_smoothToWkp_sq, norm_headReplicate_smoothToWkp_sq _ _ hm1]
      exact hsm hab dir upper g hg) u
  simpa only [traceErrorL_apply, iterCoordDerivEvalL_apply, headReplicateEvalL_apply] using hmain

/-- Scaled Sobolev Lemma 4.3 `(I1)` norm trace error bound on `openBox a b`
  (`1 ≤ m ≤ k + 1`). -/
theorem exists_openBox_coordPolyProj_trace_le (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (u : TauCeti.Wkp volume (openBox a b) 2 m),
      ‖boxSideTrace hab dir upper (lowerOrderN (openBox a b) (by omega) u -
          polyToWkp (openBox a b) (isBounded_openBox a b) 1
            (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m u)))‖ ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ ((m : ℝ) - 1 / 2) *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv (finTwoOther dir) m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ +
          (b dir - a dir) ^ m * (b (finTwoOther dir) - a (finTwoOther dir)) ^ (-(1 / 2 : ℝ)) *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ +
          (b dir - a dir) ^ (m - 1) * (b (finTwoOther dir) - a (finTwoOther dir)) ^ (1 / 2 : ℝ) *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (finTwoOther dir :: List.replicate (m - 1) dir) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖) := by
  obtain ⟨C, hC, hsq⟩ := exists_openBox_coordPolyProj_trace_sq_le k m hm1 hmk
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun {a b} hab dir upper u ↦ ?_⟩
  have hhj := sub_pos.mpr (hab (finTwoOther dir))
  refine sqrt_mul_add_three_le hC (Real.rpow_nonneg hhj.le _) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (sub_pos.mpr (hab dir)).le _) (Real.rpow_nonneg hhj.le _))
    (norm_nonneg _)
    (mul_nonneg (pow_nonneg (sub_pos.mpr (hab dir)).le _) (Real.rpow_nonneg hhj.le _))
    (norm_nonneg _) (by simpa using rpow_sub_div_two_sq hhj (k := 1) (by omega))
    ?_ ?_ (hsq hab dir upper u)
  · rw [mul_pow, ← pow_mul, mul_comm m 2, rpow_neg_half_sq hhj]
  · rw [mul_pow, ← pow_mul, rpow_half_sq hhj, show (m - 1) * 2 = 2 * m - 2 by omega]

/-- Scaled Sobolev Lemma 4.3 `(I2)` squared tangential derivative trace error bound on
  `openBox a b` (`2 ≤ m ≤ k + 1`). -/
theorem exists_openBox_coordPolyProj_tangentialDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (u : TauCeti.Wkp volume (openBox a b) 2 m),
      ‖boxSideTrace hab dir upper (wkpPartialDeriv dir 1
          (lowerOrderN (openBox a b) (by omega) u -
            polyToWkp (openBox a b) (isBounded_openBox a b) 2
              (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m u))))‖ ^ 2 ≤
        C * ((b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ ^ 2 +
          (b dir - a dir) ^ (2 * m - 4) * (b (finTwoOther dir) - a (finTwoOther dir)) *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (finTwoOther dir :: List.replicate (m - 1) dir) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖ ^ 2 +
          (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (dir :: List.replicate (m - 1) (finTwoOther dir)) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖ ^ 2) := by
  obtain ⟨C, hC, hsm⟩ := exists_smooth_openBox_coordPolyProj_tangentialDeriv_sq_le k m hm2 hmk
  refine ⟨C, hC, fun {a b} hab dir upper u ↦ ?_⟩
  have hmain := openBox_wkp_sq_le_of_smooth_three hab m
    (derivTraceErrorL hab k m hm2 dir dir upper)
    (iterCoordDerivEvalL (openBox a b) dir m)
    (headReplicateEvalL (openBox a b) (finTwoOther dir) dir (by omega))
    (headReplicateEvalL (openBox a b) dir (finTwoOther dir) (by omega))
    (C := C) (c₁ := (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹)
    (c₂ := (b dir - a dir) ^ (2 * m - 4) * (b (finTwoOther dir) - a (finTwoOther dir)))
    (c₃ := (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3))
    (fun g hg ↦ by
      rw [norm_derivTraceErrorL_smoothToWkp_sq, iterCoordDerivEvalL_apply,
        headReplicateEvalL_apply, headReplicateEvalL_apply, norm_iterCoordDeriv_smoothToWkp_sq,
        norm_headReplicate_smoothToWkp_sq _ _ (by omega),
        norm_headReplicate_smoothToWkp_sq _ _ (by omega)]
      exact hsm hab dir upper g hg) u
  simpa only [derivTraceErrorL_apply, iterCoordDerivEvalL_apply, headReplicateEvalL_apply]
    using hmain

/-- Scaled Sobolev Lemma 4.3 `(I2)` norm tangential derivative trace error bound on
  `openBox a b` (`2 ≤ m ≤ k + 1`). -/
theorem exists_openBox_coordPolyProj_tangentialDeriv_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (u : TauCeti.Wkp volume (openBox a b) 2 m),
      ‖boxSideTrace hab dir upper (wkpPartialDeriv dir 1
          (lowerOrderN (openBox a b) (by omega) u -
            polyToWkp (openBox a b) (isBounded_openBox a b) 2
              (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m u))))‖ ≤
        C * ((b dir - a dir) ^ (m - 1) *
            (b (finTwoOther dir) - a (finTwoOther dir)) ^ (-(1 / 2 : ℝ)) *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv dir m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ +
          (b dir - a dir) ^ (m - 2) *
            (b (finTwoOther dir) - a (finTwoOther dir)) ^ (1 / 2 : ℝ) *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (finTwoOther dir :: List.replicate (m - 1) dir) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖ +
          (b (finTwoOther dir) - a (finTwoOther dir)) ^ ((m : ℝ) - 3 / 2) *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (dir :: List.replicate (m - 1) (finTwoOther dir)) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖) := by
  obtain ⟨C, hC, hsq⟩ := exists_openBox_coordPolyProj_tangentialDeriv_sq_le k m hm2 hmk
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun {a b} hab dir upper u ↦ ?_⟩
  have hhj := sub_pos.mpr (hab (finTwoOther dir))
  refine sqrt_mul_add_three_le hC
    (mul_nonneg (pow_nonneg (sub_pos.mpr (hab dir)).le _) (Real.rpow_nonneg hhj.le _))
    (norm_nonneg _)
    (mul_nonneg (pow_nonneg (sub_pos.mpr (hab dir)).le _) (Real.rpow_nonneg hhj.le _))
    (norm_nonneg _) (Real.rpow_nonneg hhj.le _) (norm_nonneg _) ?_ ?_
    (by simpa using rpow_sub_div_two_sq hhj (k := 3) (by omega)) (hsq hab dir upper u)
  · rw [mul_pow, ← pow_mul, rpow_neg_half_sq hhj, show (m - 1) * 2 = 2 * m - 2 by omega]
  · rw [mul_pow, ← pow_mul, rpow_half_sq hhj, show (m - 2) * 2 = 2 * m - 4 by omega]

/-- Scaled Sobolev Lemma 4.3 `(I3)` squared normal derivative trace error bound on
  `openBox a b` (`2 ≤ m ≤ k + 1`). -/
theorem exists_openBox_coordPolyProj_normalDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (u : TauCeti.Wkp volume (openBox a b) 2 m),
      ‖boxSideTrace hab dir upper (wkpPartialDeriv (finTwoOther dir) 1
          (lowerOrderN (openBox a b) (by omega) u -
            polyToWkp (openBox a b) (isBounded_openBox a b) 2
              (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m u))))‖ ^ 2 ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv (finTwoOther dir) m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ ^ 2 +
          (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (finTwoOther dir :: List.replicate (m - 1) dir) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖ ^ 2) := by
  obtain ⟨C, hC, hsm⟩ := exists_smooth_openBox_coordPolyProj_normalDeriv_sq_le k m hm2 hmk
  refine ⟨C, hC, fun {a b} hab dir upper u ↦ ?_⟩
  have hmain := openBox_wkp_sq_le_of_smooth_two hab m
    (derivTraceErrorL hab k m hm2 dir (finTwoOther dir) upper)
    (iterCoordDerivEvalL (openBox a b) (finTwoOther dir) m)
    (headReplicateEvalL (openBox a b) (finTwoOther dir) dir (by omega))
    (C := C) (c₁ := (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3))
    (c₂ := (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹)
    (fun g hg ↦ by
      rw [norm_derivTraceErrorL_smoothToWkp_sq, iterCoordDerivEvalL_apply,
        headReplicateEvalL_apply, norm_iterCoordDeriv_smoothToWkp_sq,
        norm_headReplicate_smoothToWkp_sq _ _ (by omega)]
      exact hsm hab dir upper g hg) u
  simpa only [derivTraceErrorL_apply, iterCoordDerivEvalL_apply, headReplicateEvalL_apply]
    using hmain

/-- Scaled Sobolev Lemma 4.3 `(I3)` norm normal derivative trace error bound on
  `openBox a b` (`2 ≤ m ≤ k + 1`). -/
theorem exists_openBox_coordPolyProj_normalDeriv_le (k m : ℕ) (hm2 : 2 ≤ m) (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      (u : TauCeti.Wkp volume (openBox a b) 2 m),
      ‖boxSideTrace hab dir upper (wkpPartialDeriv (finTwoOther dir) 1
          (lowerOrderN (openBox a b) (by omega) u -
            polyToWkp (openBox a b) (isBounded_openBox a b) 2
              (coordPolyProj hab (fun _ ↦ k) (TauCeti.Wkp.value m u))))‖ ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ ((m : ℝ) - 3 / 2) *
            ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv (finTwoOther dir) m 0
              (lowerOrderN (openBox a b) (by omega) u))‖ +
          (b dir - a dir) ^ (m - 1) *
            (b (finTwoOther dir) - a (finTwoOther dir)) ^ (-(1 / 2 : ℝ)) *
            ‖TauCeti.Wkp.value 0 (wkpPartialDerivList
              (finTwoOther dir :: List.replicate (m - 1) dir) 0
              (lowerOrderN (openBox a b) (by simp; omega) u))‖) := by
  obtain ⟨C, hC, hsq⟩ := exists_openBox_coordPolyProj_normalDeriv_sq_le k m hm2 hmk
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun {a b} hab dir upper u ↦ ?_⟩
  have hhj := sub_pos.mpr (hab (finTwoOther dir))
  refine sqrt_mul_add_two_le hC (Real.rpow_nonneg hhj.le _) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (sub_pos.mpr (hab dir)).le _) (Real.rpow_nonneg hhj.le _))
    (norm_nonneg _) (by simpa using rpow_sub_div_two_sq hhj (k := 3) (by omega)) ?_
    (hsq hab dir upper u)
  rw [mul_pow, ← pow_mul, rpow_neg_half_sq hhj, show (m - 1) * 2 = 2 * m - 2 by omega]

end ScaledSobolevTrace

/-! ### Part 4: Classical `C^m` Scaled Trace Error Corollaries on `openBox a b` -/

section ClassicalScaledTrace

private theorem norm_iterCoordDeriv_of_contDiff_sq {a b : Fin 2 → ℝ} (d : Fin 2) {m : ℕ}
    (u : TauCeti.Wkp volume (openBox a b) 2 m) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ (m : ℕ) f)
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] f) :
    ‖TauCeti.Wkp.value 0 (wkpIterCoordDeriv d m 0
        (lowerOrderN (openBox a b) (by omega : 0 + m ≤ m) u))‖ ^ 2 =
      ∫ y in (openBox a b : Set _), (iteratedCoordDeriv d m f y) ^ 2 := by
  let Q := openBox a b
  have hu' : (TauCeti.Wkp.value (0 + m) (lowerOrderN Q (by omega : 0 + m ≤ m) u) : _ → ℝ)
      =ᵐ[volume.restrict Q] f := by
    rw [value_lowerOrderN]; exact hu
  have hcd : ContDiffOn ℝ ((0 + m : ℕ) : WithTop ℕ∞) f Q := by
    simpa only [zero_add] using hf.contDiffOn
  exact norm_lp_sq_eq_of_ae _ (value_wkpIterCoordDeriv_ae_of_contDiffOn d m 0 _ hcd hu')

private theorem norm_headReplicate_of_contDiff_sq {a b : Fin 2 → ℝ} (d₁ d₂ : Fin 2)
    {m : ℕ} (hm1 : 1 ≤ m) (u : TauCeti.Wkp volume (openBox a b) 2 m)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ (m : ℕ) f)
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] f) :
    ‖TauCeti.Wkp.value 0 (wkpPartialDerivList (d₁ :: List.replicate (m - 1) d₂) 0
        (lowerOrderN (openBox a b) (by simp; omega) u))‖ ^ 2 =
      ∫ y in (openBox a b : Set _),
        (iteratedCoordDeriv d₂ (m - 1) (PaperLib.Analysis.PDE.partialDeriv d₁ f) y) ^ 2 := by
  let Q := openBox a b
  have hlen : 0 + (d₁ :: List.replicate (m - 1) d₂).length ≤ m := by simp; omega
  have hu' : (TauCeti.Wkp.value (0 + (d₁ :: List.replicate (m - 1) d₂).length)
      (lowerOrderN Q hlen u) : _ → ℝ) =ᵐ[volume.restrict Q] f := by
    rw [value_lowerOrderN]; exact hu
  have hcd : ContDiffOn ℝ ((0 + (d₁ :: List.replicate (m - 1) d₂).length : ℕ) : WithTop ℕ∞)
      f Q := by
    simpa only [List.length_cons, List.length_replicate, zero_add, Nat.sub_add_cancel hm1] using
      hf.contDiffOn
  exact norm_lp_sq_eq_of_ae _
    (value_wkpPartialDerivList_head_replicate_ae_of_contDiffOn d₁ d₂ (m - 1) _ hcd hu')

private theorem exists_wkp_of_contDiff_openBox {a b : Fin 2 → ℝ} (m : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ (m : ℕ) f) :
    ∃ u : TauCeti.Wkp volume (openBox a b) 2 m,
      (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (openBox a b)] f := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := openBox a b) (p := (2 : ℝ≥0∞)) m isOpen_univ hf.contDiffOn
    (isBounded_openBox a b).isCompact_closure subset_closure (Set.subset_univ _)

private theorem contDiff_openBox_trace_lhs_eq {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    {k m : ℕ} (hm1 : 1 ≤ m) (dir : Fin 2) (upper : Bool)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ (m : ℕ) f)
    {w : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2))))}
    (hw : (w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (openBox a b)] f)
    {u : TauCeti.Wkp volume (openBox a b) 2 m}
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] f) :
    ∫ t in Ioo (a dir) (b dir), (f (boxSideEmbed a b dir upper t) -
        (coordPolyProj hab (fun _ ↦ k) w).1 (boxSideEmbed a b dir upper t)) ^ 2 =
      ‖boxSideTrace hab dir upper (lowerOrderN (openBox a b) (by omega) u -
        polyToWkp (openBox a b) (isBounded_openBox a b) 1 (coordPolyProj hab (fun _ ↦ k)
          (TauCeti.Wkp.value m u)))‖ ^ 2 := by
  have hval : TauCeti.Wkp.value m u = w := Lp.ext (hu.trans hw.symm)
  let q := coordPolyProj hab (fun _ ↦ k) w
  have hcont : ContinuousOn (fun y ↦ f y - q.1 y)
      (closure (openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hf.continuous.sub (contDiff_of_mem_coordPolySubmodule q.2).continuous).continuousOn
  have htr := boxSideTrace_ae_eq_of_continuousOn hab dir upper hcont
    (wkp_value_one_lower_sub_poly_ae hm1 hu q)
  rw [hval]
  exact (norm_lp_sq_eq_of_ae _ htr).symm

private theorem contDiff_openBox_partialDeriv_trace_lhs_eq {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) {k m : ℕ} (hm2 : 2 ≤ m) (dir d : Fin 2) (upper : Bool)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ (m : ℕ) f)
    {w : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2))))}
    (hw : (w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (openBox a b)] f)
    {u : TauCeti.Wkp volume (openBox a b) 2 m}
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (openBox a b)] f) :
    ∫ t in Ioo (a dir) (b dir), (PaperLib.Analysis.PDE.partialDeriv d
        (fun y ↦ f y - (coordPolyProj hab (fun _ ↦ k) w).1 y)
        (boxSideEmbed a b dir upper t)) ^ 2 =
      ‖boxSideTrace hab dir upper (wkpPartialDeriv d 1 (lowerOrderN (openBox a b) (by omega) u -
        polyToWkp (openBox a b) (isBounded_openBox a b) 2 (coordPolyProj hab (fun _ ↦ k)
          (TauCeti.Wkp.value m u))))‖ ^ 2 := by
  have hval : TauCeti.Wkp.value m u = w := Lp.ext (hu.trans hw.symm)
  let q := coordPolyProj hab (fun _ ↦ k) w
  have hsub_cd : ContDiff ℝ (2 : ℕ∞) (fun y ↦ f y - q.1 y) :=
    (hf.of_le (by exact_mod_cast hm2)).sub
      ((contDiff_of_mem_coordPolySubmodule q.2).of_le (by simp))
  have hcont : ContinuousOn (PaperLib.Analysis.PDE.partialDeriv d (fun y ↦ f y - q.1 y))
      (closure (openBox a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv hsub_cd (m :=
      (1 : WithTop ℕ∞)) (by norm_num) d).continuous.continuousOn
  have htr := boxSideTrace_ae_eq_of_continuousOn hab dir upper hcont
    (wkp_value_one_partialDeriv_lower_sub_poly_ae hm2 d hf hu q)
  rw [hval]
  exact (norm_lp_sq_eq_of_ae _ htr).symm

/-- Classical `C^m` scaled `(I1)` squared function trace error bound on `openBox a b`
  (`1 ≤ m ≤ k + 1`). -/
theorem exists_contDiff_openBox_coordPolyProj_trace_sq_le (k m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ (m : ℕ) f →
      ∀ (w : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2))))),
      (w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (openBox a b)] f →
      ∫ t in Ioo (a dir) (b dir),
          (f (boxSideEmbed a b dir upper t) -
            (coordPolyProj hab (fun _ ↦ k) w).1 (boxSideEmbed a b dir upper t)) ^ 2 ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 1) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv (finTwoOther dir) m f y) ^ 2) +
          (b dir - a dir) ^ (2 * m) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            (∫ y in (openBox a b : Set _), (iteratedCoordDeriv dir m f y) ^ 2) +
          (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir)) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv dir (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) y) ^ 2)) := by
  obtain ⟨C, hC, hwkp⟩ := exists_openBox_coordPolyProj_trace_sq_le k m hm1 hmk
  refine ⟨C, hC, fun {a b} hab dir upper f hf w hw ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiff_openBox m hf
  rw [contDiff_openBox_trace_lhs_eq hab hm1 dir upper hf hw hu,
    ← norm_iterCoordDeriv_of_contDiff_sq (finTwoOther dir) u hf hu,
    ← norm_iterCoordDeriv_of_contDiff_sq dir u hf hu,
    ← norm_headReplicate_of_contDiff_sq (finTwoOther dir) dir hm1 u hf hu]
  exact hwkp hab dir upper u

/-- Classical `C^m` scaled `(I2)` squared tangential derivative trace error bound on `openBox a b`
  (`2 ≤ m ≤ k + 1`). -/
theorem exists_contDiff_openBox_coordPolyProj_tangentialDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ (m : ℕ) f →
      ∀ (w : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2))))),
      (w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (openBox a b)] f →
      ∫ t in Ioo (a dir) (b dir),
          (PaperLib.Analysis.PDE.partialDeriv dir
            (fun y ↦ f y - (coordPolyProj hab (fun _ ↦ k) w).1 y)
            (boxSideEmbed a b dir upper t)) ^ 2 ≤
        C * ((b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            (∫ y in (openBox a b : Set _), (iteratedCoordDeriv dir m f y) ^ 2) +
          (b dir - a dir) ^ (2 * m - 4) * (b (finTwoOther dir) - a (finTwoOther dir)) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv dir (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) y) ^ 2) +
          (b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv (finTwoOther dir) (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv dir f) y) ^ 2)) := by
  obtain ⟨C, hC, hwkp⟩ := exists_openBox_coordPolyProj_tangentialDeriv_sq_le k m hm2 hmk
  refine ⟨C, hC, fun {a b} hab dir upper f hf w hw ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiff_openBox m hf
  rw [contDiff_openBox_partialDeriv_trace_lhs_eq hab hm2 dir dir upper hf hw hu,
    ← norm_iterCoordDeriv_of_contDiff_sq dir u hf hu,
    ← norm_headReplicate_of_contDiff_sq (finTwoOther dir) dir (by omega) u hf hu,
    ← norm_headReplicate_of_contDiff_sq dir (finTwoOther dir) (by omega) u hf hu]
  exact hwkp hab dir upper u

/-- Classical `C^m` scaled `(I3)` squared normal derivative trace error bound on `openBox a b`
  (`2 ≤ m ≤ k + 1`). -/
theorem exists_contDiff_openBox_coordPolyProj_normalDeriv_sq_le (k m : ℕ) (hm2 : 2 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ C > 0, ∀ {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
      {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ (m : ℕ) f →
      ∀ (w : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin 2))))),
      (w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (openBox a b)] f →
      ∫ t in Ioo (a dir) (b dir),
          (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir)
            (fun y ↦ f y - (coordPolyProj hab (fun _ ↦ k) w).1 y)
            (boxSideEmbed a b dir upper t)) ^ 2 ≤
        C * ((b (finTwoOther dir) - a (finTwoOther dir)) ^ (2 * m - 3) *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv (finTwoOther dir) m f y) ^ 2) +
          (b dir - a dir) ^ (2 * m - 2) * (b (finTwoOther dir) - a (finTwoOther dir))⁻¹ *
            (∫ y in (openBox a b : Set _),
              (iteratedCoordDeriv dir (m - 1)
                (PaperLib.Analysis.PDE.partialDeriv (finTwoOther dir) f) y) ^ 2)) := by
  obtain ⟨C, hC, hwkp⟩ := exists_openBox_coordPolyProj_normalDeriv_sq_le k m hm2 hmk
  refine ⟨C, hC, fun {a b} hab dir upper f hf w hw ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_wkp_of_contDiff_openBox m hf
  rw [contDiff_openBox_partialDeriv_trace_lhs_eq hab hm2 dir (finTwoOther dir) upper hf hw hu,
    ← norm_iterCoordDeriv_of_contDiff_sq (finTwoOther dir) u hf hu,
    ← norm_headReplicate_of_contDiff_sq (finTwoOther dir) dir (by omega) u hf hu]
  exact hwkp hab dir upper u

end ClassicalScaledTrace

end FiniteElement

end
