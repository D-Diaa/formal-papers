module

public import PaperLib.Geometry.Convex.Plank.CubeSlice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Archimedes' Hat-Box Theorem, Tarski's 2D Disk Proof, and the Real Hilbert Zone Theorem

Reusable convex plank and inner-product space infrastructure:
- **Archimedes' hat-box theorem & Tarski's 2D disk proof**: revolution surface-area integral on
  $[-r, r]$, upper-hemisphere integral $2\pi r^2$ over the closed 2D disk, plank slice bound
  $\pi r\,w(P)$, and Tarski's 2D disk covering theorem via finite subadditivity.
- **Zhao--Ortega-Moreno real Hilbert zone theorem**: for any $n \ge 1$ unit vectors in a real
  inner product space $E$, there exists a unit vector $u \in E$ with
  $|\langle v_i, u \rangle| \ge \sin(\pi / (2n))$ for all $i$.
- **Sharpness witness**: `unitCircleRegularVec` at angles $k\pi/n$ in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.archimedes_hatBox_integral`
- `Convex.hemisphere_surfaceArea_closedBall_fin_two`
- `Convex.Plank.hemisphere_surfaceArea_inter_closedSet_le`
- `Convex.Plank.two_mul_le_totalWidth_of_closedCovers_closedBall_fin_two_via_archimedes`
- `InnerProductSpace.exists_unit_abs_inner_ge_sin_pi_div_two_mul`
- `InnerProductSpace.unitCircleRegularVec`
- `InnerProductSpace.exists_abs_inner_unitCircleRegularVec_le`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Convex

/-! ### 1. Archimedes' hat-box theorem and Tarski's 2D disk proof -/

/-- Archimedes' hat-box revolution integral: for `0 < r` and `-r ≤ a ≤ b ≤ r`, the lateral
surface area of the spherical zone obtained by revolving `x ↦ √(r ^ 2 - x ^ 2)` on `[a, b]`
about the `x`-axis equals `2 * Real.pi * r * (b - a)`. -/
theorem archimedes_hatBox_integral {r a b : ℝ} (hr : 0 < r) (ha : -r ≤ a) (hab : a ≤ b)
    (hb : b ≤ r) :
    2 * Real.pi *
        ∫ x in a..b, √(r ^ 2 - x ^ 2) * √(1 + (deriv (fun t ↦ √(r ^ 2 - t ^ 2)) x) ^ 2) =
      2 * Real.pi * r * (b - a) := by
  have hcongr : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b →
      √(r ^ 2 - x ^ 2) * √(1 + (deriv (fun t ↦ √(r ^ 2 - t ^ 2)) x) ^ 2) = r := by
    have hne : ∀ᵐ x ∂volume, x ≠ r ∧ x ≠ -r := by
      rw [ae_iff, show {x : ℝ | ¬(x ≠ r ∧ x ≠ -r)} = ({r, -r} : Set ℝ) by
        ext x; by_cases h : x = r <;> simp [h]]
      exact (Set.toFinite ({r, -r} : Set ℝ)).measure_zero volume
    filter_upwards [hne] with x ⟨hxr, hxnr⟩ hx
    rw [Set.uIoc_of_le hab] at hx
    have hpos : 0 < r ^ 2 - x ^ 2 := by
      have h1 : -r < x := lt_of_le_of_ne (ha.trans hx.1.le) (Ne.symm hxnr)
      have h2 : x < r := lt_of_le_of_ne (hx.2.trans hb) hxr
      nlinarith
    have hderiv_sub : HasDerivAt (fun t ↦ r ^ 2 - t ^ 2) (-2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_sub (r ^ 2))
    have hderiv_sqrt : HasDerivAt (fun t ↦ √(r ^ 2 - t ^ 2))
        ((1 / (2 * √(r ^ 2 - x ^ 2))) * (-2 * x)) x :=
      (Real.hasDerivAt_sqrt hpos.ne').comp x hderiv_sub
    rw [hderiv_sqrt.deriv]
    have hs_pos : 0 < √(r ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hid : 1 + ((1 / (2 * √(r ^ 2 - x ^ 2))) * (-2 * x)) ^ 2 = r ^ 2 / (r ^ 2 - x ^ 2) := by
      field_simp [hpos.ne', hs_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring
    rw [hid, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
    field_simp [hs_pos.ne']
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma lintegral_inv_sqrt_sq_sub_Ioo {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in Set.Ioo (-R) R, ENNReal.ofReal (1 / √(R ^ 2 - y ^ 2)) = ENNReal.ofReal Real.pi := by
  let s : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let φ : ℝ → ℝ := fun θ ↦ R * Real.sin θ
  have hs : MeasurableSet s := measurableSet_Ioo
  have hφ_deriv : ∀ θ ∈ s, HasDerivWithinAt φ (R * Real.cos θ) s θ := fun θ _ ↦
    ((Real.hasDerivAt_sin θ).const_mul R).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ s := fun θ₁ h₁ θ₂ h₂ h ↦ Real.strictMonoOn_sin.injOn
    (Set.Ioo_subset_Icc_self h₁) (Set.Ioo_subset_Icc_self h₂) (mul_left_cancel₀ hR.ne' h)
  have hφ_img : φ '' s = Set.Ioo (-R) R := by
    ext y; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hgt : -1 < Real.sin θ := by
        rw [← Real.sin_pi_div_two, ← Real.sin_neg]
        exact Real.strictMonoOn_sin (Set.left_mem_Icc.mpr (by linarith [Real.pi_pos]))
          (Set.Ioo_subset_Icc_self hθ) hθ.1
      have hlt : Real.sin θ < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin (Set.Ioo_subset_Icc_self hθ)
          (Set.right_mem_Icc.mpr (by linarith [Real.pi_pos])) hθ.2
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hy
      refine ⟨Real.arcsin (y / R), ?_, ?_⟩
      · have hdiv : y / R ∈ Set.Ioo (-1 : ℝ) 1 :=
          ⟨(lt_div_iff₀ hR).mpr (by linarith [hy.1]), (div_lt_iff₀ hR).mpr (by linarith [hy.2])⟩
        rw [Set.mem_Ioo, ← Real.arcsin_neg_one, ← Real.arcsin_one]
        exact ⟨Real.strictMonoOn_arcsin (by simp) (Set.Ioo_subset_Icc_self hdiv) hdiv.1,
          Real.strictMonoOn_arcsin (Set.Ioo_subset_Icc_self hdiv) (by simp) hdiv.2⟩
      · dsimp only [φ]
        rw [Real.sin_arcsin ((le_div_iff₀ hR).mpr (by linarith [hy.1]))
          ((div_le_iff₀ hR).mpr (by linarith [hy.2]))]
        field_simp [hR.ne']
  rw [← hφ_img, lintegral_image_eq_lintegral_abs_deriv_mul hs hφ_deriv hφ_inj]
  have hcongr : Set.EqOn
      (fun θ ↦ ENNReal.ofReal |R * Real.cos θ| *
        ENNReal.ofReal (1 / √(R ^ 2 - (R * Real.sin θ) ^ 2)))
      (fun _ ↦ 1) s := fun θ hθ ↦ by
    dsimp only
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ; nlinarith
    rw [abs_of_pos (mul_pos hR hc), hsq, Real.sqrt_sq (mul_pos hR hc).le,
      ← ENNReal.ofReal_mul (mul_pos hR hc).le, mul_one_div_cancel (mul_pos hR hc).ne',
      ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun hs hcongr, setLIntegral_const, Real.volume_Ioo,
    show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, one_mul]

private noncomputable def planarFrameEquiv' (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := v 0 • u + v 1 • planarOrthVec u
  invFun x := WithLp.toLp 2 ![⟪x, u⟫, ⟪x, planarOrthVec u⟫]
  map_add' v w := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
  left_inv v := by
    ext i; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, inner_planarOrthVec,
      inner_planarOrthVec_left, norm_planarOrthVec, mul_zero, add_zero, zero_add]
    fin_cases i <;> simp
  right_inv x := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, planarOrthVec_apply_zero, planarOrthVec_apply_one]
    fin_cases i
    · simp only [Fin.zero_eta, planarOrthVec_apply_zero]; linear_combination (x 0) * hsq
    · simp only [Fin.mk_one, planarOrthVec_apply_one]; linear_combination (x 1) * hsq
  norm_map' v := by
    change ‖v 0 • u + v 1 • planarOrthVec u‖ = ‖v‖
    have h1 : ‖v 0 • u + v 1 • planarOrthVec u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu,
        norm_planarOrthVec, hu, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
        inner_smul_right, inner_planarOrthVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (v 0 • u + v 1 • planarOrthVec u), norm_nonneg v]

private lemma lintegral_hemisphereDensity_slice {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {I : Set ℝ} (hI : MeasurableSet I) :
    ∫⁻ x in {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | ⟪x, u⟫ ∈ I},
        ENNReal.ofReal (r / √(r ^ 2 - ‖x‖ ^ 2)) =
      ENNReal.ofReal (Real.pi * r) * volume (I ∩ Set.Ioo (-r) r) := by
  let U := planarFrameEquiv' u hu
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  let T : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := U ∘ e.symm
  have hmp : MeasurePreserving T volume volume := U.measurePreserving.comp
    (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm _)
  have hT_emb : MeasurableEmbedding T :=
    U.toHomeomorph.measurableEmbedding.comp e.symm.measurableEmbedding
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | ⟪x, u⟫ ∈ I}
  have hS : MeasurableSet S := measurableSet_closedBall.inter
    (hI.preimage (continuous_id.inner continuous_const).measurable)
  have hT_norm_sq : ∀ s y : ℝ, ‖T (s, y)‖ ^ 2 = s ^ 2 + y ^ 2 := fun s y ↦ by
    change ‖s • u + y • planarOrthVec u‖ ^ 2 = s ^ 2 + y ^ 2
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu,
      norm_planarOrthVec, hu, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left,
      inner_smul_right, inner_planarOrthVec]; ring
  have hT_inner : ∀ s y : ℝ, ⟪T (s, y), u⟫ = s := fun s y ↦ by
    change ⟪s • u + y • planarOrthVec u, u⟫ = s
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, inner_planarOrthVec_left]; ring
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (r / √(r ^ 2 - ‖x‖ ^ 2))
  rw [← hmp.setLIntegral_comp_preimage_emb hT_emb g S]
  have hpre : ∫⁻ p in T ⁻¹' S, g (T p) =
      ∫⁻ s, ∫⁻ y, (T ⁻¹' S).indicator
        (fun p ↦ ENNReal.ofReal (r / √(r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))) (s, y) := by
    rw [← lintegral_indicator (hS.preimage hmp.measurable)]
    have hfun : (T ⁻¹' S).indicator (fun p ↦ g (T p)) = (T ⁻¹' S).indicator
        (fun p ↦ ENNReal.ofReal (r / √(r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))) := by
      ext ⟨s, y⟩
      by_cases hp : (s, y) ∈ T ⁻¹' S
      · simp [Set.indicator_of_mem hp, g, hT_norm_sq]
      · simp [Set.indicator_of_notMem hp]
    rw [hfun, Measure.volume_eq_prod, lintegral_prod]
    exact (Measurable.indicator (by fun_prop) (hS.preimage hmp.measurable)).aemeasurable
  rw [hpre]
  have hinner_eq : ∀ s : ℝ,
      (∫⁻ y, (T ⁻¹' S).indicator
        (fun p ↦ ENNReal.ofReal (r / √(r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))) (s, y)) =
        (I ∩ Set.Ioo (-r) r).indicator (fun _ ↦ ENNReal.ofReal (Real.pi * r)) s := by
    intro s
    by_cases hs : s ∈ I ∩ Set.Ioo (-r) r
    · rw [Set.indicator_of_mem hs]
      have hRs_pos : 0 < √(r ^ 2 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.2.1, hs.2.2])
      have hsq_eq : √(r ^ 2 - s ^ 2) ^ 2 = r ^ 2 - s ^ 2 :=
        Real.sq_sqrt (by nlinarith [hs.2.1, hs.2.2])
      have hind :
          (fun y : ℝ ↦ (T ⁻¹' S).indicator
            (fun p ↦ ENNReal.ofReal (r / √(r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))) (s, y)) =
            (Set.Icc (-√(r ^ 2 - s ^ 2)) (√(r ^ 2 - s ^ 2))).indicator
              (fun y ↦ ENNReal.ofReal r *
                ENNReal.ofReal (1 / √(√(r ^ 2 - s ^ 2) ^ 2 - y ^ 2))) := by
        ext y
        have hmem : T (s, y) ∈ S ↔ y ∈ Set.Icc (-√(r ^ 2 - s ^ 2)) (√(r ^ 2 - s ^ 2)) := by
          simp only [S, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, hT_inner,
            hs.1, and_true, Set.mem_Icc]
          rw [← sq_le_sq₀ (norm_nonneg _) hr.le, hT_norm_sq,
            ← abs_le, ← sq_le_sq₀ (abs_nonneg _) hRs_pos.le, sq_abs, hsq_eq]
          constructor <;> intro h <;> linarith
        by_cases hy : y ∈ Set.Icc (-√(r ^ 2 - s ^ 2)) (√(r ^ 2 - s ^ 2))
        · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (hmem.mpr hy)), Set.indicator_of_mem hy,
            ← ENNReal.ofReal_mul hr.le, hsq_eq]; congr 1; ring_nf
        · rw [Set.indicator_of_notMem (by simpa [Set.mem_preimage] using mt hmem.mp hy),
            Set.indicator_of_notMem hy]
      rw [hind, lintegral_indicator measurableSet_Icc, ← setLIntegral_congr Ioo_ae_eq_Icc,
        lintegral_const_mul _ (by fun_prop), lintegral_inv_sqrt_sq_sub_Ioo hRs_pos,
        ← ENNReal.ofReal_mul hr.le, mul_comm r Real.pi]
    · rw [Set.indicator_of_notMem hs]
      have h0 : (fun y : ℝ ↦ (T ⁻¹' S).indicator
          (fun p ↦ ENNReal.ofReal (r / √(r ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))) (s, y)) =ᵐ[volume]
            (fun _ ↦ 0) := by
        filter_upwards [show ∀ᵐ y ∂volume, y ≠ (0 : ℝ) from by rw [ae_iff]; simp] with y hy
        rw [Set.indicator_of_notMem]; intro hmem
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Metric.mem_closedBall,
          dist_zero_right, hT_inner] at hmem
        have hsq := (sq_le_sq₀ (norm_nonneg _) hr.le).mpr hmem.1; rw [hT_norm_sq] at hsq
        have hIcc : s ∈ Set.Icc (-r) r := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hr.le).mp
          (by simpa [sq_abs] using (by nlinarith [sq_nonneg y] : s ^ 2 ≤ r ^ 2)))
        have hbound : s = r ∨ s = -r := by
          by_contra hnb
          exact hs ⟨hmem.2, lt_of_le_of_ne hIcc.1 (fun h ↦ hnb (Or.inr h.symm)),
            lt_of_le_of_ne hIcc.2 (fun h ↦ hnb (Or.inl h))⟩
        apply hy; rcases hbound with rfl | rfl <;> nlinarith
      rw [lintegral_congr_ae h0, lintegral_zero]
  simp_rw [hinner_eq]
  rw [lintegral_indicator (hI.inter measurableSet_Ioo), setLIntegral_const]

private lemma lintegral_hemisphereDensity_closedBall {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
        ENNReal.ofReal (r / √(r ^ 2 - ‖x‖ ^ 2)) =
      ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu₀ : ‖u₀‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have hset : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r =
      {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | ⟪x, u₀⟫ ∈ Set.univ} := by
    ext x; simp
  rw [hset, lintegral_hemisphereDensity_slice hr hu₀ MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, show r - -r = 2 * r by ring, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The upper-hemisphere surface area integral over the closed 2D disk of radius `r > 0` equals
`2 * Real.pi * r ^ 2`. -/
theorem hemisphere_surfaceArea_closedBall_fin_two {r : ℝ} (hr : 0 < r) :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, r / √(r ^ 2 - ‖x‖ ^ 2) =
      2 * Real.pi * r ^ 2 := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ r / √(r ^ 2 - ‖x‖ ^ 2)) := by
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ div_nonneg hr.le (Real.sqrt_nonneg _)) hmeas.aestronglyMeasurable,
    lintegral_hemisphereDensity_closedBall hr, ENNReal.toReal_ofReal (by positivity)]

namespace Plank

private lemma lintegral_hemisphereDensity_inter_closedSet_le {r : ℝ} (hr : 0 < r)
    (P : Plank (EuclideanSpace ℝ (Fin 2))) :
    ∫⁻ x in (P.closedSet ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r),
        ENNReal.ofReal (r / √(r ^ 2 - ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (Real.pi * r * P.width) := by
  let I : Set ℝ := Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2)
  have hset : P.closedSet ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r =
      {x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | ⟪x, P.unitNormal⟫ ∈ I} := by
    ext x
    simp only [Set.mem_inter_iff, mem_closedSet_iff, Set.mem_ofPred_eq, I, Set.mem_Icc, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith, by linarith⟩,
      fun ⟨h2, h1⟩ ↦ ⟨⟨by linarith, by linarith⟩, h2⟩⟩
  rw [hset, lintegral_hemisphereDensity_slice hr P.norm_unitNormal measurableSet_Icc]
  refine (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) (by positivity)).trans_eq
    ?_
  rw [Real.volume_Icc, show P.shift + P.width / 2 - (P.shift - P.width / 2) = P.width by ring,
    ← ENNReal.ofReal_mul (by positivity)]

/-- For any planar plank `P` and `r > 0`, the upper-hemisphere surface area over the intersection
`P.closedSet ∩ Metric.closedBall 0 r` is at most `Real.pi * r * P.width`. -/
theorem hemisphere_surfaceArea_inter_closedSet_le {r : ℝ} (hr : 0 < r)
    (P : Plank (EuclideanSpace ℝ (Fin 2))) :
    ∫ x in (P.closedSet ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r),
        r / √(r ^ 2 - ‖x‖ ^ 2) ≤
      Real.pi * r * P.width := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ r / √(r ^ 2 - ‖x‖ ^ 2)) := by
    fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ div_nonneg hr.le (Real.sqrt_nonneg _)) hmeas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_hemisphereDensity_inter_closedSet_le hr P)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg Real.pi_pos.le hr.le) P.width_nonneg))

/-- Tarski's disk covering theorem via Archimedes' hat-box surface area argument: any finite
collection of closed planks covering `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r` has
total width at least `2 * r`. -/
theorem two_mul_le_totalWidth_of_closedCovers_closedBall_fin_two_via_archimedes
    {r : ℝ} {C : Finset (Plank (EuclideanSpace ℝ (Fin 2)))}
    (hC : ClosedCovers C (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)) :
    2 * r ≤ totalWidth C := by
  by_cases hr : 0 < r
  · let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
    let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (r / √(r ^ 2 - ‖x‖ ^ 2))
    have hcov : B ⊆ ⋃ P ∈ C, P.closedSet ∩ B := fun x hx ↦ by
      rcases (closedCovers_iff C B).mp hC x hx with ⟨P, hP, hxP⟩
      exact Set.mem_biUnion hP ⟨hxP, hx⟩
    have hsub : ∀ S : Finset (Plank (EuclideanSpace ℝ (Fin 2))),
        ∫⁻ x in (⋃ P ∈ S, P.closedSet ∩ B), g x ≤ ∑ P ∈ S, ∫⁻ x in (P.closedSet ∩ B), g x := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert P S hPS ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hPS]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
    have hmain : ENNReal.ofReal (2 * Real.pi * r ^ 2) ≤
        ENNReal.ofReal (Real.pi * r * totalWidth C) :=
      calc ENNReal.ofReal (2 * Real.pi * r ^ 2)
          = ∫⁻ x in B, g x := (lintegral_hemisphereDensity_closedBall hr).symm
        _ ≤ ∫⁻ x in (⋃ P ∈ C, P.closedSet ∩ B), g x := lintegral_mono_set hcov
        _ ≤ ∑ P ∈ C, ∫⁻ x in (P.closedSet ∩ B), g x := hsub C
        _ ≤ ∑ P ∈ C, ENNReal.ofReal (Real.pi * r * P.width) :=
            Finset.sum_le_sum fun P _ ↦ lintegral_hemisphereDensity_inter_closedSet_le hr P
        _ = ENNReal.ofReal (Real.pi * r * totalWidth C) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ ↦
              mul_nonneg (mul_nonneg Real.pi_pos.le hr.le) P.width_nonneg),
              ← Finset.mul_sum, totalWidth_def]
    have hreal : 2 * Real.pi * r ^ 2 ≤ Real.pi * r * totalWidth C :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg Real.pi_pos.le hr.le)
        (totalWidth_nonneg C))).mp hmain
    have hpir : 0 < Real.pi * r := mul_pos Real.pi_pos hr
    nlinarith
  · exact le_trans (by linarith) (totalWidth_nonneg C)

end Plank

end Convex

/-! ### 2. Zhao--Ortega-Moreno real Hilbert zone theorem -/

namespace InnerProductSpace

private lemma exists_norm_one_forall_inner_ne_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n)
    (v : Fin n → H) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ i : Fin n, ⟪v i, u⟫ ≠ 0 := by
  have hsub : ∀ s : Finset (Fin n), ∃ x : H, x ≠ 0 ∧ ∀ i ∈ s, ⟪v i, x⟫ ≠ 0 := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty =>
      refine ⟨v ⟨0, hn⟩, fun h0 ↦ ?_, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      have h1 := hv ⟨0, hn⟩; rw [h0, norm_zero] at h1; norm_num at h1
    | @insert i s _ ih =>
      rcases ih with ⟨x, hx0, hxs⟩
      by_cases hix : ⟪v i, x⟫ = 0
      · obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
          (insert 0 (s.image fun j ↦ -⟪v j, x⟫ / ⟪v j, v i⟫))
        have ht0 : t ≠ 0 := fun h ↦ ht (by rw [h]; exact Finset.mem_insert_self 0 _)
        have hvi_ne : ⟪v i, x + t • v i⟫ ≠ 0 := by
          rw [inner_add_right, inner_smul_right, hix, real_inner_self_eq_norm_sq, hv i,
            one_pow, mul_one, zero_add]; exact ht0
        refine ⟨x + t • v i, fun hsum ↦ hvi_ne (by rw [hsum, inner_zero_right]), fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hvi_ne
        · intro h0; rw [inner_add_right, inner_smul_right] at h0
          have hji : ⟪v j, v i⟫ ≠ 0 := fun hz ↦ hxs j hj (by rwa [hz, mul_zero, add_zero] at h0)
          exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨j, hj, by field_simp [hji]; linarith⟩))
      · exact ⟨x, hx0, fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hix) (hxs j)⟩
  rcases hsub Finset.univ with ⟨x, hx0, hx⟩
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx0, fun i ↦ ?_⟩
  rw [inner_smul_right]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx0)) (hx i (Finset.mem_univ i))

private lemma exists_orth_perturbation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} (hn : 2 ≤ n)
    {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hsmall : |⟪v, u⟫| < Real.sin (Real.pi / (2 * n))) :
    ∃ w : H, ⟪u, w⟫ = 0 ∧ ‖w‖ < 1 ∧
      ⟪v, Real.cos (Real.pi / (2 * n)) • u + Real.sin (Real.pi / (2 * n)) • w⟫ = 0 := by
  let θ₀ : ℝ := Real.pi / (2 * n)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hθ₀_lt : θ₀ < Real.pi / 2 := by
    dsimp only [θ₀]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith)
  have hcos_pos : 0 < Real.cos θ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₀_lt⟩
  have hsin_lt : Real.sin θ₀ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hθ₀_lt.le⟩
      (by constructor <;> linarith [Real.pi_pos]) hθ₀_lt
  let c : ℝ := ⟪v, u⟫
  have hc_sq : c ^ 2 < Real.sin θ₀ ^ 2 := by
    have hlt := abs_lt.mp (by simpa [c] using hsmall); exact sq_lt_sq' hlt.1 hlt.2
  have h1c_pos : 0 < 1 - c ^ 2 := by
    have : Real.sin θ₀ ^ 2 < 1 := by nlinarith [hsin_pos, hsin_lt]
    linarith
  let vp : H := v - c • u
  have hvp_orth : ⟪u, vp⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      real_inner_comm]; simp [c]
  have hvp_norm_sq : ‖vp‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, hv, one_pow,
      inner_smul_right]
    change 1 - 2 * (c * c) + c ^ 2 = 1 - c ^ 2; ring
  have hvp_inner : ⟪v, vp⟫ = 1 - c ^ 2 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow]
    change 1 - c * c = 1 - c ^ 2; ring
  let α : ℝ := -(c * Real.cos θ₀) / (Real.sin θ₀ * (1 - c ^ 2))
  refine ⟨α • vp, by rw [inner_smul_right, hvp_orth, mul_zero], ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, ← Real.sqrt_sq (norm_nonneg vp), hvp_norm_sq]
    have hsqrt_gt : Real.cos θ₀ < √(1 - c ^ 2) := by
      have hcos_sq : Real.cos θ₀ ^ 2 = 1 - Real.sin θ₀ ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ₀; linarith
      rw [← Real.sqrt_sq hcos_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hα_abs : |α| = |c| * Real.cos θ₀ / (Real.sin θ₀ * (1 - c ^ 2)) := by
      dsimp only [α]; rw [abs_div, abs_neg, abs_mul, abs_of_pos hcos_pos,
        abs_of_pos (mul_pos hsin_pos h1c_pos)]
    have hprod : |α| * √(1 - c ^ 2) = (|c| / Real.sin θ₀) * (Real.cos θ₀ / √(1 - c ^ 2)) := by
      rw [hα_abs]; have hsq : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1c_pos.le
      field_simp [hsin_pos.ne', h1c_pos.ne', (Real.sqrt_pos.mpr h1c_pos).ne']; rw [hsq]
    rw [hprod]
    have h1 : |c| / Real.sin θ₀ < 1 := (div_lt_one hsin_pos).mpr hsmall
    have h2 : Real.cos θ₀ / √(1 - c ^ 2) < 1 :=
      (div_lt_one (Real.sqrt_pos.mpr h1c_pos)).mpr hsqrt_gt
    nlinarith [div_nonneg (abs_nonneg c) hsin_pos.le,
      div_nonneg hcos_pos.le (Real.sqrt_pos.mpr h1c_pos).le]
  · rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hvp_inner]
    change Real.cos θ₀ * c + Real.sin θ₀ * (α * (1 - c ^ 2)) = 0
    dsimp only [α]; field_simp [hsin_pos.ne', h1c_pos.ne']; ring

private lemma zhao_lower_roots {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_abs_lt_one : ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 Real.pi → |f θ| < 1)
    (hf_zero : f 0 = 1) (hf_pi2n : f (Real.pi / (2 * n)) = 0)
    (hf_shift : ∀ θ : ℝ, f (θ + Real.pi) = (-1) ^ n * f θ) :
    ∃ allRoots : Fin (2 * n) → ℝ, Function.Injective allRoots ∧
      (∀ j, allRoots j ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ j, f (allRoots j) - Real.cos (n * allRoots j) = 0) := by
  let g : ℝ → ℝ := fun θ ↦ f θ - Real.cos (n * θ)
  have hg_cont : Continuous g := hf_cont.sub (by fun_prop)
  have hg_zero : g 0 = 0 := by simp [g, hf_zero]
  have hg_pi2n : g (Real.pi / (2 * n)) = 0 := by
    have hmul : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    simp [g, hf_pi2n, hmul, Real.cos_pi_div_two]
  have hg_shift : ∀ θ : ℝ, g (θ + Real.pi) = (-1) ^ n * g θ := fun θ ↦ by
    have hcos_shift : Real.cos (n * (θ + Real.pi)) = (-1) ^ n * Real.cos (n * θ) := by
      rw [mul_add, Real.cos_add_nat_mul_pi]
    dsimp only [g]; rw [hf_shift, hcos_shift]; ring
  have hmid_roots : ∀ k : Fin (n - 2),
      ∃ r ∈ Set.Ioo (((k : ℝ) + 1) * Real.pi / n) (((k : ℝ) + 2) * Real.pi / n), g r = 0 := by
    intro k
    let a : ℝ := ((k : ℝ) + 1) * Real.pi / n
    let b : ℝ := ((k : ℝ) + 2) * Real.pi / n
    have hk_lt : ∀ m : ℕ, (k : ℕ) + m < n → ((k : ℝ) + m) * Real.pi / n < Real.pi := fun m hm ↦
      (div_lt_iff₀ (by positivity)).mpr (by
        have : (k : ℝ) + m < n := by exact_mod_cast hm
        nlinarith [Real.pi_pos])
    have hab : a ≤ b := by dsimp only [a, b]; gcongr; linarith
    have hfa := abs_lt.mp (hf_abs_lt_one ⟨by positivity, hk_lt 1 (by omega)⟩)
    have hfb := abs_lt.mp (hf_abs_lt_one ⟨by positivity, hk_lt 2 (by omega)⟩)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hck : ∀ m : ℕ, Real.cos (n * (((k : ℝ) + m) * Real.pi / n)) = (-1) ^ ((k : ℕ) + m) :=
      fun m ↦ by
        rw [show (n : ℝ) * (((k : ℝ) + m) * Real.pi / n) = ((k : ℕ) + m : ℕ) * Real.pi by
          push_cast; field_simp [hn0], Real.cos_nat_mul_pi]
    have hca : Real.cos (n * a) = (-1) ^ ((k : ℕ) + 1) := by dsimp only [a]; simpa using hck 1
    have hcb : Real.cos (n * b) = (-1) ^ ((k : ℕ) + 2) := by dsimp only [b]; simpa using hck 2
    rcases Nat.even_or_odd ((k : ℕ) + 1) with heven | hodd
    · have hpow1 : ((-1 : ℝ) ^ ((k : ℕ) + 1)) = 1 := heven.neg_one_pow
      have hpow2 : ((-1 : ℝ) ^ ((k : ℕ) + 2)) = -1 := by rw [pow_succ, hpow1]; norm_num
      exact intermediate_value_Ioo hab hg_cont.continuousOn
        ⟨by dsimp only [g]; rw [hca, hpow1]; linarith [hfa.2],
         by dsimp only [g]; rw [hcb, hpow2]; linarith [hfb.1]⟩
    · have hpow1 : ((-1 : ℝ) ^ ((k : ℕ) + 1)) = -1 := hodd.neg_one_pow
      have hpow2 : ((-1 : ℝ) ^ ((k : ℕ) + 2)) = 1 := by rw [pow_succ, hpow1]; norm_num
      exact intermediate_value_Ioo' hab hg_cont.continuousOn
        ⟨by dsimp only [g]; rw [hcb, hpow2]; linarith [hfb.2],
         by dsimp only [g]; rw [hca, hpow1]; linarith [hfa.1]⟩
  choose r_mid hr_mid_mem hr_mid_zero using hmid_roots
  let halfRoots : Fin n → ℝ := fun j ↦
    if hj0 : j.1 = 0 then 0
    else if hj1 : j.1 = 1 then Real.pi / (2 * n)
    else r_mid ⟨j.1 - 2, by omega⟩
  have hhalf_lt : ∀ j : Fin n, 0 ≤ halfRoots j ∧ halfRoots j < Real.pi := fun j ↦ by
    dsimp only [halfRoots]; split_ifs with h0 h1
    · exact ⟨le_rfl, Real.pi_pos⟩
    · refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    · have hm := hr_mid_mem ⟨j.1 - 2, by omega⟩
      have hhi : (((j.1 - 2 : ℕ) : ℝ) + 2) * Real.pi / n < Real.pi :=
        (div_lt_iff₀ (by positivity)).mpr (by
          have : ((j.1 - 2 : ℕ) : ℝ) + 2 < n := by
            exact_mod_cast (by omega : (j.1 - 2 : ℕ) + 2 < n)
          nlinarith [Real.pi_pos])
      exact ⟨(lt_trans (by positivity) hm.1).le, hm.2.trans hhi⟩
  have hhalf_zero : ∀ j : Fin n, g (halfRoots j) = 0 := fun j ↦ by
    dsimp only [halfRoots]; split_ifs <;> [exact hg_zero; exact hg_pi2n; exact hr_mid_zero _]
  have hhalf_mono : StrictMono halfRoots := fun j₁ j₂ hj ↦ by
    have hlt : j₁.1 < j₂.1 := hj
    dsimp only [halfRoots]; split_ifs <;> try omega
    · positivity
    · exact lt_trans (by positivity) (hr_mid_mem ⟨j₂.1 - 2, by omega⟩).1
    · have h1_lt : Real.pi / (2 * n) < Real.pi / n := div_lt_div_of_pos_left Real.pi_pos
        (by positivity) (by linarith [show (0 : ℝ) < n by positivity])
      have hle : Real.pi / n ≤ (((j₂.1 - 2 : ℕ) : ℝ) + 1) * Real.pi / n :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_pos.le
          (by exact_mod_cast (by omega : 1 ≤ (j₂.1 - 2 : ℕ) + 1))) (by positivity)
      exact h1_lt.trans (hle.trans_lt (hr_mid_mem ⟨j₂.1 - 2, by omega⟩).1)
    · have hle : (((j₁.1 - 2 : ℕ) : ℝ) + 2) * Real.pi / n ≤
          (((j₂.1 - 2 : ℕ) : ℝ) + 1) * Real.pi / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : (j₁.1 - 2 : ℕ) + 2 ≤ (j₂.1 - 2 : ℕ) + 1))
          Real.pi_pos.le) (by positivity)
      exact (hr_mid_mem ⟨j₁.1 - 2, by omega⟩).2.trans
        (hle.trans_lt (hr_mid_mem ⟨j₂.1 - 2, by omega⟩).1)
  let allRoots : Fin (2 * n) → ℝ := fun j ↦
    if hj : j.1 < n then halfRoots ⟨j.1, hj⟩ else halfRoots ⟨j.1 - n, by omega⟩ + Real.pi
  refine ⟨allRoots, ?_, ?_, ?_⟩
  · intro j₁ j₂ heq
    dsimp only [allRoots] at heq; split_ifs at heq with h1 h2 h2'
    · exact Fin.ext (Fin.mk.inj (hhalf_mono.injective heq))
    · linarith [(hhalf_lt ⟨j₁.1, h1⟩).2, (hhalf_lt ⟨j₂.1 - n, by omega⟩).1]
    · linarith [(hhalf_lt ⟨j₁.1 - n, by omega⟩).1, (hhalf_lt ⟨j₂.1, h2'⟩).2]
    · have hfin : (⟨j₁.1 - n, by omega⟩ : Fin n) = ⟨j₂.1 - n, by omega⟩ :=
        hhalf_mono.injective (by linarith)
      exact Fin.ext (by have := Fin.mk.inj hfin; omega)
  · intro j; dsimp only [allRoots]; split_ifs with hj
    · exact ⟨(hhalf_lt ⟨j.1, hj⟩).1, by linarith [(hhalf_lt ⟨j.1, hj⟩).2, Real.pi_pos]⟩
    · exact ⟨by linarith [(hhalf_lt ⟨j.1 - n, by omega⟩).1, Real.pi_pos],
        by linarith [(hhalf_lt ⟨j.1 - n, by omega⟩).2]⟩
  · intro j; dsimp only [allRoots]; split_ifs with hj
    · exact hhalf_zero ⟨j.1, hj⟩
    · change g (halfRoots ⟨j.1 - n, by omega⟩ + Real.pi) = 0
      rw [hg_shift, hhalf_zero, mul_zero]

private lemma zhao_poly_roots_le {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ℝ)
    (hsum_c : ∑ i : Fin n, c i = 0)
    (hg_pi_n : (∏ i : Fin n, (Real.cos (Real.pi / n) + c i * Real.sin (Real.pi / n))) -
      Real.cos (n * (Real.pi / n)) ≠ 0)
    (allRoots : Fin (2 * n) → ℝ) (hall_inj : Function.Injective allRoots)
    (hall_mem : ∀ j, allRoots j ∈ Set.Ico 0 (2 * Real.pi))
    (hall_zero : ∀ j, (∏ i : Fin n, (Real.cos (allRoots j) + c i * Real.sin (allRoots j))) -
      Real.cos (n * allRoots j) = 0) :
    False := by
  let a : Fin n → ℂ := fun i ↦ (1 - Complex.I * (c i : ℂ)) / 2
  let b : Fin n → ℂ := fun i ↦ (1 + Complex.I * (c i : ℂ)) / 2
  let Q : Polynomial ℂ :=
    (∏ i : Fin n, (Polynomial.C (a i) * Polynomial.X ^ 2 + Polynomial.C (b i))) -
      Polynomial.C (1 / 2 : ℂ) * (Polynomial.X ^ (2 * n) + 1)
  have hQ_eval : ∀ θ : ℝ, Q.eval (Complex.exp (Complex.I * θ)) =
      (Complex.exp (Complex.I * θ)) ^ n *
        (((∏ i : Fin n, (Real.cos θ + c i * Real.sin θ)) -
          Real.cos (n * θ) : ℝ) : ℂ) := fun θ ↦ by
    set z : ℂ := Complex.exp (Complex.I * θ)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_inv : z⁻¹ = Complex.exp (-(Complex.I * θ)) := (Complex.exp_neg _).symm
    have hcos_c : (Real.cos θ : ℂ) = (z + z⁻¹) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; simp [z, hz_inv, mul_comm (θ : ℂ) Complex.I]
    have hsin_c : (Real.sin θ : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin,
        show Complex.exp (-(θ : ℂ) * Complex.I) = z⁻¹ by rw [hz_inv]; congr 1; ring,
        show Complex.exp ((θ : ℂ) * Complex.I) = z by dsimp only [z]; congr 1; ring,
        inv_eq_one_div z]
      field_simp [hz_ne, Complex.I_ne_zero]; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
    have hcosn_c : (Real.cos (n * θ) : ℂ) = (z ^ n + (z⁻¹) ^ n) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos,
        show Complex.exp (↑(n * θ) * Complex.I) = z ^ n by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
        show Complex.exp (-↑(n * θ) * Complex.I) = (z⁻¹) ^ n by
          rw [hz_inv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hfactor : ∀ i : Fin n,
        a i * z ^ 2 + b i = z * ((Real.cos θ : ℂ) + (c i : ℂ) * (Real.sin θ : ℂ)) := fun i ↦ by
      rw [hcos_c, hsin_c]; dsimp only [a, b]; field_simp [hz_ne, Complex.I_ne_zero]
      linear_combination -(z ^ 2 - 1) * (c i : ℂ) * Complex.I_mul_I
    have hprod_c : (∏ i : Fin n, (a i * z ^ 2 + b i)) =
        z ^ n * ((∏ i : Fin n, (Real.cos θ + c i * Real.sin θ) : ℝ) : ℂ) := by
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1; push_cast; rfl
    have hcos_pow : (1 / 2 : ℂ) * (z ^ (2 * n) + 1) = z ^ n * (Real.cos (n * θ) : ℂ) := by
      have hzz : z ^ n * (z⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow]
      rw [hcosn_c, show z ^ (2 * n) = z ^ n * z ^ n by rw [two_mul, pow_add]]
      linear_combination -(1 / 2 : ℂ) * hzz
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [hprod_c, hcos_pow, ← mul_sub]; push_cast; rfl
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval (Complex.exp (Complex.I * ↑(Real.pi / n)))) h0
    rw [Polynomial.eval_zero, hQ_eval] at hev
    exact mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.mpr hg_pi_n) hev
  have hQ_deg : Q.natDegree ≤ 2 * n := by
    have hdeg_i : ∀ i : Fin n,
        (Polynomial.C (a i) * Polynomial.X ^ 2 + Polynomial.C (b i)).natDegree ≤ 2 := fun i ↦
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_C_mul_X_pow_le _ _) (by simp))
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hdeg_i i).trans_eq
        (by simp [mul_comm])))
      ((Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))))
  have hab_one : ∀ i : Fin n, a i + b i = 1 := fun i ↦ by dsimp only [a, b]; ring
  have hQ_r1 : Q.IsRoot 1 := by
    simp only [Polynomial.IsRoot, Q, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, one_pow, mul_one, hab_one, Finset.prod_const_one]; norm_num
  have hQ_rm1 : Q.IsRoot (-1) := by
    simp only [Polynomial.IsRoot, Q, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, neg_one_sq, mul_one, hab_one, Finset.prod_const_one,
      show (-1 : ℂ) ^ (2 * n) = 1 from by rw [pow_mul]; norm_num]; norm_num
  have hQ_deriv : Polynomial.derivative Q =
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (a j) * Polynomial.X ^ 2 + Polynomial.C (b j))) *
          (Polynomial.C (2 * a i) * Polynomial.X)) -
        Polynomial.C (n : ℂ) * Polynomial.X ^ (2 * n - 1) := by
    have hdp : Polynomial.derivative
        (∏ i : Fin n, (Polynomial.C (a i) * Polynomial.X ^ 2 + Polynomial.C (b i))) =
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i,
          (Polynomial.C (a j) * Polynomial.X ^ 2 + Polynomial.C (b j))) *
            (Polynomial.C (2 * a i) * Polynomial.X) := by
      rw [Polynomial.derivative_prod_finset]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat,
        ← mul_assoc, ← Polynomial.C_mul, mul_comm (a i) 2]
    simp only [Q, Polynomial.derivative_sub, hdp, Polynomial.derivative_C_mul,
      Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero]
    congr 1; rw [← mul_assoc, ← Polynomial.C_mul]; congr 2; push_cast; ring
  have hcc : ∑ i : Fin n, (c i : ℂ) = 0 := by exact_mod_cast hsum_c
  have hsum_2a : ∑ i : Fin n, 2 * a i = (n : ℂ) := by
    simp only [a, mul_div_cancel₀ _ (two_ne_zero' ℂ), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hcc, mul_zero,
      sub_zero]
  have hdQ_r1 : (Polynomial.derivative Q).IsRoot 1 := by
    rw [Polynomial.IsRoot, hQ_deriv, ← Polynomial.coe_evalRingHom]
    simp only [map_sub, map_sum, map_mul, map_prod, map_add, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one, hab_one, Finset.prod_const_one,
      one_mul, hsum_2a, sub_self]
  have hdQ_rm1 : (Polynomial.derivative Q).IsRoot (-1) := by
    have hpow : (-1 : ℂ) ^ (2 * n - 1) = -1 := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_add, pow_mul]; norm_num
    rw [Polynomial.IsRoot, hQ_deriv, ← Polynomial.coe_evalRingHom]
    simp only [map_sub, map_sum, map_mul, map_prod, map_add, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, neg_one_sq, mul_one, hab_one, Finset.prod_const_one,
      one_mul, hpow, mul_neg_one, Finset.sum_neg_distrib, hsum_2a, sub_self]
  have hmult : ∀ z : ℂ, Q.IsRoot z → (Polynomial.derivative Q).IsRoot z →
      2 ≤ Q.roots.count z := fun z h1 h2 ↦ by
    rw [Polynomial.count_roots]
    exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hQ_ne).mpr ⟨h1, h2⟩
  let zRoots : Fin (2 * n) → ℂ := fun j ↦ Complex.exp (Complex.I * (allRoots j : ℂ))
  have hz_inj : Function.Injective zRoots := fun j₁ j₂ heq ↦ by
    rcases Complex.exp_eq_exp_iff_exists_int.mp heq with ⟨k, hk⟩
    have hre : allRoots j₁ = allRoots j₂ + k * (2 * Real.pi) := by
      have him := congrArg Complex.im hk; simp [mul_comm _ Complex.I] at him; linarith
    have hk0 : k = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [(hall_mem j₁).1, (hall_mem j₂).2, Real.pi_pos]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
        nlinarith [(hall_mem j₁).2, (hall_mem j₂).1, Real.pi_pos]
    subst hk0; exact hall_inj (by simpa using hre)
  let S' : Finset ℂ := Finset.univ.image zRoots
  have hS'_card : S'.card = 2 * n :=
    (Finset.card_image_of_injective _ hz_inj).trans (Finset.card_fin _)
  have hS'_roots : ∀ z ∈ S', z ∈ Q.roots := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, hQ_eval, hall_zero j]; simp
  let U : Finset ℂ := insert 1 (insert (-1) S')
  have hle_mult : U.val + ({1, -1} : Multiset ℂ) ≤ Q.roots := by
    rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_add]
    have hxU := Multiset.nodup_iff_count_le_one.mp U.nodup x
    by_cases hx1 : x = 1
    · subst hx1
      have : ({1, -1} : Multiset ℂ).count 1 = 1 := by simp [show (1 : ℂ) ≠ -1 by norm_num]
      linarith [hmult _ hQ_r1 hdQ_r1]
    · by_cases hxm1 : x = -1
      · subst hxm1
        have : ({1, -1} : Multiset ℂ).count (-1) = 1 := by simp [show (-1 : ℂ) ≠ 1 by norm_num]
        linarith [hmult _ hQ_rm1 hdQ_rm1]
      · rw [show ({1, -1} : Multiset ℂ).count x = 0 by simp [hx1, hxm1], add_zero]
        by_cases hx_mem : x ∈ U
        · exact hxU.trans (Multiset.count_pos.mpr
            (hS'_roots x (by simpa [U, hx1, hxm1] using hx_mem)))
        · rw [Multiset.count_eq_zero.mpr (by simpa using hx_mem)]; exact Nat.zero_le _
  have hU : S'.card ≤ U.card :=
    Finset.card_le_card ((Finset.subset_insert (-1) S').trans (Finset.subset_insert 1 _))
  have hmc := Multiset.card_le_card hle_mult
  rw [Multiset.card_add, Finset.card_val, show ({1, -1} : Multiset ℂ).card = 2 by simp] at hmc
  have hdeg_ge : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  omega

private lemma zhao_root_contradiction {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 2 ≤ n) (v : Fin n → H) (u₀ w : H)
    (hu₀ : ‖u₀‖ = 1) (hw_orth : ⟪u₀, w⟫ = 0) (hw_lt : ‖w‖ < 1)
    (hmax : IsMaxOn (fun u : H ↦ ∏ i : Fin n, |⟪v i, u⟫|) (Metric.sphere 0 1) u₀)
    (hprod_pos : 0 < ∏ i : Fin n, |⟪v i, u₀⟫|)
    {i₀ : Fin n}
    (hperp : ⟪v i₀, Real.cos (Real.pi / (2 * n)) • u₀ +
      Real.sin (Real.pi / (2 * n)) • w⟫ = 0) :
    False := by
  have hu_ne : ∀ i : Fin n, ⟪v i, u₀⟫ ≠ 0 := fun i hi ↦ by
    have : (∏ j : Fin n, |⟪v j, u₀⟫|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    linarith
  let uθ : ℝ → H := fun θ ↦ Real.cos θ • u₀ + Real.sin θ • w
  let c : Fin n → ℝ := fun i ↦ ⟪v i, w⟫ / ⟪v i, u₀⟫
  let f : ℝ → ℝ := fun θ ↦ ∏ i : Fin n, (Real.cos θ + c i * Real.sin θ)
  have hf_eq : ∀ θ : ℝ, f θ = ∏ i : Fin n, (⟪v i, uθ θ⟫ / ⟪v i, u₀⟫) := fun θ ↦
    Finset.prod_congr rfl fun i _ ↦ by
      rw [inner_add_right, inner_smul_right, inner_smul_right]; dsimp only [c]; field_simp [hu_ne i]
  have huθ_norm_sq : ∀ θ : ℝ, ‖uθ θ‖ ^ 2 = Real.cos θ ^ 2 + Real.sin θ ^ 2 * ‖w‖ ^ 2 := fun θ ↦ by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₀,
      mul_one, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hw_orth, mul_zero,
      mul_zero, mul_zero, add_zero]
  have hf_bound : ∀ θ : ℝ, |f θ| ≤ ‖uθ θ‖ ^ n := fun θ ↦ by
    by_cases h0 : uθ θ = 0
    · rw [hf_eq, Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp [h0])]
      simp [h0]
    · have hp : 0 < ‖uθ θ‖ := norm_pos_iff.mpr h0
      have hu' : ‖uθ θ‖⁻¹ • uθ θ ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]; exact norm_smul_inv_norm h0
      have hps : (∏ i : Fin n, |⟪v i, uθ θ⟫|) =
          ‖uθ θ‖ ^ n * ∏ i : Fin n, |⟪v i, ‖uθ θ‖⁻¹ • uθ θ⟫| := by
        calc (∏ i : Fin n, |⟪v i, uθ θ⟫|)
            = ∏ i : Fin n, (‖uθ θ‖ * |⟪v i, ‖uθ θ‖⁻¹ • uθ θ⟫|) :=
              Finset.prod_congr rfl fun i _ ↦ by
                rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hp), ← mul_assoc,
                  mul_inv_cancel₀ hp.ne', one_mul]
          _ = ‖uθ θ‖ ^ n * ∏ i : Fin n, |⟪v i, ‖uθ θ‖⁻¹ • uθ θ⟫| := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hf_eq, Finset.abs_prod]; simp_rw [abs_div]
      rw [Finset.prod_div_distrib, hps, div_le_iff₀ hprod_pos]
      exact mul_le_mul_of_nonneg_left (hmax hu') (pow_nonneg hp.le n)
  have hf_abs_le_one : ∀ θ : ℝ, |f θ| ≤ 1 := fun θ ↦ by
    have hsq : ‖uθ θ‖ ^ 2 ≤ 1 := by
      rw [huθ_norm_sq]; have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    exact (hf_bound θ).trans (pow_le_one₀ (norm_nonneg _) (by nlinarith [norm_nonneg (uθ θ)]))
  have hf_abs_lt_one : ∀ {θ : ℝ}, θ ∈ Set.Ioo 0 Real.pi → |f θ| < 1 := fun {θ} hθ ↦ by
    have hsq : ‖uθ θ‖ ^ 2 < 1 := by
      rw [huθ_norm_sq]; have h1 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
    exact (hf_bound θ).trans_lt (pow_lt_one₀ (norm_nonneg _) (by nlinarith [norm_nonneg (uθ θ)])
      (by omega))
  have hf_zero : f 0 = 1 := by simp [f]
  have hf_pi2n : f (Real.pi / (2 * n)) = 0 := by
    rw [hf_eq]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [uθ, hperp])
  have hf_shift : ∀ θ : ℝ, f (θ + Real.pi) = (-1) ^ n * f θ := fun θ ↦ by
    calc f (θ + Real.pi) = ∏ i : Fin n, (-(Real.cos θ + c i * Real.sin θ)) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [Real.cos_add_pi, Real.sin_add_pi]; ring
      _ = (-1) ^ n * f θ := by rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hf_max : IsLocalMax f 0 := Filter.Eventually.of_forall fun θ ↦
    (le_abs_self _).trans ((hf_abs_le_one θ).trans_eq hf_zero.symm)
  have hf_hasDeriv : HasDerivAt f (∑ i : Fin n, c i) 0 := by
    simpa [f] using HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i θ ↦ Real.cos θ + c i * Real.sin θ) (x := (0 : ℝ))
      fun i _ ↦ (Real.hasDerivAt_cos 0).add ((Real.hasDerivAt_sin 0).const_mul (c i))
  have hsum_c : ∑ i : Fin n, c i = 0 := by rw [← hf_hasDeriv.deriv, hf_max.deriv_eq_zero]
  have hg_pi_n : f (Real.pi / n) - Real.cos (n * (Real.pi / n)) ≠ 0 := by
    have hmem : Real.pi / n ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by
      rw [div_lt_iff₀ (by positivity)]; have : (1 : ℝ) < n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]⟩
    have hf_gt := (abs_lt.mp (hf_abs_lt_one hmem)).1
    have hmul : (n : ℝ) * (Real.pi / n) = Real.pi := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    rw [hmul, Real.cos_pi]; linarith
  obtain ⟨allRoots, hall_inj, hall_mem, hall_zero⟩ :=
    zhao_lower_roots hn (by fun_prop) hf_abs_lt_one hf_zero hf_pi2n hf_shift
  exact zhao_poly_roots_le hn c hsum_c hg_pi_n allRoots hall_inj hall_mem hall_zero

private lemma zhao_real_hilbert_zone_fd {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {n : ℕ} (hn : 2 ≤ n) (v : Fin n → H) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ u : H, ‖u‖ = 1 ∧ ∀ i : Fin n, Real.sin (Real.pi / (2 * n)) ≤ |⟪v i, u⟫| := by
  let obj : H → ℝ := fun u ↦ ∏ i : Fin n, |⟪v i, u⟫|
  have hne : (Metric.sphere (0 : H) 1).Nonempty := ⟨v ⟨0, by omega⟩, by simp [hv]⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    (isCompact_sphere (0 : H) 1).exists_isMaxOn hne (by fun_prop : Continuous obj).continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
  obtain ⟨u₁, hu₁_norm, hu₁_ne⟩ := exists_norm_one_forall_inner_ne_zero (by omega) v hv
  have hprod_pos : 0 < obj u₀ :=
    (Finset.prod_pos fun i _ ↦ abs_pos.mpr (hu₁_ne i)).trans_le (hu₀_max (by simp [hu₁_norm]))
  refine ⟨u₀, hu₀_norm, fun i ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨w, hw_orth, hw_lt, hperp⟩ := exists_orth_perturbation hn hu₀_norm (hv i) hlt
  exact zhao_root_contradiction hn v u₀ w hu₀_norm hw_orth hw_lt hu₀_max hprod_pos hperp

/-- **Zhao--Ortega-Moreno real Hilbert zone theorem**: for any `n ≥ 1` unit vectors `v : Fin n → E`
in a real inner product space `E`, there exists a unit vector `u : E` such that
`Real.sin (Real.pi / (2 * n)) ≤ |⟪v i, u⟫|` for every `i : Fin n`. -/
theorem exists_unit_abs_inner_ge_sin_pi_div_two_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n)
    (v : Fin n → E) (hv : ∀ i, ‖v i‖ = 1) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ i : Fin n, Real.sin (Real.pi / (2 * n)) ≤ |⟪v i, u⟫| := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · refine ⟨v 0, hv 0, fun i ↦ ?_⟩
    rw [Fin.eq_zero i, real_inner_self_eq_norm_sq, hv 0, one_pow, abs_one]
    simp [Real.sin_pi_div_two]
  · let H₀ : Submodule ℝ E := Submodule.span ℝ (Set.range v)
    have hfd : FiniteDimensional ℝ H₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    obtain ⟨u, hu_norm, hu_ge⟩ :=
      @zhao_real_hilbert_zone_fd H₀ _ _ hfd n hn2 (fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩)
        (fun i ↦ hv i)
    exact ⟨u, hu_norm, fun i ↦ hu_ge i⟩

/-! ### 3. Sharpness witness on `EuclideanSpace ℝ (Fin 2)` -/

/-- Equally spaced unit vectors `(cos (k * π / n), sin (k * π / n))` in
`EuclideanSpace ℝ (Fin 2)` for `0 ≤ k < n`. -/
noncomputable def unitCircleRegularVec (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (k * Real.pi / n), Real.sin (k * Real.pi / n)]

lemma unitCircleRegularVec_def (n : ℕ) (k : Fin n) :
    unitCircleRegularVec n k =
      WithLp.toLp 2 ![Real.cos (k * Real.pi / n), Real.sin (k * Real.pi / n)] := rfl

@[simp, grind =] lemma unitCircleRegularVec_apply_zero (n : ℕ) (k : Fin n) :
    unitCircleRegularVec n k 0 = Real.cos (k * Real.pi / n) := rfl

@[simp, grind =] lemma unitCircleRegularVec_apply_one (n : ℕ) (k : Fin n) :
    unitCircleRegularVec n k 1 = Real.sin (k * Real.pi / n) := rfl

/-- Every `unitCircleRegularVec n k` has unit Euclidean norm. -/
@[simp] lemma norm_unitCircleRegularVec (n : ℕ) (k : Fin n) :
    ‖unitCircleRegularVec n k‖ = 1 := by
  have hsq : ‖unitCircleRegularVec n k‖ ^ 2 = 1 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, unitCircleRegularVec_apply_zero,
      unitCircleRegularVec_apply_one, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitCircleRegularVec n k)]

/-- Sharpness of the real Hilbert zone theorem in `EuclideanSpace ℝ (Fin 2)`: for every unit
vector `u` and every `n ≥ 1`, at least one `unitCircleRegularVec n k` has
`|⟪unitCircleRegularVec n k, u⟫| ≤ Real.sin (Real.pi / (2 * n))`. -/
theorem exists_abs_inner_unitCircleRegularVec_le (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ k : Fin n, |⟪unitCircleRegularVec n k, u⟫| ≤ Real.sin (Real.pi / (2 * n)) := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h2 := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
      simpa [z, Real.norm_eq_abs, sq_abs, sq] using h2
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  let φ : ℝ := Complex.arg z
  have hu0 : u 0 = Real.cos φ := by simpa [φ, z, hz_norm] using (Complex.cos_arg hz_ne).symm
  have hu1 : u 1 = Real.sin φ := by simpa [φ, z, hz_norm] using (Complex.sin_arg z).symm
  let t : ℝ := (φ - Real.pi / 2) * n / Real.pi
  let j : ℤ := ⌊t + 1 / 2⌋
  have hj_le : (j : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hj_lt : t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have htj : |t - j| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let m : ℤ := j / (n : ℤ)
  let r : ℤ := j % (n : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg j (by exact_mod_cast hn.ne')
  have hr_lt : r < n := Int.emod_lt_of_pos j (by exact_mod_cast hn)
  let k : Fin n := ⟨r.toNat, by omega⟩
  have hj_eq : (j : ℝ) = m * n + k := by
    have hk : (k : ℝ) = (r : ℝ) := by dsimp only [k]; exact_mod_cast Int.toNat_of_nonneg hr_nn
    have hdiv : (j : ℝ) = ((n : ℤ) * m + r : ℤ) := by
      exact_mod_cast (Int.mul_ediv_add_emod j (n : ℤ)).symm
    push_cast at hdiv; linarith
  let δ : ℝ := (t - j) * Real.pi / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_abs : |δ| ≤ Real.pi / (2 * n) := by
    dsimp only [δ]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
    calc |t - j| * Real.pi / n ≤ (1 / 2) * Real.pi / n := by gcongr
      _ = Real.pi / (2 * n) := by ring
  have hpi_bound : Real.pi / (2 * n) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hδ_le_half_pi : |δ| ≤ Real.pi / 2 := hδ_abs.trans hpi_bound
  have hangle : φ - (k : ℝ) * Real.pi / n = (δ + Real.pi / 2) + m * Real.pi := by
    dsimp only [δ, t]; rw [hj_eq]; field_simp [Real.pi_pos.ne', hn_pos.ne']; ring
  refine ⟨k, ?_⟩
  have hinner : ⟪unitCircleRegularVec n k, u⟫ = Real.cos (φ - (k : ℝ) * Real.pi / n) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      unitCircleRegularVec_apply_zero, unitCircleRegularVec_apply_one, hu0, hu1, Real.cos_sub]
  rw [hinner, hangle, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
    one_mul, Real.cos_add_pi_div_two, abs_neg]
  have hsin_abs : |Real.sin δ| = Real.sin |δ| := by
    rcases le_or_gt 0 δ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [abs_of_nonneg h0 ▸ hδ_le_half_pi, Real.pi_pos])
    · have hnn : 0 ≤ Real.sin (-δ) := Real.sin_nonneg_of_nonneg_of_le_pi (neg_pos.mpr h0).le
        (by linarith [abs_of_neg h0 ▸ hδ_le_half_pi, Real.pi_pos])
      rw [abs_of_neg h0, ← abs_neg, ← Real.sin_neg, abs_of_nonneg hnn]
  rw [hsin_abs]
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [abs_nonneg δ, Real.pi_pos], hδ_le_half_pi⟩
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / (2 * n) by positivity], hpi_bound⟩
    hδ_abs

end InnerProductSpace
