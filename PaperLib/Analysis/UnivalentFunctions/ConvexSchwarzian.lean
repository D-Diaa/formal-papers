module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Study's Converse, Pre-Schwarzian Bounds, and Chuaqui–Duren–Osgood Schwarzian Norm

Establishes Study's converse for convex conformal maps on `Metric.ball (0 : ℂ) 1` together with
Möbius invariance of `Complex.IsConvexAnalytic`, sharp pre-Schwarzian and Chuaqui–Duren–Osgood
Schwarzian norm estimates, the parallel strip extremal map `Complex.parallelStripMap`, and the
Koebe function non-convexity obstruction.

## Main declarations

- Study's converse & Möbius invariance:
  `Complex.isNormalizedCaratheodory_one_add_mul_deriv_div_of_convex`,
  `Complex.re_one_add_mul_deriv_div_pos_of_convex`,
  `Complex.isConvexAnalytic_iff_isSchlicht_and_convex_image`,
  `Complex.isConvexAnalytic_moebiusRenorm`
- Pre-Schwarzian & Schwarzian estimates:
  `Complex.norm_iteratedDeriv_two_zero_div_two_le_one_of_isConvexAnalytic`,
  `Complex.norm_preSchwarzian_le_of_convex`,
  `Complex.norm_preSchwarzian_lt_four_of_convex`,
  `Complex.norm_schwarzian_zero_le_two_sub_of_isConvexAnalytic`,
  `Complex.norm_schwarzian_zero_le_two_of_isConvexAnalytic`,
  `Complex.norm_schwarzian_le_of_convex`,
  `Complex.discSchwarzianNorm` and its API (`Complex.discSchwarzianNorm_def`,
  `Complex.discSchwarzianNorm_nonneg`, `Complex.bddAbove_discSchwarzianNorm_of_convex`,
  `Complex.mul_norm_schwarzian_le_discSchwarzianNorm`,
  `Complex.discSchwarzianNorm_le_two_of_convex`, `Complex.discSchwarzianNorm_congr`,
  `Complex.discSchwarzianNorm_const_mul_add`)
- Parallel strip extremal & non-convex obstruction:
  `Complex.parallelStripMap`, `Complex.parallelStripMap_def`, `Complex.parallelStripMap_apply`,
  `Complex.parallelStripMap_zero`, `Complex.hasDerivAt_parallelStripMap`,
  `Complex.isConvexAnalytic_parallelStripMap`, `Complex.schwarzian_parallelStripMap`,
  `Complex.discSchwarzianNorm_parallelStripMap`, `Complex.schwarzian_koebeFun`,
  `Complex.discSchwarzianNorm_koebeFun`, `Complex.not_discSchwarzianNorm_le_two_koebeFun`
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Study's converse and Möbius invariance of `IsConvexAnalytic` -/

section StudyConverse

private lemma hasDerivAt_normSq_real {u u' : ℝ → ℂ} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u' t).re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]
  ring

private lemma hasDerivAt_two_re_conj_mul {u u' u'' : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) (hu' : HasDerivAt u' (u'' t) t) :
    HasDerivAt (fun s : ℝ ↦ 2 * (starRingEnd ℂ (u s) * u' s).re)
      (2 * (normSq (u' t) + (starRingEnd ℂ (u t) * u'' t).re)) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hre' := reCLM.hasFDerivAt.comp_hasDerivAt t hu'
  have him' := imCLM.hasFDerivAt.comp_hasDerivAt t hu'
  refine ((((hre.fun_mul hre').fun_add (him.fun_mul him')).const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
        sub_neg_eq_add])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, normSq_apply, mul_re, conj_re, conj_im,
    neg_mul, sub_neg_eq_add]
  ring

private lemma second_deriv_nonpos_of_isMax_zero {ψ ψ' : ℝ → ℝ} {c : ℝ}
    (hmax : ∀ t : ℝ, ψ t ≤ ψ 0) (hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t)
    (hψ'0 : ψ' 0 = 0) (hψ'' : HasDerivAt ψ' c 0) : c ≤ 0 := by
  by_contra hc_gt
  push Not at hc_gt
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (hasDerivAt_iff_tendsto_slope.mp hψ'').eventually (Ioi_mem_nhds hc_gt)
  have hhalf : (0 : ℝ) < δ / 2 := half_pos hδ
  obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope ψ ψ' hhalf
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hψ t)
  have hsl := hδ_spec (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    linarith [hs.2]) hs.1.ne'
  rw [slope_def_field, sub_zero, hψ'0, sub_zero, div_pos_iff_of_pos_right hs.1] at hsl
  have hle : (ψ (δ / 2) - ψ 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax (δ / 2))) (by linarith)
  rw [hms] at hsl
  linarith

private lemma affine_image_convex {S : Set ℂ} (hS : Convex ℝ S) (a b : ℂ) :
    Convex ℝ ((fun w : ℂ ↦ a * w + b) '' S) := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ s t hs ht hst
  refine ⟨s • w₁ + t • w₂, hS hw₁ hw₂ hs ht hst, ?_⟩
  simp only [Complex.real_smul]
  have hst' : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
  calc
    a * ((s : ℂ) * w₁ + (t : ℂ) * w₂) + b =
        a * ((s : ℂ) * w₁ + (t : ℂ) * w₂) + ((s : ℂ) + (t : ℂ)) * b := by rw [hst', one_mul]
    _ = (s : ℂ) * (a * w₁ + b) + (t : ℂ) * (a * w₂ + b) := by ring

private lemma deriv_ne_zero_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj hz

/-- **Study's converse (Carathéodory membership):** if `f : ℂ → ℂ` is holomorphic and injective on
`Metric.ball (0 : ℂ) 1` with real-convex image `f '' Metric.ball 0 1`, then
`z ↦ 1 + z * deriv (deriv f) z / deriv f z` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_one_add_mul_deriv_div_of_convex {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) :
    IsNormalizedCaratheodory (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) := by
  have hf1 : DifferentiableOn ℂ (deriv f) (ball 0 1) := hf.deriv isOpen_ball
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (ball 0 1) := hf1.deriv isOpen_ball
  have hdiff_p : DifferentiableOn ℂ (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) (ball 0 1) :=
    (differentiableOn_const 1).add ((differentiableOn_id.mul hf2).div hf1
      fun _ hz ↦ deriv_ne_zero_ball hf hinj hz)
  refine isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨hdiff_p, fun z hz ↦ ?_⟩,
    by simp⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  set g : ℂ → ℂ := Function.invFunOn f (ball 0 1)
  have hU := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hinj
  have hg : DifferentiableOn ℂ g (f '' ball 0 1) := DifferentiableOn.invFunOn hf isOpen_ball hinj
  have hrot_mem : ∀ (ζ : ℂ) (t : ℝ), ζ ∈ ball (0 : ℂ) 1 →
      ζ * Complex.exp ((t : ℂ) * I) ∈ ball (0 : ℂ) 1 := fun ζ t hζ ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_ball_zero_iff.mp hζ
  have hmid_mem : ∀ (ζ : ℂ) (t : ℝ), ζ ∈ ball (0 : ℂ) 1 →
      (1 / 2 : ℂ) * (f (ζ * Complex.exp ((t : ℂ) * I)) + f (ζ * Complex.exp (-(t : ℂ) * I))) ∈
        f '' ball 0 1 := fun ζ t hζ ↦ by
    have h1 : ζ * Complex.exp (-(t : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
      simpa using hrot_mem ζ (-t) hζ
    have hc := hconv (mem_image_of_mem f (hrot_mem ζ t hζ)) (mem_image_of_mem f h1)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simpa [Complex.real_smul, mul_add] using hc
  let H : ℝ → ℂ → ℂ := fun t ζ ↦
    g ((1 / 2 : ℂ) * (f (ζ * Complex.exp ((t : ℂ) * I)) + f (ζ * Complex.exp (-(t : ℂ) * I))))
  have hH_le : ∀ t : ℝ, normSq (H t z) ≤ normSq z := fun t ↦ by
    have hW_diff : DifferentiableOn ℂ (fun ζ ↦
        (1 / 2 : ℂ) * (f (ζ * Complex.exp ((t : ℂ) * I)) + f (ζ * Complex.exp (-(t : ℂ) * I))))
        (ball 0 1) :=
      (differentiableOn_const _).mul
        ((hf.comp (differentiableOn_id.mul (differentiableOn_const _))
            fun ζ hζ ↦ hrot_mem ζ t hζ).add
          (hf.comp (differentiableOn_id.mul (differentiableOn_const _))
            fun ζ hζ ↦ by simpa using hrot_mem ζ (-t) hζ))
    have hHt_diff : DifferentiableOn ℂ (H t) (ball 0 1) :=
      hg.comp hW_diff fun ζ hζ ↦ hmid_mem ζ t hζ
    have hHt_maps : MapsTo (H t) (ball 0 1) (closedBall 0 1) := fun ζ hζ ↦
      ball_subset_closedBall (Function.invFunOn_mem (hmid_mem ζ t hζ))
    have hHt0 : H t 0 = 0 := by
      simp only [H, zero_mul, ← two_mul, show (1 / 2 : ℂ) * (2 * f 0) = f 0 by ring]
      exact hinj.leftInvOn_invFunOn (mem_ball_self one_pos)
    have hnorm := norm_le_norm_of_mapsTo_ball hHt_diff hHt_maps hHt0 (mem_ball_zero_iff.mp hz)
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq]
    nlinarith [norm_nonneg (H t z), norm_nonneg z]
  have hH0 : H 0 z = z := by
    simp only [H, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, ← two_mul,
      show (1 / 2 : ℂ) * (2 * f z) = f z by ring]
    exact hinj.leftInvOn_invFunOn hz
  let α : ℝ → ℂ := fun t ↦ z * Complex.exp ((t : ℂ) * I)
  let β : ℝ → ℂ := fun t ↦ z * Complex.exp (-(t : ℂ) * I)
  let W : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) * (f (α t) + f (β t))
  let W' : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) * (I * α t * deriv f (α t) - I * β t * deriv f (β t))
  have hα_d : ∀ t : ℝ, HasDerivAt α (I * α t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
    exact ((h1.cexp).const_mul z).congr_deriv (by simp only [α]; ring)
  have hβ_d : ∀ t : ℝ, HasDerivAt β (-I * β t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * I) (-I) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.neg.mul_const I)
    exact ((h1.cexp).const_mul z).congr_deriv (by simp only [β]; ring)
  have hα_mem : ∀ t : ℝ, α t ∈ ball (0 : ℂ) 1 := fun t ↦ hrot_mem z t hz
  have hβ_mem : ∀ t : ℝ, β t ∈ ball (0 : ℂ) 1 := fun t ↦ by simpa [β] using hrot_mem z (-t) hz
  have hf_at : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → HasDerivAt f (deriv f w) w :=
    fun hw ↦ (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hf'_at : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → HasDerivAt (deriv f) (deriv (deriv f) w) w :=
    fun hw ↦ (hf1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hW_d : ∀ t : ℝ, HasDerivAt W (W' t) t := fun t ↦
    ((((hf_at (hα_mem t)).scomp t (hα_d t)).add
      ((hf_at (hβ_mem t)).scomp t (hβ_d t))).const_mul (1 / 2 : ℂ)).congr_deriv
      (by simp only [W', smul_eq_mul]; ring)
  have hW'_d : HasDerivAt W' (-(z * deriv f z + z ^ 2 * deriv (deriv f) z)) 0 := by
    have hα0 : α 0 = z := by simp [α]
    have hβ0 : β 0 = z := by simp [β]
    have hdα : HasDerivAt (fun s : ℝ ↦ I * α s * deriv f (α s))
        (I * (I * α 0) * deriv f (α 0) + I * α 0 * (deriv (deriv f) (α 0) * (I * α 0))) 0 := by
      have d1 : HasDerivAt (fun s : ℝ ↦ I * α s) (I * (I * α 0)) 0 := (hα_d 0).const_mul I
      have d2 : HasDerivAt (fun s : ℝ ↦ deriv f (α s))
          (deriv (deriv f) (α 0) * (I * α 0)) 0 :=
        ((hf'_at (hα_mem 0)).scomp 0 (hα_d 0)).congr_deriv (by simp [smul_eq_mul, mul_comm])
      exact (d1.mul d2).congr_deriv (by ring)
    have hdβ : HasDerivAt (fun s : ℝ ↦ I * β s * deriv f (β s))
        (I * (-I * β 0) * deriv f (β 0) + I * β 0 * (deriv (deriv f) (β 0) * (-I * β 0))) 0 := by
      have d1 : HasDerivAt (fun s : ℝ ↦ I * β s) (I * (-I * β 0)) 0 := (hβ_d 0).const_mul I
      have d2 : HasDerivAt (fun s : ℝ ↦ deriv f (β s))
          (deriv (deriv f) (β 0) * (-I * β 0)) 0 :=
        ((hf'_at (hβ_mem 0)).scomp 0 (hβ_d 0)).congr_deriv (by simp [smul_eq_mul, mul_comm])
      exact (d1.mul d2).congr_deriv (by ring)
    refine ((hdα.sub hdβ).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    rw [hα0, hβ0]
    linear_combination (z * deriv f z + z ^ 2 * deriv (deriv f) z) * I_sq
  let u : ℝ → ℂ := fun t ↦ H t z
  let u' : ℝ → ℂ := fun t ↦ W' t * deriv g (W t)
  have hW_mem : ∀ t : ℝ, W t ∈ f '' ball 0 1 := fun t ↦ hmid_mem z t hz
  have hu_d : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦
    (((hg.differentiableAt (hU.mem_nhds (hW_mem t))).hasDerivAt).scomp t (hW_d t)).congr_deriv
      (by simp only [u', smul_eq_mul])
  have hW0 : W 0 = f z := by simp [W, α, β]; ring
  have hW'0 : W' 0 = 0 := by simp [W', α, β]
  have hdg_0 : deriv g (f z) = (deriv f z)⁻¹ :=
    (TauCeti.hasDerivAt_invFunOn hf isOpen_ball hinj hz).deriv
  have hu'0 : u' 0 = 0 := by simp [u', hW'0]
  let u'' : ℝ → ℂ := fun _ ↦ -(z * deriv f z + z ^ 2 * deriv (deriv f) z) * (deriv f z)⁻¹
  have hu''0 : HasDerivAt u' (u'' 0) 0 := by
    have hdg_at : HasDerivAt (deriv g) (deriv (deriv g) (W 0)) (W 0) := by
      rw [hW0]
      exact ((hg.deriv hU).differentiableAt (hU.mem_nhds (mem_image_of_mem f hz))).hasDerivAt
    have hdgW : HasDerivAt (fun s : ℝ ↦ deriv g (W s))
        (deriv (deriv g) (W 0) * W' 0) 0 :=
      (hdg_at.scomp 0 (hW_d 0)).congr_deriv (by simp [smul_eq_mul, mul_comm])
    refine (hW'_d.mul hdgW).congr_deriv ?_
    rw [hW0, hW'0, hdg_0]
    simp only [u'']
    ring
  have hψ_max : ∀ t : ℝ, normSq (u t) ≤ normSq (u 0) := fun t ↦ by
    simpa [u, hH0] using hH_le t
  have hψ_d : ∀ t : ℝ, HasDerivAt (fun s ↦ normSq (u s))
      (2 * (starRingEnd ℂ (u t) * u' t).re) t := fun t ↦ hasDerivAt_normSq_real (hu_d t)
  have hψ'_0 : 2 * (starRingEnd ℂ (u 0) * u' 0).re = 0 := by simp [hu'0]
  have hc_le := second_deriv_nonpos_of_isMax_zero hψ_max hψ_d hψ'_0
    (hasDerivAt_two_re_conj_mul (hu_d 0) hu''0)
  have hu0 : u 0 = z := hH0
  have hnsq_u' : normSq (u' 0) = 0 := by simp [hu'0]
  have hd0 := deriv_ne_zero_ball hf hinj hz
  have hprod_eq : starRingEnd ℂ (u 0) *
      (-(z * deriv f z + z ^ 2 * deriv (deriv f) z) * (deriv f z)⁻¹) =
      -((normSq z : ℂ) * (1 + z * deriv (deriv f) z / deriv f z)) := by
    rw [hu0]
    have hcz : starRingEnd ℂ z * z = (normSq z : ℂ) := by rw [mul_comm, mul_conj]
    field_simp [hd0]
    linear_combination -(1 * deriv f z + z * deriv (deriv f) z) * hcz
  rw [hnsq_u', zero_add, hprod_eq, neg_re, re_ofReal_mul] at hc_le
  have hnsq_pos : 0 < normSq z := normSq_pos.mpr hz0
  nlinarith

/-- **Study's converse (strict positivity):** if `f : ℂ → ℂ` is holomorphic and injective on
`Metric.ball (0 : ℂ) 1` with real-convex image `f '' Metric.ball 0 1`, then
`0 < (1 + z * deriv (deriv f) z / deriv f z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem re_one_add_mul_deriv_div_pos_of_convex {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + z * deriv (deriv f) z / deriv f z).re :=
  (isNormalizedCaratheodory_one_add_mul_deriv_div_of_convex hf hinj hconv).re_pos hz

/-- **Geometric characterization of `Complex.IsConvexAnalytic`:** a map `f : ℂ → ℂ` belongs to
the analytic convex class $\mathcal{C}$ if and only if `f` is normalized schlicht and maps
`Metric.ball (0 : ℂ) 1` onto a real-convex set. -/
theorem isConvexAnalytic_iff_isSchlicht_and_convex_image {f : ℂ → ℂ} :
    IsConvexAnalytic f ↔ IsSchlicht f ∧ Convex ℝ (f '' Metric.ball 0 1) := by
  refine ⟨fun hf ↦ ⟨hf.isSchlicht, hf.convex_image_ball⟩, fun ⟨hsch, hconv⟩ ↦ ?_⟩
  exact isConvexAnalytic_iff.mpr ⟨hsch.isNormalizedAnalytic,
    fun z hz ↦ deriv_ne_zero_ball hsch.differentiableOn hsch.injOn hz,
    fun z hz ↦ re_one_add_mul_deriv_div_pos_of_convex hsch.differentiableOn hsch.injOn hconv hz⟩

/-- **Möbius invariance of `Complex.IsConvexAnalytic`:** if `f ∈ IsConvexAnalytic` and
`z₀ ∈ Metric.ball (0 : ℂ) 1`, then `moebiusRenorm f z₀ ∈ IsConvexAnalytic`. -/
theorem isConvexAnalytic_moebiusRenorm {f : ℂ → ℂ} (hf : IsConvexAnalytic f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    IsConvexAnalytic (moebiusRenorm f z₀) := by
  rw [isConvexAnalytic_iff_isSchlicht_and_convex_image]
  refine ⟨isSchlicht_moebiusRenorm hf.isSchlicht hz₀, ?_⟩
  let φ : ℂ → ℂ := fun w ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w)
  let ψ : ℂ → ℂ := fun w ↦ (w - z₀) / (1 - starRingEnd ℂ z₀ * w)
  have hz_norm : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hneg_norm : ‖-z₀‖ < 1 := by simpa using hz_norm
  have hφ_maps : MapsTo φ (ball 0 1) (ball 0 1) := by
    have h := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_norm
    simpa [φ, sub_neg_eq_add] using h
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_norm
  have hφψ : ∀ w ∈ ball (0 : ℂ) 1, φ (ψ w) = w := fun w hw ↦ by
    have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz_norm hw
    simpa [φ, ψ, sub_neg_eq_add] using h
  have hφ_img : φ '' ball 0 1 = ball 0 1 := by
    refine Subset.antisymm hφ_maps.image_subset fun w hw ↦ ⟨ψ w, hψ_maps hw, hφψ w hw⟩
  let c : ℂ := ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀)⁻¹
  have himg : moebiusRenorm f z₀ '' ball 0 1 =
      (fun u : ℂ ↦ c * u + (-c * f z₀)) '' (f '' ball 0 1) := by
    ext y
    simp only [mem_image, moebiusRenorm_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨f (φ w), ⟨φ w, hφ_maps hw, rfl⟩, ?_⟩
      dsimp only [φ, c]
      ring
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨ψ u, hψ_maps hu, ?_⟩
      rw [show (ψ u + z₀) / (1 + starRingEnd ℂ z₀ * ψ u) = φ (ψ u) from rfl, hφψ u hu]
      dsimp only [c]
      ring
  rw [himg]
  exact affine_image_convex hf.convex_image_ball c (-c * f z₀)

end StudyConverse

/-! ### Pre-Schwarzian and Chuaqui–Duren–Osgood Schwarzian norm estimates -/

section PreSchwarzianAndSchwarzian

private lemma curvature_caratheodory_core {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    let p : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv f) z / deriv f z
    IsNormalizedCaratheodory p ∧ deriv p 0 = iteratedDeriv 2 f 0 ∧
      iteratedDeriv 2 p 0 / 2 - (deriv p 0) ^ 2 / 2 = TauCeti.schwarzian f 0 := by
  intro p
  have hfA := hf.isNormalizedAnalytic
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf1 : DifferentiableOn ℂ (deriv f) (ball 0 1) := hfA.differentiableOn.deriv isOpen_ball
  have hf2 : DifferentiableOn ℂ (deriv (deriv f)) (ball 0 1) := hf1.deriv isOpen_ball
  let q : ℂ → ℂ := fun z ↦ deriv (deriv f) z / deriv f z
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) := hf2.div hf1 fun _ hz ↦ hf.deriv_ne_zero hz
  have hp_eq : p = fun z ↦ 1 + z * q z := funext fun z ↦ by simp [p, q, mul_div_assoc]
  have hp_diff : DifferentiableOn ℂ p (ball 0 1) := by
    rw [hp_eq]
    exact (differentiableOn_const 1).add (differentiableOn_id.mul hq_diff)
  have hp : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hp_diff, fun z hz ↦ (hf.re_one_add_mul_deriv_div_pos hz).le⟩,
      by simp [p]⟩
  have hd_p : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt p (q z + z * deriv q z) z := fun z hz ↦ by
    rw [hp_eq]
    have hq_at : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    simpa [one_mul] using ((hasDerivAt_id z).mul hq_at).const_add 1
  have hp'0 : deriv p 0 = iteratedDeriv 2 f 0 := by
    rw [(hd_p 0 h0).deriv]
    simp [q, hfA.deriv_zero, iteratedDeriv_succ]
  have hp_ev : deriv p =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z + z * deriv q z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun z hz ↦ (hd_p z hz).deriv
  have hq_at0 : HasDerivAt q (deriv q 0) 0 :=
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hq'_at0 : HasDerivAt (deriv q) (deriv (deriv q) 0) 0 :=
    ((hq_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hp''0 : iteratedDeriv 2 p 0 / 2 = deriv q 0 := by
    have h := (hq_at0.fun_add ((hasDerivAt_id (0 : ℂ)).fun_mul hq'_at0)).deriv
    change deriv (fun z ↦ q z + z * deriv q z) 0 =
        deriv q 0 + (1 * deriv q 0 + 0 * deriv (deriv q) 0) at h
    rw [iteratedDeriv_succ, iteratedDeriv_one, hp_ev.deriv_eq, h]
    ring
  have hq_log : logDeriv (deriv f) = q := funext fun z ↦ logDeriv_apply _ z
  have hS0 := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub
    (hfA.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)) (hf.deriv_ne_zero h0)
  rw [hq_log] at hS0
  refine ⟨hp, hp'0, ?_⟩
  rw [hp''0, hS0, hp'0]
  simp [q, hfA.deriv_zero, iteratedDeriv_succ]

/-- **Second-coefficient bound for $\mathcal{C}$:** every `f ∈ Complex.IsConvexAnalytic` satisfies
`‖iteratedDeriv 2 f 0 / 2‖ ≤ 1`. -/
theorem norm_iteratedDeriv_two_zero_div_two_le_one_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) : ‖iteratedDeriv 2 f 0 / 2‖ ≤ 1 := by
  obtain ⟨hp, hp'0, _⟩ := curvature_caratheodory_core hf
  have hle := hp.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, hp'0] at hle
  rw [norm_div, Complex.norm_ofNat]
  linarith

private lemma normalize_convex_isConvexAnalytic {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) :
    let F : ℂ → ℂ := fun w ↦ (f w - f 0) / deriv f 0
    IsConvexAnalytic F ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv 2 F z / deriv F z = iteratedDeriv 2 f z / deriv f z) ∧
      ∀ z : ℂ, TauCeti.schwarzian F z = TauCeti.schwarzian f z := by
  intro F
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv f 0 ≠ 0 := deriv_ne_zero_ball hf hinj h0
  have hF_sch : IsSchlicht F := by
    refine isSchlicht_iff.mpr ⟨(hf.sub (differentiableOn_const _)).div_const _, ?_, by simp [F], ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      dsimp [F] at heq
      rw [div_left_inj₀ hd0] at heq
      exact hinj hz₁ hz₂ (by linear_combination heq)
    · have h1 := (((hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.sub_const
        (f 0)).div_const (deriv f 0)).deriv
      change deriv F 0 = deriv f 0 / deriv f 0 at h1
      rw [h1, div_self hd0]
  have hF_img : F '' ball 0 1 =
      (fun u : ℂ ↦ (deriv f 0)⁻¹ * u + (-(deriv f 0)⁻¹ * f 0)) '' (f '' ball 0 1) := by
    rw [image_image]
    ext y
    simp only [mem_image, F]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by ring⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by ring⟩
  have hF_conv : IsConvexAnalytic F :=
    isConvexAnalytic_iff_isSchlicht_and_convex_image.mpr
      ⟨hF_sch, hF_img ▸ affine_image_convex hconv _ _⟩
  have hd_F : deriv F = fun w ↦ deriv f w / deriv f 0 := funext fun w ↦ by
    change deriv (fun x ↦ (f x - f 0) / deriv f 0) w = deriv f w / deriv f 0
    rw [deriv_div_const, deriv_sub_const]
  have hd2_F : iteratedDeriv 2 F = fun w ↦ iteratedDeriv 2 f w / deriv f 0 := funext fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd_F,
      deriv_div_const]
  refine ⟨hF_conv, fun z _ ↦ ?_, fun z ↦ ?_⟩
  · rw [hd2_F, hd_F]
    dsimp only
    field_simp [hd0]
  · have hFeq : F = fun w ↦ (deriv f 0)⁻¹ * f w + (-(deriv f 0)⁻¹ * f 0) :=
      funext fun w ↦ by simp only [F]; ring
    rw [hFeq]
    exact TauCeti.schwarzian_const_mul_add (inv_ne_zero hd0) _

/-- **Pre-Schwarzian bound for convex conformal maps:** if `f` is holomorphic and injective on
`Metric.ball (0 : ℂ) 1` with real-convex image, then for every `z ∈ Metric.ball (0 : ℂ) 1`,
`(1 - ‖z‖ ^ 2) * ‖iteratedDeriv 2 f z / deriv f z‖ ≤ 2 * (1 + ‖z‖)`. -/
theorem norm_preSchwarzian_le_of_convex {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖iteratedDeriv 2 f z / deriv f z‖ ≤ 2 * (1 + ‖z‖) := by
  obtain ⟨hF_conv, hF_pre, _⟩ := normalize_convex_isConvexAnalytic hf hinj hconv
  set F : ℂ → ℂ := fun w ↦ (f w - f 0) / deriv f 0
  have hb := norm_iteratedDeriv_two_zero_div_two_le_one_of_isConvexAnalytic
    (isConvexAnalytic_moebiusRenorm hF_conv hz)
  rw [iteratedDeriv_two_moebiusRenorm_zero_div_two hF_conv.isSchlicht hz, hF_pre z hz] at hb
  have htri : ‖(1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z / deriv f z)‖ ≤
      1 + ‖z‖ := by
    have h1 := norm_add_le
      ((1 / 2 : ℂ) * (1 - (‖z‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z / deriv f z) - starRingEnd ℂ z)
      (starRingEnd ℂ z)
    rw [sub_add_cancel, Complex.norm_conj] at h1
    linarith
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hnorm_1z : ‖(1 : ℂ) - (‖z‖ : ℂ) ^ 2‖ = 1 - ‖z‖ ^ 2 := by
    rw [show (1 : ℂ) - (‖z‖ : ℂ) ^ 2 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg h1z_pos.le]
  rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, hnorm_1z] at htri
  linarith

/-- **Strict pre-Schwarzian bound `< 4` for convex conformal maps:** if `f` is holomorphic and
injective on `Metric.ball (0 : ℂ) 1` with real-convex image, then for every `z ∈ Metric.ball 0 1`,
`(1 - ‖z‖ ^ 2) * ‖iteratedDeriv 2 f z / deriv f z‖ < 4`. -/
theorem norm_preSchwarzian_lt_four_of_convex {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖iteratedDeriv 2 f z / deriv f z‖ < 4 := by
  have h1 := norm_preSchwarzian_le_of_convex hf hinj hconv hz
  have h2 := mem_ball_zero_iff.mp hz
  linarith

/-- **Trimble / Chuaqui–Duren–Osgood origin Schwarzian bound for $\mathcal{C}$:** every
`f ∈ Complex.IsConvexAnalytic` satisfies
`‖TauCeti.schwarzian f 0‖ ≤ 2 - ‖iteratedDeriv 2 f 0‖ ^ 2 / 2`. -/
theorem norm_schwarzian_zero_le_two_sub_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : IsConvexAnalytic f) :
    ‖TauCeti.schwarzian f 0‖ ≤ 2 - ‖iteratedDeriv 2 f 0‖ ^ 2 / 2 := by
  obtain ⟨hp, hp'0, hS⟩ := curvature_caratheodory_core hf
  have hle := hp.norm_coeff_two_sub_half_sq_le
  rwa [hS, hp'0] at hle

/-- **Origin Schwarzian bound for $\mathcal{C}$:** every `f ∈ Complex.IsConvexAnalytic` satisfies
`‖TauCeti.schwarzian f 0‖ ≤ 2`. -/
theorem norm_schwarzian_zero_le_two_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    ‖TauCeti.schwarzian f 0‖ ≤ 2 := by
  have h := norm_schwarzian_zero_le_two_sub_of_isConvexAnalytic hf
  linarith [sq_nonneg ‖iteratedDeriv 2 f 0‖]

/-- **Chuaqui–Duren–Osgood (2011) Schwarzian norm estimate for convex conformal maps:** if `f` is
holomorphic and injective on `Metric.ball (0 : ℂ) 1` with real-convex image, then for every
`z ∈ Metric.ball (0 : ℂ) 1`, `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2`. -/
theorem norm_schwarzian_le_of_convex {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 := by
  obtain ⟨hF_conv, _, hF_S⟩ := normalize_convex_isConvexAnalytic hf hinj hconv
  set F : ℂ → ℂ := fun w ↦ (f w - f 0) / deriv f 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_ne : (1 : ℂ) - (‖z‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1z_pos.ne'
  have hdFz_ne : deriv F z ≠ 0 := hF_conv.deriv_ne_zero hz
  let C : ℂ := (1 - (‖z‖ : ℂ) ^ 2) * deriv F z
  have hC_ne : C ≠ 0 := mul_ne_zero h1z_ne hdFz_ne
  let φ : ℂ → ℂ := fun w ↦ (w + z) / (1 + starRingEnd ℂ z * w)
  have hren_eq : moebiusRenorm F z = fun w ↦ C⁻¹ * (F ∘ φ) w + (-C⁻¹ * F z) :=
    funext fun w ↦ by simp only [moebiusRenorm_apply, Function.comp_apply, φ, C]; ring
  have hS_ren :=
    norm_schwarzian_zero_le_two_of_isConvexAnalytic (isConvexAnalytic_moebiusRenorm hF_conv hz)
  have hdet : (1 : ℂ) * 1 - z * starRingEnd ℂ z ≠ 0 := by
    rw [mul_one, mul_conj, normSq_eq_norm_sq, ofReal_pow]
    exact h1z_ne
  have hφ_an : AnalyticAt ℂ φ 0 := by
    have hden_at : AnalyticAt ℂ (fun w : ℂ ↦ 1 + starRingEnd ℂ z * w) 0 :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (analyticAt_id.add analyticAt_const).div hden_at (by simp)
  have hφ0 : φ 0 = z := by simp [φ]
  have hF_an : AnalyticAt ℂ F (φ 0) := by
    rw [hφ0]
    exact hF_conv.isNormalizedAnalytic.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)
  have hS_φ : TauCeti.schwarzian φ 0 = 0 := by
    have hφ_eq : φ = fun w ↦ (1 * id w + z) / (starRingEnd ℂ z * id w + 1) :=
      funext fun w ↦ by simp only [φ, id_eq, one_mul]; rw [add_comm 1 (starRingEnd ℂ z * w)]
    rw [hφ_eq, TauCeti.schwarzian_moebius hdet analyticAt_id (by simp)]
    have hid : (id : ℂ → ℂ) = fun y ↦ (1 : ℂ) * y + 0 := funext fun y ↦ by simp
    rw [hid]
    exact TauCeti.schwarzian_affine 1 0 0
  have hd_φ : deriv φ 0 = 1 - (‖z‖ : ℂ) ^ 2 := by
    have h1 := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z) 0 (by simp)
    have hconj : starRingEnd ℂ (-z) * (-z) = (‖z‖ : ℂ) ^ 2 := by
      rw [map_neg, neg_mul_neg, mul_comm, mul_conj, normSq_eq_norm_sq, ofReal_pow]
    have h_eq : (fun w : ℂ ↦ (w - (-z)) / (1 - starRingEnd ℂ (-z) * w)) = φ :=
      funext fun w ↦ by simp [φ, sub_neg_eq_add]
    rw [h_eq, hconj] at h1
    simpa using h1.deriv
  have hS_eq : TauCeti.schwarzian (moebiusRenorm F z) 0 =
      TauCeti.schwarzian f z * (1 - (‖z‖ : ℂ) ^ 2) ^ 2 := by
    rw [hren_eq, TauCeti.schwarzian_const_mul_add (inv_ne_zero hC_ne),
      TauCeti.schwarzian_comp hF_an hφ_an (by rwa [hφ0]), hφ0, hd_φ, hS_φ, add_zero, hF_S z]
  rw [hS_eq, norm_mul, norm_pow, show (1 : ℂ) - (‖z‖ : ℂ) ^ 2 = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg h1z_pos.le, mul_comm] at hS_ren
  exact hS_ren

/-- The hyperbolic Schwarzian norm on the open unit disc `Metric.ball (0 : ℂ) 1`:
`‖S_f‖_∞ := sup_{z ∈ B(0, 1)} (1 - |z|²)² |S_f(z)|`. -/
noncomputable def discSchwarzianNorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional formula for `Complex.discSchwarzianNorm`. -/
theorem discSchwarzianNorm_def (f : ℂ → ℂ) :
    discSchwarzianNorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1) := by
  rw [discSchwarzianNorm]

/-- The hyperbolic Schwarzian norm `Complex.discSchwarzianNorm f` is always nonnegative. -/
theorem discSchwarzianNorm_nonneg (f : ℂ → ℂ) : 0 ≤ discSchwarzianNorm f := by
  rw [discSchwarzianNorm_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  positivity

/-- For any holomorphic injection `f` on `Metric.ball (0 : ℂ) 1` with real-convex image, the
hyperbolic Schwarzian density `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖` is bounded above
on `Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_discSchwarzianNorm_of_convex {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) :
    BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1) :=
  ⟨2, by rintro _ ⟨z, hz, rfl⟩; exact norm_schwarzian_le_of_convex hf hinj hconv hz⟩

/-- Pointwise bound `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ discSchwarzianNorm f` for
`z ∈ Metric.ball (0 : ℂ) 1` whenever the hyperbolic Schwarzian density is bounded above. -/
theorem mul_norm_schwarzian_le_discSchwarzianNorm {f : ℂ → ℂ}
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ discSchwarzianNorm f := by
  rw [discSchwarzianNorm_def]
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- **Chuaqui–Duren–Osgood Schwarzian norm bound:** for every holomorphic injection `f` on
`Metric.ball (0 : ℂ) 1` with real-convex image, `discSchwarzianNorm f ≤ 2`. -/
theorem discSchwarzianNorm_le_two_of_convex {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hconv : Convex ℝ (f '' Metric.ball 0 1)) : discSchwarzianNorm f ≤ 2 := by
  rw [discSchwarzianNorm_def]
  refine csSup_le ((nonempty_ball.mpr one_pos).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_schwarzian_le_of_convex hf hinj hconv hz

/-- `Complex.discSchwarzianNorm` depends only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem discSchwarzianNorm_congr {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    discSchwarzianNorm f₁ = discSchwarzianNorm f₂ := by
  simp only [discSchwarzianNorm_def]
  congr 1
  ext y
  simp only [mem_image]
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, hz, ?_⟩
  · rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).schwarzian_eq]
  · rw [(heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).schwarzian_eq]

/-- `Complex.discSchwarzianNorm` is invariant under nondegenerate affine postcomposition
`w ↦ a * f w + b` (`a ≠ 0`). -/
theorem discSchwarzianNorm_const_mul_add (f : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    discSchwarzianNorm (fun z ↦ a * f z + b) = discSchwarzianNorm f := by
  simp only [discSchwarzianNorm_def, TauCeti.schwarzian_const_mul_add ha b]

end PreSchwarzianAndSchwarzian

/-! ### Parallel strip extremal map and Koebe non-convexity obstruction -/

section ExtremalAndObstruction

/-- The parallel strip conformal map `z ↦ (1 / 2) * (log (1 + z) - log (1 - z))` mapping
`Metric.ball (0 : ℂ) 1` onto the horizontal strip `{w : ℂ | |w.im| < π / 4}`. -/
noncomputable def parallelStripMap (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.log (1 + z) - Complex.log (1 - z))

/-- Definitional formula for `Complex.parallelStripMap` as a function `ℂ → ℂ`. -/
theorem parallelStripMap_def :
    parallelStripMap = fun z ↦ (1 / 2 : ℂ) * (Complex.log (1 + z) - Complex.log (1 - z)) := by
  rfl

/-- Pointwise evaluation formula for `Complex.parallelStripMap`. -/
@[simp, grind =]
theorem parallelStripMap_apply (z : ℂ) :
    parallelStripMap z = (1 / 2 : ℂ) * (Complex.log (1 + z) - Complex.log (1 - z)) := by
  rfl

/-- `Complex.parallelStripMap` vanishes at `0`. -/
theorem parallelStripMap_zero : parallelStripMap 0 = 0 := by
  simp

private lemma one_sub_mem_slitPlane_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane :=
  Or.inl (TauCeti.re_pos_of_norm_sub_one_lt_one (by simpa using mem_ball_zero_iff.mp hz))

private lemma one_add_mem_slitPlane_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 + z ∈ Complex.slitPlane := by
  rw [← sub_neg_eq_add]
  exact one_sub_mem_slitPlane_ball (by simpa [mem_ball_zero_iff] using hz)

private lemma one_sub_sq_ne_zero_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ^ 2 ≠ 0 := by
  have h1 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_ball hz)
  have h2 : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_ball hz)
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
  exact mul_ne_zero h1 h2

/-- Derivative of `Complex.parallelStripMap` on `Metric.ball (0 : ℂ) 1`:
`HasDerivAt parallelStripMap (1 - z ^ 2)⁻¹ z`. -/
theorem hasDerivAt_parallelStripMap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt parallelStripMap (1 - z ^ 2)⁻¹ z := by
  have d1 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w)) (1 + z)⁻¹ z :=
    ((Complex.hasDerivAt_log (one_add_mem_slitPlane_ball hz)).comp z
      ((hasDerivAt_id z).const_add 1)).congr_deriv (by simp)
  have d2 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z :=
    ((Complex.hasDerivAt_log (one_sub_mem_slitPlane_ball hz)).comp z
      ((hasDerivAt_id z).const_sub 1)).congr_deriv (by ring)
  have h1 : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_ball hz)
  have h2 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_ball hz)
  have h3 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_ball hz
  rw [parallelStripMap_def]
  exact ((d1.sub d2).const_mul (1 / 2 : ℂ)).congr_deriv (by field_simp [h1, h2, h3]; ring)

/-- `Complex.parallelStripMap` belongs to the analytic convex class `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_parallelStripMap : IsConvexAnalytic parallelStripMap := by
  have hd_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv parallelStripMap z = (1 - z ^ 2)⁻¹ :=
    fun z hz ↦ (hasDerivAt_parallelStripMap hz).deriv
  have hd2_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv parallelStripMap) z = 2 * z / (1 - z ^ 2) ^ 2 :=
    fun z hz ↦ by
      have hev : deriv parallelStripMap =ᶠ[𝓝 z] fun w ↦ (1 - w ^ 2)⁻¹ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hd_eq
      have hden : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 z).const_sub 1)
      have hinv := (hden.fun_inv (one_sub_sq_ne_zero_ball hz)).deriv
      change deriv (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) z = -(-2 * z) / (1 - z ^ 2) ^ 2 at hinv
      rw [hev.deriv_eq, hinv]
      ring
  refine isConvexAnalytic_iff.mpr
    ⟨isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦
        (hasDerivAt_parallelStripMap hz).differentiableAt.differentiableWithinAt,
      parallelStripMap_zero, by simp [hd_eq 0 (mem_ball_self one_pos)]⟩,
    fun z hz ↦ by rw [hd_eq z hz]; exact inv_ne_zero (one_sub_sq_ne_zero_ball hz),
    fun z hz ↦ ?_⟩
  have hsq_mem : z ^ 2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  have h1z := one_sub_sq_ne_zero_ball hz
  have hid : 1 + z * deriv (deriv parallelStripMap) z / deriv parallelStripMap z =
      cayleyCaratheodoryKernel (z ^ 2) := by
    rw [hd_eq z hz, hd2_eq z hz, cayleyCaratheodoryKernel_apply]
    field_simp [h1z]
    ring
  rw [hid]
  exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hsq_mem

/-- Exact Schwarzian derivative of `Complex.parallelStripMap` on `Metric.ball (0 : ℂ) 1`:
`TauCeti.schwarzian parallelStripMap z = 2 / (1 - z ^ 2) ^ 2`. -/
theorem schwarzian_parallelStripMap {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian parallelStripMap z = 2 / (1 - z ^ 2) ^ 2 := by
  have h1z := one_sub_sq_ne_zero_ball hz
  have hdiff : DifferentiableOn ℂ parallelStripMap (ball 0 1) :=
    isConvexAnalytic_parallelStripMap.isNormalizedAnalytic.differentiableOn
  have hd_ne : deriv parallelStripMap z ≠ 0 :=
    isConvexAnalytic_parallelStripMap.deriv_ne_zero hz
  have hS := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub
    (hdiff.analyticAt (isOpen_ball.mem_nhds hz)) hd_ne
  have hev_p : logDeriv (deriv parallelStripMap) =ᶠ[𝓝 z] fun w ↦ 2 * w / (1 - w ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hd_w : deriv parallelStripMap w = (1 - w ^ 2)⁻¹ := (hasDerivAt_parallelStripMap hw).deriv
    have hev_d : deriv parallelStripMap =ᶠ[𝓝 w] fun t ↦ (1 - t ^ 2)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun t ht ↦
        (hasDerivAt_parallelStripMap ht).deriv
    have hden : HasDerivAt (fun t : ℂ ↦ 1 - t ^ 2) (-2 * w) w := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 w).const_sub 1)
    have hdd_w : deriv (deriv parallelStripMap) w = 2 * w / (1 - w ^ 2) ^ 2 := by
      have hinv := (hden.fun_inv (one_sub_sq_ne_zero_ball hw)).deriv
      change deriv (fun t : ℂ ↦ (1 - t ^ 2)⁻¹) w = -(-2 * w) / (1 - w ^ 2) ^ 2 at hinv
      rw [hev_d.deriv_eq, hinv]
      ring
    rw [logDeriv_apply, hd_w, hdd_w]
    field_simp [one_sub_sq_ne_zero_ball hw]
  have hd_num : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 z).const_sub 1)
  have hd_P : deriv (logDeriv (deriv parallelStripMap)) z = (2 + 2 * z ^ 2) / (1 - z ^ 2) ^ 2 := by
    have h := (hd_num.div hd_den h1z).deriv
    change deriv (fun w ↦ 2 * w / (1 - w ^ 2)) z = _ at h
    rw [hev_p.deriv_eq, h]
    field_simp [h1z]
    ring
  rw [hS, hd_P, hev_p.self_of_nhds]
  field_simp [h1z]
  ring

/-- **Sharpness of Chuaqui–Duren–Osgood's bound:** `discSchwarzianNorm parallelStripMap = 2`. -/
theorem discSchwarzianNorm_parallelStripMap : discSchwarzianNorm parallelStripMap = 2 := by
  have hf := isConvexAnalytic_parallelStripMap
  have hle : discSchwarzianNorm parallelStripMap ≤ 2 :=
    discSchwarzianNorm_le_two_of_convex hf.isNormalizedAnalytic.differentiableOn
      hf.isSchlicht.injOn hf.convex_image_ball
  have hge : 2 ≤ discSchwarzianNorm parallelStripMap := by
    have hbdd := bddAbove_discSchwarzianNorm_of_convex hf.isNormalizedAnalytic.differentiableOn
      hf.isSchlicht.injOn hf.convex_image_ball
    have h0 := mul_norm_schwarzian_le_discSchwarzianNorm hbdd (mem_ball_self one_pos)
    rw [schwarzian_parallelStripMap (mem_ball_self one_pos)] at h0
    simpa using h0
  linarith

/-- Exact Schwarzian derivative of the Koebe function on `Metric.ball (0 : ℂ) 1`:
`TauCeti.schwarzian koebeFun z = -6 / (1 - z ^ 2) ^ 2`. -/
theorem schwarzian_koebeFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian koebeFun z = -6 / (1 - z ^ 2) ^ 2 := by
  have h1z : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_ball hz)
  have h1pz : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_ball hz)
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_ball hz
  let m : ℂ → ℂ := fun w ↦ (1 + w) / (1 - w)
  have hm_ne : m z ≠ 0 := div_ne_zero h1pz h1z
  have hev : koebeFun =ᶠ[𝓝 z] fun w ↦ (1 / 4 : ℂ) * m w ^ 2 - 1 / 4 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_ball hw)
    rw [koebeFun_apply]
    dsimp only [m]
    field_simp [h1w]
    ring
  have hm_an : AnalyticAt ℂ m z :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) h1z
  have hm_deriv : deriv m z = 2 / (1 - z) ^ 2 := by
    have d1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by simpa using (hasDerivAt_id z).const_add 1
    have d2 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
    have h := (d1.div d2 h1z).deriv
    change deriv m z = (1 * (1 - z) - (1 + z) * -1) / (1 - z) ^ 2 at h
    rw [h]
    ring
  have hS_m : TauCeti.schwarzian m z = 0 := by
    have hm_eq : m = fun w ↦ (1 * id w + 1) / ((-1) * id w + 1) :=
      funext fun w ↦ by simp only [m, id_eq, one_mul]; ring
    have hdet : (1 : ℂ) * 1 - 1 * (-1) ≠ 0 := by norm_num
    rw [hm_eq, TauCeti.schwarzian_moebius hdet analyticAt_id
      (by simpa [neg_mul, sub_eq_add_neg, add_comm] using h1z)]
    have hid : (id : ℂ → ℂ) = fun y ↦ (1 : ℂ) * y + 0 := funext fun y ↦ by simp
    rw [hid]
    exact TauCeti.schwarzian_affine 1 0 z
  have hpow_an : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) (m z) := analyticAt_id.pow 2
  have hpow_d : deriv (fun w : ℂ ↦ w ^ 2) (m z) = 2 * m z := by simp
  have hcomp := TauCeti.schwarzian_comp hpow_an hm_an
    (by rw [hpow_d]; exact mul_ne_zero two_ne_zero hm_ne)
  rw [hev.schwarzian_eq, show (fun w ↦ (1 / 4 : ℂ) * m w ^ 2 - 1 / 4) =
      fun w ↦ (1 / 4 : ℂ) * ((fun t ↦ t ^ 2) ∘ m) w + (-1 / 4 : ℂ) from
      funext fun w ↦ by simp [Function.comp_apply]; ring,
    TauCeti.schwarzian_const_mul_add (by norm_num : (1 / 4 : ℂ) ≠ 0) (-1 / 4), hcomp,
    TauCeti.schwarzian_pow two_ne_zero (m z), hm_deriv, hS_m]
  dsimp only [m]
  field_simp [h1z, h1pz, h1z2]
  ring

/-- Exact hyperbolic Schwarzian norm of the Koebe function: `discSchwarzianNorm koebeFun = 6`. -/
theorem discSchwarzianNorm_koebeFun : discSchwarzianNorm koebeFun = 6 := by
  have hupper : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian koebeFun z‖ ≤ 6 := by
    intro z hz
    rw [schwarzian_koebeFun hz, norm_div, norm_neg, Complex.norm_ofNat, norm_pow]
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by
      have := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z ^ 2)
      rwa [norm_one, norm_pow] at h
    have hsq_le : (1 - ‖z‖ ^ 2) ^ 2 ≤ ‖1 - z ^ 2‖ ^ 2 := by nlinarith
    have hden_pos : 0 < ‖1 - z ^ 2‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le h1z_pos h1z_le)
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    linarith
  have hbdd : BddAbove
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian koebeFun z‖) ''
        Metric.ball 0 1) :=
    ⟨6, by rintro _ ⟨z, hz, rfl⟩; exact hupper z hz⟩
  have hle : discSchwarzianNorm koebeFun ≤ 6 := by
    rw [discSchwarzianNorm_def]
    refine csSup_le ((nonempty_ball.mpr one_pos).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hupper z hz
  have hge : 6 ≤ discSchwarzianNorm koebeFun := by
    have h0 := mul_norm_schwarzian_le_discSchwarzianNorm hbdd (mem_ball_self one_pos)
    rw [schwarzian_koebeFun (mem_ball_self one_pos)] at h0
    simpa using h0
  linarith

/-- **Non-convexity obstruction:** the Koebe function satisfies `¬ discSchwarzianNorm koebeFun ≤ 2`
(in fact `discSchwarzianNorm koebeFun = 6`). -/
theorem not_discSchwarzianNorm_le_two_koebeFun : ¬ discSchwarzianNorm koebeFun ≤ 2 := by
  rw [discSchwarzianNorm_koebeFun]
  norm_num

end ExtremalAndObstruction

end Complex
