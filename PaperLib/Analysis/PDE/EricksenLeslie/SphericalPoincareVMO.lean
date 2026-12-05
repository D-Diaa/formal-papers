module

public import PaperLib.Analysis.PDE.EricksenLeslie.SphericalMollifier

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spherical Cap Poincaré–Wirtinger Estimate and VMO Normalization on $\mathbb{S}^2$

Three-dimensional shell radial-extension Poincaré–Wirtinger oscillation estimates on spherical
caps for $H^1(\mathbb{S}^2; \mathbb{R}^3)$ maps and the resulting vanishing mean oscillation
(VMO) uniform normalization $\|M_\varepsilon d\| \to 1$ for spherical mollifications of
$d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$.

## Main results

- `PaperLib.EricksenLeslie.sphere_cap_poincare_H1`: spherical cap Poincaré–Wirtinger oscillation
  estimate for every $d \in H^1(\mathbb{S}^2; \mathbb{R}^3)$ at scales $\varepsilon \in (0, 1/8)$.
- `PaperLib.EricksenLeslie.norm_sphereMollMap_le_one`: pointwise bound
  $\|M_\varepsilon d(x)\| \le 1$ on $\mathbb{S}^2$ for $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$.
- `PaperLib.EricksenLeslie.eventually_uniform_norm_sphereMollMap_close`: uniform convergence
  $\|M_\varepsilon d(x)\| \to 1$ on $\mathbb{S}^2$ as $\varepsilon \to 0^+$ for
  $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$.

## References

- H. Brezis & L. Nirenberg, *Degree theory and BMO; part I: Compact manifolds without
  boundaries*, Selecta Math. (N.S.) **1** (1995), no. 2, 197–263, doi:10.1007/bf01671566.
- F. H. Lin & C. Y. Wang, *The Analysis of Harmonic Maps and Their Heat Flows*, World Scientific,
  2008, doi:10.1142/6679.
- R. Schoen & K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. **18** (1983), no. 2, 253–268, doi:10.4310/jdg/1214437663.
-/

public section

namespace PaperLib.EricksenLeslie

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff

private noncomputable abbrev S2 := Metric.sphere (0 : Vec3) 1

private noncomputable abbrev W0 : Set Vec3 := ({(0 : Vec3)}ᶜ : Set Vec3)

/-! ### Part 2: Spherical cap Poincaré–Wirtinger estimate and VMO normalization -/

private noncomputable def capS2 (x : Vec3) (r : ℝ) : Set S2 :=
  {u : S2 | ‖u.1 - x‖ < r}

private lemma measurableSet_capS2 (x : Vec3) (r : ℝ) : MeasurableSet (capS2 x r) :=
  (isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const).measurableSet

private lemma integrable_of_memLp2_S2 {E : Type*} [NormedAddCommGroup E]
    {u : S2 → E} (hu : MemLp u 2 sphereMeasure2) : Integrable u sphereMeasure2 :=
  hu.integrable one_le_two

private lemma integrable_norm_sq_of_memLp2_S2 {E : Type*} [NormedAddCommGroup E]
    {u : S2 → E} (hu : MemLp u 2 sphereMeasure2) :
    Integrable (fun y : S2 ↦ ‖u y‖ ^ 2) sphereMeasure2 :=
  (hu.norm.integrable_mul hu.norm).congr (.of_forall fun y ↦ (sq ‖u y‖).symm)

private lemma hasFDerivAt_homExt {f : Vec3 → Vec3} (hf : ContDiffOn ℝ 1 f W0)
    {p : Vec3} (hp : p ≠ 0) :
    let u := ‖p‖⁻¹ • p
    HasFDerivAt (fun y : Vec3 ↦ f (‖y‖⁻¹ • y))
      ((fderiv ℝ f u).comp
        (‖p‖⁻¹ • (ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ u).smulRight u))) p := by
  intro u
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hr_ne : ‖p‖ ≠ 0 := hr.ne'
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr_ne]
  have hu_mem : u ∈ W0 := sphere_subset_compl_zero (mem_sphere_zero_iff_norm.mpr hu_norm)
  have hnorm : HasFDerivAt (fun y : Vec3 ↦ ‖y‖) (innerSL ℝ u) p := by
    have hsq : HasFDerivAt (fun y : Vec3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p := by
      refine ((hasFDerivAt_id (𝕜 := ℝ) p).norm_sq).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat,
        smul_eq_mul]
    have hsqrt : HasFDerivAt (fun y : Vec3 ↦ √(‖y‖ ^ 2))
        ((1 / (2 * √(‖p‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ p)) p :=
      (Real.hasDerivAt_sqrt (sq_pos_of_pos hr).ne').comp_hasFDerivAt p hsq
    have heq : (fun y : Vec3 ↦ √(‖y‖ ^ 2)) = (fun y : Vec3 ↦ ‖y‖) :=
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
    rw [heq] at hsqrt
    refine hsqrt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [u, innerSL_apply_apply, smul_apply, smul_eq_mul,
      real_inner_smul_left, Real.sqrt_sq hr.le]
    field_simp [hr_ne]
  have hinv : HasFDerivAt (fun y : Vec3 ↦ ‖y‖⁻¹) (-(‖p‖ ^ 2)⁻¹ • innerSL ℝ u) p :=
    (hasDerivAt_inv hr_ne).comp_hasFDerivAt p hnorm
  have hproj : HasFDerivAt (fun y : Vec3 ↦ ‖y‖⁻¹ • y)
      (‖p‖⁻¹ • (ContinuousLinearMap.id ℝ Vec3 - (innerSL ℝ u).smulRight u)) p := by
    have hsm : HasFDerivAt (fun y : Vec3 ↦ ‖y‖⁻¹ • y)
        (‖p‖⁻¹ • ContinuousLinearMap.id ℝ Vec3 + (-(‖p‖ ^ 2)⁻¹ • innerSL ℝ u).smulRight p) p :=
      HasFDerivAt.smul hinv (hasFDerivAt_id (𝕜 := ℝ) p)
    refine hsm.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    change ‖p‖⁻¹ • v + (-(‖p‖ ^ 2)⁻¹ * ⟪u, v⟫) • p = ‖p‖⁻¹ • (v - ⟪u, v⟫ • u)
    simp only [u, sub_eq_add_neg, smul_add, smul_neg, smul_smul, neg_mul, neg_smul]
    congr 2; congr 1; ring
  have hf_at : HasFDerivAt f (fderiv ℝ f u) u :=
    ((hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu_mem)).differentiableAt
      one_ne_zero).hasFDerivAt
  exact hf_at.comp p hproj

private lemma fderiv_homExt_apply {f : Vec3 → Vec3} (hf : ContDiffOn ℝ 1 f W0)
    {p : Vec3} (hp : p ≠ 0) (v : Vec3) :
    fderiv ℝ (fun y : Vec3 ↦ f (‖y‖⁻¹ • y)) p v =
      ‖p‖⁻¹ • ∑ k : Fin 3, v k • sphereVecGrad k f (‖p‖⁻¹ • p) := by
  set u := ‖p‖⁻¹ • p
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hu_mem : u ∈ W0 := sphere_subset_compl_zero (mem_sphere_zero_iff_norm.mpr hu_norm)
  have hf_diff : DifferentiableAt ℝ f u :=
    (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu_mem)).differentiableAt one_ne_zero
  rw [(hasFDerivAt_homExt hf hp).fderiv]
  change fderiv ℝ f u (‖p‖⁻¹ • (v - ⟪u, v⟫ • u)) =
    ‖p‖⁻¹ • ∑ k : Fin 3, v k • sphereVecGrad k f u
  rw [map_smul]
  congr 1
  have hsingle : ∀ (j α : Fin 3), (EuclideanSpace.single j (1 : ℝ)) α = if α = j then 1 else 0 :=
    fun j α ↦ by simp [EuclideanSpace.single]
  have hv_exp : v - ⟪u, v⟫ • u =
      ∑ k : Fin 3, v k • (EuclideanSpace.single k (1 : ℝ) - u k • u) := by
    ext α
    have hvu : ⟪u, v⟫ = ∑ k : Fin 3, u k * v k := by
      simp [PiLp.inner_apply, mul_comm]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      hvu, hsingle, PiLp.add_apply]
    fin_cases α <;> simp <;> ring
  rw [hv_exp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]
  congr 1
  ext α
  have hproj_fd : ∀ w : Vec3, (fderiv ℝ f u w) α = fderiv ℝ (fun y ↦ f y α) u w := fun w ↦ by
    have hcomp : HasFDerivAt (fun y ↦ f y α)
        ((EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ f u)) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp u hf_diff.hasFDerivAt
    rw [hcomp.fderiv]; rfl
  rw [hproj_fd, sphereVecGrad_apply, sphereGrad_apply, map_sub, map_smul, smul_eq_mul]
  have hu_exp : u = ∑ j : Fin 3, u j • EuclideanSpace.single j (1 : ℝ) := by
    ext β
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsingle]
    fin_cases β <;> simp
  have hfu : fderiv ℝ (fun y ↦ f y α) u u =
      ∑ j : Fin 3, coordPartialDeriv j (fun y ↦ f y α) u * u j := by
    conv_lhs => arg 2; rw [hu_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, coordPartialDeriv_apply, mul_comm]
  rw [hfu, coordPartialDeriv_apply, mul_comm]

private lemma norm_fderiv_homExt_sq_le {f : Vec3 → Vec3} (hf : ContDiffOn ℝ 1 f W0)
    {p : Vec3} (hp : p ≠ 0) (v : Vec3) :
    ‖fderiv ℝ (fun y : Vec3 ↦ f (‖y‖⁻¹ • y)) p v‖ ^ 2 ≤
      (‖p‖ ^ 2)⁻¹ * ‖v‖ ^ 2 * ∑ k : Fin 3, ‖sphereVecGrad k f (‖p‖⁻¹ • p)‖ ^ 2 := by
  rw [fderiv_homExt_apply hf hp v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
    mul_pow, inv_pow, mul_assoc]
  gcongr
  have htri : ‖∑ k : Fin 3, v k • sphereVecGrad k f (‖p‖⁻¹ • p)‖ ≤
      ∑ k : Fin 3, |v k| * ‖sphereVecGrad k f (‖p‖⁻¹ • p)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hv2 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  refine hsq1.trans ?_
  rw [hv2]
  simp only [Fin.sum_univ_three]
  set a0 := |v 0|; set a1 := |v 1|; set a2 := |v 2|
  set b0 := ‖sphereVecGrad 0 f (‖p‖⁻¹ • p)‖
  set b1 := ‖sphereVecGrad 1 f (‖p‖⁻¹ • p)‖
  set b2 := ‖sphereVecGrad 2 f (‖p‖⁻¹ • p)‖
  have hsqa : a0 ^ 2 = (v 0) ^ 2 ∧ a1 ^ 2 = (v 1) ^ 2 ∧ a2 ^ 2 = (v 2) ^ 2 :=
    ⟨sq_abs _, sq_abs _, sq_abs _⟩
  nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
    sq_nonneg (a1 * b2 - a2 * b1), hsqa.1, hsqa.2.1, hsqa.2.2]

private lemma sq_intervalIntegral_le {h : ℝ → ℝ} (hc : ContinuousOn h (Set.Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, h t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (h t) ^ 2 := by
  set m : ℝ := ∫ t in (0 : ℝ)..1, h t
  have hi1 : IntervalIntegrable h volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t ↦ (h t) ^ 2) volume 0 1 :=
    (hc.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hi_m : IntervalIntegrable (fun _ : ℝ ↦ m ^ 2) volume 0 1 := intervalIntegrable_const
  have hi_2mh : IntervalIntegrable (fun t ↦ 2 * m * h t) volume 0 1 := hi1.const_mul (2 * m)
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (h t - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : (fun t ↦ (h t - m) ^ 2) = fun t ↦ ((h t) ^ 2 - 2 * m * h t) + m ^ 2 :=
    funext fun t ↦ by ring
  rw [hexp, intervalIntegral.integral_add (hi2.sub hi_2mh) hi_m,
    intervalIntegral.integral_sub hi2 hi_2mh, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnn
  simp only [sub_zero, smul_eq_mul, one_mul] at hnn
  linarith

private lemma measurable_indicator_of_continuousOn_open {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {s : Set E} (hs : IsOpen s) {g : E → ℝ}
    (hg : ContinuousOn g s) : Measurable (s.indicator g) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hopen : IsOpen (s ∩ g ⁻¹' U) := isOpen_iff_mem_nhds.mpr fun w hw ↦
    Filter.inter_mem (hs.mem_nhds hw.1)
      ((hg.continuousAt (hs.mem_nhds hw.1)).preimage_mem_nhds (hU.mem_nhds hw.2))
  by_cases h0 : (0 : ℝ) ∈ U
  · have heq : s.indicator g ⁻¹' U = (s ∩ g ⁻¹' U) ∪ sᶜ := by
      ext w; by_cases hw : w ∈ s <;> simp [hw, h0]
    rw [heq]
    exact hopen.measurableSet.union hs.measurableSet.compl
  · have heq : s.indicator g ⁻¹' U = s ∩ g ⁻¹' U := by
      ext w; by_cases hw : w ∈ s <;> simp [hw, h0]
    rw [heq]
    exact hopen.measurableSet

private lemma sphereMeasure2_real_capS2_le (x : Vec3) (r : ℝ) :
    sphereMeasure2.real (capS2 x r) ≤ 4 * Real.pi := by
  calc sphereMeasure2.real (capS2 x r)
      ≤ sphereMeasure2.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 4 * Real.pi := sphereMeasure2_real_univ

private lemma ball_double_integral_le_of_G {B : Set Vec3} (hB_open : IsOpen B)
    (hB_fin : volume B < ⊤) {G : Vec3 → ℝ} (hG_meas : Measurable G) (hG_nn : ∀ w, 0 ≤ G w)
    {M_G : ℝ} (hG_le : ∀ w, G w ≤ M_G) (hG_int : Integrable G (volume : Measure Vec3)) :
    (∫ p in B, ∫ q in B, ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q)) ≤
      (volume B).toReal * (8 * ∫ w : Vec3, G w) := by
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hI_G_nn : 0 ≤ ∫ w : Vec3, G w := integral_nonneg hG_nn
  let μB : Measure Vec3 := volume.restrict B
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μB := ⟨by simp [μB, hB_fin]⟩
  have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hM_G_nn : 0 ≤ M_G := (hG_nn 0).trans (hG_le 0)
  have hcont_aff : ∀ r : ℝ, Continuous (fun pq : Vec3 × Vec3 ↦ (1 - r) • pq.1 + r • pq.2) :=
    fun r ↦ by fun_prop
  have hslice_all : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (∫ p in B, ∫ q in B, G ((1 - t) • p + t • q)) ≤
        (volume B).toReal * (8 * ∫ w : Vec3, G w) := fun t ht ↦ by
    have hstep : ∀ s : ℝ, (1 / 2 : ℝ) ≤ s →
        (∫ p in B, ∫ q in B, G ((1 - s) • p + s • q)) ≤
          (volume B).toReal * (8 * ∫ w : Vec3, G w) := fun s hs ↦ by
      have hs_pos : 0 < s := by linarith
      have hinner : ∀ p : Vec3, (∫ q in B, G ((1 - s) • p + s • q)) ≤ 8 * ∫ w : Vec3, G w := by
        intro p
        have htr : Integrable (fun w : Vec3 ↦ G ((1 - s) • p + w)) (volume : Measure Vec3) :=
          hG_int.comp_add_left ((1 - s) • p)
        have hsc : Integrable (fun q : Vec3 ↦ G ((1 - s) • p + s • q)) (volume : Measure Vec3) :=
          htr.comp_smul hs_pos.ne'
        have hmono : (∫ q in B, G ((1 - s) • p + s • q)) ≤
            ∫ q : Vec3, G ((1 - s) • p + s • q) :=
          setIntegral_le_integral hsc (.of_forall fun _ ↦ hG_nn _)
        have heval : (∫ q : Vec3, G ((1 - s) • p + s • q)) = (s ^ 3)⁻¹ * ∫ w : Vec3, G w := by
          have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Vec3))
            (fun w : Vec3 ↦ G ((1 - s) • p + w)) (hR := hs_pos.le)
          rw [finrank_euclideanSpace_fin, smul_eq_mul,
            MeasureTheory.integral_add_left_eq_self G ((1 - s) • p)] at h1
          exact h1
        have hs3 : (s ^ 3)⁻¹ ≤ 8 := by
          have h1 : (1 / 8 : ℝ) ≤ s ^ 3 := calc
            (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
            _ ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) h1
          linarith
        rw [heval] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_right hs3 hI_G_nn)
      have hmeas_q : AEStronglyMeasurable (fun p : Vec3 ↦ ∫ q in B, G ((1 - s) • p + s • q)) μB :=
        (hG_meas.comp (hcont_aff s).measurable).aestronglyMeasurable.integral_prod_right'
      have hint_p : Integrable (fun p : Vec3 ↦ ∫ q in B, G ((1 - s) • p + s • q)) μB :=
        Integrable.of_bound hmeas_q (8 * ∫ w : Vec3, G w) (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg hB_meas fun _ _ ↦ hG_nn _)]
          exact hinner p)
      have hle := integral_mono hint_p (integrable_const (8 * ∫ w : Vec3, G w)) hinner
      simpa [μB, Measure.real, smul_eq_mul] using hle
    by_cases hhalf : (1 / 2 : ℝ) ≤ t
    · exact hstep t hhalf
    · push Not at hhalf
      have hint_prod : Integrable (fun pq : Vec3 × Vec3 ↦ G ((1 - t) • pq.1 + t • pq.2))
          (μB.prod μB) :=
        Integrable.of_bound (hG_meas.comp (hcont_aff t).measurable).aestronglyMeasurable M_G
          (.of_forall fun pq ↦ by rw [Real.norm_of_nonneg (hG_nn _)]; exact hG_le _)
      have hswap : (∫ p in B, ∫ q in B, G ((1 - t) • p + t • q)) =
          ∫ q in B, ∫ p in B, G ((1 - (1 - t)) • q + (1 - t) • p) := by
        rw [MeasureTheory.integral_integral_swap hint_prod]
        congr 1; ext q; congr 1; ext p; congr 1; module
      rw [hswap]
      exact hstep (1 - t) (by linarith)
  have hcont_3 : Continuous (fun z : (Vec3 × Vec3) × ℝ ↦ (1 - z.2) • z.1.1 + z.2 • z.1.2) := by
    fun_prop
  have hint_3 : Integrable (fun z : (Vec3 × Vec3) × ℝ ↦ G ((1 - z.2) • z.1.1 + z.2 • z.1.2))
      ((μB.prod μB).prod μI) :=
    Integrable.of_bound (hG_meas.comp hcont_3.measurable).aestronglyMeasurable M_G
      (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hG_nn _)]; exact hG_le _)
  have hint_pq : Integrable
      (fun pq : Vec3 × Vec3 ↦ ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • pq.1 + t • pq.2))
      (μB.prod μB) :=
    hint_3.integral_prod_left
  have hlhs_eq : (∫ p in B, ∫ q in B, ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q)) =
      ∫ t in Set.Ioc (0 : ℝ) 1, ∫ p in B, ∫ q in B, G ((1 - t) • p + t • q) := by
    rw [← MeasureTheory.integral_prod _ hint_pq, MeasureTheory.integral_integral_swap hint_3]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    have hint_t : Integrable (fun pq : Vec3 × Vec3 ↦ G ((1 - t) • pq.1 + t • pq.2))
        (μB.prod μB) :=
      Integrable.of_bound (hG_meas.comp (hcont_aff t).measurable).aestronglyMeasurable M_G
        (.of_forall fun pq ↦ by rw [Real.norm_of_nonneg (hG_nn _)]; exact hG_le _)
    exact MeasureTheory.integral_prod _ hint_t
  rw [hlhs_eq]
  have hint_t_int : Integrable
      (fun t : ℝ ↦ ∫ p in B, ∫ q in B, G ((1 - t) • p + t • q)) μI := by
    refine Integrable.of_bound ?_ ((volume B).toReal * (8 * ∫ w : Vec3, G w))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg hB_meas fun _ _ ↦
          setIntegral_nonneg hB_meas fun _ _ ↦ hG_nn _)]
        exact hslice_all t ht)
    have hcont_3s : Continuous (fun z : ℝ × (Vec3 × Vec3) ↦ (1 - z.1) • z.2.1 + z.1 • z.2.2) := by
      fun_prop
    have hmeas_t : AEStronglyMeasurable
        (fun t : ℝ ↦ ∫ pq : Vec3 × Vec3, G ((1 - t) • pq.1 + t • pq.2) ∂(μB.prod μB)) μI :=
      (hG_meas.comp hcont_3s.measurable).aestronglyMeasurable.integral_prod_right'
    refine hmeas_t.congr (.of_forall fun t ↦ ?_)
    have hint_t : Integrable (fun pq : Vec3 × Vec3 ↦ G ((1 - t) • pq.1 + t • pq.2))
        (μB.prod μB) :=
      Integrable.of_bound (hG_meas.comp (hcont_aff t).measurable).aestronglyMeasurable M_G
        (.of_forall fun pq ↦ by rw [Real.norm_of_nonneg (hG_nn _)]; exact hG_le _)
    exact MeasureTheory.integral_prod _ hint_t
  have hle := setIntegral_mono_on hint_t_int (integrableOn_const (by simp)) measurableSet_Ioc
    hslice_all
  simpa [Measure.real, Real.volume_Ioc, smul_eq_mul] using hle

private lemma sphere_cap_ball_upper_smooth {f : Vec3 → Vec3} (hf : ContDiffOn ℝ 1 f W0)
    {x : Vec3} (hx : x ∈ S2) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    (∫ p in Metric.ball x (2 * ε), ∫ q in Metric.ball x (2 * ε),
        ‖f (‖q‖⁻¹ • q) - f (‖p‖⁻¹ • p)‖ ^ 2) ≤
      (4 * ε) ^ 2 * ((volume (Metric.ball x (2 * ε))).toReal * (8 * ((4 * ε) *
        ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2 ∂sphereMeasure2))) := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  set B : Set Vec3 := Metric.ball x (2 * ε)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ := measure_ball_lt_top
  have hB_sub : B ⊆ W0 := fun w hw h0 ↦ by
    have hdist : ‖w - x‖ < 2 * ε := by simpa [B, Metric.mem_ball, dist_eq_norm] using hw
    rw [h0, zero_sub, norm_neg, hx_norm] at hdist
    linarith
  have hB_norm_ge : ∀ w ∈ B, (3 / 4 : ℝ) ≤ ‖w‖ := fun w hw ↦ by
    have hdist : ‖w - x‖ < 2 * ε := by simpa [B, Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖x‖ ≤ ‖w‖ + ‖w - x‖ := by
      have := norm_add_le w (x - w)
      simpa [norm_sub_rev] using this
    linarith
  let F : Vec3 → Vec3 := fun w ↦ f (‖w‖⁻¹ • w)
  have hF_cd : ContDiffOn ℝ 1 F W0 := by
    have hnorm_cd : ContDiffOn ℝ 1 (fun w : Vec3 ↦ ‖w‖) W0 := fun w hw ↦
      (contDiffAt_norm (𝕜 := ℝ) hw).contDiffWithinAt
    have hunit_cd : ContDiffOn ℝ 1 (fun w : Vec3 ↦ ‖w‖⁻¹ • w) W0 :=
      (hnorm_cd.inv fun w hw ↦ norm_ne_zero_iff.mpr hw).smul contDiffOn_id
    exact hf.comp hunit_cd fun w hw ↦ by
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      exact sphere_subset_compl_zero (mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']))
  have hgrad_k_cont : ∀ k : Fin 3, Continuous (fun u : S2 ↦ ‖sphereVecGrad k f u.1‖ ^ 2) :=
    fun k ↦ by
      have hk : Continuous (fun u : S2 ↦ sphereVecGrad k f u.1) := by
        simp_rw [sphereVecGrad_def]
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
        exact continuous_sphereGrad_on_sphere isClosed_singleton.isOpen_compl
          sphere_subset_compl_zero
          ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hf (mapsTo_univ _ _)) k
      exact hk.norm.pow 2
  have hgrad_cont : Continuous (fun u : S2 ↦ ∑ k : Fin 3, ‖sphereVecGrad k f u.1‖ ^ 2) := by
    simp only [Fin.sum_univ_three]
    exact ((hgrad_k_cont 0).add (hgrad_k_cont 1)).add (hgrad_k_cont 2)
  obtain ⟨M_grad, hM_grad⟩ := isCompact_univ.exists_bound_of_continuousOn hgrad_cont.continuousOn
  set M_G : ℝ := (16 / 9 : ℝ) * (|M_grad| + 1)
  have hM_G_nn : 0 ≤ M_G := by positivity
  let G0 : Vec3 → ℝ := fun w ↦ (‖w‖ ^ 2)⁻¹ * ∑ k : Fin 3, ‖sphereVecGrad k f (‖w‖⁻¹ • w)‖ ^ 2
  let G : Vec3 → ℝ := B.indicator G0
  have hG_nn : ∀ w : Vec3, 0 ≤ G w := fun w ↦ by
    unfold G G0
    by_cases hw : w ∈ B
    · simp only [Set.indicator_of_mem hw]
      exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · simp [Set.indicator_of_notMem hw]
  have hG_le : ∀ w : Vec3, G w ≤ M_G := fun w ↦ by
    unfold G G0
    by_cases hw : w ∈ B
    · simp only [Set.indicator_of_mem hw]
      have hw_ge : (3 / 4 : ℝ) ≤ ‖w‖ := hB_norm_ge w hw
      have hw_pos : 0 < ‖w‖ := by linarith
      have hu_mem : ‖w‖⁻¹ • w ∈ S2 := mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne'])
      have hsum_le : (∑ k : Fin 3, ‖sphereVecGrad k f (‖w‖⁻¹ • w)‖ ^ 2) ≤ |M_grad| + 1 := by
        have hb := hM_grad ⟨‖w‖⁻¹ • w, hu_mem⟩ (Set.mem_univ _)
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hb
        linarith [le_abs_self M_grad]
      have hinv_le : (‖w‖ ^ 2)⁻¹ ≤ 16 / 9 := by
        have hsq : (9 / 16 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 16) hsq
        linarith
      calc (‖w‖ ^ 2)⁻¹ * ∑ k : Fin 3, ‖sphereVecGrad k f (‖w‖⁻¹ • w)‖ ^ 2
          ≤ (16 / 9 : ℝ) * (|M_grad| + 1) := by gcongr
        _ = M_G := rfl
    · simp [Set.indicator_of_notMem hw, hM_G_nn]
  have hG0_cont : ContinuousOn G0 B := by
    have hnorm_c : ContinuousOn (fun w : Vec3 ↦ (‖w‖ ^ 2)⁻¹) B :=
      (continuous_norm.continuousOn.pow 2).inv₀ fun w hw ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hB_sub hw))
    have hunit_raw : ContinuousOn (fun w : Vec3 ↦ ‖w‖⁻¹ • w) B :=
      (continuous_norm.continuousOn.inv₀ fun w hw ↦
        norm_ne_zero_iff.mpr (hB_sub hw)).smul continuousOn_id
    have hunit_mem : ∀ w ∈ B, ‖w‖⁻¹ • w ∈ S2 := fun w hw ↦ by
      have hp : 0 < ‖w‖ := norm_pos_iff.mpr (hB_sub hw)
      exact mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])
    have hgrad_on : ContinuousOn (fun u : Vec3 ↦ ∑ k : Fin 3, ‖sphereVecGrad k f u‖ ^ 2) S2 :=
      continuousOn_iff_continuous_domRestrict.mpr hgrad_cont
    exact hnorm_c.mul (hgrad_on.comp hunit_raw hunit_mem)
  have hG_meas : Measurable G :=
    measurable_indicator_of_continuousOn_open Metric.isOpen_ball hG0_cont
  have hG_int : Integrable G (volume : Measure Vec3) :=
    IntegrableOn.integrable_indicator
      (IntegrableOn.of_bound hB_fin (hG0_cont.aestronglyMeasurable hB_meas) M_G
        (ae_restrict_of_forall_mem hB_meas fun w hw ↦ by
          have hgw := hG_le w; have hgn := hG_nn w
          simp only [G, Set.indicator_of_mem hw] at hgw hgn
          rwa [Real.norm_of_nonneg hgn])) hB_meas
  -- Segment FTC bound for p, q ∈ B
  have hseg : ∀ p ∈ B, ∀ q ∈ B,
      ‖F q - F p‖ ^ 2 ≤ (4 * ε) ^ 2 * ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q) := by
    intro p hp q hq
    let γ : ℝ → Vec3 := fun t ↦ (1 - t) • p + t • q
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht ↦
      convex_ball x (2 * ε) hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (q - p) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • p) (-(1 : ℝ) • p) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const p
      have h2 : HasDerivAt (fun s : ℝ ↦ s • q) ((1 : ℝ) • q) t :=
        (hasDerivAt_id t).smul_const q
      convert h1.add h2 using 1
      simp [sub_eq_add_neg, add_comm]
    have hFγ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ t) (q - p)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hF_at : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
        ((hF_cd.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds
          (hB_sub (hγ_mem t ht)))).differentiableAt one_ne_zero).hasFDerivAt
      exact hF_at.comp_hasDerivAt t (hγ_deriv t)
    have hγ_cont : Continuous γ := by fun_prop
    have hF'_cont : ContinuousOn (fun t ↦ fderiv ℝ F (γ t) (q - p)) (Set.Icc 0 1) := by
      have hfderiv_c : ContinuousOn (fderiv ℝ F) W0 :=
        hF_cd.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl
      have hcomp_c : ContinuousOn (fun t ↦ fderiv ℝ F (γ t)) (Set.Icc 0 1) :=
        hfderiv_c.comp hγ_cont.continuousOn fun t ht ↦ hB_sub (hγ_mem t ht)
      exact hcomp_c.clm_apply continuousOn_const
    have hftc : (∫ t in (0 : ℝ)..1, fderiv ℝ F (γ t) (q - p)) = F q - F p := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hFγ_deriv
        (hF'_cont.intervalIntegrable_of_Icc zero_le_one)
      simpa [γ] using this
    have hnorm_le : ‖F q - F p‖ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (γ t) (q - p)‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hsq_le : ‖F q - F p‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (γ t) (q - p)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (sq_intervalIntegral_le hF'_cont.norm)
    have hqp : ‖q - p‖ ≤ 4 * ε := by
      have hp' : ‖p - x‖ < 2 * ε := by simpa [B, Metric.mem_ball, dist_eq_norm] using hp
      have hq' : ‖q - x‖ < 2 * ε := by simpa [B, Metric.mem_ball, dist_eq_norm] using hq
      have htri : ‖q - p‖ ≤ ‖q - x‖ + ‖p - x‖ := by
        have := norm_add_le (q - x) (x - p)
        simpa [norm_sub_rev] using this
      linarith
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ F (γ t) (q - p)‖ ^ 2 ≤ (4 * ε) ^ 2 * G (γ t) := fun t ht ↦ by
      have hmem : γ t ∈ B := hγ_mem t ht
      have hb := norm_fderiv_homExt_sq_le hf (hB_sub hmem) (q - p)
      have hqp2 : ‖q - p‖ ^ 2 ≤ (4 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqp 2
      have hnn_g : 0 ≤ (‖γ t‖ ^ 2)⁻¹ * ∑ k : Fin 3, ‖sphereVecGrad k f (‖γ t‖⁻¹ • γ t)‖ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc ‖fderiv ℝ F (γ t) (q - p)‖ ^ 2
          ≤ (‖γ t‖ ^ 2)⁻¹ * ‖q - p‖ ^ 2 *
              ∑ k : Fin 3, ‖sphereVecGrad k f (‖γ t‖⁻¹ • γ t)‖ ^ 2 := hb
        _ = ‖q - p‖ ^ 2 * ((‖γ t‖ ^ 2)⁻¹ *
              ∑ k : Fin 3, ‖sphereVecGrad k f (‖γ t‖⁻¹ • γ t)‖ ^ 2) := by ring
        _ ≤ (4 * ε) ^ 2 * ((‖γ t‖ ^ 2)⁻¹ *
              ∑ k : Fin 3, ‖sphereVecGrad k f (‖γ t‖⁻¹ • γ t)‖ ^ 2) := by gcongr
        _ = (4 * ε) ^ 2 * G (γ t) := by simp [G, G0, Set.indicator_of_mem hmem]
    have hGγ_cont : ContinuousOn (fun t ↦ G (γ t)) (Set.Icc 0 1) := by
      refine (hG0_cont.comp hγ_cont.continuousOn hγ_mem).congr fun t ht ↦ ?_
      simp [G, Set.indicator_of_mem (hγ_mem t ht)]
    have hint_le : (∫ t in (0 : ℝ)..1, ‖fderiv ℝ F (γ t) (q - p)‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..1, (4 * ε) ^ 2 * G (γ t) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hF'_cont.norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((hGγ_cont.const_mul _).intervalIntegrable_of_Icc zero_le_one) hpt
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hres := hsq_le.trans hint_le
    rwa [intervalIntegral.integral_of_le zero_le_one] at hres
  -- Upper bound on ∫_B ∫_B ‖F q - F p‖ ^ 2
  have hF_cont_S2 : Continuous (fun u : S2 ↦ f u.1) :=
    hf.continuousOn.comp_continuous continuous_subtype_val fun u ↦ sphere_subset_compl_zero u.2
  obtain ⟨M_f, hM_f⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont_S2.continuousOn
  have hF_bd : ∀ w ∈ B, ‖F w‖ ≤ |M_f| := fun w hw ↦ by
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (hB_sub hw)
    have hu : ‖w‖⁻¹ • w ∈ S2 := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne'])
    exact (hM_f ⟨‖w‖⁻¹ • w, hu⟩ (Set.mem_univ _)).trans (le_abs_self _)
  have hF_cont_B : ContinuousOn F B := hF_cd.continuousOn.mono hB_sub
  have hB_upper : (∫ p in B, ∫ q in B, ‖F q - F p‖ ^ 2) ≤
      (4 * ε) ^ 2 * ((volume B).toReal * (8 * ∫ w : Vec3, G w)) := by
    let μB : Measure Vec3 := volume.restrict B
    let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have : IsFiniteMeasure μB := ⟨by simp [μB, hB_fin]⟩
    have : IsFiniteMeasure μI := ⟨by simp [μI]⟩
    have hcont_3 : Continuous (fun z : (Vec3 × Vec3) × ℝ ↦ (1 - z.2) • z.1.1 + z.2 • z.1.2) := by
      fun_prop
    have hint_3 : Integrable (fun z : (Vec3 × Vec3) × ℝ ↦ G ((1 - z.2) • z.1.1 + z.2 • z.1.2))
        ((μB.prod μB).prod μI) :=
      Integrable.of_bound (hG_meas.comp hcont_3.measurable).aestronglyMeasurable M_G
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (hG_nn _)]; exact hG_le _)
    have hint_rhs_p : ∀ p : Vec3, Integrable
        (fun q : Vec3 ↦ ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q)) μB := fun p ↦ by
      have hcont_p : Continuous (fun z : Vec3 × ℝ ↦ (1 - z.2) • p + z.2 • z.1) := by fun_prop
      exact (Integrable.of_bound (hG_meas.comp hcont_p.measurable).aestronglyMeasurable M_G
        (.of_forall fun z ↦ by
          dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (hG_nn _)]; exact hG_le _))
        |>.integral_prod_left
    have hint_lhs_p : ∀ p ∈ B, Integrable (fun q : Vec3 ↦ ‖F q - F p‖ ^ 2) μB := fun p hp ↦ by
      have hcq : ContinuousOn (fun q : Vec3 ↦ ‖F q - F p‖ ^ 2) B :=
        ((hF_cont_B.sub continuousOn_const).norm).pow 2
      exact IntegrableOn.of_bound hB_fin (hcq.aestronglyMeasurable hB_meas)
        ((2 * |M_f|) ^ 2) (ae_restrict_of_forall_mem hB_meas fun q hq ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have htri : ‖F q - F p‖ ≤ 2 * |M_f| :=
            (norm_sub_le _ _).trans (by linarith [hF_bd q hq, hF_bd p hp])
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2)
    have hinner_le : ∀ p ∈ B, (∫ q in B, ‖F q - F p‖ ^ 2) ≤
        (4 * ε) ^ 2 * ∫ q in B, ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q) := fun p hp ↦ by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hint_lhs_p p hp) ((hint_rhs_p p).const_mul _) hB_meas
        fun q hq ↦ hseg p hp q hq
    have hint_lhs_out : Integrable (fun p : Vec3 ↦ ∫ q in B, ‖F q - F p‖ ^ 2) μB := by
      have hcont_pq : ContinuousOn (fun pq : Vec3 × Vec3 ↦ ‖F pq.2 - F pq.1‖ ^ 2) (B ×ˢ B) :=
        (((hF_cont_B.comp continuousOn_snd fun _ (h : _ ∈ B ×ˢ B) ↦ h.2).sub
          (hF_cont_B.comp continuousOn_fst fun _ (h : _ ∈ B ×ˢ B) ↦ h.1)).norm).pow 2
      have hmeas_pq : AEStronglyMeasurable (fun pq : Vec3 × Vec3 ↦ ‖F pq.2 - F pq.1‖ ^ 2)
          (μB.prod μB) := by
        dsimp only [μB]
        rw [Measure.prod_restrict]
        exact hcont_pq.aestronglyMeasurable (hB_meas.prod hB_meas)
      exact (Integrable.of_bound hmeas_pq ((2 * |M_f|) ^ 2) (by
        dsimp only [μB]
        rw [Measure.prod_restrict]
        exact ae_restrict_of_forall_mem (hB_meas.prod hB_meas) fun pq hpq ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hF_bd pq.2 hpq.2, hF_bd pq.1 hpq.1])) 2
        )).integral_prod_left
    have hint_rhs_out : Integrable
        (fun p : Vec3 ↦ ∫ q in B, ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q)) μB :=
      hint_3.integral_prod_left.integral_prod_left
    calc (∫ p in B, ∫ q in B, ‖F q - F p‖ ^ 2)
        ≤ ∫ p in B, (4 * ε) ^ 2 *
            ∫ q in B, ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q) :=
          setIntegral_mono_on hint_lhs_out (hint_rhs_out.const_mul _) hB_meas hinner_le
      _ = (4 * ε) ^ 2 * ∫ p in B, ∫ q in B,
            ∫ t in Set.Ioc (0 : ℝ) 1, G ((1 - t) • p + t • q) := integral_const_mul _ _
      _ ≤ (4 * ε) ^ 2 * ((volume B).toReal * (8 * ∫ w : Vec3, G w)) := by
          gcongr
          exact ball_double_integral_le_of_G Metric.isOpen_ball hB_fin hG_meas hG_nn hG_le hG_int
  -- Polar bound on ∫ w, G w
  have hIG_le : (∫ w : Vec3, G w) ≤
      (4 * ε) * ∫ u in capS2 x (4 * ε), ∑ k : Fin 3, ‖sphereVecGrad k f u.1‖ ^ 2
        ∂sphereMeasure2 := by
    have hfin : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi G hG_int, ← sphereMeasure2_def, hfin]
    have hcap_int : Integrable (fun u : S2 ↦ (4 * ε) * (capS2 x (4 * ε)).indicator
        (fun u : S2 ↦ ∑ k : Fin 3, ‖sphereVecGrad k f u.1‖ ^ 2) u) sphereMeasure2 :=
      ((hgrad_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator
        (measurableSet_capS2 x (4 * ε))).const_mul _
    have hpolar_int : Integrable (fun u : S2 ↦ ∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • G (r • u.1))
        sphereMeasure2 := by
      have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere G hG_int).1
      have h1 : Integrable (fun u : S2 ↦ ∫ r : Set.Ioi (0 : ℝ), G ((r : ℝ) • u.1)
          ∂Measure.volumeIoiPow (Module.finrank ℝ Vec3 - 1)) sphereMeasure2 := by
        simpa [sphereMeasure2_def] using hprod.integral_prod_left
      refine h1.congr (.of_forall fun u ↦ ?_)
      dsimp only; rw [hfin]; exact TauCeti.integral_volumeIoiPow (3 - 1) (fun r : ℝ ↦ G (r • u.1))
    have hmono := integral_mono hpolar_int hcap_int fun u ↦ by
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hdom : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (3 - 1) • G (r • u.1) ≤
          (Set.Ioo (1 - 2 * ε) (1 + 2 * ε)).indicator
            (fun _ ↦ (capS2 x (4 * ε)).indicator
              (fun u : S2 ↦ ∑ k : Fin 3, ‖sphereVecGrad k f u.1‖ ^ 2) u) r := fun r hr ↦ by
        have hr0 : 0 < r := Set.mem_Ioi.mp hr
        have hnorm_ru : ‖r • u.1‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
        by_cases hmem : r • u.1 ∈ B
        · have hdist : ‖r • u.1 - x‖ < 2 * ε := by
            simpa [B, Metric.mem_ball, dist_eq_norm] using hmem
          have hr_abs : |r - 1| < 2 * ε := by
            have h1 := abs_norm_sub_norm_le (r • u.1) x
            rw [hnorm_ru, hx_norm] at h1
            exact h1.trans_lt hdist
          have hr_mem : r ∈ Set.Ioo (1 - 2 * ε) (1 + 2 * ε) := by
            have := abs_lt.mp hr_abs; exact ⟨by linarith, by linarith⟩
          have hu_cap : u ∈ capS2 x (4 * ε) := by
            change ‖u.1 - x‖ < 4 * ε
            have h1 : ‖u.1 - r • u.1‖ = |r - 1| := by
              have : u.1 - r • u.1 = (1 - r) • u.1 := by module
              rw [this, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_sub_comm]
            have htri : ‖u.1 - x‖ ≤ ‖u.1 - r • u.1‖ + ‖r • u.1 - x‖ := by
              simpa using norm_add_le (u.1 - r • u.1) (r • u.1 - x)
            linarith
          have hunit : r⁻¹ • (r • u.1) = u.1 := by
            rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          simp only [G, G0, Set.indicator_of_mem hmem, Set.indicator_of_mem hr_mem,
            Set.indicator_of_mem hu_cap, smul_eq_mul, hnorm_ru, hunit]
          have : r ^ (3 - 1) = r ^ 2 := rfl
          rw [this, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr0.ne'), one_mul]
        · simp only [G, Set.indicator_of_notMem hmem, smul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) r
      have hint_dom : IntegrableOn
          ((Set.Ioo (1 - 2 * ε) (1 + 2 * ε)).indicator
            (fun _ ↦ (capS2 x (4 * ε)).indicator
              (fun u : S2 ↦ ∑ k : Fin 3, ‖sphereVecGrad k f u.1‖ ^ 2) u)) (Set.Ioi 0) :=
        ((integrableOn_const
          (by simp : volume (Set.Ioo (1 - 2 * ε) (1 + 2 * ε)) ≠ ⊤)).integrable_indicator
          measurableSet_Ioo).integrableOn
      have hint_u : IntegrableOn (fun r : ℝ ↦ r ^ (3 - 1) • G (r • u.1)) (Set.Ioi 0) := by
        refine hint_dom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
          rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg
            (pow_nonneg (Set.mem_Ioi.mp hr).le _) (hG_nn _))]
          exact hdom r hr)
        exact ((measurable_id.pow_const _).smul
          (hG_meas.comp (measurable_id.smul_const u.1))).aestronglyMeasurable
      have hle := setIntegral_mono_on hint_u hint_dom measurableSet_Ioi hdom
      have hsub_ioo : Set.Ioo (1 - 2 * ε) (1 + 2 * ε) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ by
        simp only [Set.mem_Ioo, Set.mem_Ioi] at hr ⊢; linarith
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right hsub_ioo,
        setIntegral_const] at hle
      have hvol : (volume (Set.Ioo (1 - 2 * ε) (1 + 2 * ε))).toReal = 4 * ε := by
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [Measure.real, hvol, smul_eq_mul] at hle
      exact hle
    rw [integral_const_mul, integral_indicator (measurableSet_capS2 x (4 * ε))] at hmono
    exact hmono
  exact hB_upper.trans (by gcongr)

private lemma sphere_cap_shell_lower_smooth {f : Vec3 → Vec3} (hf : ContDiffOn ℝ 1 f W0)
    {x : Vec3} (hx : x ∈ S2) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ε ^ 2 * (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
        ∂sphereMeasure2 ∂sphereMeasure2) ≤
      ∫ p in Metric.ball x (2 * ε), ∫ q in Metric.ball x (2 * ε),
        ‖f (‖q‖⁻¹ • q) - f (‖p‖⁻¹ • p)‖ ^ 2 := by
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hfin : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  set B : Set Vec3 := Metric.ball x (2 * ε)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ := measure_ball_lt_top
  have hB_sub : B ⊆ W0 := fun w hw h0 ↦ by
    have hdist : ‖w - x‖ < 2 * ε := by simpa [B, Metric.mem_ball, dist_eq_norm] using hw
    rw [h0, zero_sub, norm_neg, hx_norm] at hdist
    linarith
  let F : Vec3 → Vec3 := fun w ↦ f (‖w‖⁻¹ • w)
  have hF_cd : ContDiffOn ℝ 1 F W0 := by
    have hnorm_cd : ContDiffOn ℝ 1 (fun w : Vec3 ↦ ‖w‖) W0 := fun w hw ↦
      (contDiffAt_norm (𝕜 := ℝ) hw).contDiffWithinAt
    have hunit_cd : ContDiffOn ℝ 1 (fun w : Vec3 ↦ ‖w‖⁻¹ • w) W0 :=
      (hnorm_cd.inv fun w hw ↦ norm_ne_zero_iff.mpr hw).smul contDiffOn_id
    exact hf.comp hunit_cd fun w hw ↦ by
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      exact sphere_subset_compl_zero (mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']))
  have hF_cont_S2 : Continuous (fun u : S2 ↦ f u.1) :=
    hf.continuousOn.comp_continuous continuous_subtype_val fun u ↦ sphere_subset_compl_zero u.2
  obtain ⟨M_f, hM_f⟩ := isCompact_univ.exists_bound_of_continuousOn hF_cont_S2.continuousOn
  have hF_bd : ∀ w ∈ B, ‖F w‖ ≤ |M_f| := fun w hw ↦ by
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (hB_sub hw)
    have hu : ‖w‖⁻¹ • w ∈ S2 := mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne'])
    exact (hM_f ⟨‖w‖⁻¹ • w, hu⟩ (Set.mem_univ _)).trans (le_abs_self _)
  have hF_cont_B : ContinuousOn F B := hF_cd.continuousOn.mono hB_sub
  let S : Set Vec3 := {w : Vec3 | 1 < ‖w‖ ∧ ‖w‖ < 1 + ε ∧ ‖‖w‖⁻¹ • w - x‖ < ε}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {w : Vec3 | (1 : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have h2 : IsOpen {w : Vec3 | ‖w‖ < 1 + ε} := isOpen_lt continuous_norm continuous_const
    have h3 : IsOpen ({w : Vec3 | (1 : ℝ) < ‖w‖} ∩ {w : Vec3 | ‖‖w‖⁻¹ • w - x‖ < ε}) := by
      refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
      have hgt : 1 < ‖w‖ := hw.1
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hc : ContinuousAt (fun y : Vec3 ↦ ‖‖y‖⁻¹ • y - x‖) w :=
        (((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw0)).smul continuousAt_id).sub
          continuousAt_const).norm
      exact Filter.inter_mem (h1.mem_nhds hw.1) (hc.preimage_mem_nhds (isOpen_Iio.mem_nhds hw.2))
    have hEq : S = ({w : Vec3 | (1 : ℝ) < ‖w‖} ∩ {w : Vec3 | ‖‖w‖⁻¹ • w - x‖ < ε}) ∩
        {w : Vec3 | ‖w‖ < 1 + ε} := by
      ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
    rw [hEq]; exact h3.inter h2
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hS_sub : S ⊆ B := fun w hw ↦ by
    change dist w x < 2 * ε
    rw [dist_eq_norm]
    have hw_pos : 0 < ‖w‖ := by linarith [hw.1]
    have hdiff : ‖w - ‖w‖⁻¹ • w‖ = ‖w‖ - 1 := by
      have : w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by module
      rw [this, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hw.1.le))]
      field_simp [hw_pos.ne']
    have htri : ‖w - x‖ ≤ ‖w - ‖w‖⁻¹ • w‖ + ‖‖w‖⁻¹ • w - x‖ := by
      simpa using norm_add_le (w - ‖w‖⁻¹ • w) (‖w‖⁻¹ • w - x)
    linarith [hw.2.1, hw.2.2]
  have hS_iff : ∀ (u : S2) (r : ℝ), 0 < r →
      (r • u.1 ∈ S ↔ r ∈ Set.Ioo (1 : ℝ) (1 + ε) ∧ u ∈ capS2 x ε) := fun u r hr0 ↦ by
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hnr : ‖r • u.1‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
    have hur : r⁻¹ • (r • u.1) = u.1 := by
      rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    simp only [S, capS2, Set.mem_ofPred_eq, Set.mem_Ioo, hnr, hur, and_assoc]
  set J : ℝ := ∫ r in Set.Ioo (1 : ℝ) (1 + ε), r ^ (3 - 1)
  have hJ_ge : ε ≤ J := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (1 : ℝ) (1 + ε)) :=
      integrableOn_const (by simp)
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (3 - 1)) (Set.Ioo (1 : ℝ) (1 + ε)) :=
      (continuous_pow _).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Set.Ioo_subset_Icc_self
    have hle := setIntegral_mono_on h1 h2 measurableSet_Ioo fun r hr ↦ by
      have : (1 : ℝ) ≤ r := hr.1.le
      have hsq : (1 : ℝ) ≤ r ^ 2 := by nlinarith
      exact hsq
    have hvol : (volume (Set.Ioo (1 : ℝ) (1 + ε))).toReal = ε := by
      rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal hε0.le]
    rw [setIntegral_const, Measure.real, hvol, smul_eq_mul, mul_one] at hle
    exact hle
  have hinner_S : ∀ p ∈ B, (∫ q in S, ‖F q - F p‖ ^ 2) =
      J * ∫ v in capS2 x ε, ‖f v.1 - F p‖ ^ 2 ∂sphereMeasure2 := fun p hp ↦ by
    have hcq : ContinuousOn (fun q : Vec3 ↦ ‖F q - F p‖ ^ 2) S :=
      (((hF_cont_B.mono hS_sub).sub continuousOn_const).norm).pow 2
    have hint_S : Integrable (S.indicator (fun q ↦ ‖F q - F p‖ ^ 2)) (volume : Measure Vec3) :=
      (IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono hS_sub) hB_fin)
        (hcq.aestronglyMeasurable hS_meas) ((2 * |M_f|) ^ 2)
        (ae_restrict_of_forall_mem hS_meas fun q hq ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hF_bd q (hS_sub hq), hF_bd p hp])) 2
        )).integrable_indicator hS_meas
    rw [← integral_indicator hS_meas,
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_S, ← sphereMeasure2_def, hfin]
    have hfin_v : ∀ v : S2,
        (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • S.indicator (fun q ↦ ‖F q - F p‖ ^ 2) (r • v.1)) =
          J * (capS2 x ε).indicator (fun v : S2 ↦ ‖f v.1 - F p‖ ^ 2) v := fun v ↦ by
      by_cases hv : v ∈ capS2 x ε
      · simp only [Set.indicator_of_mem hv]
        have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ (3 - 1) • S.indicator (fun q ↦ ‖F q - F p‖ ^ 2)
            (r • v.1)) ((Set.Ioo (1 : ℝ) (1 + ε)).indicator
            (fun r : ℝ ↦ r ^ (3 - 1) * ‖f v.1 - F p‖ ^ 2)) (Set.Ioi 0) := fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
          have hnr : ‖r • v.1‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hv1, mul_one]
          have hur : ‖r • v.1‖⁻¹ • (r • v.1) = v.1 := by
            rw [hnr, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          by_cases hrm : r ∈ Set.Ioo (1 : ℝ) (1 + ε)
          · have hmem : r • v.1 ∈ S := (hS_iff v r hr0).mpr ⟨hrm, hv⟩
            simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hrm, F, hur, smul_eq_mul]
          · have hnmem : r • v.1 ∉ S := fun h ↦ hrm ((hS_iff v r hr0).mp h).1
            simp [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hrm]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
          setIntegral_indicator measurableSet_Ioo]
        have hsub : Set.Ioo (1 : ℝ) (1 + ε) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ by
          simp only [Set.mem_Ioo, Set.mem_Ioi] at hr ⊢; linarith
        rw [Set.inter_eq_self_of_subset_right hsub, integral_mul_const]
      · simp only [Set.indicator_of_notMem hv, mul_zero]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        have hnmem : r • v.1 ∉ S := fun h ↦ hv ((hS_iff v r (Set.mem_Ioi.mp hr)).mp h).2
        simp [Set.indicator_of_notMem hnmem]
    simp_rw [hfin_v, integral_const_mul, integral_indicator (measurableSet_capS2 x ε)]
  let g_cap : Vec3 → ℝ := fun p ↦ ∫ v in capS2 x ε, ‖f v.1 - F p‖ ^ 2 ∂sphereMeasure2
  have hg_cont : ContinuousOn g_cap S := by
    have h1 : Continuous (fun u : S2 ↦ ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2 ∂sphereMeasure2) :=
      continuous_of_dominated (bound := fun _ : S2 ↦ (2 * |M_f|) ^ 2)
        (fun u ↦ ((hF_cont_S2.sub continuous_const).norm.pow 2).aestronglyMeasurable)
        (fun u ↦ .of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := (hM_f v (Set.mem_univ _)).trans (le_abs_self _)
          have h2 := (hM_f u (Set.mem_univ _)).trans (le_abs_self _)
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
        (integrable_const _) (.of_forall fun v ↦ ((continuous_const.sub hF_cont_S2).norm.pow 2))
    have h1_on : ContinuousOn (fun u : Vec3 ↦ ∫ v in capS2 x ε, ‖f v.1 - f u‖ ^ 2 ∂sphereMeasure2)
        S2 := continuousOn_iff_continuous_domRestrict.mpr h1
    have hunit_raw : ContinuousOn (fun w : Vec3 ↦ ‖w‖⁻¹ • w) S :=
      (continuous_norm.continuousOn.inv₀ fun w hw ↦
        norm_ne_zero_iff.mpr (hB_sub (hS_sub hw))).smul continuousOn_id
    have hunit_mem : ∀ w ∈ S, ‖w‖⁻¹ • w ∈ S2 := fun w hw ↦ by
      have hp : 0 < ‖w‖ := norm_pos_iff.mpr (hB_sub (hS_sub hw))
      exact mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne'])
    exact h1_on.comp hunit_raw hunit_mem
  have hint_qB : ∀ p ∈ B, IntegrableOn (fun q : Vec3 ↦ ‖F q - F p‖ ^ 2) B := fun p hp ↦ by
    have hcq : ContinuousOn (fun q : Vec3 ↦ ‖F q - F p‖ ^ 2) B :=
      ((hF_cont_B.sub continuousOn_const).norm).pow 2
    exact IntegrableOn.of_bound hB_fin (hcq.aestronglyMeasurable hB_meas) ((2 * |M_f|) ^ 2)
      (ae_restrict_of_forall_mem hB_meas fun q hq ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hF_bd q hq, hF_bd p hp])) 2)
  have hB_ge_S : (∫ p in S, ∫ q in S, ‖F q - F p‖ ^ 2) ≤
      ∫ p in B, ∫ q in B, ‖F q - F p‖ ^ 2 := by
    have hint_B_out : IntegrableOn (fun p : Vec3 ↦ ∫ q in B, ‖F q - F p‖ ^ 2) B := by
      let μB : Measure Vec3 := volume.restrict B
      have : IsFiniteMeasure μB := ⟨by simp [μB, hB_fin]⟩
      have hcont_pq : ContinuousOn (fun pq : Vec3 × Vec3 ↦ ‖F pq.2 - F pq.1‖ ^ 2) (B ×ˢ B) :=
        (((hF_cont_B.comp continuousOn_snd fun _ (h : _ ∈ B ×ˢ B) ↦ h.2).sub
          (hF_cont_B.comp continuousOn_fst fun _ (h : _ ∈ B ×ˢ B) ↦ h.1)).norm).pow 2
      have hmeas_pq : AEStronglyMeasurable (fun pq : Vec3 × Vec3 ↦ ‖F pq.2 - F pq.1‖ ^ 2)
          (μB.prod μB) := by
        dsimp only [μB]
        rw [Measure.prod_restrict]
        exact hcont_pq.aestronglyMeasurable (hB_meas.prod hB_meas)
      exact (Integrable.of_bound hmeas_pq ((2 * |M_f|) ^ 2) (by
        dsimp only [μB]
        rw [Measure.prod_restrict]
        exact ae_restrict_of_forall_mem (hB_meas.prod hB_meas) fun pq hpq ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hF_bd pq.2 hpq.2, hF_bd pq.1 hpq.1])) 2
        )).integral_prod_left
    have hint_S_out : IntegrableOn (fun p : Vec3 ↦ ∫ q in S, ‖F q - F p‖ ^ 2) S := by
      refine (hint_B_out.mono_set hS_sub).mono'
        (((continuousOn_const.mul hg_cont).congr fun p hp ↦ hinner_S p (hS_sub hp))
          |>.aestronglyMeasurable hS_meas)
        (ae_restrict_of_forall_mem hS_meas fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (setIntegral_nonneg hS_meas fun _ _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set (hint_qB p (hS_sub hp)) (.of_forall fun _ ↦ sq_nonneg _)
        (.of_forall hS_sub)
    have h1 : (∫ p in S, ∫ q in S, ‖F q - F p‖ ^ 2) ≤ ∫ p in S, ∫ q in B, ‖F q - F p‖ ^ 2 :=
      setIntegral_mono_on hint_S_out (hint_B_out.mono_set hS_sub) hS_meas fun p hp ↦
        setIntegral_mono_set (hint_qB p (hS_sub hp)) (.of_forall fun _ ↦ sq_nonneg _)
          (.of_forall hS_sub)
    exact h1.trans (setIntegral_mono_set hint_B_out
      (.of_forall fun _ ↦ setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _) (.of_forall hS_sub))
  have hS_eq : J ^ 2 * (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
        ∂sphereMeasure2 ∂sphereMeasure2) =
      ∫ p in S, ∫ q in S, ‖F q - F p‖ ^ 2 := by
    have hcongr_p : Set.EqOn (fun p : Vec3 ↦ ∫ q in S, ‖F q - F p‖ ^ 2)
        (fun p : Vec3 ↦ J * g_cap p) S := fun p hp ↦ hinner_S p (hS_sub hp)
    rw [setIntegral_congr_fun hS_meas hcongr_p, integral_const_mul, ← integral_indicator hS_meas]
    have hg_int : Integrable (S.indicator g_cap) (volume : Measure Vec3) :=
      (IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono hS_sub) hB_fin)
        (hg_cont.aestronglyMeasurable hS_meas) (4 * Real.pi * (2 * |M_f|) ^ 2)
        (ae_restrict_of_forall_mem hS_meas fun p hp ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg (measurableSet_capS2 x ε)
            fun _ _ ↦ sq_nonneg _)]
          have hle : (∫ v in capS2 x ε, ‖f v.1 - F p‖ ^ 2 ∂sphereMeasure2) ≤
              ∫ _ in capS2 x ε, (2 * |M_f|) ^ 2 ∂sphereMeasure2 := setIntegral_mono_on
            (((hF_cont_S2.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            (integrableOn_const (μ := sphereMeasure2) (by simp)) (measurableSet_capS2 x ε)
            fun v _ ↦ by
              have h1 := (hM_f v (Set.mem_univ _)).trans (le_abs_self _)
              have h2 := hF_bd p (hS_sub hp)
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((norm_sub_le (f v.1) (F p)).trans (by linarith)) 2
          have hconst : (∫ _ in capS2 x ε, (2 * |M_f|) ^ 2 ∂sphereMeasure2) ≤
              4 * Real.pi * (2 * |M_f|) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right (sphereMeasure2_real_capS2_le x ε) (sq_nonneg _)
          exact hle.trans hconst)).integrable_indicator hS_meas
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hg_int, ← sphereMeasure2_def, hfin]
    have hfin2 : ∀ u : S2,
        (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • S.indicator g_cap (r • u.1)) =
          J * (capS2 x ε).indicator
            (fun u : S2 ↦ ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2 ∂sphereMeasure2) u := fun u ↦ by
      by_cases hu : u ∈ capS2 x ε
      · simp only [Set.indicator_of_mem hu]
        have hcongr : Set.EqOn (fun r : ℝ ↦ r ^ (3 - 1) • S.indicator g_cap (r • u.1))
            ((Set.Ioo (1 : ℝ) (1 + ε)).indicator
              (fun r : ℝ ↦ r ^ (3 - 1) * ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2 ∂sphereMeasure2))
            (Set.Ioi 0) := fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
          have hnr : ‖r • u.1‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
          have hur : ‖r • u.1‖⁻¹ • (r • u.1) = u.1 := by
            rw [hnr, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          by_cases hrm : r ∈ Set.Ioo (1 : ℝ) (1 + ε)
          · have hmem : r • u.1 ∈ S := (hS_iff u r hr0).mpr ⟨hrm, hu⟩
            simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hrm, g_cap, F, hur, smul_eq_mul]
          · have hnmem : r • u.1 ∉ S := fun h ↦ hrm ((hS_iff u r hr0).mp h).1
            simp [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hrm]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
          setIntegral_indicator measurableSet_Ioo]
        have hsub : Set.Ioo (1 : ℝ) (1 + ε) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ by
          simp only [Set.mem_Ioo, Set.mem_Ioi] at hr ⊢; linarith
        rw [Set.inter_eq_self_of_subset_right hsub, integral_mul_const]
      · simp only [Set.indicator_of_notMem hu, mul_zero]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        have hnmem : r • u.1 ∉ S := fun h ↦ hu ((hS_iff u r (Set.mem_Ioi.mp hr)).mp h).2
        simp [Set.indicator_of_notMem hnmem]
    simp_rw [hfin2, integral_const_mul, integral_indicator (measurableSet_capS2 x ε)]
    ring
  have hD_nn : 0 ≤ ∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
      ∂sphereMeasure2 ∂sphereMeasure2 :=
    setIntegral_nonneg (measurableSet_capS2 x ε) fun _ _ ↦
      setIntegral_nonneg (measurableSet_capS2 x ε) fun _ _ ↦ sq_nonneg _
  calc ε ^ 2 * (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
          ∂sphereMeasure2 ∂sphereMeasure2)
      ≤ J ^ 2 * (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
          ∂sphereMeasure2 ∂sphereMeasure2) := by gcongr
    _ = ∫ p in S, ∫ q in S, ‖F q - F p‖ ^ 2 := hS_eq
    _ ≤ ∫ p in B, ∫ q in B, ‖F q - F p‖ ^ 2 := hB_ge_S

private lemma sphere_cap_poincare_smooth {f : Vec3 → Vec3} (hf : ContDiffOn ℝ 1 f W0)
    {x : Vec3} (hx : x ∈ S2) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2 ∂sphereMeasure2 ∂sphereMeasure2) ≤
      (4096 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
        ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2 ∂sphereMeasure2 := by
  have hvolB : (volume (Metric.ball x (2 * ε))).toReal =
      (2 * ε) ^ 3 * (volume (Metric.ball (0 : Vec3) 1)).toReal := by
    have h1 := Measure.addHaar_ball (μ := (volume : Measure Vec3)) x (r := 2 * ε) (by positivity)
    rw [finrank_euclideanSpace_fin] at h1
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hcomb : ε ^ 2 * (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
        ∂sphereMeasure2 ∂sphereMeasure2) ≤
      ε ^ 2 * ((4096 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
        ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2 ∂sphereMeasure2) := by
    calc ε ^ 2 * (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
            ∂sphereMeasure2 ∂sphereMeasure2)
        ≤ ∫ p in Metric.ball x (2 * ε), ∫ q in Metric.ball x (2 * ε),
            ‖f (‖q‖⁻¹ • q) - f (‖p‖⁻¹ • p)‖ ^ 2 :=
          sphere_cap_shell_lower_smooth hf hx hε0 hε8
      _ ≤ (4 * ε) ^ 2 * ((volume (Metric.ball x (2 * ε))).toReal * (8 * ((4 * ε) *
            ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2
              ∂sphereMeasure2))) :=
          sphere_cap_ball_upper_smooth hf hx hε0 hε8
      _ = ε ^ 2 * ((4096 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
            ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2
              ∂sphereMeasure2) := by
          rw [hvolB]; ring
  exact le_of_mul_le_mul_left hcomb (sq_pos_of_pos hε0)

private lemma sphere_cap_grad_moll_bound {d : Vec3 → Vec3} (hd : MemSphereH1 d)
    (x : Vec3) (r δ : ℝ) :
    (∫ w in capS2 x r, ∑ k : Fin 3, ‖sphereVecGrad k (sphereMollMap δ d) w.1‖ ^ 2
        ∂sphereMeasure2) ≤
      2 * (∫ w in capS2 x r, ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2) +
      2 * ∑ k : Fin 3,
        ∫ w : S2, ‖sphereVecGrad k (sphereMollMap δ d) w.1 - weakSphereGrad d k w.1‖ ^ 2
          ∂sphereMeasure2 := by
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd)
  have hd_int : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2 := integrable_of_memLp2_S2 hw.1
  let f : Vec3 → Vec3 := sphereMollMap δ d
  have hf_cd : ContDiffOn ℝ 1 f W0 := contDiffOn_sphereMollMap δ hd_int
  have hgrad_f_cont : ∀ k : Fin 3, Continuous (fun w : S2 ↦ sphereVecGrad k f w.1) := fun k ↦ by
    simp_rw [sphereVecGrad_def]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
    exact continuous_sphereGrad_on_sphere isClosed_singleton.isOpen_compl
      sphere_subset_compl_zero
      ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.contDiffOn.comp hf_cd (mapsTo_univ _ _)) k
  have hgrad_err_int : ∀ k : Fin 3, Integrable
      (fun w : S2 ↦ ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2) sphereMeasure2 :=
    fun k ↦ by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hgrad_f_cont k).continuousOn
      have hflp : MemLp (fun w : S2 ↦ sphereVecGrad k f w.1) 2 sphereMeasure2 :=
        MemLp.of_bound (hgrad_f_cont k).aestronglyMeasurable M
          (.of_forall fun w ↦ hM w (Set.mem_univ _))
      exact integrable_norm_sq_of_memLp2_S2 (hflp.sub (hw.2.1 k))
  have hi_f : IntegrableOn (fun w : S2 ↦ ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2)
      (capS2 x r) sphereMeasure2 := by
    have hc_sum : Continuous (fun w : S2 ↦ ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2) := by
      simp only [Fin.sum_univ_three]
      exact (((hgrad_f_cont 0).norm.pow 2).add ((hgrad_f_cont 1).norm.pow 2)).add
        ((hgrad_f_cont 2).norm.pow 2)
    exact (hc_sum.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hi_w_full : Integrable (fun w : S2 ↦ ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2)
      sphereMeasure2 := by
    simp only [Fin.sum_univ_three]
    exact ((integrable_norm_sq_of_memLp2_S2 (hw.2.1 0)).add
      (integrable_norm_sq_of_memLp2_S2 (hw.2.1 1))).add
      (integrable_norm_sq_of_memLp2_S2 (hw.2.1 2))
  have hi_e_full : Integrable (fun w : S2 ↦ ∑ k : Fin 3,
      ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2) sphereMeasure2 := by
    simp only [Fin.sum_univ_three]
    exact ((hgrad_err_int 0).add (hgrad_err_int 1)).add (hgrad_err_int 2)
  have hi_w : IntegrableOn (fun w : S2 ↦ 2 * ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2)
      (capS2 x r) sphereMeasure2 := hi_w_full.integrableOn.const_mul 2
  have hi_e : IntegrableOn (fun w : S2 ↦ 2 * ∑ k : Fin 3,
      ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2) (capS2 x r) sphereMeasure2 :=
    hi_e_full.integrableOn.const_mul 2
  have hi_we : IntegrableOn (fun w : S2 ↦ 2 * ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2 +
      2 * ∑ k : Fin 3, ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2)
      (capS2 x r) sphereMeasure2 := hi_w.add hi_e
  have hle := setIntegral_mono_on hi_f hi_we (measurableSet_capS2 x r) fun w _ ↦ by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have htri : ‖sphereVecGrad k f w.1‖ ≤
        ‖weakSphereGrad d k w.1‖ + ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ := by
      have := norm_add_le (weakSphereGrad d k w.1)
        (sphereVecGrad k f w.1 - weakSphereGrad d k w.1)
      simpa using this
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖weakSphereGrad d k w.1‖ -
      ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖)]
  rw [integral_add hi_w hi_e, integral_const_mul, integral_const_mul] at hle
  have he_le : (∫ w in capS2 x r,
        ∑ k : Fin 3, ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2) ≤
      ∑ k : Fin 3, ∫ w : S2, ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2
        ∂sphereMeasure2 := by
    have hsum_eq : (∫ w : S2, ∑ k : Fin 3,
          ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2) =
        ∑ k : Fin 3, ∫ w : S2,
          ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2 := by
      simp only [Fin.sum_univ_three]
      have h01 : Integrable (fun w : S2 ↦
          ‖sphereVecGrad 0 f w.1 - weakSphereGrad d 0 w.1‖ ^ 2 +
          ‖sphereVecGrad 1 f w.1 - weakSphereGrad d 1 w.1‖ ^ 2) sphereMeasure2 :=
        (hgrad_err_int 0).add (hgrad_err_int 1)
      rw [integral_add h01 (hgrad_err_int 2),
        integral_add (hgrad_err_int 0) (hgrad_err_int 1)]
    rw [← hsum_eq]
    exact setIntegral_le_integral (s := capS2 x r) hi_e_full
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma sphere_cap_poincare_H1_step {d : Vec3 → Vec3} (hd : MemSphereH1 d)
    {x : Vec3} (hx : x ∈ S2) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) (δ : ℝ) :
    (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖d v.1 - d u.1‖ ^ 2
        ∂sphereMeasure2 ∂sphereMeasure2) ≤
      6 * (4096 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
        (∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2) +
      6 * (4096 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 * ∑ k : Fin 3,
        ∫ w : S2, ‖sphereVecGrad k (sphereMollMap δ d) w.1 - weakSphereGrad d k w.1‖ ^ 2
          ∂sphereMeasure2 +
      24 * Real.pi * ∫ w : S2, ‖sphereMollMap δ d w.1 - d w.1‖ ^ 2 ∂sphereMeasure2 := by
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd)
  have hd_int : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2 := integrable_of_memLp2_S2 hw.1
  set C0 : ℝ := 4096 * (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hC0_nn : 0 ≤ C0 := by positivity
  let E_cap : ℝ := ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2
    ∂sphereMeasure2
  let f : Vec3 → Vec3 := sphereMollMap δ d
  have hf_cd : ContDiffOn ℝ 1 f W0 := contDiffOn_sphereMollMap δ hd_int
  have hf_c : Continuous (fun y : S2 ↦ f y.1) :=
    hf_cd.continuousOn.comp_continuous continuous_subtype_val fun y ↦ sphere_subset_compl_zero y.2
  have hpoin := sphere_cap_poincare_smooth hf_cd hx hε0 hε8
  have hcap_vol : sphereMeasure2.real (capS2 x ε) ≤ 4 * Real.pi := sphereMeasure2_real_capS2_le x ε
  have hint_diff : Integrable (fun y : S2 ↦ ‖f y.1 - d y.1‖ ^ 2) sphereMeasure2 := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf_c.continuousOn
    have hflp : MemLp (fun y : S2 ↦ f y.1) 2 sphereMeasure2 :=
      MemLp.of_bound hf_c.aestronglyMeasurable M (.of_forall fun y ↦ hM y (Set.mem_univ _))
    exact integrable_norm_sq_of_memLp2_S2 (hflp.sub hw.1)
  have hint_f_sq : ∀ u : S2, IntegrableOn (fun v : S2 ↦ ‖f v.1 - f u.1‖ ^ 2) (capS2 x ε)
      sphereMeasure2 := fun u ↦
    (((hf_c.sub continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hint_d_sq : ∀ u : S2, IntegrableOn (fun v : S2 ↦ ‖d v.1 - d u.1‖ ^ 2) (capS2 x ε)
      sphereMeasure2 := fun u ↦
    (integrable_norm_sq_of_memLp2_S2 (hw.1.sub (memLp_const (d u.1)))).integrableOn
  have hinner : ∀ u : S2, (∫ v in capS2 x ε, ‖d v.1 - d u.1‖ ^ 2 ∂sphereMeasure2) ≤
      3 * (∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2 ∂sphereMeasure2) +
      3 * (∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2) +
      3 * (4 * Real.pi) * ‖f u.1 - d u.1‖ ^ 2 := fun u ↦ by
    have hi1 : IntegrableOn (fun v : S2 ↦ 3 * ‖f v.1 - f u.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
      (hint_f_sq u).const_mul 3
    have hi2 : IntegrableOn (fun v : S2 ↦ 3 * ‖f v.1 - d v.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
      hint_diff.integrableOn.const_mul 3
    have hi3 : IntegrableOn (fun _ : S2 ↦ 3 * ‖f u.1 - d u.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
      integrableOn_const (by simp)
    have hi12 : IntegrableOn (fun v : S2 ↦ 3 * ‖f v.1 - f u.1‖ ^ 2 + 3 * ‖f v.1 - d v.1‖ ^ 2)
        (capS2 x ε) sphereMeasure2 := hi1.add hi2
    have hi123 : IntegrableOn (fun v : S2 ↦ (3 * ‖f v.1 - f u.1‖ ^ 2 + 3 * ‖f v.1 - d v.1‖ ^ 2) +
        3 * ‖f u.1 - d u.1‖ ^ 2) (capS2 x ε) sphereMeasure2 := hi12.add hi3
    have hle := setIntegral_mono_on (hint_d_sq u) hi123 (measurableSet_capS2 x ε) fun v _ ↦ by
      have htri : ‖d v.1 - d u.1‖ ≤ ‖f v.1 - f u.1‖ + ‖f v.1 - d v.1‖ + ‖f u.1 - d u.1‖ := by
        have hsp : d v.1 - d u.1 = (f v.1 - f u.1) - (f v.1 - d v.1) + (f u.1 - d u.1) := by abel
        rw [hsp]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖f v.1 - f u.1‖ - ‖f v.1 - d v.1‖),
        sq_nonneg (‖f v.1 - f u.1‖ - ‖f u.1 - d u.1‖),
        sq_nonneg (‖f v.1 - d v.1‖ - ‖f u.1 - d u.1‖)]
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul] at hle
    have h2 : (∫ v in capS2 x ε, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2) ≤
        ∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2 :=
      setIntegral_le_integral (s := capS2 x ε) hint_diff (.of_forall fun _ ↦ sq_nonneg _)
    have h3 : sphereMeasure2.real (capS2 x ε) * (3 * ‖f u.1 - d u.1‖ ^ 2) ≤
        3 * (4 * Real.pi) * ‖f u.1 - d u.1‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hcap_vol (by positivity : 0 ≤ 3 * ‖f u.1 - d u.1‖ ^ 2)
      linarith
    linarith
  have hint_out_d : IntegrableOn (fun u : S2 ↦ ∫ v in capS2 x ε, ‖d v.1 - d u.1‖ ^ 2
      ∂sphereMeasure2) (capS2 x ε) sphereMeasure2 := by
    have h1 : IntegrableOn (fun u : S2 ↦ 2 * (∫ v : S2, ‖d v.1‖ ^ 2 ∂sphereMeasure2) +
        2 * (4 * Real.pi) * ‖d u.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
      (integrableOn_const (by simp)).add
        ((integrable_norm_sq_of_memLp2_S2 hw.1).integrableOn.const_mul _)
    refine h1.mono' ?_ (ae_restrict_of_forall_mem (measurableSet_capS2 x ε) fun u _ ↦ ?_)
    · have hmeas_uv : AEStronglyMeasurable (fun uv : S2 × S2 ↦ ‖d uv.2.1 - d uv.1.1‖ ^ 2)
          ((sphereMeasure2.restrict (capS2 x ε)).prod (sphereMeasure2.restrict (capS2 x ε))) :=
        ((hw.1.aestronglyMeasurable.comp_snd.sub
          hw.1.aestronglyMeasurable.comp_fst).norm.pow 2).mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      exact hmeas_uv.integral_prod_right'
    · rw [Real.norm_of_nonneg (setIntegral_nonneg (measurableSet_capS2 x ε) fun _ _ ↦ sq_nonneg _)]
      have ha : IntegrableOn (fun v : S2 ↦ 2 * ‖d v.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
        (integrable_norm_sq_of_memLp2_S2 hw.1).integrableOn.const_mul 2
      have hb : IntegrableOn (fun _ : S2 ↦ 2 * ‖d u.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
        integrableOn_const (by simp)
      have hab : IntegrableOn (fun v : S2 ↦ 2 * ‖d v.1‖ ^ 2 + 2 * ‖d u.1‖ ^ 2)
          (capS2 x ε) sphereMeasure2 := ha.add hb
      have hle := setIntegral_mono_on (hint_d_sq u) hab (measurableSet_capS2 x ε) fun v _ ↦ by
        have htri : ‖d v.1 - d u.1‖ ≤ ‖d v.1‖ + ‖d u.1‖ := norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖d v.1‖ - ‖d u.1‖)]
      rw [integral_add ha hb, integral_const_mul, setIntegral_const, smul_eq_mul] at hle
      have h2 := setIntegral_le_integral (s := capS2 x ε) (integrable_norm_sq_of_memLp2_S2 hw.1)
        (.of_forall fun _ ↦ sq_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right hcap_vol (by positivity : 0 ≤ 2 * ‖d u.1‖ ^ 2)
      linarith
  have hint_out_f : IntegrableOn (fun u : S2 ↦ ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
      ∂sphereMeasure2) (capS2 x ε) sphereMeasure2 := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf_c.continuousOn
    have hc : Continuous (fun u : S2 ↦ ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2 ∂sphereMeasure2) :=
      continuous_of_dominated (bound := fun _ : S2 ↦ (2 * |M|) ^ 2)
        (fun u ↦ ((hf_c.sub continuous_const).norm.pow 2).aestronglyMeasurable)
        (fun u ↦ .of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := (hM v (Set.mem_univ _)).trans (le_abs_self _)
          have h2 := (hM u (Set.mem_univ _)).trans (le_abs_self _)
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
        (integrable_const _) (.of_forall fun v ↦ ((continuous_const.sub hf_c).norm.pow 2))
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have ho1 : IntegrableOn (fun u : S2 ↦ 3 * ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
      ∂sphereMeasure2) (capS2 x ε) sphereMeasure2 := hint_out_f.const_mul 3
  have ho2 : IntegrableOn (fun _ : S2 ↦ 3 * ∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2)
      (capS2 x ε) sphereMeasure2 := integrableOn_const (by simp)
  have ho3 : IntegrableOn (fun u : S2 ↦ 3 * (4 * Real.pi) * ‖f u.1 - d u.1‖ ^ 2)
      (capS2 x ε) sphereMeasure2 := hint_diff.integrableOn.const_mul _
  have ho12 : IntegrableOn (fun u : S2 ↦ (3 * ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
      ∂sphereMeasure2) + 3 * ∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2)
      (capS2 x ε) sphereMeasure2 := ho1.add ho2
  have ho123 : IntegrableOn (fun u : S2 ↦ ((3 * ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
      ∂sphereMeasure2) + 3 * ∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2) +
      3 * (4 * Real.pi) * ‖f u.1 - d u.1‖ ^ 2) (capS2 x ε) sphereMeasure2 := ho12.add ho3
  have houter := setIntegral_mono_on hint_out_d ho123 (measurableSet_capS2 x ε) fun u _ ↦ hinner u
  rw [integral_add ho12 ho3, integral_add ho1 ho2, integral_const_mul,
    setIntegral_const, smul_eq_mul, integral_const_mul] at houter
  have hdiff_le := setIntegral_le_integral (s := capS2 x ε) hint_diff
    (.of_forall fun _ ↦ sq_nonneg _)
  have hcap_mul : sphereMeasure2.real (capS2 x ε) *
      (3 * ∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2) ≤
      12 * Real.pi * ∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2 := by
    have hnn : 0 ≤ 3 * ∫ v : S2, ‖f v.1 - d v.1‖ ^ 2 ∂sphereMeasure2 :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hle := mul_le_mul_of_nonneg_right hcap_vol hnn
    linarith [hle]
  have hgrad_bound := sphere_cap_grad_moll_bound hd x (4 * ε) δ
  have hpoin2 : 3 * (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖f v.1 - f u.1‖ ^ 2
        ∂sphereMeasure2 ∂sphereMeasure2) ≤
      6 * C0 * ε ^ 4 * E_cap + 6 * C0 * ε ^ 4 * ∑ k : Fin 3,
        ∫ w : S2, ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2 := by
    have h1 : 3 * (C0 * ε ^ 4 * ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖sphereVecGrad k f w.1‖ ^ 2
          ∂sphereMeasure2) ≤
        3 * (C0 * ε ^ 4 * (2 * E_cap + 2 * ∑ k : Fin 3,
          ∫ w : S2, ‖sphereVecGrad k f w.1 - weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_bound (by positivity))
        (by norm_num)
    have hpoin_mul := mul_le_mul_of_nonneg_left hpoin (by norm_num : (0 : ℝ) ≤ 3)
    linarith [hpoin_mul, h1]
  have hpi_pos : 0 ≤ 3 * (4 * Real.pi) := by positivity
  have hdiff_mul := mul_le_mul_of_nonneg_left hdiff_le hpi_pos
  linarith [houter, hcap_mul, hpoin2, hdiff_mul]

/-- **Spherical cap Poincaré–Wirtinger oscillation estimate** for $H^1(\mathbb{S}^2)$ maps:
for every $d \in H^1(\mathbb{S}^2; \mathbb{R}^3)$, $x \in \mathbb{S}^2$, and
$\varepsilon \in (0, 1/8)$,
the double-cap oscillation $\iint_{B_\varepsilon(x)^2} \|d(v) - d(u)\|^2$ is controlled by
$C\,\varepsilon^4 \int_{B_{4\varepsilon}(x)} |\nabla_{\mathbb{S}^2}^{\mathrm{wk}} d|^2$. -/
theorem sphere_cap_poincare_H1 {d : Vec3 → Vec3} (hd : MemSphereH1 d)
    {x : Vec3} (hx : x ∈ Metric.sphere (0 : Vec3) 1) {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    (∫ u in {u : Metric.sphere (0 : Vec3) 1 | ‖u.1 - x‖ < ε},
        ∫ v in {v : Metric.sphere (0 : Vec3) 1 | ‖v.1 - x‖ < ε},
          ‖d v.1 - d u.1‖ ^ 2 ∂sphereMeasure2 ∂sphereMeasure2) ≤
      (24576 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
        ∫ w in {w : Metric.sphere (0 : Vec3) 1 | ‖w.1 - x‖ < 4 * ε},
          ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2 := by
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd)
  set C0 : ℝ := 4096 * (volume (Metric.ball (0 : Vec3) 1)).toReal
  let E_cap : ℝ := ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2
    ∂sphereMeasure2
  let rhs : ℝ → ℝ := fun δ ↦
    6 * C0 * ε ^ 4 * E_cap +
    6 * C0 * ε ^ 4 * ∑ k : Fin 3,
      ∫ w : S2, ‖sphereVecGrad k (sphereMollMap δ d) w.1 - weakSphereGrad d k w.1‖ ^ 2
        ∂sphereMeasure2 +
    24 * Real.pi * ∫ w : S2, ‖sphereMollMap δ d w.1 - d w.1‖ ^ 2 ∂sphereMeasure2
  have htend : Tendsto rhs (𝓝[>] 0) (𝓝 (6 * C0 * ε ^ 4 * E_cap)) := by
    have hgrad_t : Tendsto (fun δ ↦ ∑ k : Fin 3,
        ∫ w : S2, ‖sphereVecGrad k (sphereMollMap δ d) w.1 - weakSphereGrad d k w.1‖ ^ 2
          ∂sphereMeasure2) (𝓝[>] 0) (𝓝 0) := by
      simp_rw [Fin.sum_univ_three]
      simpa using ((sphereVecGrad_sphereMollMap_tendsto_L2 hd 0).add
        (sphereVecGrad_sphereMollMap_tendsto_L2 hd 1)).add
        (sphereVecGrad_sphereMollMap_tendsto_L2 hd 2)
    have hval_t := sphereMollMap_tendsto_L2 hw.1
    have hcomb := (tendsto_const_nhds (x := 6 * C0 * ε ^ 4 * E_cap)).add
      (hgrad_t.const_mul (6 * C0 * ε ^ 4)) |>.add (hval_t.const_mul (24 * Real.pi))
    simpa [rhs] using hcomb
  have hle_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖d v.1 - d u.1‖ ^ 2
        ∂sphereMeasure2 ∂sphereMeasure2) ≤ rhs δ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ _ ↦
      sphere_cap_poincare_H1_step hd hx hε0 hε8 δ
  have hlim := ge_of_tendsto htend hle_ev
  have heq : 6 * C0 * ε ^ 4 * E_cap =
      (24576 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
        ∫ w in {w : Metric.sphere (0 : Vec3) 1 | ‖w.1 - x‖ < 4 * ε},
          ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2 := by
    dsimp only [C0, E_cap, capS2]; ring
  rwa [heq] at hlim

private lemma one_sub_norm_sq_sphereMollMap_eq {d : Vec3 → Vec3} (hd : MemSphereMapH1 d)
    {ε : ℝ} (hε : 0 < ε) {x : Vec3} (hx : x ∈ S2) :
    1 - ‖sphereMollMap ε d x‖ ^ 2 =
      (2 * sphereMollMass ε ^ 2)⁻¹ *
        ∫ y : S2, ∫ z : S2,
          sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 * ‖d y.1 - d z.1‖ ^ 2
            ∂sphereMeasure2 ∂sphereMeasure2 := by
  have hd' := (memSphereMapH1_def ..).mp hd
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd'.1)
  have hd_int : Integrable (fun y : S2 ↦ d y.1) sphereMeasure2 := integrable_of_memLp2_S2 hw.1
  have hm_pos : 0 < sphereMollMass ε := sphereMollMass_pos hε
  let K : S2 → ℝ := fun y ↦ sphereMollKernel ε x y.1
  have hK_c : Continuous K := (sphereMollKernel_continuous_right ε x).comp continuous_subtype_val
  have hK_int : Integrable K sphereMeasure2 :=
    hK_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK_mass : (∫ y : S2, K y ∂sphereMeasure2) = sphereMollMass ε :=
    integral_sphereMollKernel_eq_mass ε hx
  let v : Vec3 := ∫ y : S2, K y • d y.1 ∂sphereMeasure2
  have hKd_int : Integrable (fun y : S2 ↦ K y • d y.1) sphereMeasure2 :=
    hd_int.norm.mono' (hK_c.aestronglyMeasurable.smul hd_int.aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (sphereMollKernel_nonneg ε x y.1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sphereMollKernel_le_one ε x y.1))
  have hm_eq : sphereMollMap ε d x = (sphereMollMass ε)⁻¹ • v :=
    sphereMollMap_apply_of_mem_sphere ε d hx
  have hinner_eq : ∀ y : S2, ‖d y.1‖ = 1 →
      (∫ z : S2, K y * K z * ‖d y.1 - d z.1‖ ^ 2 ∂sphereMeasure2) =
        2 * sphereMollMass ε * K y - 2 * ⟪K y • d y.1, v⟫ := fun y hy ↦ by
    have hae : (fun z : S2 ↦ K y * K z * ‖d y.1 - d z.1‖ ^ 2) =ᵐ[sphereMeasure2]
        fun z : S2 ↦ (2 * K y) * K z - 2 * ⟪K y • d y.1, K z • d z.1⟫ := by
      filter_upwards [hd'.2.1] with z hz
      rw [norm_sub_sq_real, hy, hz, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [integral_congr_ae hae]
    have hi1 : Integrable (fun z : S2 ↦ (2 * K y) * K z) sphereMeasure2 := hK_int.const_mul _
    have hi2 : Integrable (fun z : S2 ↦ 2 * ⟪K y • d y.1, K z • d z.1⟫) sphereMeasure2 :=
      ((innerSL ℝ (K y • d y.1)).integrable_comp hKd_int).const_mul 2
    rw [integral_sub hi1 hi2, integral_const_mul, hK_mass, integral_const_mul]
    have hclm := (innerSL ℝ (K y • d y.1)).integral_comp_comm hKd_int
    change (2 * K y) * sphereMollMass ε - 2 * (∫ z : S2, innerSL ℝ (K y • d y.1) (K z • d z.1)
      ∂sphereMeasure2) = _
    rw [hclm, innerSL_apply_apply]
    ring
  have houter_ae : (fun y : S2 ↦ ∫ z : S2, K y * K z * ‖d y.1 - d z.1‖ ^ 2 ∂sphereMeasure2)
      =ᵐ[sphereMeasure2] fun y : S2 ↦ 2 * sphereMollMass ε * K y - 2 * ⟪K y • d y.1, v⟫ := by
    filter_upwards [hd'.2.1] with y hy
    exact hinner_eq y hy
  have htot :
      (∫ y : S2, ∫ z : S2, K y * K z * ‖d y.1 - d z.1‖ ^ 2 ∂sphereMeasure2 ∂sphereMeasure2) =
      2 * sphereMollMass ε ^ 2 - 2 * ‖v‖ ^ 2 := by
    rw [integral_congr_ae houter_ae]
    have hi1 : Integrable (fun y : S2 ↦ 2 * sphereMollMass ε * K y) sphereMeasure2 :=
      hK_int.const_mul _
    have hi2 : Integrable (fun y : S2 ↦ 2 * ⟪K y • d y.1, v⟫) sphereMeasure2 := by
      have hcomm : (fun y : S2 ↦ 2 * ⟪K y • d y.1, v⟫) =
          fun y : S2 ↦ 2 * innerSL ℝ v (K y • d y.1) :=
        funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]
      rw [hcomm]
      exact ((innerSL ℝ v).integrable_comp hKd_int).const_mul 2
    rw [integral_sub hi1 hi2, integral_const_mul, hK_mass, integral_const_mul]
    have hcomm : (∫ y : S2, ⟪K y • d y.1, v⟫ ∂sphereMeasure2) = ‖v‖ ^ 2 := by
      have h1 : (fun y : S2 ↦ ⟪K y • d y.1, v⟫) = fun y : S2 ↦ innerSL ℝ v (K y • d y.1) :=
        funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm]
      rw [h1, (innerSL ℝ v).integral_comp_comm hKd_int, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
    rw [hcomm]; ring
  change 1 - ‖sphereMollMap ε d x‖ ^ 2 =
    (2 * sphereMollMass ε ^ 2)⁻¹ *
      ∫ y : S2, ∫ z : S2, K y * K z * ‖d y.1 - d z.1‖ ^ 2 ∂sphereMeasure2 ∂sphereMeasure2
  rw [htot, hm_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow, inv_pow]
  field_simp [hm_pos.ne']

/-- For every $d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$ and $\varepsilon > 0$, the spherical
mollification satisfies $\|M_\varepsilon d(x)\| \le 1$ pointwise on $\mathbb{S}^2$. -/
theorem norm_sphereMollMap_le_one {d : Vec3 → Vec3} (hd : MemSphereMapH1 d)
    {ε : ℝ} (hε : 0 < ε) {x : Vec3} (hx : x ∈ Metric.sphere (0 : Vec3) 1) :
    ‖sphereMollMap ε d x‖ ≤ 1 := by
  have hd' := (memSphereMapH1_def ..).mp hd
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd'.1)
  have hm_pos : 0 < sphereMollMass ε := sphereMollMass_pos hε
  have hsq : ‖sphereMollMap ε d x‖ ^ 2 ≤ 1 := by
    refine (norm_sq_sphereMollMap_le hε hw.1 hx).trans_eq ?_
    have hae : (fun y : S2 ↦ sphereMollKernel ε x y.1 * ‖d y.1‖ ^ 2) =ᵐ[sphereMeasure2]
        fun y : S2 ↦ sphereMollKernel ε x y.1 := by
      filter_upwards [hd'.2.1] with y hy; simp [hy]
    rw [integral_congr_ae hae, integral_sphereMollKernel_eq_mass ε hx, inv_mul_cancel₀ hm_pos.ne']
  nlinarith [norm_nonneg (sphereMollMap ε d x)]

/-- **VMO uniform normalization of spherical mollifications**: for every
$d \in H^1(\mathbb{S}^2; \mathbb{S}^2)$ and every $\eta > 0$, there exists $\varepsilon_0 > 0$
such that $1 - \eta \le \|M_\varepsilon d(x)\| \le 1$ uniformly for all
$\varepsilon \in (0, \varepsilon_0)$ and all $x \in \mathbb{S}^2$. -/
theorem eventually_uniform_norm_sphereMollMap_close {d : Vec3 → Vec3} (hd : MemSphereMapH1 d)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ x ∈ Metric.sphere (0 : Vec3) 1,
      1 - η ≤ ‖sphereMollMap ε d x‖ ∧ ‖sphereMollMap ε d x‖ ≤ 1 := by
  have hd' := (memSphereMapH1_def ..).mp hd
  have hw := (isWeakSphereGrad_def ..).mp (isWeakSphereGrad_weakSphereGrad hd'.1)
  obtain ⟨c, hc_pos, hc_ge⟩ := sphereMollMass_ge
  set C_vmo : ℝ := (2 * c ^ 2)⁻¹ * (24576 * (volume (Metric.ball (0 : Vec3) 1)).toReal) + 1
  have hC_pos : 0 < C_vmo := by positivity
  have hf_int : Integrable (fun w : S2 ↦ ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2)
      sphereMeasure2 := by
    simp only [Fin.sum_univ_three]
    exact ((integrable_norm_sq_of_memLp2_S2 (hw.2.1 0)).add
      (integrable_norm_sq_of_memLp2_S2 (hw.2.1 1))).add
      (integrable_norm_sq_of_memLp2_S2 (hw.2.1 2))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_uniform_small_ball_setIntegral_lt hf_int
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (div_pos hη hC_pos)
  refine ⟨min (1 / 8) (r₀ / 4), lt_min (by norm_num) (by positivity), fun ε hε x hx ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε8 : ε < 1 / 8 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have h4ε : 4 * ε < r₀ := by
    have := lt_of_lt_of_le hε.2 (min_le_right _ _)
    linarith
  have hle1 : ‖sphereMollMap ε d x‖ ≤ 1 := norm_sphereMollMap_le_one hd hε0 hx
  refine ⟨?_, hle1⟩
  have hm_ge : c * ε ^ 2 ≤ sphereMollMass ε := hc_ge ε ⟨hε0, by linarith⟩
  have hker_bound :
      (∫ y : S2, ∫ z : S2,
          sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 * ‖d y.1 - d z.1‖ ^ 2
            ∂sphereMeasure2 ∂sphereMeasure2) ≤
        ∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖d v.1 - d u.1‖ ^ 2
          ∂sphereMeasure2 ∂sphereMeasure2 := by
    have hint_z : ∀ y : S2, Integrable (fun z : S2 ↦ ‖d y.1 - d z.1‖ ^ 2) sphereMeasure2 :=
      fun y ↦ integrable_norm_sq_of_memLp2_S2 ((memLp_const (d y.1)).sub hw.1)
    have hinner_le : ∀ y : S2,
        (∫ z : S2, sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 * ‖d y.1 - d z.1‖ ^ 2
            ∂sphereMeasure2) ≤
          (capS2 x ε).indicator
            (fun y : S2 ↦ ∫ z in capS2 x ε, ‖d y.1 - d z.1‖ ^ 2 ∂sphereMeasure2) y := fun y ↦ by
      by_cases hy : y ∈ capS2 x ε
      · simp only [Set.indicator_of_mem hy]
        rw [← integral_indicator (measurableSet_capS2 x ε)]
        have hi_l : Integrable (fun z : S2 ↦
            sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 * ‖d y.1 - d z.1‖ ^ 2)
            sphereMeasure2 := by
          refine (hint_z y).mono' ?_ (.of_forall fun z ↦ ?_)
          · exact (((continuous_const.mul ((sphereMollKernel_continuous_right ε x).comp
              continuous_subtype_val)).aestronglyMeasurable).mul (hint_z y).aestronglyMeasurable)
          · have hnn : 0 ≤ sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 :=
              mul_nonneg (sphereMollKernel_nonneg _ _ _) (sphereMollKernel_nonneg _ _ _)
            rw [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
            have hle_k : sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 ≤ 1 := by
              nlinarith [sphereMollKernel_nonneg ε x y.1, sphereMollKernel_nonneg ε x z.1,
                sphereMollKernel_le_one ε x y.1, sphereMollKernel_le_one ε x z.1]
            exact mul_le_of_le_one_left (sq_nonneg _) hle_k
        refine integral_mono hi_l ((hint_z y).indicator (measurableSet_capS2 x ε)) fun z ↦ ?_
        by_cases hz : z ∈ capS2 x ε
        · simp only [Set.indicator_of_mem hz]
          have hle_k : sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 ≤ 1 := by
            nlinarith [sphereMollKernel_nonneg ε x y.1, sphereMollKernel_nonneg ε x z.1,
              sphereMollKernel_le_one ε x y.1, sphereMollKernel_le_one ε x z.1]
          exact mul_le_of_le_one_left (sq_nonneg _) hle_k
        · have hge : ε ≤ ‖x - z.1‖ := by
            rw [norm_sub_rev]; exact not_lt.mp hz
          rw [Set.indicator_of_notMem hz, sphereMollKernel_eq_zero_of_ge hε0 hx z.2 hge,
            mul_zero, zero_mul]
      · have hge : ε ≤ ‖x - y.1‖ := by rw [norm_sub_rev]; exact not_lt.mp hy
        simp [Set.indicator_of_notMem hy, sphereMollKernel_eq_zero_of_ge hε0 hx y.2 hge]
    have hi_out_r : Integrable (fun y : S2 ↦ (capS2 x ε).indicator
        (fun y : S2 ↦ ∫ z in capS2 x ε, ‖d y.1 - d z.1‖ ^ 2 ∂sphereMeasure2) y) sphereMeasure2 := by
      refine Integrable.indicator ?_ (measurableSet_capS2 x ε)
      have h1 : Integrable (fun y : S2 ↦ 2 * (4 * Real.pi) * ‖d y.1‖ ^ 2 +
          2 * ∫ z : S2, ‖d z.1‖ ^ 2 ∂sphereMeasure2) sphereMeasure2 :=
        ((integrable_norm_sq_of_memLp2_S2 hw.1).const_mul _).add (integrable_const _)
      refine h1.mono' ?_ (.of_forall fun y ↦ ?_)
      · have hmeas_yz : AEStronglyMeasurable (fun yz : S2 × S2 ↦ ‖d yz.1.1 - d yz.2.1‖ ^ 2)
            (sphereMeasure2.prod (sphereMeasure2.restrict (capS2 x ε))) :=
          ((hw.1.aestronglyMeasurable.comp_fst.sub
            hw.1.aestronglyMeasurable.comp_snd).norm.pow 2).mono_measure
            (Measure.prod_mono le_rfl Measure.restrict_le_self)
        exact hmeas_yz.integral_prod_right'
      · rw [Real.norm_of_nonneg (setIntegral_nonneg (measurableSet_capS2 x ε)
          fun _ _ ↦ sq_nonneg _)]
        have hcap_vol : sphereMeasure2.real (capS2 x ε) ≤ 4 * Real.pi :=
          sphereMeasure2_real_capS2_le x ε
        have ha : IntegrableOn (fun _ : S2 ↦ 2 * ‖d y.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
          integrableOn_const (by simp)
        have hb : IntegrableOn (fun z : S2 ↦ 2 * ‖d z.1‖ ^ 2) (capS2 x ε) sphereMeasure2 :=
          (integrable_norm_sq_of_memLp2_S2 hw.1).integrableOn.const_mul 2
        have hab : IntegrableOn (fun z : S2 ↦ 2 * ‖d y.1‖ ^ 2 + 2 * ‖d z.1‖ ^ 2)
            (capS2 x ε) sphereMeasure2 := ha.add hb
        have hle := setIntegral_mono_on (hint_z y).integrableOn hab (measurableSet_capS2 x ε)
          fun z _ ↦ by
            have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (d y.1) (d z.1)) 2
            nlinarith [sq_nonneg (‖d y.1‖ - ‖d z.1‖)]
        rw [integral_add ha hb, setIntegral_const, smul_eq_mul, integral_const_mul] at hle
        have h2 := setIntegral_le_integral (s := capS2 x ε) (integrable_norm_sq_of_memLp2_S2 hw.1)
          (.of_forall fun _ ↦ sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_right hcap_vol (by positivity : 0 ≤ 2 * ‖d y.1‖ ^ 2)
        linarith
    have hi_out_l : Integrable (fun y : S2 ↦ ∫ z : S2,
        sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 * ‖d y.1 - d z.1‖ ^ 2 ∂sphereMeasure2)
        sphereMeasure2 := by
      refine hi_out_r.mono' ?_ (.of_forall fun y ↦ ?_)
      · have hK_c : Continuous (fun y : S2 ↦ sphereMollKernel ε x y.1) :=
          (sphereMollKernel_continuous_right ε x).comp continuous_subtype_val
        have hmeas_yz : AEStronglyMeasurable (fun yz : S2 × S2 ↦
            sphereMollKernel ε x yz.1.1 * sphereMollKernel ε x yz.2.1 * ‖d yz.1.1 - d yz.2.1‖ ^ 2)
            (sphereMeasure2.prod sphereMeasure2) :=
          ((hK_c.comp continuous_fst).mul (hK_c.comp continuous_snd)).aestronglyMeasurable.mul
            ((hw.1.aestronglyMeasurable.comp_fst.sub hw.1.aestronglyMeasurable.comp_snd).norm.pow 2)
        exact hmeas_yz.integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun z ↦ mul_nonneg
          (mul_nonneg (sphereMollKernel_nonneg _ _ _) (sphereMollKernel_nonneg _ _ _))
          (sq_nonneg _))]
        exact hinner_le y
    have hle := integral_mono hi_out_l hi_out_r hinner_le
    rw [integral_indicator (measurableSet_capS2 x ε)] at hle
    have hsym : (∫ y in capS2 x ε, ∫ z in capS2 x ε, ‖d y.1 - d z.1‖ ^ 2
          ∂sphereMeasure2 ∂sphereMeasure2) =
        ∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖d v.1 - d u.1‖ ^ 2
          ∂sphereMeasure2 ∂sphereMeasure2 := by
      refine setIntegral_congr_fun (measurableSet_capS2 x ε) fun y _ ↦ ?_
      refine setIntegral_congr_fun (measurableSet_capS2 x ε) fun z _ ↦ ?_
      rw [norm_sub_rev]
    rwa [hsym] at hle
  have hpoin :
      (∫ u in capS2 x ε, ∫ v in capS2 x ε, ‖d v.1 - d u.1‖ ^ 2 ∂sphereMeasure2 ∂sphereMeasure2) ≤
        (24576 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
          ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2 ∂sphereMeasure2 :=
    sphere_cap_poincare_H1 hd'.1 hx hε0 hε8
  have hsub_cap : capS2 x (4 * ε) ⊆ {w : S2 | ‖w.1 - x‖ < r₀} := fun w hw ↦
    lt_trans hw h4ε
  have hcap_lt : (∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2
        ∂sphereMeasure2) < η / C_vmo :=
    (setIntegral_mono_set hf_int.integrableOn
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (.of_forall hsub_cap)).trans_lt (hr₀ x hx)
  have hinv_m : (2 * sphereMollMass ε ^ 2)⁻¹ ≤ (2 * (c * ε ^ 2) ^ 2)⁻¹ := by
    have h1 : 2 * (c * ε ^ 2) ^ 2 ≤ 2 * sphereMollMass ε ^ 2 := by
      have : (c * ε ^ 2) ^ 2 ≤ sphereMollMass ε ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_ge 2
      linarith
    exact inv_anti₀ (by positivity) h1
  have h1_sub : 1 - ‖sphereMollMap ε d x‖ ^ 2 ≤ η := by
    rw [one_sub_norm_sq_sphereMollMap_eq hd hε0 hx]
    have hnn_int : 0 ≤ ∫ y : S2, ∫ z : S2,
        sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 * ‖d y.1 - d z.1‖ ^ 2
          ∂sphereMeasure2 ∂sphereMeasure2 :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg
        (mul_nonneg (sphereMollKernel_nonneg _ _ _) (sphereMollKernel_nonneg _ _ _)) (sq_nonneg _)
    have hnn_e : 0 ≤ ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2
        ∂sphereMeasure2 :=
      setIntegral_nonneg (measurableSet_capS2 x (4 * ε)) fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (2 * sphereMollMass ε ^ 2)⁻¹ *
            (∫ y : S2, ∫ z : S2,
              sphereMollKernel ε x y.1 * sphereMollKernel ε x z.1 * ‖d y.1 - d z.1‖ ^ 2
                ∂sphereMeasure2 ∂sphereMeasure2)
        ≤ (2 * (c * ε ^ 2) ^ 2)⁻¹ *
            ((24576 * (volume (Metric.ball (0 : Vec3) 1)).toReal) * ε ^ 4 *
              ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2
                ∂sphereMeasure2) := by
          refine mul_le_mul hinv_m (hker_bound.trans hpoin) hnn_int (by positivity)
      _ = ((2 * c ^ 2)⁻¹ * (24576 * (volume (Metric.ball (0 : Vec3) 1)).toReal)) *
            ∫ w in capS2 x (4 * ε), ∑ k : Fin 3, ‖weakSphereGrad d k w.1‖ ^ 2
              ∂sphereMeasure2 := by
          field_simp [hc_pos.ne', hε0.ne']
      _ ≤ C_vmo * (η / C_vmo) := by
          have hC_ge : (2 * c ^ 2)⁻¹ * (24576 * (volume (Metric.ball (0 : Vec3) 1)).toReal) ≤
              C_vmo := by dsimp [C_vmo]; linarith
          exact mul_le_mul hC_ge hcap_lt.le hnn_e hC_pos.le
      _ = η := mul_div_cancel₀ η hC_pos.ne'
  nlinarith [norm_nonneg (sphereMollMap ε d x)]

end PaperLib.EricksenLeslie
