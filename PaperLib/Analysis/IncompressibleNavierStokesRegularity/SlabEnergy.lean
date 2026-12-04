module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SlabPressure

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Global Forward Energy Inequality on a Slab

Proves the global forward energy inequality starting from any intermediate slice $t_* \in (0, T)$
for a global suitable weak solution $(U, \pi)$ on $\mathbb{R}^3 \times (0, T)$ whose points in
$\mathbb{R}^3 \times (0, T]$ are locally bounded/continuous on closed-top cylinders.

## Main declarations
* `IncompressibleNavierStokes.global_energy_ineq_from_slice`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff ENNReal Gradient Laplacian RealInnerProductSpace Topology

private noncomputable def slabStep01 (a b r : ℝ) : ℝ :=
  Real.smoothTransition ((r - a) / (b - a))

private lemma contDiff_slabStep01 (a b : ℝ) : ContDiff ℝ ∞ (slabStep01 a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

private lemma slabStep01_nonneg (a b r : ℝ) : 0 ≤ slabStep01 a b r :=
  Real.smoothTransition.nonneg _

private lemma slabStep01_le_one (a b r : ℝ) : slabStep01 a b r ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma slabStep01_eq_zero {a b r : ℝ} (hab : a < b) (hr : r ≤ a) :
    slabStep01 a b r = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma slabStep01_eq_one {a b r : ℝ} (hab : a < b) (hr : b ≤ r) :
    slabStep01 a b r = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

private lemma deriv_slabStep01_nonneg {a b r : ℝ} (hab : a < b) :
    0 ≤ deriv (slabStep01 a b) r := by
  have hmono : Monotone (slabStep01 a b) := fun x y hxy ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  exact hmono.deriv_nonneg

private lemma deriv_slabStep01_eq_zero_of_lt {a b r : ℝ} (hab : a < b) (hr : r < a) :
    deriv (slabStep01 a b) r = 0 := by
  have hnhd : slabStep01 a b =ᶠ[𝓝 r] 0 :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hr) fun s hs ↦ slabStep01_eq_zero hab hs.le
  rw [hnhd.deriv_eq]; simp

private lemma deriv_slabStep01_eq_zero_of_gt {a b r : ℝ} (hab : a < b) (hr : b < r) :
    deriv (slabStep01 a b) r = 0 := by
  have hnhd : slabStep01 a b =ᶠ[𝓝 r] 1 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun s hs ↦ slabStep01_eq_one hab hs.le
  rw [hnhd.deriv_eq]; simp

private def slabSpatialBump : ContDiffBump (0 : Vec3) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma exists_slabSpatialBump_bounds :
    ∃ K : ℝ, 0 < K ∧ (∀ x : Vec3, ‖∇ (slabSpatialBump : Vec3 → ℝ) x‖ ≤ K) ∧
      ∀ x : Vec3, |Δ (slabSpatialBump : Vec3 → ℝ) x| ≤ K := by
  have hb : ContDiff ℝ ∞ (slabSpatialBump : Vec3 → ℝ) := slabSpatialBump.contDiff
  obtain ⟨C₁, hC₁⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (slabSpatialBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, hC₂⟩ := ((hb.of_le (by simp)).continuous_laplacian).bounded_above_of_compact_support
    (slabSpatialBump.hasCompactSupport.mono'
      ((subset_tsupport _).trans (TauCeti.tsupport_laplacian_subset _)))
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · have hng : ‖∇ (slabSpatialBump : Vec3 → ℝ) x‖ = ‖fderiv ℝ (slabSpatialBump : Vec3 → ℝ) x‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hng]
    exact (hC₁ x).trans ((le_max_left C₁ C₂).trans (le_max_left _ 1))
  · simpa only [Real.norm_eq_abs] using
      (hC₂ x).trans ((le_max_right C₁ C₂).trans (le_max_left _ 1))

private def slabChi (R : ℝ) (x : Vec3) : ℝ := slabSpatialBump (R⁻¹ • x)

private lemma continuous_slabChi (R : ℝ) : Continuous (slabChi R) :=
  slabSpatialBump.continuous.comp (continuous_const_smul R⁻¹)

private def globalEnergyErr (T K : ℝ) (U : Spacetime3 → Vec3) (π : Spacetime3 → ℝ) (R : ℝ) : ℝ :=
  ∫ z in Set.univ ×ˢ Ioo 0 T,
    (K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|)

private lemma global_energy_cutoff_R {T : ℝ} {U : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ))
    {H : Spacetime3 → VelGrad3}
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume)
    (hlocE : ∀ φ : Spacetime3 → ℝ, IsLocalEnergyCutoffOn Set.univ 0 φ →
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (∫ x in Set.univ, ‖U (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in Set.univ ×ˢ Ioo 0 t, velGradNormSq (H z) * φ z) ≤
        ∫ z in Set.univ ×ˢ Ioo 0 t,
          ‖U z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪U z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z))
    {t_star K : ℝ} (ht_star : t_star ∈ Ioo 0 T) (hK_pos : 0 < K)
    (hK_grad : ∀ x : Vec3, ‖∇ (slabSpatialBump : Vec3 → ℝ) x‖ ≤ K)
    (hK_lap : ∀ x : Vec3, |Δ (slabSpatialBump : Vec3 → ℝ) x| ≤ K)
    (R : ℝ) (hR : 1 ≤ R) :
    ∀ᵐ t' ∂volume.restrict (Ioc t_star T),
      (∫ x, ‖U (x, t')‖ ^ 2 * slabChi R x) +
        2 * (∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * slabChi R z.1) ≤
      (∫ x, ‖U (x, t_star)‖ ^ 2 * slabChi R x) + globalEnergyErr T K U π R := by
  have hint_U := integrableOn_slab_norm_cube_of_suitable hsw
  obtain ⟨_, hT, hu_m, hπ_m, hπ_int, _, _, _, _, _⟩ := hsw
  have hu2_int := hint_U.1
  have hu3_int := hint_U.2.2
  have ht_star_Ioc : t_star ∈ Ioc 0 T := ⟨ht_star.1, ht_star.2.le⟩
  have hR_pos : 0 < R := by linarith
  let χ : Vec3 → ℝ := fun x ↦ slabSpatialBump (R⁻¹ • x)
  have hχ_cd : ContDiff ℝ ∞ χ := slabSpatialBump.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hχ_nn : ∀ x, 0 ≤ χ x := fun _ ↦ slabSpatialBump.nonneg
  have hχ_le1 : ∀ x, χ x ≤ 1 := fun _ ↦ slabSpatialBump.le_one
  have hχ_cs : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) (2 * R))
      fun x hx ↦ ?_
    have hx_mem : R⁻¹ • x ∈ ball (0 : Vec3) 2 :=
      slabSpatialBump.support_eq ▸ Function.mem_support.mpr hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
      inv_mul_lt_iff₀ hR_pos] at hx_mem
    exact mem_closedBall_zero_iff.mpr (by linarith)
  have hχ_lap : ∀ x, |Δ χ x| ≤ K / R ^ 2 := fun x ↦ by
    have hlap_pt : Δ (fun y : Vec3 ↦ (slabSpatialBump : Vec3 → ℝ) (R⁻¹ • y)) =
        fun y ↦ R⁻¹ ^ 2 • Δ (slabSpatialBump : Vec3 → ℝ) (R⁻¹ • y) :=
      TauCeti.laplacian_comp_smul_right R⁻¹ _
    change |Δ (fun y : Vec3 ↦ (slabSpatialBump : Vec3 → ℝ) (R⁻¹ • y)) x| ≤ K / R ^ 2
    rw [hlap_pt]
    dsimp only
    rw [smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _), inv_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hK_lap _) (by positivity)
  have hχ_grad : ∀ x, ‖∇ χ x‖ ≤ K / R := fun x ↦ by
    have hfg : fderiv ℝ χ x =
        (fderiv ℝ (slabSpatialBump : Vec3 → ℝ) (R⁻¹ • x)).comp
          (R⁻¹ • ContinuousLinearMap.id ℝ Vec3) :=
      ((((slabSpatialBump.contDiff (n := 1)).differentiable one_ne_zero
        (R⁻¹ • x)).hasFDerivAt).comp x
        (R⁻¹ • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt).fderiv
    have heq : ∇ χ x = R⁻¹ • ∇ (slabSpatialBump : Vec3 → ℝ) (R⁻¹ • x) := by
      apply ext_inner_right ℝ; intro v
      rw [gradient, gradient, inner_smul_left, RCLike.conj_to_real,
        InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply, hfg]
      simp
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hK_grad _) (by positivity)
  obtain ⟨η₀, hη₀_pos, hη₀_lt, hU_cont_box⟩ :=
    exists_continuousOn_closedBall_prod_Icc hU_cyl ht_star_Ioc (by linarith : 0 ≤ 2 * R)
  let E_R : ℝ → ℝ := fun s ↦ ∫ x, ‖U (x, s)‖ ^ 2 * χ x
  have hE_cont : ContinuousOn E_R (Icc (t_star - η₀) t_star) := by
    have hE_ball : ∀ s ∈ Icc (t_star - η₀) t_star,
        E_R s = ∫ x in ball (0 : Vec3) (2 * R), ‖U (x, s)‖ ^ 2 * χ x := fun s _ ↦ by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hx0 : χ x = 0 := by
        rw [mem_ball_zero_iff, not_lt] at hx
        refine Function.notMem_support.mp fun hm ↦ ?_
        have hx_mem : R⁻¹ • x ∈ ball (0 : Vec3) 2 := slabSpatialBump.support_eq ▸ hm
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
          inv_mul_lt_iff₀ hR_pos] at hx_mem
        linarith
      simp [hx0]
    refine ContinuousOn.congr ?_ hE_ball
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Vec3) (2 * R)).prod
      isCompact_Icc).exists_bound_of_continuousOn hU_cont_box
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) (2 * R))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine continuousOn_of_dominated (bound := fun _ ↦ max C 0 ^ 2) ?_ ?_ (integrable_const _) ?_
    · intro s hs
      have hcs : ContinuousOn (fun x ↦ U (x, s)) (closedBall (0 : Vec3) (2 * R)) :=
        hU_cont_box.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
      exact (((hcs.mono ball_subset_closedBall).norm.pow 2).mul
        (hχ_cd.continuous.continuousOn)).aestronglyMeasurable measurableSet_ball
    · intro s hs
      refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hχ_nn x))]
      have hU_bd : ‖U (x, s)‖ ^ 2 ≤ max C 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        ((hC (x, s) ⟨ball_subset_closedBall hx, hs⟩).trans (le_max_left _ _)) 2
      exact mul_le_of_le_one_right (pow_nonneg (le_max_right C 0) 2) (hχ_le1 x) |>.trans'
        (mul_le_mul_of_nonneg_right hU_bd (hχ_nn x))
    · refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
      exact ((hU_cont_box.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ball_subset_closedBall hx, hs⟩).norm.pow 2).mul continuousOn_const
  let tail : ℝ → ℝ := fun s ↦ 1 - slabStep01 (T + 1) (T + 2) s
  have htail_cd : ContDiff ℝ ∞ tail := contDiff_const.sub (contDiff_slabStep01 _ _)
  have htail_eq1 : ∀ s ≤ T + 1, tail s = 1 := fun s hs ↦ by
    dsimp only [tail]; rw [slabStep01_eq_zero (by linarith) hs, sub_zero]
  have htail_eq0 : ∀ s ≥ T + 2, tail s = 0 := fun s hs ↦ by
    dsimp only [tail]; rw [slabStep01_eq_one (by linarith) hs, sub_self]
  have htail_nn : ∀ s, 0 ≤ tail s := fun s ↦ by
    dsimp only [tail]; linarith [slabStep01_le_one (T + 1) (T + 2) s]
  let eps : ℕ → ℝ := fun n ↦ min (η₀ / 2) (t_star / 2) / ((n : ℝ) + 1)
  have hmin_pos : 0 < min (η₀ / 2) (t_star / 2) := lt_min (half_pos hη₀_pos) (half_pos ht_star.1)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ div_pos hmin_pos (by positivity)
  have heps_lt_η : ∀ n, eps n < η₀ := fun n ↦ by
    have h1 : eps n ≤ min (η₀ / 2) (t_star / 2) :=
      div_le_self hmin_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    linarith [min_le_left (η₀ / 2) (t_star / 2)]
  have heps_lt_t : ∀ n, eps n < t_star := fun n ↦ by
    have h1 : eps n ≤ min (η₀ / 2) (t_star / 2) :=
      div_le_self hmin_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    linarith [min_le_right (η₀ / 2) (t_star / 2)]
  let φn : ℕ → Spacetime3 → ℝ := fun n z ↦
    χ z.1 * (slabStep01 (t_star - eps n) t_star z.2 * tail z.2)
  have hφn_adm : ∀ n, IsLocalEnergyCutoffOn Set.univ 0 (φn n) := fun n ↦ by
    let ηn : ℝ → ℝ := fun s ↦ slabStep01 (t_star - eps n) t_star s * tail s
    have hηn_cd : ContDiff ℝ ∞ ηn := (contDiff_slabStep01 _ _).mul htail_cd
    have hηn_sub : tsupport ηn ⊆ Icc (t_star - eps n) (T + 2) := by
      refine closure_minimal (fun s hs ↦ ?_) isClosed_Icc
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, ηn] at hs
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        exact hs.1 (slabStep01_eq_zero (by linarith [heps_pos n]) hlt.le)
      · by_contra hgt; push Not at hgt
        exact hs.2 (htail_eq0 s hgt.le)
    have hφ_sub : tsupport (φn n) ⊆
        closedBall (0 : Vec3) (2 * R) ×ˢ Icc (t_star - eps n) (T + 2) := by
      refine closure_minimal (fun z hz ↦ ?_) (isClosed_closedBall.prod isClosed_Icc)
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, φn] at hz
      have hx_m : z.1 ∈ tsupport χ := subset_tsupport χ hz.1
      have hx_c : z.1 ∈ closedBall (0 : Vec3) (2 * R) := by
        have : tsupport χ ⊆ closedBall (0 : Vec3) (2 * R) := closure_minimal (fun x hx ↦ by
          have hx_mem : R⁻¹ • x ∈ ball (0 : Vec3) 2 :=
            slabSpatialBump.support_eq ▸ Function.mem_support.mpr hx
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
            inv_mul_lt_iff₀ hR_pos] at hx_mem
          exact mem_closedBall_zero_iff.mpr (by linarith)) isClosed_closedBall
        exact this hx_m
      have hz2_supp : z.2 ∈ Function.support ηn := by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, ηn]
        exact hz.2
      exact ⟨hx_c, hηn_sub (subset_tsupport ηn hz2_supp)⟩
    refine isLocalEnergyCutoffOn_iff.mpr
      ⟨(hχ_cd.comp contDiff_fst).mul (hηn_cd.comp contDiff_snd),
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall 0 (2 * R)).prod isCompact_Icc)
        ((subset_tsupport _).trans hφ_sub),
      fun z hz ↦ ⟨mem_univ _, mem_Ioi.mpr (by linarith [(hφ_sub hz).2.1, heps_lt_t n])⟩,
      fun z ↦ mul_nonneg (hχ_nn z.1)
        (mul_nonneg (slabStep01_nonneg _ _ z.2) (htail_nn z.2))⟩
  have hae_all_n : ∀ᵐ t' ∂volume.restrict (Ioc t_star T), ∀ n : ℕ,
      (∫ x in Set.univ, ‖U (x, t')‖ ^ 2 * φn n (x, t')) +
        2 * (∫ z in Set.univ ×ˢ Ioo 0 t', velGradNormSq (H z) * φn n z) ≤
      ∫ z in Set.univ ×ˢ Ioo 0 t',
        (‖U z‖ ^ 2 * (deriv (fun s ↦ φn n (z.1, s)) z.2 + Δ (fun x ↦ φn n (x, z.2)) z.1) +
          ⟪U z, ∇ (fun x ↦ φn n (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z)) :=
    ae_all_iff.mpr fun n ↦
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ht_star.1.le)
        (hlocE (φn n) (hφn_adm n))
  refine ((ae_restrict_mem measurableSet_Ioc).and hae_all_n).mono fun t' ⟨ht'_mem, ht'⟩ ↦ ?_
  have ht'_Ioc_0T : t' ∈ Ioc 0 T := ⟨ht_star.1.trans ht'_mem.1, ht'_mem.2⟩
  have hn_ineq : ∀ n : ℕ,
      (∫ x, ‖U (x, t')‖ ^ 2 * χ x) +
        2 * (∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * χ z.1) ≤
      (∫ s in Ioo (t_star - eps n) t_star,
        deriv (slabStep01 (t_star - eps n) t_star) s * E_R s) +
        ∫ z in Set.univ ×ˢ Ioo 0 T,
          (K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|) := fun n ↦ by
    have hineq := ht' n
    have hφ_t' : ∀ x, φn n (x, t') = χ x := fun x ↦ by
      dsimp only [φn]
      rw [slabStep01_eq_one (by linarith [heps_pos n]) ht'_mem.1.le,
        htail_eq1 t' (by linarith [ht'_mem.2]), mul_one, mul_one]
    have hlhs1 : (∫ x in Set.univ, ‖U (x, t')‖ ^ 2 * φn n (x, t')) =
        ∫ x, ‖U (x, t')‖ ^ 2 * χ x := by
      rw [Measure.restrict_univ]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [hφ_t' x]
    have hlhs2 : ∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * χ z.1 ≤
        ∫ z in Set.univ ×ˢ Ioo 0 t', velGradNormSq (H z) * φn n z := by
      have hsub_t : (Set.univ : Set Vec3) ×ˢ Ioo t_star t' ⊆ Set.univ ×ˢ Ioo 0 t' :=
        prod_mono Subset.rfl (Ioo_subset_Ioo_left ht_star.1.le)
      have hint_vg : IntegrableOn (fun z ↦ velGradNormSq (H z) * φn n z)
          (Set.univ ×ˢ Ioo 0 t') volume := by
        refine (hH_int.mono_set (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2))).mono'
          (((hH_int.mono_set
            (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2))).aestronglyMeasurable).mul
            (hφn_adm n).1.continuous.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
        have htail_le1 : tail z.2 ≤ 1 := by
          dsimp only [tail]; linarith [slabStep01_nonneg (T + 1) (T + 2) z.2]
        have hφ_bd : |φn n z| ≤ 1 := by
          rw [abs_of_nonneg ((hφn_adm n).2.2.2 z)]
          have h1 : slabStep01 (t_star - eps n) t_star z.2 * tail z.2 ≤ 1 :=
            (mul_le_of_le_one_left (htail_nn _) (slabStep01_le_one _ _ _)).trans htail_le1
          exact (mul_le_of_le_one_left (mul_nonneg (slabStep01_nonneg _ _ _) (htail_nn _))
            (hχ_le1 z.1)).trans h1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velGradNormSq_nonneg _)]
        exact mul_le_of_le_one_right (velGradNormSq_nonneg _) hφ_bd
      have heq_on : ∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * χ z.1 =
          ∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * φn n z := by
        refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioo) fun z hz ↦ ?_
        have hz2 : z.2 ∈ Ioo t_star t' := hz.2
        dsimp only [φn]
        rw [slabStep01_eq_one (by linarith [heps_pos n]) hz2.1.le,
          htail_eq1 z.2 (by linarith [hz2.2, ht'_mem.2]), mul_one, mul_one]
      rw [heq_on]
      exact setIntegral_mono_set hint_vg
        (Eventually.of_forall fun z ↦
          mul_nonneg (velGradNormSq_nonneg _) ((hφn_adm n).2.2.2 z))
        hsub_t.eventuallySubset
    have hderiv_s : ∀ z : Spacetime3, z.2 < T + 1 →
        deriv (fun s ↦ φn n (z.1, s)) z.2 =
          χ z.1 * deriv (slabStep01 (t_star - eps n) t_star) z.2 := fun z hz2 ↦ by
      have heq : (fun s ↦ φn n (z.1, s)) =ᶠ[𝓝 z.2]
          fun s ↦ χ z.1 * slabStep01 (t_star - eps n) t_star s :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hz2) fun s hs ↦ by
          dsimp only [φn]; rw [htail_eq1 s hs.le, mul_one]
      rw [heq.deriv_eq, deriv_const_mul _ ((contDiff_slabStep01 _ _).differentiable (by simp) _)]
    have hlap_eq : ∀ z : Spacetime3, z.2 < T + 1 →
        Δ (fun x ↦ φn n (x, z.2)) z.1 =
          slabStep01 (t_star - eps n) t_star z.2 * Δ χ z.1 := fun z hz2 ↦ by
      have hfn : (fun x ↦ φn n (x, z.2)) =
          (slabStep01 (t_star - eps n) t_star z.2 * tail z.2) • χ := funext fun x ↦ by
        dsimp only [φn]; simp [smul_eq_mul, mul_comm]
      rw [hfn, InnerProductSpace.laplacian_smul _ ((hχ_cd.of_le (by simp)).contDiffAt),
        htail_eq1 z.2 hz2.le, mul_one, smul_eq_mul]
    have hgrad_eq : ∀ z : Spacetime3, z.2 < T + 1 →
        ∇ (fun x ↦ φn n (x, z.2)) z.1 =
          slabStep01 (t_star - eps n) t_star z.2 • ∇ χ z.1 := fun z hz2 ↦ by
      apply ext_inner_right ℝ; intro v
      rw [gradient, gradient, inner_smul_left, RCLike.conj_to_real,
        InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      have hfn : (fun x ↦ φn n (x, z.2)) =
          fun x ↦ (slabStep01 (t_star - eps n) t_star z.2 * tail z.2) * χ x :=
        funext fun x ↦ by dsimp only [φn]; ring
      have hfd := (((hχ_cd.differentiable (by simp) z.1).hasFDerivAt).const_mul
        (slabStep01 (t_star - eps n) t_star z.2 * tail z.2)).fderiv
      rw [hfn, hfd]; simp [htail_eq1 z.2 hz2.le]
    have hU_π_int : IntegrableOn (fun z ↦ ‖U z‖ * |π z|) (Set.univ ×ˢ Ioo 0 T) volume := by
      have hpq : Real.HolderConjugate 3 (3 / 2 : ℝ) :=
        Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
      let μs := (volume : Measure Spacetime3).restrict (Set.univ ×ˢ Ioo 0 T)
      have hU3_m : MemLp (fun z ↦ ‖U z‖) (ENNReal.ofReal 3) μs := by
        rw [← integrable_norm_rpow_iff hu_m.norm (by norm_num) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
        refine hu3_int.congr_fun (fun z _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioo)
        rw [Real.norm_of_nonneg (norm_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have hπ_m' : MemLp (fun z ↦ |π z|) (ENNReal.ofReal (3 / 2)) μs := by
        rw [← integrable_norm_rpow_iff (continuous_abs.comp_aestronglyMeasurable hπ_m)
          (by norm_num) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        refine hπ_int.congr_fun (fun z _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioo)
        rw [Real.norm_eq_abs, abs_abs]
      have : ENNReal.HolderConjugate (ENNReal.ofReal 3) (ENNReal.ofReal (3 / 2)) :=
        hpq.ennrealOfReal
      exact hU3_m.integrable_mul hπ_m'
    have hbound_maj : IntegrableOn (fun z ↦ (K / R ^ 2) * ‖U z‖ ^ 2 +
        (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|)) (Set.univ ×ˢ Ioo 0 T) volume := by
      refine IntegrableOn.congr_fun ((hu2_int.const_mul (K / R ^ 2)).add
        ((hu3_int.add (hU_π_int.const_mul 2)).const_mul (K / R)))
        (fun z _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioo)
      dsimp only [Pi.add_apply]; ring
    let maj_time : Spacetime3 → ℝ := fun z ↦
      ‖U z‖ ^ 2 * χ z.1 * deriv (slabStep01 (t_star - eps n) t_star) z.2
    have hC_d : ∃ C_d : ℝ, ∀ s, |deriv (slabStep01 (t_star - eps n) t_star) s| ≤ C_d := by
      have hL_st : ∃ L : ℝ, ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ L := by
        obtain ⟨L, hL⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
          ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
        refine ⟨max L 0, fun x ↦ ?_⟩
        by_cases hx0 : x ≤ 0
        · rcases lt_or_eq_of_le hx0 with hlt | hEq
          · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
              Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦
                Real.smoothTransition.zero_of_nonpos hy.le
            rw [heq.deriv_eq]; simp
          · rw [hEq]
            have hmin : IsLocalMin Real.smoothTransition 0 :=
              Filter.Eventually.of_forall fun y ↦ by
                rw [Real.smoothTransition.zero_of_nonpos le_rfl]
                exact Real.smoothTransition.nonneg y
            rw [hmin.deriv_eq_zero]; simp
        · by_cases hx1 : 1 ≤ x
          · rcases lt_or_eq_of_le hx1 with hgt | hEq
            · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
                Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦
                  Real.smoothTransition.one_of_one_le hy.le
              rw [heq.deriv_eq]; simp
            · rw [← hEq]
              have hmax : IsLocalMax Real.smoothTransition 1 :=
                Filter.Eventually.of_forall fun y ↦ by
                  rw [Real.smoothTransition.one_of_one_le le_rfl]
                  exact Real.smoothTransition.le_one y
              rw [hmax.deriv_eq_zero]; simp
          · exact (hL x ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
      obtain ⟨L, hL⟩ := hL_st
      refine ⟨L / eps n, fun s ↦ ?_⟩
      have h1 : HasDerivAt (fun r ↦ (r - (t_star - eps n)) / (t_star - (t_star - eps n)))
          (1 / (t_star - (t_star - eps n))) s :=
        ((hasDerivAt_id s).sub_const _).div_const _
      have h2 : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition
            ((s - (t_star - eps n)) / (t_star - (t_star - eps n))))
          ((s - (t_star - eps n)) / (t_star - (t_star - eps n))) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      have hd_eq : deriv (slabStep01 (t_star - eps n) t_star) s =
          deriv Real.smoothTransition ((s - (t_star - eps n)) / eps n) / eps n := by
        have hc := (h2.comp s h1).deriv
        have hcomp : slabStep01 (t_star - eps n) t_star =
            Real.smoothTransition ∘ fun r ↦ (r - (t_star - eps n)) / eps n := by
          ext r; simp [slabStep01]
        simp only [sub_sub_cancel] at hc
        rw [hcomp, hc]; ring
      rw [hd_eq, abs_div, abs_of_pos (heps_pos n)]
      exact div_le_div_of_nonneg_right (hL _) (heps_pos n).le
    obtain ⟨C_d, hC_d⟩ := hC_d
    have hmaj_time_int : IntegrableOn maj_time (Set.univ ×ˢ Ioo 0 t') volume := by
      refine ((hu2_int.mono_set (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2))).const_mul
        (max C_d 0)).mono' ?_ ?_
      · exact ((hu2_int.mono_set
          (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2))).aestronglyMeasurable.mul
          (hχ_cd.continuous.comp continuous_fst).aestronglyMeasurable).mul
          (((contDiff_slabStep01 _ _).continuous_deriv (by simp)).comp
            continuous_snd).aestronglyMeasurable
      · refine Eventually.of_forall fun z ↦ ?_
        dsimp only [maj_time]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (hχ_nn z.1)]
        have hle1 : ‖U z‖ ^ 2 * χ z.1 ≤ ‖U z‖ ^ 2 :=
          mul_le_of_le_one_right (sq_nonneg _) (hχ_le1 z.1)
        have hle2 : |deriv (slabStep01 (t_star - eps n) t_star) z.2| ≤ max C_d 0 :=
          (hC_d z.2).trans (le_max_left _ _)
        calc ‖U z‖ ^ 2 * χ z.1 * |deriv (slabStep01 (t_star - eps n) t_star) z.2|
            ≤ ‖U z‖ ^ 2 * max C_d 0 := mul_le_mul hle1 hle2 (abs_nonneg _) (sq_nonneg _)
          _ = max C_d 0 * ‖U z‖ ^ 2 := mul_comm _ _
    have hrhs_pt : ∀ z ∈ Set.univ ×ˢ Ioo 0 t',
        ‖U z‖ ^ 2 * (deriv (fun s ↦ φn n (z.1, s)) z.2 + Δ (fun x ↦ φn n (x, z.2)) z.1) +
          ⟪U z, ∇ (fun x ↦ φn n (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z) ≤
        maj_time z +
          ((K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|)) := by
      intro z hz
      have hz_lt : z.2 < T + 1 := by linarith [hz.2.2, ht'_mem.2]
      rw [hderiv_s z hz_lt, hlap_eq z hz_lt, hgrad_eq z hz_lt]
      have hstep_nn := slabStep01_nonneg (t_star - eps n) t_star z.2
      have hstep_le1 := slabStep01_le_one (t_star - eps n) t_star z.2
      have ht1 : ‖U z‖ ^ 2 * (slabStep01 (t_star - eps n) t_star z.2 * Δ χ z.1) ≤
          (K / R ^ 2) * ‖U z‖ ^ 2 := by
        have habs : |slabStep01 (t_star - eps n) t_star z.2 * Δ χ z.1| ≤ K / R ^ 2 := by
          rw [abs_mul, abs_of_nonneg hstep_nn]
          exact (mul_le_of_le_one_left (abs_nonneg _) hstep_le1).trans (hχ_lap z.1)
        calc ‖U z‖ ^ 2 * (slabStep01 (t_star - eps n) t_star z.2 * Δ χ z.1)
            ≤ ‖U z‖ ^ 2 * (K / R ^ 2) :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) (sq_nonneg _)
          _ = (K / R ^ 2) * ‖U z‖ ^ 2 := mul_comm _ _
      have ht2 : ⟪U z, slabStep01 (t_star - eps n) t_star z.2 • ∇ χ z.1⟫ *
            (‖U z‖ ^ 2 + 2 * π z) ≤ (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|) := by
        have hcauchy : |⟪U z, slabStep01 (t_star - eps n) t_star z.2 • ∇ χ z.1⟫| ≤
            ‖U z‖ * (K / R) := by
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hstep_nn]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (norm_nonneg _) hstep_le1).trans (hχ_grad z.1))
            (norm_nonneg _)
        have hprod_le : |⟪U z, slabStep01 (t_star - eps n) t_star z.2 • ∇ χ z.1⟫ *
            (‖U z‖ ^ 2 + 2 * π z)| ≤ (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|) := by
          rw [abs_mul]
          refine (mul_le_mul hcauchy (abs_add_le _ _ |>.trans (by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg two_pos.le]))
            (abs_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))).trans_eq ?_
          ring
        exact (le_abs_self _).trans hprod_le
      dsimp only [maj_time]
      linarith
    have hmaj_time_eq : ∫ z in Set.univ ×ˢ Ioo 0 t', maj_time z =
        ∫ s in Ioo (t_star - eps n) t_star,
          deriv (slabStep01 (t_star - eps n) t_star) s * E_R s := by
      have hsub_t : (Set.univ : Set Vec3) ×ˢ Ioo (t_star - eps n) t_star ⊆
          (Set.univ : Set Vec3) ×ˢ Ioo 0 t' :=
        prod_mono Subset.rfl (Ioo_subset_Ioo (by linarith [heps_lt_t n]) ht'_mem.1.le)
      have hcompl : ∀ z ∈ (Set.univ : Set Vec3) ×ˢ Ioo 0 t',
          z ∉ (Set.univ : Set Vec3) ×ˢ Ioo (t_star - eps n) t_star → maj_time z = 0 := by
        intro z _ hnot
        have hnot_I : z.2 ∉ Ioo (t_star - eps n) t_star := fun hmem ↦ hnot ⟨mem_univ _, hmem⟩
        have hd0 : deriv (slabStep01 (t_star - eps n) t_star) z.2 = 0 := by
          rcases not_and_or.mp hnot_I with hle | hge
          · push Not at hle
            rcases lt_or_eq_of_le hle with hlt | hEq
            · exact deriv_slabStep01_eq_zero_of_lt (by linarith [heps_pos n]) hlt
            · rw [hEq]
              have hmin : IsLocalMin (slabStep01 (t_star - eps n) t_star) (t_star - eps n) :=
                Filter.Eventually.of_forall fun s ↦ by
                  rw [slabStep01_eq_zero (by linarith [heps_pos n]) le_rfl]
                  exact slabStep01_nonneg _ _ s
              exact hmin.deriv_eq_zero
          · push Not at hge
            rcases lt_or_eq_of_le hge with hgt | hEq
            · exact deriv_slabStep01_eq_zero_of_gt (by linarith [heps_pos n]) hgt
            · rw [← hEq]
              have hmax : IsLocalMax (slabStep01 (t_star - eps n) t_star) t_star :=
                Filter.Eventually.of_forall fun s ↦ by
                  rw [slabStep01_eq_one (by linarith [heps_pos n]) le_rfl]
                  exact slabStep01_le_one _ _ s
              exact hmax.deriv_eq_zero
        simp [maj_time, hd0]
      have h_ind : ((Set.univ : Set Vec3) ×ˢ Ioo 0 t').indicator maj_time =
          ((Set.univ : Set Vec3) ×ˢ Ioo (t_star - eps n) t_star).indicator maj_time := by
        ext z; by_cases hz1 : z ∈ (Set.univ : Set Vec3) ×ˢ Ioo 0 t'
        · by_cases hz2 : z ∈ (Set.univ : Set Vec3) ×ˢ Ioo (t_star - eps n) t_star
          · simp [hz1, hz2]
          · simp [hz1, hz2, hcompl z hz1 hz2]
        · have hz2 : z ∉ (Set.univ : Set Vec3) ×ˢ Ioo (t_star - eps n) t_star :=
            fun h ↦ hz1 (hsub_t h)
          simp [hz1, hz2]
      rw [← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo), h_ind,
        integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
      have hint_sub : IntegrableOn maj_time (Set.univ ×ˢ Ioo (t_star - eps n) t_star) volume :=
        hmaj_time_int.mono_set hsub_t
      have hprod_n : (volume : Measure Spacetime3).restrict
          ((univ : Set Vec3) ×ˢ Ioo (t_star - eps n) t_star) =
          (volume : Measure Vec3).prod (volume.restrict (Ioo (t_star - eps n) t_star)) :=
        prod_restrict_univ_Ioo _ _
      rw [IntegrableOn, hprod_n] at hint_sub
      change ∫ z in (univ : Set Vec3) ×ˢ Ioo (t_star - eps n) t_star, maj_time z = _
      rw [hprod_n, integral_prod_symm _ hint_sub]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [maj_time, E_R]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    have hmaj_bound_le :
        (∫ z in Set.univ ×ˢ Ioo 0 t',
          (K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|)) ≤
        ∫ z in Set.univ ×ˢ Ioo 0 T,
          (K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|) :=
      setIntegral_mono_set hbound_maj
        (Eventually.of_forall fun z ↦ by positivity)
        (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2)).eventuallySubset
    have hrhs_int : IntegrableOn (fun z ↦
        ‖U z‖ ^ 2 * (deriv (fun s ↦ φn n (z.1, s)) z.2 + Δ (fun x ↦ φn n (x, z.2)) z.1) +
          ⟪U z, ∇ (fun x ↦ φn n (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z))
        (Set.univ ×ˢ Ioo 0 t') volume := by
      let ηn : ℝ → ℝ := fun s ↦ slabStep01 (t_star - eps n) t_star s * tail s
      have hηn_cd : ContDiff ℝ ∞ ηn := (contDiff_slabStep01 _ _).mul htail_cd
      have hφ_cd : ContDiff ℝ ∞ (φn n) :=
        (hχ_cd.comp contDiff_fst).mul (hηn_cd.comp contDiff_snd)
      have hd_t_cont : Continuous (fun z : Spacetime3 ↦ deriv (fun s ↦ φn n (z.1, s)) z.2) := by
        have heq : (fun z : Spacetime3 ↦ deriv (fun s ↦ φn n (z.1, s)) z.2) =
            fun z ↦ fderiv ℝ (φn n) z (0, (1 : ℝ)) := funext fun z ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, (1 : ℝ)) z.2 :=
            (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
          exact ((hφ_cd.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 h1).deriv
        rw [heq]
        exact (hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hlap_cont : Continuous (fun z : Spacetime3 ↦ Δ (fun x ↦ φn n (x, z.2)) z.1) := by
        have heq : (fun z : Spacetime3 ↦ Δ (fun x ↦ φn n (x, z.2)) z.1) =
            fun z ↦ ηn z.2 * Δ χ z.1 := funext fun z ↦ by
          have hfn : (fun x ↦ φn n (x, z.2)) = ηn z.2 • χ := funext fun x ↦ by
            dsimp only [φn, ηn]; simp [smul_eq_mul, mul_comm]
          rw [hfn, InnerProductSpace.laplacian_smul _ ((hχ_cd.of_le (by simp)).contDiffAt),
            smul_eq_mul]
        rw [heq]
        exact (hηn_cd.continuous.comp continuous_snd).mul
          (((hχ_cd.of_le (by simp)).continuous_laplacian).comp continuous_fst)
      have hgrad_cont : Continuous (fun z : Spacetime3 ↦ ∇ (fun x ↦ φn n (x, z.2)) z.1) := by
        have heq : (fun z : Spacetime3 ↦ ∇ (fun x ↦ φn n (x, z.2)) z.1) =
            fun z ↦ ηn z.2 • ∇ χ z.1 := funext fun z ↦ by
          apply ext_inner_right ℝ; intro v
          rw [gradient, gradient, inner_smul_left, RCLike.conj_to_real,
            InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
          have hfn : (fun x ↦ φn n (x, z.2)) = fun x ↦ ηn z.2 * χ x :=
            funext fun x ↦ by dsimp only [φn, ηn]; ring
          have hfd := (((hχ_cd.differentiable (by simp) z.1).hasFDerivAt).const_mul
            (ηn z.2)).fderiv
          rw [hfn, hfd]; simp
        rw [heq]
        exact (hηn_cd.continuous.comp continuous_snd).smul
          (((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
            (hχ_cd.continuous_fderiv (by simp))).comp continuous_fst)
      have hu_sub : AEStronglyMeasurable U (volume.restrict (Set.univ ×ˢ Ioo 0 t')) :=
        hu_m.mono_measure
          (Measure.restrict_mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2)) le_rfl)
      have hπ_sub : AEStronglyMeasurable π (volume.restrict (Set.univ ×ˢ Ioo 0 t')) :=
        hπ_m.mono_measure
          (Measure.restrict_mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2)) le_rfl)
      have hasm : AEStronglyMeasurable (fun z ↦
          ‖U z‖ ^ 2 * (deriv (fun s ↦ φn n (z.1, s)) z.2 + Δ (fun x ↦ φn n (x, z.2)) z.1) +
            ⟪U z, ∇ (fun x ↦ φn n (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z))
          (volume.restrict (Set.univ ×ˢ Ioo 0 t')) :=
        ((hu_sub.norm.pow 2).mul (hd_t_cont.add hlap_cont).aestronglyMeasurable).add
          ((hu_sub.inner hgrad_cont.aestronglyMeasurable).mul
            ((hu_sub.norm.pow 2).add (hπ_sub.const_mul 2)))
      have hmaj_all : IntegrableOn (fun z ↦
          (max C_d 0 + K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|))
          (Set.univ ×ˢ Ioo 0 t') volume := by
        refine IntegrableOn.congr_fun (((hu2_int.mono_set (prod_mono Subset.rfl
            (Ioo_subset_Ioo_right ht'_mem.2))).const_mul (max C_d 0 + K / R ^ 2)).add
          (((hu3_int.add (hU_π_int.const_mul 2)).mono_set
            (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2))).const_mul (K / R)))
          (fun z _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioo)
        dsimp only [Pi.add_apply]; ring
      refine hmaj_all.mono' hasm
        ((ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)).mpr
          (Eventually.of_forall fun z hz ↦ ?_))
      have hz_lt : z.2 < T + 1 := by linarith [hz.2.2, ht'_mem.2]
      rw [hderiv_s z hz_lt, hlap_eq z hz_lt, hgrad_eq z hz_lt]
      have hstep_nn := slabStep01_nonneg (t_star - eps n) t_star z.2
      have hstep_le1 := slabStep01_le_one (t_star - eps n) t_star z.2
      have hb1 : |χ z.1 * deriv (slabStep01 (t_star - eps n) t_star) z.2| ≤ max C_d 0 := by
        rw [abs_mul, abs_of_nonneg (hχ_nn z.1)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_le1 z.1)).trans
          ((hC_d z.2).trans (le_max_left _ _))
      have hb2 : |slabStep01 (t_star - eps n) t_star z.2 * Δ χ z.1| ≤ K / R ^ 2 := by
        rw [abs_mul, abs_of_nonneg hstep_nn]
        exact (mul_le_of_le_one_left (abs_nonneg _) hstep_le1).trans (hχ_lap z.1)
      have hb3 : |⟪U z, slabStep01 (t_star - eps n) t_star z.2 • ∇ χ z.1⟫| ≤
          ‖U z‖ * (K / R) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hstep_nn]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (norm_nonneg _) hstep_le1).trans (hχ_grad z.1))
          (norm_nonneg _)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc ‖U z‖ ^ 2 * |χ z.1 * deriv _ z.2 + slabStep01 _ _ z.2 * Δ χ z.1|
            ≤ ‖U z‖ ^ 2 * (max C_d 0 + K / R ^ 2) :=
              mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hb1 hb2))
                (sq_nonneg _)
          _ = (max C_d 0 + K / R ^ 2) * ‖U z‖ ^ 2 := mul_comm _ _
      · rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul hb3 ((abs_add_le _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg two_pos.le]))
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))).trans_eq ?_
        ring
    calc (∫ x, ‖U (x, t')‖ ^ 2 * χ x) +
          2 * (∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * χ z.1)
        ≤ (∫ x in Set.univ, ‖U (x, t')‖ ^ 2 * φn n (x, t')) +
            2 * (∫ z in Set.univ ×ˢ Ioo 0 t', velGradNormSq (H z) * φn n z) := by
          rw [hlhs1]; gcongr
      _ ≤ ∫ z in Set.univ ×ˢ Ioo 0 t',
            (‖U z‖ ^ 2 * (deriv (fun s ↦ φn n (z.1, s)) z.2 + Δ (fun x ↦ φn n (x, z.2)) z.1) +
              ⟪U z, ∇ (fun x ↦ φn n (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z)) := hineq
      _ ≤ ∫ z in Set.univ ×ˢ Ioo 0 t',
            maj_time z +
              ((K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|)) :=
          setIntegral_mono_on hrhs_int
            (hmaj_time_int.add
              (hbound_maj.mono_set (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2))))
            (MeasurableSet.univ.prod measurableSet_Ioo) hrhs_pt
      _ = (∫ z in Set.univ ×ˢ Ioo 0 t', maj_time z) +
            ∫ z in Set.univ ×ˢ Ioo 0 t',
              (K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|) :=
          integral_add hmaj_time_int
            (hbound_maj.mono_set (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht'_mem.2)))
      _ ≤ (∫ s in Ioo (t_star - eps n) t_star,
            deriv (slabStep01 (t_star - eps n) t_star) s * E_R s) +
          ∫ z in Set.univ ×ˢ Ioo 0 T,
            (K / R ^ 2) * ‖U z‖ ^ 2 + (K / R) * (‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|) := by
          rw [hmaj_time_eq]; gcongr
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨U₀, hU₀_open, ht_U₀, hU₀_sub⟩ := mem_nhdsWithin.mp
    (hE_cont.continuousWithinAt ⟨(sub_lt_self t_star hη₀_pos).le, le_rfl⟩
      (gt_mem_nhds (lt_add_of_pos_right (E_R t_star) hδ)))
  obtain ⟨η₁, hη₁_pos, hη₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU₀_open.mem_nhds ht_U₀)
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (heps_tend.eventually (gt_mem_nhds (lt_min hη₀_pos hη₁_pos))).exists
  have hlt_min : eps N < min η₀ η₁ := hN
  have hstep_int : ∫ s in Ioo (t_star - eps N) t_star,
      deriv (slabStep01 (t_star - eps N) t_star) s = 1 := by
    have hle : t_star - eps N ≤ t_star := (sub_lt_self t_star (heps_pos N)).le
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle]
    have hderiv_on : ∀ s ∈ uIcc (t_star - eps N) t_star,
        HasDerivAt (slabStep01 (t_star - eps N) t_star)
          (deriv (slabStep01 (t_star - eps N) t_star) s) s := fun s _ ↦
      ((contDiff_slabStep01 _ _).differentiable (by simp) s).hasDerivAt
    have hint_on : IntervalIntegrable (deriv (slabStep01 (t_star - eps N) t_star)) volume
        (t_star - eps N) t_star :=
      ((contDiff_slabStep01 _ _).continuous_deriv (by simp)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_on,
      slabStep01_eq_one (by linarith [heps_pos N]) le_rfl,
      slabStep01_eq_zero (by linarith [heps_pos N]) le_rfl, sub_zero]
  have hI_le : ∫ s in Ioo (t_star - eps N) t_star,
      deriv (slabStep01 (t_star - eps N) t_star) s * E_R s ≤ E_R t_star + δ := by
    have hint_d : IntegrableOn (deriv (slabStep01 (t_star - eps N) t_star))
        (Ioo (t_star - eps N) t_star) volume :=
      (((contDiff_slabStep01 _ _).continuous_deriv
        (by simp)).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hint_dE : IntegrableOn (fun s ↦ deriv (slabStep01 (t_star - eps N) t_star) s * E_R s)
        (Ioo (t_star - eps N) t_star) volume := by
      have hsub : Ioo (t_star - eps N) t_star ⊆ Icc (t_star - η₀) t_star := fun s hs ↦
        ⟨by linarith [hs.1, hlt_min, min_le_left η₀ η₁], hs.2.le⟩
      exact ((((contDiff_slabStep01 _ _).continuous_deriv (by simp)).continuousOn).mul
        hE_cont).integrableOn_Icc.mono_set hsub
    calc ∫ s in Ioo (t_star - eps N) t_star,
          deriv (slabStep01 (t_star - eps N) t_star) s * E_R s
        ≤ ∫ s in Ioo (t_star - eps N) t_star,
            deriv (slabStep01 (t_star - eps N) t_star) s * (E_R t_star + δ) := by
          refine setIntegral_mono_on hint_dE (hint_d.mul_const _) measurableSet_Ioo fun s hs ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (deriv_slabStep01_nonneg (by linarith [heps_pos N]))
          have hs_ball : s ∈ ball t_star η₁ := by
            rw [mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hs.1, hlt_min, min_le_right η₀ η₁], by linarith [hs.2, hη₁_pos]⟩
          have hs_Icc : s ∈ Icc (t_star - η₀) t_star :=
            ⟨by linarith [hs.1, hlt_min, min_le_left η₀ η₁], hs.2.le⟩
          exact (hU₀_sub ⟨hη₁_ball hs_ball, hs_Icc⟩).le
      _ = (E_R t_star + δ) * ∫ s in Ioo (t_star - eps N) t_star,
            deriv (slabStep01 (t_star - eps N) t_star) s := by
          rw [integral_mul_const, mul_comm]
      _ = E_R t_star + δ := by rw [hstep_int, mul_one]
  have hineqN := hn_ineq N
  dsimp only [slabChi, globalEnergyErr]
  dsimp only [E_R, χ] at hI_le
  linarith

private lemma global_energy_err_tendsto {T K : ℝ} {U : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π) (n : ℕ) :
    Tendsto (fun k : ℕ ↦ globalEnergyErr T K U π (max (n : ℝ) 1 + k)) atTop (𝓝 0) := by
  have hint_U := integrableOn_slab_norm_cube_of_suitable hsw
  obtain ⟨_, _, hu_m, hπ_m, hπ_int, _, _, _, _, _⟩ := hsw
  have hu2_int := hint_U.1
  have hu3_int := hint_U.2.2
  let I₁ : ℝ := ∫ z in Set.univ ×ˢ Ioo 0 T, ‖U z‖ ^ 2
  let I₂ : ℝ := ∫ z in Set.univ ×ˢ Ioo 0 T, ‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|
  have hU_π_int : IntegrableOn (fun z ↦ ‖U z‖ * |π z|) (Set.univ ×ˢ Ioo 0 T) volume := by
    have hpq : Real.HolderConjugate 3 (3 / 2 : ℝ) :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    let μs := (volume : Measure Spacetime3).restrict (Set.univ ×ˢ Ioo 0 T)
    have hU3_m : MemLp (fun z ↦ ‖U z‖) (ENNReal.ofReal 3) μs := by
      rw [← integrable_norm_rpow_iff hu_m.norm (by norm_num) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
      refine hu3_int.congr_fun (fun z _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioo)
      rw [Real.norm_of_nonneg (norm_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hπ_m' : MemLp (fun z ↦ |π z|) (ENNReal.ofReal (3 / 2)) μs := by
      rw [← integrable_norm_rpow_iff (continuous_abs.comp_aestronglyMeasurable hπ_m)
        (by norm_num) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      refine hπ_int.congr_fun (fun z _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioo)
      rw [Real.norm_eq_abs, abs_abs]
    have : ENNReal.HolderConjugate (ENNReal.ofReal 3) (ENNReal.ofReal (3 / 2)) := hpq.ennrealOfReal
    exact hU3_m.integrable_mul hπ_m'
  have hI₂_int : IntegrableOn (fun z ↦ ‖U z‖ ^ 3 + 2 * ‖U z‖ * |π z|)
      (Set.univ ×ˢ Ioo 0 T) volume := by
    refine IntegrableOn.congr_fun (hu3_int.add (hU_π_int.const_mul 2))
      (fun z _ ↦ ?_) (MeasurableSet.univ.prod measurableSet_Ioo)
    dsimp only [Pi.add_apply]; ring
  have herr_eq : ∀ R : ℝ, globalEnergyErr T K U π R = (K / R ^ 2) * I₁ + (K / R) * I₂ := fun R ↦ by
    dsimp only [globalEnergyErr, I₁, I₂]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hu2_int.const_mul _) (hI₂_int.const_mul _)]
  simp_rw [herr_eq]
  have hR_atTop : Tendsto (fun k : ℕ ↦ max (n : ℝ) 1 + (k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left (by positivity))
      tendsto_natCast_atTop_atTop
  have hR2_atTop : Tendsto (fun k : ℕ ↦ (max (n : ℝ) 1 + (k : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hR_atTop
  have h1 : Tendsto (fun k : ℕ ↦ K / (max (n : ℝ) 1 + k) ^ 2 * I₁) atTop (𝓝 (0 * I₁)) :=
    (tendsto_const_nhds.div_atTop hR2_atTop).mul_const I₁
  have h2 : Tendsto (fun k : ℕ ↦ K / (max (n : ℝ) 1 + k) * I₂) atTop (𝓝 (0 * I₂)) :=
    (tendsto_const_nhds.div_atTop hR_atTop).mul_const I₂
  simpa using h1.add h2

private lemma global_energy_ball_h1 {R t' : ℝ} {U : Spacetime3 → Vec3}
    (hU_t'_sq : Integrable (fun x ↦ ‖U (x, t')‖ ^ 2) volume)
    (n : ℕ) (hR_pos : 0 < R) (hnR : (n : ℝ) ≤ R) :
    ∫ x in ball (0 : Vec3) n, ‖U (x, t')‖ ^ 2 ≤ ∫ x, ‖U (x, t')‖ ^ 2 * slabChi R x := by
  have hχ_nn : ∀ x, 0 ≤ slabChi R x := fun _ ↦ slabSpatialBump.nonneg
  have hχ_le1 : ∀ x, slabChi R x ≤ 1 := fun _ ↦ slabSpatialBump.le_one
  have hχ_one : ∀ x ∈ ball (0 : Vec3) n, slabChi R x = 1 := fun x hx ↦ by
    refine slabSpatialBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos]
    have hx_n : ‖x‖ < (n : ℝ) := mem_ball_zero_iff.mp hx
    change ‖x‖ ≤ R * 1
    linarith
  have hχ_meas : Measurable (slabChi R) := (continuous_slabChi R).measurable
  have hU_t'_χ : Integrable (fun x ↦ ‖U (x, t')‖ ^ 2 * slabChi R x) volume := by
    refine hU_t'_sq.mono' (hU_t'_sq.aestronglyMeasurable.mul hχ_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hχ_nn x))]
    exact mul_le_of_le_one_right (sq_nonneg _) (hχ_le1 x)
  have hle_R : ∫ x in ball (0 : Vec3) n, ‖U (x, t')‖ ^ 2 =
      ∫ x in ball (0 : Vec3) n, ‖U (x, t')‖ ^ 2 * slabChi R x :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [hχ_one x hx, mul_one]
  rw [hle_R]
  have hsub : ball (0 : Vec3) n ⊆ Set.univ := subset_univ _
  exact (setIntegral_mono_set hU_t'_χ.integrableOn
    (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hχ_nn x))
    hsub.eventuallySubset).trans_eq setIntegral_univ

private lemma global_energy_ball_h2 {T R t_star t' : ℝ} {H : Spacetime3 → VelGrad3}
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume)
    (ht_star : t_star ∈ Ioo 0 T) (ht'_mem : t' ∈ Ioc t_star T)
    (n : ℕ) (hR_pos : 0 < R) (hnR : (n : ℝ) ≤ R) :
    ∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t', velGradNormSq (H z) ≤
      ∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * slabChi R z.1 := by
  have hχ_nn : ∀ x, 0 ≤ slabChi R x := fun _ ↦ slabSpatialBump.nonneg
  have hχ_le1 : ∀ x, slabChi R x ≤ 1 := fun _ ↦ slabSpatialBump.le_one
  have hχ_one : ∀ x ∈ ball (0 : Vec3) n, slabChi R x = 1 := fun x hx ↦ by
    refine slabSpatialBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_le_iff₀ hR_pos]
    have hx_n : ‖x‖ < (n : ℝ) := mem_ball_zero_iff.mp hx
    change ‖x‖ ≤ R * 1
    linarith
  have hχ_meas : Measurable (slabChi R) := (continuous_slabChi R).measurable
  have hH_sub_χ : IntegrableOn (fun z ↦ velGradNormSq (H z) * slabChi R z.1)
      (Set.univ ×ˢ Ioo t_star t') volume := by
    have hsub : (Set.univ : Set Vec3) ×ˢ Ioo t_star t' ⊆ Set.univ ×ˢ Ioo 0 T :=
      prod_mono Subset.rfl (Ioo_subset_Ioo ht_star.1.le ht'_mem.2)
    have hH_sub := hH_int.mono_set hsub
    refine hH_sub.mono'
      (hH_sub.aestronglyMeasurable.mul
        (hχ_meas.comp continuous_fst.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (velGradNormSq_nonneg _) (hχ_nn z.1))]
    exact mul_le_of_le_one_right (velGradNormSq_nonneg _) (hχ_le1 z.1)
  have hle_R : ∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t', velGradNormSq (H z) =
      ∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t', velGradNormSq (H z) * slabChi R z.1 :=
    setIntegral_congr_fun (measurableSet_ball.prod measurableSet_Ioo) fun z hz ↦ by
      rw [hχ_one z.1 hz.1, mul_one]
  rw [hle_R]
  have hsub2 : ball (0 : Vec3) n ×ˢ Ioo t_star t' ⊆ (Set.univ : Set Vec3) ×ˢ Ioo t_star t' :=
    prod_mono (subset_univ _) Subset.rfl
  exact setIntegral_mono_set hH_sub_χ
    (Eventually.of_forall fun z ↦ mul_nonneg (velGradNormSq_nonneg _) (hχ_nn z.1))
    hsub2.eventuallySubset

private lemma global_energy_ball_pointwise {T K R t_star t' : ℝ}
    {U : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} {H : Spacetime3 → VelGrad3}
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume)
    (ht_star : t_star ∈ Ioo 0 T) (ht'_mem : t' ∈ Ioc t_star T)
    (hU_star_sq : Integrable (fun x ↦ ‖U (x, t_star)‖ ^ 2) volume)
    (hU_t'_sq : Integrable (fun x ↦ ‖U (x, t')‖ ^ 2) volume)
    (n : ℕ) (hR_pos : 0 < R) (hnR : (n : ℝ) ≤ R)
    (hR_t' : (∫ x, ‖U (x, t')‖ ^ 2 * slabChi R x) +
        2 * (∫ z in Set.univ ×ˢ Ioo t_star t', velGradNormSq (H z) * slabChi R z.1) ≤
      (∫ x, ‖U (x, t_star)‖ ^ 2 * slabChi R x) + globalEnergyErr T K U π R) :
    (∫ x in ball (0 : Vec3) n, ‖U (x, t')‖ ^ 2) +
        2 * (∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t', velGradNormSq (H z)) ≤
      (∫ x, ‖U (x, t_star)‖ ^ 2) + globalEnergyErr T K U π R := by
  have h1 := global_energy_ball_h1 hU_t'_sq n hR_pos hnR
  have h2 := global_energy_ball_h2 hH_int ht_star ht'_mem n hR_pos hnR
  have h3 : ∫ x, ‖U (x, t_star)‖ ^ 2 * slabChi R x ≤ ∫ x, ‖U (x, t_star)‖ ^ 2 := by
    have hχ_nn : ∀ x, 0 ≤ slabChi R x := fun _ ↦ slabSpatialBump.nonneg
    have hχ_le1 : ∀ x, slabChi R x ≤ 1 := fun _ ↦ slabSpatialBump.le_one
    have hχ_meas : Measurable (slabChi R) := (continuous_slabChi R).measurable
    have hU_star_χ : Integrable (fun x ↦ ‖U (x, t_star)‖ ^ 2 * slabChi R x) volume := by
      refine hU_star_sq.mono' (hU_star_sq.aestronglyMeasurable.mul hχ_meas.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hχ_nn x))]
      exact mul_le_of_le_one_right (sq_nonneg _) (hχ_le1 x)
    exact integral_mono hU_star_χ hU_star_sq fun x ↦
      mul_le_of_le_one_right (sq_nonneg _) (hχ_le1 x)
  have h12 := (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans hR_t'
  exact h12.trans (add_le_add h3 le_rfl)

private lemma global_energy_ball_ae_step {T K : ℝ} {U : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ))
    {H : Spacetime3 → VelGrad3}
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume)
    (hlocE : ∀ φ : Spacetime3 → ℝ, IsLocalEnergyCutoffOn Set.univ 0 φ →
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (∫ x in Set.univ, ‖U (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in Set.univ ×ˢ Ioo 0 t, velGradNormSq (H z) * φ z) ≤
        ∫ z in Set.univ ×ˢ Ioo 0 t,
          ‖U z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪U z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z))
    (hK_pos : 0 < K)
    (hK_grad : ∀ x : Vec3, ‖∇ (slabSpatialBump : Vec3 → ℝ) x‖ ≤ K)
    (hK_lap : ∀ x : Vec3, |Δ (slabSpatialBump : Vec3 → ℝ) x| ≤ K)
    (hslice_all : ∀ t ∈ Ioc 0 T, MemLp (fun x ↦ U (x, t)) 2 volume)
    {t_star : ℝ} (ht_star : t_star ∈ Ioo 0 T) (n : ℕ) (R : ℝ)
    (hR1 : 1 ≤ R) (hnR : (n : ℝ) ≤ R) :
    ∀ᵐ t' ∂volume.restrict (Ioc t_star T),
      (∫ x in ball (0 : Vec3) n, ‖U (x, t')‖ ^ 2) +
        2 * (∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t', velGradNormSq (H z)) ≤
      (∫ x, ‖U (x, t_star)‖ ^ 2) + globalEnergyErr T K U π R := by
  have hR_pos : 0 < R := by linarith
  have hR_bound :=
    global_energy_cutoff_R hsw hU_cyl hH_int hlocE ht_star hK_pos hK_grad hK_lap R hR1
  have hU_star_sq : Integrable (fun x ↦ ‖U (x, t_star)‖ ^ 2) volume :=
    (hslice_all t_star ⟨ht_star.1, ht_star.2.le⟩).norm.integrable_sq
  refine ((ae_restrict_mem measurableSet_Ioc).and hR_bound).mono fun t' ⟨ht'_mem, hR_t'⟩ ↦ ?_
  have hU_t'_sq : Integrable (fun x ↦ ‖U (x, t')‖ ^ 2) volume :=
    (hslice_all t' ⟨ht_star.1.trans ht'_mem.1, ht'_mem.2⟩).norm.integrable_sq
  exact global_energy_ball_pointwise hH_int ht_star ht'_mem hU_star_sq hU_t'_sq n hR_pos hnR hR_t'

private lemma global_energy_ball_ae {T : ℝ} {U : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ))
    {H : Spacetime3 → VelGrad3}
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume)
    (hlocE : ∀ φ : Spacetime3 → ℝ, IsLocalEnergyCutoffOn Set.univ 0 φ →
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (∫ x in Set.univ, ‖U (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in Set.univ ×ˢ Ioo 0 t, velGradNormSq (H z) * φ z) ≤
        ∫ z in Set.univ ×ˢ Ioo 0 t,
          ‖U z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪U z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z))
    {t_star : ℝ} (ht_star : t_star ∈ Ioo 0 T) (n : ℕ) :
    ∀ᵐ t' ∂volume.restrict (Ioc t_star T),
      (∫ x in ball (0 : Vec3) n, ‖U (x, t')‖ ^ 2) +
        2 * (∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t', velGradNormSq (H z)) ≤
      ∫ x, ‖U (x, t_star)‖ ^ 2 := by
  obtain ⟨E₀, hE₀, hslice_all⟩ := memLp_two_and_integral_sq_le_of_suitable hsw hU_cyl
  obtain ⟨K, hK_pos, hK_grad, hK_lap⟩ := exists_slabSpatialBump_bounds
  have hae_k : ∀ k : ℕ, ∀ᵐ t' ∂volume.restrict (Ioc t_star T),
      (∫ x in ball (0 : Vec3) n, ‖U (x, t')‖ ^ 2) +
        2 * (∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t', velGradNormSq (H z)) ≤
      (∫ x, ‖U (x, t_star)‖ ^ 2) + globalEnergyErr T K U π (max (n : ℝ) 1 + k) :=
    fun k ↦ global_energy_ball_ae_step hsw hU_cyl hH_int hlocE hK_pos hK_grad hK_lap
      (fun t ht ↦ (hslice_all t ht).1) ht_star n (max (n : ℝ) 1 + k)
      (by linarith [le_max_right (n : ℝ) 1]) (by linarith [le_max_left (n : ℝ) 1])
  refine (ae_all_iff.mpr hae_k).mono fun t' ht' ↦ ?_
  have hlim_tend : Tendsto (fun k : ℕ ↦ (∫ x, ‖U (x, t_star)‖ ^ 2) +
      globalEnergyErr T K U π (max (n : ℝ) 1 + k)) atTop (𝓝 ((∫ x, ‖U (x, t_star)‖ ^ 2) + 0)) :=
    Filter.Tendsto.add tendsto_const_nhds (global_energy_err_tendsto (K := K) hsw n)
  simpa only [add_zero] using ge_of_tendsto hlim_tend (Eventually.of_forall ht')

private lemma global_energy_ball_t {T : ℝ} {U : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ))
    {H : Spacetime3 → VelGrad3}
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume)
    (hlocE : ∀ φ : Spacetime3 → ℝ, IsLocalEnergyCutoffOn Set.univ 0 φ →
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (∫ x in Set.univ, ‖U (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in Set.univ ×ˢ Ioo 0 t, velGradNormSq (H z) * φ z) ≤
        ∫ z in Set.univ ×ˢ Ioo 0 t,
          ‖U z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
            ⟪U z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖U z‖ ^ 2 + 2 * π z))
    {t_star t : ℝ} (ht_star : t_star ∈ Ioo 0 T) (ht : t ∈ Ioc t_star T) (n : ℕ) :
    (∫ x in ball (0 : Vec3) n, ‖U (x, t)‖ ^ 2) +
      2 * (∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t, velGradNormSq (H z)) ≤
    ∫ x, ‖U (x, t_star)‖ ^ 2 := by
  have hball_ae := global_energy_ball_ae hsw hU_cyl hH_int hlocE ht_star
  have ht_0T : t ∈ Ioc 0 T := ⟨ht_star.1.trans ht.1, ht.2⟩
  obtain ⟨η, hη_pos, hη_lt, hcont⟩ :=
    exists_continuousOn_closedBall_prod_Icc hU_cyl ht_0T (Nat.cast_nonneg n)
  let a' : ℝ := max t_star (t - η)
  have ha'_lt : a' < t := max_lt ht.1 (by linarith)
  have ha'_sub : Icc a' t ⊆ Icc (t - η) t := fun s hs ↦ ⟨(le_max_right _ _).trans hs.1, hs.2⟩
  have hcont_E : ContinuousOn (fun s ↦ ∫ x in ball (0 : Vec3) n, ‖U (x, s)‖ ^ 2) (Icc a' t) := by
    refine ContinuousOn.mono ?_ ha'_sub
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Vec3) n).prod
      isCompact_Icc).exists_bound_of_continuousOn hcont
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) (n : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine continuousOn_of_dominated (bound := fun _ ↦ max C 0 ^ 2) ?_ ?_ (integrable_const _) ?_
    · intro s hs
      have hcs : ContinuousOn (fun x ↦ U (x, s)) (closedBall (0 : Vec3) n) :=
        hcont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
      exact ((hcs.mono ball_subset_closedBall).norm.pow 2).aestronglyMeasurable
        measurableSet_ball
    · intro s hs
      refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((hC (x, s) ⟨ball_subset_closedBall hx, hs⟩).trans (le_max_left _ _)) 2
    · refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
      exact (hcont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨ball_subset_closedBall hx, hs⟩).norm.pow 2
  let g_n : ℝ → ℝ := fun r ↦ ∫ x in ball (0 : Vec3) n, velGradNormSq (H (x, r))
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hprod_0T : (volume : Measure Spacetime3).restrict ((Set.univ : Set Vec3) ×ˢ Ioo 0 T) =
      (volume : Measure Vec3).prod ν := prod_restrict_univ_Ioo 0 T
  have hH_prod : Integrable (fun z ↦ velGradNormSq (H z)) ((volume : Measure Vec3).prod ν) := by
    rwa [IntegrableOn, hprod_0T] at hH_int
  have hind_int : Integrable
      ((ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)).indicator fun z ↦ velGradNormSq (H z))
      ((volume : Measure Vec3).prod ν) := by
    refine hH_prod.mono' (hH_prod.aestronglyMeasurable.indicator
      (measurableSet_ball.prod MeasurableSet.univ)) (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)
    · rw [indicator_of_mem hz, Real.norm_of_nonneg (velGradNormSq_nonneg _)]
    · rw [indicator_of_notMem hz, norm_zero]; exact velGradNormSq_nonneg _
  have hg_int_0T : IntegrableOn g_n (Ioo 0 T) volume := by
    have heq_n : ∀ r, g_n r = ∫ x,
        ‖((ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)).indicator fun z ↦ velGradNormSq (H z))
          (x, r)‖ := fun r ↦ by
      dsimp only [g_n]
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ ball (0 : Vec3) n
      · have hx' : (x, r) ∈ ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ) := ⟨hx, mem_univ _⟩
        dsimp only
        rw [indicator_of_mem hx, indicator_of_mem hx', Real.norm_eq_abs,
          abs_of_nonneg (velGradNormSq_nonneg _)]
      · have hx' : (x, r) ∉ ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ) := fun h ↦ hx h.1
        dsimp only
        rw [indicator_of_notMem hx, indicator_of_notMem hx', norm_zero]
    have h_int := ((integrable_prod_iff' hind_int.aestronglyMeasurable).mp hind_int).2
    change Integrable g_n ν
    rw [show g_n = fun r ↦ ∫ x, ‖((ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)).indicator
      fun z ↦ velGradNormSq (H z)) (x, r)‖ from funext heq_n]
    exact h_int
  have hg_uIcc : IntegrableOn g_n (uIcc t_star T) volume := by
    have hsub : Ioo t_star T ⊆ Ioo 0 T := Ioo_subset_Ioo_left ht_star.1.le
    rw [uIcc_of_le (ht.1.le.trans ht.2), integrableOn_Icc_iff_integrableOn_Ioo]
    exact hg_int_0T.mono_set hsub
  have hcont_V : ContinuousOn (fun s ↦ 2 * ∫ r in t_star..s, g_n r) (Icc a' t) := by
    have hsub_tT : Icc a' t ⊆ uIcc t_star T := by
      rw [uIcc_of_le (ht.1.le.trans ht.2)]
      exact fun s hs ↦ ⟨(le_max_left _ _).trans hs.1, hs.2.trans ht.2⟩
    exact continuousOn_const.mul
      ((intervalIntegral.continuousOn_primitive_interval hg_uIcc).mono hsub_tT)
  have hV_eq : ∀ s ∈ Ioc t_star T,
      ∫ r in t_star..s, g_n r =
        ∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star s, velGradNormSq (H z) := by
    intro s hs
    have hprod_s :
        (volume : Measure Spacetime3).restrict ((Set.univ : Set Vec3) ×ˢ Ioo t_star s) =
          (volume : Measure Vec3).prod (volume.restrict (Ioo t_star s)) :=
      prod_restrict_univ_Ioo t_star s
    have hind_s : Integrable
        ((ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)).indicator fun z ↦ velGradNormSq (H z))
        ((volume : Measure Vec3).prod (volume.restrict (Ioo t_star s))) :=
      hind_int.mono_measure (Measure.prod_mono le_rfl
        (Measure.restrict_mono (Ioo_subset_Ioo ht_star.1.le hs.2) le_rfl))
    have heq_B : ∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star s, velGradNormSq (H z) =
        ∫ z in (Set.univ : Set Vec3) ×ˢ Ioo t_star s,
          ((ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)).indicator
            fun z ↦ velGradNormSq (H z)) z := by
      rw [← integral_indicator (measurableSet_ball.prod measurableSet_Ioo),
        ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz2 : z.2 ∈ Ioo t_star s <;> by_cases hz1 : z.1 ∈ ball (0 : Vec3) n <;>
        simp [hz1, hz2]
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
      heq_B]
    change _ = ∫ z,
        ((ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)).indicator
          fun z ↦ velGradNormSq (H z)) z
        ∂((volume : Measure Spacetime3).restrict ((Set.univ : Set Vec3) ×ˢ Ioo t_star s))
    rw [hprod_s, integral_prod_symm _ hind_s]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    dsimp only [g_n]
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : Vec3) n <;> simp [hx]
  have hae_a't : ∀ᵐ s ∂volume.restrict (Ioo a' t),
      (∫ x in ball (0 : Vec3) n, ‖U (x, s)‖ ^ 2) + 2 * ∫ r in t_star..s, g_n r ≤
        ∫ x, ‖U (x, t_star)‖ ^ 2 := by
    have hsub_Ioo : Ioo a' t ⊆ Ioc t_star T := fun s hs ↦
      ⟨(le_max_left _ _).trans_lt hs.1, hs.2.le.trans ht.2⟩
    refine ((ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae_restrict_of_subset hsub_Ioo (hball_ae n))).mono
        fun s ⟨hs_mem, hs_le⟩ ↦ ?_
    rw [hV_eq s (hsub_Ioo hs_mem)]
    exact hs_le
  have hle_t := le_of_continuousOn_Ioc_of_ae_Ioo ((hcont_E.add hcont_V).mono Ioc_subset_Icc_self)
    hae_a't ⟨ha'_lt, le_rfl⟩
  simpa only [Pi.add_apply, hV_eq t ht] using hle_t

/-- Global forward energy inequality starting from any intermediate slice $t_* \in (0, T)$ up to
every $t \in (t_*, T]$:
$\int_{\mathbb{R}^3} \|U(x, t)\|^2\,dx + 2 \iint_{\mathbb{R}^3 \times (t_*, t)} |\nabla U|^2 \le
\int_{\mathbb{R}^3} \|U(x, t_*)\|^2\,dx$. -/
theorem global_energy_ineq_from_slice {T : ℝ} {U : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ 0 T U π)
    (hU_cyl : ∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ))
    {t_star t : ℝ} (ht_star : t_star ∈ Ioo 0 T) (ht : t ∈ Ioc t_star T) :
    ∃ H : Spacetime3 → VelGrad3,
      (∀ᵐ s ∂volume.restrict (Ioo 0 T),
        HasWeakVelGradOn Set.univ (fun x ↦ U (x, s)) (fun x ↦ H (x, s))) ∧
      IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo 0 T) volume ∧
      (∫ x, ‖U (x, t)‖ ^ 2) + 2 * (∫ z in Set.univ ×ˢ Ioo t_star t, velGradNormSq (H z)) ≤
        ∫ x, ‖U (x, t_star)‖ ^ 2 := by
  obtain ⟨E₀, hE₀, hslice_all⟩ := memLp_two_and_integral_sq_le_of_suitable hsw hU_cyl
  have hsw' := hsw
  obtain ⟨_, _, _, _, _, _, _, _, _, H, _, hslice, _, hH_int, _, hlocE⟩ := hsw
  refine ⟨H, hslice.mono fun _ h ↦ h.2.2, hH_int, ?_⟩
  have hball_t := fun n ↦ global_energy_ball_t hsw' hU_cyl hH_int hlocE ht_star ht n
  have ht_0T : t ∈ Ioc 0 T := ⟨ht_star.1.trans ht.1, ht.2⟩
  have hU_t_sq : Integrable (fun x ↦ ‖U (x, t)‖ ^ 2) volume :=
    (hslice_all t ht_0T).1.norm.integrable_sq
  have htend_U : Tendsto (fun n : ℕ ↦ ∫ x in ball (0 : Vec3) n, ‖U (x, t)‖ ^ 2)
      atTop (𝓝 (∫ x, ‖U (x, t)‖ ^ 2)) := by
    let F : ℕ → Vec3 → ℝ := fun n x ↦ (ball (0 : Vec3) n).indicator (fun y ↦ ‖U (y, t)‖ ^ 2) x
    have heq : ∀ n : ℕ, ∫ x in ball (0 : Vec3) n, ‖U (x, t)‖ ^ 2 = ∫ x, F n x := fun n ↦
      (integral_indicator measurableSet_ball).symm
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖U (x, t)‖ ^ 2)
      (fun n ↦ hU_t_sq.aestronglyMeasurable.indicator measurableSet_ball) hU_t_sq
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · dsimp only [F]
      by_cases hx : x ∈ ball (0 : Vec3) n
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg _
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      dsimp only [F]
      rw [indicator_of_mem (mem_ball_zero_iff.mpr (hN.trans_le (Nat.cast_le.mpr hn)))]
  have hH_sub : IntegrableOn (fun z ↦ velGradNormSq (H z)) (Set.univ ×ˢ Ioo t_star t) volume :=
    hH_int.mono_set (prod_mono Subset.rfl (Ioo_subset_Ioo ht_star.1.le ht.2))
  have htend_H : Tendsto
      (fun n : ℕ ↦ ∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t, velGradNormSq (H z))
      atTop (𝓝 (∫ z in Set.univ ×ˢ Ioo t_star t, velGradNormSq (H z))) := by
    let G : ℕ → Spacetime3 → ℝ := fun n z ↦
      (ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)).indicator (fun w ↦ velGradNormSq (H w)) z
    have heq : ∀ n : ℕ, ∫ z in ball (0 : Vec3) n ×ˢ Ioo t_star t, velGradNormSq (H z) =
        ∫ z in Set.univ ×ˢ Ioo t_star t, G n z := fun n ↦ by
      rw [← integral_indicator (measurableSet_ball.prod measurableSet_Ioo),
        ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo)]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz2 : z.2 ∈ Ioo t_star t <;> by_cases hz1 : z.1 ∈ ball (0 : Vec3) n <;>
        simp [G, hz1, hz2]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ velGradNormSq (H z))
      (fun n ↦ hH_sub.aestronglyMeasurable.indicator (measurableSet_ball.prod MeasurableSet.univ))
      hH_sub (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · dsimp only [G]
      by_cases hz : z ∈ ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ)
      · rw [indicator_of_mem hz, Real.norm_of_nonneg (velGradNormSq_nonneg _)]
      · rw [indicator_of_notMem hz, norm_zero]; exact velGradNormSq_nonneg _
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖z.1‖
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      exact (indicator_of_mem (s := ball (0 : Vec3) n ×ˢ (Set.univ : Set ℝ))
        ⟨mem_ball_zero_iff.mpr (hN.trans_le (Nat.cast_le.mpr hn)), mem_univ _⟩
        (fun w ↦ velGradNormSq (H w))).symm
  exact le_of_tendsto (htend_U.add (tendsto_const_nhds.mul htend_H))
    (Eventually.of_forall hball_t)

end IncompressibleNavierStokes

end
