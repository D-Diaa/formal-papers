module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatTest
import PaperLib.Analysis.Normed.Lp.WeakCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pairing Convergence and Cutoff Calculus on Parabolic Cylinders

Reusable finite-covering, smooth test-function calculus, Fubini tail-volume integration,
strong-$L^3$ pairing convergence, and Caffarelli–Kohn–Nirenberg local energy splitting lemmas
supporting local parabolic cylinder compactness (`InvadingCompactness.CylinderCompactness`).

## Main declarations
* `IncompressibleNavierStokes.exists_unit_interior_finite_cover`
* `IncompressibleNavierStokes.setIntegral_finset_biUnion_le`
* `IncompressibleNavierStokes.velGrad_row_norm_sq_le`
* `IncompressibleNavierStokes.memLp_velGrad_entry_restrict`
* `IncompressibleNavierStokes.integrableOn_norm_pow_three_of_ten_div_three`
* `IncompressibleNavierStokes.integrableOn_norm_sq_of_cube_of_lt_top`
* `IncompressibleNavierStokes.integrableOn_of_cube`
* `IncompressibleNavierStokes.memLp_of_cont_cs_restrict`
* `IncompressibleNavierStokes.contDiff_deriv_time`
* `IncompressibleNavierStokes.hasCompactSupport_deriv_time`
* `IncompressibleNavierStokes.deriv_time_eq_zero_of_notMem_tsupport`
* `IncompressibleNavierStokes.continuous_spatialGrad`
* `IncompressibleNavierStokes.hasCompactSupport_spatialGrad`
* `IncompressibleNavierStokes.spatialGrad_eq_zero_of_notMem_tsupport`
* `IncompressibleNavierStokes.contDiff_spatialLaplacian`
* `IncompressibleNavierStokes.hasCompactSupport_spatialLaplacian`
* `IncompressibleNavierStokes.spatialLaplacian_eq_zero_of_notMem_tsupport`
* `IncompressibleNavierStokes.contDiff_spatialVelGrad_entry`
* `IncompressibleNavierStokes.hasCompactSupport_spatialVelGrad_entry`
* `IncompressibleNavierStokes.spatialVelGrad_eq_zero_of_notMem_tsupport`
* `IncompressibleNavierStokes.contDiff_spatialDiv_spacetime`
* `IncompressibleNavierStokes.hasCompactSupport_spatialDiv_spacetime`
* `IncompressibleNavierStokes.spatialDiv_spacetime_eq_zero_of_notMem_tsupport`
* `IncompressibleNavierStokes.continuous_gradient_slice`
* `IncompressibleNavierStokes.integrableOn_inner_of_locallyIntegrableOn`
* `IncompressibleNavierStokes.setIntegral_subset_eq_of_sdiff_zero`
* `IncompressibleNavierStokes.setIntegral_prod_slice`
* `IncompressibleNavierStokes.setIntegral_Ioo_swap`
* `IncompressibleNavierStokes.measurable_tail_vol`
* `IncompressibleNavierStokes.tail_vol_le`
* `IncompressibleNavierStokes.tendsto_weighted_inner_cyl`
* `IncompressibleNavierStokes.tendsto_quadratic_error_cyl`
* `IncompressibleNavierStokes.tendsto_weighted_inner_norm_sq_cyl`
* `IncompressibleNavierStokes.integrableOn_momentum_terms`
* `IncompressibleNavierStokes.integrableOn_localEnergy_pieces`
* `IncompressibleNavierStokes.localEnergy_rhs_eq`
* `IncompressibleNavierStokes.localEnergy_weighted_split`

## Source correspondence
* Localized finite-covering and pairing helpers for `InvadingCompactness/CylinderCompactness.lean`,
  mirroring `Compactness/PairingLimit.lean` and `Compactness/LimitSolution.lean` on fixed cylinders.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace

/-! ### Finite interior covering of `Q(0, 3/4)` and finite-union integral bounds -/

/-- Produces finite spatial centers `X` and temporal levels `J` inside the closed interior
cylinder $\overline{B}_{3/4}(0) \times [-(3/4)^2, 0]$ whose $1/32$-subcylinders cover
$\overline{B}_{3/4}(0) \times [-(3/4)^2, 0]$ and whose open $1/16$-subintervals cover
$(-(3/4)^2, 0)$. -/
theorem exists_unit_interior_finite_cover :
    ∃ (X : Finset Vec3) (J : Finset ℝ),
      (∀ x ∈ X, x ∈ closedBall (0 : Vec3) (3 / 4)) ∧
      (closedBall (0 : Vec3) (3 / 4) ⊆ ⋃ x ∈ X, ball x (1 / 32)) ∧
      (∀ s ∈ J, s ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0) ∧
      (Icc (-(3 / 4 : ℝ) ^ 2) 0 ⊆ ⋃ s ∈ J, Icc (s - (1 / 32 : ℝ) ^ 2) s) ∧
      (Ioo (-(3 / 4 : ℝ) ^ 2) 0 ⊆ ⋃ s ∈ J, Ioo (s - (1 / 16 : ℝ) ^ 2) s) := by
  classical
  have hcover := (isCompact_closedBall (0 : Vec3) (3 / 4)).elim_finite_subcover_image
    (b := closedBall (0 : Vec3) (3 / 4)) (c := fun x : Vec3 ↦ ball x (1 / 32))
    (fun _ _ ↦ isOpen_ball) fun x hx ↦ mem_biUnion hx (mem_ball_self (by norm_num))
  obtain ⟨X₀, hX₀_sub, hX₀_fin, hX₀_cov⟩ := hcover
  let X : Finset Vec3 := hX₀_fin.toFinset
  have hX_sub : ∀ x ∈ X, x ∈ closedBall (0 : Vec3) (3 / 4) := fun x hx ↦
    hX₀_sub (hX₀_fin.mem_toFinset.mp hx)
  have hX_cov : closedBall (0 : Vec3) (3 / 4) ⊆ ⋃ x ∈ X, ball x (1 / 32) := by
    intro y hy; obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hX₀_cov hy)
    exact mem_biUnion (hX₀_fin.mem_toFinset.mpr hx) hyx
  let tGrid : ℕ → ℝ := fun j ↦ -((j : ℝ) / 1024)
  let J : Finset ℝ := (Finset.range 577).image tGrid
  refine ⟨X, J, hX_sub, hX_cov, fun s hs ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    have hj_le : (j : ℝ) ≤ 576 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlo : -(3 / 4 : ℝ) ^ 2 ≤ tGrid j := by
      dsimp [tGrid]; linarith [show (576 : ℝ) / 1024 = (3 / 4 : ℝ) ^ 2 by norm_num]
    have hhi : tGrid j ≤ 0 := by dsimp [tGrid]; linarith [show (0 : ℝ) ≤ j / 1024 by positivity]
    exact ⟨hlo, hhi⟩
  · by_cases ht0 : t = 0
    · subst ht0
      refine mem_biUnion (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩) ?_
      dsimp [tGrid]; norm_num
    · have ht_lt : t < 0 := lt_of_le_of_ne ht.2 ht0
      let j : ℕ := Nat.floor (-1024 * t)
      have hj_le : j ≤ 576 := by
        have h1 : -1024 * t ≤ 576 := by nlinarith [ht.1]
        have hj_r : (j : ℝ) ≤ -1024 * t := Nat.floor_le (by linarith)
        exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (j : ℝ) < 577))
      have hj_mem : tGrid j ∈ J := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      have hfl : (j : ℝ) ≤ -1024 * t ∧ -1024 * t < (j : ℝ) + 1 :=
        ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
      refine mem_biUnion hj_mem ⟨?_, ?_⟩
      · dsimp [tGrid]; linarith [hfl.2, show (1 / 32 : ℝ) ^ 2 = 1 / 1024 by norm_num]
      · dsimp [tGrid]; linarith [hfl.1]
  · have ht_lo : -(3 / 4 : ℝ) ^ 2 < t := ht.1
    have ht_hi : t < 0 := ht.2
    let j0 : ℕ := Nat.floor (-1024 * t)
    have hj0_le : j0 ≤ 576 := by
      have h1 : -1024 * t < 576 := by nlinarith
      have hj_r : (j0 : ℝ) ≤ -1024 * t := Nat.floor_le (by linarith)
      exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (j0 : ℝ) < 577))
    have hfl : (j0 : ℝ) ≤ -1024 * t ∧ -1024 * t < (j0 : ℝ) + 1 :=
      ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
    by_cases hstrict : t < tGrid j0
    · refine mem_biUnion (Finset.mem_image.mpr ⟨j0, Finset.mem_range.mpr (by omega), rfl⟩)
        ⟨?_, hstrict⟩
      dsimp [tGrid]; linarith [hfl.2, show (1 / 16 : ℝ) ^ 2 = 4 / 1024 by norm_num]
    · have h_eq : t = tGrid j0 :=
        le_antisymm (by dsimp [tGrid]; linarith [hfl.1]) (not_lt.mp hstrict)
      have hj0_pos : 1 ≤ j0 := by
        by_contra h0
        have hj00 : j0 = 0 := by omega
        rw [hj00] at h_eq
        dsimp [tGrid] at h_eq
        linarith
      let j1 : ℕ := j0 - 1
      have hj1_lt : j1 < 577 := by omega
      refine mem_biUnion (Finset.mem_image.mpr ⟨j1, Finset.mem_range.mpr hj1_lt, rfl⟩) ⟨?_, ?_⟩
      · have hj_cast : (j1 : ℝ) = (j0 : ℝ) - 1 := by simp [j1, Nat.cast_sub hj0_pos]
        dsimp [tGrid]; rw [hj_cast, h_eq]; dsimp [tGrid]
        norm_num
        linarith
      · have hj_cast : (j1 : ℝ) = (j0 : ℝ) - 1 := by simp [j1, Nat.cast_sub hj0_pos]
        dsimp [tGrid]; rw [hj_cast, h_eq]; dsimp [tGrid]; linarith

/-- Subadditivity of the set integral of a nonnegative function over a finite union cover. -/
theorem setIntegral_finset_biUnion_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (S : Finset ι) (A : ι → Set α) (B : Set α)
    (hB_sub : B ⊆ ⋃ i ∈ S, A i) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∀ i ∈ S, IntegrableOn f (A i) μ) :
    IntegrableOn f B μ ∧ ∫ x in B, f x ∂μ ≤ ∑ i ∈ S, ∫ x in A i, f x ∂μ := by
  classical
  have hU_int : ∀ T : Finset ι, (∀ i ∈ T, IntegrableOn f (A i) μ) →
      IntegrableOn f (⋃ i ∈ T, A i) μ := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [IntegrableOn]
    | @insert a s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (hT a (Finset.mem_insert_self a s)).union
          (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
  have hUS := hU_int S hf_int
  refine ⟨hUS.mono_set hB_sub, ?_⟩
  have hmono : ∫ x in B, f x ∂μ ≤ ∫ x in ⋃ i ∈ S, A i, f x ∂μ :=
    setIntegral_mono_set hUS (Eventually.of_forall hf_nn) (Eventually.of_forall hB_sub)
  refine hmono.trans ?_
  clear hB_sub hUS hmono
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hU_s : IntegrableOn f (⋃ i ∈ s, A i) μ :=
        hU_int s fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)
      have ha_int := hf_int a (Finset.mem_insert_self a s)
      have h_le_12 : ∫ x in A a ∪ ⋃ i ∈ s, A i, f x ∂μ ≤
          (∫ x in A a, f x ∂μ) + ∫ x in ⋃ i ∈ s, A i, f x ∂μ := by
        have h_eq : ∀ T : Set α, IntegrableOn f T μ →
            ∫ x in T, f x ∂μ = (∫⁻ x in T, ENNReal.ofReal (f x) ∂μ).toReal := fun T hT ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal hT (Eventually.of_forall hf_nn),
            ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae (Eventually.of_forall hf_nn))]
        rw [h_eq _ (ha_int.union hU_s), h_eq _ ha_int, h_eq _ hU_s, ← ENNReal.toReal_add]
        · refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
          · rw [← ofReal_integral_eq_lintegral_ofReal ha_int (Eventually.of_forall hf_nn)]
            exact ENNReal.ofReal_ne_top
          · rw [← ofReal_integral_eq_lintegral_ofReal hU_s (Eventually.of_forall hf_nn)]
            exact ENNReal.ofReal_ne_top
        · rw [← ofReal_integral_eq_lintegral_ofReal ha_int (Eventually.of_forall hf_nn)]
          exact ENNReal.ofReal_ne_top
        · rw [← ofReal_integral_eq_lintegral_ofReal hU_s (Eventually.of_forall hf_nn)]
          exact ENNReal.ofReal_ne_top
      exact h_le_12.trans (add_le_add le_rfl (ih fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)))

/-! ### Elementary algebraic bounds and $L^p$ integrability helpers -/

private lemma norm_sub_cube_le (a b : Vec3) : ‖a - b‖ ^ 3 ≤ 8 * (‖a‖ ^ 3 + ‖b‖ ^ 3) := by
  have htri : ‖a - b‖ ≤ 2 * max ‖a‖ ‖b‖ :=
    (norm_sub_le a b).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring))
  have hmax : (max ‖a‖ ‖b‖) ^ 3 ≤ ‖a‖ ^ 3 + ‖b‖ ^ 3 := by
    rcases max_cases ‖a‖ ‖b‖ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 3)
    · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) 3)
  calc ‖a - b‖ ^ 3 ≤ (2 * max ‖a‖ ‖b‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) htri 3
    _ = 8 * (max ‖a‖ ‖b‖) ^ 3 := by ring
    _ ≤ 8 * (‖a‖ ^ 3 + ‖b‖ ^ 3) := by linarith

private lemma le_add_cube {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    a ≤ r + (r ^ 2)⁻¹ * a ^ 3 := by
  by_cases h : a ≤ r
  · linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) (pow_nonneg ha 3)]
  · push Not at h
    have h1 : 1 ≤ (r ^ 2)⁻¹ * a ^ 2 := by
      rw [inv_mul_eq_div, one_le_div (sq_pos_of_pos hr)]
      exact sq_le_sq' (by linarith) h.le
    have h2 : a ≤ (r ^ 2)⁻¹ * a ^ 3 := by
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * ((r ^ 2)⁻¹ * a ^ 2) := mul_le_mul_of_nonneg_left h1 ha
        _ = (r ^ 2)⁻¹ * a ^ 3 := by ring
    linarith

private lemma exists_bound_of_cont_cs {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
    {f : α → E} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hf
  exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩

/-- Squared Euclidean norm of row `i` of a velocity gradient is bounded by `velGradNormSq`. -/
theorem velGrad_row_norm_sq_le (M : VelGrad3) (i : Fin 3) :
    ‖WithLp.toLp 2 (M i)‖ ^ 2 ≤ velGradNormSq M := by
  rw [velGradNormSq_apply, EuclideanSpace.norm_sq_eq]
  have hrow : (∑ j : Fin 3, ‖(WithLp.toLp 2 (M i)) j‖ ^ 2) = ∑ j : Fin 3, M i j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hrow]
  exact Finset.single_le_sum (f := fun l ↦ ∑ j : Fin 3, M l j ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Every entry `(i, j)` of a measurable `VelGrad3` field with integrable `velGradNormSq` lies in
$L^2(Q)$. -/
theorem memLp_velGrad_entry_restrict {Q : Set Spacetime3} {G : Spacetime3 → VelGrad3}
    (hGm : AEStronglyMeasurable G (volume.restrict Q))
    (hGint : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume) (i j : Fin 3) :
    MemLp (fun z ↦ G z i j) 2 (volume.restrict Q) := by
  have hm := ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hGm
  refine (memLp_two_iff_integrable_sq hm).mpr
    (hGint.mono' (hm.pow 2) (Eventually.of_forall fun z ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i))

/-- On a finite-measure set $Q$, $L^{10/3}(Q)$ integrability implies $L^3(Q)$ integrability. -/
theorem integrableOn_norm_pow_three_of_ten_div_three {Q : Set Spacetime3}
    (hQ_fin : volume Q < ⊤) {f : Spacetime3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_103 : IntegrableOn (fun z ↦ ‖f z‖ ^ (10 / 3 : ℝ)) Q volume) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume := by
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm103 : MemLp f (ENNReal.ofReal (10 / 3)) (volume.restrict Q) :=
    (integrable_norm_rpow_iff hf_m (by norm_num) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hf_103)
  have hm3 := hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 10 / 3))
  simpa [IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_ofNat] using
    hm3.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top

private lemma memLp_three_of_cube {Q : Set Spacetime3} {f : Spacetime3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume) :
    MemLp f 3 (volume.restrict Q) := by
  have hf_rpow : Integrable (fun z ↦ ‖f z‖ ^ (3 : ℝ)) (volume.restrict Q) :=
    hf_3.congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  exact (integrable_norm_rpow_iff hf_m (by norm_num) (by norm_num)).mp
    (by simpa only [ENNReal.toReal_ofNat] using hf_rpow)

/-- On a finite-measure set $Q$, $L^3(Q)$ integrability implies $L^2(Q)$ integrability. -/
theorem integrableOn_norm_sq_of_cube_of_lt_top {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {f : Spacetime3 → Vec3} (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ 2) Q volume := by
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact (memLp_two_iff_integrable_sq_norm hf_m).mp
    ((memLp_three_of_cube hf_m hf_3).mono_exponent (by norm_num))

/-- On a finite-measure set $Q$, $L^3(Q)$ integrability implies $L^1(Q)$ integrability. -/
theorem integrableOn_of_cube {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {f : Spacetime3 → Vec3} (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume) :
    IntegrableOn f Q volume := by
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact memLp_one_iff_integrable.mp
    ((memLp_three_of_cube hf_m hf_3).mono_exponent (by norm_num))

/-- Any continuous compactly supported scalar function belongs to `MemLp f p (volume.restrict Q)`
when `volume Q < ⊤`. -/
theorem memLp_of_cont_cs_restrict {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {p : ℝ≥0∞} {f : Spacetime3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    MemLp f p (volume.restrict Q) := by
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨B, _, hB⟩ := exists_bound_of_cont_cs hf hcs
  exact (memLp_top_of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)).mono_exponent
    le_top

/-! ### Smooth test-function calculus and Fubini tail-volume helpers -/

private lemma deriv_time_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hf : ContDiff ℝ ∞ f) (z : Spacetime3) :
    deriv (fun s ↦ f (z.1, s)) z.2 = fderiv ℝ f z (0, (1 : ℝ)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (z.1, s)) (0, (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  exact ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 h1).deriv

/-- Smoothness of the temporal partial derivative of a $C^\infty$ spacetime test function. -/
theorem contDiff_deriv_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) := by
  rw [show (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) =
    fun z ↦ fderiv ℝ f z (0, (1 : ℝ)) from funext (deriv_time_eq_fderiv hf)]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Vanishing of the temporal partial derivative outside `tsupport f`. -/
theorem deriv_time_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Spacetime3 → E} {z : Spacetime3} (hz : z ∉ tsupport f) :
    deriv (fun s ↦ f (z.1, s)) z.2 = 0 := by
  have hnhd : (fun s ↦ f (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  rw [hnhd.deriv_eq]; simp

/-- Compact support of the temporal partial derivative of a compactly supported spacetime map. -/
theorem hasCompactSupport_deriv_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime3 → E} (hcs : HasCompactSupport f) :
    HasCompactSupport (fun z : Spacetime3 ↦ deriv (fun s ↦ f (z.1, s)) z.2) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun _ hz ↦
    by_contra fun hnot ↦ hz (deriv_time_eq_zero_of_notMem_tsupport hnot)

private lemma gradient_coord_slice_eq_fderiv {f : Vec3 → ℝ} (x : Vec3) (j : Fin 3) :
    ∇ f x j = fderiv ℝ f x (single j 1) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Vec3)
    (y := fderiv ℝ f x) (x := single j 1)
  rw [show (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f x) = ∇ f x from rfl] at h
  rw [← h, EuclideanSpace.inner_single_right]; simp

private lemma contDiff_spatialGrad_coord {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1 j) := by
  have heq : (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1 j) =
      fun z ↦ fderiv ℝ f z (single j 1, (0 : ℝ)) := funext fun z ↦ by
    rw [gradient_coord_slice_eq_fderiv]
    have h1 : HasFDerivAt (fun x : Vec3 ↦ (x, z.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    exact (congr_arg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j 1))
      (((hf.differentiable (by simp) z).hasFDerivAt).comp z.1 h1).fderiv).trans (by simp)
  rw [heq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Joint spacetime continuity of the spatial gradient of a $C^\infty$ scalar test function. -/
theorem continuous_spatialGrad {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (contDiff_spatialGrad_coord hf j).continuous)

/-- Vanishing of the spatial gradient outside `tsupport f`. -/
theorem spatialGrad_eq_zero_of_notMem_tsupport {f : Spacetime3 → ℝ} {z : Spacetime3}
    (hz : z ∉ tsupport f) : ∇ (fun x ↦ f (x, z.2)) z.1 = 0 := by
  have hnhd : (fun x ↦ f (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  ext j; rw [gradient_coord_slice_eq_fderiv, hnhd.fderiv_eq]; simp

/-- Compact support of the spatial gradient of a compactly supported spacetime function. -/
theorem hasCompactSupport_spatialGrad {f : Spacetime3 → ℝ} (hcs : HasCompactSupport f) :
    HasCompactSupport (fun z : Spacetime3 ↦ ∇ (fun x ↦ f (x, z.2)) z.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun _ hz ↦
    by_contra fun hnot ↦ hz (spatialGrad_eq_zero_of_notMem_tsupport hnot)

/-- Joint spacetime smoothness of the spatial Laplacian of a $C^\infty$ scalar test function. -/
theorem contDiff_spatialLaplacian {f : Spacetime3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ Δ (fun x ↦ f (x, z.2)) z.1) := by
  have heq : (fun z : Spacetime3 ↦ Δ (fun x ↦ f (x, z.2)) z.1) =
      fun z ↦ ∑ j : Fin 3, ∇ (fun y ↦ ∇ (fun x ↦ f (x, z.2)) y j) z.1 j := funext fun z ↦
    laplacian_eq_sum_grad_grad ((hf.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)) z.1
  rw [heq]
  exact ContDiff.sum fun j _ ↦ contDiff_spatialGrad_coord (contDiff_spatialGrad_coord hf j) j

/-- Vanishing of the spatial Laplacian outside `tsupport f`. -/
theorem spatialLaplacian_eq_zero_of_notMem_tsupport {f : Spacetime3 → ℝ} {z : Spacetime3}
    (hz : z ∉ tsupport f) : Δ (fun x ↦ f (x, z.2)) z.1 = 0 := by
  have hnhd : (fun x ↦ f (x, z.2)) =ᶠ[𝓝 z.1] (fun _ ↦ (0 : ℝ)) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  simpa [InnerProductSpace.laplacian_const] using
    (InnerProductSpace.laplacian_congr_nhds hnhd).self_of_nhds

/-- Compact support of the spatial Laplacian of a compactly supported spacetime function. -/
theorem hasCompactSupport_spatialLaplacian {f : Spacetime3 → ℝ} (hcs : HasCompactSupport f) :
    HasCompactSupport (fun z : Spacetime3 ↦ Δ (fun x ↦ f (x, z.2)) z.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun _ hz ↦
    by_contra fun hnot ↦ hz (spatialLaplacian_eq_zero_of_notMem_tsupport hnot)

/-- Joint spacetime smoothness of each entry `(i, j)` of `spatialVelGrad ψ`. -/
theorem contDiff_spatialVelGrad_entry {ψ : Spacetime3 → Vec3} (hψ : ContDiff ℝ ∞ ψ)
    (i j : Fin 3) : ContDiff ℝ ∞ (fun z : Spacetime3 ↦ spatialVelGrad ψ z i j) := by
  rw [show (fun z : Spacetime3 ↦ spatialVelGrad ψ z i j) =
    fun z ↦ ∇ (fun x ↦ ((proj i : Vec3 →L[ℝ] ℝ) (ψ (x, z.2)))) z.1 j from
    funext fun z ↦ spatialVelGrad_apply ψ z i j]
  exact contDiff_spatialGrad_coord ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hψ) j

/-- Vanishing of `spatialVelGrad ψ` outside `tsupport ψ`. -/
theorem spatialVelGrad_eq_zero_of_notMem_tsupport {ψ : Spacetime3 → Vec3} {z : Spacetime3}
    (hz : z ∉ tsupport ψ) : spatialVelGrad ψ z = 0 := by
  ext i j
  have hnot_i : z ∉ tsupport (fun w ↦ ψ w i) := fun hm ↦ hz <|
    closure_mono (fun w hw ↦ Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hw (by simp [h0])) hm
  have h0 := congr_arg (fun v : Vec3 ↦ v j) (spatialGrad_eq_zero_of_notMem_tsupport hnot_i)
  rw [spatialVelGrad_apply, Pi.zero_apply, Pi.zero_apply]; simpa using h0

/-- Compact support of each entry `(i, j)` of `spatialVelGrad ψ`. -/
theorem hasCompactSupport_spatialVelGrad_entry {ψ : Spacetime3 → Vec3}
    (hcs : HasCompactSupport ψ) (i j : Fin 3) :
    HasCompactSupport (fun z : Spacetime3 ↦ spatialVelGrad ψ z i j) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun _ hz ↦ by
    by_contra hnot
    exact hz (congr_fun (congr_fun (spatialVelGrad_eq_zero_of_notMem_tsupport hnot) i) j)

private lemma spatialDiv_spacetime_eq_sum {ψ : Spacetime3 → Vec3} (z : Spacetime3) :
    spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = ∑ i : Fin 3, spatialVelGrad ψ z i i := by
  rw [spatialDiv_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [spatialVelGrad_apply, gradient_coord_slice_eq_fderiv]

/-- Joint spacetime smoothness of the spatial divergence of a $C^\infty$ spacetime vector field. -/
theorem contDiff_spatialDiv_spacetime {ψ : Spacetime3 → Vec3} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun z : Spacetime3 ↦ spatialDiv (fun x ↦ ψ (x, z.2)) z.1) := by
  rw [show (fun z : Spacetime3 ↦ spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
    fun z ↦ ∑ i : Fin 3, spatialVelGrad ψ z i i from funext spatialDiv_spacetime_eq_sum]
  exact ContDiff.sum fun i _ ↦ contDiff_spatialVelGrad_entry hψ i i

/-- Vanishing of the spatial divergence outside `tsupport ψ`. -/
theorem spatialDiv_spacetime_eq_zero_of_notMem_tsupport {ψ : Spacetime3 → Vec3} {z : Spacetime3}
    (hz : z ∉ tsupport ψ) : spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0 := by
  rw [spatialDiv_spacetime_eq_sum, spatialVelGrad_eq_zero_of_notMem_tsupport hz]; simp

/-- Compact support of the spatial divergence of a compactly supported spacetime vector field. -/
theorem hasCompactSupport_spatialDiv_spacetime {ψ : Spacetime3 → Vec3}
    (hcs : HasCompactSupport ψ) :
    HasCompactSupport (fun z : Spacetime3 ↦ spatialDiv (fun x ↦ ψ (x, z.2)) z.1) :=
  HasCompactSupport.of_support_subset_isCompact hcs fun _ hz ↦ by
    by_contra hnot; exact hz (spatialDiv_spacetime_eq_zero_of_notMem_tsupport hnot)

/-- Continuity of the spatial gradient of a $C^\infty$ scalar function on $\mathbb{R}^3$. -/
theorem continuous_gradient_slice {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (∇ φ) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ (contDiff_gradient_coord hφ j).continuous)

/-- Integrability of the inner product $\langle w, \psi \rangle$ on $B$ when $w$ is locally
integrable on $B$ and $\psi$ is continuous with compact support inside $B$. -/
theorem integrableOn_inner_of_locallyIntegrableOn {B : Set Vec3} {w ψ : Vec3 → Vec3}
    (hw : LocallyIntegrableOn w B volume) (hψ_cont : Continuous ψ)
    (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ B) :
    IntegrableOn (fun x ↦ ⟪w x, ψ x⟫) B volume := by
  have hwK : IntegrableOn w (tsupport ψ) volume := hw.integrableOn_compact_subset hψ_sub hψ_cs
  obtain ⟨C, _, hC⟩ := exists_bound_of_cont_cs hψ_cont hψ_cs
  have hK_int : IntegrableOn (fun x ↦ ⟪w x, ψ x⟫) (tsupport ψ) volume :=
    (hwK.norm.const_mul C).mono' (hwK.aestronglyMeasurable.inner hψ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, mul_comm C]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)))
  have heq : (fun x ↦ ⟪w x, ψ x⟫) = (tsupport ψ).indicator (fun x ↦ ⟪w x, ψ x⟫) := by
    ext x; by_cases hx : x ∈ tsupport ψ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  have hall : Integrable (fun x ↦ ⟪w x, ψ x⟫) volume := by
    rw [heq, integrable_indicator_iff (isClosed_tsupport ψ).measurableSet]; exact hK_int
  exact hall.integrableOn

/-- Set integrals over $s \subseteq t$ agree whenever $f$ vanishes on $t \setminus s$. -/
theorem setIntegral_subset_eq_of_sdiff_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) {f : α → ℝ} (hf : ∀ z ∈ t \ s, f z = 0) :
    ∫ z in s, f z ∂μ = ∫ z in t, f z ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  congr 1; ext z
  by_cases hzs : z ∈ s
  · simp [hzs, hst hzs]
  · by_cases hzt : z ∈ t
    · simp [hzs, hzt, hf z ⟨hzt, hzs⟩]
    · simp [hzs, hzt]

/-- Fubini product integral identity for `B ×ˢ E` with outer integral over `E`. -/
theorem setIntegral_prod_slice {B : Set Vec3} {E : Set ℝ} {F : Spacetime3 → ℝ}
    (hF : IntegrableOn F (B ×ˢ E) volume) :
    IntegrableOn (fun t ↦ ∫ x in B, F (x, t)) E volume ∧
    ∫ t in E, ∫ x in B, F (x, t) = ∫ z in B ×ˢ E, F z := by
  have hprod : (volume : Measure Spacetime3).restrict (B ×ˢ E) =
      (volume.restrict B).prod (volume.restrict E) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hFp : Integrable F ((volume.restrict B).prod (volume.restrict E)) := hprod ▸ hF
  exact ⟨hFp.integral_prod_right, (integral_prod_symm F hFp).symm.trans (by rw [← hprod])⟩

/-- Fubini swap for backward-in-time integrals $\int_E \int_{B \times (t_1, t)} F\,dz\,dt$ on
$(-S, 0)$ (for general lower endpoint $-S$). -/
theorem setIntegral_Ioo_swap {B : Set Vec3} {S : ℝ}
    {E : Set ℝ} (hE : MeasurableSet E) (hE_sub : E ⊆ Ioo (-S) 0) {F : Spacetime3 → ℝ}
    (hF : IntegrableOn F (B ×ˢ Ioo (-S) 0) volume) :
    IntegrableOn (fun t ↦ ∫ z in B ×ˢ Ioo (-S) t, F z) E volume ∧
    ∫ t in E, ∫ z in B ×ˢ Ioo (-S) t, F z =
      ∫ z in B ×ˢ Ioo (-S) 0, volume.real (E ∩ Ioi z.2) * F z := by
  let Q : Set Spacetime3 := B ×ˢ Ioo (-S) 0
  let μQ : Measure Spacetime3 := volume.restrict Q
  let μE : Measure ℝ := volume.restrict E
  have _ : IsFiniteMeasure μE := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hE_sub).trans_lt measure_Ioo_lt_top⟩
  let D : Set (Spacetime3 × ℝ) := {p | p.1.2 < p.2}
  have hD : MeasurableSet D :=
    (isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd).measurableSet
  have hg : Integrable (D.indicator fun p : Spacetime3 × ℝ ↦ F p.1) (μQ.prod μE) :=
    (hF.comp_fst μE).indicator hD
  have hslice_eq : ∀ t ∈ E,
      (∫ z, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μQ) =
        ∫ z in B ×ˢ Ioo (-S) t, F z := by
    intro t ht
    let Ht : Set Spacetime3 := {z | z.2 < t}
    have hHt : MeasurableSet Ht := (isOpen_lt continuous_snd continuous_const).measurableSet
    have hind : (fun z : Spacetime3 ↦ D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t)) =
        Ht.indicator F := by ext z; by_cases hz : z.2 < t <;> simp [D, Ht, hz]
    rw [hind, integral_indicator hHt, Measure.restrict_restrict hHt]
    have hcap : Ht ∩ Q = B ×ˢ Ioo (-S) t := by
      ext z; constructor
      · rintro ⟨h1, hx, h2, _⟩; exact ⟨hx, h2, h1⟩
      · rintro ⟨hx, h2, h1⟩; exact ⟨h1, hx, h2, h1.trans (hE_sub ht).2⟩
    rw [hcap]
  have hinner_eq : ∀ z : Spacetime3,
      (∫ t, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μE) =
        volume.real (E ∩ Ioi z.2) * F z := fun z ↦ by
    have hind : (fun t : ℝ ↦ D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t)) =
        (Ioi z.2).indicator (fun _ ↦ F z) := by ext t; by_cases ht : z.2 < t <;> simp [D, ht]
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      setIntegral_const, smul_eq_mul, inter_comm]
  have hae : (fun t ↦ ∫ z, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μQ) =ᵐ[μE]
      fun t ↦ ∫ z in B ×ˢ Ioo (-S) t, F z :=
    (ae_restrict_mem hE).mono fun t ht ↦ hslice_eq t ht
  refine ⟨hg.integral_prod_right.congr hae, ?_⟩
  calc ∫ t in E, ∫ z in B ×ˢ Ioo (-S) t, F z
      = ∫ t, ∫ z, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μQ ∂μE :=
          integral_congr_ae hae.symm
    _ = ∫ p, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) p ∂(μQ.prod μE) :=
          (integral_prod_symm _ hg).symm
    _ = ∫ z, ∫ t, D.indicator (fun p : Spacetime3 × ℝ ↦ F p.1) (z, t) ∂μE ∂μQ :=
          integral_prod _ hg
    _ = ∫ z in Q, volume.real (E ∩ Ioi z.2) * F z :=
          integral_congr_ae (Eventually.of_forall hinner_eq)

/-- Measurability of the tail-volume weight $z \mapsto |E \cap (z.2, \infty)|$ for
$E \subseteq (-S, 0)$. -/
theorem measurable_tail_vol {S : ℝ} {E : Set ℝ} (hE_sub : E ⊆ Ioo (-S) 0) :
    Measurable (fun z : Spacetime3 ↦ volume.real (E ∩ Ioi z.2)) := by
  have hanti : Antitone (fun s : ℝ ↦ volume.real (E ∩ Ioi s)) := by
    intro s₁ s₂ hs
    have hfin : volume (E ∩ Ioi s₁) ≠ ⊤ :=
      ((measure_mono (inter_subset_left.trans hE_sub)).trans_lt measure_Ioo_lt_top).ne
    exact measureReal_mono (inter_subset_inter_right E (Ioi_subset_Ioi hs)) hfin
  exact hanti.measurable.comp continuous_snd.measurable

/-- Pointwise bound $|E \cap (z.2, \infty)| \le |(-S, 0)|$ for $E \subseteq (-S, 0)$. -/
theorem tail_vol_le {S : ℝ} {E : Set ℝ} (hE_sub : E ⊆ Ioo (-S) 0) (z : Spacetime3) :
    volume.real (E ∩ Ioi z.2) ≤ volume.real (Ioo (-S) 0) :=
  measureReal_mono (inter_subset_left.trans hE_sub) measure_Ioo_lt_top.ne

/-! ### Strong $L^3$ pairing convergence engines on finite-measure spacetime sets -/

/-- Weighted linear pairing convergence $\iint_Q \langle w_k, W \rangle \to
\iint_Q \langle v, W \rangle$ from strong $L^3(Q)$ convergence for bounded measurable $W$. -/
theorem tendsto_weighted_inner_cyl {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : ℕ → Spacetime3 → Vec3} {v W : Spacetime3 → Vec3} {B : ℝ} (hB : 0 ≤ B)
    (hW_m : AEStronglyMeasurable W (volume.restrict Q)) (hW_bd : ∀ z, ‖W z‖ ≤ B)
    (hv_m : AEStronglyMeasurable v (volume.restrict Q))
    (hv_3 : IntegrableOn (fun z ↦ ‖v z‖ ^ 3) Q volume)
    (hw_ev : ∀ᶠ k in atTop, AEStronglyMeasurable (w k) (volume.restrict Q) ∧
      IntegrableOn (fun z ↦ ‖w k z‖ ^ 3) Q volume)
    (hl3 : Tendsto (fun k ↦ ∫ z in Q, ‖w k z - v z‖ ^ 3) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z in Q, ⟪w k z, W z⟫) atTop (𝓝 (∫ z in Q, ⟪v z, W z⟫)) := by
  have h1_of_3 : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f (volume.restrict Q) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume →
      IntegrableOn (fun z ↦ ⟪f z, W z⟫) Q volume := by
    intro f hf_m hf_3
    have hf1 := integrableOn_of_cube hQ_fin hf_m hf_3
    exact (hf1.norm.const_mul B).mono' (hf_m.inner hW_m) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, mul_comm B]
      exact (abs_real_inner_le_norm (f z) (W z)).trans
        (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _)))
  have hvw_int := h1_of_3 hv_m hv_3
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by linarith
  have hQ_nn : 0 ≤ volume.real Q := measureReal_nonneg
  let r : ℝ := ε / (2 * B' * (volume.real Q + 1))
  have hr_pos : 0 < r := by positivity
  have hl3_ev := (tendsto_order.mp hl3).2 (r ^ 2 * ε / (2 * B')) (by positivity)
  refine (hw_ev.and hl3_ev).mono fun k ⟨⟨hwk_m, hwk_3⟩, hl3_lt⟩ ↦ ?_
  have hwkw_int := h1_of_3 hwk_m hwk_3
  have hdiff_3 : IntegrableOn (fun z ↦ ‖w k z - v z‖ ^ 3) Q volume :=
    ((hwk_3.add hv_3).const_mul 8).mono' ((hwk_m.sub hv_m).norm.pow 3)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]; exact norm_sub_cube_le _ _)
  rw [Real.dist_eq, ← integral_sub hwkw_int hvw_int]
  have hc_int : IntegrableOn (fun _ : Spacetime3 ↦ r) Q volume :=
    integrableOn_const (C := r) (hs := hQ_fin.ne)
  have hdom : IntegrableOn (fun z ↦ B' * (r + (r ^ 2)⁻¹ * ‖w k z - v z‖ ^ 3)) Q volume :=
    (hc_int.add (hdiff_3.const_mul (r ^ 2)⁻¹)).const_mul B'
  have hpt : ∀ z : Spacetime3, ‖⟪w k z, W z⟫ - ⟪v z, W z⟫‖ ≤
      B' * (r + (r ^ 2)⁻¹ * ‖w k z - v z‖ ^ 3) := fun z ↦ by
    rw [Real.norm_eq_abs, ← inner_sub_left]
    calc |⟪w k z - v z, W z⟫|
        ≤ ‖w k z - v z‖ * ‖W z‖ := abs_real_inner_le_norm _ _
      _ ≤ (r + (r ^ 2)⁻¹ * ‖w k z - v z‖ ^ 3) * B' :=
          mul_le_mul (le_add_cube (norm_nonneg _) hr_pos)
            ((hW_bd z).trans (by dsimp [B']; linarith)) (norm_nonneg _) (by positivity)
      _ = B' * (r + (r ^ 2)⁻¹ * ‖w k z - v z‖ ^ 3) := mul_comm _ _
  have hbd : |∫ z in Q, (⟪w k z, W z⟫ - ⟪v z, W z⟫)| ≤
      B' * (volume.real Q * r + (r ^ 2)⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hwkw_int.sub hvw_int).norm hdom hpt).trans_eq ?_)
    rw [integral_const_mul, integral_add hc_int (hdiff_3.const_mul (r ^ 2)⁻¹),
      setIntegral_const, smul_eq_mul, integral_const_mul]
  have hpos : 0 < volume.real Q + 1 := by linarith
  have h1 : B' * (volume.real Q * r) ≤ ε / 2 := by
    dsimp [r]
    rw [show B' * (volume.real Q * (ε / (2 * B' * (volume.real Q + 1)))) =
      (ε / 2) * (volume.real Q / (volume.real Q + 1)) by field_simp [hB'_pos.ne', hpos.ne']]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith))
      (half_pos hε).le).trans_eq (mul_one _)
  have h2 : B' * ((r ^ 2)⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3) < ε / 2 := by
    calc B' * ((r ^ 2)⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3)
        < B' * ((r ^ 2)⁻¹ * (r ^ 2 * ε / (2 * B'))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hl3_lt (by positivity)) hB'_pos
      _ = ε / 2 := by field_simp [hB'_pos.ne', hr_pos.ne']
  linarith [hbd, mul_add B' (volume.real Q * r) ((r ^ 2)⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3)]

/-- Strong-$L^3$ quadratic-error pairing convergence on a finite-measure set $Q$: if
$|f_k(z) - g(z)| \le B \|w_k(z) - v(z)\| (\|w_k(z)\| + \|v(z)\|)$, $w_k \to v$ strongly in
$L^3(Q)$, and $\iint_Q \|w_k\|^3 \le K$, then $\iint_Q f_k \to \iint_Q g$. -/
theorem tendsto_quadratic_error_cyl {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : ℕ → Spacetime3 → Vec3} {v : Spacetime3 → Vec3} {f : ℕ → Spacetime3 → ℝ}
    {g : Spacetime3 → ℝ} {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hv_m : AEStronglyMeasurable v (volume.restrict Q))
    (hv_3 : IntegrableOn (fun z ↦ ‖v z‖ ^ 3) Q volume)
    (hw_ev : ∀ᶠ k in atTop, AEStronglyMeasurable (w k) (volume.restrict Q) ∧
      IntegrableOn (fun z ↦ ‖w k z‖ ^ 3) Q volume ∧ (∫ z in Q, ‖w k z‖ ^ 3) ≤ K)
    (hl3 : Tendsto (fun k ↦ ∫ z in Q, ‖w k z - v z‖ ^ 3) atTop (𝓝 0))
    (hg_int : IntegrableOn g Q volume)
    (hf_int : ∀ᶠ k in atTop, IntegrableOn (f k) Q volume)
    (hdiff_bd : ∀ k z, |f k z - g z| ≤ B * (‖w k z - v z‖ * (‖w k z‖ + ‖v z‖))) :
    Tendsto (fun k ↦ ∫ z in Q, f k z) atTop (𝓝 (∫ z in Q, g z)) := by
  have hv2 := integrableOn_norm_sq_of_cube_of_lt_top hQ_fin hv_m hv_3
  have hQ_nn : 0 ≤ volume.real Q := measureReal_nonneg
  have hl2 : Tendsto (fun k ↦ ∫ z in Q, ‖w k z - v z‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r : ℝ := Real.sqrt (ε / (2 * (volume.real Q + 1)))
    have hr_pos : 0 < r := by positivity
    have hl3_ev := (tendsto_order.mp hl3).2 (r * ε / 2) (by positivity)
    refine (hw_ev.and hl3_ev).mono fun k ⟨⟨hwk_m, hwk_3, _⟩, hl3_lt⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _))]
    have hdiff_3 : IntegrableOn (fun z ↦ ‖w k z - v z‖ ^ 3) Q volume :=
      ((hwk_3.add hv_3).const_mul 8).mono' ((hwk_m.sub hv_m).norm.pow 3)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]; exact norm_sub_cube_le _ _)
    have hdiff_2 : IntegrableOn (fun z ↦ ‖w k z - v z‖ ^ 2) Q volume :=
      (integrableOn_norm_sq_of_cube_of_lt_top hQ_fin (hwk_m.sub hv_m) hdiff_3).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hc_int : IntegrableOn (fun _ : Spacetime3 ↦ r ^ 2) Q volume :=
      integrableOn_const (C := r ^ 2) (hs := hQ_fin.ne)
    have hdom : IntegrableOn (fun z ↦ r ^ 2 + r⁻¹ * ‖w k z - v z‖ ^ 3) Q volume :=
      hc_int.add (hdiff_3.const_mul r⁻¹)
    have hle : (∫ z in Q, ‖w k z - v z‖ ^ 2) ≤
        volume.real Q * r ^ 2 + r⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3 := by
      refine (integral_mono hdiff_2 hdom fun z ↦ ?_).trans_eq ?_
      · by_cases h : ‖w k z - v z‖ ≤ r
        · linarith [sq_le_sq' (by linarith [norm_nonneg (w k z - v z)]) h,
            mul_nonneg (inv_nonneg.mpr hr_pos.le) (pow_nonneg (norm_nonneg (w k z - v z)) 3)]
        · push Not at h
          have h1 : 1 ≤ r⁻¹ * ‖w k z - v z‖ := by
            rw [inv_mul_eq_div, one_le_div hr_pos]; exact h.le
          have h2 : ‖w k z - v z‖ ^ 2 ≤ r⁻¹ * ‖w k z - v z‖ ^ 3 := by
            calc ‖w k z - v z‖ ^ 2 = ‖w k z - v z‖ ^ 2 * 1 := (mul_one _).symm
              _ ≤ ‖w k z - v z‖ ^ 2 * (r⁻¹ * ‖w k z - v z‖) :=
                  mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
              _ = r⁻¹ * ‖w k z - v z‖ ^ 3 := by ring
          linarith [sq_nonneg r]
      · rw [integral_add hc_int (hdiff_3.const_mul r⁻¹), setIntegral_const, smul_eq_mul,
          integral_const_mul]
    have hpos : 0 < volume.real Q + 1 := by linarith
    have h1 : volume.real Q * r ^ 2 ≤ ε / 2 := by
      have hr2 : r ^ 2 = ε / (2 * (volume.real Q + 1)) := Real.sq_sqrt (by positivity)
      rw [hr2, show volume.real Q * (ε / (2 * (volume.real Q + 1))) =
        (ε / 2) * (volume.real Q / (volume.real Q + 1)) by field_simp [hpos.ne']]
      exact (mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith))
        (half_pos hε).le).trans_eq (mul_one _)
    have h2 : r⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3 < ε / 2 := by
      calc r⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3
          < r⁻¹ * (r * ε / 2) := mul_lt_mul_of_pos_left hl3_lt (inv_pos.mpr hr_pos)
        _ = ε / 2 := by field_simp [hr_pos.ne']
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C2 : ℝ := volume.real Q + (volume.real Q + K) + (∫ z in Q, ‖v z‖ ^ 2) + 1
  have hC2_pos : 0 < C2 := by
    have : 0 ≤ ∫ z in Q, ‖v z‖ ^ 2 :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    dsimp [C2]; linarith
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by linarith
  let δ : ℝ := ε / (2 * B' * C2)
  have hδ : 0 < δ := by positivity
  have hl2_ev := (tendsto_order.mp hl2).2 (ε * δ / (4 * B')) (by positivity)
  refine (hw_ev.and (hf_int.and hl2_ev)).mono fun k ⟨⟨hwk_m, hwk_3, hwk_le⟩, hfk_int, hl2_lt⟩ ↦ ?_
  have hwk_2 := integrableOn_norm_sq_of_cube_of_lt_top hQ_fin hwk_m hwk_3
  have hwk_2_le : ∫ z in Q, ‖w k z‖ ^ 2 ≤ volume.real Q + K := by
    have h1 := integrableOn_const (C := (1 : ℝ)) (hs := hQ_fin.ne)
    have hsum_int : IntegrableOn (fun z ↦ (1 : ℝ) + ‖w k z‖ ^ 3) Q volume := h1.add hwk_3
    have h2 := integral_mono hwk_2 hsum_int fun z ↦ by
      have hnn : 0 ≤ ‖w k z‖ := norm_nonneg _
      by_cases h : ‖w k z‖ ≤ 1
      · linarith [sq_le_sq' (by linarith) h, pow_nonneg hnn 3]
      · push Not at h
        have : ‖w k z‖ ^ 2 ≤ ‖w k z‖ ^ 3 := by nlinarith [sq_nonneg ‖w k z‖]
        linarith
    rw [integral_add h1 hwk_3, setIntegral_const, smul_eq_mul, mul_one] at h2
    linarith
  have hdiff_2 : IntegrableOn (fun z ↦ ‖w k z - v z‖ ^ 2) Q volume :=
    ((hwk_2.add hv2).const_mul 2).mono' ((hwk_m.sub hv_m).norm.pow 2)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        have htri : ‖w k z - v z‖ ≤ ‖w k z‖ + ‖v z‖ := norm_sub_le _ _
        have hsq : ‖w k z - v z‖ ^ 2 ≤ (‖w k z‖ + ‖v z‖) ^ 2 := by
          have hlo : -(‖w k z‖ + ‖v z‖) ≤ ‖w k z - v z‖ := by
            linarith [norm_nonneg (w k z - v z), norm_nonneg (w k z), norm_nonneg (v z)]
          exact sq_le_sq' hlo htri
        nlinarith [sq_nonneg (‖w k z‖ - ‖v z‖)])
  have h12_int : IntegrableOn (fun z ↦ δ * ‖w k z‖ ^ 2 + δ * ‖v z‖ ^ 2) Q volume :=
    (hwk_2.const_mul δ).add (hv2.const_mul δ)
  have h3_int : IntegrableOn (fun z ↦ 2 * δ⁻¹ * ‖w k z - v z‖ ^ 2) Q volume :=
    hdiff_2.const_mul (2 * δ⁻¹)
  have hdom : IntegrableOn
      (fun z ↦ B' * (δ * ‖w k z‖ ^ 2 + δ * ‖v z‖ ^ 2 + 2 * δ⁻¹ * ‖w k z - v z‖ ^ 2)) Q volume :=
    (h12_int.add h3_int).const_mul B'
  rw [Real.dist_eq, ← integral_sub hfk_int hg_int]
  have hpt : ∀ z : Spacetime3, ‖f k z - g z‖ ≤
      B' * (δ * ‖w k z‖ ^ 2 + δ * ‖v z‖ ^ 2 + 2 * δ⁻¹ * ‖w k z - v z‖ ^ 2) := fun z ↦ by
    rw [Real.norm_eq_abs]
    have hmul_ab : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ δ * b ^ 2 + δ⁻¹ * a ^ 2 := by
      intro a b ha hb
      by_cases h : a ≤ δ * b
      · linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (sq_nonneg a),
          show a * b ≤ δ * b ^ 2 by nlinarith]
      · push Not at h
        have h1 : b ≤ δ⁻¹ * a := by rw [inv_mul_eq_div, le_div_iff₀' hδ]; linarith
        have h2 : a * b ≤ δ⁻¹ * a ^ 2 := (mul_le_mul_of_nonneg_left h1 ha).trans_eq (by ring)
        linarith [mul_nonneg hδ.le (sq_nonneg b)]
    have h1 := hmul_ab ‖w k z - v z‖ ‖w k z‖ (norm_nonneg _) (norm_nonneg _)
    have h2 := hmul_ab ‖w k z - v z‖ ‖v z‖ (norm_nonneg _) (norm_nonneg _)
    exact (hdiff_bd k z).trans (mul_le_mul (by dsimp [B']; linarith) (by linarith) (by positivity)
      hB'_pos.le)
  have hbd : |∫ z in Q, (f k z - g z)| ≤
      B' * (δ * (∫ z in Q, ‖w k z‖ ^ 2) + δ * (∫ z in Q, ‖v z‖ ^ 2) +
        2 * δ⁻¹ * (∫ z in Q, ‖w k z - v z‖ ^ 2)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hfk_int.sub hg_int).norm hdom hpt).trans_eq ?_)
    rw [integral_const_mul, integral_add h12_int h3_int,
      integral_add (hwk_2.const_mul δ) (hv2.const_mul δ),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have ht1 : B' * (δ * (∫ z in Q, ‖w k z‖ ^ 2) + δ * (∫ z in Q, ‖v z‖ ^ 2)) ≤ ε / 2 := by
    have hsum : (∫ z in Q, ‖w k z‖ ^ 2) + (∫ z in Q, ‖v z‖ ^ 2) ≤ C2 := by dsimp [C2]; linarith
    calc B' * (δ * (∫ z in Q, ‖w k z‖ ^ 2) + δ * (∫ z in Q, ‖v z‖ ^ 2))
        = B' * δ * ((∫ z in Q, ‖w k z‖ ^ 2) + (∫ z in Q, ‖v z‖ ^ 2)) := by ring
      _ ≤ B' * δ * C2 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp [hB'_pos.ne', hC2_pos.ne']
  have ht2 : B' * (2 * δ⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 2) < ε / 2 := by
    calc B' * (2 * δ⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 2)
        = (2 * B' * δ⁻¹) * ∫ z in Q, ‖w k z - v z‖ ^ 2 := by ring
      _ < (2 * B' * δ⁻¹) * (ε * δ / (4 * B')) := mul_lt_mul_of_pos_left hl2_lt (by positivity)
      _ = ε / 2 := by field_simp [hB'_pos.ne', hδ.ne']; ring
  linarith [hbd, ht1, ht2]

/-- Weighted cubic-advection convergence $\iint_Q \langle w_k, W \rangle \|w_k\|^2 \to
\iint_Q \langle v, W \rangle \|v\|^2$ from strong $L^3(Q)$ convergence. -/
theorem tendsto_weighted_inner_norm_sq_cyl {Q : Set Spacetime3} (hQ_meas : MeasurableSet Q)
    {w : ℕ → Spacetime3 → Vec3} {v : Spacetime3 → Vec3} {W : Spacetime3 → Vec3}
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hW_m : AEStronglyMeasurable W (volume.restrict Q)) (hW_bd : ∀ z, ‖W z‖ ≤ B)
    (hv_m : AEStronglyMeasurable v (volume.restrict Q))
    (hv_3 : IntegrableOn (fun z ↦ ‖v z‖ ^ 3) Q volume)
    (hw_ev : ∀ᶠ k in atTop, AEStronglyMeasurable (w k) (volume.restrict Q) ∧
      IntegrableOn (fun z ↦ ‖w k z‖ ^ 3) Q volume ∧ (∫ z in Q, ‖w k z‖ ^ 3) ≤ K)
    (hl3 : Tendsto (fun k ↦ ∫ z in Q, ‖w k z - v z‖ ^ 3) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ z in Q, ⟪w k z, W z⟫ * ‖w k z‖ ^ 2) atTop
      (𝓝 (∫ z in Q, ⟪v z, W z⟫ * ‖v z‖ ^ 2)) := by
  have hcubic : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f (volume.restrict Q) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume →
      IntegrableOn (fun z ↦ ⟪f z, W z⟫ * ‖f z‖ ^ 2) Q volume := by
    intro f hf_m hf_3
    exact (hf_3.const_mul B).mono' ((hf_m.inner hW_m).mul (hf_m.norm.pow 2))
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f z‖)]
        exact (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _))) (sq_nonneg _)).trans_eq (by ring))
  have hvw_int := hcubic hv_m hv_3
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by linarith
  let C3 : ℝ := K + (∫ z in Q, ‖v z‖ ^ 3) + 1
  have hC3_pos : 0 < C3 := by
    have : 0 ≤ ∫ z in Q, ‖v z‖ ^ 3 :=
      setIntegral_nonneg hQ_meas fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
    dsimp [C3]; linarith
  let δ : ℝ := ε / (4 * B' * C3)
  have hδ : 0 < δ := by positivity
  have hl3_ev := (tendsto_order.mp hl3).2 (ε * δ ^ 2 / (8 * B')) (by positivity)
  refine (hw_ev.and hl3_ev).mono fun k ⟨⟨hwk_m, hwk_3, hwk_le⟩, hl3_lt⟩ ↦ ?_
  have hwk_int := hcubic hwk_m hwk_3
  have hdiff_3 : IntegrableOn (fun z ↦ ‖w k z - v z‖ ^ 3) Q volume :=
    ((hwk_3.add hv_3).const_mul 8).mono' ((hwk_m.sub hv_m).norm.pow 3)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]; exact norm_sub_cube_le _ _)
  have h12_int : IntegrableOn (fun z ↦ δ * ‖w k z‖ ^ 3 + δ * ‖v z‖ ^ 3) Q volume :=
    (hwk_3.const_mul δ).add (hv_3.const_mul δ)
  have h3_int : IntegrableOn (fun z ↦ 2 * (δ ^ 2)⁻¹ * ‖w k z - v z‖ ^ 3) Q volume :=
    hdiff_3.const_mul (2 * (δ ^ 2)⁻¹)
  have hdom : IntegrableOn (fun z ↦
      2 * B' * (δ * ‖w k z‖ ^ 3 + δ * ‖v z‖ ^ 3 + 2 * (δ ^ 2)⁻¹ * ‖w k z - v z‖ ^ 3))
      Q volume :=
    (h12_int.add h3_int).const_mul (2 * B')
  rw [Real.dist_eq, ← integral_sub hwk_int hvw_int]
  have hpt : ∀ z : Spacetime3,
      ‖⟪w k z, W z⟫ * ‖w k z‖ ^ 2 - ⟪v z, W z⟫ * ‖v z‖ ^ 2‖ ≤
      2 * B' * (δ * ‖w k z‖ ^ 3 + δ * ‖v z‖ ^ 3 + 2 * (δ ^ 2)⁻¹ * ‖w k z - v z‖ ^ 3) :=
    fun z ↦ by
      rw [Real.norm_eq_abs]
      have hsplit : ⟪w k z, W z⟫ * ‖w k z‖ ^ 2 - ⟪v z, W z⟫ * ‖v z‖ ^ 2 =
          ⟪w k z - v z, W z⟫ * ‖w k z‖ ^ 2 + ⟪v z, W z⟫ * (‖w k z‖ ^ 2 - ‖v z‖ ^ 2) := by
        rw [inner_sub_left]; ring
      have hW_le : ‖W z‖ ≤ B' := (hW_bd z).trans (by dsimp [B']; linarith)
      have hfac : |‖w k z‖ ^ 2 - ‖v z‖ ^ 2| ≤ ‖w k z - v z‖ * (‖w k z‖ + ‖v z‖) := by
        rw [show ‖w k z‖ ^ 2 - ‖v z‖ ^ 2 = (‖w k z‖ - ‖v z‖) * (‖w k z‖ + ‖v z‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hcub : |⟪w k z, W z⟫ * ‖w k z‖ ^ 2 - ⟪v z, W z⟫ * ‖v z‖ ^ 2| ≤
          2 * B' * (‖w k z - v z‖ * ‖w k z‖ ^ 2 + ‖w k z - v z‖ * ‖v z‖ ^ 2) := by
        rw [hsplit]
        have ha1 := (abs_real_inner_le_norm (w k z - v z) (W z)).trans
          (mul_le_mul_of_nonneg_left hW_le (norm_nonneg _))
        have ha2 := (abs_real_inner_le_norm (v z) (W z)).trans
          (mul_le_mul_of_nonneg_left hW_le (norm_nonneg _))
        calc |⟪w k z - v z, W z⟫ * ‖w k z‖ ^ 2 + ⟪v z, W z⟫ * (‖w k z‖ ^ 2 - ‖v z‖ ^ 2)|
            ≤ |⟪w k z - v z, W z⟫ * ‖w k z‖ ^ 2| + |⟪v z, W z⟫ * (‖w k z‖ ^ 2 - ‖v z‖ ^ 2)| :=
              abs_add_le _ _
          _ = |⟪w k z - v z, W z⟫| * ‖w k z‖ ^ 2 + |⟪v z, W z⟫| * |‖w k z‖ ^ 2 - ‖v z‖ ^ 2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w k z‖)]
          _ ≤ (‖w k z - v z‖ * B') * ‖w k z‖ ^ 2 +
              (‖v z‖ * B') * (‖w k z - v z‖ * (‖w k z‖ + ‖v z‖)) :=
              add_le_add (mul_le_mul_of_nonneg_right ha1 (sq_nonneg _))
                (mul_le_mul ha2 hfac (abs_nonneg _) (by positivity))
          _ = B' * ‖w k z - v z‖ * (‖w k z‖ ^ 2 + ‖v z‖ * (‖w k z‖ + ‖v z‖)) := by ring
          _ ≤ B' * ‖w k z - v z‖ * (2 * (‖w k z‖ ^ 2 + ‖v z‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w k z‖ - ‖v z‖)]) (by positivity)
          _ = 2 * B' * (‖w k z - v z‖ * ‖w k z‖ ^ 2 + ‖w k z - v z‖ * ‖v z‖ ^ 2) := by ring
      have hmul_cube : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ^ 2 ≤ δ * b ^ 3 + (δ ^ 2)⁻¹ * a ^ 3 := by
        intro a b ha hb
        by_cases h : a ≤ δ * b
        · linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg δ)) (pow_nonneg ha 3),
            show a * b ^ 2 ≤ δ * b ^ 3 by nlinarith [sq_nonneg b]]
        · push Not at h
          have h1 : b ≤ δ⁻¹ * a := by rw [inv_mul_eq_div, le_div_iff₀' hδ]; linarith
          have hlo : -(δ⁻¹ * a) ≤ b := by linarith [mul_nonneg (inv_nonneg.mpr hδ.le) ha]
          have h2 : b ^ 2 ≤ (δ⁻¹ * a) ^ 2 := sq_le_sq' hlo h1
          have h3 : a * b ^ 2 ≤ (δ ^ 2)⁻¹ * a ^ 3 :=
            (mul_le_mul_of_nonneg_left h2 ha).trans_eq (by rw [mul_pow, inv_pow]; ring)
          linarith [mul_nonneg hδ.le (pow_nonneg hb 3)]
      have h1 := hmul_cube (‖w k z - v z‖) (‖w k z‖) (norm_nonneg _) (norm_nonneg _)
      have h2 := hmul_cube (‖w k z - v z‖) (‖v z‖) (norm_nonneg _) (norm_nonneg _)
      exact hcub.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hbd : |∫ z in Q, (⟪w k z, W z⟫ * ‖w k z‖ ^ 2 - ⟪v z, W z⟫ * ‖v z‖ ^ 2)| ≤
      2 * B' * (δ * (∫ z in Q, ‖w k z‖ ^ 3) + δ * (∫ z in Q, ‖v z‖ ^ 3) +
        2 * (δ ^ 2)⁻¹ * (∫ z in Q, ‖w k z - v z‖ ^ 3)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hwk_int.sub hvw_int).norm hdom hpt).trans_eq ?_)
    rw [integral_const_mul, integral_add h12_int h3_int,
      integral_add (hwk_3.const_mul δ) (hv_3.const_mul δ),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have ht1 : 2 * B' * (δ * (∫ z in Q, ‖w k z‖ ^ 3) + δ * (∫ z in Q, ‖v z‖ ^ 3)) ≤ ε / 2 := by
    have hsum : (∫ z in Q, ‖w k z‖ ^ 3) + (∫ z in Q, ‖v z‖ ^ 3) ≤ C3 := by dsimp [C3]; linarith
    calc 2 * B' * (δ * (∫ z in Q, ‖w k z‖ ^ 3) + δ * (∫ z in Q, ‖v z‖ ^ 3))
        = 2 * B' * δ * ((∫ z in Q, ‖w k z‖ ^ 3) + (∫ z in Q, ‖v z‖ ^ 3)) := by ring
      _ ≤ 2 * B' * δ * C3 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp [hB'_pos.ne', hC3_pos.ne']; ring
  have ht2 : 2 * B' * (2 * (δ ^ 2)⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3) < ε / 2 := by
    calc 2 * B' * (2 * (δ ^ 2)⁻¹ * ∫ z in Q, ‖w k z - v z‖ ^ 3)
        = (4 * B' * (δ ^ 2)⁻¹) * ∫ z in Q, ‖w k z - v z‖ ^ 3 := by ring
      _ < (4 * B' * (δ ^ 2)⁻¹) * (ε * δ ^ 2 / (8 * B')) :=
          mul_lt_mul_of_pos_left hl3_lt (by positivity)
      _ = ε / 2 := by field_simp [hB'_pos.ne', hδ.ne']; ring
  linarith [hbd, ht1, ht2]

/-! ### Integrability of momentum and local energy terms and weighted local energy split -/

/-- Integrability on $Q$ of the four terms in the distributional Navier–Stokes momentum pairing
for $(w, G, p)$ against a smooth compactly supported test field $\psi$. -/
theorem integrableOn_momentum_terms {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {p : Spacetime3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict Q))
    (hw_3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 3) Q volume)
    (hG_m : AEStronglyMeasurable G (volume.restrict Q))
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume)
    (hp_m : AEStronglyMeasurable p (volume.restrict Q))
    (hp_int : IntegrableOn (fun z ↦ |p z| ^ (3 / 2 : ℝ)) Q volume)
    {ψ : Spacetime3 → Vec3} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    IntegrableOn (fun z ↦ -⟪w z, timeDerivSpacetime ψ z⟫) Q volume ∧
    IntegrableOn (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z)) Q volume ∧
    IntegrableOn (fun z ↦ convPairing (w z) (spatialVelGrad ψ z)) Q volume ∧
    IntegrableOn (fun z ↦ p z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) Q volume := by
  have hw1 := integrableOn_of_cube hQ_fin hw_m hw_3
  have hw2 := integrableOn_norm_sq_of_cube_of_lt_top hQ_fin hw_m hw_3
  have hdt_cd := contDiff_deriv_time hψ_cd
  obtain ⟨Bdt, _, hBdt⟩ := exists_bound_of_cont_cs hdt_cd.continuous
    (hasCompactSupport_deriv_time hψ_cs)
  have ht1 : IntegrableOn (fun z ↦ -⟪w z, timeDerivSpacetime ψ z⟫) Q volume := by
    refine ((hw1.norm.const_mul Bdt).mono' (hw_m.inner hdt_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)).neg
    rw [Real.norm_eq_abs, mul_comm Bdt]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBdt z) (norm_nonneg _))
  have ht2 : IntegrableOn (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z)) Q volume := by
    rw [show (fun z ↦ velGradPairing (G z) (spatialVelGrad ψ z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, G z i j * spatialVelGrad ψ z i j from
      funext fun _ ↦ velGradPairing_apply _ _]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (memLp_velGrad_entry_restrict hG_m hG_int i j).integrable_mul
        (memLp_of_cont_cs_restrict hQ_fin (p := 2)
          (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
          (hasCompactSupport_spatialVelGrad_entry hψ_cs i j))
  have ht3 : IntegrableOn (fun z ↦ convPairing (w z) (spatialVelGrad ψ z)) Q volume := by
    rw [show (fun z ↦ convPairing (w z) (spatialVelGrad ψ z)) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, w z i * w z j * spatialVelGrad ψ z i j from
      funext fun _ ↦ convPairing_apply _ _]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    obtain ⟨Bij, _, hBij⟩ := exists_bound_of_cont_cs
      (contDiff_spatialVelGrad_entry hψ_cd i j).continuous
      (hasCompactSupport_spatialVelGrad_entry hψ_cs i j)
    refine (hw2.const_mul Bij).mono'
      ((((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m).mul
        ((proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_m)).mul
        (contDiff_spatialVelGrad_entry hψ_cd i j).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hsq : |w z i| * |w z j| ≤ ‖w z‖ ^ 2 := by
      rw [sq]; exact mul_le_mul (by simpa using PiLp.norm_apply_le (w z) i)
        (by simpa using PiLp.norm_apply_le (w z) j) (abs_nonneg _) (norm_nonneg _)
    exact (mul_le_mul hsq (by simpa using hBij z) (abs_nonneg _) (sq_nonneg _)).trans_eq
      (mul_comm _ Bij)
  have ht4 : IntegrableOn (fun z ↦ p z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) Q volume := by
    have hp_lp : MemLp p (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict Q) :=
      (integrable_norm_rpow_iff hp_m (by positivity) ENNReal.ofReal_ne_top).mp <| by
        simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.norm_eq_abs]
          using hp_int.integrable
    exact PaperLib.Analysis.Normed.Lp.integrable_mul_of_memLp_holderConjugate
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
        Real.HolderConjugate (3 / 2 : ℝ) 3) hp_lp
      (memLp_of_cont_cs_restrict hQ_fin (contDiff_spatialDiv_spacetime hψ_cd).continuous
        (hasCompactSupport_spatialDiv_spacetime hψ_cs))
  exact ⟨ht1, ht2, ht3, ht4⟩

/-- Integrability on $Q$ of the five terms appearing in the CKN local energy inequality for
$(w, G, p)$ with smooth compactly supported cutoff $\varphi$. -/
theorem integrableOn_localEnergy_pieces {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {p : Spacetime3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict Q))
    (hw_3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 3) Q volume)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume)
    (hp_m : AEStronglyMeasurable p (volume.restrict Q))
    (hp_int : IntegrableOn (fun z ↦ |p z| ^ (3 / 2 : ℝ)) Q volume)
    {φ : Spacetime3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * φ z) Q volume ∧
    IntegrableOn (fun z ↦ velGradNormSq (G z) * φ z) Q volume ∧
    IntegrableOn (fun z ↦ ‖w z‖ ^ 2 *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) Q volume ∧
    IntegrableOn (fun z ↦ ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) Q volume ∧
    IntegrableOn (fun z ↦ p z * ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) Q volume := by
  have hw2 := integrableOn_norm_sq_of_cube_of_lt_top hQ_fin hw_m hw_3
  obtain ⟨Cφ, _, hCφ⟩ := exists_bound_of_cont_cs hφ_cd.continuous hφ_cs
  have h1 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * φ z) Q volume :=
    (hw2.const_mul Cφ).mono' ((hw_m.norm.pow 2).mul hφ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w z‖), mul_comm Cφ]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCφ z)
          (sq_nonneg _))
  have h2 : IntegrableOn (fun z ↦ velGradNormSq (G z) * φ z) Q volume :=
    (hG_int.const_mul Cφ).mono'
      (hG_int.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (velGradNormSq_nonneg _), mul_comm Cφ]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hCφ z)
          (velGradNormSq_nonneg _))
  have hdt_cd := contDiff_deriv_time hφ_cd
  have hlap_cd := contDiff_spatialLaplacian hφ_cd
  obtain ⟨Cdt, _, hCdt⟩ := exists_bound_of_cont_cs (hdt_cd.continuous.add hlap_cd.continuous)
    ((hasCompactSupport_deriv_time hφ_cs).add (hasCompactSupport_spatialLaplacian hφ_cs))
  have h3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) Q volume :=
    (hw2.const_mul Cdt).mono'
      ((hw_m.norm.pow 2).mul (hdt_cd.continuous.add hlap_cd.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w z‖), mul_comm Cdt]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Pi.add_apply, Real.norm_eq_abs] using hCdt z) (sq_nonneg _))
  have hg_cont := continuous_spatialGrad hφ_cd
  obtain ⟨Cg, _, hCg⟩ := exists_bound_of_cont_cs hg_cont (hasCompactSupport_spatialGrad hφ_cs)
  have h4 : IntegrableOn (fun z ↦ ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) Q volume :=
    (hw_3.const_mul Cg).mono' ((hw_m.inner hg_cont.aestronglyMeasurable).mul (hw_m.norm.pow 2))
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w z‖)]
        exact (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hCg z) (norm_nonneg _))) (sq_nonneg _)).trans_eq (by ring))
  have hwg_lp3 : MemLp (fun z ↦ ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) (ENNReal.ofReal (3 : ℝ))
      (volume.restrict Q) :=
    (integrable_norm_rpow_iff (hw_m.inner hg_cont.aestronglyMeasurable) (by positivity)
      ENNReal.ofReal_ne_top).mp <| by
        rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)]
        refine (hw_3.const_mul (Cg ^ 3)).mono'
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3)).comp_aestronglyMeasurable
            (hw_m.inner hg_cont.aestronglyMeasurable).norm)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
            calc |⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫| ^ 3
                ≤ (‖w z‖ * Cg) ^ 3 := pow_le_pow_left₀ (abs_nonneg _)
                  ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left (hCg z) (norm_nonneg _))) 3
              _ = Cg ^ 3 * ‖w z‖ ^ 3 := by ring)
  have hp_lp : MemLp p (ENNReal.ofReal (3 / 2 : ℝ)) (volume.restrict Q) :=
    (integrable_norm_rpow_iff hp_m (by positivity) ENNReal.ofReal_ne_top).mp <| by
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.norm_eq_abs]
        using hp_int.integrable
  exact ⟨h1, h2, h3, h4,
    PaperLib.Analysis.Normed.Lp.integrable_mul_of_memLp_holderConjugate
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
        Real.HolderConjugate (3 / 2 : ℝ) 3) hp_lp hwg_lp3⟩

/-- Pointwise algebraic decomposition of the right-hand side integrand of the CKN local energy
inequality. -/
theorem localEnergy_rhs_eq (w : Spacetime3 → Vec3) (p : Spacetime3 → ℝ)
    (φ : Spacetime3 → ℝ) (z : Spacetime3) :
    (‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖w z‖ ^ 2 + 2 * p z)) =
      ‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2 +
        2 * (p z * ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := by ring

/-- Weighted splitting of the integrated CKN local energy right-hand side into its three additive
components against a bounded nonnegative measurable weight `w₁`. -/
theorem localEnergy_weighted_split {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {w : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {p : Spacetime3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict Q))
    (hw_3 : IntegrableOn (fun z ↦ ‖w z‖ ^ 3) Q volume)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) Q volume)
    (hp_m : AEStronglyMeasurable p (volume.restrict Q))
    (hp_int : IntegrableOn (fun z ↦ |p z| ^ (3 / 2 : ℝ)) Q volume)
    {φ : Spacetime3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ)
    {w₁ : Spacetime3 → ℝ} {M₁ : ℝ} (hw₁_m : Measurable w₁)
    (hw₁_nn : ∀ z, 0 ≤ w₁ z) (hw₁_bd : ∀ z, w₁ z ≤ M₁) :
    ∫ z in Q, w₁ z *
      (‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖w z‖ ^ 2 + 2 * p z)) =
      (∫ z in Q, ‖w z‖ ^ 2 * (w₁ z *
          (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1))) +
        (∫ z in Q, ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) +
        2 * (∫ z in Q, p z * ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := by
  obtain ⟨_, _, h3, h4, h5⟩ := integrableOn_localEnergy_pieces hQ_fin hw_m hw_3 hG_int
    hp_m hp_int hφ_cd hφ_cs
  have hmul_bdd : ∀ {f : Spacetime3 → ℝ}, IntegrableOn f Q volume →
      IntegrableOn (fun z ↦ w₁ z * f z) Q volume := fun {f} hf ↦
    (hf.norm.const_mul (max M₁ 0)).mono' (hw₁_m.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₁_nn z)]
        exact mul_le_mul ((hw₁_bd z).trans (le_max_left _ _)) (by rw [Real.norm_eq_abs])
          (abs_nonneg _) (le_max_right _ _))
  have ha1 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1))) Q volume :=
    (hmul_bdd h3).congr (Eventually.of_forall fun z ↦ by ring)
  have ha2 : IntegrableOn (fun z ↦ ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2)
      Q volume :=
    (hmul_bdd h4).congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [real_inner_smul_right]; ring)
  have ha3 : IntegrableOn (fun z ↦ 2 * (p z * ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫))
      Q volume :=
    ((hmul_bdd h5).const_mul 2).congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [real_inner_smul_right]; ring)
  have h12 : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 * (w₁ z *
      (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) +
      ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) Q volume := ha1.add ha2
  have hpt : (fun z ↦ w₁ z *
      (‖w z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪w z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖w z‖ ^ 2 + 2 * p z))) =
      fun z ↦ (‖w z‖ ^ 2 * (w₁ z *
        (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1)) +
        ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * ‖w z‖ ^ 2) +
        2 * (p z * ⟪w z, w₁ z • ∇ (fun x ↦ φ (x, z.2)) z.1⟫) := funext fun z ↦ by
    rw [localEnergy_rhs_eq, real_inner_smul_right]; ring
  rw [hpt, integral_add h12 ha3, integral_add ha1 ha2, integral_const_mul]

end IncompressibleNavierStokes

end

