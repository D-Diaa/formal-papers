module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Diagonal
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatTest
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.WeakCompact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong $L^3$, Slicewise $L^2$, and Weak-Gradient Limits on Invading Slabs

Upgrades the diagonal extraction bundle `InvadingLimits` from `Compactness.Diagonal` to:
* Slicewise measurability and local integrability of the limit velocity `v` at every $t \le 0$.
* Almost-everywhere weak spatial velocity gradient `HasWeakVelGradOn (unitBall R) (v ·, t) (H ·, t)`
  via Mazur's lemma (`exists_convex_comb_velGrad_close`).
* Slicewise $L^2$ Fatou lower semicontinuity for `HasSliceL2BoundOn` and `scaledEnergyA` along any
  strictly increasing subsequence `ρ : ℕ → ℕ`.
* Strong $L^3$ convergence and norm-cube convergence on arbitrary backward parabolic cylinders
  $Q(z_0, a)$ ($z_0.2 \le 0$, $a > 0$) via `Basic.Interpolation`.

## Main declarations
* `IncompressibleNavierStokes.cyl_subset_cover`
* `IncompressibleNavierStokes.InvadingLimits.v_slice_meas`
* `IncompressibleNavierStokes.InvadingLimits.tendsto_slice_l1`
* `IncompressibleNavierStokes.InvadingLimits.v_locallyIntegrableOn_slice`
* `IncompressibleNavierStokes.InvadingLimits.ae_hasWeakVelGradOn_limit`
* `IncompressibleNavierStokes.InvadingLimits.hasSliceL2BoundOn_and_scaledEnergyA_le`
* `IncompressibleNavierStokes.InvadingLimits.strong_l3_parabolicCyl`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient Laplacian NNReal RealInnerProductSpace

/-! ### Elementary algebraic inequalities and covering helpers -/

/-- Radius $a = \max(R, \sqrt{S}) + 1$ covering a spacetime cylinder $B_R \times (-S, 0)$. -/
theorem cyl_subset_cover {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    ∃ a : ℝ, 0 < a ∧ R ≤ a ∧ S ≤ a ^ 2 ∧
      unitBall R ⊆ unitBall a ∧
      unitBall R ×ˢ Ioo (-S) 0 ⊆ parabolicCyl (0, 0) a := by
  let a : ℝ := max R (Real.sqrt S) + 1
  have ha : 0 < a := by positivity
  have hRa : R ≤ a := (le_max_left R _).trans (by linarith)
  have hSa2 : S ≤ a ^ 2 := by
    have h1 : Real.sqrt S ≤ a := (le_max_right R _).trans (by linarith)
    calc S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS.le).symm
      _ ≤ a ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg S]) h1
  have hBa : unitBall R ⊆ unitBall a := by
    rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball hRa
  have hQa : unitBall R ×ˢ Ioo (-S) 0 ⊆ parabolicCyl (0, 0) a := by
    intro z hz
    rw [parabolicCyl_def]
    refine ⟨?_, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hz1 : ‖z.1‖ < R := mem_unitBall_iff.mp hz.1
    simpa [dist_eq_norm] using lt_of_lt_of_le hz1 hRa
  exact ⟨a, ha, hRa, hSa2, hBa, hQa⟩

private lemma le_add_sq {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) : a ≤ r + r⁻¹ * a ^ 2 := by
  by_cases h : a ≤ r
  · linarith [mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg a)]
  · push Not at h
    have h1 : 1 ≤ r⁻¹ * a := by rw [inv_mul_eq_div, one_le_div hr]; exact h.le
    have h2 : a ≤ r⁻¹ * a ^ 2 := by
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * (r⁻¹ * a) := mul_le_mul_of_nonneg_left h1 ha
        _ = r⁻¹ * a ^ 2 := by ring
    linarith

private lemma mul_sq_le_add_cube {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    a * b ^ 2 ≤ δ * b ^ 3 + (δ ^ 2)⁻¹ * a ^ 3 := by
  by_cases h : a ≤ δ * b
  · have : a * b ^ 2 ≤ δ * b ^ 3 := by nlinarith [sq_nonneg b]
    linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg δ)) (pow_nonneg ha 3)]
  · push Not at h
    have h1 : b ≤ δ⁻¹ * a := by rw [inv_mul_eq_div, le_div_iff₀' hδ]; linarith
    have h2 : b ^ 2 ≤ (δ⁻¹ * a) ^ 2 := sq_le_sq' (by
      have : 0 ≤ δ⁻¹ * a := mul_nonneg (inv_nonneg.mpr hδ.le) ha; linarith) h1
    have h3 : a * b ^ 2 ≤ (δ ^ 2)⁻¹ * a ^ 3 := by
      calc a * b ^ 2 ≤ a * (δ⁻¹ * a) ^ 2 := mul_le_mul_of_nonneg_left h2 ha
        _ = (δ ^ 2)⁻¹ * a ^ 3 := by rw [mul_pow, inv_pow]; ring
    linarith [mul_nonneg hδ.le (pow_nonneg hb 3)]

private lemma velGrad_row_norm_sq_le (M : VelGrad3) (i : Fin 3) :
    ‖WithLp.toLp 2 (M i)‖ ^ 2 ≤ velGradNormSq M := by
  rw [velGradNormSq_apply, EuclideanSpace.norm_sq_eq]
  have hrow : (∑ j : Fin 3, ‖(WithLp.toLp 2 (M i)) j‖ ^ 2) = ∑ j : Fin 3, M i j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hrow]
  exact Finset.single_le_sum (f := fun l ↦ ∑ j : Fin 3, M l j ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

private lemma abs_cube_sub_cube_le (a b : Vec3) :
    |‖a‖ ^ 3 - ‖b‖ ^ 3| ≤ 2 * ‖a - b‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hfac : ‖a‖ ^ 3 - ‖b‖ ^ 3 = (‖a‖ - ‖b‖) * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) := by ring
  have hpos : 0 ≤ ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by positivity
  have hquad : ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  rw [hfac, abs_mul, abs_of_nonneg hpos]
  calc |‖a‖ - ‖b‖| * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2)
      ≤ ‖a - b‖ * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
        mul_le_mul (abs_norm_sub_norm_le a b) hquad hpos (norm_nonneg _)
    _ = 2 * ‖a - b‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by ring

/-- Pointwise cubic triangle inequality $\|a - b\|^3 \le 8 (\|a\|^3 + \|b\|^3)$. -/
lemma norm_sub_cube_le (a b : Vec3) : ‖a - b‖ ^ 3 ≤ 8 * (‖a‖ ^ 3 + ‖b‖ ^ 3) := by
  have htri : ‖a - b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      _ ≤ max ‖a‖ ‖b‖ + max ‖a‖ ‖b‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖a‖ ‖b‖ := by ring
  have hmax : (max ‖a‖ ‖b‖) ^ 3 ≤ ‖a‖ ^ 3 + ‖b‖ ^ 3 := by
    rcases max_cases ‖a‖ ‖b‖ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 3)
    · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) 3)
  calc ‖a - b‖ ^ 3 ≤ (2 * max ‖a‖ ‖b‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) htri 3
    _ = 8 * (max ‖a‖ ‖b‖) ^ 3 := by ring
    _ ≤ 8 * (‖a‖ ^ 3 + ‖b‖ ^ 3) := by linarith

/-- Difference cubic integrability from $L^3$ integrability of both velocity fields. -/
lemma integrableOn_norm_sub_pow_three {E : Set Spacetime3} {f g : Spacetime3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict E))
    (hg_m : AEStronglyMeasurable g (volume.restrict E))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) E volume)
    (hg_3 : IntegrableOn (fun z ↦ ‖g z‖ ^ 3) E volume) :
    IntegrableOn (fun z ↦ ‖f z - g z‖ ^ 3) E volume := by
  refine ((hf_3.add hg_3).const_mul 8).mono' ((hf_m.sub hg_m).norm.pow 3)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  exact norm_sub_cube_le (f z) (g z)

private lemma memLp_velGrad_entry_of_int {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → VelGrad3} (hGm : AEStronglyMeasurable G μ)
    (hGint : Integrable (fun z ↦ velGradNormSq (G z)) μ) (i j : Fin 3) :
    MemLp (fun z ↦ G z i j) 2 μ := by
  have hc : Continuous (fun M : VelGrad3 ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hmeas : AEStronglyMeasurable (fun z ↦ G z i j) μ := hc.comp_aestronglyMeasurable hGm
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  refine hGint.mono' (hmeas.pow 2) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma memLp_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ F, MemLp (f k) 2 μ) :
    MemLp (fun z ↦ ∑ k ∈ F, f k z) 2 μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      have heq : (fun z ↦ ∑ k ∈ insert a s, f k z) = fun z ↦ f a z + ∑ k ∈ s, f k z :=
        funext fun z ↦ Finset.sum_insert ha
      rw [heq]; exact h1.add h2

private lemma integrableOn_norm_pow_three_of_ten_div_three {E : Set Spacetime3}
    (hE_fin : volume E < ⊤) {f : Spacetime3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict E))
    (hf_103 : IntegrableOn (fun z ↦ ‖f z‖ ^ (10 / 3 : ℝ)) E volume) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ 3) E volume := by
  have _ : IsFiniteMeasure (volume.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm103 : MemLp f (ENNReal.ofReal (10 / 3)) (volume.restrict E) :=
    (integrable_norm_rpow_iff hf_m (by norm_num) ENNReal.ofReal_ne_top).mp
      (by rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3)]; exact hf_103)
  have hm3 := hm103.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num : (3 : ℝ) ≤ 10 / 3))
  simpa [IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_ofNat]
    using hm3.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top

/-- Finite volume of any spacetime cylinder $B_R \times (-S, 0)$. -/
lemma volume_cyl_lt_top (R S : ℝ) : volume (unitBall R ×ˢ Ioo (-S) 0) < ⊤ := by
  have hsub : unitBall R ×ˢ Ioo (-S) 0 ⊆
      unitBall (max R 1) ×ˢ Ioo (-(max S 1)) 0 :=
    prod_mono (by
      rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
      exact ball_subset_ball (le_max_left _ _))
      (Ioo_subset_Ioo_left (neg_le_neg (le_max_left _ _)))
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top)
    measure_Ioo_lt_top

private lemma sum_smul_vec3_apply {ι : Type*} (F : Finset ι) (c : ι → ℝ)
    (v : ι → Vec3) (i : Fin 3) : (∑ k ∈ F, c k • v k) i = ∑ k ∈ F, c k * v k i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma toLp_sum_velGrad {ι : Type*} (F : Finset ι) (c : ι → ℝ)
    (M : ι → VelGrad3) (i : Fin 3) :
    WithLp.toLp 2 (fun j ↦ ∑ k ∈ F, c k * M k i j) =
      ∑ k ∈ F, c k • WithLp.toLp 2 (M k i) := by
  classical
  induction F using Finset.induction_on with
  | empty => ext j; simp
  | insert a s ha ih =>
      ext j
      have h1 : (∑ k ∈ insert a s, c k • WithLp.toLp 2 (M k i)) j =
          c a * M a i j + (∑ k ∈ s, c k • WithLp.toLp 2 (M k i)) j := by
        rw [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      rw [WithLp.ofLp_toLp, Finset.sum_insert ha, h1, ← ih]

private lemma continuous_gradient_of_contDiff {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (∇ φ) := by
  have hcoord : ∀ j : Fin 3, Continuous (fun x ↦ ∇ φ x j) := fun j ↦
    (contDiff_gradient_coord hφ j).continuous
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi hcoord)

private lemma exists_bound_gradient_of_compact {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec3, ‖∇ φ x‖ ≤ C := by
  have hcs : HasCompactSupport (∇ φ) :=
    hφ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset φ)
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous (continuous_gradient_of_contDiff hφ)
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩

private lemma covering_radius_pos {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a) :
    0 < ‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1 := by
  have h1 : 0 ≤ ‖z₀.1‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (a ^ 2 - z₀.2) := Real.sqrt_nonneg _
  linarith

private lemma euclidBall_subset_covering {z₀ : Spacetime3} {a : ℝ} :
    euclidBall z₀.1 a ⊆ unitBall (‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1) := by
  intro x hx
  rw [mem_unitBall_iff]
  rw [mem_euclidBall_iff, dist_eq_norm] at hx
  have htri : ‖x‖ ≤ ‖x - z₀.1‖ + ‖z₀.1‖ := by
    calc ‖x‖ = ‖(x - z₀.1) + z₀.1‖ := by abel_nf
      _ ≤ ‖x - z₀.1‖ + ‖z₀.1‖ := norm_add_le _ _
  have h2 : 0 ≤ Real.sqrt (a ^ 2 - z₀.2) := Real.sqrt_nonneg _
  linarith

private lemma ioo_subset_covering_icc {z₀ : Spacetime3} (hz₀ : z₀.2 ≤ 0) {a : ℝ} (ha : 0 < a) :
    Ioo (z₀.2 - a ^ 2) z₀.2 ⊆
      Icc (-((‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1) ^ 2)) 0 := by
  intro t ht
  have hnn : 0 ≤ a ^ 2 - z₀.2 := by nlinarith [sq_nonneg a]
  have hsq_le : Real.sqrt (a ^ 2 - z₀.2) ≤ ‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1 := by
    have : 0 ≤ ‖z₀.1‖ := norm_nonneg _
    linarith
  have hpow : a ^ 2 - z₀.2 ≤ (‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1) ^ 2 := by
    calc a ^ 2 - z₀.2 = (Real.sqrt (a ^ 2 - z₀.2)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ (‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (a ^ 2 - z₀.2)]) hsq_le
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma tsum_ofReal_half_pow_lt_top :
    (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) < ⊤ := by
  have hs : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
  exact ENNReal.ofReal_lt_top

/-! ### Slicewise measurability, local integrability, and Mazur weak-gradient limit -/

section SliceAndMazur

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

/-- Slicewise `AEStronglyMeasurable` of `L.v (·, t)` on `unitBall a` at EVERY `t ∈ [-a^2, 0]`. -/
theorem InvadingLimits.v_slice_meas (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (-(a ^ 2)) 0) :
    AEStronglyMeasurable (fun x ↦ L.v (x, t)) (volume.restrict (unitBall a)) := by
  have hT_sub : Tendsto (fun j ↦ T (L.φ (L.ψ j))) atTop atTop :=
    hT_tend.comp (L.φ_mono.comp L.ψ_mono).tendsto_atTop
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hT_sub.eventually_gt_atTop (a ^ 2 + 1))
  have hm : ∀ j : ℕ, AEStronglyMeasurable (fun x ↦ u (L.φ (L.ψ (j + J₀))) (x, t))
      (volume.restrict (unitBall a)) := by
    intro j
    have hjT : a ^ 2 + 1 < T (L.φ (L.ψ (j + J₀))) := hJ₀ (j + J₀) (by omega)
    have hsw_j := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ (L.ψ (j + J₀))))).2 a ha)
    exact (hsw_j.2.2.2.2.2.1 t ⟨by linarith [ht.1], ht.2⟩).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂volume.restrict (unitBall a),
      Tendsto (fun j ↦ u (L.φ (L.ψ (j + J₀))) (x, t)) atTop (𝓝 (L.v (x, t))) :=
    (L.ae_slice_tendsto a ha t ht).mono fun _ hx ↦ hx.comp (tendsto_add_atTop_nat J₀)
  exact aestronglyMeasurable_of_tendsto_ae atTop hm hlim

/-- Slicewise $L^1(B_a)$ integrability of differences and convergence at EVERY `t ∈ [-a^2, 0]`. -/
theorem InvadingLimits.tendsto_slice_l1 (L : InvadingLimits T u π)
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (-(a ^ 2)) 0) :
    (∀ᶠ k in atTop, IntegrableOn (fun x ↦ ‖u (L.φ k) (x, t) - L.v (x, t)‖) (unitBall a) volume) ∧
      Tendsto (fun k ↦ ∫ x in unitBall a, ‖u (L.φ k) (x, t) - L.v (x, t)‖) atTop (𝓝 0) := by
  have hB_fin : volume (unitBall a) < ⊤ := by
    rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top
  have h_int : ∀ᶠ k in atTop,
      IntegrableOn (fun x ↦ ‖u (L.φ k) (x, t) - L.v (x, t)‖) (unitBall a) volume := by
    refine (L.uniform_l98 a ha 1 zero_lt_one).mono fun k hk ↦ ?_
    have h98 := (hk t ht).1
    have hm : AEStronglyMeasurable (fun x ↦ ‖u (L.φ k) (x, t) - L.v (x, t)‖)
        (volume.restrict (unitBall a)) := by
      refine ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 8 / 9)).comp_aestronglyMeasurable
        h98.aestronglyMeasurable).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hdom : IntegrableOn
        (fun x ↦ (1 : ℝ) +
          ((1 : ℝ) ^ (1 / 8 : ℝ))⁻¹ * ‖u (L.φ k) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))
        (unitBall a) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin.ne)).add (h98.const_mul _)
    refine hdom.mono' hm (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact le_add_rpow_nine_eighths (norm_nonneg _) zero_lt_one
  exact ⟨h_int, tendsto_setIntegral_ball_norm_sub_of_uniform_l98 ha ht (L.uniform_l98 a ha)⟩

/-- Local integrability of every time slice `L.v (·, t)` on `unitBall R` for `t ∈ [-S, 0]`. -/
theorem InvadingLimits.v_locallyIntegrableOn_slice (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) {t : ℝ} (ht : t ∈ Icc (-S) 0) :
    LocallyIntegrableOn (fun x ↦ L.v (x, t)) (unitBall R) volume := by
  obtain ⟨a, ha, _, hSa2, hsub, _⟩ := cyl_subset_cover hR hS
  have ht_a : t ∈ Icc (-(a ^ 2)) 0 := ⟨by linarith [ht.1], ht.2⟩
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  have hev := (hT_sub.eventually_gt_atTop (a ^ 2 + 1)).and (L.tendsto_slice_l1 ha ht_a).1
  obtain ⟨k, hkT, hk_l1⟩ := hev.exists
  have hsw_k := isSuitableWeakSolutionOn_iff.mp
    ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 a ha)
  have huk_loc : LocallyIntegrableOn (fun x ↦ u (L.φ k) (x, t)) (unitBall a) volume :=
    hsw_k.2.2.2.2.2.1 t ⟨by linarith [ht_a.1], ht_a.2⟩
  have hdiff_m : AEStronglyMeasurable (fun x ↦ u (L.φ k) (x, t) - L.v (x, t))
      (volume.restrict (unitBall a)) :=
    huk_loc.aestronglyMeasurable.sub (L.v_slice_meas hT_tend hsw ha ht_a)
  have hdiff_int : IntegrableOn (fun x ↦ u (L.φ k) (x, t) - L.v (x, t)) (unitBall a) volume :=
    (integrable_norm_iff hdiff_m).mp hk_l1
  have hv_loc_a : LocallyIntegrableOn (fun x ↦ L.v (x, t)) (unitBall a) volume := by
    refine (huk_loc.sub hdiff_int.locallyIntegrableOn).congr (Eventually.of_forall fun x ↦ ?_)
    exact sub_sub_cancel _ _
  exact hv_loc_a.mono_set hsub

/-- Mazur upgrade: for every $R > 0$ and $S > 0$, `L.H (·, t)` is the weak spatial velocity
gradient of `L.v (·, t)` on $B_R$ for almost every $t \in (-S, 0)$. -/
theorem InvadingLimits.ae_hasWeakVelGradOn_limit (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    ∀ᵐ t ∂volume.restrict (Ioo (-S) 0),
      HasWeakVelGradOn (unitBall R) (fun x ↦ L.v (x, t)) (fun x ↦ L.H (x, t)) := by
  classical
  let B : Set Vec3 := unitBall R
  let I : Set ℝ := Ioo (-S) 0
  let Q : Set Spacetime3 := B ×ˢ I
  let μB : Measure Vec3 := volume.restrict B
  let νI : Measure ℝ := volume.restrict I
  have hB_meas : MeasurableSet B := (isOpen_euclidBall 0 R).measurableSet
  have hB_fin : volume B < ⊤ := by
    dsimp only [B]; rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  have _ : IsFiniteMeasure μB := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have _ : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hprod : (volume : Measure Spacetime3).restrict Q = μB.prod νI := by
    dsimp only [Q, μB, νI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  obtain ⟨a, ha, _, hSa2, hBa_sub, _⟩ := cyl_subset_cover hR hS
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hT_sub.eventually_gt_atTop (a ^ 2 + 1))
  let u' : ℕ → Spacetime3 → Vec3 := fun k ↦ u (L.φ (k + K₀))
  let G' : ℕ → Spacetime3 → VelGrad3 := fun k ↦ L.G (L.φ (k + K₀))
  have hST : ∀ k, S < T (L.φ (k + K₀)) := fun k ↦ by
    have := hK₀ (k + K₀) (by omega); linarith
  have hI_sub : ∀ k, I ⊆ Ioo (-T (L.φ (k + K₀))) 0 := fun k ↦
    Ioo_subset_Ioo_left (by linarith [hST k])
  have hQ_sub : ∀ k, Q ⊆ B ×ˢ Ioo (-T (L.φ (k + K₀))) 0 := fun k ↦
    prod_mono Subset.rfl (hI_sub k)
  have hGm : ∀ k, AEStronglyMeasurable (G' k) (volume.restrict Q) := fun k ↦
    (L.global_G (L.φ (k + K₀)) R hR).2.1.mono_measure (Measure.restrict_mono (hQ_sub k) le_rfl)
  have hGint : ∀ k, Integrable (fun z ↦ velGradNormSq (G' k z)) (volume.restrict Q) := fun k ↦
    (L.global_G (L.φ (k + K₀)) R hR).2.2.1.mono_set (hQ_sub k)
  have hHm : AEStronglyMeasurable L.H (volume.restrict Q) := L.H_meas R hR S hS
  have hHint : Integrable (fun z ↦ velGradNormSq (L.H z)) (volume.restrict Q) := L.H_int R hR S hS
  have hweak : ∀ i j : Fin 3, ∀ h : Spacetime3 → ℝ, MemLp h 2 (volume.restrict Q) →
      Tendsto (fun k ↦ ∫ z, G' k z i j * h z ∂volume.restrict Q) atTop
        (𝓝 (∫ z, L.H z i j * h z ∂volume.restrict Q)) := fun i j h hh ↦
    (L.G_weak R hR S hS i j h hh).comp (tendsto_add_atTop_nat K₀)
  have hmazur : ∀ n : ℕ, ∃ (F : Finset ℕ) (c : ℕ → ℝ),
      (∀ k ∈ F, n ≤ k) ∧ (∀ k ∈ F, 0 ≤ c k) ∧ (∑ k ∈ F, c k = 1) ∧
      ∫ z, velGradNormSq (fun i j ↦ (∑ k ∈ F, c k * G' k z i j) - L.H z i j)
        ∂volume.restrict Q < (1 / 2 : ℝ) ^ n := fun n ↦
    PaperLib.Analysis.IncompressibleNavierStokesRegularity.exists_convex_comb_velGrad_close
      hGm hGint hHm hHint hweak n (by positivity)
  let F : ℕ → Finset ℕ := fun n ↦ Classical.choose (hmazur n)
  let c : ℕ → ℕ → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (hmazur n))
  have hFc : ∀ n, (∀ k ∈ F n, n ≤ k) ∧ (∀ k ∈ F n, 0 ≤ c n k) ∧ (∑ k ∈ F n, c n k = 1) ∧
      ∫ z, velGradNormSq (fun i j ↦ (∑ k ∈ F n, c n k * G' k z i j) - L.H z i j)
        ∂volume.restrict Q < (1 / 2 : ℝ) ^ n :=
    fun n ↦ Classical.choose_spec (Classical.choose_spec (hmazur n))
  let K : ℕ → Spacetime3 → VelGrad3 := fun n z i j ↦ ∑ k ∈ F n, c n k * G' k z i j
  let d : ℕ → Spacetime3 → ℝ := fun n z ↦ velGradNormSq (fun i j ↦ K n z i j - L.H z i j)
  have hd_int : ∀ n, Integrable (d n) (volume.restrict Q) := by
    intro n
    have hent : ∀ i j : Fin 3, MemLp (fun z ↦ K n z i j - L.H z i j) 2 (volume.restrict Q) := by
      intro i j
      have hK_lp : MemLp (fun z ↦ K n z i j) 2 (volume.restrict Q) :=
        memLp_finset_sum_aux (F n) fun k _ ↦
          (memLp_velGrad_entry_of_int (hGm k) (hGint k) i j).const_mul (c n k)
      exact hK_lp.sub (memLp_velGrad_entry_of_int hHm hHint i j)
    have hpt : d n = fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, (K n z i j - L.H z i j) ^ 2 :=
      funext fun z ↦ velGradNormSq_apply _
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (memLp_two_iff_integrable_sq (hent i j).aestronglyMeasurable).mp (hent i j)
  have hd_nn : ∀ n z, 0 ≤ d n z := fun n z ↦ velGradNormSq_nonneg _
  have hd_meas : ∀ n, AEMeasurable (fun z ↦ ENNReal.ofReal (d n z)) (μB.prod νI) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hprod ▸ (hd_int n).aestronglyMeasurable.aemeasurable)
  have hsum_lint : ∫⁻ t, (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB) ∂νI < ⊤ := by
    have hswap : ∫⁻ t, (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB) ∂νI =
        ∑' n : ℕ, ∫⁻ t, (∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB) ∂νI :=
      lintegral_tsum fun n ↦ AEMeasurable.lintegral_prod_left' (hd_meas n)
    rw [hswap]
    have hterm : ∀ n : ℕ, ∫⁻ t, (∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB) ∂νI ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      intro n
      rw [← lintegral_prod_symm _ (hd_meas n), ← hprod,
        ← ofReal_integral_eq_lintegral_ofReal (hd_int n) (Eventually.of_forall (hd_nn n))]
      exact ENNReal.ofReal_le_ofReal (hFc n).2.2.2.le
    exact (tsum_le_tsum hterm).trans_lt tsum_ofReal_half_pow_lt_top
  have hae_sum_lt : ∀ᵐ t ∂νI,
      (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun n ↦ AEMeasurable.lintegral_prod_left' (hd_meas n))
      hsum_lint.ne
  have hH_entry_slice : ∀ i j : Fin 3, ∀ᵐ t ∂νI,
      Integrable (fun x ↦ L.H (x, t) i j) μB := fun i j ↦ by
    have hint_ij : Integrable (fun z ↦ L.H z i j) (μB.prod νI) := by
      rw [← hprod]; exact (memLp_velGrad_entry_of_int hHm hHint i j).integrable one_le_two
    exact ((integrable_prod_iff' hint_ij.aestronglyMeasurable).mp hint_ij).1
  have hG_entry_slice : ∀ k (i j : Fin 3), ∀ᵐ t ∂νI,
      Integrable (fun x ↦ G' k (x, t) i j) μB := fun k i j ↦ by
    have hint_ij : Integrable (fun z ↦ G' k z i j) (μB.prod νI) := by
      rw [← hprod]
      exact (memLp_velGrad_entry_of_int (hGm k) (hGint k) i j).integrable one_le_two
    exact ((integrable_prod_iff' hint_ij.aestronglyMeasurable).mp hint_ij).1
  have hd_slice_int : ∀ n : ℕ, ∀ᵐ t ∂νI, Integrable (fun x ↦ d n (x, t)) μB := fun n ↦ by
    have hi : Integrable (d n) (μB.prod νI) := hprod ▸ hd_int n
    exact ((integrable_prod_iff' hi.aestronglyMeasurable).mp hi).1
  have huk_slice : ∀ k : ℕ, ∀ᵐ t ∂νI,
      MemLp (fun x ↦ u' k (x, t)) 2 μB ∧
      HasWeakVelGradOn B (fun x ↦ u' k (x, t)) (fun x ↦ G' k (x, t)) := fun k ↦ by
    obtain ⟨_, _, hs⟩ := (L.global_G (L.φ (k + K₀)) R hR).1
    exact (ae_restrict_of_ae_restrict_of_subset (hI_sub k) hs).mono fun t ht ↦ ⟨ht.1, ht.2.2⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sum_lt,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hH_entry_slice i j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hG_entry_slice k i j,
    ae_all_iff.mpr hd_slice_int, ae_all_iff.mpr huk_slice]
    with t ht hsum_t hH_ent_t hG_ent_t hd_t huk_t
  have ht_icc : t ∈ Icc (-S) 0 := ⟨ht.1.le, ht.2.le⟩
  have ht_a : t ∈ Icc (-(a ^ 2)) 0 := ⟨by linarith [ht.1, hSa2], ht.2.le⟩
  have hv_loc : LocallyIntegrableOn (fun x ↦ L.v (x, t)) B volume :=
    L.v_locallyIntegrableOn_slice hT_tend hsw hR hS ht_icc
  have hH_loc : ∀ i j : Fin 3, LocallyIntegrableOn (fun x ↦ L.H (x, t) i j) B volume :=
    fun i j ↦ IntegrableOn.locallyIntegrableOn (hH_ent_t i j)
  have hl1_full := L.tendsto_slice_l1 ha ht_a
  have hl1_ev : ∀ᶠ k in atTop,
      IntegrableOn (fun x ↦ ‖u' k (x, t) - L.v (x, t)‖) (unitBall a) volume :=
    (tendsto_add_atTop_nat K₀).eventually hl1_full.1
  have hv_int : Integrable (fun x ↦ L.v (x, t)) μB := by
    obtain ⟨k₁, hk₁⟩ := hl1_ev.exists
    have hm_v : AEStronglyMeasurable (fun x ↦ L.v (x, t)) μB :=
      (L.v_slice_meas hT_tend hsw ha ht_a).mono_measure (Measure.restrict_mono hBa_sub le_rfl)
    have hu_int : Integrable (fun x ↦ u' k₁ (x, t)) μB := (huk_t k₁).1.integrable one_le_two
    have hdiff_int : Integrable (fun x ↦ u' k₁ (x, t) - L.v (x, t)) μB :=
      (integrable_norm_iff (hu_int.aestronglyMeasurable.sub hm_v)).mp (hk₁.mono_set hBa_sub)
    exact (hu_int.sub hdiff_int).congr (Eventually.of_forall fun x ↦ sub_sub_cancel _ _)
  have hl1_u' : Tendsto (fun k ↦ ∫ x in B, ‖u' k (x, t) - L.v (x, t)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ setIntegral_nonneg hB_meas
      fun _ _ ↦ norm_nonneg _) ?_ (hl1_full.2.comp (tendsto_add_atTop_nat K₀))
    exact hl1_ev.mono fun k hk ↦
      setIntegral_mono_set hk (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall hBa_sub)
  have hd_tend : Tendsto (fun n ↦ ∫ x in B, d n (x, t)) atTop (𝓝 0) := by
    have hval : ∀ n : ℕ, 0 ≤ ∫ x in B, d n (x, t) :=
      fun n ↦ setIntegral_nonneg hB_meas fun _ _ ↦ hd_nn n _
    let nn : ℕ → ℝ≥0 := fun n ↦ ⟨∫ x in B, d n (x, t), hval n⟩
    have hcoe_eq : ∀ n : ℕ, (nn n : ENNReal) = ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hd_t n) (Eventually.of_forall fun x ↦ hd_nn n _)]
      exact (ENNReal.ofReal_eq_coe_nnreal (hval n)).symm
    have hsum_nn : Summable nn := ENNReal.tsum_coe_ne_top_iff_summable.mp (by
      have heq : (∑' n : ℕ, (nn n : ENNReal)) =
          ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (d n (x, t)) ∂μB := tsum_congr hcoe_eq
      rw [heq]; exact hsum_t.ne)
    exact (NNReal.summable_coe.mpr hsum_nn).tendsto_atTop_zero
  refine ⟨hv_loc, hH_loc, fun i φ hφ hφ_cs hφ_sub ↦ ?_⟩
  obtain ⟨Cφ, hCφ⟩ := hφ_cs.exists_bound_of_continuous hφ.continuous
  obtain ⟨Cφ', hCφ'_nn, hCφ'⟩ := exists_bound_gradient_of_compact hφ hφ_cs
  have hCφ_nn' : 0 ≤ max Cφ 0 := le_max_right _ _
  have hφ_bd : ∀ x, |φ x| ≤ max Cφ 0 := fun x ↦ by
    simpa only [Real.norm_eq_abs] using (hCφ x).trans (le_max_left _ _)
  let w : ℕ → Vec3 → Vec3 := fun n x ↦ ∑ k ∈ F n, c n k • u' k (x, t)
  have hibp_n : ∀ n, (∫ x in B, w n x i • ∇ φ x) =
      -∫ x in B, φ x • WithLp.toLp 2 (K n (x, t) i) := by
    intro n
    have hint_l : ∀ k ∈ F n, Integrable (fun x ↦ c n k • (u' k (x, t) i • ∇ φ x)) μB := by
      intro k _
      have hu_i : Integrable (fun x ↦ u' k (x, t) i) μB :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integrable_comp ((huk_t k).1.integrable one_le_two)
      refine (hu_i.norm.const_mul (|c n k| * Cφ')).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (hu_i.aestronglyMeasurable.smul
          (continuous_gradient_of_contDiff hφ).aestronglyMeasurable).const_smul (c n k)
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |c n k| * (|u' k (x, t) i| * ‖∇ φ x‖)
            ≤ |c n k| * (|u' k (x, t) i| * Cφ') :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hCφ' x) (abs_nonneg _)) (abs_nonneg _)
          _ = |c n k| * Cφ' * ‖u' k (x, t) i‖ := by rw [Real.norm_eq_abs]; ring
    have hint_r : ∀ k ∈ F n,
        Integrable (fun x ↦ c n k • (φ x • WithLp.toLp 2 (G' k (x, t) i))) μB := by
      intro k _
      have hG_vec : Integrable (fun x ↦ WithLp.toLp 2 (G' k (x, t) i)) μB :=
        integrable_piLp_iff.mpr fun j ↦ hG_ent_t k i j
      refine (hG_vec.norm.const_mul (|c n k| * max Cφ 0)).mono' ?_
        (Eventually.of_forall fun x ↦ ?_)
      · exact (hφ.continuous.aestronglyMeasurable.smul hG_vec.aestronglyMeasurable).const_smul
          (c n k)
      · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |c n k| * (|φ x| * ‖WithLp.toLp 2 (G' k (x, t) i)‖)
            ≤ |c n k| * (max Cφ 0 * ‖WithLp.toLp 2 (G' k (x, t) i)‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hφ_bd x) (norm_nonneg _)) (abs_nonneg _)
          _ = |c n k| * max Cφ 0 * ‖WithLp.toLp 2 (G' k (x, t) i)‖ := by ring
    have hL_pt : (fun x ↦ w n x i • ∇ φ x) =
        fun x ↦ ∑ k ∈ F n, c n k • (u' k (x, t) i • ∇ φ x) := by
      ext x j
      simp only [w, sum_smul_vec3_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hR_pt : (fun x ↦ φ x • WithLp.toLp 2 (K n (x, t) i)) =
        fun x ↦ ∑ k ∈ F n, c n k • (φ x • WithLp.toLp 2 (G' k (x, t) i)) := by
      funext x
      have hK_eq : WithLp.toLp 2 (K n (x, t) i) =
          ∑ k ∈ F n, c n k • WithLp.toLp 2 (G' k (x, t) i) :=
        toLp_sum_velGrad (F n) (c n) (fun k ↦ G' k (x, t)) i
      rw [hK_eq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ smul_comm (φ x) (c n k) _
    rw [hL_pt, integral_finsetSum (F n) hint_l, hR_pt, integral_finsetSum (F n) hint_r,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul, integral_smul, ← smul_neg]
    exact congrArg (c n k • ·) ((huk_t k).2.2.2 i φ hφ hφ_cs hφ_sub)
  have hLHS_tend : Tendsto (fun n ↦ ∫ x in B, w n x i • ∇ φ x) atTop
      (𝓝 (∫ x in B, L.v (x, t) i • ∇ φ x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpos_C : 0 < Cφ' + 1 := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl1_u').2 (ε / (Cφ' + 1))
      (div_pos hε hpos_C))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hint_w : Integrable (fun x ↦ w n x i • ∇ φ x) μB := by
      have hw_i : Integrable (fun x ↦ w n x i) μB := by
        have hpt : (fun x ↦ w n x i) = fun x ↦ ∑ k ∈ F n, c n k * u' k (x, t) i :=
          funext fun x ↦ sum_smul_vec3_apply _ _ _ i
        rw [hpt]
        exact integrable_finsetSum (F n) fun k _ ↦
          ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integrable_comp
            ((huk_t k).1.integrable one_le_two)).const_mul _
      refine (hw_i.norm.const_mul Cφ').mono'
        (hw_i.aestronglyMeasurable.smul (continuous_gradient_of_contDiff hφ).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hCφ' x) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hint_v : Integrable (fun x ↦ L.v (x, t) i • ∇ φ x) μB := by
      have hv_i : Integrable (fun x ↦ L.v (x, t) i) μB :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integrable_comp hv_int
      refine (hv_i.norm.const_mul Cφ').mono'
        (hv_i.aestronglyMeasurable.smul (continuous_gradient_of_contDiff hφ).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hCφ' x) (norm_nonneg _)).trans_eq (mul_comm _ _)
    rw [← integral_sub hint_w hint_v]
    have hpt_bd : ∀ x : Vec3, ‖w n x i • ∇ φ x - L.v (x, t) i • ∇ φ x‖ ≤
        Cφ' * ∑ k ∈ F n, c n k * ‖u' k (x, t) - L.v (x, t)‖ := by
      intro x
      have hsub_eq : w n x i • ∇ φ x - L.v (x, t) i • ∇ φ x =
          (w n x - L.v (x, t)) i • ∇ φ x := by
        rw [PiLp.sub_apply, sub_smul]
      rw [hsub_eq, norm_smul, Real.norm_eq_abs]
      have hconv : w n x - L.v (x, t) = ∑ k ∈ F n, c n k • (u' k (x, t) - L.v (x, t)) := by
        have h1 : L.v (x, t) = ∑ k ∈ F n, c n k • L.v (x, t) := by
          rw [← Finset.sum_smul, (hFc n).2.2.1, one_smul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
      have hcoord : |(w n x - L.v (x, t)) i| ≤ ‖w n x - L.v (x, t)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w n x - L.v (x, t)) i
      have htri : ‖w n x - L.v (x, t)‖ ≤ ∑ k ∈ F n, c n k * ‖u' k (x, t) - L.v (x, t)‖ := by
        rw [hconv]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg ((hFc n).2.1 k hk)]
      calc |(w n x - L.v (x, t)) i| * ‖∇ φ x‖
          ≤ ‖w n x - L.v (x, t)‖ * Cφ' :=
            mul_le_mul hcoord (hCφ' x) (norm_nonneg _) (norm_nonneg _)
        _ ≤ (∑ k ∈ F n, c n k * ‖u' k (x, t) - L.v (x, t)‖) * Cφ' :=
            mul_le_mul_of_nonneg_right htri hCφ'_nn
        _ = Cφ' * ∑ k ∈ F n, c n k * ‖u' k (x, t) - L.v (x, t)‖ := mul_comm _ _
    have hint_k : ∀ k ∈ F n,
        Integrable (fun x ↦ c n k * ‖u' k (x, t) - L.v (x, t)‖) μB := fun k _ ↦
      (((huk_t k).1.integrable one_le_two).sub hv_int).norm.const_mul (c n k)
    have hint_rhs : Integrable (fun x ↦ Cφ' * ∑ k ∈ F n, c n k * ‖u' k (x, t) - L.v (x, t)‖) μB :=
      (integrable_finsetSum (F n) hint_k).const_mul Cφ'
    have hnorm_le : ‖∫ x in B, (w n x i • ∇ φ x - L.v (x, t) i • ∇ φ x)‖ ≤
        Cφ' * ∑ k ∈ F n, c n k * ∫ x in B, ‖u' k (x, t) - L.v (x, t)‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hint_w.sub hint_v).norm hint_rhs hpt_bd).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum (F n) hint_k]
      exact congrArg (Cφ' * ·) (Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _)
    have hsum_le : ∑ k ∈ F n, c n k * ∫ x in B, ‖u' k (x, t) - L.v (x, t)‖ ≤
        ε / (Cφ' + 1) := by
      calc ∑ k ∈ F n, c n k * ∫ x in B, ‖u' k (x, t) - L.v (x, t)‖
          ≤ ∑ k ∈ F n, c n k * (ε / (Cφ' + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ ((hFc n).2.1 k hk)
            exact (hN k (le_trans hn ((hFc n).1 k hk))).le
        _ = (∑ k ∈ F n, c n k) * (ε / (Cφ' + 1)) := (Finset.sum_mul _ _ _).symm
        _ = ε / (Cφ' + 1) := by rw [(hFc n).2.2.1, one_mul]
    calc ‖∫ x in B, (w n x i • ∇ φ x - L.v (x, t) i • ∇ φ x)‖
        ≤ Cφ' * (ε / (Cφ' + 1)) := hnorm_le.trans (mul_le_mul_of_nonneg_left hsum_le hCφ'_nn)
      _ < (Cφ' + 1) * (ε / (Cφ' + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hpos_C)
      _ = ε := mul_div_cancel₀ ε hpos_C.ne'
  have hRHS_tend : Tendsto (fun n ↦ -∫ x in B, φ x • WithLp.toLp 2 (K n (x, t) i)) atTop
      (𝓝 (-∫ x in B, φ x • WithLp.toLp 2 (L.H (x, t) i))) := by
    refine Tendsto.neg ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Mφ : ℝ := max Cφ 0 + 1
    have hMφ : 0 < Mφ := by linarith [hCφ_nn']
    let δ : ℝ := ε / (2 * Mφ * (volume.real B + 1))
    have hδ : 0 < δ := by
      have : 0 ≤ volume.real B := measureReal_nonneg
      positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hd_tend).2
      (δ * ε / (2 * Mφ)) (by positivity))
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hK_vec : Integrable (fun x ↦ WithLp.toLp 2 (K n (x, t) i)) μB :=
      integrable_piLp_iff.mpr fun j ↦
        integrable_finsetSum (F n) fun k _ ↦ (hG_ent_t k i j).const_mul (c n k)
    have hH_vec : Integrable (fun x ↦ WithLp.toLp 2 (L.H (x, t) i)) μB :=
      integrable_piLp_iff.mpr fun j ↦ hH_ent_t i j
    have hint_K : Integrable (fun x ↦ φ x • WithLp.toLp 2 (K n (x, t) i)) μB :=
      (hK_vec.norm.const_mul (max Cφ 0)).mono'
        (hφ.continuous.aestronglyMeasurable.smul hK_vec.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hφ_bd x) (norm_nonneg _))
    have hint_H : Integrable (fun x ↦ φ x • WithLp.toLp 2 (L.H (x, t) i)) μB :=
      (hH_vec.norm.const_mul (max Cφ 0)).mono'
        (hφ.continuous.aestronglyMeasurable.smul hH_vec.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hφ_bd x) (norm_nonneg _))
    rw [← integral_sub hint_K hint_H]
    have hdom : Integrable (fun x ↦ Mφ * (δ + δ⁻¹ * d n (x, t))) μB :=
      ((integrableOn_const (C := δ) (hs := hB_fin.ne)).add ((hd_t n).const_mul δ⁻¹)).const_mul Mφ
    have hpt : ∀ x : Vec3,
        ‖φ x • WithLp.toLp 2 (K n (x, t) i) - φ x • WithLp.toLp 2 (L.H (x, t) i)‖ ≤
          Mφ * (δ + δ⁻¹ * d n (x, t)) := by
      intro x
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      have hvec : WithLp.toLp 2 (K n (x, t) i) - WithLp.toLp 2 (L.H (x, t) i) =
          WithLp.toLp 2 (fun j ↦ K n (x, t) i j - L.H (x, t) i j) := by
        ext j; rfl
      have hsq : ‖WithLp.toLp 2 (K n (x, t) i) - WithLp.toLp 2 (L.H (x, t) i)‖ ^ 2 ≤
          d n (x, t) := by
        rw [hvec]
        exact velGrad_row_norm_sq_le (fun a b ↦ K n (x, t) a b - L.H (x, t) a b) i
      have hlin : ‖WithLp.toLp 2 (K n (x, t) i) - WithLp.toLp 2 (L.H (x, t) i)‖ ≤
          δ + δ⁻¹ * d n (x, t) :=
        (le_add_sq (norm_nonneg _) hδ).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hδ.le)))
      exact mul_le_mul ((hφ_bd x).trans (by dsimp [Mφ]; linarith)) hlin (norm_nonneg _) hMφ.le
    have hbd_int : ‖∫ x in B, (φ x • WithLp.toLp 2 (K n (x, t) i) -
        φ x • WithLp.toLp 2 (L.H (x, t) i))‖ ≤
        Mφ * (volume.real B * δ + δ⁻¹ * ∫ x in B, d n (x, t)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hint_K.sub hint_H).norm hdom hpt).trans_eq ?_
      rw [integral_const_mul, integral_add (integrableOn_const (C := δ) (hs := hB_fin.ne))
        ((hd_t n).const_mul δ⁻¹), setIntegral_const, smul_eq_mul, integral_const_mul]
    have h1 : Mφ * (volume.real B * δ) ≤ ε / 2 := by
      have hpos_v : 0 < volume.real B + 1 := by
        linarith [measureReal_nonneg (μ := (volume : Measure Vec3)) (s := B)]
      dsimp [δ]
      have hratio : volume.real B / (volume.real B + 1) ≤ 1 :=
        (div_le_one hpos_v).mpr (by linarith)
      have heq : Mφ * (volume.real B * (ε / (2 * Mφ * (volume.real B + 1)))) =
          (ε / 2) * (volume.real B / (volume.real B + 1)) := by
        field_simp [hMφ.ne', hpos_v.ne']
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hratio (half_pos hε).le).trans_eq (mul_one _)
    have h2 : Mφ * (δ⁻¹ * ∫ x in B, d n (x, t)) < ε / 2 := by
      have hd_lt : ∫ x in B, d n (x, t) < δ * ε / (2 * Mφ) := hN n hn
      calc Mφ * (δ⁻¹ * ∫ x in B, d n (x, t))
          < Mφ * (δ⁻¹ * (δ * ε / (2 * Mφ))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hd_lt (inv_pos.mpr hδ)) hMφ
        _ = ε / 2 := by field_simp [hMφ.ne', hδ.ne']
    linarith [hbd_int, mul_add Mφ (volume.real B * δ) (δ⁻¹ * ∫ x in B, d n (x, t))]
  have hRHS_eq : Tendsto (fun n ↦ ∫ x in B, w n x i • ∇ φ x) atTop
      (𝓝 (-∫ x in B, φ x • WithLp.toLp 2 (L.H (x, t) i))) :=
    hRHS_tend.congr fun n ↦ (hibp_n n).symm
  exact tendsto_nhds_unique hLHS_tend hRHS_eq

end SliceAndMazur

/-! ### Fatou slicewise $L^2$ transfer for `HasSliceL2BoundOn` and `scaledEnergyA` -/

section SliceL2Fatou

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

/-- Fatou lower semicontinuity of `HasSliceL2BoundOn` and `scaledEnergyA` along ANY strictly
increasing subsequence `ρ : ℕ → ℕ` of `L.φ`. -/
theorem InvadingLimits.hasSliceL2BoundOn_and_scaledEnergyA_le (L : InvadingLimits T u π)
    {z₀ : Spacetime3} (hz₀ : z₀.2 ≤ 0) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {ρ : ℕ → ℕ} (hρ_mono : StrictMono ρ)
    (hA : ∀ᶠ k in atTop, HasSliceL2BoundOn (u (L.φ (ρ k))) z₀ a ∧
      scaledEnergyA (u (L.φ (ρ k))) z₀ a ≤ M) :
    HasSliceL2BoundOn L.v z₀ a ∧ scaledEnergyA L.v z₀ a ≤ M := by
  classical
  let b : ℝ := ‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1
  have hb : 0 < b := covering_radius_pos ha
  have hball_sub : euclidBall z₀.1 a ⊆ unitBall b := euclidBall_subset_covering
  have hI_sub : Ioo (z₀.2 - a ^ 2) z₀.2 ⊆ Icc (-(b ^ 2)) 0 := ioo_subset_covering_icc hz₀ ha
  have hN_ex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      (HasSliceL2BoundOn (u (L.φ (ρ k))) z₀ a ∧ scaledEnergyA (u (L.φ (ρ k))) z₀ a ≤ M) ∧
      ∀ t ∈ Icc (-(b ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u (L.φ (ρ k)) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall b) volume ∧
        (∫ x in unitBall b, ‖u (L.φ (ρ k)) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) <
          (1 / 2 : ℝ) ^ j := by
    intro j
    have hl98_j := hρ_mono.tendsto_atTop.eventually (L.uniform_l98 b hb ((1 / 2 : ℝ) ^ j)
      (by positivity))
    exact eventually_atTop.mp (hA.and hl98_j)
  let base : ℕ → ℕ := fun j ↦ Classical.choose (hN_ex j)
  have hbase : ∀ j, ∀ k ≥ base j,
      (HasSliceL2BoundOn (u (L.φ (ρ k))) z₀ a ∧ scaledEnergyA (u (L.φ (ρ k))) z₀ a ≤ M) ∧
      ∀ t ∈ Icc (-(b ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u (L.φ (ρ k)) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall b) volume ∧
        (∫ x in unitBall b, ‖u (L.φ (ρ k)) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) <
          (1 / 2 : ℝ) ^ j := fun j ↦ Classical.choose_spec (hN_ex j)
  let σ : ℕ → ℕ := Nat.rec (base 0) fun j prev ↦ max (prev + 1) (base (j + 1))
  have hbase_le : ∀ j, base j ≤ σ j := by
    intro j; cases j with | zero => exact le_rfl | succ j => exact le_max_right _ _
  have hσ_spec : ∀ j,
      (HasSliceL2BoundOn (u (L.φ (ρ (σ j)))) z₀ a ∧
        scaledEnergyA (u (L.φ (ρ (σ j)))) z₀ a ≤ M) ∧
      ∀ t ∈ Icc (-(b ^ 2)) 0,
        IntegrableOn (fun x ↦ ‖u (L.φ (ρ (σ j))) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall b) volume ∧
        (∫ x in unitBall b, ‖u (L.φ (ρ (σ j))) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) <
          (1 / 2 : ℝ) ^ j :=
    fun j ↦ hbase j (σ j) (hbase_le j)
  have hae_conv_t : ∀ t ∈ Icc (-(b ^ 2)) 0, ∀ᵐ x ∂volume.restrict (euclidBall z₀.1 a),
      Tendsto (fun j ↦ u (L.φ (ρ (σ j))) (x, t)) atTop (𝓝 (L.v (x, t))) := by
    intro t ht
    let g : ℕ → Vec3 → ENNReal := fun j x ↦
      ENNReal.ofReal (‖u (L.φ (ρ (σ j))) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))
    have hg_m : ∀ j, AEMeasurable (g j) (volume.restrict (unitBall b)) := fun j ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hσ_spec j).2 t ht).1.aestronglyMeasurable.aemeasurable
    have hlint_lt : ∫⁻ x in unitBall b, ∑' j : ℕ, g j x < ⊤ := by
      rw [lintegral_tsum hg_m]
      have hterm : ∀ j, ∫⁻ x in unitBall b, g j x ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
        intro j
        rw [← ofReal_integral_eq_lintegral_ofReal ((hσ_spec j).2 t ht).1
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal ((hσ_spec j).2 t ht).2.le
      exact (tsum_le_tsum hterm).trans_lt tsum_ofReal_half_pow_lt_top
    have hfin : ∀ᵐ x ∂volume.restrict (unitBall b), (∑' j : ℕ, g j x) < ⊤ :=
      ae_lt_top' (AEMeasurable.tsum hg_m) hlint_lt.ne
    refine ae_restrict_of_ae_restrict_of_subset hball_sub (hfin.mono fun x hx ↦ ?_)
    let rseq : ℕ → ℝ≥0 := fun j ↦
      ⟨‖u (L.φ (ρ (σ j))) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ),
        Real.rpow_nonneg (norm_nonneg _) _⟩
    have hcoe : ∀ j, (rseq j : ENNReal) = g j x := fun j ↦
      (ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg (norm_nonneg _) _)).symm
    have hsum : Summable rseq := ENNReal.tsum_coe_ne_top_iff_summable.mp (by
      have heq : (∑' j : ℕ, (rseq j : ENNReal)) = ∑' j : ℕ, g j x := tsum_congr hcoe
      rw [heq]; exact hx.ne)
    have hpow_zero : Tendsto (fun j ↦ ‖u (L.φ (ρ (σ j))) (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ))
        atTop (𝓝 0) := (NNReal.summable_coe.mpr hsum).tendsto_atTop_zero
    have hnorm_zero : Tendsto (fun j ↦ ‖u (L.φ (ρ (σ j))) (x, t) - L.v (x, t)‖) atTop (𝓝 0) := by
      have hcont := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 8 / 9)).tendsto 0
      rw [Real.zero_rpow (by norm_num)] at hcont
      refine (hcont.comp hpow_zero).congr fun j ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  have hslice_j : ∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      MemLp (fun x ↦ u (L.φ (ρ (σ j))) (x, t)) 2 (volume.restrict (euclidBall z₀.1 a)) ∧
      (∫ x in euclidBall z₀.1 a, ‖u (L.φ (ρ (σ j))) (x, t)‖ ^ 2) ≤ a * M := fun j ↦
    (ae_setIntegral_ball_norm_sq_le_scaledEnergyA ha (hσ_spec j).1.1).mono fun t ⟨hlp, hle⟩ ↦
      ⟨hlp, hle.trans (mul_le_mul_of_nonneg_left (hσ_spec j).1.2 ha.le)⟩
  have hfatou_ae : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      MemLp (fun x ↦ L.v (x, t)) 2 (volume.restrict (euclidBall z₀.1 a)) ∧
      (∫ x in euclidBall z₀.1 a, ‖L.v (x, t)‖ ^ 2) ≤ a * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hslice_j] with t ht hall
    have hconv_x := hae_conv_t t (hI_sub ht)
    have hv_m : AEStronglyMeasurable (fun x ↦ L.v (x, t))
        (volume.restrict (euclidBall z₀.1 a)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun j ↦ (hall j).1.aestronglyMeasurable) hconv_x
    let f : ℕ → Vec3 → ENNReal := fun j x ↦ ENNReal.ofReal (‖u (L.φ (ρ (σ j))) (x, t)‖ ^ 2)
    have hf_m : ∀ j, AEMeasurable (f j) (volume.restrict (euclidBall z₀.1 a)) := fun j ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hall j).1.aestronglyMeasurable.norm.pow 2).aemeasurable
    have hlim_ae : (fun x ↦ ENNReal.ofReal (‖L.v (x, t)‖ ^ 2)) =ᵐ[
        volume.restrict (euclidBall z₀.1 a)]
        fun x ↦ liminf (fun j ↦ f j x) atTop := by
      filter_upwards [hconv_x] with x hx
      have htend : Tendsto (fun j ↦ f j x) atTop (𝓝 (ENNReal.ofReal (‖L.v (x, t)‖ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.norm.pow 2)
      exact htend.liminf_eq.symm
    have hfatou : ∫⁻ x in euclidBall z₀.1 a, ENNReal.ofReal (‖L.v (x, t)‖ ^ 2) ≤
        ENNReal.ofReal (a * M) := by
      rw [lintegral_congr_ae hlim_ae]
      refine (lintegral_liminf_le' hf_m).trans ?_
      refine liminf_le_of_frequently_le' (Eventually.of_forall fun j ↦ ?_).frequently
      have hj_int : Integrable (fun x ↦ ‖u (L.φ (ρ (σ j))) (x, t)‖ ^ 2)
          (volume.restrict (euclidBall z₀.1 a)) :=
        (memLp_two_iff_integrable_sq_norm (hall j).1.aestronglyMeasurable).mp (hall j).1
      rw [← ofReal_integral_eq_lintegral_ofReal hj_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hall j).2
    have hfin : (∫⁻ x in euclidBall z₀.1 a, ‖‖L.v (x, t)‖ ^ 2‖ₑ) < ⊤ := by
      refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := a * M))
      refine (lintegral_congr fun x ↦ ?_).trans_le hfatou
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    have hv_sq_int : Integrable (fun x ↦ ‖L.v (x, t)‖ ^ 2)
        (volume.restrict (euclidBall z₀.1 a)) := ⟨hv_m.norm.pow 2, hfin⟩
    have hv_lp : MemLp (fun x ↦ L.v (x, t)) 2 (volume.restrict (euclidBall z₀.1 a)) :=
      (memLp_two_iff_integrable_sq_norm hv_m).mpr hv_sq_int
    refine ⟨hv_lp, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le hM),
      ofReal_integral_eq_lintegral_ofReal hv_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hfatou
  have hbdd_v : HasSliceL2BoundOn L.v z₀ a := ⟨a * M, mul_nonneg ha.le hM, hfatou_ae⟩
  refine ⟨hbdd_v, (scaledEnergyA_le_iff ha hbdd_v).mpr ⟨hM, hfatou_ae.mono fun t ht ↦ ?_⟩⟩
  exact (inv_mul_le_iff₀ ha).mpr ht.2

end SliceL2Fatou

/-! ### Strong $L^3$ convergence on backward parabolic cylinders -/

section StrongL3

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

/-- Strong $L^3$ and norm-cube convergence on every backward parabolic cylinder
$Q(z_0, a)$ ($z_0.2 \le 0$, $a > 0$). -/
theorem InvadingLimits.strong_l3_parabolicCyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {z₀ : Spacetime3} (hz₀ : z₀.2 ≤ 0) {a : ℝ} (ha : 0 < a) :
    HasSliceL2BoundOn L.v z₀ a ∧
    IntegrableOn (fun z ↦ ‖L.v z‖ ^ (10 / 3 : ℝ)) (parabolicCyl z₀ a) volume ∧
    IntegrableOn (fun z ↦ ‖L.v z‖ ^ 3) (parabolicCyl z₀ a) volume ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      IntegrableOn (fun z ↦ ‖u (L.φ k) z‖ ^ 3) (parabolicCyl z₀ a) volume ∧
      (∫ z in parabolicCyl z₀ a, ‖u (L.φ k) z‖ ^ 3) ≤ K) ∧
    Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ a, ‖u (L.φ k) z - L.v z‖ ^ 3) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ a, ‖u (L.φ k) z‖ ^ 3) atTop
      (𝓝 (∫ z in parabolicCyl z₀ a, ‖L.v z‖ ^ 3)) := by
  classical
  let Q : Set Spacetime3 := parabolicCyl z₀ a
  let R : ℝ := ‖z₀.1‖ + a + 1
  let S : ℝ := -z₀.2 + a ^ 2 + 1
  have hR : 0 < R := by have : 0 ≤ ‖z₀.1‖ := norm_nonneg _; linarith
  have hS : 0 < S := by nlinarith [sq_pos_of_pos ha]
  have hB_sub : euclidBall z₀.1 a ⊆ unitBall R := by
    intro x hx
    rw [mem_unitBall_iff]
    rw [mem_euclidBall_iff, dist_eq_norm] at hx
    have htri : ‖x‖ ≤ ‖x - z₀.1‖ + ‖z₀.1‖ := by
      calc ‖x‖ = ‖(x - z₀.1) + z₀.1‖ := by abel_nf
        _ ≤ ‖x - z₀.1‖ + ‖z₀.1‖ := norm_add_le _ _
    linarith
  have hI_sub : Ioo (z₀.2 - a ^ 2) z₀.2 ⊆ Ioo (-S) 0 := by
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hQ_sub : Q ⊆ unitBall R ×ˢ Ioo (-S) 0 := by
    have hQeq : Q = euclidBall z₀.1 a ×ˢ Ioo (z₀.2 - a ^ 2) z₀.2 := by
      dsimp only [Q]; rw [parabolicCyl_def, euclidBall_def]
    rw [hQeq]
    exact prod_mono hB_sub hI_sub
  obtain ⟨M, hM_nn, hM_ev⟩ := hbdd z₀ hz₀ a ha
  have hM_φ : ∀ᶠ k in atTop, HasSliceL2BoundOn (u (L.φ k)) z₀ a ∧
      scaledEnergyA (u (L.φ k)) z₀ a + scaledL3VelC (u (L.φ k)) z₀ a +
        scaledPressureD (π (L.φ k)) z₀ a + scaledDirichletE (u (L.φ k)) z₀ a ≤ M :=
    L.φ_mono.tendsto_atTop.eventually hM_ev
  have hA_φ : ∀ᶠ k in atTop, HasSliceL2BoundOn (u (L.φ k)) z₀ a ∧
      scaledEnergyA (u (L.φ k)) z₀ a ≤ M :=
    hM_φ.mono fun k ⟨hb_k, hsum_k⟩ ↦ ⟨hb_k, by
      have hC := essScaledC_nonneg (u (L.φ k)) z₀ a
      have hD := essScaledD_nonneg (π (L.φ k)) z₀ a
      have hE := essScaledE_nonneg (u (L.φ k)) z₀ ha.le
      linarith⟩
  have hv_A := L.hasSliceL2BoundOn_and_scaledEnergyA_le hz₀ ha hM_nn strictMono_id hA_φ
  have hv_m : AEStronglyMeasurable L.v (volume.restrict Q) :=
    (L.v_meas R hR S hS).mono_measure (Measure.restrict_mono hQ_sub le_rfl)
  have hH_int_Q : IntegrableOn (fun z ↦ velGradNormSq (L.H z)) Q volume :=
    (L.H_int R hR S hS).mono_set hQ_sub
  have hv_grad : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ L.v (x, t)) (fun x ↦ L.H (x, t)) :=
    (ae_restrict_of_ae_restrict_of_subset hI_sub
      (L.ae_hasWeakVelGradOn_limit hT_tend hsw hR hS)).mono fun _ ht ↦ ht.mono hB_sub
  have hv_103 : IntegrableOn (fun z ↦ ‖L.v z‖ ^ (10 / 3 : ℝ)) Q volume :=
    integrableOn_parabolicCyl_norm_rpow_ten_div_three ha hv_m hv_A.1 hH_int_Q hv_grad
  have hQ_fin : volume Q < ⊤ := volume_parabolicCyl_lt_top z₀ a
  have hv_3 : IntegrableOn (fun z ↦ ‖L.v z‖ ^ 3) Q volume :=
    integrableOn_norm_pow_three_of_ten_div_three hQ_fin hv_m hv_103
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  have hT_gt : ∀ᶠ k in atTop, S < T (L.φ k) := hT_sub.eventually_gt_atTop S
  let w : ℕ → Spacetime3 → Vec3 := fun k ↦ if S < T (L.φ k) then u (L.φ k) else L.v
  have hw_eq : ∀ᶠ k in atTop, w k = u (L.φ k) := hT_gt.mono fun k hk ↦ by simp [w, hk]
  have hw_meas : ∀ k, AEStronglyMeasurable (w k) (volume.restrict Q) := by
    intro k; dsimp only [w]; split_ifs with hk
    · have hsw_k := isSuitableWeakSolutionOn_iff.mp
        ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 R hR)
      have hsub_k : Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ k)) 0 :=
        hQ_sub.trans (prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith)))
      exact hsw_k.2.2.1.mono_measure (Measure.restrict_mono hsub_k le_rfl)
    · exact hv_m
  let K₁₀ : ℝ := ballH1L6Const * (a ^ (5 / 3 : ℝ)) * (M ^ (2 / 3 : ℝ)) * (M + M)
  have hw_103 : ∀ᶠ k in atTop,
      IntegrableOn (fun z ↦ ‖w k z‖ ^ (10 / 3 : ℝ)) Q volume ∧
      (∫ z in Q, ‖w k z‖ ^ (10 / 3 : ℝ)) ≤ K₁₀ := by
    refine (hT_gt.and hM_φ).mono fun k ⟨hkT, hb_k, hsum_k⟩ ↦ ?_
    rw [show w k = u (L.φ k) by simp [w, hkT]]
    have hsub_k : Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ k)) 0 :=
      hQ_sub.trans (prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith)))
    have hI_k : Ioo (z₀.2 - a ^ 2) z₀.2 ⊆ Ioo (-T (L.φ k)) 0 :=
      hI_sub.trans (Ioo_subset_Ioo_left (by linarith))
    have huk_m : AEStronglyMeasurable (u (L.φ k)) (volume.restrict Q) :=
      (isSuitableWeakSolutionOn_iff.mp
        ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 R hR)).2.2.1.mono_measure
        (Measure.restrict_mono hsub_k le_rfl)
    have hGk := L.global_G (L.φ k) R hR
    have hGk_int : IntegrableOn (fun z ↦ velGradNormSq (L.G (L.φ k) z)) Q volume :=
      hGk.2.2.1.mono_set hsub_k
    have hGk_grad : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
        HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (L.φ k) (x, t))
          (fun x ↦ L.G (L.φ k) (x, t)) := by
      obtain ⟨_, _, hs⟩ := hGk.1
      exact (ae_restrict_of_ae_restrict_of_subset hI_k hs).mono fun _ ht ↦ ht.2.2.mono hB_sub
    refine ⟨integrableOn_parabolicCyl_norm_rpow_ten_div_three ha huk_m hb_k hGk_int hGk_grad, ?_⟩
    have hA_nn := scaledEnergyA_nonneg (u (L.φ k)) z₀ ha.le
    have hC_nn := essScaledC_nonneg (u (L.φ k)) z₀ a
    have hD_nn := essScaledD_nonneg (π (L.φ k)) z₀ a
    have hE_nn := essScaledE_nonneg (u (L.φ k)) z₀ ha.le
    exact (setIntegral_parabolicCyl_norm_rpow_ten_div_three_le ha huk_m hb_k hGk_int hGk_grad).trans
      (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn (by linarith) (by norm_num))
          (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg ha.le _)))
        (add_le_add (by linarith) (by linarith)) (add_nonneg hE_nn hA_nn)
        (mul_nonneg (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg ha.le _))
          (Real.rpow_nonneg hM_nn _)))
  let b : ℝ := ‖z₀.1‖ + a + Real.sqrt (a ^ 2 - z₀.2) + 1
  have hb : 0 < b := covering_radius_pos ha
  have hball_b : euclidBall z₀.1 a ⊆ unitBall b := euclidBall_subset_covering
  have hI_b : Ioo (z₀.2 - a ^ 2) z₀.2 ⊆ Icc (-(b ^ 2)) 0 := ioo_subset_covering_icc hz₀ ha
  have hl98_w : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Ioo (z₀.2 - a ^ 2) z₀.2,
      IntegrableOn (fun x ↦ ‖w k (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) (euclidBall z₀.1 a) volume ∧
      (∫ x in euclidBall z₀.1 a, ‖w k (x, t) - L.v (x, t)‖ ^ (9 / 8 : ℝ)) < ε := by
    intro ε hε
    refine ((L.uniform_l98 b hb ε hε).and hw_eq).mono fun k ⟨hk, hweq⟩ t ht ↦ ?_
    rw [hweq]
    obtain ⟨hint_b, hlt_b⟩ := hk t (hI_b ht)
    refine ⟨hint_b.mono_set hball_b, lt_of_le_of_lt ?_ hlt_b⟩
    exact setIntegral_mono_set hint_b
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall hball_b)
  have hl3_w : Tendsto (fun k ↦ ∫ z in Q, ‖w k z - L.v z‖ ^ 3) atTop (𝓝 0) :=
    tendsto_setIntegral_parabolicCyl_norm_pow_three_of_uniform_l98 ha hw_meas hv_m hw_103 hv_103
      hl98_w
  have hl3_u : Tendsto (fun k ↦ ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3) atTop (𝓝 0) :=
    hl3_w.congr' (hw_eq.mono fun k hweq ↦ by rw [hweq])
  have hu3_bd : ∀ᶠ k in atTop,
      IntegrableOn (fun z ↦ ‖u (L.φ k) z‖ ^ 3) Q volume ∧
      (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) ≤ a ^ 2 * M := by
    refine (hw_103.and (hw_eq.and hM_φ)).mono fun k ⟨⟨h103_k, _⟩, hweq, _, hsum_k⟩ ↦ ?_
    have hint3 : IntegrableOn (fun z ↦ ‖u (L.φ k) z‖ ^ 3) Q volume := by
      have hm_k := hw_meas k
      rw [hweq] at hm_k h103_k
      exact integrableOn_norm_pow_three_of_ten_div_three hQ_fin hm_k h103_k
    have hA_nn := scaledEnergyA_nonneg (u (L.φ k)) z₀ ha.le
    have hD_nn := essScaledD_nonneg (π (L.φ k)) z₀ a
    have hE_nn := essScaledE_nonneg (u (L.φ k)) z₀ ha.le
    have hC_le : scaledL3VelC (u (L.φ k)) z₀ a ≤ M := by linarith
    rw [scaledL3VelC_apply] at hC_le
    exact ⟨hint3, (inv_mul_le_iff₀ (sq_pos_of_pos ha)).mp hC_le⟩
  have hcube_tend : Tendsto (fun k ↦ ∫ z in Q, ‖u (L.φ k) z‖ ^ 3) atTop
      (𝓝 (∫ z in Q, ‖L.v z‖ ^ 3)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Ctot : ℝ := a ^ 2 * M + (∫ z in Q, ‖L.v z‖ ^ 3) + 1
    have hCtot_pos : 0 < Ctot := by
      have : 0 ≤ ∫ z in Q, ‖L.v z‖ ^ 3 :=
        setIntegral_nonneg (measurableSet_parabolicCyl z₀ a) fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
      have : 0 ≤ a ^ 2 * M := mul_nonneg (sq_nonneg a) hM_nn
      dsimp [Ctot]; linarith
    let δ : ℝ := ε / (4 * Ctot)
    have hδ : 0 < δ := by positivity
    have hdiff_small : ∀ᶠ k in atTop, ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3 <
        ε * δ ^ 2 / 8 :=
      (tendsto_order.mp hl3_u).2 (ε * δ ^ 2 / 8) (by positivity)
    refine (hu3_bd.and (hw_eq.and hdiff_small)).mono fun k ⟨⟨hint_k, hle_k⟩, hweq, hsm_k⟩ ↦ ?_
    rw [Real.dist_eq, ← integral_sub hint_k hv_3]
    have hm_k : AEStronglyMeasurable (u (L.φ k)) (volume.restrict Q) := hweq ▸ hw_meas k
    have hdiff_3 : IntegrableOn (fun z ↦ ‖u (L.φ k) z - L.v z‖ ^ 3) Q volume :=
      integrableOn_norm_sub_pow_three hm_k hv_m hint_k hv_3
    have h1_int : IntegrableOn (fun z ↦ δ * ‖u (L.φ k) z‖ ^ 3) Q volume := hint_k.const_mul δ
    have h2_int : IntegrableOn (fun z ↦ δ * ‖L.v z‖ ^ 3) Q volume := hv_3.const_mul δ
    have h12_int : IntegrableOn (fun z ↦ δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3) Q volume :=
      h1_int.add h2_int
    have h3_int : IntegrableOn (fun z ↦ 2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) Q volume :=
      hdiff_3.const_mul (2 * (δ ^ 2)⁻¹)
    have hdom : IntegrableOn
        (fun z ↦ 2 * (δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3 +
          2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3)) Q volume :=
      (h12_int.add h3_int).const_mul 2
    have hpt : ∀ z : Spacetime3, ‖‖u (L.φ k) z‖ ^ 3 - ‖L.v z‖ ^ 3‖ ≤
        2 * (δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3 +
          2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) := by
      intro z
      rw [Real.norm_eq_abs]
      have h1 := mul_sq_le_add_cube (norm_nonneg (u (L.φ k) z - L.v z))
        (norm_nonneg (u (L.φ k) z)) hδ
      have h2 := mul_sq_le_add_cube (norm_nonneg (u (L.φ k) z - L.v z))
        (norm_nonneg (L.v z)) hδ
      calc |‖u (L.φ k) z‖ ^ 3 - ‖L.v z‖ ^ 3|
          ≤ 2 * ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2) :=
            abs_cube_sub_cube_le _ _
        _ = 2 * (‖u (L.φ k) z - L.v z‖ * ‖u (L.φ k) z‖ ^ 2 +
              ‖u (L.φ k) z - L.v z‖ * ‖L.v z‖ ^ 2) := by ring
        _ ≤ 2 * ((δ * ‖u (L.φ k) z‖ ^ 3 + (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) +
              (δ * ‖L.v z‖ ^ 3 + (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) zero_le_two
        _ = 2 * (δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3 +
              2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) := by ring
    have hbd : |∫ z in Q, (‖u (L.φ k) z‖ ^ 3 - ‖L.v z‖ ^ 3)| ≤
        2 * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + δ * (∫ z in Q, ‖L.v z‖ ^ 3) +
          2 * (δ ^ 2)⁻¹ * (∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hint_k.sub hv_3).norm hdom hpt).trans_eq ?_
      rw [integral_const_mul, integral_add h12_int h3_int, integral_add h1_int h2_int,
        integral_const_mul, integral_const_mul, integral_const_mul]
    have hterm1 : 2 * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + δ * (∫ z in Q, ‖L.v z‖ ^ 3)) ≤
        ε / 2 := by
      have hsum : (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + (∫ z in Q, ‖L.v z‖ ^ 3) ≤ Ctot := by
        dsimp [Ctot]; linarith
      calc 2 * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + δ * (∫ z in Q, ‖L.v z‖ ^ 3))
          = 2 * δ * ((∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + (∫ z in Q, ‖L.v z‖ ^ 3)) := by ring
        _ ≤ 2 * δ * Ctot := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp [hCtot_pos.ne']; ring
    have hterm2 : 2 * (2 * (δ ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3) < ε / 2 := by
      calc 2 * (2 * (δ ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3)
          = 4 * (δ ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3 := by ring
        _ < 4 * (δ ^ 2)⁻¹ * (ε * δ ^ 2 / 8) :=
            mul_lt_mul_of_pos_left hsm_k (by positivity)
        _ = ε / 2 := by field_simp [hδ.ne']; ring
    linarith [hbd, hterm1, hterm2]
  exact ⟨hv_A.1, hv_103, hv_3, ⟨a ^ 2 * M, mul_nonneg (sq_nonneg a) hM_nn, hu3_bd⟩,
    hl3_u, hcube_tend⟩

end StrongL3

end IncompressibleNavierStokes

end
