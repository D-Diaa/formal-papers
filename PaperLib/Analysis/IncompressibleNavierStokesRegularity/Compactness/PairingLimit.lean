module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.StrongLimit
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.Normed.Lp.WeakCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Strong Cylinder Convergence and Weighted Pairing Limits

Derived from `InvadingLimits.strong_l3_parabolicCyl` in `Compactness.StrongLimit`, this module
provides strong $L^3$, $L^2$, weighted quadratic, bilinear, linear, cubic-advection, and
strong-$L^3 \times$ weak-$L^{3/2}$ pressure-velocity pairing convergence on arbitrary spacetime
cylinders $B_R \times (-S, 0)$ ($R, S > 0$).

## Main declarations
* `IncompressibleNavierStokes.InvadingLimits.strong_l3_cyl`
* `IncompressibleNavierStokes.InvadingLimits.tendsto_setIntegral_norm_sub_sq_cyl`
* `IncompressibleNavierStokes.InvadingLimits.tendsto_setIntegral_weighted_norm_sq_cyl`
* `IncompressibleNavierStokes.InvadingLimits.tendsto_setIntegral_weighted_mul_entry_cyl`
* `IncompressibleNavierStokes.InvadingLimits.tendsto_setIntegral_weighted_inner_cyl`
* `IncompressibleNavierStokes.InvadingLimits.tendsto_setIntegral_weighted_inner_norm_sq_cyl`
* `IncompressibleNavierStokes.InvadingLimits.tendsto_setIntegral_weighted_inner_pressure_cyl`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Elementary algebraic inequalities and $L^3 \to L^2$ integrability helpers -/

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

private lemma sq_le_add_cube {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    a ^ 2 ≤ r ^ 2 + r⁻¹ * a ^ 3 := by
  by_cases h : a ≤ r
  · have : a ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) h
    linarith [mul_nonneg (inv_nonneg.mpr hr.le) (pow_nonneg ha 3)]
  · push Not at h
    have h1 : 1 ≤ r⁻¹ * a := by rw [inv_mul_eq_div, one_le_div hr]; exact h.le
    have h2 : a ^ 2 ≤ r⁻¹ * a ^ 3 := by
      calc a ^ 2 = a ^ 2 * 1 := (mul_one _).symm
        _ ≤ a ^ 2 * (r⁻¹ * a) := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
        _ = r⁻¹ * a ^ 3 := by ring
    linarith [sq_nonneg r]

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

private lemma mul_le_add_sq {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    a * b ≤ δ * b ^ 2 + δ⁻¹ * a ^ 2 := by
  by_cases h : a ≤ δ * b
  · have : a * b ≤ δ * b ^ 2 := by nlinarith
    linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (sq_nonneg a)]
  · push Not at h
    have h1 : b ≤ δ⁻¹ * a := by rw [inv_mul_eq_div, le_div_iff₀' hδ]; linarith
    have h2 : a * b ≤ δ⁻¹ * a ^ 2 := by
      calc a * b ≤ a * (δ⁻¹ * a) := mul_le_mul_of_nonneg_left h1 ha
        _ = δ⁻¹ * a ^ 2 := by ring
    linarith [mul_nonneg hδ.le (sq_nonneg b)]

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

private lemma abs_norm_sq_sub_norm_sq_le (a b : Vec3) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have hfac : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma abs_inner_norm_sq_sub_le (a b c : Vec3) :
    |⟪a, c⟫ * ‖a‖ ^ 2 - ⟪b, c⟫ * ‖b‖ ^ 2| ≤ 2 * ‖c‖ * ‖a - b‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hsplit : ⟪a, c⟫ * ‖a‖ ^ 2 - ⟪b, c⟫ * ‖b‖ ^ 2 =
      ⟪a - b, c⟫ * ‖a‖ ^ 2 + ⟪b, c⟫ * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
    rw [inner_sub_left]; ring
  rw [hsplit]
  have h1 : |⟪a - b, c⟫ * ‖a‖ ^ 2| ≤ ‖a - b‖ * ‖c‖ * ‖a‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖a‖)]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (a - b) c) (sq_nonneg _)
  have h2 : |⟪b, c⟫ * (‖a‖ ^ 2 - ‖b‖ ^ 2)| ≤ ‖b‖ * ‖c‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    rw [abs_mul]
    exact mul_le_mul (abs_real_inner_le_norm b c) (abs_norm_sq_sub_norm_sq_le a b)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum : ‖a‖ ^ 2 + ‖b‖ * (‖a‖ + ‖b‖) ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  calc |⟪a - b, c⟫ * ‖a‖ ^ 2 + ⟪b, c⟫ * (‖a‖ ^ 2 - ‖b‖ ^ 2)|
      ≤ |⟪a - b, c⟫ * ‖a‖ ^ 2| + |⟪b, c⟫ * (‖a‖ ^ 2 - ‖b‖ ^ 2)| := abs_add_le _ _
    _ ≤ ‖a - b‖ * ‖c‖ * ‖a‖ ^ 2 + ‖b‖ * ‖c‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := add_le_add h1 h2
    _ = ‖c‖ * ‖a - b‖ * (‖a‖ ^ 2 + ‖b‖ * (‖a‖ + ‖b‖)) := by ring
    _ ≤ ‖c‖ * ‖a - b‖ * (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖c‖ * ‖a - b‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by ring

private lemma abs_coord_mul_sub_le (a b : Vec3) (i j : Fin 3) :
    |a i * a j - b i * b j| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have hsplit : a i * a j - b i * b j = (a i - b i) * a j + b i * (a j - b j) := by ring
  rw [hsplit]
  have h1 : |(a i - b i) * a j| ≤ ‖a - b‖ * ‖a‖ := by
    rw [abs_mul]
    have hi : |a i - b i| ≤ ‖a - b‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a - b) i
    have hj : |a j| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a j
    exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  have h2 : |b i * (a j - b j)| ≤ ‖b‖ * ‖a - b‖ := by
    rw [abs_mul]
    have hi : |b i| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b i
    have hj : |a j - b j| ≤ ‖a - b‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a - b) j
    exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  calc |(a i - b i) * a j + b i * (a j - b j)|
      ≤ |(a i - b i) * a j| + |b i * (a j - b j)| := abs_add_le _ _
    _ ≤ ‖a - b‖ * ‖a‖ + ‖b‖ * ‖a - b‖ := add_le_add h1 h2
    _ = ‖a - b‖ * (‖a‖ + ‖b‖) := by ring

private lemma integrableOn_norm_sq_of_pow_three {E : Set Spacetime3} (hE_fin : volume E < ⊤)
    {f : Spacetime3 → Vec3} (hf_m : AEStronglyMeasurable f (volume.restrict E))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) E volume) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ 2) E volume := by
  have hdom : IntegrableOn (fun z ↦ (1 : ℝ) + ‖f z‖ ^ 3) E volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hE_fin.ne)).add hf_3
  refine hdom.mono' (hf_m.norm.pow 2) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [one_pow, inv_one, one_mul] using sq_le_add_cube (norm_nonneg (f z)) zero_lt_one

private lemma integrableOn_norm_sub_sq {E : Set Spacetime3} {f g : Spacetime3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict E))
    (hg_m : AEStronglyMeasurable g (volume.restrict E))
    (hf_2 : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) E volume)
    (hg_2 : IntegrableOn (fun z ↦ ‖g z‖ ^ 2) E volume) :
    IntegrableOn (fun z ↦ ‖f z - g z‖ ^ 2) E volume := by
  refine ((hf_2.add hg_2).const_mul 2).mono' ((hf_m.sub hg_m).norm.pow 2)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have htri : ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
  have hsq : ‖f z - g z‖ ^ 2 ≤ (‖f z‖ + ‖g z‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (f z - g z), norm_nonneg (f z), norm_nonneg (g z)]) htri
  nlinarith [sq_nonneg (‖f z‖ - ‖g z‖)]

private lemma setIntegral_norm_sq_le_vol_add_cube {Q : Set Spacetime3} (hQ_fin : volume Q < ⊤)
    {f : Spacetime3 → Vec3} {K : ℝ} (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_3 : IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume) (hle : ∫ z in Q, ‖f z‖ ^ 3 ≤ K) :
    ∫ z in Q, ‖f z‖ ^ 2 ≤ volume.real Q + K := by
  have hf_2 := integrableOn_norm_sq_of_pow_three hQ_fin hf_m hf_3
  have h1_int : IntegrableOn (fun _ : Spacetime3 ↦ (1 : ℝ)) Q volume :=
    integrableOn_const (C := (1 : ℝ)) (hs := hQ_fin.ne)
  have hdom : IntegrableOn (fun z ↦ (1 : ℝ) + ‖f z‖ ^ 3) Q volume := h1_int.add hf_3
  have h1 := integral_mono hf_2 hdom fun z ↦ by
    simpa only [one_pow, inv_one, one_mul] using sq_le_add_cube (norm_nonneg (f z)) zero_lt_one
  rw [integral_add h1_int hf_3, setIntegral_const, smul_eq_mul, mul_one] at h1
  linarith

/-! ### Strong $L^3$, $L^2$, and weighted quadratic / bilinear / cubic / pressure pairings -/

section CylinderLimits

variable {T : ℕ → ℝ} {u : ℕ → Spacetime3 → Vec3} {π : ℕ → Spacetime3 → ℝ}

/-- Strong $L^3$ integrability, uniform bound, and convergence on any cylinder
$B_R \times (-S, 0)$ ($R, S > 0$). -/
theorem InvadingLimits.strong_l3_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    IntegrableOn (fun z ↦ ‖L.v z‖ ^ 3) (unitBall R ×ˢ Ioo (-S) 0) volume ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      AEStronglyMeasurable (u (L.φ k)) (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)) ∧
      IntegrableOn (fun z ↦ ‖u (L.φ k) z‖ ^ 3) (unitBall R ×ˢ Ioo (-S) 0) volume ∧
      (∫ z in unitBall R ×ˢ Ioo (-S) 0, ‖u (L.φ k) z‖ ^ 3) ≤ K) ∧
    Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, ‖u (L.φ k) z - L.v z‖ ^ 3) atTop (𝓝 0) := by
  obtain ⟨a, ha, _, hSa2, _, hQ_sub⟩ := cyl_subset_cover hR hS
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_meas : MeasurableSet Q := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  obtain ⟨_, _, hv3_a, ⟨K, hK_nn, hu3_a⟩, hl3_a, _⟩ :=
    L.strong_l3_parabolicCyl hT_tend hsw hbdd (z₀ := (0, 0)) le_rfl ha
  have hv3_Q : IntegrableOn (fun z ↦ ‖L.v z‖ ^ 3) Q volume := hv3_a.mono_set hQ_sub
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  have hT_gt : ∀ᶠ k in atTop, a ^ 2 + 1 < T (L.φ k) := hT_sub.eventually_gt_atTop (a ^ 2 + 1)
  have hu_ev : ∀ᶠ k in atTop,
      AEStronglyMeasurable (u (L.φ k)) (volume.restrict Q) ∧
      IntegrableOn (fun z ↦ ‖u (L.φ k) z‖ ^ 3) Q volume ∧
      (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) ≤ K := by
    refine (hT_gt.and hu3_a).mono fun k ⟨hkT, hint_a, hle_a⟩ ↦ ?_
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 R hR)
    have hsub_k : Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ k)) 0 :=
      prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
    refine ⟨hsw_k.2.2.1.mono_measure (Measure.restrict_mono hsub_k le_rfl),
      hint_a.mono_set hQ_sub, ?_⟩
    exact (setIntegral_mono_set hint_a
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3)
      (Eventually.of_forall hQ_sub)).trans hle_a
  have hQeq : unitBall a ×ˢ Ioo (-(a ^ 2)) 0 = parabolicCyl (0, 0) a := by
    rw [parabolicCyl_def, unitBall_def, euclidBall_def]; simp
  have hv_m_a : AEStronglyMeasurable L.v (volume.restrict (parabolicCyl (0, 0) a)) :=
    hQeq ▸ L.v_meas a ha (a ^ 2) (sq_pos_of_pos ha)
  have hdiff_le : ∀ᶠ k in atTop, (∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3) ≤
      ∫ z in parabolicCyl (0, 0) a, ‖u (L.φ k) z - L.v z‖ ^ 3 := by
    refine (hT_gt.and hu3_a).mono fun k ⟨hkT, hint_a, _⟩ ↦ ?_
    have hu_m_a : AEStronglyMeasurable (u (L.φ k)) (volume.restrict (parabolicCyl (0, 0) a)) := by
      have hsw_k := isSuitableWeakSolutionOn_iff.mp
        ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ k))).2 a ha)
      have hsub_k : parabolicCyl (0, 0) a ⊆ unitBall a ×ˢ Ioo (-T (L.φ k)) 0 := by
        rw [← hQeq]; exact prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
      exact hsw_k.2.2.1.mono_measure (Measure.restrict_mono hsub_k le_rfl)
    exact setIntegral_mono_set (integrableOn_norm_sub_pow_three hu_m_a hv_m_a hint_a hv3_a)
      (Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) 3) (Eventually.of_forall hQ_sub)
  refine ⟨hv3_Q, ⟨K, hK_nn, hu_ev⟩, squeeze_zero' (Eventually.of_forall fun _ ↦
    setIntegral_nonneg hQ_meas fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) hdiff_le hl3_a⟩

/-- Strong $L^2$ convergence on any cylinder $B_R \times (-S, 0)$ ($R, S > 0$). -/
theorem InvadingLimits.tendsto_setIntegral_norm_sub_sq_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, ‖u (L.φ k) z - L.v z‖ ^ 2) atTop (𝓝 0) := by
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_meas : MeasurableSet Q := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  obtain ⟨hv3, ⟨_, _, hu_ev⟩, hl3⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := Real.sqrt (ε / (2 * (volume.real Q + 1)))
  have hr_pos : 0 < r := by
    have : 0 ≤ volume.real Q := measureReal_nonneg
    positivity
  have hl3_ev := (tendsto_order.mp hl3).2 (r * ε / 2) (by positivity)
  refine (hu_ev.and hl3_ev).mono fun k ⟨⟨huk_m, huk_3, _⟩, hl3_lt⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hQ_meas fun _ _ ↦ sq_nonneg _)]
  have hdiff_3 : IntegrableOn (fun z ↦ ‖u (L.φ k) z - L.v z‖ ^ 3) Q volume :=
    integrableOn_norm_sub_pow_three huk_m (L.v_meas R hR S hS) huk_3 hv3
  have hdiff_2 : IntegrableOn (fun z ↦ ‖u (L.φ k) z - L.v z‖ ^ 2) Q volume :=
    integrableOn_norm_sq_of_pow_three hQ_fin (huk_m.sub (L.v_meas R hR S hS)) hdiff_3
  have hc_int : IntegrableOn (fun _ : Spacetime3 ↦ r ^ 2) Q volume :=
    integrableOn_const (C := r ^ 2) (hs := hQ_fin.ne)
  have hdom : IntegrableOn (fun z ↦ r ^ 2 + r⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) Q volume :=
    hc_int.add (hdiff_3.const_mul r⁻¹)
  have hle : (∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 2) ≤
      volume.real Q * r ^ 2 + r⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3 := by
    refine (integral_mono hdiff_2 hdom fun z ↦ sq_le_add_cube (norm_nonneg _) hr_pos).trans_eq ?_
    rw [integral_add hc_int (hdiff_3.const_mul r⁻¹), setIntegral_const, smul_eq_mul,
      integral_const_mul]
  have hr2 : r ^ 2 = ε / (2 * (volume.real Q + 1)) := by
    dsimp [r]; exact Real.sq_sqrt (by
      have : 0 ≤ volume.real Q := measureReal_nonneg; positivity)
  have h1 : volume.real Q * r ^ 2 ≤ ε / 2 := by
    have hpos : 0 < volume.real Q + 1 := by
      linarith [measureReal_nonneg (μ := (volume : Measure Spacetime3)) (s := Q)]
    rw [hr2]
    have heq : volume.real Q * (ε / (2 * (volume.real Q + 1))) =
        (ε / 2) * (volume.real Q / (volume.real Q + 1)) := by field_simp [hpos.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith))
      (half_pos hε).le).trans_eq (mul_one _)
  have h2 : r⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3 < ε / 2 := by
    calc r⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3
        < r⁻¹ * (r * ε / 2) := mul_lt_mul_of_pos_left hl3_lt (inv_pos.mpr hr_pos)
      _ = ε / 2 := by field_simp [hr_pos.ne']
  linarith

/-- Shared quadratic difference convergence engine on measurable `E ⊆ Q` for a family of scalar
integrands controlled by `B * ‖u_k - v‖ * (‖u_k‖ + ‖v‖)`. -/
private lemma tendsto_quadratic_error_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) {E : Set Spacetime3}
    (hE_sub : E ⊆ unitBall R ×ˢ Ioo (-S) 0)
    {f : ℕ → Spacetime3 → ℝ} {g : Spacetime3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg_int : IntegrableOn g E volume)
    (hf_int : ∀ᶠ k in atTop, IntegrableOn (f k) E volume)
    (hdiff_bd : ∀ k z, |f k z - g z| ≤
      B * (‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ + ‖L.v z‖))) :
    Tendsto (fun k ↦ ∫ z in E, f k z) atTop (𝓝 (∫ z in E, g z)) := by
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  have hQ_meas : MeasurableSet Q := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  obtain ⟨hv3, ⟨K, _, hu_ev⟩, _⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  have hl2 := L.tendsto_setIntegral_norm_sub_sq_cyl hT_tend hsw hbdd hR hS
  have hv_m := L.v_meas R hR S hS
  have hv2 : IntegrableOn (fun z ↦ ‖L.v z‖ ^ 2) Q volume :=
    integrableOn_norm_sq_of_pow_three hQ_fin hv_m hv3
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C2 : ℝ := volume.real Q + K + (∫ z in Q, ‖L.v z‖ ^ 2) + 1
  have hC2_pos : 0 < C2 := by
    have : 0 ≤ volume.real Q := measureReal_nonneg
    have : 0 ≤ ∫ z in Q, ‖L.v z‖ ^ 2 := setIntegral_nonneg hQ_meas fun _ _ ↦ sq_nonneg _
    have hK_nn : 0 ≤ K := by
      obtain ⟨k, _, _, hle⟩ := hu_ev.exists
      exact (setIntegral_nonneg hQ_meas fun _ _ ↦ pow_nonneg (norm_nonneg _) 3).trans hle
    dsimp [C2]; linarith
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by linarith
  let δ : ℝ := ε / (2 * B' * C2)
  have hδ : 0 < δ := by positivity
  have hl2_ev := (tendsto_order.mp hl2).2 (ε * δ / (4 * B')) (by positivity)
  refine (hu_ev.and (hf_int.and hl2_ev)).mono fun k ⟨⟨huk_m, huk_3, huk_le⟩, hfk_int, hl2_lt⟩ ↦ ?_
  have huk_2 := integrableOn_norm_sq_of_pow_three hQ_fin huk_m huk_3
  have huk_2_le := setIntegral_norm_sq_le_vol_add_cube hQ_fin huk_m huk_3 huk_le
  have hdiff_2 := integrableOn_norm_sub_sq huk_m hv_m huk_2 hv2
  have h1_int : IntegrableOn (fun z ↦ δ * ‖u (L.φ k) z‖ ^ 2) Q volume := huk_2.const_mul δ
  have h2_int : IntegrableOn (fun z ↦ δ * ‖L.v z‖ ^ 2) Q volume := hv2.const_mul δ
  have h12_int : IntegrableOn (fun z ↦ δ * ‖u (L.φ k) z‖ ^ 2 + δ * ‖L.v z‖ ^ 2) Q volume :=
    h1_int.add h2_int
  have h3_int : IntegrableOn (fun z ↦ 2 * δ⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 2) Q volume :=
    hdiff_2.const_mul (2 * δ⁻¹)
  have hdom_Q : IntegrableOn
      (fun z ↦ B' * (δ * ‖u (L.φ k) z‖ ^ 2 + δ * ‖L.v z‖ ^ 2 +
        2 * δ⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 2)) Q volume :=
    (h12_int.add h3_int).const_mul B'
  rw [Real.dist_eq, ← integral_sub hfk_int hg_int]
  have hpt : ∀ z : Spacetime3, ‖f k z - g z‖ ≤
      B' * (δ * ‖u (L.φ k) z‖ ^ 2 + δ * ‖L.v z‖ ^ 2 + 2 * δ⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 2) := by
    intro z
    rw [Real.norm_eq_abs]
    have h1 := mul_le_add_sq (norm_nonneg (u (L.φ k) z - L.v z)) (norm_nonneg (u (L.φ k) z)) hδ
    have h2 := mul_le_add_sq (norm_nonneg (u (L.φ k) z - L.v z)) (norm_nonneg (L.v z)) hδ
    have hmul : ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ + ‖L.v z‖) ≤
        δ * ‖u (L.φ k) z‖ ^ 2 + δ * ‖L.v z‖ ^ 2 + 2 * δ⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 2 := by
      calc ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ + ‖L.v z‖)
          = ‖u (L.φ k) z - L.v z‖ * ‖u (L.φ k) z‖ + ‖u (L.φ k) z - L.v z‖ * ‖L.v z‖ := by ring
        _ ≤ (δ * ‖u (L.φ k) z‖ ^ 2 + δ⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 2) +
              (δ * ‖L.v z‖ ^ 2 + δ⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 2) := add_le_add h1 h2
        _ = δ * ‖u (L.φ k) z‖ ^ 2 + δ * ‖L.v z‖ ^ 2 +
              2 * δ⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 2 := by ring
    exact (hdiff_bd k z).trans
      (mul_le_mul (by dsimp [B']; linarith) hmul (by positivity) hB'_pos.le)
  have hbd : |∫ z in E, (f k z - g z)| ≤
      B' * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 2) + δ * (∫ z in Q, ‖L.v z‖ ^ 2) +
        2 * δ⁻¹ * (∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 2)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hfk_int.sub hg_int).norm (hdom_Q.mono_set hE_sub) hpt).trans ?_
    refine (setIntegral_mono_set hdom_Q (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall hE_sub)).trans_eq ?_
    rw [integral_const_mul, integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have ht1 : B' * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 2) + δ * (∫ z in Q, ‖L.v z‖ ^ 2)) ≤ ε / 2 := by
    have hsum : (∫ z in Q, ‖u (L.φ k) z‖ ^ 2) + (∫ z in Q, ‖L.v z‖ ^ 2) ≤ C2 := by
      dsimp [C2]; linarith
    calc B' * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 2) + δ * (∫ z in Q, ‖L.v z‖ ^ 2))
        = B' * δ * ((∫ z in Q, ‖u (L.φ k) z‖ ^ 2) + (∫ z in Q, ‖L.v z‖ ^ 2)) := by ring
      _ ≤ B' * δ * C2 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp [hB'_pos.ne', hC2_pos.ne']
  have ht2 : B' * (2 * δ⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 2) < ε / 2 := by
    calc B' * (2 * δ⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 2)
        = (2 * B' * δ⁻¹) * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 2 := by ring
      _ < (2 * B' * δ⁻¹) * (ε * δ / (4 * B')) := mul_lt_mul_of_pos_left hl2_lt (by positivity)
      _ = ε / 2 := by field_simp [hB'_pos.ne', hδ.ne']; ring
  linarith [hbd, ht1, ht2]

/-- Weighted quadratic convergence $\iint_E \|u_{\varphi(k)}\|^2 w \to \iint_E \|v\|^2 w$ on any
subset $E \subseteq B_R \times (-S, 0)$ for any bounded measurable weight $w$. -/
theorem InvadingLimits.tendsto_setIntegral_weighted_norm_sq_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) {E : Set Spacetime3}
    (hE_sub : E ⊆ unitBall R ×ˢ Ioo (-S) 0)
    {w : Spacetime3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_m : AEStronglyMeasurable w (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)))
    (hw_bd : ∀ z, |w z| ≤ B) :
    Tendsto (fun k ↦ ∫ z in E, ‖u (L.φ k) z‖ ^ 2 * w z) atTop
      (𝓝 (∫ z in E, ‖L.v z‖ ^ 2 * w z)) := by
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  obtain ⟨hv3, ⟨_, _, hu_ev⟩, _⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  have hv2 := integrableOn_norm_sq_of_pow_three hQ_fin (L.v_meas R hR S hS) hv3
  have hw_m_E := hw_m.mono_measure (Measure.restrict_mono hE_sub le_rfl)
  have hv_m_E := (L.v_meas R hR S hS).mono_measure (Measure.restrict_mono hE_sub le_rfl)
  have hg_int : IntegrableOn (fun z ↦ ‖L.v z‖ ^ 2 * w z) E volume :=
    ((hv2.mono_set hE_sub).const_mul B).mono' ((hv_m_E.norm.pow 2).mul hw_m_E)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖L.v z‖), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hw_bd z) (sq_nonneg _))
  have hf_int : ∀ᶠ k in atTop, IntegrableOn (fun z ↦ ‖u (L.φ k) z‖ ^ 2 * w z) E volume := by
    refine hu_ev.mono fun k ⟨huk_m, huk_3, _⟩ ↦ ?_
    have huk_2 := integrableOn_norm_sq_of_pow_three hQ_fin huk_m huk_3
    have huk_m_E := huk_m.mono_measure (Measure.restrict_mono hE_sub le_rfl)
    refine ((huk_2.mono_set hE_sub).const_mul B).mono' ((huk_m_E.norm.pow 2).mul hw_m_E)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖u (L.φ k) z‖), mul_comm B]
        exact mul_le_mul_of_nonneg_left (hw_bd z) (sq_nonneg _))
  refine tendsto_quadratic_error_cyl L hT_tend hsw hbdd hR hS hE_sub hB hg_int hf_int fun k z ↦ ?_
  rw [← sub_mul, abs_mul, mul_comm B]
  exact mul_le_mul (abs_norm_sq_sub_norm_sq_le _ _) (hw_bd z) (abs_nonneg _) (by positivity)

/-- Weighted bilinear component convergence on $B_R \times (-S, 0)$ for bounded measurable $w$. -/
theorem InvadingLimits.tendsto_setIntegral_weighted_mul_entry_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (i j : Fin 3)
    {w : Spacetime3 → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_m : AEStronglyMeasurable w (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)))
    (hw_bd : ∀ z, |w z| ≤ B) :
    Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, u (L.φ k) z i * u (L.φ k) z j * w z)
      atTop (𝓝 (∫ z in unitBall R ×ˢ Ioo (-S) 0, L.v z i * L.v z j * w z)) := by
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  obtain ⟨hv3, ⟨_, _, hu_ev⟩, _⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  have hv_m := L.v_meas R hR S hS
  have hv2 := integrableOn_norm_sq_of_pow_three hQ_fin hv_m hv3
  have hcoord : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f (volume.restrict Q) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2) Q volume →
      IntegrableOn (fun z ↦ f z i * f z j * w z) Q volume := by
    intro f hf_m hf_2
    have hmi := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf_m
    have hmj := (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf_m
    refine (hf_2.const_mul B).mono' ((hmi.mul hmj).mul hw_m) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hi : |f z i| ≤ ‖f z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (f z) i
    have hj : |f z j| ≤ ‖f z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (f z) j
    have hsq : |f z i| * |f z j| ≤ ‖f z‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
    exact (mul_le_mul hsq (hw_bd z) (abs_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ B)
  have hg_int := hcoord hv_m hv2
  have hf_int := hu_ev.mono fun k ⟨huk_m, huk_3, _⟩ ↦
    hcoord huk_m (integrableOn_norm_sq_of_pow_three hQ_fin huk_m huk_3)
  refine tendsto_quadratic_error_cyl L hT_tend hsw hbdd hR hS Subset.rfl hB hg_int hf_int
    fun k z ↦ ?_
  rw [← sub_mul, abs_mul, mul_comm B]
  exact mul_le_mul (abs_coord_mul_sub_le _ _ i j) (hw_bd z) (abs_nonneg _) (by positivity)

/-- Weighted linear pairing convergence $\iint_Q \langle u_{\varphi(k)}, W \rangle \to
\iint_Q \langle v, W \rangle$ for bounded measurable $W : \mathrm{Spacetime3} \to \mathrm{Vec3}$. -/
theorem InvadingLimits.tendsto_setIntegral_weighted_inner_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    {W : Spacetime3 → Vec3} {B : ℝ} (hB : 0 ≤ B)
    (hW_m : AEStronglyMeasurable W (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)))
    (hW_bd : ∀ z, ‖W z‖ ≤ B) :
    Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, ⟪u (L.φ k) z, W z⟫) atTop
      (𝓝 (∫ z in unitBall R ×ˢ Ioo (-S) 0, ⟪L.v z, W z⟫)) := by
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_fin : volume Q < ⊤ := volume_cyl_lt_top R S
  obtain ⟨hv3, ⟨_, _, hu_ev⟩, hl3⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  have hv_m := L.v_meas R hR S hS
  have h1_of_3 : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f (volume.restrict Q) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume → IntegrableOn (fun z ↦ ⟪f z, W z⟫) Q volume := by
    intro f hf_m hf_3
    have hf2 := integrableOn_norm_sq_of_pow_three hQ_fin hf_m hf_3
    have hf1 : IntegrableOn (fun z ↦ ‖f z‖) Q volume :=
      ((integrableOn_const (C := (1 : ℝ)) (hs := hQ_fin.ne)).add hf2).mono' hf_m.norm
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
          simpa only [inv_one, one_mul] using le_add_sq (norm_nonneg (f z)) zero_lt_one)
    exact (hf1.const_mul B).mono' (hf_m.inner hW_m) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, mul_comm B]
      exact (abs_real_inner_le_norm (f z) (W z)).trans
        (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _)))
  have hvw_int := h1_of_3 hv_m hv3
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by linarith
  let r : ℝ := ε / (2 * B' * (volume.real Q + 1))
  have hr_pos : 0 < r := by
    have : 0 ≤ volume.real Q := measureReal_nonneg
    positivity
  have hl3_ev := (tendsto_order.mp hl3).2 (r ^ 2 * ε / (2 * B')) (by positivity)
  refine (hu_ev.and hl3_ev).mono fun k ⟨⟨huk_m, huk_3, _⟩, hl3_lt⟩ ↦ ?_
  have hukw_int := h1_of_3 huk_m huk_3
  have hdiff_3 := integrableOn_norm_sub_pow_three huk_m hv_m huk_3 hv3
  rw [Real.dist_eq, ← integral_sub hukw_int hvw_int]
  have hc_int : IntegrableOn (fun _ : Spacetime3 ↦ r) Q volume :=
    integrableOn_const (C := r) (hs := hQ_fin.ne)
  have hdom : IntegrableOn (fun z ↦ B' * (r + (r ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3)) Q volume :=
    (hc_int.add (hdiff_3.const_mul (r ^ 2)⁻¹)).const_mul B'
  have hpt : ∀ z : Spacetime3, ‖⟪u (L.φ k) z, W z⟫ - ⟪L.v z, W z⟫‖ ≤
      B' * (r + (r ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) := by
    intro z
    rw [Real.norm_eq_abs, ← inner_sub_left]
    calc |⟪u (L.φ k) z - L.v z, W z⟫|
        ≤ ‖u (L.φ k) z - L.v z‖ * ‖W z‖ := abs_real_inner_le_norm _ _
      _ ≤ (r + (r ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) * B' :=
          mul_le_mul (le_add_cube (norm_nonneg _) hr_pos)
            ((hW_bd z).trans (by dsimp [B']; linarith)) (norm_nonneg _) (by positivity)
      _ = B' * (r + (r ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) := mul_comm _ _
  have hbd : |∫ z in Q, (⟪u (L.φ k) z, W z⟫ - ⟪L.v z, W z⟫)| ≤
      B' * (volume.real Q * r + (r ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hukw_int.sub hvw_int).norm hdom hpt).trans_eq ?_
    rw [integral_const_mul, integral_add hc_int (hdiff_3.const_mul (r ^ 2)⁻¹),
      setIntegral_const, smul_eq_mul, integral_const_mul]
  have h1 : B' * (volume.real Q * r) ≤ ε / 2 := by
    have hpos : 0 < volume.real Q + 1 := by
      linarith [measureReal_nonneg (μ := (volume : Measure Spacetime3)) (s := Q)]
    dsimp [r]
    have heq : B' * (volume.real Q * (ε / (2 * B' * (volume.real Q + 1)))) =
        (ε / 2) * (volume.real Q / (volume.real Q + 1)) := by
      field_simp [hB'_pos.ne', hpos.ne']
    rw [heq]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith))
      (half_pos hε).le).trans_eq (mul_one _)
  have h2 : B' * ((r ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3) < ε / 2 := by
    calc B' * ((r ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3)
        < B' * ((r ^ 2)⁻¹ * (r ^ 2 * ε / (2 * B'))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hl3_lt (by positivity)) hB'_pos
      _ = ε / 2 := by field_simp [hB'_pos.ne', hr_pos.ne']
  linarith [hbd, mul_add B' (volume.real Q * r) ((r ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3)]

/-- Weighted cubic-advection convergence $\iint_Q \langle u_{\varphi(k)}, W \rangle
\|u_{\varphi(k)}\|^2 \to \iint_Q \langle v, W \rangle \|v\|^2$ on $B_R \times (-S, 0)$. -/
theorem InvadingLimits.tendsto_setIntegral_weighted_inner_norm_sq_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    {W : Spacetime3 → Vec3} {B : ℝ} (hB : 0 ≤ B)
    (hW_m : AEStronglyMeasurable W (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)))
    (hW_bd : ∀ z, ‖W z‖ ≤ B) :
    Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, ⟪u (L.φ k) z, W z⟫ * ‖u (L.φ k) z‖ ^ 2)
      atTop (𝓝 (∫ z in unitBall R ×ˢ Ioo (-S) 0, ⟪L.v z, W z⟫ * ‖L.v z‖ ^ 2)) := by
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_meas : MeasurableSet Q := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  obtain ⟨hv3, ⟨K, hK_nn, hu_ev⟩, hl3⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  have hv_m := L.v_meas R hR S hS
  have hcubic_int : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f (volume.restrict Q) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume →
      IntegrableOn (fun z ↦ ⟪f z, W z⟫ * ‖f z‖ ^ 2) Q volume := by
    intro f hf_m hf_3
    refine (hf_3.const_mul B).mono' ((hf_m.inner hW_m).mul (hf_m.norm.pow 2))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f z‖)]
    calc |⟪f z, W z⟫| * ‖f z‖ ^ 2
        ≤ (‖f z‖ * B) * ‖f z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _))) (sq_nonneg _)
      _ = B * ‖f z‖ ^ 3 := by ring
  have hvw_int := hcubic_int hv_m hv3
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B' : ℝ := B + 1
  have hB'_pos : 0 < B' := by linarith
  let C3 : ℝ := K + (∫ z in Q, ‖L.v z‖ ^ 3) + 1
  have hC3_pos : 0 < C3 := by
    have : 0 ≤ ∫ z in Q, ‖L.v z‖ ^ 3 :=
      setIntegral_nonneg hQ_meas fun _ _ ↦ pow_nonneg (norm_nonneg _) 3
    dsimp [C3]; linarith
  let δ : ℝ := ε / (4 * B' * C3)
  have hδ : 0 < δ := by positivity
  have hl3_ev := (tendsto_order.mp hl3).2 (ε * δ ^ 2 / (8 * B')) (by positivity)
  refine (hu_ev.and hl3_ev).mono fun k ⟨⟨huk_m, huk_3, huk_le⟩, hl3_lt⟩ ↦ ?_
  have hukw_int := hcubic_int huk_m huk_3
  have hdiff_3 := integrableOn_norm_sub_pow_three huk_m hv_m huk_3 hv3
  have h1_int : IntegrableOn (fun z ↦ δ * ‖u (L.φ k) z‖ ^ 3) Q volume := huk_3.const_mul δ
  have h2_int : IntegrableOn (fun z ↦ δ * ‖L.v z‖ ^ 3) Q volume := hv3.const_mul δ
  have h12_int : IntegrableOn (fun z ↦ δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3) Q volume :=
    h1_int.add h2_int
  have h3_int : IntegrableOn (fun z ↦ 2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) Q volume :=
    hdiff_3.const_mul (2 * (δ ^ 2)⁻¹)
  have hdom : IntegrableOn
      (fun z ↦ 2 * B' * (δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3 +
        2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3)) Q volume :=
    (h12_int.add h3_int).const_mul (2 * B')
  rw [Real.dist_eq, ← integral_sub hukw_int hvw_int]
  have hpt : ∀ z : Spacetime3,
      ‖⟪u (L.φ k) z, W z⟫ * ‖u (L.φ k) z‖ ^ 2 - ⟪L.v z, W z⟫ * ‖L.v z‖ ^ 2‖ ≤
      2 * B' * (δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3 +
        2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) := by
    intro z
    rw [Real.norm_eq_abs]
    have h1 := mul_sq_le_add_cube (norm_nonneg (u (L.φ k) z - L.v z))
      (norm_nonneg (u (L.φ k) z)) hδ
    have h2 := mul_sq_le_add_cube (norm_nonneg (u (L.φ k) z - L.v z)) (norm_nonneg (L.v z)) hδ
    have hW_le : ‖W z‖ ≤ B' := (hW_bd z).trans (by dsimp [B']; linarith)
    calc |⟪u (L.φ k) z, W z⟫ * ‖u (L.φ k) z‖ ^ 2 - ⟪L.v z, W z⟫ * ‖L.v z‖ ^ 2|
        ≤ 2 * ‖W z‖ * ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2) :=
          abs_inner_norm_sq_sub_le _ _ _
      _ ≤ 2 * B' * ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2) := by
          have hnn : 0 ≤ ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2) := by positivity
          calc 2 * ‖W z‖ * ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2)
              = (2 * ‖W z‖) * (‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2)) := by
                  ring
            _ ≤ (2 * B') * (‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) hnn
            _ = 2 * B' * ‖u (L.φ k) z - L.v z‖ * (‖u (L.φ k) z‖ ^ 2 + ‖L.v z‖ ^ 2) := by ring
      _ = 2 * B' * (‖u (L.φ k) z - L.v z‖ * ‖u (L.φ k) z‖ ^ 2 +
            ‖u (L.φ k) z - L.v z‖ * ‖L.v z‖ ^ 2) := by ring
      _ ≤ 2 * B' * ((δ * ‖u (L.φ k) z‖ ^ 3 + (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) +
            (δ * ‖L.v z‖ ^ 3 + (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 2 * B' * (δ * ‖u (L.φ k) z‖ ^ 3 + δ * ‖L.v z‖ ^ 3 +
            2 * (δ ^ 2)⁻¹ * ‖u (L.φ k) z - L.v z‖ ^ 3) := by ring
  have hbd : |∫ z in Q, (⟪u (L.φ k) z, W z⟫ * ‖u (L.φ k) z‖ ^ 2 -
      ⟪L.v z, W z⟫ * ‖L.v z‖ ^ 2)| ≤
      2 * B' * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + δ * (∫ z in Q, ‖L.v z‖ ^ 3) +
        2 * (δ ^ 2)⁻¹ * (∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hukw_int.sub hvw_int).norm hdom hpt).trans_eq ?_
    rw [integral_const_mul, integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have ht1 : 2 * B' * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + δ * (∫ z in Q, ‖L.v z‖ ^ 3)) ≤
      ε / 2 := by
    have hsum : (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + (∫ z in Q, ‖L.v z‖ ^ 3) ≤ C3 := by
      dsimp [C3]; linarith
    calc 2 * B' * (δ * (∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + δ * (∫ z in Q, ‖L.v z‖ ^ 3))
        = 2 * B' * δ * ((∫ z in Q, ‖u (L.φ k) z‖ ^ 3) + (∫ z in Q, ‖L.v z‖ ^ 3)) := by ring
      _ ≤ 2 * B' * δ * C3 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 2 := by dsimp [δ]; field_simp [hB'_pos.ne', hC3_pos.ne']; ring
  have ht2 : 2 * B' * (2 * (δ ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3) < ε / 2 := by
    calc 2 * B' * (2 * (δ ^ 2)⁻¹ * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3)
        = (4 * B' * (δ ^ 2)⁻¹) * ∫ z in Q, ‖u (L.φ k) z - L.v z‖ ^ 3 := by ring
      _ < (4 * B' * (δ ^ 2)⁻¹) * (ε * δ ^ 2 / (8 * B')) :=
          mul_lt_mul_of_pos_left hl3_lt (by positivity)
      _ = ε / 2 := by field_simp [hB'_pos.ne', hδ.ne']; ring
  linarith [hbd, ht1, ht2]

/-- Strong-$L^3 \times$ weak-$L^{3/2}$ pressure-velocity pairing convergence on
$B_R \times (-S, 0)$ for any bounded measurable $W : \mathrm{Spacetime3} \to \mathrm{Vec3}$. -/
theorem InvadingLimits.tendsto_setIntegral_weighted_inner_pressure_cyl (L : InvadingLimits T u π)
    (hT_tend : Tendsto T atTop atTop)
    (hsw : ∀ k, IsLocallySuitableWeakSolutionOnSlab (-T k) 0 (u k) (π k))
    (hbdd : ∀ z₀ : Spacetime3, z₀.2 ≤ 0 → ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop, HasSliceL2BoundOn (u k) z₀ a ∧ scaledEnergyA (u k) z₀ a +
        scaledL3VelC (u k) z₀ a + scaledPressureD (π k) z₀ a + scaledDirichletE (u k) z₀ a ≤ M)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    {W : Spacetime3 → Vec3} {B : ℝ}
    (hW_m : AEStronglyMeasurable W (volume.restrict (unitBall R ×ˢ Ioo (-S) 0)))
    (hW_bd : ∀ z, ‖W z‖ ≤ B) :
    Tendsto (fun k ↦ ∫ z in unitBall R ×ˢ Ioo (-S) 0, π (L.φ k) z * ⟪u (L.φ k) z, W z⟫)
      atTop (𝓝 (∫ z in unitBall R ×ˢ Ioo (-S) 0, L.π' z * ⟪L.v z, W z⟫)) := by
  let Q : Set Spacetime3 := unitBall R ×ˢ Ioo (-S) 0
  have hQ_meas : MeasurableSet Q := (isOpen_euclidBall 0 R).measurableSet.prod measurableSet_Ioo
  obtain ⟨a, ha, _, hSa2, _, hQ_sub_a⟩ := cyl_subset_cover hR hS
  obtain ⟨M, _, hM_ev⟩ := hbdd (0, 0) le_rfl a ha
  have hM_φ := L.φ_mono.tendsto_atTop.eventually hM_ev
  obtain ⟨hv3, ⟨_, _, hu_ev⟩, hl3⟩ := L.strong_l3_cyl hT_tend hsw hbdd hR hS
  have hT_sub : Tendsto (fun k ↦ T (L.φ k)) atTop atTop := hT_tend.comp L.φ_mono.tendsto_atTop
  have hT_gt : ∀ᶠ k in atTop, a ^ 2 + 1 < T (L.φ k) := hT_sub.eventually_gt_atTop (a ^ 2 + 1)
  have hall_ev : ∀ᶠ k in atTop, (a ^ 2 + 1 < T (L.φ k)) ∧
      (AEStronglyMeasurable (u (L.φ k)) (volume.restrict Q) ∧
        IntegrableOn (fun z ↦ ‖u (L.φ k) z‖ ^ 3) Q volume) ∧
      (HasSliceL2BoundOn (u (L.φ k)) (0, 0) a ∧
        scaledEnergyA (u (L.φ k)) (0, 0) a + scaledL3VelC (u (L.φ k)) (0, 0) a +
          scaledPressureD (π (L.φ k)) (0, 0) a + scaledDirichletE (u (L.φ k)) (0, 0) a ≤ M) :=
    (hT_gt.and (hu_ev.and hM_φ)).mono fun k ⟨hkT, ⟨hm, h3, _⟩, hMk⟩ ↦ ⟨hkT, ⟨hm, h3⟩, hMk⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hall_ev
  let πs : ℕ → Spacetime3 → ℝ := fun k ↦ π (L.φ (k + K₀))
  let hs : ℕ → Spacetime3 → ℝ := fun k z ↦ ⟪u (L.φ (k + K₀)) z, W z⟫
  let h₀ : Spacetime3 → ℝ := fun z ↦ ⟪L.v z, W z⟫
  have hπm : ∀ k, AEStronglyMeasurable (πs k) (volume.restrict Q) := fun k ↦ by
    have hkT := (hK₀ (k + K₀) (by omega)).1
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ (k + K₀)))).2 R hR)
    have hsub_k : Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ (k + K₀))) 0 :=
      prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
    exact hsw_k.2.2.2.1.mono_measure (Measure.restrict_mono hsub_k le_rfl)
  have hπint : ∀ k, Integrable (fun z ↦ |πs k z| ^ (3 / 2 : ℝ)) (volume.restrict Q) := fun k ↦ by
    have hkT := (hK₀ (k + K₀) (by omega)).1
    have hsw_k := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ (k + K₀)))).2 R hR)
    have hsub_k : Q ⊆ unitBall R ×ˢ Ioo (-T (L.φ (k + K₀))) 0 :=
      prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
    exact hsw_k.2.2.2.2.1.mono_set hsub_k
  have hπbd : ∀ᶠ k in atTop, ∫ z in Q, |πs k z| ^ (3 / 2 : ℝ) ≤ a ^ 2 * M := by
    refine Eventually.of_forall fun k ↦ ?_
    obtain ⟨hkT, _, _, hsum_k⟩ := hK₀ (k + K₀) (by omega)
    have hA_nn := scaledEnergyA_nonneg (u (L.φ (k + K₀))) (0, 0) ha.le
    have hC_nn := essScaledC_nonneg (u (L.φ (k + K₀))) (0, 0) a
    have hE_nn := essScaledE_nonneg (u (L.φ (k + K₀))) (0, 0) ha.le
    have hD_le : scaledPressureD (π (L.φ (k + K₀))) (0, 0) a ≤ M := by linarith
    rw [scaledPressureD_apply] at hD_le
    have hQeq : unitBall a ×ˢ Ioo (-(a ^ 2)) 0 = parabolicCyl (0, 0) a := by
      rw [parabolicCyl_def, unitBall_def, euclidBall_def]; simp
    have hsw_a := isSuitableWeakSolutionOn_iff.mp
      ((isLocallySuitableWeakSolutionOnSlab_iff.mp (hsw (L.φ (k + K₀)))).2 a ha)
    have hsub_a : parabolicCyl (0, 0) a ⊆ unitBall a ×ˢ Ioo (-T (L.φ (k + K₀))) 0 := by
      rw [← hQeq]; exact prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
    have hπint_a : IntegrableOn (fun z ↦ |πs k z| ^ (3 / 2 : ℝ)) (parabolicCyl (0, 0) a) volume :=
      hsw_a.2.2.2.2.1.mono_set hsub_a
    exact (setIntegral_mono_set hπint_a
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall hQ_sub_a)).trans ((inv_mul_le_iff₀ (sq_pos_of_pos ha)).mp hD_le)
  have hweak : ∀ g : Spacetime3 → ℝ, MemLp g 3 (volume.restrict Q) →
      Tendsto (fun k ↦ ∫ z, πs k z * g z ∂volume.restrict Q) atTop
        (𝓝 (∫ z, L.π' z * g z ∂volume.restrict Q)) := fun g hg ↦
    (L.π_weak R hR S hS g hg).comp (tendsto_add_atTop_nat K₀)
  have hmem3 : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f (volume.restrict Q) →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume →
      MemLp (fun z ↦ ⟪f z, W z⟫) 3 (volume.restrict Q) := by
    intro f hf_m hf_3
    have hinner : AEStronglyMeasurable (fun z ↦ ⟪f z, W z⟫) (volume.restrict Q) := hf_m.inner hW_m
    have hiff := integrable_norm_rpow_iff hinner
      (by norm_num : (3 : ENNReal) ≠ 0) (by simp : (3 : ENNReal) ≠ ⊤)
    have htoReal : (3 : ENNReal).toReal = (3 : ℝ) := by norm_num
    rw [htoReal] at hiff
    refine hiff.mp ?_
    refine (hf_3.const_mul (B ^ 3)).mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3)).comp_aestronglyMeasurable
        hinner.norm)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |⟪f z, W z⟫| ^ 3
        ≤ (‖f z‖ * B) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _))) 3
      _ = B ^ 3 * ‖f z‖ ^ 3 := by ring
  have hh_lp : ∀ k, MemLp (hs k) 3 (volume.restrict Q) := fun k ↦
    hmem3 (hK₀ (k + K₀) (by omega)).2.1.1 (hK₀ (k + K₀) (by omega)).2.1.2
  have hh₀_lp : MemLp h₀ 3 (volume.restrict Q) := hmem3 (L.v_meas R hR S hS) hv3
  have hh_tend : Tendsto (fun k ↦ ∫ z in Q, |hs k z - h₀ z| ^ (3 : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ setIntegral_nonneg hQ_meas
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun k ↦ ?_)
      (by
        simpa only [mul_zero] using
          ((hl3.comp (tendsto_add_atTop_nat K₀)).const_mul (B ^ 3)))
    obtain ⟨_, ⟨hm_k, h3_k⟩, _⟩ := hK₀ (k + K₀) (by omega)
    have hdiff_3 := integrableOn_norm_sub_pow_three hm_k (L.v_meas R hR S hS) h3_k hv3
    have hsub_int : IntegrableOn (fun z ↦ |hs k z - h₀ z| ^ (3 : ℝ)) Q volume := by
      have hsub_lp : MemLp (fun z ↦ hs k z - h₀ z) 3 (volume.restrict Q) := (hh_lp k).sub hh₀_lp
      have hiff := integrable_norm_rpow_iff hsub_lp.aestronglyMeasurable
        (by norm_num : (3 : ENNReal) ≠ 0) (by simp : (3 : ENNReal) ≠ ⊤)
      have htoReal : (3 : ENNReal).toReal = (3 : ℝ) := by norm_num
      rw [htoReal] at hiff
      change Integrable (fun z ↦ |hs k z - h₀ z| ^ (3 : ℝ)) (volume.restrict Q)
      simpa only [Real.norm_eq_abs] using hiff.mpr hsub_lp
    refine (integral_mono hsub_int (hdiff_3.const_mul (B ^ 3)) fun z ↦ ?_).trans_eq
      (integral_const_mul _ _)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [hs, h₀]
    rw [← inner_sub_left]
    calc |⟪u (L.φ (k + K₀)) z - L.v z, W z⟫| ^ 3
        ≤ (‖u (L.φ (k + K₀)) z - L.v z‖ * B) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hW_bd z) (norm_nonneg _))) 3
      _ = B ^ 3 * ‖u (L.φ (k + K₀)) z - L.v z‖ ^ 3 := by ring
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : (ENNReal.ofReal (3 : ℝ)) = 3 := by norm_num
  have hshift := PaperLib.Analysis.Normed.Lp.tendsto_integral_mul_of_weak_lp_strong_lq
    hpq hπm hπint hπbd (fun ψ hψ ↦ hweak ψ (h3 ▸ hψ))
    (fun k ↦ h3 ▸ hh_lp k) (h3 ▸ hh₀_lp) hh_tend
  exact (tendsto_add_atTop_iff_nat K₀).mp hshift

end CylinderLimits

end IncompressibleNavierStokes

end
