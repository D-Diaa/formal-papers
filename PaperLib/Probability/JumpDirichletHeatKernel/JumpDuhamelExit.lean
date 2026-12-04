module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDuhamelStep

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section DuhamelExit

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma duhamel_F_continuousOn (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty) (hdisjK : Disjoint K₁ K₂)
    {u_fn w_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u_fn q.1 q.2)
      (Icc a b ×ˢ K₁))
    (hw_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_fn q.1 q.2)
      (Icc a b ×ˢ K₂))
    (hu_nn : ∀ s ∈ Icc a b, ∀ z ∈ K₁, 0 ≤ u_fn s z)
    (hw_nn : ∀ s ∈ Icc a b, ∀ w ∈ K₂, 0 ≤ w_fn s w) :
    ContinuousOn (fun s ↦ ∫ z in K₁, u_fn s z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w) (Icc a b) := by
  let F : ℝ → ℝ := fun s ↦ ∫ z in K₁, u_fn s z *
    ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w
  obtain ⟨_, _, M_J, hMJ_nn, _, hJ_bd⟩ :=
    exists_bounded_jumpKernel_of_compact_disjoint hadm hK₁ hK₂ hdisjK
  have hJ_nn : ∀ z w, 0 ≤ stableLikeJumpKernel β α ψ κ z w :=
    stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hprod₁ : IsCompact (Icc a b ×ˢ K₁) := isCompact_Icc.prod hK₁
  have hprod₂ : IsCompact (Icc a b ×ˢ K₂) := isCompact_Icc.prod hK₂
  have hprod₁_ne : (Icc a b ×ˢ K₁).Nonempty := ⟨(a, hK₁_ne.some), ⟨le_rfl, hab⟩, hK₁_ne.some_mem⟩
  have hprod₂_ne : (Icc a b ×ˢ K₂).Nonempty := ⟨(a, hK₂_ne.some), ⟨le_rfl, hab⟩, hK₂_ne.some_mem⟩
  obtain ⟨⟨s_u, z_u⟩, hsz_u, hmax_u⟩ := hprod₁.exists_isMaxOn hprod₁_ne hu_cont
  obtain ⟨⟨s_w, w_w⟩, hsw_w, hmax_w⟩ := hprod₂.exists_isMaxOn hprod₂_ne hw_cont
  let M_u : ℝ := u_fn s_u z_u
  let M_w : ℝ := w_fn s_w w_w
  have hMu_nn : 0 ≤ M_u := hu_nn s_u hsz_u.1 z_u hsz_u.2
  have hMw_nn : 0 ≤ M_w := hw_nn s_w hsw_w.1 w_w hsw_w.2
  have hu_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, u_fn s z ≤ M_u := fun s hs z hz ↦
    (isMaxOn_iff.mp hmax_u) (s, z) ⟨hs, hz⟩
  have hw_le : ∀ s ∈ Icc a b, ∀ w ∈ K₂, w_fn s w ≤ M_w := fun s hs z hz ↦
    (isMaxOn_iff.mp hmax_w) (s, z) ⟨hs, hz⟩
  have hu_unif := hprod₁.uniformContinuousOn_of_continuous hu_cont
  have hw_unif := hprod₂.uniformContinuousOn_of_continuous hw_cont
  have hu_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (u_fn s) K₁ := fun s hs ↦
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hs, hz⟩
  have hw_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (w_fn s) K₂ := fun s hs ↦
    hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun w hw ↦ ⟨hs, hw⟩
  have hint_K_in : ∀ s ∈ Icc a b, ∀ z ∈ K₁,
      IntegrableOn (fun w ↦ stableLikeJumpKernel β α ψ κ z w * w_fn s w) K₂ volume :=
    fun s hs z hz ↦ by
      have hm_J : Measurable (stableLikeJumpKernel β α ψ κ z) :=
        hJ_meas.comp (measurable_const.prodMk measurable_id)
      refine (integrableOn_const hK₂.measure_lt_top.ne (C := M_J * M_w)).mono'
        (hm_J.aestronglyMeasurable.mul ((hw_slice_cont s hs).aestronglyMeasurable
          hK₂.isClosed.measurableSet)) ?_
      filter_upwards [ae_restrict_mem hK₂.isClosed.measurableSet] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (hJ_nn z w) (hw_nn s hs w hw))]
      exact mul_le_mul (hJ_bd z hz w hw) (hw_le s hs w hw) (hw_nn s hs w hw) hMJ_nn
  have hint_K_out : ∀ s ∈ Icc a b,
      IntegrableOn (fun z ↦ u_fn s z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w)
        K₁ volume := fun s hs ↦ by
    have hw_ae : AEStronglyMeasurable (w_fn s) (volume.restrict K₂) :=
      (hw_slice_cont s hs).aestronglyMeasurable hK₂.isClosed.measurableSet
    have hm_in : AEStronglyMeasurable
        (fun z ↦ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w)
        (volume.restrict K₁) := by
      have hpw : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          stableLikeJumpKernel β α ψ κ q.1 q.2 * hw_ae.mk (w_fn s) q.2) :=
        hJ_meas.mul (hw_ae.stronglyMeasurable_mk.measurable.comp measurable_snd)
      refine ((hpw.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict K₂)).aestronglyMeasurable (μ := volume.restrict K₁)).congr
        (ae_of_all _ fun z ↦ integral_congr_ae (hw_ae.ae_eq_mk.symm.mono fun w hw ↦ by
          dsimp only; rw [hw]))
    refine (integrableOn_const hK₁.measure_lt_top.ne
      (C := M_u * (M_J * M_w * volume.real K₂))).mono'
      (((hu_slice_cont s hs).aestronglyMeasurable hK₁.isClosed.measurableSet).mul hm_in) ?_
    filter_upwards [ae_restrict_mem hK₁.isClosed.measurableSet] with z hz
    have hnn : 0 ≤ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w :=
      setIntegral_nonneg hK₂.isClosed.measurableSet fun w hw ↦
        mul_nonneg (hJ_nn z w) (hw_nn s hs w hw)
    have hbd_in : ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w ≤
        M_J * M_w * volume.real K₂ := by
      have h1 := setIntegral_mono_on (hint_K_in s hs z hz)
        (integrableOn_const hK₂.measure_lt_top.ne (C := M_J * M_w))
        hK₂.isClosed.measurableSet fun w hw ↦
          mul_le_mul (hJ_bd z hz w hw) (hw_le s hs w hw) (hw_nn s hs w hw) hMJ_nn
      simpa [setIntegral_const, smul_eq_mul, mul_comm (volume.real K₂)] using h1
    rw [Real.norm_of_nonneg (mul_nonneg (hu_nn s hs z hz) hnn)]
    exact mul_le_mul (hu_le s hs z hz) hbd_in hnn hMu_nn
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  let C_F : ℝ := (M_J * M_w * volume.real K₂ + M_u * M_J * volume.real K₂) * volume.real K₁ + 1
  have hCF_pos : 0 < C_F := by positivity
  rw [Metric.uniformContinuousOn_iff] at hu_unif hw_unif
  obtain ⟨δ₁, hδ₁, hu_δ⟩ := hu_unif (ε / C_F) (div_pos hε hCF_pos)
  obtain ⟨δ₂, hδ₂, hw_δ⟩ := hw_unif (ε / C_F) (div_pos hε hCF_pos)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have hd₁ : dist s s₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hd₂ : dist s s₀ < δ₂ := hdist.trans_le (min_le_right _ _)
  have hdiff_eq : F s - F s₀ = ∫ z in K₁,
      (u_fn s z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w) -
      (u_fn s₀ z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w) :=
    (integral_sub (hint_K_out s hs) (hint_K_out s₀ hs₀)).symm
  have hbound : |F s - F s₀| ≤
      (ε / C_F) * (M_J * M_w * volume.real K₂ + M_u * M_J * volume.real K₂) * volume.real K₁ := by
    rw [hdiff_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_sub := (hint_K_out s hs).sub (hint_K_out s₀ hs₀)
    have hle_pt : ∀ z ∈ K₁, ‖(u_fn s z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w) -
        (u_fn s₀ z * ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w)‖ ≤
        (ε / C_F) * (M_J * M_w * volume.real K₂ + M_u * M_J * volume.real K₂) := fun z hz ↦ by
      have hdu : |u_fn s z - u_fn s₀ z| < ε / C_F := by
        have := hu_δ (s, z) ⟨hs, hz⟩ (s₀, z) ⟨hs₀, hz⟩
          (by simpa [Prod.dist_eq] using hd₁)
        rwa [Real.dist_eq] at this
      have hdw : ∀ w ∈ K₂, |w_fn s w - w_fn s₀ w| < ε / C_F := fun w hw ↦ by
        have := hw_δ (s, w) ⟨hs, hw⟩ (s₀, w) ⟨hs₀, hw⟩
          (by simpa [Prod.dist_eq] using hd₂)
        rwa [Real.dist_eq] at this
      have hin0 : ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w ≤
          M_J * M_w * volume.real K₂ := by
        have h1 := setIntegral_mono_on (hint_K_in s₀ hs₀ z hz)
          (integrableOn_const hK₂.measure_lt_top.ne (C := M_J * M_w))
          hK₂.isClosed.measurableSet fun w hw ↦
            mul_le_mul (hJ_bd z hz w hw) (hw_le s₀ hs₀ w hw) (hw_nn s₀ hs₀ w hw) hMJ_nn
        simpa [setIntegral_const, smul_eq_mul, mul_comm (volume.real K₂)] using h1
      have hin_nn0 : 0 ≤ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w :=
        setIntegral_nonneg hK₂.isClosed.measurableSet fun w hw ↦
          mul_nonneg (hJ_nn z w) (hw_nn s₀ hs₀ w hw)
      have hdin : |(∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w) -
          (∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w)| ≤
          M_J * (ε / C_F) * volume.real K₂ := by
        rw [← integral_sub (hint_K_in s hs z hz) (hint_K_in s₀ hs₀ z hz), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono := setIntegral_mono_on
          ((hint_K_in s hs z hz).sub (hint_K_in s₀ hs₀ z hz)).norm
          (integrableOn_const hK₂.measure_lt_top.ne (C := M_J * (ε / C_F)))
          hK₂.isClosed.measurableSet fun w hw ↦ by
            rw [Real.norm_eq_abs, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg (hJ_nn z w)]
            exact mul_le_mul (hJ_bd z hz w hw) (hdw w hw).le (abs_nonneg _) hMJ_nn
        simpa [setIntegral_const, smul_eq_mul, mul_comm (volume.real K₂)] using hmono
      rw [Real.norm_eq_abs]
      have hsplit : u_fn s z * (∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w) -
          u_fn s₀ z * (∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w) =
          (u_fn s z - u_fn s₀ z) *
            (∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w) +
          u_fn s z * ((∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w) -
            (∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s₀ w)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hin_nn0, abs_of_nonneg (hu_nn s hs z hz)]
      have ht1 := mul_le_mul hdu.le hin0 hin_nn0 (by positivity)
      have ht2 := mul_le_mul (hu_le s hs z hz) hdin (abs_nonneg _) hMu_nn
      exact (add_le_add ht1 ht2).trans_eq (by ring)
    have hmono := setIntegral_mono_on hint_sub.norm
      (integrableOn_const hK₁.measure_lt_top.ne
        (C := (ε / C_F) * (M_J * M_w * volume.real K₂ + M_u * M_J * volume.real K₂)))
      hK₁.isClosed.measurableSet hle_pt
    simpa [setIntegral_const, smul_eq_mul, mul_comm (volume.real K₁)] using hmono
  rw [Real.dist_eq]
  refine hbound.trans_lt ?_
  have hlt : (M_J * M_w * volume.real K₂ + M_u * M_J * volume.real K₂) * volume.real K₁ < C_F := by
    dsimp only [C_F]; linarith
  calc (ε / C_F) * (M_J * M_w * volume.real K₂ + M_u * M_J * volume.real K₂) *
          volume.real K₁
      = (ε / C_F) * ((M_J * M_w * volume.real K₂ + M_u * M_J * volume.real K₂) *
          volume.real K₁) := by
        ring
    _ < (ε / C_F) * C_F := mul_lt_mul_of_pos_left hlt (div_pos hε hCF_pos)
    _ = ε := by field_simp [hCF_pos.ne']

private lemma duhamel_step_mj_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty) (hK₁D : K₁ ⊆ D) (hK₂D : K₂ ⊆ D)
    (hK₁₂_disj : Disjoint K₁ K₂)
    {u_fn w_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {a b r δ_sep C_K₁ C_K₂ M_u M_w ε δ_u δ_w Δ_M h : ℝ}
    (hr_pos : 0 < r) (hδ_sep : 0 < δ_sep) (hr_lt_sep : r < (δ_sep / 2) / 4)
    (hCK₁_nn : 0 ≤ C_K₁) (hCK₂_nn : 0 ≤ C_K₂) (hMu_nn : 0 ≤ M_u) (hMw_nn : 0 ≤ M_w)
    (hε_pos : 0 < ε) (hh_pos : 0 < h)
    (hO₁D_sub : {y | Metric.infDist y K₁ ≤ r} ⊆ D)
    (hO₂D_sub : {y | Metric.infDist y K₂ ≤ r} ⊆ D)
    (hO_disj : Disjoint {y | Metric.infDist y K₁ ≤ r} {y | Metric.infDist y K₂ ≤ r})
    (hO₁_dist : ∀ x ∈ {y | Metric.infDist y K₁ ≤ r}, δ_sep / 2 ≤ Metric.infDist x K₂)
    (hO₂_dist : ∀ y ∈ {y | Metric.infDist y K₂ ≤ r}, δ_sep / 2 ≤ Metric.infDist y K₁)
    (hCK₁ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O →
      (∀ x ∈ S, δ_sep / 2 ≤ Metric.infDist x K₁) →
      O ⊆ {y | Metric.infDist y K₁ < (δ_sep / 2) / 4} →
      ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₁ * h * volume.real S)
    (hCK₂ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O →
      (∀ x ∈ S, δ_sep / 2 ≤ Metric.infDist x K₂) →
      O ⊆ {y | Metric.infDist y K₂ < (δ_sep / 2) / 4} →
      ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₂ * h * volume.real S)
    (hu_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (u_fn s) K₁)
    (hw_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (w_fn s) K₂)
    (hu_nn : ∀ s ∈ Icc a b, ∀ z ∈ K₁, 0 ≤ u_fn s z)
    (hw_nn : ∀ s ∈ Icc a b, ∀ w ∈ K₂, 0 ≤ w_fn s w)
    (hu_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, u_fn s z ≤ M_u)
    (hw_le : ∀ s ∈ Icc a b, ∀ w ∈ K₂, w_fn s w ≤ M_w)
    (hu_δ : ∀ x ∈ Icc a b ×ˢ K₁, ∀ y ∈ Icc a b ×ˢ K₁,
      dist x y < δ_u → dist (u_fn x.1 x.2) (u_fn y.1 y.2) < ε)
    (hw_δ : ∀ x ∈ Icc a b ×ˢ K₂, ∀ y ∈ Icc a b ×ˢ K₂,
      dist x y < δ_w → dist (w_fn x.1 x.2) (w_fn y.1 y.2) < ε)
    (hΔM_lt_u : Δ_M < δ_u) (hΔM_lt_w : Δ_M < δ_w)
    {M q : ℕ} (hqh : (q : ℝ) * h = Δ_M)
    (t_pt : ℕ → ℝ) (ht_pt : ∀ m, t_pt m = a + (m : ℝ) * Δ_M)
    (htpt_mem : ∀ {m : ℕ}, m ≤ M → t_pt m ∈ Icc a b)
    (φ₁ φ₂ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_cont₁ : ∀ m < M, Continuous (φ₁ m))
    (hφ_cont₂ : ∀ m < M, Continuous (φ₂ m))
    (hφ_t₁ : ∀ m < M, tsupport (φ₁ m) ⊆ {y | Metric.infDist y K₁ ≤ r})
    (hφ_t₂ : ∀ m < M, tsupport (φ₂ m) ⊆ {y | Metric.infDist y K₂ ≤ r})
    (hφ_b₁ : ∀ m < M, ∀ x, 0 ≤ φ₁ m x ∧ φ₁ m x ≤ M_u)
    (hφ_b₂ : ∀ m < M, ∀ y, 0 ≤ φ₂ m y ∧ φ₂ m y ≤ M_w)
    (hφ_e₁ : ∀ m < M, ∀ z ∈ K₁, u_fn (t_pt m) z ≤ φ₁ m z ∧ φ₁ m z ≤ u_fn (t_pt m) z + 2 * ε)
    (hφ_e₂ : ∀ m < M, ∀ w ∈ K₂, w_fn (t_pt m) w ≤ φ₂ m w ∧ φ₂ m w ≤ w_fn (t_pt m) w + 2 * ε)
    (hφ_int₁ : ∀ m < M, HasCompactSupport (φ₁ m))
    (hφ_int₂ : ∀ m < M, HasCompactSupport (φ₂ m))
    (hφ_lip₁ : ∀ m < M, ∃ K₁l, LipschitzWith K₁l (φ₁ m))
    (hφ_lip₂ : ∀ m < M, ∃ K₂l, LipschitzWith K₂l (φ₂ m))
    (htend_mul : ∀ m < M,
      h * (∫ q_pt : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          φ₁ m q_pt.1 * φ₂ m q_pt.2 * stableLikeJumpKernel β α ψ κ q_pt.1 q_pt.2
            ∂(volume.prod volume)) ≤
        (∫ z in D, φ₁ m z * ∫ w in D, pDCan hadm D h z w * φ₂ m w) + ε * h)
    {m j : ℕ} (hm_lt : m < M) (hj_lt : j < q) :
    h * ((∫ z in K₁, u_fn (t_pt m) z *
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn (t_pt m) w) + ε) ≤
      (∫ z in K₁, u_fn (a + ((m * q + j : ℕ) : ℝ) * h) z *
        ∫ w in K₂, pDCan hadm D h z w * w_fn (a + (((m * q + j : ℕ) : ℝ) + 1) * h) w) +
        ((2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * ε +
          M_u * M_w * (C_K₂ * volume.real ({y | Metric.infDist y K₁ ≤ r} \ K₁) +
            C_K₁ * volume.real ({y | Metric.infDist y K₂ ≤ r} \ K₂))) * h := by
  have htm_mem := htpt_mem hm_lt.le
  obtain ⟨K₁l, hφ₁l⟩ := hφ_lip₁ m hm_lt
  obtain ⟨K₂l, hφ₂l⟩ := hφ_lip₂ m hm_lt
  have hF_lip : (∫ z in K₁, u_fn (t_pt m) z *
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn (t_pt m) w) ≤
      ∫ q_pt : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ₁ m q_pt.1 * φ₂ m q_pt.2 * stableLikeJumpKernel β α ψ κ q_pt.1 q_pt.2
          ∂(volume.prod volume) :=
    integral_jump_le_lipschitz hadm hK₁ hK₂ hK₁₂_disj
      (hφ_int₁ m hm_lt) (hφ_int₂ m hm_lt) hφ₁l hφ₂l
      (hO_disj.mono (hφ_t₁ m hm_lt) (hφ_t₂ m hm_lt))
      (fun z ↦ (hφ_b₁ m hm_lt z).1) (fun w ↦ (hφ_b₂ m hm_lt w).1)
      (hu_nn (t_pt m) htm_mem) (hw_nn (t_pt m) htm_mem)
      (fun z hz ↦ (hφ_e₁ m hm_lt z hz).1) (fun w hw ↦ (hφ_e₂ m hm_lt w hw).1)
      (hu_slice_cont (t_pt m) htm_mem) (hw_slice_cont (t_pt m) htm_mem)
  have hF_mul : h * (∫ z in K₁, u_fn (t_pt m) z *
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn (t_pt m) w) ≤
      (∫ z in D, φ₁ m z * ∫ w in D, pDCan hadm D h z w * φ₂ m w) + ε * h :=
    (mul_le_mul_of_nonneg_left hF_lip hh_pos.le).trans (htend_mul m hm_lt)
  let s_k : ℝ := a + ((m * q + j : ℕ) : ℝ) * h
  let s_k1 : ℝ := a + (((m * q + j : ℕ) : ℝ) + 1) * h
  have hsk_eq : s_k = t_pt m + (j : ℝ) * h := by
    dsimp only [s_k]; rw [ht_pt m]; push_cast
    calc a + ((m : ℝ) * (q : ℝ) + (j : ℝ)) * h
        = a + (m : ℝ) * ((q : ℝ) * h) + (j : ℝ) * h := by ring
      _ = a + (m : ℝ) * Δ_M + (j : ℝ) * h := by rw [hqh]
  have hsk1_eq : s_k1 = t_pt m + ((j : ℝ) + 1) * h := by
    dsimp only [s_k1]; rw [ht_pt m]; push_cast
    calc a + ((m : ℝ) * (q : ℝ) + (j : ℝ) + 1) * h
        = a + (m : ℝ) * ((q : ℝ) * h) + ((j : ℝ) + 1) * h := by ring
      _ = a + (m : ℝ) * Δ_M + ((j : ℝ) + 1) * h := by rw [hqh]
  have hj_le : (j : ℝ) * h ≤ Δ_M := by
    calc (j : ℝ) * h ≤ (q : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) hh_pos.le
      _ = Δ_M := hqh
  have hj1_le : ((j : ℝ) + 1) * h ≤ Δ_M := by
    calc ((j : ℝ) + 1) * h ≤ (q : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt) hh_pos.le
      _ = Δ_M := hqh
  have ht1 := htpt_mem (Nat.succ_le_of_lt hm_lt)
  have ht1_eq : t_pt (m + 1) = t_pt m + Δ_M := by
    rw [ht_pt (m + 1), ht_pt m]; push_cast; ring
  have hsk_mem : s_k ∈ Icc a b := by
    refine ⟨htm_mem.1.trans (by linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le]), ?_⟩
    linarith [ht1.2, ht1_eq, hsk_eq]
  have hsk1_mem : s_k1 ∈ Icc a b := by
    refine ⟨htm_mem.1.trans
      (by linarith [mul_nonneg (by positivity : 0 ≤ (j : ℝ) + 1) hh_pos.le]), ?_⟩
    linarith [ht1.2, ht1_eq, hsk1_eq]
  have hdist_sk : dist (t_pt m) s_k < δ_u := by
    rw [Real.dist_eq, hsk_eq,
      abs_of_nonpos (by linarith [mul_nonneg (Nat.cast_nonneg j) hh_pos.le])]
    linarith [hΔM_lt_u]
  have hdist_sk1 : dist (t_pt m) s_k1 < δ_w := by
    rw [Real.dist_eq, hsk1_eq,
      abs_of_neg (by linarith [mul_pos (by positivity : 0 < (j : ℝ) + 1) hh_pos])]
    linarith [hΔM_lt_w]
  have hφ₁_err : ∀ z ∈ K₁, φ₁ m z ≤ u_fn s_k z + 3 * ε := fun z hz ↦ by
    have hdu := hu_δ (t_pt m, z) ⟨htm_mem, hz⟩ (s_k, z) ⟨hsk_mem, hz⟩
      (by simpa [Prod.dist_eq] using hdist_sk)
    rw [Real.dist_eq, abs_lt] at hdu
    linarith [(hφ_e₁ m hm_lt z hz).2]
  have hφ₂_err : ∀ w ∈ K₂, φ₂ m w ≤ w_fn s_k1 w + 3 * ε := fun w hw ↦ by
    have hdw := hw_δ (t_pt m, w) ⟨htm_mem, hw⟩ (s_k1, w) ⟨hsk1_mem, hw⟩
      (by simpa [Prod.dist_eq] using hdist_sk1)
    rw [Real.dist_eq, abs_lt] at hdw
    linarith [(hφ_e₂ m hm_lt w hw).2]
  have hthick := integral_diff_thickening_le hadm hD hK₁ hK₂ hK₁_ne hK₂_ne hK₁D hK₂D
    hr_pos (half_pos hδ_sep) hr_lt_sep hCK₁_nn hCK₂_nn hMu_nn hMw_nn hε_pos.le hh_pos
    hO₁D_sub hO₂D_sub hO₁_dist hO₂_dist hCK₁ hCK₂ (hφ_cont₁ m hm_lt) (hφ_cont₂ m hm_lt)
    (hφ_t₁ m hm_lt) (hφ_t₂ m hm_lt) (hφ_b₁ m hm_lt) (hφ_b₂ m hm_lt)
    (hu_slice_cont s_k hsk_mem) (hw_slice_cont s_k1 hsk1_mem)
    (fun z hz ↦ ⟨hu_nn s_k hsk_mem z hz, hu_le s_k hsk_mem z hz⟩)
    (fun w hw ↦ ⟨hw_nn s_k1 hsk1_mem w hw, hw_le s_k1 hsk1_mem w hw⟩)
    hφ₁_err hφ₂_err
  calc h * ((∫ z in K₁, u_fn (t_pt m) z *
          ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn (t_pt m) w) + ε)
      = h * (∫ z in K₁, u_fn (t_pt m) z *
          ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn (t_pt m) w) + ε * h := by ring
    _ ≤ (∫ z in D, φ₁ m z * ∫ w in D, pDCan hadm D h z w * φ₂ m w) + 2 * ε * h := by
        linarith [hF_mul]
    _ ≤ (∫ z in K₁, u_fn s_k z * ∫ w in K₂, pDCan hadm D h z w * w_fn s_k1 w) +
          ((2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * ε +
            M_u * M_w * (C_K₂ * volume.real ({y | Metric.infDist y K₁ ≤ r} \ K₁) +
              C_K₁ * volume.real ({y | Metric.infDist y K₂ ≤ r} \ K₂))) * h := by
        dsimp only [s_k, s_k1] at hthick
        linarith [hthick]

private lemma duhamel_blocks_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁U : K₁ ⊆ U) (hK₂D : K₂ ⊆ D)
    (hdisj : Disjoint U K₂)
    {f : ↥(dirichletL2Submodule d U)} {g : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < t)
    {F : ℝ → ℝ}
    (_hF_eq : ∀ s, F s = ∫ z in K₁, dirichletSemigroupRep hadm hU s f z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
        dirichletSemigroupRep hadm hD (t - s) g w)
    (hF_int : IntegrableOn F (Icc a b) volume)
    {ε δ_F Δ_M h err_step η : ℝ}
    {M q : ℕ} (hM_pos : 0 < M) (hq_pos : 0 < q)
    (hΔM_eq : Δ_M = (b - a) / (M : ℝ)) (hh_eq : h = Δ_M / (q : ℝ))
    (hΔM_lt : Δ_M < δ_F)
    (hF_δ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ_F → dist (F x) (F y) < ε)
    (herr_step_le : err_step * (b - a) ≤ η)
    (hstep_mj : ∀ m ∈ Finset.range M, ∀ j ∈ Finset.range q,
      h * (F (a + (m : ℝ) * Δ_M) + ε) ≤
        (∫ z in K₁, dirichletSemigroupRep hadm hU (a + ((m * q + j : ℕ) : ℝ) * h) f z *
          ∫ w in K₂, pDCan hadm D h z w *
            dirichletSemigroupRep hadm hD (t - (a + (((m * q + j : ℕ) : ℝ) + 1) * h)) g w) +
          err_step * h) :
    ∫ s in Icc a b, F s ≤
      ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f), g⟫ + η := by
  have hqh : (q : ℝ) * h = Δ_M := by
    rw [hh_eq]; field_simp [(Nat.cast_pos.mpr hq_pos).ne']
  have hhh_eq : h = (b - a) / ((M * q : ℕ) : ℝ) := by
    rw [hh_eq, hΔM_eq]; push_cast; ring
  have hΔM_pos : 0 < Δ_M := by
    rw [hΔM_eq]; exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM_pos)
  have htpt_mem : ∀ {m : ℕ}, m ≤ M → a + (m : ℝ) * Δ_M ∈ Icc a b := fun {m} hm ↦ by
    have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
    refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg m) hΔM_pos.le], ?_⟩
    calc a + (m : ℝ) * Δ_M ≤ a + (M : ℝ) * ((b - a) / (M : ℝ)) := by
          rw [← hΔM_eq]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm_le hΔM_pos.le)
      _ = b := by field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
  have hF_block : ∫ s in Icc a b, F s ≤
      ∑ m ∈ Finset.range M, Δ_M * (F (a + (m : ℝ) * Δ_M) + ε) := by
    rw [setIntegral_Icc_eq_sum_Ioc hab.le hF_int hM_pos, ← hΔM_eq]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_lt : m < M := Finset.mem_range.mp hm
    have htm_mem := htpt_mem hm_lt.le
    have htm1_mem := htpt_mem (Nat.succ_le_of_lt hm_lt)
    have htm1_eq : a + ((m : ℝ) + 1) * Δ_M = a + ((m + 1 : ℕ) : ℝ) * Δ_M := by
      push_cast; ring
    have hsub_Icc : Ioc (a + (m : ℝ) * Δ_M) (a + ((m : ℝ) + 1) * Δ_M) ⊆ Icc a b :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc htm_mem.1 (htm1_eq ▸ htm1_mem.2))
    have hint_blk :
        IntegrableOn F (Ioc (a + (m : ℝ) * Δ_M) (a + ((m : ℝ) + 1) * Δ_M)) volume :=
      hF_int.mono_set hsub_Icc
    have hle_blk : ∫ s in Ioc (a + (m : ℝ) * Δ_M) (a + ((m : ℝ) + 1) * Δ_M), F s ≤
        ∫ _ in Ioc (a + (m : ℝ) * Δ_M) (a + ((m : ℝ) + 1) * Δ_M),
          (F (a + (m : ℝ) * Δ_M) + ε) := by
      refine setIntegral_mono_on hint_blk (integrableOn_const measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun s hs ↦ ?_
      have hdist_s : dist s (a + (m : ℝ) * Δ_M) < δ_F := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        have h1 : s - (a + (m : ℝ) * Δ_M) ≤ Δ_M := by linarith [hs.2]
        exact h1.trans_lt hΔM_lt
      have hFs := hF_δ s (hsub_Icc hs) (a + (m : ℝ) * Δ_M) htm_mem hdist_s
      rw [Real.dist_eq, abs_lt] at hFs
      linarith [hFs.2]
    refine hle_blk.trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    have hlen : a + ((m : ℝ) + 1) * Δ_M - (a + (m : ℝ) * Δ_M) = Δ_M := by ring
    rw [hlen]
  have hblock_sum : ∀ m ∈ Finset.range M,
      Δ_M * (F (a + (m : ℝ) * Δ_M) + ε) ≤
        ∑ j ∈ Finset.range q,
          ((∫ z in K₁, dirichletSemigroupRep hadm hU (a + ((m * q + j : ℕ) : ℝ) * h) f z *
            ∫ w in K₂, pDCan hadm D h z w *
              dirichletSemigroupRep hadm hD (t - (a + (((m * q + j : ℕ) : ℝ) + 1) * h)) g w) +
            err_step * h) := by
    intro m hm
    have hlen : Δ_M * (F (a + (m : ℝ) * Δ_M) + ε) =
        ∑ _j ∈ Finset.range q, (h * (F (a + (m : ℝ) * Δ_M) + ε)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hqh]
    rw [hlen]
    exact Finset.sum_le_sum fun j hj ↦ hstep_mj m hm j hj
  have hsum1 : ∑ m ∈ Finset.range M, Δ_M * (F (a + (m : ℝ) * Δ_M) + ε) ≤
      (∑ k ∈ Finset.range (M * q), ∫ z in K₁,
        dirichletSemigroupRep hadm hU (a + (k : ℝ) * h) f z *
          ∫ w in K₂, pDCan hadm D h z w *
            dirichletSemigroupRep hadm hD (t - (a + ((k : ℝ) + 1) * h)) g w) +
        err_step * (b - a) := by
    refine (Finset.sum_le_sum hblock_sum).trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
    have hconst_sum : (∑ _m ∈ Finset.range M, ∑ _j ∈ Finset.range q, err_step * h) =
        err_step * (b - a) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hh_eq, hΔM_eq]
      field_simp [(Nat.cast_pos.mpr hM_pos).ne', (Nat.cast_pos.mpr hq_pos).ne']
    have hdouble : (∑ m ∈ Finset.range M, ∑ j ∈ Finset.range q,
        ∫ z in K₁, dirichletSemigroupRep hadm hU (a + ((m * q + j : ℕ) : ℝ) * h) f z *
          ∫ w in K₂, pDCan hadm D h z w *
            dirichletSemigroupRep hadm hD (t - (a + (((m * q + j : ℕ) : ℝ) + 1) * h)) g w) =
        ∑ k ∈ Finset.range (M * q), ∫ z in K₁,
          dirichletSemigroupRep hadm hU (a + (k : ℝ) * h) f z *
            ∫ w in K₂, pDCan hadm D h z w *
              dirichletSemigroupRep hadm hD (t - (a + ((k : ℝ) + 1) * h)) g w :=
      (sum_range_mul_eq M fun k ↦ ∫ z in K₁,
        dirichletSemigroupRep hadm hU (a + (k : ℝ) * h) f z *
          ∫ w in K₂, pDCan hadm D h z w *
            dirichletSemigroupRep hadm hD (t - (a + ((k : ℝ) + 1) * h)) g w).symm
    rw [hdouble, hconst_sum]
  have htel := duhamel_telescope_sum hadm hU hD hUD hK₁ hK₂ hK₁U hK₂D hdisj
    hf_nn hg_nn ha hab hb (Nat.mul_pos hM_pos hq_pos)
  dsimp only at htel
  rw [← hhh_eq] at htel
  have hsum_final := hsum1.trans (add_le_add htel le_rfl)
  exact hF_block.trans (hsum_final.trans (add_le_add le_rfl herr_step_le))

private lemma duhamel_semigroup_grid_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty)
    (hK₁D : K₁ ⊆ D) (hK₂D : K₂ ⊆ D) (hK₁U : K₁ ⊆ U)
    (hdisj : Disjoint U K₂) (hK₁₂_disj : Disjoint K₁ K₂)
    {f : ↥(dirichletL2Submodule d U)} {g : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (a b t r δ_sep C_K₁ C_K₂ M_u M_w ε C_ε C_r δ_F δ_u δ_w Δ_M η : ℝ)
    (u_fn w_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (F : ℝ → ℝ)
    (hu_fn : u_fn = fun s z ↦ dirichletSemigroupRep hadm hU s f z)
    (hw_fn : w_fn = fun s w ↦ dirichletSemigroupRep hadm hD (t - s) g w)
    (hF_def : F = fun s ↦ ∫ z in K₁, u_fn s z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w)
    (ha : 0 < a) (hab : a < b) (hb : b < t)
    (hr_pos : 0 < r) (hδ_sep : 0 < δ_sep) (hr_lt_sep : r < (δ_sep / 2) / 4)
    (hCK₁_nn : 0 ≤ C_K₁) (hCK₂_nn : 0 ≤ C_K₂) (hMu_nn : 0 ≤ M_u) (hMw_nn : 0 ≤ M_w)
    (hη : 0 < η) (hε_pos : 0 < ε) (_hCε_pos : 0 < C_ε) (hCr_pos : 0 < C_r)
    (hCε_eq : C_ε = (2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * (b - a))
    (hε_eq : ε = (η / 2) / C_ε)
    (hCr_eq : C_r = M_u * M_w * (C_K₂ + C_K₁) * (b - a) + 1)
    (hO₁D_sub : {y | Metric.infDist y K₁ ≤ r} ⊆ D)
    (hO₂D_sub : {y | Metric.infDist y K₂ ≤ r} ⊆ D)
    (hO_disj : Disjoint {y | Metric.infDist y K₁ ≤ r} {y | Metric.infDist y K₂ ≤ r})
    (hO₁_dist : ∀ x ∈ {y | Metric.infDist y K₁ ≤ r}, δ_sep / 2 ≤ Metric.infDist x K₂)
    (hO₂_dist : ∀ y ∈ {y | Metric.infDist y K₂ ≤ r}, δ_sep / 2 ≤ Metric.infDist y K₁)
    (hCK₁ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O →
      (∀ x ∈ S, δ_sep / 2 ≤ Metric.infDist x K₁) →
      O ⊆ {y | Metric.infDist y K₁ < (δ_sep / 2) / 4} →
      ∀ {h : ℝ}, 0 < h → ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₁ * h * volume.real S)
    (hCK₂ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O →
      (∀ x ∈ S, δ_sep / 2 ≤ Metric.infDist x K₂) →
      O ⊆ {y | Metric.infDist y K₂ < (δ_sep / 2) / 4} →
      ∀ {h : ℝ}, 0 < h → ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₂ * h * volume.real S)
    (hvol₁ : volume.real ({y | Metric.infDist y K₁ ≤ r} \ K₁) < (η / 2) / C_r)
    (hvol₂ : volume.real ({y | Metric.infDist y K₂ ≤ r} \ K₂) < (η / 2) / C_r)
    (hu_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (u_fn s) K₁)
    (hw_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (w_fn s) K₂)
    (hu_nn : ∀ s ∈ Icc a b, ∀ z ∈ K₁, 0 ≤ u_fn s z)
    (hw_nn : ∀ s ∈ Icc a b, ∀ w ∈ K₂, 0 ≤ w_fn s w)
    (hu_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, u_fn s z ≤ M_u)
    (hw_le : ∀ s ∈ Icc a b, ∀ w ∈ K₂, w_fn s w ≤ M_w)
    (hF_int : IntegrableOn F (Icc a b) volume)
    (hF_δ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ_F → dist (F x) (F y) < ε)
    (hu_δ : ∀ x ∈ Icc a b ×ˢ K₁, ∀ y ∈ Icc a b ×ˢ K₁,
      dist x y < δ_u → dist (u_fn x.1 x.2) (u_fn y.1 y.2) < ε)
    (hw_δ : ∀ x ∈ Icc a b ×ˢ K₂, ∀ y ∈ Icc a b ×ˢ K₂,
      dist x y < δ_w → dist (w_fn x.1 x.2) (w_fn y.1 y.2) < ε)
    (M : ℕ) (hM_pos : 0 < M) (hΔM_eq : Δ_M = (b - a) / (M : ℝ)) (hΔM_pos : 0 < Δ_M)
    (hΔM_lt_F : Δ_M < δ_F) (hΔM_lt_u : Δ_M < δ_u) (hΔM_lt_w : Δ_M < δ_w) :
    ∫ s in Icc a b, F s ≤
      ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f), g⟫ + η := by
  let t_pt : ℕ → ℝ := fun m : ℕ ↦ a + (m : ℝ) * Δ_M
  have ht_pt : ∀ m : ℕ, t_pt m = a + (m : ℝ) * Δ_M := fun _ ↦ rfl
  have htpt_mem : ∀ {m : ℕ}, m ≤ M → t_pt m ∈ Icc a b := fun {m} hm ↦ by
    have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
    have h1 : a ≤ a + (m : ℝ) * Δ_M := by linarith [mul_nonneg (Nat.cast_nonneg m) hΔM_pos.le]
    have h2 : a + (m : ℝ) * Δ_M ≤ b := by
      calc a + (m : ℝ) * Δ_M ≤ a + (M : ℝ) * ((b - a) / (M : ℝ)) := by
            rw [← hΔM_eq]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm_le hΔM_pos.le)
        _ = b := by field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring
    exact ⟨h1, h2⟩
  have hex_approx : ∀ m : ℕ, ∃ (K₁l K₂l : ℝ≥0) (φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ),
      m < M →
        HasCompactSupport φ₁ ∧ HasCompactSupport φ₂ ∧
        LipschitzWith K₁l φ₁ ∧ LipschitzWith K₂l φ₂ ∧
        tsupport φ₁ ⊆ {y | Metric.infDist y K₁ ≤ r} ∧
        tsupport φ₂ ⊆ {y | Metric.infDist y K₂ ≤ r} ∧
        (∀ x, 0 ≤ φ₁ x ∧ φ₁ x ≤ M_u) ∧
        (∀ y, 0 ≤ φ₂ y ∧ φ₂ y ≤ M_w) ∧
        (∀ z ∈ K₁, u_fn (t_pt m) z ≤ φ₁ z ∧ φ₁ z ≤ u_fn (t_pt m) z + 2 * ε) ∧
        (∀ w ∈ K₂, w_fn (t_pt m) w ≤ φ₂ w ∧ φ₂ w ≤ w_fn (t_pt m) w + 2 * ε) := by
    intro m
    by_cases hm : m < M
    · have htm := htpt_mem hm.le
      obtain ⟨K₁l, φ₁, hφ₁s, hφ₁l, hφ₁t, hφ₁b, hφ₁e⟩ :=
        exists_lipschitz_compact_approx hK₁ hK₁_ne (hu_slice_cont (t_pt m) htm)
          (hu_nn (t_pt m) htm) (hu_le (t_pt m) htm) hε_pos hr_pos
      obtain ⟨K₂l, φ₂, hφ₂s, hφ₂l, hφ₂t, hφ₂b, hφ₂e⟩ :=
        exists_lipschitz_compact_approx hK₂ hK₂_ne (hw_slice_cont (t_pt m) htm)
          (hw_nn (t_pt m) htm) (hw_le (t_pt m) htm) hε_pos hr_pos
      exact ⟨K₁l, K₂l, φ₁, φ₂, fun _ ↦
        ⟨hφ₁s, hφ₂s, hφ₁l, hφ₂l, hφ₁t, hφ₂t, hφ₁b, hφ₂b, hφ₁e, hφ₂e⟩⟩
    · exact ⟨0, 0, 0, 0, fun h ↦ absurd h hm⟩
  choose K₁_lip K₂_lip φ₁ φ₂ hφ_spec using hex_approx
  have hex_δ : ∀ m : ℕ, ∃ δ > 0, m < M → ∀ {h : ℝ}, 0 < h → h < δ →
      ∫ q_pt : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        φ₁ m q_pt.1 * φ₂ m q_pt.2 * stableLikeJumpKernel β α ψ κ q_pt.1 q_pt.2
          ∂(volume.prod volume) ≤
        h⁻¹ * (∫ z in D, φ₁ m z * ∫ w in D, pDCan hadm D h z w * φ₂ m w) + ε := by
    intro m
    by_cases hm : m < M
    · obtain ⟨hφ₁s, hφ₂s, hφ₁l, hφ₂l, hφ₁t, hφ₂t, _, _, _, _⟩ := hφ_spec m hm
      have htend := tendsto_pDCan_disjoint_lipschitz hadm hD hφ₁s hφ₂s hφ₁l hφ₂l
        (hφ₁t.trans hO₁D_sub) (hφ₂t.trans hO₂D_sub) (hO_disj.mono hφ₁t hφ₂t)
      rw [Metric.tendsto_nhdsWithin_nhds] at htend
      obtain ⟨δ, hδ, hδ_bd⟩ := htend ε hε_pos
      refine ⟨δ, hδ, fun _ {h} hh_pos hh_lt ↦ ?_⟩
      have hdist := hδ_bd hh_pos (by simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt)
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hdist.1]
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hm⟩
  choose δ_fn hδ_pos hδ_bd using hex_δ
  have hM_ne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hM_pos⟩
  let δ_min : ℝ := (Finset.range M).inf' hM_ne δ_fn
  have hδmin_pos : 0 < δ_min := by
    dsimp only [δ_min]
    rw [Finset.lt_inf'_iff]; intro m _; exact hδ_pos m
  obtain ⟨q₀, hq₀_lt⟩ := exists_nat_one_div_lt (div_pos hδmin_pos hΔM_pos)
  let q : ℕ := q₀ + 1
  have hq_pos : 0 < q := Nat.succ_pos q₀
  let h : ℝ := Δ_M / (q : ℝ)
  have hh_pos : 0 < h := div_pos hΔM_pos (Nat.cast_pos.mpr hq_pos)
  have hh_lt : ∀ m ∈ Finset.range M, h < δ_fn m := fun m hm ↦ by
    have h1 : (1 : ℝ) / (q : ℝ) < δ_min / Δ_M := by
      dsimp only [q]; push_cast; exact hq₀_lt
    have h2 : h < δ_min := by
      calc h = Δ_M * ((1 : ℝ) / (q : ℝ)) := by dsimp only [h]; ring
        _ < Δ_M * (δ_min / Δ_M) := mul_lt_mul_of_pos_left h1 hΔM_pos
        _ = δ_min := by field_simp [hΔM_pos.ne']
    exact h2.trans_le (Finset.inf'_le δ_fn hm)
  have hqh : (q : ℝ) * h = Δ_M := by
    dsimp only [h]; field_simp [(Nat.cast_pos.mpr hq_pos).ne']
  let err_r : ℝ := M_u * M_w *
    (C_K₂ * volume.real ({y | Metric.infDist y K₁ ≤ r} \ K₁) +
      C_K₁ * volume.real ({y | Metric.infDist y K₂ ≤ r} \ K₂))
  let err_step : ℝ := (2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * ε + err_r
  have herr_step_le : err_step * (b - a) ≤ η := by
    have herr_r_le : err_r * (b - a) ≤ η / 2 := by
      have h1 : err_r * (b - a) ≤
          M_u * M_w * (C_K₂ * ((η / 2) / C_r) + C_K₁ * ((η / 2) / C_r)) * (b - a) := by
        dsimp only [err_r]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hMu_nn hMw_nn)) (sub_pos.mpr hab).le
        exact add_le_add (mul_le_mul_of_nonneg_left hvol₁.le hCK₂_nn)
          (mul_le_mul_of_nonneg_left hvol₂.le hCK₁_nn)
      have h2 : M_u * M_w * (C_K₂ + C_K₁) * (b - a) < C_r := by
        rw [hCr_eq]; linarith
      calc err_r * (b - a)
          ≤ ((η / 2) / C_r) * (M_u * M_w * (C_K₂ + C_K₁) * (b - a)) := by
            refine h1.trans_eq ?_; ring
        _ ≤ ((η / 2) / C_r) * C_r :=
            mul_le_mul_of_nonneg_left h2.le (div_nonneg (half_pos hη).le hCr_pos.le)
        _ = η / 2 := by field_simp [hCr_pos.ne']
    have herr_ε_le :
        (2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * ε * (b - a) = η / 2 := by
      rw [hε_eq, hCε_eq]; field_simp
    calc err_step * (b - a)
        = (2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * ε * (b - a) +
            err_r * (b - a) := by
          dsimp only [err_step]; ring
      _ ≤ η / 2 + η / 2 := by linarith
      _ = η := add_halves η
  refine duhamel_blocks_le hadm hU hD hUD hK₁ hK₂ hK₁U hK₂D hdisj hf_nn hg_nn ha hab hb
    (fun s ↦ by rw [hF_def, hu_fn, hw_fn]) hF_int hΔM_lt_F hF_δ herr_step_le
    (hM_pos := hM_pos) (hq_pos := hq_pos) (hΔM_eq := hΔM_eq) (hh_eq := rfl)
    fun m hm j hj ↦ ?_
  have hm_lt : m < M := Finset.mem_range.mp hm
  have hj_lt : j < q := Finset.mem_range.mp hj
  have hlhs_eq : F (a + (m : ℝ) * Δ_M) = ∫ z in K₁, u_fn (t_pt m) z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn (t_pt m) w := by
    rw [hF_def]
  have hrhs_eq :
      (∫ z in K₁, dirichletSemigroupRep hadm hU (a + ((m * q + j : ℕ) : ℝ) * h) f z *
        ∫ w in K₂, pDCan hadm D h z w *
          dirichletSemigroupRep hadm hD (t - (a + (((m * q + j : ℕ) : ℝ) + 1) * h)) g w) =
      ∫ z in K₁, u_fn (a + ((m * q + j : ℕ) : ℝ) * h) z *
        ∫ w in K₂, pDCan hadm D h z w *
          w_fn (a + (((m * q + j : ℕ) : ℝ) + 1) * h) w := by
    rw [hu_fn, hw_fn]
  rw [hlhs_eq, hrhs_eq]
  exact duhamel_step_mj_le hadm hD hK₁ hK₂ hK₁_ne hK₂_ne hK₁D hK₂D hK₁₂_disj
    hr_pos hδ_sep hr_lt_sep hCK₁_nn hCK₂_nn hMu_nn hMw_nn hε_pos hh_pos
    hO₁D_sub hO₂D_sub hO_disj hO₁_dist hO₂_dist
    (fun hS hSf hO hSdist hOsub ↦ hCK₁ hS hSf hO hSdist hOsub hh_pos)
    (fun hS hSf hO hSdist hOsub ↦ hCK₂ hS hSf hO hSdist hOsub hh_pos)
    hu_slice_cont hw_slice_cont
    hu_nn hw_nn hu_le hw_le hu_δ hw_δ hΔM_lt_u hΔM_lt_w
    hqh t_pt ht_pt htpt_mem φ₁ φ₂
    (fun k hk ↦ (hφ_spec k hk).2.2.1.continuous)
    (fun k hk ↦ (hφ_spec k hk).2.2.2.1.continuous)
    (fun k hk ↦ (hφ_spec k hk).2.2.2.2.1)
    (fun k hk ↦ (hφ_spec k hk).2.2.2.2.2.1)
    (fun k hk ↦ (hφ_spec k hk).2.2.2.2.2.2.1)
    (fun k hk ↦ (hφ_spec k hk).2.2.2.2.2.2.2.1)
    (fun k hk ↦ (hφ_spec k hk).2.2.2.2.2.2.2.2.1)
    (fun k hk ↦ (hφ_spec k hk).2.2.2.2.2.2.2.2.2)
    (fun k hk ↦ (hφ_spec k hk).1)
    (fun k hk ↦ (hφ_spec k hk).2.1)
    (fun k hk ↦ ⟨K₁_lip k, (hφ_spec k hk).2.2.1⟩)
    (fun k hk ↦ ⟨K₂_lip k, (hφ_spec k hk).2.2.2.1⟩)
    (fun k hk ↦ by
      have h1 := hδ_bd k hk hh_pos (hh_lt k (Finset.mem_range.mpr hk))
      calc h * _ ≤ h * (h⁻¹ * (∫ z in D, φ₁ k z * ∫ w in D, pDCan hadm D h z w * φ₂ k w) + ε) :=
            mul_le_mul_of_nonneg_left h1 hh_pos.le
        _ = (∫ z in D, φ₁ k z * ∫ w in D, pDCan hadm D h z w * φ₂ k w) + ε * h := by
            field_simp [hh_pos.ne'])
    hm_lt hj_lt

private lemma duhamel_semigroup_time_grid (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty)
    (hK₁D : K₁ ⊆ D) (hK₂D : K₂ ⊆ D) (hK₁U : K₁ ⊆ U)
    (hdisj : Disjoint U K₂) (hK₁₂_disj : Disjoint K₁ K₂)
    {f : ↥(dirichletL2Submodule d U)} {g : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (a b t r δ_sep C_K₁ C_K₂ M_u M_w ε C_ε C_r η : ℝ)
    (u_fn w_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (F : ℝ → ℝ)
    (hu_fn : u_fn = fun s z ↦ dirichletSemigroupRep hadm hU s f z)
    (hw_fn : w_fn = fun s w ↦ dirichletSemigroupRep hadm hD (t - s) g w)
    (hF_def : F = fun s ↦ ∫ z in K₁, u_fn s z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w)
    (ha : 0 < a) (hab : a < b) (hb : b < t)
    (hr_pos : 0 < r) (hδ_sep : 0 < δ_sep) (hr_lt_sep : r < (δ_sep / 2) / 4)
    (hCK₁_nn : 0 ≤ C_K₁) (hCK₂_nn : 0 ≤ C_K₂) (hMu_nn : 0 ≤ M_u) (hMw_nn : 0 ≤ M_w)
    (hη : 0 < η) (hε_pos : 0 < ε) (hCε_pos : 0 < C_ε) (hCr_pos : 0 < C_r)
    (hCε_eq : C_ε = (2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * (b - a))
    (hε_eq : ε = (η / 2) / C_ε)
    (hCr_eq : C_r = M_u * M_w * (C_K₂ + C_K₁) * (b - a) + 1)
    (hO₁D_sub : {y | Metric.infDist y K₁ ≤ r} ⊆ D)
    (hO₂D_sub : {y | Metric.infDist y K₂ ≤ r} ⊆ D)
    (hO_disj : Disjoint {y | Metric.infDist y K₁ ≤ r} {y | Metric.infDist y K₂ ≤ r})
    (hO₁_dist : ∀ x ∈ {y | Metric.infDist y K₁ ≤ r}, δ_sep / 2 ≤ Metric.infDist x K₂)
    (hO₂_dist : ∀ y ∈ {y | Metric.infDist y K₂ ≤ r}, δ_sep / 2 ≤ Metric.infDist y K₁)
    (hCK₁ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O →
      (∀ x ∈ S, δ_sep / 2 ≤ Metric.infDist x K₁) →
      O ⊆ {y | Metric.infDist y K₁ < (δ_sep / 2) / 4} →
      ∀ {h : ℝ}, 0 < h → ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₁ * h * volume.real S)
    (hCK₂ : ∀ {S O : Set (EuclideanSpace ℝ (Fin d))},
      MeasurableSet S → volume S ≠ ⊤ → MeasurableSet O →
      (∀ x ∈ S, δ_sep / 2 ≤ Metric.infDist x K₂) →
      O ⊆ {y | Metric.infDist y K₂ < (δ_sep / 2) / 4} →
      ∀ {h : ℝ}, 0 < h → ∫ x in S, ∫ y in O, pCan hadm h x y ≤ C_K₂ * h * volume.real S)
    (hvol₁ : volume.real ({y | Metric.infDist y K₁ ≤ r} \ K₁) < (η / 2) / C_r)
    (hvol₂ : volume.real ({y | Metric.infDist y K₂ ≤ r} \ K₂) < (η / 2) / C_r)
    (hu_unif : UniformContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u_fn q.1 q.2)
      (Icc a b ×ˢ K₁))
    (hw_unif : UniformContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_fn q.1 q.2)
      (Icc a b ×ˢ K₂))
    (hF_unif : UniformContinuousOn F (Icc a b))
    (hu_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (u_fn s) K₁)
    (hw_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (w_fn s) K₂)
    (hu_nn : ∀ s ∈ Icc a b, ∀ z ∈ K₁, 0 ≤ u_fn s z)
    (hw_nn : ∀ s ∈ Icc a b, ∀ w ∈ K₂, 0 ≤ w_fn s w)
    (hu_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, u_fn s z ≤ M_u)
    (hw_le : ∀ s ∈ Icc a b, ∀ w ∈ K₂, w_fn s w ≤ M_w)
    (hF_int : IntegrableOn F (Icc a b) volume) :
    ∫ s in Icc a b, F s ≤
      ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f), g⟫ + η := by
  rw [Metric.uniformContinuousOn_iff] at hF_unif hu_unif hw_unif
  obtain ⟨δ_F, _, hF_δ⟩ := hF_unif ε hε_pos
  obtain ⟨δ_u, _, hu_δ⟩ := hu_unif ε hε_pos
  obtain ⟨δ_w, _, hw_δ⟩ := hw_unif ε hε_pos
  let δ_time : ℝ := min δ_F (min δ_u δ_w)
  have hδt_pos : 0 < δ_time := by dsimp only [δ_time]; positivity
  obtain ⟨N₀, hN₀_lt⟩ := exists_nat_one_div_lt (div_pos hδt_pos (sub_pos.mpr hab))
  let M : ℕ := N₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos N₀
  let Δ_M : ℝ := (b - a) / (M : ℝ)
  have hΔM_pos : 0 < Δ_M := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM_pos)
  have hΔM_lt : Δ_M < δ_time := by
    have h1 : (1 : ℝ) / (M : ℝ) < δ_time / (b - a) := by
      dsimp only [M]; push_cast; exact hN₀_lt
    calc Δ_M = (b - a) * ((1 : ℝ) / (M : ℝ)) := by dsimp only [Δ_M]; ring
      _ < (b - a) * (δ_time / (b - a)) :=
          mul_lt_mul_of_pos_left h1 (sub_pos.mpr hab)
      _ = δ_time := by field_simp [(sub_pos.mpr hab).ne']
  have hΔM_lt_F : Δ_M < δ_F := hΔM_lt.trans_le (min_le_left _ _)
  have hΔM_lt_u : Δ_M < δ_u := hΔM_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hΔM_lt_w : Δ_M < δ_w := hΔM_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact duhamel_semigroup_grid_le hadm hU hD hUD hK₁ hK₂ hK₁_ne hK₂_ne hK₁D hK₂D hK₁U
    hdisj hK₁₂_disj hf_nn hg_nn a b t r δ_sep C_K₁ C_K₂ M_u M_w ε C_ε C_r δ_F δ_u δ_w Δ_M η
    u_fn w_fn F hu_fn hw_fn hF_def ha hab hb hr_pos hδ_sep hr_lt_sep
    hCK₁_nn hCK₂_nn hMu_nn hMw_nn hη hε_pos hCε_pos hCr_pos hCε_eq hε_eq hCr_eq
    hO₁D_sub hO₂D_sub hO_disj hO₁_dist hO₂_dist hCK₁ hCK₂ hvol₁ hvol₂
    hu_slice_cont hw_slice_cont hu_nn hw_nn hu_le hw_le hF_int hF_δ hu_δ hw_δ
    M hM_pos rfl hΔM_pos hΔM_lt_F hΔM_lt_u hΔM_lt_w

private lemma duhamel_semigroup_eta_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty)
    (hK₁D : K₁ ⊆ D) (hK₂D : K₂ ⊆ D) (hK₁U : K₁ ⊆ U)
    (hdisj : Disjoint U K₂) (hK₁₂_disj : Disjoint K₁ K₂)
    {f : ↥(dirichletL2Submodule d U)} {g : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (a b t δ_sep M_u M_w η : ℝ)
    (u_fn w_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (F : ℝ → ℝ)
    (hu_fn : u_fn = fun s z ↦ dirichletSemigroupRep hadm hU s f z)
    (hw_fn : w_fn = fun s w ↦ dirichletSemigroupRep hadm hD (t - s) g w)
    (hF_def : F = fun s ↦ ∫ z in K₁, u_fn s z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w)
    (ha : 0 < a) (hab : a < b) (hb : b < t)
    (hδ_sep : 0 < δ_sep) (hdist_sep : ∀ z ∈ K₁, ∀ w ∈ K₂, δ_sep ≤ dist z w)
    (hMu_nn : 0 ≤ M_u) (hMw_nn : 0 ≤ M_w)
    (hu_unif : UniformContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u_fn q.1 q.2)
      (Icc a b ×ˢ K₁))
    (hw_unif : UniformContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_fn q.1 q.2)
      (Icc a b ×ˢ K₂))
    (hF_unif : UniformContinuousOn F (Icc a b))
    (hu_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (u_fn s) K₁)
    (hw_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (w_fn s) K₂)
    (hu_nn : ∀ s ∈ Icc a b, ∀ z ∈ K₁, 0 ≤ u_fn s z)
    (hw_nn : ∀ s ∈ Icc a b, ∀ w ∈ K₂, 0 ≤ w_fn s w)
    (hu_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, u_fn s z ≤ M_u)
    (hw_le : ∀ s ∈ Icc a b, ∀ w ∈ K₂, w_fn s w ≤ M_w)
    (hF_int : IntegrableOn F (Icc a b) volume)
    (hη : 0 < η) :
    ∫ s in Icc a b, F s ≤
      ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f), g⟫ + η := by
  obtain ⟨r₁, _, hO₁D⟩ := exists_thickening_subset_of_isOpen hK₁ hK₁_ne hU hK₁U
  obtain ⟨r₂, _, hO₂D⟩ := exists_thickening_subset_of_isOpen hK₂ hK₂_ne hD hK₂D
  obtain ⟨C_K₁, hCK₁_nn, hCK₁⟩ := exists_compact_nbhd_bump_bound hadm hK₁ (half_pos hδ_sep)
  obtain ⟨C_K₂, hCK₂_nn, hCK₂⟩ := exists_compact_nbhd_bump_bound hadm hK₂ (half_pos hδ_sep)
  let C_ε : ℝ := (2 + 3 * (M_u + M_w) * C_K₂ * volume.real K₁) * (b - a)
  have hCε_pos : 0 < C_ε := by dsimp only [C_ε]; positivity
  let ε : ℝ := (η / 2) / C_ε
  have hε_pos : 0 < ε := div_pos (half_pos hη) hCε_pos
  let C_r : ℝ := M_u * M_w * (C_K₂ + C_K₁) * (b - a) + 1
  have hCr_pos : 0 < C_r := by dsimp only [C_r]; positivity
  have htend_r₁ := tendsto_volume_thickening_sdiff hK₁ hK₁_ne
  have htend_r₂ := tendsto_volume_thickening_sdiff hK₂ hK₂_ne
  rw [Metric.tendsto_nhdsWithin_nhds] at htend_r₁ htend_r₂
  obtain ⟨δ_r₁, _, hr₁_bd⟩ := htend_r₁ ((η / 2) / C_r) (div_pos (half_pos hη) hCr_pos)
  obtain ⟨δ_r₂, _, hr₂_bd⟩ := htend_r₂ ((η / 2) / C_r) (div_pos (half_pos hη) hCr_pos)
  let r : ℝ := min (min r₁ r₂) (min (δ_sep / 16) (min δ_r₁ δ_r₂ / 2))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt_r₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_lt_r₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le8 : r ≤ δ_sep / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_lt_sep : r < (δ_sep / 2) / 4 := by linarith
  have hr_lt_δ₁ : r < δ_r₁ := by
    have h1 : r ≤ min δ_r₁ δ_r₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [min_le_left δ_r₁ δ_r₂]
  have hr_lt_δ₂ : r < δ_r₂ := by
    have h1 : r ≤ min δ_r₁ δ_r₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [min_le_right δ_r₁ δ_r₂]
  have hO₁U : {y | Metric.infDist y K₁ ≤ r} ⊆ U := fun y hy ↦
    hO₁D ((hy : Metric.infDist y K₁ ≤ r).trans hr_lt_r₁)
  have hO₁D_sub : {y | Metric.infDist y K₁ ≤ r} ⊆ D := hO₁U.trans hUD
  have hO₂D_sub : {y | Metric.infDist y K₂ ≤ r} ⊆ D := fun y hy ↦
    hO₂D ((hy : Metric.infDist y K₂ ≤ r).trans hr_lt_r₂)
  have hO₁_dist : ∀ x ∈ {y | Metric.infDist y K₁ ≤ r}, δ_sep / 2 ≤ Metric.infDist x K₂ := by
    intro x hx
    obtain ⟨z, hzK₁, hz_eq⟩ := hK₁.exists_infDist_eq_dist hK₁_ne x
    obtain ⟨w, hwK₂, hw_eq⟩ := hK₂.exists_infDist_eq_dist hK₂_ne x
    have hd_zw : δ_sep ≤ dist z w := hdist_sep z hzK₁ w hwK₂
    have htri : dist z w ≤ dist x z + dist x w := by
      rw [dist_comm x z]; exact dist_triangle z x w
    have hx_le : dist x z ≤ r := by rw [← hz_eq]; exact hx
    linarith [hw_eq]
  have hO₂_dist : ∀ y ∈ {y | Metric.infDist y K₂ ≤ r}, δ_sep / 2 ≤ Metric.infDist y K₁ := by
    intro y hy
    obtain ⟨w, hwK₂, hw_eq⟩ := hK₂.exists_infDist_eq_dist hK₂_ne y
    obtain ⟨z, hzK₁, hz_eq⟩ := hK₁.exists_infDist_eq_dist hK₁_ne y
    have hd_zw : δ_sep ≤ dist z w := hdist_sep z hzK₁ w hwK₂
    have htri : dist z w ≤ dist y z + dist y w := by
      rw [dist_comm y z]; exact dist_triangle z y w
    have hy_le : dist y w ≤ r := by rw [← hw_eq]; exact hy
    linarith [hz_eq]
  have hO_disj : Disjoint {y | Metric.infDist y K₁ ≤ r} {y | Metric.infDist y K₂ ≤ r} := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have h1 := hO₁_dist y hy₁
    have h2 : Metric.infDist y K₂ ≤ r := hy₂
    linarith
  have hvol₁ : volume.real ({y | Metric.infDist y K₁ ≤ r} \ K₁) < (η / 2) / C_r := by
    have hd := hr₁_bd hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ₁)
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hd
  have hvol₂ : volume.real ({y | Metric.infDist y K₂ ≤ r} \ K₂) < (η / 2) / C_r := by
    have hd := hr₂_bd hr_pos (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ₂)
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hd
  exact duhamel_semigroup_time_grid hadm hU hD hUD hK₁ hK₂ hK₁_ne hK₂_ne hK₁D hK₂D hK₁U
    hdisj hK₁₂_disj hf_nn hg_nn a b t r δ_sep C_K₁ C_K₂ M_u M_w ε C_ε C_r η
    u_fn w_fn F hu_fn hw_fn hF_def ha hab hb hr_pos hδ_sep hr_lt_sep
    hCK₁_nn hCK₂_nn hMu_nn hMw_nn hη hε_pos hCε_pos hCr_pos rfl rfl rfl
    hO₁D_sub hO₂D_sub hO_disj hO₁_dist hO₂_dist hCK₁ hCK₂ hvol₁ hvol₂
    hu_unif hw_unif hF_unif hu_slice_cont hw_slice_cont hu_nn hw_nn hu_le hw_le hF_int

lemma duhamel_semigroup_compact_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty)
    (hK₁U : K₁ ⊆ U) (hK₂D : K₂ ⊆ D) (hdisj : Disjoint U K₂)
    {f : ↥(dirichletL2Submodule d U)} {g : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < t) :
    ∫ s in Icc a b, ∫ z in K₁,
        dirichletSemigroupRep hadm hU s f z *
          ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
            dirichletSemigroupRep hadm hD (t - s) g w ≤
      ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD f), g⟫ := by
  let u_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s z ↦ dirichletSemigroupRep hadm hU s f z
  let w_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s w ↦ dirichletSemigroupRep hadm hD (t - s) g w
  let F : ℝ → ℝ := fun s ↦ ∫ z in K₁, u_fn s z *
    ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w * w_fn s w
  have hu_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u_fn q.1 q.2)
      (Icc a b ×ˢ K₁) :=
    (continuousOn_prod_dirichletSemigroupRep hadm hU f).mono fun ⟨s, z⟩ ⟨hs, hz⟩ ↦
      ⟨ha.trans_le hs.1, hK₁U hz⟩
  have hw_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w_fn q.1 q.2)
      (Icc a b ×ˢ K₂) :=
    (continuousOn_prod_dirichletSemigroupRep hadm hD g).comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      fun ⟨s, w⟩ ⟨hs, hw⟩ ↦ ⟨sub_pos.mpr (hs.2.trans_lt hb), hK₂D hw⟩
  have hK₁D : K₁ ⊆ D := hK₁U.trans hUD
  have hK₁₂_disj : Disjoint K₁ K₂ := hdisj.mono_left hK₁U
  obtain ⟨δ_sep, hδ_sep, _, _, hdist_sep, _⟩ :=
    exists_bounded_jumpKernel_of_compact_disjoint hadm hK₁ hK₂ hK₁₂_disj
  have hu_nn : ∀ s ∈ Icc a b, ∀ z ∈ K₁, 0 ≤ u_fn s z := fun s hs z _ ↦
    dirichletSemigroupRep_nonneg hadm hU (ha.trans_le hs.1) hf_nn z
  have hw_nn : ∀ s ∈ Icc a b, ∀ w ∈ K₂, 0 ≤ w_fn s w := fun s hs w _ ↦
    dirichletSemigroupRep_nonneg hadm hD (sub_pos.mpr (hs.2.trans_lt hb)) hg_nn w
  have hprod₁ : IsCompact (Icc a b ×ˢ K₁) := isCompact_Icc.prod hK₁
  have hprod₂ : IsCompact (Icc a b ×ˢ K₂) := isCompact_Icc.prod hK₂
  have hprod₁_ne : (Icc a b ×ˢ K₁).Nonempty := ⟨(a, hK₁_ne.some), ⟨le_rfl, hab.le⟩, hK₁_ne.some_mem⟩
  have hprod₂_ne : (Icc a b ×ˢ K₂).Nonempty := ⟨(a, hK₂_ne.some), ⟨le_rfl, hab.le⟩, hK₂_ne.some_mem⟩
  obtain ⟨⟨s_u, z_u⟩, hsz_u, hmax_u⟩ := hprod₁.exists_isMaxOn hprod₁_ne hu_cont
  obtain ⟨⟨s_w, w_w⟩, hsw_w, hmax_w⟩ := hprod₂.exists_isMaxOn hprod₂_ne hw_cont
  let M_u : ℝ := u_fn s_u z_u
  let M_w : ℝ := w_fn s_w w_w
  have hMu_nn : 0 ≤ M_u := hu_nn s_u hsz_u.1 z_u hsz_u.2
  have hMw_nn : 0 ≤ M_w := hw_nn s_w hsw_w.1 w_w hsw_w.2
  have hu_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, u_fn s z ≤ M_u := fun s hs z hz ↦
    (isMaxOn_iff.mp hmax_u) (s, z) ⟨hs, hz⟩
  have hw_le : ∀ s ∈ Icc a b, ∀ w ∈ K₂, w_fn s w ≤ M_w := fun s hs z hz ↦
    (isMaxOn_iff.mp hmax_w) (s, z) ⟨hs, hz⟩
  have hu_unif := hprod₁.uniformContinuousOn_of_continuous hu_cont
  have hw_unif := hprod₂.uniformContinuousOn_of_continuous hw_cont
  have hu_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (u_fn s) K₁ := fun s hs ↦
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hs, hz⟩
  have hw_slice_cont : ∀ s ∈ Icc a b, ContinuousOn (w_fn s) K₂ := fun s hs ↦
    hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun w hw ↦ ⟨hs, hw⟩
  have hF_cont : ContinuousOn F (Icc a b) :=
    duhamel_F_continuousOn hadm hK₁ hK₂ hK₁_ne hK₂_ne hK₁₂_disj hab.le
      hu_cont hw_cont hu_nn hw_nn
  have hF_int : IntegrableOn F (Icc a b) volume := hF_cont.integrableOn_Icc
  have hF_unif := isCompact_Icc.uniformContinuousOn_of_continuous hF_cont
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  exact duhamel_semigroup_eta_le hadm hU hD hUD hK₁ hK₂ hK₁_ne hK₂_ne hK₁D hK₂D hK₁U
    hdisj hK₁₂_disj hf_nn hg_nn a b t δ_sep M_u M_w η u_fn w_fn F rfl rfl rfl
    ha hab hb hδ_sep hdist_sep hMu_nn hMw_nn hu_unif hw_unif hF_unif hu_slice_cont hw_slice_cont
    hu_nn hw_nn hu_le hw_le hF_int hη

private noncomputable def indicatorL2Submodule {D V₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hV₀ : MeasurableSet V₀) (hV₀_fin : volume V₀ ≠ ⊤) (hV₀D : V₀ ⊆ D) :
    ↥(dirichletL2Submodule d D) :=
  let g : EuclideanSpace ℝ (Fin d) → ℝ := V₀.indicator (fun _ ↦ (1 : ℝ))
  have hg_mem : MemLp g 2 volume :=
    memLp_indicator_const 2 hV₀.nullMeasurableSet (1 : ℝ) (Or.inr hV₀_fin)
  ⟨hg_mem.toLp g, by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [hg_mem.coeFn_toLp] with y hy hyD
    rw [hy]
    exact Set.indicator_of_notMem (fun hyV ↦ hyD (hV₀D hyV)) _⟩

private lemma indicatorL2Submodule_ae {D V₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hV₀ : MeasurableSet V₀) (hV₀_fin : volume V₀ ≠ ⊤) (hV₀D : V₀ ⊆ D) :
    ((indicatorL2Submodule hV₀ hV₀_fin hV₀D).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      V₀.indicator (fun _ ↦ (1 : ℝ)) :=
  MemLp.coeFn_toLp (memLp_indicator_const 2 hV₀.nullMeasurableSet (1 : ℝ) (Or.inr hV₀_fin))

private lemma dirichletSemigroupRep_indicatorL2 (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D V₀ : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hV₀ : MeasurableSet V₀) (hV₀_fin : volume V₀ ≠ ⊤) (hV₀D : V₀ ⊆ D)
    {τ : ℝ} (hτ : 0 < τ) (w : EuclideanSpace ℝ (Fin d)) :
    dirichletSemigroupRep hadm hD τ (indicatorL2Submodule hV₀ hV₀_fin hV₀D) w =
      transitionProb (pDCan hadm D) τ w V₀ volume := by
  rw [← integral_pDCan_mul_eq_rep hadm hD hτ w (indicatorL2Submodule hV₀ hV₀_fin hV₀D),
    transitionProb_apply]
  have hae : (fun y ↦ pDCan hadm D τ w y *
      ((indicatorL2Submodule hV₀ hV₀_fin hV₀D).1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[volume]
      fun y ↦ V₀.indicator (fun y ↦ pDCan hadm D τ w y) y := by
    filter_upwards [indicatorL2Submodule_ae hV₀ hV₀_fin hV₀D] with y hy
    rw [hy]
    by_cases hyV : y ∈ V₀ <;> simp [hyV]
  rw [setIntegral_congr_ae hD.measurableSet (hae.mono fun y hy _ ↦ hy),
    setIntegral_indicator hV₀, Set.inter_eq_right.mpr hV₀D]

private lemma duhamel_pointwise_rhs_tendsto (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D V₀ : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hV₀ : MeasurableSet V₀) (hV₀_fin : volume V₀ ≠ ⊤) (hV₀D : V₀ ⊆ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {t r₀ : ℝ} (ht : 0 < t) (_hr₀ : 0 < r₀)
    (hball : ∀ r ∈ Ioo 0 r₀, Metric.ball x r ⊆ U)
    {r_seq : ℕ → ℝ} (hr_pos : ∀ n, 0 < r_seq n) (hr_lt : ∀ n, r_seq n < r₀)
    (hr_lim : Tendsto r_seq atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        ⟪(dirichletSemigroup hadm hD).op t
            (embedL2Submodule hUD (ballAvgSubmodule hU x (r_seq n))),
          indicatorL2Submodule hV₀ hV₀_fin hV₀D⟫)
      atTop (nhds (transitionProb (pDCan hadm D) t x V₀ volume)) := by
  let g := indicatorL2Submodule hV₀ hV₀_fin hV₀D
  have hinner_eq : ∀ n,
      ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD (ballAvgSubmodule hU x (r_seq n))),
          g⟫ =
        ⨍ y in Metric.ball x (r_seq n), dirichletSemigroupRep hadm hD t g y ∂volume := fun n ↦ by
    have hsym : ⟪(dirichletSemigroup hadm hD).op t
          (embedL2Submodule hUD (ballAvgSubmodule hU x (r_seq n))), g⟫ =
        ⟪embedL2Submodule hUD (ballAvgSubmodule hU x (r_seq n)),
          (dirichletSemigroup hadm hD).op t g⟫ :=
      (dirichletSemigroup hadm hD).symm ht.le _ _
    rw [hsym]
    change ⟪(embedL2Submodule hUD (ballAvgSubmodule hU x (r_seq n))).1,
      ((dirichletSemigroup hadm hD).op t g).1⟫ = _
    rw [dirichletL2_inner_eq]
    have hae : (fun y ↦
        ((embedL2Submodule hUD (ballAvgSubmodule hU x (r_seq n))).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) y *
        (((dirichletSemigroup hadm hD).op t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[volume]
        (Metric.ball x (r_seq n)).indicator
          (fun y ↦ (volume.real (Metric.ball x (r_seq n)))⁻¹ *
            dirichletSemigroupRep hadm hD t g y) := by
      have hsub := hball (r_seq n) ⟨hr_pos n, hr_lt n⟩
      have hinter : U ∩ Metric.ball x (r_seq n) = Metric.ball x (r_seq n) :=
        Set.inter_eq_right.mpr hsub
      filter_upwards [ballAvgSubmodule_ae hU x (r_seq n),
        dirichletSemigroupRep_ae_eq hadm hD ht g] with y hyf hyg
      change ((ballAvgSubmodule hU x (r_seq n)).1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
          (((dirichletSemigroup hadm hD).op t g).1 : EuclideanSpace ℝ (Fin d) → ℝ) y = _
      rw [hyf, ← hyg, hinter]
      by_cases hy : y ∈ Metric.ball x (r_seq n) <;> simp [hy]
    rw [integral_congr_ae hae, integral_indicator Metric.isOpen_ball.measurableSet,
      integral_const_mul, setAverage_eq, smul_eq_mul]
  have hcont_g : ContinuousWithinAt (fun y ↦ dirichletSemigroupRep hadm hD t g y) D x :=
    ((continuousOn_prod_dirichletSemigroupRep hadm hD g).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨ht, hy⟩).continuousWithinAt (hUD hx)
  have hloc_g : ∀ r > 0, IntegrableOn (fun y ↦ dirichletSemigroupRep hadm hD t g y)
      (Metric.ball x r) volume := fun r _ ↦ by
    refine (integrableOn_const (measure_ball_lt_top (x := x) (r := r)).ne (C := 1)).mono'
      ?_ (ae_of_all _ fun y ↦ ?_)
    · have heq : (fun y ↦ dirichletSemigroupRep hadm hD t g y) =
          fun y ↦ transitionProb (pDCan hadm D) t y V₀ volume :=
        funext fun y ↦ dirichletSemigroupRep_indicatorL2 hadm hD hV₀ hV₀_fin hV₀D ht y
      rw [heq]
      have hp_meas : StronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pDCan hadm D t q.1 q.2) :=
        ((measurable_pDCan hadm D).comp
          (measurable_const.prodMk measurable_id)).stronglyMeasurable
      exact (hp_meas.integral_prod_right' (ν := volume.restrict V₀)).aestronglyMeasurable
    · rw [dirichletSemigroupRep_indicatorL2 hadm hD hV₀ hV₀_fin hV₀D ht y, Real.norm_eq_abs]
      have hnn : 0 ≤ transitionProb (pDCan hadm D) t y V₀ volume :=
        setIntegral_nonneg hV₀ fun v _ ↦ pDCan_nonneg hadm D t y v
      have hle_surv : transitionProb (pDCan hadm D) t y V₀ volume ≤
          survivalProb (pDCan hadm D) D t y volume := by
        rw [transitionProb_apply, survivalProb_apply]
        exact setIntegral_mono_set (pDCan_integrableOn_and_survivalProb_le_one hadm hD ht y).1
          (ae_of_all _ fun v ↦ pDCan_nonneg hadm D t y v) hV₀D.eventuallySubset
      rw [abs_of_nonneg hnn]
      exact hle_surv.trans (pDCan_integrableOn_and_survivalProb_le_one hadm hD ht y).2
  have htend := tendsto_setAverage_ball_of_continuousWithinAt hadm hD (hUD hx) hcont_g hloc_g
  rw [dirichletSemigroupRep_indicatorL2 hadm hD hV₀ hV₀_fin hV₀D ht x] at htend
  have htend_seq := htend.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
    (Eventually.of_forall fun n ↦ hr_pos n))
  exact htend_seq.congr fun n ↦ (hinner_eq n).symm

lemma duhamel_pointwise_compact_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {U D K₁ K₂ V₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hD : IsOpen D) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁U : K₁ ⊆ U) (hK₂D : K₂ ⊆ D) (hdisj : Disjoint U K₂)
    (hV₀ : MeasurableSet V₀) (hV₀_fin : volume V₀ ≠ ⊤) (hV₀D : V₀ ⊆ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < t) :
    ∫ s in Icc a b, ∫ z in K₁, pDCan hadm U s x z *
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume ≤
      transitionProb (pDCan hadm D) t x V₀ volume := by
  have htr_nn : 0 ≤ transitionProb (pDCan hadm D) t x V₀ volume :=
    setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D t x y
  by_cases hK₁_ne : K₁.Nonempty
  · by_cases hK₂_ne : K₂.Nonempty
    · obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU x hx
      let r₀ : ℝ := r₁ / 2
      have hr₀ : 0 < r₀ := half_pos hr₁
      have hr₀_lt : r₀ < r₁ := half_lt_self hr₁
      have hcb_sub : Metric.closedBall x r₀ ⊆ U :=
        (Metric.closedBall_subset_ball hr₀_lt).trans hball₁
      let r_seq : ℕ → ℝ := fun n ↦ r₀ / ((n : ℝ) + 1)
      have hr_pos : ∀ n, 0 < r_seq n := fun n ↦ div_pos hr₀ (by positivity)
      have hr_le : ∀ n, r_seq n ≤ r₀ := fun n ↦
        div_le_self hr₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hr_lt : ∀ n, r_seq n < r₁ := fun n ↦ (hr_le n).trans_lt hr₀_lt
      have hr_lim : Tendsto r_seq atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let f_seq : ℕ → ↥(dirichletL2Submodule d U) := fun n ↦ ballAvgSubmodule hU x (r_seq n)
      let g := indicatorL2Submodule hV₀ hV₀_fin hV₀D
      have hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
          (g.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
        filter_upwards [indicatorL2Submodule_ae hV₀ hV₀_fin hV₀D] with y hy
        rw [hy]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      have hle_seq : ∀ n,
          (∫ s in Icc a b, ∫ z in K₁,
            dirichletSemigroupRep hadm hU s (f_seq n) z *
              ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
                transitionProb (pDCan hadm D) (t - s) w V₀ volume) ≤
            ⟪(dirichletSemigroup hadm hD).op t (embedL2Submodule hUD (f_seq n)), g⟫ := by
        intro n
        have hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
            ((f_seq n).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
          filter_upwards [ballAvgSubmodule_ae hU x (r_seq n)] with y hy
          rw [hy]; exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr measureReal_nonneg) y
        have hstep := duhamel_semigroup_compact_le hadm hU hD hUD hK₁ hK₂ hK₁_ne hK₂_ne
          hK₁U hK₂D hdisj hf_nn hg_nn ha hab hb
        refine le_trans (le_of_eq ?_) hstep
        refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        refine setIntegral_congr_fun hK₁.isClosed.measurableSet fun z _ ↦ ?_
        congr 1
        refine setIntegral_congr_fun hK₂.isClosed.measurableSet fun w _ ↦ ?_
        rw [dirichletSemigroupRep_indicatorL2 hadm hD hV₀ hV₀_fin hV₀D
          (sub_pos.mpr (hs.2.trans_lt hb)) w]
      have hK₁₂_disj : Disjoint K₁ K₂ := hdisj.mono_left hK₁U
      obtain ⟨_, _, M_J, hMJ_nn, _, hJ_bd⟩ :=
        exists_bounded_jumpKernel_of_compact_disjoint hadm hK₁ hK₂ hK₁₂_disj
      have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff
      have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff
      have hcomp_p : IsCompact (Icc a b ×ˢ (K₁ ×ˢ Metric.closedBall x r₀)) :=
        isCompact_Icc.prod (hK₁.prod (isCompact_closedBall x r₀))
      have hcont_p : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pDCan hadm U q.1 q.2.1 q.2.2) (Icc a b ×ˢ (K₁ ×ˢ Metric.closedBall x r₀)) :=
        (continuousOn_pDCan hadm hU).mono fun ⟨s, z, y⟩ ⟨hs, hz, hy⟩ ↦
          ⟨ha.trans_le hs.1, hK₁U hz, hcb_sub hy⟩
      obtain ⟨M_p0, hMp0⟩ := hcomp_p.exists_bound_of_continuousOn hcont_p
      let M_p : ℝ := max M_p0 0
      have hMp_nn : 0 ≤ M_p := le_max_right _ _
      have hf_eq_avg : ∀ n, ∀ s ∈ Icc a b, ∀ z ∈ K₁,
          dirichletSemigroupRep hadm hU s (f_seq n) z =
            ⨍ y in Metric.ball x (r_seq n), pDCan hadm U s z y ∂volume := fun n s hs z _ ↦ by
        rw [← integral_pDCan_mul_eq_rep hadm hU (ha.trans_le hs.1) z (f_seq n)]
        have hball_sub : Metric.ball x (r_seq n) ⊆ U :=
          (Metric.ball_subset_ball (hr_lt n).le).trans hball₁
        have hinter : U ∩ Metric.ball x (r_seq n) = Metric.ball x (r_seq n) :=
          Set.inter_eq_right.mpr hball_sub
        have hae : (fun y ↦ pDCan hadm U s z y *
            ((f_seq n).1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[volume]
            (Metric.ball x (r_seq n)).indicator
              (fun y ↦ (volume.real (Metric.ball x (r_seq n)))⁻¹ * pDCan hadm U s z y) := by
          filter_upwards [ballAvgSubmodule_ae hU x (r_seq n)] with y hy
          rw [hy, hinter]
          by_cases hyb : y ∈ Metric.ball x (r_seq n) <;> simp [hyb, mul_comm]
        rw [setIntegral_congr_ae hU.measurableSet (hae.mono fun y hy _ ↦ hy),
          setIntegral_indicator Metric.isOpen_ball.measurableSet,
          Set.inter_eq_right.mpr hball_sub, integral_const_mul, setAverage_eq, smul_eq_mul]
      have hf_bdd : ∀ n, ∀ s ∈ Icc a b, ∀ z ∈ K₁,
          0 ≤ dirichletSemigroupRep hadm hU s (f_seq n) z ∧
          dirichletSemigroupRep hadm hU s (f_seq n) z ≤ M_p := fun n s hs z hz ↦ by
        rw [hf_eq_avg n s hs z hz, setAverage_eq, smul_eq_mul]
        have hnn : 0 ≤ ∫ y in Metric.ball x (r_seq n), pDCan hadm U s z y :=
          setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ pDCan_nonneg hadm U s z y
        refine ⟨mul_nonneg (inv_nonneg.mpr measureReal_nonneg) hnn, ?_⟩
        by_cases hvol : volume.real (Metric.ball x (r_seq n)) = 0
        · simp [hvol, hMp_nn]
        · have hvol_pos : 0 < volume.real (Metric.ball x (r_seq n)) :=
            lt_of_le_of_ne measureReal_nonneg (Ne.symm hvol)
          have hint_p := (pDCan_integrableOn_and_survivalProb_le_one hadm hU
            (ha.trans_le hs.1) z).1.mono_set ((Metric.ball_subset_ball (hr_lt n).le).trans hball₁)
          have hle_int : ∫ y in Metric.ball x (r_seq n), pDCan hadm U s z y ≤
              M_p * volume.real (Metric.ball x (r_seq n)) := by
            have h1 := setIntegral_mono_on hint_p (integrableOn_const measure_ball_lt_top.ne
              (C := M_p)) Metric.isOpen_ball.measurableSet fun y hy ↦ by
                have hy_cb : y ∈ Metric.closedBall x r₀ :=
                  Metric.ball_subset_closedBall (Metric.ball_subset_ball (hr_le n) hy)
                exact ((le_abs_self _).trans (hMp0 (s, z, y) ⟨hs, hz, hy_cb⟩)).trans
                  (le_max_left _ _)
            simpa [setIntegral_const, smul_eq_mul, mul_comm M_p] using h1
          calc (volume.real (Metric.ball x (r_seq n)))⁻¹ *
                ∫ y in Metric.ball x (r_seq n), pDCan hadm U s z y
              ≤ (volume.real (Metric.ball x (r_seq n)))⁻¹ *
                  (M_p * volume.real (Metric.ball x (r_seq n))) :=
                mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr measureReal_nonneg)
            _ = M_p := by field_simp [hvol_pos.ne']
      have hf_tend : ∀ s ∈ Icc a b, ∀ z ∈ K₁,
          Tendsto (fun n ↦ dirichletSemigroupRep hadm hU s (f_seq n) z)
            atTop (nhds (pDCan hadm U s x z)) := fun s hs z hz ↦ by
        have heq : (fun n ↦ dirichletSemigroupRep hadm hU s (f_seq n) z) =
            fun n ↦ ⨍ y in Metric.ball x (r_seq n), pDCan hadm U s z y ∂volume :=
          funext fun n ↦ hf_eq_avg n s hs z hz
        rw [heq]
        have hc : ContinuousWithinAt (fun y ↦ pDCan hadm U s z y) U x :=
          ((continuousOn_pDCan hadm hU).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
            fun y hy ↦ ⟨ha.trans_le hs.1, hK₁U hz, hy⟩).continuousWithinAt hx
        have hloc : ∀ r > 0, IntegrableOn (fun y ↦ pDCan hadm U s z y) (Metric.ball x r) volume :=
          fun r _ ↦ by
            have hintU := (pDCan_integrableOn_and_survivalProb_le_one hadm hU
              (ha.trans_le hs.1) z).1
            have hind : Integrable (U.indicator (fun y ↦ pDCan hadm U s z y)) volume :=
              (integrable_indicator_iff hU.measurableSet).mpr hintU
            have hind_eq : (fun y ↦ pDCan hadm U s z y) =
                U.indicator (fun y ↦ pDCan hadm U s z y) := by
              ext y
              by_cases hyU : y ∈ U
              · simp [hyU]
              · simp [hyU, pDCan_eq_zero_of_not_mem hadm hU (ha.trans_le hs.1) (Or.inr hyU)]
            rw [hind_eq]
            exact hind.integrableOn
        have htend := tendsto_setAverage_ball_of_continuousWithinAt hadm hU hx hc hloc
        rw [pDCan_symm hadm U s z x] at htend
        refine htend.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim ?_)
        exact Eventually.of_forall fun n ↦ hr_pos n
      let Ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s z ↦
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume
      have hΨ_nn : ∀ s ∈ Icc a b, ∀ z ∈ K₁, 0 ≤ Ψ s z := fun s _ z _ ↦
        setIntegral_nonneg hK₂.isClosed.measurableSet fun w _ ↦
          mul_nonneg (hJ_nn z w) (setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y)
      have hΨ_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, Ψ s z ≤ M_J * volume.real K₂ := fun s hs z hz ↦ by
        have hint_w : IntegrableOn (fun w ↦ stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V₀ volume) K₂ volume := by
          refine (integrableOn_const hK₂.measure_lt_top.ne (C := M_J)).mono' ?_ ?_
          · have hm_J : Measurable (stableLikeJumpKernel β α ψ κ z) :=
              hJ_meas.comp (measurable_const.prodMk measurable_id)
            have hc_tr : ContinuousOn (fun w ↦ transitionProb (pDCan hadm D) (t - s) w V₀ volume)
                K₂ := by
              have h1 := ((continuousOn_prod_dirichletSemigroupRep hadm hD g).comp
                (continuous_const.prodMk continuous_id).continuousOn
                (fun w hw ↦ ⟨sub_pos.mpr (hs.2.trans_lt hb), hK₂D hw⟩))
              exact h1.congr fun w _ ↦
                (dirichletSemigroupRep_indicatorL2 hadm hD hV₀ hV₀_fin hV₀D
                  (sub_pos.mpr (hs.2.trans_lt hb)) w).symm
            exact hm_J.aestronglyMeasurable.mul
              (hc_tr.aestronglyMeasurable hK₂.isClosed.measurableSet)
          · filter_upwards [ae_restrict_mem hK₂.isClosed.measurableSet] with w hw
            have htr_nn_w : 0 ≤ transitionProb (pDCan hadm D) (t - s) w V₀ volume :=
              setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y
            have htr_le1 : transitionProb (pDCan hadm D) (t - s) w V₀ volume ≤ 1 := by
              have hsurv := (pDCan_integrableOn_and_survivalProb_le_one hadm hD
                (sub_pos.mpr (hs.2.trans_lt hb)) w).2
              refine le_trans ?_ hsurv
              rw [transitionProb_apply, survivalProb_apply]
              exact setIntegral_mono_set
                (pDCan_integrableOn_and_survivalProb_le_one hadm hD
                  (sub_pos.mpr (hs.2.trans_lt hb)) w).1
                (ae_of_all _ fun y ↦ pDCan_nonneg hadm D (t - s) w y) hV₀D.eventuallySubset
            rw [Real.norm_of_nonneg (mul_nonneg (hJ_nn z w) htr_nn_w)]
            exact mul_le_of_le_one_right hMJ_nn htr_le1 |>.trans'
              (mul_le_mul_of_nonneg_right (hJ_bd z hz w hw) htr_nn_w)
        have h1 := setIntegral_mono_on hint_w
          (integrableOn_const hK₂.measure_lt_top.ne (C := M_J))
          hK₂.isClosed.measurableSet fun w hw ↦ by
            have htr_nn_w : 0 ≤ transitionProb (pDCan hadm D) (t - s) w V₀ volume :=
              setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y
            have htr_le1 : transitionProb (pDCan hadm D) (t - s) w V₀ volume ≤ 1 := by
              have hsurv := (pDCan_integrableOn_and_survivalProb_le_one hadm hD
                (sub_pos.mpr (hs.2.trans_lt hb)) w).2
              refine le_trans ?_ hsurv
              rw [transitionProb_apply, survivalProb_apply]
              exact setIntegral_mono_set
                (pDCan_integrableOn_and_survivalProb_le_one hadm hD
                  (sub_pos.mpr (hs.2.trans_lt hb)) w).1
                (ae_of_all _ fun y ↦ pDCan_nonneg hadm D (t - s) w y) hV₀D.eventuallySubset
            exact (mul_le_mul (hJ_bd z hz w hw) htr_le1 htr_nn_w hMJ_nn).trans_eq (mul_one _)
        refine h1.trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hΨ_ae : ∀ s ∈ Icc a b, AEStronglyMeasurable (Ψ s) (volume.restrict K₁) := fun s hs ↦ by
        have hw_ae : AEStronglyMeasurable
            (fun w ↦ transitionProb (pDCan hadm D) (t - s) w V₀ volume)
            (volume.restrict K₂) := by
          have hc_tr : ContinuousOn (fun w ↦ transitionProb (pDCan hadm D) (t - s) w V₀ volume)
              K₂ := by
            have h1 := (continuousOn_prod_dirichletSemigroupRep hadm hD g).comp
              (continuous_const.prodMk continuous_id).continuousOn
              (fun w hw ↦ ⟨sub_pos.mpr (hs.2.trans_lt hb), hK₂D hw⟩)
            exact h1.congr fun w _ ↦
              (dirichletSemigroupRep_indicatorL2 hadm hD hV₀ hV₀_fin hV₀D
                (sub_pos.mpr (hs.2.trans_lt hb)) w).symm
          exact hc_tr.aestronglyMeasurable hK₂.isClosed.measurableSet
        have hpw : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            stableLikeJumpKernel β α ψ κ q.1 q.2 *
              hw_ae.mk (fun w ↦ transitionProb (pDCan hadm D) (t - s) w V₀ volume) q.2) :=
          hJ_meas.mul (hw_ae.stronglyMeasurable_mk.measurable.comp measurable_snd)
        refine ((hpw.stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict K₂)).aestronglyMeasurable (μ := volume.restrict K₁)).congr
          (ae_of_all _ fun z ↦ integral_congr_ae (hw_ae.ae_eq_mk.symm.mono fun w hw ↦ by
            dsimp only; rw [hw]))
      have htend_s : ∀ s ∈ Icc a b,
          Tendsto (fun n ↦ ∫ z in K₁, dirichletSemigroupRep hadm hU s (f_seq n) z * Ψ s z)
            atTop (nhds (∫ z in K₁, pDCan hadm U s x z * Ψ s z)) := fun s hs ↦ by
        refine tendsto_integral_of_dominated_convergence
          (fun _ ↦ M_p * (M_J * volume.real K₂)) ?_
          (integrableOn_const hK₁.measure_lt_top.ne) ?_ ?_
        · intro n
          have hc_u : ContinuousOn (fun z ↦ dirichletSemigroupRep hadm hU s (f_seq n) z) K₁ :=
            (continuousOn_prod_dirichletSemigroupRep hadm hU (f_seq n)).comp
              (continuous_const.prodMk continuous_id).continuousOn
              fun z hz ↦ ⟨ha.trans_le hs.1, hK₁U hz⟩
          exact (hc_u.aestronglyMeasurable hK₁.isClosed.measurableSet).mul (hΨ_ae s hs)
        · intro n
          filter_upwards [ae_restrict_mem hK₁.isClosed.measurableSet] with z hz
          have hb1 := hf_bdd n s hs z hz
          have hb2 := hΨ_nn s hs z hz
          have hb3 := hΨ_le s hs z hz
          rw [Real.norm_of_nonneg (mul_nonneg hb1.1 hb2)]
          exact mul_le_mul hb1.2 hb3 hb2 hMp_nn
        · filter_upwards [ae_restrict_mem hK₁.isClosed.measurableSet] with z hz
          exact (hf_tend s hs z hz).mul_const (Ψ s z)
      have htend_lhs :
          Tendsto (fun n ↦ ∫ s in Icc a b, ∫ z in K₁,
              dirichletSemigroupRep hadm hU s (f_seq n) z * Ψ s z)
            atTop (nhds (∫ s in Icc a b, ∫ z in K₁, pDCan hadm U s x z * Ψ s z)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun _ ↦ (M_p * (M_J * volume.real K₂)) * volume.real K₁) ?_
          (integrableOn_const measure_Icc_lt_top.ne) ?_ ?_
        · intro n
          have hu_c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              dirichletSemigroupRep hadm hU q.1 (f_seq n) q.2) (Icc a b ×ˢ K₁) :=
            (continuousOn_prod_dirichletSemigroupRep hadm hU (f_seq n)).mono
              fun ⟨s, z⟩ ⟨hs, hz⟩ ↦ ⟨ha.trans_le hs.1, hK₁U hz⟩
          have hw_c : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              transitionProb (pDCan hadm D) (t - q.1) q.2 V₀ volume) (Icc a b ×ˢ K₂) :=
            ((continuousOn_prod_dirichletSemigroupRep hadm hD g).comp
              ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
              fun ⟨s, w⟩ ⟨hs, hw⟩ ↦ ⟨sub_pos.mpr (hs.2.trans_lt hb), hK₂D hw⟩).congr
              fun ⟨s, w⟩ ⟨hs, _⟩ ↦
                (dirichletSemigroupRep_indicatorL2 hadm hD hV₀ hV₀_fin hV₀D
                  (sub_pos.mpr (hs.2.trans_lt hb)) w).symm
          have hF_c := duhamel_F_continuousOn hadm hK₁ hK₂ hK₁_ne hK₂_ne hK₁₂_disj hab.le
            hu_c hw_c (fun s hs z hz ↦ (hf_bdd n s hs z hz).1)
            (fun s _ w _ ↦ setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y)
          exact hF_c.aestronglyMeasurable measurableSet_Icc
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hint_z : IntegrableOn (fun z ↦ dirichletSemigroupRep hadm hU s (f_seq n) z * Ψ s z)
              K₁ volume := by
            have hc_u : ContinuousOn (fun z ↦ dirichletSemigroupRep hadm hU s (f_seq n) z) K₁ :=
              (continuousOn_prod_dirichletSemigroupRep hadm hU (f_seq n)).comp
                (continuous_const.prodMk continuous_id).continuousOn
                fun z hz ↦ ⟨ha.trans_le hs.1, hK₁U hz⟩
            refine (integrableOn_const hK₁.measure_lt_top.ne
              (C := M_p * (M_J * volume.real K₂))).mono'
              ((hc_u.aestronglyMeasurable hK₁.isClosed.measurableSet).mul (hΨ_ae s hs)) ?_
            filter_upwards [ae_restrict_mem hK₁.isClosed.measurableSet] with z hz
            have hb1 := hf_bdd n s hs z hz
            rw [Real.norm_of_nonneg (mul_nonneg hb1.1 (hΨ_nn s hs z hz))]
            exact mul_le_mul hb1.2 (hΨ_le s hs z hz) (hΨ_nn s hs z hz) hMp_nn
          have hnn_int : 0 ≤ ∫ z in K₁, dirichletSemigroupRep hadm hU s (f_seq n) z * Ψ s z :=
            setIntegral_nonneg hK₁.isClosed.measurableSet fun z hz ↦
              mul_nonneg (hf_bdd n s hs z hz).1 (hΨ_nn s hs z hz)
          rw [Real.norm_of_nonneg hnn_int]
          have hmono := setIntegral_mono_on hint_z
            (integrableOn_const hK₁.measure_lt_top.ne (C := M_p * (M_J * volume.real K₂)))
            hK₁.isClosed.measurableSet fun z hz ↦
              mul_le_mul (hf_bdd n s hs z hz).2 (hΨ_le s hs z hz) (hΨ_nn s hs z hz) hMp_nn
          simpa [setIntegral_const, smul_eq_mul,
            mul_comm (volume.real K₁) (M_p * (M_J * volume.real K₂))] using hmono
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact htend_s s hs
      have htend_rhs := duhamel_pointwise_rhs_tendsto hadm hU hD hUD hV₀ hV₀_fin hV₀D hx
        (ha.trans (hab.trans hb)) hr₁ (fun r hr ↦ (Metric.ball_subset_ball hr.2.le).trans hball₁)
        hr_pos hr_lt hr_lim
      exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs hle_seq
    · have h0 : ∫ s in Icc a b, ∫ z in K₁, pDCan hadm U s x z *
          ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V₀ volume = 0 := by
        rw [Set.not_nonempty_iff_eq_empty.mp hK₂_ne]; simp
      exact h0.symm ▸ htr_nn
  · have h0 : ∫ s in Icc a b, ∫ z in K₁, pDCan hadm U s x z *
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hK₁_ne]; simp
    exact h0.symm ▸ htr_nn

end DuhamelExit

end ProbabilityTheory

