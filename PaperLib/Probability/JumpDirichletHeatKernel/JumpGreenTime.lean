module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpSmallOff
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelConserv
import PaperLib.Probability.JumpDirichletHeatKernel.BoundaryGreenIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Whole-Space Green Function Time-Integrability, Continuity, and Ball Bounds

Establishes analytic properties of `pCan hadm` and `greenFunction (pCan hadm)` under the
transience hypothesis `(if β = 0 then α else 2) < (d : ℝ)`:

1. `pCan` wrappers (`pCan_nonneg`, `pCan_symm`, `pCan_chapman`, `pCan_integrable`).
2. Off-diagonal time integrability (`integrableOn_pCan_Ioi`) and joint off-diagonal continuity
   (`continuousOn_greenFunction_pCan_offDiag`), plus the discounted resolvent kernel
   `greenResolventKernel`.
3. Uniform small-ball Green integrability (`integral_ball_greenFunction_pCan_le`) and continuity
   of Green potentials of compactly supported continuous functions
   (`continuous_greenPotential_of_compactSupport`).
4. Small-time ball survival lower bound for `pCan` (`exists_pCan_ball_integral_sub_le`),
   Feller-style concentration (`tendsto_integral_pCan_mul_of_continuousAt`), and diagonal
   vanishing `greenFunction_pCan_diag_eq_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section PCanWrappers

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma pCan_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ pCan hadm t x y :=
  pDCan_nonneg hadm Set.univ t x y

lemma pCan_eq_zero_of_nonpos (hadm : IsAdmissibleJumpKernel β α ψ κ) {t : ℝ} (ht : t ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) : pCan hadm t x y = 0 :=
  pDCan_eq_zero_of_nonpos hadm Set.univ ht x y

lemma pCan_integrable (hadm : IsAdmissibleJumpKernel β α ψ κ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun y ↦ pCan hadm t x y) volume := by
  simpa only [pCan_def, IntegrableOn, Measure.restrict_univ] using
    (pDCan_integrableOn_and_survivalProb_le_one hadm isOpen_univ ht x).1

lemma integral_pCan_eq_one (hadm : IsAdmissibleJumpKernel β α ψ κ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ y, pCan hadm t x y = 1 := by
  simpa only [survivalProb_apply, setIntegral_univ] using survivalProb_pCan_eq_one hadm ht x

lemma pCan_chapman_integrable (hadm : IsAdmissibleJumpKernel β α ψ κ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ pCan hadm s x z * pCan hadm t z y) volume := by
  simpa only [pCan_def, IntegrableOn, Measure.restrict_univ] using
    pDCan_chapman_integrable hadm isOpen_univ hs ht x y

lemma pCan_chapman (hadm : IsAdmissibleJumpKernel β α ψ κ) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ z, pCan hadm s x z * pCan hadm t z y = pCan hadm (s + t) x y := by
  simpa only [pCan_def, setIntegral_univ] using (pDCan_chapman hadm isOpen_univ hs ht x y).symm

lemma measurable_pCan (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm q.1 q.2.1 q.2.2) :=
  measurable_pDCan hadm Set.univ

lemma continuousOn_pCan (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pCan hadm q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
  continuousOn_pDCan hadm isOpen_univ

end PCanWrappers

/-! ### 1. Off-Diagonal Integrability, Continuity, and Resolvent Kernel -/

section GreenOffDiag

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma transient_exp_one_lt_div (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) :
    1 < (d : ℝ) / (if β = 0 then α else 2) := by
  have hpos : 0 < (if β = 0 then α else (2 : ℝ)) := by
    split_ifs
    · exact hadm.alpha_pos
    · norm_num
  exact (one_lt_div hpos).mpr htrans

private lemma transient_alpha_lt_dim (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) : α < (d : ℝ) := by
  by_cases hβ : β = 0
  · simpa [hβ] using htrans
  · have h2 : (2 : ℝ) < (d : ℝ) := by simpa [hβ] using htrans
    exact hadm.alpha_lt_two.trans h2

/-- Off-diagonal uniform time-integrable majorant on `(0, ∞)` for `dist x y ≥ r > 0`. -/
lemma exists_pCan_offDiag_Ioi_majorant (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioi 0) volume ∧ (∀ t > 0, 0 ≤ M t) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x y : EuclideanSpace ℝ (Fin d)}, r ≤ dist x y →
        pCan hadm t x y ≤ M t := by
  obtain ⟨C_s, hCs_nn, hsmall⟩ := pCan_offDiag_smallTime_le hadm hr
  obtain ⟨C_u, hCu_pos, hultra⟩ := pCan_le_jumpUltraL1LInfty hadm
  let b : ℝ := if β = 0 then α else 2
  have hdb : 1 < (d : ℝ) / b := transient_exp_one_lt_div hadm htrans
  let M : ℝ → ℝ := fun t ↦ if t ≤ 1 then C_s * t else C_u * t ^ (-(d : ℝ) / b)
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (C := C_s) measure_Ioc_lt_top.ne).mono'
        ((measurable_const.mul measurable_id).ite measurableSet_Iic
          (measurable_const.mul (measurable_id.pow_const _))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hMt : M t = C_s * t := by simp only [M, ht.2, ↓reduceIte]
      rw [hMt, Real.norm_of_nonneg (mul_nonneg hCs_nn ht.1.le)]
      exact (mul_le_mul_of_nonneg_left ht.2 hCs_nn).trans_eq (mul_one _)
    · have hexp : -(d : ℝ) / b < -1 := by rw [neg_div]; linarith
      have hint_rpow : IntegrableOn (fun t : ℝ ↦ C_u * t ^ (-(d : ℝ) / b)) (Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C_u
      refine hint_rpow.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have hnt : ¬ t ≤ 1 := not_le.mpr ht
      simp only [M, hnt, ↓reduceIte]
  · intro t ht
    dsimp only [M]
    split_ifs
    · exact mul_nonneg hCs_nn ht.le
    · exact mul_nonneg hCu_pos.le (Real.rpow_nonneg ht.le _)
  · intro t ht x y hdist
    dsimp only [M]
    split_ifs with ht1
    · exact hsmall ⟨ht, ht1⟩ x y hdist
    · have ht_ge : 1 ≤ t := (not_le.mp ht1).le
      have hu := hultra ht x y
      rwa [jumpUltraL1LInfty_eq_of_one_le β hadm.alpha_pos hadm.alpha_lt_two d ht_ge] at hu

lemma measurable_pCan_time (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun t ↦ pCan hadm t x y) :=
  (measurable_pCan hadm).comp
    (measurable_id.prodMk ((measurable_const (a := x)).prodMk (measurable_const (a := y))))

lemma integrableOn_pCan_Ioi (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) : IntegrableOn (fun t ↦ pCan hadm t x y) (Ioi 0) volume := by
  have hr : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨M, hM_int, _, hM_le⟩ := exists_pCan_offDiag_Ioi_majorant hadm htrans hr
  have hm : AEStronglyMeasurable (fun t ↦ pCan hadm t x y) (volume.restrict (Ioi 0)) :=
    (measurable_pCan_time hadm x y).aestronglyMeasurable.restrict
  refine hM_int.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (pCan_nonneg hadm t x y)]
  exact hM_le ht le_rfl

lemma greenFunction_pCan_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ greenFunction (pCan hadm) x y :=
  integral_nonneg fun t ↦ pCan_nonneg hadm t x y

lemma greenFunction_pCan_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    greenFunction (pCan hadm) x y = greenFunction (pCan hadm) y x := by
  simp only [greenFunction_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ pCan_symm hadm t x y

theorem continuousOn_greenFunction_pCan_offDiag (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        greenFunction (pCan hadm) q.1 q.2)
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | q.1 ≠ q.2} := by
  intro ⟨x₀, y₀⟩ hxy₀
  have hne : x₀ ≠ y₀ := hxy₀
  let r : ℝ := dist x₀ y₀ / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hne)
  obtain ⟨M, hM_int, _, hM_le⟩ := exists_pCan_offDiag_Ioi_majorant hadm htrans hr
  let U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.ball x₀ (r / 2) ×ˢ Metric.ball y₀ (r / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU_mem : (x₀, y₀) ∈ U := ⟨Metric.mem_ball_self (half_pos hr),
    Metric.mem_ball_self (half_pos hr)⟩
  have hdist_U : ∀ q ∈ U, r ≤ dist q.1 q.2 := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    have htri := dist_triangle4 x₀ x y y₀
    rw [dist_comm x₀ x] at htri
    rw [Metric.mem_ball] at hx hy
    dsimp only [r] at hx hy ⊢
    linarith
  have hcont_t : ∀ t > 0, ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pCan hadm t q.1 q.2) (x₀, y₀) := fun t ht ↦ by
    have hmem : (t, (x₀, y₀)) ∈ Ioi (0 : ℝ) ×ˢ (Set.univ ×ˢ Set.univ) :=
      mem_prod.mpr ⟨mem_Ioi.mpr ht, mem_prod.mpr ⟨mem_univ _, mem_univ _⟩⟩
    have hc := (continuousOn_pCan hadm).continuousAt
      ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds hmem)
    exact hc.comp (continuous_const.prodMk continuous_id).continuousAt
  refine ContinuousWithinAt.mono ?_ (subset_univ _)
  rw [ContinuousWithinAt, nhdsWithin_univ]
  refine tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall fun q ↦ ?_) ?_ hM_int ?_
  · exact (measurable_pCan_time hadm q.1 q.2).aestronglyMeasurable.restrict
  · refine Eventually.mono (hU_open.mem_nhds hU_mem) fun q hq ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (pCan_nonneg hadm t q.1 q.2)]
    exact hM_le ht (hdist_U q hq)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hcont_t t ht).tendsto

/-- Discounted $\lambda$-resolvent kernel $G_\lambda(x, y) = \int_0^\infty e^{-\lambda t}
p_{\mathrm{can}}(t, x, y)\,dt$ for $\lambda > 0$. -/
noncomputable def greenResolventKernel (hadm : IsAdmissibleJumpKernel β α ψ κ) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * pCan hadm t x y

lemma greenResolventKernel_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ greenResolventKernel hadm lam x y :=
  integral_nonneg fun t ↦ mul_nonneg (Real.exp_nonneg _) (pCan_nonneg hadm t x y)

lemma integrableOn_exp_pCan_Ioi (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * pCan hadm t x y) (Ioi 0) volume := by
  refine (integrableOn_pCan_Ioi hadm htrans hxy).mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ Real.exp (-(lam * t)) * pCan hadm t x y) :=
      ((measurable_const.mul measurable_id).neg.exp).mul (measurable_pCan_time hadm x y)
    exact hm.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pCan_nonneg hadm t x y))]
    have hexp : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.out])
    exact (mul_le_mul_of_nonneg_right hexp (pCan_nonneg hadm t x y)).trans_eq (one_mul _)

lemma greenResolventKernel_le_greenFunction (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    greenResolventKernel hadm lam x y ≤ greenFunction (pCan hadm) x y := by
  refine setIntegral_mono_on (integrableOn_exp_pCan_Ioi hadm htrans hlam hxy)
    (integrableOn_pCan_Ioi hadm htrans hxy) measurableSet_Ioi fun t ht ↦ ?_
  have hexp : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.out])
  exact (mul_le_mul_of_nonneg_right hexp (pCan_nonneg hadm t x y)).trans_eq (one_mul _)

lemma greenResolventKernel_symm (hadm : IsAdmissibleJumpKernel β α ψ κ) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    greenResolventKernel hadm lam x y = greenResolventKernel hadm lam y x := by
  simp only [greenResolventKernel]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [pCan_symm hadm t x y]

lemma greenResolventKernel_antitone (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁)
    (h12 : lam₁ ≤ lam₂) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    greenResolventKernel hadm lam₂ x y ≤ greenResolventKernel hadm lam₁ x y := by
  have h2 : 0 ≤ lam₂ := h1.trans h12
  refine setIntegral_mono_on (integrableOn_exp_pCan_Ioi hadm htrans h2 hxy)
    (integrableOn_exp_pCan_Ioi hadm htrans h1 hxy) measurableSet_Ioi fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (pCan_nonneg hadm t x y)
  exact Real.exp_le_exp.mpr (by nlinarith [ht.out])

lemma tendsto_greenResolventKernel_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) :
    Tendsto (fun lam : ℝ ↦ greenResolventKernel hadm lam x y)
      (nhdsWithin 0 (Ioi 0)) (nhds (greenFunction (pCan hadm) x y)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ pCan hadm t x y)
    (Eventually.of_forall fun lam ↦ ?_) ?_ (integrableOn_pCan_Ioi hadm htrans hxy) ?_
  · exact (((measurable_const.mul measurable_id).neg.exp).mul
      (measurable_pCan_time hadm x y)).aestronglyMeasurable.restrict
  · refine eventually_nhdsWithin_of_forall fun lam hlam ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pCan_nonneg hadm t x y))]
    have hexp : Real.exp (-(lam * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hlam.out, ht.out])
    exact (mul_le_mul_of_nonneg_right hexp (pCan_nonneg hadm t x y)).trans_eq (one_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hcont : Continuous (fun lam : ℝ ↦ Real.exp (-(lam * t)) * pCan hadm t x y) :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul continuous_const
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end GreenOffDiag

/-! ### 2. Uniform Small-Ball Integrability and Green Potential Continuity -/

section GreenPotential

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma volume_ball_eq_rpow_mul (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := EuclideanSpace.volume_ball (Fin d) x r
  have h0 := EuclideanSpace.volume_ball (Fin d) (0 : EuclideanSpace ℝ (Fin d)) 1
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at h1 h0
  rw [Measure.real_def, h1, ← h0, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr,
    ENNReal.toReal_ofReal (pow_nonneg hr d), Measure.real_def]

lemma volume_singleton_eq_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x : EuclideanSpace ℝ (Fin d)) : volume ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hd : 1 ≤ d := hadm.one_le_dim
  have hd_pos : 0 < d := hd
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  let c₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc₀_nn : 0 ≤ c₀ := ENNReal.toReal_nonneg
  let r : ℝ := min 1 ((ε : ℝ) / (2 * (c₀ + 1)))
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hε (by positivity))
  have hsub : ({x} : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball x r :=
    singleton_subset_iff.mpr (Metric.mem_ball_self hr_pos)
  have hle_ball : volume ({x} : Set (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (volume.real (Metric.ball x r)) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    exact measure_mono hsub
  refine hle_ball.trans (ENNReal.ofReal_le_of_le_toReal ?_)
  rw [volume_ball_eq_rpow_mul hd x hr_pos.le]
  have hr_pow : r ^ d ≤ r := pow_le_of_le_one hr_pos.le (min_le_left _ _) hd_pos.ne'
  have hr_le : r ≤ (ε : ℝ) / (2 * (c₀ + 1)) := min_le_right _ _
  calc r ^ d * c₀ ≤ r * (c₀ + 1) := mul_le_mul hr_pow (by linarith) hc₀_nn hr_pos.le
    _ ≤ ((ε : ℝ) / (2 * (c₀ + 1))) * (c₀ + 1) :=
        mul_le_mul_of_nonneg_right hr_le (by positivity)
    _ = (ε : ℝ) / 2 := by field_simp
    _ ≤ ε := half_le_self (NNReal.coe_nonneg ε)

lemma measurable_greenFunction_pCan (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      greenFunction (pCan hadm) q.1 q.2) := by
  have hm : Measurable
      (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
        pCan hadm p.2 p.1.1 p.1.2) :=
    (measurable_pCan hadm).comp
      (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_greenFunction_pCan_right (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ greenFunction (pCan hadm) x z) := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ pCan hadm p.2 x p.1) :=
    (measurable_pCan hadm).comp
      (measurable_snd.prodMk ((measurable_const (a := x)).prodMk measurable_fst))
  simpa only [greenFunction_apply] using hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma green_lintegral_ball_swap (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {r : ℝ}
    (x y₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (greenFunction (pCan hadm) x z) =
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) := by
  have hp_joint : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ pCan hadm q.1 x q.2) :=
    (measurable_pCan hadm).comp
      (measurable_fst.prodMk ((measurable_const (a := x)).prodMk measurable_snd))
  have hae : (fun z ↦ ENNReal.ofReal (greenFunction (pCan hadm) x z)) =ᵐ[
      volume.restrict (Metric.ball y₀ r)]
      fun z ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (pCan hadm t x z) := by
    have hne_ae : ∀ᵐ z ∂(volume.restrict (Metric.ball y₀ r)), z ≠ x := by
      simp only [ae_iff, ne_eq, not_not]
      refine le_antisymm ?_ bot_le
      calc volume.restrict (Metric.ball y₀ r) {z | z = x}
          ≤ volume ({x} : Set (EuclideanSpace ℝ (Fin d))) := by
            rw [Measure.restrict_apply₀ (by simp)]
            exact measure_mono (inter_subset_left.trans (by intro z hz; simpa using hz))
        _ = 0 := volume_singleton_eq_zero hadm x
    filter_upwards [hne_ae] with z hzx
    rw [greenFunction_apply, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_pCan_Ioi hadm htrans hzx.symm)
      (ae_of_all _ fun t ↦ pCan_nonneg hadm t x z)]
  rw [lintegral_congr_ae hae]
  exact (lintegral_lintegral_swap (f := fun t z ↦ ENNReal.ofReal (pCan hadm t x z))
    (ENNReal.measurable_ofReal.comp hp_joint).aemeasurable).symm

private lemma green_lintegral_slice_le_one (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {r t : ℝ} (ht : 0 < t) (x y₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤ 1 := by
  have hsub : ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
      ∫⁻ z, ENNReal.ofReal (pCan hadm t x z) := setLIntegral_le_lintegral _ _
  have h1 : ∫⁻ z, ENNReal.ofReal (pCan hadm t x z) =
      ENNReal.ofReal (∫ z, pCan hadm t x z) :=
    (ofReal_integral_eq_lintegral_ofReal (pCan_integrable hadm ht x)
      (ae_of_all _ fun z ↦ pCan_nonneg hadm t x z)).symm
  rw [h1, integral_pCan_eq_one hadm ht x, ENNReal.ofReal_one] at hsub
  exact hsub

private lemma green_lintegral_slice_le_ultra (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_u : ℝ} (hCu_pos : 0 < C_u)
    (hultra : ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      pCan hadm t x y ≤ C_u * jumpUltraL1LInfty β α d t)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x y₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
      ENNReal.ofReal (C_u * (r ^ d *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        jumpUltraL1LInfty β α d t) := by
  let c₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  calc ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z)
      ≤ ∫⁻ _z in Metric.ball y₀ r, ENNReal.ofReal (C_u * jumpUltraL1LInfty β α d t) :=
        setLIntegral_mono_ae (by measurability)
          (ae_of_all _ fun z _ ↦ ENNReal.ofReal_le_ofReal (hultra ht x z))
    _ = ENNReal.ofReal (C_u * jumpUltraL1LInfty β α d t) * volume (Metric.ball y₀ r) := by
        rw [setLIntegral_const]
    _ = ENNReal.ofReal (C_u * (r ^ d * c₀) * jumpUltraL1LInfty β α d t) := by
        have hv : volume (Metric.ball y₀ r) = ENNReal.ofReal (r ^ d * c₀) := by
          rw [← volume_ball_eq_rpow_mul hadm.one_le_dim y₀ hr.le, Measure.real_def,
            ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        rw [hv, ← ENNReal.ofReal_mul (mul_nonneg hCu_pos.le
          (jumpUltraL1LInfty_nonneg _ _ _ ht.le))]
        congr 1; ring

private lemma green_lintegral_ball_le_one (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {C_u : ℝ} (hCu_pos : 0 < C_u)
    (hultra : ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      pCan hadm t x y ≤ C_u * jumpUltraL1LInfty β α d t) :
    ∃ C₁ ≥ 0, ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ (x y₀ : EuclideanSpace ℝ (Fin d)),
      ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
        ENNReal.ofReal (C₁ * r ^ α) := by
  let b : ℝ := if β = 0 then α else 2
  let c₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc₀_nn : 0 ≤ c₀ := ENNReal.toReal_nonneg
  have hα_pos : 0 < α := hadm.alpha_pos
  have hb_pos : 0 < b := by dsimp only [b]; split_ifs <;> [exact hα_pos; norm_num]
  have hα_lt_d : α < (d : ℝ) := transient_alpha_lt_dim hadm htrans
  have hdb : 1 < (d : ℝ) / b := transient_exp_one_lt_div hadm htrans
  have hdα : 1 < (d : ℝ) / α := (one_lt_div hα_pos).mpr hα_lt_d
  have hdb_pos : 0 < (d : ℝ) - b := sub_pos.mpr htrans
  have hdα_pos : 0 < (d : ℝ) - α := sub_pos.mpr hα_lt_d
  let C₁ : ℝ := 1 + C_u * c₀ * (α / ((d : ℝ) - α)) + C_u * c₀ * (b / ((d : ℝ) - b))
  refine ⟨C₁, by positivity, fun {r} hr hr1 x y₀ ↦ ?_⟩
  let T : ℝ := r ^ α
  have hT : 0 < T := Real.rpow_pos_of_pos hr α
  have hT1 : T ≤ 1 := Real.rpow_le_one hr.le hr1 hα_pos.le
  have hunion1 : Ioi (0 : ℝ) = Ioc 0 T ∪ (Ioc T 1 ∪ Ioi 1) := by
    rw [Ioc_union_Ioi_eq_Ioi hT1, Ioc_union_Ioi_eq_Ioi hT.le]
  have hI1 : ∫⁻ t in Ioc (0 : ℝ) T,
      ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤ ENNReal.ofReal T := by
    calc ∫⁻ t in Ioc (0 : ℝ) T,
          ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z)
        ≤ ∫⁻ _t in Ioc (0 : ℝ) T, 1 :=
          setLIntegral_mono' measurableSet_Ioc fun t ht ↦
            green_lintegral_slice_le_one hadm ht.1 x y₀
      _ = ENNReal.ofReal T := by simp [Real.volume_Ioc, sub_zero]
  have hexpα : -(d : ℝ) / α < -1 := by rw [neg_div]; linarith [hdα]
  have hI2 : ∫⁻ t in Ioc T 1,
      ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
        ENNReal.ofReal (C_u * c₀ * (α / ((d : ℝ) - α)) * r ^ α) := by
    have hdom : ∀ t ∈ Ioc T 1,
        ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
          ENNReal.ofReal (C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / α)) := fun t ht ↦ by
      have ht0 : 0 < t := hT.trans ht.1
      have h1 := green_lintegral_slice_le_ultra hadm hCu_pos hultra hr ht0 x y₀
      rwa [jumpUltraL1LInfty_eq_of_le_one β hadm.alpha_pos hadm.alpha_lt_two d ht0 ht.2] at h1
    have hint_sub : IntegrableOn (fun t : ℝ ↦ C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / α))
        (Ioc T 1) volume :=
      ((integrableOn_Ioi_rpow_of_lt hexpα hT).mono_set Ioc_subset_Ioi_self).const_mul _
    have hcalc : ∫ t in Ioc T 1, C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / α) ≤
        C_u * c₀ * (α / ((d : ℝ) - α)) * r ^ α := by
      rw [integral_const_mul]
      have hle_Ioi :
          ∫ t in Ioc T 1, t ^ (-(d : ℝ) / α) ≤ ∫ t in Ioi T, t ^ (-(d : ℝ) / α) := by
        refine setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt hexpα hT) ?_
          (Eventually.of_forall Ioc_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hT.trans ht).le _
      have hIoi_eq : ∫ t in Ioi T, t ^ (-(d : ℝ) / α) =
          (α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) := by
        have hpow : ∫ t in Ioi T, t ^ (-(d : ℝ) / α) =
            T ^ (1 - (d : ℝ) / α) / ((d : ℝ) / α - 1) := by
          rw [show (fun t : ℝ ↦ t ^ (-(d : ℝ) / α)) = fun t ↦ t ^ (-((d : ℝ) / α)) from
              funext fun t ↦ by rw [neg_div],
            integral_Ioi_rpow_of_lt (by linarith [hdα]) hT]
          have h1 : -((d : ℝ) / α) + 1 = -((d : ℝ) / α - 1) := by ring
          have h2 : 1 - (d : ℝ) / α = -((d : ℝ) / α - 1) := by ring
          rw [h1, h2, neg_div, div_neg, neg_neg]
        rw [hpow]
        dsimp only [T]
        rw [← Real.rpow_mul hr.le, show α * (1 - (d : ℝ) / α) = α - (d : ℝ) by field_simp]
        have h1 : (d : ℝ) - α ≠ 0 := hdα_pos.ne'
        have h2 : (d : ℝ) / α - 1 ≠ 0 := (sub_pos.mpr hdα).ne'
        field_simp
      have hr_pow_eq : r ^ d * r ^ (α - (d : ℝ)) = r ^ α := by
        rw [← Real.rpow_natCast r d, ← Real.rpow_add hr]; congr 1; ring
      calc C_u * (r ^ d * c₀) * ∫ t in Ioc T 1, t ^ (-(d : ℝ) / α)
          ≤ C_u * (r ^ d * c₀) * ((α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (hle_Ioi.trans_eq hIoi_eq) (by positivity)
        _ = C_u * c₀ * (α / ((d : ℝ) - α)) * (r ^ d * r ^ (α - (d : ℝ))) := by ring
        _ = C_u * c₀ * (α / ((d : ℝ) - α)) * r ^ α := by rw [hr_pow_eq]
    calc ∫⁻ t in Ioc T 1, ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z)
        ≤ ∫⁻ t in Ioc T 1, ENNReal.ofReal (C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / α)) :=
          setLIntegral_mono' measurableSet_Ioc hdom
      _ = ENNReal.ofReal (∫ t in Ioc T 1, C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / α)) := by
          refine (ofReal_integral_eq_lintegral_ofReal hint_sub ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (hT.trans ht.1).le _)
      _ ≤ ENNReal.ofReal (C_u * c₀ * (α / ((d : ℝ) - α)) * r ^ α) :=
          ENNReal.ofReal_le_ofReal hcalc
  have hexpb : -(d : ℝ) / b < -1 := by rw [neg_div]; linarith [hdb]
  have hI3 : ∫⁻ t in Ioi (1 : ℝ),
      ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
        ENNReal.ofReal (C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ α) := by
    have hdom : ∀ t ∈ Ioi (1 : ℝ),
        ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
          ENNReal.ofReal (C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b)) := fun t ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans ht
      have h1 := green_lintegral_slice_le_ultra hadm hCu_pos hultra hr ht0 x y₀
      rwa [jumpUltraL1LInfty_eq_of_one_le β hadm.alpha_pos hadm.alpha_lt_two d ht.out.le] at h1
    have hint_sub : IntegrableOn (fun t : ℝ ↦ C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b))
        (Ioi 1) volume := (integrableOn_Ioi_rpow_of_lt hexpb zero_lt_one).const_mul _
    have hcalc : ∫ t in Ioi (1 : ℝ), C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b) ≤
        C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ α := by
      rw [integral_const_mul]
      have hIoi_eq : ∫ t in Ioi (1 : ℝ), t ^ (-(d : ℝ) / b) = b / ((d : ℝ) - b) := by
        rw [show (fun t : ℝ ↦ t ^ (-(d : ℝ) / b)) = fun t ↦ t ^ (-((d : ℝ) / b)) from
            funext fun t ↦ by rw [neg_div],
          integral_Ioi_rpow_of_lt (by linarith [hdb]) zero_lt_one, Real.one_rpow]
        have h1 : -((d : ℝ) / b) + 1 = -(((d : ℝ) - b) / b) := by field_simp; ring
        rw [h1, neg_div]
        have h2 : (d : ℝ) - b ≠ 0 := hdb_pos.ne'
        field_simp
      have hrd_le : r ^ d ≤ r ^ α := by
        rw [← Real.rpow_natCast r d]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hα_lt_d.le
      have hpos_coef : 0 ≤ C_u * c₀ * (b / ((d : ℝ) - b)) := by positivity
      calc C_u * (r ^ d * c₀) * ∫ t in Ioi (1 : ℝ), t ^ (-(d : ℝ) / b)
          = C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ d := by rw [hIoi_eq]; ring
        _ ≤ C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ α :=
            mul_le_mul_of_nonneg_left hrd_le hpos_coef
    calc ∫⁻ t in Ioi (1 : ℝ), ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z)
        ≤ ∫⁻ t in Ioi (1 : ℝ),
            ENNReal.ofReal (C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b)) :=
          setLIntegral_mono' measurableSet_Ioi hdom
      _ = ENNReal.ofReal (∫ t in Ioi (1 : ℝ), C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b)) := by
          refine (ofReal_integral_eq_lintegral_ofReal hint_sub ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
      _ ≤ ENNReal.ofReal (C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ α) :=
          ENNReal.ofReal_le_ofReal hcalc
  rw [hunion1, lintegral_union (measurableSet_Ioc.union measurableSet_Ioi)
    (Ioc_disjoint_Ioi_same.mono_right (union_subset Ioc_subset_Ioi_self (Ioi_subset_Ioi hT1))),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine (add_le_add hI1 (add_le_add hI2 hI3)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add hT.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp only [T, C₁]; ring

private lemma green_lintegral_ball_one_lt (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {C_u : ℝ} (hCu_pos : 0 < C_u)
    (hultra : ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      pCan hadm t x y ≤ C_u * jumpUltraL1LInfty β α d t) :
    ∃ C₂ ≥ 0, ∀ {r : ℝ}, 1 < r → ∀ (x y₀ : EuclideanSpace ℝ (Fin d)),
      ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
        ENNReal.ofReal (C₂ * r ^ (if β = 0 then α else (2 : ℝ))) := by
  let b : ℝ := if β = 0 then α else 2
  let c₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hc₀_nn : 0 ≤ c₀ := ENNReal.toReal_nonneg
  have hb_pos : 0 < b := by dsimp only [b]; split_ifs <;> [exact hadm.alpha_pos; norm_num]
  have hdb : 1 < (d : ℝ) / b := transient_exp_one_lt_div hadm htrans
  have hdb_pos : 0 < (d : ℝ) - b := sub_pos.mpr htrans
  let C₂ : ℝ := 1 + C_u * c₀ * (b / ((d : ℝ) - b))
  refine ⟨C₂, by positivity, fun {r} hr1 x y₀ ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans hr1
  let T : ℝ := r ^ b
  have hT_gt1 : 1 ≤ T := Real.one_le_rpow hr1.le hb_pos.le
  have hT : 0 < T := zero_lt_one.trans_le hT_gt1
  have hunion2 : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
  have hI1 : ∫⁻ t in Ioc (0 : ℝ) T,
      ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤ ENNReal.ofReal T := by
    calc ∫⁻ t in Ioc (0 : ℝ) T,
          ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z)
        ≤ ∫⁻ _t in Ioc (0 : ℝ) T, 1 :=
          setLIntegral_mono' measurableSet_Ioc fun t ht ↦
            green_lintegral_slice_le_one hadm ht.1 x y₀
      _ = ENNReal.ofReal T := by simp [Real.volume_Ioc, sub_zero]
  have hexpb : -(d : ℝ) / b < -1 := by rw [neg_div]; linarith [hdb]
  have hI2 : ∫⁻ t in Ioi T,
      ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
        ENNReal.ofReal (C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ b) := by
    have hdom : ∀ t ∈ Ioi T,
        ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z) ≤
          ENNReal.ofReal (C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b)) := fun t ht ↦ by
      have ht0 : 0 < t := hT.trans ht
      have ht1 : 1 ≤ t := hT_gt1.trans ht.out.le
      have h1 := green_lintegral_slice_le_ultra hadm hCu_pos hultra hr ht0 x y₀
      rwa [jumpUltraL1LInfty_eq_of_one_le β hadm.alpha_pos hadm.alpha_lt_two d ht1] at h1
    have hint_sub : IntegrableOn (fun t : ℝ ↦ C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b))
        (Ioi T) volume := (integrableOn_Ioi_rpow_of_lt hexpb hT).const_mul _
    have hcalc : ∫ t in Ioi T, C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b) =
        C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ b := by
      rw [integral_const_mul]
      have hIoi_eq : ∫ t in Ioi T, t ^ (-(d : ℝ) / b) =
          (b / ((d : ℝ) - b)) * r ^ (b - (d : ℝ)) := by
        have hpow : ∫ t in Ioi T, t ^ (-(d : ℝ) / b) =
            T ^ (1 - (d : ℝ) / b) / ((d : ℝ) / b - 1) := by
          rw [show (fun t : ℝ ↦ t ^ (-(d : ℝ) / b)) = fun t ↦ t ^ (-((d : ℝ) / b)) from
              funext fun t ↦ by rw [neg_div],
            integral_Ioi_rpow_of_lt (by linarith [hdb]) hT]
          have h1 : -((d : ℝ) / b) + 1 = -((d : ℝ) / b - 1) := by ring
          have h2 : 1 - (d : ℝ) / b = -((d : ℝ) / b - 1) := by ring
          rw [h1, h2, neg_div, div_neg, neg_neg]
        rw [hpow]; dsimp only [T]
        rw [← Real.rpow_mul hr.le, show b * (1 - (d : ℝ) / b) = b - (d : ℝ) by field_simp]
        have h1 : (d : ℝ) - b ≠ 0 := hdb_pos.ne'
        have h2 : (d : ℝ) / b - 1 ≠ 0 := (sub_pos.mpr hdb).ne'
        field_simp
      have hr_pow_eq : r ^ d * r ^ (b - (d : ℝ)) = r ^ b := by
        rw [← Real.rpow_natCast r d, ← Real.rpow_add hr]; congr 1; ring
      rw [hIoi_eq]
      calc C_u * (r ^ d * c₀) * ((b / ((d : ℝ) - b)) * r ^ (b - (d : ℝ)))
          = C_u * c₀ * (b / ((d : ℝ) - b)) * (r ^ d * r ^ (b - (d : ℝ))) := by ring
        _ = C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ b := by rw [hr_pow_eq]
    calc ∫⁻ t in Ioi T, ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (pCan hadm t x z)
        ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b)) :=
          setLIntegral_mono' measurableSet_Ioi hdom
      _ = ENNReal.ofReal (∫ t in Ioi T, C_u * (r ^ d * c₀) * t ^ (-(d : ℝ) / b)) := by
          refine (ofReal_integral_eq_lintegral_ofReal hint_sub ?_).symm
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (hT.trans ht).le _)
      _ = ENNReal.ofReal (C_u * c₀ * (b / ((d : ℝ) - b)) * r ^ b) := by rw [hcalc]
  rw [hunion2, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine (add_le_add hI1 hI2).trans ?_
  rw [← ENNReal.ofReal_add hT.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp only [T, C₂]; ring

private lemma green_ball_integral_of_lintegral (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {r M : ℝ} (hM : 0 ≤ M) (x y₀ : EuclideanSpace ℝ (Fin d))
    (hbound : ∫⁻ z in Metric.ball y₀ r, ENNReal.ofReal (greenFunction (pCan hadm) x z) ≤
      ENNReal.ofReal M) :
    IntegrableOn (fun z ↦ greenFunction (pCan hadm) x z) (Metric.ball y₀ r) volume ∧
      ∫ z in Metric.ball y₀ r, greenFunction (pCan hadm) x z ≤ M := by
  have hG_meas := measurable_greenFunction_pCan_right hadm x
  have hfin : ∫⁻ z in Metric.ball y₀ r, ‖greenFunction (pCan hadm) x z‖ₑ < ⊤ := by
    have heq : ∀ z, ‖greenFunction (pCan hadm) x z‖ₑ =
        ENNReal.ofReal (greenFunction (pCan hadm) x z) :=
      fun z ↦ Real.eNorm_eq_ofReal (greenFunction_pCan_nonneg hadm x z)
    simp_rw [heq]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  have hint_ball : IntegrableOn (fun z ↦ greenFunction (pCan hadm) x z)
      (Metric.ball y₀ r) volume :=
    ⟨hG_meas.aestronglyMeasurable.restrict, hfin⟩
  refine ⟨hint_ball, ?_⟩
  have hofReal : ENNReal.ofReal (∫ z in Metric.ball y₀ r, greenFunction (pCan hadm) x z) ≤
      ENNReal.ofReal M := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ball
      (ae_of_all _ fun z ↦ greenFunction_pCan_nonneg hadm x z)]
    exact hbound
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp hofReal

/-- Uniform ball integrability of `greenFunction (pCan hadm)` under transience:
for `0 < r ≤ 1`, `∫ z in B(y₀, r), G(x, z) ≤ C_B * r ^ α`, and for `1 < r`,
`∫ z in B(y₀, r), G(x, z) ≤ C_B * r ^ b` where `b = if β = 0 then α else 2`. -/
theorem exists_integral_ball_greenFunction_pCan_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) :
    ∃ C_B ≥ 0, ∀ {r : ℝ}, 0 < r → ∀ (x y₀ : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun z ↦ greenFunction (pCan hadm) x z) (Metric.ball y₀ r) volume ∧
      ∫ z in Metric.ball y₀ r, greenFunction (pCan hadm) x z ≤
        C_B * (if r ≤ 1 then r ^ α else r ^ (if β = 0 then α else (2 : ℝ))) := by
  let b : ℝ := if β = 0 then α else 2
  have hb_pos : 0 < b := by dsimp only [b]; split_ifs <;> [exact hadm.alpha_pos; norm_num]
  obtain ⟨C_u, hCu_pos, hultra⟩ := pCan_le_jumpUltraL1LInfty hadm
  obtain ⟨C₁, _, hball1⟩ := green_lintegral_ball_le_one hadm htrans hCu_pos hultra
  obtain ⟨C₂, hC₂, hball2⟩ := green_lintegral_ball_one_lt hadm htrans hCu_pos hultra
  let C_B : ℝ := max C₁ C₂
  have hCB_nn : 0 ≤ C_B := le_trans hC₂ (le_max_right C₁ C₂)
  refine ⟨C_B, hCB_nn, fun {r} hr x y₀ ↦ ?_⟩
  have hM_nn : 0 ≤ C_B * (if r ≤ 1 then r ^ α else r ^ b) := by
    by_cases hr1 : r ≤ 1
    · simp only [hr1, ↓reduceIte]
      exact mul_nonneg hCB_nn (Real.rpow_pos_of_pos hr α).le
    · simp only [hr1, ↓reduceIte]
      exact mul_nonneg hCB_nn (Real.rpow_pos_of_pos hr b).le
  refine green_ball_integral_of_lintegral hadm hM_nn x y₀ ?_
  rw [green_lintegral_ball_swap hadm htrans x y₀]
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ↓reduceIte]
    refine (hball1 hr hr1 x y₀).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_pos_of_pos hr α).le
  · simp only [hr1, ↓reduceIte]
    refine (hball2 (not_le.mp hr1) x y₀).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_pos_of_pos hr b).le

lemma integrableOn_greenFunction_pCan_compact (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun z ↦ greenFunction (pCan hadm) x z) C volume := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball 0
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : C ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 1) :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  obtain ⟨_, _, hint⟩ := exists_integral_ball_greenFunction_pCan_le hadm htrans
  exact (hint hR_pos x 0).1.mono_set hsub

lemma greenFunction_pCan_ball_uniform_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {R : ℝ} (hR : 0 < R) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        greenFunction (pCan hadm) x z ≤ M := by
  obtain ⟨C_B, hCB_nn, hint⟩ := exists_integral_ball_greenFunction_pCan_le hadm htrans
  refine ⟨C_B * (if R ≤ 1 then R ^ α else R ^ (if β = 0 then α else (2 : ℝ))),
    mul_nonneg hCB_nn (by split_ifs <;> positivity), fun x ↦ (hint hR x 0).2⟩

/-- Continuity and global boundedness of the Green potential `x ↦ ∫ z, G(x, z) * φ z` for any
compactly supported continuous function `φ`. -/
theorem continuous_and_bounded_greenPotential (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_supp : HasCompactSupport φ)
    (hφ_cont : Continuous φ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ z, greenFunction (pCan hadm) x z * φ z) ∧
      ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
        |∫ z, greenFunction (pCan hadm) x z * φ z| ≤ M := by
  obtain ⟨Mφ, hMφ_bd⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hMφ_nn : 0 ≤ Mφ := (abs_nonneg (φ 0)).trans (hMφ_bd 0)
  obtain ⟨R, hR⟩ := hφ_supp.isBounded.subset_ball 0
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_sub : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  obtain ⟨C_B, hCB_nn, hball_bd⟩ := exists_integral_ball_greenFunction_pCan_le hadm htrans
  obtain ⟨M_B, hMB_nn, hMB⟩ := greenFunction_pCan_ball_uniform_bound hadm htrans hR₀_pos
  have hint_Gφ : ∀ x, Integrable (fun z ↦ greenFunction (pCan hadm) x z * φ z) volume := by
    intro x
    have hm : Measurable (fun z ↦ greenFunction (pCan hadm) x z * φ z) :=
      (measurable_greenFunction_pCan_right hadm x).mul hφ_cont.measurable
    rw [← integrableOn_univ]
    have h1 : IntegrableOn (fun z ↦ greenFunction (pCan hadm) x z * φ z)
        (Metric.ball 0 R₀) volume := by
      refine ((hball_bd hR₀_pos x 0).1.const_mul Mφ).mono' hm.aestronglyMeasurable.restrict ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenFunction_pCan_nonneg hadm x z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMφ_bd z) (greenFunction_pCan_nonneg hadm x z)
    have h2 : IntegrableOn (fun z ↦ greenFunction (pCan hadm) x z * φ z)
        (Metric.ball 0 R₀)ᶜ volume := by
      refine (integrable_zero (EuclideanSpace ℝ (Fin d)) ℝ _).integrableOn.congr_fun
        (fun z hz ↦ ?_) Metric.isOpen_ball.measurableSet.compl
      have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hsupp_sub hm)
      simp [hz0]
    rw [← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)]
    exact h1.union h2
  have hbdd : ∀ x, |∫ z, greenFunction (pCan hadm) x z * φ z| ≤ M_B * Mφ := fun x ↦ by
    have heq_ball : ∫ z, greenFunction (pCan hadm) x z * φ z =
        ∫ z in Metric.ball 0 R₀, greenFunction (pCan hadm) x z * φ z := by
      rw [← setIntegral_univ,
        ← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀),
        setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
          ((hint_Gφ x).integrableOn) ((hint_Gφ x).integrableOn)]
      have hzero : ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ,
          greenFunction (pCan hadm) x z * φ z = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
        have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hsupp_sub hm)
        simp [hz0]
      rw [hzero, add_zero]
    rw [heq_ball]
    calc |∫ z in Metric.ball 0 R₀, greenFunction (pCan hadm) x z * φ z|
        ≤ ∫ z in Metric.ball 0 R₀, ‖greenFunction (pCan hadm) x z * φ z‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ z in Metric.ball 0 R₀, greenFunction (pCan hadm) x z * Mφ := by
          refine setIntegral_mono_on (hint_Gφ x).integrableOn.norm
            ((hball_bd hR₀_pos x 0).1.mul_const Mφ)
            Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenFunction_pCan_nonneg hadm x z)]
          exact mul_le_mul_of_nonneg_left (hMφ_bd z) (greenFunction_pCan_nonneg hadm x z)
      _ = (∫ z in Metric.ball 0 R₀, greenFunction (pCan hadm) x z) * Mφ :=
          integral_mul_const _ _
      _ ≤ M_B * Mφ := mul_le_mul_of_nonneg_right (hMB x) hMφ_nn
  refine ⟨?_, M_B * Mφ, mul_nonneg hMB_nn hMφ_nn, hbdd⟩
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let M₁ : ℝ := Mφ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨r, hr_pos, hr_le1, hr_bd⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 2 * Mφ * (C_B * r ^ α) < ε / 2 := by
    have h1 : Tendsto (fun t : ℝ ↦ 2 * Mφ * (C_B * t ^ α))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ 2 * Mφ * (C_B * t ^ α)) 0 :=
        (continuous_const.mul (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr hadm.alpha_pos.le))).continuousAt
      simpa [Real.zero_rpow hadm.alpha_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev := (Metric.tendsto_nhds.mp h1) (ε / 2) (half_pos hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδ_bd⟩ := hev
    let r : ℝ := min 1 (δ / 2)
    have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hδ)
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hval := hδ_bd hr_dist hr_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hval
    exact ⟨r, hr_pos, min_le_left _ _, hval⟩
  let K_pair : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall x₀ (r / 4) ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀ \ Metric.ball x₀ (3 * r / 4))
  have hK_comp : IsCompact K_pair :=
    (isCompact_closedBall x₀ (r / 4)).prod
      ((isCompact_closedBall 0 R₀).diff Metric.isOpen_ball)
  have hK_sub :
      K_pair ⊆ {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | q.1 ≠ q.2} := by
    rintro ⟨x, z⟩ ⟨hx, -, hz⟩ hxz
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball] at hz
    dsimp only at hxz
    subst hxz
    linarith
  have hG_unif : UniformContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        greenFunction (pCan hadm) q.1 q.2) K_pair :=
    hK_comp.uniformContinuousOn_of_continuous
      ((continuousOn_greenFunction_pCan_offDiag hadm htrans).mono hK_sub)
  let V_vol : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)
  have hV_pos : 0 < V_vol := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 hR₀_pos).ne' measure_ball_lt_top.ne
  let η : ℝ := ε / (2 * (M₁ * (V_vol + 1)))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀_unif⟩ := Metric.uniformContinuousOn_iff.mp hG_unif η hη_pos
  refine ⟨min (r / 4) δ₀, lt_min (by positivity) hδ₀, fun x hx ↦ ?_⟩
  have hxr : dist x x₀ ≤ r / 4 := (hx.trans_le (min_le_left _ _)).le
  have hxδ : dist x x₀ < δ₀ := hx.trans_le (min_le_right _ _)
  let B_out : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ \ Metric.ball x₀ (3 * r / 4)
  let B_in : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀ ∩ Metric.ball x₀ (3 * r / 4)
  have hBin_m : MeasurableSet B_in :=
    Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hBout_m : MeasurableSet B_out :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint B_in B_out := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hdiff_split : (∫ z, greenFunction (pCan hadm) x z * φ z) -
      ∫ z, greenFunction (pCan hadm) x₀ z * φ z =
      (∫ z in B_in, (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z) +
        ∫ z in B_out,
          (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z := by
    have hsub_int : Integrable (fun z ↦
        (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z) volume := by
      have heq :
          (fun z ↦ (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z) =
          fun z ↦ greenFunction (pCan hadm) x z * φ z -
            greenFunction (pCan hadm) x₀ z * φ z := by ext z; ring
      rw [heq]
      exact (hint_Gφ x).sub (hint_Gφ x₀)
    have heq_in : ∀ z, (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z =
        greenFunction (pCan hadm) x z * φ z - greenFunction (pCan hadm) x₀ z * φ z :=
      fun z ↦ by ring
    rw [← integral_sub (hint_Gφ x) (hint_Gφ x₀)]
    simp_rw [← heq_in]
    rw [← setIntegral_univ,
      ← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀),
      setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
        hsub_int.integrableOn hsub_int.integrableOn]
    have hzero : ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ,
        (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
      have hz0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hsupp_sub hm)
      simp [hz0]
    rw [hzero, add_zero, ← inter_union_sdiff (Metric.ball 0 R₀) (Metric.ball x₀ (3 * r / 4)),
      setIntegral_union hdisj hBout_m hsub_int.integrableOn hsub_int.integrableOn]
  have hIin_le : |∫ z in B_in,
      (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z| ≤
      2 * Mφ * (C_B * r ^ α) := by
    have hdom_in : IntegrableOn (fun z ↦
        (greenFunction (pCan hadm) x z + greenFunction (pCan hadm) x₀ z) * Mφ) B_in volume :=
      (((hball_bd (by positivity) x x₀).1.add
        (hball_bd (by positivity) x₀ x₀).1).mono_set inter_subset_right).mul_const Mφ
    have hfun_int : IntegrableOn (fun z ↦
        (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z)
        B_in volume := by
      have heq :
          (fun z ↦ (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z) =
          fun z ↦ greenFunction (pCan hadm) x z * φ z -
            greenFunction (pCan hadm) x₀ z * φ z := by ext z; ring
      rw [heq]
      exact ((hint_Gφ x).sub (hint_Gφ x₀)).integrableOn
    calc |∫ z in B_in,
          (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z|
        ≤ ∫ z in B_in,
            ‖(greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ z in B_in,
            (greenFunction (pCan hadm) x z + greenFunction (pCan hadm) x₀ z) * Mφ := by
          refine setIntegral_mono_on hfun_int.norm hdom_in hBin_m fun z _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hG1 : 0 ≤ greenFunction (pCan hadm) x z := greenFunction_pCan_nonneg hadm x z
          have hG2 : 0 ≤ greenFunction (pCan hadm) x₀ z := greenFunction_pCan_nonneg hadm x₀ z
          have habs : |greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z| ≤
              greenFunction (pCan hadm) x z + greenFunction (pCan hadm) x₀ z := by
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul habs (hMφ_bd z) (abs_nonneg _) (add_nonneg hG1 hG2)
      _ = Mφ * ((∫ z in B_in, greenFunction (pCan hadm) x z) +
            ∫ z in B_in, greenFunction (pCan hadm) x₀ z) := by
          rw [integral_mul_const, integral_add
            ((hball_bd (by positivity) x x₀).1.mono_set inter_subset_right)
            ((hball_bd (by positivity) x₀ x₀).1.mono_set inter_subset_right), mul_comm]
      _ ≤ Mφ * ((∫ z in Metric.ball x₀ r, greenFunction (pCan hadm) x z) +
            ∫ z in Metric.ball x₀ r, greenFunction (pCan hadm) x₀ z) := by
          have hsub_r : B_in ⊆ Metric.ball x₀ r :=
            inter_subset_right.trans (Metric.ball_subset_ball (by linarith))
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hMφ_nn
          · exact setIntegral_mono_set (hball_bd hr_pos x x₀).1
              (ae_of_all _ fun z ↦ greenFunction_pCan_nonneg hadm x z)
              (Eventually.of_forall hsub_r)
          · exact setIntegral_mono_set (hball_bd hr_pos x₀ x₀).1
              (ae_of_all _ fun z ↦ greenFunction_pCan_nonneg hadm x₀ z)
              (Eventually.of_forall hsub_r)
      _ ≤ Mφ * (C_B * r ^ α + C_B * r ^ α) := by
          have hbx := (hball_bd hr_pos x x₀).2
          have hbx0 := (hball_bd hr_pos x₀ x₀).2
          simp only [hr_le1, ↓reduceIte] at hbx hbx0
          exact mul_le_mul_of_nonneg_left (add_le_add hbx hbx0) hMφ_nn
      _ = 2 * Mφ * (C_B * r ^ α) := by ring
  have hIout_le : |∫ z in B_out,
      (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z| < ε / 2 := by
    have hfun_int : IntegrableOn (fun z ↦
        (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z)
        B_out volume := by
      have heq :
          (fun z ↦ (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z) =
          fun z ↦ greenFunction (pCan hadm) x z * φ z -
            greenFunction (pCan hadm) x₀ z * φ z := by ext z; ring
      rw [heq]
      exact ((hint_Gφ x).sub (hint_Gφ x₀)).integrableOn
    have hB_lt : volume B_out < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    have hbd_out : ∀ z ∈ B_out,
        ‖(greenFunction (pCan hadm) x z -
            greenFunction (pCan hadm) x₀ z) * φ z‖ ≤ η * M₁ := by
      intro z hz
      have hq1 : (x, z) ∈ K_pair := ⟨Metric.mem_closedBall.mpr hxr,
        Metric.ball_subset_closedBall hz.1, hz.2⟩
      have hq2 : (x₀, z) ∈ K_pair := ⟨Metric.mem_closedBall_self (by positivity),
        Metric.ball_subset_closedBall hz.1, hz.2⟩
      have hdist_q : dist (x, z) (x₀, z) < δ₀ := by
        simpa [Prod.dist_eq, dist_self] using hxδ
      have hG_diff : |greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z| < η := by
        simpa only [Real.dist_eq] using hδ₀_unif (x, z) hq1 (x₀, z) hq2 hdist_q
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hG_diff.le ((hMφ_bd z).trans (by linarith)) (abs_nonneg _) hη_pos.le
    calc |∫ z in B_out,
          (greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z|
        ≤ ∫ z in B_out,
            ‖(greenFunction (pCan hadm) x z - greenFunction (pCan hadm) x₀ z) * φ z‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ _z in B_out, η * M₁ :=
          setIntegral_mono_on hfun_int.norm (integrableOn_const hB_lt.ne) hBout_m hbd_out
      _ = volume.real B_out * (η * M₁) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ V_vol * (η * M₁) :=
          mul_le_mul_of_nonneg_right (measureReal_mono sdiff_subset measure_ball_lt_top.ne)
            (mul_nonneg hη_pos.le hM₁_pos.le)
      _ < (V_vol + 1) * (η * M₁) :=
          mul_lt_mul_of_pos_right (by linarith) (mul_pos hη_pos hM₁_pos)
      _ = ε / 2 := by dsimp only [η]; field_simp
  rw [Real.dist_eq, hdiff_split]
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt (hIin_le.trans hr_bd.le) hIout_le).trans_eq (add_halves ε))

end GreenPotential


end ProbabilityTheory
