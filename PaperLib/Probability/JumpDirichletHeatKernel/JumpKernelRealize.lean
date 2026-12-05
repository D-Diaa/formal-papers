module

public import PaperLib.Probability.JumpDirichletHeatKernel.SemigroupRep
import PaperLib.Probability.JumpDirichletHeatKernel.BallSurvival
import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormIdentity
import PaperLib.Probability.JumpDirichletHeatKernel.JumpUltraBound
import PaperLib.Probability.JumpDirichletHeatKernel.NonlocalGenerator

/-!
# Riesz Realization of the Killed Jump Heat-Kernel Family

Constructs the canonical open-domain killed transition densities `pDCan hadm` and whole-space
transition density `pCan hadm` by Riesz representation (`kernelRep`) of `dirichletSemigroupRep`,
and establishes their core properties:

- symmetry (`pDCan_symm`) and nonnegativity (`pDCan_nonneg`);
- domain monotonicity (`pDCan_mono_domain`);
- integrability and the sub-Markov bound `survivalProb ≤ 1`
  (`pDCan_integrableOn_and_survivalProb_le_one`);
- the Chapman–Kolmogorov identity (`pDCan_chapman`, `pDCan_chapman_integrable`);
- joint continuity on `(0, ∞) × D × D` (`continuousOn_pDCan`) and joint measurability
  (`measurable_pDCan`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section KernelRealization

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Continuous linear evaluation functional $f \mapsto P_t^D f(x)$ on $L^2_0(D)$ for $t > 0$. -/
noncomputable def kernelEvalCLM (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ↥(dirichletL2Submodule d D) →L[ℝ] ℝ :=
  let hspec := exists_dirichletSemigroupRep_abs_le hadm
  let C_inf := Classical.choose hspec
  let hbd := (Classical.choose_spec hspec).2
  LinearMap.mkContinuous
    { toFun := fun f ↦ dirichletSemigroupRep hadm hD t f x
      map_add' := fun f g ↦ dirichletSemigroupRep_add hadm hD ht f g x
      map_smul' := fun c f ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using
          dirichletSemigroupRep_smul hadm hD ht c f x }
    (C_inf * jumpUltraL1L2 β α d t)
    (fun f ↦ by
      rw [Real.norm_eq_abs]
      exact hbd hD ht f x)

/-- Riesz kernel representative $k_D(t, x) \in L^2_0(D)$ satisfying
$\langle k_D(t, x), f \rangle_{L^2_0(D)} = P_t^D f(x)$ for $t > 0$. -/
noncomputable def kernelRep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ↥(dirichletL2Submodule d D) :=
  @dite _ (0 < t) (Classical.propDecidable _)
    (fun ht ↦ (InnerProductSpace.toDual ℝ ↥(dirichletL2Submodule d D)).symm
      (kernelEvalCLM hadm hD ht x))
    (fun _ ↦ 0)

lemma inner_kernelRep_left (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    (f : ↥(dirichletL2Submodule d D)) :
    ⟪kernelRep hadm hD t x, f⟫ = dirichletSemigroupRep hadm hD t f x := by
  dsimp only [kernelRep]
  split_ifs
  rw [InnerProductSpace.toDual_symm_apply]; rfl

lemma inner_kernelRep_right (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f : ↥(dirichletL2Submodule d D))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪f, kernelRep hadm hD t x⟫ = dirichletSemigroupRep hadm hD t f x := by
  rw [real_inner_comm, inner_kernelRep_left hadm hD ht x f]

lemma exists_norm_kernelRep_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_inf > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
      {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)),
        ‖kernelRep hadm hD t x‖ ≤ C_inf * jumpUltraL1L2 β α d t := by
  let hspec := exists_dirichletSemigroupRep_abs_le hadm
  let C_inf := Classical.choose hspec
  have hCinf : 0 < C_inf := (Classical.choose_spec hspec).1
  refine ⟨C_inf, hCinf, fun {D} hD {t} ht x ↦ ?_⟩
  dsimp only [kernelRep]
  split_ifs
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hCinf.le (jumpUltraL1L2_nonneg β α d ht.le)) fun f ↦ ?_
  rw [Real.norm_eq_abs]
  exact (Classical.choose_spec hspec).2 hD ht f x

lemma kernelRep_eq_zero_of_not_mem (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    kernelRep hadm hD t x = 0 := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [inner_kernelRep_left hadm hD ht x f, inner_zero_left,
    dirichletSemigroupRep_eq_zero_of_not_mem hadm hD t f hx]

lemma kernelRep_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    (dirichletSemigroup hadm hD).op t (kernelRep hadm hD s x) =
      kernelRep hadm hD (s + t) x := by
  have hst : 0 < s + t := add_pos_of_pos_of_nonneg hs ht
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [(dirichletSemigroup hadm hD).symm ht,
    inner_kernelRep_left hadm hD hs x,
    inner_kernelRep_left hadm hD hst x f,
    dirichletSemigroupRep_chapman hadm hD hs ht f x]

/-- Canonical open-domain killed transition density $p_D(t, x, y) = \langle k_D(t/2, x),
k_D(t/2, y) \rangle_{L^2_0(D)}$ for open $D$ and $t > 0$, and $0$ otherwise. -/
noncomputable def pDCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @dite _ (IsOpen D ∧ 0 < t) (Classical.propDecidable _)
    (fun h ↦ ⟪kernelRep hadm h.1 (t / 2) x, kernelRep hadm h.1 (t / 2) y⟫)
    (fun _ ↦ 0)

/-- Canonical whole-space transition density `pCan hadm := pDCan hadm Set.univ`. -/
noncomputable def pCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pDCan hadm Set.univ t x y

@[simp]
lemma pCan_def (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    pCan hadm = pDCan hadm Set.univ := rfl

lemma pDCan_eq_inner (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pDCan hadm D t x y =
      ⟪kernelRep hadm hD (t / 2) x, kernelRep hadm hD (t / 2) y⟫ := by
  dsimp only [pDCan]
  split_ifs with h
  · rfl
  · exact (h ⟨hD, ht⟩).elim

lemma pDCan_eq_of_not_isOpen (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : ¬ IsOpen D) :
    pDCan hadm D = 0 := by
  ext t x y
  dsimp only [pDCan, Pi.zero_apply]
  split_ifs with h
  · exact (hD h.1).elim
  · rfl

lemma pDCan_eq_zero_of_nonpos (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) : pDCan hadm D t x y = 0 := by
  dsimp only [pDCan]
  split_ifs with h
  · exact (not_lt.mpr ht h.2).elim
  · rfl

lemma pDCan_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    pDCan hadm D t x y = pDCan hadm D t y x := by
  dsimp only [pDCan]
  split_ifs
  · exact real_inner_comm _ _
  · rfl

lemma pDCan_eq_zero_of_not_mem (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ∉ D ∨ y ∉ D) :
    pDCan hadm D t x y = 0 := by
  rw [pDCan_eq_inner hadm hD ht x y]
  rcases hxy with hx | hy
  · rw [kernelRep_eq_zero_of_not_mem hadm hD (half_pos ht) hx, inner_zero_left]
  · rw [kernelRep_eq_zero_of_not_mem hadm hD (half_pos ht) hy, inner_zero_right]

lemma pDCan_eq_rep_kernelRep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    pDCan hadm D t x y =
      dirichletSemigroupRep hadm hD (t / 2) (kernelRep hadm hD (t / 2) x) y := by
  rw [pDCan_eq_inner hadm hD ht x y,
    inner_kernelRep_right hadm hD (half_pos ht) (kernelRep hadm hD (t / 2) x) y]

lemma pDCan_slice_ae_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun y ↦ pDCan hadm D t x y) =ᵐ[volume]
      ((kernelRep hadm hD t x).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have h1 : (fun y ↦ pDCan hadm D t x y) =ᵐ[volume]
      (((dirichletSemigroup hadm hD).op (t / 2) (kernelRep hadm hD (t / 2) x)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [dirichletSemigroupRep_ae_eq hadm hD (half_pos ht)
      (kernelRep hadm hD (t / 2) x)] with y hy
    rwa [pDCan_eq_rep_kernelRep hadm hD ht x y]
  have h2 := kernelRep_add hadm hD (half_pos ht) (half_pos ht).le x
  rw [add_halves] at h2
  filter_upwards [h1] with y hy
  rw [hy, h2]

lemma pDCan_memLp_two (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y ↦ pDCan hadm D t x y) 2 volume :=
  (Lp.memLp (kernelRep hadm hD t x).1).ae_eq (pDCan_slice_ae_eq hadm hD ht x).symm

lemma integral_pDCan_mul_eq_rep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) (f : ↥(dirichletL2Submodule d D)) :
    ∫ y in D, pDCan hadm D t x y * (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y =
      dirichletSemigroupRep hadm hD t f x := by
  have houtside : ∫ y in D, pDCan hadm D t x y * (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y =
      ∫ y, pDCan hadm D t x y * (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [pDCan_eq_zero_of_not_mem hadm hD ht (Or.inr hy), zero_mul]
  rw [houtside]
  have hae : (fun y ↦ pDCan hadm D t x y * (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[volume]
      fun y ↦ ((kernelRep hadm hD t x).1 : EuclideanSpace ℝ (Fin d) → ℝ) y *
        (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) y := by
    filter_upwards [pDCan_slice_ae_eq hadm hD ht x] with y hy
    rw [hy]
  rw [integral_congr_ae hae, ← dirichletL2_inner_eq]
  exact inner_kernelRep_left hadm hD ht x f

/-- Normalized indicator of $D \cap B(y, r)$ as an element of $L^2_0(D)$. -/
noncomputable def ballAvgSubmodule {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ↥(dirichletL2Submodule d D) :=
  let s := D ∩ Metric.ball y r
  let invV : ℝ := (volume.real s)⁻¹
  let g : EuclideanSpace ℝ (Fin d) → ℝ := s.indicator (fun _ ↦ invV)
  have hs_meas : NullMeasurableSet s volume :=
    (hD.measurableSet.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
  have hs_lt : volume s < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hg_mem : MemLp g 2 volume :=
    memLp_indicator_const 2 hs_meas invV (Or.inr hs_lt.ne)
  ⟨hg_mem.toLp g, by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [MemLp.coeFn_toLp hg_mem] with z hz hz_not
    rw [hz]
    dsimp only [g, s]
    simp [hz_not]⟩

lemma ballAvgSubmodule_ae {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ((ballAvgSubmodule hD y r).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (D ∩ Metric.ball y r).indicator (fun _ ↦ (volume.real (D ∩ Metric.ball y r))⁻¹) :=
  MemLp.coeFn_toLp (memLp_indicator_const 2
    (hD.measurableSet.inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
    (volume.real (D ∩ Metric.ball y r))⁻¹
    (Or.inr ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne))

lemma tendsto_setAverage_ball_of_continuousWithinAt
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D)
    (hf_cont : ContinuousWithinAt f D y)
    (hf_loc : ∀ r > 0, IntegrableOn f (Metric.ball y r) volume) :
    Tendsto (fun r : ℝ ↦ ⨍ z in Metric.ball y r, f z ∂volume)
      (nhdsWithin 0 (Ioi 0)) (nhds (f y)) := by
  have _ := hadm
  have hcont_at : ContinuousAt f y := hf_cont.continuousAt (hD.mem_nhds hy)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  have hB_pos : 0 < volume (Metric.ball y r) := Metric.measure_ball_pos volume y hr_pos
  have hB_lt : volume (Metric.ball y r) < ⊤ := measure_ball_lt_top
  have hreal_pos : 0 < volume.real (Metric.ball y r) :=
    ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
  have hint_f := hf_loc r hr_pos
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ f y) (Metric.ball y r) volume :=
    integrableOn_const hB_lt.ne
  have hdiff_eq : (⨍ z in Metric.ball y r, f z ∂volume) - f y =
      (volume.real (Metric.ball y r))⁻¹ *
        ∫ z in Metric.ball y r, (f z - f y) ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    have hconst : (volume.real (Metric.ball y r))⁻¹ *
        ∫ _ in Metric.ball y r, f y ∂volume = f y := by
      rw [setIntegral_const, smul_eq_mul]
      field_simp [hreal_pos.ne']
    conv_lhs => rw [← hconst]
    rw [← mul_sub, integral_sub hint_f hint_c]
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hreal_pos.le)]
  have hnorm_le : |∫ z in Metric.ball y r, (f z - f y) ∂volume| ≤
      ∫ z in Metric.ball y r, (ε / 2) ∂volume := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (hint_f.sub hint_c).norm
      (integrableOn_const hB_lt.ne :
        IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε / 2) (Metric.ball y r) volume)
      Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδ_bd ((Metric.mem_ball.mp hz).trans hr_dist)).le
  rw [setIntegral_const, smul_eq_mul] at hnorm_le
  calc (volume.real (Metric.ball y r))⁻¹ * |∫ z in Metric.ball y r, (f z - f y) ∂volume|
      ≤ (volume.real (Metric.ball y r))⁻¹ * (volume.real (Metric.ball y r) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hreal_pos.le)
    _ = ε / 2 := by field_simp [hreal_pos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_rep_ballAvg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    Tendsto (fun r : ℝ ↦ dirichletSemigroupRep hadm hD t (ballAvgSubmodule hD y r) x)
      (nhdsWithin 0 (Ioi 0)) (nhds (pDCan hadm D t x y)) := by
  have hcont : ContinuousWithinAt (fun z ↦ pDCan hadm D t x z) D y := by
    have h1 := continuousOn_dirichletSemigroupRep hadm hD (half_pos ht)
      (kernelRep hadm hD (t / 2) x) y hy
    refine h1.congr ?_ (pDCan_eq_rep_kernelRep hadm hD ht x y)
    intro z _
    exact pDCan_eq_rep_kernelRep hadm hD ht x z
  have hloc : ∀ r > 0, IntegrableOn (fun z ↦ pDCan hadm D t x z) (Metric.ball y r) volume :=
    fun r _ ↦ (((pDCan_memLp_two hadm hD ht x).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_closedBall y r)).mono_set Metric.ball_subset_closedBall
  have htend := tendsto_setAverage_ball_of_continuousWithinAt hadm hD hy hcont hloc
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hD y hy
  refine htend.congr' ?_
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), r ∈ Ioo 0 R₀ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hR₀)] with r hr_pos hr_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr_pos] at hr_ball
    exact ⟨hr_pos, hr_ball⟩
  filter_upwards [hev] with r ⟨_, hr_lt⟩
  have hsub : Metric.ball y r ⊆ D := (Metric.ball_subset_ball hr_lt.le).trans hball
  have hinter : D ∩ Metric.ball y r = Metric.ball y r := inter_eq_right.mpr hsub
  rw [← integral_pDCan_mul_eq_rep hadm hD ht x (ballAvgSubmodule hD y r)]
  have hae : (fun z ↦ pDCan hadm D t x z *
      ((ballAvgSubmodule hD y r).1 : EuclideanSpace ℝ (Fin d) → ℝ) z) =ᵐ[volume]
      fun z ↦ (Metric.ball y r).indicator
        (fun w ↦ (volume.real (Metric.ball y r))⁻¹ * pDCan hadm D t x w) z := by
    filter_upwards [ballAvgSubmodule_ae hD y r] with z hz
    rw [hz, hinter]
    by_cases hzB : z ∈ Metric.ball y r <;> simp [hzB, mul_comm]
  rw [setIntegral_congr_ae hD.measurableSet (hae.mono fun z hz _ ↦ hz),
    setIntegral_indicator Metric.isOpen_ball.measurableSet,
    integral_const_mul, inter_eq_right.mpr hsub, setAverage_eq, smul_eq_mul]

lemma pDCan_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pDCan hadm D t x y := by
  by_cases h : IsOpen D ∧ 0 < t
  · obtain ⟨hD, ht⟩ := h
    by_cases hy : y ∈ D
    · refine ge_of_tendsto (tendsto_rep_ballAvg hadm hD ht hy) ?_
      filter_upwards [self_mem_nhdsWithin] with r _
      refine dirichletSemigroupRep_nonneg hadm hD ht ?_ x
      filter_upwards [ballAvgSubmodule_ae hD y r] with z hz
      change (0 : ℝ) ≤ ((ballAvgSubmodule hD y r).1 : EuclideanSpace ℝ (Fin d) → ℝ) z
      rw [hz]
      exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) z
    · rw [pDCan_eq_zero_of_not_mem hadm hD ht (Or.inr hy)]
  · dsimp only [pDCan]
    split_ifs
    rfl

lemma pDCan_mono_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    pDCan hadm D₁ t x y ≤ pDCan hadm D₂ t x y := by
  by_cases hy : y ∈ D₁
  · have h1 := tendsto_rep_ballAvg hadm hD₁ ht (x := x) hy
    have h2 := tendsto_rep_ballAvg hadm hD₂ ht (x := x) (hsub hy)
    obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hD₁ y hy
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), r ∈ Ioo 0 R₀ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hR₀)] with r hr_pos hr_ball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr_pos] at hr_ball
      exact ⟨hr_pos, hr_ball⟩
    filter_upwards [hev] with r ⟨_, hr_lt⟩
    have hball₁ : Metric.ball y r ⊆ D₁ := (Metric.ball_subset_ball hr_lt.le).trans hball
    have hball₂ : Metric.ball y r ⊆ D₂ := hball₁.trans hsub
    have hinter₁ : D₁ ∩ Metric.ball y r = Metric.ball y r := inter_eq_right.mpr hball₁
    have hinter₂ : D₂ ∩ Metric.ball y r = Metric.ball y r := inter_eq_right.mpr hball₂
    refine dirichletSemigroupRep_mono_domain hadm hD₁ hD₂ hsub ht ?_ ?_ x
    · filter_upwards [ballAvgSubmodule_ae hD₂ y r] with z hz
      change (0 : ℝ) ≤ ((ballAvgSubmodule hD₂ y r).1 : EuclideanSpace ℝ (Fin d) → ℝ) z
      rw [hz]
      exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg) z
    · filter_upwards [ballAvgSubmodule_ae hD₁ y r, ballAvgSubmodule_ae hD₂ y r] with z h1z h2z
      rw [h1z, h2z, hinter₁, hinter₂]
  · rw [pDCan_eq_zero_of_not_mem hadm hD₁ ht (Or.inr hy)]
    exact pDCan_nonneg hadm D₂ t x y

lemma pDCan_integrableOn_and_survivalProb_le_one (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ pDCan hadm D t x y) D volume ∧
      survivalProb (pDCan hadm D) D t x volume ≤ 1 := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball 0 ((n : ℝ) + 1)
  let s : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ D ∩ B n
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n ↦
    hD.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hs_lt : ∀ n, volume (s n) < ⊤ := fun n ↦
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  let χ_mem : ∀ n, MemLp ((s n).indicator fun _ ↦ (1 : ℝ)) 2 volume := fun n ↦
    memLp_indicator_const 2 (hs_meas n).nullMeasurableSet (1 : ℝ) (Or.inr (hs_lt n).ne)
  let χ : ∀ n, ↥(dirichletL2Submodule d D) := fun n ↦
    ⟨(χ_mem n).toLp ((s n).indicator fun _ ↦ (1 : ℝ)), by
      rw [mem_dirichletL2Submodule_iff]
      filter_upwards [MemLp.coeFn_toLp (χ_mem n)] with y hy hy_not
      rw [hy]
      dsimp only [s]
      simp [hy_not]⟩
  have hχ_ae : ∀ n, ((χ n).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (s n).indicator (fun _ ↦ (1 : ℝ)) := fun n ↦ MemLp.coeFn_toLp (χ_mem n)
  have hbound_n : ∀ n, ∫ y in s n, pDCan hadm D t x y ≤ 1 := fun n ↦ by
    have heq_fn : (fun y ↦ pDCan hadm D t x y * ((χ n).1 : EuclideanSpace ℝ (Fin d) → ℝ) y)
        =ᵐ[volume] (s n).indicator (fun y ↦ pDCan hadm D t x y) := by
      filter_upwards [hχ_ae n] with y hy
      rw [hy]
      by_cases hys : y ∈ s n <;> simp [hys]
    have hint_eq : ∫ y in s n, pDCan hadm D t x y =
        dirichletSemigroupRep hadm hD t (χ n) x := by
      rw [← integral_pDCan_mul_eq_rep hadm hD ht x (χ n),
        setIntegral_congr_ae hD.measurableSet (heq_fn.mono fun y hy _ ↦ hy),
        setIntegral_indicator (hs_meas n), inter_eq_right.mpr inter_subset_left]
    rw [hint_eq]
    refine dirichletSemigroupRep_le_const hadm hD ht zero_le_one ?_ x
    filter_upwards [hχ_ae n] with y hy
    rw [hy]
    by_cases hys : y ∈ s n <;> simp [hys]
  have hlint_le : ∫⁻ y in D, ENNReal.ofReal (pDCan hadm D t x y) ≤ 1 := by
    have hp_meas : AEMeasurable (fun y ↦ pDCan hadm D t x y) volume :=
      (pDCan_memLp_two hadm hD ht x).aestronglyMeasurable.aemeasurable
    have hsup_eq : (fun y ↦ ENNReal.ofReal (pDCan hadm D t x y)) =ᵐ[volume.restrict D]
        fun y ↦ ⨆ n, (B n).indicator (fun z ↦ ENNReal.ofReal (pDCan hadm D t x z)) y := by
      refine ae_of_all _ fun y ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
      have hyB : y ∈ B n := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
      · exact (Set.indicator_of_mem hyB _).symm.trans_le
          (le_iSup (fun m ↦ (B m).indicator (fun z ↦ ENNReal.ofReal (pDCan hadm D t x z)) y) n)
      · by_cases hm : y ∈ B m
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]; exact bot_le
    have hB_mono : ∀ m n : ℕ, m ≤ n → ∀ y : EuclideanSpace ℝ (Fin d),
        (B m).indicator (fun z ↦ ENNReal.ofReal (pDCan hadm D t x z)) y ≤
          (B n).indicator (fun z ↦ ENNReal.ofReal (pDCan hadm D t x z)) y := by
      intro m n hmn y
      by_cases hm : y ∈ B m
      · have hn : y ∈ B n := by
          rw [Metric.mem_ball, dist_zero_right] at hm ⊢
          have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          linarith
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    rw [lintegral_congr_ae hsup_eq]
    have h_aem : ∀ n, AEMeasurable
        ((B n).indicator (fun z ↦ ENNReal.ofReal (pDCan hadm D t x z)))
        (volume.restrict D) := fun n ↦
      ((ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable hp_meas).indicator
        Metric.isOpen_ball.measurableSet).restrict
    rw [lintegral_iSup' h_aem (ae_of_all _ fun y m n hmn ↦ hB_mono m n hmn y)]
    refine iSup_le fun n ↦ ?_
    rw [setLIntegral_indicator Metric.isOpen_ball.measurableSet, inter_comm]
    have hint_sn : IntegrableOn (fun y ↦ pDCan hadm D t x y) (s n) volume := by
      have hp_loc := (pDCan_memLp_two hadm hD ht x).locallyIntegrable one_le_two
      exact (hp_loc.integrableOn_isCompact
        (isCompact_closedBall 0 ((n : ℝ) + 1))).mono_set
          (inter_subset_right.trans Metric.ball_subset_closedBall)
    have hnn_sn : 0 ≤ᵐ[volume.restrict (s n)] fun y ↦ pDCan hadm D t x y :=
      ae_of_all _ fun y ↦ pDCan_nonneg hadm D t x y
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sn hnn_sn]
    exact ENNReal.ofReal_le_one.mpr (hbound_n n)
  have hint_D : IntegrableOn (fun y ↦ pDCan hadm D t x y) D volume := by
    refine ⟨(pDCan_memLp_two hadm hD ht x).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ y in D, ‖pDCan hadm D t x y‖ₑ =
        ∫⁻ y in D, ENNReal.ofReal (pDCan hadm D t x y) :=
      setLIntegral_congr_fun hD.measurableSet fun y _ ↦
        Real.eNorm_eq_ofReal (pDCan_nonneg hadm D t x y)
    rw [heq]
    exact hlint_le.trans_lt ENNReal.one_lt_top
  refine ⟨hint_D, ?_⟩
  rw [survivalProb_apply]
  have hnn_D : 0 ≤ᵐ[volume.restrict D] fun y ↦ pDCan hadm D t x y :=
    ae_of_all _ fun y ↦ pDCan_nonneg hadm D t x y
  rw [← ENNReal.ofReal_le_one, ofReal_integral_eq_lintegral_ofReal hint_D hnn_D]
  exact hlint_le

lemma pDCan_chapman_integrable (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun z ↦ pDCan hadm D s x z * pDCan hadm D t z y) D volume := by
  have h1 : MemLp (fun z ↦ pDCan hadm D s x z) 2 volume := pDCan_memLp_two hadm hD hs x
  have h2 : MemLp (fun z ↦ pDCan hadm D t z y) 2 volume := by
    simpa only [pDCan_symm hadm D t _ y] using pDCan_memLp_two hadm hD ht y
  exact (h1.integrable_mul h2).integrableOn

private lemma inner_kernelRep_op_op (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v : ↥(dirichletL2Submodule d D)) :
    ⟪(dirichletSemigroup hadm hD).op a u, (dirichletSemigroup hadm hD).op b v⟫ =
      ⟪(dirichletSemigroup hadm hD).op (a + b) u, v⟫ := by
  calc ⟪(dirichletSemigroup hadm hD).op a u, (dirichletSemigroup hadm hD).op b v⟫
      = ⟪(dirichletSemigroup hadm hD).op b ((dirichletSemigroup hadm hD).op a u), v⟫ :=
        ((dirichletSemigroup hadm hD).symm hb ((dirichletSemigroup hadm hD).op a u) v).symm
    _ = ⟪(dirichletSemigroup hadm hD).op (b + a) u, v⟫ := by
        rw [← (dirichletSemigroup hadm hD).op_add_apply hb ha u]
    _ = ⟪(dirichletSemigroup hadm hD).op (a + b) u, v⟫ := by rw [add_comm b a]

private lemma inner_kernelRep_kernelRep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪kernelRep hadm hD s x, kernelRep hadm hD t y⟫ = pDCan hadm D (s + t) x y := by
  let ε : ℝ := min s t / 4
  have hε : 0 < ε := by positivity
  have hsε : 0 ≤ s - ε := by dsimp only [ε]; linarith [min_le_left s t]
  have htε : 0 ≤ t - ε := by dsimp only [ε]; linarith [min_le_right s t]
  have hst2ε : 0 ≤ (s + t) / 2 - ε := by
    dsimp only [ε]; linarith [min_le_left s t, min_le_right s t]
  have h1s : kernelRep hadm hD s x =
      (dirichletSemigroup hadm hD).op (s - ε) (kernelRep hadm hD ε x) := by
    rw [kernelRep_add hadm hD hε hsε x, add_sub_cancel]
  have h2t : kernelRep hadm hD t y =
      (dirichletSemigroup hadm hD).op (t - ε) (kernelRep hadm hD ε y) := by
    rw [kernelRep_add hadm hD hε htε y, add_sub_cancel]
  have hL : ⟪kernelRep hadm hD s x, kernelRep hadm hD t y⟫ =
      ⟪(dirichletSemigroup hadm hD).op (s + t - 2 * ε) (kernelRep hadm hD ε x),
        kernelRep hadm hD ε y⟫ := by
    have hstep1 := congr_arg₂ (inner ℝ) h1s h2t
    have hstep2 := inner_kernelRep_op_op hadm hD hsε htε
      (kernelRep hadm hD ε x) (kernelRep hadm hD ε y)
    have hstep3 : s - ε + (t - ε) = s + t - 2 * ε := by ring
    exact hstep1.trans (hstep2.trans (hstep3 ▸ rfl))
  have h1m : kernelRep hadm hD ((s + t) / 2) x =
      (dirichletSemigroup hadm hD).op ((s + t) / 2 - ε) (kernelRep hadm hD ε x) := by
    rw [kernelRep_add hadm hD hε hst2ε x, add_sub_cancel]
  have h2m : kernelRep hadm hD ((s + t) / 2) y =
      (dirichletSemigroup hadm hD).op ((s + t) / 2 - ε) (kernelRep hadm hD ε y) := by
    rw [kernelRep_add hadm hD hε hst2ε y, add_sub_cancel]
  have hR : pDCan hadm D (s + t) x y =
      ⟪(dirichletSemigroup hadm hD).op (s + t - 2 * ε) (kernelRep hadm hD ε x),
        kernelRep hadm hD ε y⟫ := by
    have hstep0 := pDCan_eq_inner hadm hD (add_pos hs ht) x y
    have hstep1 := congr_arg₂ (inner ℝ) h1m h2m
    have hstep2 := inner_kernelRep_op_op hadm hD hst2ε hst2ε
      (kernelRep hadm hD ε x) (kernelRep hadm hD ε y)
    have hstep3 : (s + t) / 2 - ε + ((s + t) / 2 - ε) = s + t - 2 * ε := by ring
    exact hstep0.trans (hstep1.trans (hstep2.trans (hstep3 ▸ rfl)))
  exact hL.trans hR.symm

lemma pDCan_chapman (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    pDCan hadm D (s + t) x y =
      ∫ z in D, pDCan hadm D s x z * pDCan hadm D t z y := by
  have houtside : ∫ z in D, pDCan hadm D s x z * pDCan hadm D t z y =
      ∫ z, pDCan hadm D s x z * pDCan hadm D t z y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [pDCan_eq_zero_of_not_mem hadm hD hs (Or.inr hz), zero_mul]
  have hae : (fun z ↦ pDCan hadm D s x z * pDCan hadm D t z y) =ᵐ[volume]
      fun z ↦ ((kernelRep hadm hD s x).1 : EuclideanSpace ℝ (Fin d) → ℝ) z *
        ((kernelRep hadm hD t y).1 : EuclideanSpace ℝ (Fin d) → ℝ) z := by
    have h2 : (fun z ↦ pDCan hadm D t z y) =ᵐ[volume]
        ((kernelRep hadm hD t y).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [pDCan_slice_ae_eq hadm hD ht y] with z hz
      rw [pDCan_symm hadm D t z y, hz]
    filter_upwards [pDCan_slice_ae_eq hadm hD hs x, h2] with z hzx hzy
    rw [hzx, hzy]
  have hrhs : ∫ z in D, pDCan hadm D s x z * pDCan hadm D t z y =
      ⟪kernelRep hadm hD s x, kernelRep hadm hD t y⟫ := by
    rw [houtside, integral_congr_ae hae, ← dirichletL2_inner_eq, Submodule.coe_inner]
  rw [hrhs, inner_kernelRep_kernelRep hadm hD hs ht x y]

/-! ### Joint Continuity and Measurability -/

private lemma continuousOn_kernelRep (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      kernelRep hadm hD q.1 q.2) (Ioi 0 ×ˢ D) := by
  obtain ⟨θ_H, hθH, C_osc, _, C_inf, _, hmain⟩ :=
    exists_dirichletSemigroupRep_holder_and_tendsto hadm
  obtain ⟨C_k, _, hCk_bd⟩ := exists_norm_kernelRep_le hadm
  intro ⟨s₀, x₀⟩ ⟨hs₀, hx₀⟩
  change 0 < s₀ at hs₀
  have hs02 : 0 < s₀ / 2 := half_pos hs₀
  -- 1. Cross term: `(s, x) ↦ pDCan D (s + s₀) x x₀` is continuous at `(s₀, x₀)`.
  have hcross_eq : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), q ∈ Ioi (0 : ℝ) ×ˢ D →
      pDCan hadm D (q.1 + s₀) q.2 x₀ =
        dirichletSemigroupRep hadm hD q.1 (kernelRep hadm hD s₀ x₀) q.2 := by
    intro ⟨s, x⟩ ⟨hs, _⟩
    change 0 < s at hs
    rw [← inner_kernelRep_kernelRep hadm hD hs hs₀ x x₀,
      inner_kernelRep_left hadm hD hs x (kernelRep hadm hD s₀ x₀)]
  have hcross_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      pDCan hadm D (q.1 + s₀) q.2 x₀)
      (nhdsWithin (s₀, x₀) (Ioi 0 ×ˢ D))
      (nhds (pDCan hadm D (2 * s₀) x₀ x₀)) := by
    have hcont := continuousOn_prod_dirichletSemigroupRep hadm hD (kernelRep hadm hD s₀ x₀)
      (s₀, x₀) ⟨hs₀, hx₀⟩
    have hval : dirichletSemigroupRep hadm hD s₀ (kernelRep hadm hD s₀ x₀) x₀ =
        pDCan hadm D (2 * s₀) x₀ x₀ := by
      have h := hcross_eq (s₀, x₀) ⟨hs₀, hx₀⟩
      rw [← two_mul] at h
      exact h.symm
    have hlim := hcont.tendsto
    rw [hval] at hlim
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun q hq ↦ (hcross_eq q hq).symm)
  -- 2. Diagonal term: `(s, x) ↦ pDCan D (2 * s) x x` is continuous at `(s₀, x₀)`.
  have hdiag_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      pDCan hadm D (2 * q.1) q.2 q.2)
      (nhdsWithin (s₀, x₀) (Ioi 0 ×ˢ D))
      (nhds (pDCan hadm D (2 * s₀) x₀ x₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp hD x₀ hx₀
    let K_norm : ℝ := C_k * jumpUltraL1L2 β α d (s₀ / 2)
    have hK_nn : 0 ≤ K_norm := mul_nonneg (by positivity) (jumpUltraL1L2_nonneg β α d hs02.le)
    let M_u : ℝ := C_inf * jumpUltraL1L2 β α d (s₀ / 2) * K_norm
    let M_g : ℝ := C_inf * jumpUltraL1L2 β α d (s₀ / 4) * (s₀ / 4)⁻¹ * K_norm
    let M_tot : ℝ := C_osc * (M_u + stableLikeScale β α R₀ * M_g) + 1
    have hMtot_pos : 0 < M_tot := by
      have h1 : 0 ≤ M_u :=
        mul_nonneg (mul_nonneg (by positivity) (jumpUltraL1L2_nonneg β α d hs02.le)) hK_nn
      have h2 : 0 ≤ M_g := mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (jumpUltraL1L2_nonneg β α d (by positivity)))
          (inv_nonneg.mpr (by positivity))) hK_nn
      have h3 := stableLikeScale_nonneg β α R₀
      have hCosc : 0 < C_osc := by linarith
      dsimp only [M_tot]; positivity
    have hratio_lim : Tendsto (fun r : ℝ ↦ (r / R₀) ^ θ_H) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hdiv : Tendsto (fun r : ℝ ↦ r / R₀) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using
          ((tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).div_const R₀).mono_left
            nhdsWithin_le_nhds
      have hrp := (Real.continuous_rpow_const hθH.1.le).tendsto 0
      rw [Real.zero_rpow hθH.1.ne'] at hrp
      exact hrp.comp hdiv
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.mem_nhdsWithin_iff.mp
      (hratio_lim.eventually (gt_mem_nhds (div_pos (div_pos hε three_pos) hMtot_pos)))
    let r : ℝ := min (δ₁ / 2) R₀
    have hr_pos : 0 < r := lt_min (half_pos hδ₁) hR₀
    have hr_le : r ≤ R₀ := min_le_right _ _
    have hpow_lt : (r / R₀) ^ θ_H < (ε / 3) / M_tot := by
      refine hδ₁_lt ⟨Metric.mem_ball.mpr ?_, hr_pos⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have horb_cont : ContinuousAt (fun s : ℝ ↦
        ⟪kernelRep hadm hD (s₀ / 2) x₀,
          (dirichletSemigroup hadm hD).op (2 * s - s₀) (kernelRep hadm hD (s₀ / 2) x₀)⟫) s₀ := by
      have horb := (dirichletSemigroup hadm hD).continuousOn_orbit
        (kernelRep hadm hD (s₀ / 2) x₀) s₀ hs₀.le
      have hlin : Continuous (fun s : ℝ ↦ 2 * s - s₀) :=
        (continuous_const.mul continuous_id).sub continuous_const
      have hmem : ∀ᶠ s in nhds s₀, 2 * s - s₀ ∈ Ici (0 : ℝ) := by
        filter_upwards [lt_mem_nhds (half_lt_self hs₀)] with s hs
        change 0 ≤ 2 * s - s₀; linarith
      have hev : Tendsto (fun s : ℝ ↦ 2 * s - s₀) (nhds s₀) (nhdsWithin s₀ (Ici 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, hmem⟩
        have ht := hlin.tendsto s₀
        rwa [show 2 * s₀ - s₀ = s₀ by ring] at ht
      have hca : ContinuousAt (fun s : ℝ ↦
          (dirichletSemigroup hadm hD).op (2 * s - s₀) (kernelRep hadm hD (s₀ / 2) x₀)) s₀ := by
        rw [ContinuousAt, show 2 * s₀ - s₀ = s₀ by ring]
        exact horb.tendsto.comp hev
      exact continuousAt_const.inner hca
    obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp horb_cont (ε / 3) (by positivity)
    refine ⟨min (s₀ / 4) (min r δ₂), lt_min (by positivity) (lt_min hr_pos hδ₂), ?_⟩
    intro ⟨s, x⟩ ⟨hs_pos, _⟩ hdist
    change 0 < s at hs_pos
    have hds : |s - s₀| < min (s₀ / 4) (min r δ₂) := by
      simpa only [Prod.dist_eq, Real.dist_eq] using (max_lt_iff.mp hdist).1
    have hdx : dist x x₀ < min (s₀ / 4) (min r δ₂) := by
      simpa only [Prod.dist_eq] using (max_lt_iff.mp hdist).2
    have hds0 : |s - s₀| < s₀ / 4 := hds.trans_le (min_le_left _ _)
    have hdx_r : x ∈ Metric.ball x₀ r :=
      Metric.mem_ball.mpr (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hds2 : |s - s₀| < δ₂ := hds.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2s_sub : 0 < 2 * s - s₀ := by linarith [(abs_lt.mp hds0).1]
    have h2s_half : 0 < 2 * s - s₀ / 2 := by linarith [(abs_lt.mp hds0).1]
    have h_p_rep : ∀ z w : EuclideanSpace ℝ (Fin d),
        pDCan hadm D (2 * s) z w =
          dirichletSemigroupRep hadm hD (s₀ / 2) (kernelRep hadm hD (2 * s - s₀ / 2) z) w := by
      intro z w
      have hrep : pDCan hadm D (2 * s) z w =
          ⟪kernelRep hadm hD (2 * s - s₀ / 2) z, kernelRep hadm hD (s₀ / 2) w⟫ := by
        rw [inner_kernelRep_kernelRep hadm hD h2s_half hs02 z w,
          show (2 * s - s₀ / 2) + s₀ / 2 = 2 * s by ring]
      rw [hrep, inner_kernelRep_right hadm hD hs02 (kernelRep hadm hD (2 * s - s₀ / 2) z) w]
    have hnorm_k : ∀ z : EuclideanSpace ℝ (Fin d), ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖ ≤
        K_norm := fun z ↦ by
      have hk_big : kernelRep hadm hD (2 * s - s₀ / 2) z =
          (dirichletSemigroup hadm hD).op (2 * s - s₀) (kernelRep hadm hD (s₀ / 2) z) := by
        rw [kernelRep_add hadm hD hs02 h2s_sub.le z,
          show s₀ / 2 + (2 * s - s₀) = 2 * s - s₀ / 2 by ring]
      rw [hk_big]
      exact ((dirichletSemigroup hadm hD).norm_op_le h2s_sub.le _).trans (hCk_bd hD hs02 z)
    have hosc_bd : ∀ z : EuclideanSpace ℝ (Fin d),
        |pDCan hadm D (2 * s) z x - pDCan hadm D (2 * s) z x₀| < ε / 3 := fun z ↦ by
      rw [h_p_rep z x, h_p_rep z x₀]
      have h1 := (hmain hD hs02 (kernelRep hadm hD (2 * s - s₀ / 2) z)).2.2
        hR₀ hball hr_pos hr_le x hdx_r x₀ (Metric.mem_ball_self hr_pos)
      have hf_le : ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖ ≤ K_norm := hnorm_k z
      have hmu : C_inf * jumpUltraL1L2 β α d (s₀ / 2) *
          ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖ ≤ M_u :=
        mul_le_mul_of_nonneg_left hf_le
          (mul_nonneg (by positivity) (jumpUltraL1L2_nonneg β α d hs02.le))
      have hmg : C_inf * jumpUltraL1L2 β α d (s₀ / 2 / 2) * (s₀ / 2 / 2)⁻¹ *
          ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖ ≤ M_g := by
        rw [show s₀ / 2 / 2 = s₀ / 4 by ring]
        exact mul_le_mul_of_nonneg_left hf_le (mul_nonneg
          (mul_nonneg (by positivity) (jumpUltraL1L2_nonneg β α d (by positivity)))
          (inv_nonneg.mpr (by positivity)))
      have htot_le : C_osc * (r / R₀) ^ θ_H *
          (C_inf * jumpUltraL1L2 β α d (s₀ / 2) * ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖ +
            stableLikeScale β α R₀ *
              (C_inf * jumpUltraL1L2 β α d (s₀ / 2 / 2) * (s₀ / 2 / 2)⁻¹ *
                ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖)) ≤
          (r / R₀) ^ θ_H * M_tot := by
        have hCosc : 0 ≤ C_osc := by linarith
        have hΦ := stableLikeScale_nonneg β α R₀
        have hrp := Real.rpow_nonneg (div_nonneg hr_pos.le hR₀.le) θ_H
        calc C_osc * (r / R₀) ^ θ_H *
              (C_inf * jumpUltraL1L2 β α d (s₀ / 2) * ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖ +
                stableLikeScale β α R₀ *
                  (C_inf * jumpUltraL1L2 β α d (s₀ / 2 / 2) * (s₀ / 2 / 2)⁻¹ *
                    ‖kernelRep hadm hD (2 * s - s₀ / 2) z‖))
            ≤ C_osc * (r / R₀) ^ θ_H * (M_u + stableLikeScale β α R₀ * M_g) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCosc hrp)
              exact add_le_add hmu (mul_le_mul_of_nonneg_left hmg hΦ)
          _ = (r / R₀) ^ θ_H * (C_osc * (M_u + stableLikeScale β α R₀ * M_g)) := by ring
          _ ≤ (r / R₀) ^ θ_H * M_tot :=
              mul_le_mul_of_nonneg_left (by dsimp only [M_tot]; linarith) hrp
      refine (h1.trans htot_le).trans_lt ?_
      calc (r / R₀) ^ θ_H * M_tot < ((ε / 3) / M_tot) * M_tot :=
            mul_lt_mul_of_pos_right hpow_lt hMtot_pos
        _ = ε / 3 := div_mul_cancel₀ _ hMtot_pos.ne'
    have ht1 : |pDCan hadm D (2 * s) x x - pDCan hadm D (2 * s) x x₀| < ε / 3 := hosc_bd x
    have ht2 : |pDCan hadm D (2 * s) x x₀ - pDCan hadm D (2 * s) x₀ x₀| < ε / 3 := by
      rw [pDCan_symm hadm D (2 * s) x x₀, pDCan_symm hadm D (2 * s) x₀ x₀]
      exact hosc_bd x₀
    have ht3 : |pDCan hadm D (2 * s) x₀ x₀ - pDCan hadm D (2 * s₀) x₀ x₀| < ε / 3 := by
      have h_inner_eq : ∀ s' : ℝ, |s' - s₀| < s₀ / 4 →
          pDCan hadm D (2 * s') x₀ x₀ =
            ⟪kernelRep hadm hD (s₀ / 2) x₀,
              (dirichletSemigroup hadm hD).op (2 * s' - s₀)
                (kernelRep hadm hD (s₀ / 2) x₀)⟫ := fun s' hs' ↦ by
        have hs'_half : 0 < 2 * s' - s₀ / 2 := by linarith [(abs_lt.mp hs').1]
        have h2s'_sub : 0 ≤ 2 * s' - s₀ := by linarith [(abs_lt.mp hs').1]
        have hk : kernelRep hadm hD (2 * s' - s₀ / 2) x₀ =
            (dirichletSemigroup hadm hD).op (2 * s' - s₀)
              (kernelRep hadm hD (s₀ / 2) x₀) := by
          rw [kernelRep_add hadm hD hs02 h2s'_sub x₀,
            show s₀ / 2 + (2 * s' - s₀) = 2 * s' - s₀ / 2 by ring]
        conv_lhs =>
          rw [← show (s₀ / 2) + (2 * s' - s₀ / 2) = 2 * s' by ring,
            ← inner_kernelRep_kernelRep hadm hD hs02 hs'_half x₀ x₀, hk]
      rw [h_inner_eq s hds0, h_inner_eq s₀ (by simpa using (by positivity : 0 < s₀ / 4))]
      have hd := hδ₂_bd (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at hd
    rw [Real.dist_eq]
    have htri1 := abs_add_le (pDCan hadm D (2 * s) x x - pDCan hadm D (2 * s) x x₀)
      ((pDCan hadm D (2 * s) x x₀ - pDCan hadm D (2 * s) x₀ x₀) +
        (pDCan hadm D (2 * s) x₀ x₀ - pDCan hadm D (2 * s₀) x₀ x₀))
    have htri2 := abs_add_le (pDCan hadm D (2 * s) x x₀ - pDCan hadm D (2 * s) x₀ x₀)
      (pDCan hadm D (2 * s) x₀ x₀ - pDCan hadm D (2 * s₀) x₀ x₀)
    have heq_sub : pDCan hadm D (2 * s) x x - pDCan hadm D (2 * s₀) x₀ x₀ =
        (pDCan hadm D (2 * s) x x - pDCan hadm D (2 * s) x x₀) +
          ((pDCan hadm D (2 * s) x x₀ - pDCan hadm D (2 * s) x₀ x₀) +
            (pDCan hadm D (2 * s) x₀ x₀ - pDCan hadm D (2 * s₀) x₀ x₀)) := by ring
    rw [heq_sub]
    linarith
  -- 3. Deduce `‖k(s, x) - k(s₀, x₀)‖^2 → 0`.
  have hnorm_sq_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖kernelRep hadm hD q.1 q.2 - kernelRep hadm hD s₀ x₀‖ ^ 2)
      (nhdsWithin (s₀, x₀) (Ioi 0 ×ˢ D)) (nhds 0) := by
    have hcomb := (hdiag_lim.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hcross_lim)).add
      (tendsto_const_nhds (x := pDCan hadm D (2 * s₀) x₀ x₀))
    have hzero : pDCan hadm D (2 * s₀) x₀ x₀ - 2 * pDCan hadm D (2 * s₀) x₀ x₀ +
        pDCan hadm D (2 * s₀) x₀ x₀ = 0 := by ring
    rw [hzero] at hcomb
    refine hcomb.congr' (eventually_nhdsWithin_of_forall fun ⟨s, x⟩ ⟨hs, _⟩ ↦ ?_)
    change 0 < s at hs
    have hnorm := norm_sub_sq_real (kernelRep hadm hD s x) (kernelRep hadm hD s₀ x₀)
    have h1 : ‖kernelRep hadm hD s x‖ ^ 2 = pDCan hadm D (2 * s) x x := by
      rw [← real_inner_self_eq_norm_sq, inner_kernelRep_kernelRep hadm hD hs hs x x, two_mul]
    have h2 : ‖kernelRep hadm hD s₀ x₀‖ ^ 2 = pDCan hadm D (2 * s₀) x₀ x₀ := by
      rw [← real_inner_self_eq_norm_sq, inner_kernelRep_kernelRep hadm hD hs₀ hs₀ x₀ x₀, two_mul]
    have h3' : ⟪kernelRep hadm hD s x, kernelRep hadm hD s₀ x₀⟫ =
        pDCan hadm D (s + s₀) x x₀ :=
      inner_kernelRep_kernelRep hadm hD hs hs₀ x x₀
    rw [← h1, ← h2, ← h3', ← hnorm]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
  rw [Real.sqrt_zero] at hsqrt
  have hnorm_lim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖kernelRep hadm hD q.1 q.2 - kernelRep hadm hD s₀ x₀‖)
      (nhdsWithin (s₀, x₀) (Ioi 0 ×ˢ D)) (nhds 0) :=
    hsqrt.congr fun q ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

lemma continuousOn_pDCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pDCan hadm D q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (D ×ˢ D)) := by
  have hmap1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      kernelRep hadm hD (q.1 / 2) q.2.1) (Ioi 0 ×ˢ (D ×ˢ D)) := by
    refine (continuousOn_kernelRep hadm hD).comp
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (q.1 / 2, q.2.1))
      (Continuous.continuousOn (by fun_prop)) ?_
    rintro ⟨t, x, _⟩ ⟨ht, hx, _⟩; exact ⟨half_pos ht, hx⟩
  have hmap2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      kernelRep hadm hD (q.1 / 2) q.2.2) (Ioi 0 ×ˢ (D ×ˢ D)) := by
    refine (continuousOn_kernelRep hadm hD).comp
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (q.1 / 2, q.2.2))
      (Continuous.continuousOn (by fun_prop)) ?_
    rintro ⟨t, _, y⟩ ⟨ht, _, hy⟩; exact ⟨half_pos ht, hy⟩
  refine (hmap1.inner hmap2).congr fun q hq ↦ ?_
  exact pDCan_eq_inner hadm hD hq.1 q.2.1 q.2.2

private lemma measurable_of_continuousOn_open_ite_zero
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set X} (hS : IsOpen S) {f : X → ℝ} (hf : ContinuousOn f S)
    (hzero : ∀ q, q ∉ S → f q = 0) : Measurable f := by
  rw [BorelSpace.measurable_eq (α := ℝ)]
  refine measurable_generateFrom fun U hU ↦ ?_
  have hpre_open : IsOpen (S ∩ f ⁻¹' U) := by
    have hf_sub : Continuous (S.domRestrict f) := hf.domRestrict
    have hsub_open : IsOpen (S.domRestrict f ⁻¹' U) := hU.preimage hf_sub
    have hmap := hS.isOpenMap_subtype_val _ hsub_open
    have heq : Subtype.val '' (S.domRestrict f ⁻¹' U) = S ∩ f ⁻¹' U := by
      ext x; simp [Set.domRestrict_apply, and_comm]
    rwa [heq] at hmap
  by_cases h0 : (0 : ℝ) ∈ U
  · have hEq : f ⁻¹' U = (S ∩ f ⁻¹' U) ∪ Sᶜ := by
      ext q
      by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq, hzero q hq, h0]
    rw [hEq]
    exact hpre_open.measurableSet.union hS.measurableSet.compl
  · have hEq : f ⁻¹' U = S ∩ f ⁻¹' U := by
      ext q
      by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq, hzero q hq, h0]
    rw [hEq]
    exact hpre_open.measurableSet

lemma measurable_pDCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pDCan hadm D q.1 q.2.1 q.2.2) := by
  by_cases hD : IsOpen D
  · refine measurable_of_continuousOn_open_ite_zero
      (isOpen_Ioi.prod (hD.prod hD)) (continuousOn_pDCan hadm hD) fun ⟨t, x, y⟩ hnot ↦ ?_
    by_cases ht : 0 < t
    · have hxy : x ∉ D ∨ y ∉ D := by
        by_contra hboth
        push Not at hboth
        exact hnot ⟨ht, hboth⟩
      exact pDCan_eq_zero_of_not_mem hadm hD ht hxy
    · exact pDCan_eq_zero_of_nonpos hadm D (not_lt.mp ht) x y
  · rw [pDCan_eq_of_not_isOpen hadm hD]
    exact measurable_const

end KernelRealization

end ProbabilityTheory
