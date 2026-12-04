module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpResolvent

/-!
# Open-Domain Pointwise Resolvent, Continuity, and $L^2$ Identification

Defines the open-domain pointwise semigroup `openSemigroup` and resolvent `openResolvent`,
proves continuity on open domains, identifies `openResolvent` with the $L^2$ resolvent of the
Dirichlet generator, and establishes the exit-probability lower bound via
$1 - \lambda R_\lambda^D 1$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section OpenResolventAndVariational

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise killed semigroup $P_t^D f(x) = \int p_D(t, x, z) f(z)\,dz$ on open $D$. -/
noncomputable def openSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, pDCan hadm D t x z * f z

/-- Pointwise killed $\lambda$-resolvent
$R_\lambda^D f(x) = \int_0^\infty e^{-\lambda t} P_t^D f(x)\,dt$. -/
noncomputable def openResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * openSemigroup hadm D t f x

lemma openSemigroup_univ (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    openSemigroup hadm Set.univ = pointwiseSemigroup hadm := by
  ext t f x; rfl

lemma openResolvent_univ (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    openResolvent hadm Set.univ = pointwiseResolvent hadm := by
  ext lam f x
  simp only [openResolvent, openSemigroup_univ]
  rfl

lemma openResolvent_eq_zero_of_not_mem (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    openResolvent hadm D lam f x = 0 := by
  dsimp only [openResolvent, openSemigroup]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hz_pt : ∀ z, pDCan hadm D t x z * f z = 0 := fun z ↦ by
    rw [pDCan_eq_zero_of_not_mem hadm hD ht.out (Or.inl hx), zero_mul]
  have hz : ∫ z, pDCan hadm D t x z * f z = 0 := by
    simp_rw [hz_pt]
    exact integral_zero _ _
  rw [hz, mul_zero]

lemma measurable_openSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ openSemigroup hadm D q.1 f q.2) := by
  have hm : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      pDCan hadm D p.1.1 p.1.2 p.2 * f p.2) :=
    ((measurable_pDCan hadm D).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hf.comp measurable_snd)
  simpa only [openSemigroup] using hm.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_openResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable (openResolvent hadm D lam f) := by
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.exp (-(lam * q.2)) * openSemigroup hadm D q.2 f q.1) :=
    ((measurable_const.mul measurable_snd).neg.exp).mul
      ((measurable_openSemigroup hadm D hf).comp (measurable_snd.prodMk measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma pDCan_mul_integrable (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) :
    Integrable (fun z ↦ pDCan hadm D t x z * f z) volume := by
  have hm : Measurable (fun z ↦ pDCan hadm D t x z * f z) :=
    ((measurable_pDCan hadm D).comp
      ((measurable_const (a := t)).prodMk
        ((measurable_const (a := x)).prodMk measurable_id))).mul hf_meas
  refine ((pCan_integrable hadm ht x).const_mul M).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pDCan_nonneg hadm D t x z), mul_comm M]
  have hle : pDCan hadm D t x z ≤ pCan hadm t x z :=
    pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) ht x z
  exact mul_le_mul hle (hf_bdd z) (abs_nonneg _) (pCan_nonneg hadm t x z)

lemma abs_openSemigroup_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    |openSemigroup hadm D t f x| ≤ M := by
  have hint := pDCan_mul_integrable hadm hD ht x hf_meas hf_bdd
  calc |openSemigroup hadm D t f x|
      ≤ ∫ z, ‖pDCan hadm D t x z * f z‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ z, pCan hadm t x z * M := by
        refine integral_mono hint.norm ((pCan_integrable hadm ht x).mul_const M) fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pDCan_nonneg hadm D t x z)]
        have hle : pDCan hadm D t x z ≤ pCan hadm t x z :=
          pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) ht x z
        exact mul_le_mul hle (hf_bdd z) (abs_nonneg _) (pCan_nonneg hadm t x z)
    _ = M := by rw [integral_mul_const, integral_pCan_eq_one hadm ht x, one_mul]

lemma integrableOn_exp_openSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * openSemigroup hadm D t f x)
      (Ioi 0) volume := by
  have hm : Measurable (fun t : ℝ ↦ Real.exp (-(lam * t)) * openSemigroup hadm D t f x) :=
    ((measurable_const.mul measurable_id).neg.exp).mul
      ((measurable_openSemigroup hadm D hf_meas).comp (measurable_id.prodMk measurable_const))
  refine ((integrableOn_exp_Ioi_val hlam).1.mul_const M).mono' hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_openSemigroup_le hadm hD ht x hf_meas hM hf_bdd)
    (Real.exp_pos _).le

lemma abs_openResolvent_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    |openResolvent hadm D lam f x| ≤ M / lam := by
  have hint := integrableOn_exp_openSemigroup hadm hD hlam hf_meas hM hf_bdd x
  calc |openResolvent hadm D lam f x|
      ≤ ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(lam * t)) * openSemigroup hadm D t f x‖ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * M := by
        refine setIntegral_mono_on hint.norm ((integrableOn_exp_Ioi_val hlam).1.mul_const M)
          measurableSet_Ioi fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (abs_openSemigroup_le hadm hD ht x hf_meas hM hf_bdd)
          (Real.exp_pos _).le
    _ = M / lam := by
        rw [integral_mul_const, (integrableOn_exp_Ioi_val hlam).2, div_eq_mul_inv, mul_comm]

lemma openResolvent_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_nn : ∀ z, 0 ≤ f z) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ openResolvent hadm D lam f x :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦
    mul_nonneg (Real.exp_nonneg _)
      (integral_nonneg fun z ↦ mul_nonneg (pDCan_nonneg hadm D t x z) (hf_nn z))

lemma openResolvent_mono (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {Mf : ℝ} (hMf : 0 ≤ Mf) (hf_bdd : ∀ z, |f z| ≤ Mf)
    (hg_meas : Measurable g) {Mg : ℝ} (hMg : 0 ≤ Mg) (hg_bdd : ∀ z, |g z| ≤ Mg)
    (hle : ∀ z, f z ≤ g z) (x : EuclideanSpace ℝ (Fin d)) :
    openResolvent hadm D lam f x ≤ openResolvent hadm D lam g x := by
  refine setIntegral_mono_on
    (integrableOn_exp_openSemigroup hadm hD hlam hf_meas hMf hf_bdd x)
    (integrableOn_exp_openSemigroup hadm hD hlam hg_meas hMg hg_bdd x)
    measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  exact integral_mono (pDCan_mul_integrable hadm hD ht x hf_meas hf_bdd)
    (pDCan_mul_integrable hadm hD ht x hg_meas hg_bdd)
    fun z ↦ mul_le_mul_of_nonneg_left (hle z) (pDCan_nonneg hadm D t x z)

lemma openResolvent_le_pointwiseResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_nn : ∀ z, 0 ≤ f z) (x : EuclideanSpace ℝ (Fin d)) :
    openResolvent hadm D lam f x ≤ pointwiseResolvent hadm lam f x := by
  refine setIntegral_mono_on
    (integrableOn_exp_openSemigroup hadm hD hlam hf_meas hM hf_bdd x)
    (integrableOn_exp_pointwiseSemigroup hadm hlam hf_meas hM hf_bdd x)
    measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  refine integral_mono (pDCan_mul_integrable hadm hD ht x hf_meas hf_bdd)
    (pCan_mul_integrable hadm ht x hf_meas hf_bdd) fun z ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) ht x z) (hf_nn z)

private lemma tendsto_integral_abs_sub_pCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, |pCan hadm t x y - pCan hadm t x₀ y|)
      (nhds x₀) (nhds 0) := by
  have hp_meas : ∀ x, Measurable (fun y ↦ pCan hadm t x y) := fun x ↦
    (measurable_pCan hadm).comp ((measurable_const (a := t)).prodMk
      ((measurable_const (a := x)).prodMk measurable_id))
  have hint_pos : ∀ x, Integrable (fun y ↦ max 0 (pCan hadm t x₀ y - pCan hadm t x y))
      volume := fun x ↦ by
    refine (pCan_integrable hadm ht x₀).mono'
      (measurable_const.max ((hp_meas x₀).sub (hp_meas x))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ max 0 (pCan hadm t x₀ y - pCan hadm t x y) := le_max_left _ _
    have hle : max 0 (pCan hadm t x₀ y - pCan hadm t x y) ≤ pCan hadm t x₀ y :=
      max_le (pCan_nonneg hadm t x₀ y)
        (sub_le_self _ (pCan_nonneg hadm t x y))
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have heq : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y, |pCan hadm t x y - pCan hadm t x₀ y| =
        2 * ∫ y, max 0 (pCan hadm t x₀ y - pCan hadm t x y) := fun x ↦ by
    have hpt : ∀ y, |pCan hadm t x y - pCan hadm t x₀ y| =
        (pCan hadm t x y - pCan hadm t x₀ y) +
          2 * max 0 (pCan hadm t x₀ y - pCan hadm t x y) := fun y ↦ by
      rcases le_total (pCan hadm t x y) (pCan hadm t x₀ y) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
    have hint_diff : Integrable (fun y ↦ pCan hadm t x y - pCan hadm t x₀ y) volume :=
      (pCan_integrable hadm ht x).sub (pCan_integrable hadm ht x₀)
    simp_rw [hpt]
    rw [integral_add hint_diff ((hint_pos x).const_mul 2),
      integral_sub (pCan_integrable hadm ht x) (pCan_integrable hadm ht x₀),
      integral_pCan_eq_one hadm ht x, integral_pCan_eq_one hadm ht x₀, sub_self, zero_add,
      integral_const_mul]
  simp_rw [heq]
  have hlim : Tendsto (fun x ↦ ∫ y, max 0 (pCan hadm t x₀ y - pCan hadm t x y))
      (nhds x₀) (nhds (∫ _y : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ pCan hadm t x₀ y) ?_ ?_ (pCan_integrable hadm ht x₀) ?_
    · exact Eventually.of_forall fun x ↦ (hint_pos x).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (pCan_nonneg hadm t x₀ y) (sub_le_self _ (pCan_nonneg hadm t x y))
    · refine ae_of_all _ fun y ↦ ?_
      have hcont_x : ContinuousAt (fun x ↦ pCan hadm t x y) x₀ := by
        have hcomp : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (t, x, y)) := by fun_prop
        have hmem : (t, x₀, y) ∈ Ioi (0 : ℝ) ×ˢ (Set.univ ×ˢ Set.univ) := ⟨ht, trivial, trivial⟩
        have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (Set.univ ×ˢ Set.univ :
            Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) :=
          isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)
        have hc := (continuousOn_pCan hadm).continuousWithinAt hmem
        rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds hmem)] at hc
        exact hc.tendsto.comp hcomp.continuousAt
      simpa only [sub_self, max_self] using
        (tendsto_const_nhds.max (tendsto_const_nhds.sub hcont_x.tendsto) :
          Tendsto (fun x ↦ max 0 (pCan hadm t x₀ y - pCan hadm t x y)) (nhds x₀)
            (nhds (max 0 (pCan hadm t x₀ y - pCan hadm t x₀ y))))
  simpa only [integral_zero, mul_zero] using hlim.const_mul 2

lemma continuousOn_openSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    ContinuousOn (fun x ↦ openSemigroup hadm D t f x) D := by
  intro x₀ hx₀
  rw [continuousWithinAt_iff_continuousAt (hD.mem_nhds hx₀), Metric.continuousAt_iff]
  intro ε hε
  let M₁ : ℝ := M + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have htail_lim : Tendsto (fun R : ℕ ↦
      ∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator
        (fun y ↦ pCan hadm t x₀ y) y)
      atTop (nhds (∫ y, pCan hadm t x₀ y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ pCan hadm t x₀ y)
      (fun R ↦ ((measurable_pCan hadm).comp ((measurable_const (a := t)).prodMk
        ((measurable_const (a := x₀)).prodMk measurable_id))).indicator
        Metric.isOpen_ball.measurableSet |>.aestronglyMeasurable)
      (pCan_integrable hadm ht x₀)
      (fun R ↦ ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
        · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (pCan_nonneg hadm t x₀ y)]
        · rw [Set.indicator_of_notMem hy, norm_zero]
          exact pCan_nonneg hadm t x₀ y)
      (ae_of_all _ fun y ↦ ?_)
    have hev : ∀ᶠ R : ℕ in atTop, y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_lt_of_le hN (Nat.cast_le.mpr hn)⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with R hR
    rw [Set.indicator_of_mem hR]
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / (8 * M₁)) (by positivity)
  have htail_val : ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
      pCan hadm t x₀ y < ε / (8 * M₁) := by
    have hsplit : ∫ y, pCan hadm t x₀ y =
        (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), pCan hadm t x₀ y) +
          ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ, pCan hadm t x₀ y := by
      rw [← setIntegral_univ,
        ← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)),
        setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
          (pCan_integrable hadm ht x₀).integrableOn
          (pCan_integrable hadm ht x₀).integrableOn]
    have hnorm := hR R le_rfl
    rw [integral_indicator Metric.isOpen_ball.measurableSet, hsplit,
      Real.dist_eq, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl
        fun y _ ↦ pCan_nonneg hadm t x₀ y)] at hnorm
    exact hnorm
  have hL1_pCan := (Metric.tendsto_nhds.mp (tendsto_integral_abs_sub_pCan hadm ht x₀))
    (ε / (4 * M₁)) (by positivity)
  obtain ⟨C_inf, hCinf, hCbd⟩ := exists_norm_kernelRep_le hadm
  let B : ℝ := (C_inf * jumpUltraL1L2 β α d (t / 2)) ^ 2
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 2 * B
  have hB_in : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
        |pDCan hadm D t x y - pDCan hadm D t x₀ y|) (nhds x₀) (nhds 0) := by
    have hint_bd : IntegrableOn bound (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))
        volume := integrableOn_const (C := 2 * B) measure_ball_lt_top.ne
    have hlim0 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
          |pDCan hadm D t x y - pDCan hadm D t x₀ y|) (nhds x₀)
        (nhds (∫ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hint_bd ?_
      · refine Eventually.of_forall fun x ↦ ?_
        have hm : Measurable (fun y ↦ |pDCan hadm D t x y - pDCan hadm D t x₀ y|) :=
          continuous_abs.measurable.comp
            (((measurable_pDCan hadm D).comp ((measurable_const (a := t)).prodMk
              ((measurable_const (a := x)).prodMk measurable_id))).sub
              ((measurable_pDCan hadm D).comp ((measurable_const (a := t)).prodMk
                ((measurable_const (a := x₀)).prodMk measurable_id))))
        exact hm.aestronglyMeasurable.restrict
      · refine Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ ?_
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have hpt_bd : ∀ z, |pDCan hadm D t z y| ≤ B := fun z ↦ by
          rw [abs_of_nonneg (pDCan_nonneg hadm D t z y), pDCan_eq_inner hadm hD ht z y]
          refine (abs_real_inner_le_norm _ _).trans' (le_abs_self _) |>.trans ?_
          have h1 := hCbd hD (half_pos ht) z
          have h2 := hCbd hD (half_pos ht) y
          have hnn : 0 ≤ C_inf * jumpUltraL1L2 β α d (t / 2) :=
            mul_nonneg hCinf.le (jumpUltraL1L2_nonneg β α d (half_pos ht).le)
          calc ‖kernelRep hadm hD (t / 2) z‖ * ‖kernelRep hadm hD (t / 2) y‖
              ≤ (C_inf * jumpUltraL1L2 β α d (t / 2)) *
                  (C_inf * jumpUltraL1L2 β α d (t / 2)) := mul_le_mul h1 h2 (norm_nonneg _) hnn
            _ = B := by dsimp only [B]; ring
        calc |pDCan hadm D t x y - pDCan hadm D t x₀ y|
            ≤ |pDCan hadm D t x y| + |pDCan hadm D t x₀ y| := abs_sub _ _
          _ ≤ B + B := add_le_add (hpt_bd x) (hpt_bd x₀)
          _ = bound y := by dsimp only [bound]; ring
      · refine ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ D
        · have hcomp : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (t, x, y)) := by
            fun_prop
          have hmem : (t, x₀, y) ∈ Ioi (0 : ℝ) ×ˢ (D ×ˢ D) := ⟨ht, hx₀, hy⟩
          have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (D ×ˢ D)) :=
            isOpen_Ioi.prod (hD.prod hD)
          have hcontOn := (continuousOn_pDCan hadm hD).continuousWithinAt hmem
          rw [continuousWithinAt_iff_continuousAt (hopen.mem_nhds hmem)] at hcontOn
          have hc : ContinuousAt (fun x ↦ pDCan hadm D t x y) x₀ :=
            hcontOn.tendsto.comp hcomp.continuousAt
          simpa only [sub_self, abs_zero] using
            ((hc.tendsto.sub tendsto_const_nhds).abs :
              Tendsto (fun x ↦ |pDCan hadm D t x y - pDCan hadm D t x₀ y|) (nhds x₀)
                (nhds |pDCan hadm D t x₀ y - pDCan hadm D t x₀ y|))
        · have hpt0 : ∀ x : EuclideanSpace ℝ (Fin d),
              |pDCan hadm D t x y - pDCan hadm D t x₀ y| = 0 := fun x ↦ by
            simp [pDCan_eq_zero_of_not_mem hadm hD ht (Or.inr hy)]
          simp_rw [hpt0]
          exact tendsto_const_nhds
    simpa only [integral_zero] using hlim0
  have hB_ev := (Metric.tendsto_nhds.mp hB_in) (ε / (4 * M₁)) (by positivity)
  rw [Metric.eventually_nhds_iff] at hL1_pCan hB_ev
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := hL1_pCan
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := hB_ev
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have h1 := hδ₁_bd (hx.trans_le (min_le_left _ _))
  have h2 := hδ₂_bd (hx.trans_le (min_le_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet
    fun _ _ ↦ abs_nonneg _)] at h2
  have hsub_int : Integrable (fun y ↦ (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y)
      volume := by
    have heq : (fun y ↦ (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y) =
        fun y ↦ pDCan hadm D t x y * f y - pDCan hadm D t x₀ y * f y := funext fun y ↦ by ring
    rw [heq]
    exact (pDCan_mul_integrable hadm hD ht x hf_meas hf_bdd).sub
      (pDCan_mul_integrable hadm hD ht x₀ hf_meas hf_bdd)
  have hdiff_eq : openSemigroup hadm D t f x - openSemigroup hadm D t f x₀ =
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
        (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y) +
      ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
        (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y := by
    dsimp only [openSemigroup]
    rw [← integral_sub (pDCan_mul_integrable hadm hD ht x hf_meas hf_bdd)
      (pDCan_mul_integrable hadm hD ht x₀ hf_meas hf_bdd)]
    have heq : ∀ y, pDCan hadm D t x y * f y - pDCan hadm D t x₀ y * f y =
        (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y := fun y ↦ by ring
    simp_rw [heq]
    rw [← setIntegral_univ,
      ← union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))]
    exact setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
      hsub_int.integrableOn hsub_int.integrableOn
  have hint_abs_pD : IntegrableOn (fun y ↦ |pDCan hadm D t x y - pDCan hadm D t x₀ y|)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) volume := by
    have hm : Measurable (fun y ↦ |pDCan hadm D t x y - pDCan hadm D t x₀ y|) :=
      continuous_abs.measurable.comp
        (((measurable_pDCan hadm D).comp ((measurable_const (a := t)).prodMk
          ((measurable_const (a := x)).prodMk measurable_id))).sub
          ((measurable_pDCan hadm D).comp ((measurable_const (a := t)).prodMk
            ((measurable_const (a := x₀)).prodMk measurable_id))))
    refine (((pCan_integrable hadm ht x).add (pCan_integrable hadm ht x₀)).integrableOn).mono'
      hm.aestronglyMeasurable.restrict (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |pDCan hadm D t x y - pDCan hadm D t x₀ y|
        ≤ pDCan hadm D t x y + pDCan hadm D t x₀ y := by
          rw [abs_le]
          constructor <;> linarith [pDCan_nonneg hadm D t x y, pDCan_nonneg hadm D t x₀ y]
      _ ≤ pCan hadm t x y + pCan hadm t x₀ y :=
          add_le_add (pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) ht x y)
            (pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) ht x₀ y)
  have hI1 : |∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
        (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y| ≤ M₁ * (ε / (4 * M₁)) := by
    calc |∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
          (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y|
        ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
            ‖(pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
            M₁ * |pDCan hadm D t x y - pDCan hadm D t x₀ y| := by
          refine setIntegral_mono_on hsub_int.integrableOn.norm (hint_abs_pD.const_mul M₁)
            Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
          exact mul_le_mul_of_nonneg_left ((hf_bdd y).trans (by linarith)) (abs_nonneg _)
      _ = M₁ * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
            |pDCan hadm D t x y - pDCan hadm D t x₀ y| := integral_const_mul _ _
      _ ≤ M₁ * (ε / (4 * M₁)) := mul_le_mul_of_nonneg_left h2.le hM₁_pos.le
  have hI2 : |∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
        (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y| ≤
      M₁ * (ε / (4 * M₁) + 2 * (ε / (8 * M₁))) := by
    have hint_diff_pCan : Integrable (fun y ↦ |pCan hadm t x y - pCan hadm t x₀ y|) volume :=
      ((pCan_integrable hadm ht x).sub (pCan_integrable hadm ht x₀)).norm
    have hdom_out : IntegrableOn (fun y ↦
        M₁ * (|pCan hadm t x y - pCan hadm t x₀ y| + 2 * pCan hadm t x₀ y))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ volume :=
      ((hint_diff_pCan.add ((pCan_integrable hadm ht x₀).const_mul 2)).integrableOn).const_mul M₁
    calc |∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
          (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y|
        ≤ ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
            ‖(pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
            M₁ * (|pCan hadm t x y - pCan hadm t x₀ y| + 2 * pCan hadm t x₀ y) := by
          refine setIntegral_mono_on hsub_int.integrableOn.norm hdom_out
            Metric.isOpen_ball.measurableSet.compl fun y _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          refine mul_le_mul ((hf_bdd y).trans (by linarith)) ?_ (abs_nonneg _) hM₁_pos.le
          have h1' : pDCan hadm D t x y ≤ pCan hadm t x y :=
            pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) ht x y
          have h2' : pDCan hadm D t x₀ y ≤ pCan hadm t x₀ y :=
            pDCan_mono_domain hadm hD isOpen_univ (subset_univ D) ht x₀ y
          have h3' : pCan hadm t x y ≤ |pCan hadm t x y - pCan hadm t x₀ y| + pCan hadm t x₀ y := by
            linarith [le_abs_self (pCan hadm t x y - pCan hadm t x₀ y)]
          rw [abs_le]
          constructor
          · linarith [pDCan_nonneg hadm D t x y, abs_nonneg (pCan hadm t x y - pCan hadm t x₀ y),
              pCan_nonneg hadm t x₀ y]
          · linarith [pDCan_nonneg hadm D t x₀ y, pCan_nonneg hadm t x₀ y]
      _ = M₁ * ((∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
              |pCan hadm t x y - pCan hadm t x₀ y|) +
            2 * ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
              pCan hadm t x₀ y) := by
          rw [integral_const_mul, integral_add hint_diff_pCan.integrableOn
            ((pCan_integrable hadm ht x₀).integrableOn.const_mul 2), integral_const_mul]
      _ ≤ M₁ * (ε / (4 * M₁) + 2 * (ε / (8 * M₁))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hM₁_pos.le
          · calc ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
                  |pCan hadm t x y - pCan hadm t x₀ y|
                ≤ ∫ y, |pCan hadm t x y - pCan hadm t x₀ y| :=
                  setIntegral_le_integral hint_diff_pCan (ae_of_all _ fun _ ↦ abs_nonneg _)
              _ ≤ ε / (4 * M₁) := h1.le
          · exact mul_le_mul_of_nonneg_left htail_val.le (by positivity)
  rw [Real.dist_eq, hdiff_eq]
  have hsum_le : |∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ),
        (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y| +
      |∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))ᶜ,
        (pDCan hadm D t x y - pDCan hadm D t x₀ y) * f y| ≤
      3 * ε / 4 := by
    have hcalc : M₁ * (ε / (4 * M₁)) + M₁ * (ε / (4 * M₁) + 2 * (ε / (8 * M₁))) =
        3 * ε / 4 := by field_simp; ring
    linarith [hI1, hI2]
  exact (abs_add_le _ _).trans_lt (hsum_le.trans_lt (by linarith))

lemma continuousOn_openResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    ContinuousOn (fun x ↦ openResolvent hadm D lam f x) D := by
  intro x₀ hx₀
  rw [continuousWithinAt_iff_continuousAt (hD.mem_nhds hx₀)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ Real.exp (-(lam * t)) * M) ?_ ?_
    ((integrableOn_exp_Ioi_val hlam).1.mul_const M) ?_
  · refine Eventually.of_forall fun x ↦ ?_
    exact (integrableOn_exp_openSemigroup hadm hD hlam hf_meas hM hf_bdd x).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_openSemigroup_le hadm hD ht x hf_meas hM hf_bdd)
      (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hc := continuousOn_openSemigroup hadm hD ht hf_meas hM hf_bdd x₀ hx₀
    rw [continuousWithinAt_iff_continuousAt (hD.mem_nhds hx₀)] at hc
    exact hc.tendsto.const_mul (Real.exp (-(lam * t)))

private lemma openSemigroup_ae_eq_dirichletSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_mem : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) :
    openSemigroup hadm D t f =ᵐ[volume]
      (((dirichletSemigroup hadm hD).op t
        (restrictDirichletL2 hD.measurableSet (hf_mem.toLp f))).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) := by
  let fD := restrictDirichletL2 hD.measurableSet (hf_mem.toLp f)
  filter_upwards [dirichletSemigroupRep_ae_eq hadm hD ht fD] with x hx
  rw [← hx, ← integral_pDCan_mul_eq_rep hadm hD ht x fD]
  have houtside : ∫ y, pDCan hadm D t x y * f y = ∫ y in D, pDCan hadm D t x y * f y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun y hy ↦ by
      rw [pDCan_eq_zero_of_not_mem hadm hD ht (Or.inr hy), zero_mul]).symm
  rw [openSemigroup, houtside]
  refine setIntegral_congr_ae hD.measurableSet ?_
  filter_upwards [restrictDirichletL2_ae hD.measurableSet (hf_mem.toLp f),
    MemLp.coeFn_toLp hf_mem] with y hy1 hy2 hyD
  rw [hy1, Set.indicator_of_mem hyD, hy2]

private lemma openResolvent_setIntegral_eq_dirichletResolvent
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_mem : MemLp f 2 volume) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hBm : MeasurableSet B) (hBf : volume B < ⊤) :
    ∫ x in B, openResolvent hadm D lam f x =
      ∫ x in B, ((LinearPMap.resolvent (dirichletGenerator hadm hD) lam
        (restrictDirichletL2 hD.measurableSet (hf_mem.toLp f))).1 :
          EuclideanSpace ℝ (Fin d) → ℝ) x := by
  let fD := restrictDirichletL2 hD.measurableSet (hf_mem.toLp f)
  let R := LinearPMap.resolvent (dirichletGenerator hadm hD) lam fD
  have hR_eq : R = (dirichletSemigroup hadm hD).resolvent lam fD :=
    (dirichletSemigroup_resolvent_eq hadm hD hlam fD).symm
  have hgB_mem : MemLp (B.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hBm.nullMeasurableSet (1 : ℝ) (Or.inr hBf.ne)
  let gB_lp := hgB_mem.toLp (B.indicator (fun _ ↦ (1 : ℝ)))
  let gB := restrictDirichletL2 hD.measurableSet gB_lp
  have hgB_ae : (gB.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] (D ∩ B).indicator 1 := by
    filter_upwards [restrictDirichletL2_ae hD.measurableSet gB_lp,
      MemLp.coeFn_toLp hgB_mem] with x hx1 hx2
    rw [hx1]
    by_cases hxD : x ∈ D
    · simp only [Set.indicator_of_mem hxD]
      dsimp only [gB_lp]
      rw [hx2]
      by_cases hxB : x ∈ B <;> simp [hxD, hxB]
    · simp [hxD]
  have hLHS : ∫ x in B, openResolvent hadm D lam f x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * ∫ x in B, openSemigroup hadm D t f x := by
    have hm_prod : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (-(lam * q.2)) * openSemigroup hadm D q.2 f q.1) :=
      ((measurable_const.mul measurable_snd).neg.exp).mul
        ((measurable_openSemigroup hadm D hf_meas).comp (measurable_snd.prodMk measurable_fst))
    have hint_prod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (-(lam * q.2)) * openSemigroup hadm D q.2 f q.1)
        ((volume.restrict B).prod (volume.restrict (Ioi 0))) := by
      have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (1 : ℝ) * (Real.exp (-(lam * q.2)) * M))
          ((volume.restrict B).prod (volume.restrict (Ioi 0))) :=
        (integrableOn_const (C := (1 : ℝ)) hBf.ne).mul_prod
          ((integrableOn_exp_Ioi_val hlam).1.mul_const M)
      refine hdom.mono' hm_prod.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (hBm.prod measurableSet_Ioi)] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_openSemigroup_le hadm hD hq.2 q.1 hf_meas hM hf_bdd) (Real.exp_pos _).le
    calc ∫ x in B, openResolvent hadm D lam f x
        = ∫ x in B, ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * openSemigroup hadm D t f x := rfl
      _ = ∫ t in Ioi (0 : ℝ), ∫ x in B, Real.exp (-(lam * t)) * openSemigroup hadm D t f x :=
          integral_integral_swap hint_prod
      _ = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * ∫ x in B, openSemigroup hadm D t f x :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ integral_const_mul _ _
  have hRHS : ∫ x in B, (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x = ⟪R, gB⟫ := by
    have hsub : ⟪R, gB⟫ = ∫ x, (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (gB.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      change ⟪R.1, gB.1⟫ = _
      exact dirichletL2_inner_eq d R.1 gB.1
    rw [hsub]
    have hae : (fun x ↦ (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (gB.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume]
        B.indicator (fun x ↦ (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
      filter_upwards [R.2, hgB_ae] with x hxR hxgB
      rw [hxgB]
      by_cases hxB : x ∈ B <;> by_cases hxD : x ∈ D <;> simp [hxB, hxD, hxR]
    rw [integral_congr_ae hae, integral_indicator hBm]
  have hinner_eq : ⟪R, gB⟫ = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
      ∫ x in B, openSemigroup hadm D t f x := by
    rw [real_inner_comm, hR_eq, SymmetricContractionSemigroup.resolvent_def]
    let L := InnerProductSpace.toDual ℝ ↥(dirichletL2Submodule d D) gB
    have hint_bochner : Integrable (fun t : ℝ ↦
        Real.exp (-lam * t) • (dirichletSemigroup hadm hD).op t fD) (volume.restrict (Ioi 0)) := by
      refine Integrable.mono' ((integrableOn_exp_Ioi_val hlam).1.mul_const ‖fD‖) ?_ ?_
      · exact ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable.restrict).smul
          ((dirichletContractionSemigroup hadm hD).continuous_realOperator_apply fD
            |>.aestronglyMeasurable.restrict)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← neg_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact (ContinuousLinearMap.le_opNorm _ fD).trans
          (mul_le_of_le_one_left (norm_nonneg fD)
            ((dirichletSemigroup hadm hD).opNorm_le_one ht.out.le))
    have hcomm := L.integral_comp_comm hint_bochner
    simp only [L, InnerProductSpace.toDual_apply_apply] at hcomm
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [real_inner_smul_right, neg_mul, real_inner_comm]
    congr 1
    let uT : EuclideanSpace ℝ (Fin d) → ℝ :=
      (((dirichletSemigroup hadm hD).op t fD).1 : EuclideanSpace ℝ (Fin d) → ℝ)
    have hT : ⟪(dirichletSemigroup hadm hD).op t fD, gB⟫ = ∫ x in B, uT x := by
      change ⟪((dirichletSemigroup hadm hD).op t fD).1, gB.1⟫ = _
      rw [dirichletL2_inner_eq d]
      have hae : (fun x ↦ uT x * (gB.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[volume]
          B.indicator uT := by
        filter_upwards [((dirichletSemigroup hadm hD).op t fD).2, hgB_ae] with x hxT hxgB
        rw [hxgB]
        by_cases hxB : x ∈ B <;> by_cases hxD : x ∈ D <;> simp [hxB, hxD, hxT, uT]
      rw [integral_congr_ae hae]
      exact integral_indicator hBm
    rw [hT]
    refine (setIntegral_congr_ae hBm ?_).symm
    filter_upwards [openSemigroup_ae_eq_dirichletSemigroup hadm hD hf_mem ht.out] with x hx _
    exact hx
  rw [hLHS, hRHS, hinner_eq]

private lemma openResolvent_null_lt_pair (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_mem : MemLp f 2 volume) (k : ℕ) :
    let R := LinearPMap.resolvent (dirichletGenerator hadm hD) lam
      (restrictDirichletL2 hD.measurableSet (hf_mem.toLp f))
    volume ({x : EuclideanSpace ℝ (Fin d) |
        (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x < openResolvent hadm D lam f x} ∩
        Metric.closedBall 0 k) = 0 ∧
      volume ({x : EuclideanSpace ℝ (Fin d) |
        openResolvent hadm D lam f x < (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x} ∩
        Metric.closedBall 0 k) = 0 := by
  intro R
  have hm_u : Measurable (openResolvent hadm D lam f) :=
    measurable_openResolvent hadm D lam hf_meas
  have hm_v : StronglyMeasurable (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) := Lp.stronglyMeasurable R.1
  constructor
  · let B := {x : EuclideanSpace ℝ (Fin d) |
      (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x < openResolvent hadm D lam f x} ∩
      Metric.closedBall 0 k
    have hBm : MeasurableSet B :=
      (measurableSet_lt hm_v.measurable hm_u).inter measurableSet_closedBall
    have hBf : volume B < ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
    have hu_int : IntegrableOn (openResolvent hadm D lam f) B volume :=
      (integrableOn_const (C := M / lam) hBf.ne).mono' hm_u.aestronglyMeasurable.restrict
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_openResolvent_le hadm hD hlam hf_meas hM hf_bdd x)
    have hv_int : IntegrableOn (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) B volume :=
      ((Lp.memLp R.1).locallyIntegrable one_le_two).integrableOn_isCompact
        (isCompact_closedBall 0 k) |>.mono_set inter_subset_right
    have hzero : ∫ x in B, (openResolvent hadm D lam f x -
        (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0 := by
      rw [integral_sub hu_int hv_int,
        openResolvent_setIntegral_eq_dirichletResolvent hadm hD hlam hf_meas hM hf_bdd hf_mem
          hBm hBf, sub_self]
    have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hBm fun x hx ↦ sub_nonneg.mpr hx.1.le)
      (hu_int.sub hv_int)).mp hzero
    have hlt : ∀ᵐ x ∂volume.restrict B, False := by
      filter_upwards [hae0, ae_restrict_mem hBm] with x hx0 hxB
      simp only [Pi.zero_apply] at hx0
      have hlt_x : (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x < openResolvent hadm D lam f x := hxB.1
      linarith
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hlt
  · let B := {x : EuclideanSpace ℝ (Fin d) |
      openResolvent hadm D lam f x < (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x} ∩
      Metric.closedBall 0 k
    have hBm : MeasurableSet B :=
      (measurableSet_lt hm_u hm_v.measurable).inter measurableSet_closedBall
    have hBf : volume B < ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
    have hu_int : IntegrableOn (openResolvent hadm D lam f) B volume :=
      (integrableOn_const (C := M / lam) hBf.ne).mono' hm_u.aestronglyMeasurable.restrict
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_openResolvent_le hadm hD hlam hf_meas hM hf_bdd x)
    have hv_int : IntegrableOn (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) B volume :=
      ((Lp.memLp R.1).locallyIntegrable one_le_two).integrableOn_isCompact
        (isCompact_closedBall 0 k) |>.mono_set inter_subset_right
    have hzero : ∫ x in B, ((R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x -
        openResolvent hadm D lam f x) = 0 := by
      rw [integral_sub hv_int hu_int,
        openResolvent_setIntegral_eq_dirichletResolvent hadm hD hlam hf_meas hM hf_bdd hf_mem
          hBm hBf, sub_self]
    have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hBm fun x hx ↦ sub_nonneg.mpr hx.1.le)
      (hv_int.sub hu_int)).mp hzero
    have hlt : ∀ᵐ x ∂volume.restrict B, False := by
      filter_upwards [hae0, ae_restrict_mem hBm] with x hx0 hxB
      simp only [Pi.zero_apply] at hx0
      have hlt_x : openResolvent hadm D lam f x < (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x := hxB.1
      linarith
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hlt

lemma openResolvent_memLp_and_eq_dirichletResolvent
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M)
    (hf_mem : MemLp f 2 volume) :
    ∃ (h_mem : MemLp (openResolvent hadm D lam f) 2 volume),
      (⟨h_mem.toLp (openResolvent hadm D lam f), by
        rw [mem_dirichletL2Submodule_iff]
        filter_upwards [MemLp.coeFn_toLp h_mem] with x hx hxD
        rw [hx, openResolvent_eq_zero_of_not_mem hadm hD lam f hxD]⟩ :
          ↥(dirichletL2Submodule d D)) =
        LinearPMap.resolvent (dirichletGenerator hadm hD) lam
          (restrictDirichletL2 hD.measurableSet (hf_mem.toLp f)) := by
  let R := LinearPMap.resolvent (dirichletGenerator hadm hD) lam
    (restrictDirichletL2 hD.measurableSet (hf_mem.toLp f))
  have hae_eq : openResolvent hadm D lam f =ᵐ[volume]
      (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hcov : {a : EuclideanSpace ℝ (Fin d) | ¬openResolvent hadm D lam f a =
        (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) a} ⊆
        (⋃ k : ℕ, {x | (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x <
          openResolvent hadm D lam f x} ∩ Metric.closedBall 0 k) ∪
        (⋃ k : ℕ, {x | openResolvent hadm D lam f x <
          (R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x} ∩ Metric.closedBall 0 k) := by
      intro x hx
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) k := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hk
      rcases lt_trichotomy (openResolvent hadm D lam f x)
          ((R.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) with h | h | h
      · exact Or.inr (mem_iUnion.mpr ⟨k, h, hxB⟩)
      · exact (hx h).elim
      · exact Or.inl (mem_iUnion.mpr ⟨k, h, hxB⟩)
    refine measure_mono_null hcov (measure_union_null ?_ ?_)
    · exact measure_iUnion_null fun k ↦
        (openResolvent_null_lt_pair hadm hD hlam hf_meas hM hf_bdd hf_mem k).1
    · exact measure_iUnion_null fun k ↦
        (openResolvent_null_lt_pair hadm hD hlam hf_meas hM hf_bdd hf_mem k).2
  have h_mem : MemLp (openResolvent hadm D lam f) 2 volume :=
    (Lp.memLp R.1).ae_eq hae_eq.symm
  refine ⟨h_mem, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [MemLp.coeFn_toLp h_mem, hae_eq] with x hx1 hx2
  rw [hx1, hx2]

lemma one_sub_lam_mul_openResolvent_one_ge (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(lam * t)) * (1 - survivalProb (pDCan hadm D) D t y volume) ≤
      1 - lam * openResolvent hadm D lam 1 y := by
  have hsurv_eq : ∀ s > 0, openSemigroup hadm D s 1 y =
      survivalProb (pDCan hadm D) D s y volume := fun s hs ↦ by
    dsimp only [openSemigroup, Pi.one_apply]
    rw [survivalProb_apply]
    simp_rw [mul_one]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun z ↦ pDCan hadm D s y z) fun z hz ↦
      pDCan_eq_zero_of_not_mem hadm hD hs (Or.inr hz)).symm
  have hdiff_eq : 1 - lam * openResolvent hadm D lam 1 y =
      ∫ s in Ioi (0 : ℝ),
        lam * Real.exp (-(lam * s)) * (1 - survivalProb (pDCan hadm D) D s y volume) := by
    have h1_eq : (1 : ℝ) = ∫ s in Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) := by
      rw [integral_const_mul, (integrableOn_exp_Ioi_val hlam).2, mul_inv_cancel₀ hlam.ne']
    have hint1 : IntegrableOn (fun s : ℝ ↦ lam * Real.exp (-(lam * s))) (Ioi 0) volume :=
      (integrableOn_exp_Ioi_val hlam).1.const_mul lam
    have hint2 : IntegrableOn (fun s : ℝ ↦
        lam * Real.exp (-(lam * s)) * survivalProb (pDCan hadm D) D s y volume)
        (Ioi 0) volume := by
      have hcongr := integrableOn_exp_openSemigroup hadm hD hlam
        (f := (1 : EuclideanSpace ℝ (Fin d) → ℝ)) measurable_const
        zero_le_one (fun _ ↦ by norm_num) y
      exact IntegrableOn.congr_fun (hcongr.const_mul lam) (fun s hs ↦ by
        rw [hsurv_eq s hs.out]; ring) measurableSet_Ioi
    have hmul : lam * openResolvent hadm D lam 1 y =
        ∫ s in Ioi (0 : ℝ),
          lam * Real.exp (-(lam * s)) * survivalProb (pDCan hadm D) D s y volume := by
      dsimp only [openResolvent]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hsurv_eq s hs.out]; ring
    calc 1 - lam * openResolvent hadm D lam 1 y
        = (∫ s in Ioi (0 : ℝ), lam * Real.exp (-(lam * s))) -
            ∫ s in Ioi (0 : ℝ),
              lam * Real.exp (-(lam * s)) * survivalProb (pDCan hadm D) D s y volume := by
            rw [← h1_eq, hmul]
      _ = ∫ s in Ioi (0 : ℝ),
            (lam * Real.exp (-(lam * s)) -
              lam * Real.exp (-(lam * s)) * survivalProb (pDCan hadm D) D s y volume) :=
            (integral_sub hint1 hint2).symm
      _ = ∫ s in Ioi (0 : ℝ),
            lam * Real.exp (-(lam * s)) * (1 - survivalProb (pDCan hadm D) D s y volume) :=
            setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  have hint_pos : IntegrableOn (fun s : ℝ ↦
      lam * Real.exp (-(lam * s)) * (1 - survivalProb (pDCan hadm D) D s y volume))
      (Ioi 0) volume := by
    refine ((integrableOn_exp_Ioi_val hlam).1.const_mul lam).mono' ?_ ?_
    · have hm_surv : Measurable (fun s : ℝ ↦ survivalProb (pDCan hadm D) D s y volume) := by
        have hm0 : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            D.indicator (fun z ↦ pDCan hadm D q.1 y z) q.2) :=
          Measurable.indicator
            ((measurable_pDCan hadm D).comp (measurable_fst.prodMk
              ((measurable_const (a := y)).prodMk measurable_snd)))
            (hD.measurableSet.preimage measurable_snd)
        have hrew : (fun s : ℝ ↦ survivalProb (pDCan hadm D) D s y volume) =
            fun s ↦ ∫ z, D.indicator (fun z ↦ pDCan hadm D s y z) z := by
          ext s; rw [integral_indicator hD.measurableSet]; rfl
        rw [hrew]
        exact hm0.stronglyMeasurable.integral_prod_right'.measurable
      exact (((measurable_const.mul (measurable_const.mul measurable_id).neg.exp)).mul
        (measurable_const.sub hm_surv)).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ survivalProb (pDCan hadm D) D s y volume :=
        setIntegral_nonneg hD.measurableSet fun z _ ↦ pDCan_nonneg hadm D s y z
      have hs1 := (pDCan_integrableOn_and_survivalProb_le_one hadm hD hs.out y).2
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _))
        (sub_nonneg.mpr hs1))]
      exact mul_le_of_le_one_right (mul_nonneg hlam.le (Real.exp_nonneg _)) (by linarith)
  have hnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lam * Real.exp (-(lam * s)) *
      (1 - survivalProb (pDCan hadm D) D s y volume) := fun s hs ↦
    mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _))
      (sub_nonneg.mpr (pDCan_integrableOn_and_survivalProb_le_one hadm hD hs.out y).2)
  have hIoi_t : ∫ s in Ioi t, lam * Real.exp (-(lam * s)) *
        (1 - survivalProb (pDCan hadm D) D s y volume) ≤
      ∫ s in Ioi (0 : ℝ), lam * Real.exp (-(lam * s)) *
        (1 - survivalProb (pDCan hadm D) D s y volume) :=
    setIntegral_mono_set hint_pos (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg)
      (Eventually.of_forall (Ioi_subset_Ioi ht.le))
  have hpD_sym := (isConservativeKilledHeatKernelFamily_pCan hadm).isSymmetricSubMarkovDensity hD
  have hIoi_lb : Real.exp (-(lam * t)) * (1 - survivalProb (pDCan hadm D) D t y volume) ≤
      ∫ s in Ioi t, lam * Real.exp (-(lam * s)) *
        (1 - survivalProb (pDCan hadm D) D s y volume) := by
    have hconst_int : IntegrableOn (fun s : ℝ ↦
        lam * Real.exp (-(lam * s)) * (1 - survivalProb (pDCan hadm D) D t y volume))
        (Ioi t) volume := by
      have heq : (fun s : ℝ ↦ lam * Real.exp (-(lam * s))) =
          fun s ↦ lam * Real.exp ((-lam) * s) := funext fun s ↦ by rw [neg_mul]
      exact ((integrableOn_exp_mul_Ioi (a := -lam) (by linarith) t).congr_fun
        (fun s _ ↦ by rw [neg_mul]) measurableSet_Ioi |>.const_mul lam).mul_const _
    have heval : ∫ s in Ioi t, lam * Real.exp (-(lam * s)) *
          (1 - survivalProb (pDCan hadm D) D t y volume) =
        Real.exp (-(lam * t)) * (1 - survivalProb (pDCan hadm D) D t y volume) := by
      rw [integral_mul_const]
      congr 1
      have heq : (fun s : ℝ ↦ Real.exp (-(lam * s))) = fun s ↦ Real.exp ((-lam) * s) :=
        funext fun s ↦ by rw [neg_mul]
      rw [integral_const_mul, heq, integral_exp_mul_Ioi (by linarith) t,
        div_eq_mul_inv, inv_neg, mul_neg, neg_mul, neg_neg,
        mul_left_comm, mul_inv_cancel₀ hlam.ne', mul_one, neg_mul]
    rw [← heval]
    refine setIntegral_mono_on hconst_int (hint_pos.mono_set (Ioi_subset_Ioi ht.le))
      measurableSet_Ioi fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hlam.le (Real.exp_nonneg _))
    exact sub_le_sub_left (hpD_sym.survivalProb_antitone_time ht hs.out.le y) 1
  rw [hdiff_eq]
  exact hIoi_lb.trans hIoi_t

end OpenResolventAndVariational

end ProbabilityTheory
